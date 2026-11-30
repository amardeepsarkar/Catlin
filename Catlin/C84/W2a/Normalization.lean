import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.Structure
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.KmapStructure
import Catlin.C84.W2a.KmapComp
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W2a.PullbackClasses
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.Lem66
import Catlin.C84.W2a.Unitriangular
import Catlin.Cited.HermitianCongruence
import Catlin.Cited.BasisExtension
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W2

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
private noncomputable def zeroZSlicePoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N)) : Poly (Fin N) :=
  ∑ d ∈ f.support,
    if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
      MvPolynomial.C (f.coeff d) *
        Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
    else 0

private theorem zcoeff_zeroZSlicePoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N)) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (zeroZSlicePoly f) γ δ = Poly.zcoeffParam f 0 0 γ δ := by
  classical
  unfold zeroZSlicePoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
        MvPolynomial.C (f.coeff d) *
          Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
      else 0).coeff (Poly.biIdx γ δ) =
        if d = Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ) then f.coeff d else 0 := by
    intro d
    have hd_iff : (d = Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ)) ↔
        (((fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0) ∧
          ((fun l => d (Sum.inl (Sum.inr l))) = γ ∧ (fun l => d (Sum.inr (Sum.inr l))) = δ)) := by
      constructor
      · intro heq
        refine ⟨⟨funext fun j => ?_, funext fun j => ?_⟩,
          ⟨funext fun l => ?_, funext fun l => ?_⟩⟩ <;>
          { rw [heq]; rfl }
      · rintro ⟨⟨hα, hβ⟩, ⟨hγ, hδ⟩⟩
        ext s
        rcases s with (j | l) | (j | l)
        · exact congrFun hα j
        · exact congrFun hγ l
        · exact congrFun hβ j
        · exact congrFun hδ l
    by_cases hd : d = Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ)
    · obtain ⟨hab, hcd⟩ := hd_iff.mp hd
      have hz := Poly.zcoeff_zmono (fun l => d (Sum.inl (Sum.inr l)))
        (fun l => d (Sum.inr (Sum.inr l))) γ δ
      unfold Poly.zcoeff at hz
      simp only [eq_true hab, eq_true hd, ↓reduceIte]
      rw [MvPolynomial.coeff_C_mul, hz]
      simp only [eq_true hcd, ↓reduceIte, mul_one]
    · simp only [eq_false hd, ↓reduceIte]
      by_cases hab :
          (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0
      · have hcd : ¬((fun l => d (Sum.inl (Sum.inr l))) = γ ∧
            (fun l => d (Sum.inr (Sum.inr l))) = δ) := fun hcd => hd (hd_iff.mpr ⟨hab, hcd⟩)
        have hz := Poly.zcoeff_zmono (fun l => d (Sum.inl (Sum.inr l)))
          (fun l => d (Sum.inr (Sum.inr l))) γ δ
        unfold Poly.zcoeff at hz
        simp only [eq_true hab, ↓reduceIte]
        rw [MvPolynomial.coeff_C_mul, hz]
        simp only [eq_false hcd, ↓reduceIte, mul_zero]
      · simp only [eq_false hab, ↓reduceIte]
        exact Poly.zcoeff_zero γ δ
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hmem : Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ) ∈ f.support
  · simp [hmem, Poly.zcoeffParam, Poly.zcoeff]
  · simp only [hmem, ↓reduceIte, Poly.zcoeffParam, Poly.zcoeff]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private theorem toFn_zeroZSlicePoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.toFn (zeroZSlicePoly f) θ = Poly.toFnParam f (0, θ) := by
  classical
  have hlhs : Poly.toFn (zeroZSlicePoly f) θ =
      ∑ d ∈ f.support,
        if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
          f.coeff d * ((∏ l, θ l ^ d (Sum.inl (Sum.inr l))) *
            (∏ l, conj (θ l) ^ d (Sum.inr (Sum.inr l))))
        else 0 := by
    unfold zeroZSlicePoly Poly.toFn Poly.zeval
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hab :
        (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0
    · simp only [eq_true hab, ↓reduceIte]
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      exact Poly.zeval_mono (fun l => d (Sum.inl (Sum.inr l)))
        (fun l => d (Sum.inr (Sum.inr l))) (fun l => θ l)
    · simp only [eq_false hab, ↓reduceIte, map_zero]
  rw [hlhs]
  conv_rhs => rw [f.as_sum]
  simp only [Poly.toFnParam, Poly.zeval, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hd_idx : d = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hd : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.C (f.coeff d) * Poly.zmonoParam α β γ δ := by
    rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
  change (if α = 0 ∧ β = 0 then
      f.coeff d * ((∏ l, θ l ^ γ l) * (∏ l, conj (θ l) ^ δ l)) else 0) =
    Poly.toFnParam (MvPolynomial.monomial d (f.coeff d)) (0, θ)
  rw [hd, Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_zmonoParam]
  by_cases hab : α = 0 ∧ β = 0
  · obtain ⟨hα, hβ⟩ := hab
    simp [hα, hβ]
  · rw [ite_false hab]
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := fun h => hab ⟨hα, h⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
      have hj' : β j ≠ 0 := hj
      have hp0 : (∏ i : Fin n, conj ((0 : Cn n) i) ^ β i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj'])
      rw [hp0]; ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
      have hj' : α j ≠ 0 := hj
      have hp0 : (∏ i : Fin n, ((0 : Cn n) i) ^ α i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj'])
      rw [hp0]; ring

private theorem hasNonzeroAlpha_of_hol_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hhol : p.IsHolomorphicInZ) (h0 : ∀ θ : Cn N, Poly.toFnParam p (0, θ) = 0) :
    HasNonzeroAlpha p := by
  have hz0 : zeroZSlicePoly p = 0 := by
    refine Catlin.Cited.polyIdentity_open_zero isOpen_univ Set.univ_nonempty fun θ _ => ?_
    rw [toFn_zeroZSlicePoly, h0]
  intro α β γ δ hc
  have hβ0 : β = 0 := hhol α β γ δ hc
  subst hβ0
  intro hα0
  subst hα0
  apply hc
  rw [← zcoeff_zeroZSlicePoly, hz0, Poly.zcoeff_zero]

/-! ### Section B: Variable-dependence and substitution helpers -/

private theorem dependsOnZParam_iff_support {n N : ℕ} (S : Set (Fin n))
    (p : Poly (Fin n ⊕ Fin N)) :
    DependsOnZParam S p ↔
      ∀ d ∈ p.support, ∀ i : Fin n, i ∉ S →
        d (Sum.inl (Sum.inl i)) = 0 ∧ d (Sum.inr (Sum.inl i)) = 0 := by
  constructor
  · intro hp d hd i hi
    have hd_ne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
      ext s; rcases s with (j | l) | (j | l) <;> rfl
    have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
      rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact hp α β γ δ hc i hi
  · intro h α β γ δ hc i hi
    exact h _ (MvPolynomial.mem_support_iff.mpr hc) i hi

private theorem dependsOnZParam_C {n N : ℕ} (S : Set (Fin n)) (c : ℂ) :
    DependsOnZParam S (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  have hd0 : d = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    simp [Ne.symm hne] at hd
  subst hd0; simp

private theorem dependsOnZParam_neg {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) : DependsOnZParam S (-p) := by
  intro α β γ δ hc
  apply hp α β γ δ
  rwa [zcoeffParam_neg, neg_ne_zero] at hc

private theorem dependsOnZParam_sub {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (hq : DependsOnZParam S q) : DependsOnZParam S (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add (dependsOnZParam_neg hq)

private theorem dependsOnZParam_smul {n N : ℕ} {S : Set (Fin n)} (c : ℂ)
    {p : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParam S p) : DependsOnZParam S (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem dependsOnZParam_mul {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (hq : DependsOnZParam S q) : DependsOnZParam S (p * q) := by
  classical
  rw [dependsOnZParam_iff_support] at hp hq ⊢
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) i hi
  have hd₂ := hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) i hi
  rw [← hsum]; simp [hd₁.1, hd₁.2, hd₂.1, hd₂.2]

private theorem dependsOnZParam_pow {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (m : ℕ) : DependsOnZParam S (p ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact dependsOnZParam_C S 1
  | succ m ih => rw [pow_succ]; exact dependsOnZParam_mul ih hp

private theorem dependsOnZParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin n)} {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ a ∈ s, DependsOnZParam S (f a)) :
    DependsOnZParam S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_finset_prod {n N : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin n)} {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ a ∈ s, DependsOnZParam S (f a)) :
    DependsOnZParam S (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact dependsOnZParam_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZParam_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_conjPoly {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) : DependsOnZParam S (Poly.conjPoly p) := by
  intro α β γ δ hc i hi
  rw [zcoeffParam_conjPoly] at hc
  have hc' : Poly.zcoeffParam p β α δ γ ≠ 0 := fun h0 => hc (by simp [h0])
  obtain ⟨hβ, hα⟩ := hp β α δ γ hc' i hi
  exact ⟨hα, hβ⟩

private theorem dependsOnZParam_theta {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    DependsOnZParam S (Poly.theta l : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  change d ∈ (MvPolynomial.X (Sum.inl (Sum.inr l)) : Poly (Fin n ⊕ Fin N)).support at hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd; simp

private theorem dependsOnZParam_thetabar {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    DependsOnZParam S (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  change d ∈ (MvPolynomial.X (Sum.inr (Sum.inr l)) : Poly (Fin n ⊕ Fin N)).support at hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd; simp

private noncomputable abbrev substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
  Sum.elim
    (Sum.elim F (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
    (Sum.elim (fun i => Poly.conjPoly (F i))
      (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N)))

private noncomputable abbrev substPoly {n N : ℕ}
    (f : Poly (Fin n ⊕ Fin N)) (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.aeval (substVar F) f

private theorem substPoly_eq_sum {n N : ℕ}
    (f : Poly (Fin n ⊕ Fin N)) (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    substPoly f F =
      ∑ d ∈ f.support, MvPolynomial.aeval (substVar F) (MvPolynomial.monomial d (f.coeff d)) := by
  conv_lhs =>
    unfold substPoly
    rw [f.as_sum]
  exact map_sum (MvPolynomial.aeval (substVar F)) _ _

private theorem dependsOnZParam_substPoly {n N : ℕ} {S₀ S : Set (Fin n)}
    {f : Poly (Fin n ⊕ Fin N)} (hf : DependsOnZParam S₀ f)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ m ∈ S₀, DependsOnZParam S (F m)) :
    DependsOnZParam S (substPoly f F) := by
  classical
  have hf_supp := (dependsOnZParam_iff_support S₀ f).mp hf
  rw [substPoly_eq_sum]
  refine dependsOnZParam_finset_sum f.support fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset d Finset.Subset.rfl _ (fun _ _ => pow_zero _)]
  refine dependsOnZParam_mul (dependsOnZParam_C S _)
    (dependsOnZParam_finset_prod d.support fun s hs => ?_)
  have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rcases s with (m | l) | (m | l)
  · have hm : m ∈ S₀ := by
      by_contra hm_not
      exact hds (hf_supp d hd m hm_not).1
    exact dependsOnZParam_pow (hF m hm) (d _)
  · exact dependsOnZParam_pow (dependsOnZParam_theta S l) (d _)
  · have hm : m ∈ S₀ := by
      by_contra hm_not
      exact hds (hf_supp d hd m hm_not).2
    exact dependsOnZParam_pow (dependsOnZParam_conjPoly (hF m hm)) (d _)
  · exact dependsOnZParam_pow (dependsOnZParam_thetabar S l) (d _)

private theorem hasNonzeroBeta_substPoly {n N : ℕ}
    {f : Poly (Fin n ⊕ Fin N)} (hf : HasNonzeroBeta f)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ m : Fin n, HasNonzeroAlpha (F m)) :
    HasNonzeroBeta (substPoly f F) := by
  classical
  rw [substPoly_eq_sum]
  refine HasNonzeroBeta.sum f.support fun d hd => ?_
  have hd_ne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  let α : Fin n → ℕ := fun i => d (Sum.inl (Sum.inl i))
  let β : Fin n → ℕ := fun i => d (Sum.inr (Sum.inl i))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (i | l) | (i | l) <;> rfl
  have hc : Poly.zcoeffParam f α β γ δ ≠ 0 := by
    rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
  obtain ⟨m, hm⟩ := Function.ne_iff.mp (hf α β γ δ hc)
  have hs₀ : (Sum.inr (Sum.inl m) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) ∈ d.support :=
    Finsupp.mem_support_iff.mpr hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset d Finset.Subset.rfl _ (fun _ _ => pow_zero _),
    ← Finset.mul_prod_erase d.support _ hs₀]
  have hm_pos : 1 ≤ d (Sum.inr (Sum.inl m)) := by
    change d (Sum.inr (Sum.inl m)) ≠ 0 at hm; omega
  have hpow : substVar F (Sum.inr (Sum.inl m)) ^ d (Sum.inr (Sum.inl m)) =
      Poly.conjPoly (F m) * Poly.conjPoly (F m) ^ (d (Sum.inr (Sum.inl m)) - 1) := by
    conv_lhs => rw [show d (Sum.inr (Sum.inl m)) = (d (Sum.inr (Sum.inl m)) - 1) + 1 by omega]
    rw [pow_succ']
    rfl
  rw [hpow]
  have hconj : HasNonzeroBeta (Poly.conjPoly (F m)) :=
    (hasNonzeroBeta_conjPoly_iff (F m)).mpr (hF m)
  exact ((hconj.mul_left _).mul_left _).mul_right _

private theorem exists_KH_decomp {n N p : ℕ} (Ls : ParamWeight n)
    (Atilde : Fin p → Poly (Fin n ⊕ Fin N))
    (hmem : ∀ i : Fin p, Atilde i ∈ Ls.hclass N (1 / 2))
    (hdep : ∀ i : Fin p, DependsOnZParamFrom (p + 1) (Atilde i))
    (hbeta : ∀ i : Fin p, HasNonzeroBeta (Atilde i)) :
    ∃ K H : Fin p → Poly (Fin n ⊕ Fin N),
      ∀ i : Fin p,
        K i ∈ Ls.hclass N (1 / 2) ∧
        (K i).IsHolomorphicInZ ∧
        DependsOnZParamFrom (p + 1) (K i) ∧
        HasNonzeroAlpha (K i) ∧
        H i ∈ Ls.hclass N (1 / 2) ∧
        DependsOnZParamFrom (p + 1) (H i) ∧
        IsZMixedParam (H i) ∧
        Poly.conjPoly (K i) + H i = Atilde i := by
  classical
  let Kbar : Fin p → Poly (Fin n ⊕ Fin N) := fun i =>
    filterParam (fun α _ _ _ => α = 0) (Atilde i)
  let H : Fin p → Poly (Fin n ⊕ Fin N) := fun i =>
    filterParam (fun α _ _ _ => α ≠ 0) (Atilde i)
  let K : Fin p → Poly (Fin n ⊕ Fin N) := fun i => Poly.conjPoly (Kbar i)
  refine ⟨K, H, fun i => ?_⟩
  have hKbar_mem : Kbar i ∈ Ls.hclass N (1 / 2) :=
    filterParam_mem_hclass Ls (hmem i) _
  have hK_mem : K i ∈ Ls.hclass N (1 / 2) :=
    (monomialCalculus Ls (Kbar i) 0 (1 / 2) 0).2.1 hKbar_mem
  have hK_hol : (K i).IsHolomorphicInZ := by
    intro α β γ δ hc
    rw [zcoeffParam_conjPoly, zcoeffParam_filterParam] at hc
    by_cases hβ : β = 0
    · exact hβ
    · rw [ite_false hβ, map_zero] at hc; exact absurd rfl hc
  have hK_dep : DependsOnZParamFrom (p + 1) (K i) :=
    dependsOnZParam_conjPoly (dependsOnZParam_filterParam (hdep i) _)
  have hK_alpha : HasNonzeroAlpha (K i) := by
    intro α β γ δ hc
    rw [zcoeffParam_conjPoly, zcoeffParam_filterParam] at hc
    by_cases hβ : β = 0
    · subst hβ
      rw [ite_true rfl] at hc
      have hc' : Poly.zcoeffParam (Atilde i) 0 α δ γ ≠ 0 := by
        intro h0; simp [h0] at hc
      exact hbeta i 0 α δ γ hc'
    · rw [ite_false hβ, map_zero] at hc; exact absurd rfl hc
  have hH_mem : H i ∈ Ls.hclass N (1 / 2) :=
    filterParam_mem_hclass Ls (hmem i) _
  have hH_dep : DependsOnZParamFrom (p + 1) (H i) :=
    dependsOnZParam_filterParam (hdep i) _
  have hH_mix : IsZMixedParam (H i) := by
    intro α β γ δ hc
    rw [zcoeffParam_filterParam] at hc
    by_cases hα : α ≠ 0
    · rw [ite_true hα] at hc
      exact ⟨hα, hbeta i α β γ δ hc⟩
    · rw [ite_false hα] at hc; exact absurd rfl hc
  have hsum : Poly.conjPoly (K i) + H i = Atilde i := by
    apply Poly.ext_coeffParam
    intro α β γ δ
    have hconjK : Poly.conjPoly (K i) = Kbar i := Poly.conjPoly_conjPoly (Kbar i)
    rw [hconjK, zcoeffParam_add, zcoeffParam_filterParam, zcoeffParam_filterParam]
    by_cases hα : α = 0
    · simp [hα]
    · simp [hα]
  exact ⟨hK_mem, hK_hol, hK_dep, hK_alpha, hH_mem, hH_dep, hH_mix, hsum⟩

/-! ### Section C: Core stages `T`, `Φ₁`, `Φ₂`, `Φ₃` and Conjunct 3 -/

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

private theorem zcoeff_slice_eq_zero_zero_of_theta_indep {n N : ℕ}
    (q : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ)
    (h : ∀ γ δ : Fin N → ℕ, ¬(γ = 0 ∧ δ = 0) → Poly.zcoeffParam q α β γ δ = 0)
    (θ : Cn N) :
    Poly.zcoeff (Poly.slice q θ) α β = Poly.zcoeffParam q α β 0 0 := by
  let c₀ : ℂ := Poly.zcoeffParam q α β 0 0
  let q' : Poly (Fin n ⊕ Fin N) := q - c₀ • Poly.zmonoParam α β 0 0
  have hq'_van : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam q' α β γ δ = 0 := by
    intro γ δ
    rw [zcoeffParam_sub, zcoeffParam_smul, Poly.zcoeffParam_zmonoParam]
    by_cases h0 : γ = 0 ∧ δ = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp [c₀]
    · have hfalse : ¬(α = α ∧ β = β ∧ 0 = γ ∧ 0 = δ) := by
        rintro ⟨_, _, hγ, hδ⟩; exact h0 ⟨hγ.symm, hδ.symm⟩
      rw [ite_false hfalse, mul_zero, sub_zero]
      exact h γ δ h0
  have hslice_van : Poly.zcoeff (Poly.slice q' θ) α β = 0 := by
    by_contra hne
    obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
    exact hγδ (hq'_van γ δ)
  have hslice_eq : Poly.slice q θ =
      Poly.slice q' θ + MvPolynomial.C c₀ * Poly.zmono α β := by
    have hsub : q = q' + MvPolynomial.C c₀ * Poly.zmonoParam α β 0 0 := by
      simp [q', MvPolynomial.smul_eq_C_mul]
    conv_lhs => rw [hsub]
    rw [Poly.slice_add, Poly.slice_mul, Poly.slice_C, Poly.slice_zmonoParam]
    simp
  rw [hslice_eq]
  change Poly.zcoeff (Poly.slice q' θ) α β +
      Poly.zcoeff (MvPolynomial.C c₀ * Poly.zmono α β) α β = c₀
  rw [hslice_van, zero_add]
  change (MvPolynomial.C c₀ * Poly.zmono α β).coeff (Poly.biIdx α β) = c₀
  rw [MvPolynomial.coeff_C_mul]
  change c₀ * Poly.zcoeff (Poly.zmono α β) α β = c₀
  rw [Poly.zcoeff_zmono]
  simp

private theorem wtParam_single_zero {n N : ℕ} (Ls : ParamWeight n)
    (j : Fin n) (γ δ : Fin N → ℕ) :
    wtParam Ls.recip Ls.eps (Pi.single j 1) 0 γ δ =
      Ls.recip j + ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := by
  rw [wtParam_eq, Catlin.wt]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem zcoeff_slice_single_of_hclass {n N : ℕ} (Ls : ParamWeight n)
    {k : Fin n} {q : Poly (Fin n ⊕ Fin N)} (hq : q ∈ Ls.hclass N (Ls.recip k))
    (j : Fin n) (θ : Cn N) :
    (Ls.lam j < Ls.lam k → Poly.zcoeff (Poly.slice q θ) (Pi.single j 1) 0 = 0) ∧
    (Ls.lam j = Ls.lam k →
      Poly.zcoeff (Poly.slice q θ) (Pi.single j 1) 0 =
        Poly.zcoeffParam q (Pi.single j 1) 0 0 0) := by
  have hθ_nonneg : ∀ γ δ : Fin N → ℕ,
      ∀ l ∈ (Finset.univ : Finset (Fin N)), 0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
    fun γ δ l _ => div_nonneg (by positivity) (le_of_lt Ls.eps_pos)
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · have hrecip_lt : Ls.recip k < Ls.recip j :=
      inv_strictAnti₀ (Ls.base.pos j) hlt
    by_contra hne
    obtain ⟨γ, δ, hc⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
    have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) q).mp hq (Pi.single j 1) 0 γ δ hc
    rw [wtParam_single_zero] at hwt
    have hsum_nn := Finset.sum_nonneg (hθ_nonneg γ δ)
    linarith
  · refine zcoeff_slice_eq_zero_zero_of_theta_indep q (Pi.single j 1) 0 (fun γ δ hnot0 => ?_) θ
    by_contra hc
    have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) q).mp hq (Pi.single j 1) 0 γ δ hc
    rw [wtParam_single_zero] at hwt
    have hrecip_eq : Ls.recip j = Ls.recip k := congrArg Inv.inv heq
    have hsum0 : (∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (hθ_nonneg γ δ)).mp hsum0
    apply hnot0
    refine ⟨funext fun l => ?_, funext fun l => ?_⟩
    · have hl := (div_eq_zero_iff.mp (hall l (Finset.mem_univ l))).resolve_right (ne_of_gt Ls.eps_pos)
      have hnat : γ l + δ l = 0 := by
        have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
        exact Nat.cast_eq_zero.mp this
      simp only [Pi.zero_apply]; omega
    · have hl := (div_eq_zero_iff.mp (hall l (Finset.mem_univ l))).resolve_right (ne_of_gt Ls.eps_pos)
      have hnat : γ l + δ l = 0 := by
        have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
        exact Nat.cast_eq_zero.mp this
      simp only [Pi.zero_apply]; omega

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

private theorem core_T_mem_kmaps {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (hn : 0 < n)
    {a : ℂ} (ha_ne : a ≠ 0)
    {G : Poly (Fin n ⊕ Fin N)} (hG_mem : G ∈ Ls.hclass N 1)
    (hG_hol : G.IsHolomorphicInZ) (hG_dep : DependsOnZParamFrom 1 G)
    (hG_α : HasNonzeroAlpha G)
    {Gk : Fin n → Poly (Fin n ⊕ Fin N)} {d D : Matrix (Fin n) (Fin n) ℂ}
    (hGk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Gk k ∈ Ls.hclass N (Ls.recip k) ∧
      (Gk k).IsHolomorphicInZ ∧
      HasNonzeroAlpha (Gk k) ∧
      DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
        (Gk k - ∑ j : Fin n, d k j • Poly.zParam j))
    (hD_diag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D)
    (hD_unit : IsUnit D)
    (hD_ext : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j) :
    (fun x : Cn n × Cn N =>
      Cn.mk fun k =>
        if k.val = 0 then a * x.1 k + Poly.toFnParam G x
        else if k.val ≤ p then x.1 k
        else if k.val < v then Poly.toFnParam (Gk k) x
        else ∑ j : Fin n, D k j * x.1 j) ∈ Ls.kmaps N := by
  let T : Cn n × Cn N → Cn n := fun x =>
    Cn.mk fun k =>
      if k.val = 0 then a * x.1 k + Poly.toFnParam G x
      else if k.val ≤ p then x.1 k
      else if k.val < v then Poly.toFnParam (Gk k) x
      else ∑ j : Fin n, D k j * x.1 j
  let Tpoly : Fin n → Poly (Fin n ⊕ Fin N) := fun k =>
    if k.val = 0 then a • Poly.zParam k + G
    else if k.val ≤ p then Poly.zParam k
    else if k.val < v then Gk k
    else ∑ j : Fin n, D k j • Poly.zParam j
  have hD_lam : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → D k j = 0 :=
    fun k j hne => hD_diag k j (fun h => hne (WithTop.coe_inj.mp h))
  have hT_poly : ∀ k : Fin n,
      Tpoly k ∈ Ls.hclass N (Ls.recip k) ∧
      (Tpoly k).IsHolomorphicInZ ∧
      (fun x => T x k) = Poly.toFnParam (Tpoly k) := by
    intro k
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      have hrec : Ls.recip k = 1 := by
        rw [hk_eq]; change (Ls.lam ⟨0, hn⟩)⁻¹ = 1; rw [h1 hn, inv_one]
      dsimp only [Tpoly, T]
      rw [ite_true hk0]
      refine ⟨?_, (isHolomorphicInZ_smul a (Poly.isHolomorphicInZ_zParam k)).add hG_hol, ?_⟩
      · rw [hrec]
        exact HclassParam.add (HclassParam.smul a (hrec ▸ zParam_mem_hclass Ls k)) hG_mem
      · funext x
        simp only [hk0, ↓reduceIte, Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam]
    · by_cases hkp : k.val ≤ p
      · dsimp only [Tpoly, T]
        rw [ite_false hk0, ite_true hkp]
        refine ⟨zParam_mem_hclass Ls k, Poly.isHolomorphicInZ_zParam k, ?_⟩
        funext x; simp [hk0, hkp]
      · by_cases hkv : k.val < v
        · have hk1 : p + 1 ≤ k.val := by omega
          obtain ⟨h1', h2', _, _⟩ := hGk k hk1 hkv
          dsimp only [Tpoly, T]
          rw [ite_false hk0, ite_false hkp, ite_true hkv]
          refine ⟨h1', h2', ?_⟩
          funext x; simp [hk0, hkp, hkv]
        · dsimp only [Tpoly, T]
          rw [ite_false hk0, ite_false hkp, ite_false hkv]
          refine ⟨?_, ?_, ?_⟩
          · refine hclassParam_sum Ls (Ls.recip k) Finset.univ fun j _ => ?_
            by_cases hlam : Ls.lam j = Ls.lam k
            · have hrec : Ls.recip j = Ls.recip k := congrArg Inv.inv hlam
              rw [← hrec]
              exact HclassParam.smul (D k j) (zParam_mem_hclass Ls j)
            · rw [hD_lam k j hlam, zero_smul]
              exact zero_mem_HclassParam Ls.recip Ls.eps (Ls.recip k)
          · exact isHolomorphicInZ_sum Finset.univ fun j _ =>
              isHolomorphicInZ_smul (D k j) (Poly.isHolomorphicInZ_zParam j)
          · funext x
            change (if k.val = 0 then _ else if k.val ≤ p then _ else if k.val < v then _
              else ∑ j : Fin n, D k j * x.1 j) = _
            rw [ite_false hk0, ite_false hkp, ite_false hkv, toFnParam_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [toFnParam_smul, Poly.toFnParam_zParam]
  refine ⟨fun k => ⟨Tpoly k, (hT_poly k).1, (hT_poly k).2.1, (hT_poly k).2.2⟩, ?_, ?_⟩
  · intro θ
    apply Cn.ext
    intro k
    dsimp only [T]
    by_cases hk0 : k.val = 0
    · simp [hk0, toFnParam_zero_of_hasNonzeroAlpha hG_α θ]
    · by_cases hkp : k.val ≤ p
      · simp [hk0, hkp]
      · by_cases hkv : k.val < v
        · have hα := (hGk k (by omega) hkv).2.2.1
          simp [hk0, hkp, hkv, toFnParam_zero_of_hasNonzeroAlpha hα θ]
        · simp [hk0, hkp, hkv]
  · intro θ
    let C_T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j =>
      if k.val = 0 then (if j.val = 0 then a else 0)
      else if k.val ≤ p then (if k = j then 1 else 0)
      else D k j
    have hJ_bt : (holJacMatrix (paramSlice T θ) 0).BlockTriangular Ls.lam := by
      intro k j hlt
      rw [holJacMatrix_of_poly (fun m => (hT_poly m).2.2) θ k j]
      exact (zcoeff_slice_single_of_hclass Ls (hT_poly k).1 j θ).1 hlt
    have hCT_bd : ∀ ⦃k j : Fin n⦄, Ls.lam k ≠ Ls.lam j → C_T k j = 0 := by
      intro k j hne
      dsimp only [C_T, Matrix.of_apply]
      by_cases hk0 : k.val = 0
      · rw [ite_true hk0]
        have hj0 : j.val ≠ 0 := fun hj0 => hne (by
          have hkj : k = j := Fin.ext (hk0.trans hj0.symm)
          rw [hkj])
        exact ite_false hj0 _ _
      · rw [ite_false hk0]
        by_cases hkp : k.val ≤ p
        · rw [ite_true hkp]
          have hkj : k ≠ j := fun h => hne (h ▸ rfl)
          exact ite_false hkj _ _
        · rw [ite_false hkp]
          exact hD_lam k j hne.symm
    have hJ_diag : ∀ ⦃k j : Fin n⦄, Ls.lam k = Ls.lam j →
        holJacMatrix (paramSlice T θ) 0 k j = C_T k j := by
      intro k j hlam
      rw [holJacMatrix_of_poly (fun m => (hT_poly m).2.2) θ k j,
        (zcoeff_slice_single_of_hclass Ls (hT_poly k).1 j θ).2 hlam.symm]
      dsimp only [Tpoly, C_T, Matrix.of_apply]
      by_cases hk0 : k.val = 0
      · have hj0 : j.val = 0 := by
          have hk1' : Ls.lam k = 1 := (lam_eq_one_iff Ls h1 hp h3 hn k).mpr hk0
          exact (lam_eq_one_iff Ls h1 hp h3 hn j).mp (hlam.symm.trans hk1')
        have hkj : k = j := Fin.ext (hk0.trans hj0.symm)
        subst hkj
        rw [ite_true hk0, ite_true hk0, ite_true hk0,
          zcoeffParam_add, zcoeffParam_smul, zcoeffParam_zParam]
        have hG0 : Poly.zcoeffParam G (Pi.single k 1) 0 0 0 = 0 := by
          by_contra hc
          have hk_not : k ∉ {m : Fin n | 1 ≤ m.val} := by change ¬(1 ≤ k.val); omega
          have h0 := (hG_dep (Pi.single k 1) 0 0 0 hc k hk_not).1
          simp at h0
        simp [hG0]
      · rw [ite_false hk0, ite_false hk0]
        by_cases hkp : k.val ≤ p
        · rw [ite_true hkp, ite_true hkp, zcoeffParam_zParam]
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [pi_single_one_ne (Ne.symm hkj), hkj]
        · rw [ite_false hkp, ite_false hkp]
          by_cases hkv : k.val < v
          · rw [ite_true hkv]
            have hk1 : p + 1 ≤ k.val := by omega
            have hdep_lin := (hGk k hk1 hkv).2.2.2
            have hsub0 : Poly.zcoeffParam
                (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) (Pi.single j 1) 0 0 0 = 0 := by
              by_contra hc
              have hj_not : j ∉ {m : Fin n | Ls.lam k < Ls.lam m} := by
                change ¬(Ls.lam k < Ls.lam j); linarith
              have h0 := (hdep_lin (Pi.single j 1) 0 0 0 hc j hj_not).1
              simp at h0
            rw [zcoeffParam_sub, sub_eq_zero] at hsub0
            rw [hsub0, zcoeffParam_sum]
            have hsum_d : (∑ m : Fin n, Poly.zcoeffParam
                (d k m • (Poly.zParam m : Poly (Fin n ⊕ Fin N)))
                (Pi.single j 1) 0 0 0) = d k j := by
              rw [Finset.sum_eq_single j]
              · rw [zcoeffParam_smul, zcoeffParam_zParam]; simp
              · intro m _ hmj
                rw [zcoeffParam_smul, zcoeffParam_zParam]
                simp [pi_single_one_ne hmj.symm]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [hsum_d, hD_ext k hk1 hkv j]
          · rw [ite_false hkv, zcoeffParam_sum]
            rw [Finset.sum_eq_single j]
            · rw [zcoeffParam_smul, zcoeffParam_zParam]; simp
            · intro m _ hmj
              rw [zcoeffParam_smul, zcoeffParam_zParam]
              simp [pi_single_one_ne hmj.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Catlin.Cited.det_eq_of_blockTriangular_blockDiag hJ_bt hCT_bd hJ_diag]
    have hCT_bt : C_T.BlockTriangular Ls.lam :=
      Catlin.Cited.blockTriangular_of_blockDiag hCT_bd
    have hD_bt : D.BlockTriangular Ls.lam :=
      Catlin.Cited.blockTriangular_of_blockDiag (fun k j hne => hD_lam k j hne.symm)
    have hCT_unit : IsUnit C_T := by
      rw [Catlin.Cited.isUnit_of_blockTriangular_iff hCT_bt]
      intro μ hμ_mem
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hμ_mem
      by_cases hk₀0 : k₀.val = 0
      · have hμ1 : Ls.lam k₀ = 1 := (lam_eq_one_iff Ls h1 hp h3 hn k₀).mpr hk₀0
        have hblk : C_T.toSquareBlock Ls.lam (Ls.lam k₀) =
            a • (1 : Matrix {i : Fin n // Ls.lam i = Ls.lam k₀}
              {i : Fin n // Ls.lam i = Ls.lam k₀} ℂ) := by
          ext x y
          have hx0 : x.1.val = 0 := (lam_eq_one_iff Ls h1 hp h3 hn x.1).mp (x.2.trans hμ1)
          have hy0 : y.1.val = 0 := (lam_eq_one_iff Ls h1 hp h3 hn y.1).mp (y.2.trans hμ1)
          have hxy : x = y := Subtype.ext (Fin.ext (hx0.trans hy0.symm))
          subst hxy
          simp [Matrix.toSquareBlock_def, C_T, hx0]
        rw [hblk]
        exact ⟨⟨a • 1, a⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha_ne, one_mul, one_smul],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha_ne, one_mul, one_smul]⟩, rfl⟩
      · by_cases hk₀p : k₀.val ≤ p
        · have hμ2 : Ls.lam k₀ = 2 := hp k₀ (by omega) hk₀p
          have hblk : C_T.toSquareBlock Ls.lam (Ls.lam k₀) = 1 := by
            ext x y
            have hx := (lam_eq_two_iff Ls h1 hp h3 hn x.1).mp (x.2.trans hμ2)
            have hx0 : x.1.val ≠ 0 := by omega
            simp [Matrix.toSquareBlock_def, C_T, hx0, hx.2, Matrix.one_apply, Subtype.ext_iff]
          rw [hblk]
          exact isUnit_one
        · have h2lt : 2 < Ls.lam k₀ := by linarith [h3 k₀ (by omega)]
          have hblk : C_T.toSquareBlock Ls.lam (Ls.lam k₀) =
              D.toSquareBlock Ls.lam (Ls.lam k₀) := by
            ext x y
            have hx : p + 1 ≤ x.1.val :=
              (two_lt_lam_iff Ls h1 hp h3 hn x.1).mp (x.2.symm ▸ h2lt)
            have hx0 : x.1.val ≠ 0 := by omega
            have hxp : ¬(x.1.val ≤ p) := by omega
            simp [Matrix.toSquareBlock_def, C_T, hx0, hxp]
          rw [hblk]
          exact (Catlin.Cited.isUnit_of_blockTriangular_iff hD_bt).mp hD_unit (Ls.lam k₀) hμ_mem
    exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det C_T).mp hCT_unit)

private theorem sum_mid_fin_eq {α : Type*} [AddCommMonoid α] {n p : ℕ} (hpn : p + 1 ≤ n)
    (F : Fin n → α) (g : Fin p → α)
    (hvan : ∀ m : Fin n, ¬(1 ≤ m.val ∧ m.val ≤ p) → F m = 0)
    (heq : ∀ j : Fin p, F ⟨j.val + 1, by omega⟩ = g j) :
    (∑ m : Fin n, F m) = ∑ j : Fin p, g j := by
  classical
  let emb : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h => by
    apply Fin.ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
  have hsub : (∑ m : Fin n, F m) = ∑ m ∈ Finset.univ.image emb, F m := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not => ?_
    refine hvan m fun hm => hm_not ?_
    exact Finset.mem_image.mpr ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp [emb]; omega)⟩
  rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h => hemb_inj h)]
  exact Finset.sum_congr rfl fun j _ => heq j

private def midBlockExt {n p : ℕ} (X : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k m =>
    if hk : 1 ≤ k.val ∧ k.val ≤ p then
      if hm : 1 ≤ m.val ∧ m.val ≤ p then
        X ⟨k.val - 1, by omega⟩ ⟨m.val - 1, by omega⟩
      else 0
    else if k = m then 1 else 0

private theorem midBlockExt_one {n p : ℕ} :
    midBlockExt (1 : Matrix (Fin p) (Fin p) ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k m
  dsimp only [midBlockExt, Matrix.of_apply, Matrix.one_apply]
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · rw [dite_true hk]
    by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
    · rw [dite_true hm]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (⟨k.val - 1, by omega⟩ : Fin p) ≠ ⟨m.val - 1, by omega⟩ := by
          intro h; apply hkm; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne, hkm]
    · rw [dite_false hm]
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      simp [hkm]
  · rw [dite_false hk]

private theorem midBlockExt_mul {n p : ℕ} (hpn : p + 1 ≤ n)
    (X Y : Matrix (Fin p) (Fin p) ℂ) :
    midBlockExt (n := n) X * midBlockExt (n := n) Y = midBlockExt (n := n) (X * Y) := by
  ext k l
  rw [Matrix.mul_apply]
  dsimp only [midBlockExt, Matrix.of_apply]
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · rw [dite_true hk]
    simp_rw [dite_true hk]
    by_cases hl : 1 ≤ l.val ∧ l.val ≤ p
    · rw [dite_true hl, Matrix.mul_apply]
      refine sum_mid_fin_eq hpn _ _ (fun m hm => by rw [dite_false hm, zero_mul]) (fun j => ?_)
      have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ p := by omega
      rw [dite_true hj, dite_true hj, dite_true hl]
      rfl
    · rw [dite_false hl]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
      · rw [dite_true hm, dite_true hm, dite_false hl, mul_zero]
      · rw [dite_false hm, zero_mul]
  · rw [dite_false hk]
    simp_rw [dite_false hk]
    rw [Finset.sum_eq_single k]
    · rw [ite_true rfl, one_mul, dite_false hk]
    · intro m _ hmk
      rw [ite_false (Ne.symm hmk), zero_mul]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'

private theorem core_Phi2_mem_kmaps {n N p : ℕ} (Ls : ParamWeight n)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (hpn : p + 1 ≤ n)
    {T : Cn n × Cn N → Cn n} (hT_mem : T ∈ Ls.kmaps N)
    {B : Matrix (Fin p) (Fin p) ℂ} (hB_unit : IsUnit B) :
    (fun x : Cn n × Cn N =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          ∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j * x.1 ⟨j.val + 1, by omega⟩
        else x.1 k) ∈ Ls.kmaps N := by
  have hBext_unit : IsUnit (midBlockExt (n := n) B) := by
    rcases hB_unit with ⟨u, rfl⟩
    exact ⟨⟨midBlockExt u.val, midBlockExt u.inv,
      by rw [midBlockExt_mul hpn, u.val_inv, midBlockExt_one],
      by rw [midBlockExt_mul hpn, u.inv_val, midBlockExt_one]⟩, rfl⟩
  have hBext_diag : ∀ k m : Fin n, Ls.recip m ≠ Ls.recip k →
      midBlockExt (n := n) B k m = 0 := by
    intro k m hne
    dsimp only [midBlockExt, Matrix.of_apply]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · rw [dite_true hk]
      by_cases hm : 1 ≤ m.val ∧ m.val ≤ p
      · exfalso
        apply hne
        change (Ls.lam m)⁻¹ = (Ls.lam k)⁻¹
        rw [hp m hm.1 hm.2, hp k hk.1 hk.2]
      · exact dite_false hm _ _
    · rw [dite_false hk]
      have hkm : k ≠ m := fun h => hne (h ▸ rfl)
      exact ite_false hkm _ _
  have hpsi : psiMap (midBlockExt (n := n) B) ∈ Ls.base.kmaps :=
    psiMap_mem_Kmaps hBext_unit hBext_diag
  have hmem := (KmapStructure Ls hT_mem).2.2 (psiMap (midBlockExt (n := n) B)) hpsi
  convert hmem using 1
  funext x
  apply Cn.ext
  intro k
  rw [psiMap_apply]
  dsimp only [midBlockExt, Matrix.of_apply]
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · rw [dite_true hk]
    simp_rw [dite_true hk]
    symm
    refine sum_mid_fin_eq hpn _ _ (fun m hm => by rw [dite_false hm, zero_mul]) (fun j => ?_)
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ p := by omega
    rw [dite_true hj]
    rfl
  · rw [dite_false hk]
    simp_rw [dite_false hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; rw [ite_false (Ne.symm hmk), zero_mul]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'

private theorem core_Phi3_mem_kmaps {n N p : ℕ} (Ls : ParamWeight n)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    {K : Fin p → Poly (Fin n ⊕ Fin N)}
    (hK : ∀ i : Fin p,
      K i ∈ Ls.hclass N (1 / 2) ∧
      (K i).IsHolomorphicInZ ∧
      DependsOnZParamFrom (p + 1) (K i) ∧
      HasNonzeroAlpha (K i)) :
    (fun x : Cn n × Cn N =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
        else x.1 k) ∈ Ls.kmaps N := by
  let Φ₃ : Cn n × Cn N → Cn n := fun x =>
    Cn.mk fun k =>
      if hk : 1 ≤ k.val ∧ k.val ≤ p then
        x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
      else x.1 k
  let τ : Fin n → Poly (Fin n ⊕ Fin N) := fun k =>
    if hk : 1 ≤ k.val ∧ k.val ≤ p then -K ⟨k.val - 1, by omega⟩ else 0
  have hτ_dep : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k) := by
    intro k
    dsimp only [τ]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · rw [dite_true hk]
      refine (dependsOnZParam_neg (hK ⟨k.val - 1, by omega⟩).2.2.1).mono ?_
      intro m hm
      change p + 1 ≤ m.val at hm
      change k.val + 1 ≤ m.val
      omega
    · rw [dite_false hk]
      exact dependsOnZParam_zero _
  have hΦ₃_eq : ∀ (z : Cn n) (θ : Cn N) (k : Fin n),
      Φ₃ (z, θ) k = z k + Poly.toFnParam (τ k) (z, θ) := by
    intro z θ k
    dsimp only [Φ₃, τ]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · rw [dite_true hk, dite_true hk, toFnParam_neg, ← sub_eq_add_neg]
    · rw [dite_false hk, dite_false hk]
      simp
  refine ⟨fun k => ?_, ?_, ?_⟩
  · by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · let idx : Fin p := ⟨k.val - 1, by omega⟩
      have hrec : Ls.recip k = 1 / 2 := by
        change (Ls.lam k)⁻¹ = 1 / 2
        rw [hp k hk.1 hk.2]; norm_num
      refine ⟨Poly.zParam k - K idx, ?_,
        isHolomorphicInZ_sub (Poly.isHolomorphicInZ_zParam k) (hK idx).2.1, ?_⟩
      · rw [hrec]
        exact hclassParam_sub (hrec ▸ zParam_mem_hclass Ls k) (hK idx).1
      · funext x
        change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
          x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x else x.1 k) = _
        rw [dite_true hk, toFnParam_sub, Poly.toFnParam_zParam]
    · refine ⟨Poly.zParam k, zParam_mem_hclass Ls k, Poly.isHolomorphicInZ_zParam k, ?_⟩
      funext x
      dsimp only [Φ₃]
      simp [hk]
  · intro θ
    apply Cn.ext
    intro k
    dsimp only [Φ₃]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · simp [hk, toFnParam_zero_of_hasNonzeroAlpha (hK ⟨k.val - 1, by omega⟩).2.2.2 θ]
    · simp [hk]
  · intro θ
    rw [det_holJacMatrix_eq_one_of_unitriangular hτ_dep hΦ₃_eq θ]
    exact one_ne_zero

private theorem core_construction {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (a : ℂ) (G M M₀ : Poly (Fin n ⊕ Fin N))
    (C : Matrix (Fin p) (Fin p) ℂ)
    (A : Fin p → Poly (Fin n ⊕ Fin N))
    (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
    (d D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin p) (Fin p) ℂ)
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
    (hB_cong : B.transpose * C * B.map conj = 1) :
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
    T ∈ Ls.kmaps N ∧ Φ₁ ∈ Ls.kmaps N ∧ Φ₂ ∈ Ls.kmaps N ∧
    ∃ K H : Fin p → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin p,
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
                  (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ)) ∧
      let Φ₃ : Cn n × Cn N → Cn n := fun x =>
        Cn.mk fun k =>
          if hk : 1 ≤ k.val ∧ k.val ≤ p then
            x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
          else x.1 k
      Φ₃ ∈ Ls.kmaps N ∧
      (kmapComp Φ₁ (kmapComp Φ₂ Φ₃) ∈ Ls.kmaps N ∧
        ∃ (F' : ParamFamily n N p v) (f : Fin n → Poly (Fin n ⊕ Fin N)),
          F'.toParamData = F.toParamData.pullback (kmapComp Φ₁ (kmapComp Φ₂ Φ₃)) ∧
          F' ∈ Ls.homogFamily N p v ∧
          (∀ i : Fin n, i.val < v → IsZMixedParam (f i)) ∧
          (∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i)) ∧
          (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
            DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
            ∀ (w : Cn n) (θ : Cn N),
              cplx (F'.r k) (w, θ) =
                ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ)) ∧
          (∀ (w : Cn n) (θ : Cn N),
            cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
              ((2 * (w ⟨0, F'.hn⟩).re +
                ∑ j : Fin p,
                  ‖w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
              Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
              ∑ j : Fin p,
                ((2 * (w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
                  Poly.toFnParam
                    (f ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩) (w, θ)).re : ℝ) : ℂ))) := by
  classical
  intro T Φ₁ Φ₂
  have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  -- Step 2: T ∈ Ls.kmaps N
  have step2_T : T ∈ Ls.kmaps N :=
    core_T_mem_kmaps Ls h1 hp h3 F.hn ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
      (fun k hk1 hkv =>
        let h := hc.2 k hk1 hkv
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
      hD_diag hD_unit hD_ext
  -- Step 3: Φ₁ = kmapInv T ∈ Ls.kmaps N and coordinate structure of Φ₁
  obtain ⟨Ψ₁, hΨ₁_mem, hTΨ₁, hΨ₁T, _, hΨ₁_eq, _⟩ := KmapInv Ls step2_T
  have hΦ₁_mem : Φ₁ ∈ Ls.kmaps N := by dsimp only [Φ₁]; rwa [← hΨ₁_eq]
  have hTΦ₁ : ∀ (w : Cn n) (θ : Cn N), T (Φ₁ (w, θ), θ) = w := by
    dsimp only [Φ₁]; rwa [← hΨ₁_eq]
  obtain ⟨P₁, _, _, _, hP₁_prop, _, hP₁_dep, _, _, _, _, hP₁_gt⟩ := (KmapStructure Ls hΦ₁_mem).1
  have hP₁_hclass : ∀ m : Fin n, P₁ m ∈ Ls.hclass N (Ls.recip m) := fun m => (hP₁_prop m).1
  have hP₁_hol : ∀ m : Fin n, (P₁ m).IsHolomorphicInZ := fun m => (hP₁_prop m).2.1
  have hP₁_fn : ∀ m : Fin n, (fun x => Φ₁ x m) = Poly.toFnParam (P₁ m) := fun m => (hP₁_prop m).2.2.1
  have hP₁_zero : ∀ (m : Fin n) (θ : Cn N), Poly.toFnParam (P₁ m) (0, θ) = 0 := by
    intro m θ
    rw [← congrFun (hP₁_fn m) (0, θ), hΦ₁_mem.2.1 θ]
    rfl
  have hP₁_alpha : ∀ m : Fin n, HasNonzeroAlpha (P₁ m) :=
    fun m => hasNonzeroAlpha_of_hol_zero (hP₁_hol m) (hP₁_zero m)
  have hP₁_mk_eq : ∀ (w : Cn n) (θ : Cn N),
      Cn.mk (fun m => Poly.toFnParam (P₁ m) (w, θ)) = Φ₁ (w, θ) := by
    intro w θ
    apply Cn.ext; intro m
    exact (congrFun (hP₁_fn m) (w, θ)).symm
  have hP₁_dep_pp : ∀ m : Fin n, p + 1 ≤ m.val → DependsOnZParamFrom (p + 1) (P₁ m) := by
    intro m hm
    have h2lt : (2 : ℝ) < Ls.lam m := by linarith [h3 m hm]
    refine (hP₁_gt 2 (by norm_num) m h2lt).mono ?_
    intro j hj
    exact (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp hj
  have hΦ₁_mid : ∀ (w : Cn n) (θ : Cn N) (j : Fin p), Φ₁ (w, θ) (idxP j) = w (idxP j) := by
    intro w θ j
    have hj := congrArg (fun z : Cn n => z (idxP j)) (hTΦ₁ w θ)
    have hj0 : (idxP j).val ≠ 0 := by dsimp [idxP]; omega
    have hjp : (idxP j).val ≤ p := by dsimp [idxP]; omega
    dsimp only [T] at hj
    simpa [hj0, hjp] using hj
  have hΦ₁_pp_proj : ∀ (w : Cn n) (θ : Cn N) (m : Fin n), p + 1 ≤ m.val →
      Φ₁ (w, θ) m = Φ₁ (projCoords {q : Fin n | p + 1 ≤ q.val} w, θ) m := by
    intro w θ m hm
    rw [congrFun (hP₁_fn m) (w, θ), congrFun (hP₁_fn m) (projCoords _ w, θ),
      (hP₁_dep_pp m hm).toFnParam_projCoords w θ]
  -- Step 4: Pullback of r_k and r_1 along Φ₁
  have step4_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ∀ (w : Cn n) (θ : Cn N),
        cplx (F.r k) (Φ₁ (w, θ), θ) =
          ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (Mk k) (Φ₁ (w, θ), θ) := by
    intro k hk1 hkv w θ
    have hrk := (hc.2 k hk1 hkv).2.2.2.2.2.2.2.2.2
    rw [congrFun hrk (Φ₁ (w, θ), θ), Poly.toFnParam_add, Poly.toFnParam_add, Poly.toFnParam_conjPoly]
    have hTk : Poly.toFnParam (Gk k) (Φ₁ (w, θ), θ) = w k := by
      have hk := congrArg (fun z : Cn n => z k) (hTΦ₁ w θ)
      have hk0 : k.val ≠ 0 := by omega
      have hkp : ¬(k.val ≤ p) := by omega
      dsimp only [T] at hk
      simpa [hk0, hkp, hkv] using hk
    rw [hTk, add_conj_eq_two_re]
  have step4_r1 : ∀ (w : Cn n) (θ : Cn N),
      cplx (F.r i₀) (Φ₁ (w, θ), θ) =
        ((2 * (w i₀).re : ℝ) : ℂ) + Poly.toFnParam M (Φ₁ (w, θ), θ) := by
    intro w θ
    have hr1 := ha.2.2.2.2.2.2.2.2.2
    rw [congrFun hr1 (Φ₁ (w, θ), θ), Poly.toFnParam_add, Poly.toFnParam_add, Poly.toFnParam_conjPoly]
    have hT0 : Poly.toFnParam (a • Poly.zParam i₀ + G) (Φ₁ (w, θ), θ) = w i₀ := by
      have h0 := congrArg (fun z : Cn n => z i₀) (hTΦ₁ w θ)
      have hi₀0 : i₀.val = 0 := rfl
      dsimp only [T] at h0
      rw [ite_true hi₀0] at h0
      rw [Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam]
      exact h0
    rw [hT0, add_conj_eq_two_re]
  -- Step 5: f_k := Mk k ∘ Φ₁ for p + 1 ≤ k.val < v
  let fk_sub : Fin n → Poly (Fin n ⊕ Fin N) := fun k => substPoly (Mk k) P₁
  have step5 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      IsZMixedParam (fk_sub k) ∧
      DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (fk_sub k) ∧
      ∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (fk_sub k) (w, θ) = Poly.toFnParam (Mk k) (Φ₁ (w, θ), θ) := by
    intro k hk1 hkv
    have hMk := hc.2 k hk1 hkv
    obtain ⟨heval, _, hpres⟩ := (subst Ls hMk.2.2.2.1).1 P₁ hP₁_hclass
    have hmix : IsZMixedParam (fk_sub k) :=
      (hpres (fun i => ⟨hP₁_hol i, hP₁_zero i⟩)).1 hMk.2.2.2.2.1
    have hdep : DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (fk_sub k) := by
      refine dependsOnZParam_substPoly hMk.2.2.2.2.2.2.2.1 fun m hm => ?_
      refine (hP₁_dep m).2.1.mono fun j hj => ?_
      exact lt_of_lt_of_le (show Ls.lam k < Ls.lam m from hm) (show Ls.lam m ≤ Ls.lam j from hj)
    refine ⟨hmix, hdep, fun w θ => ?_⟩
    exact (heval w θ).trans (by rw [hP₁_mk_eq])
  -- Step 6: Φ₂ ∈ Ls.kmaps N and substituted polynomials M₀_sub, A_sub, Atilde
  have step6_Phi2 : Φ₂ ∈ Ls.kmaps N :=
    core_Phi2_mem_kmaps Ls hp hpn step2_T hB_unit
  let M₀_sub : Poly (Fin n ⊕ Fin N) := substPoly M₀ P₁
  have hM₀_sub_eval_raw : ∀ (w : Cn n) (θ : Cn N),
      Poly.toFnParam M₀_sub (w, θ) = Poly.toFnParam M₀ (Φ₁ (w, θ), θ) := by
    obtain ⟨heval, _, _⟩ := (subst Ls hb.2.1).1 P₁ hP₁_hclass
    intro w θ; exact (heval w θ).trans (by rw [hP₁_mk_eq])
  have hM₀_sub_mix : IsZMixedParam M₀_sub := by
    obtain ⟨_, _, hpres⟩ := (subst Ls hb.2.1).1 P₁ hP₁_hclass
    exact (hpres (fun i => ⟨hP₁_hol i, hP₁_zero i⟩)).1 hb.2.2.2.1
  have hM₀_sub_dep : DependsOnZParamFrom (p + 1) M₀_sub :=
    dependsOnZParam_substPoly hb.2.2.1 (fun m hm => hP₁_dep_pp m hm)
  let A_sub : Fin p → Poly (Fin n ⊕ Fin N) := fun j => substPoly (A j) P₁
  have hA_sub_prop : ∀ j : Fin p,
      A_sub j ∈ Ls.hclass N (1 / 2) ∧
      DependsOnZParamFrom (p + 1) (A_sub j) ∧
      HasNonzeroBeta (A_sub j) ∧
      ∀ (u : Cn n) (θ : Cn N),
        Poly.toFnParam (A_sub j) (u, θ) =
          Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) := by
    intro j
    have hAj := hb.2.2.2.2.2.1 j
    obtain ⟨heval, hmem_sub, _⟩ := (subst Ls hAj.1).1 P₁ hP₁_hclass
    have hdep_sub : DependsOnZParamFrom (p + 1) (A_sub j) :=
      dependsOnZParam_substPoly hAj.2.1 (fun m hm => hP₁_dep_pp m hm)
    have hAj_beta : HasNonzeroBeta (A j) := by
      intro α β γ δ hc
      obtain ⟨k, _, hβk⟩ := hAj.2.2 α β γ δ hc
      intro hβ0; exact hβk (congrFun hβ0 k)
    have hbeta_sub : HasNonzeroBeta (A_sub j) :=
      hasNonzeroBeta_substPoly hAj_beta hP₁_alpha
    refine ⟨hmem_sub, hdep_sub, hbeta_sub, fun u θ => ?_⟩
    rw [← hdep_sub.toFnParam_projCoords u θ, heval, hP₁_mk_eq]
  have hA_eval_proj : ∀ (j : Fin p) (w : Cn n) (θ : Cn N),
      Poly.toFnParam (A j) (Φ₁ (w, θ), θ) =
        Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} w, θ), θ) := by
    intro j w θ
    have hAj_dep := (hb.2.2.2.2.2.1 j).2.1
    rw [← hAj_dep.toFnParam_projCoords (Φ₁ (w, θ)) θ,
      ← hAj_dep.toFnParam_projCoords (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} w, θ)) θ]
    have hproj_eq : projCoords {m : Fin n | p + 1 ≤ m.val} (Φ₁ (w, θ)) =
        projCoords {m : Fin n | p + 1 ≤ m.val} (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} w, θ)) := by
      apply Cn.ext; intro m
      rw [projCoords_apply, projCoords_apply]
      by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
      · rw [ite_true hm, ite_true hm]
        exact hΦ₁_pp_proj w θ m hm
      · rw [ite_false hm, ite_false hm]
    rw [hproj_eq]
  let Atilde : Fin p → Poly (Fin n ⊕ Fin N) := fun i => ∑ j : Fin p, B j i • A_sub j
  have hAtilde_mem : ∀ i : Fin p, Atilde i ∈ Ls.hclass N (1 / 2) := fun i =>
    hclassParam_sum Ls (1 / 2) Finset.univ fun j _ =>
      HclassParam.smul (B j i) (hA_sub_prop j).1
  have hAtilde_dep : ∀ i : Fin p, DependsOnZParamFrom (p + 1) (Atilde i) := fun i =>
    dependsOnZParam_finset_sum Finset.univ fun j _ =>
      dependsOnZParam_smul (B j i) (hA_sub_prop j).2.1
  have hAtilde_beta : ∀ i : Fin p, HasNonzeroBeta (Atilde i) := fun i =>
    HasNonzeroBeta.sum Finset.univ fun j _ =>
      (hA_sub_prop j).2.2.1.smul (B j i)
  -- Step 7: Decompose Atilde i = conjPoly (K i) + H i and construct Φ₃ ∈ Ls.kmaps N
  obtain ⟨K, H, hKH⟩ := exists_KH_decomp Ls Atilde hAtilde_mem hAtilde_dep hAtilde_beta
  let Φ₃ : Cn n × Cn N → Cn n := fun x =>
    Cn.mk fun k =>
      if hk : 1 ≤ k.val ∧ k.val ≤ p then
        x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
      else x.1 k
  have step7_Phi3 : Φ₃ ∈ Ls.kmaps N :=
    core_Phi3_mem_kmaps Ls hp (fun i =>
      let h := hKH i
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hKH_eval : ∀ (i : Fin p) (u : Cn n) (θ : Cn N),
      Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
        ∑ j : Fin p,
          B j i *
            Poly.toFnParam (A j)
              (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) := by
    intro i u θ
    rw [(hKH i).2.2.2.2.2.2.2, toFnParam_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toFnParam_smul, (hA_sub_prop j).2.2.2 u θ]
  -- Steps 8–10: Compose Φ := Φ₁ ∘ Φ₂ ∘ Φ₃, pullback family F', and remainders f
  let Φ : Cn n × Cn N → Cn n := kmapComp Φ₁ (kmapComp Φ₂ Φ₃)
  have step10_Phi : Φ ∈ Ls.kmaps N :=
    KmapComp Ls hΦ₁_mem (KmapComp Ls step6_Phi2 step7_Phi3)
  obtain ⟨F', hF'_data, hF'_hom, _⟩ := lem66 Ls h1 hp hF step10_Phi
  let f : Fin n → Poly (Fin n ⊕ Fin N) := fun i =>
    if i.val = 0 then
      M₀_sub - (∑ j : Fin p, K j * Poly.conjPoly (K j)) -
        (∑ j : Fin p, (K j * H j + Poly.conjPoly (K j) * Poly.conjPoly (H j)))
    else if hi : 1 ≤ i.val ∧ i.val ≤ p then
      H ⟨i.val - 1, by omega⟩
    else if i.val < v then
      fk_sub i
    else 0
  have step9_mix : ∀ i : Fin n, i.val < v → IsZMixedParam (f i) := by
    intro i hiv
    dsimp only [f]
    by_cases hi0 : i.val = 0
    · rw [ite_true hi0]
      refine isZMixedParam_sub (isZMixedParam_sub hM₀_sub_mix ?_) ?_
      · refine isZMixedParam_sum Finset.univ fun j _ => ?_
        have hKj_alpha := (hKH j).2.2.2.1
        exact isZMixedParam_mul_of_alpha_beta hKj_alpha
          ((hasNonzeroBeta_conjPoly_iff (K j)).mpr hKj_alpha)
      · refine isZMixedParam_sum Finset.univ fun j _ => ?_
        have hHj_mix := (hKH j).2.2.2.2.2.2.1
        have hKH_mix : IsZMixedParam (K j * H j) := isZMixedParam_mul_right (K j) hHj_mix
        rw [← conjPoly_mul_param (K j) (H j)]
        exact hKH_mix.add (isZMixedParam_conjPoly hKH_mix)
    · rw [ite_false hi0]
      by_cases hip : 1 ≤ i.val ∧ i.val ≤ p
      · rw [dite_true hip]
        exact (hKH ⟨i.val - 1, by omega⟩).2.2.2.2.2.2.1
      · rw [dite_false hip, ite_true hiv]
        exact (step5 i (by omega) hiv).1
  have step9_dep : ∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i) := by
    intro i hip
    dsimp only [f]
    by_cases hi0 : i.val = 0
    · rw [ite_true hi0]
      refine dependsOnZParam_sub (dependsOnZParam_sub hM₀_sub_dep ?_) ?_
      · refine dependsOnZParam_finset_sum Finset.univ fun j _ => ?_
        have hKj_dep := (hKH j).2.2.1
        exact dependsOnZParam_mul hKj_dep (dependsOnZParam_conjPoly hKj_dep)
      · refine dependsOnZParam_finset_sum Finset.univ fun j _ => ?_
        have hKj_dep := (hKH j).2.2.1
        have hHj_dep := (hKH j).2.2.2.2.2.1
        exact (dependsOnZParam_mul hKj_dep hHj_dep).add
          (dependsOnZParam_mul (dependsOnZParam_conjPoly hKj_dep)
            (dependsOnZParam_conjPoly hHj_dep))
    · have hip' : 1 ≤ i.val ∧ i.val ≤ p := ⟨by omega, hip⟩
      rw [ite_false hi0, dite_true hip']
      exact (hKH ⟨i.val - 1, by omega⟩).2.2.2.2.2.1
  have hΦ₂₃_pp : ∀ (w : Cn n) (θ : Cn N) (m : Fin n), p + 1 ≤ m.val →
      kmapComp Φ₂ Φ₃ (w, θ) m = w m := by
    intro w θ m hm
    have hnot : ¬(1 ≤ m.val ∧ m.val ≤ p) := by omega
    dsimp only [kmapComp, Φ₂, Φ₃]
    simp [hnot]
  have hproj_Φ₂₃ : ∀ (w : Cn n) (θ : Cn N),
      projCoords {m : Fin n | p + 1 ≤ m.val} (kmapComp Φ₂ Φ₃ (w, θ)) =
        projCoords {m : Fin n | p + 1 ≤ m.val} w := by
    intro w θ
    apply Cn.ext; intro m
    rw [projCoords_apply, projCoords_apply]
    by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
    · rw [ite_true hm, ite_true hm]
      exact hΦ₂₃_pp w θ m hm
    · rw [ite_false hm, ite_false hm]
  have step10_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
      ∀ (w : Cn n) (θ : Cn N),
        cplx (F'.r k) (w, θ) =
          ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ) := by
    intro k hk1 hkv
    have hk0 : k.val ≠ 0 := by omega
    have hkp : ¬(1 ≤ k.val ∧ k.val ≤ p) := by omega
    have hfk_eq : f k = fk_sub k := by
      dsimp only [f]
      rw [ite_false hk0, dite_false hkp, ite_true hkv]
    rw [hfk_eq]
    obtain ⟨_, hdep_fk, heval_fk⟩ := step5 k hk1 hkv
    have hdep_pp : DependsOnZParamFrom (p + 1) (fk_sub k) := by
      refine hdep_fk.mono fun j hj => ?_
      have h2lt : (2 : ℝ) < Ls.lam j := by linarith [h3 k hk1, show Ls.lam k < Ls.lam j from hj]
      exact (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp h2lt
    refine ⟨hdep_fk, fun w θ => ?_⟩
    have hrk_pull : F'.r k (w, θ) = F.r k (Φ (w, θ), θ) :=
      congrArg (fun D => D.r k (w, θ)) hF'_data
    rw [cplx_apply, hrk_pull, ← cplx_apply]
    change cplx (F.r k) (Φ₁ (kmapComp Φ₂ Φ₃ (w, θ), θ), θ) = _
    rw [step4_rk k hk1 hkv (kmapComp Φ₂ Φ₃ (w, θ)) θ, hΦ₂₃_pp w θ k hk1,
      ← heval_fk (kmapComp Φ₂ Φ₃ (w, θ)) θ,
      ← hdep_pp.toFnParam_projCoords (kmapComp Φ₂ Φ₃ (w, θ)) θ,
      hproj_Φ₂₃ w θ, hdep_pp.toFnParam_projCoords w θ]
  have step8_r1 : ∀ (w : Cn n) (θ : Cn N),
      cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
        ((2 * (w ⟨0, F'.hn⟩).re +
          ∑ j : Fin p,
            ‖w (idxP j)‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
        ∑ j : Fin p,
          ((2 * (w (idxP j) *
            Poly.toFnParam (f (idxP j)) (w, θ)).re : ℝ) : ℂ) := by
    intro w θ
    have hi₀_eq : (⟨0, F'.hn⟩ : Fin n) = i₀ := rfl
    rw [hi₀_eq]
    have hr1_pull : F'.r i₀ (w, θ) = F.r i₀ (Φ (w, θ), θ) :=
      congrArg (fun D => D.r i₀ (w, θ)) hF'_data
    rw [cplx_apply, hr1_pull, ← cplx_apply]
    let u : Cn n := Φ₃ (w, θ)
    let z_mid : Cn n := Φ₂ (u, θ)
    have hz_mid_comp : z_mid = kmapComp Φ₂ Φ₃ (w, θ) := rfl
    change cplx (F.r i₀) (Φ₁ (z_mid, θ), θ) = _
    rw [step4_r1 z_mid θ]
    have hz_mid0 : z_mid i₀ = w i₀ := by
      have hnot : ¬(1 ≤ i₀.val ∧ i₀.val ≤ p) := by dsimp [i₀]; omega
      dsimp only [z_mid, u, Φ₂, Φ₃]
      simp [hnot]
    rw [hz_mid0]
    let ζ : Fin p → ℂ := fun i => u (idxP i)
    have hζ_def : ∀ i : Fin p, ζ i = w (idxP i) - Poly.toFnParam (K i) (w, θ) := by
      intro i
      have hi : 1 ≤ (idxP i).val ∧ (idxP i).val ≤ p := by dsimp [idxP]; omega
      dsimp only [ζ, u, Φ₃]
      change (if hk : 1 ≤ (idxP i).val ∧ (idxP i).val ≤ p then
        w (idxP i) - Poly.toFnParam (K ⟨(idxP i).val - 1, by omega⟩) (w, θ) else w (idxP i)) = _
      rw [dite_true hi]
      rfl
    have hz_mid_P : ∀ j : Fin p, z_mid (idxP j) = (B.mulVec ζ) j := by
      intro j
      have hj : 1 ≤ (idxP j).val ∧ (idxP j).val ≤ p := by dsimp [idxP]; omega
      dsimp only [z_mid, Φ₂]
      change (if hk : 1 ≤ (idxP j).val ∧ (idxP j).val ≤ p then
        ∑ l : Fin p, B ⟨(idxP j).val - 1, by omega⟩ l * u (idxP l) else u (idxP j)) = _
      rw [dite_true hj]
      rfl
    -- Expand Poly.toFnParam M (Φ₁ (z_mid, θ), θ)
    rw [hb.2.2.2.2.2.2, Poly.toFnParam_add, Poly.toFnParam_add]
    have hquad : Poly.toFnParam
        (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j)))
        (Φ₁ (z_mid, θ), θ) = ∑ i : Fin p, ζ i * conj (ζ i) := by
      rw [toFnParam_sum]
      have hterms : (∑ i : Fin p, Poly.toFnParam
          (∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j)))
          (Φ₁ (z_mid, θ), θ)) =
          ∑ i : Fin p, ∑ j : Fin p, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toFnParam_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toFnParam_smul, Poly.toFnParam_mul, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam,
          hΦ₁_mid z_mid θ i, hΦ₁_mid z_mid θ j, hz_mid_P i, hz_mid_P j, mul_assoc]
      exact hterms.trans (Catlin.Cited.hermitianCongruence_quad_eq_mul_conj hB_cong ζ)
    have hlin : Poly.toFnParam
        (∑ j : Fin p,
          (Poly.zParam (idxP j) * A j + Poly.zbarParam (idxP j) * Poly.conjPoly (A j)))
        (Φ₁ (z_mid, θ), θ) =
        ∑ i : Fin p,
          (ζ i * (conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ)) +
            conj (ζ i) * (Poly.toFnParam (K i) (w, θ) + conj (Poly.toFnParam (H i) (w, θ)))) := by
      let a_val : Fin p → ℂ := fun j =>
        Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} w, θ), θ)
      have hlhs : Poly.toFnParam
          (∑ j : Fin p,
            (Poly.zParam (idxP j) * A j + Poly.zbarParam (idxP j) * Poly.conjPoly (A j)))
          (Φ₁ (z_mid, θ), θ) =
          (∑ j : Fin p, (∑ i : Fin p, B j i • ζ i) * a_val j) +
            conj (∑ j : Fin p, (∑ i : Fin p, B j i • ζ i) * a_val j) := by
        rw [toFnParam_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Poly.toFnParam_add, Poly.toFnParam_mul, Poly.toFnParam_mul,
          Poly.toFnParam_zParam, Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly,
          hΦ₁_mid z_mid θ j, hz_mid_P j, hA_eval_proj j z_mid θ]
        have hproj_zmid : projCoords {m : Fin n | p + 1 ≤ m.val} z_mid =
            projCoords {m : Fin n | p + 1 ≤ m.val} w := by
          rw [hz_mid_comp, hproj_Φ₂₃ w θ]
        rw [hproj_zmid]
        have hmulvec : (B.mulVec ζ) j = ∑ i : Fin p, B j i • ζ i := rfl
        rw [hmulvec, map_mul]
      rw [hlhs, Catlin.Cited.hermitianCongruence_linear_sum B ζ a_val, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsumB : (∑ j : Fin p, B j i • a_val j) =
          conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ) := by
        have h := hKH_eval i w θ
        rw [Poly.toFnParam_add, Poly.toFnParam_conjPoly] at h
        simpa only [smul_eq_mul, a_val] using h.symm
      have hc_self : conj (conj (Poly.toFnParam (K i) (w, θ))) = Poly.toFnParam (K i) (w, θ) := by
        simp
      rw [hsumB, map_mul, map_add, hc_self]
    have hpure : Poly.toFnParam M₀ (Φ₁ (z_mid, θ), θ) = Poly.toFnParam M₀_sub (w, θ) := by
      rw [← hM₀_sub_eval_raw z_mid θ, ← hM₀_sub_dep.toFnParam_projCoords z_mid θ,
        hz_mid_comp, hproj_Φ₂₃ w θ, hM₀_sub_dep.toFnParam_projCoords w θ]
    rw [hquad, hlin, hpure]
    have hf0_eval : Poly.toFnParam (f i₀) (w, θ) =
        Poly.toFnParam M₀_sub (w, θ) -
          (∑ i : Fin p, Poly.toFnParam (K i) (w, θ) * conj (Poly.toFnParam (K i) (w, θ))) -
          (∑ i : Fin p,
            (Poly.toFnParam (K i) (w, θ) * Poly.toFnParam (H i) (w, θ) +
              conj (Poly.toFnParam (K i) (w, θ)) * conj (Poly.toFnParam (H i) (w, θ)))) := by
      have hi₀0 : i₀.val = 0 := rfl
      have hf0 : f i₀ =
          M₀_sub - (∑ j : Fin p, K j * Poly.conjPoly (K j)) -
            (∑ j : Fin p, (K j * H j + Poly.conjPoly (K j) * Poly.conjPoly (H j))) := by
        dsimp only [f]; rw [ite_true hi₀0]
      rw [hf0, toFnParam_sub, toFnParam_sub, toFnParam_sum, toFnParam_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Poly.toFnParam_mul, Poly.toFnParam_conjPoly]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Poly.toFnParam_add, Poly.toFnParam_mul, Poly.toFnParam_mul,
          Poly.toFnParam_conjPoly, Poly.toFnParam_conjPoly]
    have hfP_eq : ∀ j : Fin p, f (idxP j) = H j := by
      intro j
      have hj0 : (idxP j).val ≠ 0 := by dsimp [idxP]; omega
      have hjp : 1 ≤ (idxP j).val ∧ (idxP j).val ≤ p := by dsimp [idxP]; omega
      dsimp only [f]
      rw [ite_false hj0, dite_true hjp]
      rfl
    have hnorm_sq : ∀ i : Fin p,
        (((‖w (idxP i)‖ ^ 2 : ℝ) : ℂ)) = w (idxP i) * conj (w (idxP i)) := by
      intro i
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2re : ∀ i : Fin p,
        (((2 * (w (idxP i) * Poly.toFnParam (f (idxP i)) (w, θ)).re : ℝ) : ℂ)) =
          w (idxP i) * Poly.toFnParam (H i) (w, θ) +
            conj (w (idxP i)) * conj (Poly.toFnParam (H i) (w, θ)) := by
      intro i
      rw [hfP_eq i, ← add_conj_eq_two_re, map_mul]
    have hζ_conj : ∀ i : Fin p,
        conj (ζ i) = conj (w (idxP i)) - conj (Poly.toFnParam (K i) (w, θ)) := by
      intro i
      rw [hζ_def i, map_sub]
    have hcast_rhs :
        (((2 * (w i₀).re + ∑ j : Fin p, ‖w (idxP j)‖ ^ 2 : ℝ) : ℂ)) =
          ((2 * (w i₀).re : ℝ) : ℂ) +
            ∑ i : Fin p, w (idxP i) * conj (w (idxP i)) := by
      rw [Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hnorm_sq i
    have hsum_2re :
        (∑ j : Fin p,
          (((2 * (w (idxP j) * Poly.toFnParam (f (idxP j)) (w, θ)).re : ℝ) : ℂ))) =
          ∑ i : Fin p,
            (w (idxP i) * Poly.toFnParam (H i) (w, θ) +
              conj (w (idxP i)) * conj (Poly.toFnParam (H i) (w, θ))) :=
      Finset.sum_congr rfl fun i _ => h2re i
    rw [hcast_rhs, hsum_2re, hf0_eval]
    have hsum_alg :
        (∑ i : Fin p, ζ i * conj (ζ i)) +
        (∑ i : Fin p,
          (ζ i * (conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ)) +
            conj (ζ i) * (Poly.toFnParam (K i) (w, θ) + conj (Poly.toFnParam (H i) (w, θ))))) =
        (∑ i : Fin p, w (idxP i) * conj (w (idxP i))) -
          (∑ i : Fin p, Poly.toFnParam (K i) (w, θ) * conj (Poly.toFnParam (K i) (w, θ))) -
          (∑ i : Fin p,
            (Poly.toFnParam (K i) (w, θ) * Poly.toFnParam (H i) (w, θ) +
              conj (Poly.toFnParam (K i) (w, θ)) * conj (Poly.toFnParam (H i) (w, θ)))) +
          (∑ i : Fin p,
            (w (idxP i) * Poly.toFnParam (H i) (w, θ) +
              conj (w (idxP i)) * conj (Poly.toFnParam (H i) (w, θ)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hζ_conj i, hζ_def i]
      ring
    linear_combination hsum_alg
  refine ⟨step2_T, hΦ₁_mem, step6_Phi2, K, H, ?_, step7_Phi3,
    step10_Phi, F', f, hF'_data, hF'_hom, step9_mix, step9_dep, step10_rk, step8_r1⟩
  intro i
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', _⟩ := hKH i
  exact ⟨h1', h2', h3', h4', h5', h6', h7', hKH_eval i⟩

/-! ### Section D: Weight-block row completion (Step 1) -/

private theorem exists_block_completion {n p v : ℕ} (Ls : ParamWeight n)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    {d : Matrix (Fin n) (Fin n) ℂ}
    (hd_diag : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0)
    (hli : ∀ μ : ℝ, 3 ≤ μ →
      LinearIndependent ℂ
        (fun (k : {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ})
          (j : {j : Fin n // Ls.lam j = μ}) => d k.1 j.1)) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ,
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D ∧
      IsUnit D ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j) := by
  classical
  have hex_blk : ∀ (μ : ℝ), 3 ≤ μ →
      ∃ Dμ : Matrix {j : Fin n // Ls.lam j = μ} {j : Fin n // Ls.lam j = μ} ℂ,
        IsUnit Dμ ∧
        ∀ (k : {j : Fin n // Ls.lam j = μ}), p + 1 ≤ k.1.val ∧ k.1.val < v →
          ∀ (j : {j : Fin n // Ls.lam j = μ}), Dμ k j = d k.1 j.1 := by
    intro μ h3μ
    let Pμ : {j : Fin n // Ls.lam j = μ} → Prop := fun k => p + 1 ≤ k.1.val ∧ k.1.val < v
    let emb : {k : {j : Fin n // Ls.lam j = μ} // Pμ k} →
        {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ} :=
      fun k => ⟨k.1.1, k.2.1, k.2.2, k.1.2⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
    have hli_μ := (hli μ h3μ).comp emb hemb_inj
    obtain ⟨_, Dμ, _, _, hDμ_unit, hDμ_eq, _⟩ := Catlin.Cited.basisExtension_block Pμ hli_μ
    exact ⟨Dμ, hDμ_unit, fun k hk j => congrFun (hDμ_eq k hk) j⟩
  choose Dblk hDblk_unit hDblk_eq using hex_blk
  let d_ext : ℝ → Fin n → Fin n → ℂ := fun μ k j =>
    if h3μ : 3 ≤ μ then
      if hk : Ls.lam k = μ then
        if hj : Ls.lam j = μ then
          Dblk μ h3μ ⟨k, hk⟩ ⟨j, hj⟩
        else 0
      else 0
    else if k = j then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => d_ext (Ls.lam k) k j
  have hD_lam : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → D k j = 0 := by
    intro k j hne
    dsimp only [D, d_ext, Matrix.of_apply]
    by_cases h3k : 3 ≤ Ls.lam k
    · rw [dite_true h3k, dite_true rfl, dite_false hne]
    · rw [dite_false h3k]
      have hkj : k ≠ j := fun h => hne (h ▸ rfl)
      exact ite_false hkj _ _
  refine ⟨D, ?_, ?_, ?_⟩
  · intro k j hne
    exact hD_lam k j (fun h => hne (by dsimp; rw [h]))
  · have hD_bt : D.BlockTriangular Ls.lam :=
      Catlin.Cited.blockTriangular_of_blockDiag (fun k j hne => hD_lam k j hne.symm)
    rw [Catlin.Cited.isUnit_of_blockTriangular_iff hD_bt]
    intro μ _
    by_cases h3μ : 3 ≤ μ
    · have hblk : D.toSquareBlock Ls.lam μ = Dblk μ h3μ := by
        ext x y
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, D]
        rw [x.2]
        simp [d_ext, h3μ, x.2, y.2]
      rw [hblk]
      exact hDblk_unit μ h3μ
    · have hblk : D.toSquareBlock Ls.lam μ = 1 := by
        ext x y
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, D]
        rw [x.2]
        simp [d_ext, h3μ, Matrix.one_apply, Subtype.ext_iff]
      rw [hblk]
      exact isUnit_one
  · intro k hk1 hkv j
    have h3k : 3 ≤ Ls.lam k := h3 k hk1
    by_cases hj : Ls.lam j = Ls.lam k
    · dsimp only [D, d_ext, Matrix.of_apply]
      rw [dite_true h3k, dite_true rfl, dite_true hj]
      exact hDblk_eq (Ls.lam k) h3k ⟨k, rfl⟩ ⟨hk1, hkv⟩ ⟨j, hj⟩
    · rw [hD_lam k j hj, hd_diag k j hj]

/-! ### Section E: Normalized slice `θ = 0` and Supplements (c), (d) (Steps 11–13) -/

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

private theorem slice_zero_normalized_props {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (F : ParamFamily n N p v)
    (hnorm0 : (F.slice 0).IsNormalized)
    (a : ℂ) (G M M₀ : Poly (Fin n ⊕ Fin N))
    (C : Matrix (Fin p) (Fin p) ℂ)
    (A : Fin p → Poly (Fin n ⊕ Fin N))
    (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
    (d : Matrix (Fin n) (Fin n) ℂ)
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
        cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k)) :
    a = 1 ∧
    Poly.slice G 0 = 0 ∧
    C = 1 ∧
    (∀ j : Fin p, IsZMixed (Poly.slice (A j) 0)) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Poly.slice (Gk k) 0 = Poly.z k ∧
      ∀ j : Fin n, d k j = if k = j then 1 else 0) := by
  classical
  have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  obtain ⟨W0⟩ := hnorm0
  let f₀ : Fin n → Poly (Fin n) := W0.f
  let P_hol0 : Poly (Fin n) := a • Poly.z i₀ + Poly.slice G 0
  let Qm_struct0 : Poly (Fin n) :=
    (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) +
    (∑ j : Fin p,
      (Poly.z (idxP j) * Poly.slice (A j) 0 +
        Poly.zbar (idxP j) * Poly.conjPoly (Poly.slice (A j) 0))) +
    Poly.slice M₀ 0
  let Qm_norm0 : Poly (Fin n) :=
    (∑ i : Fin p, ∑ j : Fin p,
      (1 : Matrix (Fin p) (Fin p) ℂ) i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) +
    (∑ j : Fin p,
      (Poly.z (idxP j) * f₀ (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f₀ (idxP j)))) +
    f₀ i₀
  let P_struct0 : Poly (Fin n) := P_hol0 + Poly.conjPoly P_hol0 + Qm_struct0
  let P_norm0 : Poly (Fin n) := (Poly.z i₀ + Poly.zbar i₀) + Qm_norm0
  have hM_slice0 : Poly.slice M 0 = Qm_struct0 := by
    rw [hb.2.2.2.2.2.2, Poly.slice_add, Poly.slice_add, slice_sum, slice_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [slice_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [slice_smul, Poly.slice_mul, slice_zParam, slice_zbarParam]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Poly.slice_add, Poly.slice_mul, Poly.slice_mul, slice_zParam, slice_zbarParam,
          slice_conjPoly]
  have hP_struct0_slice :
      Poly.slice (a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M) 0 =
        P_struct0 := by
    rw [Poly.slice_add, Poly.slice_add, slice_conjPoly, Poly.slice_add, slice_smul, slice_zParam,
      hM_slice0]
  have hP_eq : P_struct0 = P_norm0 := by
    apply Poly.toFn_injective
    funext z
    have h1_fn : Poly.toFn P_struct0 z = cplx ((F.slice 0).r i₀) z := by
      rw [← hP_struct0_slice, Poly.toFn_slice]
      change Poly.toFnParam _ (z, 0) = _
      rw [← congrFun ha.2.2.2.2.2.2.2.2.2 (z, 0)]
      rfl
    have h2_fn : Poly.toFn P_norm0 z = cplx ((F.slice 0).r i₀) z := by
      have heq_r1 := W0.eq_r1 z
      change cplx ((F.slice 0).r i₀) z =
        ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idxP j)‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (f₀ i₀) z +
        ∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f₀ (idxP j)) z).re : ℝ) : ℂ) at heq_r1
      rw [heq_r1]
      dsimp only [P_norm0, Qm_norm0]
      rw [toFn_add, toFn_add, toFn_add, toFn_add]
      have hz0 : Poly.toFn (Poly.z i₀) z + Poly.toFn (Poly.zbar i₀) z =
          ((2 * (z i₀).re : ℝ) : ℂ) := by
        simp [Poly.toFn, add_conj_eq_two_re]
      have hquad : Poly.toFn (∑ i : Fin p, ∑ j : Fin p,
          (1 : Matrix (Fin p) (Fin p) ℂ) i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) z =
          ∑ j : Fin p, ((‖z (idxP j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [toFn_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toFn_sum, Finset.sum_eq_single i]
        · rw [toFn_smul]
          simp [Poly.toFn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro j _ hji
          rw [toFn_smul]
          simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hlin : Poly.toFn (∑ j : Fin p,
          (Poly.z (idxP j) * f₀ (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f₀ (idxP j)))) z =
          ∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f₀ (idxP j)) z).re : ℝ) : ℂ) := by
        rw [toFn_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toFn_add, ← add_conj_eq_two_re]
        simp [Poly.toFn]
      rw [hz0, hquad, hlin, Complex.ofReal_add, Complex.ofReal_sum]
      ring
    exact h1_fn.trans h2_fn.symm
  have hP_hom : P_norm0 ∈ Hclass Ls.recip 1 := by
    rw [← hP_eq, ← hP_struct0_slice]
    have hrec0 : Ls.recip i₀ = 1 := by
      change (Ls.lam ⟨0, F.hn⟩)⁻¹ = 1; rw [h1 F.hn, inv_one]
    have hPhol_mem : a • Poly.zParam i₀ + G ∈ Ls.hclass N 1 :=
      HclassParam.add (HclassParam.smul a (hrec0 ▸ zParam_mem_hclass Ls i₀)) ha.2.1
    have hR1_mem :=
      HclassParam.add
        (HclassParam.add hPhol_mem ((monomialCalculus Ls _ 0 1 0).2.1 hPhol_mem))
        ha.2.2.2.2.2.1
    exact HclassParam.slice_zero hR1_mem
  have hQm_norm := zcoeff_mixedDecomp hpn (1 : Matrix (Fin p) (Fin p) ℂ)
    (fun l => f₀ (idxP l)) (f₀ i₀)
    (fun l => W0.dep_base (idxP l) (by dsimp [idxP]; omega))
    (W0.dep_base i₀ (by dsimp [i₀]; omega))
  have hQm_struct := zcoeff_mixedDecomp hpn C
    (fun l => Poly.slice (A l) 0) (Poly.slice M₀ 0)
    (fun l => (hb.2.2.2.2.2.1 l).2.1.slice 0)
    (hb.2.2.1.slice 0)
  have hsingle_ne_zero : ∀ u : Fin n, (Pi.single u 1 : Fin n → ℕ) ≠ 0 := by
    intro u h; have := congrFun h u; simp at this
  have hf₀_0_mix : IsZMixed (f₀ i₀) := by
    refine isZMixed_of_withoutPureTerms_and_zero
      (W0.noPure i₀ (by have := F.hpv; dsimp [i₀]; omega)) ?_
    have h00 : Poly.zcoeff P_norm0 0 0 = 0 := by
      by_contra hc
      have hwt := (mem_Hclass_iff.mp hP_hom) 0 0 hc
      rw [wt_zero] at hwt; norm_num at hwt
    dsimp only [P_norm0] at h00
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_z, zcoeff_zbar, hQm_norm.1] at h00
    simpa [(hsingle_ne_zero i₀).symm] using h00
  have hf₀_j_mix : ∀ j : Fin p, IsZMixed (f₀ (idxP j)) := by
    intro j
    refine isZMixed_of_withoutPureTerms_and_zero
      (W0.noPure (idxP j) (by have := F.hpv; dsimp [idxP]; omega)) ?_
    have hwt_ne : Catlin.wt Ls.recip (Pi.single (idxP j) 1) 0 ≠ 1 := by
      rw [wt_single_zero]
      have hlam2 : Ls.lam (idxP j) = 2 := hp (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
      change (Ls.lam (idxP j))⁻¹ ≠ 1
      rw [hlam2]; norm_num
    have hzc0 : Poly.zcoeff P_norm0 (Pi.single (idxP j) 1) 0 = 0 := by
      by_contra hc
      exact hwt_ne ((mem_Hclass_iff.mp hP_hom) _ _ hc)
    dsimp only [P_norm0] at hzc0
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_z, zcoeff_zbar, hQm_norm.2.1 j] at hzc0
    have hne_i0 : idxP j ≠ i₀ := by
      intro h; have := congrArg Fin.val h; dsimp [idxP, i₀] at this; omega
    simpa [pi_single_one_ne hne_i0, (hsingle_ne_zero (idxP j)).symm] using hzc0
  have hf₀_pp_beta : ∀ l : Fin p, ∀ α β : Fin n → ℕ,
      Poly.zcoeff (f₀ (idxP l)) α β ≠ 0 → ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0 := by
    intro l α β hc
    obtain ⟨_, hβ⟩ := hf₀_j_mix l α β hc
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hβ
    have hk_ge : p + 1 ≤ k.val := by
      by_contra hlt
      exact hk ((W0.dep_base (idxP l) (by dsimp [idxP]; omega) α β hc k hlt).2)
    exact ⟨k, hk_ge, hk⟩
  have hA0_pp_beta : ∀ l : Fin p, ∀ α β : Fin n → ℕ,
      Poly.zcoeff (Poly.slice (A l) 0) α β ≠ 0 → ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0 := by
    intro l α β hc
    rw [Poly.zcoeff_slice_zero] at hc
    exact (hb.2.2.2.2.2.1 l).2.2 α β 0 0 hc
  -- Step 11(a)-(b): Holomorphic part P_hol0 = Poly.z i₀, hence a = 1 and Poly.slice G 0 = 0
  have hPhol0_isHol : P_hol0.IsHolomorphic := by
    intro α β hc
    dsimp only [P_hol0] at hc
    rw [zcoeff_add_fn, zcoeff_smul_fn] at hc
    by_cases h1' : a * Poly.zcoeff (Poly.z i₀) α β = 0
    · rw [h1', zero_add] at hc
      exact (ha.2.2.1.slice 0) α β hc
    · exact isHolomorphic_z_fn i₀ α β (right_ne_zero_of_mul h1')
  have hPhol0_00 : Poly.zcoeff P_hol0 0 0 = 0 := by
    dsimp only [P_hol0]
    rw [zcoeff_add_fn, zcoeff_smul_fn, zcoeff_z, Poly.zcoeff_slice_zero]
    have hG00 : Poly.zcoeffParam G 0 0 0 0 = 0 := by
      by_contra hc; exact ha.2.2.2.2.1 0 0 0 0 hc rfl
    simp [(hsingle_ne_zero i₀).symm, hG00]
  have hzcoeff_eq : ∀ α β : Fin n → ℕ,
      Poly.zcoeff P_hol0 α β + Poly.zcoeff (Poly.conjPoly P_hol0) α β +
        Poly.zcoeff Qm_struct0 α β =
      Poly.zcoeff (Poly.z i₀) α β + Poly.zcoeff (Poly.zbar i₀) α β +
        Poly.zcoeff Qm_norm0 α β := by
    intro α β
    have h := congrArg (fun q => Poly.zcoeff q α β) hP_eq
    have hlhs : Poly.zcoeff P_struct0 α β =
        Poly.zcoeff P_hol0 α β + Poly.zcoeff (Poly.conjPoly P_hol0) α β +
          Poly.zcoeff Qm_struct0 α β :=
      (zcoeff_add_fn (P_hol0 + Poly.conjPoly P_hol0) Qm_struct0 α β).trans
        (congrArg (· + Poly.zcoeff Qm_struct0 α β)
          (zcoeff_add_fn P_hol0 (Poly.conjPoly P_hol0) α β))
    have hrhs : Poly.zcoeff P_norm0 α β =
        Poly.zcoeff (Poly.z i₀) α β + Poly.zcoeff (Poly.zbar i₀) α β +
          Poly.zcoeff Qm_norm0 α β :=
      (zcoeff_add_fn (Poly.z i₀ + Poly.zbar i₀) Qm_norm0 α β).trans
        (congrArg (· + Poly.zcoeff Qm_norm0 α β)
          (zcoeff_add_fn (Poly.z i₀) (Poly.zbar i₀) α β))
    exact hlhs.symm.trans (h.trans hrhs)
  have hPhol0_eq : P_hol0 = Poly.z i₀ := by
    apply Poly.ext_coeff
    intro α β
    by_cases hβ : β = 0
    · subst hβ
      have heqα := hzcoeff_eq α 0
      have hconj0 : Poly.zcoeff (Poly.conjPoly P_hol0) α 0 = 0 := by
        rw [Poly.zcoeff_conjPoly]
        by_cases hα : α = 0
        · subst hα; simp [hPhol0_00]
        · have h0 : Poly.zcoeff P_hol0 0 α = 0 := by
            by_contra hc; exact hα (hPhol0_isHol 0 α hc)
          simp [h0]
      have hM0_hol : Poly.zcoeff Qm_struct0 α 0 = 0 := by
        rw [← hM_slice0, Poly.zcoeff_slice_zero]
        by_contra hc
        exact (ha.2.2.2.2.2.2.2.1 α 0 0 0 hc).2 rfl
      have hzbar0 : Poly.zcoeff (Poly.zbar i₀) α 0 = 0 := by
        rw [zcoeff_zbar]; simp [(hsingle_ne_zero i₀).symm]
      have hQmn_hol : Poly.zcoeff Qm_norm0 α 0 = 0 :=
        hQm_norm.2.2.1
          (fun l α' β' hc => by obtain ⟨_, _, hβk⟩ := hf₀_pp_beta l α' β' hc; intro h0; exact hβk (congrFun h0 _))
          (fun α' => by by_contra hc; exact (hf₀_0_mix α' 0 hc).2 rfl)
          α
      rw [hconj0, hM0_hol, hzbar0, hQmn_hol] at heqα
      simpa using heqα
    · have h1' : Poly.zcoeff P_hol0 α β = 0 := by
        by_contra hc; exact hβ (hPhol0_isHol α β hc)
      have h2' : Poly.zcoeff (Poly.z i₀) α β = 0 := by
        by_contra hc; exact hβ (isHolomorphic_z_fn i₀ α β hc)
      rw [h1', h2']
  have ha_eq : a = 1 := by
    have hc := congrArg (fun q => Poly.zcoeff q (Pi.single i₀ 1) 0) hPhol0_eq
    dsimp only [P_hol0] at hc
    rw [zcoeff_add_fn, zcoeff_smul_fn, zcoeff_z, Poly.zcoeff_slice_zero] at hc
    have hG0 : Poly.zcoeffParam G (Pi.single i₀ 1) 0 0 0 = 0 := by
      by_contra hne
      have hnot : i₀ ∉ {m : Fin n | 1 ≤ m.val} := by change ¬(1 ≤ i₀.val); dsimp [i₀]; omega
      have h0 := (ha.2.2.2.1 (Pi.single i₀ 1) 0 0 0 hne i₀ hnot).1
      simp at h0
    simpa [hG0] using hc
  have hG0_eq : Poly.slice G 0 = 0 := by
    have h : a • Poly.z i₀ + Poly.slice G 0 = Poly.z i₀ := hPhol0_eq
    rw [ha_eq, one_smul] at h
    exact add_left_cancel (h.trans (add_zero (Poly.z i₀)).symm)
  -- Step 11(d): C = 1
  have hC_eq : C = 1 := by
    ext i j
    have heq_ij := hzcoeff_eq (Pi.single (idxP i) 1) (Pi.single (idxP j) 1)
    have h1' : Poly.zcoeff P_hol0 (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      by_contra hc; exact hsingle_ne_zero (idxP j) (hPhol0_isHol _ _ hc)
    have h2' : Poly.zcoeff (Poly.conjPoly P_hol0)
        (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeff P_hol0 (Pi.single (idxP j) 1) (Pi.single (idxP i) 1) = 0 := by
        by_contra hc; exact hsingle_ne_zero (idxP i) (hPhol0_isHol _ _ hc)
      simp [h0]
    have h3' : Poly.zcoeff (Poly.z i₀) (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      rw [zcoeff_z]; simp [hsingle_ne_zero (idxP j)]
    have h4' : Poly.zcoeff (Poly.zbar i₀) (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = 0 := by
      rw [zcoeff_zbar]; simp [hsingle_ne_zero (idxP i)]
    have h5' : Poly.zcoeff Qm_struct0 (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) = C i j :=
      hQm_struct.2.2.2.1 hA0_pp_beta i j
    have h6' : Poly.zcoeff Qm_norm0 (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) =
        (1 : Matrix (Fin p) (Fin p) ℂ) i j :=
      hQm_norm.2.2.2.1 hf₀_pp_beta i j
    rw [h1', h2', h3', h4', h5', h6'] at heq_ij
    simpa using heq_ij
  -- Step 11(f): Poly.slice (A j) 0 = f₀ (idxP j), hence IsZMixed (Poly.slice (A j) 0)
  have hA0_mix : ∀ j : Fin p, IsZMixed (Poly.slice (A j) 0) := by
    intro j
    suffices hA0_eq : Poly.slice (A j) 0 = f₀ (idxP j) by
      rw [hA0_eq]; exact hf₀_j_mix j
    apply Poly.ext_coeff
    intro α'' β''
    by_cases hsupp : ∀ m : Fin n, m.val ≤ p → α'' m = 0 ∧ β'' m = 0
    · by_cases hβ'' : ∃ k : Fin n, p + 1 ≤ k.val ∧ β'' k ≠ 0
      · obtain ⟨k_pp, hk_pp, hβk_ne⟩ := hβ''
        have hβ_ne0 : β'' ≠ 0 := fun h0 => hβk_ne (congrFun h0 k_pp)
        have hα_ne0 : Pi.single (idxP j) 1 + α'' ≠ 0 := by
          intro h0
          have := congrFun h0 (idxP j)
          simp [(hsupp (idxP j) (by dsimp [idxP]; omega)).1] at this
        have heq_cross := hzcoeff_eq (Pi.single (idxP j) 1 + α'') β''
        have h1' : Poly.zcoeff P_hol0 (Pi.single (idxP j) 1 + α'') β'' = 0 := by
          by_contra hc; exact hβ_ne0 (hPhol0_isHol _ _ hc)
        have h2' : Poly.zcoeff (Poly.conjPoly P_hol0) (Pi.single (idxP j) 1 + α'') β'' = 0 := by
          rw [Poly.zcoeff_conjPoly]
          have h0 : Poly.zcoeff P_hol0 β'' (Pi.single (idxP j) 1 + α'') = 0 := by
            by_contra hc; exact hα_ne0 (hPhol0_isHol _ _ hc)
          simp [h0]
        have h3' : Poly.zcoeff (Poly.z i₀) (Pi.single (idxP j) 1 + α'') β'' = 0 := by
          rw [zcoeff_z]; simp [hβ_ne0]
        have h4' : Poly.zcoeff (Poly.zbar i₀) (Pi.single (idxP j) 1 + α'') β'' = 0 := by
          rw [zcoeff_zbar]; simp [hα_ne0]
        have h5' : Poly.zcoeff Qm_struct0 (Pi.single (idxP j) 1 + α'') β'' =
            Poly.zcoeff (Poly.slice (A j) 0) α'' β'' :=
          hQm_struct.2.2.2.2 j α'' β'' hsupp ⟨k_pp, hk_pp, hβk_ne⟩
        have h6' : Poly.zcoeff Qm_norm0 (Pi.single (idxP j) 1 + α'') β'' =
            Poly.zcoeff (f₀ (idxP j)) α'' β'' :=
          hQm_norm.2.2.2.2 j α'' β'' hsupp ⟨k_pp, hk_pp, hβk_ne⟩
        rw [h1', h2', h3', h4', h5', h6'] at heq_cross
        simpa using heq_cross
      · have h1' : Poly.zcoeff (Poly.slice (A j) 0) α'' β'' = 0 := by
          by_contra hc
          exact hβ'' (hA0_pp_beta j α'' β'' hc)
        have h2' : Poly.zcoeff (f₀ (idxP j)) α'' β'' = 0 := by
          by_contra hc
          exact hβ'' (hf₀_pp_beta j α'' β'' hc)
        rw [h1', h2']
    · obtain ⟨m, hm_not_imp⟩ : ∃ m : Fin n, ¬(m.val ≤ p → α'' m = 0 ∧ β'' m = 0) :=
        not_forall.mp hsupp
      have hmp : m.val ≤ p := of_not_not fun hnp => hm_not_imp fun h => absurd h hnp
      have hm_ne : ¬(α'' m = 0 ∧ β'' m = 0) := fun hand => hm_not_imp fun _ => hand
      have hm_not : m ∉ {q : Fin n | p + 1 ≤ q.val} := by change ¬(p + 1 ≤ m.val); omega
      have h1' : Poly.zcoeff (Poly.slice (A j) 0) α'' β'' = 0 := by
        by_contra hc
        exact hm_ne (((hb.2.2.2.2.2.1 j).2.1.slice 0) α'' β'' hc m hm_not)
      have h2' : Poly.zcoeff (f₀ (idxP j)) α'' β'' = 0 := by
        by_contra hc
        exact hm_ne ((W0.dep_base (idxP j) (by dsimp [idxP]; omega)) α'' β'' hc m hm_not)
      rw [h1', h2']
  -- Step 11(c): Gk k and d k j for p + 1 ≤ k.val < v
  have hGk_d : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Poly.slice (Gk k) 0 = Poly.z k ∧
      ∀ j : Fin n, d k j = if k = j then 1 else 0 := by
    intro k hk1 hkv
    have hk_c := hc.2 k hk1 hkv
    let Q_struct0 : Poly (Fin n) :=
      Poly.slice (Gk k) 0 + Poly.conjPoly (Poly.slice (Gk k) 0) + Poly.slice (Mk k) 0
    let Q_norm0 : Poly (Fin n) := Poly.z k + Poly.zbar k + f₀ k
    have hQ_slice :
        Poly.slice (Gk k + Poly.conjPoly (Gk k) + Mk k) 0 = Q_struct0 := by
      rw [Poly.slice_add, Poly.slice_add, slice_conjPoly]
    have hQ_eq : Q_struct0 = Q_norm0 := by
      apply Poly.toFn_injective
      funext z
      have h1_fn : Poly.toFn Q_struct0 z = cplx ((F.slice 0).r k) z := by
        rw [← hQ_slice, Poly.toFn_slice]
        change Poly.toFnParam _ (z, 0) = _
        rw [← congrFun hk_c.2.2.2.2.2.2.2.2.2 (z, 0)]
        rfl
      have h2_fn : Poly.toFn Q_norm0 z = cplx ((F.slice 0).r k) z := by
        rw [W0.eq_rk k hk1 hkv z]
        dsimp only [Q_norm0, f₀]
        rw [toFn_add, toFn_add, ← add_conj_eq_two_re]
        simp [Poly.toFn]
      exact h1_fn.trans h2_fn.symm
    have hQ_hom : Q_norm0 ∈ Hclass Ls.recip (Ls.recip k) := by
      rw [← hQ_eq, ← hQ_slice]
      have hRk_mem :=
        HclassParam.add
          (HclassParam.add hk_c.1 ((monomialCalculus Ls _ 0 (Ls.recip k) 0).2.1 hk_c.1))
          hk_c.2.2.2.1
      exact HclassParam.slice_zero hRk_mem
    have hf₀_k_mix : IsZMixed (f₀ k) := by
      refine isZMixed_of_withoutPureTerms_and_zero (W0.noPure k hkv) ?_
      have h00 : Poly.zcoeff Q_norm0 0 0 = 0 := by
        by_contra hc0
        have hwt := (mem_Hclass_iff.mp hQ_hom) 0 0 hc0
        rw [wt_zero] at hwt
        exact ne_of_gt (Ls.base.recip_pos k) hwt.symm
      dsimp only [Q_norm0] at h00
      rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_z, zcoeff_zbar] at h00
      simpa [(hsingle_ne_zero k).symm] using h00
    have hGk0_hol : (Poly.slice (Gk k) 0).IsHolomorphic := hk_c.2.1.slice 0
    have hGk0_00 : Poly.zcoeff (Poly.slice (Gk k) 0) 0 0 = 0 := by
      rw [Poly.zcoeff_slice_zero]
      by_contra hc0; exact hk_c.2.2.1 0 0 0 0 hc0 rfl
    have hGk0_eq : Poly.slice (Gk k) 0 = Poly.z k := by
      apply Poly.ext_coeff
      intro α β
      by_cases hβ : β = 0
      · subst hβ
        have heqα := congrArg (fun q => Poly.zcoeff q α 0) hQ_eq
        dsimp only [Q_struct0, Q_norm0] at heqα
        rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn] at heqα
        have hconj0 : Poly.zcoeff (Poly.conjPoly (Poly.slice (Gk k) 0)) α 0 = 0 := by
          rw [Poly.zcoeff_conjPoly]
          by_cases hα : α = 0
          · subst hα; simp [hGk0_00]
          · have h0 : Poly.zcoeff (Poly.slice (Gk k) 0) 0 α = 0 := by
              by_contra hc0; exact hα (hGk0_hol 0 α hc0)
            simp [h0]
        have hMk0_hol : Poly.zcoeff (Poly.slice (Mk k) 0) α 0 = 0 := by
          rw [Poly.zcoeff_slice_zero]
          by_contra hc0; exact (hk_c.2.2.2.2.1 α 0 0 0 hc0).2 rfl
        have hzbar0 : Poly.zcoeff (Poly.zbar k) α 0 = 0 := by
          rw [zcoeff_zbar]; simp [(hsingle_ne_zero k).symm]
        have hfk0_hol : Poly.zcoeff (f₀ k) α 0 = 0 := by
          by_contra hc0; exact (hf₀_k_mix α 0 hc0).2 rfl
        rw [hconj0, hMk0_hol, hzbar0, hfk0_hol] at heqα
        simpa using heqα
      · have h1' : Poly.zcoeff (Poly.slice (Gk k) 0) α β = 0 := by
          by_contra hc0; exact hβ (hGk0_hol α β hc0)
        have h2' : Poly.zcoeff (Poly.z k) α β = 0 := by
          by_contra hc0; exact hβ (isHolomorphic_z_fn k α β hc0)
        rw [h1', h2']
    refine ⟨hGk0_eq, fun j => ?_⟩
    by_cases hlam : Ls.lam j = Ls.lam k
    · have hdep_lin := hk_c.2.2.2.2.2.2.2.2.1
      have hsub0 : Poly.zcoeffParam
          (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) (Pi.single j 1) 0 0 0 = 0 := by
        by_contra hc0
        have hj_not : j ∉ {m : Fin n | Ls.lam k < Ls.lam m} := by
          change ¬(Ls.lam k < Ls.lam j); linarith
        have h0 := (hdep_lin (Pi.single j 1) 0 0 0 hc0 j hj_not).1
        simp at h0
      rw [zcoeffParam_sub, sub_eq_zero] at hsub0
      have hsum_d : Poly.zcoeffParam
          (∑ m : Fin n, d k m • (Poly.zParam m : Poly (Fin n ⊕ Fin N)))
          (Pi.single j 1) 0 0 0 = d k j := by
        rw [zcoeffParam_sum, Finset.sum_eq_single j]
        · rw [zcoeffParam_smul, zcoeffParam_zParam]; simp
        · intro m _ hmj
          rw [zcoeffParam_smul, zcoeffParam_zParam]
          simp [pi_single_one_ne hmj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum_d] at hsub0
      rw [← hsub0, ← Poly.zcoeff_slice_zero, hGk0_eq, zcoeff_z]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [pi_single_one_ne (Ne.symm hkj), hkj]
    · have hkj : k ≠ j := fun h => hlam (h ▸ rfl)
      rw [hc.1 k j hlam, ite_false hkj]
  exact ⟨ha_eq, hG0_eq, hC_eq, hA0_mix, hGk_d⟩

private theorem supplement_cd {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v)
    (G M M₀ : Poly (Fin n ⊕ Fin N))
    (C : Matrix (Fin p) (Fin p) ℂ)
    (A : Fin p → Poly (Fin n ⊕ Fin N))
    (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
    (d : Matrix (Fin n) (Fin n) ℂ)
    (K H : Fin p → Poly (Fin n ⊕ Fin N))
    (ha : (1 : ℂ) ≠ 0 ∧ G ∈ Ls.hclass N 1 ∧ G.IsHolomorphicInZ ∧ DependsOnZParamFrom 1 G ∧
      (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
      M ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom 1 M ∧ IsZMixedParam M ∧ M = Poly.conjPoly M ∧
      cplx (F.r ⟨0, F.hn⟩) =
        Poly.toFnParam
          ((1 : ℂ) • Poly.zParam ⟨0, F.hn⟩ + G +
            Poly.conjPoly ((1 : ℂ) • Poly.zParam ⟨0, F.hn⟩ + G) + M))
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
    (hG0 : Poly.slice G 0 = 0)
    (hA0_mix : ∀ j : Fin p, IsZMixed (Poly.slice (A j) 0))
    (hGk_d : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Poly.slice (Gk k) 0 = Poly.z k ∧
      ∀ j : Fin n, d k j = if k = j then 1 else 0)
    (hT_mem :
      let T : Cn n × Cn N → Cn n := fun x =>
        Cn.mk fun k =>
          if k.val = 0 then (1 : ℂ) * x.1 k + Poly.toFnParam G x
          else if k.val ≤ p then x.1 k
          else if k.val < v then Poly.toFnParam (Gk k) x
          else ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) k j * x.1 j
      T ∈ Ls.kmaps N)
    (hKH :
      let T : Cn n × Cn N → Cn n := fun x =>
        Cn.mk fun k =>
          if k.val = 0 then (1 : ℂ) * x.1 k + Poly.toFnParam G x
          else if k.val ≤ p then x.1 k
          else if k.val < v then Poly.toFnParam (Gk k) x
          else ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) k j * x.1 j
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
              (1 : Matrix (Fin p) (Fin p) ℂ) j i *
                Poly.toFnParam (A j)
                  (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ))
    (hΦ₃_mem :
      let Φ₃ : Cn n × Cn N → Cn n := fun x =>
        Cn.mk fun k =>
          if hk : 1 ≤ k.val ∧ k.val ≤ p then
            x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
          else x.1 k
      Φ₃ ∈ Ls.kmaps N) :
    let T : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if k.val = 0 then (1 : ℂ) * x.1 k + Poly.toFnParam G x
        else if k.val ≤ p then x.1 k
        else if k.val < v then Poly.toFnParam (Gk k) x
        else ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) k j * x.1 j
    let Φ₁ : Cn n × Cn N → Cn n := kmapInv T
    let Φ₂ : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          ∑ j : Fin p,
            (1 : Matrix (Fin p) (Fin p) ℂ) ⟨k.val - 1, by omega⟩ j *
              x.1 ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩
        else x.1 k
    let Φ₃ : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
        else x.1 k
    let Φ : Cn n × Cn N → Cn n := kmapComp Φ₁ (kmapComp Φ₂ Φ₃)
    paramSlice Φ 0 = id ∧
    (∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k) ∧
    (∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
      DependsOnZParamFrom (k.val + 1) τ ∧
      ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k + Poly.toFnParam τ (w, θ)) ∧
    (∀ Λnat : CnWeight n,
      (∀ j : Fin n, j.val < v → Λnat j = Ls.lam j) →
      (∀ θ : Cn N,
        cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
        ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k)) →
      ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps) := by
  classical
  intro T Φ₁ Φ₂ Φ₃ Φ
  have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  -- Φ₂ is the identity in z, so Φ = kmapComp Φ₁ Φ₃
  have hΦ₂_id : ∀ x : Cn n × Cn N, Φ₂ x = x.1 := by
    intro x
    apply Cn.ext; intro k
    dsimp only [Φ₂]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
        ∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℂ) ⟨k.val - 1, by omega⟩ j * x.1 (idxP j)
        else x.1 k) = x.1 k
      rw [dite_true hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · have hidx : idxP ⟨k.val - 1, by omega⟩ = k := Fin.ext (by dsimp [idxP]; omega)
        simp [hidx]
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hk]
  have hΦ_eq_13 : Φ = kmapComp Φ₁ Φ₃ := by
    funext x
    change Φ₁ (Φ₂ (Φ₃ x, x.2), x.2) = Φ₁ (Φ₃ x, x.2)
    rw [hΦ₂_id]
  obtain ⟨Ψ₁, hΨ₁_mem, hTΨ₁, _, _, hΨ₁_eq, _⟩ := KmapInv Ls hT_mem
  have hΦ₁_mem : Φ₁ ∈ Ls.kmaps N := by dsimp only [Φ₁]; rwa [← hΨ₁_eq]
  have hTΦ₁ : ∀ (w : Cn n) (θ : Cn N), T (Φ₁ (w, θ), θ) = w := by
    dsimp only [Φ₁]; rwa [← hΨ₁_eq]
  -- Step 11(e),(g),(h): paramSlice Φ 0 = id
  have hT_slice0 : ∀ z : Cn n, T (z, 0) = z := by
    intro z
    apply Cn.ext; intro k
    dsimp only [T]
    by_cases hk0 : k.val = 0
    · have hG_z0 : Poly.toFnParam G (z, 0) = 0 := by
        change paramSlice (Poly.toFnParam G) 0 z = 0
        rw [← Poly.toFn_slice, hG0]
        simp [Poly.toFn, Poly.zeval]
      simp [hk0, hG_z0]
    · by_cases hkp : k.val ≤ p
      · simp [hk0, hkp]
      · by_cases hkv : k.val < v
        · have hGk_z0 : Poly.toFnParam (Gk k) (z, 0) = z k := by
            change paramSlice (Poly.toFnParam (Gk k)) 0 z = z k
            rw [← Poly.toFn_slice, (hGk_d k (by omega) hkv).1]
            simp [Poly.toFn]
          simp [hk0, hkp, hkv, hGk_z0]
        · simp [hk0, hkp, hkv, Matrix.one_apply]
  have hΦ₁_slice0 : ∀ w : Cn n, Φ₁ (w, 0) = w := by
    intro w
    calc
      Φ₁ (w, 0) = T (Φ₁ (w, 0), 0) := (hT_slice0 (Φ₁ (w, 0))).symm
      _ = w := hTΦ₁ w 0
  have hKH_eval_i : ∀ (i : Fin p) (u : Cn n) (θ : Cn N),
      Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
        Poly.toFnParam (A i) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) := by
    intro i u θ
    have h := (hKH i).2.2.2.2.2.2.2 u θ
    change Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
      ∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℂ) j i *
        Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) at h
    rw [h, Finset.sum_eq_single i]
    · have h11 : (1 : Matrix (Fin p) (Fin p) ℂ) i i = 1 := Matrix.one_apply_eq i
      rw [h11, one_mul]
    · intro j _ hji
      have h10 : (1 : Matrix (Fin p) (Fin p) ℂ) j i = 0 := Matrix.one_apply_ne hji
      rw [h10, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hK_slice0 : ∀ i : Fin p, Poly.slice (K i) 0 = 0 := by
    intro i
    have hfn_eq : Poly.toFn (Poly.conjPoly (Poly.slice (K i) 0) + Poly.slice (H i) 0) =
        Poly.toFn (Poly.slice (A i) 0) := by
      funext u
      rw [← slice_conjPoly, ← Poly.slice_add, Poly.toFn_slice, Poly.toFn_slice]
      change Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, 0) = Poly.toFnParam (A i) (u, 0)
      rw [hKH_eval_i i u 0, hΦ₁_slice0, ((hb.2.2.2.2.2.1 i).2.1).toFnParam_projCoords u 0]
    have hpoly_eq := Poly.toFn_injective hfn_eq
    have hKi_hol : (Poly.slice (K i) 0).IsHolomorphic := (hKH i).2.1.slice 0
    have hHi_mix : IsZMixed (Poly.slice (H i) 0) := (hKH i).2.2.2.2.2.2.1.slice 0
    apply Poly.ext_coeff
    intro α β
    by_cases hβ : β = 0
    · subst hβ
      have hc0 := congrArg (fun q => Poly.zcoeff q 0 α) hpoly_eq
      rw [zcoeff_add_fn, Poly.zcoeff_conjPoly] at hc0
      have hH0 : Poly.zcoeff (Poly.slice (H i) 0) 0 α = 0 := by
        by_contra hc'; exact (hHi_mix 0 α hc').1 rfl
      have hA0 : Poly.zcoeff (Poly.slice (A i) 0) 0 α = 0 := by
        by_contra hc'; exact (hA0_mix i 0 α hc').1 rfl
      rw [hH0, hA0, add_zero] at hc0
      have hc_self : conj (conj (Poly.zcoeff (Poly.slice (K i) 0) α 0)) =
          Poly.zcoeff (Poly.slice (K i) 0) α 0 := by simp
      simpa [hc_self] using congrArg conj hc0
    · by_contra hc'
      exact hβ (hKi_hol α β hc')
  have hΦ₃_slice0 : ∀ w : Cn n, Φ₃ (w, 0) = w := by
    intro w
    apply Cn.ext; intro k
    dsimp only [Φ₃]
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have hK_z0 : Poly.toFnParam (K ⟨k.val - 1, by omega⟩) (w, 0) = 0 := by
        change paramSlice (Poly.toFnParam (K ⟨k.val - 1, by omega⟩)) 0 w = 0
        rw [← Poly.toFn_slice, hK_slice0]
        simp [Poly.toFn, Poly.zeval]
      simp [hk, hK_z0]
    · simp [hk]
  have step11_id : paramSlice Φ 0 = id := by
    funext w
    rw [hΦ_eq_13]
    change Φ₁ (Φ₃ (w, 0), 0) = w
    rw [hΦ₃_slice0, hΦ₁_slice0]
  -- Step 12: Unitriangularity and tail identity for k ≥ v
  have hT_uni : ∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
      DependsOnZParamFrom (k.val + 1) τ ∧
      ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k + Poly.toFnParam τ (z, θ) := by
    intro k
    by_cases hk0 : k.val = 0
    · refine ⟨G, ?_, fun z θ => ?_⟩
      · rw [hk0]; exact ha.2.2.2.1
      · dsimp only [T]; simp [hk0]
    · by_cases hkp : k.val ≤ p
      · refine ⟨0, dependsOnZParam_zero _, fun z θ => ?_⟩
        dsimp only [T]; simp [hk0, hkp]
      · by_cases hkv : k.val < v
        · have hk1 : p + 1 ≤ k.val := by omega
          refine ⟨Gk k - Poly.zParam k, ?_, fun z θ => ?_⟩
          · have hsum_z : (∑ j : Fin n, d k j • Poly.zParam j) =
                (Poly.zParam k : Poly (Fin n ⊕ Fin N)) := by
              rw [Finset.sum_eq_single k]
              · rw [(hGk_d k hk1 hkv).2 k, ite_true rfl, one_smul]
              · intro j _ hjk
                rw [(hGk_d k hk1 hkv).2 j, ite_false (Ne.symm hjk), zero_smul]
              · intro h; exact absurd (Finset.mem_univ k) h
            have hdep_lam := (hc.2 k hk1 hkv).2.2.2.2.2.2.2.2.1
            rw [hsum_z] at hdep_lam
            refine hdep_lam.mono fun j hj => ?_
            change Ls.lam k < Ls.lam j at hj
            change k.val + 1 ≤ j.val
            by_contra hle
            have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
            have hle_lam : Ls.lam j ≤ Ls.lam k := Ls.base.mono hjk
            linarith
          · dsimp only [T]
            rw [ite_false hk0, ite_false hkp, ite_true hkv,
              toFnParam_sub, Poly.toFnParam_zParam]
            ring
        · refine ⟨0, dependsOnZParam_zero _, fun z θ => ?_⟩
          dsimp only [T]
          simp [hk0, hkp, hkv, Matrix.one_apply]
  have hT_tail : ∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k := by
    intro k hkv z θ
    have hk0 : k.val ≠ 0 := by have := F.hpv; omega
    have hkp : ¬(k.val ≤ p) := by have := F.hpv; omega
    have hnot_lt : ¬(k.val < v) := by omega
    dsimp only [T]
    simp [hk0, hkp, hnot_lt, Matrix.one_apply]
  obtain ⟨S₁, hS₁_uni, _, _, _, hS₁_eq, hS₁_tail⟩ := unitriangular.2.1 T hT_uni
  have hΦ₁_uni : ∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
      DependsOnZParamFrom (k.val + 1) τ ∧
      ∀ (w : Cn n) (θ : Cn N), Φ₁ (w, θ) k = w k + Poly.toFnParam τ (w, θ) := by
    dsimp only [Φ₁]; rwa [← hS₁_eq]
  have hΦ₁_tail : ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ₁ (w, θ) k = w k := by
    dsimp only [Φ₁]; rw [← hS₁_eq]; exact hS₁_tail v hT_tail
  have hΦ₃_uni : ∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
      DependsOnZParamFrom (k.val + 1) τ ∧
      ∀ (w : Cn n) (θ : Cn N), Φ₃ (w, θ) k = w k + Poly.toFnParam τ (w, θ) := by
    intro k
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · refine ⟨-K ⟨k.val - 1, by omega⟩, ?_, fun w θ => ?_⟩
      · refine (dependsOnZParam_neg (hKH ⟨k.val - 1, by omega⟩).2.2.1).mono fun m hm => ?_
        change p + 1 ≤ m.val at hm; change k.val + 1 ≤ m.val; omega
      · dsimp only [Φ₃]
        change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
          w k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) (w, θ) else w k) = _
        rw [dite_true hk, toFnParam_neg, ← sub_eq_add_neg]
    · refine ⟨0, dependsOnZParam_zero _, fun w θ => ?_⟩
      dsimp only [Φ₃]; simp [hk]
  have hΦ₃_tail : ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ₃ (w, θ) k = w k := by
    intro k hkv w θ
    have hk : ¬(1 ≤ k.val ∧ k.val ≤ p) := by have := F.hpv; omega
    dsimp only [Φ₃]; simp [hk]
  have step12_uni : ∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
      DependsOnZParamFrom (k.val + 1) τ ∧
      ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k + Poly.toFnParam τ (w, θ) := by
    rw [hΦ_eq_13]
    exact unitriangular.1 Φ₁ Φ₃ hΦ₁_uni hΦ₃_uni
  have step12_tail : ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k := by
    rw [hΦ_eq_13]
    exact unitriangular.2.2 v Φ₁ Φ₃ hΦ₁_tail hΦ₃_tail
  -- Step 13: Supplement (d) — paramSlice Φ θ ∈ Λnat.kmaps
  refine ⟨step11_id, step12_tail, step12_uni, ?_⟩
  intro Λnat hnat1 hnat2 θ
  obtain ⟨_, _, _, _, hP₁_prop, _, _, _, _, _, _, hP₁_gt⟩ := (KmapStructure Ls hΦ₁_mem).1
  have hΦ₁_pp_proj : ∀ (u : Cn n) (m : Fin n), p + 1 ≤ m.val →
      Φ₁ (u, θ) m = Φ₁ (projCoords {q : Fin n | p + 1 ≤ q.val} u, θ) m := by
    intro u m hm
    have h2lt : (2 : ℝ) < Ls.lam m := by linarith [h3 m hm]
    have hdep_m : DependsOnZParamFrom (p + 1) _ :=
      (hP₁_gt 2 (by norm_num) m h2lt).mono fun j hj =>
        (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp hj
    rw [congrFun (hP₁_prop m).2.2.1 (u, θ), congrFun (hP₁_prop m).2.2.1 (projCoords _ u, θ),
      hdep_m.toFnParam_projCoords u θ]
  have hrecip_nat0 : Λnat.recip i₀ = 1 := by
    change (Λnat i₀)⁻¹ = 1
    rw [hnat1 i₀ (by have := F.hpv; dsimp [i₀]; omega), h1 F.hn, inv_one]
  have hrecip_nat_mid : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λnat.recip j = 1 / 2 := by
    intro j hj1 hjp
    change (Λnat j)⁻¹ = 1 / 2
    rw [hnat1 j (by have := F.hpv; omega), hp j hj1 hjp]; norm_num
  have hrecip_nat_lt : ∀ k : Fin n, k.val < v → Λnat.recip k = Ls.recip k := by
    intro k hkv; exact congrArg Inv.inv (hnat1 k hkv)
  -- Slice of R₁ at θ lies in Hclass Λnat.recip 1
  let P_hol_θ : Poly (Fin n) := Poly.slice ((1 : ℂ) • Poly.zParam i₀ + G) θ
  let R₁_slice_θ : Poly (Fin n) :=
    P_hol_θ + Poly.conjPoly P_hol_θ + Poly.slice M θ
  have hR₁_slice_eq :
      Poly.slice ((1 : ℂ) • Poly.zParam i₀ + G +
        Poly.conjPoly ((1 : ℂ) • Poly.zParam i₀ + G) + M) θ = R₁_slice_θ := by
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
    ((isHolomorphicInZ_smul (1 : ℂ) (Poly.isHolomorphicInZ_zParam i₀)).add ha.2.2.1).slice θ
  have hPhol_θ_00 : Poly.zcoeff P_hol_θ 0 0 = 0 := by
    have hα : HasNonzeroAlpha ((1 : ℂ) • Poly.zParam i₀ + G) := by
      refine HasNonzeroAlpha.add ?_ ha.2.2.2.2.1
      intro α β γ δ hc
      rw [zcoeffParam_smul, zcoeffParam_zParam] at hc
      by_cases h : α = Pi.single i₀ 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
      · rw [h.1]; intro h0; have := congrFun h0 i₀; simp at this
      · simp [h] at hc
    by_contra hc
    obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
    exact hα 0 0 γ δ hγδ rfl
  -- Step 13(a): P_hol_θ ∈ Hclass Λnat.recip (Λnat.recip i₀)
  have step13a : P_hol_θ ∈ Hclass Λnat.recip (Λnat.recip i₀) := by
    rw [hrecip_nat0]
    refine hclass_of_zcoeff_imp hR₁_hom_nat fun α β hc => ?_
    have hβ : β = 0 := hPhol_θ_isHol α β hc
    subst hβ
    have hα : α ≠ 0 := fun hα0 => by subst hα0; exact hc hPhol_θ_00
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
    exact hc
  -- Step 13(b): Poly.slice (Gk k) θ ∈ Hclass Λnat.recip (Λnat.recip k)
  have step13b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Poly.slice (Gk k) θ ∈ Hclass Λnat.recip (Λnat.recip k) := by
    intro k hk1 hkv
    have hk_c := hc.2 k hk1 hkv
    obtain ⟨Qk, hQk_hom, hQk_fn⟩ := (hnat2 θ).2 k hk1 hkv
    let Rk_slice_θ := Poly.slice (Gk k) θ + Poly.conjPoly (Poly.slice (Gk k) θ) + Poly.slice (Mk k) θ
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
  -- Step 13(c)-(d): paramSlice T θ ∈ Λnat.kmaps and paramSlice Φ₁ θ ∈ Λnat.kmaps
  have hT_nat : paramSlice T θ ∈ Λnat.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, hT_mem.2.2 θ⟩
    by_cases hk0 : k.val = 0
    · have hk_eq : k = i₀ := Fin.ext hk0
      rw [hk_eq]
      refine ⟨P_hol_θ, step13a, hPhol_θ_isHol, ?_⟩
      funext z
      dsimp only [P_hol_θ, T]
      rw [Poly.toFn_slice]
      change (if i₀.val = 0 then _ else _) =
        Poly.toFnParam ((1 : ℂ) • Poly.zParam i₀ + G) (z, θ)
      have hi₀0 : i₀.val = 0 := rfl
      rw [ite_true hi₀0, Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam]
    · by_cases hkp : k.val ≤ p
      · refine ⟨Poly.z k, z_mem_hclass_fn Λnat.recip k, isHolomorphic_z_fn k, ?_⟩
        funext z
        dsimp only [T]
        simp [hk0, hkp, Poly.toFn]
      · by_cases hkv : k.val < v
        · refine ⟨Poly.slice (Gk k) θ, step13b k (by omega) hkv,
            (hc.2 k (by omega) hkv).2.1.slice θ, ?_⟩
          funext z
          rw [Poly.toFn_slice]
          dsimp only [T]
          simp [hk0, hkp, hkv]
        · refine ⟨Poly.z k, z_mem_hclass_fn Λnat.recip k, isHolomorphic_z_fn k, ?_⟩
          funext z
          dsimp only [T]
          simp [hk0, hkp, hkv, Matrix.one_apply, Poly.toFn]
  have hΦ₁_nat : paramSlice Φ₁ θ ∈ Λnat.kmaps := by
    change paramSlice (kmapInv T) θ ∈ Λnat.kmaps
    rw [paramSlice_kmapInv]
    exact ((lem51 Λnat).2 (paramSlice T θ) hT_nat).2
  -- Step 13(e): Poly.slice (A j) θ ∈ Hclass Λnat.recip (1 / 2)
  have step13e : ∀ j : Fin p, Poly.slice (A j) θ ∈ Hclass Λnat.recip (1 / 2) := by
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
    rw [hβ_split, wt_add, wt_single_zero,
      hrecip_nat_mid (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)] at hwt1
    linarith
  -- Step 13(f): Poly.slice (K i) θ ∈ Hclass Λnat.recip (1 / 2)
  have step13f : ∀ i : Fin p, Poly.slice (K i) θ ∈ Hclass Λnat.recip (1 / 2) := by
    let Ls_nat : ParamWeight n := ⟨Λnat, 1, zero_lt_one⟩
    let Φ₁_z : Cn n × Cn 0 → Cn n := fun x => paramSlice Φ₁ θ x.1
    have hΦ₁_z_mem : Φ₁_z ∈ Ls_nat.kmaps 0 :=
      (mem_KmapsParam_zero_iff Λnat.recip_pos 1 Φ₁_z).mpr hΦ₁_nat
    intro i
    let g_z : Cn n × Cn 0 → ℂ := fun x => Poly.toFn (Poly.slice (A i) θ) x.1
    have hg_z_mem : g_z ∈ Ls_nat.hclassFn 0 (1 / 2) :=
      (mem_HclassParamFn_zero_iff Λnat.recip 1 (1 / 2) g_z).mpr
        ⟨Poly.slice (A i) θ, step13e i, rfl⟩
    have hpull_z := (pullbackClasses Ls_nat hΦ₁_z_mem).1 (1 / 2) g_z hg_z_mem
    obtain ⟨Q_pull, hQ_pull_hom, hQ_pull_fn⟩ :=
      (mem_HclassParamFn_zero_iff Λnat.recip 1 (1 / 2) _).mp hpull_z
    have hfn_eq : Poly.toFn (Poly.conjPoly (Poly.slice (K i) θ) + Poly.slice (H i) θ) =
        Poly.toFn Q_pull := by
      funext u
      rw [← hQ_pull_fn, ← slice_conjPoly, ← Poly.slice_add, Poly.toFn_slice]
      change Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
        Poly.toFn (Poly.slice (A i) θ) (Φ₁ (u, θ))
      rw [hKH_eval_i i u θ, ← toFnParam_eq_toFn_slice]
      have hAi_dep : DependsOnZParamFrom (p + 1) (A i) := (hb.2.2.2.2.2.1 i).2.1
      rw [← hAi_dep.toFnParam_projCoords (Φ₁ (projCoords _ u, θ)) θ,
        ← hAi_dep.toFnParam_projCoords (Φ₁ (u, θ)) θ]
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
  -- Step 13(g)-(h): paramSlice Φ₃ θ ∈ Λnat.kmaps, hence paramSlice Φ θ ∈ Λnat.kmaps
  have hΦ₃_nat : paramSlice Φ₃ θ ∈ Λnat.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, hΦ₃_mem.2.2 θ⟩
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · let idx : Fin p := ⟨k.val - 1, by omega⟩
      have hrec : Λnat.recip k = 1 / 2 := hrecip_nat_mid k hk.1 hk.2
      refine ⟨Poly.z k - Poly.slice (K idx) θ, ?_,
        isHolomorphic_sub_fn (isHolomorphic_z_fn k) ((hKH idx).2.1.slice θ), ?_⟩
      · rw [hrec]
        exact hclass_sub_fn (hrec ▸ z_mem_hclass_fn Λnat.recip k) (step13f idx)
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
  rw [hΦ_eq_13, paramSlice_kmapComp]
  exact (lem51 Λnat).1 (paramSlice Φ₁ θ) hΦ₁_nat (paramSlice Φ₃ θ) hΦ₃_nat

/-- [c84:aux:W2-normalization] Uniform-in-parameters normalization of `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` (when
`r_1(·, 0)` is plurisubharmonic) by `Φ = Φ^{(1)} ∘ Φ^{(2)} ∘ Φ^{(3)} ∈ 𝒦(Λ*)` with `z`-mixed
remainders, together with the unitriangular / `Λ^♮`-natural supplement when `ℬ_v(0)` is normalized. -/
theorem normalization {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1) :
    let Normalizes : (Cn n × Cn N → Cn n) → Prop := fun Φ =>
      Φ ∈ Ls.kmaps N ∧
      ∃ (F' : ParamFamily n N p v) (f : Fin n → Poly (Fin n ⊕ Fin N)),
        F'.toParamData = F.toParamData.pullback Φ ∧
        F' ∈ Ls.homogFamily N p v ∧
        (∀ i : Fin n, i.val < v → IsZMixedParam (f i)) ∧
        (∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
          ∀ (w : Cn n) (θ : Cn N),
            cplx (F'.r k) (w, θ) =
              ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ)) ∧
        (∀ (w : Cn n) (θ : Cn N),
          cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
            ((2 * (w ⟨0, F'.hn⟩).re +
              ∑ j : Fin p,
                ‖w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
            ∑ j : Fin p,
              ((2 * (w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
                Poly.toFnParam
                  (f ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩) (w, θ)).re : ℝ) : ℂ))
    (∃ Φ : Cn n × Cn N → Cn n, Normalizes Φ) ∧
    ((F.slice 0).IsNormalized →
      ∃ Φ : Cn n × Cn N → Cn n,
        Normalizes Φ ∧
        paramSlice Φ 0 = id ∧
        (∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k) ∧
        (∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
          DependsOnZParamFrom (k.val + 1) τ ∧
          ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k + Poly.toFnParam τ (w, θ)) ∧
        (∀ Λnat : CnWeight n,
          (∀ j : Fin n, j.val < v → Λnat j = Ls.lam j) →
          (∀ θ : Cn N,
            cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
            ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
              cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k)) →
          ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps)) ∧
    (∀ (a : ℂ) (G M M₀ : Poly (Fin n ⊕ Fin N))
        (C : Matrix (Fin p) (Fin p) ℂ)
        (A : Fin p → Poly (Fin n ⊕ Fin N))
        (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
        (d D : Matrix (Fin n) (Fin n) ℂ)
        (B : Matrix (Fin p) (Fin p) ℂ),
      (a ≠ 0 ∧ G ∈ Ls.hclass N 1 ∧ G.IsHolomorphicInZ ∧ DependsOnZParamFrom 1 G ∧
        (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
        M ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom 1 M ∧ IsZMixedParam M ∧ M = Poly.conjPoly M ∧
        cplx (F.r ⟨0, F.hn⟩) =
          Poly.toFnParam
            (a • Poly.zParam ⟨0, F.hn⟩ + G +
              Poly.conjPoly (a • Poly.zParam ⟨0, F.hn⟩ + G) + M)) →
      (C.PosDef ∧ M₀ ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom (p + 1) M₀ ∧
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
          M₀) →
      ((∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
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
          cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k)) →
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D →
      IsUnit D →
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j) →
      IsUnit B →
      B.transpose * C * B.map conj = 1 →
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
      T ∈ Ls.kmaps N ∧ Φ₁ ∈ Ls.kmaps N ∧ Φ₂ ∈ Ls.kmaps N ∧
      ∃ K H : Fin p → Poly (Fin n ⊕ Fin N),
        (∀ i : Fin p,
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
                    (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ)) ∧
        let Φ₃ : Cn n × Cn N → Cn n := fun x =>
          Cn.mk fun k =>
            if hk : 1 ≤ k.val ∧ k.val ≤ p then
              x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
            else x.1 k
        Φ₃ ∈ Ls.kmaps N ∧ Normalizes (kmapComp Φ₁ (kmapComp Φ₂ Φ₃))) := by
  intro Normalizes
  have hconj3 := fun a G M M₀ C A Gk Mk d D B ha hb hc hD_diag hD_unit hD_ext hB_unit hB_cong =>
    core_construction Ls h1 hp h3 F hF a G M M₀ C A Gk Mk d D B
      ha hb hc hD_diag hD_unit hD_ext hB_unit hB_cong
  obtain ⟨a, G, M, M₀, C, A, Gk, Mk, d, ha', hb', hc', hli⟩ :=
    «structure» Ls h1 hp h3 F hF hpsh
  have ha : a ≠ 0 ∧ G ∈ Ls.hclass N 1 ∧ G.IsHolomorphicInZ ∧ DependsOnZParamFrom 1 G ∧
      (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
      M ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom 1 M ∧ IsZMixedParam M ∧ M = Poly.conjPoly M ∧
      cplx (F.r ⟨0, F.hn⟩) =
        Poly.toFnParam
          (a • Poly.zParam ⟨0, F.hn⟩ + G +
            Poly.conjPoly (a • Poly.zParam ⟨0, F.hn⟩ + G) + M) :=
    ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1,
     ha'.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.1,
     ha'.2.2.2.2.2.2.2.2.2.1, ha'.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hb : C.PosDef ∧ M₀ ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom (p + 1) M₀ ∧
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
        M₀ :=
    ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1,
     hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2⟩
  have hc : (∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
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
        cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k) :=
    ⟨hc'.1, fun k hk1 hkv =>
      let h := hc'.2 k hk1 hkv
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  refine ⟨?_, ?_, hconj3⟩
  · -- Conjunct 1: Steps 1–10 via `structure`, `exists_block_completion`, `hermitianCongruence`
    obtain ⟨D, hD_diag, hD_unit, hD_ext⟩ := exists_block_completion Ls h3 hc.1 hli
    obtain ⟨B, hB_unit, _, hB_cong, _⟩ := Catlin.Cited.hermitianCongruence hb.1
    obtain ⟨_, _, _, K, H, _, _, hNorm⟩ :=
      hconj3 a G M M₀ C A Gk Mk d D B ha hb hc hD_diag hD_unit hD_ext hB_unit hB_cong
    exact ⟨_, hNorm⟩
  · -- Conjunct 2: Supplements (c) and (d) when `(F.slice 0).IsNormalized` (Steps 11–13)
    intro hnorm0
    obtain ⟨ha1, hG0, hC1, hA0_mix, hGk_d⟩ :=
      slice_zero_normalized_props Ls h1 hp F hnorm0 a G M M₀ C A Gk Mk d ha hb hc
    subst ha1
    subst hC1
    have hD1_diag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ))
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
      intro k j hne
      have hkj : k ≠ j := fun h => hne (h ▸ rfl)
      simp [hkj]
    have hD1_ext : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℂ) k j = d k j := by
      intro k hk1 hkv j
      rw [(hGk_d k hk1 hkv).2 j, Matrix.one_apply]
    have hB1_cong :
        (1 : Matrix (Fin p) (Fin p) ℂ).transpose * (1 : Matrix (Fin p) (Fin p) ℂ) *
          (1 : Matrix (Fin p) (Fin p) ℂ).map conj = 1 := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul]
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨hT_mem, _, _, K, H, hKH, hΦ₃_mem, hNorm⟩ :=
      hconj3 1 G M M₀ 1 A Gk Mk d 1 1 ha hb hc
        hD1_diag isUnit_one hD1_ext isUnit_one hB1_cong
    obtain ⟨hId, hTail, hUni, hNat⟩ :=
      supplement_cd Ls h1 hp h3 F G M M₀ 1 A Gk Mk d K H
        ha hb hc hG0 hA0_mix hGk_d hT_mem hKH hΦ₃_mem
    exact ⟨_, hNorm, hId, hTail, hUni, hNat⟩

end Catlin.C84.W2

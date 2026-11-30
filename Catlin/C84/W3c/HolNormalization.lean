import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Structure
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.KmapStructure
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W2a.KmapComp
import Catlin.C84.W2a.Unitriangular
import Catlin.C84.W2a.Lem66
import Catlin.C84.W3c.LinCoeffHol
import Catlin.Cited.BasisExtension
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.HermitianCongruence
import Catlin.Cited.PolyIdentity
import Catlin.Cited.PshHolomorphicPullback
import Catlin.Standard.Polynomials.PolyDomain
import Catlin.Standard.Holomorphic.WirtingerChainParam
import Catlin.Standard.Psh.PshHolomorphicPullback

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W3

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
  apply Complex.ext <;> simp [two_mul]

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

private theorem zcoeffParam_zero {n N : ℕ} (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p - q) α β γ δ =
      Poly.zcoeffParam p α β γ δ - Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_neg {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (-p) α β γ δ = -Poly.zcoeffParam p α β γ δ := by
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

private theorem conjPoly_mul_param {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) :
    Poly.conjPoly (p * q) = Poly.conjPoly p * Poly.conjPoly q := by
  apply Poly.toFnParam_injective
  funext x
  rw [Poly.toFnParam_conjPoly, Poly.toFnParam_mul, map_mul,
    ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_mul]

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

private theorem zcoeffParam_pderivZ_inl {n N : ℕ} (j : Fin n) (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.pderivZ (Sum.inl j) p) α β γ δ =
      Poly.zcoeffParam p (α + Pi.single j 1) β γ δ * ((α j : ℂ) + 1) := by
  classical
  change Poly.zcoeff (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) p)
      (Sum.elim α γ) (Sum.elim β δ) = _
  rw [Poly.zcoeff_pderivZ]
  have hsum : Sum.elim α γ + Pi.single (Sum.inl j) 1 = Sum.elim (α + Pi.single j 1) γ := by
    ext x
    rcases x with i | l <;> simp [Pi.single_apply]
  rw [hsum]
  rfl

open Classical in
private noncomputable def filterP {n N : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ s ∈ p.support,
    if P (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
         (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l))) then
      MvPolynomial.monomial s (p.coeff s)
    else 0

open Classical in
private theorem zcoeffParam_filterP {n N : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (filterP P p) α β γ δ =
      if P α β γ δ then Poly.zcoeffParam p α β γ δ else 0 := by
  unfold filterP Poly.zcoeffParam Poly.zcoeff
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

private theorem filterP_mem_hclass {n N : ℕ} (Ls : W2.ParamWeight n) {t : ℝ}
    {f : Poly (Fin n ⊕ Fin N)} (hf : f ∈ Ls.hclass N t)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) :
    filterP P f ∈ Ls.hclass N t := by
  classical
  refine (W2.monomialCalculus Ls f 0 t 0).2.2.2.2.1 hf (filterP P f) fun α β γ δ => ?_
  rw [zcoeffParam_filterP]
  by_cases hP : P α β γ δ <;> simp [hP]

private theorem dependsOnZParam_filterP {n N : ℕ} {S : Set (Fin n)}
    {p : Poly (Fin n ⊕ Fin N)} (hp : W2.DependsOnZParam S p)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) :
    W2.DependsOnZParam S (filterP P p) := by
  intro α β γ δ hc
  rw [zcoeffParam_filterP] at hc
  by_cases hP : P α β γ δ
  · rw [ite_true hP] at hc
    exact hp α β γ δ hc
  · rw [ite_false hP] at hc; exact absurd rfl hc

private noncomputable def thetaSliceHom {n N : ℕ} :
    Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin N) :=
  MvPolynomial.aeval
    (Sum.elim (Sum.elim (fun _ => (0 : Poly (Fin N))) Poly.z)
              (Sum.elim (fun _ => (0 : Poly (Fin N))) Poly.zbar))

private theorem toFn_thetaSliceHom {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.toFn (thetaSliceHom p) θ = Poly.toFnParam p (0, θ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [thetaSliceHom, Poly.toFn]
  | add p q hp hq =>
    simp only [map_add, Poly.toFn, Poly.zeval_add] at hp hq ⊢
    rw [hp, hq]
    simp
  | mul_X p s hp =>
    simp only [map_mul, Poly.toFn, Poly.zeval_mul] at hp ⊢
    rw [hp]
    have hX : Poly.zeval (thetaSliceHom (MvPolynomial.X s)) (fun l => θ l) =
        Poly.zeval (MvPolynomial.X s : Poly (Fin n ⊕ Fin N))
          (Sum.elim (fun _ : Fin n => (0 : ℂ)) fun l => θ l) := by
      rcases s with (j | l) | (j | l) <;>
        simp [thetaSliceHom, Poly.zeval, Poly.z, Poly.zbar]
    rw [hX]
    simp [Poly.toFnParam]

private theorem prod_z_zbar_fin {N : ℕ} (γ δ : Fin N → ℕ) :
    (∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ l) *
        (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ l) =
      Poly.zmono γ δ := by
  classical
  let f : Fin N ⊕ Fin N → ℕ := Sum.elim γ δ
  have hmon : ∀ (S : Finset (Fin N ⊕ Fin N)),
      (∏ s ∈ S, (MvPolynomial.X s : Poly (Fin N)) ^ f s) =
        MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s (f s)) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  have hu := hmon Finset.univ
  rw [Fintype.prod_sum_type] at hu
  have hsum : (∑ s : Fin N ⊕ Fin N, Finsupp.single s (f s)) = Poly.biIdx γ δ := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases t <;> rfl
  rw [hsum] at hu
  exact hu

open Classical in
private theorem zcoeff_thetaSliceHom {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (thetaSliceHom p) γ δ = Poly.zcoeffParam p 0 0 γ δ := by
  conv_lhs => rw [p.as_sum]
  rw [show thetaSliceHom (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) =
      ∑ s ∈ p.support, thetaSliceHom (MvPolynomial.monomial s (p.coeff s)) from
    map_sum thetaSliceHom _ _]
  simp only [Poly.zcoeff, MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim (0 : Fin n → ℕ) δ)
  have hterm : ∀ s : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (thetaSliceHom (MvPolynomial.monomial s (p.coeff s))).coeff (Poly.biIdx γ δ) =
        if s = d₀ then p.coeff d₀ else 0 := by
    intro s
    let α' : Fin n → ℕ := fun j => s (Sum.inl (Sum.inl j))
    let β' : Fin n → ℕ := fun j => s (Sum.inr (Sum.inl j))
    let γ' : Fin N → ℕ := fun l => s (Sum.inl (Sum.inr l))
    let δ' : Fin N → ℕ := fun l => s (Sum.inr (Sum.inr l))
    have hs_idx : s = Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') := by
      ext x; rcases x with (j | l) | (j | l) <;> rfl
    have heval : thetaSliceHom (MvPolynomial.monomial s (p.coeff s)) =
        MvPolynomial.C (p.coeff s) *
          ((∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) * (∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) *
           ((∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j) * (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l))) := by
      unfold thetaSliceHom
      rw [hs_idx, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
        Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [Poly.biIdx_inl, Poly.biIdx_inr]
    rw [heval]
    have h0pow : (∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) *
        (∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j) =
        if α' = 0 ∧ β' = 0 then 1 else 0 := by
      by_cases hab : α' = 0 ∧ β' = 0
      · obtain ⟨hα, hβ⟩ := hab
        simp [hα, hβ]
      · rw [ite_false hab]
        by_cases hα : α' = 0
        · have hβ : β' ≠ 0 := fun h => hab ⟨hα, h⟩
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
          have hp2 : (∏ m : Fin n, (0 : Poly (Fin N)) ^ β' m) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
          rw [hp2, mul_zero]
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
          have hp1 : (∏ m : Fin n, (0 : Poly (Fin N)) ^ α' m) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
          rw [hp1, zero_mul]
    have hmon_prod : (∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) *
          (∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) *
          ((∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j) *
          (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l)) =
        ((∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) *
          (∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j)) *
          ((∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) *
          (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l)) := by ring
    rw [hmon_prod, h0pow, prod_z_zbar_fin]
    by_cases hab : α' = 0 ∧ β' = 0
    · rw [ite_true hab, one_mul, MvPolynomial.coeff_C_mul]
      change p.coeff s * Poly.zcoeff (Poly.zmono γ' δ') γ δ = _
      rw [Poly.zcoeff_zmono]
      by_cases hgd : γ' = γ ∧ δ' = δ
      · have hseq : s = d₀ := by
          rw [hs_idx, hab.1, hab.2, hgd.1, hgd.2]
        simp [hgd, hseq]
      · have hsne : s ≠ d₀ := by
          intro hseq
          apply hgd
          refine ⟨funext fun l => ?_, funext fun l => ?_⟩
          · rw [hs_idx] at hseq
            have := congrArg (fun d => d (Sum.inl (Sum.inr l))) hseq
            simpa [Poly.biIdx_inl, d₀] using this
          · rw [hs_idx] at hseq
            have := congrArg (fun d => d (Sum.inr (Sum.inr l))) hseq
            simpa [Poly.biIdx_inr, d₀] using this
        simp [hgd, hsne]
    · have hsne : s ≠ d₀ := by
        intro hseq
        apply hab
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · change α' j = 0; rw [hs_idx] at hseq
          have := congrArg (fun d => d (Sum.inl (Sum.inl j))) hseq
          simpa [Poly.biIdx_inl, d₀] using this
        · change β' j = 0; rw [hs_idx] at hseq
          have := congrArg (fun d => d (Sum.inr (Sum.inl j))) hseq
          simpa [Poly.biIdx_inr, d₀] using this
      simp [hab, hsne]
  rw [Finset.sum_congr rfl fun s _ => hterm s,
    sum_ite_eq_fn p.support d₀ (fun _ => p.coeff d₀)]
  by_cases hmem : d₀ ∈ p.support
  · rw [ite_true hmem]; rfl
  · rw [ite_false hmem]; exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private def HasNonzeroAlpha {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → α ≠ 0

private def HasNonzeroBeta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → β ≠ 0

private def HasNonzeroDelta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → δ ≠ 0

private def HasNonzeroBetaOrDelta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → β ≠ 0 ∨ δ ≠ 0

private theorem hasNonzeroAlpha_zero {n N : ℕ} :
    HasNonzeroAlpha (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc; rw [zcoeffParam_zero] at hc; exact absurd rfl hc

private theorem hasNonzeroBeta_zero {n N : ℕ} :
    HasNonzeroBeta (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc; rw [zcoeffParam_zero] at hc; exact absurd rfl hc

private theorem hasNonzeroDelta_zero {n N : ℕ} :
    HasNonzeroDelta (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc; rw [zcoeffParam_zero] at hc; exact absurd rfl hc

private theorem hasNonzeroBetaOrDelta_zero {n N : ℕ} :
    HasNonzeroBetaOrDelta (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc; rw [zcoeffParam_zero] at hc; exact absurd rfl hc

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

private theorem HasNonzeroDelta.add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroDelta p) (hq : HasNonzeroDelta q) : HasNonzeroDelta (p + q) := by
  intro α β γ δ hc
  rw [zcoeffParam_add] at hc
  by_cases hp0 : Poly.zcoeffParam p α β γ δ = 0
  · rw [hp0, zero_add] at hc; exact hq α β γ δ hc
  · exact hp α β γ δ hp0

private theorem HasNonzeroBetaOrDelta.add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBetaOrDelta p) (hq : HasNonzeroBetaOrDelta q) :
    HasNonzeroBetaOrDelta (p + q) := by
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

private theorem HasNonzeroDelta.smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroDelta p) : HasNonzeroDelta (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem HasNonzeroBetaOrDelta.smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBetaOrDelta p) : HasNonzeroBetaOrDelta (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem HasNonzeroAlpha.sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, HasNonzeroAlpha (f i)) :
    HasNonzeroAlpha (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasNonzeroAlpha_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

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

private theorem HasNonzeroDelta.sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, HasNonzeroDelta (f i)) :
    HasNonzeroDelta (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasNonzeroDelta_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem HasNonzeroBetaOrDelta.sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, HasNonzeroBetaOrDelta (f i)) :
    HasNonzeroBetaOrDelta (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasNonzeroBetaOrDelta_zero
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

private theorem HasNonzeroDelta.mul_left {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroDelta p) (q : Poly (Fin n ⊕ Fin N)) : HasNonzeroDelta (p * q) := by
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
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (hp α₁ β₁ γ₁ δ₁ hc₁)
  intro hδ0
  have h0 : δ l = 0 := congrFun hδ0 l
  have hadd := congrArg (fun d => d (Sum.inr (Sum.inr l))) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inr, Sum.elim_inr] at hadd
  change δ₁ l + _ = δ l at hadd
  change δ₁ l ≠ 0 at hl
  omega

private theorem HasNonzeroBetaOrDelta.mul_left {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBetaOrDelta p) (q : Poly (Fin n ⊕ Fin N)) : HasNonzeroBetaOrDelta (p * q) := by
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
  rcases hp α₁ β₁ γ₁ δ₁ hc₁ with hβ₁ | hδ₁
  · left
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ₁
    intro hβ0
    have h0 : β i = 0 := congrFun hβ0 i
    have hadd := congrArg (fun d => d (Sum.inr (Sum.inl i))) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inr, Sum.elim_inl] at hadd
    change β₁ i + _ = β i at hadd
    change β₁ i ≠ 0 at hi
    omega
  · right
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hδ₁
    intro hδ0
    have h0 : δ l = 0 := congrFun hδ0 l
    have hadd := congrArg (fun d => d (Sum.inr (Sum.inr l))) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inr, Sum.elim_inr] at hadd
    change δ₁ l + _ = δ l at hadd
    change δ₁ l ≠ 0 at hl
    omega

private theorem HasNonzeroAlpha.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroAlpha q) : HasNonzeroAlpha (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem HasNonzeroBeta.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroBeta q) : HasNonzeroBeta (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem HasNonzeroDelta.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroDelta q) : HasNonzeroDelta (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem HasNonzeroBetaOrDelta.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroBetaOrDelta q) : HasNonzeroBetaOrDelta (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem hasNonzeroBeta_conjPoly_iff {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    HasNonzeroBeta (Poly.conjPoly p) ↔ HasNonzeroAlpha p := by
  constructor
  · intro hp α β γ δ hc
    refine hp β α δ γ ?_
    rw [zcoeffParam_conjPoly]
    intro h0; exact hc (by simpa using congrArg conj h0)
  · intro hp α β γ δ hc
    rw [zcoeffParam_conjPoly] at hc
    exact hp β α δ γ (fun h0 => hc (by simp [h0]))

private theorem hasNonzeroAlpha_conjPoly_iff {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    HasNonzeroAlpha (Poly.conjPoly p) ↔ HasNonzeroBeta p := by
  constructor
  · intro hp α β γ δ hc
    refine hp β α δ γ ?_
    rw [zcoeffParam_conjPoly]
    intro h0; exact hc (by simpa using congrArg conj h0)
  · intro hp α β γ δ hc
    rw [zcoeffParam_conjPoly] at hc
    exact hp β α δ γ (fun h0 => hc (by simp [h0]))

private theorem isZMixedParam_mul_of_alpha_beta {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (hq : HasNonzeroBeta q) : W2.IsZMixedParam (p * q) :=
  fun α β γ δ hc => ⟨(hp.mul_left q) α β γ δ hc, (hq.mul_right p) α β γ δ hc⟩

private theorem withoutPureTerms_of_alpha_betaOrDelta {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hα : HasNonzeroAlpha p) (hβδ : HasNonzeroBetaOrDelta p) : W2.WithoutPureTerms p := by
  rw [W2.withoutPureTerms_param_iff]
  intro α β γ δ hc hpure
  rcases hpure with ⟨hβ0, hδ0, _⟩ | ⟨hα0, _⟩
  · rcases hβδ α β γ δ hc with hβ | hδ
    · exact hβ hβ0
    · exact hδ hδ0
  · exact hα α β γ δ hc hα0

private theorem withoutPureTerms_neg {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : W2.WithoutPureTerms p) : W2.WithoutPureTerms (-p) := by
  rw [← neg_one_smul ℂ p]; exact W2.WithoutPureTerms.smul (-1) hp

private theorem withoutPureTerms_sub {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : W2.WithoutPureTerms p) (hq : W2.WithoutPureTerms q) : W2.WithoutPureTerms (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add (withoutPureTerms_neg hq)

private theorem withoutPureTerms_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, W2.WithoutPureTerms (f i)) :
    W2.WithoutPureTerms (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem withoutPureTerms_conjPoly {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : W2.WithoutPureTerms p) : W2.WithoutPureTerms (Poly.conjPoly p) := by
  rw [W2.withoutPureTerms_param_iff] at hp ⊢
  intro α β γ δ hc hpure
  rw [zcoeffParam_conjPoly] at hc
  have hc' : Poly.zcoeffParam p β α δ γ ≠ 0 := fun h0 => hc (by simp [h0])
  apply hp β α δ γ hc'
  rcases hpure with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact Or.inr ⟨rfl, rfl, h⟩
  · exact Or.inl ⟨rfl, rfl, h⟩

private theorem toFnParam_zero_of_hasNonzeroAlpha {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (θ : Cn N) : Poly.toFnParam p (0, θ) = 0 := by
  classical
  rw [← toFn_thetaSliceHom]
  have h0 : thetaSliceHom p = 0 := by
    apply Poly.ext_coeff
    intro γ δ
    change Poly.zcoeff (thetaSliceHom p) γ δ = 0
    rw [zcoeff_thetaSliceHom]
    by_contra hc
    exact hp 0 0 γ δ hc rfl
  rw [h0]
  simp [Poly.toFn, Poly.zeval]

private theorem toFnParam_zero_of_hasNonzeroBeta {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) (θ : Cn N) : Poly.toFnParam p (0, θ) = 0 := by
  classical
  rw [← toFn_thetaSliceHom]
  have h0 : thetaSliceHom p = 0 := by
    apply Poly.ext_coeff
    intro γ δ
    change Poly.zcoeff (thetaSliceHom p) γ δ = 0
    rw [zcoeff_thetaSliceHom]
    by_contra hc
    exact hp 0 0 γ δ hc rfl
  rw [h0]
  simp [Poly.toFn, Poly.zeval]

private theorem hasNonzeroAlpha_of_hol_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hhol : p.IsHolomorphicInZ) (h0 : ∀ θ : Cn N, Poly.toFnParam p (0, θ) = 0) :
    HasNonzeroAlpha p := by
  intro α β γ δ hc hα0
  subst hα0
  have hβ0 : β = 0 := hhol 0 β γ δ hc
  subst hβ0
  have hslice0 : thetaSliceHom p = 0 := by
    refine Catlin.Cited.polyIdentity_open_zero isOpen_univ Set.univ_nonempty fun θ _ => ?_
    rw [toFn_thetaSliceHom]
    exact h0 θ
  have hzc : Poly.zcoeff (thetaSliceHom p) γ δ = 0 := by rw [hslice0]; simp [Poly.zcoeff]
  rw [zcoeff_thetaSliceHom] at hzc
  exact hc hzc

private theorem hasNonzeroBeta_pderivZ_inl {n N : ℕ} (j : Fin n) {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) : HasNonzeroBeta (Poly.pderivZ (Sum.inl j) p) := by
  intro α β γ δ hc
  rw [zcoeffParam_pderivZ_inl] at hc
  exact hp (α + Pi.single j 1) β γ δ (left_ne_zero_of_mul hc)

private theorem zParam_mul_pderivZ_of_deg_one {n N : ℕ} (u : Fin n)
    (q : Poly (Fin n ⊕ Fin N))
    (hq : ∀ α β γ δ, Poly.zcoeffParam q α β γ δ ≠ 0 → α u = 1) :
    Poly.zParam u * Poly.pderivZ (Sum.inl u) q = q := by
  classical
  have hX1 : (MvPolynomial.X (Sum.inl (Sum.inl u)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl u)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.zParam u : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl u)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using hX1
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [Poly.pderivZ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_ne : q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hs_idx : Poly.biIdx
      (Sum.elim (fun j => s (Sum.inl (Sum.inl j))) (fun l => s (Sum.inl (Sum.inr l))))
      (Sum.elim (fun j => s (Sum.inr (Sum.inl j))) (fun l => s (Sum.inr (Sum.inr l)))) = s := by
    ext x; rcases x with (j | l) | (j | l) <;> rfl
  have hzc : Poly.zcoeffParam q
      (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
      (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l))) ≠ 0 := by
    rwa [Poly.zcoeffParam, Poly.zcoeff, hs_idx]
  have hsv : s (Sum.inl (Sum.inl u)) = 1 := hq _ _ _ _ hzc
  rw [hX, MvPolynomial.pderiv_monomial, MvPolynomial.monomial_mul_monomial, hsv]
  simp only [Nat.cast_one, mul_one, one_mul]
  refine congrArg (fun d => MvPolynomial.monomial d (q.coeff s)) ?_
  ext x
  rw [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hxv : x = Sum.inl (Sum.inl u)
  · subst hxv
    simp [hsv]
  · have hsingle0 : (Finsupp.single (Sum.inl (Sum.inl u)) 1 :
        ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) x = 0 := by
      simp [hxv]
    rw [hsingle0]
    omega

private theorem fin_sum_eq_one_iff {p : ℕ} (f : Fin p → ℕ) :
    (∑ i : Fin p, f i) = 1 ↔ ∃ i : Fin p, f i = 1 ∧ ∀ j : Fin p, j ≠ i → f j = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin p)), f i ≠ 0 := by
      by_contra hno
      have h0 : (∑ i : Fin p, f i) = 0 :=
        Finset.sum_eq_zero fun i hi => Classical.not_not.mp fun hne => hno ⟨i, hi, hne⟩
      omega
    obtain ⟨i, _, hi_ne⟩ := hex
    have herase := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    rw [hsum] at herase
    have hfi : f i = 1 := by omega
    have hrem : (∑ j ∈ Finset.univ.erase i, f j) = 0 := by omega
    refine ⟨i, hfi, fun j hji => ?_⟩
    exact Nat.eq_zero_of_le_zero
      (hrem ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  · rintro ⟨i, hfi, hall⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hfi]
    have hrem : (∑ j ∈ Finset.univ.erase i, f j) = 0 :=
      Finset.sum_eq_zero fun j hj => hall j (Finset.mem_erase.mp hj).1
    omega

private theorem dependsOnZParam_iff_support {n N : ℕ} (S : Set (Fin n))
    (p : Poly (Fin n ⊕ Fin N)) :
    W2.DependsOnZParam S p ↔
      ∀ d ∈ p.support, ∀ i : Fin n, i ∉ S →
        d (Sum.inl (Sum.inl i)) = 0 ∧ d (Sum.inr (Sum.inl i)) = 0 := by
  constructor
  · intro hp d hd i hi
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hbi : Poly.biIdx
        (Sum.elim (fun j => d (Sum.inl (Sum.inl j))) (fun l => d (Sum.inl (Sum.inr l))))
        (Sum.elim (fun j => d (Sum.inr (Sum.inl j))) (fun l => d (Sum.inr (Sum.inr l)))) = d := by
      ext s; rcases s with (j | l) | (j | l) <;> rfl
    exact hp _ _ _ _ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]) i hi
  · intro h α β γ δ hc i hi
    have hmem : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr hc
    simpa [Poly.biIdx_inl, Poly.biIdx_inr] using h _ hmem i hi

private theorem dependsOnZParam_C {n N : ℕ} (S : Set (Fin n)) (c : ℂ) :
    W2.DependsOnZParam S (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc i _
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = 0
  · exact ⟨by simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inl i))) h0,
      by simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inl i))) h0⟩
  · simp [Ne.symm h0] at hc

private theorem dependsOnZParam_neg {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : W2.DependsOnZParam S p) : W2.DependsOnZParam S (-p) := by
  intro α β γ δ hc
  rw [zcoeffParam_neg, neg_ne_zero] at hc
  exact hp α β γ δ hc

private theorem dependsOnZParam_sub {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : W2.DependsOnZParam S p) (hq : W2.DependsOnZParam S q) :
    W2.DependsOnZParam S (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add (dependsOnZParam_neg hq)

private theorem dependsOnZParam_smul {n N : ℕ} {S : Set (Fin n)} (c : ℂ)
    {p : Poly (Fin n ⊕ Fin N)} (hp : W2.DependsOnZParam S p) :
    W2.DependsOnZParam S (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem dependsOnZParam_mul {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : W2.DependsOnZParam S p) (hq : W2.DependsOnZParam S q) :
    W2.DependsOnZParam S (p * q) := by
  classical
  rw [dependsOnZParam_iff_support] at hp hq ⊢
  intro d hd i hi
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  obtain ⟨h1a, h1b⟩ := hp d₁ hd₁ i hi
  obtain ⟨h2a, h2b⟩ := hq d₂ hd₂ i hi
  simp only [Finsupp.add_apply]
  exact ⟨by rw [h1a, h2a], by rw [h1b, h2b]⟩

private theorem dependsOnZParam_pow {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : W2.DependsOnZParam S p) (m : ℕ) : W2.DependsOnZParam S (p ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact dependsOnZParam_C S 1
  | succ m ih => rw [pow_succ]; exact dependsOnZParam_mul ih hp

private theorem dependsOnZParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin n)} {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ a ∈ s, W2.DependsOnZParam S (f a)) :
    W2.DependsOnZParam S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_finset_prod {n N : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin n)} {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ a ∈ s, W2.DependsOnZParam S (f a)) :
    W2.DependsOnZParam S (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact dependsOnZParam_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZParam_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_conjPoly {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : W2.DependsOnZParam S p) : W2.DependsOnZParam S (Poly.conjPoly p) := by
  intro α β γ δ hc i hi
  rw [zcoeffParam_conjPoly] at hc
  have hc' : Poly.zcoeffParam p β α δ γ ≠ 0 := fun h0 => hc (by simp [h0])
  obtain ⟨hβ, hα⟩ := hp β α δ γ hc' i hi
  exact ⟨hα, hβ⟩

private theorem dependsOnZParam_theta {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    W2.DependsOnZParam S (Poly.theta l : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  change d ∈ (MvPolynomial.X (Sum.inl (Sum.inr l)) : Poly (Fin n ⊕ Fin N)).support at hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd; simp

private theorem dependsOnZParam_thetabar {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    W2.DependsOnZParam S (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) := by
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
    {f : Poly (Fin n ⊕ Fin N)} (hf : W2.DependsOnZParam S₀ f)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ m ∈ S₀, W2.DependsOnZParam S (F m)) :
    W2.DependsOnZParam S (substPoly f F) := by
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

private theorem hasNonzeroAlpha_substPoly {n N : ℕ}
    {f : Poly (Fin n ⊕ Fin N)} (hf : HasNonzeroAlpha f)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ m : Fin n, HasNonzeroAlpha (F m)) :
    HasNonzeroAlpha (substPoly f F) := by
  classical
  rw [substPoly_eq_sum]
  refine HasNonzeroAlpha.sum f.support fun d hd => ?_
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
  have hs₀ : (Sum.inl (Sum.inl m) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) ∈ d.support :=
    Finsupp.mem_support_iff.mpr hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset d Finset.Subset.rfl _ (fun _ _ => pow_zero _),
    ← Finset.mul_prod_erase d.support _ hs₀]
  have hm_pos : 1 ≤ d (Sum.inl (Sum.inl m)) := by
    change d (Sum.inl (Sum.inl m)) ≠ 0 at hm; omega
  have hpow : substVar F (Sum.inl (Sum.inl m)) ^ d (Sum.inl (Sum.inl m)) =
      F m * F m ^ (d (Sum.inl (Sum.inl m)) - 1) := by
    conv_lhs => rw [show d (Sum.inl (Sum.inl m)) = (d (Sum.inl (Sum.inl m)) - 1) + 1 by omega]
    rw [pow_succ']
    rfl
  rw [hpow]
  have hFm := hF m
  exact ((hFm.mul_left _).mul_left _).mul_right _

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

private theorem hasNonzeroDelta_thetabar {n N : ℕ} (l : Fin N) :
    HasNonzeroDelta (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc hδ0
  have hX1 : (MvPolynomial.X (Sum.inr (Sum.inr l)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr l)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr l)) 1) (1 : ℂ) := by
    simpa [Poly.thetabar, Poly.zbar] using hX1
  rw [hX] at hc
  change (MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr l)) 1) (1 : ℂ)).coeff
      (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) ≠ 0 at hc
  rw [MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with heq
  · have := congrArg (fun d => d (Sum.inr (Sum.inr l))) heq
    simp [Poly.biIdx_inr, hδ0] at this
  · exact absurd rfl hc

private theorem hasNonzeroDelta_substPoly {n N : ℕ}
    {f : Poly (Fin n ⊕ Fin N)} (hf : HasNonzeroDelta f)
    (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    HasNonzeroDelta (substPoly f F) := by
  classical
  rw [substPoly_eq_sum]
  refine HasNonzeroDelta.sum f.support fun d hd => ?_
  have hd_ne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  let α : Fin n → ℕ := fun i => d (Sum.inl (Sum.inl i))
  let β : Fin n → ℕ := fun i => d (Sum.inr (Sum.inl i))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (i | l) | (i | l) <;> rfl
  have hc : Poly.zcoeffParam f α β γ δ ≠ 0 := by
    rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (hf α β γ δ hc)
  have hs₀ : (Sum.inr (Sum.inr l) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) ∈ d.support :=
    Finsupp.mem_support_iff.mpr hl
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset d Finset.Subset.rfl _ (fun _ _ => pow_zero _),
    ← Finset.mul_prod_erase d.support _ hs₀]
  have hl_pos : 1 ≤ d (Sum.inr (Sum.inr l)) := by
    change d (Sum.inr (Sum.inr l)) ≠ 0 at hl; omega
  have hpow : substVar F (Sum.inr (Sum.inr l)) ^ d (Sum.inr (Sum.inr l)) =
      Poly.thetabar l * Poly.thetabar l ^ (d (Sum.inr (Sum.inr l)) - 1) := by
    conv_lhs => rw [show d (Sum.inr (Sum.inr l)) = (d (Sum.inr (Sum.inr l)) - 1) + 1 by omega]
    rw [pow_succ']
    rfl
  rw [hpow]
  have hth := hasNonzeroDelta_thetabar (n := n) l
  exact ((hth.mul_left _).mul_left _).mul_right _

private theorem isHolomorphic_zParam {n N : ℕ} (j : Fin n) :
    Poly.IsHolomorphic (Poly.zParam j : Poly (Fin n ⊕ Fin N)) :=
  Poly.isHolomorphic_z (Sum.inl j)

private theorem zParam_mem_hclass {n N : ℕ} (Ls : W2.ParamWeight n) (j : Fin n) :
    (Poly.zParam j : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip j) := by
  rw [mem_HclassParam_iff]
  intro α β γ δ hc
  rw [zcoeffParam_zParam] at hc
  split_ifs at hc with h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [wtParam_eq, Catlin.wt, Pi.single_apply]
  · exact absurd rfl hc

private theorem isHolomorphicInZ_smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) : (c • p).IsHolomorphicInZ := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem isHolomorphicInZ_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, (f i).IsHolomorphicInZ) :
    (∑ i ∈ s, f i).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro α β γ δ hc
    rw [zcoeffParam_zero] at hc
    exact absurd rfl hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem hclassParam_sum {n N : ℕ} {ι : Type*} (Ls : W2.ParamWeight n) (t : ℝ)
    (s : Finset ι) (f : ι → Poly (Fin n ⊕ Fin N))
    (hf : ∀ i ∈ s, f i ∈ Ls.hclass N t) :
    (∑ i ∈ s, f i) ∈ Ls.hclass N t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_mem_HclassParam Ls.recip Ls.eps t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HclassParam.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem hclassParam_sub {n N : ℕ} {Ls : W2.ParamWeight n} {t : ℝ}
    {p q : Poly (Fin n ⊕ Fin N)} (hp : p ∈ Ls.hclass N t) (hq : q ∈ Ls.hclass N t) :
    p - q ∈ Ls.hclass N t := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q]
  exact HclassParam.add hp (HclassParam.smul (-1) hq)

private theorem lam_eq_one_iff {n p : ℕ} (Ls : W2.ParamWeight n)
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

private theorem lam_eq_two_iff {n p : ℕ} (Ls : W2.ParamWeight n)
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

private theorem two_lt_lam_iff {n p : ℕ} (Ls : W2.ParamWeight n)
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

private theorem dz_toFn_zero {n : ℕ} (q : Poly (Fin n)) (j : Fin n) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  rw [Catlin.Cited.polyIdentity_dz q j]
  have hz0 : Poly.toFn (MvPolynomial.pderiv (Sum.inl j) q) 0 =
      Poly.zeval (MvPolynomial.pderiv (Sum.inl j) q) 0 := by
    change Poly.zeval (MvPolynomial.pderiv (Sum.inl j) q) (fun i => (0 : Cn n) i) = _
    rfl
  rw [hz0, Poly.zeval_zero_eq_zcoeff, Poly.zcoeff_pderivZ]
  simp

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
    (hdep : ∀ k : Fin n, W2.DependsOnZParamFrom (k.val + 1) (τ k))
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
    · rw [ite_false (fun ⟨h, _⟩ => pi_single_one_ne (Ne.symm hkj) h), ite_false hkj]
  refine Catlin.Cited.det_eq_one_of_isUpperTriangular ?_ ?_
  · intro k j hjk
    have hjlt : j < k := hjk
    rw [hJ_le k j (le_of_lt hjlt), ite_false (ne_of_gt hjlt)]
  · intro k
    rw [hJ_le k k le_rfl, ite_true rfl]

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

private theorem wtParam_single_zero {n N : ℕ} (Ls : W2.ParamWeight n)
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

private theorem zcoeff_slice_single_of_hclass {n N : ℕ} (Ls : W2.ParamWeight n)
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

private theorem exists_block_completion {n p v : ℕ} (Ls : W2.ParamWeight n)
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

private theorem sum_mid_fin_eq {α : Type*} [AddCommMonoid α] {n p : ℕ} (hpn : p + 1 ≤ n)
    (f : Fin n → α) (g : Fin p → α)
    (h0 : ∀ m : Fin n, ¬(1 ≤ m.val ∧ m.val ≤ p) → f m = 0)
    (heq : ∀ j : Fin p, f ⟨j.val + 1, by omega⟩ = g j) :
    (∑ m : Fin n, f m) = ∑ j : Fin p, g j := by
  classical
  let emb : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  let S : Finset (Fin n) := Finset.univ.image emb
  have hsplit := (Finset.sum_sdiff (Finset.subset_univ S) (f := f)).symm
  have hrest : ∑ m ∈ Finset.univ \ S, f m = 0 := by
    refine Finset.sum_eq_zero fun m hm => h0 m ?_
    rintro ⟨hm1, hmp⟩
    have hmS : m ∈ S := Finset.mem_image.mpr
      ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
    exact (Finset.mem_sdiff.mp hm).2 hmS
  rw [hsplit, hrest, zero_add]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h => hemb_inj h)]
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

private theorem core_Phi2_mem_kmaps {n N p : ℕ} (Ls : W2.ParamWeight n)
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
  have hmem := (W2.KmapStructure Ls hT_mem).2.2 (psiMap (midBlockExt (n := n) B)) hpsi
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

private theorem core_Phi3_mem_kmaps {n N p : ℕ} (Ls : W2.ParamWeight n)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    {K : Fin p → Poly (Fin n ⊕ Fin N)}
    (hK : ∀ i : Fin p,
      K i ∈ Ls.hclass N (1 / 2) ∧
      (K i).IsHolomorphicInZ ∧
      W2.DependsOnZParamFrom (p + 1) (K i) ∧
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
  have hτ_dep : ∀ k : Fin n, W2.DependsOnZParamFrom (k.val + 1) (τ k) := by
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
      exact W2.dependsOnZParam_zero _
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
      have hhol : (Poly.zParam k - K idx).IsHolomorphicInZ := by
        rw [sub_eq_add_neg, ← neg_one_smul ℂ (K idx)]
        exact (Poly.isHolomorphicInZ_zParam k).add (isHolomorphicInZ_smul (-1) (hK idx).2.1)
      refine ⟨Poly.zParam k - K idx, ?_, hhol, ?_⟩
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

/-- [c84:aux:W3-hol-normalization] A `1`-parameter family `ℬ_v ∈ ℋ_{p, n-v}(Λ*)` with `r_1` jointly plurisubharmonic on `ℂⁿ × ℂ` admits a normalizing map `Φ ∈ 𝒦(Λ*)` whose components (and those of `Φ⁻¹ ∈ 𝒦(Λ*)`) are holomorphic polynomials in `(w, θ)`, preserving joint plurisubharmonicity of `r_1` and slicewise invariants (closes Erratum `c84:err:W3-joint-psh`). -/
theorem holNormalization {n p v : ℕ}
    (Ls : W2.ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n 1 p v)
    (hF : F ∈ Ls.homogFamily 1 p v)
    (hpsh : IsPshParam (F.r ⟨0, F.hn⟩)) :
    ∃ Φ ∈ Ls.kmaps 1,
      ((∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
          q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q) ∧
        kmapInv Φ ∈ Ls.kmaps 1 ∧
        (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
          q.IsHolomorphic ∧ (fun x => kmapInv Φ x k) = Poly.toFnParam q)) ∧
      (∃ F' : ParamFamily n 1 p v,
        F'.toParamData = F.toParamData.pullback Φ ∧
        F' ∈ Ls.homogFamily 1 p v ∧
        F'.IsNormalized ∧
        (∀ θ : Cn 1,
          (F'.slice θ).toBoundaryData =
            (F.slice θ).toBoundaryData.pullback (paramSlice Φ θ) ∧
          commutatorMultitype (F'.slice θ) = commutatorMultitype (F.slice θ) ∧
          commutatorMultitypeV (F'.slice θ) = commutatorMultitypeV (F.slice θ) ∧
          (∀ _ : v < n,
            (F'.slice θ).toBoundaryData.cStar Set.univ p v 0 =
              (F.slice θ).toBoundaryData.cStar Set.univ p v 0))) ∧
      IsPshParam (fun x : Cn n × Cn 1 => F.r ⟨0, F.hn⟩ (Φ x, x.2)) ∧
      (∀ θ : Cn 1,
        Function.Bijective (paramSlice Φ θ) ∧
        paramSlice Φ θ 0 = 0 ∧
        IsBiholomorphOn (paramSlice Φ θ) Set.univ Set.univ ∧
        (∀ z : Cn n, paramSlice Φ θ (paramSlice (kmapInv Φ) θ z) = z) ∧
        (∀ w : Cn n, paramSlice (kmapInv Φ) θ (paramSlice Φ θ w) = w) ∧
        (∀ k : Fin n,
          (∃ p_k : Poly (Fin n),
            p_k.IsHolomorphic ∧ (fun w => paramSlice Φ θ w k) = Poly.toFn p_k) ∧
          (∃ q_k : Poly (Fin n),
            q_k.IsHolomorphic ∧
              (fun z => paramSlice (kmapInv Φ) θ z k) = Poly.toFn q_k))) := by
  classical
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [idxP] at hv
    omega
  -- Step 1: Structure of r₁ and r_k from `W2.«structure»`
  obtain ⟨a, G, M, M₀, C, A, Gk, Mk, d, ha, hb, hc, hd_li⟩ :=
    W2.«structure» Ls h1 hp h3 F hF (hpsh.slice 0)
  have ha_ne : a ≠ 0 := ha.1
  have hG_mem : G ∈ Ls.hclass 1 1 := ha.2.1
  have hG_holZ : G.IsHolomorphicInZ := ha.2.2.1
  have hG_dep : W2.DependsOnZParamFrom 1 G := ha.2.2.2.1
  have hG_alpha : HasNonzeroAlpha G := ha.2.2.2.2.1
  have hM_mix : W2.IsZMixedParam M := ha.2.2.2.2.2.2.2.2.1
  have hr1_eq : cplx (F.r i₀) =
      Poly.toFnParam (a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M) :=
    ha.2.2.2.2.2.2.2.2.2.2.2.1
  -- Step 2: Linear coefficients of r₁ are holomorphic in θ
  have step2 : ∀ (j : Fin n) (γ δ : Fin 1 → ℕ), δ ≠ 0 →
      Poly.zcoeffParam G (Pi.single j 1) 0 γ δ = 0 := by
    intro j γ δ hδ
    by_cases hj0 : j = i₀
    · subst hj0
      by_contra hc0
      have hi0_not : i₀ ∉ {m : Fin n | 1 ≤ m.val} := by change ¬ (1 ≤ i₀.val); simp [i₀]
      have hz := (hG_dep (Pi.single i₀ 1) 0 γ δ hc0 i₀ hi0_not).1
      simp at hz
    · let R₁ : Poly (Fin n ⊕ Fin 1) :=
        a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M
      let r : Cn (n + 1) → ℝ := (F.r i₀) ∘ paramEquiv.symm
      have hr_poly : DF78.IsRealPoly r := by
        refine ⟨Poly.renameParam R₁, ?_⟩
        funext y
        change cplx (F.r i₀) (paramEquiv.symm y) = Poly.toFn (Poly.renameParam R₁) y
        have hy : y = paramEquiv (paramEquiv.symm y) := (paramEquiv.apply_symm_apply y).symm
        calc
          cplx (F.r i₀) (paramEquiv.symm y)
              = Poly.toFnParam R₁ (paramEquiv.symm y) := congrFun hr1_eq (paramEquiv.symm y)
          _ = Poly.toFn (Poly.renameParam R₁) (paramEquiv (paramEquiv.symm y)) :=
            (Poly.toFn_renameParam R₁ (paramEquiv.symm y)).symm
          _ = Poly.toFn (Poly.renameParam R₁) y := by rw [← hy]
      have hr_psh : IsPshOn Set.univ r := hpsh
      let γc : ℂ → Cn (n + 1) := fun θ => paramEquiv (0, Cn.mk fun _ => θ)
      have hγ_poly : ∀ b : Fin (n + 1),
          ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γc θ b = Poly.zeval P (fun _ => θ) := by
        intro b
        rcases hsb : finSumFinEquiv.symm b with k | l
        · refine ⟨0, Poly.isHolomorphic_zero, fun θ => ?_⟩
          change Sum.elim (fun _ : Fin n => (0 : ℂ)) (fun _ : Fin 1 => θ)
              (finSumFinEquiv.symm b) = Poly.zeval (0 : Poly (Fin 1)) (fun _ => θ)
          rw [hsb]
          simp [Poly.zeval]
        · refine ⟨Poly.z 0, Poly.isHolomorphic_z 0, fun θ => ?_⟩
          change Sum.elim (fun _ : Fin n => (0 : ℂ)) (fun _ : Fin 1 => θ)
              (finSumFinEquiv.symm b) = Poly.zeval (Poly.z 0 : Poly (Fin 1)) (fun _ => θ)
          rw [hsb]
          simp [Poly.zeval_z]
      have hγ_zero : ∀ θ : ℂ, r (γc θ) = 0 := by
        intro θ
        change F.r i₀ (paramEquiv.symm (paramEquiv (0, Cn.mk fun _ => θ))) = 0
        rw [paramEquiv.symm_apply_apply]
        exact (rkVanish (F.slice (Cn.mk fun _ => θ))).2 i₀ (Or.inl rfl)
      obtain ⟨Q, hQ_hol, hQ_eq⟩ :=
        linCoeffHol (by omega : 1 ≤ n + 1) hr_poly hr_psh hγ_poly hγ_zero
          (paramEquiv (Cn.e j, 0))
      let Gj : Poly (Fin n ⊕ Fin 1) := Poly.pderivZ (Sum.inl j) G
      have hdz_eq : ∀ θ : ℂ,
          dAt (cplx r) (γc θ) (paramEquiv (Cn.e j, 0)) =
            Poly.toFnParam Gj (0, Cn.mk fun _ => θ) := by
        intro θ
        rw [dAt_eq_dzDir]
        change dzDir (paramEquiv (Cn.e j, 0)) (cplx r) (paramEquiv (0, Cn.mk fun _ => θ)) = _
        have hcomp : dzDir (paramEquiv (Cn.e j, 0)) (cplx r) (paramEquiv (0, Cn.mk fun _ => θ)) =
            dzDir (Cn.e j, (0 : Cn 1)) ((cplx r) ∘ paramEquiv) (0, Cn.mk fun _ => θ) :=
          (dzDir_comp_cle paramEquiv (Cn.e j, (0 : Cn 1)) (cplx r) (0, Cn.mk fun _ => θ)).symm
        have hfn : (cplx r) ∘ paramEquiv = Poly.toFnParam R₁ := by
          funext x
          change cplx (F.r i₀) (paramEquiv.symm (paramEquiv x)) = Poly.toFnParam R₁ x
          rw [paramEquiv.symm_apply_apply]
          exact congrFun hr1_eq x
        rw [hcomp, hfn]
        change dzParam j (Poly.toFnParam R₁) (0, Cn.mk fun _ => θ) = _
        rw [Poly.dzParam_toFnParam j R₁]
        have hp1 : MvPolynomial.pderiv (Sum.inl (Sum.inl j))
            (a • (Poly.zParam i₀ : Poly (Fin n ⊕ Fin 1))) = 0 := by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
          change MvPolynomial.C a * MvPolynomial.pderiv (Sum.inl (Sum.inl j))
            (MvPolynomial.X (Sum.inl (Sum.inl i₀))) = 0
          rw [MvPolynomial.pderiv_X]
          have hne : (Sum.inl (Sum.inl i₀) : (Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ≠
              Sum.inl (Sum.inl j) := by
            intro h
            apply hj0
            have := Sum.inl.inj (Sum.inl.inj h)
            exact this.symm
          rw [Pi.single_eq_of_ne hne, mul_zero]
        have hP1_holZ : (a • Poly.zParam i₀ + G).IsHolomorphicInZ :=
          (isHolomorphicInZ_smul a (Poly.isHolomorphicInZ_zParam i₀)).add hG_holZ
        have hp2 : MvPolynomial.pderiv (Sum.inl (Sum.inl j))
            (Poly.conjPoly (a • Poly.zParam i₀ + G)) = 0 := by
          apply Poly.ext_coeffParam
          intro α β γ' δ'
          rw [zcoeffParam_zero]
          change Poly.zcoeffParam (Poly.pderivZ (Sum.inl j) (Poly.conjPoly (a • Poly.zParam i₀ + G)))
            α β γ' δ' = 0
          rw [zcoeffParam_pderivZ_inl, zcoeffParam_conjPoly]
          have h0 : Poly.zcoeffParam (a • Poly.zParam i₀ + G) β (α + Pi.single j 1) δ' γ' = 0 := by
            by_contra hc'
            have hne0 := hP1_holZ _ _ _ _ hc'
            have := congrFun hne0 j
            simp at this
          rw [h0, map_zero, zero_mul]
        have hpM : Poly.toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) M)
            (0, Cn.mk fun _ => θ) = 0 := by
          refine toFnParam_zero_of_hasNonzeroBeta ?_ (Cn.mk fun _ => θ)
          exact hasNonzeroBeta_pderivZ_inl j (fun α β γ' δ' hc' => (hM_mix α β γ' δ' hc').2)
        have hpd_add : MvPolynomial.pderiv (Sum.inl (Sum.inl j)) R₁ =
            Gj + MvPolynomial.pderiv (Sum.inl (Sum.inl j)) M := by
          dsimp only [R₁, Gj, Poly.pderivZ]
          rw [map_add, map_add, map_add, hp1, zero_add, hp2, add_zero]
        rw [hpd_add, Poly.toFnParam_add, hpM, add_zero]
      have hTθ_eq : thetaSliceHom Gj = Q := by
        refine sub_eq_zero.mp (Catlin.Cited.polyIdentity_open_zero
          (F := thetaSliceHom Gj - Q) isOpen_univ Set.univ_nonempty fun φ _ => ?_)
        have hφ : φ = Cn.mk fun _ : Fin 1 => φ 0 :=
          Cn.ext fun l => congrArg φ (Subsingleton.elim l 0)
        rw [Poly.toFn_sub, toFn_thetaSliceHom, hφ, ← hdz_eq (φ 0), hQ_eq (φ 0)]
        exact sub_eq_zero.mpr (by
          change Poly.zeval Q (fun _ => φ 0) = Poly.zeval Q (fun l => (Cn.mk fun _ => φ 0) l)
          rfl)
      have hQ0 : Poly.zcoeff Q γ δ = 0 := by
        by_contra hc
        exact hδ (hQ_hol γ δ hc)
      rw [← hTθ_eq, zcoeff_thetaSliceHom] at hQ0
      change Poly.zcoeffParam (Poly.pderivZ (Sum.inl j) G) 0 0 γ δ = 0 at hQ0
      rw [zcoeffParam_pderivZ_inl] at hQ0
      simpa using hQ0
  -- Step 3: Holomorphic and θ̄-parts of G and G_k
  let Gh : Poly (Fin n ⊕ Fin 1) := filterP (fun _ _ _ δ => δ = 0) G
  let Gm : Poly (Fin n ⊕ Fin 1) := filterP (fun _ _ _ δ => δ ≠ 0) G
  let Gkh : Fin n → Poly (Fin n ⊕ Fin 1) := fun k => filterP (fun _ _ _ δ => δ = 0) (Gk k)
  let Gkm : Fin n → Poly (Fin n ⊕ Fin 1) := fun k => filterP (fun _ _ _ δ => δ ≠ 0) (Gk k)
  have step3 :
      (G = Gh + Gm ∧
        Gh ∈ Ls.hclass 1 1 ∧ Gh.IsHolomorphic ∧ W2.DependsOnZParamFrom 1 Gh ∧
        HasNonzeroAlpha Gh ∧
        Gm ∈ Ls.hclass 1 1 ∧ Gm.IsHolomorphicInZ ∧ W2.DependsOnZParamFrom 1 Gm ∧
        (∀ α β γ δ, Poly.zcoeffParam Gm α β γ δ ≠ 0 →
          2 ≤ (∑ i : Fin n, α i) ∧ δ ≠ 0)) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        Gk k = Gkh k + Gkm k ∧
        Gkh k ∈ Ls.hclass 1 (Ls.recip k) ∧ (Gkh k).IsHolomorphic ∧
        HasNonzeroAlpha (Gkh k) ∧
        W2.DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gkh k) ∧
        W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gkh k - ∑ j : Fin n, d k j • Poly.zParam j) ∧
        Gkm k ∈ Ls.hclass 1 (Ls.recip k) ∧ (Gkm k).IsHolomorphicInZ ∧
        HasNonzeroAlpha (Gkm k) ∧
        HasNonzeroDelta (Gkm k) ∧
        W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Gkm k) ∧
        W2.WithoutPureTerms (Gkm k)) := by
    refine ⟨?_, fun k hk1 hkv => ?_⟩
    · have hG_split : G = Gh + Gm := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [zcoeffParam_add, zcoeffParam_filterP, zcoeffParam_filterP]
        by_cases hδ : δ = 0 <;> simp [hδ]
      have hGh_mem : Gh ∈ Ls.hclass 1 1 := filterP_mem_hclass Ls hG_mem _
      have hGh_hol : Gh.IsHolomorphic := by
        rw [Poly.isHolomorphic_param_iff]
        intro α β γ δ hc
        rw [zcoeffParam_filterP] at hc
        by_cases hδ : δ = 0
        · rw [ite_true hδ] at hc
          exact ⟨hG_holZ α β γ δ hc, hδ⟩
        · rw [ite_false hδ] at hc; exact absurd rfl hc
      have hGh_dep : W2.DependsOnZParamFrom 1 Gh := dependsOnZParam_filterP hG_dep _
      have hGh_alpha : HasNonzeroAlpha Gh := by
        intro α β γ δ hc
        rw [zcoeffParam_filterP] at hc
        by_cases hδ : δ = 0
        · rw [ite_true hδ] at hc; exact hG_alpha α β γ δ hc
        · rw [ite_false hδ] at hc; exact absurd rfl hc
      have hGm_mem : Gm ∈ Ls.hclass 1 1 := filterP_mem_hclass Ls hG_mem _
      have hGm_holZ : Gm.IsHolomorphicInZ := by
        intro α β γ δ hc
        rw [zcoeffParam_filterP] at hc
        by_cases hδ : δ ≠ 0
        · rw [ite_true hδ] at hc; exact hG_holZ α β γ δ hc
        · rw [ite_false hδ] at hc; exact absurd rfl hc
      have hGm_dep : W2.DependsOnZParamFrom 1 Gm := dependsOnZParam_filterP hG_dep _
      have hGm_deg : ∀ α β γ δ, Poly.zcoeffParam Gm α β γ δ ≠ 0 →
          2 ≤ (∑ i : Fin n, α i) ∧ δ ≠ 0 := by
        intro α β γ δ hc
        rw [zcoeffParam_filterP] at hc
        by_cases hδ : δ ≠ 0
        · rw [ite_true hδ] at hc
          refine ⟨?_, hδ⟩
          have hβ : β = 0 := hG_holZ α β γ δ hc
          subst hβ
          have hαne : α ≠ 0 := hG_alpha α 0 γ δ hc
          have hsum_pos : 1 ≤ ∑ i : Fin n, α i := by
            obtain ⟨j, hj⟩ := Function.ne_iff.mp hαne
            simp only [Pi.zero_apply] at hj
            have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          by_contra hlt
          have hsum1 : (∑ i : Fin n, α i) = 1 := by omega
          obtain ⟨j, hj1, hj0⟩ := (fin_sum_eq_one_iff α).mp hsum1
          have hαeq : α = Pi.single j 1 := funext fun i => by
            by_cases hij : i = j
            · subst hij; simp [hj1]
            · simp [hij, hj0 i hij]
          subst hαeq
          exact hc (step2 j γ δ hδ)
        · rw [ite_false hδ] at hc; exact absurd rfl hc
      exact ⟨hG_split, hGh_mem, hGh_hol, hGh_dep, hGh_alpha, hGm_mem, hGm_holZ, hGm_dep, hGm_deg⟩
    · have hkc := hc.2 k hk1 hkv
      have hGk_mem : Gk k ∈ Ls.hclass 1 (Ls.recip k) := hkc.1
      have hGk_holZ : (Gk k).IsHolomorphicInZ := hkc.2.1
      have hGk_alpha : ∀ α β γ δ, Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 → α ≠ 0 := hkc.2.2.1
      have hGk_dep_le : W2.DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) :=
        hkc.2.2.2.2.2.2.2.2.1
      have hGk_dep_lin : W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gk k - ∑ j : Fin n, d k j • Poly.zParam j) := hkc.2.2.2.2.2.2.2.2.2.2.1
      have hGk_split : Gk k = Gkh k + Gkm k := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [zcoeffParam_add, zcoeffParam_filterP, zcoeffParam_filterP]
        by_cases hδ : δ = 0 <;> simp [hδ]
      have hGkh_mem : Gkh k ∈ Ls.hclass 1 (Ls.recip k) := filterP_mem_hclass Ls hGk_mem _
      have hGkh_hol : (Gkh k).IsHolomorphic := by
        rw [Poly.isHolomorphic_param_iff]
        intro α β γ δ hc'
        rw [zcoeffParam_filterP] at hc'
        by_cases hδ : δ = 0
        · rw [ite_true hδ] at hc'; exact ⟨hGk_holZ α β γ δ hc', hδ⟩
        · rw [ite_false hδ] at hc'; exact absurd rfl hc'
      have hGkh_alpha : HasNonzeroAlpha (Gkh k) := by
        intro α β γ δ hc'
        rw [zcoeffParam_filterP] at hc'
        by_cases hδ : δ = 0
        · rw [ite_true hδ] at hc'; exact hGk_alpha α β γ δ hc'
        · rw [ite_false hδ] at hc'; exact absurd rfl hc'
      have hGkh_dep_le : W2.DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gkh k) :=
        dependsOnZParam_filterP hGk_dep_le _
      have hGkh_dep_lin : W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gkh k - ∑ j : Fin n, d k j • Poly.zParam j) := by
        have hlin_filter :
            filterP (fun _ _ _ δ => δ = 0) (Gk k - ∑ j : Fin n, d k j • Poly.zParam j) =
              Gkh k - ∑ j : Fin n, d k j • Poly.zParam j := by
          apply Poly.ext_coeffParam
          intro α β γ δ
          rw [zcoeffParam_filterP, zcoeffParam_sub, zcoeffParam_sub, zcoeffParam_filterP]
          by_cases hδ : δ = 0
          · rw [ite_true hδ, ite_true hδ]
          · rw [ite_false hδ, ite_false hδ, zcoeffParam_sum]
            have h0 : (∑ j : Fin n, Poly.zcoeffParam (d k j • (Poly.zParam j : Poly (Fin n ⊕ Fin 1)))
                α β γ δ) = 0 := Finset.sum_eq_zero fun j _ => by
              rw [zcoeffParam_smul, zcoeffParam_zParam]
              have hne : ¬ (α = Pi.single j 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0) := by
                rintro ⟨_, _, _, hδ0⟩; exact hδ hδ0
              simp [hne]
            rw [h0, sub_zero]
        rw [← hlin_filter]
        exact dependsOnZParam_filterP hGk_dep_lin _
      have hGkm_mem : Gkm k ∈ Ls.hclass 1 (Ls.recip k) := filterP_mem_hclass Ls hGk_mem _
      have hGkm_holZ : (Gkm k).IsHolomorphicInZ := by
        intro α β γ δ hc'
        rw [zcoeffParam_filterP] at hc'
        by_cases hδ : δ ≠ 0
        · rw [ite_true hδ] at hc'; exact hGk_holZ α β γ δ hc'
        · rw [ite_false hδ] at hc'; exact absurd rfl hc'
      have hGkm_alpha : HasNonzeroAlpha (Gkm k) := by
        intro α β γ δ hc'
        rw [zcoeffParam_filterP] at hc'
        by_cases hδ : δ ≠ 0
        · rw [ite_true hδ] at hc'; exact hGk_alpha α β γ δ hc'
        · rw [ite_false hδ] at hc'; exact absurd rfl hc'
      have hGkm_delta : HasNonzeroDelta (Gkm k) := by
        intro α β γ δ hc'
        rw [zcoeffParam_filterP] at hc'
        by_cases hδ : δ ≠ 0
        · exact hδ
        · rw [ite_false hδ] at hc'; exact absurd rfl hc'
      have hGkm_dep_lt : W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Gkm k) := by
        intro α β γ δ hc' j hj_not
        have hc_orig : Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 := by
          rw [zcoeffParam_filterP] at hc'
          by_cases hδ : δ ≠ 0
          · rwa [ite_true hδ] at hc'
          · rw [ite_false hδ] at hc'; exact absurd rfl hc'
        have hδ : δ ≠ 0 := hGkm_delta α β γ δ hc'
        have hβ0 : β = 0 := hGkm_holZ α β γ δ hc'
        refine ⟨?_, by simp [hβ0]⟩
        by_contra hαj
        have hle : Ls.lam k ≤ Ls.lam j := by
          by_contra hlt
          have h0 := (hGk_dep_le α β γ δ hc_orig j (by change ¬ (Ls.lam k ≤ Ls.lam j); exact hlt)).1
          exact hαj h0
        have hj_not' : ¬ Ls.lam k < Ls.lam j := hj_not
        have hlam_eq : Ls.lam j = Ls.lam k := le_antisymm (not_lt.mp hj_not') hle
        have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) (Gkm k)).mp
          hGkm_mem α β γ δ hc'
        rw [wtParam_eq, Catlin.wt] at hwt
        have hj_term : Ls.recip j ≤ ∑ m : Fin n, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m := by
          have hle1 : Ls.recip j ≤ ((α j : ℝ) + (β j : ℝ)) * Ls.recip j := by
            have hα1 : (1 : ℝ) ≤ α j := by exact_mod_cast Nat.pos_of_ne_zero hαj
            have hnn : 0 ≤ (β j : ℝ) := Nat.cast_nonneg _
            calc
              Ls.recip j = 1 * Ls.recip j := (one_mul _).symm
              _ ≤ ((α j : ℝ) + (β j : ℝ)) * Ls.recip j :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Ls.base.recip_pos j))
          exact hle1.trans (Finset.single_le_sum (f := fun m : Fin n => ((α m : ℝ) + (β m : ℝ)) * Ls.recip m)
            (fun m _ => mul_nonneg (by positivity) (le_of_lt (Ls.base.recip_pos m)))
            (Finset.mem_univ j))
        have hδ_pos : 0 < ∑ l : Fin 1, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := by
          have hδ0 : δ 0 ≠ 0 := fun h => hδ (funext fun l => Subsingleton.elim l 0 ▸ h)
          have h1δ : (1 : ℝ) ≤ δ 0 := by exact_mod_cast Nat.pos_of_ne_zero hδ0
          have h0_pos : 0 < ((γ 0 : ℝ) + (δ 0 : ℝ)) / Ls.eps :=
            div_pos (by linarith [show (0 : ℝ) ≤ γ 0 from Nat.cast_nonneg _]) Ls.eps_pos
          have hsum_ge : ((γ 0 : ℝ) + (δ 0 : ℝ)) / Ls.eps ≤
              ∑ l : Fin 1, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
            Finset.single_le_sum (f := fun l : Fin 1 => ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps)
              (fun l _ => div_nonneg (by positivity) (le_of_lt Ls.eps_pos)) (Finset.mem_univ 0)
          linarith
        have hrec_eq : Ls.recip j = Ls.recip k := congrArg Inv.inv hlam_eq
        linarith
      have hGkm_np : W2.WithoutPureTerms (Gkm k) :=
        withoutPureTerms_of_alpha_betaOrDelta hGkm_alpha fun α β γ δ hc' =>
          Or.inr (hGkm_delta α β γ δ hc')
      exact ⟨hGk_split, hGkh_mem, hGkh_hol, hGkh_alpha, hGkh_dep_le, hGkh_dep_lin,
        hGkm_mem, hGkm_holZ, hGkm_alpha, hGkm_delta, hGkm_dep_lt, hGkm_np⟩
  -- Step 4: z'-degree of G^m ≤ 1 and decomposition G^m = ∑ z_j Q_j(z'', θ) + G^m_0(z'', θ)
  let Q : Fin p → Poly (Fin n ⊕ Fin 1) := fun j =>
    Poly.pderivZ (Sum.inl (idxP j))
      (filterP (fun α _ _ _ => α (idxP j) = 1 ∧ ∀ m : Fin p, m ≠ j → α (idxP m) = 0) Gm)
  let Gm₀ : Poly (Fin n ⊕ Fin 1) :=
    filterP (fun α _ _ _ => (∑ j : Fin p, α (idxP j)) = 0) Gm
  have step4 :
      Gm = (∑ j : Fin p, Poly.zParam (idxP j) * Q j) + Gm₀ ∧
      (∀ j : Fin p,
        Q j ∈ Ls.hclass 1 (1 / 2) ∧ (Q j).IsHolomorphicInZ ∧
        W2.DependsOnZParamFrom (p + 1) (Q j) ∧
        HasNonzeroAlpha (Q j) ∧ HasNonzeroDelta (Q j)) ∧
      (Gm₀ ∈ Ls.hclass 1 1 ∧ Gm₀.IsHolomorphicInZ ∧
        W2.DependsOnZParamFrom (p + 1) Gm₀ ∧
        HasNonzeroAlpha Gm₀ ∧ HasNonzeroDelta Gm₀ ∧
        W2.WithoutPureTerms Gm₀) := by
    obtain ⟨_, _, _, _, _, hGm_mem, hGm_holZ, hGm_dep, hGm_deg⟩ := step3.1
    have hrecip_idxP : ∀ i : Fin p, Ls.recip (idxP i) = 1 / 2 := by
      intro i
      have hlam_i : Ls.lam (idxP i) = 2 := hp (idxP i) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
      change (Ls.lam (idxP i))⁻¹ = 1 / 2
      rw [hlam_i]; norm_num
    have hGm_zprime_le_one : ∀ α β γ δ, Poly.zcoeffParam Gm α β γ δ ≠ 0 →
        (∑ j : Fin p, α (idxP j)) ≤ 1 := by
      intro α β γ δ hc
      obtain ⟨_, hδ⟩ := hGm_deg α β γ δ hc
      have hwt := (mem_HclassParam_iff Ls.recip Ls.eps 1 Gm).mp hGm_mem α β γ δ hc
      rw [wtParam_eq, Catlin.wt] at hwt
      let S_prime : Finset (Fin n) := Finset.univ.image idxP
      have hS_sum : (∑ m ∈ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) =
          ((∑ j : Fin p, α (idxP j) : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_image (fun i₁ _ i₂ _ h => hidxP_inj h)]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hβ0 : β (idxP j) = 0 := congrFun (hGm_holZ α β γ δ hc) (idxP j)
        rw [hβ0, Nat.cast_zero, add_zero, hrecip_idxP j]
        ring
      have hsplit_n : (∑ m : Fin n, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) =
          (∑ m ∈ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) +
            ∑ m ∈ Finset.univ \ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m := by
        rw [add_comm]
        exact (Finset.sum_sdiff (Finset.subset_univ S_prime)).symm
      have hremZ : 0 ≤ ∑ m ∈ Finset.univ \ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m :=
        Finset.sum_nonneg fun m _ =>
          mul_nonneg (by positivity) (le_of_lt (Ls.base.recip_pos m))
      have hδ0 : δ 0 ≠ 0 := fun h => hδ (funext fun l => Subsingleton.elim l 0 ▸ h)
      have h1δ : (1 : ℝ) ≤ δ 0 := by exact_mod_cast Nat.pos_of_ne_zero hδ0
      have h0_pos : 1 / Ls.eps ≤ ((γ 0 : ℝ) + (δ 0 : ℝ)) / Ls.eps :=
        div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ γ 0 from Nat.cast_nonneg _])
          (le_of_lt Ls.eps_pos)
      have hremT : 1 / Ls.eps ≤ ∑ l : Fin 1, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
        h0_pos.trans (Finset.single_le_sum (f := fun l : Fin 1 => ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps)
          (fun l _ => div_nonneg (by positivity) (le_of_lt Ls.eps_pos)) (Finset.mem_univ 0))
      have h_eps_pos : 0 < 1 / Ls.eps := div_pos zero_lt_one Ls.eps_pos
      rw [hsplit_n, hS_sum] at hwt
      have hreal : ((∑ j : Fin p, α (idxP j) : ℕ) : ℝ) < 2 := by linarith
      have hlt2 : (∑ j : Fin p, α (idxP j)) < 2 := by exact_mod_cast hreal
      omega
    have hGm₀_mem : Gm₀ ∈ Ls.hclass 1 1 := filterP_mem_hclass Ls hGm_mem _
    have hGm₀_holZ : Gm₀.IsHolomorphicInZ := by
      intro α β γ δ hc
      rw [zcoeffParam_filterP] at hc
      by_cases hs0 : (∑ j : Fin p, α (idxP j)) = 0
      · rw [ite_true hs0] at hc; exact hGm_holZ α β γ δ hc
      · rw [ite_false hs0] at hc; exact absurd rfl hc
    have hGm₀_dep : W2.DependsOnZParamFrom (p + 1) Gm₀ := by
      intro α β γ δ hc m hm
      rw [zcoeffParam_filterP] at hc
      by_cases hs0 : (∑ j : Fin p, α (idxP j)) = 0
      · rw [ite_true hs0] at hc
        have hβ0 : β m = 0 := congrFun (hGm_holZ α β γ δ hc) m
        refine ⟨?_, hβ0⟩
        by_cases hm0 : m.val = 0
        · exact (hGm_dep α β γ δ hc m (by simp [hm0])).1
        · have hmp : m.val ≤ p := by simp at hm; omega
          let idx_m : Fin p := ⟨m.val - 1, by omega⟩
          have hm_eq : idxP idx_m = m := Fin.ext (by dsimp [idxP, idx_m]; omega)
          have hle := Finset.single_le_sum (f := fun j : Fin p => α (idxP j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx_m)
          rw [hs0, hm_eq] at hle
          omega
      · rw [ite_false hs0] at hc; exact absurd rfl hc
    have hGm₀_alpha : HasNonzeroAlpha Gm₀ := by
      intro α β γ δ hc
      rw [zcoeffParam_filterP] at hc
      by_cases hs0 : (∑ j : Fin p, α (idxP j)) = 0
      · rw [ite_true hs0] at hc
        obtain ⟨h2deg, _⟩ := hGm_deg α β γ δ hc
        intro hα0
        rw [hα0] at h2deg
        simp at h2deg
      · rw [ite_false hs0] at hc; exact absurd rfl hc
    have hGm₀_delta : HasNonzeroDelta Gm₀ := by
      intro α β γ δ hc
      rw [zcoeffParam_filterP] at hc
      by_cases hs0 : (∑ j : Fin p, α (idxP j)) = 0
      · rw [ite_true hs0] at hc
        exact (hGm_deg α β γ δ hc).2
      · rw [ite_false hs0] at hc; exact absurd rfl hc
    have hGm₀_np : W2.WithoutPureTerms Gm₀ :=
      withoutPureTerms_of_alpha_betaOrDelta hGm₀_alpha fun α β γ δ hc =>
        Or.inr (hGm₀_delta α β γ δ hc)
    let Gm_lin : Fin p → Poly (Fin n ⊕ Fin 1) := fun j =>
      filterP (fun α _ _ _ => α (idxP j) = 1 ∧ ∀ m : Fin p, m ≠ j → α (idxP m) = 0) Gm
    have hQ_props : ∀ j : Fin p,
        Q j ∈ Ls.hclass 1 (1 / 2) ∧ (Q j).IsHolomorphicInZ ∧
        W2.DependsOnZParamFrom (p + 1) (Q j) ∧
        HasNonzeroAlpha (Q j) ∧ HasNonzeroDelta (Q j) := by
      intro j
      have hlin_mem : Gm_lin j ∈ Ls.hclass 1 1 := filterP_mem_hclass Ls hGm_mem _
      have hQ_mem : Q j ∈ Ls.hclass 1 (1 / 2) := by
        have hpd := (W2.monomialCalculus Ls (Gm_lin j) 0 1 0).2.2.1 hlin_mem
        have hrec := (hpd.1 (idxP j)).1
        rw [hrecip_idxP j] at hrec
        norm_num at hrec
        exact hrec
      have hQ_holZ : (Q j).IsHolomorphicInZ := by
        intro α β γ δ hc
        rw [zcoeffParam_pderivZ_inl] at hc
        have hc' : Poly.zcoeffParam (Gm_lin j) (α + Pi.single (idxP j) 1) β γ δ ≠ 0 :=
          left_ne_zero_of_mul hc
        dsimp only [Gm_lin] at hc'
        rw [zcoeffParam_filterP] at hc'
        split_ifs at hc' with hP
        · exact hGm_holZ _ β γ δ hc'
        · exact absurd rfl hc'
      have hQ_dep : W2.DependsOnZParamFrom (p + 1) (Q j) := by
        intro α β γ δ hc m hm
        rw [zcoeffParam_pderivZ_inl] at hc
        have hc' : Poly.zcoeffParam (Gm_lin j) (α + Pi.single (idxP j) 1) β γ δ ≠ 0 :=
          left_ne_zero_of_mul hc
        dsimp only [Gm_lin] at hc'
        rw [zcoeffParam_filterP] at hc'
        split_ifs at hc' with hP
        · refine ⟨?_, congrFun (hGm_holZ _ β γ δ hc') m⟩
          by_cases hm0 : m.val = 0
          · have h0 := (hGm_dep _ β γ δ hc' m (by simp [hm0])).1
            have hm_ne : m ≠ idxP j := by
              intro h; have := congrArg Fin.val h; dsimp [idxP] at this; omega
            simpa [Pi.single_apply, hm_ne] using h0
          · have hmp : m.val ≤ p := by simp at hm; omega
            let idx_m : Fin p := ⟨m.val - 1, by omega⟩
            have hm_eq : idxP idx_m = m := Fin.ext (by dsimp [idxP, idx_m]; omega)
            by_cases hmj : idx_m = j
            · have hadd : (α + (Pi.single (idxP j) 1 : Fin n → ℕ)) (idxP j) = 1 := hP.1
              rw [Pi.add_apply, Pi.single_eq_same] at hadd
              rw [← hm_eq, hmj]
              omega
            · have h0 := hP.2 idx_m hmj
              rw [Pi.add_apply, Pi.single_eq_of_ne (hidxP_inj.ne hmj), add_zero] at h0
              rwa [← hm_eq]
        · exact absurd rfl hc'
      have hQ_alpha : HasNonzeroAlpha (Q j) := by
        intro α β γ δ hc hα0
        rw [zcoeffParam_pderivZ_inl] at hc
        have hc' : Poly.zcoeffParam (Gm_lin j) (α + Pi.single (idxP j) 1) β γ δ ≠ 0 :=
          left_ne_zero_of_mul hc
        dsimp only [Gm_lin] at hc'
        rw [zcoeffParam_filterP] at hc'
        split_ifs at hc' with hP
        · obtain ⟨h2deg, _⟩ := hGm_deg _ β γ δ hc'
          have hsum1 : (∑ i : Fin n, (α + (Pi.single (idxP j) 1 : Fin n → ℕ)) i) = 1 := by
            rw [hα0, zero_add]
            simp
          omega
        · exact absurd rfl hc'
      have hQ_delta : HasNonzeroDelta (Q j) := by
        intro α β γ δ hc
        rw [zcoeffParam_pderivZ_inl] at hc
        have hc' : Poly.zcoeffParam (Gm_lin j) (α + Pi.single (idxP j) 1) β γ δ ≠ 0 :=
          left_ne_zero_of_mul hc
        dsimp only [Gm_lin] at hc'
        rw [zcoeffParam_filterP] at hc'
        split_ifs at hc' with hP
        · exact (hGm_deg _ β γ δ hc').2
        · exact absurd rfl hc'
      exact ⟨hQ_mem, hQ_holZ, hQ_dep, hQ_alpha, hQ_delta⟩
    have hmul_Q : ∀ j : Fin p, Poly.zParam (idxP j) * Q j = Gm_lin j := by
      intro j
      refine zParam_mul_pderivZ_of_deg_one (idxP j) (Gm_lin j) fun α β γ δ hc => ?_
      dsimp only [Gm_lin] at hc
      rw [zcoeffParam_filterP] at hc
      split_ifs at hc with hP
      · exact hP.1
      · exact absurd rfl hc
    have hGm_eq : Gm = (∑ j : Fin p, Poly.zParam (idxP j) * Q j) + Gm₀ := by
      simp_rw [hmul_Q]
      apply Poly.ext_coeffParam
      intro α β γ δ
      dsimp only [Gm_lin, Gm₀]
      rw [zcoeffParam_add, zcoeffParam_sum]
      simp_rw [zcoeffParam_filterP]
      by_cases hc : Poly.zcoeffParam Gm α β γ δ = 0
      · simp [hc]
      · have hle1 := hGm_zprime_le_one α β γ δ hc
        by_cases h0 : (∑ j : Fin p, α (idxP j)) = 0
        · rw [ite_true h0, Finset.sum_eq_zero, zero_add]
          intro j _
          have hj0 : α (idxP j) = 0 := Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (f := fun k => α (idxP k)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j)).trans_eq h0)
          simp [hj0]
        · have h1sum : (∑ j : Fin p, α (idxP j)) = 1 := by omega
          obtain ⟨j, hj1, hj0⟩ := (fin_sum_eq_one_iff (fun j : Fin p => α (idxP j))).mp h1sum
          rw [ite_false h0, add_zero]
          rw [Finset.sum_eq_single j]
          · rw [ite_true ⟨hj1, hj0⟩]
          · intro m _ hmj
            have hm0 : α (idxP m) = 0 := hj0 m hmj
            rw [ite_false (by simp [hm0])]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
    exact ⟨hGm_eq, hQ_props, hGm₀_mem, hGm₀_holZ, hGm₀_dep, hGm₀_alpha, hGm₀_delta, hGm₀_np⟩
  -- Step 5: Block-diagonal completion D and holomorphic normalizing map T ∈ 𝒦(Λ*)
  have step5_D : ∃ D : Matrix (Fin n) (Fin n) ℂ,
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D ∧
      IsUnit D ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j) :=
    exists_block_completion Ls h3 hc.1 hd_li
  let D : Matrix (Fin n) (Fin n) ℂ := step5_D.choose
  have hD_diag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D :=
    step5_D.choose_spec.1
  have hD_unit : IsUnit D := step5_D.choose_spec.2.1
  have hD_ext : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j :=
    step5_D.choose_spec.2.2
  let T : Cn n × Cn 1 → Cn n := fun x =>
    Cn.mk fun k =>
      if k.val = 0 then a * x.1 k + Poly.toFnParam Gh x
      else if k.val ≤ p then x.1 k
      else if k.val < v then Poly.toFnParam (Gkh k) x
      else ∑ j : Fin n, D k j * x.1 j
  have step5 :
      T ∈ Ls.kmaps 1 ∧
      (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => T x k) = Poly.toFnParam q) := by
    obtain ⟨_, hGh_mem, hGh_hol, hGh_dep, hGh_alpha, _, _, _, _⟩ := step3.1
    let Tpoly : Fin n → Poly (Fin n ⊕ Fin 1) := fun k =>
      if k.val = 0 then a • Poly.zParam k + Gh
      else if k.val ≤ p then Poly.zParam k
      else if k.val < v then Gkh k
      else ∑ j : Fin n, D k j • Poly.zParam j
    have hD_lam : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → D k j = 0 :=
      fun k j hne => hD_diag k j (fun h => hne (WithTop.coe_inj.mp h))
    have hT_poly : ∀ k : Fin n,
        Tpoly k ∈ Ls.hclass 1 (Ls.recip k) ∧
        (Tpoly k).IsHolomorphic ∧
        (fun x => T x k) = Poly.toFnParam (Tpoly k) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk_eq : k = i₀ := Fin.ext hk0
        have hrec : Ls.recip k = 1 := by
          rw [hk_eq]; change (Ls.lam i₀)⁻¹ = 1; rw [h1 F.hn, inv_one]
        dsimp only [Tpoly, T]
        rw [ite_true hk0]
        refine ⟨?_, Poly.IsHolomorphic.add (Poly.IsHolomorphic.smul a (isHolomorphic_zParam k)) hGh_hol, ?_⟩
        · rw [hrec]
          exact HclassParam.add (HclassParam.smul a (hrec ▸ zParam_mem_hclass Ls k)) hGh_mem
        · funext x
          simp only [hk0, ↓reduceIte, Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam]
      · by_cases hkp : k.val ≤ p
        · dsimp only [Tpoly, T]
          rw [ite_false hk0, ite_true hkp]
          refine ⟨zParam_mem_hclass Ls k, isHolomorphic_zParam k, ?_⟩
          funext x; simp [hk0, hkp]
        · by_cases hkv : k.val < v
          · have hk1 : p + 1 ≤ k.val := by omega
            have hk3 := step3.2 k hk1 hkv
            dsimp only [Tpoly, T]
            rw [ite_false hk0, ite_false hkp, ite_true hkv]
            refine ⟨hk3.2.1, hk3.2.2.1, ?_⟩
            funext x; simp [hk0, hkp, hkv]
          · dsimp only [Tpoly, T]
            rw [ite_false hk0, ite_false hkp, ite_false hkv]
            refine ⟨?_, ?_, ?_⟩
            · refine hclassParam_sum Ls (Ls.recip k) Finset.univ (fun j => D k j • Poly.zParam j)
                fun j _ => ?_
              by_cases hlam : Ls.lam j = Ls.lam k
              · have hrec : Ls.recip j = Ls.recip k := congrArg Inv.inv hlam
                rw [← hrec]
                exact HclassParam.smul (D k j) (zParam_mem_hclass Ls j)
              · rw [hD_lam k j hlam, zero_smul]
                exact zero_mem_HclassParam Ls.recip Ls.eps (Ls.recip k)
            · exact Poly.isHolomorphic_sum Finset.univ fun j _ =>
                Poly.IsHolomorphic.smul (D k j) (isHolomorphic_zParam j)
            · funext x
              change (if k.val = 0 then _ else if k.val ≤ p then _ else if k.val < v then _
                else ∑ j : Fin n, D k j * x.1 j) = _
              rw [ite_false hk0, ite_false hkp, ite_false hkv, toFnParam_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [toFnParam_smul, Poly.toFnParam_zParam]
    have hT_kmaps : T ∈ Ls.kmaps 1 := by
      refine ⟨fun k => ⟨Tpoly k, (hT_poly k).1, (hT_poly k).2.1.isHolomorphicInZ, (hT_poly k).2.2⟩,
        ?_, ?_⟩
      · intro θ
        apply Cn.ext
        intro k
        dsimp only [T]
        by_cases hk0 : k.val = 0
        · simp [hk0, toFnParam_zero_of_hasNonzeroAlpha hGh_alpha θ]
        · by_cases hkp : k.val ≤ p
          · simp [hk0, hkp]
          · by_cases hkv : k.val < v
            · have hα := (step3.2 k (by omega) hkv).2.2.2.1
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
              have hk1' : Ls.lam k = 1 := (lam_eq_one_iff Ls h1 hp h3 F.hn k).mpr hk0
              exact (lam_eq_one_iff Ls h1 hp h3 F.hn j).mp (hlam.symm.trans hk1')
            have hkj : k = j := Fin.ext (hk0.trans hj0.symm)
            subst hkj
            rw [ite_true hk0, ite_true hk0, ite_true hk0,
              zcoeffParam_add, zcoeffParam_smul, zcoeffParam_zParam]
            have hG0 : Poly.zcoeffParam Gh (Pi.single k 1) 0 0 0 = 0 := by
              by_contra hc'
              have hk_not : k ∉ {m : Fin n | 1 ≤ m.val} := by change ¬(1 ≤ k.val); omega
              have h0 := (hGh_dep (Pi.single k 1) 0 0 0 hc' k hk_not).1
              simp at h0
            simp [hG0]
          · rw [ite_false hk0, ite_false hk0]
            by_cases hkp : k.val ≤ p
            · rw [ite_true hkp, ite_true hkp, zcoeffParam_zParam]
              by_cases hkj : k = j
              · subst hkj; simp
              · rw [ite_false (fun ⟨h, _⟩ => pi_single_one_ne (Ne.symm hkj) h), ite_false hkj]
            · rw [ite_false hkp, ite_false hkp]
              by_cases hkv : k.val < v
              · rw [ite_true hkv]
                have hk1 : p + 1 ≤ k.val := by omega
                have hdep_lin := (step3.2 k hk1 hkv).2.2.2.2.2.1
                have hsub0 : Poly.zcoeffParam
                    (Gkh k - ∑ m : Fin n, d k m • Poly.zParam m) (Pi.single j 1) 0 0 0 = 0 := by
                  by_contra hc'
                  have hj_not : j ∉ {m : Fin n | Ls.lam k < Ls.lam m} := by
                    change ¬(Ls.lam k < Ls.lam j); linarith
                  have h0 := (hdep_lin (Pi.single j 1) 0 0 0 hc' j hj_not).1
                  simp at h0
                rw [zcoeffParam_sub, sub_eq_zero] at hsub0
                rw [hsub0, zcoeffParam_sum]
                have hsum_d : (∑ m : Fin n, Poly.zcoeffParam
                    (d k m • (Poly.zParam m : Poly (Fin n ⊕ Fin 1)))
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
          · have hμ1 : Ls.lam k₀ = 1 := (lam_eq_one_iff Ls h1 hp h3 F.hn k₀).mpr hk₀0
            have hblk : C_T.toSquareBlock Ls.lam (Ls.lam k₀) =
                a • (1 : Matrix {i : Fin n // Ls.lam i = Ls.lam k₀}
                  {i : Fin n // Ls.lam i = Ls.lam k₀} ℂ) := by
              ext x y
              have hx0 : x.1.val = 0 := (lam_eq_one_iff Ls h1 hp h3 F.hn x.1).mp (x.2.trans hμ1)
              have hy0 : y.1.val = 0 := (lam_eq_one_iff Ls h1 hp h3 F.hn y.1).mp (y.2.trans hμ1)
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
                have hx := (lam_eq_two_iff Ls h1 hp h3 F.hn x.1).mp (x.2.trans hμ2)
                have hx0 : x.1.val ≠ 0 := by omega
                simp [Matrix.toSquareBlock_def, C_T, hx0, hx.2, Matrix.one_apply, Subtype.ext_iff]
              rw [hblk]
              exact isUnit_one
            · have h2lt : 2 < Ls.lam k₀ := by linarith [h3 k₀ (by omega)]
              have hblk : C_T.toSquareBlock Ls.lam (Ls.lam k₀) =
                  D.toSquareBlock Ls.lam (Ls.lam k₀) := by
                ext x y
                have hx : p + 1 ≤ x.1.val :=
                  (two_lt_lam_iff Ls h1 hp h3 F.hn x.1).mp (x.2.symm ▸ h2lt)
                have hx0 : x.1.val ≠ 0 := by omega
                have hxp : ¬(x.1.val ≤ p) := by omega
                simp [Matrix.toSquareBlock_def, C_T, hx0, hxp]
              rw [hblk]
              exact (Catlin.Cited.isUnit_of_blockTriangular_iff hD_bt).mp hD_unit (Ls.lam k₀) hμ_mem
        exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det C_T).mp hCT_unit)
    exact ⟨hT_kmaps, fun k => ⟨Tpoly k, (hT_poly k).1, (hT_poly k).2.1, (hT_poly k).2.2⟩⟩
  -- Step 6: Inverse Φ₁ := T⁻¹ is in 𝒦(Λ*) and holomorphic in (w, θ)
  let Φ₁ : Cn n × Cn 1 → Cn n := kmapInv T
  have step6 :
      Φ₁ ∈ Ls.kmaps 1 ∧
      (∀ (w : Cn n) (θ : Cn 1), T (Φ₁ (w, θ), θ) = w) ∧
      (∀ (z : Cn n) (θ : Cn 1), Φ₁ (T (z, θ), θ) = z) ∧
      (∃ P₁ : Fin n → Poly (Fin n ⊕ Fin 1),
        (∀ m : Fin n,
          P₁ m ∈ Ls.hclass 1 (Ls.recip m) ∧
          (P₁ m).IsHolomorphic ∧
          (fun x => Φ₁ x m) = Poly.toFnParam (P₁ m) ∧
          HasNonzeroAlpha (P₁ m) ∧
          (p + 1 ≤ m.val → W2.DependsOnZParamFrom (p + 1) (P₁ m)) ∧
          W2.DependsOnZParam {j : Fin n | Ls.lam m ≤ Ls.lam j} (P₁ m)) ∧
        (∀ (w : Cn n) (θ : Cn 1) (j : Fin p), Φ₁ (w, θ) (idxP j) = w (idxP j))) := by
    obtain ⟨Ψ₁, hΨ₁_mem, hTΨ₁, hΨ₁T, _, hΨ₁_eq, _⟩ := W2.KmapInv Ls step5.1
    have hΦ₁_mem : Φ₁ ∈ Ls.kmaps 1 := by dsimp only [Φ₁]; rwa [← hΨ₁_eq]
    have hTΦ₁ : ∀ (w : Cn n) (θ : Cn 1), T (Φ₁ (w, θ), θ) = w := by
      dsimp only [Φ₁]; rwa [← hΨ₁_eq]
    have hΦ₁T : ∀ (z : Cn n) (θ : Cn 1), Φ₁ (T (z, θ), θ) = z := by
      dsimp only [Φ₁]; rwa [← hΨ₁_eq]
    obtain ⟨P₁, _, _, _, hP₁_prop, _, hP₁_dep, _, _, _, _, hP₁_gt⟩ := (W2.KmapStructure Ls hΦ₁_mem).1
    choose Tpoly _ hTpoly_hol hTpoly_fn using step5.2
    have hInv_poly : ∀ x : Cn n × Cn 1, ∀ k : Fin n,
        Poly.toFnParam (Tpoly k) (Cn.mk (fun i => Poly.toFnParam (P₁ i) x), x.2) = x.1 k := by
      rintro ⟨w, θ⟩ k
      have hmk : Cn.mk (fun i => Poly.toFnParam (P₁ i) (w, θ)) = Φ₁ (w, θ) := by
        apply Cn.ext; intro i
        exact (congrFun (hP₁_prop i).2.2.1 (w, θ)).symm
      rw [hmk, ← congrFun (hTpoly_fn k) (Φ₁ (w, θ), θ), hTΦ₁ w θ]
    have hP₁_hol : ∀ m : Fin n, (P₁ m).IsHolomorphic :=
      Poly.isHolomorphic_of_fiber_right_inv hTpoly_hol (fun i => (hP₁_prop i).2.1) hInv_poly
    have hP₁_zero : ∀ (m : Fin n) (θ : Cn 1), Poly.toFnParam (P₁ m) (0, θ) = 0 := by
      intro m θ
      rw [← congrFun (hP₁_prop m).2.2.1 (0, θ), hΦ₁_mem.2.1 θ]
      rfl
    have hP₁_alpha : ∀ m : Fin n, HasNonzeroAlpha (P₁ m) :=
      fun m => hasNonzeroAlpha_of_hol_zero (hP₁_prop m).2.1 (hP₁_zero m)
    have hP₁_dep_pp : ∀ m : Fin n, p + 1 ≤ m.val → W2.DependsOnZParamFrom (p + 1) (P₁ m) := by
      intro m hm
      have h2lt : (2 : ℝ) < Ls.lam m := by linarith [h3 m hm]
      refine (hP₁_gt 2 (by norm_num) m h2lt).mono ?_
      intro j hj
      exact (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp hj
    have hΦ₁_mid : ∀ (w : Cn n) (θ : Cn 1) (j : Fin p), Φ₁ (w, θ) (idxP j) = w (idxP j) := by
      intro w θ j
      have hj := congrArg (fun z : Cn n => z (idxP j)) (hTΦ₁ w θ)
      have hj0 : (idxP j).val ≠ 0 := by dsimp [idxP]; omega
      have hjp : (idxP j).val ≤ p := by dsimp [idxP]; omega
      dsimp only [T] at hj
      simpa [hj0, hjp] using hj
    refine ⟨hΦ₁_mem, hTΦ₁, hΦ₁T, P₁, fun m => ⟨(hP₁_prop m).1, hP₁_hol m, (hP₁_prop m).2.2.1,
      hP₁_alpha m, hP₁_dep_pp m, (hP₁_dep m).2.1⟩, hΦ₁_mid⟩
  let P₁ : Fin n → Poly (Fin n ⊕ Fin 1) := step6.2.2.2.choose
  have hP₁_props := step6.2.2.2.choose_spec.1
  have hΦ₁_mid := step6.2.2.2.choose_spec.2
  have hP₁_mk_eq : ∀ (w : Cn n) (θ : Cn 1),
      Cn.mk (fun m => Poly.toFnParam (P₁ m) (w, θ)) = Φ₁ (w, θ) := by
    intro w θ
    apply Cn.ext; intro m
    exact (congrFun (hP₁_props m).2.2.1 (w, θ)).symm
  have hΦ₁_pp_proj : ∀ (w : Cn n) (θ : Cn 1) (m : Fin n), p + 1 ≤ m.val →
      Φ₁ (w, θ) m = Φ₁ (W2.projCoords {q : Fin n | p + 1 ≤ q.val} w, θ) m := by
    intro w θ m hm
    rw [congrFun (hP₁_props m).2.2.1 (w, θ),
      congrFun (hP₁_props m).2.2.1 (W2.projCoords _ w, θ),
      ((hP₁_props m).2.2.2.2.1 hm).toFnParam_projCoords w θ]
  -- Step 7: Pullback of r_k and r₁ along Φ₁
  have step7 :
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ (w : Cn n) (θ : Cn 1),
        cplx (F.r k) (Φ₁ (w, θ), θ) =
          ((2 * (w k).re : ℝ) : ℂ) +
            Poly.toFnParam (Gkm k + Poly.conjPoly (Gkm k) + Mk k) (Φ₁ (w, θ), θ)) ∧
      (∀ (w : Cn n) (θ : Cn 1),
        cplx (F.r i₀) (Φ₁ (w, θ), θ) =
          ((2 * (w i₀).re : ℝ) : ℂ) +
            (∑ i : Fin p, ∑ j : Fin p, C i j * w (idxP i) * conj (w (idxP j))) +
            (∑ j : Fin p,
              (w (idxP j) * Poly.toFnParam (A j + Q j) (Φ₁ (w, θ), θ) +
                conj (w (idxP j)) * conj (Poly.toFnParam (A j + Q j) (Φ₁ (w, θ), θ)))) +
            Poly.toFnParam (M₀ + Gm₀ + Poly.conjPoly Gm₀) (Φ₁ (w, θ), θ)) := by
    refine ⟨fun k hk1 hkv w θ => ?_, fun w θ => ?_⟩
    · have hrk := (hc.2 k hk1 hkv).2.2.2.2.2.2.2.2.2.2.2.1
      have hGk_eq := (step3.2 k hk1 hkv).1
      have hTk : Poly.toFnParam (Gkh k) (Φ₁ (w, θ), θ) = w k := by
        have hk := congrArg (fun z : Cn n => z k) (step6.2.1 w θ)
        have hk0 : k.val ≠ 0 := by omega
        have hkp : ¬(k.val ≤ p) := by omega
        dsimp only [T] at hk
        simpa [hk0, hkp, hkv] using hk
      rw [congrFun hrk (Φ₁ (w, θ), θ), hGk_eq]
      simp only [Poly.toFnParam_add, Poly.toFnParam_conjPoly, Poly.conjPoly_add, hTk]
      have h2re : w k + conj (w k) = ((2 * (w k).re : ℝ) : ℂ) := add_conj_eq_two_re (w k)
      linear_combination h2re
    · have hG_eq := step3.1.1
      have hM_eq : M =
          (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j))) +
            (∑ j : Fin p, (Poly.zParam (idxP j) * A j + Poly.zbarParam (idxP j) * Poly.conjPoly (A j))) +
            M₀ := by
        rw [hb.2.2.2.2.2.2.2]
      have hGm_eq := step4.1
      have hT0 : a * Φ₁ (w, θ) i₀ + Poly.toFnParam Gh (Φ₁ (w, θ), θ) = w i₀ := by
        have h0 := congrArg (fun z : Cn n => z i₀) (step6.2.1 w θ)
        have hi₀0 : i₀.val = 0 := rfl
        dsimp only [T] at h0
        rwa [ite_true hi₀0] at h0
      rw [congrFun hr1_eq (Φ₁ (w, θ), θ), hG_eq, hGm_eq, hM_eq]
      simp only [Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam,
        Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly, Poly.conjPoly_add,
        toFnParam_sum, Poly.toFnParam_mul, map_add, map_mul]
      simp_rw [hΦ₁_mid w θ]
      have h2re0 : a * Φ₁ (w, θ) i₀ + Poly.toFnParam Gh (Φ₁ (w, θ), θ) +
          (conj a * conj (Φ₁ (w, θ) i₀) + conj (Poly.toFnParam Gh (Φ₁ (w, θ), θ))) =
          ((2 * (w i₀).re : ℝ) : ℂ) := by
        have hc0 : conj a * conj (Φ₁ (w, θ) i₀) + conj (Poly.toFnParam Gh (Φ₁ (w, θ), θ)) =
            conj (w i₀) := by
          rw [← hT0, map_add, map_mul]
        rw [hc0, hT0, add_conj_eq_two_re]
      have hC_sum : (∑ i : Fin p, ∑ j : Fin p,
          C i j * (w (idxP i) * conj (w (idxP j)))) =
          ∑ i : Fin p, ∑ j : Fin p, C i j * w (idxP i) * conj (w (idxP j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hlin_sum :
          (∑ j : Fin p, (w (idxP j) * Poly.toFnParam (A j) (Φ₁ (w, θ), θ) +
            conj (w (idxP j)) * conj (Poly.toFnParam (A j) (Φ₁ (w, θ), θ)))) +
          (∑ j : Fin p, w (idxP j) * Poly.toFnParam (Q j) (Φ₁ (w, θ), θ)) +
          (∑ j : Fin p, conj (w (idxP j)) * conj (Poly.toFnParam (Q j) (Φ₁ (w, θ), θ))) =
          ∑ j : Fin p,
            (w (idxP j) * (Poly.toFnParam (A j) (Φ₁ (w, θ), θ) + Poly.toFnParam (Q j) (Φ₁ (w, θ), θ)) +
              conj (w (idxP j)) *
                (conj (Poly.toFnParam (A j) (Φ₁ (w, θ), θ)) +
                  conj (Poly.toFnParam (Q j) (Φ₁ (w, θ), θ)))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hQ_conj_sum :
          conj (∑ j : Fin p, w (idxP j) * Poly.toFnParam (Q j) (Φ₁ (w, θ), θ)) =
          ∑ j : Fin p, conj (w (idxP j)) * conj (Poly.toFnParam (Q j) (Φ₁ (w, θ), θ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
      rw [hQ_conj_sum]
      linear_combination h2re0 + hC_sum + hlin_sum
  -- Step 8: Hermitian congruence B, Φ₂, and Ã_i
  have step8_B : ∃ B : Matrix (Fin p) (Fin p) ℂ,
      IsUnit B ∧
      (∀ ζ : Fin p → ℂ,
        (∑ i : Fin p, ∑ j : Fin p, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j)) =
          ∑ k : Fin p, ((‖ζ k‖ : ℂ) ^ 2)) ∧
      B.transpose * C * B.map conj = 1 := by
    obtain ⟨B, hBu, hB1, hB2, _⟩ := Catlin.Cited.hermitianCongruence hb.1
    exact ⟨B, hBu, hB1, hB2⟩
  let B : Matrix (Fin p) (Fin p) ℂ := step8_B.choose
  have hB_unit : IsUnit B := step8_B.choose_spec.1
  have hB_vec := step8_B.choose_spec.2.1
  let Φ₂ : Cn n × Cn 1 → Cn n := fun x =>
    Cn.mk fun k =>
      if hk : 1 ≤ k.val ∧ k.val ≤ p then
        ∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j * x.1 (idxP j)
      else x.1 k
  let Atilde : Fin p → Poly (Fin n ⊕ Fin 1) := fun i =>
    ∑ j : Fin p, B j i • (substPoly (A j) P₁ + substPoly (Q j) P₁)
  have hP₁_hclass : ∀ m : Fin n, P₁ m ∈ Ls.hclass 1 (Ls.recip m) := fun m => (hP₁_props m).1
  have hA_eval_proj : ∀ (f_p : Poly (Fin n ⊕ Fin 1)), W2.DependsOnZParamFrom (p + 1) f_p →
      ∀ (w : Cn n) (θ : Cn 1),
        Poly.toFnParam f_p (Φ₁ (w, θ), θ) =
          Poly.toFnParam f_p (Φ₁ (W2.projCoords {m : Fin n | p + 1 ≤ m.val} w, θ), θ) := by
    intro f_p hf_dep w θ
    rw [← hf_dep.toFnParam_projCoords (Φ₁ (w, θ)) θ,
      ← hf_dep.toFnParam_projCoords (Φ₁ (W2.projCoords {m : Fin n | p + 1 ≤ m.val} w, θ)) θ]
    congr 1
    congr 1
    apply Cn.ext; intro m
    rw [W2.projCoords_apply, W2.projCoords_apply]
    by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
    · rw [ite_true hm, ite_true hm]
      exact hΦ₁_pp_proj w θ m hm
    · rw [ite_false hm, ite_false hm]
  have hproj_Phi2 : ∀ (u : Cn n) (θ : Cn 1),
      W2.projCoords {m : Fin n | p + 1 ≤ m.val} (Φ₂ (u, θ)) =
        W2.projCoords {m : Fin n | p + 1 ≤ m.val} u := by
    intro u θ
    apply Cn.ext; intro m
    rw [W2.projCoords_apply, W2.projCoords_apply]
    by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
    · rw [ite_true hm, ite_true hm]
      have hnp : ¬(1 ≤ m.val ∧ m.val ≤ p) := by change p + 1 ≤ m.val at hm; omega
      dsimp only [Φ₂]; simp [hnp]
    · rw [ite_false hm, ite_false hm]
  have step8 :
      Φ₂ ∈ Ls.kmaps 1 ∧
      (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => Φ₂ x k) = Poly.toFnParam q) ∧
      (∀ i : Fin p,
        Atilde i ∈ Ls.hclass 1 (1 / 2) ∧
        W2.DependsOnZParamFrom (p + 1) (Atilde i)) ∧
      (∀ (u : Cn n) (θ : Cn 1),
        cplx (F.r i₀) (Φ₁ (Φ₂ (u, θ), θ), θ) =
          ((2 * (u i₀).re + ∑ i : Fin p, ‖u (idxP i)‖ ^ 2 : ℝ) : ℂ) +
            (∑ i : Fin p,
              (u (idxP i) * Poly.toFnParam (Atilde i) (u, θ) +
                conj (u (idxP i)) * conj (Poly.toFnParam (Atilde i) (u, θ)))) +
            Poly.toFnParam (M₀ + Gm₀ + Poly.conjPoly Gm₀) (Φ₁ (u, θ), θ)) := by
    have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
    have hΦ₂_mem : Φ₂ ∈ Ls.kmaps 1 :=
      core_Phi2_mem_kmaps Ls hp hpn step5.1 hB_unit
    have hΦ₂_hol : ∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => Φ₂ x k) = Poly.toFnParam q := by
      intro k
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hrec : ∀ j : Fin p, Ls.recip (idxP j) = Ls.recip k := fun j => by
          change (Ls.lam (idxP j))⁻¹ = (Ls.lam k)⁻¹
          rw [hp (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega), hp k hk.1 hk.2]
        refine ⟨∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j • Poly.zParam (idxP j), ?_, ?_, ?_⟩
        · refine hclassParam_sum Ls (Ls.recip k) Finset.univ
            (fun j => B ⟨k.val - 1, by omega⟩ j • Poly.zParam (idxP j)) fun j _ => ?_
          rw [← hrec j]
          exact HclassParam.smul _ (zParam_mem_hclass Ls (idxP j))
        · exact Poly.isHolomorphic_sum Finset.univ fun j _ =>
            Poly.IsHolomorphic.smul _ (isHolomorphic_zParam (idxP j))
        · funext x
          change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
            ∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j * x.1 (idxP j) else x.1 k) = _
          rw [dite_true hk, toFnParam_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [toFnParam_smul, Poly.toFnParam_zParam]
      · refine ⟨Poly.zParam k, zParam_mem_hclass Ls k, isHolomorphic_zParam k, ?_⟩
        funext x
        dsimp only [Φ₂]
        simp [hk]
    have hA_sub : ∀ j : Fin p,
        substPoly (A j) P₁ ∈ Ls.hclass 1 (1 / 2) ∧
        W2.DependsOnZParamFrom (p + 1) (substPoly (A j) P₁) ∧
        ∀ (u : Cn n) (θ : Cn 1),
          Poly.toFnParam (substPoly (A j) P₁) (u, θ) = Poly.toFnParam (A j) (Φ₁ (u, θ), θ) := by
      intro j
      have hAj := hb.2.2.2.2.2.2.1 j
      obtain ⟨heval, hmem_sub, _⟩ := (W2.subst Ls hAj.1).1 P₁ hP₁_hclass
      have hdep_sub : W2.DependsOnZParamFrom (p + 1) (substPoly (A j) P₁) :=
        dependsOnZParam_substPoly hAj.2.1 fun m hm => (hP₁_props m).2.2.2.2.1 hm
      refine ⟨hmem_sub, hdep_sub, fun u θ => ?_⟩
      exact (heval u θ).trans (by rw [hP₁_mk_eq])
    have hQ_sub : ∀ j : Fin p,
        substPoly (Q j) P₁ ∈ Ls.hclass 1 (1 / 2) ∧
        W2.DependsOnZParamFrom (p + 1) (substPoly (Q j) P₁) ∧
        ∀ (u : Cn n) (θ : Cn 1),
          Poly.toFnParam (substPoly (Q j) P₁) (u, θ) = Poly.toFnParam (Q j) (Φ₁ (u, θ), θ) := by
      intro j
      have hQj := step4.2.1 j
      obtain ⟨heval, hmem_sub, _⟩ := (W2.subst Ls hQj.1).1 P₁ hP₁_hclass
      have hdep_sub : W2.DependsOnZParamFrom (p + 1) (substPoly (Q j) P₁) :=
        dependsOnZParam_substPoly hQj.2.2.1 fun m hm => (hP₁_props m).2.2.2.2.1 hm
      refine ⟨hmem_sub, hdep_sub, fun u θ => ?_⟩
      exact (heval u θ).trans (by rw [hP₁_mk_eq])
    have hAtilde_props : ∀ i : Fin p,
        Atilde i ∈ Ls.hclass 1 (1 / 2) ∧ W2.DependsOnZParamFrom (p + 1) (Atilde i) := by
      intro i
      refine ⟨?_, ?_⟩
      · exact hclassParam_sum Ls (1 / 2) Finset.univ
          (fun j => B j i • (substPoly (A j) P₁ + substPoly (Q j) P₁)) fun j _ =>
          HclassParam.smul (B j i) (HclassParam.add (hA_sub j).1 (hQ_sub j).1)
      · exact dependsOnZParam_finset_sum Finset.univ fun j _ =>
          dependsOnZParam_smul (B j i) ((hA_sub j).2.1.add (hQ_sub j).2.1)
    refine ⟨hΦ₂_mem, hΦ₂_hol, hAtilde_props, fun u θ => ?_⟩
    rw [step7.2 (Φ₂ (u, θ)) θ]
    have hΦ₂_i0 : Φ₂ (u, θ) i₀ = u i₀ := by
      have h0 : ¬(1 ≤ i₀.val ∧ i₀.val ≤ p) := by dsimp [i₀]; omega
      dsimp only [Φ₂]; simp [h0]
    have hΦ₂_idx : ∀ j : Fin p, Φ₂ (u, θ) (idxP j) = B.mulVec (fun k => u (idxP k)) j := by
      intro j
      have hj : 1 ≤ (idxP j).val ∧ (idxP j).val ≤ p := by dsimp [idxP]; omega
      dsimp only [Φ₂]
      rw [dite_true hj]
      have hfin : (⟨(idxP j).val - 1, by omega⟩ : Fin p) = j := Fin.ext (by dsimp [idxP])
      rw [hfin]
      rfl
    have hquad :
        (∑ i : Fin p, ∑ j : Fin p,
          C i j * Φ₂ (u, θ) (idxP i) * conj (Φ₂ (u, θ) (idxP j))) =
          ((∑ i : Fin p, ‖u (idxP i)‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hΦ₂_idx]
      rw [hB_vec (fun k => u (idxP k))]
      push_cast
      rfl
    have hAQ_Φ₂ : ∀ j : Fin p,
        Poly.toFnParam (A j + Q j) (Φ₁ (Φ₂ (u, θ), θ), θ) =
          Poly.toFnParam (substPoly (A j) P₁ + substPoly (Q j) P₁) (u, θ) := by
      intro j
      rw [Poly.toFnParam_add, Poly.toFnParam_add, (hA_sub j).2.2 u θ, (hQ_sub j).2.2 u θ]
      have hA_eq := hA_eval_proj (A j) (hb.2.2.2.2.2.2.1 j).2.1 (Φ₂ (u, θ)) θ
      have hQ_eq := hA_eval_proj (Q j) (step4.2.1 j).2.2.1 (Φ₂ (u, θ)) θ
      rw [hproj_Phi2 u θ] at hA_eq hQ_eq
      rw [hA_eq, hQ_eq, ← hA_eval_proj (A j) (hb.2.2.2.2.2.2.1 j).2.1 u θ,
        ← hA_eval_proj (Q j) (step4.2.1 j).2.2.1 u θ]
    have hlin :
        (∑ j : Fin p,
          (Φ₂ (u, θ) (idxP j) * Poly.toFnParam (A j + Q j) (Φ₁ (Φ₂ (u, θ), θ), θ) +
            conj (Φ₂ (u, θ) (idxP j)) *
              conj (Poly.toFnParam (A j + Q j) (Φ₁ (Φ₂ (u, θ), θ), θ)))) =
          ∑ i : Fin p,
            (u (idxP i) * Poly.toFnParam (Atilde i) (u, θ) +
              conj (u (idxP i)) * conj (Poly.toFnParam (Atilde i) (u, θ))) := by
      simp_rw [hΦ₂_idx, hAQ_Φ₂, Matrix.mulVec, dotProduct]
      have hs1 :
          (∑ j : Fin p, (∑ i : Fin p, B j i * u (idxP i)) *
            Poly.toFnParam (substPoly (A j) P₁ + substPoly (Q j) P₁) (u, θ)) =
          ∑ i : Fin p, u (idxP i) * Poly.toFnParam (Atilde i) (u, θ) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [Atilde]
        rw [toFnParam_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toFnParam_smul]
        ring
      have hs2 :
          (∑ j : Fin p, conj (∑ i : Fin p, B j i * u (idxP i)) *
            conj (Poly.toFnParam (substPoly (A j) P₁ + substPoly (Q j) P₁) (u, θ))) =
          ∑ i : Fin p, conj (u (idxP i)) * conj (Poly.toFnParam (Atilde i) (u, θ)) := by
        have h := congrArg conj hs1
        simpa only [map_sum, map_mul] using h
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1, hs2]
    have htail :
        Poly.toFnParam (M₀ + Gm₀ + Poly.conjPoly Gm₀) (Φ₁ (Φ₂ (u, θ), θ), θ) =
          Poly.toFnParam (M₀ + Gm₀ + Poly.conjPoly Gm₀) (Φ₁ (u, θ), θ) := by
      have hdep_tail : W2.DependsOnZParamFrom (p + 1) (M₀ + Gm₀ + Poly.conjPoly Gm₀) :=
        (hb.2.2.1.add step4.2.2.2.2.1).add (dependsOnZParam_conjPoly step4.2.2.2.2.1)
      rw [hA_eval_proj _ hdep_tail (Φ₂ (u, θ)) θ, hproj_Phi2 u θ, ← hA_eval_proj _ hdep_tail u θ]
    rw [hΦ₂_i0, hquad, hlin, htail, Complex.ofReal_add]
  -- Step 9: Monomials of Ã_i contain some ū_l (from A_j) or some θ̄ and u_l (from Q_j)
  have hA_sub_beta : ∀ j : Fin p, HasNonzeroBeta (substPoly (A j) P₁) := by
    intro j
    have hAj_beta : HasNonzeroBeta (A j) := by
      intro α β γ δ hc hβ0
      obtain ⟨k, _, hβk⟩ := (hb.2.2.2.2.2.2.1 j).2.2 α β γ δ hc
      exact hβk (congrFun hβ0 k)
    exact hasNonzeroBeta_substPoly hAj_beta fun m => (hP₁_props m).2.2.2.1
  have hQ_sub_alpha : ∀ j : Fin p, HasNonzeroAlpha (substPoly (Q j) P₁) :=
    fun j => hasNonzeroAlpha_substPoly (step4.2.1 j).2.2.2.1 fun m => (hP₁_props m).2.2.2.1
  have hQ_sub_delta : ∀ j : Fin p, HasNonzeroDelta (substPoly (Q j) P₁) :=
    fun j => hasNonzeroDelta_substPoly (step4.2.1 j).2.2.2.2 P₁
  have step9 : ∀ (i : Fin p) (α β : Fin n → ℕ) (γ δ : Fin 1 → ℕ),
      Poly.zcoeffParam (Atilde i) α β γ δ ≠ 0 → β ≠ 0 ∨ δ ≠ 0 := by
    intro i α β γ δ hc
    refine HasNonzeroBetaOrDelta.sum Finset.univ (fun j _ => ?_) α β γ δ hc
    refine HasNonzeroBetaOrDelta.smul (B j i) ?_
    refine HasNonzeroBetaOrDelta.add (fun α' β' γ' δ' hc' => Or.inl (hA_sub_beta j α' β' γ' δ' hc'))
      (fun α' β' γ' δ' hc' => Or.inr (hQ_sub_delta j α' β' γ' δ' hc'))
  -- Step 10: Removing the antiholomorphic part (no u_l, no θ) K_i, H_i and map Φ₃
  let Kbar : Fin p → Poly (Fin n ⊕ Fin 1) := fun i =>
    filterP (fun α _ γ _ => α = 0 ∧ γ = 0) (Atilde i)
  let H : Fin p → Poly (Fin n ⊕ Fin 1) := fun i =>
    filterP (fun α _ γ _ => α ≠ 0 ∨ γ ≠ 0) (Atilde i)
  let K : Fin p → Poly (Fin n ⊕ Fin 1) := fun i => Poly.conjPoly (Kbar i)
  let Φ₃ : Cn n × Cn 1 → Cn n := fun x =>
    Cn.mk fun k =>
      if hk : 1 ≤ k.val ∧ k.val ≤ p then
        x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
      else x.1 k
  have step10 :
      (∀ i : Fin p,
        Poly.conjPoly (K i) + H i = Atilde i ∧
        K i ∈ Ls.hclass 1 (1 / 2) ∧ (K i).IsHolomorphic ∧
        W2.DependsOnZParamFrom (p + 1) (K i) ∧
        HasNonzeroAlpha (K i) ∧
        H i ∈ Ls.hclass 1 (1 / 2) ∧
        W2.DependsOnZParamFrom (p + 1) (H i) ∧
        W2.WithoutPureTerms (H i) ∧
        HasNonzeroBetaOrDelta (H i)) ∧
      Φ₃ ∈ Ls.kmaps 1 ∧
      (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => Φ₃ x k) = Poly.toFnParam q) := by
    have hKH_props : ∀ i : Fin p,
        Poly.conjPoly (K i) + H i = Atilde i ∧
        K i ∈ Ls.hclass 1 (1 / 2) ∧ (K i).IsHolomorphic ∧
        W2.DependsOnZParamFrom (p + 1) (K i) ∧
        HasNonzeroAlpha (K i) ∧
        H i ∈ Ls.hclass 1 (1 / 2) ∧
        W2.DependsOnZParamFrom (p + 1) (H i) ∧
        W2.WithoutPureTerms (H i) ∧
        HasNonzeroBetaOrDelta (H i) := by
      intro i
      have hAt_mem := (step8.2.2.1 i).1
      have hAt_dep := (step8.2.2.1 i).2
      have hKbar_mem : Kbar i ∈ Ls.hclass 1 (1 / 2) := filterP_mem_hclass Ls hAt_mem _
      have hK_mem : K i ∈ Ls.hclass 1 (1 / 2) :=
        (W2.monomialCalculus Ls (Kbar i) 0 (1 / 2) 0).2.1 hKbar_mem
      have hK_hol : (K i).IsHolomorphic := by
        rw [Poly.isHolomorphic_param_iff]
        intro α β γ δ hc
        rw [zcoeffParam_conjPoly] at hc
        dsimp only [Kbar] at hc
        rw [zcoeffParam_filterP] at hc
        by_cases hαγ : β = 0 ∧ δ = 0
        · exact hαγ
        · rw [ite_false hαγ, map_zero] at hc; exact absurd rfl hc
      have hK_dep : W2.DependsOnZParamFrom (p + 1) (K i) :=
        dependsOnZParam_conjPoly (dependsOnZParam_filterP hAt_dep _)
      have hAt_zero_beta : ∀ β γ δ, Poly.zcoeffParam (Atilde i) 0 β γ δ ≠ 0 → β ≠ 0 := by
        intro β γ δ hc
        have hsum_A : Poly.zcoeffParam (Atilde i) 0 β γ δ =
            ∑ j : Fin p, B j i * Poly.zcoeffParam (substPoly (A j) P₁) 0 β γ δ := by
          dsimp only [Atilde]
          rw [zcoeffParam_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zcoeffParam_smul, zcoeffParam_add]
          have hQ0 : Poly.zcoeffParam (substPoly (Q j) P₁) 0 β γ δ = 0 := by
            by_contra hne
            exact hQ_sub_alpha j 0 β γ δ hne rfl
          rw [hQ0, add_zero]
        rw [hsum_A] at hc
        obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        exact hA_sub_beta j 0 β γ δ (right_ne_zero_of_mul hj_ne)
      have hK_alpha : HasNonzeroAlpha (K i) := by
        intro α β γ δ hc
        rw [zcoeffParam_conjPoly] at hc
        dsimp only [Kbar] at hc
        rw [zcoeffParam_filterP] at hc
        by_cases hαγ : β = 0 ∧ δ = 0
        · rw [ite_true hαγ] at hc
          have hc' : Poly.zcoeffParam (Atilde i) 0 α δ γ ≠ 0 := by
            rw [hαγ.1] at hc
            exact fun h0 => hc (by rw [h0, map_zero])
          exact hAt_zero_beta α δ γ hc'
        · rw [ite_false hαγ, map_zero] at hc; exact absurd rfl hc
      have hH_mem : H i ∈ Ls.hclass 1 (1 / 2) := filterP_mem_hclass Ls hAt_mem _
      have hH_dep : W2.DependsOnZParamFrom (p + 1) (H i) := dependsOnZParam_filterP hAt_dep _
      have hH_bd : HasNonzeroBetaOrDelta (H i) := by
        intro α β γ δ hc
        dsimp only [H] at hc
        rw [zcoeffParam_filterP] at hc
        by_cases hαγ : α ≠ 0 ∨ γ ≠ 0
        · rw [ite_true hαγ] at hc; exact step9 i α β γ δ hc
        · rw [ite_false hαγ] at hc; exact absurd rfl hc
      have hH_np : W2.WithoutPureTerms (H i) := by
        rw [W2.withoutPureTerms_param_iff]
        intro α β γ δ hc hpure
        have hbd := hH_bd α β γ δ hc
        dsimp only [H] at hc
        rw [zcoeffParam_filterP] at hc
        by_cases hαγ : α ≠ 0 ∨ γ ≠ 0
        · rcases hpure with ⟨hβ0, hδ0, _⟩ | ⟨hα0, hγ0, _⟩
          · rcases hbd with hβ | hδ
            · exact hβ hβ0
            · exact hδ hδ0
          · rcases hαγ with h | h <;> [exact h hα0; exact h hγ0]
        · rw [ite_false hαγ] at hc; exact absurd rfl hc
      have hsum : Poly.conjPoly (K i) + H i = Atilde i := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        have hconjK : Poly.conjPoly (K i) = Kbar i := Poly.conjPoly_conjPoly (Kbar i)
        rw [hconjK, zcoeffParam_add]
        dsimp only [Kbar, H]
        rw [zcoeffParam_filterP, zcoeffParam_filterP]
        by_cases hαγ : α = 0 ∧ γ = 0
        · have hnot : ¬(α ≠ 0 ∨ γ ≠ 0) := by push Not; exact hαγ
          rw [ite_true hαγ, ite_false hnot, add_zero]
        · have hnot : α ≠ 0 ∨ γ ≠ 0 := by rw [not_and_or] at hαγ; exact hαγ
          rw [ite_false hαγ, ite_true hnot, zero_add]
      exact ⟨hsum, hK_mem, hK_hol, hK_dep, hK_alpha, hH_mem, hH_dep, hH_np, hH_bd⟩
    have hΦ₃_mem : Φ₃ ∈ Ls.kmaps 1 :=
      core_Phi3_mem_kmaps Ls hp fun i =>
        ⟨(hKH_props i).2.1, (hKH_props i).2.2.1.isHolomorphicInZ,
          (hKH_props i).2.2.2.1, (hKH_props i).2.2.2.2.1⟩
    have hΦ₃_hol : ∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => Φ₃ x k) = Poly.toFnParam q := by
      intro k
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · let idx : Fin p := ⟨k.val - 1, by omega⟩
        have hrec : Ls.recip k = 1 / 2 := by
          change (Ls.lam k)⁻¹ = 1 / 2
          rw [hp k hk.1 hk.2]; norm_num
        refine ⟨Poly.zParam k - K idx, ?_,
          Poly.IsHolomorphic.sub (isHolomorphic_zParam k) (hKH_props idx).2.2.1, ?_⟩
        · rw [hrec]
          exact hclassParam_sub (hrec ▸ zParam_mem_hclass Ls k) (hKH_props idx).2.1
        · funext x
          change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
            x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x else x.1 k) = _
          rw [dite_true hk, toFnParam_sub, Poly.toFnParam_zParam]
      · refine ⟨Poly.zParam k, zParam_mem_hclass Ls k, isHolomorphic_zParam k, ?_⟩
        funext x
        dsimp only [Φ₃]
        simp [hk]
    exact ⟨hKH_props, hΦ₃_mem, hΦ₃_hol⟩
  -- Step 11: Normal form equations for Φ := Φ₁ ∘ Φ₂ ∘ Φ₃
  let Φ : Cn n × Cn 1 → Cn n := kmapComp Φ₁ (kmapComp Φ₂ Φ₃)
  let f : Fin n → Poly (Fin n ⊕ Fin 1) := fun k =>
    if k.val = 0 then
      substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁) -
        (∑ i : Fin p, K i * Poly.conjPoly (K i)) -
        (∑ i : Fin p, (K i * H i + Poly.conjPoly (K i) * Poly.conjPoly (H i)))
    else if hk : 1 ≤ k.val ∧ k.val ≤ p then H ⟨k.val - 1, by omega⟩
    else if k.val < v then substPoly (Gkm k + Poly.conjPoly (Gkm k) + Mk k) P₁
    else 0
  have hproj_Φ₂₃ : ∀ (w : Cn n) (θ : Cn 1),
      W2.projCoords {m : Fin n | p + 1 ≤ m.val} (kmapComp Φ₂ Φ₃ (w, θ)) =
        W2.projCoords {m : Fin n | p + 1 ≤ m.val} w := by
    intro w θ
    apply Cn.ext; intro m
    rw [W2.projCoords_apply, W2.projCoords_apply]
    by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
    · rw [ite_true hm, ite_true hm]
      have hnp : ¬(1 ≤ m.val ∧ m.val ≤ p) := by change p + 1 ≤ m.val at hm; omega
      change Φ₂ (Φ₃ (w, θ), θ) m = w m
      have h2 : Φ₂ (Φ₃ (w, θ), θ) m = Φ₃ (w, θ) m := by dsimp only [Φ₂]; simp [hnp]
      have h3m : Φ₃ (w, θ) m = w m := by dsimp only [Φ₃]; simp [hnp]
      rw [h2, h3m]
    · rw [ite_false hm, ite_false hm]
  have step11 :
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ (w : Cn n) (θ : Cn 1),
        cplx (F.r k) (Φ (w, θ), θ) = ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ)) ∧
      (∀ (w : Cn n) (θ : Cn 1),
        cplx (F.r i₀) (Φ (w, θ), θ) =
          ((2 * (w i₀).re + ∑ j : Fin p, ‖w (idxP j)‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFnParam (f i₀) (w, θ) +
            ∑ j : Fin p,
              ((2 * (w (idxP j) * Poly.toFnParam (f (idxP j)) (w, θ)).re : ℝ) : ℂ)) := by
    have hrk_sub : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (Gkm k + Poly.conjPoly (Gkm k) + Mk k) ∈ Ls.hclass 1 (Ls.recip k) ∧
        W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gkm k + Poly.conjPoly (Gkm k) + Mk k) ∧
        ∀ (w : Cn n) (θ : Cn 1),
          Poly.toFnParam (f k) (w, θ) =
            Poly.toFnParam (Gkm k + Poly.conjPoly (Gkm k) + Mk k) (Φ₁ (w, θ), θ) := by
      intro k hk1 hkv
      have hkc := hc.2 k hk1 hkv
      have hk3 := step3.2 k hk1 hkv
      have hmem : Gkm k + Poly.conjPoly (Gkm k) + Mk k ∈ Ls.hclass 1 (Ls.recip k) := by
        refine HclassParam.add (HclassParam.add hk3.2.2.2.2.2.2.1 ?_) hkc.2.2.2.2.1
        exact (W2.monomialCalculus Ls (Gkm k) 0 (Ls.recip k) 0).2.1 hk3.2.2.2.2.2.2.1
      have hdep : W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gkm k + Poly.conjPoly (Gkm k) + Mk k) :=
        (hk3.2.2.2.2.2.2.2.2.2.2.1.add (dependsOnZParam_conjPoly hk3.2.2.2.2.2.2.2.2.2.2.1)).add
          hkc.2.2.2.2.2.2.2.2.2.1
      obtain ⟨heval, _, _⟩ := (W2.subst Ls hmem).1 P₁ hP₁_hclass
      have hk0 : k.val ≠ 0 := by omega
      have hkp : ¬(1 ≤ k.val ∧ k.val ≤ p) := by omega
      refine ⟨hmem, hdep, fun w θ => ?_⟩
      have hfk : f k = substPoly (Gkm k + Poly.conjPoly (Gkm k) + Mk k) P₁ := by
        dsimp only [f]
        rw [ite_false hk0, dite_false hkp, ite_true hkv]
      rw [hfk, heval w θ, hP₁_mk_eq]
    refine ⟨fun k hk1 hkv w θ => ?_, fun w θ => ?_⟩
    · let u := kmapComp Φ₂ Φ₃ (w, θ)
      have hu_k : u k = w k := by
        have hnp : ¬(1 ≤ k.val ∧ k.val ≤ p) := by omega
        dsimp only [u, kmapComp]
        have h2 : Φ₂ (Φ₃ (w, θ), θ) k = Φ₃ (w, θ) k := by dsimp only [Φ₂]; simp [hnp]
        have h3k : Φ₃ (w, θ) k = w k := by dsimp only [Φ₃]; simp [hnp]
        rw [h2, h3k]
      have hΦ_eq : Φ (w, θ) = Φ₁ (u, θ) := rfl
      rw [hΦ_eq, step7.1 k hk1 hkv u θ, hu_k, (hrk_sub k hk1 hkv).2.2 w θ]
      have hdep_k : W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gkm k + Poly.conjPoly (Gkm k) + Mk k) := (hrk_sub k hk1 hkv).2.1
      have hdep_pp : W2.DependsOnZParamFrom (p + 1)
          (Gkm k + Poly.conjPoly (Gkm k) + Mk k) := by
        refine hdep_k.mono fun j hj => ?_
        have h2lt : (2 : ℝ) < Ls.lam j := by
          have hk3 : 3 ≤ Ls.lam k := h3 k hk1
          change Ls.lam k < Ls.lam j at hj
          linarith
        exact (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp h2lt
      rw [hA_eval_proj _ hdep_pp u θ, hproj_Φ₂₃ w θ, ← hA_eval_proj _ hdep_pp w θ]
    · have hΦ_eq : Φ (w, θ) = Φ₁ (Φ₂ (Φ₃ (w, θ), θ), θ) := rfl
      rw [hΦ_eq, step8.2.2.2 (Φ₃ (w, θ)) θ]
      have hΦ₃_i0 : Φ₃ (w, θ) i₀ = w i₀ := by
        have h0 : ¬(1 ≤ i₀.val ∧ i₀.val ≤ p) := by dsimp [i₀]; omega
        dsimp only [Φ₃]; simp [h0]
      have hΦ₃_proj : W2.projCoords {m : Fin n | p + 1 ≤ m.val} (Φ₃ (w, θ)) =
          W2.projCoords {m : Fin n | p + 1 ≤ m.val} w := by
        apply Cn.ext; intro m
        rw [W2.projCoords_apply, W2.projCoords_apply]
        by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
        · rw [ite_true hm, ite_true hm]
          have hnp : ¬(1 ≤ m.val ∧ m.val ≤ p) := by change p + 1 ≤ m.val at hm; omega
          dsimp only [Φ₃]; simp [hnp]
        · rw [ite_false hm, ite_false hm]
      have hΦ₃_idx : ∀ i : Fin p, Φ₃ (w, θ) (idxP i) =
          w (idxP i) - Poly.toFnParam (K i) (w, θ) := by
        intro i
        have hi : 1 ≤ (idxP i).val ∧ (idxP i).val ≤ p := by dsimp [idxP]; omega
        dsimp only [Φ₃]
        rw [dite_true hi]
        have hfin : (⟨(idxP i).val - 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp [idxP])
        rw [hfin]
      have hAt_Φ₃ : ∀ i : Fin p, Poly.toFnParam (Atilde i) (Φ₃ (w, θ), θ) =
          conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ) := by
        intro i
        have hdep := (step8.2.2.1 i).2
        rw [← hdep.toFnParam_projCoords (Φ₃ (w, θ)) θ, hΦ₃_proj,
          hdep.toFnParam_projCoords w θ, ← (step10.1 i).1,
          Poly.toFnParam_add, Poly.toFnParam_conjPoly]
      have htail_eq :
          Poly.toFnParam (M₀ + Gm₀ + Poly.conjPoly Gm₀) (Φ₁ (Φ₃ (w, θ), θ), θ) =
            Poly.toFnParam (substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁)) (w, θ) := by
        have hdep_tail : W2.DependsOnZParamFrom (p + 1) (M₀ + Gm₀ + Poly.conjPoly Gm₀) :=
          (hb.2.2.1.add step4.2.2.2.2.1).add (dependsOnZParam_conjPoly step4.2.2.2.2.1)
        rw [hA_eval_proj _ hdep_tail (Φ₃ (w, θ)) θ, hΦ₃_proj, ← hA_eval_proj _ hdep_tail w θ]
        obtain ⟨hM₀_ev, _, _⟩ := (W2.subst Ls hb.2.1).1 P₁ hP₁_hclass
        obtain ⟨hGm₀_ev, _, _⟩ := (W2.subst Ls step4.2.2.1).1 P₁ hP₁_hclass
        simp only [Poly.toFnParam_add, Poly.toFnParam_conjPoly]
        rw [hM₀_ev w θ, hGm₀_ev w θ, hP₁_mk_eq]
      have hf0_eq :
          Poly.toFnParam (f i₀) (w, θ) =
            Poly.toFnParam (substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁)) (w, θ) -
              (∑ i : Fin p, Poly.toFnParam (K i) (w, θ) * conj (Poly.toFnParam (K i) (w, θ))) -
              (∑ i : Fin p,
                (Poly.toFnParam (K i) (w, θ) * Poly.toFnParam (H i) (w, θ) +
                  conj (Poly.toFnParam (K i) (w, θ)) * conj (Poly.toFnParam (H i) (w, θ)))) := by
        have hi₀0 : i₀.val = 0 := rfl
        have hf0 : f i₀ =
            substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁) -
              (∑ i : Fin p, K i * Poly.conjPoly (K i)) -
              (∑ i : Fin p, (K i * H i + Poly.conjPoly (K i) * Poly.conjPoly (H i))) := by
          dsimp only [f]; rw [ite_true hi₀0]
        rw [hf0, toFnParam_sub, toFnParam_sub, toFnParam_sum, toFnParam_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [K, Poly.toFnParam_mul, Poly.toFnParam_conjPoly]
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [K, Poly.toFnParam_add, Poly.toFnParam_mul, Poly.toFnParam_conjPoly]
      have hfP_eq : ∀ j : Fin p, f (idxP j) = H j := by
        intro j
        have hj0 : (idxP j).val ≠ 0 := by dsimp [idxP]; omega
        have hjp : 1 ≤ (idxP j).val ∧ (idxP j).val ≤ p := by dsimp [idxP]; omega
        dsimp only [f]
        rw [ite_false hj0, dite_true hjp]
        have hfin : (⟨(idxP j).val - 1, by omega⟩ : Fin p) = j := Fin.ext (by dsimp [idxP])
        rw [hfin]
      have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hΦ₃_i0, htail_eq, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum,
        Complex.ofReal_sum]
      simp_rw [hnorm_sq, hΦ₃_idx, hAt_Φ₃, hfP_eq]
      have h2re_sum :
          (∑ j : Fin p,
            ((2 * (w (idxP j) * Poly.toFnParam (H j) (w, θ)).re : ℝ) : ℂ)) =
            ∑ i : Fin p,
              (w (idxP i) * Poly.toFnParam (H i) (w, θ) +
                conj (w (idxP i)) * conj (Poly.toFnParam (H i) (w, θ))) :=
        Finset.sum_congr rfl fun i _ => by rw [← add_conj_eq_two_re, map_mul]
      rw [h2re_sum, hf0_eq]
      have hsum_alg :
          (∑ i : Fin p,
            (w (idxP i) - Poly.toFnParam (K i) (w, θ)) *
              conj (w (idxP i) - Poly.toFnParam (K i) (w, θ))) +
          (∑ i : Fin p,
            ((w (idxP i) - Poly.toFnParam (K i) (w, θ)) *
                (conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ)) +
              conj (w (idxP i) - Poly.toFnParam (K i) (w, θ)) *
                conj (conj (Poly.toFnParam (K i) (w, θ)) + Poly.toFnParam (H i) (w, θ)))) =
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
        rw [map_sub, map_add, Complex.conj_conj]
        ring
      linear_combination hsum_alg
  -- Step 12: No pure terms and tail dependence, yielding `IsNormalizedParam`
  have step12 :
      (∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f i)) ∧
      (∀ i : Fin n, i.val ≤ p → W2.DependsOnZParamFrom (p + 1) (f i)) ∧
      IsNormalizedParam p v (F.toParamData.pullback Φ) := by
    have hP₁_hol_zero : ∀ m : Fin n,
        (P₁ m).IsHolomorphicInZ ∧ ∀ θ : Cn 1, Poly.toFnParam (P₁ m) (0, θ) = 0 :=
      fun m => ⟨(hP₁_props m).2.1.isHolomorphicInZ,
        toFnParam_zero_of_hasNonzeroAlpha (hP₁_props m).2.2.2.1⟩
    have hP₁_hol : ∀ m : Fin n, (P₁ m).IsHolomorphic := fun m => (hP₁_props m).2.1
    have hnp : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f i) := by
      intro i hiv
      by_cases hi0 : i.val = 0
      · have hf0 : f i =
            substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁) -
              (∑ j : Fin p, K j * Poly.conjPoly (K j)) -
              (∑ j : Fin p, (K j * H j + Poly.conjPoly (K j) * Poly.conjPoly (H j))) := by
          dsimp only [f]; rw [ite_true hi0]
        rw [hf0]
        have hM₀_mix : W2.IsZMixedParam (substPoly M₀ P₁) :=
          ((W2.subst Ls hb.2.1).1 P₁ hP₁_hclass).2.2 hP₁_hol_zero |>.1 hb.2.2.2.1
        have hGm₀_np : W2.WithoutPureTerms (substPoly Gm₀ P₁) :=
          (((W2.subst Ls step4.2.2.1).1 P₁ hP₁_hclass).2.2 hP₁_hol_zero).2 hP₁_hol
            step4.2.2.2.2.2.2.2
        have hKK_np : ∀ j : Fin p, W2.WithoutPureTerms (K j * Poly.conjPoly (K j)) := by
          intro j
          refine W2.IsZMixedParam.withoutPureTerms (isZMixedParam_mul_of_alpha_beta
            (step10.1 j).2.2.2.2.1 ((hasNonzeroBeta_conjPoly_iff (K j)).mpr (step10.1 j).2.2.2.2.1))
        have hKH_np : ∀ j : Fin p,
            W2.WithoutPureTerms (K j * H j + Poly.conjPoly (K j) * Poly.conjPoly (H j)) := by
          intro j
          have h1' : W2.WithoutPureTerms (K j * H j) :=
            withoutPureTerms_of_alpha_betaOrDelta
              ((step10.1 j).2.2.2.2.1.mul_left (H j))
              ((step10.1 j).2.2.2.2.2.2.2.2.mul_right (K j))
          have h2' : W2.WithoutPureTerms (Poly.conjPoly (K j) * Poly.conjPoly (H j)) := by
            rw [← conjPoly_mul_param]
            exact withoutPureTerms_conjPoly h1'
          exact h1'.add h2'
        exact withoutPureTerms_sub
          (withoutPureTerms_sub
            ((hM₀_mix.withoutPureTerms.add hGm₀_np).add (withoutPureTerms_conjPoly hGm₀_np))
            (withoutPureTerms_sum Finset.univ fun j _ => hKK_np j))
          (withoutPureTerms_sum Finset.univ fun j _ => hKH_np j)
      · by_cases hip : 1 ≤ i.val ∧ i.val ≤ p
        · have hfi : f i = H ⟨i.val - 1, by omega⟩ := by
            dsimp only [f]; rw [ite_false hi0, dite_true hip]
          rw [hfi]
          exact (step10.1 ⟨i.val - 1, by omega⟩).2.2.2.2.2.2.2.1
        · have hfi : f i = substPoly (Gkm i + Poly.conjPoly (Gkm i) + Mk i) P₁ := by
            dsimp only [f]; rw [ite_false hi0, dite_false hip, ite_true hiv]
          rw [hfi]
          have hi1 : p + 1 ≤ i.val := by omega
          have hci := hc.2 i hi1 hiv
          have h3i := step3.2 i hi1 hiv
          have hmem : Gkm i + Poly.conjPoly (Gkm i) + Mk i ∈ Ls.hclass 1 (Ls.recip i) := by
            refine HclassParam.add (HclassParam.add h3i.2.2.2.2.2.2.1 ?_) hci.2.2.2.2.1
            exact (W2.monomialCalculus Ls (Gkm i) 0 (Ls.recip i) 0).2.1 h3i.2.2.2.2.2.2.1
          have hnp_in : W2.WithoutPureTerms (Gkm i + Poly.conjPoly (Gkm i) + Mk i) :=
            (h3i.2.2.2.2.2.2.2.2.2.2.2.add (withoutPureTerms_conjPoly h3i.2.2.2.2.2.2.2.2.2.2.2)).add
              hci.2.2.2.2.2.1.withoutPureTerms
          exact (((W2.subst Ls hmem).1 P₁ hP₁_hclass).2.2 hP₁_hol_zero).2 hP₁_hol hnp_in
    have hdep : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZParamFrom (p + 1) (f i) := by
      intro i hip
      by_cases hi0 : i.val = 0
      · have hf0 : f i =
            substPoly M₀ P₁ + substPoly Gm₀ P₁ + Poly.conjPoly (substPoly Gm₀ P₁) -
              (∑ j : Fin p, K j * Poly.conjPoly (K j)) -
              (∑ j : Fin p, (K j * H j + Poly.conjPoly (K j) * Poly.conjPoly (H j))) := by
          dsimp only [f]; rw [ite_true hi0]
        rw [hf0]
        have hM₀_dep : W2.DependsOnZParamFrom (p + 1) (substPoly M₀ P₁) :=
          dependsOnZParam_substPoly hb.2.2.1 fun m hm => (hP₁_props m).2.2.2.2.1 hm
        have hGm₀_dep : W2.DependsOnZParamFrom (p + 1) (substPoly Gm₀ P₁) :=
          dependsOnZParam_substPoly step4.2.2.2.2.1 fun m hm => (hP₁_props m).2.2.2.2.1 hm
        exact dependsOnZParam_sub
          (dependsOnZParam_sub ((hM₀_dep.add hGm₀_dep).add (dependsOnZParam_conjPoly hGm₀_dep))
            (dependsOnZParam_finset_sum Finset.univ fun j _ =>
              dependsOnZParam_mul (step10.1 j).2.2.2.1 (dependsOnZParam_conjPoly (step10.1 j).2.2.2.1)))
          (dependsOnZParam_finset_sum Finset.univ fun j _ =>
            (dependsOnZParam_mul (step10.1 j).2.2.2.1 (step10.1 j).2.2.2.2.2.2.1).add
              (dependsOnZParam_mul (dependsOnZParam_conjPoly (step10.1 j).2.2.2.1)
                (dependsOnZParam_conjPoly (step10.1 j).2.2.2.2.2.2.1)))
      · have hi1p : 1 ≤ i.val ∧ i.val ≤ p := ⟨by omega, hip⟩
        have hfi : f i = H ⟨i.val - 1, by omega⟩ := by
          dsimp only [f]; rw [ite_false hi0, dite_true hi1p]
        rw [hfi]
        exact (step10.1 ⟨i.val - 1, by omega⟩).2.2.2.2.2.2.1
    refine ⟨hnp, hdep, ⟨{
      hpv := F.hpv
      hvn := F.hvn
      f := f
      noPure := hnp
      dep_base := hdep
      eq_rk := fun k hk1 hkv w θ => step11.1 k hk1 hkv w θ
      eq_r1 := fun w θ => step11.2 w θ }⟩⟩
  -- Step 13: Final conclusions (a)–(d)
  have hΦ_mem : Φ ∈ Ls.kmaps 1 :=
    W2.KmapComp Ls step6.1 (W2.KmapComp Ls step8.1 step10.2.1)
  have hΦ_hol_coord : ∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
      q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q := by
    have hdiff_of_hol : ∀ {Ψ : Cn n × Cn 1 → Cn n},
        (∀ k : Fin n, ∃ q : Poly (Fin n ⊕ Fin 1),
          q.IsHolomorphic ∧ (fun x => Ψ x k) = Poly.toFnParam q) →
        Differentiable ℂ Ψ := by
      intro Ψ hΨ x
      rw [differentiableAt_complex_param_cn_iff]
      intro k
      obtain ⟨q, hq_hol, hq_fn⟩ := hΨ k
      rw [hq_fn]
      exact hq_hol.differentiable_toFnParam x
    have hΦ₁_diff : Differentiable ℂ Φ₁ :=
      hdiff_of_hol fun m => ⟨P₁ m, (hP₁_props m).2.1, (hP₁_props m).2.2.1⟩
    have hΦ₂_diff : Differentiable ℂ Φ₂ :=
      hdiff_of_hol fun k => let ⟨q, _, hq, he⟩ := step8.2.1 k; ⟨q, hq, he⟩
    have hΦ₃_diff : Differentiable ℂ Φ₃ :=
      hdiff_of_hol fun k => let ⟨q, _, hq, he⟩ := step10.2.2 k; ⟨q, hq, he⟩
    have hΦ₂₃_diff : Differentiable ℂ (kmapComp Φ₂ Φ₃) := fun x =>
      (hΦ₂_diff _).comp x ((hΦ₃_diff x).hasFDerivAt.prodMk
        (ContinuousLinearMap.snd ℂ (Cn n) (Cn 1)).hasFDerivAt).differentiableAt
    have hΦ_diff : Differentiable ℂ Φ := fun x =>
      (hΦ₁_diff _).comp x ((hΦ₂₃_diff x).hasFDerivAt.prodMk
        (ContinuousLinearMap.snd ℂ (Cn n) (Cn 1)).hasFDerivAt).differentiableAt
    intro k
    obtain ⟨q, hq_mem, hq_holZ, hq_fn⟩ := hΦ_mem.1 k
    have hq_hol : q.IsHolomorphic := by
      refine hq_holZ.isHolomorphic_of_dthetabar_eq_zero fun l x => ?_
      rw [← hq_fn]
      exact dthetabar_of_differentiableAt_complex
        ((differentiableAt_complex_param_cn_iff.mp (hΦ_diff x)) k) l
    exact ⟨q, hq_mem, hq_hol, hq_fn⟩
  obtain ⟨Ψ, hΨ_mem, hΦΨ, hΨΦ, hBij, hΨ_eq, _⟩ := W2.KmapInv Ls hΦ_mem
  have hInv_mem : kmapInv Φ ∈ Ls.kmaps 1 := by rwa [← hΨ_eq]
  have hInv_hol_coord : ∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
      q.IsHolomorphic ∧ (fun x => kmapInv Φ x k) = Poly.toFnParam q := by
    choose p hp_mem hp_hol hp_fn using hΦ_hol_coord
    choose q hq_mem hq_holZ hq_fn using hInv_mem.1
    have hInv_poly : ∀ x : Cn n × Cn 1, ∀ k : Fin n,
        Poly.toFnParam (p k) (Cn.mk (fun i => Poly.toFnParam (q i) x), x.2) = x.1 k := by
      rintro ⟨z, θ⟩ k
      have hmk : Cn.mk (fun i => Poly.toFnParam (q i) (z, θ)) = kmapInv Φ (z, θ) := by
        apply Cn.ext; intro i
        exact (congrFun (hq_fn i) (z, θ)).symm
      rw [hmk, ← congrFun (hp_fn k) (kmapInv Φ (z, θ), θ), ← hΨ_eq, hΦΨ z θ]
    have hq_hol : ∀ k : Fin n, (q k).IsHolomorphic :=
      Poly.isHolomorphic_of_fiber_right_inv hp_hol hq_holZ hInv_poly
    exact fun k => ⟨q k, hq_mem k, hq_hol k, hq_fn k⟩
  have step13_a : Φ ∈ Ls.kmaps 1 ∧
      (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q) ∧
      kmapInv Φ ∈ Ls.kmaps 1 ∧
      (∀ k : Fin n, ∃ q ∈ Ls.hclass 1 (Ls.recip k),
        q.IsHolomorphic ∧ (fun x => kmapInv Φ x k) = Poly.toFnParam q) :=
    ⟨hΦ_mem, hΦ_hol_coord, hInv_mem, hInv_hol_coord⟩
  have step13_b : ∃ F' : ParamFamily n 1 p v,
      F'.toParamData = F.toParamData.pullback Φ ∧
      F' ∈ Ls.homogFamily 1 p v ∧
      F'.IsNormalized ∧
      (∀ θ : Cn 1,
        (F'.slice θ).toBoundaryData =
          (F.slice θ).toBoundaryData.pullback (paramSlice Φ θ) ∧
        commutatorMultitype (F'.slice θ) = commutatorMultitype (F.slice θ) ∧
        commutatorMultitypeV (F'.slice θ) = commutatorMultitypeV (F.slice θ) ∧
        (∀ _ : v < n,
          (F'.slice θ).toBoundaryData.cStar Set.univ p v 0 =
            (F.slice θ).toBoundaryData.cStar Set.univ p v 0)) := by
    obtain ⟨F', hF'eq, hF'hom, hF'comm⟩ := lem66 Ls h1 hp hF hΦ_mem
    have hF'norm : F'.IsNormalized := by
      rw [ParamFamily.IsNormalized, hF'eq]
      exact step12.2.2
    refine ⟨F', hF'eq, hF'hom, hF'norm, fun θ => ?_⟩
    have hbd : (F'.slice θ).toBoundaryData =
        (F.slice θ).toBoundaryData.pullback (paramSlice Φ θ) := by
      rw [ParamFamily.slice_toBoundaryData, hF'eq, ParamData.sliceData_pullback,
        ParamFamily.slice_toBoundaryData]
    have hcmV : commutatorMultitypeV (F'.slice θ) = commutatorMultitypeV (F.slice θ) := by
      ext i
      have hget := congrArg (fun t => t.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt F.hvn⟩)
        (hF'comm θ).1
      simpa [commutatorMultitype, commutatorMultitypeV] using hget
    exact ⟨hbd, (hF'comm θ).1, hcmV, (hF'comm θ).2⟩
  have step13_c : IsPshParam (fun x : Cn n × Cn 1 => F.r ⟨0, F.hn⟩ (Φ x, x.2)) :=
    Catlin.Standard.Psh.isPshParam_comp_fiber_poly
      (fun k => let ⟨q, _, hq, he⟩ := hΦ_hol_coord k; ⟨q, hq, he⟩) hpsh
  have step13_d : ∀ θ : Cn 1,
      Function.Bijective (paramSlice Φ θ) ∧
      paramSlice Φ θ 0 = 0 ∧
      IsBiholomorphOn (paramSlice Φ θ) Set.univ Set.univ ∧
      (∀ z : Cn n, paramSlice Φ θ (paramSlice (kmapInv Φ) θ z) = z) ∧
      (∀ w : Cn n, paramSlice (kmapInv Φ) θ (paramSlice Φ θ w) = w) ∧
      (∀ k : Fin n,
        (∃ p_k : Poly (Fin n),
          p_k.IsHolomorphic ∧ (fun w => paramSlice Φ θ w k) = Poly.toFn p_k) ∧
        (∃ q_k : Poly (Fin n),
          q_k.IsHolomorphic ∧
            (fun z => paramSlice (kmapInv Φ) θ z k) = Poly.toFn q_k)) := by
    intro θ
    have hslice_poly : ∀ k : Fin n,
        (∃ p_k : Poly (Fin n),
          p_k.IsHolomorphic ∧ (fun w => paramSlice Φ θ w k) = Poly.toFn p_k) ∧
        (∃ q_k : Poly (Fin n),
          q_k.IsHolomorphic ∧
            (fun z => paramSlice (kmapInv Φ) θ z k) = Poly.toFn q_k) := by
      intro k
      obtain ⟨p, _, hp_hol, hp_fn⟩ := hΦ_hol_coord k
      obtain ⟨q, _, hq_hol, hq_fn⟩ := hInv_hol_coord k
      refine ⟨⟨Poly.slice p θ, hp_hol.isHolomorphicInZ.slice θ, ?_⟩,
        ⟨Poly.slice q θ, hq_hol.isHolomorphicInZ.slice θ, ?_⟩⟩
      · funext w
        rw [Poly.toFn_slice]
        exact congrFun hp_fn (w, θ)
      · funext z
        rw [Poly.toFn_slice]
        exact congrFun hq_fn (z, θ)
    have hdiff_slice : ∀ {f : Cn n → Cn n},
        (∀ k : Fin n, ∃ p_k : Poly (Fin n), p_k.IsHolomorphic ∧ (fun w => f w k) = Poly.toFn p_k) →
        Differentiable ℂ f := by
      intro f hf
      have hcoord : ∀ k : Fin n, Differentiable ℂ (fun w => f w k) := fun k => by
        obtain ⟨p_k, hp_hol, hp_fn⟩ := hf k
        rw [hp_fn]
        exact hp_hol.differentiable_toFn
      have hsum : f = fun w => ∑ k : Fin n, (f w k) • (Cn.e k : Cn n) :=
        funext fun w => Cn.eq_sum_smul_e (f w)
      rw [hsum]
      exact fun w => DifferentiableAt.fun_sum fun k _ => (hcoord k w).smul_const (Cn.e k)
    have hΦθ_diff : Differentiable ℂ (paramSlice Φ θ) :=
      hdiff_slice fun k => (hslice_poly k).1
    have hInvθ_diff : Differentiable ℂ (paramSlice (kmapInv Φ) θ) :=
      hdiff_slice fun k => (hslice_poly k).2
    have hR : ∀ z : Cn n, paramSlice Φ θ (paramSlice (kmapInv Φ) θ z) = z := fun z => by
      change Φ (kmapInv Φ (z, θ), θ) = z
      rw [← hΨ_eq]
      exact hΦΨ z θ
    have hL : ∀ w : Cn n, paramSlice (kmapInv Φ) θ (paramSlice Φ θ w) = w := fun w => by
      change kmapInv Φ (Φ (w, θ), θ) = w
      rw [← hΨ_eq]
      exact hΨΦ w θ
    have hbih : IsBiholomorphOn (paramSlice Φ θ) Set.univ Set.univ :=
      ⟨isOpen_univ, isOpen_univ, hΦθ_diff.differentiableOn, Set.mapsTo_univ _ _,
        paramSlice (kmapInv Φ) θ, hInvθ_diff.differentiableOn, Set.mapsTo_univ _ _,
        fun w _ => hL w, fun z _ => hR z⟩
    exact ⟨hBij θ, hΦ_mem.2.1 θ, hbih, hR, hL, hslice_poly⟩
  exact ⟨Φ, step13_a.1, ⟨step13_a.2.1, step13_a.2.2.1, step13_a.2.2.2⟩,
    step13_b, step13_c, step13_d⟩

end Catlin.C84.W3

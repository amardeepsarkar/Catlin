import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W1a.BoundarySystemFrames

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder Matrix
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem dite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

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

open Classical in
private noncomputable def filterParam {n N : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ s ∈ p.support,
    if P (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
         (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l))) then
      MvPolynomial.monomial s (p.coeff s)
    else 0

private noncomputable def holPart {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  filterParam (fun α β _ _ => α ≠ 0 ∧ β = 0) p

private noncomputable def mixedPart {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  filterParam (fun α β _ _ => α ≠ 0 ∧ β ≠ 0) p

private def dPrime {n : ℕ} (p : ℕ) (hpn : p + 1 ≤ n) (α β : Fin n → ℕ) : ℕ :=
  ∑ i : Fin p, (α ⟨i.val + 1, by omega⟩ + β ⟨i.val + 1, by omega⟩)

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

private theorem zParam_mul_zbarParam_eq_zmonoParam {n N : ℕ} (u w : Fin n) :
    (Poly.zParam u * Poly.zbarParam w : Poly (Fin n ⊕ Fin N)) =
      Poly.zmonoParam (Pi.single u 1) (Pi.single w 1) 0 0 := by
  classical
  have hX1 : (MvPolynomial.X (Sum.inl (Sum.inl u)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl u)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX2 : (MvPolynomial.X (Sum.inr (Sum.inl w)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inl w)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hz : (Poly.zParam u : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl u)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using hX1
  have hzb : (Poly.zbarParam w : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inl w)) 1) (1 : ℂ) := by
    simpa [Poly.zbarParam, Poly.zbar] using hX2
  rw [hz, hzb, MvPolynomial.monomial_mul_monomial, mul_one, Poly.zmonoParam, Poly.zmono]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
  ext s
  rcases s with (i | l) | (i | l)
  · simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
  · simp [Poly.biIdx_inl]
  · simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  · simp [Poly.biIdx_inr]

open Classical in
private theorem zcoeffParam_zParam_mul_zbarParam {n N : ℕ} (u w : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam u * Poly.zbarParam w : Poly (Fin n ⊕ Fin N)) α β γ δ =
      if α = Pi.single u 1 ∧ β = Pi.single w 1 ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
  rw [zParam_mul_zbarParam_eq_zmonoParam, Poly.zcoeffParam_zmonoParam]
  by_cases hα : α = Pi.single u 1 <;> by_cases hβ : β = Pi.single w 1 <;>
    by_cases hγ : γ = 0 <;> by_cases hδ : δ = 0 <;> simp [hα, hβ, hγ, hδ, eq_comm]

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

private noncomputable def thetaSliceVar {n N : ℕ} :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin N)
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr l) => Poly.z l
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr l) => Poly.zbar l

private noncomputable def thetaSliceHom {n N : ℕ} :
    Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin N) :=
  MvPolynomial.aeval thetaSliceVar

private noncomputable def thetaSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin N) :=
  thetaSliceHom p

private theorem toFn_thetaSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.toFn (thetaSlice p) θ = Poly.toFnParam p (0, θ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [thetaSlice, thetaSliceHom, Poly.toFn]
  | add p q hp hq =>
    simp only [thetaSlice, map_add, Poly.toFn, Poly.zeval_add] at hp hq ⊢
    rw [hp, hq]
    simp
  | mul_X p s hp =>
    simp only [thetaSlice, map_mul, Poly.toFn, Poly.zeval_mul] at hp ⊢
    rw [hp]
    have hX : Poly.zeval (thetaSliceHom (MvPolynomial.X s)) (fun l => θ l) =
        Poly.zeval (MvPolynomial.X s : Poly (Fin n ⊕ Fin N))
          (Sum.elim (fun j : Fin n => (0 : Cn n) j) fun l => θ l) := by
      rcases s with (j | l) | (j | l) <;>
        simp [thetaSliceHom, thetaSliceVar, Poly.zeval, Poly.z, Poly.zbar]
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

private theorem zcoeff_thetaSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (thetaSlice p) γ δ = Poly.zcoeffParam p 0 0 γ δ := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [show thetaSlice (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) =
      ∑ s ∈ p.support, thetaSlice (MvPolynomial.monomial s (p.coeff s)) from
    map_sum thetaSliceHom _ _]
  simp only [Poly.zcoeff, MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim (0 : Fin n → ℕ) δ)
  have hterm : ∀ s : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (thetaSlice (MvPolynomial.monomial s (p.coeff s))).coeff (Poly.biIdx γ δ) =
        if s = d₀ then p.coeff d₀ else 0 := by
    intro s
    let α' : Fin n → ℕ := fun j => s (Sum.inl (Sum.inl j))
    let β' : Fin n → ℕ := fun j => s (Sum.inr (Sum.inl j))
    let γ' : Fin N → ℕ := fun l => s (Sum.inl (Sum.inr l))
    let δ' : Fin N → ℕ := fun l => s (Sum.inr (Sum.inr l))
    have hs_idx : s = Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') := by
      ext x; rcases x with (j | l) | (j | l) <;> rfl
    have heval : thetaSlice (MvPolynomial.monomial s (p.coeff s)) =
        MvPolynomial.C (p.coeff s) *
          ((∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) * (∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) *
           ((∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j) * (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l))) := by
      unfold thetaSlice thetaSliceHom
      rw [hs_idx, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
        Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [Poly.biIdx_inl, Poly.biIdx_inr, thetaSliceVar]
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
    have h_rearrange :
        (∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) * (∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) *
        ((∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j) * (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l)) =
        ((∏ j : Fin n, (0 : Poly (Fin N)) ^ α' j) * (∏ j : Fin n, (0 : Poly (Fin N)) ^ β' j)) *
        ((∏ l : Fin N, (Poly.z l : Poly (Fin N)) ^ γ' l) * (∏ l : Fin N, (Poly.zbar l : Poly (Fin N)) ^ δ' l)) := by
      ring
    rw [h_rearrange, h0pow, prod_z_zbar_fin]
    have hs_iff : s = d₀ ↔ (α' = 0 ∧ β' = 0) ∧ (γ' = γ ∧ δ' = δ) := by
      constructor
      · intro hs0
        refine ⟨⟨funext fun j => ?_, funext fun j => ?_⟩,
          ⟨funext fun l => ?_, funext fun l => ?_⟩⟩ <;>
          { change s _ = _; rw [hs0]; rfl }
      · rintro ⟨⟨hα, hβ⟩, ⟨hγ, hδ⟩⟩
        rw [hs_idx, hα, hβ, hγ, hδ]
    by_cases hab : α' = 0 ∧ β' = 0
    · rw [ite_true hab, one_mul, MvPolynomial.coeff_C_mul]
      have hz := Poly.zcoeff_zmono γ' δ' γ δ
      unfold Poly.zcoeff at hz
      rw [hz]
      by_cases hcd : γ' = γ ∧ δ' = δ
      · have hs0 : s = d₀ := hs_iff.mpr ⟨hab, hcd⟩
        subst hs0
        rw [ite_true hcd, ite_true rfl, mul_one]
      · have hs0 : s ≠ d₀ := fun h => hcd (hs_iff.mp h).2
        rw [ite_false hcd, ite_false hs0, mul_zero]
    · have hs0 : s ≠ d₀ := fun h => hab (hs_iff.mp h).1
      rw [ite_false hab, zero_mul, mul_zero, ite_false hs0]
      exact Poly.zcoeff_zero γ δ
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ p.support
  · simp [hmem, Poly.zcoeffParam, Poly.zcoeff, d₀]
  · have hp0 : p.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [hmem, hp0, Poly.zcoeffParam, Poly.zcoeff, d₀]

private theorem zcoeffParam_zero_zero_of_toFnParam_zero {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (h0 : ∀ θ : Cn N, Poly.toFnParam p (0, θ) = 0) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam p 0 0 γ δ = 0 := by
  have hts : thetaSlice p = 0 := by
    refine Catlin.Cited.polyIdentity_open_zero isOpen_univ Set.univ_nonempty fun θ _ => ?_
    rw [toFn_thetaSlice]
    exact h0 θ
  rw [← zcoeff_thetaSlice, hts]
  simp [Poly.zcoeff]

private theorem toFnParam_zero_of_zcoeffParam_zero_zero {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (h0 : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam p 0 0 γ δ = 0) (θ : Cn N) :
    Poly.toFnParam p (0, θ) = 0 := by
  rw [← toFn_thetaSlice]
  have hts : thetaSlice p = 0 := by
    apply Poly.ext_coeff
    intro γ δ
    rw [zcoeff_thetaSlice, h0]
    simp [Poly.zcoeff]
  rw [hts]
  simp [Poly.toFn, Poly.zeval]

private theorem im_toFnParam_eq_zero_of_eq_conjPoly {n N : ℕ} {q : Poly (Fin n ⊕ Fin N)}
    (hq : q = Poly.conjPoly q) (x : Cn n × Cn N) :
    (Poly.toFnParam q x).im = 0 := by
  have hx := congrArg (fun p => Poly.toFnParam p x) hq
  rw [Poly.toFnParam_conjPoly] at hx
  have him := congrArg Complex.im hx
  simp only [Complex.conj_im] at him
  linarith

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem splitRealPoly {n N : ℕ} (Ls : ParamWeight n) {t : ℝ}
    {R : Poly (Fin n ⊕ Fin N)} {r : Cn n × Cn N → ℝ}
    (hR_mem : R ∈ Ls.hclass N t)
    (hR_fn : cplx r = Poly.toFnParam R)
    (hR_00 : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam R 0 0 γ δ = 0) :
    holPart R ∈ Ls.hclass N t ∧
    (holPart R).IsHolomorphicInZ ∧
    (∀ α β γ δ, Poly.zcoeffParam (holPart R) α β γ δ ≠ 0 → α ≠ 0) ∧
    (∀ θ : Cn N, Poly.toFnParam (holPart R) (0, θ) = 0) ∧
    mixedPart R ∈ Ls.hclass N t ∧
    IsZMixedParam (mixedPart R) ∧
    mixedPart R = Poly.conjPoly (mixedPart R) ∧
    (∀ x : Cn n × Cn N, (Poly.toFnParam (mixedPart R) x).im = 0) ∧
    R = holPart R + Poly.conjPoly (holPart R) + mixedPart R ∧
    cplx r = Poly.toFnParam (holPart R + Poly.conjPoly (holPart R) + mixedPart R) ∧
    (∀ (z : Cn n) (θ : Cn N),
      cplx r (z, θ) =
        ((2 * (Poly.toFnParam (holPart R) (z, θ)).re : ℝ) : ℂ) +
          Poly.toFnParam (mixedPart R) (z, θ)) := by
  classical
  have hR_real : R = Poly.conjPoly R := by
    apply Poly.toFnParam_injective
    funext x
    rw [Poly.toFnParam_conjPoly, ← hR_fn]
    simp [cplx]
  have hR_symm : ∀ α β γ δ, Poly.zcoeffParam R α β γ δ = conj (Poly.zcoeffParam R β α δ γ) := by
    intro α β γ δ
    have h := congrArg (fun p => Poly.zcoeffParam p α β γ δ) hR_real
    rwa [zcoeffParam_conjPoly] at h
  have hPhol : (holPart R).IsHolomorphicInZ := by
    intro α β γ δ hc
    rw [holPart, zcoeffParam_filterParam] at hc
    by_cases h : α ≠ 0 ∧ β = 0
    · exact h.2
    · rw [ite_false h] at hc; exact absurd rfl hc
  have hPne : ∀ α β γ δ, Poly.zcoeffParam (holPart R) α β γ δ ≠ 0 → α ≠ 0 := by
    intro α β γ δ hc
    rw [holPart, zcoeffParam_filterParam] at hc
    by_cases h : α ≠ 0 ∧ β = 0
    · exact h.1
    · rw [ite_false h] at hc; exact absurd rfl hc
  have hP0 : ∀ θ : Cn N, Poly.toFnParam (holPart R) (0, θ) = 0 :=
    toFnParam_zero_of_zcoeffParam_zero_zero (holPart R) fun γ δ => by
      by_contra hne
      exact hPne 0 0 γ δ hne rfl
  have hMmix : IsZMixedParam (mixedPart R) := by
    intro α β γ δ hc
    rw [mixedPart, zcoeffParam_filterParam] at hc
    by_cases h : α ≠ 0 ∧ β ≠ 0
    · exact h
    · rw [ite_false h] at hc; exact absurd rfl hc
  have hMreal : mixedPart R = Poly.conjPoly (mixedPart R) := by
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [zcoeffParam_conjPoly, mixedPart, zcoeffParam_filterParam, zcoeffParam_filterParam]
    by_cases hα : α = 0 <;> by_cases hβ : β = 0
    · simp [hα, hβ]
    · simp [hα, hβ]
    · simp [hα, hβ]
    · simp [hα, hβ, hR_symm α β γ δ]
  have hsplit : R = holPart R + Poly.conjPoly (holPart R) + mixedPart R := by
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_conjPoly,
      holPart, mixedPart, zcoeffParam_filterParam, zcoeffParam_filterParam, zcoeffParam_filterParam]
    by_cases hα : α = 0 <;> by_cases hβ : β = 0
    · subst hα; subst hβ; simp [hR_00 γ δ]
    · subst hα; simp [hβ, hR_symm 0 β γ δ]
    · simp [hα, hβ]
    · simp [hα, hβ]
  have hfn_eq : cplx r = Poly.toFnParam (holPart R + Poly.conjPoly (holPart R) + mixedPart R) := by
    rw [hR_fn, ← hsplit]
  refine ⟨filterParam_mem_hclass Ls hR_mem _, hPhol, hPne, hP0,
    filterParam_mem_hclass Ls hR_mem _, hMmix, hMreal,
    im_toFnParam_eq_zero_of_eq_conjPoly hMreal, hsplit, hfn_eq, fun z θ => ?_⟩
  rw [congrFun hfn_eq (z, θ), Poly.toFnParam_add, Poly.toFnParam_add,
    Poly.toFnParam_conjPoly, add_conj_eq_two_re]

private theorem wtParam_ge_single {n N : ℕ} (Ls : ParamWeight n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) {j : Fin n} (hj : 1 ≤ α j + β j) :
    Ls.recip j ≤ wtParam Ls.recip Ls.eps α β γ δ ∧
    (wtParam Ls.recip Ls.eps α β γ δ = Ls.recip j →
      α j + β j = 1 ∧ (∀ i : Fin n, i ≠ j → α i = 0 ∧ β i = 0) ∧ γ = 0 ∧ δ = 0) := by
  classical
  have hwt : wtParam Ls.recip Ls.eps α β γ δ =
      ((α j : ℝ) + (β j : ℝ)) * Ls.recip j +
      (∑ i ∈ Finset.univ.erase j, ((α i : ℝ) + (β i : ℝ)) * Ls.recip i) +
      (∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps) := by
    rw [wtParam_eq, Catlin.wt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_pos : 0 < Ls.recip j := Ls.base.recip_pos j
  have hj1 : (1 : ℝ) ≤ (α j : ℝ) + (β j : ℝ) := by exact_mod_cast hj
  have hmain : Ls.recip j ≤ ((α j : ℝ) + (β j : ℝ)) * Ls.recip j := by
    nlinarith
  have hremZ_term : ∀ i ∈ Finset.univ.erase j,
      0 ≤ ((α i : ℝ) + (β i : ℝ)) * Ls.recip i := fun i _ =>
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt (Ls.base.recip_pos i))
  have hremZ : 0 ≤ ∑ i ∈ Finset.univ.erase j, ((α i : ℝ) + (β i : ℝ)) * Ls.recip i :=
    Finset.sum_nonneg hremZ_term
  have hremT_term : ∀ l ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := fun l _ =>
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt Ls.eps_pos)
  have hremT : 0 ≤ ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
    Finset.sum_nonneg hremT_term
  refine ⟨by linarith, fun heq => ?_⟩
  have hmain_eq : ((α j : ℝ) + (β j : ℝ)) * Ls.recip j = Ls.recip j := by linarith
  have hremZ_eq : ∑ i ∈ Finset.univ.erase j, ((α i : ℝ) + (β i : ℝ)) * Ls.recip i = 0 := by linarith
  have hremT_eq : ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 := by linarith
  have hj_sum : (α j : ℝ) + (β j : ℝ) = 1 := by
    have : (((α j : ℝ) + (β j : ℝ)) - 1) * Ls.recip j = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 (ne_of_gt hj_pos)
  have hj_nat : α j + β j = 1 := by exact_mod_cast hj_sum
  have hallZ := (Finset.sum_eq_zero_iff_of_nonneg hremZ_term).mp hremZ_eq
  have hallT := (Finset.sum_eq_zero_iff_of_nonneg hremT_term).mp hremT_eq
  refine ⟨hj_nat, fun i hij => ?_, funext fun l => ?_, funext fun l => ?_⟩
  · have hi := hallZ i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have h0 := (mul_eq_zero.mp hi).resolve_right (ne_of_gt (Ls.base.recip_pos i))
    have hnat : α i + β i = 0 := by
      have : ((α i + β i : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact Nat.cast_eq_zero.mp this
    omega
  · have hl := hallT l (Finset.mem_univ l)
    have h0 := (div_eq_zero_iff.mp hl).resolve_right (ne_of_gt Ls.eps_pos)
    have hnat : γ l + δ l = 0 := by
      have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact Nat.cast_eq_zero.mp this
    simp only [Pi.zero_apply]
    omega
  · have hl := hallT l (Finset.mem_univ l)
    have h0 := (div_eq_zero_iff.mp hl).resolve_right (ne_of_gt Ls.eps_pos)
    have hnat : γ l + δ l = 0 := by
      have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact Nat.cast_eq_zero.mp this
    simp only [Pi.zero_apply]
    omega

private theorem dz_toFn_zero {n : ℕ} (q : Poly (Fin n)) (j : Fin n) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  have h := congrFun (Catlin.Cited.polyIdentity_dz q j) 0
  have hz0 : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
  rw [Poly.toFn, hz0, Poly.zeval_zero_eq_zcoeff, Poly.zcoeff_pderivZ] at h
  simpa using h

private theorem dz_dzbar_toFn_zero {n : ℕ} (q : Poly (Fin n)) (u w : Fin n) :
    dz u (dzbar w (Poly.toFn q)) 0 = Poly.zcoeff q (Pi.single u 1) (Pi.single w 1) := by
  rw [Catlin.Cited.polyIdentity_dzbar q w, dz_toFn_zero, Poly.zcoeff_pderivZbar]
  simp

private theorem cn_sum_apply_fin {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (q : Fin n) :
    (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- [c84:aux:W2-structure] Structural decomposition of the defining functions `r_1, r_{p+2}, …, r_v`
of `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` with `r_1(·, 0)` plurisubharmonic, including positivity of the Levi block
`C` and linear independence of the weight-block rows `(d^k_j)`. -/
theorem «structure» {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1) :
    ∃ (a : ℂ) (G M M₀ : Poly (Fin n ⊕ Fin N))
      (C : Matrix (Fin p) (Fin p) ℂ)
      (A : Fin p → Poly (Fin n ⊕ Fin N))
      (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
      (d : Matrix (Fin n) (Fin n) ℂ),
      (a ≠ 0 ∧
        G ∈ Ls.hclass N 1 ∧
        G.IsHolomorphicInZ ∧
        DependsOnZParamFrom 1 G ∧
        (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
        (∀ θ : Cn N, Poly.toFnParam G (0, θ) = 0) ∧
        M ∈ Ls.hclass N 1 ∧
        DependsOnZParamFrom 1 M ∧
        IsZMixedParam M ∧
        M = Poly.conjPoly M ∧
        (∀ x : Cn n × Cn N, (Poly.toFnParam M x).im = 0) ∧
        cplx (F.r ⟨0, F.hn⟩) =
          Poly.toFnParam
            (a • Poly.zParam ⟨0, F.hn⟩ + G +
              Poly.conjPoly (a • Poly.zParam ⟨0, F.hn⟩ + G) + M) ∧
        (∀ (z : Cn n) (θ : Cn N),
          cplx (F.r ⟨0, F.hn⟩) (z, θ) =
            ((2 * (a * z ⟨0, F.hn⟩ + Poly.toFnParam G (z, θ)).re : ℝ) : ℂ) +
              Poly.toFnParam M (z, θ))) ∧
      (C.PosDef ∧
        M₀ ∈ Ls.hclass N 1 ∧
        DependsOnZParamFrom (p + 1) M₀ ∧
        IsZMixedParam M₀ ∧
        M₀ = Poly.conjPoly M₀ ∧
        (∀ x : Cn n × Cn N, (Poly.toFnParam M₀ x).im = 0) ∧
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
          M₀) ∧
      ((∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
        ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
          Gk k ∈ Ls.hclass N (Ls.recip k) ∧
          (Gk k).IsHolomorphicInZ ∧
          (∀ α β γ δ, Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 → α ≠ 0) ∧
          (∀ θ : Cn N, Poly.toFnParam (Gk k) (0, θ) = 0) ∧
          Mk k ∈ Ls.hclass N (Ls.recip k) ∧
          IsZMixedParam (Mk k) ∧
          Mk k = Poly.conjPoly (Mk k) ∧
          (∀ x : Cn n × Cn N, (Poly.toFnParam (Mk k) x).im = 0) ∧
          DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) ∧
          DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Mk k) ∧
          DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
            (Gk k - ∑ j : Fin n, d k j • Poly.zParam j) ∧
          cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k) ∧
          (∀ (z : Cn n) (θ : Cn N),
            cplx (F.r k) (z, θ) =
              ((2 * (Poly.toFnParam (Gk k) (z, θ)).re : ℝ) : ℂ) +
                Poly.toFnParam (Mk k) (z, θ))) ∧
      (∀ μ : ℝ, 3 ≤ μ →
        LinearIndependent ℂ
          (fun (k : {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ})
            (j : {j : Fin n // Ls.lam j = μ}) => d k.1 j.1)) := by
  classical
  let i₀ : Fin n := ⟨0, F.hn⟩
  have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h => by
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [idxP] at this
    omega
  obtain ⟨R₁, hR₁_mem0, hR₁_fn⟩ := hF.1
  let Rk : Fin n → Poly (Fin n ⊕ Fin N) := fun k =>
    if hk : p + 1 ≤ k.val ∧ k.val < v then (hF.2.1 k hk.1 hk.2).choose else 0
  let P₁ : Poly (Fin n ⊕ Fin N) := holPart R₁
  let M : Poly (Fin n ⊕ Fin N) := mixedPart R₁
  let a : ℂ := Poly.zcoeffParam P₁ (Pi.single i₀ 1) 0 0 0
  let G : Poly (Fin n ⊕ Fin N) := filterParam (fun α _ _ _ => α i₀ = 0) P₁
  let C : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun i j => Poly.zcoeffParam M (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) 0 0
  let Mhol : Fin p → Poly (Fin n ⊕ Fin N) := fun j =>
    filterParam (fun α β _ _ =>
      α (idxP j) = 1 ∧
      (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
      (∀ m : Fin n, m.val ≤ p → β m = 0)) M
  let A : Fin p → Poly (Fin n ⊕ Fin N) := fun j => Poly.pderivZ (Sum.inl (idxP j)) (Mhol j)
  let M₀ : Poly (Fin n ⊕ Fin N) := filterParam (fun α β _ _ => dPrime p hpn α β = 0) M
  let Gk : Fin n → Poly (Fin n ⊕ Fin N) := fun k => holPart (Rk k)
  let Mk : Fin n → Poly (Fin n ⊕ Fin N) := fun k => mixedPart (Rk k)
  let d : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j =>
    if p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam j = Ls.lam k then
      Poly.zcoeffParam (Gk k) (Pi.single j 1) 0 0 0
    else 0
  have hrecip0 : Ls.recip i₀ = 1 := by
    have hlam0 : Ls.lam i₀ = 1 := h1 F.hn
    change (Ls.lam i₀)⁻¹ = 1
    rw [hlam0, inv_one]
  -- Step 1: rkVanish on each slice => r_k(0, θ) = 0 => no α = β = 0 monomials
  have step1 :
      (∀ γ δ : Fin N → ℕ, Poly.zcoeffParam R₁ 0 0 γ δ = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam (Rk k) 0 0 γ δ = 0) := by
    refine ⟨?_, fun k hk1 hkv => ?_⟩
    · refine zcoeffParam_zero_zero_of_toFnParam_zero R₁ (fun θ => ?_)
      have hvan := (rkVanish (F.slice θ)).2 i₀ (Or.inl rfl)
      have hcplx : cplx (F.r i₀) (0, θ) = 0 := by simpa [cplx] using hvan
      rw [← congrFun hR₁_fn (0, θ), hcplx]
    · have hRk_fn : cplx (F.r k) = Poly.toFnParam (Rk k) := by
        dsimp [Rk]
        rw [dite_true ⟨hk1, hkv⟩]
        exact (hF.2.1 k hk1 hkv).choose_spec.2
      refine zcoeffParam_zero_zero_of_toFnParam_zero (Rk k) (fun θ => ?_)
      have hvan := (rkVanish (F.slice θ)).2 k (Or.inr ⟨hk1, hkv⟩)
      have hcplx : cplx (F.r k) (0, θ) = 0 := by simpa [cplx] using hvan
      rw [← congrFun hRk_fn (0, θ), hcplx]
  -- Step 2: Split r_k into holomorphic P_k, conjugate P̄_k, and real z-mixed M_k
  have step2 :
      (R₁ ∈ Ls.hclass N 1 ∧
        P₁ ∈ Ls.hclass N 1 ∧
        P₁.IsHolomorphicInZ ∧
        (∀ α β γ δ, Poly.zcoeffParam P₁ α β γ δ ≠ 0 → α ≠ 0) ∧
        M ∈ Ls.hclass N 1 ∧
        IsZMixedParam M ∧
        M = Poly.conjPoly M ∧
        (∀ x : Cn n × Cn N, (Poly.toFnParam M x).im = 0) ∧
        R₁ = P₁ + Poly.conjPoly P₁ + M) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        Gk k ∈ Ls.hclass N (Ls.recip k) ∧
        (Gk k).IsHolomorphicInZ ∧
        (∀ α β γ δ, Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 → α ≠ 0) ∧
        (∀ θ : Cn N, Poly.toFnParam (Gk k) (0, θ) = 0) ∧
        Mk k ∈ Ls.hclass N (Ls.recip k) ∧
        IsZMixedParam (Mk k) ∧
        Mk k = Poly.conjPoly (Mk k) ∧
        (∀ x : Cn n × Cn N, (Poly.toFnParam (Mk k) x).im = 0) ∧
        cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k) ∧
        (∀ (z : Cn n) (θ : Cn N),
          cplx (F.r k) (z, θ) =
            ((2 * (Poly.toFnParam (Gk k) (z, θ)).re : ℝ) : ℂ) +
              Poly.toFnParam (Mk k) (z, θ))) := by
    have hR₁_mem : R₁ ∈ Ls.hclass N 1 := by
      change R₁ ∈ HclassParam Ls.recip Ls.eps 1
      rw [← hrecip0]
      exact hR₁_mem0
    obtain ⟨hP1, hP2, hP3, _, hM1, hM2, hM3, hM4, hR1_eq, _, _⟩ :=
      splitRealPoly Ls hR₁_mem hR₁_fn step1.1
    refine ⟨⟨hR₁_mem, hP1, hP2, hP3, hM1, hM2, hM3, hM4, hR1_eq⟩, fun k hk1 hkv => ?_⟩
    have hRk_mem : Rk k ∈ Ls.hclass N (Ls.recip k) := by
      dsimp [Rk]
      rw [dite_true ⟨hk1, hkv⟩]
      exact (hF.2.1 k hk1 hkv).choose_spec.1
    have hRk_fn : cplx (F.r k) = Poly.toFnParam (Rk k) := by
      dsimp [Rk]
      rw [dite_true ⟨hk1, hkv⟩]
      exact (hF.2.1 k hk1 hkv).choose_spec.2
    exact splitRealPoly Ls hRk_mem hRk_fn (step1.2 k hk1 hkv)
      |> fun ⟨h1', h2', h3', h4', h5', h6', h7', h8', _, h10', h11'⟩ =>
        ⟨h1', h2', h3', h4', h5', h6', h7', h8', h10', h11'⟩
  -- Step 3: k = 1 weight-1 monomials in z_1 / z̄_1 => P_1 = a z_1 + G and z_1-independence of G, M
  have step3 :
      G ∈ Ls.hclass N 1 ∧
      G.IsHolomorphicInZ ∧
      DependsOnZParamFrom 1 G ∧
      (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
      (∀ θ : Cn N, Poly.toFnParam G (0, θ) = 0) ∧
      DependsOnZParamFrom 1 M ∧
      cplx (F.r i₀) =
        Poly.toFnParam (a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M) ∧
      (∀ (z : Cn n) (θ : Cn N),
        cplx (F.r i₀) (z, θ) =
          ((2 * (a * z i₀ + Poly.toFnParam G (z, θ)).re : ℝ) : ℂ) +
            Poly.toFnParam M (z, θ)) := by
    obtain ⟨_, hP₁_mem, hP₁_hol, hP₁_ne, hM_mem, hM_mix, _, _, hR₁_split⟩ := step2.1
    have hG_mem : G ∈ Ls.hclass N 1 := filterParam_mem_hclass Ls hP₁_mem _
    have hG_sub : ∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 →
        α i₀ = 0 ∧ Poly.zcoeffParam P₁ α β γ δ ≠ 0 := by
      intro α β γ δ hc
      rw [zcoeffParam_filterParam] at hc
      by_cases h0 : α i₀ = 0
      · rw [ite_true h0] at hc; exact ⟨h0, hc⟩
      · rw [ite_false h0] at hc; exact absurd rfl hc
    have hG_hol : G.IsHolomorphicInZ := fun α β γ δ hc => hP₁_hol α β γ δ (hG_sub α β γ δ hc).2
    have hG_ne : ∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0 :=
      fun α β γ δ hc => hP₁_ne α β γ δ (hG_sub α β γ δ hc).2
    have hG_dep : DependsOnZParamFrom 1 G := by
      intro α β γ δ hc i hi
      have h0 : i = i₀ := Fin.ext (by simp at hi; omega)
      subst h0
      exact ⟨(hG_sub α β γ δ hc).1, congrFun (hG_hol α β γ δ hc) i₀⟩
    have hG_zero : ∀ θ : Cn N, Poly.toFnParam G (0, θ) = 0 :=
      toFnParam_zero_of_zcoeffParam_zero_zero G fun γ δ => by
        by_contra hne
        exact hG_ne 0 0 γ δ hne rfl
    have hM_dep : DependsOnZParamFrom 1 M := by
      intro α β γ δ hc i hi
      have hi0 : i = i₀ := Fin.ext (by simp at hi; omega)
      subst hi0
      by_contra hnz
      have hge1 : 1 ≤ α i₀ + β i₀ := by omega
      have hwt : wtParam Ls.recip Ls.eps α β γ δ = Ls.recip i₀ := by
        rw [hrecip0]
        exact (mem_HclassParam_iff Ls.recip Ls.eps 1 M).mp hM_mem α β γ δ hc
      obtain ⟨_, hall0, _, _⟩ := (wtParam_ge_single Ls α β γ δ hge1).2 hwt
      obtain ⟨hα_ne, hβ_ne⟩ := hM_mix α β γ δ hc
      rcases (by omega : α i₀ = 0 ∨ β i₀ = 0) with hα0 | hβ0
      · apply hα_ne
        ext j
        by_cases hj : j = i₀
        · subst hj; exact hα0
        · exact (hall0 j hj).1
      · apply hβ_ne
        ext j
        by_cases hj : j = i₀
        · subst hj; exact hβ0
        · exact (hall0 j hj).2
    have hP₁_eq : P₁ = a • Poly.zParam i₀ + G := by
      apply Poly.ext_coeffParam
      intro α β γ δ
      rw [zcoeffParam_add, zcoeffParam_smul, zcoeffParam_zParam]
      change Poly.zcoeffParam P₁ α β γ δ =
        a * (if α = Pi.single i₀ 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 then 1 else 0) +
          Poly.zcoeffParam (filterParam (fun α _ _ _ => α i₀ = 0) P₁) α β γ δ
      rw [zcoeffParam_filterParam]
      by_cases hα0 : α i₀ = 0
      · have hne_single : α ≠ Pi.single i₀ 1 := by
          intro heq
          have := congrFun heq i₀
          simp [hα0] at this
        simp [hα0, hne_single]
      · simp only [hα0, ↓reduceIte, add_zero]
        by_cases hsingle : α = Pi.single i₀ 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsingle
          simp [a]
        · rw [ite_false hsingle, mul_zero]
          by_contra hc
          have hge1 : 1 ≤ α i₀ + β i₀ := by omega
          have hwt : wtParam Ls.recip Ls.eps α β γ δ = Ls.recip i₀ := by
            rw [hrecip0]
            exact (mem_HclassParam_iff Ls.recip Ls.eps 1 P₁).mp hP₁_mem α β γ δ hc
          obtain ⟨hsum1, hall0, rfl, rfl⟩ := (wtParam_ge_single Ls α β γ δ hge1).2 hwt
          have hβ0 : β = 0 := hP₁_hol α β 0 0 hc
          subst hβ0
          apply hsingle
          refine ⟨funext fun j => ?_, rfl, rfl, rfl⟩
          by_cases hj : j = i₀
          · subst hj; simp at hsum1 ⊢; exact hsum1
          · simp [hj, (hall0 j hj).1]
    have hfn1 : cplx (F.r i₀) =
        Poly.toFnParam (a • Poly.zParam i₀ + G + Poly.conjPoly (a • Poly.zParam i₀ + G) + M) := by
      rw [hR₁_fn, hR₁_split, hP₁_eq]
    refine ⟨hG_mem, hG_hol, hG_dep, hG_ne, hG_zero, hM_dep, hfn1, fun z θ => ?_⟩
    rw [congrFun hfn1 (z, θ), Poly.toFnParam_add, Poly.toFnParam_add,
      Poly.toFnParam_conjPoly, add_conj_eq_two_re]
    have hsmul : Poly.toFnParam (a • Poly.zParam i₀ + G) (z, θ) =
        a * z i₀ + Poly.toFnParam G (z, θ) := by
      have haC : (a • Poly.zParam i₀ : Poly (Fin n ⊕ Fin N)) =
          MvPolynomial.C a * Poly.zParam i₀ := MvPolynomial.smul_eq_C_mul _ _
      rw [Poly.toFnParam_add, haC, Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_zParam]
    rw [hsmul]
  -- Step 4: At θ = 0, ∂r_1(0, 0) = a dz_1 and dr_1(0, 0) ≠ 0 => a ≠ 0 and T^{1,0}_0 = {ξ_1 = 0}
  have step4 :
      a ≠ 0 ∧ ∀ ξ : Cn n, ξ ∈ holTangent (F.slice 0).r1 0 ↔ ξ i₀ = 0 := by
    have hr1_slice : cplx (F.slice 0).r1 = Poly.toFn (Poly.slice R₁ 0) := by
      funext z
      rw [Poly.toFn_slice]
      exact congrFun hR₁_fn (z, 0)
    have hdz_r1 : ∀ j : Fin n, dz j (cplx (F.slice 0).r1) 0 = if j = i₀ then a else 0 := by
      intro j
      rw [hr1_slice, dz_toFn_zero, Poly.zcoeff_slice_zero]
      by_cases hj : j = i₀
      · subst hj
        simp only [↓reduceIte]
        have hne0 : (Pi.single i₀ 1 : Fin n → ℕ) ≠ 0 := by
          intro h0
          have := congrFun h0 i₀
          simp at this
        dsimp [a, P₁, holPart]
        rw [zcoeffParam_filterParam]
        simp [hne0]
      · simp only [hj, ↓reduceIte]
        by_contra hc
        have hwt := (mem_HclassParam_iff (N := N) Ls.recip Ls.eps 1 R₁).mp
          step2.1.1 (Pi.single j 1) 0 0 0 hc
        have hsingle_wt : wtParam (N := N) Ls.recip Ls.eps (Pi.single j 1) 0 0 0 = Ls.recip j := by
          simp [wtParam_eq, Catlin.wt, Pi.single_apply]
        rw [hsingle_wt] at hwt
        have hj1 : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
          omega
        have hlam_ne : Ls.lam j ≠ 1 := by
          by_cases hjp : j.val ≤ p
          · rw [hp j hj1 hjp]; norm_num
          · have h3j := h3 j (by omega)
            linarith
        exact hlam_ne (inv_eq_one.mp hwt)
    have ha_ne : a ≠ 0 := by
      obtain ⟨j, hj⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero (F.slice 0).r1 0).mp
        ((F.slice 0).r1_def.dr_ne 0 (Set.mem_univ 0))
      rw [hdz_r1 j] at hj
      by_cases hji : j = i₀
      · simpa [hji] using hj
      · simp [hji] at hj
    refine ⟨ha_ne, fun ξ => ?_⟩
    rw [mem_holTangent, dAt_def]
    simp_rw [hdz_r1]
    have hsum : (∑ k : Fin n, (if k = i₀ then a else 0) * ξ k) = a * ξ i₀ := by
      simp
    rw [hsum, mul_eq_zero]
    exact ⟨fun h => h.resolve_left ha_ne, Or.inr⟩
  -- Step 5: Decomposition of M by z'-degree d' ∈ {0, 1, 2} into C, A_j, and M_0
  have step5 :
      M₀ ∈ Ls.hclass N 1 ∧
      DependsOnZParamFrom (p + 1) M₀ ∧
      IsZMixedParam M₀ ∧
      M₀ = Poly.conjPoly M₀ ∧
      (∀ x : Cn n × Cn N, (Poly.toFnParam M₀ x).im = 0) ∧
      (∀ j : Fin p,
        A j ∈ Ls.hclass N (1 / 2) ∧
        DependsOnZParamFrom (p + 1) (A j) ∧
        ∀ α β γ δ, Poly.zcoeffParam (A j) α β γ δ ≠ 0 →
          ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0) ∧
      M =
        (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j))) +
        (∑ j : Fin p,
          (Poly.zParam (idxP j) * A j + Poly.zbarParam (idxP j) * Poly.conjPoly (A j))) +
        M₀ := by
    obtain ⟨_, _, _, _, hM_mem, hM_mix, hM_real, _, _⟩ := step2.1
    have hM_dep1 : DependsOnZParamFrom 1 M := step3.2.2.2.2.2.1
    have hM_symm : ∀ α β γ δ, Poly.zcoeffParam M α β γ δ = conj (Poly.zcoeffParam M β α δ γ) := by
      intro α β γ δ
      have h := congrArg (fun q => Poly.zcoeffParam q α β γ δ) hM_real
      rwa [zcoeffParam_conjPoly] at h
    have hrecip_idxP : ∀ i : Fin p, Ls.recip (idxP i) = 1 / 2 := by
      intro i
      have hlam_i : Ls.lam (idxP i) = 2 := hp (idxP i) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
      change (Ls.lam (idxP i))⁻¹ = 1 / 2
      rw [hlam_i]
      norm_num
    have hM₀_mem : M₀ ∈ Ls.hclass N 1 := filterParam_mem_hclass Ls hM_mem _
    have hM₀_sub : ∀ α β γ δ, Poly.zcoeffParam M₀ α β γ δ ≠ 0 →
        dPrime p hpn α β = 0 ∧ Poly.zcoeffParam M α β γ δ ≠ 0 := by
      intro α β γ δ hc
      dsimp [M₀] at hc
      rw [zcoeffParam_filterParam] at hc
      by_cases hd0 : dPrime p hpn α β = 0
      · rw [ite_true hd0] at hc; exact ⟨hd0, hc⟩
      · rw [ite_false hd0] at hc; exact absurd rfl hc
    have hM₀_dep : DependsOnZParamFrom (p + 1) M₀ := by
      intro α β γ δ hc m hm
      obtain ⟨hd0, hcM⟩ := hM₀_sub α β γ δ hc
      by_cases hm0 : m.val = 0
      · exact hM_dep1 α β γ δ hcM m (by simp [hm0])
      · have hmp : m.val ≤ p := by simp at hm; omega
        let idx_m : Fin p := ⟨m.val - 1, by omega⟩
        have hm_eq : idxP idx_m = m := Fin.ext (by dsimp [idxP, idx_m]; omega)
        have hle := Finset.single_le_sum (f := fun i : Fin p => α (idxP i) + β (idxP i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx_m)
        change α (idxP idx_m) + β (idxP idx_m) ≤ dPrime p hpn α β at hle
        rw [hd0, hm_eq] at hle
        omega
    have hM₀_mix : IsZMixedParam M₀ :=
      fun α β γ δ hc => hM_mix α β γ δ (hM₀_sub α β γ δ hc).2
    have hdPrime_comm : ∀ α β : Fin n → ℕ, dPrime p hpn β α = dPrime p hpn α β := by
      intro α β
      simp only [dPrime, add_comm]
    have hM₀_real : M₀ = Poly.conjPoly M₀ := by
      apply Poly.ext_coeffParam
      intro α β γ δ
      rw [zcoeffParam_conjPoly]
      dsimp [M₀]
      rw [zcoeffParam_filterParam, zcoeffParam_filterParam]
      by_cases hd0 : dPrime p hpn α β = 0
      · have hd0' : dPrime p hpn β α = 0 := (hdPrime_comm α β).trans hd0
        rw [ite_true hd0, ite_true hd0', ← hM_symm α β γ δ]
      · have hd0' : dPrime p hpn β α ≠ 0 := fun h => hd0 ((hdPrime_comm α β).symm.trans h)
        rw [ite_false hd0, ite_false hd0', map_zero]
    have hMhol_spec : ∀ (j : Fin p) α β γ δ, Poly.zcoeffParam (Mhol j) α β γ δ ≠ 0 →
        α (idxP j) = 1 ∧
        (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
        (∀ m : Fin n, m.val ≤ p → β m = 0) ∧
        Poly.zcoeffParam M α β γ δ ≠ 0 := by
      intro j α β γ δ hc
      dsimp [Mhol] at hc
      rw [zcoeffParam_filterParam] at hc
      by_cases hP : α (idxP j) = 1 ∧
          (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
          (∀ m : Fin n, m.val ≤ p → β m = 0)
      · rw [ite_true hP] at hc; exact ⟨hP.1, hP.2.1, hP.2.2, hc⟩
      · rw [ite_false hP] at hc; exact absurd rfl hc
    have hA_props : ∀ j : Fin p,
        A j ∈ Ls.hclass N (1 / 2) ∧
        DependsOnZParamFrom (p + 1) (A j) ∧
        (∀ α β γ δ, Poly.zcoeffParam (A j) α β γ δ ≠ 0 →
          ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0) := by
      intro j
      have hMj_mem : Mhol j ∈ Ls.hclass N 1 := filterParam_mem_hclass Ls hM_mem _
      have hAj_mem0 := ((monomialCalculus Ls (Mhol j) 0 1 0).2.2.1 hMj_mem).1 (idxP j) |>.1
      have hAj_mem : A j ∈ Ls.hclass N (1 / 2) := by
        have ht : 1 - Ls.recip (idxP j) = 1 / 2 := by rw [hrecip_idxP j]; norm_num
        rwa [ht] at hAj_mem0
      have hAj_zc : ∀ α β γ δ, Poly.zcoeffParam (A j) α β γ δ ≠ 0 →
          Poly.zcoeffParam (Mhol j) (α + Pi.single (idxP j) 1) β γ δ ≠ 0 := by
        intro α β γ δ hc
        have hform : Poly.zcoeffParam (A j) α β γ δ =
            Poly.zcoeffParam (Mhol j) (α + Pi.single (idxP j) 1) β γ δ *
              ((α (idxP j) : ℂ) + 1) := by
          dsimp [A, Poly.zcoeffParam]
          rw [Poly.zcoeff_pderivZ]
          have hsum_elim : Sum.elim α γ + Pi.single (Sum.inl (idxP j)) 1 =
              Sum.elim (α + Pi.single (idxP j) 1) γ := by
            ext x; cases x <;> simp [Pi.single_apply]
          rw [hsum_elim]
          rfl
        rw [hform] at hc
        exact left_ne_zero_of_mul hc
      refine ⟨hAj_mem, ?_, ?_⟩
      · intro α β γ δ hc m hm
        have hm_le : m.val ≤ p := by simp at hm; omega
        obtain ⟨h1', hall_a, hall_b, _⟩ := hMhol_spec j _ _ _ _ (hAj_zc α β γ δ hc)
        refine ⟨?_, hall_b m hm_le⟩
        by_cases hmj : m = idxP j
        · subst hmj
          simp at h1'
          omega
        · have := hall_a m hm_le hmj
          simpa [Pi.single_apply, hmj] using this
      · intro α β γ δ hc
        obtain ⟨_, _, hall_b, hcM⟩ := hMhol_spec j _ _ _ _ (hAj_zc α β γ δ hc)
        obtain ⟨_, hβ_ne⟩ := hM_mix _ _ _ _ hcM
        obtain ⟨k, hk_ne⟩ := Function.ne_iff.mp hβ_ne
        refine ⟨k, ?_, hk_ne⟩
        by_contra hlt
        exact hk_ne (hall_b k (by omega))
    have hmul_A : ∀ j : Fin p, Poly.zParam (idxP j) * A j = Mhol j := fun j =>
      zParam_mul_pderivZ_of_deg_one (idxP j) (Mhol j)
        (fun α β γ δ hc => (hMhol_spec j α β γ δ hc).1)
    have hmul_Abar : ∀ j : Fin p,
        Poly.zbarParam (idxP j) * Poly.conjPoly (A j) = Poly.conjPoly (Mhol j) := by
      intro j
      have h := congrArg Poly.conjPoly (hmul_A j)
      have hcz : Poly.conjPoly (Poly.zParam (idxP j) : Poly (Fin n ⊕ Fin N)) =
          Poly.zbarParam (idxP j) := by
        simp [Poly.zParam, Poly.zbarParam]
      rwa [Poly.conjPoly_mul, hcz] at h
    -- Weight bound on dPrime for monomials of M
    let S_prime : Finset (Fin n) := Finset.univ.image idxP
    have hmem_S_prime : ∀ m : Fin n, m ∈ S_prime ↔ 1 ≤ m.val ∧ m.val ≤ p := by
      intro m
      simp only [S_prime, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨by dsimp [idxP]; omega, by dsimp [idxP]; omega⟩
      · rintro ⟨hm1, hmp⟩
        exact ⟨⟨m.val - 1, by omega⟩, Fin.ext (by dsimp [idxP]; omega)⟩
    have hdPrime_bound : ∀ α β γ δ, Poly.zcoeffParam M α β γ δ ≠ 0 →
        dPrime p hpn α β ≤ 2 ∧
        (dPrime p hpn α β = 2 →
          ∃ i j : Fin p,
            α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0) := by
      intro α β γ δ hc
      have hwt := (mem_HclassParam_iff Ls.recip Ls.eps 1 M).mp hM_mem α β γ δ hc
      have hsplit_n : Catlin.wt Ls.recip α β =
          (∑ m ∈ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) +
          (∑ m ∈ Finset.univ \ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) := by
        rw [Catlin.wt, ← Finset.sum_sdiff (Finset.subset_univ S_prime), add_comm]
      have hS_sum : (∑ m ∈ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m) =
          (dPrime p hpn α β : ℝ) / 2 := by
        rw [Finset.sum_image (fun i _ j _ h => hidxP_inj h)]
        simp_rw [hrecip_idxP]
        unfold dPrime
        push_cast
        rw [← Finset.sum_mul]
        ring
      have hremZ_term : ∀ m ∈ Finset.univ \ S_prime,
          0 ≤ ((α m : ℝ) + (β m : ℝ)) * Ls.recip m := fun m _ =>
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt (Ls.base.recip_pos m))
      have hremZ : 0 ≤ ∑ m ∈ Finset.univ \ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m :=
        Finset.sum_nonneg hremZ_term
      have hremT_term : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := fun l _ =>
        div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt Ls.eps_pos)
      have hremT : 0 ≤ ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps :=
        Finset.sum_nonneg hremT_term
      rw [wtParam_eq, hsplit_n, hS_sum] at hwt
      have hd_le_real : (dPrime p hpn α β : ℝ) ≤ 2 := by linarith
      have hd_le : dPrime p hpn α β ≤ 2 := by exact_mod_cast hd_le_real
      refine ⟨hd_le, fun hd2 => ?_⟩
      have hd2_real : ((dPrime p hpn α β : ℝ) / 2) = 1 := by rw [hd2]; norm_num
      have hremZ0 : ∑ m ∈ Finset.univ \ S_prime, ((α m : ℝ) + (β m : ℝ)) * Ls.recip m = 0 := by linarith
      have hremT0 : ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 := by linarith
      have hallZ := (Finset.sum_eq_zero_iff_of_nonneg hremZ_term).mp hremZ0
      have hallT := (Finset.sum_eq_zero_iff_of_nonneg hremT_term).mp hremT0
      have hout : ∀ m : Fin n, m ∉ S_prime → α m = 0 ∧ β m = 0 := by
        intro m hm
        have h0 := (mul_eq_zero.mp (hallZ m (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩))).resolve_right
          (ne_of_gt (Ls.base.recip_pos m))
        have hnat : α m + β m = 0 := by
          have : ((α m + β m : ℕ) : ℝ) = 0 := by push_cast; linarith
          exact Nat.cast_eq_zero.mp this
        omega
      have hγ0 : γ = 0 := funext fun l => by
        have h0 := (div_eq_zero_iff.mp (hallT l (Finset.mem_univ l))).resolve_right (ne_of_gt Ls.eps_pos)
        have hnat : γ l + δ l = 0 := by
          have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
          exact Nat.cast_eq_zero.mp this
        simp only [Pi.zero_apply]; omega
      have hδ0 : δ = 0 := funext fun l => by
        have h0 := (div_eq_zero_iff.mp (hallT l (Finset.mem_univ l))).resolve_right (ne_of_gt Ls.eps_pos)
        have hnat : γ l + δ l = 0 := by
          have : ((γ l + δ l : ℕ) : ℝ) = 0 := by push_cast; linarith
          exact Nat.cast_eq_zero.mp this
        simp only [Pi.zero_apply]; omega
      obtain ⟨hα_ne, hβ_ne⟩ := hM_mix α β γ δ hc
      have hα_pos : 1 ≤ ∑ i : Fin p, α (idxP i) := by
        by_contra h0
        apply hα_ne; ext m
        by_cases hm : m ∈ S_prime
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
          have hle := Finset.single_le_sum (f := fun i' : Fin p => α (idxP i'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Pi.zero_apply]; omega
        · exact (hout m hm).1
      have hβ_pos : 1 ≤ ∑ i : Fin p, β (idxP i) := by
        by_contra h0
        apply hβ_ne; ext m
        by_cases hm : m ∈ S_prime
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
          have hle := Finset.single_le_sum (f := fun i' : Fin p => β (idxP i'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Pi.zero_apply]; omega
        · exact (hout m hm).2
      have hd_split : (∑ i : Fin p, α (idxP i)) + (∑ i : Fin p, β (idxP i)) = 2 := by
        simpa [dPrime, Finset.sum_add_distrib] using hd2
      obtain ⟨i, hi1, hi0⟩ := (fin_sum_eq_one_iff (fun i : Fin p => α (idxP i))).mp (by omega)
      obtain ⟨j, hj1, hj0⟩ := (fin_sum_eq_one_iff (fun j : Fin p => β (idxP j))).mp (by omega)
      refine ⟨i, j, funext fun m => ?_, funext fun m => ?_, hγ0, hδ0⟩
      · by_cases hm : m ∈ S_prime
        · obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hm
          by_cases hii : i' = i
          · subst hii; simp [hi1]
          · simp [hidxP_inj.ne hii, hi0 i' hii]
        · have hmne : m ≠ idxP i := fun heq => hm (heq ▸ Finset.mem_image_of_mem idxP (Finset.mem_univ i))
          simp [hmne, (hout m hm).1]
      · by_cases hm : m ∈ S_prime
        · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hm
          by_cases hjj : j' = j
          · subst hjj; simp [hj1]
          · simp [hidxP_inj.ne hjj, hj0 j' hjj]
        · have hmne : m ≠ idxP j := fun heq => hm (heq ▸ Finset.mem_image_of_mem idxP (Finset.mem_univ j))
          simp [hmne, (hout m hm).2]
    refine ⟨hM₀_mem, hM₀_dep, hM₀_mix, hM₀_real,
      im_toFnParam_eq_zero_of_eq_conjPoly hM₀_real, hA_props, ?_⟩
    simp_rw [hmul_A, hmul_Abar]
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_sum, zcoeffParam_sum]
    have hsumC_val :
        (∑ i : Fin p, Poly.zcoeffParam
          (∑ j : Fin p, C i j • (Poly.zParam (idxP i) * Poly.zbarParam (idxP j))) α β γ δ) =
        ∑ i : Fin p, ∑ j : Fin p,
          if α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0 then
            C i j
          else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zcoeffParam_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zcoeffParam_smul, zcoeffParam_zParam_mul_zbarParam]
      by_cases h : α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0 <;> simp [h]
    rw [hsumC_val]
    by_cases hc : Poly.zcoeffParam M α β γ δ = 0
    · have hc_bar : Poly.zcoeffParam M β α δ γ = 0 := by
        have := hM_symm β α δ γ
        rw [hc, map_zero] at this
        exact this
      have hC0 : (∑ i : Fin p, ∑ j : Fin p,
          if α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0 then
            C i j
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases h : α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp [C, hc]
        · rw [ite_false h]
      have hA0 : (∑ j : Fin p, Poly.zcoeffParam (Mhol j + Poly.conjPoly (Mhol j)) α β γ δ) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [zcoeffParam_add, zcoeffParam_conjPoly]
        dsimp [Mhol]
        rw [zcoeffParam_filterParam, zcoeffParam_filterParam, hc, hc_bar]
        simp
      have hM₀0 : Poly.zcoeffParam M₀ α β γ δ = 0 := by
        dsimp [M₀]; rw [zcoeffParam_filterParam, hc]; simp
      rw [hc, hC0, hA0, hM₀0, add_zero, add_zero]
    · obtain ⟨hd_le, hd2_imp⟩ := hdPrime_bound α β γ δ hc
      have hd_single : ∀ u w : Fin p,
          dPrime p hpn (Pi.single (idxP u) 1) (Pi.single (idxP w) 1) = 2 := by
        intro u w
        have h1' : (∑ i : Fin p, (Pi.single (idxP u) 1 : Fin n → ℕ) (idxP i)) = 1 :=
          (fin_sum_eq_one_iff _).mpr ⟨u, by simp, fun i hiu => by simp [hidxP_inj.ne hiu]⟩
        have h2' : (∑ i : Fin p, (Pi.single (idxP w) 1 : Fin n → ℕ) (idxP i)) = 1 :=
          (fin_sum_eq_one_iff _).mpr ⟨w, by simp, fun i hiw => by simp [hidxP_inj.ne hiw]⟩
        dsimp [dPrime]
        change (∑ i : Fin p, (Pi.single (idxP u) 1 (idxP i) + Pi.single (idxP w) 1 (idxP i))) = 2
        rw [Finset.sum_add_distrib, h1', h2']
      rcases (by omega : dPrime p hpn α β = 0 ∨ dPrime p hpn α β = 1 ∨ dPrime p hpn α β = 2) with
        hd0 | hd1 | hd2
      · -- Case dPrime = 0
        have hC0 : (∑ i : Fin p, ∑ j : Fin p,
            if α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0 then
              C i j
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases h : α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0
          · obtain ⟨rfl, rfl, _, _⟩ := h
            have := hd_single i j
            omega
          · rw [ite_false h]
        have hA0 : (∑ j : Fin p, Poly.zcoeffParam (Mhol j + Poly.conjPoly (Mhol j)) α β γ δ) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [zcoeffParam_add, zcoeffParam_conjPoly]
          have hle_j := Finset.single_le_sum (f := fun i : Fin p => α (idxP i) + β (idxP i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change α (idxP j) + β (idxP j) ≤ dPrime p hpn α β at hle_j
          rw [hd0] at hle_j
          have hαj : α (idxP j) ≠ 1 := by omega
          have hβj : β (idxP j) ≠ 1 := by omega
          dsimp [Mhol]
          rw [zcoeffParam_filterParam, zcoeffParam_filterParam]
          simp [hαj, hβj]
        have hM₀_eq : Poly.zcoeffParam M₀ α β γ δ = Poly.zcoeffParam M α β γ δ := by
          dsimp [M₀]; rw [zcoeffParam_filterParam, ite_true hd0]
        rw [hC0, hA0, hM₀_eq, zero_add, zero_add]
      · -- Case dPrime = 1
        have hC0 : (∑ i : Fin p, ∑ j : Fin p,
            if α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0 then
              C i j
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases h : α = Pi.single (idxP i) 1 ∧ β = Pi.single (idxP j) 1 ∧ γ = 0 ∧ δ = 0
          · obtain ⟨rfl, rfl, _, _⟩ := h
            have := hd_single i j
            omega
          · rw [ite_false h]
        have hM₀0 : Poly.zcoeffParam M₀ α β γ δ = 0 := by
          dsimp [M₀]; rw [zcoeffParam_filterParam]; simp [hd1]
        have hd_split1 : (∑ i : Fin p, α (idxP i)) + (∑ i : Fin p, β (idxP i)) = 1 := by
          simpa [dPrime, Finset.sum_add_distrib] using hd1
        have h0_ab : α i₀ = 0 ∧ β i₀ = 0 := hM_dep1 α β γ δ hc i₀ (by simp [i₀])
        rcases (by omega :
            (∑ i : Fin p, α (idxP i) = 1 ∧ ∑ i : Fin p, β (idxP i) = 0) ∨
            (∑ i : Fin p, α (idxP i) = 0 ∧ ∑ i : Fin p, β (idxP i) = 1)) with
          ⟨hα1, hβ0⟩ | ⟨hα0, hβ1⟩
        · obtain ⟨j₀, hj₀1, hj₀0⟩ := (fin_sum_eq_one_iff _).mp hα1
          have hβ_all : ∀ m : Fin n, m.val ≤ p → β m = 0 := by
            intro m hm
            by_cases hm0 : m.val = 0
            · have : m = i₀ := Fin.ext hm0; subst this; exact h0_ab.2
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ((hmem_S_prime m).mpr ⟨by omega, hm⟩)
              have hle_i := Finset.single_le_sum (f := fun i' : Fin p => β (idxP i'))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
          have hα_all : ∀ m : Fin n, m.val ≤ p → m ≠ idxP j₀ → α m = 0 := by
            intro m hm hne
            by_cases hm0 : m.val = 0
            · have : m = i₀ := Fin.ext hm0; subst this; exact h0_ab.1
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ((hmem_S_prime m).mpr ⟨by omega, hm⟩)
              exact hj₀0 i (fun hi => hne (congrArg idxP hi))
          have hA_term : ∀ j : Fin p,
              Poly.zcoeffParam (Mhol j + Poly.conjPoly (Mhol j)) α β γ δ =
                if j = j₀ then Poly.zcoeffParam M α β γ δ else 0 := by
            intro j
            rw [zcoeffParam_add, zcoeffParam_conjPoly]
            have hβj : β (idxP j) ≠ 1 := by
              rw [hβ_all (idxP j) (by dsimp [idxP]; omega)]; norm_num
            dsimp [Mhol]
            rw [zcoeffParam_filterParam, zcoeffParam_filterParam]
            have hbar0 : ¬(β (idxP j) = 1 ∧
                (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → β m = 0) ∧
                (∀ m : Fin n, m.val ≤ p → α m = 0)) := fun h => hβj h.1
            rw [ite_false hbar0, map_zero, add_zero]
            by_cases hjj : j = j₀
            · subst hjj
              have hhol_ok : α (idxP j) = 1 ∧
                  (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
                  (∀ m : Fin n, m.val ≤ p → β m = 0) := ⟨hj₀1, hα_all, hβ_all⟩
              rw [ite_true hhol_ok, ite_true rfl]
            · have hαj0 : ¬(α (idxP j) = 1 ∧
                  (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
                  (∀ m : Fin n, m.val ≤ p → β m = 0)) := by
                rintro ⟨h1', _, _⟩
                have := hj₀0 j hjj
                omega
              rw [ite_false hαj0, ite_false hjj]
          simp_rw [hA_term]
          simp [hC0, hM₀0]
        · obtain ⟨j₀, hj₀1, hj₀0⟩ := (fin_sum_eq_one_iff _).mp hβ1
          have hα_all : ∀ m : Fin n, m.val ≤ p → α m = 0 := by
            intro m hm
            by_cases hm0 : m.val = 0
            · have : m = i₀ := Fin.ext hm0; subst this; exact h0_ab.1
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ((hmem_S_prime m).mpr ⟨by omega, hm⟩)
              have hle_i := Finset.single_le_sum (f := fun i' : Fin p => α (idxP i'))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
          have hβ_all : ∀ m : Fin n, m.val ≤ p → m ≠ idxP j₀ → β m = 0 := by
            intro m hm hne
            by_cases hm0 : m.val = 0
            · have : m = i₀ := Fin.ext hm0; subst this; exact h0_ab.2
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ((hmem_S_prime m).mpr ⟨by omega, hm⟩)
              exact hj₀0 i (fun hi => hne (congrArg idxP hi))
          have hA_term : ∀ j : Fin p,
              Poly.zcoeffParam (Mhol j + Poly.conjPoly (Mhol j)) α β γ δ =
                if j = j₀ then Poly.zcoeffParam M α β γ δ else 0 := by
            intro j
            rw [zcoeffParam_add, zcoeffParam_conjPoly]
            have hαj : α (idxP j) ≠ 1 := by
              rw [hα_all (idxP j) (by dsimp [idxP]; omega)]; norm_num
            dsimp [Mhol]
            rw [zcoeffParam_filterParam, zcoeffParam_filterParam]
            have hhol0 : ¬(α (idxP j) = 1 ∧
                (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → α m = 0) ∧
                (∀ m : Fin n, m.val ≤ p → β m = 0)) := fun h => hαj h.1
            rw [ite_false hhol0, zero_add]
            by_cases hjj : j = j₀
            · subst hjj
              have hbar_ok : β (idxP j) = 1 ∧
                  (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → β m = 0) ∧
                  (∀ m : Fin n, m.val ≤ p → α m = 0) := ⟨hj₀1, hβ_all, hα_all⟩
              rw [ite_true hbar_ok, ite_true rfl, ← hM_symm α β γ δ]
            · have hβj0 : ¬(β (idxP j) = 1 ∧
                  (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → β m = 0) ∧
                  (∀ m : Fin n, m.val ≤ p → α m = 0)) := by
                rintro ⟨h1', _, _⟩
                have := hj₀0 j hjj
                omega
              rw [ite_false hβj0, map_zero, ite_false hjj]
          simp_rw [hA_term]
          simp [hC0, hM₀0]
      · -- Case dPrime = 2
        obtain ⟨i₀', j₀', rfl, rfl, rfl, rfl⟩ := hd2_imp hd2
        have hM₀0 : Poly.zcoeffParam M₀ (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1) 0 0 = 0 := by
          dsimp [M₀]; rw [zcoeffParam_filterParam]; simp [hd2]
        have hA0 : (∑ j : Fin p, Poly.zcoeffParam (Mhol j + Poly.conjPoly (Mhol j))
            (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1) 0 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [zcoeffParam_add, zcoeffParam_conjPoly]
          dsimp [Mhol]
          rw [zcoeffParam_filterParam, zcoeffParam_filterParam]
          have h1no : ¬((Pi.single (idxP i₀') 1 : Fin n → ℕ) (idxP j) = 1 ∧
              (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → (Pi.single (idxP i₀') 1 : Fin n → ℕ) m = 0) ∧
              (∀ m : Fin n, m.val ≤ p → (Pi.single (idxP j₀') 1 : Fin n → ℕ) m = 0)) := by
            rintro ⟨_, _, hb0⟩
            have := hb0 (idxP j₀') (by dsimp [idxP]; omega)
            simp at this
          have h2no : ¬((Pi.single (idxP j₀') 1 : Fin n → ℕ) (idxP j) = 1 ∧
              (∀ m : Fin n, m.val ≤ p → m ≠ idxP j → (Pi.single (idxP j₀') 1 : Fin n → ℕ) m = 0) ∧
              (∀ m : Fin n, m.val ≤ p → (Pi.single (idxP i₀') 1 : Fin n → ℕ) m = 0)) := by
            rintro ⟨_, _, ha0⟩
            have := ha0 (idxP i₀') (by dsimp [idxP]; omega)
            simp at this
          rw [ite_false h1no, ite_false h2no, map_zero, add_zero]
        have hsingle_iff : ∀ u w : Fin p,
            (Pi.single (idxP i₀') 1 = (Pi.single (idxP u) 1 : Fin n → ℕ) ∧
              Pi.single (idxP j₀') 1 = (Pi.single (idxP w) 1 : Fin n → ℕ)) ↔
              (u = i₀' ∧ w = j₀') := by
          intro u w
          constructor
          · rintro ⟨hu, hw⟩
            refine ⟨?_, ?_⟩
            · by_contra hne
              have := congrFun hu (idxP u)
              simp [hidxP_inj.ne (Ne.symm hne)] at this
            · by_contra hne
              have := congrFun hw (idxP w)
              simp [hidxP_inj.ne (Ne.symm hne)] at this
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        have hC_eq : (∑ i : Fin p, ∑ j : Fin p,
            if (Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0 then
              C i j
            else 0) = C i₀' j₀' := by
          have hterm : ∀ i j : Fin p,
              (if (Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                  (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                  (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0 then
                C i j
              else 0) = if i = i₀' then (if j = j₀' then C i j else 0) else 0 := by
            intro i j
            have hiff := hsingle_iff i j
            by_cases hi : i = i₀' <;> by_cases hj : j = j₀'
            · subst hi; subst hj; rw [ite_true ⟨rfl, rfl, rfl, rfl⟩, ite_true rfl, ite_true rfl]
            · have hno : ¬((Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                  (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                  (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0) :=
                fun h => hj (hiff.mp ⟨h.1, h.2.1⟩).2
              rw [ite_false hno, ite_true hi, ite_false hj]
            · have hno : ¬((Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                  (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                  (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0) :=
                fun h => hi (hiff.mp ⟨h.1, h.2.1⟩).1
              rw [ite_false hno, ite_false hi]
            · have hno : ¬((Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                  (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                  (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0) :=
                fun h => hi (hiff.mp ⟨h.1, h.2.1⟩).1
              rw [ite_false hno, ite_false hi]
          have hsum1 : ∀ i : Fin p,
              (∑ j : Fin p, if j = j₀' then C i j else 0) = C i j₀' := fun i => by
            rw [sum_ite_eq_fn Finset.univ j₀' (fun j => C i j), ite_true (Finset.mem_univ j₀')]
          have hsum0 : (∑ i : Fin p, ∑ j : Fin p,
              if (Pi.single (idxP i₀') 1 : Fin n → ℕ) = Pi.single (idxP i) 1 ∧
                  (Pi.single (idxP j₀') 1 : Fin n → ℕ) = Pi.single (idxP j) 1 ∧
                  (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0 then
                C i j
              else 0) =
              ∑ i : Fin p, ∑ j : Fin p,
                if i = i₀' then (if j = j₀' then C i j else 0) else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
          have hsum2 : (∑ i : Fin p, ∑ j : Fin p,
              if i = i₀' then (if j = j₀' then C i j else 0) else 0) =
              ∑ i : Fin p, if i = i₀' then C i j₀' else 0 :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hi : i = i₀'
              · rw [ite_true hi, Finset.sum_congr rfl fun j _ => ite_true hi _ _, hsum1 i]
              · rw [ite_false hi]
                exact Finset.sum_eq_zero fun j _ => ite_false hi _ _
          rw [hsum0, hsum2, sum_ite_eq_fn Finset.univ i₀' (fun i => C i j₀'),
            ite_true (Finset.mem_univ i₀')]
        rw [hC_eq, hA0, hM₀0, add_zero, add_zero]
        rfl
  -- Step 6: Hermitianness, nondegeneracy (Levi rank p / BS1), and plurisubharmonicity => C.PosDef
  have step6 : C.PosDef := by
    obtain ⟨_, _, _, _, hM_mem, _, hM_real, _, _⟩ := step2.1
    have hC_herm : C.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, C, Matrix.of_apply, Complex.star_def]
      have h := congrArg
        (fun q => Poly.zcoeffParam q (Pi.single (idxP i) 1) (Pi.single (idxP j) 1) 0 0) hM_real
      rw [zcoeffParam_conjPoly] at h
      exact h.symm
    have hr1_slice : cplx (F.slice 0).r1 = Poly.toFn (Poly.slice R₁ 0) := by
      funext z
      rw [Poly.toFn_slice]
      exact congrFun hR₁_fn (z, 0)
    have hhess_M : ∀ u w : Fin n,
        dz u (dzbar w (cplx (F.slice 0).r1)) 0 =
          Poly.zcoeffParam M (Pi.single u 1) (Pi.single w 1) 0 0 := by
      intro u w
      rw [hr1_slice, dz_dzbar_toFn_zero, Poly.zcoeff_slice_zero]
      have hu_ne : (Pi.single u 1 : Fin n → ℕ) ≠ 0 := by
        intro h0; have := congrFun h0 u; simp at this
      have hw_ne : (Pi.single w 1 : Fin n → ℕ) ≠ 0 := by
        intro h0; have := congrFun h0 w; simp at this
      dsimp [M, mixedPart]
      rw [zcoeffParam_filterParam, ite_true ⟨hu_ne, hw_ne⟩]
    have hrecip_le_half : ∀ m : Fin n, 1 ≤ m.val → Ls.recip m ≤ 1 / 2 := by
      intro m hm1
      by_cases hmp : m.val ≤ p
      · have hm_lam : Ls.lam m = 2 := hp m hm1 hmp
        change (Ls.lam m)⁻¹ ≤ 1 / 2
        rw [hm_lam]; norm_num
      · have hm_lam : 3 ≤ Ls.lam m := h3 m (by omega)
        have hle3 : Ls.recip m ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm_lam
        linarith
    have hrecip_le_third : ∀ m : Fin n, p + 1 ≤ m.val → Ls.recip m ≤ 1 / 3 := by
      intro m hmp
      have hle3 : Ls.recip m ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h3 m hmp)
      linarith
    have hhess_zero : ∀ u w : Fin n, 1 ≤ u.val → 1 ≤ w.val →
        (p + 1 ≤ u.val ∨ p + 1 ≤ w.val) →
        dz u (dzbar w (cplx (F.slice 0).r1)) 0 = 0 := by
      intro u w hu1 hw1 hor
      rw [hhess_M]
      by_contra hc
      have hwt := (mem_HclassParam_iff (N := N) Ls.recip Ls.eps 1 M).mp hM_mem
        (Pi.single u 1) (Pi.single w 1) 0 0 hc
      have hwt_val : wtParam (N := N) Ls.recip Ls.eps (Pi.single u 1) (Pi.single w 1) 0 0 =
          Ls.recip u + Ls.recip w := by
        have h0_sum :
            (∑ l : Fin N, (((0 : Fin N → ℕ) l : ℝ) + ((0 : Fin N → ℕ) l : ℝ)) / Ls.eps) = 0 := by
          simp
        rw [wtParam_eq, h0_sum, add_zero, Catlin.wt]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        simp [Pi.single_apply]
      rw [hwt_val] at hwt
      rcases hor with hu_p | hw_p
      · have := hrecip_le_third u hu_p
        have := hrecip_le_half w hw1
        linarith
      · have := hrecip_le_half u hu1
        have := hrecip_le_third w hw_p
        linarith
    let S_prime : Finset (Fin n) := Finset.univ.image idxP
    have hnotMem_S_prime : ∀ m : Fin n, m ∉ S_prime → m = i₀ ∨ p + 1 ≤ m.val := by
      intro m hm
      by_cases hm0 : m.val = 0
      · exact Or.inl (Fin.ext hm0)
      · refine Or.inr ?_
        by_contra hlt
        apply hm
        exact Finset.mem_image.mpr ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [idxP]; omega)⟩
    have hlevi_tang : ∀ ξ η : Cn n, ξ i₀ = 0 → η i₀ = 0 →
        LeviForm (F.slice 0).r1 0 ξ η =
          ∑ i : Fin p, ∑ j : Fin p, C i j * ξ (idxP i) * conj (η (idxP j)) := by
      intro ξ η hξ0 hη0
      rw [LeviForm_def]
      have houter : (∑ u : Fin n, ∑ w : Fin n,
          dz u (dzbar w (cplx (F.slice 0).r1)) 0 * ξ u * conj (η w)) =
          ∑ u ∈ S_prime, ∑ w : Fin n,
            dz u (dzbar w (cplx (F.slice 0).r1)) 0 * ξ u * conj (η w) := by
        refine (Finset.sum_subset (Finset.subset_univ S_prime) fun u _ hu => ?_).symm
        rcases hnotMem_S_prime u hu with rfl | hup
        · simp [hξ0]
        · refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hw0 : w.val = 0
          · have : w = i₀ := Fin.ext hw0; subst this; simp [hη0]
          · rw [hhess_zero u w (by omega) (by omega) (Or.inl hup), zero_mul, zero_mul]
      rw [houter, Finset.sum_image (fun i _ j _ h => hidxP_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : (∑ w : Fin n,
          dz (idxP i) (dzbar w (cplx (F.slice 0).r1)) 0 * ξ (idxP i) * conj (η w)) =
          ∑ w ∈ S_prime,
            dz (idxP i) (dzbar w (cplx (F.slice 0).r1)) 0 * ξ (idxP i) * conj (η w) := by
        refine (Finset.sum_subset (Finset.subset_univ S_prime) fun w _ hw => ?_).symm
        rcases hnotMem_S_prime w hw with rfl | hwp
        · simp [hη0]
        · rw [hhess_zero (idxP i) w (by dsimp [idxP]; omega) (by omega) (Or.inr hwp),
            zero_mul, zero_mul]
      rw [hinner, Finset.sum_image (fun j₁ _ j₂ _ h => hidxP_inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hhess_M]
      rfl
    -- Positive semidefiniteness of C from hpsh
    have hC_psd : C.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hC_herm fun x => ?_
      let ξ : Cn n := ∑ i : Fin p, conj (x i) • Cn.e (idxP i)
      have hξ_coord : ∀ m : Fin n, ξ m = ∑ i : Fin p, conj (x i) * Cn.e (idxP i) m := by
        intro m
        dsimp [ξ]
        rw [cn_sum_apply_fin]
        rfl
      have hξ0 : ξ i₀ = 0 := by
        rw [hξ_coord]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : i₀ ≠ idxP i := by
          intro heq; have := congrArg Fin.val heq; dsimp [i₀, idxP] at this; omega
        simp [hne]
      have hξ_idxP : ∀ j : Fin p, ξ (idxP j) = conj (x j) := by
        intro j
        rw [hξ_coord]
        have hterm : ∀ i : Fin p,
            conj (x i) * Cn.e (idxP i) (idxP j) = if i = j then conj (x i) else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hidxP_inj.ne (Ne.symm hij), hij]
        simp_rw [hterm]
        simp
      have hq_eq : star x ⬝ᵥ (C *ᵥ x) = LeviForm (F.slice 0).r1 0 ξ ξ := by
        rw [hlevi_tang ξ ξ hξ0 hξ0]
        simp_rw [hξ_idxP, RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hq_conj : conj (star x ⬝ᵥ (C *ᵥ x)) = star x ⬝ᵥ (C *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
          Finset.mul_sum, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hC_ji : ∀ i j : Fin p, conj (C i j) = C j i := by
          intro i j
          have := congrFun (congrFun hC_herm j) i
          simpa [Matrix.conjTranspose_apply] using this
        simp_rw [hC_ji]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hq_real : star x ⬝ᵥ (C *ᵥ x) = ((star x ⬝ᵥ (C *ᵥ x)).re : ℂ) := by
        apply Complex.ext
        · simp
        · have him := congrArg Complex.im hq_conj
          simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
          linarith
      rw [hq_real]
      refine Complex.zero_le_real.mpr ?_
      rw [hq_eq]
      exact hpsh.2 0 (Set.mem_univ 0) ξ
    -- Nondegeneracy of C from BS1 invertibility at (0, 0)
    have hC_det : C.det ≠ 0 := by
      let B := F.slice 0
      let G_mat : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx B.r1)
          (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
          (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) 0
      have hG_det : G_mat.det ≠ 0 := B.bs1_inv.ne_zero
      let P_mat : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i a => B.L (idxP i) 0 (idxP a)
      have hLi_zero : ∀ i : Fin p, B.L (idxP i) 0 i₀ = 0 := by
        intro i
        rw [← step4.2 (B.L (idxP i) 0), mem_holTangent, dAt_eq_dzDir, ← VField.apply_eq_dzDir]
        exact B.bs1_tang (idxP i) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
          0 (Set.mem_univ 0)
      have hG_eq : G_mat = P_mat * C * P_matᴴ := by
        ext i j
        have hdd : G_mat i j = LeviForm B.r1 0 (B.L (idxP i) 0) (B.L (idxP j) 0) := by
          simp [G_mat, idxP, LeviForm, CVField.ddbar_ofHol_ofBar]
        rw [hdd, hlevi_tang (B.L (idxP i) 0) (B.L (idxP j) 0) (hLi_zero i) (hLi_zero j)]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_mat, Matrix.of_apply,
          Complex.star_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      intro hdet0
      apply hG_det
      rw [hG_eq, Matrix.det_mul, Matrix.det_mul, hdet0, mul_zero, zero_mul]
    -- Conclude C.PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hC_herm fun x hx => ?_
    refine lt_of_le_of_ne (hC_psd.dotProduct_mulVec_nonneg x) fun h0 => hx ?_
    have hCx : C *ᵥ x = 0 := hC_psd.dotProduct_mulVec_zero_iff.mp h0.symm
    obtain ⟨U, hU⟩ := C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hC_det)
    calc
      x = (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) * ↑U) *ᵥ x := by rw [Units.inv_mul]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ (C *ᵥ x) := by
        rw [hU, Matrix.mulVec_mulVec]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ 0 := by rw [hCx]
      _ = 0 := Matrix.mulVec_zero _
  -- Step 7: Variable dependence of G_k, M_k, and G_k - ∑ d^k_j z_j for k = p+2, …, v
  have step7 :
      (∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Mk k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gk k - ∑ j : Fin n, d k j • Poly.zParam j)) := by
    have hd_off : ∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0 := by
      intro k j hne
      simp [d, hne]
    refine ⟨hd_off, fun k hk1 hkv => ?_⟩
    obtain ⟨hG_mem, hG_hol, _, _, hM_mem, hM_mix, _, _, _, _⟩ := step2.2 k hk1 hkv
    have hpos_j : ∀ j : Fin n, 0 < Ls.lam j := Ls.base.pos
    have hdepG : DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) := by
      intro α β γ δ hc j hj
      by_contra hnz
      have hge1 : 1 ≤ α j + β j := by omega
      have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) (Gk k)).mp hG_mem α β γ δ hc
      have hle := (wtParam_ge_single Ls α β γ δ hge1).1
      rw [hwt] at hle
      have hlam_le : Ls.lam k ≤ Ls.lam j := (inv_le_inv₀ (hpos_j j) (hpos_j k)).mp hle
      exact hj hlam_le
    have hdepM : DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Mk k) := by
      intro α β γ δ hc j hj
      by_contra hnz
      have hge1 : 1 ≤ α j + β j := by omega
      have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) (Mk k)).mp hM_mem α β γ δ hc
      obtain ⟨hle_r, heq_imp⟩ := wtParam_ge_single Ls α β γ δ hge1
      have hle_wt : Ls.recip j ≤ Ls.recip k := hwt ▸ hle_r
      have hlam_le : Ls.lam k ≤ Ls.lam j := (inv_le_inv₀ (hpos_j j) (hpos_j k)).mp hle_wt
      have hlam_eq : Ls.lam j = Ls.lam k := le_antisymm (not_lt.mp hj) hlam_le
      have hrecip_eq : Ls.recip k = Ls.recip j := by
        change (Ls.lam k)⁻¹ = (Ls.lam j)⁻¹
        rw [hlam_eq]
      obtain ⟨_, hall0, _, _⟩ := heq_imp (hwt.trans hrecip_eq)
      obtain ⟨hα_ne, hβ_ne⟩ := hM_mix α β γ δ hc
      rcases (by omega : α j = 0 ∨ β j = 0) with hα0 | hβ0
      · apply hα_ne; ext i; by_cases hi : i = j
        · subst hi; exact hα0
        · exact (hall0 i hi).1
      · apply hβ_ne; ext i; by_cases hi : i = j
        · subst hi; exact hβ0
        · exact (hall0 i hi).2
    have hdepGlin : DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
        (Gk k - ∑ m : Fin n, d k m • Poly.zParam m) := by
      intro α β γ δ hc j hj
      by_contra hnz
      have hge1 : 1 ≤ α j + β j := by omega
      rw [zcoeffParam_sub, zcoeffParam_sum] at hc
      by_cases hlt : Ls.lam j < Ls.lam k
      · have hG0 : Poly.zcoeffParam (Gk k) α β γ δ = 0 := by
          by_contra hGne
          have := hdepG α β γ δ hGne j (not_le_of_gt hlt)
          omega
        have hlin0 : (∑ m : Fin n, Poly.zcoeffParam (d k m • Poly.zParam m) α β γ δ) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          rw [zcoeffParam_smul, zcoeffParam_zParam]
          by_cases hm : α = Pi.single m 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            have hmj : m = j := by
              by_contra hne
              have hne' : j ≠ m := Ne.symm hne
              simp [hne'] at hge1
            subst hmj
            simp [hd_off k m (ne_of_lt hlt)]
          · rw [ite_false hm, mul_zero]
        exact hc (by rw [hG0, hlin0, sub_zero])
      · have hlam_eq : Ls.lam j = Ls.lam k := le_antisymm (not_lt.mp hj) (not_lt.mp hlt)
        by_cases hsingle : α = Pi.single j 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsingle
          have hlin_eq : (∑ m : Fin n,
              Poly.zcoeffParam (N := N) (d k m • Poly.zParam m) (Pi.single j 1) 0 0 0) =
              Poly.zcoeffParam (Gk k) (Pi.single j 1) 0 0 0 := by
            have hterm_m : ∀ m : Fin n,
                Poly.zcoeffParam (N := N) (d k m • Poly.zParam m) (Pi.single j 1) 0 0 0 =
                  if m = j then d k m else 0 := fun m => by
              rw [zcoeffParam_smul, zcoeffParam_zParam]
              by_cases hmj : m = j
              · subst hmj
                rw [ite_true ⟨rfl, rfl, rfl, rfl⟩, ite_true rfl, mul_one]
              · have hne_s : ¬((Pi.single j 1 : Fin n → ℕ) = Pi.single m 1 ∧
                    (0 : Fin n → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0 ∧ (0 : Fin N → ℕ) = 0) := by
                  rintro ⟨heq, _, _, _⟩
                  have := congrFun heq m
                  simp [hmj] at this
                rw [ite_false hne_s, ite_false hmj, mul_zero]
            have hcond : p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam j = Ls.lam k := ⟨hk1, hkv, hlam_eq⟩
            rw [Finset.sum_congr rfl fun m _ => hterm_m m,
              sum_ite_eq_fn Finset.univ j (fun m => d k m),
              ite_true (Finset.mem_univ j)]
            change (if p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam j = Ls.lam k then
              Poly.zcoeffParam (Gk k) (Pi.single j 1) 0 0 0 else 0) = _
            rw [ite_true hcond]
          exact hc (by rw [hlin_eq, sub_self])
        · have hG0 : Poly.zcoeffParam (Gk k) α β γ δ = 0 := by
            by_contra hGne
            have hwt := (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) (Gk k)).mp
              hG_mem α β γ δ hGne
            have hrecip_eq : Ls.recip k = Ls.recip j := by
              change (Ls.lam k)⁻¹ = (Ls.lam j)⁻¹
              rw [hlam_eq]
            obtain ⟨hsum1, hall0, rfl, rfl⟩ :=
              (wtParam_ge_single Ls α β γ δ hge1).2 (hwt.trans hrecip_eq)
            have hβ0 : β = 0 := hG_hol α β 0 0 hGne
            subst hβ0
            apply hsingle
            refine ⟨funext fun i => ?_, rfl, rfl, rfl⟩
            by_cases hi : i = j
            · subst hi; simp at hsum1 ⊢; exact hsum1
            · simp [hi, (hall0 i hi).1]
          have hlin0 : (∑ m : Fin n, Poly.zcoeffParam (d k m • Poly.zParam m) α β γ δ) = 0 := by
            apply Finset.sum_eq_zero
            intro m _
            rw [zcoeffParam_smul, zcoeffParam_zParam]
            by_cases hm : α = Pi.single m 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
              have hmj : j = m := by
                by_contra hne
                simp [hne] at hge1
              subst hmj
              exact absurd ⟨rfl, rfl, rfl, rfl⟩ hsingle
            · rw [ite_false hm, mul_zero]
          exact hc (by rw [hG0, hlin0, sub_zero])
    exact ⟨hdepG, hdepM, hdepGlin⟩
  -- Step 8: Linear independence of (d^k_j) within each weight block μ ≥ 3 via frames at (0, 0)
  have step8 :
      ∀ μ : ℝ, 3 ≤ μ →
        LinearIndependent ℂ
          (fun (k : {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ})
            (j : {j : Fin n // Ls.lam j = μ}) => d k.1 j.1) := by
    intro μ _
    let IdxK := {k : Fin n // p + 1 ≤ k.val ∧ k.val < v ∧ Ls.lam k = μ}
    let IdxJ := {j : Fin n // Ls.lam j = μ}
    obtain ⟨U₁, _, hz₀U₁, _, _, hframes_lin, _, _⟩ := BoundarySystem.frames (F.slice 0)
    have hli_all := (hframes_lin v F.hpv le_rfl 0 hz₀U₁).1
    let emb : IdxK → Fin v := fun k => ⟨k.1.val, k.2.2.1⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h =>
      Subtype.ext (Fin.ext (by simpa [emb] using congrArg Fin.val h))
    have hli_sub := hli_all.comp emb hemb_inj
    have hcov_eq :
        (fun (m : Fin v) (ξ : Cn n) =>
          if m.val = 0 then dAt (cplx (F.slice 0).r1) 0 ξ
          else if m.val ≤ p then
            LeviForm (F.slice 0).r1 0 ξ
              ((F.slice 0).L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans le_rfl (F.slice 0).hvn)⟩ 0)
          else
            dAt (cplx ((F.slice 0).r ⟨m.val, Nat.lt_of_lt_of_le m.isLt (le_trans le_rfl (F.slice 0).hvn)⟩)) 0 ξ) ∘ emb =
        fun (k : IdxK) (ξ : Cn n) => dAt (cplx ((F.slice 0).r k.1)) 0 ξ := by
      funext k ξ
      have hk0 : (emb k).val ≠ 0 := by have := k.2.1; dsimp [emb]; omega
      have hkp : ¬ (emb k).val ≤ p := by have := k.2.1; dsimp [emb]; omega
      simp [Function.comp, hk0, hkp, emb]
    rw [hcov_eq] at hli_sub
    have hdz_rk : ∀ (k : IdxK) (j : Fin n), dz j (cplx ((F.slice 0).r k.1)) 0 = d k.1 j := by
      intro k j
      have hk : p + 1 ≤ k.1.val ∧ k.1.val < v := ⟨k.2.1, k.2.2.1⟩
      have hRk_fn : cplx (F.r k.1) = Poly.toFnParam (Rk k.1) := by
        dsimp [Rk]
        rw [dite_true hk]
        exact (hF.2.1 k.1 hk.1 hk.2).choose_spec.2
      have hslice_eq : cplx ((F.slice 0).r k.1) = Poly.toFn (Poly.slice (Rk k.1) 0) := by
        funext z
        rw [Poly.toFn_slice]
        exact congrFun hRk_fn (z, 0)
      rw [hslice_eq, dz_toFn_zero, Poly.zcoeff_slice_zero]
      have hne_single : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := by
        intro h0; have := congrFun h0 j; simp at this
      have hGk_eq : Poly.zcoeffParam (Rk k.1) (Pi.single j 1) 0 0 0 =
          Poly.zcoeffParam (Gk k.1) (Pi.single j 1) 0 0 0 := by
        dsimp [Gk, holPart]
        rw [zcoeffParam_filterParam, ite_true ⟨hne_single, rfl⟩]
      rw [hGk_eq]
      by_cases hlam : Ls.lam j = Ls.lam k.1
      · have hcond : p + 1 ≤ k.1.val ∧ k.1.val < v ∧ Ls.lam j = Ls.lam k.1 :=
          ⟨hk.1, hk.2, hlam⟩
        change _ = if p + 1 ≤ k.1.val ∧ k.1.val < v ∧ Ls.lam j = Ls.lam k.1 then
          Poly.zcoeffParam (Gk k.1) (Pi.single j 1) 0 0 0 else 0
        rw [ite_true hcond]
      · rw [step7.1 k.1 j hlam]
        by_contra hc
        have hG_mem := (step2.2 k.1 hk.1 hk.2).1
        have hwt := (mem_HclassParam_iff (N := N) Ls.recip Ls.eps (Ls.recip k.1) (Gk k.1)).mp
          hG_mem (Pi.single j 1) 0 0 0 hc
        have hsingle_wt : wtParam (N := N) Ls.recip Ls.eps (Pi.single j 1) 0 0 0 = Ls.recip j := by
          simp [wtParam_eq, Catlin.wt, Pi.single_apply]
        rw [hsingle_wt] at hwt
        exact hlam (inv_inj.mp hwt)
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    refine Fintype.linearIndependent_iff.mp hli_sub g ?_
    funext ξ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dAt_def]
    simp_rw [hdz_rk, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    have hcoeff0 : (∑ k : IdxK, g k * d k.1 j) = 0 := by
      by_cases hj : Ls.lam j = μ
      · have hgj := congrFun hg ⟨j, hj⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hgj
      · apply Finset.sum_eq_zero
        intro k _
        have hne : Ls.lam j ≠ Ls.lam k.1 := by rw [k.2.2.2]; exact hj
        rw [step7.1 k.1 j hne, mul_zero]
    rw [hcoeff0, zero_mul]
  refine ⟨a, G, M, M₀, C, A, Gk, Mk, d, ?_, ?_, ?_, step8⟩
  · exact ⟨step4.1, step3.1, step3.2.1, step3.2.2.1, step3.2.2.2.1, step3.2.2.2.2.1,
      step2.1.2.2.2.2.1, step3.2.2.2.2.2.1, step2.1.2.2.2.2.2.1, step2.1.2.2.2.2.2.2.1,
      step2.1.2.2.2.2.2.2.2.1, step3.2.2.2.2.2.2.1, step3.2.2.2.2.2.2.2⟩
  · exact ⟨step6, step5⟩
  · refine ⟨step7.1, fun k hk1 hkv => ?_⟩
    obtain ⟨hG1, hG2, hG3, hG4, hM1, hM2, hM3, hM4, hfn1, hfn2⟩ := step2.2 k hk1 hkv
    obtain ⟨hd1, hd2, hd3⟩ := step7.2 k hk1 hkv
    exact ⟨hG1, hG2, hG3, hG4, hM1, hM2, hM3, hM4, hd1, hd2, hd3, hfn1, hfn2⟩

end Catlin.C84.W2

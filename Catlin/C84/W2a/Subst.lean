import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.MonomialCalculus

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable abbrev substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
  Sum.elim
    (Sum.elim F (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
    (Sum.elim (fun i => Poly.conjPoly (F i))
      (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N)))

private theorem toFnParam_aeval_substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) (q : Poly (Fin n ⊕ Fin N))
    (w : Cn n) (θ : Cn N) :
    Poly.toFnParam (MvPolynomial.aeval (substVar F) q) (w, θ) =
      Poly.toFnParam q (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ) := by
  let u : Cn n := Cn.mk (fun i => Poly.toFnParam (F i) (w, θ))
  change Poly.toFnParam (MvPolynomial.aeval (substVar F) q) (w, θ) = Poly.toFnParam q (u, θ)
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFnParam_C, Poly.toFnParam_C]
  | add p r hp hr =>
    rw [map_add, Poly.toFnParam_add, Poly.toFnParam_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, Poly.toFnParam_mul, Poly.toFnParam_mul, ih]
    congr 1
    rw [MvPolynomial.aeval_X]
    rcases s with (i | l) | (i | l)
    · simp only [substVar, Sum.elim_inl]
      exact (Poly.toFnParam_zParam i (u, θ)).symm
    · simp only [substVar, Sum.elim_inl, Sum.elim_inr, Poly.toFnParam_theta]
      exact (Poly.toFnParam_theta l (u, θ)).symm
    · simp only [substVar, Sum.elim_inr, Sum.elim_inl, Poly.toFnParam_conjPoly]
      exact (Poly.toFnParam_zbarParam i (u, θ)).symm
    · simp only [substVar, Sum.elim_inr, Poly.toFnParam_thetabar]
      exact (Poly.toFnParam_thetabar l (u, θ)).symm

private theorem zParam_mem_hclass {n N : ℕ} (Ls : ParamWeight n) (i : Fin n) :
    (Poly.zParam i : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip i) := by
  change MvPolynomial.IsWeightedHomogeneous
    (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
    (MvPolynomial.X (Sum.inl (Sum.inl i))) (Ls.recip i)
  exact MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inl i))

private theorem theta_mem_hclass {n N : ℕ} (Ls : ParamWeight n) (l : Fin N) :
    (Poly.theta l : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (1 / Ls.eps) := by
  change MvPolynomial.IsWeightedHomogeneous
    (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
    (MvPolynomial.X (Sum.inl (Sum.inr l))) (1 / Ls.eps)
  exact MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inr l))

private theorem thetabar_mem_hclass {n N : ℕ} (Ls : ParamWeight n) (l : Fin N) :
    (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (1 / Ls.eps) := by
  change MvPolynomial.IsWeightedHomogeneous
    (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
    (MvPolynomial.X (Sum.inr (Sum.inr l))) (1 / Ls.eps)
  exact MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr l))

private theorem isHolomorphic_zParam {n N : ℕ} (i : Fin n) :
    (Poly.zParam i : Poly (Fin n ⊕ Fin N)).IsHolomorphic := by
  classical
  intro A B hc
  have hmem : Poly.biIdx A B ∈ (MvPolynomial.X (Sum.inl (Sum.inl i)) : Poly (Fin n ⊕ Fin N)).support :=
    MvPolynomial.mem_support_iff.mpr hc
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hmem
  funext s
  have hs := congrArg (fun d => d (Sum.inr s)) hmem
  simpa [Poly.biIdx_inr] using hs

private theorem isHolomorphicInZ_of_isHolomorphic {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) : p.IsHolomorphicInZ := by
  intro α β γ δ hc
  have hB := hp (Sum.elim α γ) (Sum.elim β δ) hc
  funext j
  exact congrFun hB (Sum.inl j)

open Classical in
private noncomputable def zeroZPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin N) :=
  ∑ d ∈ p.support,
    if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
      MvPolynomial.C (p.coeff d) *
        Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
    else 0

private theorem zcoeff_zeroZPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (zeroZPoly p) γ δ = Poly.zcoeffParam p 0 0 γ δ := by
  classical
  unfold zeroZPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
        MvPolynomial.C (p.coeff d) *
          Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
      else 0).coeff (Poly.biIdx γ δ) =
        if d = Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ) then p.coeff d else 0 := by
    intro d
    have hd_iff : (d = Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim (0 : Fin n → ℕ) δ)) ↔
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
  by_cases hmem : Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ) ∈ p.support
  · simp [hmem, Poly.zcoeffParam, Poly.zcoeff]
  · simp only [hmem, ↓reduceIte, Poly.zcoeffParam, Poly.zcoeff]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private theorem toFn_zeroZPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.toFn (zeroZPoly p) θ = Poly.toFnParam p (0, θ) := by
  classical
  have hlhs : Poly.toFn (zeroZPoly p) θ =
      ∑ d ∈ p.support,
        if (fun j => d (Sum.inl (Sum.inl j))) = 0 ∧ (fun j => d (Sum.inr (Sum.inl j))) = 0 then
          p.coeff d * ((∏ l, θ l ^ d (Sum.inl (Sum.inr l))) *
            (∏ l, conj (θ l) ^ d (Sum.inr (Sum.inr l))))
        else 0 := by
    unfold zeroZPoly Poly.toFn Poly.zeval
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
  conv_rhs => rw [p.as_sum]
  unfold Poly.toFnParam Poly.zeval
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let α' : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β' : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ' : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ' : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hd_idx : d = Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hd : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * Poly.zmonoParam α' β' γ' δ' := by
    rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
  rw [hd]
  change (if α' = 0 ∧ β' = 0 then
      p.coeff d * ((∏ l, θ l ^ γ' l) * (∏ l, conj (θ l) ^ δ' l)) else 0) =
    Poly.toFnParam (MvPolynomial.C (p.coeff d) * Poly.zmonoParam α' β' γ' δ') (0, θ)
  rw [Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_zmonoParam]
  by_cases hab : α' = 0 ∧ β' = 0
  · obtain ⟨hα, hβ⟩ := hab
    simp only [hα, hβ, and_self, ↓reduceIte, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      mul_one, one_mul]
  · simp only [eq_false hab, ↓reduceIte]
    by_cases hα : α' = 0
    · have hβ : β' ≠ 0 := fun h => hab ⟨hα, h⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
      have hp0 : (∏ i : Fin n, conj ((0 : Cn n) i) ^ β' i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [zero_pow hj]
      rw [hp0]
      ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
      have hp0 : (∏ i : Fin n, ((0 : Cn n) i) ^ α' i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [zero_pow hj]
      rw [hp0]
      ring

private theorem zcoeffParam_zero_zero_of_toFnParam_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp0 : ∀ θ : Cn N, Poly.toFnParam p (0, θ) = 0) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam p 0 0 γ δ = 0 := by
  have hfn : Poly.toFn (zeroZPoly p) = 0 := by
    funext θ
    rw [toFn_zeroZPoly, hp0 θ]
    rfl
  have hpz : zeroZPoly p = 0 := Poly.toFn_eq_zero_iff.mp hfn
  rw [← zcoeff_zeroZPoly, hpz, Poly.zcoeff_zero]

private def HasVarFrom {σ : Type*} (K : Set σ) (p : MvPolynomial σ ℂ) : Prop :=
  ∀ d ∈ p.support, ∃ s ∈ K, d s ≠ 0

private theorem hasVarFrom_zero {σ : Type*} (K : Set σ) :
    HasVarFrom K (0 : MvPolynomial σ ℂ) := by
  intro d hd
  simp at hd

private theorem HasVarFrom.mono {σ : Type*} {K L : Set σ} (hKL : K ⊆ L)
    {p : MvPolynomial σ ℂ} (hp : HasVarFrom K p) : HasVarFrom L p := by
  intro d hd
  obtain ⟨s, hsK, hs⟩ := hp d hd
  exact ⟨s, hKL hsK, hs⟩

private theorem HasVarFrom.add {σ : Type*} {K : Set σ} {p q : MvPolynomial σ ℂ}
    (hp : HasVarFrom K p) (hq : HasVarFrom K q) : HasVarFrom K (p + q) := by
  intro d hd
  simp only [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hp0 : p.coeff d = 0
  · exact hq d (MvPolynomial.mem_support_iff.mpr (by rwa [hp0, zero_add] at hd))
  · exact hp d (MvPolynomial.mem_support_iff.mpr hp0)

private theorem hasVarFrom_finset_sum {σ ι : Type*} (s : Finset ι) (K : Set σ)
    (g : ι → MvPolynomial σ ℂ) (hg : ∀ a ∈ s, HasVarFrom K (g a)) :
    HasVarFrom K (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hasVarFrom_zero K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem HasVarFrom.mul_right {σ : Type*} {K : Set σ} {p : MvPolynomial σ ℂ}
    (hp : HasVarFrom K p) (q : MvPolynomial σ ℂ) : HasVarFrom K (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ : d₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  obtain ⟨s, hsK, hs_ne⟩ := hp d₁ hd₁
  refine ⟨s, hsK, ?_⟩
  rw [← hsum, Finsupp.add_apply]
  omega

private theorem HasVarFrom.mul_left {σ : Type*} {K : Set σ} {q : MvPolynomial σ ℂ}
    (p : MvPolynomial σ ℂ) (hq : HasVarFrom K q) : HasVarFrom K (p * q) := by
  rw [mul_comm]
  exact hq.mul_right p

private theorem HasVarFrom.pow {σ : Type*} {K : Set σ} {p : MvPolynomial σ ℂ}
    (hp : HasVarFrom K p) {k : ℕ} (hk : k ≠ 0) : HasVarFrom K (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ]
  exact hp.mul_left (p ^ m)

private theorem hasVarFrom_finset_prod {σ ι : Type*} {s : Finset ι} {K : Set σ}
    {g : ι → MvPolynomial σ ℂ} {a : ι} (ha : a ∈ s) (hga : HasVarFrom K (g a)) :
    HasVarFrom K (∏ b ∈ s, g b) := by
  classical
  rw [← Finset.mul_prod_erase s g ha]
  exact hga.mul_right _

private theorem hasVarFrom_X {σ : Type*} {K : Set σ} {s : σ} (hs : s ∈ K) :
    HasVarFrom K (MvPolynomial.X s : MvPolynomial σ ℂ) := by
  classical
  intro d hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  exact ⟨s, hs, by simp⟩

private def zVars (n N : ℕ) : Set ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
  {s | ∃ j : Fin n, s = Sum.inl (Sum.inl j)}

private def zbarVars (n N : ℕ) : Set ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
  {s | ∃ j : Fin n, s = Sum.inr (Sum.inl j)}

private def holVars (n N : ℕ) : Set ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
  {s | ∃ x : Fin n ⊕ Fin N, s = Sum.inl x}

private def antiVars (n N : ℕ) : Set ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
  {s | ∃ x : Fin n ⊕ Fin N, s = Sum.inr x}

private theorem hasVarFrom_zVars_of_holInZ_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hhol : p.IsHolomorphicInZ) (hp0 : ∀ θ : Cn N, Poly.toFnParam p (0, θ) = 0) :
    HasVarFrom (zVars n N) p := by
  intro d hd
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  have hβ : β = 0 := hhol α β γ δ hc
  have hα : α ≠ 0 := by
    intro hα0
    rw [hα0, hβ] at hc
    exact hc (zcoeffParam_zero_zero_of_toFnParam_zero hp0 γ δ)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
  exact ⟨Sum.inl (Sum.inl j), ⟨j, rfl⟩, hj⟩

private theorem hasVarFrom_zbarVars_conjPoly {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasVarFrom (zVars n N) p) : HasVarFrom (zbarVars n N) (Poly.conjPoly p) := by
  intro d hd
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hc : Poly.zcoeffParam (Poly.conjPoly p) α β γ δ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  have hc' : Poly.zcoeffParam p β α δ γ ≠ 0 := by
    intro h0
    apply hc
    rw [Poly.zcoeffParam, Poly.zcoeff_conjPoly]
    change conj (Poly.zcoeffParam p β α δ γ) = 0
    simp [h0]
  have hd' : Poly.biIdx (Sum.elim β δ) (Sum.elim α γ) ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr hc'
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hp _ hd'
  exact ⟨Sum.inr (Sum.inl j), ⟨j, rfl⟩, hj⟩

private theorem isZMixedParam_of_hasVarFrom {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hz : HasVarFrom (zVars n N) p) (hzb : HasVarFrom (zbarVars n N) p) :
    IsZMixedParam p := by
  intro α β γ δ hc
  have hd : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr hc
  obtain ⟨_, ⟨i₁, rfl⟩, hi₁⟩ := hz _ hd
  obtain ⟨_, ⟨i₂, rfl⟩, hi₂⟩ := hzb _ hd
  refine ⟨?_, ?_⟩
  · intro hα
    exact hi₁ (congrFun hα i₁)
  · intro hβ
    exact hi₂ (congrFun hβ i₂)

private theorem withoutPureTerms_of_hasVarFrom {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hh : HasVarFrom (holVars n N) p) (ha : HasVarFrom (antiVars n N) p) :
    WithoutPureTerms p := by
  intro A B hc
  have hd : Poly.biIdx A B ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hh _ hd
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := ha _ hd
  rintro (⟨hB, _⟩ | ⟨hA, _⟩)
  · exact hy (congrFun hB y)
  · exact hx (congrFun hA x)

private theorem withoutPureTerms_C_param {n N : ℕ} (c : ℂ) :
    WithoutPureTerms (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  intro A B hc
  rw [Poly.zcoeff_C] at hc
  by_cases h0 : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rintro (⟨_, hA⟩ | ⟨_, hB⟩) <;> exact absurd rfl ‹_›
  · simp [h0] at hc

/-- [c84:aux:W2-subst] Full and partial polynomial substitution `(w, θ) ↦ f(F(w, θ), θ)` preserves
`ℋ(t; Λ*)`, `z`-mixedness under `z`-holomorphic `F` vanishing at `w = 0`, and absence of pure
terms under jointly holomorphic `F` vanishing at `w = 0`. -/
theorem subst {n N : ℕ} (Ls : ParamWeight n) {t : ℝ} {f : Poly (Fin n ⊕ Fin N)}
    (hf : f ∈ Ls.hclass N t) :
    let substPoly : (Fin n → Poly (Fin n ⊕ Fin N)) → Poly (Fin n ⊕ Fin N) := fun F =>
      MvPolynomial.aeval
        (Sum.elim
          (Sum.elim F (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
          (Sum.elim (fun i => Poly.conjPoly (F i))
            (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
        f
    (∀ F : Fin n → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin n, F i ∈ Ls.hclass N (Ls.recip i)) →
      (∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (substPoly F) (w, θ) =
          Poly.toFnParam f (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ)) ∧
      substPoly F ∈ Ls.hclass N t ∧
      ((∀ i : Fin n, (F i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (F i) (0, θ) = 0) →
        (IsZMixedParam f → IsZMixedParam (substPoly F)) ∧
        ((∀ i : Fin n, (F i).IsHolomorphic) →
          WithoutPureTerms f → WithoutPureTerms (substPoly F)))) ∧
    (∀ (S : Set (Fin n)) [DecidablePred (· ∈ S)] (G : Fin n → Poly (Fin n ⊕ Fin N)),
      let F : Fin n → Poly (Fin n ⊕ Fin N) :=
        fun i => if i ∈ S then G i else Poly.zParam i
      (∀ i ∈ S, G i ∈ Ls.hclass N (Ls.recip i)) →
      (∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (substPoly F) (w, θ) =
          Poly.toFnParam f
            (Cn.mk (fun i => if i ∈ S then Poly.toFnParam (G i) (w, θ) else w i), θ)) ∧
      substPoly F ∈ Ls.hclass N t ∧
      ((∀ i ∈ S, (G i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (G i) (0, θ) = 0) →
        (IsZMixedParam f → IsZMixedParam (substPoly F)) ∧
        ((∀ i ∈ S, (G i).IsHolomorphic) →
          WithoutPureTerms f → WithoutPureTerms (substPoly F)))) := by
  intro substPoly
  -- Step 1: Pointwise evaluation identity and membership substPoly F ∈ ℋ(t; Λ*).
  have step1 : ∀ F : Fin n → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin n, F i ∈ Ls.hclass N (Ls.recip i)) →
      (∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (substPoly F) (w, θ) =
          Poly.toFnParam f (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ)) ∧
      substPoly F ∈ Ls.hclass N t := by
    intro F hF
    refine ⟨toFnParam_aeval_substVar F f, ?_⟩
    classical
    let w : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → ℝ :=
      Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps)
    have hvar : ∀ s : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N),
        MvPolynomial.IsWeightedHomogeneous w (substVar F s) (w s) := by
      intro s
      rcases s with (i | l) | (i | l)
      · exact hF i
      · exact theta_mem_hclass Ls l
      · exact (monomialCalculus Ls (F i) 0 (Ls.recip i) 0).2.1 (hF i)
      · exact thetabar_mem_hclass Ls l
    change MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.aeval (substVar F) f) t
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine MvPolynomial.IsWeightedHomogeneous.sum f.support _ t fun d hd => ?_
    have hd_wt : Finsupp.weight w d = t := hf (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hprod : MvPolynomial.IsWeightedHomogeneous w
        (∏ s ∈ d.support, (substVar F s) ^ d s) (∑ s ∈ d.support, d s • w s) :=
      MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (substVar F s) ^ d s) (fun s => d s • w s)
        fun s _ => (hvar s).pow (d s)
    have hsum_eq : (∑ s ∈ d.support, d s • w s) = t := by
      rw [← hd_wt]
      rfl
    rw [hsum_eq] at hprod
    exact hprod.C_mul (f.coeff d)
  -- Step 2: Preservation of z-mixedness when F is holomorphic in z and vanishes at w = 0.
  have step2 : ∀ F : Fin n → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin n, (F i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (F i) (0, θ) = 0) →
      IsZMixedParam f → IsZMixedParam (substPoly F) := by
    intro F hF0 hf_mix
    classical
    have hFz : ∀ i : Fin n, HasVarFrom (zVars n N) (F i) :=
      fun i => hasVarFrom_zVars_of_holInZ_zero (hF0 i).1 (hF0 i).2
    have hFzb : ∀ i : Fin n, HasVarFrom (zbarVars n N) (Poly.conjPoly (F i)) :=
      fun i => hasVarFrom_zbarVars_conjPoly (hFz i)
    change IsZMixedParam (MvPolynomial.aeval (substVar F) f)
    rw [f.as_sum, map_sum]
    refine isZMixedParam_of_hasVarFrom ?_ ?_
    · refine hasVarFrom_finset_sum f.support (zVars n N) _ fun d hd => ?_
      let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
      let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
      let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
      let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
      have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
        ext s; rcases s with (j | l) | (j | l) <;> rfl
      have hc : Poly.zcoeffParam f α β γ δ ≠ 0 := by
        rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
        exact MvPolynomial.mem_support_iff.mp hd
      obtain ⟨hα, _⟩ := hf_mix α β γ δ hc
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hα
      have hs₁ : Sum.inl (Sum.inl i₁) ∈ d.support := Finsupp.mem_support_iff.mpr hi₁
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      refine HasVarFrom.mul_left _ (hasVarFrom_finset_prod hs₁ ?_)
      exact (hFz i₁).pow hi₁
    · refine hasVarFrom_finset_sum f.support (zbarVars n N) _ fun d hd => ?_
      let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
      let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
      let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
      let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
      have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
        ext s; rcases s with (j | l) | (j | l) <;> rfl
      have hc : Poly.zcoeffParam f α β γ δ ≠ 0 := by
        rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
        exact MvPolynomial.mem_support_iff.mp hd
      obtain ⟨_, hβ⟩ := hf_mix α β γ δ hc
      obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hβ
      have hs₂ : Sum.inr (Sum.inl i₂) ∈ d.support := Finsupp.mem_support_iff.mpr hi₂
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      refine HasVarFrom.mul_left _ (hasVarFrom_finset_prod hs₂ ?_)
      exact (hFzb i₂).pow hi₂
  -- Step 3: Preservation of absence of pure terms when F is jointly holomorphic and vanishes at w = 0.
  have step3 : ∀ F : Fin n → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin n, (F i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (F i) (0, θ) = 0) →
      (∀ i : Fin n, (F i).IsHolomorphic) →
      WithoutPureTerms f → WithoutPureTerms (substPoly F) := by
    intro F hF0 hFhol hf_np
    classical
    have hFz : ∀ i : Fin n, HasVarFrom (zVars n N) (F i) :=
      fun i => hasVarFrom_zVars_of_holInZ_zero (isHolomorphicInZ_of_isHolomorphic (hFhol i)) (hF0 i).2
    have hFhol_var : ∀ x : Fin n ⊕ Fin N, HasVarFrom (holVars n N) (substVar F (Sum.inl x)) := by
      intro x
      rcases x with i | l
      · refine HasVarFrom.mono ?_ (hFz i)
        rintro _ ⟨j, rfl⟩
        exact ⟨Sum.inl j, rfl⟩
      · exact hasVarFrom_X ⟨Sum.inr l, rfl⟩
    have hFanti_var : ∀ y : Fin n ⊕ Fin N, HasVarFrom (antiVars n N) (substVar F (Sum.inr y)) := by
      intro y
      rcases y with i | l
      · refine HasVarFrom.mono ?_ (hasVarFrom_zbarVars_conjPoly (hFz i))
        rintro _ ⟨j, rfl⟩
        exact ⟨Sum.inl j, rfl⟩
      · exact hasVarFrom_X ⟨Sum.inr l, rfl⟩
    have hsum_np : ∀ (s : Finset (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ)),
        (∀ d ∈ s, WithoutPureTerms
          (MvPolynomial.aeval (substVar F) (MvPolynomial.monomial d (f.coeff d)))) →
        WithoutPureTerms
          (∑ d ∈ s, MvPolynomial.aeval (substVar F) (MvPolynomial.monomial d (f.coeff d))) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ← MvPolynomial.C_0]
        exact withoutPureTerms_C_param 0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
    change WithoutPureTerms (MvPolynomial.aeval (substVar F) f)
    rw [f.as_sum, map_sum]
    refine hsum_np f.support fun d hd => ?_
    by_cases hd0 : d = 0
    · subst hd0
      rw [MvPolynomial.monomial_zero', MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact withoutPureTerms_C_param (f.coeff 0)
    · let A : Fin n ⊕ Fin N → ℕ := fun x => d (Sum.inl x)
      let B : Fin n ⊕ Fin N → ℕ := fun y => d (Sum.inr y)
      have hbi : Poly.biIdx A B = d := Poly.biIdx_surj d
      have hc : Poly.zcoeff f A B ≠ 0 := by
        rw [Poly.zcoeff, hbi]
        exact MvPolynomial.mem_support_iff.mp hd
      have hnotPure : ¬ IsPureIdx A B := hf_np A B hc
      have hAB_ne : ¬ (A = 0 ∧ B = 0) := by
        rintro ⟨hA0, hB0⟩
        apply hd0
        rw [← hbi, hA0, hB0]
        exact Poly.biIdx_zero
      have hA_ne : A ≠ 0 := by
        intro hA0
        have hB_ne : B ≠ 0 := fun hB0 => hAB_ne ⟨hA0, hB0⟩
        exact hnotPure (Or.inr ⟨hA0, hB_ne⟩)
      have hB_ne : B ≠ 0 := by
        intro hB0
        exact hnotPure (Or.inl ⟨hB0, hA_ne⟩)
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hA_ne
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hB_ne
      have hsx : Sum.inl x ∈ d.support := Finsupp.mem_support_iff.mpr hx
      have hsy : Sum.inr y ∈ d.support := Finsupp.mem_support_iff.mpr hy
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      refine withoutPureTerms_of_hasVarFrom ?_ ?_
      · exact HasVarFrom.mul_left _ (hasVarFrom_finset_prod hsx ((hFhol_var x).pow hx))
      · exact HasVarFrom.mul_left _ (hasVarFrom_finset_prod hsy ((hFanti_var y).pow hy))
  have hfull : ∀ F : Fin n → Poly (Fin n ⊕ Fin N),
      (∀ i : Fin n, F i ∈ Ls.hclass N (Ls.recip i)) →
      (∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (substPoly F) (w, θ) =
          Poly.toFnParam f (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ)) ∧
      substPoly F ∈ Ls.hclass N t ∧
      ((∀ i : Fin n, (F i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (F i) (0, θ) = 0) →
        (IsZMixedParam f → IsZMixedParam (substPoly F)) ∧
        ((∀ i : Fin n, (F i).IsHolomorphic) →
          WithoutPureTerms f → WithoutPureTerms (substPoly F))) := by
    intro F hF
    obtain ⟨heval, hmem⟩ := step1 F hF
    exact ⟨heval, hmem, fun hF0 => ⟨step2 F hF0, step3 F hF0⟩⟩
  -- Step 4: Partial substitution via F_i = zParam i for kept coordinates i ∉ S.
  have step4 : ∀ (S : Set (Fin n)) [DecidablePred (· ∈ S)] (G : Fin n → Poly (Fin n ⊕ Fin N)),
      let F : Fin n → Poly (Fin n ⊕ Fin N) :=
        fun i => if i ∈ S then G i else Poly.zParam i
      (∀ i ∈ S, G i ∈ Ls.hclass N (Ls.recip i)) →
      (∀ (w : Cn n) (θ : Cn N),
        Poly.toFnParam (substPoly F) (w, θ) =
          Poly.toFnParam f
            (Cn.mk (fun i => if i ∈ S then Poly.toFnParam (G i) (w, θ) else w i), θ)) ∧
      substPoly F ∈ Ls.hclass N t ∧
      ((∀ i ∈ S, (G i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (G i) (0, θ) = 0) →
        (IsZMixedParam f → IsZMixedParam (substPoly F)) ∧
        ((∀ i ∈ S, (G i).IsHolomorphic) →
          WithoutPureTerms f → WithoutPureTerms (substPoly F))) := by
    intro S _ G F hG
    have hF : ∀ i : Fin n, F i ∈ Ls.hclass N (Ls.recip i) := by
      intro i
      dsimp only [F]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact hG i hi
      · simp only [hi, ↓reduceIte]
        exact zParam_mem_hclass Ls i
    obtain ⟨heval, hmem, hrest⟩ := hfull F hF
    refine ⟨fun w θ => ?_, hmem, fun hG0 => ?_⟩
    · rw [heval w θ]
      congr 2
      apply Cn.ext
      intro i
      simp only [F]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte, Poly.toFnParam_zParam]
    · have hF0 : ∀ i : Fin n, (F i).IsHolomorphicInZ ∧ ∀ θ : Cn N, Poly.toFnParam (F i) (0, θ) = 0 := by
        intro i
        dsimp only [F]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          exact hG0 i hi
        · simp only [hi, ↓reduceIte]
          exact ⟨isHolomorphicInZ_of_isHolomorphic (isHolomorphic_zParam i),
            fun θ => by simp [Poly.toFnParam_zParam]⟩
      obtain ⟨hmix, hnp⟩ := hrest hF0
      refine ⟨hmix, fun hGhol => hnp fun i => ?_⟩
      dsimp only [F]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact hGhol i hi
      · simp only [hi, ↓reduceIte]
        exact isHolomorphic_zParam i
  exact ⟨hfull, step4⟩


end Catlin.C84.W2

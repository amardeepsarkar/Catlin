import Mathlib
import Catlin.C84.W2b.Levels
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1b.Prop36
import Catlin.C84.W2a.HomListTransfer
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.Prop67
import Catlin.C84.W2a.SliceNormalized
import Catlin.C84.W2a.Unitriangular
import Catlin.C84.W2b.BaseQuadratic
import Catlin.C84.W2b.Jinterval
import Catlin.C84.W2b.Lem91
import Catlin.C84.W2b.NFsources
import Catlin.C84.W2b.TruncFamily
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem zcoeff_z_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z k) α β = if α = Pi.single k 1 ∧ β = 0 then 1 else 0 := by
  have h : (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
    apply Poly.toFn_injective
    funext z
    simp only [Poly.toFn, Poly.zeval_z, Poly.zeval_mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [h, Poly.zcoeff_zmono]
  simp [eq_comm]

private noncomputable def restrictHeadParam {n N : ℕ} (η : ℕ) :
    Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.aeval
    (Sum.elim
      (Sum.elim (fun j : Fin n => if j.val < η then Poly.zParam j else 0) Poly.theta)
      (Sum.elim (fun j : Fin n => if j.val < η then Poly.zbarParam j else 0) Poly.thetabar))

private theorem toFnParam_restrictHeadParam {n N : ℕ} (η : ℕ) (P : Poly (Fin n ⊕ Fin N))
    (w : Cn n) (θ : Cn N) :
    Poly.toFnParam (restrictHeadParam η P) (w, θ) = Poly.toFnParam P (zHead η w, θ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictHeadParam, Poly.toFnParam]
  | add p q hp hq =>
    simp only [map_add, Poly.toFnParam, Poly.zeval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p s hp =>
    rw [map_mul]
    simp only [Poly.toFnParam, Poly.zeval_mul] at hp ⊢
    rw [hp]
    congr 1
    rcases s with (j | l) | (j | l)
    · by_cases hj : j.val < η <;>
        simp [restrictHeadParam, Poly.zParam, Poly.z, Poly.zeval, hj]
    · simp [restrictHeadParam, Poly.theta, Poly.z, Poly.zeval]
    · by_cases hj : j.val < η <;>
        simp [restrictHeadParam, Poly.zbarParam, Poly.zbar, Poly.zeval, hj]
    · simp [restrictHeadParam, Poly.thetabar, Poly.zbar, Poly.zeval]

private theorem restrictHeadParam_zmonoParam {n N : ℕ} (η : ℕ)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    restrictHeadParam η (Poly.zmonoParam α β γ δ) =
      if (∀ i : Fin n, η ≤ i.val → α i = 0 ∧ β i = 0) then
        Poly.zmonoParam α β γ δ
      else 0 := by
  classical
  let d := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  change (MvPolynomial.aeval _) (MvPolynomial.monomial d (1 : ℂ)) = _
  dsimp only [d]
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl, Sum.elim_inr]
  split_ifs with hhead
  · have h1 : (∏ j : Fin n, (if j.val < η then (Poly.zParam j : Poly (Fin n ⊕ Fin N)) else 0) ^ α j) =
        ∏ j : Fin n, (Poly.zParam j : Poly (Fin n ⊕ Fin N)) ^ α j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.val < η
      · simp [hj]
      · simp [hj, (hhead j (not_lt.mp hj)).1]
    have h2 : (∏ j : Fin n, (if j.val < η then (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) else 0) ^ β j) =
        ∏ j : Fin n, (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) ^ β j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.val < η
      · simp [hj]
      · simp [hj, (hhead j (not_lt.mp hj)).2]
    rw [h1, h2]
    apply Poly.toFnParam_injective
    funext ⟨w, θ⟩
    simp only [Poly.toFnParam, Poly.zeval, Poly.zmonoParam, Poly.zmono, Poly.zParam, Poly.zbarParam,
      Poly.theta, Poly.thetabar, Poly.z, Poly.zbar, map_mul, map_prod, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_monomial, one_mul]
    rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_sum_type]
    simp only [Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl, Sum.elim_inr]
  · push Not at hhead
    obtain ⟨i₀, hi₀_ge, hi₀_ne⟩ := hhead
    have hi₀_nlt : ¬ i₀.val < η := not_lt.mpr hi₀_ge
    by_cases hα : α i₀ = 0
    · have hβ : β i₀ ≠ 0 := hi₀_ne hα
      have hp2 : (∏ j : Fin n, (if j.val < η then (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) else 0) ^ β j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀_nlt, zero_pow hβ])
      rw [hp2, zero_mul, mul_zero]
    · have hp1 : (∏ j : Fin n, (if j.val < η then (Poly.zParam j : Poly (Fin n ⊕ Fin N)) else 0) ^ α j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀_nlt, zero_pow hα])
      rw [hp1, zero_mul, zero_mul]

private theorem zcoeffParam_eq_zero_of_toFnParam_zHead {n N : ℕ} (η : ℕ)
    {P : Poly (Fin n ⊕ Fin N)}
    (hz : ∀ (w : Cn n) (θ : Cn N), Poly.toFnParam P (w, θ) = Poly.toFnParam P (zHead η w, θ))
    {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hc : Poly.zcoeffParam P α β γ δ ≠ 0) :
    ∀ i : Fin n, η ≤ i.val → α i = 0 ∧ β i = 0 := by
  have hfn : Poly.toFnParam (restrictHeadParam η P) = Poly.toFnParam P := by
    funext ⟨w, θ⟩
    rw [toFnParam_restrictHeadParam, ← hz w θ]
  have hP_eq : restrictHeadParam η P = P := Poly.toFnParam_injective hfn
  have hcoeff_eq : Poly.zcoeffParam (restrictHeadParam η P) α β γ δ = Poly.zcoeffParam P α β γ δ := by
    rw [hP_eq]
  have hspec : ∀ Q : Poly (Fin n ⊕ Fin N),
      Poly.zcoeffParam (restrictHeadParam η Q) α β γ δ =
        if (∀ i : Fin n, η ≤ i.val → α i = 0 ∧ β i = 0) then
          Poly.zcoeffParam Q α β γ δ
        else 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d c =>
      let α' : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
      let β' : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
      let γ' : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
      let δ' : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
      have hd : MvPolynomial.monomial d c = MvPolynomial.C c * Poly.zmonoParam α' β' γ' δ' := by
        have hbi : Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') = d := by
          ext s; rcases s with (j | l) | (j | l) <;> rfl
        rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, hbi]
      have hC : restrictHeadParam η (MvPolynomial.C c) = (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) :=
        MvPolynomial.aeval_C _ c
      rw [hd, map_mul, hC, restrictHeadParam_zmonoParam]
      split_ifs with hhead' hhead1 hhead2
      · rfl
      · change Poly.zcoeffParam ((MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) *
            Poly.zmonoParam α' β' γ' δ') α β γ δ = 0
        rw [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_C_mul]
        change c * Poly.zcoeffParam (Poly.zmonoParam α' β' γ' δ') α β γ δ = 0
        rw [Poly.zcoeffParam_zmonoParam]
        split_ifs with heq
        · exfalso; apply hhead1; intro i hi
          rw [← heq.1, ← heq.2.1]; exact hhead' i hi
        · ring
      · change Poly.zcoeffParam ((MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) * 0) α β γ δ =
            Poly.zcoeffParam (MvPolynomial.C c * Poly.zmonoParam α' β' γ' δ') α β γ δ
        rw [mul_zero, Poly.zcoeffParam, Poly.zcoeff, AddMonoidAlgebra.coeff_zero]
        symm
        rw [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_C_mul]
        change c * Poly.zcoeffParam (Poly.zmonoParam α' β' γ' δ') α β γ δ = 0
        rw [Poly.zcoeffParam_zmonoParam]
        split_ifs with heq
        · exfalso; apply hhead'; intro i hi
          rw [heq.1, heq.2.1]; exact hhead2 i hi
        · ring
      · simp [Poly.zcoeffParam, Poly.zcoeff]
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add]
      change Poly.zcoeffParam (restrictHeadParam η q₁) α β γ δ +
          Poly.zcoeffParam (restrictHeadParam η q₂) α β γ δ = _
      rw [hq₁, hq₂]
      split_ifs <;> simp [Poly.zcoeffParam, Poly.zcoeff]
  rw [hspec P] at hcoeff_eq
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hcoeff_eq
  exact hc hcoeff_eq.symm

private theorem isHolomorphic_add {ι : Type*} [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  intro A B hc
  have hadd : Poly.zcoeff (p + q) A B = Poly.zcoeff p A B + Poly.zcoeff q A B := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p A B = 0
  · exact hq A B fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp A B h1

private theorem isHolomorphic_smul {ι : Type*} [Finite ι] (c : ℂ) {p : Poly ι}
    (hp : p.IsHolomorphic) : (c • p).IsHolomorphic := by
  intro A B hc
  apply hp A B
  intro h0
  apply hc
  simpa [Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

private theorem isHolomorphic_sub {ι : Type*} [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p - q).IsHolomorphic := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q]
  exact isHolomorphic_add hp (isHolomorphic_smul (-1) hq)

private theorem isHolomorphic_mul {ι : Type*} [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p * q).IsHolomorphic := by
  classical
  intro A B hc
  simp only [Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hd1 : p.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have hd2 : q.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  let A₁ := fun s => d₁ (Sum.inl s)
  let B₁ := fun s => d₁ (Sum.inr s)
  let A₂ := fun s => d₂ (Sum.inl s)
  let B₂ := fun s => d₂ (Sum.inr s)
  have hb1 : B₁ = 0 := hp A₁ B₁ (by rwa [Poly.zcoeff, Poly.biIdx_surj])
  have hb2 : B₂ = 0 := hq A₂ B₂ (by rwa [Poly.zcoeff, Poly.biIdx_surj])
  have hsum : d₁ + d₂ = Poly.biIdx A B := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  ext s
  have hs := congrArg (fun d => d (Sum.inr s)) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inr] at hs
  have h1s : B₁ s = 0 := congrFun hb1 s
  have h2s : B₂ s = 0 := congrFun hb2 s
  change B₁ s + B₂ s = B s at hs
  rw [h1s, h2s, zero_add] at hs
  exact hs.symm

private theorem isHolomorphic_zero {ι : Type*} [Finite ι] : (0 : Poly ι).IsHolomorphic := by
  intro A B hc
  simp [Poly.zcoeff] at hc

private theorem isHolomorphic_one {ι : Type*} [Finite ι] : (1 : Poly ι).IsHolomorphic := by
  classical
  intro A B hc
  simp only [Poly.zcoeff, MvPolynomial.coeff_one] at hc
  split_ifs at hc with h0
  · ext s
    have hs := congrArg (fun d => d (Sum.inr s)) h0
    simpa [Poly.biIdx_inr] using hs.symm
  · exact absurd rfl hc

private theorem isHolomorphic_zParam {n N : ℕ} (j : Fin n) :
    (Poly.zParam j : Poly (Fin n ⊕ Fin N)).IsHolomorphic := by
  classical
  intro A B hc
  have hX : (Poly.zParam j : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using (MvPolynomial.X_pow_eq_monomial :
      (MvPolynomial.X (Sum.inl (Sum.inl j)) : Poly (Fin n ⊕ Fin N)) ^ 1 = _)
  rw [hX, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with heq
  · ext s
    have hs := congrArg (fun d => d (Sum.inr s)) heq
    simpa [Poly.biIdx_inr] using hs.symm
  · exact absurd rfl hc

private theorem isHolomorphic_theta {n N : ℕ} (l : Fin N) :
    (Poly.theta (n := n) l : Poly (Fin n ⊕ Fin N)).IsHolomorphic := by
  classical
  intro A B hc
  have hX : (Poly.theta (n := n) l : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inr l)) 1) (1 : ℂ) := by
    simpa [Poly.theta, Poly.z] using (MvPolynomial.X_pow_eq_monomial :
      (MvPolynomial.X (Sum.inl (Sum.inr l)) : Poly (Fin n ⊕ Fin N)) ^ 1 = _)
  rw [hX, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with heq
  · ext s
    have hs := congrArg (fun d => d (Sum.inr s)) heq
    simpa [Poly.biIdx_inr] using hs.symm
  · exact absurd rfl hc

private theorem dependsOnZParam_mul {n N : ℕ} {S : Set (Fin n)}
    {p q : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParam S p) (hq : DependsOnZParam S q) :
    DependsOnZParam S (p * q) := by
  classical
  intro α β γ δ hc i hi
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hd1 : p.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have hd2 : q.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  let α₁ : Fin n → ℕ := fun j => d₁ (Sum.inl (Sum.inl j))
  let β₁ : Fin n → ℕ := fun j => d₁ (Sum.inr (Sum.inl j))
  let γ₁ : Fin N → ℕ := fun l => d₁ (Sum.inl (Sum.inr l))
  let δ₁ : Fin N → ℕ := fun l => d₁ (Sum.inr (Sum.inr l))
  let α₂ : Fin n → ℕ := fun j => d₂ (Sum.inl (Sum.inl j))
  let β₂ : Fin n → ℕ := fun j => d₂ (Sum.inr (Sum.inl j))
  let γ₂ : Fin N → ℕ := fun l => d₂ (Sum.inl (Sum.inr l))
  let δ₂ : Fin N → ℕ := fun l => d₂ (Sum.inr (Sum.inr l))
  have hb1 : Poly.biIdx (Sum.elim α₁ γ₁) (Sum.elim β₁ δ₁) = d₁ := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hb2 : Poly.biIdx (Sum.elim α₂ γ₂) (Sum.elim β₂ δ₂) = d₂ := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have h1 := hp α₁ β₁ γ₁ δ₁ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb1]) i hi
  have h2 := hq α₂ β₂ γ₂ δ₂ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb2]) i hi
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  have hα := congrArg (fun d => d (Sum.inl (Sum.inl i))) hsum
  have hβ := congrArg (fun d => d (Sum.inr (Sum.inl i))) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl] at hα hβ
  exact ⟨by change α₁ i + α₂ i = α i at hα; rw [h1.1, h2.1] at hα; exact hα.symm,
    by change β₁ i + β₂ i = β i at hβ; rw [h1.2, h2.2] at hβ; exact hβ.symm⟩

private theorem dependsOnZParam_smul {n N : ℕ} {S : Set (Fin n)} (c : ℂ)
    {p : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParam S p) : DependsOnZParam S (c • p) := by
  intro α β γ δ hc i hi
  apply hp α β γ δ _ i hi
  intro h0
  apply hc
  simpa [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

private theorem dependsOnZParam_C {n N : ℕ} (S : Set (Fin n)) (c : ℂ) :
    DependsOnZParam S (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc i _
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_C] at hc
  split_ifs at hc with h0
  · exact ⟨by simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inl i))) h0.symm,
      by simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inl i))) h0.symm⟩
  · exact absurd rfl hc

private theorem dependsOnZParam_zParam {n N : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∈ S) :
    DependsOnZParam S (Poly.zParam j : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc i hi
  have hX : (Poly.zParam j : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using (MvPolynomial.X_pow_eq_monomial :
      (MvPolynomial.X (Sum.inl (Sum.inl j)) : Poly (Fin n ⊕ Fin N)) ^ 1 = _)
  rw [hX, Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with heq
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    have hα := congrArg (fun d => d (Sum.inl (Sum.inl i))) heq
    have hβ := congrArg (fun d => d (Sum.inr (Sum.inl i))) heq
    simp only [Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl] at hα hβ
    have hne1 : Sum.inl (Sum.inl j) ≠
        (Sum.inl (Sum.inl i) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
      fun h => hij (Sum.inl.inj (Sum.inl.inj h)).symm
    exact ⟨by simpa [hne1] using hα.symm, by simpa using hβ.symm⟩
  · exact absurd rfl hc

private theorem dependsOnZParam_theta {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    DependsOnZParam S (Poly.theta l : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc i _
  have hX : (Poly.theta (n := n) l : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inr l)) 1) (1 : ℂ) := by
    simpa [Poly.theta, Poly.z] using (MvPolynomial.X_pow_eq_monomial :
      (MvPolynomial.X (Sum.inl (Sum.inr l)) : Poly (Fin n ⊕ Fin N)) ^ 1 = _)
  rw [hX, Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with heq
  · have hα := congrArg (fun d => d (Sum.inl (Sum.inl i))) heq
    have hβ := congrArg (fun d => d (Sum.inr (Sum.inl i))) heq
    simp only [Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl] at hα hβ
    exact ⟨by simpa using hα.symm, by simpa using hβ.symm⟩
  · exact absurd rfl hc

private theorem substHolTail_props {n N : ℕ} {S : Set (Fin n)} [DecidablePred (· ∈ S)]
    {τ : Poly (Fin n ⊕ Fin N)} (hτ_hol : τ.IsHolomorphic) (hτ_dep : DependsOnZParam S τ)
    {F : Fin n → Poly (Fin n ⊕ Fin N)}
    (hF_hol : ∀ j ∈ S, (F j).IsHolomorphic)
    (hF_dep : ∀ j ∈ S, DependsOnZParam S (F j)) :
    let σ : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
      Sum.elim (Sum.elim (fun j => if j ∈ S then F j else 0) Poly.theta)
        (Sum.elim (fun _ => 0) Poly.thetabar)
    let P := MvPolynomial.aeval σ τ
    P.IsHolomorphic ∧
    DependsOnZParam S P ∧
    ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
      (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
      Poly.toFnParam P (w, θ) = Poly.toFnParam τ (projCoords S g, θ) := by
  classical
  intro σ P
  have hmon : ∀ (d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) (c : ℂ),
      c ≠ 0 →
      (∀ s, d s ≠ 0 → (∃ j, s = Sum.inl (Sum.inl j) ∧ j ∈ S) ∨ (∃ l, s = Sum.inl (Sum.inr l))) →
      let Q := MvPolynomial.aeval σ (MvPolynomial.monomial d c)
      Q.IsHolomorphic ∧
      DependsOnZParam S Q ∧
      ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
        (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
        Poly.toFnParam Q (w, θ) = Poly.toFnParam (MvPolynomial.monomial d c) (projCoords S g, θ) := by
    intro d c _ hsupp
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have hprod : ∀ T : Finset ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)),
        (∀ s ∈ T, d s ≠ 0 →
          (∃ j, s = Sum.inl (Sum.inl j) ∧ j ∈ S) ∨ (∃ l, s = Sum.inl (Sum.inr l))) →
        let R := ∏ s ∈ T, σ s ^ d s
        R.IsHolomorphic ∧
        DependsOnZParam S R ∧
        ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
          (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
          let evalAt : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → ℂ :=
            Sum.elim (Sum.elim (fun j => projCoords S g j) θ)
              (fun t => starRingEnd ℂ (Sum.elim (fun j => projCoords S g j) θ t))
          Poly.toFnParam R (w, θ) = ∏ s ∈ T, evalAt s ^ d s := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨isHolomorphic_one, dependsOnZParam_C S 1,
          fun _ _ _ _ => by simp [Poly.toFnParam, Poly.zeval]⟩
      | insert a T ha ih =>
        intro hT
        obtain ⟨hR_hol, hR_dep, hR_fn⟩ := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
        have ha_props : (σ a ^ d a).IsHolomorphic ∧ DependsOnZParam S (σ a ^ d a) ∧
            ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
              (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
              Poly.toFnParam (σ a ^ d a) (w, θ) =
                (Sum.elim (Sum.elim (fun j => projCoords S g j) θ)
                  (fun t => starRingEnd ℂ (Sum.elim (fun j => projCoords S g j) θ t)) a) ^ d a := by
          by_cases hda : d a = 0
          · rw [hda, pow_zero]
            exact ⟨isHolomorphic_one, dependsOnZParam_C S 1,
              fun _ _ _ _ => by simp [Poly.toFnParam, Poly.zeval]⟩
          · have ha_ok := hT a (Finset.mem_insert_self a T) hda
            have hσa : (σ a).IsHolomorphic ∧ DependsOnZParam S (σ a) ∧
                ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
                  (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
                  Poly.toFnParam (σ a) (w, θ) =
                    Sum.elim (Sum.elim (fun j => projCoords S g j) θ)
                      (fun t => starRingEnd ℂ (Sum.elim (fun j => projCoords S g j) θ t)) a := by
              rcases ha_ok with ⟨j, rfl, hjS⟩ | ⟨l, rfl⟩
              · refine ⟨?_, ?_, fun g w θ hg => ?_⟩
                · dsimp only [σ]; simp only [Sum.elim_inl, hjS, ↓reduceIte]; exact hF_hol j hjS
                · dsimp only [σ]; simp only [Sum.elim_inl, hjS, ↓reduceIte]; exact hF_dep j hjS
                · simp only [σ, Sum.elim_inl, hjS, ↓reduceIte, projCoords_apply, hg j hjS]
              · refine ⟨isHolomorphic_theta l, dependsOnZParam_theta S l, fun _ _ _ _ => ?_⟩
                simp [σ, Poly.toFnParam, Poly.zeval, Poly.theta, Poly.z]
            refine ⟨?_, ?_, fun g w θ hg => ?_⟩
            · clear hR_hol hR_dep hR_fn
              induction d a with
              | zero => simp [isHolomorphic_one]
              | succ m ihm => rw [pow_succ]; exact isHolomorphic_mul ihm hσa.1
            · clear hR_hol hR_dep hR_fn
              induction d a with
              | zero => exact dependsOnZParam_C S 1
              | succ m ihm => rw [pow_succ]; exact dependsOnZParam_mul ihm hσa.2.1
            · rw [Poly.toFnParam, Poly.zeval, MvPolynomial.eval_pow, ← Poly.zeval, ← Poly.toFnParam,
                hσa.2.2 g w θ hg]
        rw [Finset.prod_insert ha]
        refine ⟨isHolomorphic_mul ha_props.1 hR_hol, dependsOnZParam_mul ha_props.2.1 hR_dep,
          fun g w θ hg => ?_⟩
        rw [Poly.toFnParam, Poly.zeval, MvPolynomial.eval_mul, ← Poly.zeval, ← Poly.toFnParam,
          ← Poly.zeval, ← Poly.toFnParam, ha_props.2.2 g w θ hg, hR_fn g w θ hg]
        dsimp only
        rw [Finset.prod_insert ha]
    obtain ⟨hP_hol, hP_dep, hP_fn⟩ := hprod Finset.univ fun s _ => hsupp s
    have hC_hol : Poly.IsHolomorphic (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
      classical
      intro A B hc_coeff
      rw [Poly.zcoeff, MvPolynomial.coeff_C] at hc_coeff
      split_ifs at hc_coeff with h0
      · ext s
        simpa [Poly.biIdx_inr] using (congrArg (fun d => d (Sum.inr s)) h0).symm
      · exact absurd rfl hc_coeff
    have hc_hol : Poly.IsHolomorphic ((MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) * ∏ s, σ s ^ d s) :=
      isHolomorphic_mul hC_hol hP_hol
    have hc_dep : DependsOnZParam S ((MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) * ∏ s, σ s ^ d s) :=
      dependsOnZParam_mul (dependsOnZParam_C S c) hP_dep
    refine ⟨by simpa [MvPolynomial.smul_eq_C_mul] using hc_hol,
      by simpa [MvPolynomial.smul_eq_C_mul] using hc_dep,
      fun g w θ hg => ?_⟩
    change Poly.toFnParam ((MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) * ∏ i, σ i ^ d i) (w, θ) = _
    rw [Poly.toFnParam, Poly.zeval, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, ← Poly.zeval, ← Poly.toFnParam, hP_fn g w θ hg, Poly.toFnParam,
      Poly.zeval, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  have hτ_sum : τ = ∑ d ∈ τ.support, MvPolynomial.monomial d (τ.coeff d) := τ.as_sum
  have hsum : ∀ d ∈ τ.support,
      let Q := MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d))
      Q.IsHolomorphic ∧
      DependsOnZParam S Q ∧
      ∀ (g : Cn n) (w : Cn n) (θ : Cn N),
        (∀ j ∈ S, g j = Poly.toFnParam (F j) (w, θ)) →
        Poly.toFnParam Q (w, θ) =
          Poly.toFnParam (MvPolynomial.monomial d (τ.coeff d)) (projCoords S g, θ) := by
    intro d hd
    have hc : τ.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let α' : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β' : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ' : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ' : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hb : Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') = d := by
      ext s; rcases s with (j | l) | (j | l) <;> rfl
    have hzc : Poly.zcoeffParam τ α' β' γ' δ' ≠ 0 := by
      rwa [Poly.zcoeffParam, Poly.zcoeff, hb]
    have hhol_d := (Poly.isHolomorphic_param_iff τ).mp hτ_hol α' β' γ' δ' hzc
    have hdep_d := hτ_dep α' β' γ' δ' hzc
    refine hmon d (τ.coeff d) hc fun s hs => ?_
    rcases s with (j | l) | (j | l)
    · left
      refine ⟨j, rfl, ?_⟩
      by_contra hjS
      exact hs (hdep_d j hjS).1
    · right; exact ⟨l, rfl⟩
    · have h0 : β' j = 0 := congrFun hhol_d.1 j
      exact False.elim (hs h0)
    · have h0 : δ' l = 0 := congrFun hhol_d.2 l
      exact False.elim (hs h0)
  have hP_eq : P = ∑ d ∈ τ.support, MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d)) := by
    dsimp only [P]
    conv_lhs => rw [hτ_sum]
    rw [map_sum]
  refine ⟨?_, ?_, fun g w θ hg => ?_⟩
  · rw [hP_eq]
    have : ∀ T : Finset (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ),
        (∀ d ∈ T, (MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d))).IsHolomorphic) →
        (∑ d ∈ T, MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d))).IsHolomorphic := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp [isHolomorphic_zero]
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        exact isHolomorphic_add (hT a (Finset.mem_insert_self a T))
          (ih fun d hd => hT d (Finset.mem_insert_of_mem hd))
    exact this τ.support fun d hd => (hsum d hd).1
  · rw [hP_eq]
    have : ∀ T : Finset (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ),
        (∀ d ∈ T, DependsOnZParam S (MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d)))) →
        DependsOnZParam S (∑ d ∈ T, MvPolynomial.aeval σ (MvPolynomial.monomial d (τ.coeff d))) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        exact DependsOnZParam.add (hT a (Finset.mem_insert_self a T))
          (ih fun d hd => hT d (Finset.mem_insert_of_mem hd))
    exact this τ.support fun d hd => (hsum d hd).2.1
  · rw [hP_eq]
    conv_rhs => rw [hτ_sum]
    simp only [Poly.toFnParam, Poly.zeval, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact (hsum d hd).2.2 g w θ hg

private noncomputable def liftZPoly {n N : ℕ} (q : Poly (Fin n)) : Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.rename
    (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)) q

private theorem toFnParam_liftZPoly {n N : ℕ} (q : Poly (Fin n)) (x : Cn n × Cn N) :
    Poly.toFnParam (liftZPoly q) x = Poly.toFn q x.1 := by
  simp only [liftZPoly, Poly.toFnParam, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
  exact congrArg (fun g => MvPolynomial.eval g q) (funext fun s => by cases s <;> rfl)

private theorem zcoeffParam_liftZPoly_ne_zero {n N : ℕ} {q : Poly (Fin n)}
    {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hc : Poly.zcoeffParam (liftZPoly q) α β γ δ ≠ 0) :
    γ = 0 ∧ δ = 0 ∧ Poly.zcoeff q α β ≠ 0 := by
  let f : Fin n ⊕ Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) :=
    Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)
  have hf : Function.Injective f := Sum.inl_injective.sumMap Sum.inl_injective
  obtain ⟨u, hu_eq, hu_ne⟩ := MvPolynomial.coeff_rename_ne_zero f q
    (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) hc
  have hα : (fun i => u (Sum.inl i)) = α := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inl i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hβ : (fun i => u (Sum.inr i)) = β := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inr i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hγ : γ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inl (Sum.inr l))) hu_eq
    have hnr : Sum.inl (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  have hδ : δ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inr (Sum.inr l))) hu_eq
    have hnr : Sum.inr (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  refine ⟨hγ, hδ, ?_⟩
  unfold Poly.zcoeff
  rw [← hα, ← hβ, Poly.biIdx_surj]
  exact hu_ne

private theorem withoutPureTerms_liftZPoly {n N : ℕ} {q : Poly (Fin n)}
    (hq : WithoutPureTerms q) : WithoutPureTerms (liftZPoly (N := N) q) := by
  rw [withoutPureTerms_param_iff]
  intro α β γ δ hc hpure
  obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  apply hq α β hq_ne
  rcases hpure with ⟨hβ, _, hα | h0⟩ | ⟨hα, _, hβ | h0⟩
  · exact Or.inl ⟨hβ, hα⟩
  · exact absurd rfl h0
  · exact Or.inr ⟨hα, hβ⟩
  · exact absurd rfl h0

private theorem dependsOnZParam_liftZPoly {n N : ℕ} {S : Set (Fin n)} {q : Poly (Fin n)}
    (hq : DependsOnZ S q) : DependsOnZParam S (liftZPoly (N := N) q) := by
  intro α β γ δ hc i hi
  obtain ⟨_, _, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  exact hq α β hq_ne i hi

private theorem toFn_eq_of_dependsOnZ {n : ℕ} {S : Set (Fin n)} [DecidablePred (· ∈ S)]
    {p : Poly (Fin n)} (hp : DependsOnZ S p) {u v : Cn n} (huv : ∀ i ∈ S, u i = v i) :
    Poly.toFn p u = Poly.toFn p v := by
  have hproj : projCoords S u = projCoords S v := by
    ext i
    by_cases hi : i ∈ S
    · simp [projCoords, hi, huv i hi]
    · simp [projCoords, hi]
  rw [← hp.toFn_projCoords u, ← hp.toFn_projCoords v, hproj]

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem zcoeffParam_conjPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.conjPoly p) α β γ δ = conj (Poly.zcoeffParam p β α δ γ) :=
  Poly.zcoeff_conjPoly p (Sum.elim α γ) (Sum.elim β δ)

private theorem withoutPureTerms_sub {ι : Type*} [Finite ι] {p q : Poly ι}
    (hp : WithoutPureTerms p) (hq : WithoutPureTerms q) : WithoutPureTerms (p - q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q]
  exact hp.add (hq.smul (-1))

private theorem withoutPureTerms_conjPoly {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : WithoutPureTerms p) : WithoutPureTerms (Poly.conjPoly p) := by
  rw [withoutPureTerms_param_iff] at hp ⊢
  intro α β γ δ hc hpure
  rw [zcoeffParam_conjPoly, starRingEnd_apply, star_ne_zero] at hc
  apply hp β α δ γ hc
  rcases hpure with ⟨hβ, hδ, h⟩ | ⟨hα, hγ, h⟩
  · exact Or.inr ⟨hβ, hδ, h⟩
  · exact Or.inl ⟨hα, hγ, h⟩

private theorem zcoeffParam_zero_of_toFnParam_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (h0 : Poly.toFnParam p (0, 0) = 0) : Poly.zcoeffParam p 0 0 0 0 = 0 := by
  have hbi : Poly.biIdx (Sum.elim (0 : Fin n → ℕ) (0 : Fin N → ℕ))
      (Sum.elim (0 : Fin n → ℕ) (0 : Fin N → ℕ)) = 0 := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  rw [Poly.zcoeffParam, Poly.zcoeff, hbi, ← Poly.toFnParam_zero_pt]
  exact h0

private theorem eq_zero_of_add_conjPoly_withoutPureTerms {n N : ℕ} {h : Poly (Fin n ⊕ Fin N)}
    (hhol : h.IsHolomorphic) (h0 : Poly.zcoeffParam h 0 0 0 0 = 0)
    (hnp : WithoutPureTerms (h + Poly.conjPoly h)) : h = 0 := by
  ext d
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  let α : Fin n → ℕ := fun i => d (Sum.inl (Sum.inl i))
  let β : Fin n → ℕ := fun i => d (Sum.inr (Sum.inl i))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hzc : Poly.zcoeffParam h α β γ δ ≠ 0 := by rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
  obtain ⟨hβ0, hδ0⟩ := (Poly.isHolomorphic_param_iff h).mp hhol α β γ δ hzc
  rw [hβ0, hδ0] at hzc
  have hαγ : α ≠ 0 ∨ γ ≠ 0 := by
    by_contra hnot
    have hα0 : α = 0 := by by_contra ha; exact hnot (Or.inl ha)
    have hγ0 : γ = 0 := by by_contra hc; exact hnot (Or.inr hc)
    rw [hα0, hγ0] at hzc
    exact hzc h0
  have hconj0 : Poly.zcoeffParam (Poly.conjPoly h) α 0 γ 0 = 0 := by
    rw [zcoeffParam_conjPoly]
    by_contra hcnz
    have hnz : Poly.zcoeffParam h 0 α 0 γ ≠ 0 := fun h0' => hcnz (by simp [h0'])
    obtain ⟨hα0, hγ0⟩ := (Poly.isHolomorphic_param_iff h).mp hhol 0 α 0 γ hnz
    rcases hαγ with ha | hc
    · exact ha hα0
    · exact hc hγ0
  have hsum_nz : Poly.zcoeffParam (h + Poly.conjPoly h) α 0 γ 0 ≠ 0 := by
    have hadd : Poly.zcoeffParam (h + Poly.conjPoly h) α 0 γ 0 =
        Poly.zcoeffParam h α 0 γ 0 + Poly.zcoeffParam (Poly.conjPoly h) α 0 γ 0 := by
      simp [Poly.zcoeffParam, Poly.zcoeff]
    rwa [hadd, hconj0, add_zero]
  exact ((withoutPureTerms_param_iff _).mp hnp α 0 γ 0 hsum_nz) (Or.inl ⟨rfl, rfl, hαγ⟩)

private theorem toFnParam_add_local {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (p + q) x = Poly.toFnParam p x + Poly.toFnParam q x := by
  simp [Poly.toFnParam, Poly.zeval]

private theorem toFnParam_mul_local {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (p * q) x = Poly.toFnParam p x * Poly.toFnParam q x := by
  simp [Poly.toFnParam, Poly.zeval]

private theorem toFnParam_sum_local {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ i ∈ s, f i) x = ∑ i ∈ s, Poly.toFnParam (f i) x := by
  simp [Poly.toFnParam, Poly.zeval]

private theorem toFnParam_zParam_local {n N : ℕ} (u : Fin n) (w : Cn n) (θ : Cn N) :
    Poly.toFnParam (Poly.zParam u : Poly (Fin n ⊕ Fin N)) (w, θ) = w u := by
  simp [Poly.toFnParam, Poly.zeval, Poly.zParam, Poly.z]

private theorem toFnParam_zbarParam_local {n N : ℕ} (u : Fin n) (w : Cn n) (θ : Cn N) :
    Poly.toFnParam (Poly.zbarParam u : Poly (Fin n ⊕ Fin N)) (w, θ) = conj (w u) := by
  simp [Poly.toFnParam, Poly.zeval, Poly.zbarParam, Poly.zbar]

private theorem conjPoly_zParam {n N : ℕ} (u : Fin n) :
    Poly.conjPoly (Poly.zParam u : Poly (Fin n ⊕ Fin N)) = Poly.zbarParam u := by
  apply Poly.toFnParam_injective
  funext ⟨w, θ⟩
  rw [Poly.toFnParam_conjPoly, toFnParam_zParam_local, toFnParam_zbarParam_local]

private theorem conjPoly_add_param {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) :
    Poly.conjPoly (p + q) = Poly.conjPoly p + Poly.conjPoly q := by
  apply Poly.toFnParam_injective
  funext x
  rw [Poly.toFnParam_conjPoly, toFnParam_add_local, toFnParam_add_local, map_add,
    ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_conjPoly]

private theorem conjPoly_mul_param {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) :
    Poly.conjPoly (p * q) = Poly.conjPoly p * Poly.conjPoly q := by
  apply Poly.toFnParam_injective
  funext x
  rw [Poly.toFnParam_conjPoly, toFnParam_mul_local, toFnParam_mul_local, map_mul,
    ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_conjPoly]

private theorem zbarParam_mul_conjPoly {n N : ℕ} (u : Fin n) (p : Poly (Fin n ⊕ Fin N)) :
    Poly.zbarParam u * Poly.conjPoly p = Poly.conjPoly (Poly.zParam u * p) := by
  rw [conjPoly_mul_param, conjPoly_zParam]

open Classical in
private theorem zParam_mul_zbarParam_eq_zmonoParam {n N : ℕ} (u w : Fin n) :
    (Poly.zParam u * Poly.zbarParam w : Poly (Fin n ⊕ Fin N)) =
      Poly.zmonoParam (Pi.single u 1) (Pi.single w 1) 0 0 := by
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

open Classical in
private theorem zcoeffParam_zParam_mul {n N : ℕ} (u : Fin n) (P : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam u * P) α β γ δ =
      if α u = 0 then 0 else Poly.zcoeffParam P (Function.update α u (α u - 1)) β γ δ := by
  let v : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := Sum.inl (Sum.inl u)
  let d := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hX : (Poly.zParam u : Poly (Fin n ⊕ Fin N)) = MvPolynomial.X v := rfl
  rw [Poly.zcoeffParam, Poly.zcoeff, hX, MvPolynomial.coeff_mul]
  change ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
    (MvPolynomial.X v : Poly (Fin n ⊕ Fin N)).coeff ab.1 * P.coeff ab.2 = _
  split_ifs with hαu
  · refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hv0 : ab.1 v = 0 := by
      have hle : ab.1 v ≤ d v := by rw [← hsum, Finsupp.add_apply]; exact Nat.le_add_right _ _
      have hdv : d v = α u := rfl
      omega
    have hne : Finsupp.single v 1 ≠ ab.1 := fun h => by
      have := congrArg (fun f => f v) h
      simp [hv0] at this
    rw [MvPolynomial.coeff_X]
    simp [hne]
  · let α' := Function.update α u (α u - 1)
    let d' := Poly.biIdx (Sum.elim α' γ) (Sum.elim β δ)
    have hadd : Finsupp.single v 1 + d' = d := by
      ext s
      rcases s with (j | l) | (j | l)
      · by_cases hju : j = u
        · subst hju
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, d', d, Poly.biIdx_inl,
            Sum.elim_inl, α', Function.update_self, v]
          omega
        · have hne : Sum.inl (Sum.inl j) ≠ v := fun h => hju (Sum.inl.inj (Sum.inl.inj h))
          dsimp only [d', d, α']
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
          simp only [Poly.biIdx_inl, Sum.elim_inl, Function.update_of_ne hju]
      · have hne : Sum.inl (Sum.inr l) ≠ v := by simp [v]
        dsimp only [d', d]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
        rfl
      · have hne : Sum.inr (Sum.inl j) ≠ v := by simp [v]
        dsimp only [d', d]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
        rfl
      · have hne : Sum.inr (Sum.inr l) ≠ v := by simp [v]
        dsimp only [d', d]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
        rfl
    rw [Finset.sum_eq_single (Finsupp.single v 1, d')]
    · rw [MvPolynomial.coeff_X]
      simp only [↓reduceIte, one_mul]
      rfl
    · intro ab hab hne
      have h1 : Finsupp.single v 1 ≠ ab.1 := by
        intro heq
        apply hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [← heq, ← hadd] at hsum
        exact Prod.ext heq.symm (add_left_cancel hsum)
      rw [MvPolynomial.coeff_X]
      simp [h1]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hadd))

private theorem withoutPureTerms_zParam_mul {n N : ℕ} (u : Fin n) {P : Poly (Fin n ⊕ Fin N)}
    (hnp : WithoutPureTerms P) (h0 : Poly.zcoeffParam P 0 0 0 0 = 0) :
    WithoutPureTerms (Poly.zParam u * P) := by
  rw [withoutPureTerms_param_iff] at hnp ⊢
  intro α β γ δ hc hpure
  rw [zcoeffParam_zParam_mul] at hc
  split_ifs at hc with hαu
  · exact hc rfl
  · have hα_ne : α ≠ 0 := fun h => hαu (by simp [h])
    rcases hpure with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩
    · let α' := Function.update α u (α u - 1)
      by_cases hαγ' : α' = 0 ∧ γ = 0
      · dsimp only [α'] at hαγ'
        rw [hαγ'.1, hαγ'.2] at hc
        exact hc h0
      · have hdisj : α' ≠ 0 ∨ γ ≠ 0 := by
          by_cases hα' : α' = 0
          · exact Or.inr fun h => hαγ' ⟨hα', h⟩
          · exact Or.inl hα'
        exact hnp α' 0 γ 0 hc (Or.inl ⟨rfl, rfl, hdisj⟩)
    · exact hα_ne rfl

private theorem withoutPureTerms_zbarParam_mul {n N : ℕ} (u : Fin n) {P : Poly (Fin n ⊕ Fin N)}
    (hnp : WithoutPureTerms P) (h0 : Poly.zcoeffParam P 0 0 0 0 = 0) :
    WithoutPureTerms (Poly.zbarParam u * Poly.conjPoly P) := by
  rw [zbarParam_mul_conjPoly]
  exact withoutPureTerms_conjPoly (withoutPureTerms_zParam_mul u hnp h0)

private def HasZeroAlphaAt {n N : ℕ} (l : Fin n) (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → α l = 0

private def HasZeroBetaAt {n N : ℕ} (l : Fin n) (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → β l = 0

private theorem hasZeroAlphaAt_of_dependsOnZParamFrom {n N m : ℕ} {l : Fin n} (hl : l.val < m)
    {p : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParamFrom m p) : HasZeroAlphaAt l p :=
  fun α β γ δ hc => (hp α β γ δ hc l (by change ¬ m ≤ l.val; omega)).1

private theorem hasZeroBetaAt_of_dependsOnZParamFrom {n N m : ℕ} {l : Fin n} (hl : l.val < m)
    {p : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParamFrom m p) : HasZeroBetaAt l p :=
  fun α β γ δ hc => (hp α β γ δ hc l (by change ¬ m ≤ l.val; omega)).2

private theorem hasZeroBetaAt_of_isHolomorphic {n N : ℕ} (l : Fin n) {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) : HasZeroBetaAt l p :=
  fun α β γ δ hc => congrFun ((Poly.isHolomorphic_param_iff p).mp hp α β γ δ hc).1 l

private theorem hasZeroAlphaAt_mul {n N : ℕ} {l : Fin n} {A B : Poly (Fin n ⊕ Fin N)}
    (hA : HasZeroAlphaAt l A) (hB : HasZeroAlphaAt l B) : HasZeroAlphaAt l (A * B) := by
  classical
  intro α β γ δ hc
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hd1 : A.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have hd2 : B.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl (Sum.inl i))
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr (Sum.inl i))
  let γ₁ : Fin N → ℕ := fun k => d₁ (Sum.inl (Sum.inr k))
  let δ₁ : Fin N → ℕ := fun k => d₁ (Sum.inr (Sum.inr k))
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl (Sum.inl i))
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr (Sum.inl i))
  let γ₂ : Fin N → ℕ := fun k => d₂ (Sum.inl (Sum.inr k))
  let δ₂ : Fin N → ℕ := fun k => d₂ (Sum.inr (Sum.inr k))
  have hb1 : Poly.biIdx (Sum.elim α₁ γ₁) (Sum.elim β₁ δ₁) = d₁ := by
    ext s; rcases s with (j | k) | (j | k) <;> rfl
  have hb2 : Poly.biIdx (Sum.elim α₂ γ₂) (Sum.elim β₂ δ₂) = d₂ := by
    ext s; rcases s with (j | k) | (j | k) <;> rfl
  have ha1 : α₁ l = 0 := hA α₁ β₁ γ₁ δ₁ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb1])
  have ha2 : α₂ l = 0 := hB α₂ β₂ γ₂ δ₂ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb2])
  have hsum := congrArg (fun d => d (Sum.inl (Sum.inl l)))
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hmem)
  simp only [Finsupp.add_apply, Poly.biIdx_inl, Sum.elim_inl] at hsum
  change α₁ l + α₂ l = α l at hsum
  rw [ha1, ha2, zero_add] at hsum
  exact hsum.symm

private theorem hasZeroBetaAt_mul {n N : ℕ} {l : Fin n} {A B : Poly (Fin n ⊕ Fin N)}
    (hA : HasZeroBetaAt l A) (hB : HasZeroBetaAt l B) : HasZeroBetaAt l (A * B) := by
  classical
  intro α β γ δ hc
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hd1 : A.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have hd2 : B.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl (Sum.inl i))
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr (Sum.inl i))
  let γ₁ : Fin N → ℕ := fun k => d₁ (Sum.inl (Sum.inr k))
  let δ₁ : Fin N → ℕ := fun k => d₁ (Sum.inr (Sum.inr k))
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl (Sum.inl i))
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr (Sum.inl i))
  let γ₂ : Fin N → ℕ := fun k => d₂ (Sum.inl (Sum.inr k))
  let δ₂ : Fin N → ℕ := fun k => d₂ (Sum.inr (Sum.inr k))
  have hb1 : Poly.biIdx (Sum.elim α₁ γ₁) (Sum.elim β₁ δ₁) = d₁ := by
    ext s; rcases s with (j | k) | (j | k) <;> rfl
  have hb2 : Poly.biIdx (Sum.elim α₂ γ₂) (Sum.elim β₂ δ₂) = d₂ := by
    ext s; rcases s with (j | k) | (j | k) <;> rfl
  have hb1' : β₁ l = 0 := hA α₁ β₁ γ₁ δ₁ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb1])
  have hb2' : β₂ l = 0 := hB α₂ β₂ γ₂ δ₂ (by rwa [Poly.zcoeffParam, Poly.zcoeff, hb2])
  have hsum := congrArg (fun d => d (Sum.inr (Sum.inl l)))
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hmem)
  simp only [Finsupp.add_apply, Poly.biIdx_inr, Sum.elim_inl] at hsum
  change β₁ l + β₂ l = β l at hsum
  rw [hb1', hb2', zero_add] at hsum
  exact hsum.symm

private theorem hasZeroAlphaAt_conjPoly {n N : ℕ} {l : Fin n} {A : Poly (Fin n ⊕ Fin N)}
    (hA : HasZeroBetaAt l A) : HasZeroAlphaAt l (Poly.conjPoly A) := by
  intro α β γ δ hc
  rw [zcoeffParam_conjPoly, starRingEnd_apply, star_ne_zero] at hc
  exact hA β α δ γ hc

private theorem hasZeroAlphaAt_zbarParam {n N : ℕ} (l u : Fin n) :
    HasZeroAlphaAt l (Poly.zbarParam u : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc
  have hX : (Poly.zbarParam u : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.X (Sum.inr (Sum.inl u)) := rfl
  rw [Poly.zcoeffParam, Poly.zcoeff, hX, MvPolynomial.coeff_X] at hc
  split_ifs at hc with heq
  · have hl := congrArg (fun d => d (Sum.inl (Sum.inl l))) heq
    simp [Poly.biIdx_inl] at hl
    exact hl.symm
  · exact absurd rfl hc

private theorem hasZeroAlphaAt_zParam_of_ne {n N : ℕ} {l u : Fin n} (hul : u ≠ l) :
    HasZeroAlphaAt l (Poly.zParam u : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc
  have hX : (Poly.zParam u : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.X (Sum.inl (Sum.inl u)) := rfl
  rw [Poly.zcoeffParam, Poly.zcoeff, hX, MvPolynomial.coeff_X] at hc
  split_ifs at hc with heq
  · have hl := congrArg (fun d => d (Sum.inl (Sum.inl l))) heq
    simp only [Finsupp.single_apply, Poly.biIdx_inl, Sum.elim_inl] at hl
    have hne : Sum.inl (Sum.inl u) ≠ (Sum.inl (Sum.inl l) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) :=
      fun h => hul (Sum.inl.inj (Sum.inl.inj h))
    simp [hne] at hl
    exact hl.symm
  · exact absurd rfl hc

private theorem zcoeffParam_eq_zero_of_hasZeroAlphaAt {n N : ℕ} {l : Fin n}
    {P : Poly (Fin n ⊕ Fin N)} (hP : HasZeroAlphaAt l P) {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hαl : α l ≠ 0) : Poly.zcoeffParam P α β γ δ = 0 := by
  by_contra hc
  exact hαl (hP α β γ δ hc)

private theorem zcoeffParam_eq_zero_of_hasZeroBetaAt {n N : ℕ} {l : Fin n}
    {P : Poly (Fin n ⊕ Fin N)} (hP : HasZeroBetaAt l P) {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hβl : β l ≠ 0) : Poly.zcoeffParam P α β γ δ = 0 := by
  by_contra hc
  exact hβl (hP α β γ δ hc)

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ i ∈ s, f i) α β γ δ = ∑ i ∈ s, Poly.zcoeffParam (f i) α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem normalForm_base_const_eq_zero {n N p : ℕ} (hp_lt : p + 1 ≤ n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀) {ε : ℝ}
    (f : Fin n → Poly (Fin n ⊕ Fin N))
    (hdep : ∀ i : Fin n, i.val ≤ p → DependsOnZParamFrom (p + 1) (f i))
    (hP_hom : ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
      (∑ j : Fin p, Poly.zParam ⟨j.val + 1, by omega⟩ * Poly.zbarParam ⟨j.val + 1, by omega⟩) +
      f ⟨0, by omega⟩ +
      ∑ j : Fin p, (Poly.zParam ⟨j.val + 1, by omega⟩ * f ⟨j.val + 1, by omega⟩ +
        Poly.zbarParam ⟨j.val + 1, by omega⟩ * Poly.conjPoly (f ⟨j.val + 1, by omega⟩))) ∈
      HclassParam (N := N) Λ₀.recip ε 1)
    (i : Fin p) :
    Poly.zcoeffParam (f ⟨i.val + 1, by omega⟩) 0 0 0 0 = 0 := by
  let u : Fin n := ⟨i.val + 1, by omega⟩
  let idx : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  have hwt_u : wtParam (N := N) Λ₀.recip ε (Pi.single u 1) 0 0 0 ≠ 1 := by
    have hrec_u : Λ₀.recip u = (2 : ℝ)⁻¹ := by
      rw [Weight.recip_apply, hstd.hasBaseWeights.2 u (by dsimp [u]; omega) (by dsimp [u]; omega)]
      simp [wtRecip]
    have hsum_single : wt Λ₀.recip (Pi.single u 1) 0 = Λ₀.recip u := by
      unfold wt
      rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hju; simp [Pi.single_eq_of_ne hju]
      · intro hu; exact False.elim (hu (Finset.mem_univ u))
    rw [wtParam_eq, hsum_single, hrec_u]
    simp
  have h0 : Poly.zcoeffParam ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
      (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
      f ⟨0, by omega⟩ +
      ∑ j : Fin p, (Poly.zParam (idx j) * f (idx j) +
        Poly.zbarParam (idx j) * Poly.conjPoly (f (idx j)))) (Pi.single u 1) 0 0 0 = 0 := by
    by_contra hc
    exact hwt_u ((mem_HclassParam_iff Λ₀.recip ε 1 _).mp hP_hom (Pi.single u 1) 0 0 0 hc)
  have hu_ne_zero : (Pi.single u 1 : Fin n → ℕ) u ≠ 0 := by simp
  have h1 : Poly.zcoeffParam (Poly.zParam ⟨0, by omega⟩ : Poly (Fin n ⊕ Fin N))
      (Pi.single u 1) 0 0 0 = 0 :=
    zcoeffParam_eq_zero_of_hasZeroAlphaAt
      (hasZeroAlphaAt_zParam_of_ne (Fin.ne_of_val_ne (by dsimp [u]; omega))) hu_ne_zero
  have h2 : Poly.zcoeffParam (Poly.zbarParam ⟨0, by omega⟩ : Poly (Fin n ⊕ Fin N))
      (Pi.single u 1) 0 0 0 = 0 :=
    zcoeffParam_eq_zero_of_hasZeroAlphaAt (hasZeroAlphaAt_zbarParam u ⟨0, by omega⟩) hu_ne_zero
  have h3 : ∀ j : Fin p,
      Poly.zcoeffParam (Poly.zParam (idx j) * Poly.zbarParam (idx j) : Poly (Fin n ⊕ Fin N))
        (Pi.single u 1) 0 0 0 = 0 := by
    intro j
    rw [zcoeffParam_zParam_mul_zbarParam]
    split_ifs with heq
    · have := congrFun heq.2.1 (idx j)
      simp at this
    · rfl
  have h4 : Poly.zcoeffParam (f ⟨0, by omega⟩) (Pi.single u 1) 0 0 0 = 0 :=
    zcoeffParam_eq_zero_of_hasZeroAlphaAt
      (hasZeroAlphaAt_of_dependsOnZParamFrom (by dsimp [u]; omega) (hdep ⟨0, by omega⟩ (by simp)))
      hu_ne_zero
  have h5 : (∑ j : Fin p, Poly.zcoeffParam (Poly.zParam (idx j) * f (idx j))
      (Pi.single u 1) 0 0 0) = Poly.zcoeffParam (f u) 0 0 0 0 := by
    rw [Finset.sum_eq_single i]
    · have hidxi : idx i = u := rfl
      have hupd : Function.update (Pi.single u 1 : Fin n → ℕ) u 0 = 0 := by
        ext j; by_cases hju : j = u <;> simp [hju]
      rw [hidxi, zcoeffParam_zParam_mul]
      simp only [Pi.single_eq_same, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hupd]
    · intro j _ hji
      have hne : idx j ≠ u := Fin.ne_of_val_ne (by dsimp [idx, u]; intro h; apply hji; ext; omega)
      rw [zcoeffParam_zParam_mul]
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h6 : ∀ j : Fin p,
      Poly.zcoeffParam (Poly.zbarParam (idx j) * Poly.conjPoly (f (idx j)))
        (Pi.single u 1) 0 0 0 = 0 := by
    intro j
    rw [zbarParam_mul_conjPoly, zcoeffParam_conjPoly, zcoeffParam_zParam_mul]
    simp
  rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add,
    zcoeffParam_sum, zcoeffParam_sum] at h0
  simp only [zcoeffParam_add, h1, h2, h3, h4, h6, add_zero, zero_add,
    Finset.sum_const_zero] at h0
  rwa [h5] at h0

private noncomputable def mkEqualTailWeight {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (Λ₀ : Weight n) (hfin : Λ₀.IsFinite) : Weight n where
  val := fun i => if i.val < v then Λ₀ i else Λ₀ ⟨v - 1, by omega⟩
  one_le := fun i => by
    by_cases hi : i.val < v
    · simp only [hi, ↓reduceIte]; exact Λ₀.one_le i
    · simp only [hi, ↓reduceIte]; exact Λ₀.one_le _
  mono := fun i j hij => by
    by_cases hj : j.val < v
    · have hi : i.val < v := lt_of_le_of_lt hij hj
      simp only [hi, hj, ↓reduceIte]; exact Λ₀.mono hij
    · by_cases hi : i.val < v
      · simp only [hi, hj, ↓reduceIte]
        exact Λ₀.mono (Fin.mk_le_mk.mpr (by omega))
      · simp only [hi, hj, ↓reduceIte, le_rfl]
  adm := fun k => by
    by_cases hk : k.val < v
    · rcases Λ₀.adm k with htop | ⟨a, ha1, hsum⟩
      · exact Or.inl (by simp [hk, htop])
      · refine Or.inr ⟨a, ha1, ?_⟩
        rw [← hsum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j.val < v := lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Iic.mp hj)) hk
        simp [hj_lt]
    · right
      let idx : Fin n := ⟨v - 1, by omega⟩
      rcases Λ₀.adm idx with htop | ⟨a, ha1, hsum⟩
      · exact False.elim (hfin idx htop)
      · let a' : Fin n → ℕ := fun j =>
          if j.val < v - 1 then a j else if j = k then a idx else 0
        refine ⟨a', ?_, ?_⟩
        · have hnot : ¬ k.val < v - 1 := by omega
          simpa [a', hnot] using ha1
        · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic k) (fun j : Fin n => j.val < v - 1)]
          have hhead_set : (Finset.Iic k).filter (fun j : Fin n => j.val < v - 1) =
              Finset.Iio idx := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio]
            constructor
            · intro ⟨_, hlt⟩; exact Fin.mk_lt_mk.mpr hlt
            · intro hlt
              have hj_lt : j.val < idx.val := Fin.lt_def.mp hlt
              have hj_lt' : j.val < v - 1 := by dsimp [idx] at hj_lt; exact hj_lt
              exact ⟨Fin.mk_le_mk.mpr (by omega), hj_lt'⟩
          have hhead_sum :
              (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => j.val < v - 1),
                (a' j : ℝ) * wtRecip (if j.val < v then Λ₀ j else Λ₀ idx)) =
              ∑ j ∈ Finset.Iio idx, (a j : ℝ) * wtRecip (Λ₀ j) := by
            rw [hhead_set]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_lt1 : j.val < v - 1 := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
            have hj_ltv : j.val < v := by omega
            simp [a', hj_lt1, hj_ltv]
          have htail_sum :
              (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < v - 1),
                (a' j : ℝ) * wtRecip (if j.val < v then Λ₀ j else Λ₀ idx)) =
              (a idx : ℝ) * wtRecip (Λ₀ idx) := by
            have hcongr :
                (∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < v - 1),
                  (a' j : ℝ) * wtRecip (if j.val < v then Λ₀ j else Λ₀ idx)) =
                ∑ j ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < v - 1),
                  if j = k then (a idx : ℝ) * wtRecip (Λ₀ idx) else 0 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_not : ¬ j.val < v - 1 := (Finset.mem_filter.mp hj).2
              by_cases hjk : j = k
              · subst hjk
                simp only [a', hj_not, ↓reduceIte, hk]
              · simp only [a', hj_not, hjk, ↓reduceIte, Nat.cast_zero, zero_mul]
            have hk_mem : k ∈ (Finset.Iic k).filter (fun j : Fin n => ¬ j.val < v - 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, by omega⟩
            rw [hcongr, Finset.sum_ite_eq']
            simp only [hk_mem, ↓reduceIte]
          have hsplit_idx : Finset.Iic idx = insert idx (Finset.Iio idx) := by
            ext j
            simp [Finset.mem_Iic, le_iff_eq_or_lt]
          have hidx_not_mem : idx ∉ Finset.Iio idx := by simp
          rw [hhead_sum, htail_sum, add_comm,
            ← Finset.sum_insert (f := fun j => (a j : ℝ) * wtRecip (Λ₀ j)) hidx_not_mem,
            ← hsplit_idx, hsum]

private theorem recip_eq_recipMu {n η : ℕ} {Λ₀ Λ' : Weight n} {r_val : ℝ}
    (htail : IsTailReplacedWeight η Λ₀ r_val Λ') :
    Λ'.recip = fun i : Fin n => if i.val < η then Λ₀.recip i else r_val⁻¹ := by
  funext i
  by_cases hi : i.val < η
  · simp [hi, Weight.recip_apply, htail.eq_of_lt hi]
  · simp [hi, Weight.recip_apply, htail.eq_of_ge (not_lt.mp hi), wtRecip_coe]

/-- [c84:aux:W2-step64] Under the standing level-induction hypotheses `levels p η` (`(H1)` Theorem
6.4 at level `η - 1` when `η ≥ p + 2`, and `(H2)` Theorem 6.1 at level `η`), Theorem 6.4 holds at
level `v = η` (`p + 1 ≤ η ≤ n - 1`) for every `N`-parameter family with `N ≥ 1`. -/
theorem thm64Step {n N p η : ℕ} (hN : 1 ≤ N)
    (hlvl : levels p η)
    {Λ₀ : Weight n} {ε lam : ℝ} {Λ : Weight n} {F : ParamFamily n N p η}
    (hHyp : Thm64Hyp Λ₀ ε lam Λ F) :
    Thm64Concl Λ F := by
  have hη1 : 1 ≤ η := Nat.zero_lt_of_lt F.hpv
  have hηn : η < n := hHyp.hvn_lt
  let idxPrev : Fin n := ⟨η - 1, by omega⟩
  let Ls : ParamWeight n := hHyp.paramWeight
  have hrec0 : Λ₀.recip ⟨0, F.hn⟩ = 1 := by
    rw [Weight.recip_apply, hHyp.std.hasBaseWeights.1 F.hn, wtRecip_one]
  have hr1_hclass : cplx (F.r ⟨0, F.hn⟩) ∈ HclassParamFn (N := N) Λ₀.recip ε 1 := by
    rw [← hrec0]
    exact hHyp.homog.1
  obtain ⟨rPoly, hrPoly_hom, hrPoly_fn⟩ := hr1_hclass
  -- Step (G11): Conclusion from `r_1(·, θ) ∈ 𝒜(1; Λ)` for all `θ`.
  have stepG11 :
      (∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ.recip 1) →
      Thm64Concl Λ F := by
    intro hr1_lam θ
    have hbase : HasBaseWeights p Λ :=
      hHyp.tail_eq.hasBaseWeights F.hpv hHyp.std.hasBaseWeights
    have hrec0_Λ : Λ.recip ⟨0, (F.slice θ).hn⟩ = 1 := by
      rw [Weight.recip_apply, hbase.1 (F.slice θ).hn, wtRecip_one]
    refine ⟨hbase, ?_, ?_⟩
    · rw [hrec0_Λ]
      exact hr1_lam θ
    · intro k hk1 hkη
      by_cases hge : p + 2 ≤ η
      · have hstd_Λ : IsStandardWeight p Λ := hHyp.isStandardWeight_target_of_ge hge
        have hW_Λ : HypW p Λ :=
          HypW.of_hasBaseWeights (F.hpv.trans (le_of_lt hηn)) hstd_Λ.hasBaseWeights (fun _ => hstd_Λ.three_le)
        have hC_Λ : commutatorMultitypeV (F.slice θ) = Λ.prefixTuple η := by
          rw [(hHyp.slice_ctype θ).1, hHyp.tail_eq.prefixTuple_eq]
        exact (prop36 Λ (F.slice θ) hW_Λ (hr1_lam θ) hC_Λ).1 k hk1 hkη
      · have hlt : False := by omega
        exact False.elim hlt
  -- Step (G1): Initial weight `μ₀` (`λ_η` if `η ≥ p + 2`, `3` if `η = p + 1`) and `r_1(·, θ) ∈ 𝒜(1; Λ_{μ₀})`.
  let μ₀ : ℝ := if p + 2 ≤ η then Λ₀.toRealTuple idxPrev else 3
  let recipMu : ℝ → Fin n → ℝ := fun μ i => if i.val < η then Λ₀.recip i else μ⁻¹
  have stepG1 :
      Λ₀.toRealTuple idxPrev ≤ μ₀ ∧
      3 ≤ μ₀ ∧
      ∀ θ : Cn N, paramSlice (Poly.toFnParam rPoly) θ ∈ Aclass (recipMu μ₀) 1 := by
    have hle_μ₀ : Λ₀.toRealTuple idxPrev ≤ μ₀ := by
      by_cases hge : p + 2 ≤ η
      · simp [μ₀, hge]
      · simp only [μ₀, hge, ↓reduceIte]
        have hη_eq : η = p + 1 := by have := F.hpv; omega
        by_cases hp0 : p = 0
        · have hidx0 : idxPrev = ⟨0, F.hn⟩ := Fin.ext (by dsimp [idxPrev]; omega)
          have hval1 : Λ₀ idxPrev = 1 := hidx0 ▸ hHyp.std.hasBaseWeights.1 F.hn
          have hrt1 : Λ₀.toRealTuple idxPrev = 1 := by
            rw [← WithTop.coe_eq_coe, Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev),
              hval1]
            rfl
          linarith
        · have hval2 : Λ₀ idxPrev = 2 :=
            hHyp.std.hasBaseWeights.2 idxPrev (by dsimp [idxPrev]; omega) (by dsimp [idxPrev]; omega)
          have hrt2 : Λ₀.toRealTuple idxPrev = 2 := by
            rw [← WithTop.coe_eq_coe, Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev),
              hval2]
            rfl
          linarith
    have h3_μ₀ : 3 ≤ μ₀ := by
      by_cases hge : p + 2 ≤ η
      · simp only [μ₀, hge, ↓reduceIte]
        have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ₀ idxPrev :=
          hHyp.std.three_le (by dsimp [idxPrev]; omega)
        rw [← Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev)] at h3
        exact WithTop.coe_le_coe.mp h3
      · simp [μ₀, hge]
    refine ⟨hle_μ₀, h3_μ₀, ?_⟩
    by_cases hge : p + 2 ≤ η
    · have hμ₀_eq : μ₀ = Λ₀.toRealTuple idxPrev := by simp [μ₀, hge]
      let Λprev : Weight n := mkEqualTailWeight hη1 (le_of_lt hηn) Λ₀ hHyp.std.isFinite
      have htail_prev_η : IsTailReplacedWeight η Λ₀ μ₀ Λprev := by
        refine ⟨fun i hi => by simp [Λprev, mkEqualTailWeight, hi], fun i hi => ?_⟩
        simp only [Λprev, mkEqualTailWeight, not_lt.mpr hi, ↓reduceIte]
        rw [hμ₀_eq, Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev)]
      have htail_prev : IsTailReplacedWeight (η - 1) Λ₀ μ₀ Λprev := by
        refine ⟨fun i hi => htail_prev_η.eq_of_lt (by omega), fun i hi => ?_⟩
        by_cases hiη : i.val < η
        · have hieq : i = idxPrev := Fin.ext (by dsimp [idxPrev]; omega)
          rw [htail_prev_η.eq_of_lt hiη, hieq, hμ₀_eq,
            Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev)]
        · exact htail_prev_η.eq_of_ge (not_lt.mp hiη)
      let Fprev : ParamFamily n N p (η - 1) := {
        toParamData := F.toParamData
        hn := F.hn
        hpv := by omega
        hvn := by omega
        r1_smooth := F.r1_smooth
        rk_smooth := fun k hk1 hklt => F.rk_smooth k hk1 (by omega)
        Lj_smooth := fun j hj1 hjlt => F.Lj_smooth j hj1 (by omega)
        slice_isSystem := fun θ => (BoundarySystem.trunc (F.slice θ) (by omega) (by omega)).1
      }
      have hFprev_hom : Fprev ∈ HomogParamFamily n N p (η - 1) Λ₀.recip ε :=
        ⟨hHyp.homog.1,
          fun k hk1 hklt => hHyp.homog.2.1 k hk1 (by omega),
          fun k hk1 hklt j => hHyp.homog.2.2 k hk1 (by omega) j⟩
      have hlam_ge_prev :
          Λ₀.toRealTuple ⟨(η - 1) - 1, by omega⟩ ≤ μ₀ := by
        rw [hμ₀_eq]
        have hle : Λ₀ ⟨(η - 1) - 1, by omega⟩ ≤ Λ₀ idxPrev :=
          Λ₀.mono (Fin.mk_le_mk.mpr (by omega))
        rw [← Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite _),
          ← Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev)] at hle
        exact WithTop.coe_le_coe.mp hle
      have hslice_prev : ∀ θ : Cn N,
          commutatorMultitypeV (Fprev.slice θ) = Λ₀.prefixTuple (η - 1) ∧
          ((μ₀ : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (Fprev.slice θ) := by
        intro θ
        have hbd_eq : (Fprev.slice θ).toBoundaryData = (F.slice θ).toBoundaryData := rfl
        have hcm_eq : commutatorMultitypeV (Fprev.slice θ) = Λ₀.prefixTuple (η - 1) := by
          ext i
          rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt _ i (by omega)]
          have hget := congrArg (fun T : WeightTuple η => T.get ⟨i.val, by omega⟩)
            (hHyp.slice_ctype θ).1
          rw [commutatorMultitypeV_get,
            Weight.prefixTuple_get_of_lt _ ⟨i.val, by omega⟩ (by omega)] at hget
          rw [← hget]
          by_cases hi0 : i.val = 0
          · simp [commutatorEntry, hi0]
          · by_cases hip : i.val ≤ p
            · simp [commutatorEntry, hi0, hip]
            · have hip1 : p + 1 ≤ i.val := by omega
              have hi_lt : i.val < η - 1 := i.isLt
              let j : Fin n := ⟨i.val, by omega⟩
              rw [commutatorEntry_of_between (Fprev.slice θ) j hip1 hi_lt,
                commutatorEntry_of_between (F.slice θ) j hip1 (by dsimp [j]; omega)]
              rfl
        have hnext_eq : ((μ₀ : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (Fprev.slice θ) := by
          have hlt_n : η - 1 < n := by omega
          have hnext : commutatorNextEntry (Fprev.slice θ) =
              (F.slice θ).toBoundaryData.cStar Set.univ p (η - 1) 0 := by
            simp [commutatorNextEntry, hlt_n]
            rfl
          have hbs2c : ((F.slice θ).c idxPrev : WithTop ℝ) =
              (F.slice θ).toBoundaryData.cStar Set.univ p (η - 1) 0 :=
            (F.slice θ).bs2_c idxPrev (by dsimp [idxPrev]; omega) (by dsimp [idxPrev]; omega)
          have hget := congrArg (fun T : WeightTuple η => T.get ⟨η - 1, by omega⟩)
            (hHyp.slice_ctype θ).1
          rw [commutatorMultitypeV_get,
            commutatorEntry_of_between (F.slice θ) idxPrev
              (by dsimp [idxPrev]; omega) (by dsimp [idxPrev]; omega),
            Weight.prefixTuple_get_of_lt _ ⟨η - 1, by omega⟩ (by omega)] at hget
          rw [hnext, ← hbs2c, hget, hμ₀_eq,
            Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite idxPrev)]
        exact ⟨hcm_eq, hnext_eq⟩
      have hnorm_prev : Fprev.IsNormalized := by
        obtain ⟨W⟩ := hHyp.norm
        exact ⟨{
          hpv := by omega
          hvn := by omega
          f := W.f
          noPure := fun i hi => W.noPure i (by omega)
          dep_base := W.dep_base
          eq_rk := fun k hk1 hklt => W.eq_rk k hk1 (by omega)
          eq_r1 := W.eq_r1
        }⟩
      have hHyp_prev : Thm64Hyp Λ₀ ε μ₀ Λprev Fprev := {
        hvn_lt := by omega
        std := hHyp.std
        eps_pos := hHyp.eps_pos
        homog := hFprev_hom
        lam_ge := hlam_ge_prev
        tail_eq := htail_prev
        slice_ctype := hslice_prev
        norm := hnorm_prev
        psh := hHyp.psh
      }
      have hconcl_prev := hlvl.thm64_prev hge Λ₀ ε μ₀ Λprev Fprev hHyp_prev
      intro θ
      have hr1_mem := (hconcl_prev θ).2.1
      have hrec0_prev : Λprev.recip ⟨0, (Fprev.slice θ).hn⟩ = 1 := by
        rw [Weight.recip_apply, (hconcl_prev θ).1.1 _, wtRecip_one]
      rw [hrec0_prev] at hr1_mem
      have hrec_eq : Λprev.recip = recipMu μ₀ := recip_eq_recipMu htail_prev_η
      rw [hrec_eq] at hr1_mem
      have hfn : paramSlice (Poly.toFnParam rPoly) θ =
          cplx ((Fprev.slice θ).r ⟨0, (Fprev.slice θ).hn⟩) := by
        funext z
        exact (congrFun hrPoly_fn (z, θ)).symm
      rwa [hfn]
    · have hη_eq : η = p + 1 := by have := F.hpv; omega
      have hμ₀_eq : μ₀ = 3 := by simp [μ₀, hge]
      rw [hμ₀_eq]
      intro θ
      have hr1_bq : cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass (recipMu 3) 1 := by
        clear stepG11 hle_μ₀ h3_μ₀ μ₀ hμ₀_eq
        subst hη_eq
        dsimp only [recipMu]
        obtain ⟨_, Λ₃, htail₃, _, hA₃⟩ :=
          baseQuadratic hHyp.hvn_lt hHyp.std hHyp.eps_pos F hHyp.homog hHyp.norm hHyp.psh
        have hrec_eq : Λ₃.recip = fun i : Fin n => if i.val < p + 1 then Λ₀.recip i else (3 : ℝ)⁻¹ :=
          recip_eq_recipMu htail₃
        simpa [hrec_eq] using hA₃ θ
      have hfn : paramSlice (Poly.toFnParam rPoly) θ = cplx ((F.slice θ).r ⟨0, F.hn⟩) := by
        funext z
        exact (congrFun hrPoly_fn (z, θ)).symm
      rwa [hfn]
  by_cases hlam_le : lam ≤ μ₀
  · -- Step (G2): Small `lam ≤ μ₀`.
    have stepG2 : ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ.recip 1 := by
      have h1_idx : 1 ≤ Λ₀.toRealTuple idxPrev :=
        Λ₀.one_le_toRealTuple (hHyp.std.isFinite idxPrev)
      have hlam_pos : 0 < lam := by linarith [hHyp.lam_ge]
      have hrec_le : ∀ i : Fin n, recipMu μ₀ i ≤ Λ.recip i := by
        intro i
        by_cases hi : i.val < η
        · simp [recipMu, hi, Weight.recip_apply, hHyp.tail_eq.eq_of_lt hi]
        · simp only [recipMu, hi, ↓reduceIte, Weight.recip_apply,
            hHyp.tail_eq.eq_of_ge (not_lt.mp hi), wtRecip_coe]
          exact inv_anti₀ hlam_pos hlam_le
      have hwt_le : ∀ α β : Fin n → ℕ, wt (recipMu μ₀) α β ≤ wt Λ.recip α β := by
        intro α β
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hrec_le i) (by positivity)
      intro θ
      obtain ⟨hsm, hvan⟩ := stepG1.2.2 θ
      have hfn : cplx ((F.slice θ).r ⟨0, F.hn⟩) = paramSlice (Poly.toFnParam rPoly) θ := by
        funext z
        exact congrFun hrPoly_fn (z, θ)
      rw [hfn]
      exact ⟨hsm, fun α β hlt => hvan α β (lt_of_le_of_lt (hwt_le α β) hlt)⟩
    exact stepG11 stepG2
  · -- Step (G3): Critical tail weight `J` from `Jinterval`.
    have hμ₀_lt_lam : μ₀ < lam := lt_of_not_ge hlam_le
    have stepG3 :
        (∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ.recip 1) ∨
        ∃ (lam' : ℝ) (Λ' : Weight n),
          μ₀ ≤ lam' ∧
          lam' < lam ∧
          IsTailReplacedWeight η Λ₀ lam' Λ' ∧
          Λ'.InGammaNV (η + 1) ∧
          (∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ'.recip 1) ∧
          ∃ α₀ β₀ : Fin n → ℕ,
            (∃ θ : Cn N, Poly.zcoeff (Poly.slice rPoly θ) α₀ β₀ ≠ 0) ∧
            (∃ γ δ : Fin N → ℕ, Poly.zcoeffParam rPoly α₀ β₀ γ δ ≠ 0) ∧
            1 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => η ≤ i.val), (α₀ i + β₀ i)) ∧
            wt Λ'.recip α₀ β₀ = 1 := by
      have hJ := Jinterval hη1 hηn rPoly hHyp.std.isFinite stepG1.1 stepG1.2.2
      have hfrom_J : ∀ {μ : ℝ},
          (∀ θ : Cn N, paramSlice (Poly.toFnParam rPoly) θ ∈ Aclass (recipMu μ) 1) →
          ∀ {W : Weight n}, IsTailReplacedWeight η Λ₀ μ W →
            ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass W.recip 1 := by
        intro μ hA W htail θ
        have hfn : cplx ((F.slice θ).r ⟨0, F.hn⟩) = paramSlice (Poly.toFnParam rPoly) θ := by
          funext z; exact congrFun hrPoly_fn (z, θ)
        rw [hfn, recip_eq_recipMu htail]
        exact hA θ
      rcases hJ with hIci | ⟨lam', Λ', hμ₀_le, hJ_eq, htail', hNV', α₀, β₀, hslice, hparam, hdeg, hwt⟩
      · left
        have hmem : lam ∈ Set.Ici μ₀ := le_of_lt hμ₀_lt_lam
        rw [← hIci] at hmem
        exact hfrom_J hmem.2 hHyp.tail_eq
      · by_cases hlam_le' : lam ≤ lam'
        · left
          have hmem : lam ∈ Set.Icc μ₀ lam' := ⟨le_of_lt hμ₀_lt_lam, hlam_le'⟩
          rw [← hJ_eq] at hmem
          exact hfrom_J hmem.2 hHyp.tail_eq
        · right
          have hmem : lam' ∈ Set.Icc μ₀ lam' := ⟨hμ₀_le, le_rfl⟩
          rw [← hJ_eq] at hmem
          exact ⟨lam', Λ', hμ₀_le, lt_of_not_ge hlam_le', htail', hNV',
            hfrom_J hmem.2 htail', α₀, β₀, hslice, hparam, hdeg, hwt⟩
    rcases stepG3 with hr1_lam | ⟨lam', Λ', hμ₀_le, hlam'_lt, htail', hNV', hr1_Λ',
        α₀, β₀, hαβ_slice, hαβ_param, htail_deg, hwt_eq⟩
    · exact stepG11 hr1_lam
    · -- Step (G4): `F.slice θ ∈ 𝒜_{p, n - η}(Λ')` for all `θ`.
      have h3_lam' : 3 ≤ lam' := le_trans stepG1.2.1 hμ₀_le
      have hstd' : IsStandardWeight p Λ' := htail'.isStandardWeight F.hpv hHyp.std h3_lam'
      have hfin' : Λ'.IsFinite := hstd'.isFinite
      have stepG4 : ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p η Λ' := by
        intro θ
        have hW' : HypW p Λ' :=
          HypW.of_hasBaseWeights (F.hpv.trans (le_of_lt hηn)) hstd'.hasBaseWeights (fun _ => hstd'.three_le)
        have hC' : commutatorMultitypeV (F.slice θ) = Λ'.prefixTuple η := by
          rw [(hHyp.slice_ctype θ).1, htail'.prefixTuple_eq]
        have hrec0' : Λ'.recip ⟨0, (F.slice θ).hn⟩ = 1 := by
          rw [Weight.recip_apply, hstd'.hasBaseWeights.1 _, wtRecip_one]
        refine ⟨hstd'.hasBaseWeights, ?_, (prop36 Λ' (F.slice θ) hW' (hr1_Λ' θ) hC').1⟩
        rw [hrec0']
        exact hr1_Λ' θ
      -- Step (G5): Truncation family `Ftilde` w.r.t. `Λ'`.
      have stepG5 :
          ∃ Ftilde : ParamFamily n N p η,
            Ftilde ∈ HomogParamFamily n N p η Λ₀.recip ε ∧
            (∀ θ : Cn N,
              Ftilde.slice θ ∈ HomogeneousSystem p η Λ' ∧
              commutatorMultitypeV (Ftilde.slice θ) = Λ₀.prefixTuple η ∧
              HomogListsVanishAtZero hηn Λ' (Ftilde.slice θ)) ∧
            IsPshParam (Ftilde.r ⟨0, Ftilde.hn⟩) ∧
            Ftilde.IsNormalized ∧
            Ftilde.slice 0 ∈ NormalizedSystem p η Λ₀ ∧
            (∃ Ptilde : Poly (Fin n ⊕ Fin N),
              cplx (Ftilde.r ⟨0, Ftilde.hn⟩) = Poly.toFnParam Ptilde ∧
              ∀ α β γ δ,
                wt Λ'.recip α β = 1 →
                  Poly.zcoeffParam Ptilde α β γ δ = Poly.zcoeffParam rPoly α β γ δ) := by
        have hlam'_max : max (Λ₀.toRealTuple idxPrev) 3 ≤ lam' :=
          le_trans (max_le stepG1.1 stepG1.2.1) hμ₀_le
        obtain ⟨Ftilde, _, _, ⟨hFt_hom, hFt_slice⟩, hFt_van, hFt_psh, hFt_norm,
            P, Ptilde, hP_fn, hPt_fn, hPt_coeff⟩ :=
          truncFamily hηn hHyp.std hHyp.eps_pos F hHyp.homog Λ' htail' hlam'_max
            stepG4 (fun θ => (hHyp.slice_ctype θ).1)
        obtain ⟨hnorm_Ft, _, hnorm_slice0⟩ := hFt_norm hHyp.norm
        have hP_eq : P = rPoly := Poly.toFnParam_injective (hP_fn.symm.trans hrPoly_fn)
        subst hP_eq
        refine ⟨Ftilde, hFt_hom, fun θ => ?_, hFt_psh hHyp.psh, hnorm_Ft, (hnorm_slice0 hHyp.psh).1,
          Ptilde, hPt_fn, hPt_coeff⟩
        have hnext_lt : ((lam' : ℝ) : WithTop ℝ) < commutatorNextEntry (F.slice θ) :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlam'_lt) (hHyp.slice_ctype θ).2
        exact ⟨(hFt_slice θ).1, (hFt_slice θ).2, hFt_van θ hnext_lt⟩
      obtain ⟨Ftilde, hFtilde_hom, hFtilde_slice, hpsh_tilde, hnorm_tilde, hslice0_norm,
          Ptilde, hPtilde_fn, hPtilde_eq⟩ := stepG5
      -- Step (G6): Normalizing map `Φ ∈ 𝒦(Λ*)` from `prop67`.
      have stepG6 :
          ∃ Φ : Cn n × Cn N → Cn n,
            Φ ∈ Ls.kmaps N ∧
            (∀ θ : Cn N, Normalized p η ((Ftilde.toParamData.pullback Φ).sliceData θ)) ∧
            paramSlice Φ 0 = id ∧
            (∀ k : Fin n, η ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k) ∧
            (∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
              DependsOnZParamFrom (k.val + 1) τ ∧
              ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k + Poly.toFnParam τ (w, θ)) ∧
            (∀ θ : Cn N, paramSlice Φ θ ∈ Λ'.kmaps) := by
        have hFt_hom_Ls : Ftilde ∈ Ls.homogFamily N p η := by
          simpa [Ls, ParamWeight.homogFamily, Thm64Hyp.paramWeight] using hFtilde_hom
        have hLs_recip : Ls.recip = Λ₀.recip :=
          ParamWeight.recip_ofWeight hHyp.std.isFinite hHyp.eps_pos
        have hprop67 := (prop67 hN hHyp.std hHyp.eps_pos hFt_hom_Ls
          (IsPshParam.slice hpsh_tilde 0)).2 hslice0_norm.2.2.2
        obtain ⟨Φ, ⟨hΦ_kmaps, _, _, _, ⟨_, hΦ_norm⟩⟩, hΦ_zero, hΦ_tail, hΦ_tri, hΦ_nat⟩ := hprop67
        let Λnat : CnWeight n := CnWeight.ofWeight hfin'
        have hΛnat_lt : ∀ j : Fin n, j.val < η → Λnat j = Ls.lam j := by
          intro j hj
          change Λ'.toRealTuple j = Λ₀.toRealTuple j
          rw [← WithTop.coe_eq_coe, Λ'.coe_toRealTuple_of_ne_top (hfin' j),
            Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite j)]
          exact htail'.eq_of_lt hj
        have hΛnat_mem : ∀ θ : Cn N,
            cplx ((Ftilde.slice θ).r ⟨0, Ftilde.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
            ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
              cplx ((Ftilde.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k) := by
          intro θ
          obtain ⟨hr1', hrk', _⟩ := (isHomogRelativeTo_univ_iff Λ' (Ftilde.slice θ)).mp
            (hFtilde_slice θ).1.2
          have hrec_nat : Λnat.recip = Λ'.recip := CnWeight.recip_ofWeight hfin'
          have hrec0' : Λ'.recip ⟨0, Ftilde.hn⟩ = 1 := by
            rw [Weight.recip_apply, htail'.eq_of_lt (Nat.zero_lt_of_lt F.hpv),
              hHyp.std.hasBaseWeights.1 F.hn, wtRecip_one]
          refine ⟨?_, fun k hk1 hkη => ?_⟩
          · rw [hrec_nat, ← hrec0']
            exact hr1'
          · have hreck : Λ'.recip k = Ls.recip k := by
              rw [hLs_recip, Weight.recip_apply, htail'.eq_of_lt hkη]
              rfl
            rw [hrec_nat, ← hreck]
            exact hrk' k hk1 hkη
        have hΦ_nat_kmaps : ∀ θ : Cn N, paramSlice Φ θ ∈ Λ'.kmaps := by
          intro θ
          rw [← CnWeight.kmaps_ofWeight hfin']
          exact hΦ_nat Λnat hΛnat_lt hΛnat_mem θ
        exact ⟨Φ, hΦ_kmaps, hΦ_norm, hΦ_zero, hΦ_tail, hΦ_tri, hΦ_nat_kmaps⟩
      obtain ⟨Φ, hΦ_kmaps, hΦ_norm, hΦ_zero, hΦ_tail, hΦ_tri, hΦ_slice_kmaps⟩ := stepG6
      -- Step (G7): Theorem 6.1 on each slice `ℬ^♭(θ) = Φ_θ^*(ℬ̃_η(θ))`.
      have stepG7 :
          ∀ (θ : Cn N) (w : Cn n) (k : Fin n),
            k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < η) →
            Ftilde.r k (Φ (w, θ), θ) = Ftilde.r k (Φ (zHead η w, θ), θ) := by
        intro θ w k hk
        obtain ⟨Bflat, hB_data, hB_hom, hB_cm, _, hB_psh_imp⟩ :=
          (lem52 hfin' hstd'.hasBaseWeights).1 (Ftilde.slice θ) (hFtilde_slice θ).1
            (paramSlice Φ θ) (hΦ_slice_kmaps θ)
        have hB_norm : Normalized p η Bflat.toBoundaryData := by
          rw [hB_data]
          exact hΦ_norm θ
        have hB_psh : IsPshOn Set.univ (Bflat.r ⟨0, Bflat.hn⟩) :=
          hB_psh_imp (IsPshParam.slice hpsh_tilde θ)
        have hB_ctype : commutatorMultitypeV Bflat = Λ'.prefixTuple η := by
          ext i
          have hi_lt : i.val < η := i.isLt
          have hget := congrArg (fun T : WeightTuple n => T.get ⟨i.val, lt_trans hi_lt hηn⟩) hB_cm
          rw [commutatorMultitype_get, commutatorMultitype_get] at hget
          rw [commutatorMultitypeV_get, hget]
          have hget2 := congrArg (fun T : WeightTuple η => T.get i) (hFtilde_slice θ).2.1
          rw [commutatorMultitypeV_get,
            Weight.prefixTuple_get_of_lt _ i (lt_trans hi_lt hηn)] at hget2
          rw [hget2, Weight.prefixTuple_get_of_lt _ i (lt_trans hi_lt hηn), htail'.eq_of_lt hi_lt]
        have hFt_ctype' : commutatorMultitypeV (Ftilde.slice θ) = Λ'.prefixTuple η := by
          rw [(hFtilde_slice θ).2.1, htail'.prefixTuple_eq]
        have hB_van : HomogListsVanishAtZero hηn Λ' Bflat := by
          rw [homogListsVanishAtZero_iff_c hηn hfin' hB_ctype]
          have hFt_c := (homogListsVanishAtZero_iff_c hηn hfin' hFt_ctype').mp
            (hFtilde_slice θ).2.2
          have htransfer := homListTransfer hηn hfin' hNV' (hFtilde_slice θ).1
            (hΦ_slice_kmaps θ) hFt_c
          intro wd X hord hadm hX hsat
          have hadm' : wd.IsAdmissible p ⟨η, hηn⟩ ((Ftilde.slice θ).toBoundaryData.pullback
              (paramSlice Φ θ)).c := by
            rw [← hB_data]; exact hadm
          have hsat' : ((Ftilde.slice θ).toBoundaryData.pullback (paramSlice Φ θ)).SatisfiesTOn
              p η (Nat.zero_lt_of_lt hηn) Set.univ X := by
            rw [← hB_data]; exact hsat
          have hres := htransfer wd X hord hadm' hX hsat'
          simpa [hB_data] using hres
        have h61_hyp : Thm61Hyp Λ' Bflat := {
          hvn_lt := hηn
          std := hstd'
          inGammaNV := hNV'
          homog := hB_hom
          norm := hB_norm
          psh := hB_psh
          ctype_eq := hB_ctype
          lists_vanish := hB_van
        }
        obtain ⟨hconcl0, hconclk⟩ := hlvl.thm61_curr Λ' Bflat h61_hyp
        have hBr_eq : ∀ u : Cn n, Bflat.r k u = Ftilde.r k (Φ (u, θ), θ) := by
          intro u
          rw [hB_data]
          rfl
        rw [← hBr_eq w, ← hBr_eq (zHead η w)]
        rcases hk with hk0 | ⟨hk1, hkη⟩
        · have hk_eq : k = ⟨0, Bflat.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact hconcl0 w
        · exact hconclk k hk1 hkη w
      -- Step (G8): Holomorphy of `Φ` via Lemma 9.1 (`lem91`).
      have stepG8 :
          Differentiable ℂ Φ ∧
          ∀ i : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip i),
            q.IsHolomorphic ∧ (fun x => Φ x i) = Poly.toFnParam q := by
        let Λ'cn : CnWeight n := CnWeight.ofWeight hfin'
        have hΛ'cn_eq : ∀ j : Fin n, Λ'cn j = if j.val < η then Λ₀.toRealTuple j else lam' := by
          intro j
          change Λ'.toRealTuple j = _
          by_cases hj : j.val < η
          · simp only [hj, ↓reduceIte]
            rw [← WithTop.coe_eq_coe, Λ'.coe_toRealTuple_of_ne_top (hfin' j),
              Λ₀.coe_toRealTuple_of_ne_top (hHyp.std.isFinite j)]
            exact htail'.eq_of_lt hj
          · simp only [hj, ↓reduceIte]
            exact htail'.toRealTuple_of_ge (not_lt.mp hj)
        have hlam'_prev : Λ₀.toRealTuple ⟨η - 1, by omega⟩ ≤ lam' :=
          le_trans stepG1.1 hμ₀_le
        have hLs_recip : Ls.recip = Λ₀.recip :=
          ParamWeight.recip_ofWeight hHyp.std.isFinite hHyp.eps_pos
        have hFt_r1_hi : cplx (Ftilde.r ⟨0, Ftilde.hn⟩) ∈ Ls.hclassFn N 1 := by
          rw [ParamWeight.hclassFn, hLs_recip, ← hrec0]
          exact hFtilde_hom.1
        have hFt_r1_hii : ∀ θ : Cn N,
            cplx (paramSlice (Ftilde.r ⟨0, Ftilde.hn⟩) θ) ∈ Aclass Λ'cn.recip 1 := by
          intro θ
          have hmem := (hFtilde_slice θ).1.1.2.1
          have hrec0' : Λ'.recip ⟨0, (Ftilde.slice θ).hn⟩ = 1 := by
            rw [Weight.recip_apply, htail'.eq_of_lt (Nat.zero_lt_of_lt F.hpv),
              hHyp.std.hasBaseWeights.1 F.hn, wtRecip_one]
          rw [hrec0'] at hmem
          have hrec_eq : Λ'cn.recip = Λ'.recip := CnWeight.recip_ofWeight hfin'
          rw [hrec_eq]
          exact hmem
        have hFt_hiii : Ftilde.r ⟨0, Ftilde.hn⟩ (0, 0) = 0 ∧
            fderiv ℝ (paramSlice (Ftilde.r ⟨0, Ftilde.hn⟩) 0) 0 ≠ 0 ∧
            NF (paramSlice (Ftilde.r ⟨0, Ftilde.hn⟩) 0) (Λ₀.prefixTuple η) := by
          refine ⟨(Ftilde.slice 0).r1_zero,
            (Ftilde.slice 0).r1_def.dr_ne 0 (Set.mem_univ 0), ?_⟩
          have hsm : SmoothNear (paramSlice (Ftilde.r ⟨0, Ftilde.hn⟩) 0) 0 :=
            SmoothNear.of_contDiff (contDiffOn_univ.mp (Ftilde.slice 0).r1_def.smooth) 0
          exact (NFsources hsm (Ftilde.slice 0).r1_zero
            ((Ftilde.slice 0).r1_def.dr_ne 0 (Set.mem_univ 0))).2.1 hηn (Ftilde.slice 0)
            ⟨Λ₀, hHyp.std.isFinite, rfl⟩ rfl (hFtilde_slice 0).2.1
        have hΦ_hv : ∀ θ : Cn N, paramSlice Φ θ ∈ Λ'cn.kmaps := by
          intro θ
          rw [CnWeight.kmaps_ofWeight hfin']
          exact hΦ_slice_kmaps θ
        have hΦ_hviii₀ :
            lam' < Λ₀.toRealTuple ⟨η, hηn⟩ ∨
            ∀ i : Fin n, i.val < η →
              ∃ p : Poly (Fin n),
                (fun w => Φ (w, 0) i) = Poly.toFn p ∧
                DependsOnZ {j : Fin n | j.val < η} p := by
          right
          intro i hi
          refine ⟨Poly.z i, funext fun w => ?_, fun α β hc j hj => ?_⟩
          · have hw : Φ (w, 0) = w := congrFun hΦ_zero w
            simp [hw, Poly.toFn]
          · rw [zcoeff_z_eq] at hc
            split_ifs at hc with hab
            · have hij : j ≠ i := fun h => hj (by dsimp; rw [h]; exact hi)
              rw [hab.1, hab.2]
              simp [hij]
            · exact absurd rfl hc
        exact lem91 hN hη1 hηn hHyp.std.isFinite hHyp.eps_pos hlam'_prev Λ'cn hΛ'cn_eq
          hpsh_tilde hFt_r1_hi hFt_r1_hii hFt_hiii hΦ_kmaps hΦ_hv hΦ_tail
          (fun θ w => stepG7 θ w ⟨0, Ftilde.hn⟩ (Or.inl rfl)) hΦ_hviii₀
      -- Step (G9): `θ`-independence of `s_k` and inverse `Ψ = Φ⁻¹`.
      have stepG9 :
          ∃ (Ψ : Cn n × Cn N → Cn n) (ψ : Fin n → Poly (Fin n ⊕ Fin N)),
            (∀ (z : Cn n) (θ : Cn N), Φ (Ψ (z, θ), θ) = z) ∧
            (∀ (w : Cn n) (θ : Cn N), Ψ (Φ (w, θ), θ) = w) ∧
            (∀ k : Fin n,
              ψ k ∈ Ls.hclass N (Ls.recip k) ∧
              (ψ k).IsHolomorphic ∧
              DependsOnZParamFrom (k.val + 1) (ψ k) ∧
              Poly.slice (ψ k) 0 = 0 ∧
              (∀ θ : Cn N, Poly.toFnParam (ψ k) (0, θ) = 0) ∧
              (∀ (z : Cn n) (θ : Cn N), Ψ (z, θ) k = z k + Poly.toFnParam (ψ k) (z, θ))) ∧
            (∀ k : Fin n, η ≤ k.val → ψ k = 0) ∧
            (∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < η) →
              ∀ (z : Cn n) (θ : Cn N), Ftilde.r k (z, θ) = Ftilde.r k (Ψ (z, θ), 0)) := by
        have hLs_recip : Ls.recip = Λ₀.recip :=
          ParamWeight.recip_ofWeight hHyp.std.isFinite hHyp.eps_pos
        choose q hq_hom hq_hol hq_fn using stepG8.2
        have hΦ_tri' := hΦ_tri
        choose τ hτ_dep hτ_fn using hΦ_tri'
        have hτ_hol : ∀ k : Fin n, (τ k).IsHolomorphic := by
          intro k
          have hfn : Poly.toFnParam (τ k) = Poly.toFnParam (q k - Poly.zParam k) := by
            funext ⟨w, θ⟩
            have h1 := hτ_fn k w θ
            have h2 := congrFun (hq_fn k) (w, θ)
            symm
            dsimp only [Poly.toFnParam] at h1 h2 ⊢
            rw [Poly.zeval, map_sub]
            simp only [Poly.zParam, Poly.z, MvPolynomial.eval_X, Sum.elim_inl]
            rw [← Poly.zeval, ← h2, h1]
            ring
          rw [Poly.toFnParam_injective hfn]
          exact isHolomorphic_sub (hq_hol k) (isHolomorphic_zParam k)
        obtain ⟨Ψ, _, hΨ_rec, hΦΨ, hΨΦ, hΨ_inv, hΨ_tail⟩ := unitriangular.2.1 Φ hΦ_tri
        obtain ⟨Ψ', hΨ'_kmaps, _, _, _, hΨ'_inv, _⟩ := KmapInv Ls hΦ_kmaps
        have hΨ_kmaps : Ψ ∈ Ls.kmaps N := by rwa [hΨ_inv, ← hΨ'_inv]
        choose pΨ hpΨ_hom _ hpΨ_fn using hΨ_kmaps.1
        have hpΨ_hol_dep : ∀ (m : ℕ) (k : Fin n), n - k.val ≤ m →
            (pΨ k).IsHolomorphic ∧ DependsOnZParamFrom (k.val + 1) (pΨ k - Poly.zParam k) := by
          intro m
          induction m with
          | zero =>
            intro k hk
            have := k.isLt
            omega
          | succ m ih =>
            intro k hk
            let S : Set (Fin n) := {j : Fin n | k.val + 1 ≤ j.val}
            have hIH : ∀ j ∈ S, (pΨ j).IsHolomorphic ∧ DependsOnZParam S (pΨ j) := by
              intro j hj
              have hj_lt : n - j.val ≤ m := by
                have : k.val + 1 ≤ j.val := hj
                have := j.isLt
                omega
              obtain ⟨hj_hol, hj_dep⟩ := ih j hj_lt
              refine ⟨hj_hol, ?_⟩
              have hj_sub : {i : Fin n | j.val + 1 ≤ i.val} ⊆ S := fun i hi => by
                change k.val + 1 ≤ i.val
                have : j.val + 1 ≤ i.val := hi
                have : k.val + 1 ≤ j.val := hj
                omega
              have heq_p : pΨ j = Poly.zParam j + (pΨ j - Poly.zParam j) := by ring
              rw [heq_p]
              exact DependsOnZParam.add (dependsOnZParam_zParam hj) (hj_dep.mono hj_sub)
            obtain ⟨hP_hol, hP_dep, hP_fn⟩ := substHolTail_props (hτ_hol k) (hτ_dep k)
              (fun j hj => (hIH j hj).1) (fun j hj => (hIH j hj).2)
            let P := MvPolynomial.aeval
              (Sum.elim (Sum.elim (fun j => if j ∈ S then pΨ j else 0) Poly.theta)
                (Sum.elim (fun _ => 0) Poly.thetabar)) (τ k)
            have hpΨ_eq : pΨ k = Poly.zParam k - P := by
              apply Poly.toFnParam_injective
              funext ⟨w, θ⟩
              have h1 := congrFun (hpΨ_fn k) (w, θ)
              have h2 := hΨ_rec τ (fun j => ⟨hτ_dep j, hτ_fn j⟩) k w θ
              have h3 := hP_fn (Ψ (w, θ)) w θ fun j _ => congrFun (hpΨ_fn j) (w, θ)
              symm
              dsimp only [Poly.toFnParam] at h1 h2 h3 ⊢
              rw [Poly.zeval, map_sub]
              simp only [Poly.zParam, Poly.z, MvPolynomial.eval_X, Sum.elim_inl]
              rw [← Poly.zeval, ← h1, h2, h3]
            refine ⟨?_, ?_⟩
            · rw [hpΨ_eq]
              exact isHolomorphic_sub (isHolomorphic_zParam k) hP_hol
            · rw [hpΨ_eq, show Poly.zParam k - P - Poly.zParam k = -P by ring,
                ← neg_one_smul ℂ P]
              exact dependsOnZParam_smul (-1) hP_dep
        let ψ : Fin n → Poly (Fin n ⊕ Fin N) := fun k => pΨ k - Poly.zParam k
        have hψ_props : ∀ k : Fin n,
            ψ k ∈ Ls.hclass N (Ls.recip k) ∧
            (ψ k).IsHolomorphic ∧
            DependsOnZParamFrom (k.val + 1) (ψ k) ∧
            Poly.slice (ψ k) 0 = 0 ∧
            (∀ θ : Cn N, Poly.toFnParam (ψ k) (0, θ) = 0) ∧
            (∀ (z : Cn n) (θ : Cn N), Ψ (z, θ) k = z k + Poly.toFnParam (ψ k) (z, θ)) := by
          intro k
          obtain ⟨hp_hol, hp_dep⟩ := hpΨ_hol_dep (n - k.val) k le_rfl
          have hz_hom : (Poly.zParam k : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip k) := by
            simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z,
              paramWt] using
              (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt Ls.recip Ls.eps)
                (paramWt Ls.recip Ls.eps)) (Sum.inl (Sum.inl k)))
          have hψ_hom : ψ k ∈ Ls.hclass N (Ls.recip k) := by
            rw [show ψ k = pΨ k + (-1 : ℂ) • Poly.zParam k by
              dsimp [ψ]; rw [sub_eq_add_neg, neg_one_smul]]
            exact HclassParam.add (hpΨ_hom k) (HclassParam.smul (-1) hz_hom)
          have hψ_hol : (ψ k).IsHolomorphic := isHolomorphic_sub hp_hol (isHolomorphic_zParam k)
          have hψ_fn : ∀ (z : Cn n) (θ : Cn N),
              Ψ (z, θ) k = z k + Poly.toFnParam (ψ k) (z, θ) := by
            intro z θ
            have h1 := congrFun (hpΨ_fn k) (z, θ)
            dsimp [ψ, Poly.toFnParam] at h1 ⊢
            rw [Poly.zeval, map_sub]
            simp only [Poly.zParam, Poly.z, MvPolynomial.eval_X, Sum.elim_inl]
            rw [← Poly.zeval, ← h1]
            ring
          have hψ_slice0 : Poly.slice (ψ k) 0 = 0 := by
            apply Poly.toFn_injective
            funext z
            rw [Poly.toFn_slice, paramSlice_apply]
            have hΨ0 : Ψ (z, 0) = z := by
              calc Ψ (z, 0) = Ψ (Φ (z, 0), 0) := by
                    have hz : paramSlice Φ 0 z = z := congrFun hΦ_zero z
                    exact congrArg (fun u => Ψ (u, 0)) hz.symm
                _ = z := hΨΦ z 0
            have hzk := congrArg (fun u : Cn n => u k) hΨ0
            rw [hψ_fn z 0] at hzk
            change Poly.toFnParam (ψ k) (z, 0) = 0
            have : z k + Poly.toFnParam (ψ k) (z, 0) = z k := hzk
            simpa using this
          have hψ_zero : ∀ θ : Cn N, Poly.toFnParam (ψ k) (0, θ) = 0 := by
            intro θ
            have hΦ0 : Φ (0, θ) = 0 := hΦ_kmaps.2.1 θ
            have hΨ0 : Ψ (0, θ) = 0 := by
              calc Ψ (0, θ) = Ψ (Φ (0, θ), θ) := by rw [hΦ0]
                _ = 0 := hΨΦ 0 θ
            have hk0 := congrArg (fun u : Cn n => u k) hΨ0
            rw [hψ_fn 0 θ] at hk0
            simpa using hk0
          exact ⟨hψ_hom, hψ_hol, hp_dep, hψ_slice0, hψ_zero, hψ_fn⟩
        have hψ_tail : ∀ k : Fin n, η ≤ k.val → ψ k = 0 := by
          intro k hk
          apply Poly.toFnParam_injective
          funext ⟨w, θ⟩
          have h1 := (hψ_props k).2.2.2.2.2 w θ
          have h2 := hΨ_tail η hΦ_tail k hk w θ
          rw [h2] at h1
          have : w k + Poly.toFnParam (ψ k) (w, θ) = w k := h1.symm
          simpa using this
        have hr_inv : ∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < η) →
            ∀ (z : Cn n) (θ : Cn N), Ftilde.r k (z, θ) = Ftilde.r k (Ψ (z, θ), 0) := by
          intro k hk z θ
          have hrk_Ft : cplx (Ftilde.r k) ∈ Ls.hclassFn N (Ls.recip k) := by
            rw [ParamWeight.hclassFn, hLs_recip]
            rcases hk with hk0 | ⟨hk1, hkη⟩
            · have hk_eq : k = ⟨0, Ftilde.hn⟩ := Fin.ext hk0
              rw [hk_eq]
              exact hFtilde_hom.1
            · exact hFtilde_hom.2.1 k hk1 hkη
          have hsk_mem : (fun x : Cn n × Cn N => cplx (Ftilde.r k) (Φ x, x.2)) ∈
              Ls.hclassFn N (Ls.recip k) :=
            (pullbackClasses Ls hΦ_kmaps).1 (Ls.recip k) (cplx (Ftilde.r k)) hrk_Ft
          obtain ⟨Sk, hSk_hom, hSk_fn⟩ := hsk_mem
          have hSk_zHead : ∀ (w : Cn n) (θ' : Cn N),
              Poly.toFnParam Sk (w, θ') = Poly.toFnParam Sk (zHead η w, θ') := by
            intro w θ'
            rw [← congrFun hSk_fn (w, θ'), ← congrFun hSk_fn (zHead η w, θ')]
            change ((Ftilde.r k (Φ (w, θ'), θ') : ℝ) : ℂ) =
              ((Ftilde.r k (Φ (zHead η w, θ'), θ') : ℝ) : ℂ)
            rw [stepG7 θ' w k hk]
          have hSk_slice : ∀ θ' : Cn N, Poly.slice Sk θ' ∈ Hclass Λ'.recip (Ls.recip k) := by
            intro θ'
            obtain ⟨Bflat, hB_data, hB_hom, _, _, _⟩ :=
              (lem52 hfin' hstd'.hasBaseWeights).1 (Ftilde.slice θ') (hFtilde_slice θ').1
                (paramSlice Φ θ') (hΦ_slice_kmaps θ')
            obtain ⟨hr1', hrk', _⟩ := (isHomogRelativeTo_univ_iff Λ' Bflat).mp hB_hom.2
            have hk_lt_η : k.val < η := by rcases hk with hk0 | ⟨_, hkη⟩; omega; exact hkη
            have hreck : Λ'.recip k = Ls.recip k := by
              rw [hLs_recip, Weight.recip_apply, htail'.eq_of_lt hk_lt_η]
              exact (Weight.recip_apply Λ₀ k).symm
            have hB_mem : cplx (Bflat.r k) ∈ HclassFn Λ'.recip (Ls.recip k) := by
              rw [← hreck]
              rcases hk with hk0 | ⟨hk1, hkη⟩
              · have hk_eq : k = ⟨0, Bflat.hn⟩ := Fin.ext hk0
                rw [hk_eq]; exact hr1'
              · exact hrk' k hk1 hkη
            obtain ⟨Q, hQ_hom, hQ_fn⟩ := hB_mem
            have hfn_eq : Poly.toFn (Poly.slice Sk θ') = Poly.toFn Q := by
              funext w
              rw [Poly.toFn_slice, paramSlice_apply, ← congrFun hSk_fn (w, θ'), ← congrFun hQ_fn w]
              change cplx (Ftilde.r k) (Φ (w, θ'), θ') = cplx (Bflat.toBoundaryData.r k) w
              rw [hB_data]
              rfl
            rwa [Poly.toFn_injective hfn_eq]
          have hSk_no_theta : ∀ α β γ δ,
              Poly.zcoeffParam Sk α β γ δ ≠ 0 → γ = 0 ∧ δ = 0 := by
            intro α β γ δ hnz
            have htail0 := zcoeffParam_eq_zero_of_toFnParam_zHead η hSk_zHead hnz
            let Λ'cn : CnWeight n := CnWeight.ofWeight hfin'
            have hrec_eq : Λ'cn.recip = Λ'.recip := CnWeight.recip_ofWeight hfin'
            have hSk_slice' : ∀ θ' : Cn N, Poly.slice Sk θ' ∈ Hclass Λ'cn.recip (Ls.recip k) := by
              rw [hrec_eq]
              exact hSk_slice
            have hmon_wt : Λ'cn.monomWt α β = Ls.recip k := by
              by_contra hne
              have h0 := ((monomialCalculus (N := N) Ls Sk 0 (Ls.recip k) 0).2.2.2.2.2.2.1
                Λ'cn).1 hSk_slice' α β γ δ hne
              exact hnz h0
            have hwt_eq' : wt Ls.recip α β = Ls.recip k := by
              have hsum_eq : wt Ls.recip α β = wt Λ'.recip α β := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i.val < η
                · have : Λ'.recip i = Ls.recip i := by
                    rw [hLs_recip, Weight.recip_apply, htail'.eq_of_lt hi]
                    exact (Weight.recip_apply Λ₀ i).symm
                  rw [this]
                · have h0 := htail0 i (not_lt.mp hi)
                  simp [h0.1, h0.2]
              rw [hsum_eq, ← hrec_eq]
              exact hmon_wt
            have hwt_param : wtParam Ls.recip Ls.eps α β γ δ = Ls.recip k :=
              (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip k) Sk).mp hSk_hom α β γ δ hnz
            rw [wtParam_eq, hwt_eq'] at hwt_param
            have hsum0 : (∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps) = 0 := by linarith
            have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin N)),
                0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := fun l _ =>
              div_nonneg (by positivity) (le_of_lt Ls.eps_pos)
            have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
            have hγ0 : γ = 0 := funext fun l => by
              have hlt := hterm0 l (Finset.mem_univ l)
              have hnum : (γ l : ℝ) + (δ l : ℝ) = 0 :=
                (div_eq_zero_iff.mp hlt).resolve_right (ne_of_gt Ls.eps_pos)
              have hcast : (γ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ δ l from Nat.cast_nonneg _]
              exact Nat.cast_eq_zero.mp hcast
            have hδ0 : δ = 0 := funext fun l => by
              have hlt := hterm0 l (Finset.mem_univ l)
              have hnum : (γ l : ℝ) + (δ l : ℝ) = 0 :=
                (div_eq_zero_iff.mp hlt).resolve_right (ne_of_gt Ls.eps_pos)
              have hcast : (δ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ γ l from Nat.cast_nonneg _]
              exact Nat.cast_eq_zero.mp hcast
            exact ⟨hγ0, hδ0⟩
          have hSk_indep : ∀ (w : Cn n) (θ' : Cn N),
              Poly.toFnParam Sk (w, θ') = Poly.toFnParam Sk (w, 0) := by
            intro w θ'
            have hslice_eq : Poly.slice Sk θ' = Poly.slice Sk 0 := by
              have hSk_sum : Sk = ∑ d ∈ Sk.support, MvPolynomial.monomial d (Sk.coeff d) :=
                Sk.as_sum
              conv_lhs => rw [hSk_sum]
              conv_rhs => rw [hSk_sum]
              change Poly.sliceHom θ' (∑ d ∈ Sk.support, MvPolynomial.monomial d (Sk.coeff d)) =
                Poly.sliceHom 0 (∑ d ∈ Sk.support, MvPolynomial.monomial d (Sk.coeff d))
              rw [map_sum, map_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hc : Sk.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
              let α' : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
              let β' : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
              let γ' : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
              let δ' : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
              have hbi : Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') = d := by
                ext s; rcases s with (j | l) | (j | l) <;> rfl
              have hγδ := hSk_no_theta α' β' γ' δ' (by rwa [Poly.zcoeffParam, Poly.zcoeff, hbi])
              have hd_eq : MvPolynomial.monomial d (Sk.coeff d) =
                  MvPolynomial.C (Sk.coeff d) * Poly.zmonoParam α' β' 0 0 := by
                have hbi' : Poly.biIdx (Sum.elim α' 0) (Sum.elim β' 0) = d := by
                  simpa [hγδ.1, hγδ.2] using hbi
                rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, hbi']
              change Poly.slice (MvPolynomial.monomial d (Sk.coeff d)) θ' =
                Poly.slice (MvPolynomial.monomial d (Sk.coeff d)) 0
              rw [hd_eq]
              simp only [Poly.slice_mul, Poly.slice_C, Poly.slice_zmonoParam, Pi.zero_apply,
                pow_zero, Finset.prod_const_one, mul_one]
            have hfn_w := congrArg (fun p : Poly (Fin n) => Poly.toFn p w) hslice_eq
            simpa [Poly.toFn_slice] using hfn_w
          have hres_c : cplx (Ftilde.r k) (z, θ) = cplx (Ftilde.r k) (Ψ (z, θ), 0) := by
            have h1 : cplx (Ftilde.r k) (z, θ) = Poly.toFnParam Sk (Ψ (z, θ), θ) := by
              have := congrFun hSk_fn (Ψ (z, θ), θ)
              dsimp only at this
              rw [hΦΨ z θ] at this
              exact this
            have h2 : cplx (Ftilde.r k) (Ψ (z, θ), 0) = Poly.toFnParam Sk (Ψ (z, θ), 0) := by
              have := congrFun hSk_fn (Ψ (z, θ), 0)
              dsimp only at this
              have hΦ0 : Φ (Ψ (z, θ), 0) = Ψ (z, θ) := congrFun hΦ_zero (Ψ (z, θ))
              rw [hΦ0] at this
              exact this
            rw [h1, hSk_indep (Ψ (z, θ)) θ, ← h2]
          exact congrArg Complex.re hres_c
        exact ⟨Ψ, ψ, hΦΨ, hΨΦ, hψ_props, hψ_tail, hr_inv⟩
      obtain ⟨Ψ, ψ, hΦΨ, hΨΦ, hψ_props, hψ_tail, hr_inv⟩ := stepG9
      -- Step (G10): `Φ = id` and contradiction with `(α₀, β₀)`.
      have stepG10 : False := by
        classical
        have hpv : p + 1 ≤ η := F.hpv
        have hpn : p + 1 ≤ n := by omega
        have hLs_recip : Ls.recip = Λ₀.recip :=
          ParamWeight.recip_ofWeight hHyp.std.isFinite hHyp.eps_pos
        obtain ⟨W⟩ := hnorm_tilde
        obtain ⟨W0⟩ := hslice0_norm.2.2.2
        have hΨ_fn : ∀ (k : Fin n) (z : Cn n) (θ : Cn N),
            Ψ (z, θ) k = Poly.toFnParam (Poly.zParam k + ψ k) (z, θ) := by
          intro k z θ
          rw [(hψ_props k).2.2.2.2.2 z θ, toFnParam_add_local, toFnParam_zParam_local]
        have hψ_const0 : ∀ k : Fin n, Poly.zcoeffParam (ψ k) 0 0 0 0 = 0 := fun k =>
          zcoeffParam_zero_of_toFnParam_zero ((hψ_props k).2.2.2.2.1 0)
        have hψ_zero : ∀ k : Fin n, ψ k = 0 := by
          by_contra hne_all
          let S : Finset (Fin n) := Finset.univ.filter (fun k => ψ k ≠ 0)
          have hS : S.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hS_empty
            apply hne_all
            intro k
            by_contra hk
            have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hS_empty] at hmem
            exact (Finset.notMem_empty k) hmem
          let l : Fin n := S.max' hS
          have hl_mem : l ∈ S := Finset.max'_mem S hS
          have hl_ne : ψ l ≠ 0 := (Finset.mem_filter.mp hl_mem).2
          have hl_lt_η : l.val < η := by
            by_contra hge
            exact hl_ne (hψ_tail l (not_lt.mp hge))
          have hgt_zero : ∀ j : Fin n, l < j → ψ j = 0 := by
            intro j hlj
            by_contra hjne
            have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
            exact absurd (Finset.le_max' S j hjmem) (not_le.mpr hlj)
          have hΨ_gt : ∀ (j : Fin n) (z : Cn n) (θ : Cn N), l < j → Ψ (z, θ) j = z j := by
            intro j z θ hlj
            rw [(hψ_props j).2.2.2.2.2 z θ, hgt_zero j hlj]
            simp [Poly.toFnParam, Poly.zeval]
          by_cases hlp1 : p + 1 ≤ l.val
          · have hinv := hr_inv l (Or.inr ⟨hlp1, hl_lt_η⟩)
            have heq_fn : ∀ (z : Cn n) (θ : Cn N),
                Poly.toFnParam (Poly.zParam l + Poly.zbarParam l + W.f l) (z, θ) =
                Poly.toFnParam ((Poly.zParam l + ψ l + Poly.conjPoly (Poly.zParam l + ψ l)) +
                  liftZPoly (W0.f l)) (z, θ) := by
              intro z θ
              have hL : cplx (Ftilde.r l) (z, θ) =
                  Poly.toFnParam (Poly.zParam l + Poly.zbarParam l + W.f l) (z, θ) := by
                rw [W.eq_rk l hlp1 hl_lt_η z θ, ← add_conj_eq_two_re (z l)]
                simp only [toFnParam_add_local, toFnParam_zParam_local, toFnParam_zbarParam_local]
              have hR : cplx (Ftilde.r l) (Ψ (z, θ), 0) =
                  Poly.toFnParam ((Poly.zParam l + ψ l + Poly.conjPoly (Poly.zParam l + ψ l)) +
                    liftZPoly (W0.f l)) (z, θ) := by
                have hW0_rk := W0.eq_rk l hlp1 (by omega) (Ψ (z, θ))
                change cplx (Ftilde.r l) (Ψ (z, θ), 0) = _ at hW0_rk
                rw [hW0_rk, ← add_conj_eq_two_re (Ψ (z, θ) l)]
                have hW0f : Poly.toFn (W0.f l) (Ψ (z, θ)) = Poly.toFn (W0.f l) z := by
                  refine toFn_eq_of_dependsOnZ (W0.dep_rk l hlp1 (by omega)) fun j hj => ?_
                  have hlj : l < j := Fin.lt_def.mpr hj
                  exact hΨ_gt j z θ hlj
                rw [hW0f, ← toFnParam_liftZPoly (W0.f l) (z, θ), hΨ_fn l z θ]
                simp only [toFnParam_add_local, Poly.toFnParam_conjPoly]
              rw [← hL, ← hR]
              exact congrArg ((↑) : ℝ → ℂ) (hinv z θ)
            have heq_poly := Poly.toFnParam_injective (funext fun ⟨z, θ⟩ => heq_fn z θ)
            have hconj_l : Poly.conjPoly (Poly.zParam l + ψ l) =
                Poly.zbarParam l + Poly.conjPoly (ψ l) := by
              rw [conjPoly_add_param, conjPoly_zParam]
            rw [hconj_l] at heq_poly
            have hψ_add : ψ l + Poly.conjPoly (ψ l) = W.f l - liftZPoly (W0.f l) := by
              have h1 := heq_poly
              calc ψ l + Poly.conjPoly (ψ l)
                  = ((Poly.zParam l + ψ l + (Poly.zbarParam l + Poly.conjPoly (ψ l))) +
                      liftZPoly (W0.f l)) -
                    (Poly.zParam l + Poly.zbarParam l + liftZPoly (W0.f l)) := by ring
                _ = (Poly.zParam l + Poly.zbarParam l + W.f l) -
                    (Poly.zParam l + Poly.zbarParam l + liftZPoly (W0.f l)) := by rw [← h1]
                _ = W.f l - liftZPoly (W0.f l) := by ring
            have hnp : WithoutPureTerms (ψ l + Poly.conjPoly (ψ l)) := by
              rw [hψ_add]
              exact withoutPureTerms_sub (W.noPure l hl_lt_η)
                (withoutPureTerms_liftZPoly (W0.noPure l (by omega)))
            exact hl_ne (eq_zero_of_add_conjPoly_withoutPureTerms
              (hψ_props l).2.1 (hψ_const0 l) hnp)
          · have hlp : l.val ≤ p := by omega
            let idx : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
            have hΨ_tail_p : ∀ (m : Fin n) (z : Cn n) (θ : Cn N),
                p + 1 ≤ m.val → Ψ (z, θ) m = z m := by
              intro m z θ hm
              have hlm : l < m := Fin.lt_def.mpr (by omega)
              exact hΨ_gt m z θ hlm
            have hW0f0 : ∀ (z : Cn n) (θ : Cn N),
                Poly.toFn (W0.f ⟨0, by omega⟩) (Ψ (z, θ)) = Poly.toFn (W0.f ⟨0, by omega⟩) z :=
              fun z θ => toFn_eq_of_dependsOnZ (W0.dep_base ⟨0, by omega⟩ (by simp))
                fun m hm => hΨ_tail_p m z θ hm
            have hW0fi : ∀ (j : Fin p) (z : Cn n) (θ : Cn N),
                Poly.toFn (W0.f (idx j)) (Ψ (z, θ)) = Poly.toFn (W0.f (idx j)) z :=
              fun j z θ => toFn_eq_of_dependsOnZ (W0.dep_base (idx j) (by dsimp [idx]; omega))
                fun m hm => hΨ_tail_p m z θ hm
            let LHS_poly : Poly (Fin n ⊕ Fin N) :=
              (Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
              (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
              W.f ⟨0, by omega⟩ +
              ∑ j : Fin p, (Poly.zParam (idx j) * W.f (idx j) +
                Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j)))
            let RHS_poly : Poly (Fin n ⊕ Fin N) :=
              ((Poly.zParam ⟨0, by omega⟩ + ψ ⟨0, by omega⟩) +
                Poly.conjPoly (Poly.zParam ⟨0, by omega⟩ + ψ ⟨0, by omega⟩)) +
              (∑ j : Fin p, (Poly.zParam (idx j) + ψ (idx j)) *
                Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j))) +
              liftZPoly (W0.f ⟨0, by omega⟩) +
              ∑ j : Fin p, ((Poly.zParam (idx j) + ψ (idx j)) * liftZPoly (W0.f (idx j)) +
                Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j)) *
                  Poly.conjPoly (liftZPoly (W0.f (idx j))))
            have hL_eq : ∀ z θ, cplx (Ftilde.r ⟨0, by omega⟩) (z, θ) =
                Poly.toFnParam LHS_poly (z, θ) := by
              intro z θ
              have hW1 := W.eq_r1 z θ
              change cplx (Ftilde.r ⟨0, by omega⟩) (z, θ) = _ at hW1
              rw [hW1]
              have hre0 : ((2 * (z ⟨0, by omega⟩).re +
                  ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) =
                  (z ⟨0, by omega⟩ + conj (z ⟨0, by omega⟩)) +
                  ∑ j : Fin p, z (idx j) * conj (z (idx j)) := by
                rw [Complex.ofReal_add, add_conj_eq_two_re, Complex.ofReal_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                exact (mul_conj_eq_norm_sq (z (idx j))).symm
              have hre_sum : (∑ j : Fin p,
                  ((2 * (z (idx j) * Poly.toFnParam (W.f (idx j)) (z, θ)).re : ℝ) : ℂ)) =
                  ∑ j : Fin p, (z (idx j) * Poly.toFnParam (W.f (idx j)) (z, θ) +
                    conj (z (idx j)) * conj (Poly.toFnParam (W.f (idx j)) (z, θ))) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← add_conj_eq_two_re, map_mul]
              change ((2 * (z ⟨0, by omega⟩).re + ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) +
                  Poly.toFnParam (W.f ⟨0, by omega⟩) (z, θ) +
                  ∑ j : Fin p, ((2 * (z (idx j) * Poly.toFnParam (W.f (idx j)) (z, θ)).re : ℝ) : ℂ) = _
              rw [hre0, hre_sum]
              dsimp only [LHS_poly]
              simp only [toFnParam_add_local, toFnParam_sum_local, toFnParam_mul_local,
                Poly.toFnParam_conjPoly, toFnParam_zParam_local, toFnParam_zbarParam_local]
            have hR_eq : ∀ z θ, cplx (Ftilde.r ⟨0, by omega⟩) (Ψ (z, θ), 0) =
                Poly.toFnParam RHS_poly (z, θ) := by
              intro z θ
              have hW01 := W0.eq_r1 (Ψ (z, θ))
              change cplx (Ftilde.r ⟨0, by omega⟩) (Ψ (z, θ), 0) = _ at hW01
              rw [hW01]
              have hre0 : ((2 * (Ψ (z, θ) ⟨0, by omega⟩).re +
                  ∑ j : Fin p, ‖Ψ (z, θ) (idx j)‖ ^ 2 : ℝ) : ℂ) =
                  (Ψ (z, θ) ⟨0, by omega⟩ + conj (Ψ (z, θ) ⟨0, by omega⟩)) +
                  ∑ j : Fin p, Ψ (z, θ) (idx j) * conj (Ψ (z, θ) (idx j)) := by
                rw [Complex.ofReal_add, add_conj_eq_two_re, Complex.ofReal_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                exact (mul_conj_eq_norm_sq (Ψ (z, θ) (idx j))).symm
              have hre_sum : (∑ j : Fin p,
                  ((2 * (Ψ (z, θ) (idx j) * Poly.toFn (W0.f (idx j)) (Ψ (z, θ))).re : ℝ) : ℂ)) =
                  ∑ j : Fin p, (Ψ (z, θ) (idx j) * Poly.toFn (W0.f (idx j)) z +
                    conj (Ψ (z, θ) (idx j)) * conj (Poly.toFn (W0.f (idx j)) z)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hW0fi j z θ, ← add_conj_eq_two_re, map_mul]
              change ((2 * (Ψ (z, θ) ⟨0, by omega⟩).re +
                  ∑ j : Fin p, ‖Ψ (z, θ) (idx j)‖ ^ 2 : ℝ) : ℂ) +
                  Poly.toFn (W0.f ⟨0, by omega⟩) (Ψ (z, θ)) +
                  ∑ j : Fin p, ((2 * (Ψ (z, θ) (idx j) *
                    Poly.toFn (W0.f (idx j)) (Ψ (z, θ))).re : ℝ) : ℂ) = _
              rw [hre0, hre_sum, hW0f0 z θ]
              dsimp only [RHS_poly]
              simp only [toFnParam_add_local, toFnParam_sum_local, toFnParam_mul_local,
                Poly.toFnParam_conjPoly, toFnParam_liftZPoly, toFnParam_zParam_local]
              simp only [← toFnParam_zParam_local _ z θ, ← toFnParam_add_local, ← hΨ_fn _ z θ]
            have hLR : LHS_poly = RHS_poly := by
              apply Poly.toFnParam_injective
              funext ⟨z, θ⟩
              rw [← hL_eq z θ, ← hR_eq z θ]
              exact congrArg ((↑) : ℝ → ℂ) (hr_inv ⟨0, by omega⟩ (Or.inl rfl) z θ)
            by_cases hl0 : l.val = 0
            · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
              have hPtilde_eq_LHS : Ptilde = LHS_poly := by
                apply Poly.toFnParam_injective
                funext ⟨z, θ⟩
                rw [← hL_eq z θ, hPtilde_fn]
              have hPtilde_hom : Ptilde ∈ HclassParam (N := N) Λ₀.recip ε 1 := by
                have hf1 := hFtilde_hom.1
                rw [hrec0] at hf1
                obtain ⟨p0, hp0, hfn0⟩ := hf1
                have hp_eq : Ptilde = p0 := Poly.toFnParam_injective (hPtilde_fn.symm.trans hfn0)
                rwa [hp_eq]
              have hLHS_hom : LHS_poly ∈ HclassParam (N := N) Λ₀.recip ε 1 := by
                rwa [← hPtilde_eq_LHS]
              have hW_const0 : ∀ j : Fin p, Poly.zcoeffParam (W.f (idx j)) 0 0 0 0 = 0 :=
                normalForm_base_const_eq_zero hpn hHyp.std W.f W.dep_base
                  (by
                    have heq : (Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩ +
                        ∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j) +
                        W.f ⟨0, by omega⟩ +
                        ∑ j : Fin p, (Poly.zParam (idx j) * W.f (idx j) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j)))) = LHS_poly := rfl
                    exact heq ▸ hLHS_hom)
              have hW0_poly_hom :
                  ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
                    (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
                    liftZPoly (W0.f ⟨0, by omega⟩) +
                    ∑ j : Fin p, (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                      Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j))))) ∈
                    HclassParam (N := N) Λ₀.recip ε 1 := by
                have hslice0_Ptilde : Poly.slice Ptilde 0 ∈ Hclass Λ₀.recip 1 :=
                  HclassParam.slice_zero hPtilde_hom
                have hlift_eq :
                    liftZPoly (N := N) (Poly.slice Ptilde 0) =
                      ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
                        (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
                        liftZPoly (N := N) (W0.f ⟨0, by omega⟩) +
                        ∑ j : Fin p, (Poly.zParam (idx j) * liftZPoly (N := N) (W0.f (idx j)) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (N := N) (W0.f (idx j))))) := by
                  apply Poly.toFnParam_injective
                  funext ⟨z, θ⟩
                  rw [toFnParam_liftZPoly, Poly.toFn_slice, paramSlice_apply, ← congrFun hPtilde_fn (z, 0)]
                  have hW0z := W0.eq_r1 z
                  change cplx (Ftilde.r ⟨0, by omega⟩) (z, 0) = _ at hW0z
                  rw [hW0z]
                  have hre0 : ((2 * (z ⟨0, by omega⟩).re +
                      ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) =
                      (z ⟨0, by omega⟩ + conj (z ⟨0, by omega⟩)) +
                      ∑ j : Fin p, z (idx j) * conj (z (idx j)) := by
                    rw [Complex.ofReal_add, add_conj_eq_two_re, Complex.ofReal_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => ?_
                    exact (mul_conj_eq_norm_sq (z (idx j))).symm
                  have hre_sum : (∑ j : Fin p,
                      ((2 * (z (idx j) * Poly.toFn (W0.f (idx j)) z).re : ℝ) : ℂ)) =
                      ∑ j : Fin p, (z (idx j) * Poly.toFn (W0.f (idx j)) z +
                        conj (z (idx j)) * conj (Poly.toFn (W0.f (idx j)) z)) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← add_conj_eq_two_re, map_mul]
                  change ((2 * (z ⟨0, by omega⟩).re + ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) +
                      Poly.toFn (W0.f ⟨0, by omega⟩) z +
                      ∑ j : Fin p, ((2 * (z (idx j) * Poly.toFn (W0.f (idx j)) z).re : ℝ) : ℂ) = _
                  rw [hre0, hre_sum]
                  symm
                  simp only [toFnParam_add_local, toFnParam_sum_local, toFnParam_mul_local,
                    Poly.toFnParam_conjPoly, toFnParam_liftZPoly, toFnParam_zParam_local,
                    toFnParam_zbarParam_local]
                rw [← hlift_eq, mem_HclassParam_iff]
                intro α β γ δ hc
                obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
                simp only [wtParam_eq, Pi.zero_apply, CharP.cast_eq_zero, add_zero, zero_div,
                  Finset.sum_const_zero]
                exact (mem_Hclass_iff.mp hslice0_Ptilde) α β hq_ne
              have hW0_const0 : ∀ j : Fin p, Poly.zcoeffParam (liftZPoly (N := N) (W0.f (idx j))) 0 0 0 0 = 0 :=
                normalForm_base_const_eq_zero hpn hHyp.std (fun k => liftZPoly (W0.f k))
                  (fun k hk => dependsOnZParam_liftZPoly (W0.dep_base k hk)) hW0_poly_hom
              have hψ_idx_zero : ∀ j : Fin p, ψ (idx j) = 0 := by
                intro j
                exact hgt_zero (idx j) (Fin.lt_def.mpr (by dsimp [idx]; omega))
              have hRHS_simpl :
                  RHS_poly =
                    ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩) +
                      (ψ ⟨0, by omega⟩ + Poly.conjPoly (ψ ⟨0, by omega⟩))) +
                    (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
                    liftZPoly (W0.f ⟨0, by omega⟩) +
                    ∑ j : Fin p, (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                      Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j)))) := by
                dsimp only [RHS_poly]
                simp only [hψ_idx_zero, add_zero, conjPoly_add_param, conjPoly_zParam]
                ring
              rw [hRHS_simpl] at hLR
              have hψ_diff : ψ ⟨0, by omega⟩ + Poly.conjPoly (ψ ⟨0, by omega⟩) =
                  (W.f ⟨0, by omega⟩ - liftZPoly (W0.f ⟨0, by omega⟩)) +
                  ∑ j : Fin p,
                    ((Poly.zParam (idx j) * W.f (idx j) +
                      Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j))) -
                    (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                      Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j))))) := by
                dsimp only [LHS_poly] at hLR
                calc ψ ⟨0, by omega⟩ + Poly.conjPoly (ψ ⟨0, by omega⟩)
                    = ((Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩ +
                          (ψ ⟨0, by omega⟩ + Poly.conjPoly (ψ ⟨0, by omega⟩))) +
                        (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
                        liftZPoly (W0.f ⟨0, by omega⟩) +
                        ∑ j : Fin p, (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j))))) -
                      (Poly.zParam ⟨0, by omega⟩ + Poly.zbarParam ⟨0, by omega⟩ +
                        (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
                        liftZPoly (W0.f ⟨0, by omega⟩) +
                        ∑ j : Fin p, (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j))))) := by ring
                  _ = _ := by rw [← hLR]; simp only [Finset.sum_sub_distrib]; ring
              have hnp_sum : WithoutPureTerms (ψ ⟨0, by omega⟩ + Poly.conjPoly (ψ ⟨0, by omega⟩)) := by
                rw [hψ_diff]
                refine WithoutPureTerms.add ?_ ?_
                · exact withoutPureTerms_sub (W.noPure ⟨0, by omega⟩ hη1)
                    (withoutPureTerms_liftZPoly (W0.noPure ⟨0, by omega⟩ (by omega)))
                · have : ∀ T : Finset (Fin p),
                      (∀ j ∈ T, WithoutPureTerms ((Poly.zParam (idx j) * W.f (idx j) +
                        Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j))) -
                        (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                        Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j)))))) →
                      WithoutPureTerms (∑ j ∈ T,
                        ((Poly.zParam (idx j) * W.f (idx j) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j))) -
                        (Poly.zParam (idx j) * liftZPoly (W0.f (idx j)) +
                          Poly.zbarParam (idx j) * Poly.conjPoly (liftZPoly (W0.f (idx j)))))) := by
                    intro T hT
                    induction T using Finset.induction_on with
                    | empty => simp
                    | insert a T ha ih =>
                      rw [Finset.sum_insert ha]
                      exact WithoutPureTerms.add (hT a (Finset.mem_insert_self a T))
                        (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))
                  refine this Finset.univ fun j _ => ?_
                  refine withoutPureTerms_sub ?_ ?_
                  · exact WithoutPureTerms.add
                      (withoutPureTerms_zParam_mul (idx j) (W.noPure (idx j) (by dsimp [idx]; omega)) (hW_const0 j))
                      (withoutPureTerms_zbarParam_mul (idx j) (W.noPure (idx j) (by dsimp [idx]; omega)) (hW_const0 j))
                  · exact WithoutPureTerms.add
                      (withoutPureTerms_zParam_mul (idx j)
                        (withoutPureTerms_liftZPoly (W0.noPure (idx j) (by dsimp [idx]; omega)))
                        (hW0_const0 j))
                      (withoutPureTerms_zbarParam_mul (idx j)
                        (withoutPureTerms_liftZPoly (W0.noPure (idx j) (by dsimp [idx]; omega)))
                        (hW0_const0 j))
              have hl_ne0 : ψ ⟨0, by omega⟩ ≠ 0 := hl_eq ▸ hl_ne
              exact hl_ne0 (eq_zero_of_add_conjPoly_withoutPureTerms
                (hψ_props ⟨0, by omega⟩).2.1 (hψ_const0 ⟨0, by omega⟩) hnp_sum)
            · have hl1 : 1 ≤ l.val := by omega
              have hψ_dep_p : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
                  DependsOnZParamFrom (p + 1) (ψ j) := by
                intro j hj1 hjp α β γ δ hc i hi
                have hi_le : i.val ≤ p := by change ¬ (p + 1 ≤ i.val) at hi; omega
                obtain ⟨hβ0, hδ0⟩ := (Poly.isHolomorphic_param_iff (ψ j)).mp (hψ_props j).2.1 α β γ δ hc
                subst hβ0; subst hδ0
                refine ⟨?_, rfl⟩
                by_cases hi0 : i.val = 0
                · exact ((hψ_props j).2.2.1 α 0 γ 0 hc i (by change ¬ (j.val + 1 ≤ i.val); omega)).1
                · have hi1 : 1 ≤ i.val := by omega
                  by_contra hαi
                  have hwt_j : wtParam Ls.recip Ls.eps α 0 γ 0 = Ls.recip j :=
                    (mem_HclassParam_iff _ _ _ _).mp (hψ_props j).1 α 0 γ 0 hc
                  have hrec_j : Ls.recip j = (2 : ℝ)⁻¹ := by
                    rw [hLs_recip, Weight.recip_apply, hHyp.std.hasBaseWeights.2 j hj1 hjp]
                    simp [wtRecip]
                  have hrec_i : Ls.recip i = (2 : ℝ)⁻¹ := by
                    rw [hLs_recip, Weight.recip_apply, hHyp.std.hasBaseWeights.2 i hi1 hi_le]
                    simp [wtRecip]
                  rw [wtParam_eq, hrec_j] at hwt_j
                  have hterm_α_nonneg : ∀ m : Fin n, 0 ≤ (α m : ℝ) * Ls.recip m := fun m =>
                    mul_nonneg (Nat.cast_nonneg _) (by rw [hLs_recip]; exact Λ₀.recip_nonneg m)
                  have hterm_γ_nonneg : ∀ k : Fin N, 0 ≤ (γ k : ℝ) / Ls.eps := fun k =>
                    div_nonneg (Nat.cast_nonneg _) (le_of_lt Ls.eps_pos)
                  have hsumγ_nonneg : 0 ≤ ∑ k : Fin N, ((γ k : ℝ) + ((0 : Fin N → ℕ) k : ℝ)) / Ls.eps :=
                    Finset.sum_nonneg fun k _ => by simp only [Pi.zero_apply, Nat.cast_zero, add_zero]; exact hterm_γ_nonneg k
                  have hwt_α : wt Ls.recip α 0 ≤ (2 : ℝ)⁻¹ := by linarith
                  have hα_i_le : (α i : ℝ) * Ls.recip i ≤ wt Ls.recip α 0 := by
                    unfold wt
                    simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
                    exact Finset.single_le_sum (fun m _ => hterm_α_nonneg m) (Finset.mem_univ i)
                  rw [hrec_i] at hα_i_le
                  have hαi_eq1 : α i = 1 := by
                    have hle1 : (α i : ℝ) ≤ 1 := by linarith
                    have hnat1 : α i ≤ 1 := Nat.cast_le.mp (by norm_num at hle1; exact hle1)
                    omega
                  have hwt_α_ge : (2 : ℝ)⁻¹ ≤ wt Ls.recip α 0 := by
                    have := hα_i_le
                    rw [hαi_eq1, Nat.cast_one, one_mul] at this
                    exact this
                  have hwt_α_eq : wt Ls.recip α 0 = (2 : ℝ)⁻¹ := le_antisymm hwt_α hwt_α_ge
                  have hsum_γ_0 : (∑ k : Fin N, ((γ k : ℝ) + ((0 : Fin N → ℕ) k : ℝ)) / Ls.eps) = 0 := by
                    linarith
                  have hγ0 : γ = 0 := funext fun k => by
                    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
                      simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
                      exact hterm_γ_nonneg k)).mp hsum_γ_0 k (Finset.mem_univ k)
                    simp only [Pi.zero_apply, Nat.cast_zero, add_zero] at hk0
                    have hknum : (γ k : ℝ) = 0 :=
                      (div_eq_zero_iff.mp hk0).resolve_right (ne_of_gt Ls.eps_pos)
                    exact Nat.cast_eq_zero.mp hknum
                  have hslice0 : Poly.zcoeff (Poly.slice (ψ j) 0) α 0 = 0 := by
                    rw [(hψ_props j).2.2.2.1]; simp [Poly.zcoeff]
                  rw [Poly.zcoeff_slice_zero] at hslice0
                  subst hγ0
                  exact hc hslice0
              have hex_coeff : ∃ (α' : Fin n → ℕ) (γ' : Fin N → ℕ),
                  Poly.zcoeffParam (ψ l) α' 0 γ' 0 ≠ 0 ∧
                  (α' ≠ 0 ∨ γ' ≠ 0) ∧
                  (∀ i : Fin n, i.val ≤ p → α' i = 0) := by
                have hne_coeff : ∃ d, (ψ l).coeff d ≠ 0 := by
                  by_contra hall
                  apply hl_ne
                  ext d
                  rw [AddMonoidAlgebra.coeff_zero]
                  by_contra hdnz
                  exact hall ⟨d, hdnz⟩
                obtain ⟨d, hd⟩ := hne_coeff
                let α' : Fin n → ℕ := fun i => d (Sum.inl (Sum.inl i))
                let β' : Fin n → ℕ := fun i => d (Sum.inr (Sum.inl i))
                let γ' : Fin N → ℕ := fun k => d (Sum.inl (Sum.inr k))
                let δ' : Fin N → ℕ := fun k => d (Sum.inr (Sum.inr k))
                have hbi : Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') = d := by
                  ext s; rcases s with (j | k) | (j | k) <;> rfl
                have hzc : Poly.zcoeffParam (ψ l) α' β' γ' δ' ≠ 0 := by
                  rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
                obtain ⟨hβ0, hδ0⟩ := (Poly.isHolomorphic_param_iff (ψ l)).mp (hψ_props l).2.1
                  α' β' γ' δ' hzc
                rw [hβ0, hδ0] at hzc
                have hαγ : α' ≠ 0 ∨ γ' ≠ 0 := by
                  by_contra hnot
                  have hα0 : α' = 0 := by by_contra ha; exact hnot (Or.inl ha)
                  have hγ0 : γ' = 0 := by by_contra hc; exact hnot (Or.inr hc)
                  rw [hα0, hγ0] at hzc
                  exact hzc (hψ_const0 l)
                have hdep_l : ∀ i : Fin n, i.val ≤ p → α' i = 0 := fun i hi =>
                  (hψ_dep_p l hl1 hlp α' 0 γ' 0 hzc i (by change ¬ (p + 1 ≤ i.val); omega)).1
                exact ⟨α', γ', hzc, hαγ, hdep_l⟩
              obtain ⟨α', γ', hψl_nz, hαγ, hα'_zero⟩ := hex_coeff
              have hl_ne_zero : (Pi.single l 1 : Fin n → ℕ) l ≠ 0 := by simp
              -- Compute LHS coefficient at `(Pi.single l 1, α', 0, γ')`
              have hLHS_c : Poly.zcoeffParam LHS_poly (Pi.single l 1) α' 0 γ' = 0 := by
                have h1 : Poly.zcoeffParam (Poly.zParam ⟨0, by omega⟩ : Poly (Fin n ⊕ Fin N))
                    (Pi.single l 1) α' 0 γ' = 0 :=
                  zcoeffParam_eq_zero_of_hasZeroAlphaAt
                    (hasZeroAlphaAt_zParam_of_ne (Fin.ne_of_val_ne (by simp; omega))) hl_ne_zero
                have h2 : Poly.zcoeffParam (Poly.zbarParam ⟨0, by omega⟩ : Poly (Fin n ⊕ Fin N))
                    (Pi.single l 1) α' 0 γ' = 0 :=
                  zcoeffParam_eq_zero_of_hasZeroAlphaAt
                    (hasZeroAlphaAt_zbarParam l ⟨0, by omega⟩) hl_ne_zero
                have h3 : ∀ j : Fin p,
                    Poly.zcoeffParam (Poly.zParam (idx j) * Poly.zbarParam (idx j) : Poly (Fin n ⊕ Fin N))
                      (Pi.single l 1) α' 0 γ' = 0 := by
                  intro j
                  rw [zcoeffParam_zParam_mul_zbarParam]
                  split_ifs with heq
                  · have hxj := congrFun heq.2.1 (idx j)
                    rw [Pi.single_eq_same, hα'_zero (idx j) (by dsimp [idx]; omega)] at hxj
                    exact absurd hxj (by decide)
                  · rfl
                have h4 : Poly.zcoeffParam (W.f ⟨0, by omega⟩) (Pi.single l 1) α' 0 γ' = 0 :=
                  zcoeffParam_eq_zero_of_hasZeroAlphaAt
                    (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega)
                      (W.dep_base ⟨0, by omega⟩ (by simp))) hl_ne_zero
                have h5 : ∀ j : Fin p,
                    Poly.zcoeffParam (Poly.zParam (idx j) * W.f (idx j))
                      (Pi.single l 1) α' 0 γ' = 0 := by
                  intro j
                  rw [zcoeffParam_zParam_mul]
                  split_ifs with h0j
                  · rfl
                  · by_cases hjl : idx j = l
                    · have hupd : Function.update (Pi.single l 1 : Fin n → ℕ) (idx j)
                          ((Pi.single l 1 : Fin n → ℕ) (idx j) - 1) = 0 := by
                        rw [hjl]; ext m; by_cases hml : m = l <;> simp [hml]
                      rw [hupd]
                      by_contra hc
                      exact (withoutPureTerms_param_iff _).mp
                        (W.noPure (idx j) (by dsimp [idx]; omega)) 0 α' 0 γ' hc
                        (Or.inr ⟨rfl, rfl, hαγ⟩)
                    · exfalso
                      simp [Ne.symm hjl] at h0j
                have h6 : ∀ j : Fin p,
                    Poly.zcoeffParam (Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j)))
                      (Pi.single l 1) α' 0 γ' = 0 := by
                  intro j
                  rw [zbarParam_mul_conjPoly, zcoeffParam_conjPoly, zcoeffParam_zParam_mul]
                  simp [hα'_zero (idx j) (by dsimp [idx]; omega)]
                dsimp only [LHS_poly]
                rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add,
                  zcoeffParam_sum, zcoeffParam_sum]
                simp [zcoeffParam_add, h1, h2, h3, h4, h5, h6]
              -- Compute RHS coefficient at `(Pi.single l 1, α', 0, γ')`
              have hRHS_c : Poly.zcoeffParam RHS_poly (Pi.single l 1) α' 0 γ' =
                  conj (Poly.zcoeffParam (ψ l) α' 0 γ' 0) := by
                have hψ0_hol : (Poly.zParam ⟨0, by omega⟩ + ψ ⟨0, by omega⟩ :
                    Poly (Fin n ⊕ Fin N)).IsHolomorphic :=
                  isHolomorphic_add (isHolomorphic_zParam ⟨0, by omega⟩) (hψ_props ⟨0, by omega⟩).2.1
                have h1a : Poly.zcoeffParam (Poly.zParam ⟨0, by omega⟩ + ψ ⟨0, by omega⟩)
                    (Pi.single l 1) α' 0 γ' = 0 := by
                  by_contra hc
                  have hhol := (Poly.isHolomorphic_param_iff _).mp hψ0_hol
                    (Pi.single l 1) α' 0 γ' hc
                  rcases hαγ with ha | hg
                  · exact ha hhol.1
                  · exact hg hhol.2
                have h1b : Poly.zcoeffParam (Poly.conjPoly (Poly.zParam ⟨0, by omega⟩ + ψ ⟨0, by omega⟩))
                    (Pi.single l 1) α' 0 γ' = 0 :=
                  zcoeffParam_eq_zero_of_hasZeroAlphaAt
                    (hasZeroAlphaAt_conjPoly (hasZeroBetaAt_of_isHolomorphic l hψ0_hol)) hl_ne_zero
                let hj0 : Fin p := ⟨l.val - 1, by omega⟩
                have hidx0 : idx hj0 = l := Fin.ext (by dsimp [idx, hj0]; omega)
                have h2 : (∑ j : Fin p,
                    Poly.zcoeffParam ((Poly.zParam (idx j) + ψ (idx j)) *
                      Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j)))
                      (Pi.single l 1) α' 0 γ') =
                    conj (Poly.zcoeffParam (ψ l) α' 0 γ' 0) := by
                  have hterm : ∀ j : Fin p,
                      Poly.zcoeffParam ((Poly.zParam (idx j) + ψ (idx j)) *
                        Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j)))
                        (Pi.single l 1) α' 0 γ' =
                      if j = hj0 then conj (Poly.zcoeffParam (ψ l) α' 0 γ' 0) else 0 := by
                    intro j
                    have hexp : (Poly.zParam (idx j) + ψ (idx j)) *
                        Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j)) =
                        (Poly.zParam (idx j) * Poly.zbarParam (idx j) +
                          Poly.zParam (idx j) * Poly.conjPoly (ψ (idx j))) +
                        (ψ (idx j) * Poly.zbarParam (idx j) +
                          ψ (idx j) * Poly.conjPoly (ψ (idx j))) := by
                      rw [conjPoly_add_param, conjPoly_zParam]; ring
                    rw [hexp, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add]
                    have haa : Poly.zcoeffParam (Poly.zParam (idx j) * Poly.zbarParam (idx j) :
                        Poly (Fin n ⊕ Fin N)) (Pi.single l 1) α' 0 γ' = 0 := by
                      rw [zcoeffParam_zParam_mul_zbarParam]
                      split_ifs with heq
                      · have hxj := congrFun heq.2.1 (idx j)
                        rw [Pi.single_eq_same, hα'_zero (idx j) (by dsimp [idx]; omega)] at hxj
                        exact absurd hxj (by decide)
                      · rfl
                    have hdepj := hψ_dep_p (idx j) (by dsimp [idx]; omega) (by dsimp [idx]; omega)
                    have hab : Poly.zcoeffParam (ψ (idx j) * Poly.zbarParam (idx j))
                        (Pi.single l 1) α' 0 γ' = 0 :=
                      zcoeffParam_eq_zero_of_hasZeroAlphaAt
                        (hasZeroAlphaAt_mul (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega) hdepj)
                          (hasZeroAlphaAt_zbarParam l (idx j))) hl_ne_zero
                    have hba : Poly.zcoeffParam (ψ (idx j) * Poly.conjPoly (ψ (idx j)))
                        (Pi.single l 1) α' 0 γ' = 0 :=
                      zcoeffParam_eq_zero_of_hasZeroAlphaAt
                        (hasZeroAlphaAt_mul (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega) hdepj)
                          (hasZeroAlphaAt_conjPoly
                            (hasZeroBetaAt_of_isHolomorphic l (hψ_props (idx j)).2.1))) hl_ne_zero
                    rw [haa, hab, hba, zero_add, add_zero, add_zero]
                    rw [zcoeffParam_zParam_mul]
                    by_cases hjj0 : j = hj0
                    · subst hjj0
                      rw [hidx0]
                      simp only [↓reduceIte, hl_ne_zero]
                      have hupd : Function.update (Pi.single l 1 : Fin n → ℕ) l
                          ((Pi.single l 1 : Fin n → ℕ) l - 1) = 0 := by
                        ext m; by_cases hml : m = l <;> simp [hml]
                      rw [hupd, zcoeffParam_conjPoly]
                    · have hjl : idx j ≠ l := Fin.ne_of_val_ne (by
                        dsimp [idx]; intro h; apply hjj0; ext; dsimp [hj0]; omega)
                      simp only [hjj0, ↓reduceIte]
                      split_ifs with h0j
                      · rfl
                      · exfalso; simp [Ne.symm hjl] at h0j
                  rw [Finset.sum_congr rfl fun j _ => hterm j]
                  simp
                have h3 : Poly.zcoeffParam (liftZPoly (N := N) (W0.f ⟨0, by omega⟩))
                    (Pi.single l 1) α' 0 γ' = 0 :=
                  zcoeffParam_eq_zero_of_hasZeroAlphaAt
                    (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega)
                      (dependsOnZParam_liftZPoly (W0.dep_base ⟨0, by omega⟩ (by simp)))) hl_ne_zero
                have h4a : ∀ j : Fin p,
                    Poly.zcoeffParam ((Poly.zParam (idx j) + ψ (idx j)) *
                      liftZPoly (N := N) (W0.f (idx j))) (Pi.single l 1) α' 0 γ' = 0 := by
                  intro j
                  rw [add_mul, zcoeffParam_add]
                  have ha : Poly.zcoeffParam (Poly.zParam (idx j) *
                      liftZPoly (N := N) (W0.f (idx j))) (Pi.single l 1) α' 0 γ' = 0 := by
                    rw [zcoeffParam_zParam_mul]
                    split_ifs with h0j
                    · rfl
                    · by_cases hjl : idx j = l
                      · have hupd : Function.update (Pi.single l 1 : Fin n → ℕ) (idx j)
                            ((Pi.single l 1 : Fin n → ℕ) (idx j) - 1) = 0 := by
                          rw [hjl]; ext m; by_cases hml : m = l <;> simp [hml]
                        rw [hupd]
                        by_contra hc
                        obtain ⟨_, hγ0, hW0_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
                        have hα'_nz : α' ≠ 0 := by
                          rcases hαγ with ha' | hg'
                          · exact ha'
                          · exact absurd hγ0 hg'
                        exact (W0.noPure (idx j) (by dsimp [idx]; omega) 0 α' hW0_ne)
                          (Or.inr ⟨rfl, hα'_nz⟩)
                      · exfalso; simp [Ne.symm hjl] at h0j
                  have hdepj := hψ_dep_p (idx j) (by dsimp [idx]; omega) (by dsimp [idx]; omega)
                  have hb : Poly.zcoeffParam (ψ (idx j) * liftZPoly (N := N) (W0.f (idx j)))
                      (Pi.single l 1) α' 0 γ' = 0 :=
                    zcoeffParam_eq_zero_of_hasZeroAlphaAt
                      (hasZeroAlphaAt_mul (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega) hdepj)
                        (hasZeroAlphaAt_of_dependsOnZParamFrom (by omega)
                          (dependsOnZParam_liftZPoly
                            (W0.dep_base (idx j) (by dsimp [idx]; omega)))))
                      hl_ne_zero
                  rw [ha, hb, add_zero]
                have h4b : ∀ j : Fin p,
                    Poly.zcoeffParam (Poly.conjPoly (Poly.zParam (idx j) + ψ (idx j)) *
                      Poly.conjPoly (liftZPoly (N := N) (W0.f (idx j))))
                      (Pi.single l 1) α' 0 γ' = 0 := by
                  intro j
                  rw [← conjPoly_mul_param, zcoeffParam_conjPoly, add_mul, zcoeffParam_add]
                  have ha : Poly.zcoeffParam (Poly.zParam (idx j) *
                      liftZPoly (N := N) (W0.f (idx j))) α' (Pi.single l 1) γ' 0 = 0 := by
                    rw [zcoeffParam_zParam_mul]
                    simp [hα'_zero (idx j) (by dsimp [idx]; omega)]
                  have hb : Poly.zcoeffParam (ψ (idx j) * liftZPoly (N := N) (W0.f (idx j)))
                      α' (Pi.single l 1) γ' 0 = 0 :=
                    zcoeffParam_eq_zero_of_hasZeroBetaAt
                      (hasZeroBetaAt_mul
                        (hasZeroBetaAt_of_isHolomorphic l (hψ_props (idx j)).2.1)
                        (hasZeroBetaAt_of_dependsOnZParamFrom (by omega)
                          (dependsOnZParam_liftZPoly
                            (W0.dep_base (idx j) (by dsimp [idx]; omega)))))
                      hl_ne_zero
                  rw [ha, hb, add_zero, map_zero]
                dsimp only [RHS_poly]
                rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add,
                  zcoeffParam_sum, zcoeffParam_sum, h1a, h1b, h2, h3]
                have hsum4 : (∑ x : Fin p,
                    Poly.zcoeffParam ((Poly.zParam (idx x) + ψ (idx x)) *
                      liftZPoly (N := N) (W0.f (idx x)) +
                      Poly.conjPoly (Poly.zParam (idx x) + ψ (idx x)) *
                        Poly.conjPoly (liftZPoly (N := N) (W0.f (idx x))))
                      (Pi.single l 1) α' 0 γ') = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  rw [zcoeffParam_add, h4a j, h4b j, add_zero]
                simp only [hsum4, zero_add, add_zero]
              have heq_coeff := congrArg (fun P => Poly.zcoeffParam P (Pi.single l 1) α' 0 γ') hLR
              rw [hLHS_c, hRHS_c] at heq_coeff
              have h0_conj : Poly.zcoeffParam (ψ l) α' 0 γ' 0 = 0 := by
                have := congrArg (starRingEnd ℂ) heq_coeff.symm
                simpa using this
              exact hψl_nz h0_conj
        have hΨ_id : ∀ (w : Cn n) (θ : Cn N), Ψ (w, θ) = w := by
          intro w θ
          ext k
          rw [(hψ_props k).2.2.2.2.2 w θ, hψ_zero k]
          simp [Poly.toFnParam, Poly.zeval]
        have hΦ_id : ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) = w := by
          intro w θ
          calc Φ (w, θ) = Φ (Ψ (w, θ), θ) := by rw [hΨ_id w θ]
            _ = w := hΦΨ w θ
        have hPtilde_zHead : ∀ (w : Cn n) (θ : Cn N),
            Poly.toFnParam Ptilde (w, θ) = Poly.toFnParam Ptilde (zHead η w, θ) := by
          intro w θ
          rw [← congrFun hPtilde_fn (w, θ), ← congrFun hPtilde_fn (zHead η w, θ)]
          change ((Ftilde.r ⟨0, F.hn⟩ (w, θ) : ℝ) : ℂ) =
            ((Ftilde.r ⟨0, F.hn⟩ (zHead η w, θ) : ℝ) : ℂ)
          have hstep := stepG7 θ w ⟨0, F.hn⟩ (Or.inl rfl)
          rw [hΦ_id w θ, hΦ_id (zHead η w) θ] at hstep
          rw [hstep]
        obtain ⟨γ₀, δ₀, hr_nz⟩ := hαβ_param
        have hPt_nz : Poly.zcoeffParam Ptilde α₀ β₀ γ₀ δ₀ ≠ 0 := by
          rw [hPtilde_eq α₀ β₀ γ₀ δ₀ hwt_eq]
          exact hr_nz
        have htail0 := zcoeffParam_eq_zero_of_toFnParam_zHead η hPtilde_zHead hPt_nz
        have hsum0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => η ≤ i.val),
            (α₀ i + β₀ i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h0 := htail0 i (Finset.mem_filter.mp hi).2
          omega
        omega
      exact False.elim stepG10

end Catlin.C84.W2

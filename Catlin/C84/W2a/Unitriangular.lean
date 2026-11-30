import Mathlib
import Catlin.C84.W2a.ParamFamily

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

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
      ext s
      rcases s with (j | l) | (j | l) <;> rfl
    have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
      rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact hp α β γ δ hc i hi
  · intro h α β γ δ hc i hi
    have hd : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr hc
    exact h _ hd i hi

private theorem dependsOnZParam_C {n N : ℕ} (S : Set (Fin n)) (c : ℂ) :
    DependsOnZParam S (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  have hd0 : d = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    simp [Ne.symm hne] at hd
  subst hd0
  simp

private theorem dependsOnZParam_neg {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) : DependsOnZParam S (-p) := by
  intro α β γ δ hc
  apply hp α β γ δ
  rwa [Poly.zcoeffParam, Poly.zcoeff_neg, neg_ne_zero] at hc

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
  rw [← hsum]
  simp [hd₁.1, hd₁.2, hd₂.1, hd₂.2]

private theorem dependsOnZParam_pow {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (m : ℕ) : DependsOnZParam S (p ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact dependsOnZParam_C S 1
  | succ m ih =>
    rw [pow_succ]
    exact dependsOnZParam_mul ih hp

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
  | empty =>
    rw [Finset.prod_empty]
    exact dependsOnZParam_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZParam_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_conjPoly {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) : DependsOnZParam S (Poly.conjPoly p) := by
  intro α β γ δ hc i hi
  have hc' : Poly.zcoeffParam p β α δ γ ≠ 0 := by
    intro h0
    apply hc
    rw [Poly.zcoeffParam, Poly.zcoeff_conjPoly]
    change conj (Poly.zcoeffParam p β α δ γ) = 0
    simp [h0]
  obtain ⟨hβ, hα⟩ := hp β α δ γ hc' i hi
  exact ⟨hα, hβ⟩

private theorem dependsOnZParam_X {n N : ℕ} {S : Set (Fin n)}
    (s : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N))
    (hs : ∀ i : Fin n, i ∉ S → s ≠ Sum.inl (Sum.inl i) ∧ s ≠ Sum.inr (Sum.inl i)) :
    DependsOnZParam S (MvPolynomial.X s : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i hi
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  obtain ⟨h1, h2⟩ := hs i hi
  simp [h1, h2]

private theorem dependsOnZParam_zParam {n N : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∈ S) :
    DependsOnZParam S (Poly.zParam j : Poly (Fin n ⊕ Fin N)) :=
  dependsOnZParam_X (Sum.inl (Sum.inl j)) fun i hi =>
    ⟨by intro h; exact hi (Sum.inl.inj (Sum.inl.inj h) ▸ hj), by simp⟩

private theorem dependsOnZParam_theta {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    DependsOnZParam S (Poly.theta l : Poly (Fin n ⊕ Fin N)) :=
  dependsOnZParam_X (Sum.inl (Sum.inr l)) fun _ _ => ⟨by simp, by simp⟩

private theorem dependsOnZParam_thetabar {n N : ℕ} (S : Set (Fin n)) (l : Fin N) :
    DependsOnZParam S (Poly.thetabar l : Poly (Fin n ⊕ Fin N)) :=
  dependsOnZParam_X (Sum.inr (Sum.inr l)) fun _ _ => ⟨by simp, by simp⟩

private noncomputable def substZVar {n N : ℕ} (P : Fin n → Poly (Fin n ⊕ Fin N)) :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N)
  | Sum.inl (Sum.inl j) => P j
  | Sum.inl (Sum.inr l) => Poly.theta l
  | Sum.inr (Sum.inl j) => Poly.conjPoly (P j)
  | Sum.inr (Sum.inr l) => Poly.thetabar l

private noncomputable def substZParam {n N : ℕ} (P : Fin n → Poly (Fin n ⊕ Fin N)) :
    Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.aeval (substZVar P)

private theorem toFnParam_substZParam {n N : ℕ} (P : Fin n → Poly (Fin n ⊕ Fin N))
    (q : Poly (Fin n ⊕ Fin N)) (u w : Cn n) (θ : Cn N)
    (hu : ∀ j : Fin n, u j = Poly.toFnParam (P j) (w, θ)) :
    Poly.toFnParam (substZParam P q) (w, θ) = Poly.toFnParam q (u, θ) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [substZParam, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      Poly.toFnParam_C, Poly.toFnParam_C]
  | add p r hp hr =>
    rw [map_add, Poly.toFnParam_add, Poly.toFnParam_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, Poly.toFnParam_mul, Poly.toFnParam_mul, ih]
    congr 1
    rw [substZParam, MvPolynomial.aeval_X]
    rcases s with (j | l) | (j | l)
    · rw [substZVar, ← hu j]
      exact (Poly.toFnParam_zParam j (u, θ)).symm
    · rw [substZVar, Poly.toFnParam_theta]
      exact (Poly.toFnParam_theta l (u, θ)).symm
    · rw [substZVar, Poly.toFnParam_conjPoly, ← hu j]
      exact (Poly.toFnParam_zbarParam j (u, θ)).symm
    · rw [substZVar, Poly.toFnParam_thetabar]
      exact (Poly.toFnParam_thetabar l (u, θ)).symm

private theorem DependsOnZParam.substZ {n N : ℕ} {U V : Set (Fin n)}
    {q : Poly (Fin n ⊕ Fin N)} (hq : DependsOnZParam U q)
    {P : Fin n → Poly (Fin n ⊕ Fin N)} (hP : ∀ j ∈ U, DependsOnZParam V (P j)) :
    DependsOnZParam V (substZParam P q) := by
  classical
  rw [dependsOnZParam_iff_support] at hq
  rw [q.as_sum, map_sum]
  refine dependsOnZParam_finset_sum q.support fun d hd => ?_
  rw [substZParam, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine dependsOnZParam_mul (dependsOnZParam_C V (q.coeff d)) ?_
  rw [Finsupp.prod]
  refine dependsOnZParam_finset_prod d.support fun s hs => ?_
  refine dependsOnZParam_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rcases s with (j | l) | (j | l)
  · have hj : j ∈ U := by
      by_contra hjU
      exact hs_ne (hq d hd j hjU).1
    exact hP j hj
  · exact dependsOnZParam_theta V l
  · have hj : j ∈ U := by
      by_contra hjU
      exact hs_ne (hq d hd j hjU).2
    exact dependsOnZParam_conjPoly (hP j hj)
  · exact dependsOnZParam_thetabar V l

private noncomputable def invPolyAux {n N : ℕ} (τ : Fin n → Poly (Fin n ⊕ Fin N)) :
    Fin n → Poly (Fin n ⊕ Fin N) :=
  WellFounded.fix (measure (fun k : Fin n => n - k.val)).wf fun k rec =>
    -substZParam
      (fun j =>
        if h : k.val + 1 ≤ j.val then
          Poly.zParam j + rec j (by change n - j.val < n - k.val; omega)
        else 0)
      (τ k)

private theorem invPolyAux_eq {n N : ℕ} (τ : Fin n → Poly (Fin n ⊕ Fin N)) (k : Fin n) :
    invPolyAux τ k =
      -substZParam
        (fun j => if k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ j else 0)
        (τ k) := by
  conv_lhs => unfold invPolyAux; rw [WellFounded.fix_eq]
  have hfun :
      (fun j : Fin n =>
        if h : k.val + 1 ≤ j.val then
          Poly.zParam j + invPolyAux τ j
        else 0) =
      (fun j : Fin n =>
        if k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ j else 0) := by
    funext j
    by_cases h : k.val + 1 ≤ j.val <;> simp [h]
  change -substZParam
      (fun j : Fin n =>
        if h : k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ j else 0)
      (τ k) = _
  rw [hfun]

private theorem dependsOnZParamFrom_invPolyAux {n N : ℕ}
    {τ : Fin n → Poly (Fin n ⊕ Fin N)}
    (hτ : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k)) (k : Fin n) :
    DependsOnZParamFrom (k.val + 1) (invPolyAux τ k) := by
  refine WellFounded.induction
    (C := fun i : Fin n => DependsOnZParamFrom (i.val + 1) (invPolyAux τ i))
    (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
  rw [invPolyAux_eq]
  refine dependsOnZParam_neg ((hτ i).substZ fun j hj => ?_)
  have hj' : i.val + 1 ≤ j.val := hj
  simp only [hj', ↓reduceIte]
  have hj_lt : n - j.val < n - i.val := by omega
  have hσj : DependsOnZParamFrom (i.val + 1) (invPolyAux τ j) :=
    (ih j hj_lt).mono fun m hm => by
      change i.val + 1 ≤ m.val
      have hm' : j.val + 1 ≤ m.val := hm
      omega
  exact (dependsOnZParam_zParam hj).add hσj

/-- [c84:aux:W2-unitriangular] Upper unitriangular polynomial maps `T : ℂⁿ × ℂᴺ → ℂⁿ` are closed
under fiberwise composition and fiberwise inversion via downward recursion, preserving tail
identity `T_k = z_k` for `k > v`. -/
theorem unitriangular {n N : ℕ} :
    let IsUnitriangular : (Cn n × Cn N → Cn n) → Prop := fun T =>
      ∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
        DependsOnZParamFrom (k.val + 1) τ ∧
        ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k + Poly.toFnParam τ (z, θ)
    (∀ T T' : Cn n × Cn N → Cn n,
      IsUnitriangular T → IsUnitriangular T' → IsUnitriangular (kmapComp T T')) ∧
    (∀ T : Cn n × Cn N → Cn n, IsUnitriangular T →
      ∃ S : Cn n × Cn N → Cn n,
        IsUnitriangular S ∧
        (∀ τ : Fin n → Poly (Fin n ⊕ Fin N),
          (∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k) ∧
            ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k + Poly.toFnParam (τ k) (z, θ)) →
          ∀ (k : Fin n) (w : Cn n) (θ : Cn N),
            S (w, θ) k = w k - Poly.toFnParam (τ k)
              (projCoords {j : Fin n | k.val + 1 ≤ j.val} (S (w, θ)), θ)) ∧
        (∀ (w : Cn n) (θ : Cn N), T (S (w, θ), θ) = w) ∧
        (∀ (z : Cn n) (θ : Cn N), S (T (z, θ), θ) = z) ∧
        S = kmapInv T ∧
        (∀ v : ℕ, (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k) →
          ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), S (w, θ) k = w k)) ∧
    (∀ (v : ℕ) (T T' : Cn n × Cn N → Cn n),
      (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k) →
      (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T' (z, θ) k = z k) →
      ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), kmapComp T T' (w, θ) k = w k) := by
  intro IsUnitriangular
  -- Step 1: (a) Fiberwise compositions of unitriangular maps are unitriangular.
  have step1 : ∀ T T' : Cn n × Cn N → Cn n,
      IsUnitriangular T → IsUnitriangular T' → IsUnitriangular (kmapComp T T') := by
    intro T T' hT hT' k
    choose τ hτ using hT
    choose τ' hτ' using hT'
    let P' : Fin n → Poly (Fin n ⊕ Fin N) := fun j => Poly.zParam j + τ' j
    refine ⟨τ' k + substZParam P' (τ k), ?_, fun w θ => ?_⟩
    · refine (hτ' k).1.add ((hτ k).1.substZ fun j hj => ?_)
      have hτ'j : DependsOnZParamFrom (k.val + 1) (τ' j) :=
        (hτ' j).1.mono fun m hm => by
          change k.val + 1 ≤ m.val
          have hj' : k.val + 1 ≤ j.val := hj
          have hm' : j.val + 1 ≤ m.val := hm
          omega
      exact (dependsOnZParam_zParam hj).add hτ'j
    · have hP' : ∀ j : Fin n, T' (w, θ) j = Poly.toFnParam (P' j) (w, θ) := by
        intro j
        rw [(hτ' j).2 w θ]
        simp [P']
      change T (T' (w, θ), θ) k = _
      rw [(hτ k).2 (T' (w, θ)) θ, (hτ' k).2 w θ,
        ← toFnParam_substZParam P' (τ k) (T' (w, θ)) w θ hP',
        Poly.toFnParam_add, add_assoc]
  -- Step 2: (b) Every unitriangular map T has a unitriangular fiberwise two-sided inverse S = kmapInv T
  -- given by downward recursion on k.
  have step2 : ∀ T : Cn n × Cn N → Cn n, IsUnitriangular T →
      ∃ S : Cn n × Cn N → Cn n,
        IsUnitriangular S ∧
        (∀ τ : Fin n → Poly (Fin n ⊕ Fin N),
          (∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k) ∧
            ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k + Poly.toFnParam (τ k) (z, θ)) →
          ∀ (k : Fin n) (w : Cn n) (θ : Cn N),
            S (w, θ) k = w k - Poly.toFnParam (τ k)
              (projCoords {j : Fin n | k.val + 1 ≤ j.val} (S (w, θ)), θ)) ∧
        (∀ (w : Cn n) (θ : Cn N), T (S (w, θ), θ) = w) ∧
        (∀ (z : Cn n) (θ : Cn N), S (T (z, θ), θ) = z) ∧
        S = kmapInv T := by
    intro T hT
    choose τ₀ hτ₀ using hT
    let σ : Fin n → Poly (Fin n ⊕ Fin N) := invPolyAux τ₀
    have hσ_dep : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (σ k) :=
      dependsOnZParamFrom_invPolyAux (fun k => (hτ₀ k).1)
    let S : Cn n × Cn N → Cn n := fun x => Cn.mk fun k => x.1 k + Poly.toFnParam (σ k) x
    have hSu : IsUnitriangular S := fun k => ⟨σ k, hσ_dep k, fun w θ => rfl⟩
    have hTS : ∀ (w : Cn n) (θ : Cn N), T (S (w, θ), θ) = w := by
      intro w θ
      apply Cn.ext
      intro k
      rw [(hτ₀ k).2 (S (w, θ)) θ]
      change (w k + Poly.toFnParam (invPolyAux τ₀ k) (w, θ)) +
          Poly.toFnParam (τ₀ k) (S (w, θ), θ) = w k
      rw [invPolyAux_eq]
      have hneg : Poly.toFnParam
          (-substZParam
            (fun j => if k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ₀ j else 0)
            (τ₀ k)) (w, θ) =
          -Poly.toFnParam
            (substZParam
              (fun j => if k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ₀ j else 0)
              (τ₀ k)) (w, θ) := by
        simp [Poly.toFnParam, Poly.zeval]
      rw [hneg]
      let u : Cn n := projCoords {j : Fin n | k.val + 1 ≤ j.val} (S (w, θ))
      have hu : ∀ j : Fin n, u j = Poly.toFnParam
          (if k.val + 1 ≤ j.val then Poly.zParam j + invPolyAux τ₀ j else 0) (w, θ) := by
        intro j
        by_cases hj : k.val + 1 ≤ j.val
        · have hj_mem : j ∈ {m : Fin n | k.val + 1 ≤ m.val} := hj
          simp only [u, projCoords_apply, hj_mem, hj, ↓reduceIte, S, σ,
            Poly.toFnParam_add, Poly.toFnParam_zParam]
        · have hj_mem : j ∉ {m : Fin n | k.val + 1 ≤ m.val} := hj
          simp only [u, projCoords_apply, hj_mem, hj, ↓reduceIte, Poly.toFnParam_zero_poly]
      rw [toFnParam_substZParam _ (τ₀ k) u w θ hu,
        (hτ₀ k).1.toFnParam_projCoords (S (w, θ)) θ]
      ring
    have hSrec : ∀ τ : Fin n → Poly (Fin n ⊕ Fin N),
        (∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k) ∧
          ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k + Poly.toFnParam (τ k) (z, θ)) →
        ∀ (k : Fin n) (w : Cn n) (θ : Cn N),
          S (w, θ) k = w k - Poly.toFnParam (τ k)
            (projCoords {j : Fin n | k.val + 1 ≤ j.val} (S (w, θ)), θ) := by
      intro τ hτ k w θ
      have hk : T (S (w, θ), θ) k = w k := congrArg (fun z : Cn n => z k) (hTS w θ)
      rw [(hτ k).2 (S (w, θ)) θ] at hk
      rw [(hτ k).1.toFnParam_projCoords (S (w, θ)) θ]
      exact eq_sub_of_add_eq hk
    have hST : ∀ (z : Cn n) (θ : Cn N), S (T (z, θ), θ) = z := by
      intro z θ
      apply Cn.ext
      intro k
      refine WellFounded.induction
        (C := fun i : Fin n => S (T (z, θ), θ) i = z i)
        (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
      rw [hSrec τ₀ hτ₀ i (T (z, θ)) θ, (hτ₀ i).2 z θ]
      have hproj : projCoords {j : Fin n | i.val + 1 ≤ j.val} (S (T (z, θ), θ)) =
          projCoords {j : Fin n | i.val + 1 ≤ j.val} z := by
        apply Cn.ext
        intro j
        by_cases hj : i.val + 1 ≤ j.val
        · have hj_lt : n - j.val < n - i.val := by omega
          have hj_mem : j ∈ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte]
          exact ih j hj_lt
        · have hj_mem : j ∉ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte]
      rw [hproj, (hτ₀ i).1.toFnParam_projCoords z θ]
      ring
    have hSinv : S = kmapInv T := by
      funext ⟨w, θ⟩
      have hleft_inv : Function.LeftInverse (fun u => S (u, θ)) (paramSlice T θ) :=
        fun z => hST z θ
      have hleft := Function.leftInverse_invFun hleft_inv.injective (S (w, θ))
      have hw : paramSlice T θ (S (w, θ)) = w := hTS w θ
      rw [hw] at hleft
      exact hleft.symm
    exact ⟨S, hSu, hSrec, hTS, hST, hSinv⟩
  -- Step 3: (c) Tail identity T_k = z_k for v ≤ k.val is preserved by inversion and composition.
  have step3 :
      (∀ (v : ℕ) (T S : Cn n × Cn N → Cn n),
        (∀ (w : Cn n) (θ : Cn N), T (S (w, θ), θ) = w) →
        (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k) →
        ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), S (w, θ) k = w k) ∧
      (∀ (v : ℕ) (T T' : Cn n × Cn N → Cn n),
        (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T (z, θ) k = z k) →
        (∀ k : Fin n, v ≤ k.val → ∀ (z : Cn n) (θ : Cn N), T' (z, θ) k = z k) →
        ∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), kmapComp T T' (w, θ) k = w k) := by
    refine ⟨fun v T S hTS hTv k hk w θ => ?_, fun v T T' hTv hT'v k hk w θ => ?_⟩
    · have hk1 := hTv k hk (S (w, θ)) θ
      have hk2 : T (S (w, θ), θ) k = w k := congrArg (fun z : Cn n => z k) (hTS w θ)
      exact hk1.symm.trans hk2
    · change T (T' (w, θ), θ) k = w k
      rw [hTv k hk (T' (w, θ)) θ, hT'v k hk w θ]
  refine ⟨step1, fun T hT => ?_, step3.2⟩
  obtain ⟨S, hSu, hSrec, hTS, hST, hSinv⟩ := step2 T hT
  exact ⟨S, hSu, hSrec, hTS, hST, hSinv, fun v hTv => step3.1 v T S hTS hTv⟩

end Catlin.C84.W2

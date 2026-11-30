import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.Normalized
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W4a.Notation
import Catlin.C84.W4b.NormalizedFacts
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Cn n) (i : Fin n) :
    (∑ b ∈ s, v b) i = ∑ b ∈ s, v b i :=
  map_sum (EuclideanSpace.proj i) v s

private noncomputable def evalSubst {ι κ : Type*} (φ : ι → Poly κ) (q : Poly ι) : Poly κ :=
  MvPolynomial.aeval (Sum.elim φ (fun i => Poly.conjPoly (φ i))) q

private noncomputable def substLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (q : Poly (Fin n)) :
    Poly (Fin n) :=
  evalSubst (fun i : Fin n => ∑ l : Fin n, A i l • (Poly.z l : Poly (Fin n))) q

private theorem zeval_evalSubst {ι κ : Type*} (φ : ι → Poly κ) (q : Poly ι) (y : κ → ℂ) :
    Poly.zeval (evalSubst φ q) y = Poly.zeval q (fun i => Poly.zeval (φ i) y) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [evalSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp [Poly.zeval]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [evalSubst, map_add]
    change Poly.zeval (evalSubst φ p₁ + evalSubst φ p₂) y = _
    rw [Poly.zeval_add, ih₁, ih₂, Poly.zeval_add]
  | mul_X p s ih =>
    rw [evalSubst, map_mul]
    change Poly.zeval (evalSubst φ p * MvPolynomial.aeval (Sum.elim φ (fun i => Poly.conjPoly (φ i))) (MvPolynomial.X s)) y = _
    rw [Poly.zeval_mul, ih, Poly.zeval_mul, MvPolynomial.aeval_X]
    rcases s with i | i
    · simp only [Sum.elim_inl]
      change Poly.zeval p (fun i => Poly.zeval (φ i) y) * Poly.zeval (φ i) y =
        Poly.zeval p (fun i => Poly.zeval (φ i) y) * Poly.zeval (Poly.z i) (fun i => Poly.zeval (φ i) y)
      rw [Poly.zeval_z]
    · simp only [Sum.elim_inr]
      change Poly.zeval p (fun i => Poly.zeval (φ i) y) * Poly.zeval (Poly.conjPoly (φ i)) y =
        Poly.zeval p (fun i => Poly.zeval (φ i) y) * Poly.zeval (Poly.zbar i) (fun i => Poly.zeval (φ i) y)
      rw [Poly.zeval_conjPoly, Poly.zeval_zbar]

private theorem toFn_substLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (q : Poly (Fin n))
    (w : Cn n) :
    Poly.toFn (substLin A q) w = Poly.toFn q (psiMap A w) := by
  change Poly.zeval (evalSubst _ q) (fun l => w l) = Poly.zeval q (fun i => psiMap A w i)
  rw [zeval_evalSubst]
  congr 1
  funext i
  simp [Poly.zeval, Poly.z, psiMap_apply, map_sum]

private def holWt (κ : Type*) : κ ⊕ κ → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def antiWt (κ : Type*) : κ ⊕ κ → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem weight_holWt_biIdx {κ : Type*} [Fintype κ] (A B : κ → ℕ) :
    Finsupp.weight (holWt κ) (Poly.biIdx A B) = ∑ i : κ, A i := by
  simp only [Finsupp.weight_apply, holWt]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [Poly.biIdx_inl, Poly.biIdx_inr]

private theorem weight_antiWt_biIdx {κ : Type*} [Fintype κ] (A B : κ → ℕ) :
    Finsupp.weight (antiWt κ) (Poly.biIdx A B) = ∑ i : κ, B i := by
  simp only [Finsupp.weight_apply, antiWt]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [Poly.biIdx_inl, Poly.biIdx_inr]

private theorem isWeightedHomogeneous_conjPoly_swap {κ : Type*} [Fintype κ]
    {p : Poly κ} {h a : ℕ}
    (hh : p.IsWeightedHomogeneous (holWt κ) h)
    (ha : p.IsWeightedHomogeneous (antiWt κ) a) :
    (Poly.conjPoly p).IsWeightedHomogeneous (holWt κ) a ∧
      (Poly.conjPoly p).IsWeightedHomogeneous (antiWt κ) h := by
  constructor <;> intro d hd
  · let A : κ → ℕ := fun i => d (Sum.inl i)
    let B : κ → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx A B = d := Poly.biIdx_surj d
    have hne : Poly.zcoeff (Poly.conjPoly p) A B ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact hd
    rw [Poly.zcoeff_conjPoly] at hne
    have hne' : p.coeff (Poly.biIdx B A) ≠ 0 := fun h0 => hne (by simp [Poly.zcoeff, h0])
    have hwt := ha hne'
    rw [weight_antiWt_biIdx] at hwt
    rw [← hbi, weight_holWt_biIdx]
    exact hwt
  · let A : κ → ℕ := fun i => d (Sum.inl i)
    let B : κ → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx A B = d := Poly.biIdx_surj d
    have hne : Poly.zcoeff (Poly.conjPoly p) A B ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact hd
    rw [Poly.zcoeff_conjPoly] at hne
    have hne' : p.coeff (Poly.biIdx B A) ≠ 0 := fun h0 => hne (by simp [Poly.zcoeff, h0])
    have hwt := hh hne'
    rw [weight_holWt_biIdx] at hwt
    rw [← hbi, weight_antiWt_biIdx]
    exact hwt

private theorem withoutPureTerms_evalSubst {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {φ : ι → Poly κ}
    (hφ_hol : ∀ i : ι, (φ i).IsWeightedHomogeneous (holWt κ) 1)
    (hφ_anti : ∀ i : ι, (φ i).IsWeightedHomogeneous (antiWt κ) 0)
    {q : Poly ι} (hq : W2.WithoutPureTerms q) :
    W2.WithoutPureTerms (evalSubst φ q) := by
  have hsum_np : ∀ (s : Finset ((ι ⊕ ι) →₀ ℕ)),
      (∀ d ∈ s, W2.WithoutPureTerms (evalSubst φ (MvPolynomial.monomial d (q.coeff d)))) →
      W2.WithoutPureTerms (∑ d ∈ s, evalSubst φ (MvPolynomial.monomial d (q.coeff d))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact W2.withoutPureTerms_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
  have hq_eq : evalSubst φ q = ∑ d ∈ q.support, evalSubst φ (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, evalSubst, map_sum]
    rfl
  rw [hq_eq]
  refine hsum_np q.support fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0
    rw [MvPolynomial.monomial_zero', evalSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact W2.withoutPureTerms_C (q.coeff 0)
  · let α : ι → ℕ := fun i => d (Sum.inl i)
    let β : ι → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hzc : Poly.zcoeff q α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    have hnotPure : ¬ W2.IsPureIdx α β := hq α β hzc
    have hAB_ne : ¬ (α = 0 ∧ β = 0) := by
      rintro ⟨hα0, hβ0⟩
      apply hd0
      rw [← hbi, hα0, hβ0]
      exact Poly.biIdx_zero
    have hα_ne : α ≠ 0 := fun hα0 =>
      hnotPure (Or.inr ⟨hα0, fun hβ0 => hAB_ne ⟨hα0, hβ0⟩⟩)
    have hβ_ne : β ≠ 0 := fun hβ0 =>
      hnotPure (Or.inl ⟨hβ0, hα_ne⟩)
    let ψ : ι ⊕ ι → Poly κ := Sum.elim φ (fun i => Poly.conjPoly (φ i))
    have hψ_hol : ∀ s : ι ⊕ ι, (ψ s).IsWeightedHomogeneous (holWt κ) (holWt ι s) := by
      rintro (i | i)
      · exact hφ_hol i
      · exact (isWeightedHomogeneous_conjPoly_swap (hφ_hol i) (hφ_anti i)).1
    have hψ_anti : ∀ s : ι ⊕ ι, (ψ s).IsWeightedHomogeneous (antiWt κ) (antiWt ι s) := by
      rintro (i | i)
      · exact hφ_anti i
      · exact (isWeightedHomogeneous_conjPoly_swap (hφ_hol i) (hφ_anti i)).2
    let r : Poly κ := evalSubst φ (MvPolynomial.monomial d (q.coeff d))
    have hr_eq : r = MvPolynomial.C (q.coeff d) * ∏ s ∈ d.support, (ψ s) ^ (d s) := by
      change MvPolynomial.aeval ψ (MvPolynomial.monomial d (q.coeff d)) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hr_hol : r.IsWeightedHomogeneous (holWt κ) (Finsupp.weight (holWt ι) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (ψ s) ^ (d s)) (fun s => d s • holWt ι s)
        (fun s _ => (hψ_hol s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hr_anti : r.IsWeightedHomogeneous (antiWt κ) (Finsupp.weight (antiWt ι) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (ψ s) ^ (d s)) (fun s => d s • antiWt ι s)
        (fun s _ => (hψ_anti s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hwt_hol_pos : 0 < Finsupp.weight (holWt ι) d := by
      rw [← hbi, weight_holWt_biIdx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hα_ne
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    have hwt_anti_pos : 0 < Finsupp.weight (antiWt ι) d := by
      rw [← hbi, weight_antiWt_biIdx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ_ne
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    intro A B hc hpure
    have hc' : r.coeff (Poly.biIdx A B) ≠ 0 := hc
    have hA_sum : ∑ k : κ, A k = Finsupp.weight (holWt ι) d := by
      have := hr_hol hc'
      rwa [weight_holWt_biIdx] at this
    have hB_sum : ∑ k : κ, B k = Finsupp.weight (antiWt ι) d := by
      have := hr_anti hc'
      rwa [weight_antiWt_biIdx] at this
    rcases hpure with ⟨hB0, _⟩ | ⟨hA0, _⟩
    · rw [hB0] at hB_sum
      simp at hB_sum
      omega
    · rw [hA0] at hA_sum
      simp at hA_sum
      omega

private theorem isWeightedHomogeneous_hol_sum_z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (c : ι → ℂ) :
    (∑ l ∈ s, c l • (Poly.z l : Poly ι)).IsWeightedHomogeneous (holWt ι) 1 ∧
      (∑ l ∈ s, c l • (Poly.z l : Poly ι)).IsWeightedHomogeneous (antiWt ι) 0 := by
  constructor <;> refine MvPolynomial.IsWeightedHomogeneous.sum s _ _ fun l _ => ?_
  · rw [MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (c l)
    simpa [holWt, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt ι) (Sum.inl l))
  · rw [MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (c l)
    simpa [antiWt, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt ι) (Sum.inl l))

private theorem isWeightedHomogeneous_hol_z {ι : Type*} (k : ι) :
    (Poly.z k : Poly ι).IsWeightedHomogeneous (holWt ι) 1 ∧
      (Poly.z k : Poly ι).IsWeightedHomogeneous (antiWt ι) 0 := by
  constructor
  · simpa [holWt, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt ι) (Sum.inl k))
  · simpa [antiWt, Poly.z] using (MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt ι) (Sum.inl k))

private def DependsOnVars {ι : Type*} [Finite ι] (S : Set ι) (p : Poly ι) : Prop :=
  ∀ A B : ι → ℕ, Poly.zcoeff p A B ≠ 0 → ∀ i : ι, i ∉ S → A i = 0 ∧ B i = 0

private theorem dependsOnVars_zero {ι : Type*} [Finite ι] (S : Set ι) :
    DependsOnVars S (0 : Poly ι) := by
  intro A B hc
  simp [Poly.zcoeff] at hc

private theorem dependsOnVars_C {ι : Type*} [Finite ι] (S : Set ι) (c : ℂ) :
    DependsOnVars S (MvPolynomial.C c : Poly ι) := by
  classical
  intro A B hc i _
  simp only [Poly.zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : Poly.biIdx A B = 0
  · exact ⟨by simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl i)) h0,
      by simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr i)) h0⟩
  · simp [Ne.symm h0] at hc

private theorem dependsOnVars_add {ι : Type*} [Finite ι] {S : Set ι} {p q : Poly ι}
    (hp : DependsOnVars S p) (hq : DependsOnVars S q) : DependsOnVars S (p + q) := by
  intro A B hc i hi
  have hadd : Poly.zcoeff (p + q) A B = Poly.zcoeff p A B + Poly.zcoeff q A B := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p A B = 0
  · exact hq A B (fun h2 => hc (by rw [hadd, h1, h2, add_zero])) i hi
  · exact hp A B h1 i hi

private theorem dependsOnVars_mul {ι : Type*} [Finite ι] {S : Set ι} {p q : Poly ι}
    (hp : DependsOnVars S p) (hq : DependsOnVars S q) : DependsOnVars S (p * q) := by
  classical
  intro A B hc i hi
  simp only [Poly.zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx A B := by simpa using hmem
  have hp1 : Poly.zcoeff p (fun j => d₁ (Sum.inl j)) (fun j => d₁ (Sum.inr j)) ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact left_ne_zero_of_mul hne
  have hq2 : Poly.zcoeff q (fun j => d₂ (Sum.inl j)) (fun j => d₂ (Sum.inr j)) ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact right_ne_zero_of_mul hne
  have h1 := hp _ _ hp1 i hi
  have h2 := hq _ _ hq2 i hi
  have hinl := congrArg (fun d => d (Sum.inl i)) hsum
  have hinr := congrArg (fun d => d (Sum.inr i)) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inl, Poly.biIdx_inr] at hinl hinr
  exact ⟨by rw [← hinl, h1.1, h2.1], by rw [← hinr, h1.2, h2.2]⟩

private theorem dependsOnVars_pow {ι : Type*} [Finite ι] {S : Set ι} {p : Poly ι}
    (hp : DependsOnVars S p) (m : ℕ) : DependsOnVars S (p ^ m) := by
  induction m with
  | zero => simpa using dependsOnVars_C S 1
  | succ m ih =>
    rw [pow_succ]
    exact dependsOnVars_mul ih hp

private theorem dependsOnVars_smul {ι : Type*} [Finite ι] {S : Set ι} (c : ℂ) {p : Poly ι}
    (hp : DependsOnVars S p) : DependsOnVars S (c • p) := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact dependsOnVars_mul (dependsOnVars_C S c) hp

private theorem dependsOnVars_z {ι : Type*} [Finite ι] {S : Set ι} {i : ι} (hi : i ∈ S) :
    DependsOnVars S (Poly.z i : Poly ι) := by
  classical
  intro A B hc j hj
  have hX : (Poly.z i : Poly ι) = MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) (1 : ℂ) := by
    simpa [Poly.z] using (MvPolynomial.X_pow_eq_monomial : (MvPolynomial.X (Sum.inl i) : Poly ι) ^ 1 = _)
  rw [Poly.zcoeff, hX, MvPolynomial.coeff_monomial] at hc
  by_cases heq : Finsupp.single (Sum.inl i) 1 = Poly.biIdx A B
  · have hji : j ≠ i := fun h => hj (h ▸ hi)
    have hinl := congrArg (fun d => d (Sum.inl j)) heq
    have hinr := congrArg (fun d => d (Sum.inr j)) heq
    simp [hji, Poly.biIdx_inl, Poly.biIdx_inr] at hinl hinr
    exact ⟨hinl.symm, hinr.symm⟩
  · simp [heq] at hc

private theorem dependsOnVars_conjPoly {ι : Type*} [Finite ι] {S : Set ι} {p : Poly ι}
    (hp : DependsOnVars S p) : DependsOnVars S (Poly.conjPoly p) := by
  intro A B hc i hi
  rw [Poly.zcoeff_conjPoly] at hc
  have hne : Poly.zcoeff p B A ≠ 0 := fun h0 => hc (by simp [h0])
  have h := hp B A hne i hi
  exact ⟨h.2, h.1⟩

private theorem dependsOnVars_sum {ι κ : Type*} [Finite ι] {S : Set ι} (s : Finset κ)
    (f : κ → Poly ι) (hf : ∀ k ∈ s, DependsOnVars S (f k)) :
    DependsOnVars S (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dependsOnVars_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dependsOnVars_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnVars_prod {ι κ : Type*} [Finite ι] {S : Set ι} (s : Finset κ)
    (f : κ → Poly ι) (hf : ∀ k ∈ s, DependsOnVars S (f k)) :
    DependsOnVars S (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dependsOnVars_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnVars_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnVars_evalSubst {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set ι} {T : Set κ} {φ : ι → Poly κ} {q : Poly ι}
    (hq : DependsOnVars S q)
    (hφ : ∀ i ∈ S, DependsOnVars T (φ i)) :
    DependsOnVars T (evalSubst φ q) := by
  classical
  have hq_eq : evalSubst φ q = ∑ d ∈ q.support, evalSubst φ (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, evalSubst, map_sum]
    rfl
  rw [hq_eq]
  refine dependsOnVars_sum q.support _ fun d hd => ?_
  rw [evalSubst, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine dependsOnVars_mul (dependsOnVars_C T _) ?_
  refine dependsOnVars_prod d.support _ fun s hs => ?_
  refine dependsOnVars_pow ?_ (d s)
  have hzc : Poly.zcoeff q (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact MvPolynomial.mem_support_iff.mp hd
  have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rcases s with i | i
  · have hiS : i ∈ S := by
      by_contra hi
      exact hds (hq _ _ hzc i hi).1
    exact hφ i hiS
  · have hiS : i ∈ S := by
      by_contra hi
      exact hds (hq _ _ hzc i hi).2
    exact dependsOnVars_conjPoly (hφ i hiS)

/-- [c84:aux:W4-normalized-linear] Preservation of normalization `(5.1)`–`(5.2)` and `(6.1)`–`(6.2)`
for `ℬ_v ∈ ℋ_{p, n-v}(Λ)` under top-weight linear automorphisms `Ψ ∈ 𝒦(Λ)` and under restriction to
coordinate subspaces `E_J` with parameter variables `θ = z_{J''}`. -/
theorem normalizedLinear {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (hstd : IsStandardWeight p Λ)
    (hgamma : Λ.InGammaNV (v + 1))
    (B : BoundarySystem n Set.univ 0 p v)
    (hhom : B ∈ HomogeneousSystem p v Λ)
    (hnorm : Normalized p v B.toBoundaryData) :
    (∀ {μ : Fin n},
      Λ μ = Λ ⟨v, hv⟩ →
      (∀ i : Fin n, Λ i = Λ ⟨v, hv⟩ → μ ≤ i) →
      ∀ (Ψ : Cn n →ₗ[ℂ] Cn n),
        Function.Bijective Ψ →
        (∀ j : Fin n, j.val < v → ∀ w : Cn n, Ψ w j = w j) →
        (∀ l : Fin n, v ≤ l.val →
          ∃ c : Fin n → ℂ, (∀ i : Fin n, i < μ → c i = 0) ∧
            ∀ w : Cn n, Ψ w l = ∑ i : Fin n, c i * w i) →
        (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip ∧
        ∃ B' : BoundarySystem n Set.univ 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
          B' ∈ HomogeneousSystem p v Λ ∧
          Normalized p v B'.toBoundaryData ∧
          commutatorMultitypeV B' = commutatorMultitypeV B ∧
          B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0 ∧
          (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) ∧
    (∀ (k' N : ℕ) (emb' : Fin k' ↪ Fin n) (emb'' : Fin N ↪ Fin n),
      (∀ a : Fin k', v ≤ (emb' a).val) →
      (∀ b : Fin N, v ≤ (emb'' b).val) →
      Disjoint (Set.range emb') (Set.range emb'') →
      let embed : Cn (v + k') → Cn N → Cn n := fun u θ =>
        (∑ i : Fin v,
            u ⟨i.val, Nat.lt_add_right k' i.isLt⟩ • Cn.e ⟨i.val, lt_trans i.isLt hv⟩) +
          (∑ a : Fin k', u ⟨v + a.val, Nat.add_lt_add_left a.isLt v⟩ • Cn.e (emb' a)) +
          (∑ b : Fin N, θ b • Cn.e (emb'' b))
      (∀ D_param : ParamData (v + k') N,
        (∀ (k : Fin (v + k')) (hk : IsActiveSystemIdx p v k),
          ∀ (u : Cn (v + k')) (θ : Cn N),
            D_param.r k (u, θ) =
              B.r ⟨k.val, by
                rcases hk with h0 | ⟨_, hkv⟩ <;> omega⟩ (embed u θ)) →
        IsNormalizedParam p v D_param) ∧
      (N = 0 →
        ∀ D₀ : BoundaryData (v + k'),
          (∀ (k : Fin (v + k')) (hk : IsActiveSystemIdx p v k),
            ∀ u : Cn (v + k'),
              D₀.r k u =
                B.r ⟨k.val, by
                  rcases hk with h0 | ⟨_, hkv⟩ <;> omega⟩ (embed u 0)) →
          Normalized p v D₀)) := by
  constructor
  · intro μ hμ_eq hμ_min Ψ hΨ_bij hΨ_lt hΨ_ge
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => Ψ (Cn.e j) k
    have hΨ_psi : (⇑Ψ : Cn n → Cn n) = psiMap A := by
      funext w
      apply Cn.ext
      intro k
      conv_lhs => rw [Cn.eq_sum_smul_e w]
      rw [map_sum, cn_sum_apply]
      simp only [psiMap_apply, A, Matrix.of_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hΛ_ge_μ : ∀ i : Fin n, μ ≤ i → Λ i = Λ ⟨v, hv⟩ := by
      intro i hi
      by_cases hiv : i ≤ ⟨v, hv⟩
      · exact le_antisymm (Λ.mono hiv) (hμ_eq ▸ Λ.mono hi)
      · have hvi : v ≤ i.val := by
          have : ¬ i.val ≤ v := hiv
          omega
        exact hgamma i ⟨v, hv⟩ (by omega) le_rfl
    -- Step 1: Ψ ∈ 𝒦(Λ), Ψ^* B_v ∈ ℋ_{p,n-v}(Λ) with same invariants and psh r_1 ∘ Ψ.
    have step1 :
        (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip ∧
        ∃ B' : BoundarySystem n Set.univ 0 p v,
          B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ ∧
          B' ∈ HomogeneousSystem p v Λ ∧
          commutatorMultitypeV B' = commutatorMultitypeV B ∧
          B'.toBoundaryData.cStar Set.univ p v 0 = B.toBoundaryData.cStar Set.univ p v 0 ∧
          (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1) := by
      let e : Cn n ≃ₗ[ℂ] Cn n := LinearEquiv.ofBijective Ψ hΨ_bij
      let B_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => e.symm (Cn.e j) k
      have he_psi : ∀ z : Cn n, psiMap B_mat z = e.symm z := by
        intro z
        apply Cn.ext
        intro k
        conv_rhs => rw [Cn.eq_sum_smul_e z]
        rw [map_sum, cn_sum_apply]
        simp only [psiMap_apply, B_mat, Matrix.of_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hAB : A * B_mat = 1 := by
        ext k j
        have hmul : (A * B_mat) k j = psiMap (A * B_mat) (Cn.e j) k := by
          simp [psiMap_apply]
        rw [hmul, psiMap_mul, he_psi, ← hΨ_psi]
        change Ψ (e.symm (Cn.e j)) k = (1 : Matrix (Fin n) (Fin n) ℂ) k j
        have heq : Ψ (e.symm (Cn.e j)) = Cn.e j := e.apply_symm_apply (Cn.e j)
        rw [heq, Cn.e_apply, Matrix.one_apply]
      have hBA : B_mat * A = 1 := by
        ext k j
        have hmul : (B_mat * A) k j = psiMap (B_mat * A) (Cn.e j) k := by
          simp [psiMap_apply]
        rw [hmul, psiMap_mul, ← hΨ_psi, he_psi]
        change e.symm (Ψ (Cn.e j)) k = (1 : Matrix (Fin n) (Fin n) ℂ) k j
        have heq : e.symm (Ψ (Cn.e j)) = Cn.e j := e.symm_apply_apply (Cn.e j)
        rw [heq, Cn.e_apply, Matrix.one_apply]
      have hA_unit : IsUnit A := ⟨⟨A, B_mat, hAB, hBA⟩, rfl⟩
      have hdiag : ∀ k j : Fin n, Λ.recip j ≠ Λ.recip k → A k j = 0 := by
        intro k j hjk
        by_cases hk : k.val < v
        · have hlt := hΨ_lt k hk (Cn.e j)
          have hkj : k ≠ j := fun h => hjk (h ▸ rfl)
          simpa [A, hkj] using hlt
        · have hkv : v ≤ k.val := Nat.le_of_not_lt hk
          have hΛk : Λ k = Λ ⟨v, hv⟩ := hgamma k ⟨v, hv⟩ (by omega) le_rfl
          obtain ⟨c, hc_lt, hc_eq⟩ := hΨ_ge k hkv
          have hAkj : A k j = c j := by
            simp only [A, Matrix.of_apply, hc_eq (Cn.e j), Cn.e_apply]
            simp
          rw [hAkj]
          apply hc_lt
          by_contra hmj
          have hμj : μ ≤ j := not_lt.mp hmj
          have hΛj : Λ j = Λ ⟨v, hv⟩ := hΛ_ge_μ j hμj
          apply hjk
          simp [Weight.recip_apply, hΛj, hΛk]
      have hΨ_kmaps : (⇑Ψ : Cn n → Cn n) ∈ Kmaps Λ.recip := by
        rw [hΨ_psi]
        exact psiMap_mem_Kmaps hA_unit hdiag
      obtain ⟨B', hB'_pb, hB'_hom, hB'_cmt, hB'_cstar, hB'_psh⟩ :=
        (lem52 hstd.isFinite hstd.hasBaseWeights).1 B hhom (⇑Ψ) hΨ_kmaps
      refine ⟨hΨ_kmaps, B', hB'_pb, hB'_hom, ?_, hB'_cstar hv, hB'_psh⟩
      apply WeightTuple.ext
      intro i
      simpa [commutatorMultitypeV_get, commutatorMultitype_get] using
        congrArg (fun T : WeightTuple n => T.get ⟨i.val, lt_trans i.isLt hv⟩) hB'_cmt
    rcases step1 with ⟨hΨ_kmaps, B', hB'_pb, hB'_hom, hB'_cmt, hB'_cstar, hB'_psh⟩
    obtain ⟨W⟩ := hnorm
    let f' : Fin n → Poly (Fin n) := fun i => substLin A (W.f i)
    -- Step 2: For k ∈ {p+2, …, v}, r_k ∘ Ψ = 2 Re w_k + f_k ∘ Ψ depends only on w_{k+1}, …, w_n.
    have step2 :
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → W2.DependsOnZFrom (k.val + 1) (f' k)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ w : Cn n,
          cplx (B'.toBoundaryData.r k) w = ((2 * (w k).re : ℝ) : ℂ) + Poly.toFn (f' k) w) := by
      have hfacts := ((normalizedFacts Λ hstd hgamma B hhom).2.2 ⟨W⟩).1 W
      refine ⟨fun k hk1 hkv => ?_, fun k hk1 hkv w => ?_⟩
      · have hfk := (hfacts k hk1 hkv).1
        have hdep_Sk : DependsOnVars {i : Fin n | Λ k < Λ i ∧ k < i} (W.f k) := by
          intro α β hc i hi
          by_contra hnz
          have hnz' : α i ≠ 0 ∨ β i ≠ 0 := by
            by_cases ha : α i = 0
            · right; intro hb; exact hnz ⟨ha, hb⟩
            · left; exact ha
          exact hi (hfk α β hc i hnz')
        refine dependsOnVars_evalSubst hdep_Sk fun i hi => ?_
        have hΛki : Λ k < Λ i := hi.1
        have hki : k < i := hi.2
        refine dependsOnVars_sum Finset.univ _ fun l _ => ?_
        by_cases hAil : A i l = 0
        · rw [hAil, zero_smul]
          exact dependsOnVars_zero _
        · refine dependsOnVars_smul _ (dependsOnVars_z ?_)
          change k.val + 1 ≤ l.val
          by_cases hiv : i.val < v
          · have hlt := hΨ_lt i hiv (Cn.e l)
            have hil : i = l := by
              by_contra hne
              apply hAil
              simpa [A, hne] using hlt
            subst hil
            exact hki
          · have hiv' : v ≤ i.val := Nat.le_of_not_lt hiv
            have hΛi : Λ i = Λ ⟨v, hv⟩ := hgamma i ⟨v, hv⟩ (by omega) le_rfl
            obtain ⟨c, hc_lt, hc_eq⟩ := hΨ_ge i hiv'
            have hAil_eq : A i l = c l := by
              simp only [A, Matrix.of_apply, hc_eq (Cn.e l), Cn.e_apply]
              simp
            have hμl : μ ≤ l := by
              by_contra hlt
              exact hAil (hAil_eq ▸ hc_lt l (not_le.mp hlt))
            have hΛl : Λ l = Λ ⟨v, hv⟩ := hΛ_ge_μ l hμl
            have hΛkl : Λ k < Λ l := by rwa [hΛl, ← hΛi]
            have hkl : k < l := by
              by_contra hlk
              exact not_le_of_gt hΛkl (Λ.mono (not_lt.mp hlk))
            exact hkl
      · have hr_eq : B'.toBoundaryData.r k w = B.r k (Ψ w) := by
          rw [hB'_pb]; rfl
        change cplx (B'.toBoundaryData.r k) w = _
        rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_rk k hk1 hkv (Ψ w), hΨ_lt k hkv w, hΨ_psi,
          ← toFn_substLin]
    -- Step 3: Linear substitution preserves absence of pure terms.
    have step3 : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f' i) := by
      intro i hiv
      refine withoutPureTerms_evalSubst (fun m => ?_) (fun m => ?_) (W.noPure i hiv)
      · exact (isWeightedHomogeneous_hol_sum_z Finset.univ (fun l => A m l)).1
      · exact (isWeightedHomogeneous_hol_sum_z Finset.univ (fun l => A m l)).2
    -- Step 4: r_1 ∘ Ψ satisfies (5.2) with f_1 ∘ Ψ, f_j ∘ Ψ depending only on w_{p+2}, …, w_n.
    have step4 :
        (∀ i : Fin n, i.val ≤ p → W2.DependsOnZFrom (p + 1) (f' i)) ∧
        (∀ w : Cn n,
          cplx (B'.toBoundaryData.r ⟨0, by have := W.hpv; have := W.hvn; omega⟩) w =
            ((2 * (w ⟨0, by have := W.hpv; have := W.hvn; omega⟩).re +
              ∑ j : Fin p, ‖w ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFn (f' ⟨0, by have := W.hpv; have := W.hvn; omega⟩) w +
            ∑ j : Fin p,
              ((2 * (w ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ *
                Poly.toFn (f' ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩) w).re : ℝ) : ℂ)) := by
      have hμ_ge : p + 1 ≤ μ.val := by
        have hv_ge : p + 1 ≤ (⟨v, hv⟩ : Fin n).val := W.hpv
        have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ μ := by
          rw [hμ_eq]
          exact hstd.three_le hv_ge
        by_contra hlt
        have hμ_le : μ.val ≤ p := Nat.lt_succ_iff.mp (not_le.mp hlt)
        by_cases hμ0 : μ.val = 0
        · have hμ_eq0 : μ = ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans W.hpv W.hvn)⟩ :=
            Fin.ext hμ0
          have h1 : Λ μ = 1 := by
            rw [hμ_eq0]
            exact hstd.hasBaseWeights.1 _
          rw [h1] at h3
          have h3' : (3 : ℝ) ≤ 1 := WithTop.coe_le_coe.mp h3
          linarith
        · have h2 : Λ μ = 2 := hstd.hasBaseWeights.2 μ (Nat.pos_of_ne_zero hμ0) hμ_le
          rw [h2] at h3
          have h3' : (3 : ℝ) ≤ 2 := WithTop.coe_le_coe.mp h3
          linarith
      refine ⟨fun i hi => ?_, fun w => ?_⟩
      · refine dependsOnVars_evalSubst (W.dep_base i hi) fun m hm => ?_
        refine dependsOnVars_sum Finset.univ _ fun l _ => ?_
        by_cases hAml : A m l = 0
        · rw [hAml, zero_smul]
          exact dependsOnVars_zero _
        · refine dependsOnVars_smul _ (dependsOnVars_z ?_)
          change p + 1 ≤ l.val
          by_cases hmv : m.val < v
          · have hlt := hΨ_lt m hmv (Cn.e l)
            have hml : m = l := by
              by_contra hne
              apply hAml
              simpa [A, hne] using hlt
            subst hml
            exact hm
          · have hmv' : v ≤ m.val := Nat.le_of_not_lt hmv
            obtain ⟨c, hc_lt, hc_eq⟩ := hΨ_ge m hmv'
            have hAml_eq : A m l = c l := by
              simp only [A, Matrix.of_apply, hc_eq (Cn.e l), Cn.e_apply]
              simp
            have hμl : μ ≤ l := by
              by_contra hlt
              exact hAml (hAml_eq ▸ hc_lt l (not_le.mp hlt))
            exact le_trans hμ_ge hμl
      · have hpv := W.hpv
        have hvn := W.hvn
        have hr_eq : B'.toBoundaryData.r ⟨0, by omega⟩ w = B.r ⟨0, by omega⟩ (Ψ w) := by
          rw [hB'_pb]; rfl
        change cplx (B'.toBoundaryData.r ⟨0, by omega⟩) w = _
        rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_r1 (Ψ w)]
        have h0lt : (⟨0, by omega⟩ : Fin n).val < v := by dsimp; omega
        rw [hΨ_lt ⟨0, by omega⟩ h0lt w]
        have hsum1 :
            ∑ j : Fin p, ‖(Ψ w) ⟨j.val + 1, by omega⟩‖ ^ 2 =
            ∑ j : Fin p, ‖w ⟨j.val + 1, by omega⟩‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hΨ_lt ⟨j.val + 1, by omega⟩ (by dsimp; omega) w]
        have hsum2 :
            ∑ j : Fin p, ((2 * ((Ψ w) ⟨j.val + 1, by omega⟩ *
              Poly.toFn (W.f ⟨j.val + 1, by omega⟩) (Ψ w)).re : ℝ) : ℂ) =
            ∑ j : Fin p, ((2 * (w ⟨j.val + 1, by omega⟩ *
              Poly.toFn (f' ⟨j.val + 1, by omega⟩) w).re : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hΨ_lt ⟨j.val + 1, by omega⟩ (by dsimp; omega) w, hΨ_psi, ← toFn_substLin]
        rw [hsum1, hsum2, hΨ_psi, ← toFn_substLin]
    have hB'_norm : Normalized p v B'.toBoundaryData :=
      ⟨⟨W.hpv, W.hvn, f', step3, step4.1, step2.1, step2.2, step4.2⟩⟩
    exact ⟨hΨ_kmaps, B', hB'_pb, hB'_hom, hB'_norm, hB'_cmt, hB'_cstar, hB'_psh⟩
  · intro k' N emb' emb'' hemb' hemb'' hdisj embed
    -- Step 5: Restriction to E_J with parameters θ = z_{J''}, and N = 0 reduction.
    have step5 :
        (∀ D_param : ParamData (v + k') N,
          (∀ (k : Fin (v + k')) (hk : IsActiveSystemIdx p v k),
            ∀ (u : Cn (v + k')) (θ : Cn N),
              D_param.r k (u, θ) =
                B.r ⟨k.val, by
                  rcases hk with h0 | ⟨_, hkv⟩ <;> omega⟩ (embed u θ)) →
          IsNormalizedParam p v D_param) ∧
        (N = 0 →
          ∀ D₀ : BoundaryData (v + k'),
            (∀ (k : Fin (v + k')) (hk : IsActiveSystemIdx p v k),
              ∀ u : Cn (v + k'),
                D₀.r k u =
                  B.r ⟨k.val, by
                    rcases hk with h0 | ⟨_, hkv⟩ <;> omega⟩ (embed u 0)) →
            Normalized p v D₀) := by
      classical
      obtain ⟨W⟩ := hnorm
      let φ : Fin n → Poly (Fin (v + k') ⊕ Fin N) := fun m =>
        if hm : m.val < v then Poly.zParam ⟨m.val, Nat.lt_add_right k' hm⟩
        else if h1 : ∃ a : Fin k', emb' a = m then
          Poly.zParam ⟨v + (Classical.choose h1).val, Nat.add_lt_add_left (Classical.choose h1).isLt v⟩
        else if h2 : ∃ b : Fin N, emb'' b = m then
          Poly.theta (Classical.choose h2)
        else 0
      have hembed : ∀ (u : Cn (v + k')) (θ : Cn N) (m : Fin n),
          (embed u θ) m = Poly.toFnParam (φ m) (u, θ) := by
        intro u θ m
        change ((∑ i : Fin v,
              u ⟨i.val, Nat.lt_add_right k' i.isLt⟩ • Cn.e ⟨i.val, lt_trans i.isLt hv⟩) +
            (∑ a : Fin k', u ⟨v + a.val, Nat.add_lt_add_left a.isLt v⟩ • Cn.e (emb' a)) +
            (∑ b : Fin N, θ b • Cn.e (emb'' b))) m = Poly.toFnParam (φ m) (u, θ)
        rw [PiLp.add_apply, PiLp.add_apply, cn_sum_apply, cn_sum_apply, cn_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
        by_cases hm : m.val < v
        · have hs1 : ∑ i : Fin v, u ⟨i.val, Nat.lt_add_right k' i.isLt⟩ *
              (if m = ⟨i.val, lt_trans i.isLt hv⟩ then (1 : ℂ) else 0) =
              u ⟨m.val, Nat.lt_add_right k' hm⟩ := by
            rw [Finset.sum_eq_single ⟨m.val, hm⟩]
            · simp
            · intro i _ hi
              have hne : m ≠ ⟨i.val, lt_trans i.isLt hv⟩ := fun h =>
                hi (Fin.ext (congrArg Fin.val h).symm)
              simp [hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          have hs2 : ∑ a : Fin k', u ⟨v + a.val, Nat.add_lt_add_left a.isLt v⟩ *
              (if m = emb' a then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            have ha := hemb' a
            have hne : m ≠ emb' a := fun h => by
              have := congrArg Fin.val h
              omega
            simp [hne]
          have hs3 : ∑ b : Fin N, θ b * (if m = emb'' b then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hb := hemb'' b
            have hne : m ≠ emb'' b := fun h => by
              have := congrArg Fin.val h
              omega
            simp [hne]
          rw [hs1, hs2, hs3, add_zero, add_zero]
          simp [φ, hm]
        · have hs1 : ∑ i : Fin v, u ⟨i.val, Nat.lt_add_right k' i.isLt⟩ *
              (if m = ⟨i.val, lt_trans i.isLt hv⟩ then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : m ≠ ⟨i.val, lt_trans i.isLt hv⟩ := fun h => by
              have hval := congrArg Fin.val h
              dsimp at hval
              have hi := i.isLt
              omega
            simp [hne]
          by_cases h1 : ∃ a : Fin k', emb' a = m
          · let a₀ := Classical.choose h1
            have ha₀ : emb' a₀ = m := Classical.choose_spec h1
            have hs2 : ∑ a : Fin k', u ⟨v + a.val, Nat.add_lt_add_left a.isLt v⟩ *
                (if m = emb' a then (1 : ℂ) else 0) =
                u ⟨v + a₀.val, Nat.add_lt_add_left a₀.isLt v⟩ := by
              rw [Finset.sum_eq_single a₀]
              · simp [ha₀]
              · intro a _ ha
                have hne : m ≠ emb' a := fun h => ha (emb'.injective (ha₀.trans h)).symm
                simp [hne]
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ _))
            have hs3 : ∑ b : Fin N, θ b * (if m = emb'' b then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : m ≠ emb'' b := fun h =>
                Set.disjoint_left.mp hdisj ⟨a₀, ha₀⟩ ⟨b, h.symm⟩
              simp [hne]
            rw [hs1, hs2, hs3, zero_add, add_zero]
            simp [φ, hm, h1, a₀]
          · have hs2 : ∑ a : Fin k', u ⟨v + a.val, Nat.add_lt_add_left a.isLt v⟩ *
                (if m = emb' a then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have hne : m ≠ emb' a := fun h => h1 ⟨a, h.symm⟩
              simp [hne]
            by_cases h2 : ∃ b : Fin N, emb'' b = m
            · let b₀ := Classical.choose h2
              have hb₀ : emb'' b₀ = m := Classical.choose_spec h2
              have hs3 : ∑ b : Fin N, θ b * (if m = emb'' b then (1 : ℂ) else 0) = θ b₀ := by
                rw [Finset.sum_eq_single b₀]
                · simp [hb₀]
                · intro b _ hb
                  have hne : m ≠ emb'' b := fun h => hb (emb''.injective (hb₀.trans h)).symm
                  simp [hne]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              rw [hs1, hs2, hs3, zero_add, zero_add]
              simp [φ, hm, h1, h2, b₀]
            · have hs3 : ∑ b : Fin N, θ b * (if m = emb'' b then (1 : ℂ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun b _ => ?_
                have hne : m ≠ emb'' b := fun h => h2 ⟨b, h.symm⟩
                simp [hne]
              rw [hs1, hs2, hs3, zero_add, zero_add]
              simp [φ, hm, h1, h2]
      have htoFnParam : ∀ (q : Poly (Fin n)) (u : Cn (v + k')) (θ : Cn N),
          Poly.toFnParam (evalSubst φ q) (u, θ) = Poly.toFn q (embed u θ) := by
        intro q u θ
        change Poly.zeval (evalSubst φ q) (Sum.elim (fun j => u j) (fun l => θ l)) =
          Poly.zeval q (fun m => (embed u θ) m)
        rw [zeval_evalSubst]
        congr 1
        funext m
        exact (hembed u θ m).symm
      let f_param : Fin (v + k') → Poly (Fin (v + k') ⊕ Fin N) := fun i =>
        if hi : i.val < v then evalSubst φ (W.f ⟨i.val, lt_trans hi hv⟩) else 0
      have hembed_lt : ∀ (u : Cn (v + k')) (θ : Cn N) (i : Fin (v + k')) (hi : i.val < v),
          (embed u θ) ⟨i.val, lt_trans hi hv⟩ = u i := by
        intro u θ i hi
        rw [hembed u θ ⟨i.val, lt_trans hi hv⟩]
        simp [φ, hi]
      have hf_param_lt : ∀ (u : Cn (v + k')) (θ : Cn N) (i : Fin (v + k')) (hi : i.val < v),
          Poly.toFn (W.f ⟨i.val, lt_trans hi hv⟩) (embed u θ) =
            Poly.toFnParam (f_param i) (u, θ) := by
        intro u θ i hi
        simp [f_param, hi, htoFnParam]
      have hφ_hol : ∀ m : Fin n, (φ m).IsWeightedHomogeneous (holWt _) 1 := by
        intro m
        dsimp [φ]
        split_ifs
        · exact (isWeightedHomogeneous_hol_z _).1
        · exact (isWeightedHomogeneous_hol_z _).1
        · exact (isWeightedHomogeneous_hol_z _).1
        · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ 1
      have hφ_anti : ∀ m : Fin n, (φ m).IsWeightedHomogeneous (antiWt _) 0 := by
        intro m
        dsimp [φ]
        split_ifs
        · exact (isWeightedHomogeneous_hol_z _).2
        · exact (isWeightedHomogeneous_hol_z _).2
        · exact (isWeightedHomogeneous_hol_z _).2
        · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ 0
      have h_noPure : ∀ i : Fin (v + k'), i.val < v → W2.WithoutPureTerms (f_param i) := by
        intro i hi
        dsimp [f_param]
        simp only [hi, ↓reduceDIte]
        exact withoutPureTerms_evalSubst hφ_hol hφ_anti (W.noPure ⟨i.val, lt_trans hi hv⟩ hi)
      let T_base : Set (Fin (v + k') ⊕ Fin N) :=
        Sum.elim (fun j => p + 1 ≤ j.val) (fun _ => True)
      have h_dep_base : ∀ i : Fin (v + k'), i.val ≤ p →
          W2.DependsOnZParamFrom (p + 1) (f_param i) := by
        intro i hi
        have hiv : i.val < v := lt_of_le_of_lt hi W.hpv
        dsimp [f_param]
        simp only [hiv, ↓reduceDIte]
        have hdep : DependsOnVars T_base (evalSubst φ (W.f ⟨i.val, lt_trans hiv hv⟩)) := by
          refine dependsOnVars_evalSubst (W.dep_base ⟨i.val, lt_trans hiv hv⟩ hi) fun m hm => ?_
          dsimp [φ]
          split_ifs with hmv h1 h2
          · exact dependsOnVars_z (show p + 1 ≤ m.val from hm)
          · exact dependsOnVars_z (show p + 1 ≤ v + (Classical.choose h1).val by
              have := W.hpv; omega)
          · exact dependsOnVars_z (by trivial)
          · exact dependsOnVars_zero T_base
        intro α β γ δ hc j hj
        have hjT : Sum.inl j ∉ T_base := hj
        exact hdep (Sum.elim α γ) (Sum.elim β δ) hc (Sum.inl j) hjT
      refine ⟨fun D_param hD_param => ?_, fun hN D₀ hD₀ => ?_⟩
      · refine ⟨⟨W.hpv, Nat.le_add_right v k', f_param, h_noPure, h_dep_base, ?_, ?_⟩⟩
        · intro k hk1 hkv u θ
          have hk_act : IsActiveSystemIdx p v k := Or.inr ⟨hk1, hkv⟩
          have hr_eq := hD_param k hk_act u θ
          change cplx (D_param.r k) (u, θ) = _
          rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_rk ⟨k.val, lt_trans hkv hv⟩ hk1 hkv (embed u θ),
            hembed_lt u θ k hkv, hf_param_lt u θ k hkv]
        · intro u θ
          have hpv := W.hpv
          have h0_lt : (⟨0, by omega⟩ : Fin (v + k')).val < v := by dsimp; omega
          have h0_act : IsActiveSystemIdx p v (⟨0, by omega⟩ : Fin (v + k')) := Or.inl rfl
          have hr_eq := hD_param ⟨0, by omega⟩ h0_act u θ
          change cplx (D_param.r ⟨0, by omega⟩) (u, θ) = _
          rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_r1 (embed u θ)]
          rw [hembed_lt u θ ⟨0, by omega⟩ h0_lt]
          rw [hf_param_lt u θ ⟨0, by omega⟩ h0_lt]
          have hsum1 :
              ∑ j : Fin p, ‖(embed u θ) ⟨j.val + 1, by have := W.hvn; omega⟩‖ ^ 2 =
              ∑ j : Fin p, ‖u ⟨j.val + 1, by omega⟩‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hembed_lt u θ ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          have hsum2 :
              ∑ j : Fin p, ((2 * ((embed u θ) ⟨j.val + 1, by have := W.hvn; omega⟩ *
                Poly.toFn (W.f ⟨j.val + 1, by have := W.hvn; omega⟩) (embed u θ)).re : ℝ) : ℂ) =
              ∑ j : Fin p, ((2 * (u ⟨j.val + 1, by omega⟩ *
                Poly.toFnParam (f_param ⟨j.val + 1, by omega⟩) (u, θ)).re : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hembed_lt u θ ⟨j.val + 1, by omega⟩ (by dsimp; omega),
              hf_param_lt u θ ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          rw [hsum1, hsum2]
      · subst hN
        let f₀ : Fin (v + k') → Poly (Fin (v + k')) := fun i => Poly.equivZero (f_param i)
        have hf₀_lt : ∀ (u : Cn (v + k')) (i : Fin (v + k')) (hi : i.val < v),
            Poly.toFn (W.f ⟨i.val, lt_trans hi hv⟩) (embed u 0) = Poly.toFn (f₀ i) u := by
          intro u i hi
          dsimp [f₀]
          rw [← Poly.toFnParam_zero_right (f_param i) u 0, ← hf_param_lt u 0 i hi]
        refine ⟨⟨W.hpv, Nat.le_add_right v k', f₀, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro i hi
          exact (W2.withoutPureTerms_equivZero_iff (f_param i)).mp (h_noPure i hi)
        · intro i hi α β hc j hj
          have hc' : Poly.zcoeffParam (f_param i) α β 0 0 ≠ 0 := by
            simpa [f₀, Poly.zcoeffParam_zero_right] using hc
          exact h_dep_base i hi α β 0 0 hc' j hj
        · intro k hk1 hkv
          let T_k : Set (Fin (v + k') ⊕ Fin 0) :=
            Sum.elim (fun j => k.val + 1 ≤ j.val) (fun _ => False)
          have hdep_k : DependsOnVars T_k (f_param k) := by
            dsimp [f_param]
            simp only [hkv, ↓reduceDIte]
            refine dependsOnVars_evalSubst (W.dep_rk ⟨k.val, lt_trans hkv hv⟩ hk1 hkv)
              fun m hm => ?_
            by_cases hmv : m.val < v
            · simp only [φ, hmv, ↓reduceDIte]
              exact dependsOnVars_z (show k.val + 1 ≤ m.val from hm)
            · by_cases h1 : ∃ a : Fin k', emb' a = m
              · simp only [φ, hmv, h1, ↓reduceDIte]
                exact dependsOnVars_z (show k.val + 1 ≤ v + (Classical.choose h1).val by omega)
              · have h2 : ¬ ∃ b : Fin 0, emb'' b = m := fun ⟨b, _⟩ => Fin.elim0 b
                simp only [φ, hmv, h1, h2, ↓reduceDIte]
                exact dependsOnVars_zero T_k
          intro α β hc j hj
          have hc' : Poly.zcoeffParam (f_param k) α β 0 0 ≠ 0 := by
            simpa [f₀, Poly.zcoeffParam_zero_right] using hc
          have hjT : Sum.inl j ∉ T_k := hj
          exact hdep_k (Sum.elim α 0) (Sum.elim β 0) hc' (Sum.inl j) hjT
        · intro k hk1 hkv u
          have hk_act : IsActiveSystemIdx p v k := Or.inr ⟨hk1, hkv⟩
          have hr_eq := hD₀ k hk_act u
          change cplx (D₀.r k) u = _
          rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_rk ⟨k.val, lt_trans hkv hv⟩ hk1 hkv (embed u 0),
            hembed_lt u 0 k hkv, hf₀_lt u k hkv]
        · intro u
          have hpv := W.hpv
          have h0_lt : (⟨0, by omega⟩ : Fin (v + k')).val < v := by dsimp; omega
          have h0_act : IsActiveSystemIdx p v (⟨0, by omega⟩ : Fin (v + k')) := Or.inl rfl
          have hr_eq := hD₀ ⟨0, by omega⟩ h0_act u
          change cplx (D₀.r ⟨0, by omega⟩) u = _
          rw [cplx_apply, hr_eq, ← cplx_apply, W.eq_r1 (embed u 0)]
          rw [hembed_lt u 0 ⟨0, by omega⟩ h0_lt]
          rw [hf₀_lt u ⟨0, by omega⟩ h0_lt]
          have hsum1 :
              ∑ j : Fin p, ‖(embed u 0) ⟨j.val + 1, by have := W.hvn; omega⟩‖ ^ 2 =
              ∑ j : Fin p, ‖u ⟨j.val + 1, by omega⟩‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hembed_lt u 0 ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          have hsum2 :
              ∑ j : Fin p, ((2 * ((embed u 0) ⟨j.val + 1, by have := W.hvn; omega⟩ *
                Poly.toFn (W.f ⟨j.val + 1, by have := W.hvn; omega⟩) (embed u 0)).re : ℝ) : ℂ) =
              ∑ j : Fin p, ((2 * (u ⟨j.val + 1, by omega⟩ *
                Poly.toFn (f₀ ⟨j.val + 1, by omega⟩) u).re : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hembed_lt u 0 ⟨j.val + 1, by omega⟩ (by dsimp; omega),
              hf₀_lt u ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          rw [hsum1, hsum2]
    exact step5

end Catlin.C84.W4

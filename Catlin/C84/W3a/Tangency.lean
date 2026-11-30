import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W3a.LinearPullback
import Catlin.C84.W3a.WeightVars

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

private noncomputable def linSubst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Fin n ⊕ Fin n → Poly (Fin n) :=
  Sum.elim
    (fun i => ∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l)
    (fun i => ∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l)

private noncomputable def evalLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (q : Poly (Fin n)) : Poly (Fin n) :=
  MvPolynomial.aeval (linSubst A) q

private theorem toFn_evalLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (q : Poly (Fin n))
    (z : Cn n) :
    Poly.toFn (evalLin A q) z = Poly.toFn q (psiMap A z) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [evalLin, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFn_C, Poly.toFn_C]
  | add p r hp hr =>
    rw [evalLin, map_add]
    change Poly.toFn (evalLin A p + evalLin A r) z = Poly.toFn (p + r) (psiMap A z)
    rw [Poly.toFn_add, Poly.toFn_add, hp, hr]
  | mul_X p s ih =>
    rw [evalLin, map_mul]
    change Poly.toFn (evalLin A p * MvPolynomial.aeval (linSubst A) (MvPolynomial.X s)) z =
      Poly.toFn (p * MvPolynomial.X s) (psiMap A z)
    rw [Poly.toFn_mul, Poly.toFn_mul, ih, MvPolynomial.aeval_X]
    congr 1
    rcases s with i | i
    · change Poly.toFn (∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l) z =
        Poly.toFn (Poly.z i) (psiMap A z)
      simp [Poly.toFn, Poly.zeval, Poly.z, psiMap_apply]
    · change Poly.toFn (∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l) z =
        Poly.toFn (Poly.zbar i) (psiMap A z)
      simp [Poly.toFn, Poly.zeval, Poly.zbar, psiMap_apply, map_sum, map_mul]

private def holWt (n : ℕ) : Fin n ⊕ Fin n → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def antiWt (n : ℕ) : Fin n ⊕ Fin n → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem weight_holWt_biIdx {n : ℕ} (α β : Fin n → ℕ) :
    Finsupp.weight (holWt n) (Poly.biIdx α β) = midxAbs α := by
  simp only [Finsupp.weight_apply, holWt, midxAbs]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [Poly.biIdx_inl, Poly.biIdx_inr]

private theorem weight_antiWt_biIdx {n : ℕ} (α β : Fin n → ℕ) :
    Finsupp.weight (antiWt n) (Poly.biIdx α β) = midxAbs β := by
  simp only [Finsupp.weight_apply, antiWt, midxAbs]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [Poly.biIdx_inl, Poly.biIdx_inr]

private theorem one_le_midxAbs_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    1 ≤ midxAbs α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
  exact (Nat.pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem isHomog_linSubst_hol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n ⊕ Fin n) :
    (linSubst A s).IsWeightedHomogeneous (holWt n) (holWt n s) := by
  rcases s with i | i
  · change (∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l).IsWeightedHomogeneous (holWt n) 1
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 1 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt n) (Sum.inl l)).C_mul (A i l)
  · change (∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l).IsWeightedHomogeneous
        (holWt n) 0
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 0 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt n) (Sum.inr l)).C_mul
      (starRingEnd ℂ (A i l))

private theorem isHomog_linSubst_anti {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n ⊕ Fin n) :
    (linSubst A s).IsWeightedHomogeneous (antiWt n) (antiWt n s) := by
  rcases s with i | i
  · change (∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l).IsWeightedHomogeneous (antiWt n) 0
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 0 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt n) (Sum.inl l)).C_mul (A i l)
  · change (∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l).IsWeightedHomogeneous
        (antiWt n) 1
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 1 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt n) (Sum.inr l)).C_mul
      (starRingEnd ℂ (A i l))

private theorem withoutPureTerms_evalLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {q : Poly (Fin n)} (hq : W2.WithoutPureTerms q) :
    W2.WithoutPureTerms (evalLin A q) := by
  classical
  have hsum_np : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, W2.WithoutPureTerms (evalLin A (MvPolynomial.monomial d (q.coeff d)))) →
      W2.WithoutPureTerms (∑ d ∈ s, evalLin A (MvPolynomial.monomial d (q.coeff d))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact W2.withoutPureTerms_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a t)).add
        (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
  have hq_eq : evalLin A q = ∑ d ∈ q.support, evalLin A (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, evalLin, map_sum]
    rfl
  rw [hq_eq]
  refine hsum_np q.support fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0
    rw [MvPolynomial.monomial_zero', evalLin, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact W2.withoutPureTerms_C (q.coeff 0)
  · let α : Fin n → ℕ := fun i => d (Sum.inl i)
    let β : Fin n → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hzc : Poly.zcoeff q α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    have hnp : ¬ W2.IsPureIdx α β := hq α β hzc
    have hAB_ne : ¬ (α = 0 ∧ β = 0) := by
      rintro ⟨hα0, hβ0⟩
      apply hd0
      rw [← hbi, hα0, hβ0]
      exact Poly.biIdx_zero
    have hα_ne : α ≠ 0 := fun hα0 =>
      hnp (Or.inr ⟨hα0, fun hβ0 => hAB_ne ⟨hα0, hβ0⟩⟩)
    have hβ_ne : β ≠ 0 := fun hβ0 =>
      hnp (Or.inl ⟨hβ0, hα_ne⟩)
    let r : Poly (Fin n) := evalLin A (MvPolynomial.monomial d (q.coeff d))
    have hr_eq : r = MvPolynomial.C (q.coeff d) * ∏ s ∈ d.support, (linSubst A s) ^ (d s) := by
      change MvPolynomial.aeval (linSubst A) (MvPolynomial.monomial d (q.coeff d)) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hr_hol : r.IsWeightedHomogeneous (holWt n) (Finsupp.weight (holWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (linSubst A s) ^ (d s)) (fun s => d s • holWt n s)
        (fun s _ => (isHomog_linSubst_hol A s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hr_anti : r.IsWeightedHomogeneous (antiWt n) (Finsupp.weight (antiWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (linSubst A s) ^ (d s)) (fun s => d s • antiWt n s)
        (fun s _ => (isHomog_linSubst_anti A s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hwt_hol_pos : 0 < Finsupp.weight (holWt n) d := by
      rw [← hbi, weight_holWt_biIdx]
      exact one_le_midxAbs_of_ne_zero hα_ne
    have hwt_anti_pos : 0 < Finsupp.weight (antiWt n) d := by
      rw [← hbi, weight_antiWt_biIdx]
      exact one_le_midxAbs_of_ne_zero hβ_ne
    intro A' B' hc hpure
    have hc' : r.coeff (Poly.biIdx A' B') ≠ 0 := hc
    have hA_sum : midxAbs A' = Finsupp.weight (holWt n) d := by
      have h := hr_hol hc'
      rwa [weight_holWt_biIdx] at h
    have hB_sum : midxAbs B' = Finsupp.weight (antiWt n) d := by
      have h := hr_anti hc'
      rwa [weight_antiWt_biIdx] at h
    have hA'_ne : A' ≠ 0 := fun h0 => by
      have : midxAbs A' = 0 := by simp [midxAbs, h0]
      omega
    have hB'_ne : B' ≠ 0 := fun h0 => by
      have : midxAbs B' = 0 := by simp [midxAbs, h0]
      omega
    rcases hpure with ⟨hB0, _⟩ | ⟨hA0, _⟩
    · exact hB'_ne hB0
    · exact hA'_ne hA0

private theorem dependsOnZ_mul {n : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) (hq : W2.DependsOnZ S q) : W2.DependsOnZ S (p * q) := by
  classical
  intro α β hc i hi
  have hmem : Poly.biIdx α β ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hc
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hmem) with ⟨d₁, hd₁, d₂, hd₂, hsum⟩
  have hd₁' := hp (fun j => d₁ (Sum.inl j)) (fun j => d₁ (Sum.inr j))
    (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact MvPolynomial.mem_support_iff.mp hd₁) i hi
  have hd₂' := hq (fun j => d₂ (Sum.inl j)) (fun j => d₂ (Sum.inr j))
    (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact MvPolynomial.mem_support_iff.mp hd₂) i hi
  have h1 := congrArg (fun d => d (Sum.inl i)) hsum
  have h2 := congrArg (fun d => d (Sum.inr i)) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inl, Poly.biIdx_inr] at h1 h2
  omega

private theorem dependsOnZ_one {n : ℕ} (S : Set (Fin n)) :
    W2.DependsOnZ S (1 : Poly (Fin n)) := by
  simpa using W2.dependsOnZ_C S (1 : ℂ)

private theorem dependsOnZ_pow {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) (m : ℕ) : W2.DependsOnZ S (p ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact dependsOnZ_one S
  | succ m ih =>
    rw [pow_succ]
    exact dependsOnZ_mul ih hp

private theorem dependsOnZ_sum {n : ℕ} {ι : Type*} {S : Set (Fin n)}
    (s : Finset ι) (g : ι → Poly (Fin n)) (hg : ∀ a ∈ s, W2.DependsOnZ S (g a)) :
    W2.DependsOnZ S (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact W2.dependsOnZ_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_prod {n : ℕ} {ι : Type*} {S : Set (Fin n)}
    (s : Finset ι) (g : ι → Poly (Fin n)) (hg : ∀ a ∈ s, W2.DependsOnZ S (g a)) :
    W2.DependsOnZ S (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact dependsOnZ_one S
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZ_mul (hg a (Finset.mem_insert_self a t))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_C_mul_z {n : ℕ} {S : Set (Fin n)} (a : ℂ) {l : Fin n}
    (hl : a ≠ 0 → l ∈ S) :
    W2.DependsOnZ S (MvPolynomial.C a * Poly.z l) := by
  by_cases ha : a = 0
  · simp [ha]
  · intro α β hc i hi
    have hne : i ≠ l := fun heq => hi (heq ▸ hl ha)
    have hc' : (MvPolynomial.C a * Poly.z l : Poly (Fin n)).coeff (Poly.biIdx α β) ≠ 0 := hc
    rw [MvPolynomial.coeff_C_mul, Poly.z, MvPolynomial.coeff_X] at hc'
    split_ifs at hc' with heq
    · have h1 := congrArg (fun d => d (Sum.inl i)) heq
      have h2 := congrArg (fun d => d (Sum.inr i)) heq
      simp only [Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr] at h1 h2
      have hinl : Sum.inl l ≠ (Sum.inl i : Fin n ⊕ Fin n) := fun h => hne (Sum.inl.inj h).symm
      have hinr : Sum.inl l ≠ (Sum.inr i : Fin n ⊕ Fin n) := Sum.inl_ne_inr
      simp [hinl, hinr] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · exact False.elim (hc' (mul_zero a))

private theorem dependsOnZ_C_mul_zbar {n : ℕ} {S : Set (Fin n)} (a : ℂ) {l : Fin n}
    (hl : a ≠ 0 → l ∈ S) :
    W2.DependsOnZ S (MvPolynomial.C a * Poly.zbar l) := by
  by_cases ha : a = 0
  · simp [ha]
  · intro α β hc i hi
    have hne : i ≠ l := fun heq => hi (heq ▸ hl ha)
    have hc' : (MvPolynomial.C a * Poly.zbar l : Poly (Fin n)).coeff (Poly.biIdx α β) ≠ 0 := hc
    rw [MvPolynomial.coeff_C_mul, Poly.zbar, MvPolynomial.coeff_X] at hc'
    split_ifs at hc' with heq
    · have h1 := congrArg (fun d => d (Sum.inl i)) heq
      have h2 := congrArg (fun d => d (Sum.inr i)) heq
      simp only [Finsupp.single_apply, Poly.biIdx_inl, Poly.biIdx_inr] at h1 h2
      have hinl : Sum.inr l ≠ (Sum.inl i : Fin n ⊕ Fin n) := Sum.inr_ne_inl
      have hinr : Sum.inr l ≠ (Sum.inr i : Fin n ⊕ Fin n) := fun h => hne (Sum.inr.inj h).symm
      simp [hinl, hinr] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · exact False.elim (hc' (mul_zero a))

private theorem dependsOnZ_evalLin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {S₀ S₁ : Set (Fin n)} {q : Poly (Fin n)}
    (hq : W2.DependsOnZ S₀ q) (hA : ∀ i ∈ S₀, ∀ l : Fin n, A i l ≠ 0 → l ∈ S₁) :
    W2.DependsOnZ S₁ (evalLin A q) := by
  classical
  have hq_eq : evalLin A q = ∑ d ∈ q.support, evalLin A (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, evalLin, map_sum]
    rfl
  rw [hq_eq]
  refine dependsOnZ_sum q.support _ fun d hd => ?_
  rw [evalLin, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine dependsOnZ_mul (W2.dependsOnZ_C S₁ (q.coeff d)) ?_
  refine dependsOnZ_prod d.support _ fun s hs => ?_
  refine dependsOnZ_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  have hzc : Poly.zcoeff q (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact MvPolynomial.mem_support_iff.mp hd
  rcases s with i | i
  · have hi_mem : i ∈ S₀ := by
      by_contra hi
      exact hs_ne (hq _ _ hzc i hi).1
    change W2.DependsOnZ S₁ (∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l)
    refine dependsOnZ_sum (Finset.univ : Finset (Fin n)) _ fun l _ => ?_
    exact dependsOnZ_C_mul_z (A i l) (hA i hi_mem l)
  · have hi_mem : i ∈ S₀ := by
      by_contra hi
      exact hs_ne (hq _ _ hzc i hi).2
    change W2.DependsOnZ S₁ (∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l)
    refine dependsOnZ_sum (Finset.univ : Finset (Fin n)) _ fun l _ => ?_
    refine dependsOnZ_C_mul_zbar (starRingEnd ℂ (A i l)) fun hne => ?_
    exact hA i hi_mem l (fun h0 => hne (by simp [h0]))

private theorem dz_psiMap_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (j k : Fin n) (z₀ : Cn n) :
    dz j (fun z : Cn n => psiMap A z k) z₀ = A k j := by
  have hd : ∀ m ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun w : Cn n => A k m * w m) z₀ :=
    fun m _ => (differentiableAt_const (A k m)).mul
      (((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
  simp only [psiMap_apply]
  rw [dz_finset_sum Finset.univ hd j]
  have hterm : ∀ m : Fin n,
      dz j (fun w : Cn n => A k m * w m) z₀ = if m = j then A k m else 0 := by
    intro m
    rw [dz_const_mul, dz_coord]
    split_ifs <;> ring
  simp [hterm]

/-- [c84:aux:W3-tangency] After a linear map `Φ ∈ 𝒦(Λ)` fixing `(w_1, …, w_η)` and adding linear
combinations of `{w_k : k ≤ η, λ_k = λ_{η+1}}` to `(w_{η+1}, …, w_n)` (`Φ = id` if
`λ_η < λ_{η+1}`), the pulled-back system `ℬ' = Φ^* ℬ_η` (`η ≤ n - 2`) satisfies `(T1)`–`(T6)` and
each `L'_k` (`2 ≤ k ≤ η`) has zero `∂_{w_j}`-component for `j > η` (in particular is tangent to
`ℂ^{η+1} = {w_{η+2} = ⋯ = w_n = 0}`). -/
theorem tangency {n p η : ℕ} (hηn : η + 2 ≤ n)
    {B : BoundarySystem n Set.univ 0 p η} {Λ : Weight n}
    (h : W4.Thm61Hyp p η Λ B) :
    ∃ (c : Fin n → Fin n → ℂ) (B' : BoundarySystem n Set.univ 0 p η),
      let Φ : Cn n → Cn n := fun w =>
        Cn.mk fun j =>
          if j.val < η then w j
          else w j +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < η ∧ Λ k = Λ ⟨η, by omega⟩),
              c k j * w k
      Φ ∈ Λ.kmaps ∧
      (∃ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A ∧ LambdaBlockDiag Λ A ∧ Φ = psiMap A) ∧
      (Λ ⟨η - 1, by have := B.hpv; omega⟩ < Λ ⟨η, by omega⟩ → Φ = id) ∧
      B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
      W4.Thm61Hyp p η Λ B' ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < η →
        ∀ j : Fin n, η ≤ j.val → ∀ w : Cn n, B'.L k w j = 0) := by
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    Λ.isFinite_iff_recip_pos.mp h.isStandard.isFinite
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip := by
    funext i
    simp [lam, Weight.toRealTuple]
  have h_normal :=
    normalForm h.hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized h.commutator_eq h.isPsh
  rcases h_normal with ⟨f, _, h_rk, h_r1, _, _, _, h_Lk⟩
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => k.val < η ∧ Λ k = Λ ⟨η, by omega⟩)
  have hS_p1 : ∀ k ∈ S, p + 1 ≤ k.val := by
    intro k hk
    have hΛk : Λ k = Λ ⟨η, by omega⟩ := (Finset.mem_filter.mp hk).2.2
    have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ k := by
      rw [hΛk]
      exact h.isStandard.three_le (by simpa using B.hpv)
    by_contra hlt
    have hk_le : k.val ≤ p := Nat.lt_succ_iff.mp (not_le.mp hlt)
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, B.hn⟩ := Fin.ext hk0
      rw [hk_eq, h.isStandard.hasBaseWeights.1 B.hn] at h3
      have h3' : (3 : ℝ) ≤ 1 := WithTop.coe_le_coe.mp h3
      linarith
    · have hk_eq := h.isStandard.hasBaseWeights.2 k (Nat.pos_of_ne_zero hk0) hk_le
      rw [hk_eq] at h3
      have h3' : (3 : ℝ) ≤ 2 := WithTop.coe_le_coe.mp h3
      linarith
  -- Step 1: If `λ_η < λ_{η+1}`, then `S = ∅` and all `L_k` (`k ≤ η`) already have zero `∂_j`-coefficient (`j > η`).
  have step1 :
      (Λ ⟨η - 1, by have := B.hpv; omega⟩ < Λ ⟨η, by omega⟩ → S = ∅) ∧
      (Λ ⟨η - 1, by have := B.hpv; omega⟩ < Λ ⟨η, by omega⟩ →
        ∀ k : Fin n, 1 ≤ k.val → k.val < η →
          ∀ j : Fin n, η ≤ j.val → ∀ w : Cn n, B.L k w j = 0) := by
    refine ⟨fun hlt => ?_, fun hlt k hk1 hkη j hjη w => ?_⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hkη, hΛk⟩
      have hle : Λ k ≤ Λ ⟨η - 1, by have := B.hpv; omega⟩ :=
        Λ.mono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt hkη))
      exact ne_of_lt (lt_of_le_of_lt hle hlt) hΛk
    · have hk_le : Λ k ≤ Λ ⟨η - 1, by have := B.hpv; omega⟩ :=
        Λ.mono (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt hkη))
      have hj_ge : Λ ⟨η, by omega⟩ ≤ Λ j :=
        Λ.mono (Fin.le_iff_val_le_val.mpr hjη)
      have hkj : Λ k < Λ j := lt_of_lt_of_le (lt_of_le_of_lt hk_le hlt) hj_ge
      have hw_neg : Λ.recip j - Λ.recip k < 0 :=
        sub_lt_zero.mpr ((wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le j)).mpr hkj)
      obtain ⟨q, hq_hom, hq_fn⟩ :=
        ((isHomogRelativeTo_univ_iff Λ B).mp h.isHomog.2).2.2 k hk1 hkη j
      have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
        rw [hinv_lam]; exact hq_hom
      have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hw_neg
      have hval := congrFun hq_fn w
      change B.L k w j = Poly.toFn q w at hval
      simpa [hq0, Poly.toFn, Poly.zeval] using hval
  -- Step 2: Upper-triangular inversion on `S` yields `c k j` with `∑_{i ∈ S} L_k^i(0) c^i_j = L_k^j(0)`.
  have step2 :
      ∃ c : Fin n → Fin n → ℂ,
        (∀ k j : Fin n, (k ∉ S ∨ j.val < η) → c k j = 0) ∧
        (∀ k ∈ S, ∀ j : Fin n, η ≤ j.val →
          ∑ i ∈ S, B.L k 0 i * c i j = B.L k 0 j) := by
    let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k i =>
      if k ∈ S ∧ i ∈ S then B.L k 0 i else if k = i then 1 else 0
    have hT_tri : T.IsUpperTriangular := by
      intro k i hik
      change (if k ∈ S ∧ i ∈ S then B.L k 0 i else if k = i then 1 else 0) = 0
      by_cases hki : k ∈ S ∧ i ∈ S
      · simp only [hki]
        have hk1 : p + 1 ≤ k.val := hS_p1 k hki.1
        have hkη : k.val < η := (Finset.mem_filter.mp hki.1).2.1
        exact (h_Lk k hk1 hkη).1 i hik
      · have hne : k ≠ i := ne_of_gt hik
        simp [hki, hne]
    have hT_diag : ∀ k : Fin n, T k k ≠ 0 := by
      intro k
      change (if k ∈ S ∧ k ∈ S then B.L k 0 k else if k = k then 1 else 0) ≠ 0
      by_cases hk : k ∈ S
      · simp only [hk, and_self, ↓reduceIte]
        exact (h_Lk k (hS_p1 k hk) (Finset.mem_filter.mp hk).2.1).2.1
      · simp [hk]
    have hT_det : T.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hT_tri]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hT_diag k
    have hT_mul_inv : T * T⁻¹ = 1 :=
      Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT_det)
    let c : Fin n → Fin n → ℂ := fun k j =>
      if k ∈ S ∧ η ≤ j.val then ∑ l ∈ S, T⁻¹ k l * B.L l 0 j else 0
    refine ⟨c, ?_, ?_⟩
    · intro k j hkj
      rcases hkj with hk | hj
      · have hnot : ¬ (k ∈ S ∧ η ≤ j.val) := fun h => hk h.1
        simp [c, hnot]
      · have hnot : ¬ (k ∈ S ∧ η ≤ j.val) := fun h => by omega
        simp [c, hnot]
    · intro k hk j hj
      have hT_zero : ∀ i : Fin n, i ∉ S → T k i = 0 := by
        intro i hi
        have hne : k ≠ i := fun heq => hi (heq ▸ hk)
        have hnot : ¬ (k ∈ S ∧ i ∈ S) := fun h => hi h.2
        change (if k ∈ S ∧ i ∈ S then B.L k 0 i else if k = i then 1 else 0) = 0
        simp [hnot, hne]
      have h1 : ∑ i ∈ S, B.L k 0 i * c i j =
          ∑ i ∈ S, T k i * ∑ l ∈ S, T⁻¹ i l * B.L l 0 j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hTki : T k i = B.L k 0 i := by
          change (if k ∈ S ∧ i ∈ S then B.L k 0 i else if k = i then 1 else 0) = _
          simp [hk, hi]
        have hcij : c i j = ∑ l ∈ S, T⁻¹ i l * B.L l 0 j := by
          simp [c, hi, hj]
        rw [hTki, hcij]
      rw [h1]
      have h2 : (∑ i ∈ S, T k i * ∑ l ∈ S, T⁻¹ i l * B.L l 0 j) =
          ∑ l ∈ S, (∑ i ∈ S, T k i * T⁻¹ i l) * B.L l 0 j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      have h3 : ∀ l ∈ S, (∑ i ∈ S, T k i * T⁻¹ i l) = (if k = l then (1 : ℂ) else 0) := by
        intro l _
        have hfull : (∑ i ∈ S, T k i * T⁻¹ i l) = ∑ i : Fin n, T k i * T⁻¹ i l := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          rw [hT_zero i hi, zero_mul]
        rw [hfull]
        have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M k l) hT_mul_inv
        simpa [Matrix.mul_apply, Matrix.one_apply] using hentry
      calc
        ∑ l ∈ S, (∑ i ∈ S, T k i * T⁻¹ i l) * B.L l 0 j
            = ∑ l ∈ S, (if k = l then (1 : ℂ) else 0) * B.L l 0 j :=
          Finset.sum_congr rfl fun l hl => by rw [h3 l hl]
        _ = B.L k 0 j := by simp [hk]
  rcases step2 with ⟨c, hc_zero, hc_sol⟩
  let Φ : Cn n → Cn n := fun w =>
    Cn.mk fun j =>
      if j.val < η then w j
      else w j + ∑ k ∈ S, c k j * w k
  let Nmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
    if η ≤ j.val ∧ k ∈ S then c k j else 0
  let A : Matrix (Fin n) (Fin n) ℂ := 1 + Nmat
  let Ainv : Matrix (Fin n) (Fin n) ℂ := 1 - Nmat
  -- Step 3: `Φ = psiMap A` with `IsUnit A`, `LambdaBlockDiag Λ A`, `Φ ∈ Λ.kmaps`, and `Φ = id` when `λ_η < λ_{η+1}`.
  have step3 :
      Φ ∈ Λ.kmaps ∧
      IsUnit A ∧
      LambdaBlockDiag Λ A ∧
      Φ = psiMap A ∧
      A * Ainv = 1 ∧
      Ainv * A = 1 ∧
      (Λ ⟨η - 1, by have := B.hpv; omega⟩ < Λ ⟨η, by omega⟩ → Φ = id) := by
    have hN_sq : Nmat * Nmat = 0 := by
      ext j l
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      change (if η ≤ j.val ∧ k ∈ S then c k j else 0) *
          (if η ≤ k.val ∧ l ∈ S then c l k else 0) = 0
      by_cases hk : k ∈ S
      · have hkη : k.val < η := (Finset.mem_filter.mp hk).2.1
        have hnot : ¬ (η ≤ k.val ∧ l ∈ S) := fun hkl => by omega
        simp [hnot]
      · have hnot : ¬ (η ≤ j.val ∧ k ∈ S) := fun hjk => hk hjk.2
        simp [hnot]
    have hAAinv : A * Ainv = 1 := by
      calc
        A * Ainv = (1 + Nmat) * (1 - Nmat) := rfl
        _ = 1 - Nmat * Nmat := by noncomm_ring
        _ = 1 := by rw [hN_sq, sub_zero]
    have hAinvA : Ainv * A = 1 := by
      calc
        Ainv * A = (1 - Nmat) * (1 + Nmat) := rfl
        _ = 1 - Nmat * Nmat := by noncomm_ring
        _ = 1 := by rw [hN_sq, sub_zero]
    have hA_unit : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
    have hA_diag : LambdaBlockDiag Λ A := by
      intro j k hkj
      change (1 : Matrix (Fin n) (Fin n) ℂ) j k +
          (if η ≤ j.val ∧ k ∈ S then c k j else 0) = 0
      have hne : j ≠ k := fun heq => hkj (heq ▸ rfl)
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) j k = 0 := by simp [hne]
      have hnot : ¬ (η ≤ j.val ∧ k ∈ S) := by
        rintro ⟨hjη, hkS⟩
        have hΛj : Λ j = Λ ⟨η, by omega⟩ := h.inGammaNV j ⟨η, by omega⟩ hjη le_rfl
        have hΛk : Λ k = Λ ⟨η, by omega⟩ := (Finset.mem_filter.mp hkS).2.2
        exact hkj (hΛk.trans hΛj.symm)
      rw [h1]
      simp [hnot]
    have hΦ_psi : Φ = psiMap A := by
      funext w
      apply Cn.ext
      intro j
      change (if j.val < η then w j else w j + ∑ k ∈ S, c k j * w k) =
        ∑ k : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) j k + Nmat j k) * w k
      simp only [add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hj : j.val < η
      · have hnot : ¬ η ≤ j.val := not_le.mpr hj
        have hsum0 : ∑ k : Fin n, Nmat j k * w k = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Nmat, hnot]
        simp [hj, hsum0]
      · have hjη : η ≤ j.val := Nat.le_of_not_lt hj
        have hsumS : ∑ k : Fin n, Nmat j k * w k = ∑ k ∈ S, c k j * w k := by
          have hsub : (∑ k ∈ S, Nmat j k * w k) = ∑ k : Fin n, Nmat j k * w k := by
            refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
            have hnot : ¬ (η ≤ j.val ∧ k ∈ S) := fun hjk => hk hjk.2
            simp [Nmat, hnot]
          rw [← hsub]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [Nmat, hjη, hk]
        simp [hj, hsumS]
    have hΦ_kmaps : Φ ∈ Λ.kmaps := by
      rw [hΦ_psi]
      exact psiMap_mem_Kmaps hA_unit ((lambdaBlockDiag_iff_recip Λ A).mp hA_diag)
    have hΦ_id : Λ ⟨η - 1, by have := B.hpv; omega⟩ < Λ ⟨η, by omega⟩ → Φ = id := by
      intro hlt
      have hS_empty : S = ∅ := step1.1 hlt
      funext w
      apply Cn.ext
      intro j
      change (if j.val < η then w j else w j + ∑ k ∈ S, c k j * w k) = w j
      rw [hS_empty]
      split_ifs <;> simp
    exact ⟨hΦ_kmaps, hA_unit, hA_diag, hΦ_psi, hAAinv, hAinvA, hΦ_id⟩
  rcases step3 with ⟨hΦ_kmaps, hA_unit, hA_diag, hΦ_psi, hAAinv, hAinvA, hΦ_id⟩
  -- Step 4: Normalization is preserved under `Φ`, so `ℬ' = Φ^* ℬ_η` satisfies `(T1)`–`(T6)`.
  have step4 :
      ∃ B' : BoundarySystem n Set.univ 0 p η,
        B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
        W4.Thm61Hyp p η Λ B' := by
    have hLP := linearPullback h hA_unit hA_diag
    rcases hLP with ⟨_, B', hB'_data, _, _, _, _, hB'_hyp⟩
    have hΦ_eq_lt : ∀ {m : Fin n}, m.val < η → ∀ w : Cn n, Φ w m = w m := by
      intro m hm w
      change (if m.val < η then w m else _) = w m
      simp [hm]
    let f' : Fin n → Poly (Fin n) := fun i => evalLin A (f i)
    have hnorm : Normalized p η (B.toBoundaryData.pullback Φ) := by
      rw [normalized_iff]
      refine ⟨B.hpv, B.hvn, f', ?_, ?_, ?_, ?_, ?_⟩
      · intro i hiη
        by_cases hip : i.val ≤ p
        · exact withoutPureTerms_evalLin A (h_r1.2.2.2.1 i hip).2
        · exact withoutPureTerms_evalLin A (h_rk i (by omega) hiη).2.2.1
      · intro i hip
        refine dependsOnZ_evalLin (h_r1.2.2.2.1 i hip).1 fun m hm l hAml => ?_
        change p + 1 ≤ l.val
        have hΛeq : Λ l = Λ m := by_contra fun hne => hAml (hA_diag m l hne)
        have h3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ l := by
          rw [hΛeq]
          exact h.isStandard.three_le hm
        by_contra hlt
        have hl_le : l.val ≤ p := Nat.lt_succ_iff.mp (not_le.mp hlt)
        by_cases hl0 : l.val = 0
        · have hl_eq : l = ⟨0, B.hn⟩ := Fin.ext hl0
          rw [hl_eq, h.isStandard.hasBaseWeights.1 B.hn] at h3
          have h3' : (3 : ℝ) ≤ 1 := WithTop.coe_le_coe.mp h3
          linarith
        · rw [h.isStandard.hasBaseWeights.2 l (Nat.pos_of_ne_zero hl0) hl_le] at h3
          have h3' : (3 : ℝ) ≤ 2 := WithTop.coe_le_coe.mp h3
          linarith
      · intro k hk1 hkη
        refine dependsOnZ_evalLin (h_rk k hk1 hkη).2.2.2.1 fun m hm l hAml => ?_
        change k.val + 1 ≤ l.val
        have hΛeq : Λ l = Λ m := by_contra fun hne => hAml (hA_diag m l hne)
        have hkl_wt : Λ k < Λ l := by rwa [hΛeq]
        by_contra hlt
        have hlk : l.val ≤ k.val := Nat.le_of_not_gt (by omega)
        exact not_le_of_gt hkl_wt (Λ.mono (Fin.le_iff_val_le_val.mpr hlk))
      · intro k hk1 hkη w
        change cplx (B.r k) (Φ w) = ((2 * (w k).re : ℝ) : ℂ) + Poly.toFn (f' k) w
        rw [(h_rk k hk1 hkη).1 (Φ w), hΦ_eq_lt hkη w, hΦ_psi, ← toFn_evalLin]
      · intro w
        change cplx B.r1 (Φ w) = _
        have h0_lt : (⟨0, B.hn⟩ : Fin n).val < η :=
          Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) B.hpv
        have hj_lt : ∀ j : Fin p, (⟨j.val + 1, by have := B.hpv; omega⟩ : Fin n).val < η :=
          fun j => by have := B.hpv; have := j.isLt; dsimp; omega
        rw [h_r1.1 (Φ w), hΦ_eq_lt h0_lt w]
        simp_rw [fun j : Fin p => hΦ_eq_lt (hj_lt j) w]
        rw [hΦ_psi, ← toFn_evalLin]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toFn_evalLin]
    refine ⟨B', ?_, hB'_hyp ?_⟩
    · rw [hB'_data, ← hΦ_psi]
    · rw [← hΦ_psi]
      exact hnorm
  rcases step4 with ⟨B', hB'_data, hB'_hyp⟩
  -- Step 5: Every `L'_k` (`2 ≤ k ≤ η`) has zero `∂_{w_j}`-component for `j > η`.
  have step5 :
      ∀ k : Fin n, 1 ≤ k.val → k.val < η →
        ∀ j : Fin n, η ≤ j.val → ∀ w : Cn n, B'.L k w j = 0 := by
    intro k hk1 hkη j hjη w
    have hB'L : B'.L k = VField.pullback Φ (B.L k) := by
      change B'.toBoundaryData.L k = (B.toBoundaryData.pullback Φ).L k
      rw [hB'_data]
    obtain ⟨q, hq_hom, hq_fn⟩ :=
      ((isHomogRelativeTo_univ_iff Λ B').mp hB'_hyp.isHomog.2).2.2 k hk1 hkη j
    have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
      rw [hinv_lam]; exact hq_hom
    by_cases hkS : k ∈ S
    · have hΛk : Λ k = Λ ⟨η, by omega⟩ := (Finset.mem_filter.mp hkS).2.2
      have hΛj : Λ j = Λ ⟨η, by omega⟩ := h.inGammaNV j ⟨η, by omega⟩ hjη le_rfl
      have hw_zero : Λ.recip j - Λ.recip k = 0 := by
        simp [Weight.recip_apply, hΛj, hΛk]
      obtain ⟨c₀, rfl⟩ := (weightVars hlam_pos hq_hom').1.2 hw_zero
      have hconst : B'.L k w j = B'.L k 0 j := by
        have hw := congrFun hq_fn w
        have h0 := congrFun hq_fn 0
        change B'.L k w j = Poly.toFn (MvPolynomial.C c₀) w at hw
        change B'.L k 0 j = Poly.toFn (MvPolynomial.C c₀) 0 at h0
        simp only [Poly.toFn, Poly.zeval_C] at hw h0
        exact hw.trans h0.symm
      rw [hconst, hB'L]
      have hLeft : ∀ y ∈ (Set.univ : Set (Cn n)), psiMap Ainv (psiMap A y) = y := fun y _ => by
        rw [← psiMap_mul, hAinvA, psiMap_one]
      have hRight : ∀ z ∈ (Set.univ : Set (Cn n)), psiMap A (psiMap Ainv z) = z := fun z _ => by
        rw [← psiMap_mul, hAAinv, psiMap_one]
      have hpb := VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
        (differentiable_psiMap A).differentiableOn
        (differentiable_psiMap Ainv).differentiableOn
        (Set.mapsTo_univ _ _) hLeft hRight (B.L k) j (Set.mem_univ 0)
      have hA0 : psiMap A 0 = 0 := by
        apply Cn.ext
        intro m
        simp [psiMap_apply]
      change (VField.pullback Φ (B.L k)).coeff j 0 = 0
      rw [hΦ_psi, hpb, hA0]
      have hterm : ∀ i : Fin n,
          dz i (fun z : Cn n => psiMap Ainv z j) 0 * (B.L k).coeff i 0 =
            (if j = i then B.L k 0 i else 0) - (if i ∈ S then c i j * B.L k 0 i else 0) := by
        intro i
        rw [dz_psiMap_coord Ainv i j 0]
        change ((1 : Matrix (Fin n) (Fin n) ℂ) j i - Nmat j i) * B.L k 0 i = _
        have hNji : Nmat j i = if i ∈ S then c i j else 0 := by
          change (if η ≤ j.val ∧ i ∈ S then c i j else 0) = _
          by_cases hi : i ∈ S
          · simp [hjη, hi]
          · simp [hi]
        rw [Matrix.one_apply, hNji]
        by_cases hij : j = i <;> by_cases hi : i ∈ S <;> simp [hij, hi, sub_mul]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin n, if j = i then B.L k 0 i else 0) = B.L k 0 j := by simp
      have h2 : (∑ i : Fin n, if i ∈ S then c i j * B.L k 0 i else 0) =
          ∑ i ∈ S, B.L k 0 i * c i j := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ => mul_comm (c i j) (B.L k 0 i)
      rw [h1, h2, hc_sol k hkS j hjη, sub_self]
    · have hΛk_ne : Λ k ≠ Λ ⟨η, by omega⟩ := fun hEq =>
        hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkη, hEq⟩)
      have hΛk_lt : Λ k < Λ ⟨η, by omega⟩ :=
        lt_of_le_of_ne (Λ.mono (Fin.le_iff_val_le_val.mpr (le_of_lt hkη))) hΛk_ne
      have hΛj_ge : Λ ⟨η, by omega⟩ ≤ Λ j :=
        Λ.mono (Fin.le_iff_val_le_val.mpr hjη)
      have hkj : Λ k < Λ j := lt_of_lt_of_le hΛk_lt hΛj_ge
      have hw_neg : Λ.recip j - Λ.recip k < 0 :=
        sub_lt_zero.mpr ((wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le j)).mpr hkj)
      have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hw_neg
      have hw := congrFun hq_fn w
      change B'.L k w j = Poly.toFn q w at hw
      simpa [hq0, Poly.toFn, Poly.zeval] using hw
  exact ⟨c, B', hΦ_kmaps, ⟨A, hA_unit, hA_diag, hΦ_psi⟩, hΦ_id, hB'_data, hB'_hyp, step5⟩

end Catlin.C84.W3

import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W3a.TangentAtZero
import Catlin.C84.W3a.Lem74
import Catlin.C84.W3a.HomogT
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W3a.LinearPullback
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W4b.Slice

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

section BaseHelpers

/-! ### Linear substitution `evalLin` for `(5.2)` under shear `ψ_a` -/

private noncomputable def evalLinSubst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Fin n ⊕ Fin n → Poly (Fin n) :=
  Sum.elim
    (fun i => ∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l)
    (fun i => ∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l)

private noncomputable def evalLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (q : Poly (Fin n)) : Poly (Fin n) :=
  MvPolynomial.aeval (evalLinSubst A) q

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
    change Poly.toFn (evalLin A p * MvPolynomial.aeval (evalLinSubst A) (MvPolynomial.X s)) z =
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

private theorem isHomog_evalLinSubst_hol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n ⊕ Fin n) :
    (evalLinSubst A s).IsWeightedHomogeneous (holWt n) (holWt n s) := by
  rcases s with i | i
  · change (∑ l : Fin n, MvPolynomial.C (A i l) * Poly.z l).IsWeightedHomogeneous (holWt n) 1
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 1 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt n) (Sum.inl l)).C_mul (A i l)
  · change (∑ l : Fin n, MvPolynomial.C (starRingEnd ℂ (A i l)) * Poly.zbar l).IsWeightedHomogeneous
        (holWt n) 0
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 0 fun l _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (holWt n) (Sum.inr l)).C_mul
      (starRingEnd ℂ (A i l))

private theorem isHomog_evalLinSubst_anti {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n ⊕ Fin n) :
    (evalLinSubst A s).IsWeightedHomogeneous (antiWt n) (antiWt n s) := by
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
    have hr_eq : r = MvPolynomial.C (q.coeff d) * ∏ s ∈ d.support, (evalLinSubst A s) ^ (d s) := by
      change MvPolynomial.aeval (evalLinSubst A) (MvPolynomial.monomial d (q.coeff d)) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hr_hol : r.IsWeightedHomogeneous (holWt n) (Finsupp.weight (holWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (evalLinSubst A s) ^ (d s)) (fun s => d s • holWt n s)
        (fun s _ => (isHomog_evalLinSubst_hol A s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hr_anti : r.IsWeightedHomogeneous (antiWt n) (Finsupp.weight (antiWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (evalLinSubst A s) ^ (d s)) (fun s => d s • antiWt n s)
        (fun s _ => (isHomog_evalLinSubst_anti A s).pow (d s))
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
  | zero => rw [pow_zero]; exact dependsOnZ_one S
  | succ m ih => rw [pow_succ]; exact dependsOnZ_mul ih hp

private theorem dependsOnZ_sum {n : ℕ} {ι : Type*} {S : Set (Fin n)}
    (s : Finset ι) (g : ι → Poly (Fin n)) (hg : ∀ a ∈ s, W2.DependsOnZ S (g a)) :
    W2.DependsOnZ S (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact W2.dependsOnZ_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_prod {n : ℕ} {ι : Type*} {S : Set (Fin n)}
    (s : Finset ι) (g : ι → Poly (Fin n)) (hg : ∀ a ∈ s, W2.DependsOnZ S (g a)) :
    W2.DependsOnZ S (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact dependsOnZ_one S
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

/-! ### Shear matrix `C = 1 + N` and normalization under `ψ_a` -/

private noncomputable def shearMatrix {n : ℕ} (p : ℕ) (a : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  1 + Matrix.of fun i j => if p + 2 ≤ i.val ∧ j.val = p + 1 then a i else 0

private theorem shearMatrix_isUnit {n : ℕ} (p : ℕ) (a : Fin n → ℂ) :
    IsUnit (shearMatrix p a) := by
  let N : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if p + 2 ≤ i.val ∧ j.val = p + 1 then a i else 0
  have hNN : N * N = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val = p + 1
    · have hnot : ¬(p + 2 ≤ k.val ∧ j.val = p + 1) := by omega
      simp [N, hnot]
    · have hnot : ¬(p + 2 ≤ i.val ∧ k.val = p + 1) := fun h => hk h.2
      simp [N, hnot]
  have h1 : shearMatrix p a * (1 - N) = 1 := by
    change (1 + N) * (1 - N) = 1
    simp only [add_mul, mul_sub, one_mul, mul_one, hNN]
    abel
  have h2 : (1 - N) * shearMatrix p a = 1 := by
    change (1 - N) * (1 + N) = 1
    simp only [sub_mul, mul_add, one_mul, mul_one, hNN]
    abel
  exact ⟨⟨shearMatrix p a, 1 - N, h1, h2⟩, rfl⟩

private theorem shearMatrix_lambdaBlockDiag {n : ℕ} (p : ℕ) (Λ : Weight n)
    (hGamma : Λ.InGammaNV (p + 2)) (a : Fin n → ℂ) :
    LambdaBlockDiag Λ (shearMatrix p a) := by
  intro i j hne
  have hij : i ≠ j := fun h => hne (congrArg Λ h).symm
  simp only [shearMatrix, Matrix.add_apply, Matrix.one_apply, hij, ↓reduceIte, zero_add,
    Matrix.of_apply]
  split_ifs with hcond
  · exact False.elim (hne (hGamma j i (by omega) (by omega)))
  · rfl

private theorem psiMap_shearMatrix_eq_of_lt {n : ℕ} {p : ℕ} (a : Fin n → ℂ) (w : Cn n)
    {i : Fin n} (hi : i.val < p + 2) :
    psiMap (shearMatrix p a) w i = w i := by
  rw [psiMap_apply]
  have hterm : ∀ j : Fin n, shearMatrix p a i j * w j = if i = j then w j else 0 := by
    intro j
    simp only [shearMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have hnot : ¬(p + 2 ≤ i.val ∧ j.val = p + 1) := fun h => by omega
    simp only [hnot, ↓reduceIte, add_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp

private theorem psiMap_shearMatrix_at_axis {n : ℕ} {p : ℕ} (hn : p + 3 ≤ n)
    (z : Cn n) (hz : z ∈ W4.tailSubspace n (p + 1))
    (ht : z ⟨p + 1, by omega⟩ ≠ 0) :
    let t : ℂ := z ⟨p + 1, by omega⟩
    let a : Fin n → ℂ := fun i => if p + 2 ≤ i.val then z i / t else 0
    psiMap (shearMatrix p a) (t • Cn.e ⟨p + 1, by omega⟩) = z := by
  intro t a
  apply Cn.ext
  intro i
  rw [psiMap_apply]
  let idx : Fin n := ⟨p + 1, by omega⟩
  have hsum : (∑ j : Fin n, shearMatrix p a i j * (t • Cn.e idx : Cn n) j) =
      shearMatrix p a i idx * t := by
    have hterm : ∀ j : Fin n,
        shearMatrix p a i j * (t • Cn.e idx : Cn n) j =
          if j = idx then shearMatrix p a i idx * t else 0 := by
      intro j
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
      split_ifs with h
      · subst h; ring
      · simp
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [hsum]
  by_cases hi1 : i.val < p + 1
  · have hne : i ≠ idx := fun h => by subst h; simp [idx] at hi1
    have hnot : ¬(p + 2 ≤ i.val ∧ idx.val = p + 1) := fun h => by omega
    simp only [shearMatrix, Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add,
      Matrix.of_apply, hnot, zero_mul]
    exact (hz i hi1).symm
  · by_cases hi2 : i.val = p + 1
    · have heq : i = idx := Fin.ext hi2
      subst heq
      have hnot : ¬(p + 2 ≤ idx.val ∧ idx.val = p + 1) := by dsimp [idx]; omega
      simp [shearMatrix, hnot]
      rfl
    · have hi3 : p + 2 ≤ i.val := by omega
      have hne : i ≠ idx := fun h => by subst h; simp [idx] at hi2
      have ha : a i = z i / t := ite_eq_left_iff.mpr fun h => absurd hi3 h
      simp only [shearMatrix, Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add,
        Matrix.of_apply, hi3, idx, and_self]
      rw [ha]
      exact div_mul_cancel₀ (z i) ht

private theorem normalized_pullback_shear {n p : ℕ} (hn : p + 2 ≤ n)
    {D : BoundaryData n} (hNorm : Normalized p (p + 1) D) (a : Fin n → ℂ) :
    Normalized p (p + 1) (D.pullback (psiMap (shearMatrix p a))) := by
  rcases hNorm with ⟨W⟩
  refine ⟨{
    hpv := le_rfl
    hvn := by omega
    f := fun i => evalLin (shearMatrix p a) (W.f i)
    noPure := fun i hi => withoutPureTerms_evalLin _ (W.noPure i hi)
    dep_base := fun i hi => by
      refine dependsOnZ_evalLin (W.dep_base i hi) fun k hk l hkl => ?_
      change p + 1 ≤ l.val
      change p + 1 ≤ k.val at hk
      by_contra hlt
      have hl_lt : l.val < p + 1 := not_le.mp hlt
      have hne : k ≠ l := fun heq => by subst heq; omega
      have hnot : ¬(p + 2 ≤ k.val ∧ l.val = p + 1) := fun h => by omega
      simp [shearMatrix, hne, hnot] at hkl
    dep_rk := fun k hk1 hk2 => absurd hk2 (by omega)
    eq_rk := fun k hk1 hk2 => absurd hk2 (by omega)
    eq_r1 := fun z => by
      change cplx (D.r ⟨0, W.hn⟩) (psiMap (shearMatrix p a) z) = _
      rw [W.eq_r1 (psiMap (shearMatrix p a) z)]
      have h0_eq : psiMap (shearMatrix p a) z ⟨0, W.hn⟩ = z ⟨0, W.hn⟩ :=
        psiMap_shearMatrix_eq_of_lt a z (Nat.zero_lt_succ (p + 1))
      have hj_eq : ∀ (j : Fin p) (hj : j.val + 1 < n),
          psiMap (shearMatrix p a) z ⟨j.val + 1, hj⟩ = z ⟨j.val + 1, hj⟩ :=
        fun j hj => psiMap_shearMatrix_eq_of_lt a z (Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt))
      simp only [h0_eq, hj_eq, toFn_evalLin]
  }⟩

/-! ### Polynomial restriction along `ι : ℂ^{p+2} → ℂⁿ` -/

private noncomputable def sliceEquiv (n p : ℕ) (hn : p + 2 ≤ n) :
    Fin (p + 2) ⊕ Fin (n - (p + 2)) ≃ Fin n where
  toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun b => ⟨p + 2 + b.val, by omega⟩)
  invFun k :=
    if hk : k.val < p + 2 then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨k.val - (p + 2), by have := k.isLt; omega⟩
  left_inv s := by
    rcases s with i | b
    · simp [i.isLt]
    · have hnot : ¬(p + 2 + b.val < p + 2) := by omega
      simp only [Sum.elim_inr, hnot, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv k := by
    by_cases hk : k.val < p + 2
    · simp [hk]
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by simp; omega)

private noncomputable def sliceEmbedZero {n p : ℕ} (_hn : p + 2 ≤ n) (u : Cn (p + 2)) : Cn n :=
  Cn.mk fun k => if hk : k.val < p + 2 then u ⟨k.val, hk⟩ else 0

private noncomputable def sliceSubst (n p : ℕ) :
    Fin n ⊕ Fin n → Poly (Fin (p + 2)) :=
  Sum.elim
    (fun i => if hi : i.val < p + 2 then Poly.z ⟨i.val, hi⟩ else 0)
    (fun i => if hi : i.val < p + 2 then Poly.zbar ⟨i.val, hi⟩ else 0)

private noncomputable def restrictPoly {n p : ℕ} (_hn : p + 2 ≤ n) (q : Poly (Fin n)) :
    Poly (Fin (p + 2)) :=
  MvPolynomial.aeval (sliceSubst n p) q

private theorem toFn_restrictPoly {n p : ℕ} (hn : p + 2 ≤ n) (q : Poly (Fin n))
    (u : Cn (p + 2)) :
    Poly.toFn (restrictPoly hn q) u = Poly.toFn q (sliceEmbedZero hn u) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [restrictPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFn_C, Poly.toFn_C]
  | add a b ha hb =>
    rw [restrictPoly, map_add]
    change Poly.toFn (restrictPoly hn a + restrictPoly hn b) u =
      Poly.toFn (a + b) (sliceEmbedZero hn u)
    rw [Poly.toFn_add, Poly.toFn_add, ha, hb]
  | mul_X a s ih =>
    rw [restrictPoly, map_mul]
    change Poly.toFn (restrictPoly hn a * MvPolynomial.aeval (sliceSubst n p) (MvPolynomial.X s)) u =
      Poly.toFn (a * MvPolynomial.X s) (sliceEmbedZero hn u)
    rw [Poly.toFn_mul, Poly.toFn_mul, ih, MvPolynomial.aeval_X]
    congr 1
    rcases s with i | i
    · by_cases hi : i.val < p + 2
      · simp [sliceSubst, hi, Poly.toFn, Poly.zeval, Poly.z, sliceEmbedZero]
      · simp [sliceSubst, hi, Poly.toFn, Poly.zeval, sliceEmbedZero]
    · by_cases hi : i.val < p + 2
      · simp [sliceSubst, hi, Poly.toFn, Poly.zeval, Poly.zbar, sliceEmbedZero]
      · simp [sliceSubst, hi, Poly.toFn, Poly.zeval, sliceEmbedZero]

private theorem restrictPoly_mem_Hclass {n p : ℕ} (hn : p + 2 ≤ n)
    {Λ : Weight n} {t : ℝ} {q : Poly (Fin n)} (hq : q ∈ Hclass Λ.recip t) :
    restrictPoly hn q ∈ Hclass (W4.prefixWeight (p + 2) Λ).recip t := by
  classical
  let μflat : Fin (p + 2) → ℝ := (W4.prefixWeight (p + 2) Λ).recip
  have hμflat_eq : ∀ (i : Fin n) (hi : i.val < p + 2), μflat ⟨i.val, hi⟩ = Λ.recip i := by
    intro i hi
    have heq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
    simp [μflat, Weight.recip_apply, heq]
  have hsum_hom : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, restrictPoly hn (MvPolynomial.monomial d (q.coeff d)) ∈ Hclass μflat t) →
      (∑ d ∈ s, restrictPoly hn (MvPolynomial.monomial d (q.coeff d))) ∈ Hclass μflat t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact zero_mem_Hclass μflat t
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact Hclass.add (hs a (Finset.mem_insert_self a u))
        (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
  have hq_eq : restrictPoly hn q =
      ∑ d ∈ q.support, restrictPoly hn (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, restrictPoly, map_sum]
    rfl
  rw [hq_eq]
  refine hsum_hom q.support fun d hd => ?_
  have hd_eq : restrictPoly hn (MvPolynomial.monomial d (q.coeff d)) =
      MvPolynomial.C (q.coeff d) * ∏ s ∈ d.support, (sliceSubst n p s) ^ (d s) := by
    change MvPolynomial.aeval (sliceSubst n p) (MvPolynomial.monomial d (q.coeff d)) = _
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  rw [hd_eq]
  by_cases hdrop : ∃ i : Fin n, p + 2 ≤ i.val ∧ (Sum.inl i ∈ d.support ∨ Sum.inr i ∈ d.support)
  · rcases hdrop with ⟨i, hi, hs_mem⟩
    have hnot : ¬ i.val < p + 2 := not_lt.mpr hi
    have hprod0 : (∏ s ∈ d.support, (sliceSubst n p s) ^ (d s)) = 0 := by
      rcases hs_mem with hm | hm
      · refine Finset.prod_eq_zero hm ?_
        have hds : d (Sum.inl i) ≠ 0 := Finsupp.mem_support_iff.mp hm
        simp [sliceSubst, hnot, zero_pow hds]
      · refine Finset.prod_eq_zero hm ?_
        have hds : d (Sum.inr i) ≠ 0 := Finsupp.mem_support_iff.mp hm
        simp [sliceSubst, hnot, zero_pow hds]
    rw [hprod0, mul_zero]
    exact zero_mem_Hclass μflat t
  · push Not at hdrop
    let wS : Fin n ⊕ Fin n → ℝ := Sum.elim Λ.recip Λ.recip
    have hhom_s : ∀ s ∈ d.support,
        (sliceSubst n p s).IsWeightedHomogeneous (Sum.elim μflat μflat) (wS s) := by
      intro s hs
      rcases s with i | i
      · have hi : i.val < p + 2 := by
          by_contra hc
          exact (hdrop i (not_lt.mp hc)).1 hs
        simp only [sliceSubst, Sum.elim_inl, hi, ↓reduceDIte, Poly.z, wS]
        rw [← hμflat_eq i hi]
        exact MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μflat μflat)
          (Sum.inl ⟨i.val, hi⟩)
      · have hi : i.val < p + 2 := by
          by_contra hc
          exact (hdrop i (not_lt.mp hc)).2 hs
        simp only [sliceSubst, Sum.elim_inr, hi, ↓reduceDIte, Poly.zbar, wS]
        rw [← hμflat_eq i hi]
        exact MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μflat μflat)
          (Sum.inr ⟨i.val, hi⟩)
    have hprod_hom :
        (∏ s ∈ d.support, (sliceSubst n p s) ^ (d s)).IsWeightedHomogeneous
          (Sum.elim μflat μflat) (Finsupp.weight wS d) := by
      have hp := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (sliceSubst n p s) ^ (d s)) (fun s => d s • wS s)
        (fun s hs => (hhom_s s hs).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp
    have hwt_eq : Finsupp.weight wS d = t := by
      have hzc : Poly.zcoeff q (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj]
        exact MvPolynomial.mem_support_iff.mp hd
      have hwt_q := mem_Hclass_iff.mp hq _ _ hzc
      rw [← hwt_q]
      simp only [Finsupp.weight_apply, wS, wt]
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [hwt_eq] at hprod_hom
    exact hprod_hom.C_mul (q.coeff d)

private theorem isHomog_sliceSubst_hol (n p : ℕ) (s : Fin n ⊕ Fin n) :
    (sliceSubst n p s).IsWeightedHomogeneous (holWt (p + 2)) (holWt n s) := by
  rcases s with i | i
  · by_cases hi : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inl, hi, ↓reduceDIte, Poly.z, holWt]
      exact MvPolynomial.isWeightedHomogeneous_X ℂ (holWt (p + 2)) (Sum.inl ⟨i.val, hi⟩)
    · simp only [sliceSubst, Sum.elim_inl, hi, ↓reduceDIte]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ (holWt (p + 2)) (holWt n (Sum.inl i))
  · by_cases hi : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inr, hi, ↓reduceDIte, Poly.zbar, holWt]
      exact MvPolynomial.isWeightedHomogeneous_X ℂ (holWt (p + 2)) (Sum.inr ⟨i.val, hi⟩)
    · simp only [sliceSubst, Sum.elim_inr, hi, ↓reduceDIte]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ (holWt (p + 2)) (holWt n (Sum.inr i))

private theorem isHomog_sliceSubst_anti (n p : ℕ) (s : Fin n ⊕ Fin n) :
    (sliceSubst n p s).IsWeightedHomogeneous (antiWt (p + 2)) (antiWt n s) := by
  rcases s with i | i
  · by_cases hi : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inl, hi, ↓reduceDIte, Poly.z, antiWt]
      exact MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt (p + 2)) (Sum.inl ⟨i.val, hi⟩)
    · simp only [sliceSubst, Sum.elim_inl, hi, ↓reduceDIte]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ (antiWt (p + 2)) (antiWt n (Sum.inl i))
  · by_cases hi : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inr, hi, ↓reduceDIte, Poly.zbar, antiWt]
      exact MvPolynomial.isWeightedHomogeneous_X ℂ (antiWt (p + 2)) (Sum.inr ⟨i.val, hi⟩)
    · simp only [sliceSubst, Sum.elim_inr, hi, ↓reduceDIte]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ (antiWt (p + 2)) (antiWt n (Sum.inr i))

private theorem withoutPureTerms_restrictPoly {n p : ℕ} (hn : p + 2 ≤ n)
    {q : Poly (Fin n)} (hq : W2.WithoutPureTerms q) :
    W2.WithoutPureTerms (restrictPoly hn q) := by
  classical
  have hsum_np : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, W2.WithoutPureTerms (restrictPoly hn (MvPolynomial.monomial d (q.coeff d)))) →
      W2.WithoutPureTerms (∑ d ∈ s, restrictPoly hn (MvPolynomial.monomial d (q.coeff d))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact W2.withoutPureTerms_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a t)).add
        (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
  have hq_eq : restrictPoly hn q =
      ∑ d ∈ q.support, restrictPoly hn (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, restrictPoly, map_sum]
    rfl
  rw [hq_eq]
  refine hsum_np q.support fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0
    rw [MvPolynomial.monomial_zero', restrictPoly, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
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
    let r : Poly (Fin (p + 2)) := restrictPoly hn (MvPolynomial.monomial d (q.coeff d))
    have hr_eq : r = MvPolynomial.C (q.coeff d) * ∏ s ∈ d.support, (sliceSubst n p s) ^ (d s) := by
      change MvPolynomial.aeval (sliceSubst n p) (MvPolynomial.monomial d (q.coeff d)) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hr_hol : r.IsWeightedHomogeneous (holWt (p + 2)) (Finsupp.weight (holWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (sliceSubst n p s) ^ (d s)) (fun s => d s • holWt n s)
        (fun s _ => (isHomog_sliceSubst_hol n p s).pow (d s))
      simpa [Finsupp.weight_apply, Finsupp.sum] using hprod
    have hr_anti : r.IsWeightedHomogeneous (antiWt (p + 2)) (Finsupp.weight (antiWt n) d) := by
      rw [hr_eq]
      refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (q.coeff d)
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod d.support
        (fun s => (sliceSubst n p s) ^ (d s)) (fun s => d s • antiWt n s)
        (fun s _ => (isHomog_sliceSubst_anti n p s).pow (d s))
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

private theorem dependsOnZFrom_restrictPoly {n p : ℕ} (hn : p + 2 ≤ n)
    {q : Poly (Fin n)} (hq : W2.DependsOnZFrom (p + 1) q) :
    W2.DependsOnZFrom (p + 1) (restrictPoly hn q) := by
  classical
  let S₁ : Set (Fin (p + 2)) := {j : Fin (p + 2) | p + 1 ≤ j.val}
  have hq_eq : restrictPoly hn q =
      ∑ d ∈ q.support, restrictPoly hn (MvPolynomial.monomial d (q.coeff d)) := by
    conv_lhs => rw [q.as_sum, restrictPoly, map_sum]
    rfl
  rw [hq_eq]
  refine dependsOnZ_sum q.support _ fun d hd => ?_
  change W2.DependsOnZ S₁ (MvPolynomial.aeval (sliceSubst n p) (MvPolynomial.monomial d (q.coeff d)))
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine dependsOnZ_mul (W2.dependsOnZ_C S₁ (q.coeff d)) ?_
  refine dependsOnZ_prod d.support _ fun s hs => ?_
  refine dependsOnZ_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  have hzc : Poly.zcoeff q (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
    rw [Poly.zcoeff, Poly.biIdx_surj]
    exact MvPolynomial.mem_support_iff.mp hd
  rcases s with i | i
  · have hi_mem : p + 1 ≤ i.val := by
      by_contra hi
      exact hs_ne (hq _ _ hzc i hi).1
    by_cases hi2 : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inl, hi2, ↓reduceDIte]
      have h1 : Poly.z (⟨i.val, hi2⟩ : Fin (p + 2)) = MvPolynomial.C 1 * Poly.z ⟨i.val, hi2⟩ := by
        simp
      rw [h1]
      exact dependsOnZ_C_mul_z 1 fun _ => hi_mem
    · simp only [sliceSubst, Sum.elim_inl, hi2, ↓reduceDIte]
      exact W2.dependsOnZ_zero S₁
  · have hi_mem : p + 1 ≤ i.val := by
      by_contra hi
      exact hs_ne (hq _ _ hzc i hi).2
    by_cases hi2 : i.val < p + 2
    · simp only [sliceSubst, Sum.elim_inr, hi2, ↓reduceDIte]
      have h1 : Poly.zbar (⟨i.val, hi2⟩ : Fin (p + 2)) = MvPolynomial.C 1 * Poly.zbar ⟨i.val, hi2⟩ := by
        simp
      rw [h1]
      exact dependsOnZ_C_mul_zbar 1 fun _ => hi_mem
    · simp only [sliceSubst, Sum.elim_inr, hi2, ↓reduceDIte]
      exact W2.dependsOnZ_zero S₁

/-! ### Restriction of `B''` at `v = p + 1` to `ℂ^{p+2}` -/

private noncomputable def sliceEmbedCLM (n p : ℕ) (hn : p + 2 ≤ n) : Cn (p + 2) →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := sliceEmbedZero hn
      map_add' := fun u v => by
        apply Cn.ext
        intro k
        by_cases hk : k.val < p + 2 <;> simp [sliceEmbedZero, hk]
      map_smul' := fun c u => by
        apply Cn.ext
        intro k
        by_cases hk : k.val < p + 2 <;> simp [sliceEmbedZero, hk] }

private theorem sliceEmbedZero_e {n p : ℕ} (hn : p + 2 ≤ n) (i : Fin (p + 2)) :
    sliceEmbedZero hn (Cn.e i) = Cn.e ⟨i.val, by omega⟩ := by
  apply Cn.ext
  intro k
  by_cases hk : k.val < p + 2
  · simp [sliceEmbedZero, hk, Fin.ext_iff]
  · have hne : k ≠ ⟨i.val, by omega⟩ := fun h =>
      hk (by have := congrArg Fin.val h; dsimp at this; omega)
    simp [sliceEmbedZero, hk, hne]

private theorem fderiv_r1_e0_ne_zero {n p : ℕ} (hn : p + 2 ≤ n) {r : Cn n → ℝ}
    (hr_sm : ContDiffOn ℝ ∞ r Set.univ) (hdz : ∀ w : Cn n, dz ⟨0, by omega⟩ (cplx r) w = 1)
    (u : Cn (p + 2)) :
    fderiv ℝ (fun y : Cn (p + 2) => r (sliceEmbedZero hn y)) u ≠ 0 := by
  let L : Cn (p + 2) →L[ℂ] Cn n := sliceEmbedCLM n p hn
  have hL_eq : (L : Cn (p + 2) → Cn n) = sliceEmbedZero hn := rfl
  have hr_diff : DifferentiableAt ℝ r (L u) :=
    ((hr_sm.differentiableOn (by simp)) (L u) (Set.mem_univ _)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ _))
  have hcomp : fderiv ℝ (fun y : Cn (p + 2) => r (sliceEmbedZero hn y)) u (Cn.e ⟨0, by omega⟩) =
      fderiv ℝ r (sliceEmbedZero hn u) (Cn.e ⟨0, by omega⟩) := by
    have hfd := (hr_diff.hasFDerivAt.comp u (L.restrictScalars ℝ).hasFDerivAt).fderiv
    have happly : fderiv ℝ (fun y : Cn (p + 2) => r (sliceEmbedZero hn y)) u (Cn.e ⟨0, by omega⟩) =
        fderiv ℝ r (sliceEmbedZero hn u) (sliceEmbedZero hn (Cn.e ⟨0, by omega⟩)) :=
      congrArg (fun T : Cn (p + 2) →L[ℝ] ℝ => T (Cn.e ⟨0, by omega⟩)) hfd
    rw [happly, sliceEmbedZero_e hn ⟨0, by omega⟩]
  have hdz1 := hdz (sliceEmbedZero hn u)
  have hre : (dz ⟨0, by omega⟩ (cplx r) (sliceEmbedZero hn u)).re = 1 := by
    rw [hdz1]; simp
  have hdz_re : (dz ⟨0, by omega⟩ (cplx r) (sliceEmbedZero hn u)).re =
      (1 / 2 : ℝ) * fderiv ℝ r (sliceEmbedZero hn u) (Cn.e ⟨0, by omega⟩) := by
    have hfd_c : ∀ v : Cn n, fderiv ℝ (cplx r) (sliceEmbedZero hn u) v =
        ((fderiv ℝ r (sliceEmbedZero hn u) v : ℝ) : ℂ) := by
      intro v
      have := (Complex.ofRealCLM.hasFDerivAt.comp (sliceEmbedZero hn u) hr_diff.hasFDerivAt).fderiv
      exact congrArg (fun T : Cn n →L[ℝ] ℂ => T v) this
    simp only [dz, dzDir, hfd_c]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hval : fderiv ℝ r (sliceEmbedZero hn u) (Cn.e ⟨0, by omega⟩) = 2 := by linarith
  intro h0
  rw [h0, zero_apply] at hcomp
  linarith

private theorem leviRank_eq_of_dAt_leviAt {p : ℕ} {r : Cn (p + 2) → ℝ}
    (hdAt : ∀ ξ : Cn (p + 2), dAt (cplx r) 0 ξ = ξ ⟨0, by omega⟩)
    (hlevi : ∀ ξ η : Cn (p + 2),
      leviAt (cplx r) 0 ξ η =
        ∑ j : Fin p, ξ ⟨j.val + 1, by omega⟩ * conj (η ⟨j.val + 1, by omega⟩)) :
    leviRank r 0 = p := by
  let dLin : Cn (p + 2) →ₗ[ℂ] ℂ :=
    { toFun := fun ξ => dAt (cplx r) 0 ξ
      map_add' := fun ξ₁ ξ₂ => by simp only [dAt_eq_dzDir, dzDir_add_dir]
      map_smul' := fun c ξ => by simp only [dAt_eq_dzDir, dzDir_smul_dir, RingHom.id_apply, smul_eq_mul] }
  have hker : LinearMap.ker dLin = holTangent r 0 := rfl
  have hsurj : Function.Surjective dLin := by
    intro c
    refine ⟨c • Cn.e ⟨0, by omega⟩, ?_⟩
    change dAt (cplx r) 0 (c • Cn.e ⟨0, by omega⟩) = c
    rw [hdAt]
    simp
  have hfin_hol : Module.finrank ℂ (holTangent r 0) = p + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_Cn, hker] at hrn
    omega
  let eLast : Cn (p + 2) := Cn.e ⟨p + 1, by omega⟩
  have hnull_eq : leviNull r 0 = Submodule.span ℂ ({eLast} : Set (Cn (p + 2))) := by
    ext ξ
    rw [mem_leviNull_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hξ_hol, hξ_null⟩
      have hξ0 : ξ ⟨0, by omega⟩ = 0 := by
        rw [← hdAt ξ]
        exact (mem_holTangent r 0 ξ).mp hξ_hol
      have hξ_mid : ∀ j : Fin p, ξ ⟨j.val + 1, by omega⟩ = 0 := by
        intro j
        let η : Cn (p + 2) := Cn.e ⟨j.val + 1, by omega⟩
        have hη_hol : η ∈ holTangent r 0 := by
          rw [mem_holTangent, hdAt]
          have hne : (⟨0, by omega⟩ : Fin (p + 2)) ≠ ⟨j.val + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [η]
        have h0 := hξ_null η hη_hol
        change leviAt (cplx r) 0 ξ η = 0 at h0
        rw [hlevi] at h0
        have hsingle : (∑ i : Fin p, ξ ⟨i.val + 1, by omega⟩ * conj (η ⟨i.val + 1, by omega⟩)) =
            ξ ⟨j.val + 1, by omega⟩ := by
          rw [Finset.sum_eq_single j]
          · simp [η]
          · intro i _ hij
            have hne : (⟨i.val + 1, by omega⟩ : Fin (p + 2)) ≠ ⟨j.val + 1, by omega⟩ := by
              intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
            simp [η, hne]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rwa [hsingle] at h0
      refine ⟨ξ ⟨p + 1, by omega⟩, ?_⟩
      apply Cn.ext
      intro k
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk, hξ0]
        simp [eLast]
      · by_cases hkp : k.val ≤ p
        · let j : Fin p := ⟨k.val - 1, by omega⟩
          have hk : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hk, hξ_mid j]
          have hne : (⟨j.val + 1, by omega⟩ : Fin (p + 2)) ≠ ⟨p + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [eLast, hne]
        · have hk : k = ⟨p + 1, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
          rw [hk]
          simp [eLast]
    · rintro ⟨c, rfl⟩
      refine ⟨?_, fun η _ => ?_⟩
      · rw [mem_holTangent, hdAt]
        simp [eLast]
      · change leviAt (cplx r) 0 (c • eLast) η = 0
        rw [hlevi]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (⟨j.val + 1, by omega⟩ : Fin (p + 2)) ≠ ⟨p + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [eLast, hne]
  have hfin_null : Module.finrank ℂ (leviNull r 0) = 1 := by
    rw [hnull_eq]
    have hne : eLast ≠ 0 := by
      intro h0
      have := congrArg (fun w : Cn (p + 2) => w ⟨p + 1, by omega⟩) h0
      simp [eLast] at this
    exact finrank_span_singleton hne
  rw [leviRank, hfin_hol, hfin_null]
  omega

private theorem thm62_of_base_dim_ge {n p : ℕ} (hn3 : p + 3 ≤ n)
    (hCodim1 : ∀ (Λ : Weight (p + 2)) (B : BoundarySystem (p + 2) Set.univ 0 p (p + 1)),
      W4.Thm61Hyp p (p + 1) Λ B → W4.Thm62Concl p (p + 1) B.toBoundaryData)
    (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p (p + 1))
    (h : W4.Thm61Hyp p (p + 1) Λ B) :
    W4.Thm62Concl p (p + 1) B.toBoundaryData := by
  have hn2 : p + 2 ≤ n := by omega
  let Λflat : Weight (p + 2) := W4.prefixWeight (p + 2) Λ
  have hΛflat_eq : ∀ (i : Fin (p + 2)), Λflat i = Λ ⟨i.val, by omega⟩ := fun i =>
    W4.prefixWeight_apply_of_lt Λ i (by omega)
  have hΛflat_recip : ∀ (i : Fin (p + 2)), Λflat.recip i = Λ.recip ⟨i.val, by omega⟩ := fun i => by
    simp [Weight.recip_apply, hΛflat_eq i]
  have hΛflat_std : IsStandardWeight p Λflat := by
    refine ⟨fun i => ?_, ⟨fun _ => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩
    · rw [hΛflat_eq i]
      exact h.isStandard.isFinite ⟨i.val, by omega⟩
    · rw [hΛflat_eq ⟨0, by omega⟩]
      exact h.isStandard.hasBaseWeights.1 B.hn
    · rw [hΛflat_eq j]
      exact h.isStandard.hasBaseWeights.2 ⟨j.val, by omega⟩ hj1 hjp
    · rw [hΛflat_eq j]
      exact h.isStandard.three_le hj
  have hΛflat_gamma : Λflat.InGammaNV (p + 2) := by
    intro i j hi hj
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [hij]
  -- Dense-point reduction: prove `B.r1 z = 0` when `z ∈ tailSubspace n (p + 1)` and `z (p+1) ≠ 0`.
  have hdense : ∀ z ∈ W4.tailSubspace n (p + 1),
      z ⟨p + 1, by omega⟩ ≠ 0 → B.r1 z = 0 := by
    intro z hz ht
    let t : ℂ := z ⟨p + 1, by omega⟩
    let a : Fin n → ℂ := fun i => if p + 2 ≤ i.val then z i / t else 0
    let C : Matrix (Fin n) (Fin n) ℂ := shearMatrix p a
    have hC_unit : IsUnit C := shearMatrix_isUnit p a
    have hC_diag : LambdaBlockDiag Λ C := shearMatrix_lambdaBlockDiag p Λ h.inGammaNV a
    obtain ⟨_, B'', hB''_data, _, _, _, _, hB''_imp⟩ := linearPullback h hC_unit hC_diag
    have hB''_norm : Normalized p (p + 1) (B.toBoundaryData.pullback (psiMap C)) :=
      normalized_pullback_shear hn2 h.isNormalized a
    have hB'' : W4.Thm61Hyp p (p + 1) Λ B'' := hB''_imp hB''_norm
    have hNF := normalForm hB''.hv B'' Λ hB''.inGammaNV hB''.isStandard hB''.isHomog
      hB''.isNormalized hB''.commutator_eq hB''.isPsh
    rcases hNF with ⟨_, C_p, _, _, hNF_dz, hNF_dAt_levi, hNF_L⟩
    have hB''_tan : ∀ k : Fin n, 1 ≤ k.val → k.val < p + 1 →
        ∀ j : Fin n, p + 1 ≤ j.val → ∀ w : Cn n, B''.L k w j = 0 := by
      intro k hk1 hkp1 j hj w
      let k₀ : Fin p := ⟨k.val - 1, by omega⟩
      have hk_eq : (⟨k₀.val + 1, by have := B''.hpv; omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp [k₀]; omega)
      rw [← hk_eq, hNF_L.1.2 k₀ w]
      change (EuclideanSpace.equiv (Fin n) ℂ
        (∑ i : Fin p, C_p k₀ i • (Cn.e ⟨i.val + 1, by have := B''.hpv; omega⟩ -
          dz ⟨i.val + 1, by have := B''.hpv; omega⟩ (cplx B''.r1) w • Cn.e ⟨0, B''.hn⟩))) j = 0
      simp only [map_sum, map_smul, map_sub, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne1 : (⟨i.val + 1, by have := B''.hpv; omega⟩ : Fin n) ≠ j := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hne0 : (⟨0, B''.hn⟩ : Fin n) ≠ j := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      change _ * ((Cn.e ⟨i.val + 1, by have := B''.hpv; omega⟩ : Cn n) j -
          _ * (Cn.e ⟨0, B''.hn⟩ : Cn n) j) = 0
      simp [hne1.symm, hne0.symm]
    let e : Fin (p + 2) ⊕ Fin (n - (p + 2)) ≃ Fin n := sliceEquiv n p hn2
    have hslice := W4.slice e isOpen_univ (0 : Cn (n - (p + 2)))
    let J : Set (Fin n) := Set.range (fun b : Fin (n - (p + 2)) => e (Sum.inr b))
    let ι : Cn (p + 2) → Cn n := fun u =>
      Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => (0 : Cn (n - (p + 2))) j
    let sliceVF : VField n → VField (p + 2) := fun L u =>
      Cn.mk fun i : Fin (p + 2) => L (ι u) (e (Sum.inl i))
    let sliceCVF : CVField n → CVField (p + 2) := fun Z =>
      ⟨sliceVF Z.hol, sliceVF Z.bar⟩
    have hι_eq : ι = sliceEmbedZero hn2 := by
      funext u
      apply Cn.ext
      intro k
      change (match e.symm k with | Sum.inl i => u i | Sum.inr j => (0 : Cn (n - (p + 2))) j) =
        sliceEmbedZero hn2 u k
      by_cases hk : k.val < p + 2
      · simp [e, sliceEquiv, hk, sliceEmbedZero]
      · simp [e, sliceEquiv, hk, sliceEmbedZero]
    have hJ_iff : ∀ k : Fin n, k ∈ J ↔ p + 2 ≤ k.val := by
      intro k
      constructor
      · rintro ⟨b, rfl⟩
        change p + 2 ≤ (e (Sum.inr b)).val
        simp [e, sliceEquiv]
      · intro hk
        refine ⟨⟨k.val - (p + 2), by omega⟩, ?_⟩
        apply Fin.ext
        change (e (Sum.inr ⟨k.val - (p + 2), by omega⟩)).val = k.val
        simp [e, sliceEquiv]
        omega
    have hCLM : ∀ u : Cn (p + 2), ι u = sliceEmbedCLM n p hn2 u := by
      intro u; rw [hι_eq]; rfl
    have hι_diff : ∀ u : Cn (p + 2), DifferentiableAt ℂ ι u := by
      intro u
      have : ι = sliceEmbedCLM n p hn2 := funext hCLM
      rw [this]
      exact (sliceEmbedCLM n p hn2).differentiableAt
    have hι_fd : ∀ u : Cn (p + 2), fderiv ℂ ι u = sliceEmbedCLM n p hn2 := by
      intro u
      have : ι = sliceEmbedCLM n p hn2 := funext hCLM
      rw [this]
      exact (sliceEmbedCLM n p hn2).fderiv
    have hι_cd : ContDiff ℝ ∞ ι := by
      have : ι = (sliceEmbedCLM n p hn2).restrictScalars ℝ := funext hCLM
      rw [this]
      exact ((sliceEmbedCLM n p hn2).restrictScalars ℝ).contDiff
    have hι_zero : ι 0 = 0 := by
      rw [hι_eq]
      apply Cn.ext
      intro k
      by_cases hk : k.val < p + 2 <;> simp [sliceEmbedZero]
    have hslice_apply : ∀ (L : VField n) (f : Cn n → ℂ),
        ContDiffOn ℝ ∞ L Set.univ → W4.IsTangentToSlices J Set.univ L →
        ContDiffOn ℝ ∞ f Set.univ → ∀ u : Cn (p + 2),
          L.apply f (ι u) = (sliceVF L).apply (f ∘ ι) u := by
      intro L f hL_sm hL_tan hf_sm u
      have h1 := (hslice.1 (CVField.ofHol L) ⟨hL_sm, contDiffOn_const⟩
        ⟨hL_tan, fun _ _ _ _ => rfl⟩).2 f hf_sm u (Set.mem_univ _)
      rw [← CVField.apply_ofHol L f, ← CVField.apply_ofHol (sliceVF L) (f ∘ ι)]
      convert h1 using 2
      · apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
      · apply CVField.ext
        · funext w; apply Cn.ext; intro i; dsimp only [sliceCVF, sliceVF]
          refine congrArg (fun x : Cn n => L x (e (Sum.inl i))) ?_
          apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
        · funext w; apply Cn.ext; intro i; rfl
      · funext w; refine congrArg f ?_
        apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
    have hslice_ddbar : ∀ (X Y : VField n) (f : Cn n → ℂ),
        ContDiffOn ℝ ∞ X Set.univ → ContDiffOn ℝ ∞ Y Set.univ →
        W4.IsTangentToSlices J Set.univ X → W4.IsTangentToSlices J Set.univ Y →
        ContDiffOn ℝ ∞ f Set.univ → ∀ u : Cn (p + 2),
          CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (ι u) =
            CVField.ddbar (f ∘ ι) (CVField.ofHol (sliceVF X)) (CVField.ofBar (sliceVF Y)) u := by
      intro X Y f hX_sm hY_sm hX_tan hY_tan hf_sm u
      have h1 := (hslice.2.2.1 (CVField.ofHol X) (CVField.ofBar Y) f
        ⟨hX_sm, contDiffOn_const⟩ ⟨contDiffOn_const, hY_sm⟩
        ⟨hX_tan, fun _ _ _ _ => rfl⟩ ⟨fun _ _ _ _ => rfl, hY_tan⟩
        hf_sm u (Set.mem_univ _)).2
      convert h1 using 2
      · apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
      · funext w; refine congrArg f ?_
        apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
      · apply CVField.ext
        · funext w; apply Cn.ext; intro i; dsimp only [sliceCVF, sliceVF]
          refine congrArg (fun x : Cn n => X x (e (Sum.inl i))) ?_
          apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
        · funext w; apply Cn.ext; intro i; rfl
      · apply CVField.ext
        · funext w; apply Cn.ext; intro i; rfl
        · funext w; apply Cn.ext; intro i; dsimp only [sliceCVF, sliceVF]
          refine congrArg (fun x : Cn n => Y x (e (Sum.inl i))) ?_
          apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
    have hslice_list : ∀ (Ls : _root_.List (CVField n)) (f : Cn n → ℂ),
        (∀ L ∈ Ls, L.SmoothOn Set.univ ∧ L.IsPure ∧
          (W4.IsTangentToSlices J Set.univ L.hol ∧ W4.IsTangentToSlices J Set.univ L.bar)) →
        ContDiffOn ℝ ∞ f Set.univ → ∀ u : Cn (p + 2),
          evalListD f Ls (ι u) = evalListD (f ∘ ι) (Ls.map sliceCVF) u := by
      intro Ls f hLs hf_sm u
      have h1 := (hslice.2.2.2.1 Ls f hLs hf_sm u (Set.mem_univ _)).1
      convert h1 using 2
      · apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
      · funext w; refine congrArg f ?_
        apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
      · refine _root_.List.map_congr_left fun Z _ => ?_
        apply CVField.ext
        · funext w; apply Cn.ext; intro i; dsimp only [sliceCVF, sliceVF]
          refine congrArg (fun x : Cn n => Z.hol x (e (Sum.inl i))) ?_
          apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
        · funext w; apply Cn.ext; intro i; dsimp only [sliceCVF, sliceVF]
          refine congrArg (fun x : Cn n => Z.bar x (e (Sum.inl i))) ?_
          apply Cn.ext; intro k; dsimp only [ι]; generalize hs : e.symm k = s; cases s <;> rfl
    have hB''L_tan : ∀ k : Fin n, 1 ≤ k.val → k.val < p + 1 →
        W4.IsTangentToSlices J Set.univ (B''.L k) := by
      intro k hk1 hkp1 l hl _ _
      exact hB''_tan k hk1 hkp1 l (by have := (hJ_iff l).mp hl; omega) _
    have hB''L_sm : ∀ k : Fin n, 1 ≤ k.val → k.val < p + 1 →
        ContDiffOn ℝ ∞ (B''.L k) Set.univ := by
      intro k hk1 hkp1
      exact B''.Lj_smooth k hk1 hkp1
    let rflat : Fin (p + 2) → Cn (p + 2) → ℝ :=
      fun k u => B''.r ⟨k.val, by omega⟩ (ι u)
    let Lflat : Fin (p + 2) → VField (p + 2) :=
      fun k => sliceVF (B''.L ⟨k.val, by omega⟩)
    let cflat : Fin (p + 2) → ℝ :=
      fun k => B''.c ⟨k.val, by omega⟩
    let useImflat : Fin (p + 2) → Bool :=
      fun k => B''.useIm ⟨k.val, by omega⟩
    let Dflat : BoundaryData (p + 2) :=
      { r := rflat
        L := Lflat
        c := cflat
        w := fun _ => []
        useIm := useImflat }
    have hrflat0_comp : cplx B''.r1 ∘ ι = cplx (Dflat.r ⟨0, by omega⟩) := rfl
    have hrflat0_sm : ContDiffOn ℝ ∞ (rflat ⟨0, by omega⟩) Set.univ := by
      rw [contDiffOn_univ]
      exact (contDiffOn_univ.mp B''.r1_def.smooth).comp hι_cd
    have hrflat0_dr : ∀ u ∈ (Set.univ : Set (Cn (p + 2))),
        fderiv ℝ (Dflat.r ⟨0, by omega⟩) u ≠ 0 := by
      intro u _
      have heq : Dflat.r ⟨0, by omega⟩ = fun y => B''.r1 (sliceEmbedZero hn2 y) := by
        funext y; simp [Dflat, rflat, hι_eq, BoundarySystem.r1]
      rw [heq]
      exact fderiv_r1_e0_ne_zero hn2 B''.r1_def.smooth hNF_dz.1 u
    have hrflat0_rank : leviRank (rflat ⟨0, by omega⟩) 0 = p := by
      refine leviRank_eq_of_dAt_leviAt (fun ξ => ?_) (fun ξ η => ?_)
      · have hr_diff : DifferentiableAt ℝ (cplx B''.r1) (ι 0) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp B''.r1_def.smooth)).differentiable
            (by simp)) (ι 0)
        have hcomp : cplx (rflat ⟨0, by omega⟩) = cplx B''.r1 ∘ ι := by
          funext y; rfl
        rw [hcomp, dAt_comp_holomorphic hr_diff (hι_diff 0), hι_zero, hι_fd 0]
        change dAt (cplx (B''.r ⟨0, B''.hn⟩)) 0 (sliceEmbedCLM n p hn2 ξ) = ξ ⟨0, by omega⟩
        rw [hNF_dAt_levi.1 ⟨0, B''.hn⟩ (W4.zero_isActiveSystemIdx B''.hn p (p + 1))]
        simp [sliceEmbedCLM, sliceEmbedZero]
      · have hr_c2 : ContDiffAt ℝ 2 (cplx B''.r1) (ι 0) :=
          ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp B''.r1_def.smooth)).of_le
            (by simp)).contDiffAt
        have hcomp : cplx (rflat ⟨0, by omega⟩) = cplx B''.r1 ∘ ι := by
          funext y; rfl
        rw [hcomp, leviAt_comp_holomorphic isOpen_univ
          (fun y _ => (hι_diff y).differentiableWithinAt) (Set.mem_univ 0) hr_c2,
          hι_zero, hι_fd 0, hNF_dAt_levi.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val + 1 < p + 2 := by omega
        simp [sliceEmbedCLM, sliceEmbedZero, hj]
    have hLflat_sm : ∀ j : Fin (p + 2), 1 ≤ j.val → j.val < p + 1 →
        ContDiffOn ℝ ∞ (Dflat.L j) Set.univ := by
      intro j hj1 hjp1
      have hj_n : j.val < n := lt_of_lt_of_le j.isLt hn2
      change ContDiffOn ℝ ∞ (sliceVF (B''.L ⟨j.val, hj_n⟩)) Set.univ
      rw [contDiffOn_univ, contDiff_piLp (𝕜 := ℝ) 2]
      intro i
      let pr : Cn n →L[ℝ] ℂ :=
        (EuclideanSpace.proj (e (Sum.inl i)) : Cn n →L[ℂ] ℂ).restrictScalars ℝ
      have heq : (fun u : Cn (p + 2) => sliceVF (B''.L ⟨j.val, hj_n⟩) u i) =
          fun u => pr (B''.L ⟨j.val, hj_n⟩ (ι u)) := rfl
      rw [heq]
      exact pr.contDiff.comp ((contDiffOn_univ.mp (hB''L_sm ⟨j.val, hj_n⟩ hj1 hjp1)).comp hι_cd)
    have hBflat_tang : ∀ j : Fin (p + 2), 1 ≤ j.val → j.val ≤ p →
        ∀ u ∈ (Set.univ : Set (Cn (p + 2))),
          (Dflat.L j).apply (cplx (Dflat.r ⟨0, by omega⟩)) u = 0 := by
      intro j hj1 hjp u _
      have hj_lt : j.val < p + 1 := by omega
      have hj_n : j.val < n := lt_of_lt_of_le j.isLt hn2
      let Lj : VField n := B''.L ⟨j.val, hj_n⟩
      have hact := hslice_apply Lj (cplx B''.r1)
        (hB''L_sm ⟨j.val, hj_n⟩ hj1 hj_lt)
        (hB''L_tan ⟨j.val, hj_n⟩ hj1 hj_lt)
        (Complex.ofRealCLM.contDiff.comp_contDiffOn B''.r1_def.smooth) u
      rw [hrflat0_comp] at hact
      have h0 : Lj.apply (cplx (B''.r ⟨0, B''.hn⟩)) (ι u) = 0 :=
        B''.bs1_tang ⟨j.val, hj_n⟩ hj1 hjp (ι u) (Set.mem_univ _)
      exact hact.symm.trans h0
    have hBflat_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx (Dflat.r ⟨0, by omega⟩))
          (CVField.ofHol (Dflat.L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (Dflat.L ⟨j.val + 1, by omega⟩)) 0).det := by
      have hmat :
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx (Dflat.r ⟨0, by omega⟩))
              (CVField.ofHol (Dflat.L ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (Dflat.L ⟨j.val + 1, by omega⟩)) 0) =
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx B''.r1)
              (CVField.ofHol (B''.L ⟨i.val + 1, by have := B''.hpv; omega⟩))
              (CVField.ofBar (B''.L ⟨j.val + 1, by have := B''.hpv; omega⟩)) 0) := by
        ext i j
        simp only [Matrix.of_apply]
        have hi_lt : i.val + 1 < p + 1 := by omega
        have hj_lt : j.val + 1 < p + 1 := by omega
        have hi_n : i.val + 1 < n := by have := B''.hpv; omega
        have hj_n : j.val + 1 < n := by have := B''.hpv; omega
        let Li : VField n := B''.L ⟨i.val + 1, hi_n⟩
        let Lj : VField n := B''.L ⟨j.val + 1, hj_n⟩
        have hdd := hslice_ddbar Li Lj (cplx B''.r1)
          (hB''L_sm ⟨i.val + 1, hi_n⟩ (Nat.succ_le_succ (Nat.zero_le i.val)) hi_lt)
          (hB''L_sm ⟨j.val + 1, hj_n⟩ (Nat.succ_le_succ (Nat.zero_le j.val)) hj_lt)
          (hB''L_tan ⟨i.val + 1, hi_n⟩ (Nat.succ_le_succ (Nat.zero_le i.val)) hi_lt)
          (hB''L_tan ⟨j.val + 1, hj_n⟩ (Nat.succ_le_succ (Nat.zero_le j.val)) hj_lt)
          (Complex.ofRealCLM.contDiff.comp_contDiffOn B''.r1_def.smooth) 0
        rw [hrflat0_comp, hι_zero] at hdd
        exact hdd.symm
      rw [hmat]
      exact B''.bs1_inv
    let Bflat : BoundarySystem (p + 2) Set.univ 0 p (p + 1) :=
      { toBoundaryData := Dflat
        hn := by omega
        hpv := le_rfl
        hvn := by omega
        hz₀ := Set.mem_univ 0
        r1_def := ⟨isOpen_univ, hrflat0_sm, hrflat0_dr⟩
        r1_zero := by
          change B''.r ⟨0, by omega⟩ (ι 0) = 0
          rw [hι_zero]
          exact B''.r1_zero
        rank_eq := hrflat0_rank
        rk_smooth := fun k hk1 hk2 => absurd hk2 (by omega)
        Lj_smooth := hLflat_sm
        ck_pos := fun k hk1 hk2 => absurd hk2 (by omega)
        bs1_tang := hBflat_tang
        bs1_inv := hBflat_inv
        bs2_a := fun k hk1 hk2 => absurd hk2 (by omega)
        bs2_b := fun k hk1 hk2 => absurd hk2 (by omega)
        bs2_c := fun k hk1 hk2 => absurd hk2 (by omega)
        bs2_d := fun k hk1 hk2 => absurd hk2 (by omega)
        bs2_e := fun k hk1 hk2 => absurd hk2 (by omega) }
    have hB''_homog_univ := (isHomogRelativeTo_univ_iff Λ B'').mp hB''.isHomog.2
    have hBflat_r1_homog : cplx Bflat.r1 ∈ HclassFn Λflat.recip (Λflat.recip ⟨0, Bflat.hn⟩) := by
      rcases hB''_homog_univ.1 with ⟨P1, hP1_hom, hP1_fn⟩
      refine ⟨restrictPoly hn2 P1, ?_, ?_⟩
      · rw [hΛflat_recip ⟨0, Bflat.hn⟩]
        exact restrictPoly_mem_Hclass hn2 hP1_hom
      · funext u
        change ((B''.r ⟨0, B''.hn⟩ (ι u) : ℝ) : ℂ) = Poly.toFn (restrictPoly hn2 P1) u
        rw [toFn_restrictPoly hn2 P1 u, ← hι_eq]
        exact congrFun hP1_fn (ι u)
    have hBflat_L_homog : ∀ i : Fin (p + 2), 1 ≤ i.val → i.val < p + 1 →
        Bflat.L i ∈ HclassVF10 Λflat.recip (Λflat.recip i) := by
      intro i hi1 hip1 j
      have hLi_hom := hB''_homog_univ.2.2 ⟨i.val, by omega⟩ hi1 hip1 ⟨j.val, by omega⟩
      rcases hLi_hom with ⟨Qij, hQ_hom, hQ_fn⟩
      refine ⟨restrictPoly hn2 Qij, ?_, ?_⟩
      · have hQ' := restrictPoly_mem_Hclass hn2 hQ_hom
        have hwi : Λflat.recip j - Λflat.recip i =
            Λ.recip ⟨j.val, by omega⟩ - Λ.recip ⟨i.val, by omega⟩ := by
          rw [hΛflat_recip j, hΛflat_recip i]
        rwa [← hwi] at hQ'
      · funext u
        change B''.L ⟨i.val, by omega⟩ (ι u) (e (Sum.inl j)) =
          Poly.toFn (restrictPoly hn2 Qij) u
        have hej : e (Sum.inl j) = ⟨j.val, by omega⟩ := rfl
        rw [hej, toFn_restrictPoly hn2 Qij u, ← hι_eq]
        exact congrFun hQ_fn (ι u)
    have hBflat_homog : Bflat ∈ HomogeneousSystem p (p + 1) Λflat := by
      refine ⟨⟨hΛflat_std.hasBaseWeights, ?_, fun k hk1 hk2 => absurd hk2 (by omega)⟩, ?_⟩
      · exact (Aclass.basic Λflat).2.2.2.2.1.2.1 (Λflat.recip ⟨0, Bflat.hn⟩) hBflat_r1_homog
      · rw [isHomogRelativeTo_univ_iff]
        exact ⟨hBflat_r1_homog, fun k hk1 hk2 => absurd hk2 (by omega), hBflat_L_homog⟩
    have hBflat_norm : Normalized p (p + 1) Bflat.toBoundaryData := by
      rcases hB''.isNormalized with ⟨W⟩
      refine ⟨{
        hpv := le_rfl
        hvn := by omega
        f := fun i => restrictPoly hn2 (W.f ⟨i.val, by omega⟩)
        noPure := fun i hi => withoutPureTerms_restrictPoly hn2 (W.noPure ⟨i.val, by omega⟩ hi)
        dep_base := fun i hi => dependsOnZFrom_restrictPoly hn2 (W.dep_base ⟨i.val, by omega⟩ hi)
        dep_rk := fun k hk1 hk2 => absurd hk2 (by omega)
        eq_rk := fun k hk1 hk2 => absurd hk2 (by omega)
        eq_r1 := fun u => by
          change cplx (B''.r ⟨0, W.hn⟩) (ι u) = _
          rw [W.eq_r1 (ι u), hι_eq]
          have hcoord0 : (sliceEmbedZero hn2 u ⟨0, W.hn⟩).re = (u ⟨0, by omega⟩).re := by
            simp [sliceEmbedZero]
          have hsum_norm :
              (∑ j : Fin p, ‖sliceEmbedZero hn2 u ⟨j.val + 1, by omega⟩‖ ^ 2) =
                ∑ j : Fin p, ‖u ⟨j.val + 1, by omega⟩‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : j.val + 1 < p + 2 := by omega
            simp [sliceEmbedZero, hj]
          have hsum_f :
              (∑ j : Fin p,
                ((2 * (sliceEmbedZero hn2 u ⟨j.val + 1, by omega⟩ *
                  Poly.toFn (W.f ⟨j.val + 1, by omega⟩) (sliceEmbedZero hn2 u)).re : ℝ) : ℂ)) =
              ∑ j : Fin p,
                ((2 * (u ⟨j.val + 1, by omega⟩ *
                  Poly.toFn (restrictPoly hn2 (W.f ⟨j.val + 1, by omega⟩)) u).re : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : j.val + 1 < p + 2 := by omega
            simp [sliceEmbedZero, hj, toFn_restrictPoly]
          rw [hcoord0, hsum_norm, hsum_f]
          simp [toFn_restrictPoly]
      }⟩
    have hBflat_psh : IsPshOn Set.univ Bflat.r1 := by
      have hcd2 : ContDiffOn ℝ 2 Bflat.r1 Set.univ := (hrflat0_sm.of_le (by simp))
      refine ⟨hcd2, fun u _ ξ => ?_⟩
      have hrc2 : ContDiffAt ℝ 2 (cplx B''.r1) (ι u) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp B''.r1_def.smooth)).of_le
          (by simp)).contDiffAt
      have hlev : LeviForm Bflat.r1 u ξ ξ =
          LeviForm B''.r1 (ι u) (sliceEmbedCLM n p hn2 ξ) (sliceEmbedCLM n p hn2 ξ) := by
        unfold LeviForm
        have hcomp : cplx Bflat.r1 = cplx B''.r1 ∘ ι := by funext y; rfl
        rw [hcomp, leviAt_comp_holomorphic isOpen_univ
          (fun y _ => (hι_diff y).differentiableWithinAt) (Set.mem_univ u) hrc2, hι_fd u]
      rw [hlev]
      exact hB''.isPsh.2 (ι u) (Set.mem_univ _) (sliceEmbedCLM n p hn2 ξ)
    have hBflat_comm : commutatorMultitypeV Bflat = Λflat.prefixTuple (p + 1) := by
      apply WeightTuple.ext
      intro i
      rw [commutatorMultitypeV_get, Weight.prefixTuple_get_of_lt Λflat i (by have := i.isLt; omega)]
      by_cases hi0 : i.val = 0
      · have hi_zero : (⟨i.val, by have := i.isLt; omega⟩ : Fin (p + 2)) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_zero, hi0, commutatorEntry_zero, hΛflat_eq ⟨0, by omega⟩]
        exact (hB''.isStandard.hasBaseWeights.1 B''.hn).symm
      · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        have hip : i.val ≤ p := by have := i.isLt; omega
        rw [commutatorEntry_of_le_p Bflat hi1 hip, hΛflat_eq ⟨i.val, by have := i.isLt; omega⟩]
        exact (hB''.isStandard.hasBaseWeights.2 ⟨i.val, by have := i.isLt; omega⟩ hi1 hip).symm
    have hBflat_lists : W4.AllHomogAdmissibleListsVanish p (p + 1) Λflat Bflat.toBoundaryData := by
      intro hv w X hord hadm hX_hom hX_T
      let kflat : Fin (p + 2) := ⟨p + 1, hv⟩
      let kbig : Fin n := ⟨p + 1, by omega⟩
      have hTflat := homogT hv Bflat Λflat hΛflat_gamma hΛflat_std hBflat_homog hBflat_norm
        hBflat_comm hBflat_psh (k := kflat) le_rfl le_rfl
      have hX0_zero : ∀ j : Fin (p + 2), j ≠ kflat → X 0 j = 0 := by
        intro j hj
        refine hTflat.2.2 X hX_hom hX_T j ?_
        rintro ⟨hj1, _⟩
        apply hj
        have hj1' : p + 1 ≤ j.val := hj1
        exact Fin.ext (by change j.val = p + 1; have := j.isLt; omega)
      let a : Cn n := (X 0 kflat) • Cn.e kbig
      have ha_supp : ∀ j : Fin n, ¬(kbig.val ≤ j.val ∧ Λ j = Λ kbig) → a j = 0 := by
        intro j hj
        have hne : j ≠ kbig := by
          intro heq; subst heq; exact hj ⟨le_rfl, rfl⟩
        simp [a, hne]
      have ha_tail : ∀ j : Fin n, kbig.val < j.val → a j = 0 := by
        intro j hj
        have hne : j ≠ kbig := fun heq => by subst heq; omega
        simp [a, hne]
      have hTbig := homogT hB''.hv B'' Λ hB''.inGammaNV hB''.isStandard hB''.isHomog
        hB''.isNormalized hB''.commutator_eq hB''.isPsh (k := kbig) le_rfl le_rfl
      obtain ⟨Xtilde, hXt_hom, hXt_T, hXt_0, _, hXt_tail⟩ := hTbig.2.1 a ha_supp
      have hXt_tan_val : ∀ j : Fin n, p + 2 ≤ j.val → ∀ w : Cn n, Xtilde w j = 0 :=
        fun j hj w => hXt_tail (p + 1) le_rfl ha_tail j (by omega) w
      have hXt_tan : W4.IsTangentToSlices J Set.univ Xtilde := by
        intro l hl w _
        exact hXt_tan_val l ((hJ_iff l).mp hl) w
      have hXt_sm : ContDiffOn ℝ ∞ Xtilde Set.univ := by
        rw [VField.contDiffOn_iff_coeff]
        intro j
        rcases hXt_hom j with ⟨P, _, hP⟩
        rw [hP, contDiffOn_univ]
        exact IsCodimOneField.contDiff_polyToFn P
      let Xres : VField (p + 2) := sliceVF Xtilde
      have hXres_hom : Xres ∈ HclassVF10 Λflat.recip (Λflat.recip kflat) := by
        intro j
        rcases hXt_hom ⟨j.val, by omega⟩ with ⟨P, hP_hom, hP_fn⟩
        refine ⟨restrictPoly hn2 P, ?_, ?_⟩
        · have hP' := restrictPoly_mem_Hclass hn2 hP_hom
          have hwi : Λflat.recip j - Λflat.recip kflat =
              Λ.recip ⟨j.val, by omega⟩ - Λ.recip kbig := by
            rw [hΛflat_recip j, hΛflat_recip kflat]
          rwa [← hwi] at hP'
        · funext u
          change Xtilde (ι u) (e (Sum.inl j)) = Poly.toFn (restrictPoly hn2 P) u
          have hej : e (Sum.inl j) = ⟨j.val, by omega⟩ := rfl
          rw [hej, toFn_restrictPoly hn2 P u, ← hι_eq]
          exact congrFun hP_fn (ι u)
      have hXres_T : Bflat.toBoundaryData.SatisfiesTOn p (p + 1) Bflat.hn Set.univ Xres := by
        refine ⟨fun u _ => ?_, fun j hj1 hjp u _ => ?_, fun k hk1 hk2 => absurd hk2 (by omega)⟩
        · have hact := hslice_apply Xtilde (cplx B''.r1) hXt_sm hXt_tan
            (Complex.ofRealCLM.contDiff.comp_contDiffOn B''.r1_def.smooth) u
          rw [hrflat0_comp] at hact
          exact hact.symm.trans (hXt_T.1 (ι u) (Set.mem_univ _))
        · have hj_lt : j.val < p + 1 := by omega
          have hj_n : j.val < n := lt_of_lt_of_le j.isLt hn2
          let Lj : VField n := B''.L ⟨j.val, hj_n⟩
          have hdd := hslice_ddbar Xtilde Lj (cplx B''.r1)
            hXt_sm (hB''L_sm ⟨j.val, hj_n⟩ hj1 hj_lt)
            hXt_tan (hB''L_tan ⟨j.val, hj_n⟩ hj1 hj_lt)
            (Complex.ofRealCLM.contDiff.comp_contDiffOn B''.r1_def.smooth) u
          rw [hrflat0_comp] at hdd
          exact hdd.symm.trans (hXt_T.2.1 ⟨j.val, hj_n⟩ hj1 hjp (ι u) (Set.mem_univ _))
      have hX_eq_res : X = Xres := by
        refine hTflat.1 X Xres hX_hom hX_T hXres_hom hXres_T ?_
        apply Cn.ext
        intro j
        have hXres0 : Xres 0 j = Xtilde 0 ⟨j.val, by omega⟩ := by
          change Xtilde (ι 0) (e (Sum.inl j)) = _
          rw [hι_zero]
          rfl
        rw [hXres0, hXt_0]
        by_cases hjk : j = kflat
        · subst hjk
          simp [a, kbig, kflat]
        · have hne : (⟨j.val, by omega⟩ : Fin n) ≠ kbig := fun heq =>
            hjk (Fin.ext (by have := congrArg Fin.val heq; dsimp [kbig, kflat] at this; exact this))
          rw [hX0_zero j hjk]
          simp [a, hne]
      let wlift : Word n := w.map fun xb => (⟨xb.1.val, by omega⟩, xb.2)
      have hwlift_ord : wlift.IsOrdered := by
        rw [Word.IsOrdered, _root_.List.map_map]
        have hcomp : (Prod.fst ∘ fun xb : Fin (p + 2) × Bool =>
            ((⟨xb.1.val, by omega⟩, xb.2) : Fin n × Bool)) =
            (fun i : Fin (p + 2) => (⟨i.val, by omega⟩ : Fin n)) ∘ Prod.fst := rfl
        rw [hcomp, ← _root_.List.map_map]
        exact hord.map _ fun i₁ i₂ hle => hle
      have hwlift_adm : wlift.IsAdmissible p kbig Λ.toRealTuple := by
        refine ⟨⟨by simp [wlift, hadm.1.1], fun y hy => ?_⟩, ?_, ?_⟩
        · rcases _root_.List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hadm.1.2 x hx
        · have hcnt_all : ∀ w₀ : Word (p + 2),
              Word.countIdx (w₀.map fun xb : Fin (p + 2) × Bool =>
                ((⟨xb.1.val, by have := xb.1.isLt; omega⟩ : Fin n), xb.2)) kbig =
              Word.countIdx w₀ kflat := by
            intro w₀
            induction w₀ with
            | nil => rfl
            | cons x tl ih =>
              simp only [_root_.List.map_cons, Word.countIdx, _root_.List.filter_cons]
              by_cases hx : x.1 = kflat
              · have hx' : (⟨x.1.val, by have := x.1.isLt; omega⟩ : Fin n) = kbig :=
                  Fin.ext (by simp [hx, kbig, kflat])
                rw [decide_eq_true hx, decide_eq_true hx']
                exact congrArg Nat.succ ih
              · have hx' : (⟨x.1.val, by have := x.1.isLt; omega⟩ : Fin n) ≠ kbig := fun h =>
                  hx (Fin.ext (by have := congrArg Fin.val h; dsimp [kbig, kflat] at this; exact this))
                rw [decide_eq_false hx, decide_eq_false hx']
                exact ih
          rw [hcnt_all w]
          exact hadm.2.1
        · unfold Word.lowerWeightSum
          have h0 : (∑ j : Fin n, if p + 1 ≤ j.val ∧ j.val < kbig.val then
              (wlift.countIdx j : ℝ) / Λ.toRealTuple j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hnot : ¬(p + 1 ≤ j.val ∧ j.val < kbig.val) := by
              change ¬(p + 1 ≤ j.val ∧ j.val < p + 1); omega
            exact ite_eq_right_iff.mpr fun h => absurd h hnot
          rw [h0]
          norm_num
      have hreal_eq : Word.realizeWith Bflat.L kflat Xres w =
          (Word.realizeWith B''.L kbig Xtilde wlift).map sliceCVF := by
        unfold Word.realizeWith
        simp only [wlift, Word.realize, _root_.List.map_map]
        refine _root_.List.map_congr_left fun ⟨j, b⟩ _ => ?_
        have hupd : Function.update Bflat.L kflat Xres j =
            sliceVF (Function.update B''.L kbig Xtilde ⟨j.val, by have := j.isLt; omega⟩) := by
          by_cases hjk : j = kflat
          · subst hjk
            have hjk' : (⟨kflat.val, by have := kflat.isLt; omega⟩ : Fin n) = kbig := rfl
            rw [Function.update_self, hjk', Function.update_self]
          · have hjk' : (⟨j.val, by have := j.isLt; omega⟩ : Fin n) ≠ kbig := fun heq =>
              hjk (Fin.ext (by have := congrArg Fin.val heq; dsimp [kbig, kflat] at this; exact this))
            rw [Function.update_of_ne hjk, Function.update_of_ne hjk']
        cases b
        · simp only [Function.comp_apply]
          rw [hupd]
          apply CVField.ext <;> funext u <;> apply Cn.ext <;> intro i <;> simp [sliceCVF, sliceVF]
        · simp only [Function.comp_apply]
          rw [hupd]
          apply CVField.ext <;> funext u <;> apply Cn.ext <;> intro i <;> simp [sliceCVF, sliceVF]
      have hLs_prop : ∀ Z ∈ Word.realizeWith B''.L kbig Xtilde wlift,
          Z.SmoothOn Set.univ ∧ Z.IsPure ∧
          (W4.IsTangentToSlices J Set.univ Z.hol ∧ W4.IsTangentToSlices J Set.univ Z.bar) := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨⟨j, b⟩, hj, rfl⟩
        rcases _root_.List.mem_map.mp hj with ⟨⟨j', b'⟩, hj', hjb⟩
        have hj'_range := hadm.1.2 ⟨j', b'⟩ hj'
        have hj_eq : j = ⟨j'.val, by have := j'.isLt; omega⟩ := (Prod.mk.inj hjb).1.symm
        have hj1 : 1 ≤ j.val := by
          have := hj'_range.1; rw [hj_eq]; change p + 1 ≤ j'.val at this; change 1 ≤ j'.val; omega
        have hj_le : j.val ≤ p + 1 := by rw [hj_eq]; exact hj'_range.2
        have hF_prop : ∀ m : Fin n, 1 ≤ m.val → m.val ≤ p + 1 →
            ContDiffOn ℝ ∞ (Function.update B''.L kbig Xtilde m) Set.univ ∧
            W4.IsTangentToSlices J Set.univ (Function.update B''.L kbig Xtilde m) := by
          intro m hm1 hm_le
          by_cases hmk : m = kbig
          · subst hmk
            simp [Function.update_self, hXt_sm, hXt_tan]
          · have hm_lt : m.val < p + 1 := by
              have hne : m.val ≠ p + 1 := fun h => hmk (Fin.ext h)
              omega
            simp [Function.update_of_ne hmk, hB''L_sm m hm1 hm_lt, hB''L_tan m hm1 hm_lt]
        obtain ⟨hF_sm, hF_tan⟩ := hF_prop j hj1 hj_le
        cases b
        · refine ⟨⟨hF_sm, contDiffOn_const⟩, CVField.isPure_ofHol _, hF_tan, fun _ _ _ _ => rfl⟩
        · refine ⟨⟨contDiffOn_const, hF_sm⟩, CVField.isPure_ofBar _, fun _ _ _ _ => rfl, hF_tan⟩
      have hlist_eval := hslice_list (Word.realizeWith B''.L kbig Xtilde wlift)
        (cplx B''.r1) hLs_prop (Complex.ofRealCLM.contDiff.comp_contDiffOn B''.r1_def.smooth) 0
      rw [hrflat0_comp, hι_zero] at hlist_eval
      rw [hX_eq_res, hreal_eq, ← hlist_eval]
      exact hB''.lists_vanish hB''.hv wlift Xtilde hwlift_ord hwlift_adm hXt_hom hXt_T
    have hBflat_hyp : W4.Thm61Hyp p (p + 1) Λflat Bflat :=
      { hv := by omega
        inGammaNV := hΛflat_gamma
        isStandard := hΛflat_std
        isHomog := hBflat_homog
        isNormalized := hBflat_norm
        isPsh := hBflat_psh
        commutator_eq := hBflat_comm
        lists_vanish := hBflat_lists }
    have hconcl := hCodim1 Λflat Bflat hBflat_hyp
    let ζ' : Cn (p + 2) := t • Cn.e ⟨p + 1, by omega⟩
    have hζ'_mem : ζ' ∈ W4.tailSubspace (p + 2) (p + 1) := by
      intro i hi
      have hne : i ≠ ⟨p + 1, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; simp at this; omega
      simp [ζ', hne]
    have h0 := hconcl ⟨0, Bflat.hn⟩ (W4.zero_isActiveSystemIdx Bflat.hn p (p + 1)) ζ' hζ'_mem
    have hιζ' : ι ζ' = t • Cn.e ⟨p + 1, by omega⟩ := by
      rw [hι_eq]
      change sliceEmbedCLM n p hn2 (t • Cn.e ⟨p + 1, by omega⟩) = t • Cn.e ⟨p + 1, by omega⟩
      rw [map_smul]
      congr 1
      exact sliceEmbedZero_e hn2 ⟨p + 1, by omega⟩
    have hBflat_val : Bflat.r ⟨0, Bflat.hn⟩ ζ' = B.r1 z := by
      change B''.r ⟨0, by omega⟩ (ι ζ') = _
      have hB''_r : B''.r ⟨0, by omega⟩ (ι ζ') = B.r ⟨0, B.hn⟩ (psiMap C (ι ζ')) := by
        have := congrArg (fun D : BoundaryData n => D.r ⟨0, by omega⟩ (ι ζ')) hB''_data
        simpa [BoundaryData.pullback_r] using this
      rw [hB''_r, hιζ', psiMap_shearMatrix_at_axis hn3 z hz ht]
      rfl
    rw [← hBflat_val]
    exact h0
  -- Extend from dense subset `{z ∈ tailSubspace | z (p+1) ≠ 0}` to all `tailSubspace` by continuity.
  intro k hk z hz
  rw [W4.isActiveSystemIdx_base] at hk
  have hk0 : k = ⟨0, B.hn⟩ := Fin.ext hk
  rw [hk0]
  change B.r1 z = 0
  by_cases ht : z ⟨p + 1, by omega⟩ ≠ 0
  · exact hdense z hz ht
  · have ht0 : z ⟨p + 1, by omega⟩ = 0 := not_not.mp ht
    let c : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    let seq : ℕ → Cn n := fun m => z + (c m : ℂ) • Cn.e ⟨p + 1, by omega⟩
    have hseq_zero : ∀ m : ℕ, B.r1 (seq m) = 0 := by
      intro m
      refine hdense (seq m) ?_ ?_
      · intro i hi
        have hne : i ≠ ⟨p + 1, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        simp [seq, hz i hi, hne]
      · have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hne_r : c m ≠ 0 := one_div_ne_zero hpos.ne'
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte,
          ht0, zero_add, mul_one]
        exact Complex.ofReal_ne_zero.mpr hne_r
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds z) := by
      have hlim_r : Filter.Tendsto c Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim_c : Filter.Tendsto (fun m : ℕ => (c m : ℂ)) Filter.atTop (nhds 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_r
      have hlim_smul : Filter.Tendsto
          (fun m : ℕ => (c m : ℂ) • (Cn.e ⟨p + 1, by omega⟩ : Cn n))
          Filter.atTop (nhds 0) := by
        simpa using hlim_c.smul_const (Cn.e ⟨p + 1, by omega⟩ : Cn n)
      simpa [seq] using tendsto_const_nhds.add hlim_smul
    have hr_cont : Continuous B.r1 := (contDiffOn_univ.mp B.r1_def.smooth).continuous
    have hlim_val : Filter.Tendsto (fun m : ℕ => B.r1 (seq m)) Filter.atTop (nhds (B.r1 z)) :=
      hr_cont.continuousAt.tendsto.comp hseq_lim
    have hlim_0 : Filter.Tendsto (fun m : ℕ => B.r1 (seq m)) Filter.atTop (nhds 0) := by
      simp [hseq_zero]
    exact tendsto_nhds_unique hlim_val hlim_0

end BaseHelpers

/-- [c84:aux:W3-base] Base case `η = p + 1`: in codimension one (`n = p + 2`, `v = p + 1`) every
system satisfying `(T1)`–`(T6)` has `m = orbitDim L_n = 2`, and Theorem 6.2 holds at level
`v = p + 1` across all `n ≥ p + 2` (`Level62 p (p + 1)`). -/
theorem base (p : ℕ) :
    (∀ (Λ : Weight (p + 2)) (B : BoundarySystem (p + 2) Set.univ 0 p (p + 1))
        (L_n : VField (p + 2)),
      W4.Thm61Hyp p (p + 1) Λ B →
      IsCodimOneTField B.toBoundaryData p Λ L_n →
      orbitDim L_n = 2) ∧
    W4.Level62 p (p + 1) := by
  -- Step 1: `m ≤ n - p = 2` (Lemma 7.25 / `tangentAtZero`) and `m ≥ 2` (`two_le_orbitDim`).
  have step1 :
      ∀ (Λ : Weight (p + 2)) (B : BoundarySystem (p + 2) Set.univ 0 p (p + 1))
        (L_n : VField (p + 2)),
        W4.Thm61Hyp p (p + 1) Λ B →
        IsCodimOneTField B.toBoundaryData p Λ L_n →
        orbitDim L_n = 2 := by
    intro Λ B L_n h hL
    have h_le : orbitDim L_n ≤ (p + 2) - p := (tangentAtZero h hL).2.2
    have h_ge : 2 ≤ orbitDim L_n := IsCodimOneField.two_le_orbitDim hL.toIsCodimOneField
    omega
  -- Step 2(a): Codimension-one case (`n = p + 2`) via `homogT`, Step 1, and Lemma 7.4.
  have step2_codim1 :
      ∀ (Λ : Weight (p + 2)) (B : BoundarySystem (p + 2) Set.univ 0 p (p + 1)),
        W4.Thm61Hyp p (p + 1) Λ B →
        W4.Thm62Concl p (p + 1) B.toBoundaryData := by
    intro Λ B h
    let k : Fin (p + 2) := ⟨p + 1, by omega⟩
    have hT := homogT h.hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized h.commutator_eq
      h.isPsh (k := k) le_rfl le_rfl
    let a : Cn (p + 2) := Cn.e k
    have ha : ∀ j : Fin (p + 2), ¬(k.val ≤ j.val ∧ Λ j = Λ k) → a j = 0 := by
      intro j hj
      have hjk : j ≠ k := by
        intro heq
        subst heq
        exact hj ⟨le_rfl, rfl⟩
      simp [a, hjk]
    obtain ⟨L_n, hL_hom, hL_sat, hL_zero, _⟩ := hT.2.1 a ha
    have hL : IsCodimOneTField B.toBoundaryData p Λ L_n :=
      { hn := B.hn
        μ_pos := Λ.isFinite_iff_recip_pos.mp h.isStandard.isFinite
        μ_anti := Λ.antitone_recip
        L_homog := hL_hom
        L_zero := hL_zero
        satisfiesT := hL_sat }
    have hm : orbitDim L_n = 2 := step1 Λ B L_n h hL
    exact (lem74 h hL hm).1
  -- Step 2(b): General case (`n ≥ p + 2`) by reduction to `n = p + 2` at `v = p + 1`.
  have step2 : W4.Level62 p (p + 1) := by
    intro n Λ B h
    have hv := h.hv
    by_cases hn2 : n = p + 2
    · subst hn2
      exact step2_codim1 Λ B h
    · have hn3 : p + 3 ≤ n := by omega
      exact thm62_of_base_dim_ge hn3 step2_codim1 Λ B h
  exact ⟨step1, step2⟩

end Catlin.C84.W3

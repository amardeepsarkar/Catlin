import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.Tangency
import Catlin.C84.W3a.Restriction
import Catlin.C84.W3a.LinearPullback
import Catlin.C84.W2a.Kmaps

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

private noncomputable def shearNMat {n : ℕ} (η : ℕ) (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => if η + 1 ≤ j.val ∧ k.val = η then a j else 0

private noncomputable def shearMat {n : ℕ} (η : ℕ) (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + shearNMat η a

private noncomputable def shearMatInv {n : ℕ} (η : ℕ) (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - shearNMat η a

private theorem shearNMat_mul_self {n : ℕ} (η : ℕ) (a : Fin n → ℂ) :
    shearNMat η a * shearNMat η a = 0 := by
  ext j l
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  change (if η + 1 ≤ j.val ∧ k.val = η then a j else 0) *
      (if η + 1 ≤ k.val ∧ l.val = η then a k else 0) = 0
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · ring

private theorem shearMat_mul_inv {n : ℕ} (η : ℕ) (a : Fin n → ℂ) :
    shearMat η a * shearMatInv η a = 1 := by
  calc
    shearMat η a * shearMatInv η a = (1 + shearNMat η a) * (1 - shearNMat η a) := rfl
    _ = 1 - shearNMat η a * shearNMat η a := by noncomm_ring
    _ = 1 := by rw [shearNMat_mul_self, sub_zero]

private theorem shearMatInv_mul {n : ℕ} (η : ℕ) (a : Fin n → ℂ) :
    shearMatInv η a * shearMat η a = 1 := by
  calc
    shearMatInv η a * shearMat η a = (1 - shearNMat η a) * (1 + shearNMat η a) := rfl
    _ = 1 - shearNMat η a * shearNMat η a := by noncomm_ring
    _ = 1 := by rw [shearNMat_mul_self, sub_zero]

private theorem shearMat_isUnit {n : ℕ} (η : ℕ) (a : Fin n → ℂ) :
    IsUnit (shearMat η a) :=
  ⟨⟨shearMat η a, shearMatInv η a, shearMat_mul_inv η a, shearMatInv_mul η a⟩, rfl⟩

private theorem shearMat_lambdaBlockDiag {n : ℕ} {Λ : Weight n} {η : ℕ}
    (hGamma : Λ.InGammaNV (η + 1)) (a : Fin n → ℂ) :
    LambdaBlockDiag Λ (shearMat η a) := by
  intro j k hkj
  change (1 : Matrix (Fin n) (Fin n) ℂ) j k +
      (if η + 1 ≤ j.val ∧ k.val = η then a j else 0) = 0
  have hne : j ≠ k := fun heq => hkj (heq ▸ rfl)
  rw [Matrix.one_apply]
  split_ifs with h1 h2
  · exact False.elim (hne h1)
  · exact False.elim (hne h1)
  · exact False.elim (hkj (hGamma k j (by omega) (by omega)))
  · ring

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

/-- [c84:aux:W3-reduction] Reduction of Theorem 6.2 at level `v = η` to codimension one
(`n = η + 1`, Catlin 1984, pp. 556–557): if the conclusion of Theorem 6.2 holds for every system
satisfying `(T1)`–`(T6)` with `v = η` and `n = η + 1`, then `(6.2)_η` holds across all `n ≥ η + 1`. -/
theorem reduction (p η : ℕ)
    (hCodim1 : ∀ (Λ : Weight (η + 1)) (B : BoundarySystem (η + 1) Set.univ 0 p η),
      W4.Thm61Hyp p η Λ B → W4.Thm62Concl p η B.toBoundaryData) :
    W4.Level62 p η := by
  intro n Λ B h
  by_cases hηn : η + 2 ≤ n
  · obtain ⟨c, B', hΦ_kmaps, hΦ_lin, hΦ_id, hB'_data, hB'_hyp, hB'_tan⟩ := tangency hηn h
    let Φ : Cn n → Cn n := fun w =>
      Cn.mk fun j =>
        if j.val < η then w j
        else w j +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < η ∧ Λ k = Λ ⟨η, by omega⟩),
            c k j * w k
    -- Step 1: For `a : Fin n → ℂ`, `ψ_a := psiMap (shearMat η a)` is invertible, `Λ`-block-diagonal, and in `𝒦(Λ)`.
    have step1 :
        ∀ a : Fin n → ℂ,
          IsUnit (shearMat η a) ∧
          LambdaBlockDiag Λ (shearMat η a) ∧
          psiMap (shearMat η a) ∈ Λ.kmaps := by
      intro a
      have h_unit := shearMat_isUnit η a
      have h_diag := shearMat_lambdaBlockDiag h.inGammaNV a
      have h_kmaps := psiMap_mem_Kmaps h_unit ((lambdaBlockDiag_iff_recip Λ (shearMat η a)).mp h_diag)
      exact ⟨h_unit, h_diag, h_kmaps⟩
    -- Step 2: `(Φ ∘ ψ_a)^* ℬ_η = ψ_a^* ℬ'` satisfies `(T1)`–`(T6)` and `L''_k` is tangent to `ℂ^{η+1}`.
    have step2 :
        ∀ a : Fin n → ℂ,
          ∃ B'' : BoundarySystem n Set.univ 0 p η,
            B''.toBoundaryData = B'.toBoundaryData.pullback (psiMap (shearMat η a)) ∧
            W4.Thm61Hyp p η Λ B'' ∧
            (∀ k : Fin n, 1 ≤ k.val → k.val < η →
              ∀ j : Fin n, η + 1 ≤ j.val → ∀ w : Cn n, B''.L k w j = 0) := by
      intro a
      rcases step1 a with ⟨hC_unit, hC_diag, _⟩
      obtain ⟨_, B'', hB''_data, _, _, _, _, hB''_hyp⟩ := linearPullback hB'_hyp hC_unit hC_diag
      let C : Matrix (Fin n) (Fin n) ℂ := shearMat η a
      let Cinv : Matrix (Fin n) (Fin n) ℂ := shearMatInv η a
      have hC_eq_lt : ∀ {m : Fin n}, m.val < η + 1 → ∀ w : Cn n, psiMap C w m = w m := by
        intro m hm w
        rw [psiMap_apply]
        have hterm : ∀ k : Fin n, C m k * w k = if m = k then w m else 0 := by
          intro k
          have hnot : ¬ (η + 1 ≤ m.val ∧ k.val = η) := fun hmk => by omega
          change ((1 : Matrix (Fin n) (Fin n) ℂ) m k +
              (if η + 1 ≤ m.val ∧ k.val = η then a m else 0)) * w k = _
          rw [Matrix.one_apply]
          simp only [hnot, ↓reduceIte, add_zero]
          split_ifs with hmk
          · rw [one_mul, hmk]
          · rw [zero_mul]
        simp_rw [hterm]
        simp
      have hC_nz : ∀ (d : ℕ), d ≤ η → ∀ m l : Fin n, d ≤ m.val → C m l ≠ 0 → d ≤ l.val := by
        intro d hd m l hm hCml
        change (1 : Matrix (Fin n) (Fin n) ℂ) m l +
            (if η + 1 ≤ m.val ∧ l.val = η then a m else 0) ≠ 0 at hCml
        by_cases hml : m = l
        · rwa [← hml]
        · have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) m l = 0 := by simp [hml]
          rw [h1, zero_add] at hCml
          split_ifs at hCml with hcond
          · omega
          · exact False.elim (hCml rfl)
      obtain ⟨hpv, hvn, f', h_np, h_db, h_dr, h_rk, h_r1⟩ :=
        (normalized_iff p η B'.toBoundaryData).mp hB'_hyp.isNormalized
      let f'' : Fin n → Poly (Fin n) := fun i => evalLin C (f' i)
      have hnorm : Normalized p η (B'.toBoundaryData.pullback (psiMap C)) := by
        rw [normalized_iff]
        refine ⟨hpv, hvn, f'', ?_, ?_, ?_, ?_, ?_⟩
        · intro i hiη
          exact withoutPureTerms_evalLin C (h_np i hiη)
        · intro i hip
          exact dependsOnZ_evalLin (h_db i hip) fun m hm l hCml =>
            hC_nz (p + 1) hpv m l hm hCml
        · intro k hk1 hkη
          exact dependsOnZ_evalLin (h_dr k hk1 hkη) fun m hm l hCml =>
            hC_nz (k.val + 1) hkη m l hm hCml
        · intro k hk1 hkη w
          change cplx (B'.r k) (psiMap C w) = ((2 * (w k).re : ℝ) : ℂ) + Poly.toFn (f'' k) w
          rw [h_rk k hk1 hkη (psiMap C w), hC_eq_lt (by omega) w, toFn_evalLin]
        · intro w
          change cplx (B'.r ⟨0, by have := B'.hn; exact this⟩) (psiMap C w) = _
          have h0_lt : (⟨0, B'.hn⟩ : Fin n).val < η + 1 := Nat.zero_lt_succ η
          have hj_lt : ∀ j : Fin p, (⟨j.val + 1, by omega⟩ : Fin n).val < η + 1 :=
            fun j => by have := j.isLt; dsimp; omega
          rw [h_r1 (psiMap C w), hC_eq_lt h0_lt w]
          simp_rw [fun j : Fin p => hC_eq_lt (hj_lt j) w]
          rw [toFn_evalLin]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [toFn_evalLin]
      have hB''_hyp' : W4.Thm61Hyp p η Λ B'' := hB''_hyp hnorm
      have hB''_tan : ∀ k : Fin n, 1 ≤ k.val → k.val < η →
          ∀ j : Fin n, η + 1 ≤ j.val → ∀ w : Cn n, B''.L k w j = 0 := by
        intro k hk1 hkη j hj w
        have hB''L : B''.L k = VField.pullback (psiMap C) (B'.L k) := by
          change B''.toBoundaryData.L k = (B'.toBoundaryData.pullback (psiMap C)).L k
          rw [hB''_data]
        have hLeft : ∀ y ∈ (Set.univ : Set (Cn n)), psiMap Cinv (psiMap C y) = y := fun y _ => by
          rw [← psiMap_mul, shearMatInv_mul, psiMap_one]
        have hRight : ∀ z ∈ (Set.univ : Set (Cn n)), psiMap C (psiMap Cinv z) = z := fun z _ => by
          rw [← psiMap_mul, shearMat_mul_inv, psiMap_one]
        have hpb := VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
          (differentiable_psiMap C).differentiableOn
          (differentiable_psiMap Cinv).differentiableOn
          (Set.mapsTo_univ _ _) hLeft hRight (B'.L k) j (Set.mem_univ w)
        change B''.L k w j = 0
        rw [hB''L]
        change (VField.pullback (psiMap C) (B'.L k)).coeff j w = 0
        rw [hpb]
        simp_rw [dz_psiMap_coord]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.val < η
        · have hCinv_zero : Cinv j i = 0 := by
            have hne : j ≠ i := fun heq => by omega
            change (1 : Matrix (Fin n) (Fin n) ℂ) j i -
                (if η + 1 ≤ j.val ∧ i.val = η then a j else 0) = 0
            rw [Matrix.one_apply]
            split_ifs with h1 h2
            · exact False.elim (hne h1)
            · exact False.elim (hne h1)
            · omega
            · ring
          rw [hCinv_zero, zero_mul]
        · have hBi_zero : (B'.L k).coeff i (psiMap C w) = 0 :=
            hB'_tan k hk1 hkη i (by omega) (psiMap C w)
          rw [hBi_zero, mul_zero]
      exact ⟨B'', hB''_data, hB''_hyp', hB''_tan⟩
    -- Step 3: Restricting to `ℂ^{η+1}` and applying `hCodim1` yields vanishing on `Φ (psiMap (shearMat η a) (ι ζ'))`.
    have step3 :
        ∀ (a : Fin n → ℂ) (t : ℂ) (k : Fin n),
          W4.IsActiveSystemIdx p η k →
          let ι : Cn (η + 1) → Cn n :=
            fun ζ' => Cn.mk fun j => if hj : j.val < η + 1 then ζ' ⟨j.val, hj⟩ else 0
          let ζ' : Cn (η + 1) := Cn.mk fun m => if m.val = η then t else 0
          B.r k (Φ (psiMap (shearMat η a) (ι ζ'))) = 0 := by
      intro a t k hk ι ζ'
      rcases step2 a with ⟨B'', hB''_data, hB''_hyp, hB''_tan⟩
      obtain ⟨Bflat, hBflat_r, _, hBflat_hyp⟩ := restriction hηn hB''_hyp hB''_tan
      have hConcl := hCodim1 (W4.prefixWeight (η + 1) Λ) Bflat hBflat_hyp
      have hk_lt : k.val < η := by
        rcases hk with h0 | ⟨_, hkη⟩
        · have := B.hpv; omega
        · exact hkη
      let k' : Fin (η + 1) := ⟨k.val, by omega⟩
      have hk' : W4.IsActiveSystemIdx p η k' := by
        rcases hk with h0 | ⟨hk1, hkη⟩
        · exact Or.inl h0
        · exact Or.inr ⟨hk1, hkη⟩
      have hζ'_mem : ζ' ∈ W4.tailSubspace (η + 1) η := by
        intro m hm
        change (if m.val = η then t else 0) = 0
        have hne : m.val ≠ η := Nat.ne_of_lt hm
        simp [hne]
      have hflat0 : Bflat.r k' ζ' = 0 := hConcl k' hk' ζ' hζ'_mem
      have hB''_r : B''.r k (ι ζ') = B.r k (Φ (psiMap (shearMat η a) (ι ζ'))) := by
        have h1 : B''.r k (ι ζ') = B'.r k (psiMap (shearMat η a) (ι ζ')) := by
          have hr := congrArg BoundaryData.r hB''_data
          change B''.toBoundaryData.r k (ι ζ') = _
          rw [hr]
          rfl
        have h2 : B'.r k (psiMap (shearMat η a) (ι ζ')) =
            B.r k (Φ (psiMap (shearMat η a) (ι ζ'))) := by
          have hr := congrArg BoundaryData.r hB'_data
          change B'.toBoundaryData.r k _ = _
          rw [hr]
          rfl
        exact h1.trans h2
      have h_idx : (⟨k'.val, by omega⟩ : Fin n) = k := Fin.ext rfl
      have hflat_eq : Bflat.r k' ζ' = B''.r k (ι ζ') := by
        rw [hBflat_r k' ζ', h_idx]
      rw [← hB''_r, ← hflat_eq]
      exact hflat0
    -- Step 4: Computing `ψ_a (t e_{η+1})` and using `Φ = id` on `A_{η+1}` gives `r_k(0,…,0,t,a_{η+2}t,…,a_n t) = 0`.
    have step4 :
        ∀ (a : Fin n → ℂ) (t : ℂ) (k : Fin n),
          W4.IsActiveSystemIdx p η k →
          B.r k (Cn.mk fun j => if j.val < η then 0 else if j.val = η then t else a j * t) = 0 := by
      intro a t k hk
      let ι : Cn (η + 1) → Cn n :=
        fun ζ' => Cn.mk fun j => if hj : j.val < η + 1 then ζ' ⟨j.val, hj⟩ else 0
      let ζ' : Cn (η + 1) := Cn.mk fun m => if m.val = η then t else 0
      let z_at : Cn n :=
        Cn.mk fun j => if j.val < η then 0 else if j.val = η then t else a j * t
      have hψ : psiMap (shearMat η a) (ι ζ') = z_at := by
        apply Cn.ext
        intro j
        rw [psiMap_apply]
        change (∑ m : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) j m +
            (if η + 1 ≤ j.val ∧ m.val = η then a j else 0)) * (ι ζ') m) = z_at j
        have hι_eval : ∀ m : Fin n, (ι ζ') m = if m.val = η then t else 0 := by
          intro m
          change (if hm : m.val < η + 1 then ζ' ⟨m.val, hm⟩ else 0) = _
          by_cases hm : m.val < η + 1
          · simp only [hm, ↓reduceDIte]
            rfl
          · have hne : m.val ≠ η := by omega
            simp [hm, hne]
        have hterm : ∀ m : Fin n,
            ((1 : Matrix (Fin n) (Fin n) ℂ) j m +
              (if η + 1 ≤ j.val ∧ m.val = η then a j else 0)) * (ι ζ') m =
            if m.val = η then
              (if j.val = η then t else if η + 1 ≤ j.val then a j * t else 0)
            else 0 := by
          intro m
          rw [hι_eval m, Matrix.one_apply]
          by_cases hjm : j = m
          · have hjm_val : j.val = m.val := congrArg Fin.val hjm
            split_ifs <;> first | contradiction | omega | ring
          · have hjm_val : j.val ≠ m.val := fun heq => hjm (Fin.ext heq)
            split_ifs <;> first | contradiction | omega | ring
        simp_rw [hterm]
        have hsum : (∑ m : Fin n, if m.val = η then
            (if j.val = η then t else if η + 1 ≤ j.val then a j * t else 0) else 0) =
            (if j.val = η then t else if η + 1 ≤ j.val then a j * t else 0) := by
          have hex : (⟨η, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨η, by omega⟩]
          · simp
          · intro m _ hm
            have hm' : m.val ≠ η := fun h => hm (Fin.ext h)
            simp [hm']
          · intro hmem
            exact False.elim (hmem hex)
        rw [hsum]
        change _ = (if j.val < η then 0 else if j.val = η then t else a j * t)
        split_ifs <;> first | omega | rfl
      have hΦ_fix : Φ z_at = z_at := by
        apply Cn.ext
        intro j
        change (if j.val < η then z_at j else z_at j +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < η ∧ Λ k = Λ ⟨η, by omega⟩),
              c k j * z_at k) = z_at j
        by_cases hj : j.val < η
        · simp [hj]
        · have hsum0 : ∑ k ∈ Finset.univ.filter
              (fun k : Fin n => k.val < η ∧ Λ k = Λ ⟨η, by omega⟩), c k j * z_at k = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hm_lt : m.val < η := (Finset.mem_filter.mp hm).2.1
            have hz0 : z_at m = 0 := by
              change (if m.val < η then 0 else _) = 0
              simp [hm_lt]
            rw [hz0, mul_zero]
          simp [hj, hsum0]
      have h3 := step3 a t k hk
      dsimp only at h3
      rw [hψ, hΦ_fix] at h3
      exact h3
    -- Step 5: Every `z ∈ A_{η+1}` with `z_{η+1} ≠ 0` has this form; density and continuity give `r_k = 0` on `A_{η+1}`.
    have step5 : W4.Thm62Concl p η B.toBoundaryData := by
      intro k hk z hz
      have h_nz : ∀ w ∈ W4.tailSubspace n η, w ⟨η, by omega⟩ ≠ 0 → B.r k w = 0 := by
        intro w hw hwη
        let t : ℂ := w ⟨η, by omega⟩
        let a : Fin n → ℂ := fun j => w j / t
        have hw_eq : (Cn.mk fun j => if j.val < η then 0 else if j.val = η then t else a j * t) = w := by
          apply Cn.ext
          intro j
          change (if j.val < η then 0 else if j.val = η then t else a j * t) = w j
          split_ifs with hj1 hj2
          · exact (hw j hj1).symm
          · exact congrArg w (Fin.ext hj2).symm
          · exact div_mul_cancel₀ (w j) hwη
        rw [← hw_eq]
        exact step4 a t k hk
      by_cases hzη : z ⟨η, by omega⟩ = 0
      · let seq : ℕ → Cn n := fun m =>
          z + (((m + 1 : ℕ) : ℂ)⁻¹) • Cn.e ⟨η, by omega⟩
        have hseq_zero : ∀ m : ℕ, B.r k (seq m) = 0 := by
          intro m
          have hmem : seq m ∈ W4.tailSubspace n η := by
            intro i hi
            change z i + ((m + 1 : ℕ) : ℂ)⁻¹ * (Cn.e ⟨η, by omega⟩ : Cn n) i = 0
            have hie : i ≠ ⟨η, by omega⟩ := fun heq => by
              have := congrArg Fin.val heq
              dsimp at this
              omega
            rw [Cn.e_apply]
            simp [hie, hz i hi]
          have hne : seq m ⟨η, by omega⟩ ≠ 0 := by
            change z ⟨η, by omega⟩ + ((m + 1 : ℕ) : ℂ)⁻¹ * (Cn.e ⟨η, by omega⟩ : Cn n) ⟨η, by omega⟩ ≠ 0
            rw [hzη, zero_add, Cn.e_apply]
            simp [Nat.cast_add_one_ne_zero m]
          exact h_nz (seq m) hmem hne
        have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds z) := by
          have ht_real_raw : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          have ht_real : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
            simpa [Nat.cast_add, Nat.cast_one] using ht_real_raw
          have ht_cplx_raw : Filter.Tendsto (fun m : ℕ => ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
              Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp ht_real
          have ht_cplx : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
            simpa using ht_cplx_raw
          have hsmul : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹) • (Cn.e ⟨η, by omega⟩ : Cn n))
              Filter.atTop (nhds ((0 : ℂ) • (Cn.e ⟨η, by omega⟩ : Cn n))) :=
            ht_cplx.smul tendsto_const_nhds
          have hadd := (tendsto_const_nhds (x := z)).add hsmul
          simpa [seq] using hadd
        have hcont_at : ContinuousAt (B.r k) z := by
          rcases hk with h0 | ⟨hk1, hkη⟩
          · have hk0 : k = ⟨0, B.hn⟩ := Fin.ext h0
            rw [hk0]
            exact B.r1_def.smooth.continuousOn.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ z))
          · exact (B.rk_smooth k hk1 hkη).continuousOn.continuousAt
              (isOpen_univ.mem_nhds (Set.mem_univ z))
        have hlim : Filter.Tendsto (fun m : ℕ => B.r k (seq m)) Filter.atTop (nhds (B.r k z)) :=
          hcont_at.tendsto.comp hseq_tendsto
        have hlim0 : Filter.Tendsto (fun m : ℕ => B.r k (seq m)) Filter.atTop (nhds 0) := by
          simp_rw [hseq_zero]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique hlim hlim0
      · exact h_nz z hz hzη
    exact step5
  · have hn1 : n = η + 1 := by have := h.hv; omega
    subst hn1
    exact hCodim1 Λ B h

end Catlin.C84.W3

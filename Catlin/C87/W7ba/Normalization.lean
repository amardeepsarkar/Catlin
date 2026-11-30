import Catlin.C87.W7ba.TruncatedStructure
import Catlin.C84.W2a.Kmaps

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

section Helpers

open scoped ComplexConjugate

private theorem neg_pow_supp {n p v : ℕ} {μ : Fin n → ℝ}
    {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ i j : Fin n, U i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧ μ j = μ i) :
    ∀ (m : ℕ), 1 ≤ m → ∀ i j : Fin n, ((-U) ^ m) i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val + m ≤ i.val ∧ i.val < v ∧ μ j = μ i := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro i j hij
    cases m with
    | zero =>
      rw [zero_add, pow_one] at hij
      have hij' : U i j ≠ 0 := by simpa [Matrix.neg_apply] using hij
      obtain ⟨hjp, hji, hiv, hμ⟩ := hU i j hij'
      exact ⟨hjp, by omega, hiv, hμ⟩
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have hik : ((-U) ^ (m' + 1)) i k ≠ 0 := left_ne_zero_of_mul hk
      have hkj : U k j ≠ 0 := by
        have hneg : (-U) k j ≠ 0 := right_ne_zero_of_mul hk
        simpa [Matrix.neg_apply] using hneg
      obtain ⟨hkp, hki, hiv, hμik⟩ := ih hm1 i k hik
      obtain ⟨hjp, hjk, _, hμkj⟩ := hU k j hkj
      exact ⟨hjp, by omega, hiv, hμkj.trans hμik⟩

private theorem neg_pow_n_eq_zero {n p v : ℕ} {μ : Fin n → ℝ} (hn0 : 0 < n)
    {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ i j : Fin n, U i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧ μ j = μ i) :
    (-U) ^ n = 0 := by
  ext i j
  by_contra hne
  obtain ⟨_, hle, _, _⟩ := neg_pow_supp hU n hn0 i j (by simpa using hne)
  omega

private theorem mat_inv_left_right {n p v : ℕ} {μ : Fin n → ℝ} (hn0 : 0 < n)
    {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ i j : Fin n, U i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧ μ j = μ i) :
    let ΦMat : Matrix (Fin n) (Fin n) ℂ := 1 + ∑ m ∈ Finset.Ico 1 n, (-U) ^ m
    ΦMat * (1 + U) = 1 ∧ (1 + U) * ΦMat = 1 := by
  intro ΦMat
  have hnil : (-U) ^ n = 0 := neg_pow_n_eq_zero hn0 hU
  have hΦ_range : ΦMat = ∑ m ∈ Finset.range n, (-U) ^ m := by
    dsimp only [ΦMat]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn0, pow_zero]
  have h1U : (1 : Matrix (Fin n) (Fin n) ℂ) + U = 1 - (-U) := by rw [sub_neg_eq_add]
  constructor
  · rw [hΦ_range, h1U, mul_sub, mul_one, Finset.sum_mul]
    have hpow : ∑ m ∈ Finset.range n, (-U) ^ m * (-U) =
        ∑ m ∈ Finset.range n, (-U) ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ => (pow_succ (-U) m).symm
    rw [hpow, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun m => (-U) ^ m) n,
      pow_zero, hnil, sub_zero]
  · rw [hΦ_range, h1U, sub_mul, one_mul, Finset.mul_sum]
    have hpow : ∑ m ∈ Finset.range n, (-U) * (-U) ^ m =
        ∑ m ∈ Finset.range n, (-U) ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ => (pow_succ' (-U) m).symm
    rw [hpow, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun m => (-U) ^ m) n,
      pow_zero, hnil, sub_zero]

private theorem phiMat_supp {n p v : ℕ} {μ : Fin n → ℝ}
    {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ i j : Fin n, U i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧ μ j = μ i) :
    let ΦMat : Matrix (Fin n) (Fin n) ℂ := 1 + ∑ m ∈ Finset.Ico 1 n, (-U) ^ m
    (∀ i j : Fin n, ΦMat i j ≠ 0 → μ j = μ i) ∧
    (∀ i j : Fin n, p + 1 ≤ i.val → ΦMat i j ≠ 0 → p + 1 ≤ j.val) ∧
    (∀ i j : Fin n, (i.val ≤ p ∨ v ≤ i.val) →
      ΦMat i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j ∧
      (1 + U) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
  intro ΦMat
  have hsum_supp : ∀ i j : Fin n,
      (∑ m ∈ Finset.Ico 1 n, ((-U) ^ m) i j) ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧ μ j = μ i := by
    intro i j hne
    obtain ⟨m, hm, hme⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    obtain ⟨hjp, hji, hiv, hμ⟩ := neg_pow_supp hU m hm1 i j hme
    exact ⟨hjp, by omega, hiv, hμ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [ΦMat] at hij
    rw [Matrix.add_apply, Matrix.sum_apply] at hij
    by_cases h1 : (1 : Matrix (Fin n) (Fin n) ℂ) i j = 0
    · rw [h1, zero_add] at hij
      exact (hsum_supp i j hij).2.2.2
    · have heq : i = j := by
        by_contra hne
        exact h1 (Matrix.one_apply_ne hne)
      subst heq
      rfl
  · intro i j hip hij
    dsimp only [ΦMat] at hij
    rw [Matrix.add_apply, Matrix.sum_apply] at hij
    by_cases h1 : (1 : Matrix (Fin n) (Fin n) ℂ) i j = 0
    · rw [h1, zero_add] at hij
      exact (hsum_supp i j hij).1
    · have heq : i = j := by
        by_contra hne
        exact h1 (Matrix.one_apply_ne hne)
      subst heq
      exact hip
  · intro i j hi
    have hU0 : U i j = 0 := by
      by_contra hne
      obtain ⟨hjp, hji, hiv, _⟩ := hU i j hne
      rcases hi with hip | hiv' <;> omega
    have hS0 : (∑ m ∈ Finset.Ico 1 n, ((-U) ^ m) i j) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      by_contra hne
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      obtain ⟨hjp, hji, hiv, _⟩ := neg_pow_supp hU m hm1 i j hne
      rcases hi with hip | hiv' <;> omega
    constructor
    · dsimp only [ΦMat]
      rw [Matrix.add_apply, Matrix.sum_apply, hS0, add_zero]
    · simp [hU0]

private theorem isBiholomorphOn_psiMap_univ {n : ℕ}
    {M Minv : Matrix (Fin n) (Fin n) ℂ}
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    IsBiholomorphOn (psiMap M) Set.univ Set.univ := by
  refine ⟨isOpen_univ, isOpen_univ, (differentiable_psiMap M).differentiableOn,
    Set.mapsTo_univ _ _, psiMap Minv, (differentiable_psiMap Minv).differentiableOn,
    Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro w _
    rw [← psiMap_mul, h2, psiMap_one]
  · intro z _
    rw [← psiMap_mul, h1, psiMap_one]

private theorem dz_psiMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (k j : Fin n) (z : Cn n) :
    dz j (fun w => psiMap A w k) z = A k j := by
  have hdiff : ∀ m ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun w : Cn n => A k m * w m) z := fun m _ =>
    ((EuclideanSpace.proj m : Cn n →L[ℂ] ℂ).differentiableAt.restrictScalars ℝ).const_mul (A k m)
  change dz j (fun w : Cn n => ∑ m : Fin n, A k m * w m) z = A k j
  rw [dz_finset_sum Finset.univ hdiff j]
  simp [dz_const_mul, dz_coord]

private noncomputable def linCoordPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    Poly (Fin n) :=
  ∑ j : Fin n, A i j • (Poly.z j : Poly (Fin n))

private noncomputable def substMatPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (P : Poly (Fin n)) : Poly (Fin n) :=
  MvPolynomial.aeval
    (Sum.elim (linCoordPoly A) (fun i => Poly.conjPoly (linCoordPoly A i))) P

private theorem toFn_linCoordPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) (z : Cn n) :
    Poly.toFn (linCoordPoly A i) z = psiMap A z i := by
  unfold linCoordPoly Poly.toFn Poly.zeval
  rw [map_sum]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, Poly.z, MvPolynomial.eval_X,
    Sum.elim_inl, psiMap_apply]

private theorem toFn_substMatPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (P : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (substMatPoly A P) z = Poly.toFn P (psiMap A z) := by
  unfold substMatPoly
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp [Poly.toFn]
  | add p q hp hq =>
    rw [map_add]
    change Poly.zeval (MvPolynomial.aeval _ p + MvPolynomial.aeval _ q) (fun j => z j) =
      Poly.zeval (p + q) (fun j => psiMap A z j)
    rw [Poly.zeval_add, Poly.zeval_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p s ih =>
    rw [map_mul]
    change Poly.zeval (MvPolynomial.aeval _ p * MvPolynomial.aeval _ (MvPolynomial.X s))
        (fun j => z j) =
      Poly.zeval (p * MvPolynomial.X s) (fun j => psiMap A z j)
    rw [Poly.zeval_mul, Poly.zeval_mul]
    have hleft : Poly.zeval (MvPolynomial.aeval
        (Sum.elim (linCoordPoly A) fun i => Poly.conjPoly (linCoordPoly A i)) p) (fun j => z j) =
        Poly.zeval p (fun j => psiMap A z j) := ih
    rw [hleft, MvPolynomial.aeval_X]
    congr 1
    cases s with
    | inl i =>
      rw [Sum.elim_inl, ← Poly.z, Poly.zeval_z]
      exact toFn_linCoordPoly A i z
    | inr i =>
      rw [Sum.elim_inr, ← Poly.zbar, Poly.zeval_zbar]
      change Poly.toFn (Poly.conjPoly (linCoordPoly A i)) z = conj (psiMap A z i)
      rw [Poly.toFn_conjPoly, toFn_linCoordPoly]

private theorem linCoordPoly_mem_Hclass {n : ℕ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j : Fin n, A i j ≠ 0 → μ j = μ i) (i : Fin n) :
    linCoordPoly A i ∈ C84.Hclass μ (μ i) := by
  unfold linCoordPoly
  have hsum : ∀ s : Finset (Fin n),
      (∑ j ∈ s, A i j • (Poly.z j : Poly (Fin n))) ∈ C84.Hclass μ (μ i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact C84.zero_mem_Hclass μ (μ i)
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine C84.Hclass.add ?_ ih
      by_cases h0 : A i j = 0
      · rw [h0, zero_smul]
        exact C84.zero_mem_Hclass μ (μ i)
      · rw [← hA i j h0]
        refine C84.Hclass.smul (A i j) ?_
        simpa [C84.Hclass, Poly.IsHomog, Poly.z] using
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl j))
  exact hsum Finset.univ

private theorem substMatPoly_mem_Hclass {n : ℕ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j : Fin n, A i j ≠ 0 → μ j = μ i)
    {s : ℝ} {P : Poly (Fin n)} (hP : P ∈ C84.Hclass μ s) :
    substMatPoly A P ∈ C84.Hclass μ s := by
  let fsub : Fin n ⊕ Fin n → Poly (Fin n) :=
    Sum.elim (linCoordPoly A) (fun i => Poly.conjPoly (linCoordPoly A i))
  have hvar : ∀ x : Fin n ⊕ Fin n,
      MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) (fsub x) ((Sum.elim μ μ) x) := by
    intro x
    cases x with
    | inl i => exact linCoordPoly_mem_Hclass hA i
    | inr i => exact Poly.IsHomog.conjPoly (linCoordPoly_mem_Hclass hA i)
  change MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) (MvPolynomial.aeval fsub P) s
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum P.support _ s fun d hd => ?_
  have hd_wt : Finsupp.weight (Sum.elim μ μ) d = s :=
    hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod : MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ)
      (∏ x ∈ d.support, fsub x ^ d x) (∑ x ∈ d.support, d x • (Sum.elim μ μ) x) :=
    MvPolynomial.IsWeightedHomogeneous.prod d.support
      (fun x => fsub x ^ d x) (fun x => d x • (Sum.elim μ μ) x)
      fun x _ => (hvar x).pow (d x)
  have hsum_eq : (∑ x ∈ d.support, d x • (Sum.elim μ μ) x) = s := by
    rw [← hd_wt]
    rfl
  rw [hsum_eq] at hprod
  exact hprod.C_mul (P.coeff d)

private def HasVarIn {n : ℕ} (K : Set (Fin n ⊕ Fin n)) (p : Poly (Fin n)) : Prop :=
  ∀ e ∈ p.support, ∃ s ∈ K, e s ≠ 0

private theorem hasVarIn_zero {n : ℕ} (K : Set (Fin n ⊕ Fin n)) :
    HasVarIn K (0 : Poly (Fin n)) := by
  intro e he
  simp at he

private theorem HasVarIn.add {n : ℕ} {K : Set (Fin n ⊕ Fin n)} {p q : Poly (Fin n)}
    (hp : HasVarIn K p) (hq : HasVarIn K q) : HasVarIn K (p + q) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hp e h1
  · exact hq e h2

private theorem HasVarIn.smul {n : ℕ} {K : Set (Fin n ⊕ Fin n)} (c : ℂ) {p : Poly (Fin n)}
    (hp : HasVarIn K p) : HasVarIn K (c • p) := by
  intro e he
  have hne : p.coeff e ≠ 0 :=
    right_ne_zero_of_mul (by simpa [MvPolynomial.coeff_smul] using MvPolynomial.mem_support_iff.mp he)
  exact hp e (MvPolynomial.mem_support_iff.mpr hne)

private theorem HasVarIn.mul_left {n : ℕ} {K : Set (Fin n ⊕ Fin n)} {p : Poly (Fin n)}
    (hp : HasVarIn K p) (q : Poly (Fin n)) : HasVarIn K (p * q) := by
  intro e he
  obtain ⟨e₁, he₁, e₂, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  obtain ⟨s, hsK, hs⟩ := hp e₁ he₁
  exact ⟨s, hsK, by simp [hs]⟩

private theorem HasVarIn.mul_right {n : ℕ} {K : Set (Fin n ⊕ Fin n)} (p : Poly (Fin n))
    {q : Poly (Fin n)} (hq : HasVarIn K q) : HasVarIn K (p * q) := by
  rw [mul_comm]
  exact hq.mul_left p

private theorem HasVarIn.pow {n : ℕ} {K : Set (Fin n ⊕ Fin n)} {p : Poly (Fin n)}
    (hp : HasVarIn K p) {k : ℕ} (hk : k ≠ 0) : HasVarIn K (p ^ k) := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    rw [pow_succ']
    exact hp.mul_left _

private theorem hasVarIn_prod {n : ℕ} {ι : Type*} [DecidableEq ι]
    {K : Set (Fin n ⊕ Fin n)} {S : Finset ι} {f : ι → Poly (Fin n)}
    {a : ι} (ha : a ∈ S) (hfa : HasVarIn K (f a)) :
    HasVarIn K (∏ s ∈ S, f s) := by
  rw [← Finset.mul_prod_erase S f ha]
  exact hfa.mul_left _

private theorem hasVarIn_z {n : ℕ} (j : Fin n) :
    HasVarIn (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) (Poly.z j) := by
  intro e he
  have h1 : e = Finsupp.single (Sum.inl j) 1 := by
    have hcoeff : (Poly.z j : Poly (Fin n)).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [Poly.z, MvPolynomial.coeff_X] at hcoeff
    by_contra hne
    have hne' : ¬ (Finsupp.single (Sum.inl j) 1 = e) := fun h => hne h.symm
    simp [hne'] at hcoeff
  refine ⟨Sum.inl j, ⟨j, rfl⟩, ?_⟩
  rw [h1, Finsupp.single_eq_same]
  norm_num

private theorem hasVarIn_zbar {n : ℕ} (j : Fin n) :
    HasVarIn (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n)) (Poly.zbar j) := by
  intro e he
  have h1 : e = Finsupp.single (Sum.inr j) 1 := by
    have hcoeff : (Poly.zbar j : Poly (Fin n)).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [Poly.zbar, MvPolynomial.coeff_X] at hcoeff
    by_contra hne
    have hne' : ¬ (Finsupp.single (Sum.inr j) 1 = e) := fun h => hne h.symm
    simp [hne'] at hcoeff
  refine ⟨Sum.inr j, ⟨j, rfl⟩, ?_⟩
  rw [h1, Finsupp.single_eq_same]
  norm_num

private theorem hasVarIn_linCoordPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    HasVarIn (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) (linCoordPoly A i) := by
  unfold linCoordPoly
  have hsum : ∀ s : Finset (Fin n),
      HasVarIn (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n))
        (∑ j ∈ s, A i j • (Poly.z j : Poly (Fin n))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hasVarIn_zero _
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hasVarIn_z j).smul (A i j) |>.add ih
  exact hsum Finset.univ

private theorem conjPoly_sum {ι κ : Type*} (s : Finset κ) (f : κ → Poly ι) :
    Poly.conjPoly (∑ x ∈ s, f x) = ∑ x ∈ s, Poly.conjPoly (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.conjPoly]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Poly.conjPoly_add, ih]

private theorem hasVarIn_conj_linCoordPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    HasVarIn (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n))
      (Poly.conjPoly (linCoordPoly A i)) := by
  have heq : Poly.conjPoly (linCoordPoly A i) =
      ∑ j : Fin n, conj (A i j) • (Poly.zbar j : Poly (Fin n)) := by
    unfold linCoordPoly
    rw [conjPoly_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, Poly.conjPoly_mul, Poly.conjPoly_C, Poly.conjPoly_z,
      MvPolynomial.smul_eq_C_mul]
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      HasVarIn (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n))
        (∑ j ∈ s, conj (A i j) • (Poly.zbar j : Poly (Fin n))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hasVarIn_zero _
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hasVarIn_zbar j).smul (conj (A i j)) |>.add ih
  exact hsum Finset.univ

private theorem substMatPoly_withoutPureTerms {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {P : Poly (Fin n)} (hP : C84.W2.WithoutPureTerms P) :
    C84.W2.WithoutPureTerms (substMatPoly A P) := by
  let fsub : Fin n ⊕ Fin n → Poly (Fin n) :=
    Sum.elim (linCoordPoly A) (fun i => Poly.conjPoly (linCoordPoly A i))
  change C84.W2.WithoutPureTerms (MvPolynomial.aeval fsub P)
  rw [P.as_sum, map_sum]
  have hsum : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, d ∈ P.support) →
      C84.W2.WithoutPureTerms
        (∑ d ∈ s, MvPolynomial.aeval fsub (MvPolynomial.monomial d (P.coeff d))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact C84.W2.withoutPureTerms_zero
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine C84.W2.WithoutPureTerms.add ?_
        (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
      have hd_mem : d ∈ P.support := hs d (Finset.mem_insert_self d s)
      let α : Fin n → ℕ := fun i => d (Sum.inl i)
      let β : Fin n → ℕ := fun i => d (Sum.inr i)
      have hc : Poly.zcoeff P α β ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd_mem
      by_cases hab : α = 0 ∧ β = 0
      · obtain ⟨hα, hβ⟩ := hab
        have hd0 : d = 0 := by
          ext x
          cases x with
          | inl i => exact congrFun hα i
          | inr i => exact congrFun hβ i
        rw [hd0, ← MvPolynomial.C_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        exact C84.W2.withoutPureTerms_C (P.coeff 0)
      · have hnp := (C84.W2.withoutPureTerms_iff P).mp hP α β hc
        have hα : α ≠ 0 := fun h => hab ⟨h, hnp.2 h⟩
        have hβ : β ≠ 0 := fun h => hab ⟨hnp.1 h, h⟩
        obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hα
        obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hβ
        have hs₁ : Sum.inl i₁ ∈ d.support := Finsupp.mem_support_iff.mpr hi₁
        have hs₂ : Sum.inr i₂ ∈ d.support := Finsupp.mem_support_iff.mpr hi₂
        have hQeq : MvPolynomial.aeval fsub (MvPolynomial.monomial d (P.coeff d)) =
            MvPolynomial.C (P.coeff d) * ∏ x ∈ d.support, fsub x ^ d x := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        rw [hQeq]
        have hHz : HasVarIn (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n))
            (MvPolynomial.C (P.coeff d) * ∏ x ∈ d.support, fsub x ^ d x) :=
          HasVarIn.mul_right _ (hasVarIn_prod hs₁ ((hasVarIn_linCoordPoly A i₁).pow hi₁))
        have hHbar : HasVarIn (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n))
            (MvPolynomial.C (P.coeff d) * ∏ x ∈ d.support, fsub x ^ d x) :=
          HasVarIn.mul_right _ (hasVarIn_prod hs₂ ((hasVarIn_conj_linCoordPoly A i₂).pow hi₂))
        intro α' β' hc'
        have he_mem : Poly.biIdx α' β' ∈
            (MvPolynomial.C (P.coeff d) * ∏ x ∈ d.support, fsub x ^ d x).support :=
          MvPolynomial.mem_support_iff.mpr hc'
        obtain ⟨_, ⟨j₁, rfl⟩, hj₁⟩ := hHz _ he_mem
        obtain ⟨_, ⟨j₂, rfl⟩, hj₂⟩ := hHbar _ he_mem
        have hα' : α' ≠ 0 := fun h => hj₁ (by simpa [Poly.biIdx_inl] using congrFun h j₁)
        have hβ' : β' ≠ 0 := fun h => hj₂ (by simpa [Poly.biIdx_inr] using congrFun h j₂)
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hβ' h1
        · exact hα' h1
  exact hsum P.support fun _ h => h

private theorem dependsOnZ_conjPoly {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : C84.W2.DependsOnZ S p) : C84.W2.DependsOnZ S (Poly.conjPoly p) := by
  intro α β hc i hi
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff p β α ≠ 0 := fun h => hc (by rw [h, map_zero])
  have h := hp β α hc' i hi
  exact ⟨h.2, h.1⟩

private theorem withoutPureTerms_conjPoly {n : ℕ} {p : Poly (Fin n)}
    (hp : C84.W2.WithoutPureTerms p) : C84.W2.WithoutPureTerms (Poly.conjPoly p) := by
  intro α β hc
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff p β α ≠ 0 := fun h => hc (by rw [h, map_zero])
  have hnp := (C84.W2.withoutPureTerms_iff p).mp hp β α hc'
  rintro (⟨rfl, hα⟩ | ⟨rfl, hβ⟩)
  · exact hα (hnp.2 rfl)
  · exact hβ (hnp.1 rfl)

private theorem dependsOnZ_smul {n : ℕ} {S : Set (Fin n)} (c : ℂ) {p : Poly (Fin n)}
    (hp : C84.W2.DependsOnZ S p) : C84.W2.DependsOnZ S (c • p) := by
  intro α β hc i hi
  rw [Poly.zcoeff_smul] at hc
  exact hp α β (right_ne_zero_of_mul hc) i hi

private theorem dependsOnZ_mul {n : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n)}
    (hp : C84.W2.DependsOnZ S p) (hq : C84.W2.DependsOnZ S q) :
    C84.W2.DependsOnZ S (p * q) := by
  intro α β hc i hi
  have hmem : Poly.biIdx α β ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hc
  obtain ⟨d₁, hd₁, d₂, hd₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hmem)
  have h1 := hp (fun k => d₁ (Sum.inl k)) (fun k => d₁ (Sum.inr k))
    (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact MvPolynomial.mem_support_iff.mp hd₁) i hi
  have h2 := hq (fun k => d₂ (Sum.inl k)) (fun k => d₂ (Sum.inr k))
    (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact MvPolynomial.mem_support_iff.mp hd₂) i hi
  have hinl : α i = d₁ (Sum.inl i) + d₂ (Sum.inl i) := by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inl i)) hadd
    simpa [Poly.biIdx_inl] using this.symm
  have hinr : β i = d₁ (Sum.inr i) + d₂ (Sum.inr i) := by
    have := congrArg (fun d : (Fin n ⊕ Fin n) →₀ ℕ => d (Sum.inr i)) hadd
    simpa [Poly.biIdx_inr] using this.symm
  exact ⟨by omega, by omega⟩

private theorem dependsOnZ_pow {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : C84.W2.DependsOnZ S p) (k : ℕ) : C84.W2.DependsOnZ S (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact C84.W2.dependsOnZ_C S 1
  | succ k ih =>
    rw [pow_succ]
    exact dependsOnZ_mul ih hp

private theorem dependsOnZ_z {n : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∈ S) :
    C84.W2.DependsOnZ S (Poly.z j) := by
  intro α β hc i hi
  have hcoeff : (Poly.z j : Poly (Fin n)).coeff (Poly.biIdx α β) ≠ 0 := hc
  rw [Poly.z, MvPolynomial.coeff_X] at hcoeff
  have hbi : Finsupp.single (Sum.inl j) 1 = Poly.biIdx α β := by
    by_contra hne
    simp [hne] at hcoeff
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  constructor
  · have := congrArg (fun d => d (Sum.inl i)) hbi
    simpa [Poly.biIdx_inl, Finsupp.single_apply, hne] using this.symm
  · have := congrArg (fun d => d (Sum.inr i)) hbi
    simpa [Poly.biIdx_inr] using this.symm

private theorem substMatPoly_dependsOnZ {n : ℕ} {S S' : Set (Fin n)}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i ∈ S, ∀ j : Fin n, A i j ≠ 0 → j ∈ S')
    {P : Poly (Fin n)} (hP : C84.W2.DependsOnZ S P) :
    C84.W2.DependsOnZ S' (substMatPoly A P) := by
  have hlin : ∀ i ∈ S, C84.W2.DependsOnZ S' (linCoordPoly A i) := by
    intro i hi
    unfold linCoordPoly
    have hsum : ∀ s : Finset (Fin n),
        C84.W2.DependsOnZ S' (∑ j ∈ s, A i j • (Poly.z j : Poly (Fin n))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact C84.W2.dependsOnZ_zero S'
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        refine C84.W2.DependsOnZ.add ?_ ih
        by_cases h0 : A i j = 0
        · rw [h0, zero_smul]
          exact C84.W2.dependsOnZ_zero S'
        · exact dependsOnZ_smul (A i j) (dependsOnZ_z (hA i hi j h0))
    exact hsum Finset.univ
  let fsub : Fin n ⊕ Fin n → Poly (Fin n) :=
    Sum.elim (linCoordPoly A) (fun i => Poly.conjPoly (linCoordPoly A i))
  change C84.W2.DependsOnZ S' (MvPolynomial.aeval fsub P)
  rw [P.as_sum, map_sum]
  have hsum : ∀ s : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ s, d ∈ P.support) →
      C84.W2.DependsOnZ S'
        (∑ d ∈ s, MvPolynomial.aeval fsub (MvPolynomial.monomial d (P.coeff d))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact C84.W2.dependsOnZ_zero S'
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine C84.W2.DependsOnZ.add ?_
        (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
      have hd_mem : d ∈ P.support := hs d (Finset.mem_insert_self d s)
      have hc : Poly.zcoeff P (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
        rw [Poly.zcoeff, Poly.biIdx_surj d]
        exact MvPolynomial.mem_support_iff.mp hd_mem
      have hd_in : ∀ x ∈ d.support, C84.W2.DependsOnZ S' (fsub x) := by
        intro x hx
        have hdx : d x ≠ 0 := Finsupp.mem_support_iff.mp hx
        cases x with
        | inl i =>
          have hiS : i ∈ S := by
            by_contra hi
            exact hdx (hP _ _ hc i hi).1
          exact hlin i hiS
        | inr i =>
          have hiS : i ∈ S := by
            by_contra hi
            exact hdx (hP _ _ hc i hi).2
          exact dependsOnZ_conjPoly (hlin i hiS)
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hprod : ∀ t : Finset (Fin n ⊕ Fin n), (∀ x ∈ t, x ∈ d.support) →
          C84.W2.DependsOnZ S' (∏ x ∈ t, fsub x ^ d x) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty]
          exact C84.W2.dependsOnZ_C S' 1
        | insert x t hx iht =>
          rw [Finset.prod_insert hx]
          exact dependsOnZ_mul
            (dependsOnZ_pow (hd_in x (ht x (Finset.mem_insert_self x t))) (d x))
            (iht fun y hy => ht y (Finset.mem_insert_of_mem hy))
      exact dependsOnZ_mul (C84.W2.dependsOnZ_C S' (P.coeff d))
        (hprod d.support fun _ h => h)
  exact hsum P.support fun _ h => h

private theorem sum_range_levi {n p : ℕ} (hp : p < n) (g : Fin n → ℝ) :
    (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then g j else 0) =
      ∑ j : Fin p, g ⟨j.val + 1, by omega⟩ := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (j : Fin p) _ => (⟨j.val + 1, by omega⟩ : Fin n))
    (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun j₁ _ j₂ _ h => by ext; simpa using congrArg Fin.val h)
    (fun k hk => by
      have hk' := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩)
    (fun _ _ => rfl)).symm

end Helpers

/-- [c87:aux:W7b-normalization] Explicit weight-preserving linear normalization `Φ' = (I + U)⁻¹` fixing coordinates `{1, …, p + 1} ∪ {v + 1, …, n}` and bringing the truncated limit system `ℬ*` into Catlin 1984 normal form `(5.1)`–`(5.2)` with `L̃'_θ(0) = ∑_{s > v} θ_s ∂_s`. -/
theorem normalization {n T v p : ℕ} (hpv : p + 1 ≤ v) (hvn : v < n)
    {Λ_ext : _root_.List ℝ} (hΛ_len : Λ_ext.length = v + 1) (hΛ_mem : Λ_ext ∈ GammaPrime n 1 T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hlam_ge3 : 3 ≤ Λ_ext[v]'(by rw [hΛ_len]; exact Nat.lt_succ_self v))
    {S_sys : Fin n → Cn n → ℝ} {L_sys : Fin n → VField n}
    {w_sys : Fin n → C84.Word n} {useIm_sys : Fin n → Bool}
    (hS1_smooth : ContDiffOn ℝ ∞ (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩) (unitPolydisc n))
    (hSi_smooth : ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
      ContDiffOn ℝ ∞ (S_sys i) (unitPolydisc n))
    (hL_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      ContDiffOn ℝ ∞ (L_sys j) (unitPolydisc n))
    (hS2_zero : S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ 0 = 0)
    (hS2_R1 : ∃ R₁ : Cn n → ℝ,
      ContDiffOn ℝ ∞ R₁ (unitPolydisc n) ∧
      R₁ 0 = 0 ∧
      fderiv ℝ R₁ 0 = 0 ∧
      (∀ w ∈ unitPolydisc n,
        S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩ w =
          2 * (w ⟨0, Nat.zero_lt_of_lt hvn⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) + R₁ w) ∧
      (∀ α : Fin n → ℕ, α ⟨0, Nat.zero_lt_of_lt hvn⟩ = 0 →
        1 ≤ midxAbs α → midxAbs α ≤ T → wirt α 0 (cplx R₁) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
        midxAbs α ≤ T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁)) 0 = 0))
    (hS3_Rk : ∃ Rk : Fin n → Cn n → ℝ,
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ContDiffOn ℝ ∞ (Rk i) (unitPolydisc n)) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → ∀ w ∈ unitPolydisc n,
        S_sys i w = 2 * (w i).re + Rk i w) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ T →
          (∀ m : Fin n, m ≤ i → α m = 0) → wirt α 0 (cplx (Rk i)) 0 = 0) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v → dz i (cplx (Rk i)) 0 = 0))
    (hS5_tang : ∀ (i k : Fin n), 1 ≤ i.val → i.val < v →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)) → k < i →
      ∀ w ∈ unitPolydisc n, (L_sys i).apply (cplx (S_sys k)) w = 0)
    (hS5_orth : ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < v → i ≠ j →
      ∀ w ∈ unitPolydisc n,
        CVField.ddbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (CVField.ofHol (L_sys i)) (CVField.ofBar (L_sys j)) w = 0)
    (hS6_len : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 3 ≤ (w_sys k).length)
    (hS6_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      (w_sys k).IsRangeWord (p + 1) k.val)
    (hS6_beta : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w_sys k).IsOrdered)
    (hS6_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w_sys k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w_sys k).countIdx μ : ℝ) / Λ_ext.getD μ.val 0 else 0) = 1)
    (hS6_xii : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ unitPolydisc n,
      S_sys k z = C84.realPartChoice (useIm_sys k)
        (C84.evalListDdbar (cplx (S_sys ⟨0, Nat.zero_lt_of_lt hvn⟩))
          (C84.Word.realize L_sys (w_sys k).tail) z))
    (hS8_s : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      cplx (S_sys i) ∈ aclassList n Λ_ext (listRecip n Λ_ext i))
    (hS8_b : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      L_sys j ∈ vclass10List n Λ_ext (listRecip n Λ_ext j)) :
    let Λ_c84 : C84.Weight n := c84WeightOfGammaPrime hΛ_mem
    let D_lim : C84.BoundaryData n :=
      { r := S_sys
        L := L_sys
        c := tildeLambdaVec n Λ_ext
        w := w_sys
        useIm := useIm_sys }
    let U_mat : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j =>
        if p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧
            tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i then
          dz j (cplx (S_sys i)) 0
        else 0
    let Φ'Mat : Matrix (Fin n) (Fin n) ℂ :=
      1 + ∑ m ∈ Finset.Ico 1 n, (-U_mat) ^ m
    let Φ' : Cn n → Cn n := fun ζ => Cn.mk (Φ'Mat.mulVec fun k => ζ k)
    let Φ'Inv : Cn n → Cn n :=
      fun w => Cn.mk (((1 : Matrix (Fin n) (Fin n) ℂ) + U_mat).mulVec fun k => w k)
    Φ'Mat * (1 + U_mat) = 1 ∧
    (1 + U_mat) * Φ'Mat = 1 ∧
    IsBiholomorphOn Φ' Set.univ Set.univ ∧
    Function.LeftInverse Φ'Inv Φ' ∧
    Function.RightInverse Φ'Inv Φ' ∧
    Φ' 0 = 0 ∧
    Φ' ∈ Λ_c84.kmaps ∧
    (∀ (ζ : Cn n) (i : Fin n), (i.val ≤ p ∨ v ≤ i.val) →
      Φ' ζ i = ζ i ∧ Φ'Inv ζ i = ζ i) ∧
    (∀ (s : ℝ) {f : Cn n → ℂ},
      f ∈ C84.HclassFn (listRecip n Λ_ext) s →
      (f ∘ Φ') ∈ C84.HclassFn (listRecip n Λ_ext) s) ∧
    C84.Normalized p v ((C84.truncation Λ_c84 D_lim).pullback Φ') ∧
    (∀ (θ : Cn n) (L_star_θ : VField n),
      (∀ k : Fin n, L_star_θ.coeff k 0 = if v ≤ k.val then θ k else 0) →
      ∀ k : Fin n, (VField.pullback Φ' L_star_θ).coeff k 0 = if v ≤ k.val then θ k else 0) := by
  classical
  intro Λ_c84 D_lim U_mat Φ'Mat Φ' Φ'Inv
  have hU_supp : ∀ i j : Fin n, U_mat i j ≠ 0 →
      p + 1 ≤ j.val ∧ j.val < i.val ∧ i.val < v ∧
        tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext i := by
    intro i j hij
    dsimp only [U_mat] at hij
    rw [Matrix.of_apply] at hij
    split_ifs at hij with hcond
    · exact hcond
    · exact False.elim (hij rfl)
  have hInv := mat_inv_left_right (by omega : 0 < n) hU_supp
  have h1 : Φ'Mat * (1 + U_mat) = 1 := hInv.1
  have h2 : (1 + U_mat) * Φ'Mat = 1 := hInv.2
  have hΦ'_eq : Φ' = psiMap Φ'Mat := by
    funext ζ
    apply Cn.ext
    intro i
    rfl
  have hΦ'Inv_eq : Φ'Inv = psiMap (1 + U_mat) := by
    funext w
    apply Cn.ext
    intro i
    rfl
  have h3 : IsBiholomorphOn Φ' Set.univ Set.univ := by
    rw [hΦ'_eq]
    exact isBiholomorphOn_psiMap_univ h1 h2
  have h4 : Function.LeftInverse Φ'Inv Φ' := by
    intro ζ
    rw [hΦ'_eq, hΦ'Inv_eq, ← psiMap_mul, h2, psiMap_one]
  have h5 : Function.RightInverse Φ'Inv Φ' := by
    intro w
    rw [hΦ'_eq, hΦ'Inv_eq, ← psiMap_mul, h1, psiMap_one]
  have h6 : Φ' 0 = 0 := by
    rw [hΦ'_eq]
    apply Cn.ext
    intro i
    simp [psiMap_apply]
  have hSupp := phiMat_supp hU_supp
  have hne_nil : Λ_ext ≠ [] := ne_nil_of_mem_GammaPrime hΛ_mem
  have hΦMat_recip : ∀ i j : Fin n, listRecip n Λ_ext j ≠ listRecip n Λ_ext i →
      Φ'Mat i j = 0 := by
    intro i j hne
    by_contra h0
    apply hne
    have hlam := hSupp.1 i j h0
    rw [← inv_tildeLambdaVec_eq_listRecip hne_nil j,
      ← inv_tildeLambdaVec_eq_listRecip hne_nil i, hlam]
  have h7 : Φ' ∈ Λ_c84.kmaps := by
    change Φ' ∈ C84.Kmaps Λ_c84.recip
    have hrec : Λ_c84.recip = listRecip n Λ_ext := c84WeightOfGammaPrime_recip hΛ_mem
    rw [hrec, hΦ'_eq]
    refine C84.psiMap_mem_Kmaps ⟨⟨Φ'Mat, 1 + U_mat, h1, h2⟩, rfl⟩ hΦMat_recip
  have h8 : ∀ (ζ : Cn n) (i : Fin n), (i.val ≤ p ∨ v ≤ i.val) →
      Φ' ζ i = ζ i ∧ Φ'Inv ζ i = ζ i := by
    intro ζ i hi
    rw [hΦ'_eq, hΦ'Inv_eq, psiMap_apply, psiMap_apply]
    constructor
    · calc ∑ j : Fin n, Φ'Mat i j * ζ j
          = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) i j * ζ j :=
            Finset.sum_congr rfl fun j _ => by
              have hfix : Φ'Mat i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := (hSupp.2.2 i j hi).1
              rw [hfix]
        _ = ζ i := by simp [Matrix.one_apply]
    · calc ∑ j : Fin n, (1 + U_mat) i j * ζ j
          = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) i j * ζ j :=
            Finset.sum_congr rfl fun j _ => by
              have hfix : (1 + U_mat) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
                (hSupp.2.2 i j hi).2
              rw [hfix]
        _ = ζ i := by simp [Matrix.one_apply]
  have hΦMat_recip_eq : ∀ i j : Fin n, Φ'Mat i j ≠ 0 →
      listRecip n Λ_ext j = listRecip n Λ_ext i := by
    intro i j h0
    by_contra hne
    exact h0 (hΦMat_recip i j hne)
  have h9 : ∀ (s : ℝ) {f : Cn n → ℂ},
      f ∈ C84.HclassFn (listRecip n Λ_ext) s →
      (f ∘ Φ') ∈ C84.HclassFn (listRecip n Λ_ext) s := by
    intro s f hf
    obtain ⟨P, hP, hfp⟩ := hf
    subst hfp
    refine ⟨substMatPoly Φ'Mat P, substMatPoly_mem_Hclass hΦMat_recip_eq hP, ?_⟩
    funext ζ
    simp only [Function.comp_apply, hΦ'_eq]
    exact (toFn_substMatPoly Φ'Mat P ζ).symm
  have hTS := truncatedStructure hpv hvn hΛ_len hΛ_mem hΛ_two hlam_ge3
    hS1_smooth hSi_smooth hL_smooth hS2_zero hS2_R1 hS3_Rk
    hS5_tang hS5_orth hS6_len hS6_alpha hS6_beta hS6_gamma hS6_xii hS8_s hS8_b
  dsimp only at hTS
  obtain ⟨_, ⟨f, hf_prop, _, _, hf0_im, hS_star0⟩, ⟨R_star, hR_star⟩, _⟩ := hTS
  have h_trunc_r : ∀ k : Fin n, ∀ w : Cn n,
      (C84.truncation Λ_c84 D_lim).r k w =
        (truncFnList Λ_ext (listRecip n Λ_ext k) (cplx (S_sys k)) w).re := by
    intro k w
    change (Poly.toFn (C84.pi Λ_c84.recip (Λ_c84.recip k) (cplx (D_lim.r k))) w).re = _
    have hrec : Λ_c84.recip = listRecip n Λ_ext := c84WeightOfGammaPrime_recip hΛ_mem
    rw [hrec]
    rfl
  have h10 : C84.Normalized p v ((C84.truncation Λ_c84 D_lim).pullback Φ') := by
    let f_norm : Fin n → Poly (Fin n) := fun k =>
      if k.val = 0 then substMatPoly Φ'Mat (f k)
      else if k.val ≤ p then substMatPoly Φ'Mat (Poly.conjPoly (f k))
      else if k.val < v then substMatPoly Φ'Mat (R_star k)
      else 0
    have hΦMat_base : ∀ i : Fin n, p + 1 ≤ i.val → ∀ j : Fin n, Φ'Mat i j ≠ 0 →
        p + 1 ≤ j.val :=
      fun i hi j hj => hSupp.2.1 i j hi hj
    have hmono_tilde : Monotone (tildeLambdaVec n Λ_ext) := by
      intro a b hab
      have hW := Λ_c84.mono hab
      simpa [Λ_c84, c84WeightOfGammaPrime_apply] using hW
    refine ⟨{
      hpv := hpv
      hvn := Nat.le_of_lt hvn
      f := f_norm
      noPure := by
        intro i hiv
        by_cases hi0 : i.val = 0
        · simp only [f_norm, hi0, ↓reduceIte]
          exact substMatPoly_withoutPureTerms Φ'Mat (hf_prop i (by omega)).1
        · by_cases hip : i.val ≤ p
          · simp only [f_norm, hi0, ↓reduceIte, hip]
            exact substMatPoly_withoutPureTerms Φ'Mat
              (withoutPureTerms_conjPoly (hf_prop i hip).1)
          · simp only [f_norm, hi0, ↓reduceIte, hip, hiv]
            exact substMatPoly_withoutPureTerms Φ'Mat (hR_star i (by omega) hiv).2.1
      dep_base := by
        intro i hip
        by_cases hi0 : i.val = 0
        · simp only [f_norm, hi0, ↓reduceIte]
          exact substMatPoly_dependsOnZ Φ'Mat
            (fun r hr m hm => hΦMat_base r hr m hm) (hf_prop i hip).2
        · simp only [f_norm, hi0, ↓reduceIte, hip]
          exact substMatPoly_dependsOnZ Φ'Mat
            (fun r hr m hm => hΦMat_base r hr m hm)
            (dependsOnZ_conjPoly (hf_prop i hip).2)
      dep_rk := by
        intro k hk1 hkv
        have hk0 : k.val ≠ 0 := by omega
        have hkp : ¬ k.val ≤ p := by omega
        simp only [f_norm, hk0, ↓reduceIte, hkp, hkv]
        have hR_dep : C84.W2.DependsOnZ
            {r : Fin n | tildeLambdaVec n Λ_ext k < tildeLambdaVec n Λ_ext r} (R_star k) := by
          intro α β hc r hr
          by_contra hnot
          have hsum_ne : α r + β r ≠ 0 := by omega
          exact hr ((hR_star k hk1 hkv).2.2.2.1 α β hc r hsum_ne)
        refine substMatPoly_dependsOnZ Φ'Mat ?_ hR_dep
        intro r hr m hm
        have hlam_rm : tildeLambdaVec n Λ_ext m = tildeLambdaVec n Λ_ext r :=
          hSupp.1 r m hm
        have hlt : tildeLambdaVec n Λ_ext k < tildeLambdaVec n Λ_ext m := by
          rw [hlam_rm]
          exact hr
        show k.val + 1 ≤ m.val
        by_contra hle
        have hmk : m ≤ k := Nat.le_of_not_lt (by simpa using hle)
        exact absurd (hmono_tilde hmk) (not_le_of_gt hlt)
      eq_rk := by
        intro k hk1 hkv z
        have hk0 : k.val ≠ 0 := by omega
        have hkp : ¬ k.val ≤ p := by omega
        have hf_eq : f_norm k = substMatPoly Φ'Mat (R_star k) := by
          simp [f_norm, hk0, hkp, hkv]
        dsimp only [cplx]
        rw [BoundaryData.pullback_r, h_trunc_r k (Φ' z)]
        have hSk := (hR_star k hk1 hkv).2.2.2.2.2 (Φ' z)
        have hsum_U : ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
              (fun j => p + 1 ≤ j.val ∧ j.val < k.val ∧
                tildeLambdaVec n Λ_ext j = tildeLambdaVec n Λ_ext k),
              dz j (cplx (S_sys k)) 0 * Φ' z j =
            ∑ j : Fin n, U_mat k j * Φ' z j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [U_mat, hkv]
        have hlin_eq : Φ' z k + ∑ j : Fin n, U_mat k j * Φ' z j = z k := by
          have hinvk := congrArg (fun u : Cn n => u k) (h4 z)
          rw [hΦ'Inv_eq, psiMap_apply] at hinvk
          have hsplit : ∑ j : Fin n, (1 + U_mat) k j * Φ' z j =
              Φ' z k + ∑ j : Fin n, U_mat k j * Φ' z j := by
            simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
            simp
          exact hsplit.symm.trans hinvk
        rw [hsum_U, hlin_eq] at hSk
        have hR_im : (Poly.toFn (R_star k) (Φ' z)).im = 0 :=
          (hR_star k hk1 hkv).2.2.1 (Φ' z)
        have hR_cplx : ((Poly.toFn (R_star k) (Φ' z)).re : ℂ) = Poly.toFn (f_norm k) z := by
          rw [hf_eq, toFn_substMatPoly, ← hΦ'_eq]
          apply Complex.ext <;> simp [hR_im]
        rw [hSk, Complex.ofReal_add, hR_cplx]
      eq_r1 := by
        intro z
        let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hvn⟩
        have hf0_eq : f_norm i₀ = substMatPoly Φ'Mat (f i₀) := by simp [f_norm, i₀]
        have h0_fix : Φ' z i₀ = z i₀ := (h8 z i₀ (Or.inl (Nat.zero_le p))).1
        have hp_fix : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Φ' z j = z j :=
          fun j _ hjp => (h8 z j (Or.inl hjp)).1
        dsimp only [cplx]
        rw [BoundaryData.pullback_r]
        change (((C84.truncation Λ_c84 D_lim).r i₀ (Φ' z) : ℝ) : ℂ) = _
        rw [h_trunc_r i₀ (Φ' z)]
        have hS1 := hS_star0 (Φ' z)
        have hsum_norm :
            (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then ‖Φ' z j‖ ^ 2 else 0) =
            ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 := by
          rw [sum_range_levi (by omega)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hp_fix ⟨j.val + 1, by omega⟩ (by simp) j.isLt]
        have hsum_cross :
            (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ p then
              2 * (Φ' z j * (starRingEnd ℂ) (Poly.toFn (f j) (Φ' z))).re else 0) =
            ∑ j : Fin p, 2 * (z ⟨j.val + 1, by omega⟩ *
              Poly.toFn (f_norm ⟨j.val + 1, by omega⟩) z).re := by
          rw [sum_range_levi (by omega)]
          refine Finset.sum_congr rfl fun j _ => ?_
          let k : Fin n := ⟨j.val + 1, by omega⟩
          have hk1 : 1 ≤ k.val := by simp [k]
          have hkp : k.val ≤ p := by dsimp [k]; omega
          have hk0 : k.val ≠ 0 := by omega
          have hf_k : f_norm k = substMatPoly Φ'Mat (Poly.conjPoly (f k)) := by
            simp [f_norm, hk0, hkp]
          have hfn_k : Poly.toFn (f_norm k) z = (starRingEnd ℂ) (Poly.toFn (f k) (Φ' z)) := by
            rw [hf_k, toFn_substMatPoly, ← hΦ'_eq, Poly.toFn_conjPoly]
          rw [hp_fix k hk1 hkp, ← hfn_k]
        have hf0_real : ((Poly.toFn (f i₀) (Φ' z)).re : ℂ) = Poly.toFn (f_norm i₀) z := by
          rw [hf0_eq, toFn_substMatPoly, ← hΦ'_eq]
          have him : (Poly.toFn (f i₀) (Φ' z)).im = 0 := hf0_im (Φ' z)
          apply Complex.ext <;> simp [him]
        dsimp only [i₀] at h0_fix hf0_real
        rw [h0_fix, hsum_norm, hsum_cross] at hS1
        rw [hS1]
        simp only [Complex.ofReal_add, Complex.ofReal_sum, hf0_real]
    }⟩
  have h11 : ∀ (θ : Cn n) (L_star_θ : VField n),
      (∀ k : Fin n, L_star_θ.coeff k 0 = if v ≤ k.val then θ k else 0) →
      ∀ k : Fin n, (VField.pullback Φ' L_star_θ).coeff k 0 = if v ≤ k.val then θ k else 0 := by
    intro θ L_star_θ hLθ k
    have hΦ_diff : DifferentiableOn ℂ Φ' Set.univ := by
      rw [hΦ'_eq]
      exact (differentiable_psiMap Φ'Mat).differentiableOn
    have hΦInv_diff : DifferentiableOn ℂ Φ'Inv Set.univ := by
      rw [hΦ'Inv_eq]
      exact (differentiable_psiMap (1 + U_mat)).differentiableOn
    rw [VField.pullback_coeff_of_inv isOpen_univ isOpen_univ hΦ_diff hΦInv_diff
      (Set.mapsTo_univ _ _) (fun w _ => h4 w) (fun z _ => h5 z) L_star_θ k (Set.mem_univ 0)]
    rw [h6]
    have hdz : ∀ j : Fin n, dz j (fun z => Φ'Inv z k) 0 = (1 + U_mat) k j := by
      intro j
      rw [hΦ'Inv_eq]
      exact dz_psiMap_apply (1 + U_mat) k j 0
    simp_rw [hdz, hLθ]
    have hterm : ∀ j : Fin n,
        (1 + U_mat) k j * (if v ≤ j.val then θ j else 0) =
          if k = j then (if v ≤ j.val then θ j else 0) else 0 := by
      intro j
      by_cases hj : v ≤ j.val
      · have hUkj : U_mat k j = 0 := by
          by_contra hne
          obtain ⟨_, hjk, hkv, _⟩ := hU_supp k j hne
          omega
        simp [hj, hUkj, Matrix.one_apply]
      · simp [hj]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Catlin.C87.W7b

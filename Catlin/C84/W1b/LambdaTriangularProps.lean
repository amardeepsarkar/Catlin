import Mathlib
import Catlin.C84.W1a.LambdaTriangular
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.Cited.CayleyHamilton
import Catlin.Cited.Taylor
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Polynomials.PolyDomain
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.C84 Catlin.Standard.Calculus

namespace Catlin.C84.LambdaTriangular

/-! ### Private helpers for Lemma 3.5 -/

private theorem aeval_closed {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ → Prop}
    (h1 : P 1)
    (hadd : ∀ {M N}, P M → P N → P (M + N))
    (hmul : ∀ {M N}, P M → P N → P (M * N))
    (hsmul : ∀ (c : ℂ) {M}, P M → P (c • M))
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : P A) (p : Polynomial ℂ) :
    P (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact hsmul a h1
  | add p q hp hq =>
    rw [map_add]
    exact hadd hp hq
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact hmul ih hA

private noncomputable def psiSubst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Fin n ⊕ Fin n → Poly (Fin n) :=
  Sum.elim
    (fun k => ∑ j : Fin n, MvPolynomial.C (A k j) * Poly.z j)
    (fun k => ∑ j : Fin n, MvPolynomial.C (conj (A k j)) * Poly.zbar j)

private noncomputable def polyCompPsi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.aeval (psiSubst A)

private theorem toFn_polyCompPsi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (polyCompPsi A p) z = Poly.toFn p (psiMap A z) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [polyCompPsi, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFn_C, Poly.toFn_C]
  | add p q hp hq =>
    simp only [map_add, Poly.toFn_add, hp, hq]
  | mul_X q x ih =>
    rw [map_mul, Poly.toFn_mul, ih, Poly.toFn_mul]
    congr 1
    rw [polyCompPsi, MvPolynomial.aeval_X]
    cases x with
    | inl k =>
      rw [show (MvPolynomial.X (Sum.inl k) : Poly (Fin n)) = Poly.z k from rfl,
        Poly.toFn_z, psiMap_apply]
      simp [psiSubst, Poly.toFn_sum]
    | inr k =>
      rw [show (MvPolynomial.X (Sum.inr k) : Poly (Fin n)) = Poly.zbar k from rfl,
        Poly.toFn_zbar, psiMap_apply, map_sum]
      simp [psiSubst, Poly.toFn_sum, map_mul]

private theorem totalDegree_psiSubst_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Fin n ⊕ Fin n) : (psiSubst A s).totalDegree ≤ 1 := by
  cases s with
  | inl k =>
    change (∑ j : Fin n, MvPolynomial.C (A k j) * Poly.z j).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_of_eq (MvPolynomial.totalDegree_X _)
  | inr k =>
    change (∑ j : Fin n, MvPolynomial.C (conj (A k j)) * Poly.zbar j).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_of_eq (MvPolynomial.totalDegree_X _)

private theorem totalDegree_polyCompPsi_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {p : Poly (Fin n)} {N : ℕ} (hp : p.totalDegree ≤ N) :
    (polyCompPsi A p).totalDegree ≤ N := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  rw [polyCompPsi, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ s ∈ d.support, (psiSubst A s ^ d s).totalDegree ≤ ∑ s ∈ d.support, d s := by
    refine Finset.sum_le_sum fun s _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 := Nat.mul_le_mul_left (d s) (totalDegree_psiSubst_le A s)
    rwa [mul_one] at h1
  exact hsum.trans ((MvPolynomial.le_totalDegree hd).trans hp)

private noncomputable def psiMapCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Cn n →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := psiMap A
      map_add' := psiMap_add_vec A
      map_smul' := psiMap_smul_vec A }

private theorem psiMap_apply_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    psiMap A 0 = 0 := by
  apply Cn.ext
  intro k
  simp [psiMap_apply]

private theorem smoothNear_comp_psiMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) : SmoothNear (f ∘ psiMap A) 0 := by
  obtain ⟨U, hU, h0U, hfU⟩ := hf
  refine ⟨psiMap A ⁻¹' U, hU.preimage (contDiff_psiMap A).continuous, ?_,
    hfU.comp (contDiff_psiMap A).contDiffOn fun _ hz => hz⟩
  simpa [psiMap_apply_zero] using h0U

private def polyWtGe {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (p : Poly (Fin n)) : Prop :=
  ∀ d ∈ p.support, t ≤ Finsupp.weight (Sum.elim μ μ) d

private theorem polyWtGe_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    polyWtGe μ t 0 := by
  simp [polyWtGe]

private theorem polyWtGe_mono {n : ℕ} {μ : Fin n → ℝ} {s t : ℝ} (hst : s ≤ t)
    {p : Poly (Fin n)} (hp : polyWtGe μ t p) : polyWtGe μ s p :=
  fun d hd => hst.trans (hp d hd)

private theorem polyWtGe_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : polyWtGe μ t p) (hq : polyWtGe μ t q) : polyWtGe μ t (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdp | hdq
  · exact hp d hdp
  · exact hq d hdq

private theorem polyWtGe_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {f : ι → Poly (Fin n)} (hf : ∀ i ∈ s, polyWtGe μ t (f i)) :
    polyWtGe μ t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact polyWtGe_zero μ t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polyWtGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem polyWtGe_one {n : ℕ} (μ : Fin n → ℝ) : polyWtGe μ 0 1 := by
  intro d hd
  have hd0 : d = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
    simp [Ne.symm hne] at hd
  subst hd0
  simp

private theorem polyWtGe_mul {n : ℕ} {μ : Fin n → ℝ} {s t : ℝ} {p q : Poly (Fin n)}
    (hp : polyWtGe μ s p) (hq : polyWtGe μ t q) : polyWtGe μ (s + t) (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  rw [← hsum, map_add]
  exact add_le_add
    (hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
    (hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))

private theorem polyWtGe_smul {n : ℕ} {μ : Fin n → ℝ} (c : ℂ) {t : ℝ} {p : Poly (Fin n)}
    (hp : polyWtGe μ t p) : polyWtGe μ t (c • p) :=
  fun d hd => hp d (MvPolynomial.support_smul hd)

private theorem polyWtGe_pow {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {p : Poly (Fin n)}
    (hp : polyWtGe μ s p) (k : ℕ) : polyWtGe μ (k • s) (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact polyWtGe_one μ
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact polyWtGe_mul ih hp

private theorem polyWtGe_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ}
    {f : ι → Poly (Fin n)} {g : ι → ℝ} (hf : ∀ i ∈ s, polyWtGe μ (g i) (f i)) :
    polyWtGe μ (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact polyWtGe_one μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact polyWtGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem polyWtGe_X {n : ℕ} (μ : Fin n → ℝ) (s : Fin n ⊕ Fin n) :
    polyWtGe μ (Sum.elim μ μ s) (MvPolynomial.X s) := by
  classical
  intro d hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  simp [Finsupp.weight_apply]

private theorem polyWtGe_psiSubst {n : ℕ} {Λ : Weight n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Catlin.C84.LambdaTriangular Λ A) (s : Fin n ⊕ Fin n) :
    polyWtGe Λ.recip (Sum.elim Λ.recip Λ.recip s) (psiSubst A s) := by
  have hA' := (lambdaTriangular_iff_recip Λ A).mp hA
  cases s with
  | inl k =>
    change polyWtGe Λ.recip (Λ.recip k) (∑ j : Fin n, MvPolynomial.C (A k j) * Poly.z j)
    refine polyWtGe_finset_sum Finset.univ fun j _ => ?_
    by_cases h0 : A k j = 0
    · simp [h0, polyWtGe_zero]
    · have hle : Λ.recip k ≤ Λ.recip j := not_lt.mp fun hlt => h0 (hA' k j hlt)
      rw [MvPolynomial.C_mul']
      exact polyWtGe_smul (A k j) (polyWtGe_mono hle (polyWtGe_X Λ.recip (Sum.inl j)))
  | inr k =>
    change polyWtGe Λ.recip (Λ.recip k) (∑ j : Fin n, MvPolynomial.C (conj (A k j)) * Poly.zbar j)
    refine polyWtGe_finset_sum Finset.univ fun j _ => ?_
    by_cases h0 : A k j = 0
    · simp [h0, polyWtGe_zero]
    · have hle : Λ.recip k ≤ Λ.recip j := not_lt.mp fun hlt => h0 (hA' k j hlt)
      rw [MvPolynomial.C_mul']
      exact polyWtGe_smul (conj (A k j)) (polyWtGe_mono hle (polyWtGe_X Λ.recip (Sum.inr j)))

private theorem polyWtGe_polyCompPsi {n : ℕ} {Λ : Weight n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Catlin.C84.LambdaTriangular Λ A) {t : ℝ} {p : Poly (Fin n)}
    (hp : polyWtGe Λ.recip t p) :
    polyWtGe Λ.recip t (polyCompPsi A p) := by
  classical
  rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
  refine polyWtGe_finset_sum p.support fun d hd => ?_
  rw [polyCompPsi, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, Finsupp.prod]
  refine polyWtGe_mono (hp d hd) ?_
  refine polyWtGe_smul (p.coeff d) ?_
  exact polyWtGe_finset_prod d.support fun s _ =>
    polyWtGe_pow (polyWtGe_psiSubst hA s) (d s)

private theorem isHomog_psiSubst {n : ℕ} {Λ : Weight n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaBlockDiag Λ A) (s : Fin n ⊕ Fin n) :
    MvPolynomial.IsWeightedHomogeneous (Sum.elim Λ.recip Λ.recip) (psiSubst A s)
      (Sum.elim Λ.recip Λ.recip s) := by
  have hA' := (lambdaBlockDiag_iff_recip Λ A).mp hA
  cases s with
  | inl k =>
    change MvPolynomial.IsWeightedHomogeneous (Sum.elim Λ.recip Λ.recip)
      (∑ j : Fin n, MvPolynomial.C (A k j) * Poly.z j) (Λ.recip k)
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ (Λ.recip k) fun j _ => ?_
    by_cases h0 : A k j = 0
    · simp [h0, MvPolynomial.isWeightedHomogeneous_zero]
    · have heq : Λ.recip j = Λ.recip k := by_contra fun hne => h0 (hA' k j hne)
      rw [← heq]
      exact (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ.recip Λ.recip) (Sum.inl j)).C_mul _
  | inr k =>
    change MvPolynomial.IsWeightedHomogeneous (Sum.elim Λ.recip Λ.recip)
      (∑ j : Fin n, MvPolynomial.C (conj (A k j)) * Poly.zbar j) (Λ.recip k)
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ (Λ.recip k) fun j _ => ?_
    by_cases h0 : A k j = 0
    · simp [h0, MvPolynomial.isWeightedHomogeneous_zero]
    · have heq : Λ.recip j = Λ.recip k := by_contra fun hne => h0 (hA' k j hne)
      rw [← heq]
      exact (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ.recip Λ.recip) (Sum.inr j)).C_mul _

private theorem isHomog_polyCompPsi {n : ℕ} {Λ : Weight n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaBlockDiag Λ A) {t : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass Λ.recip t) :
    polyCompPsi A p ∈ Hclass Λ.recip t := by
  classical
  change MvPolynomial.IsWeightedHomogeneous (Sum.elim Λ.recip Λ.recip) (polyCompPsi A p) t
  rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum p.support _ t fun d hd => ?_
  have hd_wt : Finsupp.weight (Sum.elim Λ.recip Λ.recip) d = t :=
    hp (MvPolynomial.mem_support_iff.mp hd)
  rw [polyCompPsi, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod, ← hd_wt]
  exact (MvPolynomial.IsWeightedHomogeneous.prod d.support _ _ fun s _ =>
    (isHomog_psiSubst hA s).pow (d s)).C_mul (p.coeff d)

private theorem aclass_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) (hg : g ∈ Aclass μ t) : f + g ∈ Aclass μ t :=
  ⟨hf.1.add hg.1, fun α β hlt => by
    rw [wirt_add α β hf.1 hg.1, hf.2 α β hlt, hg.2 α β hlt, add_zero]⟩

private theorem aclass_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : c • f ∈ Aclass μ t :=
  ⟨hf.1.smul c, fun α β hlt => by
    rw [wirt_smul, Pi.smul_apply, hf.2 α β hlt, smul_zero]⟩

private theorem aclass_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ Aclass μ t) :
    (∑ i ∈ s, F i) ∈ Aclass μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Aclass μ t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aclass_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  simp

private theorem hclassFn_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) : c • f ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨c • p, Hclass.smul c hp, ?_⟩
  funext z
  rw [Pi.smul_apply, ← MvPolynomial.C_mul', Poly.toFn_mul, Poly.toFn_C, smul_eq_mul]

private theorem hclassFn_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ HclassFn μ t) :
    (∑ i ∈ s, F i) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hclassFn_zero μ t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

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

/-- [c84:aux:W1-triangular] Closure and invariance properties of `Λ`-triangular and `Λ`-block-diagonal linear coordinate changes. -/
theorem props {n : ℕ} (Λ : Weight n) :
    ((∀ A B : Matrix (Fin n) (Fin n) ℂ,
        Catlin.C84.LambdaTriangular Λ A → Catlin.C84.LambdaTriangular Λ B →
          Catlin.C84.LambdaTriangular Λ (A + B) ∧ Catlin.C84.LambdaTriangular Λ (A * B)) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℂ,
        LambdaBlockDiag Λ A → LambdaBlockDiag Λ B →
          LambdaBlockDiag Λ (A + B) ∧ LambdaBlockDiag Λ (A * B)) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
        (Catlin.C84.LambdaTriangular Λ A → Catlin.C84.LambdaTriangular Λ A⁻¹) ∧
        (LambdaBlockDiag Λ A → LambdaBlockDiag Λ A⁻¹))) ∧
    ((∀ (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (f : Cn n → ℂ),
        Catlin.C84.LambdaTriangular Λ A → f ∈ Aclass Λ.recip t →
          f ∘ psiMap A ∈ Aclass Λ.recip t) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (f : Cn n → ℂ),
        LambdaBlockDiag Λ A → f ∈ HclassFn Λ.recip t →
          f ∘ psiMap A ∈ HclassFn Λ.recip t)) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
      (∀ X : VField n,
        VField.ofCoeff (fun k w => ∑ j : Fin n, A k j * X.coeff j (psiMap A⁻¹ w)) =
          VField.pullback (psiMap A⁻¹) X) ∧
      (Catlin.C84.LambdaTriangular Λ A →
        ∀ (s : ℝ) (X : VField n), X ∈ Vclass10 Λ.recip s →
          VField.pullback (psiMap A⁻¹) X ∈ Vclass10 Λ.recip s) ∧
      (LambdaBlockDiag Λ A →
        ∀ (s : ℝ) (X : VField n), X ∈ HclassVF10 Λ.recip s →
          VField.pullback (psiMap A⁻¹) X ∈ HclassVF10 Λ.recip s)) := by
  -- Step 1: Closure of Λ-triangular and Λ-block-diagonal matrices under +, *, and inverse.
  have step1 :
      (∀ A B : Matrix (Fin n) (Fin n) ℂ,
        Catlin.C84.LambdaTriangular Λ A → Catlin.C84.LambdaTriangular Λ B →
          Catlin.C84.LambdaTriangular Λ (A + B) ∧ Catlin.C84.LambdaTriangular Λ (A * B)) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℂ,
        LambdaBlockDiag Λ A → LambdaBlockDiag Λ B →
          LambdaBlockDiag Λ (A + B) ∧ LambdaBlockDiag Λ (A * B)) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
        (Catlin.C84.LambdaTriangular Λ A → Catlin.C84.LambdaTriangular Λ A⁻¹) ∧
        (LambdaBlockDiag Λ A → LambdaBlockDiag Λ A⁻¹)) := by
    refine ⟨fun A B hA hB => ⟨add hA hB, mul hA hB⟩,
      fun A B hA hB => ⟨LambdaBlockDiag.add hA hB, LambdaBlockDiag.mul hA hB⟩,
      fun A hAu => ?_⟩
    obtain ⟨p, hp⟩ := (Catlin.Cited.cayleyHamilton A).2 hAu
    rw [← hp]
    exact ⟨fun hA => aeval_closed (one Λ) add mul smul hA p,
      fun hA => aeval_closed (LambdaBlockDiag.one Λ)
        LambdaBlockDiag.add LambdaBlockDiag.mul LambdaBlockDiag.smul hA p⟩
  -- Step 2: Taylor polynomial compatibility T_N(f ∘ ψ_A) = (T_N f) ∘ ψ_A.
  have step2 : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (f : Cn n → ℂ) (N : ℕ),
      SmoothNear f 0 →
        wirtTaylorPoly N (f ∘ psiMap A) 0 = polyCompPsi A (wirtTaylorPoly N f 0) := by
    intro A f N hf
    obtain ⟨U, hU, h0U, hfU⟩ := hf
    obtain ⟨R, hR_pos, hballR⟩ := Metric.isOpen_iff.mp hU 0 h0U
    have hfR : ContDiffOn ℝ ∞ f (Metric.ball 0 R) := hfU.mono hballR
    obtain ⟨V, hV, h0V, hgV⟩ := smoothNear_comp_psiMap A ⟨U, hU, h0U, hfU⟩
    obtain ⟨r, hr_pos, hballr⟩ := Metric.isOpen_iff.mp hV 0 h0V
    have hgr : ContDiffOn ℝ ∞ (f ∘ psiMap A) (Metric.ball 0 r) := hgV.mono hballr
    have htay := (Catlin.Cited.taylor.{0}.2.2 hR_pos hfR N).2
    have hdegP : (polyCompPsi A (wirtTaylorPoly N f 0)).totalDegree ≤ N :=
      totalDegree_polyCompPsi_le A htay.1
    have htend : Filter.Tendsto (psiMap A) (𝓝 0) (𝓝 0) :=
      (psiMapCLM A).continuous.tendsto' 0 0 (psiMap_apply_zero A)
    have hbigO_comp :
        (fun z : Cn n => f (psiMap A z) - Poly.toFn (wirtTaylorPoly N f 0) (psiMap A z)) =O[𝓝 0]
          (fun z : Cn n => ‖psiMap A z‖ ^ (N + 1)) :=
      htay.2.1.comp_tendsto htend
    have hbigO_norm :
        (fun z : Cn n => ‖psiMap A z‖ ^ (N + 1)) =O[𝓝 0]
          (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
      refine Asymptotics.IsBigO.of_bound (‖psiMapCLM A‖ ^ (N + 1))
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((psiMapCLM A).le_opNorm z) (N + 1)
    have hbigO_P :
        (fun z : Cn n => (f ∘ psiMap A) z -
          Poly.toFn (polyCompPsi A (wirtTaylorPoly N f 0)) z) =O[𝓝 0]
          (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
      have hfn : (fun z : Cn n => (f ∘ psiMap A) z -
            Poly.toFn (polyCompPsi A (wirtTaylorPoly N f 0)) z) =
          fun z : Cn n => f (psiMap A z) - Poly.toFn (wirtTaylorPoly N f 0) (psiMap A z) := by
        funext z
        simp [Function.comp_apply, toFn_polyCompPsi]
      rw [hfn]
      exact hbigO_comp.trans hbigO_norm
    exact (Catlin.Cited.taylor_c_unique hr_pos hgr N hdegP hbigO_P).symm
  -- Step 3: Invariance of Aclass Λ.recip t under precomposition by ψ_A for Λ-triangular A.
  have step3 : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (f : Cn n → ℂ),
      Catlin.C84.LambdaTriangular Λ A → f ∈ Aclass Λ.recip t →
        f ∘ psiMap A ∈ Aclass Λ.recip t := by
    intro A t f hA hf
    refine ⟨smoothNear_comp_psiMap A hf.1, fun α β hwt => ?_⟩
    set N : ℕ := midxAbs α + midxAbs β
    have hTN : polyWtGe Λ.recip t (wirtTaylorPoly N f 0) := by
      intro d hd
      rw [← Poly.biIdx_surj d] at hd ⊢
      rw [Poly.weight_biIdx]
      rw [MvPolynomial.mem_support_iff] at hd
      change Poly.zcoeff (wirtTaylorPoly N f 0) _ _ ≠ 0 at hd
      rw [zcoeff_wirtTaylorPoly] at hd
      split_ifs at hd with hle
      · have hw_ne : wirt (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) f 0 ≠ 0 :=
          fun h0 => hd (by simp [h0])
        exact not_lt.mp fun hlt => hw_ne (hf.2 _ _ hlt)
      · exact False.elim (hd rfl)
    have hcomp : polyWtGe Λ.recip t (wirtTaylorPoly N (f ∘ psiMap A) 0) := by
      rw [step2 A f N hf.1]
      exact polyWtGe_polyCompPsi hA hTN
    by_contra hw_ne
    have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
    have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
    have hleN : midxAbs α + midxAbs β ≤ N := le_rfl
    have hzc : Poly.zcoeff (wirtTaylorPoly N (f ∘ psiMap A) 0) α β ≠ 0 := by
      simp only [zcoeff_wirtTaylorPoly, hleN, ↓reduceIte]
      exact div_ne_zero hw_ne (mul_ne_zero hfa hfb)
    have hmem : Poly.biIdx α β ∈ (wirtTaylorPoly N (f ∘ psiMap A) 0).support :=
      MvPolynomial.mem_support_iff.mpr hzc
    have hge : t ≤ wt Λ.recip α β := by
      simpa [Poly.weight_biIdx] using hcomp (Poly.biIdx α β) hmem
    exact not_lt_of_ge hge hwt
  -- Step 4: Invariance of HclassFn Λ.recip t under precomposition by ψ_A for Λ-block-diagonal A.
  have step4 : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (f : Cn n → ℂ),
      LambdaBlockDiag Λ A → f ∈ HclassFn Λ.recip t →
        f ∘ psiMap A ∈ HclassFn Λ.recip t := by
    intro A t f hA hf
    obtain ⟨p, hp, rfl⟩ := hf
    refine ⟨polyCompPsi A p, isHomog_polyCompPsi hA hp, ?_⟩
    funext z
    exact (toFn_polyCompPsi A p z).symm
  -- Step 5: Pullback coordinate formula and invariance of Vclass10 and HclassVF10.
  have step5 : ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
      (∀ X : VField n,
        VField.ofCoeff (fun k w => ∑ j : Fin n, A k j * X.coeff j (psiMap A⁻¹ w)) =
          VField.pullback (psiMap A⁻¹) X) ∧
      (Catlin.C84.LambdaTriangular Λ A →
        ∀ (s : ℝ) (X : VField n), X ∈ Vclass10 Λ.recip s →
          VField.pullback (psiMap A⁻¹) X ∈ Vclass10 Λ.recip s) ∧
      (LambdaBlockDiag Λ A →
        ∀ (s : ℝ) (X : VField n), X ∈ HclassVF10 Λ.recip s →
          VField.pullback (psiMap A⁻¹) X ∈ HclassVF10 Λ.recip s) := by
    intro A hAu
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
    have hLeft : ∀ w ∈ (Set.univ : Set (Cn n)), psiMap A (psiMap A⁻¹ w) = w := by
      intro w _
      rw [← psiMap_mul, Matrix.mul_nonsing_inv A hdet, psiMap_one]
    have hRight : ∀ z ∈ (Set.univ : Set (Cn n)), psiMap A⁻¹ (psiMap A z) = z := by
      intro z _
      rw [← psiMap_mul, Matrix.nonsing_inv_mul A hdet, psiMap_one]
    have hpb_eq : ∀ X : VField n,
        VField.ofCoeff (fun k w => ∑ j : Fin n, A k j * X.coeff j (psiMap A⁻¹ w)) =
          VField.pullback (psiMap A⁻¹) X := by
      intro X
      funext w
      apply Cn.ext
      intro k
      rw [VField.ofCoeff_apply]
      have hc := VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
        (differentiable_psiMap A⁻¹).differentiableOn
        (differentiable_psiMap A).differentiableOn
        (Set.mapsTo_univ _ _) hLeft hRight X k (Set.mem_univ w)
      simp only [VField.coeff_apply] at hc ⊢
      rw [hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dz_psiMap_coord]
    refine ⟨hpb_eq, fun hAtri s X hX k => ?_, fun hAbd s X hX k => ?_⟩
    · have hAinv : Catlin.C84.LambdaTriangular Λ A⁻¹ := (step1.2.2 A hAu).1 hAtri
      have hAtri' := (lambdaTriangular_iff_recip Λ A).mp hAtri
      have hcoeff : (VField.pullback (psiMap A⁻¹) X).coeff k =
          ∑ j : Fin n, A k j • (X.coeff j ∘ psiMap A⁻¹) := by
        rw [← hpb_eq X, VField.coeff_ofCoeff]
        funext w
        simp [Finset.sum_apply, Pi.smul_apply]
      rw [hcoeff]
      refine aclass_finset_sum Finset.univ fun j _ => ?_
      by_cases h0 : A k j = 0
      · simpa [h0] using zero_mem_Aclass Λ.recip (Λ.recip k - s)
      · have hle : Λ.recip k ≤ Λ.recip j := not_lt.mp fun hlt => h0 (hAtri' k j hlt)
        have hj : X.coeff j ∘ psiMap A⁻¹ ∈ Aclass Λ.recip (Λ.recip j - s) :=
          step3 A⁻¹ (Λ.recip j - s) (X.coeff j) hAinv (hX j)
        exact aclass_smul (A k j) (Aclass.mono (by linarith) hj)
    · have hAinv : LambdaBlockDiag Λ A⁻¹ := (step1.2.2 A hAu).2 hAbd
      have hAbd' := (lambdaBlockDiag_iff_recip Λ A).mp hAbd
      have hcoeff : (VField.pullback (psiMap A⁻¹) X).coeff k =
          ∑ j : Fin n, A k j • (X.coeff j ∘ psiMap A⁻¹) := by
        rw [← hpb_eq X, VField.coeff_ofCoeff]
        funext w
        simp [Finset.sum_apply, Pi.smul_apply]
      rw [hcoeff]
      refine hclassFn_finset_sum Finset.univ fun j _ => ?_
      by_cases h0 : A k j = 0
      · simpa [h0] using hclassFn_zero Λ.recip (Λ.recip k - s)
      · have heq : Λ.recip j = Λ.recip k := by_contra fun hne => h0 (hAbd' k j hne)
        have hj : X.coeff j ∘ psiMap A⁻¹ ∈ HclassFn Λ.recip (Λ.recip j - s) :=
          step4 A⁻¹ (Λ.recip j - s) (X.coeff j) hAinv (hX j)
        rw [heq] at hj
        exact hclassFn_smul (A k j) hj
  exact ⟨step1, ⟨step3, step4⟩, step5⟩

end Catlin.C84.LambdaTriangular


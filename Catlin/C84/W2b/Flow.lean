import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.Standard.Polynomials.PolyDomain

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

open Classical in
private noncomputable def antiderivZ {M : ℕ} (m : Fin M) (p : Poly (Fin M)) : Poly (Fin M) :=
  ∑ d ∈ p.support,
    MvPolynomial.monomial (d + Finsupp.single (Sum.inl m) 1)
      (p.coeff d / ((d (Sum.inl m) : ℂ) + 1))

private theorem coeff_antiderivZ_add_single {M : ℕ} (m : Fin M) (p : Poly (Fin M))
    (d : (Fin M ⊕ Fin M) →₀ ℕ) :
    (antiderivZ m p).coeff (d + Finsupp.single (Sum.inl m) 1) =
      p.coeff d / ((d (Sum.inl m) : ℂ) + 1) := by
  classical
  unfold antiderivZ
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d₁ _ hd₁
      have hne : d₁ + Finsupp.single (Sum.inl m) 1 ≠ d + Finsupp.single (Sum.inl m) 1 :=
        fun h => hd₁ (add_right_cancel h)
      simp [hne]
    · intro hnot
      exact False.elim (hnot hd)
  · have hc0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [hc0, zero_div]
    refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
    have hd₁_ne : d₁ ≠ d := fun h => hd (h ▸ hd₁)
    have hne : d₁ + Finsupp.single (Sum.inl m) 1 ≠ d + Finsupp.single (Sum.inl m) 1 :=
      fun h => hd₁_ne (add_right_cancel h)
    simp [hne]

private theorem coeff_antiderivZ_of_eq_zero {M : ℕ} (m : Fin M) (p : Poly (Fin M))
    {d' : (Fin M ⊕ Fin M) →₀ ℕ} (hd' : d' (Sum.inl m) = 0) :
    (antiderivZ m p).coeff d' = 0 := by
  classical
  unfold antiderivZ
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [MvPolynomial.coeff_monomial]
  have hne : d + Finsupp.single (Sum.inl m) 1 ≠ d' := by
    intro h
    have hm := congrArg (fun f : (Fin M ⊕ Fin M) →₀ ℕ => f (Sum.inl m)) h
    simp [hd'] at hm
  simp [hne]

private theorem zcoeff_antiderivZ_add_single {M : ℕ} (m : Fin M) (p : Poly (Fin M))
    (α β : Fin M → ℕ) :
    Poly.zcoeff (antiderivZ m p) (α + Pi.single m 1) β =
      Poly.zcoeff p α β / ((α m : ℂ) + 1) := by
  have hbi : Poly.biIdx (α + Pi.single m 1) β =
      Poly.biIdx α β + Finsupp.single (Sum.inl m) 1 := by
    rw [← Poly.biIdx_single_inl, ← Poly.biIdx_add, add_zero]
  rw [Poly.zcoeff, Poly.zcoeff, hbi, coeff_antiderivZ_add_single, Poly.biIdx_inl]

private theorem exists_of_zcoeff_antiderivZ_ne_zero {M : ℕ} {m : Fin M} {p : Poly (Fin M)}
    {α' β' : Fin M → ℕ} (hc : Poly.zcoeff (antiderivZ m p) α' β' ≠ 0) :
    ∃ α : Fin M → ℕ, α' = α + Pi.single m 1 ∧ Poly.zcoeff p α β' ≠ 0 := by
  have hm_ne : α' m ≠ 0 := by
    intro hm0
    exact hc (coeff_antiderivZ_of_eq_zero m p (by simpa [Poly.biIdx_inl] using hm0))
  have hpos : 1 ≤ α' m := Nat.pos_of_ne_zero hm_ne
  let α : Fin M → ℕ := α' - Pi.single m 1
  have hα : α' = α + Pi.single m 1 := by
    funext j
    by_cases hjm : j = m
    · subst hjm; simp [α, Nat.sub_add_cancel hpos]
    · simp [α, hjm]
  refine ⟨α, hα, ?_⟩
  rw [hα, zcoeff_antiderivZ_add_single] at hc
  intro hp0
  rw [hp0, zero_div] at hc
  exact hc rfl

private theorem pderivZ_antiderivZ {M : ℕ} (m : Fin M) (p : Poly (Fin M)) :
    MvPolynomial.pderiv (Sum.inl m) (antiderivZ m p) = p := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZ, zcoeff_antiderivZ_add_single]
  have hne : ((α m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α m)
  exact div_mul_cancel₀ _ hne

private theorem toFn_antiderivZ_of_eq_zero {M : ℕ} (m : Fin M) (p : Poly (Fin M))
    {v : Cn M} (hv : v m = 0) :
    Poly.toFn (antiderivZ m p) v = 0 := by
  classical
  unfold antiderivZ
  rw [Poly.toFn_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  simp only [Poly.toFn, Poly.zeval, MvPolynomial.eval_monomial]
  have hm_mem : (Sum.inl m : Fin M ⊕ Fin M) ∈ (d + Finsupp.single (Sum.inl m) 1).support := by
    rw [Finsupp.mem_support_iff]
    simp
  rw [Finsupp.prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hm_mem ?_)
  simp [hv]

private theorem isHolomorphic_antiderivZ {M : ℕ} (m : Fin M) {p : Poly (Fin M)}
    (hp : p.IsHolomorphic) : (antiderivZ m p).IsHolomorphic := by
  intro α' β' hc
  obtain ⟨α, _, hc₀⟩ := exists_of_zcoeff_antiderivZ_ne_zero hc
  exact hp α β' hc₀

private theorem dependsOnZ_antiderivZ {M : ℕ} {S : Set (Fin M)} {m : Fin M} (hm : m ∈ S)
    {p : Poly (Fin M)} (hp : DependsOnZ S p) : DependsOnZ S (antiderivZ m p) := by
  intro α' β' hc j hj
  obtain ⟨α, rfl, hc₀⟩ := exists_of_zcoeff_antiderivZ_ne_zero hc
  have hjm : j ≠ m := fun h => hj (h ▸ hm)
  obtain ⟨hα, hβ⟩ := hp α β' hc₀ j hj
  exact ⟨by simp [Pi.single_eq_of_ne hjm, hα], hβ⟩

private theorem mem_Hclass_antiderivZ {M : ℕ} {μ : Fin M → ℝ} {t : ℝ} (m : Fin M)
    {p : Poly (Fin M)} (hp : p ∈ Hclass μ t) :
    antiderivZ m p ∈ Hclass μ (t + μ m) := by
  rw [mem_Hclass_iff] at hp ⊢
  intro α' β' hc
  obtain ⟨α, rfl, hc₀⟩ := exists_of_zcoeff_antiderivZ_ne_zero hc
  have hwt := hp α β' hc₀
  have hsingle : wt μ (Pi.single m 1) 0 = μ m := by
    simp [wt, Pi.single_apply]
  have hadd := wt_add μ α β' (Pi.single m 1) 0
  rw [add_zero, hsingle, hwt] at hadd
  exact hadd

private theorem dependsOnZ_iff_support {M : ℕ} (S : Set (Fin M)) (p : Poly (Fin M)) :
    DependsOnZ S p ↔
      ∀ d ∈ p.support, ∀ i : Fin M, i ∉ S → d (Sum.inl i) = 0 ∧ d (Sum.inr i) = 0 := by
  constructor
  · intro hp d hd i hi
    have hc : Poly.zcoeff p (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj]
      exact MvPolynomial.mem_support_iff.mp hd
    exact hp _ _ hc i hi
  · intro h α β hc i hi
    exact h (Poly.biIdx α β) (MvPolynomial.mem_support_iff.mpr hc) i hi

private theorem dependsOnZ_mul {M : ℕ} {S : Set (Fin M)} {p q : Poly (Fin M)}
    (hp : DependsOnZ S p) (hq : DependsOnZ S q) : DependsOnZ S (p * q) := by
  classical
  rw [dependsOnZ_iff_support] at hp hq ⊢
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) i hi
  have hd₂ := hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) i hi
  rw [← hsum]
  simp [hd₁.1, hd₁.2, hd₂.1, hd₂.2]

private theorem dependsOnZ_pow {M : ℕ} {S : Set (Fin M)} {p : Poly (Fin M)}
    (hp : DependsOnZ S p) (k : ℕ) : DependsOnZ S (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact dependsOnZ_C S 1
  | succ k ih =>
    rw [pow_succ]
    exact dependsOnZ_mul ih hp

private theorem dependsOnZ_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin M)} {f : ι → Poly (Fin M)}
    (hf : ∀ a ∈ s, DependsOnZ S (f a)) :
    DependsOnZ S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_finset_prod {M : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin M)} {f : ι → Poly (Fin M)}
    (hf : ∀ a ∈ s, DependsOnZ S (f a)) :
    DependsOnZ S (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact dependsOnZ_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZ_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_conjPoly {M : ℕ} {S : Set (Fin M)} {p : Poly (Fin M)}
    (hp : DependsOnZ S p) : DependsOnZ S (Poly.conjPoly p) := by
  intro α β hc i hi
  have hc' : Poly.zcoeff p β α ≠ 0 := by
    intro h0
    apply hc
    rw [Poly.zcoeff_conjPoly, h0, map_zero]
  obtain ⟨hβ, hα⟩ := hp β α hc' i hi
  exact ⟨hα, hβ⟩

private theorem dependsOnZ_z {M : ℕ} {S : Set (Fin M)} {j : Fin M} (hj : j ∈ S) :
    DependsOnZ S (Poly.z j : Poly (Fin M)) := by
  classical
  rw [dependsOnZ_iff_support]
  intro d hd i hi
  change d ∈ (MvPolynomial.X (Sum.inl j) : Poly (Fin M)).support at hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  have hij : (Sum.inl j : Fin M ⊕ Fin M) ≠ Sum.inl i :=
    fun h => hi (Sum.inl.inj h ▸ hj)
  simp [hij]

private noncomputable def substCn {M : ℕ} (F : Fin M → Poly (Fin M)) :
    Poly (Fin M) →ₐ[ℂ] Poly (Fin M) :=
  MvPolynomial.aeval (Sum.elim F (fun i => Poly.conjPoly (F i)))

private theorem toFn_substCn {M : ℕ} (F : Fin M → Poly (Fin M)) (q : Poly (Fin M))
    (v : Cn M) :
    Poly.toFn (substCn F q) v = Poly.toFn q (Cn.mk fun i => Poly.toFn (F i) v) := by
  let u : Cn M := Cn.mk fun i => Poly.toFn (F i) v
  change Poly.toFn (substCn F q) v = Poly.toFn q u
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [substCn, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFn_C, Poly.toFn_C]
  | add p r hp hr =>
    rw [map_add, Poly.toFn_add, Poly.toFn_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, Poly.toFn_mul, Poly.toFn_mul, ih]
    congr 1
    rw [substCn, MvPolynomial.aeval_X]
    cases s with
    | inl i =>
      simp only [Sum.elim_inl]
      exact (Poly.toFn_z i u).symm
    | inr i =>
      simp only [Sum.elim_inr, Poly.toFn_conjPoly]
      exact (Poly.toFn_zbar i u).symm

private theorem substCn_congr_of_dependsOnZ {M : ℕ} {S : Set (Fin M)}
    {q : Poly (Fin M)} (hq : DependsOnZ S q)
    {F₁ F₂ : Fin M → Poly (Fin M)} (hF : ∀ j ∈ S, F₁ j = F₂ j) :
    substCn F₁ q = substCn F₂ q := by
  classical
  rw [dependsOnZ_iff_support] at hq
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [substCn, substCn, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun s hs => ?_
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  cases s with
  | inl j =>
    have hj : j ∈ S := by
      by_contra hjS
      exact hs_ne (hq d hd j hjS).1
    simp [hF j hj]
  | inr j =>
    have hj : j ∈ S := by
      by_contra hjS
      exact hs_ne (hq d hd j hjS).2
    simp [hF j hj]

private theorem dependsOnZ_substCn {M : ℕ} {U V : Set (Fin M)}
    {q : Poly (Fin M)} (hq : DependsOnZ U q)
    {F : Fin M → Poly (Fin M)} (hF : ∀ j ∈ U, DependsOnZ V (F j)) :
    DependsOnZ V (substCn F q) := by
  classical
  rw [dependsOnZ_iff_support] at hq
  rw [q.as_sum, map_sum]
  refine dependsOnZ_finset_sum q.support fun d hd => ?_
  rw [substCn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine dependsOnZ_mul (dependsOnZ_C V (q.coeff d)) ?_
  rw [Finsupp.prod]
  refine dependsOnZ_finset_prod d.support fun s hs => ?_
  refine dependsOnZ_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  cases s with
  | inl j =>
    have hj : j ∈ U := by
      by_contra hjU
      exact hs_ne (hq d hd j hjU).1
    exact hF j hj
  | inr j =>
    have hj : j ∈ U := by
      by_contra hjU
      exact hs_ne (hq d hd j hjU).2
    exact dependsOnZ_conjPoly (hF j hj)

private theorem isHolomorphic_substCn {M : ℕ} {q : Poly (Fin M)} (hq : q.IsHolomorphic)
    {F : Fin M → Poly (Fin M)} (hF : ∀ j : Fin M, (F j).IsHolomorphic) :
    (substCn F q).IsHolomorphic := by
  classical
  rw [q.as_sum, map_sum]
  refine Poly.isHolomorphic_sum q.support fun d hd => ?_
  rw [substCn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (Poly.isHolomorphic_C (q.coeff d)).mul ?_
  rw [Finsupp.prod]
  refine Poly.isHolomorphic_prod d.support fun s hs => ?_
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  cases s with
  | inl j => exact (hF j).pow (d (Sum.inl j))
  | inr j =>
    exfalso
    have hc : Poly.zcoeff q (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj]
      exact MvPolynomial.mem_support_iff.mp hd
    exact hs_ne (congrFun (hq _ _ hc) j)

private theorem isWeightedHomogeneous_pow {σ : Type*} {w : σ → ℝ} {s : ℝ}
    {p : MvPolynomial σ ℂ} (hp : MvPolynomial.IsWeightedHomogeneous w p s) (k : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (p ^ k) (k • s) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_smul]
    exact MvPolynomial.isWeightedHomogeneous_one ℂ w
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hp

private theorem mem_Hclass_substCn {M : ℕ} {μ : Fin M → ℝ} {t : ℝ}
    {q : Poly (Fin M)} (hq : q ∈ Hclass μ t)
    {F : Fin M → Poly (Fin M)} (hF : ∀ j : Fin M, F j ∈ Hclass μ (μ j)) :
    substCn F q ∈ Hclass μ t := by
  classical
  let w : Fin M ⊕ Fin M → ℝ := Sum.elim μ μ
  let G : Fin M ⊕ Fin M → Poly (Fin M) := Sum.elim F (fun i => Poly.conjPoly (F i))
  have hG : ∀ s : Fin M ⊕ Fin M, MvPolynomial.IsWeightedHomogeneous w (G s) (w s) := by
    intro s
    cases s with
    | inl j => exact hF j
    | inr j => exact Poly.IsHomog.conjPoly (hF j)
  have hprod : ∀ (a : Finset (Fin M ⊕ Fin M)) (f : Fin M ⊕ Fin M → ℕ),
      MvPolynomial.IsWeightedHomogeneous w (∏ s ∈ a, G s ^ f s) (∑ s ∈ a, f s • w s) := by
    intro a f
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_one ℂ w
    | insert s a hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact (isWeightedHomogeneous_pow (hG s) (f s)).mul ih
  have hsum : ∀ a : Finset ((Fin M ⊕ Fin M) →₀ ℕ),
      (∀ d ∈ a, Finsupp.weight w d = t) →
      MvPolynomial.IsWeightedHomogeneous w
        (∑ d ∈ a, MvPolynomial.aeval G (MvPolynomial.monomial d (q.coeff d))) t := by
    intro a ha
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ w t
    | insert d a hd ih =>
      rw [Finset.sum_insert hd]
      refine MvPolynomial.IsWeightedHomogeneous.add ?_
        (ih fun d' hd' => ha d' (Finset.mem_insert_of_mem hd'))
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hwt : ∑ s ∈ d.support, d s • w s = t := by
        rw [← ha d (Finset.mem_insert_self d a)]
        rfl
      have hc : MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.C (q.coeff d)) 0 :=
        MvPolynomial.isWeightedHomogeneous_C w (q.coeff d)
      have hm := hc.mul (hprod d.support d)
      rwa [zero_add, hwt] at hm
  change MvPolynomial.IsWeightedHomogeneous w (substCn F q) t
  conv_lhs => rw [q.as_sum]
  rw [substCn, map_sum]
  exact hsum q.support fun d hd => hq (MvPolynomial.mem_support_iff.mp hd)

private noncomputable def flowTauAux {M : ℕ} (m : Fin M) (g : Fin M → Poly (Fin M)) :
    Fin M → Poly (Fin M) :=
  WellFounded.fix (measure (fun k : Fin M => M - k.val)).wf fun k rec =>
    if k.val < M - 1 then
      antiderivZ m
        (substCn
          (fun j =>
            if h : k.val + 1 ≤ j.val then
              Poly.z j + rec j (by change M - j.val < M - k.val; omega)
            else Poly.z j)
          (g k))
    else 0

private theorem flowTauAux_eq {M : ℕ} (m : Fin M) (g : Fin M → Poly (Fin M)) (k : Fin M) :
    flowTauAux m g k =
      if k.val < M - 1 then
        antiderivZ m
          (substCn
            (fun j => if k.val + 1 ≤ j.val then Poly.z j + flowTauAux m g j else Poly.z j)
            (g k))
      else 0 := by
  conv_lhs => unfold flowTauAux; rw [WellFounded.fix_eq]
  have hF :
      (fun j : Fin M =>
        if h : k.val + 1 ≤ j.val then
          Poly.z j + flowTauAux m g j
        else Poly.z j) =
      (fun j : Fin M =>
        if k.val + 1 ≤ j.val then Poly.z j + flowTauAux m g j else Poly.z j) := by
    funext j
    by_cases hj : k.val + 1 ≤ j.val <;> simp [hj]
  change (if k.val < M - 1 then
      antiderivZ m
        (substCn
          (fun j : Fin M =>
            if h : k.val + 1 ≤ j.val then Poly.z j + flowTauAux m g j else Poly.z j)
          (g k))
    else 0) = _
  rw [hF]

private theorem differentiableAt_coord {M : ℕ} (k : Fin M) (v : Cn M) :
    DifferentiableAt ℝ (fun z : Cn M => z k) v := by
  have hfn : (fun z : Cn M => z k) = Poly.toFn (Poly.z k) :=
    funext fun z => (Poly.toFn_z k z).symm
  rw [hfn]
  exact Poly.differentiable_toFn (Poly.z k) v

private theorem dz_add_apply {M : ℕ} (j : Fin M) {f g : Cn M → ℂ} {x : Cn M}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz j (f + g) x = dz j f x + dz j g x :=
  dzDir_add hf hg (Cn.e j)

/-- [c84:aux:W2-flow] Given a `ℂᴹ`-weight `μ` (`M ≥ 1`), holomorphic polynomials
`g_i ∈ ℋ(1/μ_i - 1/μ_M; μ)` (`i < M`) with `g_M = 1`, and a real polynomial `ς` on `ℂᴹ` satisfying
`∑_{i=1}^M (∂_{u_i} ς) g_i ≡ 0`, there is a unitriangular `Φ ∈ 𝒦(μ)` with `Φ_M(v) = v_M` such that
`ς ∘ Φ` has no monomial containing `v_M` or `v̄_M`. -/
theorem flow {M : ℕ} (hM : 1 ≤ M) (μ : CnWeight M)
    {g : Fin M → Poly (Fin M)}
    (hg_hol : ∀ i : Fin M, i.val < M - 1 →
      (g i).IsHolomorphic ∧
      g i ∈ Hclass μ.recip (μ.recip i - μ.recip ⟨M - 1, by omega⟩))
    (hg_last : g ⟨M - 1, by omega⟩ = 1)
    {ς : Cn M → ℝ} {P : Poly (Fin M)}
    (hς : cplx ς = Poly.toFn P)
    (hpde : ∀ u : Cn M, ∑ i : Fin M, dz i (cplx ς) u * Poly.toFn (g i) u = 0) :
    ∃ Φ ∈ μ.kmaps,
      (∀ k : Fin M, ∃ τ : Poly (Fin M),
        DependsOnZFrom (k.val + 1) τ ∧ ∀ v : Cn M, Φ v k = v k + Poly.toFn τ v) ∧
      (∀ v : Cn M, Φ v ⟨M - 1, by omega⟩ = v ⟨M - 1, by omega⟩) ∧
      ∃ Q : Poly (Fin M),
        cplx (ς ∘ Φ) = Poly.toFn Q ∧
        ∀ α β : Fin M → ℕ, Poly.zcoeff Q α β ≠ 0 →
          α ⟨M - 1, by omega⟩ = 0 ∧ β ⟨M - 1, by omega⟩ = 0 := by
  let iM : Fin M := ⟨M - 1, by omega⟩
  -- Step 1: For i < M - 1, g_i depends only on variables u_j with j > i.
  have step1 : ∀ i : Fin M, i.val < M - 1 → DependsOnZFrom (i.val + 1) (g i) := by
    intro i hi α β hc j hj
    obtain ⟨hhol, hmem⟩ := hg_hol i hi
    have hβ0 : β = 0 := hhol α β hc
    have hβj : β j = 0 := congrFun hβ0 j
    refine ⟨?_, hβj⟩
    by_contra hαj
    have hα_ge : (1 : ℝ) ≤ (α j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hαj
    have hwt_eq : wt μ.recip α β = μ.recip i - μ.recip iM :=
      (Poly.isHomog_iff μ.recip _ (g i)).mp hmem α β hc
    have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ ((α m : ℝ) + (β m : ℝ)) * μ.recip m :=
      fun m _ => mul_nonneg (by positivity) (le_of_lt (μ.recip_pos m))
    have hle_wt : ((α j : ℝ) + (β j : ℝ)) * μ.recip j ≤ wt μ.recip α β :=
      Finset.single_le_sum hnonneg (Finset.mem_univ j)
    have hμj_pos : 0 < μ.recip j := μ.recip_pos j
    have hμM_pos : 0 < μ.recip iM := μ.recip_pos iM
    have h1_le : μ.recip j ≤ ((α j : ℝ) + (β j : ℝ)) * μ.recip j := by
      have hβ_nn : (0 : ℝ) ≤ (β j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hj_le_i : j ≤ i := by
      rw [Fin.le_iff_val_le_val]
      change ¬ (i.val + 1 ≤ j.val) at hj
      omega
    have hanti : μ.recip i ≤ μ.recip j := μ.antitone_recip hj_le_i
    linarith
  -- Step 2: Formal antiderivative properties along coordinate iM.
  have step2 : ∀ (p : Poly (Fin M)) (t : ℝ) (S : Set (Fin M)),
      MvPolynomial.pderiv (Sum.inl iM) (antiderivZ iM p) = p ∧
      (∀ v : Cn M, v iM = 0 → Poly.toFn (antiderivZ iM p) v = 0) ∧
      (p.IsHolomorphic → (antiderivZ iM p).IsHolomorphic) ∧
      (iM ∈ S → DependsOnZ S p → DependsOnZ S (antiderivZ iM p)) ∧
      (p ∈ Hclass μ.recip t → antiderivZ iM p ∈ Hclass μ.recip (t + μ.recip iM)) := fun p t S =>
    ⟨pderivZ_antiderivZ iM p,
     fun _ hv => toFn_antiderivZ_of_eq_zero iM p hv,
     isHolomorphic_antiderivZ iM,
     fun hm hp => dependsOnZ_antiderivZ hm hp,
     mem_Hclass_antiderivZ iM⟩
  -- Step 3: Define Φ_k = v_k + τ_k by downward recursion with Φ_M = v_M.
  let τ : Fin M → Poly (Fin M) := flowTauAux iM g
  let ΦPoly : Fin M → Poly (Fin M) := fun k => Poly.z k + τ k
  let Φ : Cn M → Cn M := fun v => Cn.mk fun k => v k + Poly.toFn (τ k) v
  have step3 :
      τ iM = 0 ∧
      (∀ v : Cn M, Φ v iM = v iM) ∧
      (∀ k : Fin M, (fun v => Φ v k) = Poly.toFn (ΦPoly k)) ∧
      (∀ k : Fin M, k.val < M - 1 → τ k = antiderivZ iM (substCn ΦPoly (g k))) := by
    have hτ_last : τ iM = 0 := by
      change flowTauAux iM g iM = 0
      rw [flowTauAux_eq]
      have hnot : ¬ (iM.val < M - 1) := by simp [iM]
      simp [hnot]
    refine ⟨hτ_last, fun v => ?_, fun k => ?_, fun k hk => ?_⟩
    · change v iM + Poly.toFn (τ iM) v = v iM
      rw [hτ_last, Poly.toFn_zero_poly, add_zero]
    · funext v
      simp [Φ, ΦPoly]
    · change flowTauAux iM g k = antiderivZ iM (substCn ΦPoly (g k))
      rw [flowTauAux_eq]
      simp only [hk, ↓reduceIte]
      congr 1
      refine substCn_congr_of_dependsOnZ (step1 k hk) fun j hj => ?_
      have hj' : k.val + 1 ≤ j.val := hj
      simp [hj', ΦPoly, τ]
  -- Step 4: By downward induction, ΦPoly_k ∈ Hclass μ.recip (μ.recip k) is holomorphic,
  -- and τ_k depends only on v_{k+1}, ..., v_M.
  have step4 : ∀ k : Fin M,
      ΦPoly k ∈ Hclass μ.recip (μ.recip k) ∧
      (ΦPoly k).IsHolomorphic ∧
      DependsOnZFrom (k.val + 1) (τ k) := by
    intro k
    refine WellFounded.induction
      (C := fun i : Fin M =>
        ΦPoly i ∈ Hclass μ.recip (μ.recip i) ∧
        (ΦPoly i).IsHolomorphic ∧
        DependsOnZFrom (i.val + 1) (τ i))
      (measure (fun i : Fin M => M - i.val)).wf k fun i ih => ?_
    have hzi_mem : (Poly.z i : Poly (Fin M)) ∈ Hclass μ.recip (μ.recip i) :=
      Poly.isHomog_z μ.recip i
    have hzi_hol : (Poly.z i : Poly (Fin M)).IsHolomorphic := Poly.isHolomorphic_z i
    by_cases hi : i.val < M - 1
    · let F : Fin M → Poly (Fin M) :=
        fun j => if i.val + 1 ≤ j.val then ΦPoly j else Poly.z j
      have hτi : τ i = antiderivZ iM (substCn F (g i)) := by
        change flowTauAux iM g i = _
        rw [flowTauAux_eq]
        simp only [hi, ↓reduceIte]
        rfl
      have hF_mem : ∀ j : Fin M, F j ∈ Hclass μ.recip (μ.recip j) := by
        intro j
        by_cases hj : i.val + 1 ≤ j.val
        · have hj_lt : M - j.val < M - i.val := by omega
          simp only [F, hj, ↓reduceIte]
          exact (ih j hj_lt).1
        · simp only [F, hj, ↓reduceIte]
          exact Poly.isHomog_z μ.recip j
      have hF_hol : ∀ j : Fin M, (F j).IsHolomorphic := by
        intro j
        by_cases hj : i.val + 1 ≤ j.val
        · have hj_lt : M - j.val < M - i.val := by omega
          simp only [F, hj, ↓reduceIte]
          exact (ih j hj_lt).2.1
        · simp only [F, hj, ↓reduceIte]
          exact Poly.isHolomorphic_z j
      have hF_dep : ∀ j ∈ {m : Fin M | i.val + 1 ≤ m.val},
          DependsOnZFrom (i.val + 1) (F j) := by
        intro j hj
        have hj' : i.val + 1 ≤ j.val := hj
        have hj_lt : M - j.val < M - i.val := by omega
        have hτj_dep : DependsOnZFrom (i.val + 1) (τ j) :=
          (ih j hj_lt).2.2.mono fun m hm => by
            change i.val + 1 ≤ m.val
            have hm' : j.val + 1 ≤ m.val := hm
            omega
        simp only [F, hj', ↓reduceIte, ΦPoly]
        exact (dependsOnZ_z hj).add hτj_dep
      obtain ⟨hgi_hol, hgi_mem⟩ := hg_hol i hi
      have hsub_mem : substCn F (g i) ∈ Hclass μ.recip (μ.recip i - μ.recip iM) :=
        mem_Hclass_substCn hgi_mem hF_mem
      have hsub_hol : (substCn F (g i)).IsHolomorphic :=
        isHolomorphic_substCn hgi_hol hF_hol
      have hsub_dep : DependsOnZFrom (i.val + 1) (substCn F (g i)) :=
        dependsOnZ_substCn (step1 i hi) hF_dep
      have hiM_mem : iM ∈ {m : Fin M | i.val + 1 ≤ m.val} := by
        change i.val + 1 ≤ M - 1
        omega
      obtain ⟨_, _, h2_hol, h2_dep, h2_mem⟩ :=
        step2 (substCn F (g i)) (μ.recip i - μ.recip iM) {m : Fin M | i.val + 1 ≤ m.val}
      have hτ_mem : τ i ∈ Hclass μ.recip (μ.recip i) := by
        rw [hτi]
        have h := h2_mem hsub_mem
        rwa [sub_add_cancel] at h
      have hτ_hol : (τ i).IsHolomorphic := by
        rw [hτi]
        exact h2_hol hsub_hol
      have hτ_dep : DependsOnZFrom (i.val + 1) (τ i) := by
        rw [hτi]
        exact h2_dep hiM_mem hsub_dep
      exact ⟨Hclass.add hzi_mem hτ_mem, hzi_hol.add hτ_hol, hτ_dep⟩
    · have hi_eq : i = iM := by
        ext
        change i.val = M - 1
        omega
      subst hi_eq
      dsimp only [ΦPoly]
      rw [step3.1, add_zero]
      exact ⟨hzi_mem, hzi_hol, dependsOnZ_zero _⟩
  -- Step 5: Φ is unitriangular, so dΦ(0) is unipotent and Φ ∈ μ.kmaps.
  have step5 : Φ ∈ μ.kmaps := by
    rw [CnWeight.kmaps, mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ⟨ΦPoly k, (step4 k).1, (step4 k).2.1, step3.2.2.1 k⟩, ?_⟩
    have hJ_le : ∀ k j : Fin M, j ≤ k →
        holJacMatrix Φ 0 k j = if k = j then 1 else 0 := by
      intro k j hjk
      rw [holJacMatrix_apply]
      have hfn : (fun z : Cn M => Φ z k) = fun z => z k + Poly.toFn (τ k) z := rfl
      have hd1 : DifferentiableAt ℝ (fun z : Cn M => z k) 0 := differentiableAt_coord k 0
      have hd2 : DifferentiableAt ℝ (Poly.toFn (τ k)) 0 := Poly.differentiable_toFn (τ k) 0
      rw [hfn]
      change dz j ((fun z : Cn M => z k) + Poly.toFn (τ k)) 0 = _
      rw [dz_add_apply j hd1 hd2, dz_coord, Poly.dz_toFn, Poly.toFn_zero_pt]
      have hcoeff0 : (MvPolynomial.pderiv (Sum.inl j) (τ k)).coeff 0 =
          Poly.zcoeff (τ k) (Pi.single j 1) 0 := by
        have hz := Poly.zcoeff_pderivZ j (τ k) 0 0
        rw [Poly.zcoeff, Poly.biIdx_zero] at hz
        simpa using hz
      have hτ0 : Poly.zcoeff (τ k) (Pi.single j 1) 0 = 0 := by
        by_contra hne
        have hj_not : j ∉ {m : Fin M | k.val + 1 ≤ m.val} := by
          have : j.val ≤ k.val := Fin.le_iff_val_le_val.mp hjk
          change ¬ (k.val + 1 ≤ j.val)
          omega
        have h0 := ((step4 k).2.2 (Pi.single j 1) 0 hne j hj_not).1
        simp at h0
      rw [hcoeff0, hτ0, add_zero]
    have hupper : (holJacMatrix Φ 0).IsUpperTriangular := by
      intro k j hjk
      have hjlt : j < k := hjk
      have hkj : k ≠ j := ne_of_gt hjlt
      rw [hJ_le k j (le_of_lt hjlt)]
      simp [hkj]
    rw [Matrix.det_of_isUpperTriangular hupper]
    have hdiag : ∀ k : Fin M, holJacMatrix Φ 0 k k = 1 := fun k => by
      rw [hJ_le k k le_rfl]
      simp
    rw [Finset.prod_congr rfl fun k _ => hdiag k, Finset.prod_const_one]
    exact one_ne_zero
  -- Step 6: ∂_{v_M} Φ_k = g_k(Φ) for all k.
  have step6 : ∀ (k : Fin M) (v : Cn M),
      dz iM (fun y => Φ y k) v = Poly.toFn (g k) (Φ v) := by
    intro k v
    by_cases hk : k.val < M - 1
    · have hd1 : DifferentiableAt ℝ (fun z : Cn M => z k) v := differentiableAt_coord k v
      have hd2 : DifferentiableAt ℝ (Poly.toFn (τ k)) v := Poly.differentiable_toFn (τ k) v
      change dz iM ((fun y : Cn M => y k) + Poly.toFn (τ k)) v = _
      have hkne : k ≠ iM := by
        intro heq
        have : k.val = M - 1 := congrArg Fin.val heq
        omega
      rw [dz_add_apply iM hd1 hd2, dz_coord]
      simp only [hkne, ↓reduceIte, zero_add]
      rw [step3.2.2.2 k hk, Poly.dz_toFn, (step2 _ 0 ∅).1, toFn_substCn]
      have hΦ_eq : (Cn.mk fun i => Poly.toFn (ΦPoly i) v) = Φ v := by
        apply Cn.ext
        intro i
        exact (congrFun (step3.2.2.1 i) v).symm
      rw [hΦ_eq]
    · have hk_eq : k = iM := by
        ext
        change k.val = M - 1
        omega
      subst hk_eq
      have hfn : (fun y : Cn M => Φ y iM) = fun y => y iM := funext step3.2.1
      rw [hfn, dz_coord]
      simp only [↓reduceIte]
      rw [hg_last, Poly.toFn_one]
  -- Step 7: ∂_{v_M}(ς ∘ Φ) = 0 and cplx (ς ∘ Φ) = Poly.toFn Q for Q = substCn ΦPoly P.
  let Q : Poly (Fin M) := substCn ΦPoly P
  have step7 : cplx (ς ∘ Φ) = Poly.toFn Q ∧ dz iM (cplx (ς ∘ Φ)) = 0 := by
    have hcomp_cplx : cplx (ς ∘ Φ) = (cplx ς) ∘ Φ := rfl
    refine ⟨?_, ?_⟩
    · funext v
      have hΦ_eq : (Cn.mk fun i => Poly.toFn (ΦPoly i) v) = Φ v := by
        apply Cn.ext
        intro i
        exact (congrFun (step3.2.2.1 i) v).symm
      rw [toFn_substCn, hΦ_eq, ← hς]
      rfl
    · funext v
      have hf_diff : DifferentiableAt ℝ (cplx ς) (Φ v) := by
        rw [hς]
        exact Poly.differentiable_toFn P (Φ v)
      have hΦ_diff : DifferentiableAt ℂ Φ v := Kmaps.differentiable step5 v
      rw [hcomp_cplx, dz_comp_holomorphic hf_diff hΦ_diff iM]
      simp_rw [step6 _ v]
      exact hpde (Φ v)
  -- Step 8: ς ∘ Φ is real, so ∂_{v̄_M}(ς ∘ Φ) = 0.
  have step8 : dzbar iM (cplx (ς ∘ Φ)) = 0 := by
    funext v
    rw [dzbar_cplx, congrFun step7.2 v, Pi.zero_apply, map_zero]
  -- Step 9: Q has no monomial with α_M > 0 or β_M > 0.
  have step9 : ∀ α β : Fin M → ℕ, Poly.zcoeff Q α β ≠ 0 → α iM = 0 ∧ β iM = 0 := by
    have hdzQ : dz iM (Poly.toFn Q) = 0 := step7.1 ▸ step7.2
    have hdzbarQ : dzbar iM (Poly.toFn Q) = 0 := step7.1 ▸ step8
    intro α β hc
    exact Poly.zcoeff_eq_zero_of_dz_dzbar_eq_zero hdzQ hdzbarQ hc
  exact ⟨Φ, step5, fun k => ⟨τ k, (step4 k).2.2, fun _ => rfl⟩, step3.2.1, Q, step7.1, step9⟩

end Catlin.C84.W2

import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.Cited.PolyDomain
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable def restrictLT {n : ℕ} (k : ℕ) : Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.aeval
    (Sum.elim (fun j : Fin n => if j.val < k then Poly.z j else 0)
              (fun j : Fin n => if j.val < k then Poly.zbar j else 0))

private theorem restrictLT_n {n : ℕ} (p : Poly (Fin n)) : restrictLT n p = p := by
  have hid : restrictLT n = AlgHom.id ℂ (Poly (Fin n)) := by
    apply MvPolynomial.algHom_ext
    intro s
    cases s with
    | inl j => simp [restrictLT, Poly.z]
    | inr j => simp [restrictLT, Poly.zbar]
  exact congrArg (fun f : Poly (Fin n) →ₐ[ℂ] Poly (Fin n) => f p) hid

private theorem restrictLT_restrictLT_of_le {n : ℕ} {k m : ℕ} (hkm : k ≤ m) (p : Poly (Fin n)) :
    restrictLT k (restrictLT m p) = restrictLT k p := by
  have heq : (restrictLT k).comp (restrictLT m) = restrictLT (n := n) k := by
    apply MvPolynomial.algHom_ext
    intro s
    cases s with
    | inl j =>
      by_cases hjk : j.val < k
      · have hjm : j.val < m := lt_of_lt_of_le hjk hkm
        simp [restrictLT, hjk, hjm, Poly.z]
      · by_cases hjm : j.val < m <;> simp [restrictLT, hjk, hjm, Poly.z]
    | inr j =>
      by_cases hjk : j.val < k
      · have hjm : j.val < m := lt_of_lt_of_le hjk hkm
        simp [restrictLT, hjk, hjm, Poly.zbar]
      · by_cases hjm : j.val < m <;> simp [restrictLT, hjk, hjm, Poly.zbar]
  exact congrArg (fun f : Poly (Fin n) →ₐ[ℂ] Poly (Fin n) => f p) heq

private theorem restrictLT_monomial {n : ℕ} (k : ℕ) (d : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    restrictLT k (MvPolynomial.monomial d c) =
      if ∀ j : Fin n, ¬ j.val < k → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0 then
        MvPolynomial.monomial d c
      else 0 := by
  classical
  let f : Fin n ⊕ Fin n → Poly (Fin n) :=
    Sum.elim (fun j : Fin n => if j.val < k then Poly.z j else 0)
             (fun j : Fin n => if j.val < k then Poly.zbar j else 0)
  change MvPolynomial.aeval f (MvPolynomial.monomial d c) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  split_ifs with hcond
  · have hprod : d.prod (fun s e => f s ^ e) = d.prod (fun s e => MvPolynomial.X s ^ e) := by
      refine Finsupp.prod_congr fun s hs => ?_
      have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
      cases s with
      | inl j =>
        have hj : j.val < k := by
          by_contra hnot
          exact hds (hcond j hnot).1
        dsimp [f]
        simp [hj, Poly.z]
      | inr j =>
        have hj : j.val < k := by
          by_contra hnot
          exact hds (hcond j hnot).2
        dsimp [f]
        simp [hj, Poly.zbar]
    rw [hprod, ← MvPolynomial.monomial_eq]
  · push Not at hcond
    obtain ⟨j, hj, hne⟩ := hcond
    have hzero : ∃ s ∈ d.support, f s ^ d s = 0 := by
      by_cases h1 : d (Sum.inl j) ≠ 0
      · refine ⟨Sum.inl j, Finsupp.mem_support_iff.mpr h1, ?_⟩
        dsimp [f]
        simp [hj, zero_pow h1]
      · have h2 : d (Sum.inr j) ≠ 0 := hne (not_not.mp h1)
        refine ⟨Sum.inr j, Finsupp.mem_support_iff.mpr h2, ?_⟩
        dsimp [f]
        simp [hj, zero_pow h2]
    obtain ⟨s, hs, hfs⟩ := hzero
    rw [Finsupp.prod, Finset.prod_eq_zero hs hfs, mul_zero]

private theorem zcoeff_restrictLT {n : ℕ} (k : ℕ) (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (restrictLT k p) α β =
      if ∀ j : Fin n, ¬ j.val < k → α j = 0 ∧ β j = 0 then Poly.zcoeff p α β else 0 := by
  classical
  have hsum : restrictLT k p =
      ∑ d ∈ p.support,
        if ∀ j : Fin n, ¬ j.val < k → d (Sum.inl j) = 0 ∧ d (Sum.inr j) = 0 then
          MvPolynomial.monomial d (p.coeff d)
        else 0 := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => restrictLT_monomial k d (p.coeff d)
  unfold Poly.zcoeff
  rw [hsum, MvPolynomial.coeff_sum]
  split_ifs with hcond
  · have hcond_bi : ∀ j : Fin n, ¬ j.val < k →
        (Poly.biIdx α β) (Sum.inl j) = 0 ∧ (Poly.biIdx α β) (Sum.inr j) = 0 := by
      simpa [Poly.biIdx_inl, Poly.biIdx_inr] using hcond
    by_cases hmem : Poly.biIdx α β ∈ p.support
    · rw [Finset.sum_eq_single (Poly.biIdx α β)]
      · split_ifs
        simp [MvPolynomial.coeff_monomial]
      · intro d _ hd
        split_ifs <;> simp [MvPolynomial.coeff_monomial, hd]
      · intro hnot
        exact False.elim (hnot hmem)
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ Poly.biIdx α β := fun h => hmem (h ▸ hd)
      split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
  · refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd_cond
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hcond
        intro j hj
        have h1 := hd_cond j hj
        rw [heq] at h1
        simpa [Poly.biIdx_inl, Poly.biIdx_inr] using h1
      · rfl
    · rfl

private theorem dependsOnZ_restrictLT {n : ℕ} (k : ℕ) (p : Poly (Fin n)) :
    DependsOnZ {j : Fin n | j.val < k} (restrictLT k p) := by
  intro α β hc j hj
  rw [zcoeff_restrictLT] at hc
  split_ifs at hc with hcond
  · exact hcond j hj
  · exact False.elim (hc rfl)

private theorem isHomog_aeval {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ₁ : ι → ℝ} {μ₂ : κ → ℝ} {t : ℝ}
    (f : ι ⊕ ι → Poly κ)
    (hf : ∀ s : ι ⊕ ι, (f s).IsHomog μ₂ (Sum.elim μ₁ μ₁ s))
    {p : Poly ι} (hp : p.IsHomog μ₁ t) :
    (MvPolynomial.aeval f p).IsHomog μ₂ t := by
  classical
  let w₁ : ι ⊕ ι → ℝ := Sum.elim μ₁ μ₁
  let w₂ : κ ⊕ κ → ℝ := Sum.elim μ₂ μ₂
  have hprod : ∀ (a : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ℕ),
      MvPolynomial.IsWeightedHomogeneous w₂ (∏ s ∈ a, f s ^ e s) (∑ s ∈ a, e s • w₁ s) := by
    intro a e
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_one ℂ w₂
    | insert s a hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      have hpow : MvPolynomial.IsWeightedHomogeneous w₂ (f s ^ e s) (e s • w₁ s) := by
        simpa using (hf s).pow (e s)
      exact hpow.mul ih
  have hsum : ∀ a : Finset ((ι ⊕ ι) →₀ ℕ),
      (∀ d ∈ a, Finsupp.weight w₁ d = t) →
      MvPolynomial.IsWeightedHomogeneous w₂
        (∑ d ∈ a, MvPolynomial.aeval f (MvPolynomial.monomial d (p.coeff d))) t := by
    intro a ha
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ w₂ t
    | insert d a hd ih =>
      rw [Finset.sum_insert hd]
      refine MvPolynomial.IsWeightedHomogeneous.add ?_
        (ih fun d' hd' => ha d' (Finset.mem_insert_of_mem hd'))
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hwt : ∑ s ∈ d.support, d s • w₁ s = t := by
        rw [← ha d (Finset.mem_insert_self d a)]
        rfl
      have hc : MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.C (p.coeff d)) 0 :=
        MvPolynomial.isWeightedHomogeneous_C w₂ (p.coeff d)
      have hm := hc.mul (hprod d.support d)
      rwa [zero_add, hwt] at hm
  change MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval f p) t
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact hsum p.support fun d hd => hp (MvPolynomial.mem_support_iff.mp hd)

private theorem isHolomorphic_restrictLT {n : ℕ} (k : ℕ) {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) : (restrictLT k p).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_restrictLT] at hc
  split_ifs at hc
  · exact hp α β hc
  · exact False.elim (hc rfl)

private theorem mem_Hclass_restrictLT {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (k : ℕ)
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) : restrictLT k p ∈ Hclass μ t := by
  refine isHomog_aeval _ (fun s => ?_) hp
  cases s with
  | inl j =>
    by_cases hj : j.val < k
    · simp only [Sum.elim_inl, hj, ↓reduceIte]
      exact Poly.isHomog_z μ j
    · simp only [Sum.elim_inl, hj, ↓reduceIte]
      exact Poly.isHomog_zero μ (μ j)
  | inr j =>
    by_cases hj : j.val < k
    · simp only [Sum.elim_inr, hj, ↓reduceIte]
      exact Poly.isHomog_zbar μ j
    · simp only [Sum.elim_inr, hj, ↓reduceIte]
      exact Poly.isHomog_zero μ (μ j)

private noncomputable def projPolyQ {n q : ℕ} : Poly (Fin n) →ₐ[ℂ] Poly (Fin q) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun j : Fin n => if hj : j.val < q then (Poly.z ⟨j.val, hj⟩ : Poly (Fin q)) else 0)
      (fun j : Fin n => if hj : j.val < q then (Poly.zbar ⟨j.val, hj⟩ : Poly (Fin q)) else 0))

private noncomputable def embedQ {n q : ℕ} (u : Cn q) : Cn n :=
  Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0

private theorem toFn_projPolyQ {n q : ℕ} (p : Poly (Fin n)) (u : Cn q) :
    Poly.toFn (projPolyQ p) u = Poly.toFn p (embedQ u) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [projPolyQ]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Poly.toFn_add, hp₁, hp₂]
  | mul_X p₁ s hp₁ =>
    simp only [map_mul, Poly.toFn_mul, hp₁]
    congr 1
    cases s with
    | inl j =>
      by_cases hj : j.val < q
      · simp only [projPolyQ, MvPolynomial.aeval_X, Sum.elim_inl, hj, ↓reduceDIte,
          Poly.toFn, Poly.zeval, MvPolynomial.eval_X, Poly.z, embedQ, Cn.mk_apply]
      · simp only [projPolyQ, MvPolynomial.aeval_X, Sum.elim_inl, hj, ↓reduceDIte,
          Poly.toFn, Poly.zeval, MvPolynomial.eval_X, map_zero, embedQ, Cn.mk_apply]
    | inr j =>
      by_cases hj : j.val < q
      · simp only [projPolyQ, MvPolynomial.aeval_X, Sum.elim_inr, hj, ↓reduceDIte,
          Poly.toFn, Poly.zeval, MvPolynomial.eval_X, Poly.zbar, embedQ, Cn.mk_apply]
      · simp only [projPolyQ, MvPolynomial.aeval_X, Sum.elim_inr, hj, ↓reduceDIte,
          Poly.toFn, Poly.zeval, MvPolynomial.eval_X, map_zero, embedQ, Cn.mk_apply]

private theorem projPolyQ_restrictLT_of_le {n q k : ℕ} (hqk : q ≤ k) (p : Poly (Fin n)) :
    projPolyQ (q := q) (restrictLT k p) = projPolyQ (q := q) p := by
  have heq : (projPolyQ (n := n) (q := q)).comp (restrictLT k) = projPolyQ (n := n) (q := q) := by
    apply MvPolynomial.algHom_ext
    intro s
    cases s with
    | inl j =>
      by_cases hjq : j.val < q
      · have hjk : j.val < k := lt_of_lt_of_le hjq hqk
        simp [restrictLT, projPolyQ, Poly.z, hjq, hjk]
      · by_cases hjk : j.val < k <;> simp [restrictLT, projPolyQ, Poly.z, hjq, hjk]
    | inr j =>
      by_cases hjq : j.val < q
      · have hjk : j.val < k := lt_of_lt_of_le hjq hqk
        simp [restrictLT, projPolyQ, Poly.zbar, hjq, hjk]
      · by_cases hjk : j.val < k <;> simp [restrictLT, projPolyQ, Poly.zbar, hjq, hjk]
  exact congrArg (fun f : Poly (Fin n) →ₐ[ℂ] Poly (Fin q) => f p) heq

private theorem isHolomorphic_projPolyQ {n q : ℕ} {p : Poly (Fin n)} (hp : p.IsHolomorphic) :
    (projPolyQ (q := q) p).IsHolomorphic := by
  have hpeq := (Poly.isHolomorphic_iff_ofMvPoly_toMvPoly p).mp hp
  rw [← hpeq]
  let g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin q) ℂ :=
    MvPolynomial.aeval (fun j : Fin n => if hj : j.val < q then MvPolynomial.X ⟨j.val, hj⟩ else 0)
  have heq : (projPolyQ (n := n) (q := q)).comp Poly.ofMvPoly = Poly.ofMvPoly.comp g := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, Poly.ofMvPoly_X, projPolyQ, Poly.z, MvPolynomial.aeval_X,
      Sum.elim_inl, g]
    split_ifs <;> simp [Poly.ofMvPoly]
  have hcomp := congrArg (fun f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Poly (Fin q) => f (Poly.toMvPoly p)) heq
  change projPolyQ (Poly.ofMvPoly (Poly.toMvPoly p)) = Poly.ofMvPoly (g (Poly.toMvPoly p)) at hcomp
  rw [hcomp]
  exact Poly.isHolomorphic_ofMvPoly (g (Poly.toMvPoly p))

private theorem mem_Hclass_projPolyQ {n q : ℕ} (hqn : q ≤ n) {μn : Fin n → ℝ} {μq : Fin q → ℝ}
    (hμ : ∀ i : Fin q, μq i = μn ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩) {t : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μn t) :
    projPolyQ (q := q) p ∈ Hclass μq t := by
  refine isHomog_aeval _ (fun s => ?_) hp
  cases s with
  | inl j =>
    by_cases hj : j.val < q
    · simp only [Sum.elim_inl, hj, ↓reduceDIte]
      have hEq : μq ⟨j.val, hj⟩ = μn j := by
        simpa using hμ ⟨j.val, hj⟩
      rw [← hEq]
      exact Poly.isHomog_z μq ⟨j.val, hj⟩
    · simp only [Sum.elim_inl, hj, ↓reduceDIte]
      exact Poly.isHomog_zero μq (μn j)
  | inr j =>
    by_cases hj : j.val < q
    · simp only [Sum.elim_inr, hj, ↓reduceDIte]
      have hEq : μq ⟨j.val, hj⟩ = μn j := by
        simpa using hμ ⟨j.val, hj⟩
      rw [← hEq]
      exact Poly.isHomog_zbar μq ⟨j.val, hj⟩
    · simp only [Sum.elim_inr, hj, ↓reduceDIte]
      exact Poly.isHomog_zero μq (μn j)

private noncomputable def permPoly {q : ℕ} (π : Equiv.Perm (Fin q)) :
    Poly (Fin q) →ₐ[ℂ] Poly (Fin q) :=
  MvPolynomial.rename (Sum.map π π)

private theorem toFn_permPoly {q : ℕ} (π : Equiv.Perm (Fin q)) (p : Poly (Fin q)) (u : Cn q) :
    Poly.toFn (permPoly π p) u = Poly.toFn p (Cn.mk fun i => u (π i)) := by
  unfold Poly.toFn Poly.zeval permPoly
  rw [MvPolynomial.eval_rename]
  have hcomp : (Sum.elim (fun j : Fin q => u j) (fun j : Fin q => (starRingEnd ℂ) (u j))) ∘
      Sum.map π π =
      Sum.elim (fun j : Fin q => (Cn.mk fun i => u (π i)) j)
               (fun j : Fin q => (starRingEnd ℂ) ((Cn.mk fun i => u (π i)) j)) := by
    funext s
    cases s <;> rfl
  rw [hcomp]

private theorem isHolomorphic_permPoly {q : ℕ} (π : Equiv.Perm (Fin q)) {p : Poly (Fin q)}
    (hp : p.IsHolomorphic) : (permPoly π p).IsHolomorphic := by
  rw [← (Poly.isHolomorphic_iff_ofMvPoly_toMvPoly p).mp hp]
  unfold permPoly Poly.ofMvPoly
  rw [MvPolynomial.rename_rename]
  have hcomp : (Sum.map (⇑π) (⇑π) ∘ Sum.inl : Fin q → Fin q ⊕ Fin q) = Sum.inl ∘ ⇑π := rfl
  rw [hcomp, ← MvPolynomial.rename_rename]
  exact Poly.isHolomorphic_ofMvPoly (MvPolynomial.rename π (Poly.toMvPoly p))

private theorem mem_Hclass_permPoly {q : ℕ} (π : Equiv.Perm (Fin q)) {μ : Fin q → ℝ}
    (hμ : ∀ i : Fin q, μ (π i) = μ i) {t : ℝ} {p : Poly (Fin q)} (hp : p ∈ Hclass μ t) :
    permPoly π p ∈ Hclass μ t := by
  have heq : permPoly π = MvPolynomial.aeval (fun s : Fin q ⊕ Fin q => MvPolynomial.X (Sum.map π π s)) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp [permPoly]
  rw [heq]
  refine isHomog_aeval _ (fun s => ?_) hp
  cases s with
  | inl i =>
    simp only [Sum.map_inl, Sum.elim_inl, ← hμ i]
    exact Poly.isHomog_z μ (π i)
  | inr i =>
    simp only [Sum.map_inr, Sum.elim_inr, ← hμ i]
    exact Poly.isHomog_zbar μ (π i)

private noncomputable def embedQCLM (n q : ℕ) : Cn q →L[ℂ] Cn n :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin n =>
      if hj : j.val < q then EuclideanSpace.proj ⟨j.val, hj⟩ else 0)

private theorem embedQCLM_apply {n q : ℕ} (u : Cn q) :
    embedQCLM n q u = embedQ u := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < q
  · simp [embedQCLM, embedQ, hj]
  · simp [embedQCLM, embedQ, hj]

private theorem embedQCLM_e {n q : ℕ} (hqn : q ≤ n) (i : Fin q) :
    embedQCLM n q (Cn.e i) = Cn.e ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩ := by
  apply Cn.ext
  intro j
  rw [embedQCLM_apply]
  by_cases hj : j.val < q
  · simp [embedQ, hj, Fin.ext_iff]
  · have hne : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩ := by
      intro h
      apply hj
      rw [h]
      exact i.isLt
    simp [embedQ, hj, hne]

private noncomputable def permCLM {q : ℕ} (π : Equiv.Perm (Fin q)) : Cn q →L[ℂ] Cn q :=
  (EuclideanSpace.equiv (Fin q) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin q => EuclideanSpace.proj (π i))

private theorem permCLM_apply {q : ℕ} (π : Equiv.Perm (Fin q)) (u : Cn q) :
    permCLM π u = Cn.mk fun i => u (π i) := by
  apply Cn.ext
  intro i
  simp [permCLM]

private theorem permCLM_e {q : ℕ} (π : Equiv.Perm (Fin q)) (i : Fin q) :
    permCLM π (Cn.e i) = Cn.e (π.symm i) := by
  apply Cn.ext
  intro j
  rw [permCLM_apply, Cn.mk_apply, Cn.e_apply, Cn.e_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((Equiv.eq_symm_apply π).mpr h1))
  · exact False.elim (h1 ((Equiv.eq_symm_apply π).mp h2))
  · rfl

private theorem dz_comp_clm {a b : ℕ} (T : Cn a →L[ℂ] Cn b) {f : Cn b → ℂ}
    (hf : Differentiable ℝ f) (i : Fin a) (j : Fin b) (hTe : T (Cn.e i) = Cn.e j)
    (u : Cn a) :
    dz i (f ∘ T) u = dz j f (T u) := by
  have hfd : fderiv ℝ (f ∘ T) u = (fderiv ℝ f (T u)).comp (T.restrictScalars ℝ) :=
    ((hf (T u)).hasFDerivAt.comp u (T.restrictScalars ℝ).hasFDerivAt).fderiv
  have hI : T (Complex.I • Cn.e i) = Complex.I • Cn.e j := by
    rw [map_smul, hTe]
  simp only [dz, dzDir, hfd, ContinuousLinearMap.comp_apply]
  change (1 / 2 : ℂ) * (fderiv ℝ f (T u) (T (Cn.e i)) -
      Complex.I * fderiv ℝ f (T u) (T (Complex.I • Cn.e i))) =
    (1 / 2 : ℂ) * (fderiv ℝ f (T u) (Cn.e j) -
      Complex.I * fderiv ℝ f (T u) (Complex.I • Cn.e j))
  rw [hTe, hI]

private noncomputable def minZExp {n v : ℕ} (j₀ : Fin n) (p : Fin v → Poly (Fin n)) : ℕ :=
  let S : Finset ℕ :=
    Finset.univ.biUnion fun i : Fin v => (p i).support.image fun d => d (Sum.inl j₀)
  if hS : S.Nonempty then S.min' hS else 0

private theorem le_minZExp {n v : ℕ} (j₀ : Fin n) (p : Fin v → Poly (Fin n))
    (i : Fin v) (α β : Fin n → ℕ) (hc : Poly.zcoeff (p i) α β ≠ 0) :
    minZExp j₀ p ≤ α j₀ := by
  classical
  let S : Finset ℕ :=
    Finset.univ.biUnion fun i' : Fin v => (p i').support.image fun d => d (Sum.inl j₀)
  have hd_mem : Poly.biIdx α β ∈ (p i).support := MvPolynomial.mem_support_iff.mpr hc
  have ha_mem : α j₀ ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨Poly.biIdx α β, hd_mem, ?_⟩⟩
    rfl
  have hS : S.Nonempty := ⟨α j₀, ha_mem⟩
  change (if hS' : S.Nonempty then S.min' hS' else 0) ≤ α j₀
  split_ifs
  exact Finset.min'_le S (α j₀) ha_mem

private theorem exists_zcoeff_minZExp_eq {n v : ℕ} (j₀ : Fin n) (p : Fin v → Poly (Fin n))
    (hp_nz : ∃ i : Fin v, p i ≠ 0) :
    ∃ (i₀ : Fin v) (α₀ β₀ : Fin n → ℕ),
      Poly.zcoeff (p i₀) α₀ β₀ ≠ 0 ∧ α₀ j₀ = minZExp j₀ p := by
  classical
  let S : Finset ℕ :=
    Finset.univ.biUnion fun i : Fin v => (p i).support.image fun d => d (Sum.inl j₀)
  obtain ⟨i_nz, hi_nz⟩ := hp_nz
  obtain ⟨d_nz, hd_nz⟩ := MvPolynomial.support_nonempty.mpr hi_nz
  have hS : S.Nonempty :=
    ⟨d_nz (Sum.inl j₀), Finset.mem_biUnion.mpr ⟨i_nz, Finset.mem_univ i_nz,
      Finset.mem_image.mpr ⟨d_nz, hd_nz, rfl⟩⟩⟩
  have hmin_mem : S.min' hS ∈ S := Finset.min'_mem S hS
  obtain ⟨i₀, _, hd_img⟩ := Finset.mem_biUnion.mp hmin_mem
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.mem_image.mp hd_img
  refine ⟨i₀, fun j => d₀ (Sum.inl j), fun j => d₀ (Sum.inr j), ?_, ?_⟩
  · rw [Poly.zcoeff, Poly.biIdx_surj]
    exact MvPolynomial.mem_support_iff.mp hd₀_mem
  · change d₀ (Sum.inl j₀) = if hS' : S.Nonempty then S.min' hS' else 0
    split_ifs
    exact hd₀_eq

private noncomputable def stageStep {n v : ℕ} (Λ' : CnWeight n) (k : ℕ)
    (state : (Fin v → Poly (Fin n)) × ℝ) : (Fin v → Poly (Fin n)) × ℝ :=
  if hk : k < n then
    let j₀ : Fin n := ⟨k, hk⟩
    let a := minZExp j₀ state.1
    (fun i => restrictLT k (Poly.divZPow j₀ a (state.1 i)), state.2 + (a : ℝ) * Λ'.recip j₀)
  else state

private noncomputable def stageSeq {n v : ℕ} (Λ' : CnWeight n)
    (h0 : Fin v → Poly (Fin n)) (w0 : ℝ) : ℕ → (Fin v → Poly (Fin n)) × ℝ :=
  Nat.rec (h0, w0) (fun d prev => stageStep Λ' (n - (d + 1)) prev)

private def IsNonzeroConst {n : ℕ} (p : Poly (Fin n)) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ p = MvPolynomial.C c

private theorem isNonzeroConst_of_dependsOnZ_empty {n : ℕ} {p : Poly (Fin n)}
    (hp_dep : DependsOnZ {j : Fin n | j.val < 0} p) (hp_nz : p ≠ 0) :
    IsNonzeroConst p := by
  have hp_eq : p = MvPolynomial.C (Poly.zcoeff p 0 0) := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_C]
    by_cases h0 : α = 0 ∧ β = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp
    · simp only [h0, ↓reduceIte]
      by_contra hc
      have hall := hp_dep α β hc
      apply h0
      refine ⟨funext fun j => (hall j (Nat.not_lt_zero j.val)).1,
              funext fun j => (hall j (Nat.not_lt_zero j.val)).2⟩
  refine ⟨Poly.zcoeff p 0 0, ?_, hp_eq⟩
  intro h0
  apply hp_nz
  rw [hp_eq, h0, map_zero]

private theorem isNonzeroConst_of_mem_Hclass_zero {n : ℕ} {Λ' : CnWeight n}
    {p : Poly (Fin n)} (hp_hom : p ∈ Hclass Λ'.recip 0) (hp_nz : p ≠ 0) :
    IsNonzeroConst p := by
  have hp_eq : p = MvPolynomial.C (Poly.zcoeff p 0 0) := by
    apply Poly.ext_coeff
    intro α β
    rw [Poly.zcoeff_C]
    by_cases h0 : α = 0 ∧ β = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp
    · simp only [h0, ↓reduceIte]
      by_contra hc
      have hwt : wt Λ'.recip α β = 0 := (mem_Hclass_iff.mp hp_hom) α β hc
      exact h0 ((wt_eq_zero_iff_of_pos Λ'.recip_pos α β).mp hwt)
  refine ⟨Poly.zcoeff p 0 0, ?_, hp_eq⟩
  intro h0
  apply hp_nz
  rw [hp_eq, h0, map_zero]

private def StageInv {n v : ℕ} (Λ Λ' : CnWeight n) (hvn : v < n) (lam' : ℝ)
    (Ds : Fin v → Poly (Fin n)) (k : ℕ) (hk : Fin v → Poly (Fin n)) (wk : ℝ) : Prop :=
  (lam')⁻¹ ≤ wk ∧
  (∀ i : Fin v, (hk i).IsHolomorphic) ∧
  (∀ i : Fin v, DependsOnZ {j : Fin n | j.val < k} (hk i)) ∧
  (∀ i : Fin v, hk i ∈ Hclass Λ'.recip (Λ.recip ⟨i.val, lt_trans i.isLt hvn⟩ - wk)) ∧
  (∃ i : Fin v, hk i ≠ 0) ∧
  (∑ i : Fin v, restrictLT k (Ds i) * hk i = 0)

/-- [c84:aux:W2-reduction] Given a polynomial `s` on `ℂⁿ` depending only on `(u_1, …, u_v)` and
not-all-zero holomorphic polynomials `h_i ∈ ℋ(1/λ_i - 1/λ'; Λ')` (`1 ≤ i ≤ v`) satisfying
`∑_{i=1}^v (∂_{u_i} s) h_i ≡ 0`, degree reduction produces `1 ≤ q ≤ v`, a weight-preserving
transposition/identity `π` on `{1, …, q}`, and holomorphic `g_i ∈ ℋ(1/λ_i - 1/λ_q; (λ_1, …, λ_q))`
with `g_q = 1` annihilating `(s|_q) ∘ P_π` such that either `(I)` `λ'_μ > λ_q` for all `μ > q` or
`(II)` `q = v` and `λ_v = λ'`. -/
theorem reduction {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v < n)
    (Λ : CnWeight n)
    {lam' : ℝ} (hlam' : Λ ⟨v - 1, by omega⟩ ≤ lam')
    (Λ' : CnWeight n)
    (hΛ' : ∀ j : Fin n, Λ' j = if j.val < v then Λ j else lam')
    (s : Poly (Fin n))
    (hs_dep : DependsOnZ {j : Fin n | j.val < v} s)
    (h : Fin v → Poly (Fin n))
    (hh_hol : ∀ i : Fin v, (h i).IsHolomorphic)
    (hh_hom : ∀ i : Fin v,
      h i ∈ Hclass Λ'.recip (Λ.recip ⟨i.val, lt_trans i.isLt hvn⟩ - (lam')⁻¹))
    (hh_nz : ∃ i : Fin v, h i ≠ 0)
    (hpde : ∀ u : Cn n,
      ∑ i : Fin v, dz ⟨i.val, lt_trans i.isLt hvn⟩ (Poly.toFn s) u * Poly.toFn (h i) u = 0) :
    ∃ (q : ℕ) (hq1 : 1 ≤ q) (hqv : q ≤ v)
      (π : Equiv.Perm (Fin q))
      (μq : CnWeight q)
      (g : Fin q → Poly (Fin q)),
      (∀ i : Fin q, Λ ⟨(π i).val, by omega⟩ = Λ ⟨i.val, by omega⟩) ∧
      (π = Equiv.refl (Fin q) ∨ ∃ a b : Fin q, π = Equiv.swap a b) ∧
      (∀ i : Fin q, μq i = Λ ⟨i.val, by omega⟩) ∧
      (∀ i : Fin q, (g i).IsHolomorphic) ∧
      g ⟨q - 1, by omega⟩ = 1 ∧
      (∀ i : Fin q, g i ∈ Hclass μq.recip (μq.recip i - μq.recip ⟨q - 1, by omega⟩)) ∧
      (let P_pi : Cn q → Cn q := fun u => Cn.mk fun i => u (π i)
       let s_q : Cn q → ℂ := fun u =>
         Poly.toFn s (Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0)
       let ς : Cn q → ℂ := s_q ∘ P_pi
       (∃ Q : Poly (Fin q), Poly.toFn Q = ς) ∧
       (∀ u : Cn q, ∑ i : Fin q, dz i ς u * Poly.toFn (g i) u = 0)) ∧
      ((∀ μ : Fin n, q ≤ μ.val → Λ ⟨q - 1, by omega⟩ < Λ' μ) ∨
        (q = v ∧ Λ ⟨v - 1, by omega⟩ = lam')) := by
  let _ := hs_dep
  let Ds : Fin v → Poly (Fin n) :=
    fun i => MvPolynomial.pderiv (Sum.inl ⟨i.val, lt_trans i.isLt hvn⟩) s
  let seq := stageSeq Λ' h (lam')⁻¹
  have step1 : StageInv Λ Λ' hvn lam' Ds n (seq 0).1 (seq 0).2 := by
    refine ⟨le_rfl, hh_hol, ?_, hh_hom, hh_nz, ?_⟩
    · intro i _ _ _ j hj
      exact False.elim (hj j.isLt)
    · apply Poly.toFn_injective
      funext u
      rw [Poly.toFn_sum, Poly.toFn_zero_poly]
      trans ∑ i : Fin v, Poly.toFn (Ds i) u * Poly.toFn (h i) u
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Poly.toFn_mul, restrictLT_n]
        rfl
      · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hpde u)
        rw [← Poly.dz_toFn ⟨i.val, lt_trans i.isLt hvn⟩ s]
  have step2 : ∀ (k : ℕ) (hk_lt : k < n) (hk1 : Fin v → Poly (Fin n)) (wk1 : ℝ),
      StageInv Λ Λ' hvn lam' Ds (k + 1) hk1 wk1 →
      let j₀ : Fin n := ⟨k, hk_lt⟩
      let a := minZExp j₀ hk1
      ∑ i : Fin v, restrictLT (k + 1) (Ds i) * Poly.divZPow j₀ a (hk1 i) = 0 := by
    intro k hk_lt hk1 wk1 hinv
    let j₀ : Fin n := ⟨k, hk_lt⟩
    let a := minZExp j₀ hk1
    have hmul : (Poly.z j₀ : Poly (Fin n)) ^ a *
        ∑ i : Fin v, restrictLT (k + 1) (Ds i) * Poly.divZPow j₀ a (hk1 i) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin v, (Poly.z j₀ : Poly (Fin n)) ^ a *
              (restrictLT (k + 1) (Ds i) * Poly.divZPow j₀ a (hk1 i))
          = ∑ i : Fin v, restrictLT (k + 1) (Ds i) *
              ((Poly.z j₀ : Poly (Fin n)) ^ a * Poly.divZPow j₀ a (hk1 i)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin v, restrictLT (k + 1) (Ds i) * hk1 i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Poly.z_pow_mul_divZPow (fun α β hc => le_minZExp j₀ hk1 i α β hc)]
        _ = 0 := hinv.2.2.2.2.2
    exact Poly.eq_zero_of_z_pow_mul_eq_zero j₀ a hmul
  have step3 : ∀ (d : ℕ), d ≤ n →
      StageInv Λ Λ' hvn lam' Ds (n - d) (seq d).1 (seq d).2 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa [Nat.sub_zero] using step1
    | succ d ih =>
      intro hd1
      have hd : d ≤ n := Nat.le_of_succ_le hd1
      have hih := ih hd
      let k : ℕ := n - (d + 1)
      have hk_lt : k < n := by omega
      have hk1_eq : n - d = k + 1 := by omega
      rw [hk1_eq] at hih
      change StageInv Λ Λ' hvn lam' Ds k (stageStep Λ' k (seq d)).1 (stageStep Λ' k (seq d)).2
      simp only [stageStep]
      split_ifs
      let j₀ : Fin n := ⟨k, hk_lt⟩
      let a := minZExp j₀ (seq d).1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hnonneg : 0 ≤ (a : ℝ) * Λ'.recip j₀ :=
          mul_nonneg (Nat.cast_nonneg _) (Λ'.recip_pos j₀).le
        linarith [hih.1]
      · intro i
        exact isHolomorphic_restrictLT k ((hih.2.1 i).divZPow j₀ a)
      · intro i
        exact dependsOnZ_restrictLT k _
      · intro i
        have hhom_div := (hih.2.2.2.1 i).divZPow j₀ a
        rw [sub_sub] at hhom_div
        exact mem_Hclass_restrictLT k hhom_div
      · obtain ⟨i₀, α₀, β₀, hc₀, hα₀⟩ := exists_zcoeff_minZExp_eq j₀ (seq d).1 hih.2.2.2.2.1
        have hβ₀ : β₀ = 0 := (hih.2.1 i₀) α₀ β₀ hc₀
        let α₀' : Fin n → ℕ := Function.update α₀ j₀ 0
        have hdep_k : ∀ j : Fin n, ¬ j.val < k → α₀' j = 0 ∧ β₀ j = 0 := by
          intro j hj
          have hβj : β₀ j = 0 := congrFun hβ₀ j
          by_cases hjj₀ : j = j₀
          · subst hjj₀
            exact ⟨by simp [α₀'], hβj⟩
          · have hj_k1 : ¬ j.val < k + 1 := by
              intro hlt
              apply hjj₀
              ext
              dsimp [j₀]
              omega
            exact ⟨by simpa [α₀', hjj₀] using (hih.2.2.1 i₀ α₀ β₀ hc₀ j hj_k1).1, hβj⟩
        have hupd : Function.update α₀' j₀ (α₀' j₀ + a) = α₀ := by
          ext j
          by_cases hjj₀ : j = j₀
          · subst hjj₀
            simp [α₀', a, hα₀]
          · simp [α₀', hjj₀]
        refine ⟨i₀, ?_⟩
        intro hzero
        dsimp only at hzero
        have hc_zero : Poly.zcoeff (restrictLT k (Poly.divZPow j₀ a ((seq d).1 i₀))) α₀' β₀ = 0 := by
          rw [hzero, Poly.zcoeff_zero]
        rw [zcoeff_restrictLT] at hc_zero
        split_ifs at hc_zero
        rw [Poly.zcoeff_divZPow, hupd] at hc_zero
        exact hc₀ hc_zero
      · have heq2 := congrArg (restrictLT k) (step2 k hk_lt (seq d).1 (seq d).2 hih)
        rw [map_sum, map_zero] at heq2
        rw [← heq2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, restrictLT_restrictLT_of_le (Nat.le_succ k)]
  have step4 : ∃ d_stop : ℕ, d_stop ≤ n ∧
      (∃ i : Fin v, IsNonzeroConst ((seq d_stop).1 i)) ∧
      (∀ d : ℕ, d < d_stop → ¬ ∃ i : Fin v, IsNonzeroConst ((seq d).1 i)) := by
    classical
    have hn_inv := step3 n le_rfl
    rw [Nat.sub_self] at hn_inv
    obtain ⟨i₀, hi₀_nz⟩ := hn_inv.2.2.2.2.1
    have hex_stop : ∃ d : ℕ, ∃ i : Fin v, IsNonzeroConst ((seq d).1 i) :=
      ⟨n, i₀, isNonzeroConst_of_dependsOnZ_empty (hn_inv.2.2.1 i₀) hi₀_nz⟩
    refine ⟨Nat.find hex_stop, Nat.find_min' hex_stop ⟨i₀, isNonzeroConst_of_dependsOnZ_empty (hn_inv.2.2.1 i₀) hi₀_nz⟩,
      Nat.find_spec hex_stop, fun d hd => Nat.find_min hex_stop hd⟩
  obtain ⟨d_stop, hd_le, hex_const, hmin_stop⟩ := step4
  let k : ℕ := n - d_stop
  let hk : Fin v → Poly (Fin n) := (seq d_stop).1
  let wk : ℝ := (seq d_stop).2
  have hk_inv : StageInv Λ Λ' hvn lam' Ds k hk wk := step3 d_stop hd_le
  have step5 : ∃ (m : Fin v) (cm : ℂ), cm ≠ 0 ∧ hk m = MvPolynomial.C cm ∧
      (∀ i : Fin v, m < i → ¬ IsNonzeroConst (hk i)) ∧
      wk = Λ.recip ⟨m.val, lt_trans m.isLt hvn⟩ := by
    classical
    let S_const : Finset (Fin v) := Finset.univ.filter fun i : Fin v => IsNonzeroConst (hk i)
    obtain ⟨i_c, hi_c⟩ := hex_const
    have hS_ne : S_const.Nonempty := ⟨i_c, Finset.mem_filter.mpr ⟨Finset.mem_univ i_c, hi_c⟩⟩
    let m : Fin v := S_const.max' hS_ne
    have hm_mem : m ∈ S_const := Finset.max'_mem S_const hS_ne
    obtain ⟨cm, hcm_ne, hkm_eq⟩ := (Finset.mem_filter.mp hm_mem).2
    have hm_max : ∀ i : Fin v, m < i → ¬ IsNonzeroConst (hk i) := by
      intro i hmi hi_c'
      have hi_mem : i ∈ S_const := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_c'⟩
      exact absurd (Finset.le_max' S_const i hi_mem) (not_le_of_gt hmi)
    have hzc0 : Poly.zcoeff (hk m) 0 0 ≠ 0 := by
      rw [hkm_eq, Poly.zcoeff_C]
      simpa using hcm_ne
    have hwt0 := (mem_Hclass_iff.mp (hk_inv.2.2.2.1 m)) 0 0 hzc0
    rw [wt_zero] at hwt0
    refine ⟨m, cm, hcm_ne, hkm_eq, hm_max, by linarith⟩
  obtain ⟨m, cm, hcm_ne, hkm_eq, hm_max, hwk_eq⟩ := step5
  have step6 : ∀ i : Fin v, m < i → hk i = 0 := by
    intro i hmi
    by_contra hi_nz
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hi_nz
    have hzc : Poly.zcoeff (hk i) (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) ≠ 0 := by
      rw [Poly.zcoeff, Poly.biIdx_surj]
      exact MvPolynomial.mem_support_iff.mp hd
    have hwt := (mem_Hclass_iff.mp (hk_inv.2.2.2.1 i)) _ _ hzc
    have hnonneg : 0 ≤ wt Λ'.recip (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j)) :=
      wt_nonneg (fun j => (Λ'.recip_pos j).le) _ _
    rw [hwt, hwk_eq] at hnonneg
    have hinv_le : (Λ ⟨m.val, lt_trans m.isLt hvn⟩)⁻¹ ≤ (Λ ⟨i.val, lt_trans i.isLt hvn⟩)⁻¹ := by
      simpa [CnWeight.recip] using hnonneg
    have hlam_le1 : Λ ⟨i.val, lt_trans i.isLt hvn⟩ ≤ Λ ⟨m.val, lt_trans m.isLt hvn⟩ :=
      (inv_le_inv₀ (Λ.pos _) (Λ.pos _)).mp hinv_le
    have hlam_le2 : Λ ⟨m.val, lt_trans m.isLt hvn⟩ ≤ Λ ⟨i.val, lt_trans i.isLt hvn⟩ :=
      Λ.mono (Fin.le_of_lt hmi)
    have hlam_eq : Λ ⟨i.val, lt_trans i.isLt hvn⟩ = Λ ⟨m.val, lt_trans m.isLt hvn⟩ :=
      le_antisymm hlam_le1 hlam_le2
    have hhom0 : hk i ∈ Hclass Λ'.recip 0 := by
      have hi_hom := hk_inv.2.2.2.1 i
      rw [hwk_eq, CnWeight.recip_apply, CnWeight.recip_apply, hlam_eq, sub_self] at hi_hom
      exact hi_hom
    exact hm_max i hmi (isNonzeroConst_of_mem_Hclass_zero hhom0 hi_nz)
  have step7 : k < n → ∀ μ : Fin n, k ≤ μ.val → Λ ⟨m.val, lt_trans m.isLt hvn⟩ < Λ' μ := by
    intro hk_lt μ hkμ
    have hd_pos : 0 < d_stop := by omega
    have hd_prev_lt : d_stop - 1 < d_stop := by omega
    have hk1_not_stop := hmin_stop (d_stop - 1) hd_prev_lt
    have hk_eq_sub : n - ((d_stop - 1) + 1) = k := by omega
    have hseq_eq : seq d_stop = stageStep Λ' k (seq (d_stop - 1)) := by
      have hd_succ : d_stop = (d_stop - 1) + 1 := by omega
      conv_lhs => rw [hd_succ]
      change stageStep Λ' (n - ((d_stop - 1) + 1)) (seq (d_stop - 1)) = _
      rw [hk_eq_sub]
    let j₀ : Fin n := ⟨k, hk_lt⟩
    let hk1 := (seq (d_stop - 1)).1
    let wk1 := (seq (d_stop - 1)).2
    let a := minZExp j₀ hk1
    have hhk_eq : hk m = restrictLT k (Poly.divZPow j₀ a (hk1 m)) := by
      have h1 := congrArg Prod.fst hseq_eq
      change hk = (stageStep Λ' k (hk1, wk1)).1 at h1
      simp only [stageStep] at h1
      split_ifs at h1
      exact congrFun h1 m
    have hwk_step : wk = wk1 + (a : ℝ) * Λ'.recip j₀ := by
      have h2 := congrArg Prod.snd hseq_eq
      change wk = (stageStep Λ' k (hk1, wk1)).2 at h2
      simp only [stageStep] at h2
      split_ifs at h2
      exact h2
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have ha_eq : a = 0 := by omega
      have hdiv0 : Poly.divZPow j₀ 0 (hk1 m) = hk1 m := by
        simpa using Poly.z_pow_mul_divZPow (ι := Fin n) (i := j₀) (a := 0) (p := hk1 m)
          (fun _ _ _ => Nat.zero_le _)
      rw [ha_eq, hdiv0] at hhk_eq
      have hzc0 : Poly.zcoeff (hk1 m) 0 0 = cm := by
        have hzc_hk : Poly.zcoeff (hk m) 0 0 = cm := by
          rw [hkm_eq, Poly.zcoeff_C]
          simp
        rw [hhk_eq, zcoeff_restrictLT] at hzc_hk
        simpa using hzc_hk
      have hk1_inv := step3 (d_stop - 1) (by omega)
      have hzc0_ne : Poly.zcoeff (hk1 m) 0 0 ≠ 0 := by rw [hzc0]; exact hcm_ne
      have hwt0 := (mem_Hclass_iff.mp (hk1_inv.2.2.2.1 m)) 0 0 hzc0_ne
      rw [wt_zero] at hwt0
      have hhom0 : hk1 m ∈ Hclass Λ'.recip 0 := by
        have hm_hom := hk1_inv.2.2.2.1 m
        rw [← hwt0] at hm_hom
        exact hm_hom
      have hk1_nz : hk1 m ≠ 0 := by
        intro h0
        rw [h0, Poly.zcoeff_zero] at hzc0
        exact hcm_ne hzc0.symm
      exact hk1_not_stop ⟨m, isNonzeroConst_of_mem_Hclass_zero hhom0 hk1_nz⟩
    have hlam'_pos : 0 < lam' := lt_of_lt_of_le (Λ.pos ⟨v - 1, by omega⟩) hlam'
    have hk1_inv := step3 (d_stop - 1) (by omega)
    have hwk1_ge : 0 < wk1 := lt_of_lt_of_le (inv_pos.mpr hlam'_pos) hk1_inv.1
    have ha_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    have hrecip_j0_pos : 0 < Λ'.recip j₀ := Λ'.recip_pos j₀
    have hwk_gt : Λ'.recip j₀ < wk := by
      have hmul_ge : Λ'.recip j₀ ≤ (a : ℝ) * Λ'.recip j₀ := by
        simpa using mul_le_mul_of_nonneg_right ha_real hrecip_j0_pos.le
      linarith
    rw [hwk_eq, CnWeight.recip_apply, CnWeight.recip_apply] at hwk_gt
    have hlt_j0 : Λ ⟨m.val, lt_trans m.isLt hvn⟩ < Λ' j₀ :=
      (inv_lt_inv₀ (Λ'.pos j₀) (Λ.pos _)).mp hwk_gt
    exact lt_of_lt_of_le hlt_j0 (Λ'.mono hkμ)
  have step8 : ∃ (q : ℕ) (hq1 : 1 ≤ q) (hqv : q ≤ v),
      q ≤ k ∧ m.val < q ∧
      Λ ⟨q - 1, by omega⟩ = Λ ⟨m.val, lt_trans m.isLt hvn⟩ ∧
      ((∀ μ : Fin n, q ≤ μ.val → Λ ⟨q - 1, by omega⟩ < Λ' μ) ∨
        (q = v ∧ Λ ⟨v - 1, by omega⟩ = lam')) := by
    let lamM : ℝ := Λ ⟨m.val, lt_trans m.isLt hvn⟩
    have hm_le_v1 : m.val ≤ v - 1 := by omega
    have hlamM_le_lam' : lamM ≤ lam' :=
      (Λ.mono (show (⟨m.val, lt_trans m.isLt hvn⟩ : Fin n) ≤ ⟨v - 1, by omega⟩ from hm_le_v1)).trans
        hlam'
    by_cases hlt : lamM < lam'
    · have hk_lt_n : k < n := by
        by_contra hkn
        have hk_eq_n : k = n := le_antisymm (Nat.sub_le n d_stop) (not_lt.mp hkn)
        have hd0 : d_stop = 0 := by omega
        have hwk_n : wk = (lam')⁻¹ := by
          simp only [wk, hd0, seq, stageSeq]
          rfl
        rw [hwk_eq, CnWeight.recip_apply] at hwk_n
        have hlamM_eq : lamM = lam' := inv_inj.mp hwk_n
        linarith
      classical
      let S_eq : Finset (Fin v) :=
        Finset.univ.filter fun j : Fin v => Λ ⟨j.val, lt_trans j.isLt hvn⟩ = lamM
      have hm_S : m ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩
      have hS_ne : S_eq.Nonempty := ⟨m, hm_S⟩
      let jmax : Fin v := S_eq.max' hS_ne
      have hjmax_eq : Λ ⟨jmax.val, lt_trans jmax.isLt hvn⟩ = lamM :=
        (Finset.mem_filter.mp (Finset.max'_mem S_eq hS_ne)).2
      have hm_le_jmax : m ≤ jmax := Finset.le_max' S_eq m hm_S
      let q : ℕ := jmax.val + 1
      have hq1 : 1 ≤ q := by omega
      have hqv : q ≤ v := jmax.isLt
      have hmq : m.val < q := by
        have : m.val ≤ jmax.val := hm_le_jmax
        omega
      have hΛqm : Λ ⟨q - 1, by omega⟩ = lamM := by
        have hidx : (⟨q - 1, by omega⟩ : Fin n) = ⟨jmax.val, lt_trans jmax.isLt hvn⟩ := by
          ext; dsimp [q]
        rw [hidx, hjmax_eq]
      have hqk : q ≤ k := by
        by_contra hnot
        have hk_le_jmax : k ≤ jmax.val := by omega
        have hlt_jmax := step7 hk_lt_n ⟨jmax.val, lt_trans jmax.isLt hvn⟩ hk_le_jmax
        have hΛ'_jmax : Λ' ⟨jmax.val, lt_trans jmax.isLt hvn⟩ = lamM := by
          rw [hΛ']
          split_ifs
          · exact hjmax_eq
          · exact False.elim (‹¬ jmax.val < v› jmax.isLt)
        rw [hΛ'_jmax] at hlt_jmax
        exact lt_irrefl lamM hlt_jmax
      have hI : ∀ μ : Fin n, q ≤ μ.val → Λ ⟨q - 1, by omega⟩ < Λ' μ := by
        intro μ hqμ
        rw [hΛqm]
        by_cases hμv : μ.val < v
        · rw [hΛ']
          split_ifs
          let μv : Fin v := ⟨μ.val, hμv⟩
          have hjmax_lt_μv : jmax < μv := by
            change jmax.val < μ.val
            omega
          have hμ_ne : Λ μ ≠ lamM := by
            intro heq
            have hmem : μv ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ μv, heq⟩
            exact absurd (Finset.le_max' S_eq μv hmem) (not_le_of_gt hjmax_lt_μv)
          have hμ_ge : lamM ≤ Λ μ := by
            rw [← hjmax_eq]
            exact Λ.mono (by change jmax.val ≤ μ.val; omega)
          exact lt_of_le_of_ne hμ_ge hμ_ne.symm
        · rw [hΛ']
          split_ifs
          exact hlt
      exact ⟨q, hq1, hqv, hqk, hmq, hΛqm, Or.inl hI⟩
    · have hlamM_eq : lamM = lam' := le_antisymm hlamM_le_lam' (not_lt.mp hlt)
      have hΛv1_eq : Λ ⟨v - 1, by omega⟩ = lam' := by
        have h1 : lamM ≤ Λ ⟨v - 1, by omega⟩ :=
          Λ.mono (show (⟨m.val, lt_trans m.isLt hvn⟩ : Fin n) ≤ ⟨v - 1, by omega⟩ from hm_le_v1)
        linarith
      have hk_eq_n : k = n := by
        by_contra hkn
        have hk_lt_n : k < n := lt_of_le_of_ne (Nat.sub_le n d_stop) hkn
        have hlt_k := step7 hk_lt_n ⟨k, hk_lt_n⟩ (le_refl k)
        have hΛ'_le : Λ' ⟨k, hk_lt_n⟩ ≤ lam' := by
          rw [hΛ']
          split_ifs with hkv
          · have hkv' : k < v := hkv
            exact (Λ.mono (show (⟨k, hk_lt_n⟩ : Fin n) ≤ ⟨v - 1, by omega⟩ by
              change k ≤ v - 1; omega)).trans hlam'
          · exact le_rfl
        linarith
      have hvk : v ≤ k := by rw [hk_eq_n]; exact hvn.le
      refine ⟨v, hv1, le_rfl, hvk, m.isLt, hΛv1_eq.trans hlamM_eq.symm, Or.inr ⟨rfl, hΛv1_eq⟩⟩
  obtain ⟨q, hq1, hqv, hqk, hmq, hΛqm, hI_or_II⟩ := step8
  let μq : CnWeight q :=
    { val := fun i => Λ ⟨i.val, by omega⟩
      one_le := fun i => Λ.one_le ⟨i.val, by omega⟩
      mono := fun i j hij => Λ.mono hij }
  have step9 : ∃ gtilde : Fin q → Poly (Fin q),
      gtilde ⟨m.val, hmq⟩ = 1 ∧
      (∀ i : Fin q, (gtilde i).IsHolomorphic) ∧
      (∀ i : Fin q, gtilde i ∈ Hclass μq.recip (μq.recip i - μq.recip ⟨q - 1, by omega⟩)) ∧
      (let s_q : Cn q → ℂ := fun u =>
        Poly.toFn s (Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0)
       ∀ u : Cn q, ∑ i : Fin q, dz i s_q u * Poly.toFn (gtilde i) u = 0) := by
    let gtilde : Fin q → Poly (Fin q) :=
      fun i => cm⁻¹ • projPolyQ (hk ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)
    refine ⟨gtilde, ?_, ?_, ?_, ?_⟩
    · change cm⁻¹ • projPolyQ (hk m) = 1
      rw [hkm_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def,
        ← map_mul, inv_mul_cancel₀ hcm_ne, map_one]
    · intro i
      exact (isHolomorphic_projPolyQ (hk_inv.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)).smul cm⁻¹
    · intro i
      have hμ_eq : ∀ j : Fin q,
          μq.recip j = Λ'.recip ⟨j.val, lt_of_lt_of_le j.isLt (lt_of_le_of_lt hqv hvn).le⟩ := by
        intro j
        have hjv : j.val < v := lt_of_lt_of_le j.isLt hqv
        simp only [μq, CnWeight.recip_apply, hΛ']
        split_ifs
        rfl
      have hproj := mem_Hclass_projPolyQ (lt_of_le_of_lt hqv hvn).le hμ_eq
        (hk_inv.2.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)
      have hwt_eq : Λ.recip ⟨i.val, lt_trans (lt_of_lt_of_le i.isLt hqv) hvn⟩ - wk =
          μq.recip i - μq.recip ⟨q - 1, by omega⟩ := by
        rw [hwk_eq]
        simp only [μq, CnWeight.recip_apply, hΛqm]
      rw [hwt_eq] at hproj
      exact Hclass.smul cm⁻¹ hproj
    · dsimp only
      intro u
      have hproj_sum := congrArg (projPolyQ (n := n) (q := q)) hk_inv.2.2.2.2.2
      rw [map_sum, map_zero] at hproj_sum
      have hproj_q : ∑ i : Fin q,
          projPolyQ (q := q) (Ds ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩) *
            projPolyQ (q := q) (hk ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩) = 0 := by
        have hsub : ∀ i : Fin v,
            projPolyQ (q := q) (restrictLT k (Ds i) * hk i) =
              projPolyQ (q := q) (Ds i) * projPolyQ (q := q) (hk i) := by
          intro i
          rw [map_mul, projPolyQ_restrictLT_of_le hqk]
        simp_rw [hsub] at hproj_sum
        let emb : Fin q ↪ Fin v := ⟨Fin.castLE hqv, Fin.castLE_injective hqv⟩
        have hsum_emb : ∑ i : Fin v, projPolyQ (q := q) (Ds i) * projPolyQ (q := q) (hk i) =
            ∑ i ∈ Finset.univ.map emb, projPolyQ (q := q) (Ds i) * projPolyQ (q := q) (hk i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
          have hmi : m < i := by
            change m.val < i.val
            by_contra hle
            have hiq : i.val < q := by omega
            exact hi_not (Finset.mem_map.mpr ⟨⟨i.val, hiq⟩, Finset.mem_univ _, by ext; rfl⟩)
          rw [step6 i hmi, map_zero, mul_zero]
        rw [hsum_emb, Finset.sum_map] at hproj_sum
        exact hproj_sum
      have heval_q := congrArg (fun P : Poly (Fin q) => Poly.toFn P u) hproj_q
      rw [Poly.toFn_sum, Poly.toFn_zero_poly] at heval_q
      have hsmul_q := congrArg (cm⁻¹ * ·) heval_q
      rw [mul_zero, Finset.mul_sum] at hsmul_q
      trans ∑ i : Fin q, cm⁻¹ * Poly.toFn (projPolyQ (q := q) (Ds ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩) *
        projPolyQ (q := q) (hk ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)) u
      swap
      · exact hsmul_q
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq_eq : (fun v : Cn q =>
          Poly.toFn s (Cn.mk fun j : Fin n => if hj : j.val < q then v ⟨j.val, hj⟩ else 0)) =
          Poly.toFn s ∘ embedQCLM n q := by
        funext v
        rw [Function.comp_apply, embedQCLM_apply]
        rfl
      rw [hsq_eq, dz_comp_clm (embedQCLM n q) (Poly.differentiable_toFn s) i
        ⟨i.val, lt_of_lt_of_le i.isLt (lt_of_le_of_lt hqv hvn).le⟩
        (embedQCLM_e (lt_of_le_of_lt hqv hvn).le i) u]
      rw [Poly.dz_toFn ⟨i.val, lt_of_lt_of_le i.isLt (lt_of_le_of_lt hqv hvn).le⟩ s,
        embedQCLM_apply, ← toFn_projPolyQ]
      rw [Poly.toFn_mul]
      have hgtilde_fn : Poly.toFn (gtilde i) u =
          cm⁻¹ * Poly.toFn (projPolyQ (q := q) (hk ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)) u := by
        simp only [gtilde, Algebra.smul_def, MvPolynomial.algebraMap_eq, Poly.toFn_mul, Poly.toFn_C]
      rw [hgtilde_fn]
      change Poly.toFn (projPolyQ (q := q) (Ds ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)) u *
          (cm⁻¹ * Poly.toFn (projPolyQ (q := q) (hk ⟨i.val, lt_of_lt_of_le i.isLt hqv⟩)) u) = _
      ring
  obtain ⟨gtilde, hgtilde_m, hgtilde_hol, hgtilde_hom, hgtilde_pde⟩ := step9
  have step10 : ∃ (π : Equiv.Perm (Fin q)) (g : Fin q → Poly (Fin q)),
      (∀ i : Fin q, Λ ⟨(π i).val, by omega⟩ = Λ ⟨i.val, by omega⟩) ∧
      (π = Equiv.refl (Fin q) ∨ ∃ a b : Fin q, π = Equiv.swap a b) ∧
      (∀ i : Fin q, (g i).IsHolomorphic) ∧
      g ⟨q - 1, by omega⟩ = 1 ∧
      (∀ i : Fin q, g i ∈ Hclass μq.recip (μq.recip i - μq.recip ⟨q - 1, by omega⟩)) ∧
      (let P_pi : Cn q → Cn q := fun u => Cn.mk fun i => u (π i)
       let s_q : Cn q → ℂ := fun u =>
         Poly.toFn s (Cn.mk fun j : Fin n => if hj : j.val < q then u ⟨j.val, hj⟩ else 0)
       let ς : Cn q → ℂ := s_q ∘ P_pi
       (∃ Q : Poly (Fin q), Poly.toFn Q = ς) ∧
       (∀ u : Cn q, ∑ i : Fin q, dz i ς u * Poly.toFn (g i) u = 0)) := by
    let m' : Fin q := ⟨m.val, hmq⟩
    let q' : Fin q := ⟨q - 1, by omega⟩
    let π : Equiv.Perm (Fin q) := Equiv.swap m' q'
    let g : Fin q → Poly (Fin q) := fun i => permPoly π (gtilde (π i))
    have hπ_wt : ∀ i : Fin q, Λ ⟨(π i).val, by omega⟩ = Λ ⟨i.val, by omega⟩ := by
      intro i
      by_cases him : i = m'
      · subst him
        have hπm : π m' = q' := Equiv.swap_apply_left m' q'
        have hidx : (⟨(π m').val, by omega⟩ : Fin n) = ⟨q'.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val : Fin q → ℕ) hπm)
        rw [hidx]
        exact hΛqm
      · by_cases hiq : i = q'
        · subst hiq
          have hπq : π q' = m' := Equiv.swap_apply_right m' q'
          have hidx : (⟨(π q').val, by omega⟩ : Fin n) = ⟨m'.val, by omega⟩ :=
            Fin.ext (congrArg (Fin.val : Fin q → ℕ) hπq)
          rw [hidx]
          exact hΛqm.symm
        · have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne him hiq
          have hidx : (⟨(π i).val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
            Fin.ext (congrArg (Fin.val : Fin q → ℕ) hπi)
          rw [hidx]
    have hμq_perm : ∀ i : Fin q, μq.recip (π i) = μq.recip i := by
      intro i
      simp only [μq, CnWeight.recip_apply, hπ_wt i]
    refine ⟨π, g, hπ_wt, Or.inr ⟨m', q', rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      exact isHolomorphic_permPoly π (hgtilde_hol (π i))
    · simp only [g]
      have hπq : π q' = m' := Equiv.swap_apply_right m' q'
      change permPoly π (gtilde (π q')) = 1
      rw [hπq, hgtilde_m, map_one]
    · intro i
      have hi_hom := hgtilde_hom (π i)
      rw [hμq_perm i] at hi_hom
      exact mem_Hclass_permPoly π hμq_perm hi_hom
    · refine ⟨⟨permPoly π (projPolyQ s), ?_⟩, ?_⟩
      · funext u
        rw [toFn_permPoly, toFn_projPolyQ]
        rfl
      · intro u
        let s_q : Cn q → ℂ := fun v =>
          Poly.toFn s (Cn.mk fun j : Fin n => if hj : j.val < q then v ⟨j.val, hj⟩ else 0)
        have hsq_poly : s_q = Poly.toFn (projPolyQ (q := q) s) := by
          funext v
          rw [toFn_projPolyQ]
          rfl
        have hsq_diff : Differentiable ℝ s_q := by
          rw [hsq_poly]
          exact Poly.differentiable_toFn (projPolyQ s)
        have hP_eq : (fun v : Cn q => Cn.mk fun i => v (π i)) = permCLM π := by
          funext v
          exact (permCLM_apply π v).symm
        have hcomp_eq : (s_q ∘ fun v : Cn q => Cn.mk fun i => v (π i)) = s_q ∘ permCLM π := by
          rw [hP_eq]
        have hπ_symm : ∀ i : Fin q, π.symm i = π i := by
          intro i
          change (Equiv.swap m' q').symm i = Equiv.swap m' q' i
          rw [Equiv.symm_swap]
        have hsum_rew :
            (∑ i : Fin q, dz i (s_q ∘ fun v => Cn.mk fun i => v (π i)) u * Poly.toFn (g i) u) =
              ∑ i : Fin q, dz (π i) s_q (Cn.mk fun j => u (π j)) *
                Poly.toFn (gtilde (π i)) (Cn.mk fun j => u (π j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcomp_eq, dz_comp_clm (permCLM π) hsq_diff i (π.symm i) (permCLM_e π i) u,
            permCLM_apply, hπ_symm i, toFn_permPoly]
        rw [hsum_rew]
        rw [Equiv.sum_comp π (fun j : Fin q =>
          dz j s_q (Cn.mk fun k => u (π k)) * Poly.toFn (gtilde j) (Cn.mk fun k => u (π k)))]
        exact hgtilde_pde (Cn.mk fun k => u (π k))
  obtain ⟨π, g, hπ_wt, hπ_swap, hg_hol, hg_q, hg_hom, hQ_ex, hg_pde⟩ := step10
  exact ⟨q, hq1, hqv, π, μq, g, hπ_wt, hπ_swap, fun _ => rfl, hg_hol, hg_q, hg_hom,
    ⟨hQ_ex, hg_pde⟩, hI_or_II⟩

end Catlin.C84.W2

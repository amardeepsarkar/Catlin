import Mathlib
import Catlin.C84.W3c.MapPhi
import Catlin.C84.W3c.IndexJ
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W3a.LeviOnM
import Catlin.C84.W4a.LevelPredicate
import Catlin.DF78.W3b.GraphData
import Catlin.Cited.PolyIdentity
import Catlin.Cited.MatrixInverse

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

open scoped ComplexConjugate

private noncomputable def substVar {n m : ℕ} (F : Fin n → Poly (Fin m)) :
    Fin n ⊕ Fin n → Poly (Fin m) :=
  Sum.elim F (fun i => Poly.conjPoly (F i))

private noncomputable def substPoly {n m : ℕ} (F : Fin n → Poly (Fin m)) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin m) :=
  MvPolynomial.aeval (substVar F)

private theorem toFn_substPoly {n m : ℕ} (F : Fin n → Poly (Fin m))
    (q : Poly (Fin n)) (u : Cn m) :
    Poly.toFn (substPoly F q) u = Poly.toFn q (Cn.mk fun i => Poly.toFn (F i) u) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp [substPoly, Poly.toFn, Poly.zeval]
  | add p r hp hr =>
      simp only [map_add, Poly.toFn, Poly.zeval_add] at hp hr ⊢
      rw [hp, hr]
  | mul_X p s hp =>
      simp only [map_mul, Poly.toFn, Poly.zeval_mul] at hp ⊢
      rw [hp]
      congr 1
      rw [substPoly, MvPolynomial.aeval_X]
      cases s with
      | inl i =>
          simp [substVar, Poly.zeval]
      | inr i =>
          rw [substVar, Sum.elim_inr]
          change Poly.toFn (Poly.conjPoly (F i)) u =
            Poly.zeval (Poly.zbar i) fun j => Poly.toFn (F j) u
          rw [Poly.zeval_zbar]
          exact Poly.toFn_conjPoly (F i) u

private theorem hclass_pow {m : ℕ} {μ : Fin m → ℝ} {s : ℝ} {p : Poly (Fin m)}
    (hp : p ∈ Hclass μ s) (k : ℕ) : p ^ k ∈ Hclass μ ((k : ℝ) * s) := by
  induction k with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μ μ)
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact Hclass.mul ih hp

private theorem mem_Hclass_substPoly {n m : ℕ} {μ : Fin n → ℝ} {μ' : Fin m → ℝ}
    {F : Fin n → Poly (Fin m)} (hF : ∀ i : Fin n, F i ∈ Hclass μ' (μ i))
    {t : ℝ} {q : Poly (Fin n)} (hq : q ∈ Hclass μ t) :
    substPoly F q ∈ Hclass μ' t := by
  classical
  have hvar : ∀ s : Fin n ⊕ Fin n, substVar F s ∈ Hclass μ' (Sum.elim μ μ s) := by
    rintro (i | i)
    · exact hF i
    · exact Poly.IsHomog.conjPoly (hF i)
  rw [q.as_sum, map_sum]
  have hsum : ∀ S : Finset ((Fin n ⊕ Fin n) →₀ ℕ),
      (∀ d ∈ S, d ∈ q.support) →
      (∑ d ∈ S, substPoly F (MvPolynomial.monomial d (q.coeff d))) ∈ Hclass μ' t := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
        simpa using zero_mem_Hclass μ' t
    | insert d S hds ih =>
        rw [Finset.sum_insert hds]
        refine Hclass.add ?_ (ih fun d' hd' => hS d' (Finset.mem_insert_of_mem hd'))
        have hd_supp : d ∈ q.support := hS d (Finset.mem_insert_self d S)
        have hd_wt : Finsupp.weight (Sum.elim μ μ) d = t :=
          hq (MvPolynomial.mem_support_iff.mp hd_supp)
        rw [substPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          MvPolynomial.C_mul', Finsupp.prod]
        refine Hclass.smul (q.coeff d) ?_
        have hprod : ∀ T : Finset (Fin n ⊕ Fin n),
            (∏ s ∈ T, (substVar F s) ^ d s) ∈
              Hclass μ' (∑ s ∈ T, (d s : ℝ) * Sum.elim μ μ s) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
              simp only [Finset.prod_empty, Finset.sum_empty]
              exact MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μ' μ')
          | insert s T hsT ihT =>
              rw [Finset.prod_insert hsT, Finset.sum_insert hsT]
              exact Hclass.mul (hclass_pow (hvar s) (d s)) ihT
        have hp_wt := hprod d.support
        have hwt_eq : (∑ s ∈ d.support, (d s : ℝ) * Sum.elim μ μ s) = t := by
          rw [← hd_wt, Finsupp.weight_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [nsmul_eq_mul]
        rwa [hwt_eq] at hp_wt
  exact hsum q.support fun _ hd => hd

private theorem dependsOnZ_iff_vars {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)} :
    W2.DependsOnZ S p ↔ ∀ s ∈ p.vars, Sum.elim (· ∈ S) (· ∈ S) s := by
  classical
  constructor
  · intro hp s hs
    obtain ⟨d, hd, hds⟩ := (MvPolynomial.mem_vars_iff_mem_support s).mp hs
    let α : Fin m → ℕ := fun i => d (Sum.inl i)
    let β : Fin m → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff p α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    rcases s with i | i
    · simp only [Sum.elim_inl]
      by_contra hiS
      exact Finsupp.mem_support_iff.mp hds (hp α β hc i hiS).1
    · simp only [Sum.elim_inr]
      by_contra hiS
      exact Finsupp.mem_support_iff.mp hds (hp α β hc i hiS).2
  · intro hp α β hc i hiS
    have hd : Poly.biIdx α β ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
    have hnl : Sum.inl i ∉ p.vars := fun h => hiS (hp (Sum.inl i) h)
    have hnr : Sum.inr i ∉ p.vars := fun h => hiS (hp (Sum.inr i) h)
    exact ⟨by simpa [Poly.biIdx_inl] using MvPolynomial.mem_support_notMem_vars_zero hd hnl,
      by simpa [Poly.biIdx_inr] using MvPolynomial.mem_support_notMem_vars_zero hd hnr⟩

private theorem dependsOnZ_conjPoly {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)}
    (hp : W2.DependsOnZ S p) : W2.DependsOnZ S (Poly.conjPoly p) := by
  intro α β hc i hiS
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff p β α ≠ 0 := fun h0 => hc (by simp [h0])
  have h := hp β α hc' i hiS
  exact ⟨h.2, h.1⟩

private theorem dependsOnZ_substPoly {n m : ℕ} {U : Set (Fin n)} {V : Set (Fin m)}
    {q : Poly (Fin n)} (hq : W2.DependsOnZ U q)
    {F : Fin n → Poly (Fin m)} (hF : ∀ i ∈ U, W2.DependsOnZ V (F i)) :
    W2.DependsOnZ V (substPoly F q) := by
  classical
  rw [dependsOnZ_iff_vars] at hq ⊢
  intro s hs
  rw [substPoly, MvPolynomial.aeval_eq_bind₁] at hs
  obtain ⟨v, hv, hsv⟩ := MvPolynomial.mem_vars_bind₁ (substVar F) q hs
  have hvU := hq v hv
  rcases v with i | i
  · have hFi : W2.DependsOnZ V (F i) := hF i hvU
    rw [dependsOnZ_iff_vars] at hFi
    exact hFi s (by simpa [substVar] using hsv)
  · have hFi : W2.DependsOnZ V (Poly.conjPoly (F i)) := dependsOnZ_conjPoly (hF i hvU)
    rw [dependsOnZ_iff_vars] at hFi
    exact hFi s (by simpa [substVar] using hsv)

private theorem pderivZ_eq_zero_of_notMem_dependsOnZ {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)}
    (hp : W2.DependsOnZ S p) {b : Fin m} (hb : b ∉ S) :
    MvPolynomial.pderiv (Sum.inl b) p = 0 := by
  rw [dependsOnZ_iff_vars] at hp
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  exact hb (hp (Sum.inl b) hmem)

private noncomputable def realSubstXY (m : ℕ) :
    Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  Sum.elim
    (fun r => MvPolynomial.X (Sum.inl r) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r))
    (fun r => MvPolynomial.X (Sum.inl r) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r))

private noncomputable def polyToRealMv {m : ℕ} (p : Poly (Fin m)) :
    MvPolynomial (Fin m ⊕ Fin m) ℝ :=
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  ∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re

private theorem eval_polyToRealMv {m : ℕ} (p : Poly (Fin m)) (u : Cn m) :
    MvPolynomial.eval (Sum.elim (fun r => (u r).re) (fun r => (u r).im)) (polyToRealMv p) =
      (Poly.toFn p u).re := by
  classical
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  let realCoordsU : Fin m ⊕ Fin m → ℝ := Sum.elim (fun r => (u r).re) (fun r => (u r).im)
  let xyC : Fin m ⊕ Fin m → ℂ := fun s => (realCoordsU s : ℂ)
  have hrC : MvPolynomial.eval xyC rC = Poly.toFn p u := by
    change MvPolynomial.eval xyC (MvPolynomial.aeval (realSubstXY m) p) =
      MvPolynomial.eval (Sum.elim (fun j => u j) (fun j => conj (u j))) p
    have hcomp : (MvPolynomial.eval xyC).comp (MvPolynomial.aeval (realSubstXY m)).toRingHom =
        MvPolynomial.eval (Sum.elim (fun j => u j) (fun j => conj (u j))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro s
        cases s with
        | inl r =>
            simp only [RingHom.coe_comp, Function.comp_apply, realSubstXY, Sum.elim_inl,
              MvPolynomial.eval_X, xyC, realCoordsU]
            apply Complex.ext <;> simp
        | inr r =>
            simp only [RingHom.coe_comp, Function.comp_apply, realSubstXY, Sum.elim_inr,
              MvPolynomial.eval_X, xyC, realCoordsU]
            apply Complex.ext <;> simp
    exact RingHom.congr_fun hcomp p
  rw [← hrC]
  change MvPolynomial.eval realCoordsU
      (∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re) =
    (MvPolynomial.eval xyC rC).re
  conv_rhs => rw [rC.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod : (d.prod fun s e => (realCoordsU s : ℂ) ^ e) =
      ((d.prod fun s e => realCoordsU s ^ e : ℝ) : ℂ) := by
    simp [Finsupp.prod]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem vars_polyToRealMv {m : ℕ} {S : Set (Fin m)} {p : Poly (Fin m)}
    (hp : W2.DependsOnZ S p) :
    ∀ s ∈ (polyToRealMv p).vars, Sum.elim (· ∈ S) (· ∈ S) s := by
  classical
  let rC : MvPolynomial (Fin m ⊕ Fin m) ℂ := MvPolynomial.aeval (realSubstXY m) p
  intro s hs
  have hs_sum : s ∈ (∑ d ∈ rC.support, MvPolynomial.monomial d (rC.coeff d).re).vars := hs
  have hs_bi : s ∈ rC.support.biUnion fun d => (MvPolynomial.monomial d (rC.coeff d).re).vars :=
    MvPolynomial.vars_sum_subset _ _ hs_sum
  obtain ⟨d, hd, hsd⟩ := Finset.mem_biUnion.mp hs_bi
  have hs_d : s ∈ d.support := by
    by_cases hc0 : (rC.coeff d).re = 0
    · simp [hc0] at hsd
    · simpa [MvPolynomial.vars_monomial hc0] using hsd
  have hs_rC : s ∈ rC.vars := (MvPolynomial.mem_vars_iff_mem_support s).mpr ⟨d, hd, hs_d⟩
  dsimp only [rC] at hs_rC
  rw [MvPolynomial.aeval_eq_bind₁] at hs_rC
  obtain ⟨v, hv, hsv⟩ := MvPolynomial.mem_vars_bind₁ (realSubstXY m) p hs_rC
  rw [dependsOnZ_iff_vars] at hp
  have hvS := hp v hv
  rcases v with r | r
  · have hv' : s ∈ (MvPolynomial.X (Sum.inl r) +
        MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r) :
        MvPolynomial (Fin m ⊕ Fin m) ℂ).vars := by
      simpa [realSubstXY] using hsv
    have hv'' := MvPolynomial.vars_add_subset _ _ hv'
    rcases Finset.mem_union.mp hv'' with h1 | h2
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
      subst h1; exact hvS
    · have h2' := MvPolynomial.vars_mul _ _ h2
      simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
        Finset.mem_singleton] at h2'
      subst h2'; exact hvS
  · have hv' : s ∈ (MvPolynomial.X (Sum.inl r) +
        -(MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr r)) :
        MvPolynomial (Fin m ⊕ Fin m) ℂ).vars := by
      simpa [realSubstXY, sub_eq_add_neg] using hsv
    have hv'' := MvPolynomial.vars_add_subset _ _ hv'
    rcases Finset.mem_union.mp hv'' with h1 | h2
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
      subst h1; exact hvS
    · rw [MvPolynomial.vars_neg] at h2
      have h2' := MvPolynomial.vars_mul _ _ h2
      simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
        Finset.mem_singleton] at h2'
      subst h2'; exact hvS

private noncomputable def imPoly {N : ℕ} (_hN : 0 < N) (r : Fin N) :
    MvPolynomial (Fin (N - 1) ⊕ Fin (N + 1)) ℝ :=
  if hr : r.val < N - 1 then
    MvPolynomial.X (Sum.inr ⟨r.val, by omega⟩)
  else
    MvPolynomial.X (Sum.inr ⟨N, by omega⟩)

private noncomputable def rePolyStep {N : ℕ} (hN : 0 < N)
    (σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ) (k : ℕ) :
    Fin N → MvPolynomial (Fin (N - 1) ⊕ Fin (N + 1)) ℝ :=
  Nat.rec
    (fun _ => MvPolynomial.X (Sum.inr ⟨N - 1, by omega⟩))
    (fun _ prev r =>
      if hr : r.val < N - 1 then
        MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.X (Sum.inl ⟨r.val, hr⟩) -
            MvPolynomial.aeval (Sum.elim prev (imPoly hN)) (σRe ⟨r.val, hr⟩))
      else
        MvPolynomial.X (Sum.inr ⟨N - 1, by omega⟩))
    k

private theorem rePolyStep_zero {N : ℕ} (hN : 0 < N)
    (σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ) (r : Fin N) :
    rePolyStep hN σRe 0 r = MvPolynomial.X (Sum.inr ⟨N - 1, by omega⟩) :=
  rfl

private theorem rePolyStep_succ {N : ℕ} (hN : 0 < N)
    (σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ) (k : ℕ) (r : Fin N) :
    rePolyStep hN σRe (k + 1) r =
      if hr : r.val < N - 1 then
        MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.X (Sum.inl ⟨r.val, hr⟩) -
            MvPolynomial.aeval (Sum.elim (rePolyStep hN σRe k) (imPoly hN)) (σRe ⟨r.val, hr⟩))
      else
        MvPolynomial.X (Sum.inr ⟨N - 1, by omega⟩) :=
  rfl

private theorem rePolyStep_eq_of_eq {N : ℕ} (hN : 0 < N)
    (σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    rePolyStep hN σRe k₁ = rePolyStep hN σRe k₂ :=
  hk ▸ rfl

private theorem rePolyStep_last {N : ℕ} (hN : 0 < N)
    (σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ) (k : ℕ) :
    rePolyStep hN σRe k ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ =
      MvPolynomial.X (Sum.inr ⟨N - 1, by omega⟩) := by
  cases k with
  | zero => exact rePolyStep_zero hN σRe _
  | succ k =>
      rw [rePolyStep_succ]
      simp

private theorem rePolyStep_eq_of_le {N : ℕ} (hN : 0 < N)
    {σRe : Fin (N - 1) → MvPolynomial (Fin N ⊕ Fin N) ℝ}
    (hvars : ∀ a : Fin (N - 1), ∀ s ∈ (σRe a).vars,
      Sum.elim (fun r' : Fin N => a.val < r'.val) (fun r' : Fin N => a.val < r'.val) s) :
    ∀ k m : ℕ, k ≤ m → ∀ r : Fin N, N - 1 - r.val ≤ k →
      rePolyStep hN σRe m r = rePolyStep hN σRe k r := by
  intro k
  induction k with
  | zero =>
      intro m _ r hr0
      have hge : ¬ (r.val < N - 1) := by omega
      cases m with
      | zero => rfl
      | succ m =>
          rw [rePolyStep_succ, rePolyStep_zero]
          simp [hge]
  | succ k ih =>
      intro m hkm r hrk
      cases m with
      | zero => omega
      | succ m =>
          have hkm' : k ≤ m := Nat.le_of_succ_le_succ hkm
          rw [rePolyStep_succ, rePolyStep_succ]
          by_cases hr : r.val < N - 1
          · simp only [hr, ↓reduceDIte]
            congr 2
            apply MvPolynomial.hom_congr_vars
            · ext x; simp
            · intro s hs _
              have hsv := hvars ⟨r.val, hr⟩ s hs
              rcases s with r' | r'
              · simp only [Sum.elim_inl] at hsv
                have hr'k : N - 1 - r'.val ≤ k := by omega
                simpa using ih m hkm' r' hr'k
              · simp
            · rfl
          · simp [hr]

private theorem indexJ_aux {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let J' := orbitIdxJPrime Λ.recip L_n
    let hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    J.orderEmbOfFin rfl ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩ = ⟨n - 1, hT.hv⟩ ∧
    (∀ a : Fin (J.card - 1),
      J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1)) ∈ J') ∧
    (∀ k ∈ J', p + 1 ≤ k.val ∧ k.val < n - 1) ∧
    (∃ jMap : Fin (orbitDim L_n - 2) → Fin n,
      J' = Finset.univ.image jMap ∧
      orbitIdx Λ.recip L_n =
        insert (evenCoordIdx ⟨n - 1, hT.hv⟩)
          (insert (oddCoordIdx ⟨n - 1, hT.hv⟩)
            (Finset.univ.image fun r => oddCoordIdx (jMap r)))) ∧
    J = insert ⟨n - 1, hT.hv⟩ J' := by
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  set J' := orbitIdxJPrime Λ.recip L_n
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  rcases hIdx with ⟨_, _, _, _, hJ_ins, ⟨jMap, _, hjMap_bounds, hjMap_img, hI_eq⟩, _⟩
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let lastFin : Fin J.card := ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩
  have hemb_last : emb lastFin = ⟨n - 1, hT.hv⟩ := by
    have hmem : (⟨n - 1, hT.hv⟩ : Fin n) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact mem_orbitIdxJ_last B.hn Λ.recip L_n
    rcases hmem with ⟨r₀, hr₀⟩
    have hmax : ∀ k ∈ J, k ≤ (⟨n - 1, hT.hv⟩ : Fin n) := by
      intro k hk
      change k.val ≤ n - 1
      have hk_ins : k ∈ insert (⟨n - 1, hT.hv⟩ : Fin n) J' := by
        simpa only [J, J'] using hJ_ins ▸ (show k ∈ orbitIdxJ Λ.recip L_n from hk)
      rcases Finset.mem_insert.mp hk_ins with rfl | hk'
      · exact le_rfl
      · exact Nat.le_of_lt (mem_orbitIdxJPrime_iff.mp hk').2
    have hr_le : ∀ r : Fin J.card, r ≤ r₀ := by
      intro r
      rw [← emb.le_iff_le, hr₀]
      exact hmax (emb r) (Finset.orderEmbOfFin_mem J rfl r)
    have hr₀_eq : r₀ = lastFin := Fin.ext (by
      have h1 : lastFin.val ≤ r₀.val := hr_le lastFin
      have h2 : r₀.val < J.card := r₀.isLt
      have h3 : lastFin.val = J.card - 1 := rfl
      omega)
    rw [← hr₀, hr₀_eq]
  refine ⟨hemb_last, fun a => ?_, fun k hk => ?_, ⟨jMap, hjMap_img, hI_eq⟩, hJ_ins⟩
  · have hlt : a.castLE (Nat.sub_le J.card 1) < lastFin := a.isLt
    have hemb_lt : emb (a.castLE (Nat.sub_le J.card 1)) < ⟨n - 1, hT.hv⟩ :=
      hemb_last ▸ emb.strictMono hlt
    exact mem_orbitIdxJPrime_iff.mpr ⟨Finset.orderEmbOfFin_mem J rfl _, hemb_lt⟩
  · have hk' : k ∈ orbitIdxJPrime Λ.recip L_n := hk
    rw [hjMap_img, Finset.mem_image] at hk'
    rcases hk' with ⟨r, _, rfl⟩
    exact hjMap_bounds r

private theorem graphEquations_step1 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    ∀ a : Fin (J.card - 1),
      let j := J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))
      ∃ S σ : Poly (Fin J.card),
        cplx (sSub a) = Poly.toFn S ∧
        S ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) ∧
        W2.DependsOnZ {r : Fin J.card | Λ j < Λ (J.orderEmbOfFin rfl r)} σ ∧
        ∀ u : Cn J.card,
          cplx (sSub a) u =
            ((2 * (u (a.castLE (Nat.sub_le J.card 1))).re : ℝ) : ℂ) + Poly.toFn σ u := by
  classical
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  set sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
    orbitDefS B.toBoundaryData Λ.recip L_n
      (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
  obtain ⟨_, hemb_mem_JPrime, hjPrime_bounds, _, _⟩ := indexJ_aux B Λ hT L_n hLn hm
  have hIdx := indexJ B Λ hT L_n hLn hm
  dsimp only at hIdx
  rcases hIdx with ⟨_, _, _, _, _, _, hf_poly⟩
  have hNF := normalForm hT.hv B Λ hT.inGammaNV hT.isStandard hT.isHomog hT.isNormalized
    hT.commutator_eq hT.isPsh
  rcases hNF with ⟨fr, _, hfr_props, _⟩
  choose F hF_hom hF_dep hF_eval using hf_poly
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let μJ : Fin J.card → ℝ := fun r => Λ.recip (emb r)
  intro a
  let a' : Fin J.card := a.castLE (Nat.sub_le J.card 1)
  let j : Fin n := emb a'
  have hjJ' : j ∈ orbitIdxJPrime Λ.recip L_n := hemb_mem_JPrime a
  obtain ⟨hj_lo, hj_hi⟩ := hjPrime_bounds j hjJ'
  obtain ⟨hfr_eq, hfr_hom, _, hfr_dep, _, _⟩ := hfr_props j hj_lo hj_hi
  let σ : Poly (Fin J.card) := substPoly F (fr j)
  let S : Poly (Fin J.card) := (Poly.z a' + Poly.zbar a') + σ
  have hσ_eq : ∀ u : Cn J.card,
      cplx (sSub a) u = ((2 * (u a').re : ℝ) : ℂ) + Poly.toFn σ u := by
    intro u
    have hproj : projSubspace J (embedSubspace J u) = embedSubspace J u :=
      projSubspace_eq_self_of_mem (embedSubspace_mem_coordSubspace J u)
    have hs_eq : cplx (sSub a) u =
        cplx (B.r j) (orbitGraphF Λ.recip L_n (embedSubspace J u)) := by
      dsimp only [sSub, orbitDefS, cplx]
      rw [hproj]
    rw [hs_eq, hfr_eq]
    have hjJ : j ∈ J := Finset.orderEmbOfFin_mem J rfl a'
    have hcoord : orbitGraphF Λ.recip L_n (embedSubspace J u) j = u a' := by
      rw [orbitGraphF_of_mem hjJ]
      exact embedSubspace_apply_orderEmb J u a'
    rw [hcoord]
    congr 1
    rw [toFn_substPoly]
    have hvec : (Cn.mk fun i => Poly.toFn (F i) u) =
        orbitGraphF Λ.recip L_n (embedSubspace J u) := by
      apply Cn.ext
      intro i
      exact hF_eval i u
    rw [hvec]
  refine ⟨S, σ, ?_, ?_, ?_, hσ_eq⟩
  · funext u
    rw [hσ_eq u]
    simp only [S, Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
    congr 1
    (apply Complex.ext <;> simp)
    ring
  · have hz_hom : Poly.z a' ∈ Hclass μJ (Λ.recip j) :=
      MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μJ μJ) (Sum.inl a')
    have hzbar_hom : Poly.zbar a' ∈ Hclass μJ (Λ.recip j) :=
      MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μJ μJ) (Sum.inr a')
    have hσ_hom : σ ∈ Hclass μJ (Λ.recip j) :=
      mem_Hclass_substPoly hF_hom hfr_hom
    exact Hclass.add (Hclass.add hz_hom hzbar_hom) hσ_hom
  · refine dependsOnZ_substPoly hfr_dep fun i hi => ?_
    exact (hF_dep i).mono fun r (hr : Λ i ≤ Λ (J.orderEmbOfFin rfl r)) => lt_of_lt_of_le hi hr

private theorem graphEquations_step2 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hStep1 :
      let J := orbitIdxJ Λ.recip L_n
      let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
        orbitDefS B.toBoundaryData Λ.recip L_n
          (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
      ∀ a : Fin (J.card - 1),
        let j := J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))
        ∃ S σ : Poly (Fin J.card),
          cplx (sSub a) = Poly.toFn S ∧
          S ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) ∧
          W2.DependsOnZ {r : Fin J.card | Λ j < Λ (J.orderEmbOfFin rfl r)} σ ∧
          ∀ u : Cn J.card,
            cplx (sSub a) u =
              ((2 * (u (a.castLE (Nat.sub_le J.card 1))).re : ℝ) : ℂ) + Poly.toFn σ u) :
    let J := orbitIdxJ Λ.recip L_n
    let hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
      if hk : k.val < J.card - 1 then
        (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
      else if k.val = J.card - 1 then
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
      else
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
    (∃ Ψ : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ) → Cn J.card,
      DF78.IsRealPolyMap Ψ ∧
      (∀ u : Cn J.card, Ψ (fun a => sSub a u, fun k => tSub k u) = u) ∧
      (∀ y : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ),
        (fun a => sSub a (Ψ y), fun k => tSub k (Ψ y)) = y)) ∧
    (∀ u : Cn J.card,
      (∀ a : Fin (J.card - 1), DF78.graphMatrixU sSub u a a = 1) ∧
      (∀ a b : Fin (J.card - 1), b < a → DF78.graphMatrixU sSub u a b = 0) ∧
      IsUnit (DF78.graphMatrixU sSub u)) := by
  classical
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  set sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
    orbitDefS B.toBoundaryData Λ.recip L_n
      (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
  set tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
    if hk : k.val < J.card - 1 then
      (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
    else if k.val = J.card - 1 then
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
    else
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
  have _ := hLn
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let lastFin : Fin J.card := ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩
  choose S_a σ_a hS_eq _ hσ_dep hσ_eval using hStep1
  let σRe : Fin (J.card - 1) → MvPolynomial (Fin J.card ⊕ Fin J.card) ℝ :=
    fun a => polyToRealMv (σ_a a)
  have hσRe_vars : ∀ a : Fin (J.card - 1), ∀ s ∈ (σRe a).vars,
      Sum.elim (fun r' : Fin J.card => a.val < r'.val)
        (fun r' : Fin J.card => a.val < r'.val) s := by
    intro a s hs
    have hsub := vars_polyToRealMv (hσ_dep a) s hs
    have hlt_imp : ∀ r' : Fin J.card, Λ (emb (a.castLE (Nat.sub_le J.card 1))) < Λ (emb r') →
        a.val < r'.val := by
      intro r' hlt
      by_contra hle
      have hle' : r' ≤ a.castLE (Nat.sub_le J.card 1) := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hle)
      have hΛ_le : Λ (emb r') ≤ Λ (emb (a.castLE (Nat.sub_le J.card 1))) :=
        Λ.mono (emb.monotone hle')
      exact not_le_of_gt hlt hΛ_le
    rcases s with r' | r'
    · exact hlt_imp r' hsub
    · exact hlt_imp r' hsub
  let rePoly : Fin J.card → MvPolynomial (Fin (J.card - 1) ⊕ Fin (J.card + 1)) ℝ :=
    rePolyStep hJpos σRe J.card
  let imPoly' : Fin J.card → MvPolynomial (Fin (J.card - 1) ⊕ Fin (J.card + 1)) ℝ :=
    imPoly hJpos
  let Ψ : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ) → Cn J.card := fun y =>
    Cn.mk fun r =>
      (MvPolynomial.eval (Sum.elim y.1 y.2) (rePoly r) : ℂ) +
        Complex.I * (MvPolynomial.eval (Sum.elim y.1 y.2) (imPoly' r) : ℂ)
  have hΨ_poly : DF78.IsRealPolyMap Ψ := by
    intro r
    refine ⟨⟨rePoly r, fun y => ?_⟩, ⟨imPoly' r, fun y => ?_⟩⟩ <;> simp [Ψ]
  have hΨ_right : ∀ y : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ),
      (fun a => sSub a (Ψ y), fun k => tSub k (Ψ y)) = y := by
    intro y
    ext1
    · funext a
      change sSub a (Ψ y) = y.1 a
      have hc := congrArg Complex.re (hσ_eval a (Ψ y))
      simp only [cplx, Complex.ofReal_re, Complex.add_re] at hc
      rw [← eval_polyToRealMv] at hc
      let a' : Fin J.card := a.castLE (Nat.sub_le J.card 1)
      have ha'_lt : a'.val < J.card - 1 := a.isLt
      have hre_a' : (Ψ y a').re =
          (1 / 2 : ℝ) * (y.1 a -
            MvPolynomial.eval (Sum.elim y.1 y.2)
              (MvPolynomial.aeval (Sum.elim (rePolyStep hJpos σRe (J.card - 1)) imPoly')
                (σRe a))) := by
        have hstep : rePoly a' =
            MvPolynomial.C (1 / 2 : ℝ) *
              (MvPolynomial.X (Sum.inl a) -
                MvPolynomial.aeval (Sum.elim (rePolyStep hJpos σRe (J.card - 1)) imPoly')
                  (σRe a)) := by
          dsimp only [rePoly]
          rw [rePolyStep_eq_of_eq hJpos σRe (Nat.sub_add_cancel hJpos).symm, rePolyStep_succ]
          simp only [ha'_lt, ↓reduceDIte]
          rfl
        simp only [Ψ, hstep]
        simp
      have heval_eq :
          MvPolynomial.eval (Sum.elim (fun r => (Ψ y r).re) (fun r => (Ψ y r).im)) (σRe a) =
            MvPolynomial.eval (Sum.elim y.1 y.2)
              (MvPolynomial.aeval (Sum.elim (rePolyStep hJpos σRe (J.card - 1)) imPoly')
                (σRe a)) := by
        have hLHS :
            MvPolynomial.eval (Sum.elim (fun r => (Ψ y r).re) (fun r => (Ψ y r).im)) (σRe a) =
              MvPolynomial.eval (Sum.elim y.1 y.2)
                (MvPolynomial.aeval (Sum.elim rePoly imPoly') (σRe a)) := by
          have hcomp :
              (MvPolynomial.eval (Sum.elim y.1 y.2)).comp
                (MvPolynomial.aeval (Sum.elim rePoly imPoly')).toRingHom =
                MvPolynomial.eval (Sum.elim (fun r => (Ψ y r).re) (fun r => (Ψ y r).im)) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro s
              cases s with
              | inl r => simp [Ψ]
              | inr r => simp [Ψ]
          exact (RingHom.congr_fun hcomp (σRe a)).symm
        rw [hLHS]
        congr 1
        apply MvPolynomial.hom_congr_vars
        · ext x; simp
        · intro s hs _
          rcases s with r' | r'
          · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
              Sum.elim_inl]
            exact rePolyStep_eq_of_le hJpos hσRe_vars (J.card - 1) J.card
              (Nat.sub_le J.card 1) r' (Nat.sub_le _ _)
          · simp
        · rfl
      change orbitDefS B.toBoundaryData Λ.recip L_n
          (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J (Ψ y)) = y.1 a
      rw [hc, heval_eq, hre_a']
      ring
    · funext k
      by_cases hk1 : k.val < J.card - 1
      · simp only [tSub, hk1, ↓reduceDIte, Ψ, imPoly', imPoly, MvPolynomial.eval_X,
          Sum.elim_inr]
        simp
      · by_cases hk2 : k.val = J.card - 1
        · have hnl : ¬ (J.card - 1 < J.card - 1) := lt_irrefl _
          simp only [tSub, hk2, hnl, ↓reduceDIte, ↓reduceIte]
          have hre_last : (Ψ y lastFin).re = y.2 ⟨J.card - 1, by omega⟩ := by
            simp only [Ψ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero]
            dsimp only [rePoly, lastFin]
            rw [rePolyStep_last]
            simp
          change (Ψ y lastFin).re = y.2 k
          rw [hre_last]
          exact congrArg y.2 (Fin.ext hk2.symm)
        · have hk3 : k.val = J.card := by have := k.isLt; omega
          have hnl : ¬ (J.card < J.card - 1) := by omega
          have hne : J.card ≠ J.card - 1 := by omega
          simp only [tSub, hk3, hnl, hne, ↓reduceDIte, ↓reduceIte]
          have him_last : (Ψ y lastFin).im = y.2 ⟨J.card, by omega⟩ := by
            simp only [Ψ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_add, imPoly', imPoly]
            have hnl : ¬ (lastFin.val < J.card - 1) := by dsimp [lastFin]; omega
            simp [hnl]
          change (Ψ y lastFin).im = y.2 k
          rw [him_last]
          exact congrArg y.2 (Fin.ext hk3.symm)
  have hΘ_inj : ∀ u v : Cn J.card,
      (fun a => sSub a u, fun k => tSub k u) = (fun a => sSub a v, fun k => tSub k v) →
      u = v := by
    intro u v huv
    have hs_eq : ∀ a : Fin (J.card - 1), sSub a u = sSub a v :=
      fun a => congrFun (congrArg Prod.fst huv) a
    have ht_eq : ∀ k : Fin (J.card + 1), tSub k u = tSub k v :=
      fun k => congrFun (congrArg Prod.snd huv) k
    have hlast_eq : u lastFin = v lastFin := by
      have hre := ht_eq ⟨J.card - 1, by omega⟩
      have him := ht_eq ⟨J.card, by omega⟩
      have hnl1 : ¬ (J.card - 1 < J.card - 1) := lt_irrefl _
      have hnl2 : ¬ (J.card < J.card - 1) := by omega
      have hne2 : J.card ≠ J.card - 1 := by omega
      simp only [tSub, hnl1, ↓reduceDIte, ↓reduceIte] at hre
      simp only [tSub, hnl2, ↓reduceDIte, hne2, ↓reduceIte] at him
      exact Complex.ext hre him
    have hind : ∀ m : ℕ, ∀ r : Fin J.card, J.card - 1 - r.val ≤ m → u r = v r := by
      intro m
      induction m with
      | zero =>
          intro r hr0
          have hr_last : r = lastFin := Fin.ext (by
            have := r.isLt
            change r.val = J.card - 1
            omega)
          rwa [hr_last]
      | succ m ih =>
          intro r hrm
          by_cases hr : r.val < J.card - 1
          · let a : Fin (J.card - 1) := ⟨r.val, hr⟩
            have har : a.val = r.val := rfl
            have him_t := ht_eq ⟨r.val, by omega⟩
            simp only [tSub, hr, ↓reduceDIte] at him_t
            have him : (u r).im = (v r).im := him_t
            have hsu := congrArg Complex.re (hσ_eval a u)
            have hsv := congrArg Complex.re (hσ_eval a v)
            simp only [cplx, Complex.ofReal_re, Complex.add_re] at hsu hsv
            rw [← eval_polyToRealMv] at hsu hsv
            have hσ_ev :
                MvPolynomial.eval (Sum.elim (fun r' => (u r').re) (fun r' => (u r').im)) (σRe a) =
                  MvPolynomial.eval (Sum.elim (fun r' => (v r').re) (fun r' => (v r').im))
                    (σRe a) := by
              apply MvPolynomial.hom_congr_vars
              · ext x; simp
              · intro s hs _
                have hsv_r := hσRe_vars a s hs
                rcases s with r' | r'
                · simp only [Sum.elim_inl] at hsv_r
                  have hr'm : J.card - 1 - r'.val ≤ m := by omega
                  simp only [MvPolynomial.eval_X, Sum.elim_inl, ih r' hr'm]
                · simp only [Sum.elim_inr] at hsv_r
                  have hr'm : J.card - 1 - r'.val ≤ m := by omega
                  simp only [MvPolynomial.eval_X, Sum.elim_inr, ih r' hr'm]
              · rfl
            have hre : (u r).re = (v r).re := by
              change (u (a.castLE (Nat.sub_le J.card 1))).re =
                (v (a.castLE (Nat.sub_le J.card 1))).re
              linarith [hs_eq a, hsu, hsv, hσ_ev]
            exact Complex.ext hre him
          · have hr_last : r = lastFin := Fin.ext (by
              have := r.isLt
              change r.val = J.card - 1
              omega)
            rwa [hr_last]
    apply Cn.ext
    intro r
    exact hind (J.card - 1) r (Nat.sub_le _ _)
  have hΨ_left : ∀ u : Cn J.card, Ψ (fun a => sSub a u, fun k => tSub k u) = u := by
    intro u
    exact hΘ_inj _ u (hΨ_right (fun a => sSub a u, fun k => tSub k u))
  refine ⟨⟨Ψ, hΨ_poly, hΨ_left, hΨ_right⟩, fun u => ?_⟩
  have hU_entry : ∀ a b : Fin (J.card - 1), b ≤ a →
      DF78.graphMatrixU sSub u a b = if b = a then 1 else 0 := by
    intro a b hba
    let a' : Fin J.card := a.castLE (Nat.sub_le J.card 1)
    let b' : Fin J.card := b.castLE (Nat.sub_le J.card 1)
    rw [DF78.graphMatrixU_apply, hS_eq a, Catlin.Cited.polyIdentity_dz]
    have hS_decomp : S_a a = (Poly.z a' + Poly.zbar a') + σ_a a := by
      apply Poly.toFn_inj.mp
      funext w
      rw [← hS_eq a, hσ_eval a w]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
      congr 1
      (apply Complex.ext <;> simp)
      ring
    have hp_deriv_σ : MvPolynomial.pderiv (Sum.inl b') (σ_a a) = 0 := by
      apply pderivZ_eq_zero_of_notMem_dependsOnZ (hσ_dep a)
      change ¬ (Λ (emb a') < Λ (emb b'))
      exact not_lt_of_ge (Λ.mono (emb.monotone hba))
    rw [hS_decomp, map_add, map_add, hp_deriv_σ, add_zero]
    have hp_z : MvPolynomial.pderiv (Sum.inl b') (Poly.z a') =
        if b = a then 1 else 0 := by
      change MvPolynomial.pderiv (Sum.inl b') (MvPolynomial.X (Sum.inl a')) = _
      rw [MvPolynomial.pderiv_X]
      by_cases hbeq : b = a
      · subst hbeq; simp [a', b']
      · have hne : (Sum.inl a' : Fin J.card ⊕ Fin J.card) ≠ Sum.inl b' := by
          intro heq
          exact hbeq (Fin.ext (congrArg Fin.val (Sum.inl.inj heq)).symm)
        simp [hbeq, hne]
    have hp_zbar : MvPolynomial.pderiv (Sum.inl b') (Poly.zbar a') = 0 := by
      change MvPolynomial.pderiv (Sum.inl b') (MvPolynomial.X (Sum.inr a')) = 0
      exact MvPolynomial.pderiv_X_of_ne (by simp)
    rw [hp_z, hp_zbar, add_zero]
    by_cases hbeq : b = a
    · simp [hbeq, Poly.toFn, Poly.zeval]
    · simp [hbeq, Poly.toFn, Poly.zeval]
  have hdiag : ∀ a : Fin (J.card - 1), DF78.graphMatrixU sSub u a a = 1 := fun a => by
    simpa using hU_entry a a le_rfl
  have hlower : ∀ a b : Fin (J.card - 1), b < a → DF78.graphMatrixU sSub u a b = 0 :=
    fun a b hlt => by simpa [ne_of_lt hlt] using hU_entry a b (le_of_lt hlt)
  have htri : (DF78.graphMatrixU sSub u).IsUpperTriangular := fun a b hlt => hlower a b hlt
  have hdet : (DF78.graphMatrixU sSub u).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun a _ => hdiag a
  exact ⟨hdiag, hlower,
    (Catlin.Cited.matrix_isUnit_iff_det_ne_zero _).mpr (by rw [hdet]; exact one_ne_zero)⟩

private theorem graphEquations_step3 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n)
    (hStep2 :
      let J := orbitIdxJ Λ.recip L_n
      let hJpos : 0 < J.card :=
        Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
      let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
        orbitDefS B.toBoundaryData Λ.recip L_n
          (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
      let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
        if hk : k.val < J.card - 1 then
          (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
        else if k.val = J.card - 1 then
          (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
        else
          (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
      (∃ Ψ : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ) → Cn J.card,
        DF78.IsRealPolyMap Ψ ∧
        (∀ u : Cn J.card, Ψ (fun a => sSub a u, fun k => tSub k u) = u) ∧
        (∀ y : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ),
          (fun a => sSub a (Ψ y), fun k => tSub k (Ψ y)) = y)) ∧
      (∀ u : Cn J.card,
        (∀ a : Fin (J.card - 1), DF78.graphMatrixU sSub u a a = 1) ∧
        (∀ a b : Fin (J.card - 1), b < a → DF78.graphMatrixU sSub u a b = 0) ∧
        IsUnit (DF78.graphMatrixU sSub u))) :
    let J := orbitIdxJ Λ.recip L_n
    orbitM Λ.recip L_n =
      orbitGraphF Λ.recip L_n '' orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
    orbitM Λ.recip L_n =
      {z : Cn n |
        projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
        ∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j} := by
  classical
  dsimp only
  dsimp only at hStep2
  set J := orbitIdxJ Λ.recip L_n
  set J' := orbitIdxJPrime Λ.recip L_n
  have hJpos : 0 < J.card :=
    Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
  let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
    orbitDefS B.toBoundaryData Λ.recip L_n
      (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
  let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
    if hk : k.val < J.card - 1 then
      (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
    else if k.val = J.card - 1 then
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
    else
      (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
  obtain ⟨⟨Ψ, _, hΨ_left, _⟩, _⟩ := hStep2
  let emb : Fin J.card ↪o Fin n := J.orderEmbOfFin rfl
  let lastFin : Fin J.card := ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩
  obtain ⟨hemb_last, hemb_mem_JPrime, hjPrime_bounds, ⟨jMap, hjMap_img, hI_eq⟩, hJ_ins⟩ :=
    indexJ_aux B Λ hT L_n hLn hm
  have hI_realCoord : ∀ (z : Cn n) (q : Fin (2 * n)),
      q ∈ orbitIdx Λ.recip L_n → realCoord q (projSubspace J z) = realCoord q z := by
    intro z q hq
    rw [hI_eq] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · have hmem : (⟨n - 1, hT.hv⟩ : Fin n) ∈ J := mem_orbitIdxJ_last B.hn Λ.recip L_n
      simp [realCoord_evenCoordIdx, projSubspace, hmem]
    · rcases Finset.mem_insert.mp hq1 with rfl | hq2
      · have hmem : (⟨n - 1, hT.hv⟩ : Fin n) ∈ J := mem_orbitIdxJ_last B.hn Λ.recip L_n
        simp [realCoord_oddCoordIdx, projSubspace, hmem]
      · rcases Finset.mem_image.mp hq2 with ⟨r, _, rfl⟩
        have hmem : jMap r ∈ J := by
          dsimp only [J]
          rw [hJ_ins, hjMap_img]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem jMap (Finset.mem_univ r))
        simp [realCoord_oddCoordIdx, projSubspace, hmem]
  have hpoly_proj : ∀ (z : Cn n) (q : Fin (2 * n)),
      realPolyEval (orbitPoly Λ.recip L_n q) (projSubspace J z) =
        realPolyEval (orbitPoly Λ.recip L_n q) z := by
    intro z q
    apply MvPolynomial.hom_congr_vars
    · ext x; simp
    · intro s hs _
      have hsI : s ∈ orbitIdx Λ.recip L_n := orbitPoly_vars Λ.recip L_n q hs
      simpa using hI_realCoord z s hsI
    · rfl
  have heven_notMem_I : ∀ j : Fin n, j ∉ J →
      evenCoordIdx j ∉ orbitIdx Λ.recip L_n := by
    intro j hj hmem
    rw [hI_eq] at hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem1
    · have hj_eq : j = ⟨n - 1, hT.hv⟩ := Fin.ext (by
        have := congrArg Fin.val heq
        simp [evenCoordIdx] at this
        omega)
      exact hj (hj_eq ▸ mem_orbitIdxJ_last B.hn Λ.recip L_n)
    · rcases Finset.mem_insert.mp hmem1 with heq | hmem2
      · have := congrArg Fin.val heq
        simp [evenCoordIdx, oddCoordIdx] at this
        omega
      · rcases Finset.mem_image.mp hmem2 with ⟨r, _, heq⟩
        have := congrArg Fin.val heq
        simp [evenCoordIdx, oddCoordIdx] at this
        omega
  have hodd_notMem_I : ∀ j : Fin n, j ∉ J →
      oddCoordIdx j ∉ orbitIdx Λ.recip L_n := by
    intro j hj hmem
    exact hj (mem_orbitIdxJ_iff.mpr hmem)
  have hM_all : ∀ z ∈ orbitM Λ.recip L_n,
      projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
      (∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j) ∧
      orbitGraphF Λ.recip L_n (projSubspace J z) = z := by
    intro z hz
    have hz_graph : ∀ q ∉ orbitIdx Λ.recip L_n,
        realCoord q z = realPolyEval (orbitPoly Λ.recip L_n q) z := by
      rw [orbitM_eq_graph] at hz
      exact hz
    have hcoords : ∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j := by
      intro j hj
      rw [orbitGraphF_of_notMem hj]
      have hre : (z j).re =
          realPolyEval (orbitPoly Λ.recip L_n (evenCoordIdx j)) (projSubspace J z) := by
        rw [hpoly_proj, ← realCoord_evenCoordIdx j z]
        exact hz_graph (evenCoordIdx j) (heven_notMem_I j hj)
      have him : (z j).im =
          realPolyEval (orbitPoly Λ.recip L_n (oddCoordIdx j)) (projSubspace J z) := by
        rw [hpoly_proj, ← realCoord_oddCoordIdx j z]
        exact hz_graph (oddCoordIdx j) (hodd_notMem_I j hj)
      dsimp only [J] at hre him
      apply Complex.ext
      · simp [hre]
      · simp [him]
    have hgraph_eq : orbitGraphF Λ.recip L_n (projSubspace J z) = z := by
      apply Cn.ext
      intro j
      by_cases hj : j ∈ J
      · rw [orbitGraphF_of_mem hj]
        simp [projSubspace, hj]
      · have h1 := hcoords j hj
        rw [orbitGraphF_of_notMem hj] at h1 ⊢
        dsimp only [J] at h1 ⊢
        rw [projSubspace_idem]
        exact h1.symm
    have hLevi := (leviOnM hT hLn).2.1
    have hN : projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := by
      refine ⟨projSubspace_mem_coordSubspace J z, fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := hjPrime_bounds k hk
      have hrk0 : B.r k z = 0 := hLevi k (W4.isActiveSystemIdx_of_between hk1 hk2) z hz
      dsimp only [orbitDefS]
      rw [show orbitIdxJ Λ.recip L_n = J from rfl, projSubspace_idem, hgraph_eq]
      exact hrk0
    exact ⟨hN, hcoords, hgraph_eq⟩
  have hN_to_M : ∀ w ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n,
      orbitGraphF Λ.recip L_n w ∈ orbitM Λ.recip L_n := by
    intro w hw
    let z' : Cn n := orbitMap Λ.recip L_n (realCoords w)
    have hz'M : z' ∈ orbitM Λ.recip L_n := ⟨realCoords w, rfl⟩
    obtain ⟨hz'N, _, hz'_graph⟩ := hM_all z' hz'M
    let u : Cn J.card := restrictSubspace J w
    let u' : Cn J.card := restrictSubspace J z'
    have hw_proj : projSubspace J w = w := projSubspace_eq_self_of_mem hw.1
    have hu_emb : embedSubspace J u = w := by
      simpa [u] using (embedSubspace_restrictSubspace J w).trans hw_proj
    have hu'_emb : embedSubspace J u' = projSubspace J z' :=
      embedSubspace_restrictSubspace J z'
    have hs_eq : ∀ a : Fin (J.card - 1), sSub a u' = sSub a u := by
      intro a
      have haJ' := hemb_mem_JPrime a
      have h1 : sSub a u' = 0 := by
        dsimp only [sSub]
        rw [hu'_emb]
        exact hz'N.2 _ haJ'
      have h2 : sSub a u = 0 := by
        dsimp only [sSub]
        rw [hu_emb]
        exact hw.2 _ haJ'
      rw [h1, h2]
    have ht_eq : ∀ k : Fin (J.card + 1), tSub k u' = tSub k u := by
      intro k
      by_cases hk1 : k.val < J.card - 1
      · let r : Fin J.card := ⟨k.val, Nat.lt_of_lt_of_le hk1 (Nat.sub_le J.card 1)⟩
        have hrJ : emb r ∈ J := Finset.orderEmbOfFin_mem J rfl r
        have hoddI : oddCoordIdx (emb r) ∈ orbitIdx Λ.recip L_n :=
          mem_orbitIdxJ_iff.mp hrJ
        have hcoord : realCoord (oddCoordIdx (emb r)) z' =
            realCoords w (oddCoordIdx (emb r)) :=
          realCoord_orbitMap_of_mem Λ.recip L_n hoddI (realCoords w)
        simp only [tSub, hk1, ↓reduceDIte, u', u, restrictSubspace_apply]
        simpa [realCoord_oddCoordIdx, realCoords] using hcoord
      · by_cases hk2 : k.val = J.card - 1
        · have hevenI : evenCoordIdx ⟨n - 1, hT.hv⟩ ∈ orbitIdx Λ.recip L_n := by
            rw [hI_eq]
            exact Finset.mem_insert_self _ _
          have hcoord : realCoord (evenCoordIdx ⟨n - 1, hT.hv⟩) z' =
              realCoords w (evenCoordIdx ⟨n - 1, hT.hv⟩) :=
            realCoord_orbitMap_of_mem Λ.recip L_n hevenI (realCoords w)
          have hnl : ¬ (J.card - 1 < J.card - 1) := lt_irrefl _
          simp only [tSub, hk2, hnl, ↓reduceDIte, ↓reduceIte, u', u, restrictSubspace_apply]
          change (z' (emb lastFin)).re = (w (emb lastFin)).re
          rw [hemb_last]
          simpa [realCoord_evenCoordIdx, realCoords] using hcoord
        · have hoddI : oddCoordIdx ⟨n - 1, hT.hv⟩ ∈ orbitIdx Λ.recip L_n := by
            rw [hI_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hcoord : realCoord (oddCoordIdx ⟨n - 1, hT.hv⟩) z' =
              realCoords w (oddCoordIdx ⟨n - 1, hT.hv⟩) :=
            realCoord_orbitMap_of_mem Λ.recip L_n hoddI (realCoords w)
          have hk3 : k.val = J.card := by have := k.isLt; omega
          have hnl : ¬ (J.card < J.card - 1) := by omega
          have hne : J.card ≠ J.card - 1 := by omega
          simp only [tSub, hk3, hnl, hne, ↓reduceDIte, ↓reduceIte, u', u, restrictSubspace_apply]
          change (z' (emb lastFin)).im = (w (emb lastFin)).im
          rw [hemb_last]
          simpa [realCoord_oddCoordIdx, realCoords] using hcoord
    have hpair_eq : (fun a => sSub a u', fun k => tSub k u') =
        (fun a => sSub a u, fun k => tSub k u) :=
      Prod.ext (funext hs_eq) (funext ht_eq)
    have hu_eq : u' = u := by
      have h1 := hΨ_left u'
      have h2 := hΨ_left u
      rw [← h1, ← h2]
      exact congrArg Ψ hpair_eq
    have hw_eq : projSubspace J z' = w := by
      rw [← hu'_emb, hu_eq, hu_emb]
    rw [← hw_eq, hz'_graph]
    exact hz'M
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨hzN, _, hgraph⟩ := hM_all z hz
      exact ⟨projSubspace J z, hzN, hgraph⟩
    · rintro ⟨w, hwN, rfl⟩
      exact hN_to_M w hwN
  · ext z
    constructor
    · intro hz
      obtain ⟨hzN, hcoords, _⟩ := hM_all z hz
      exact ⟨hzN, hcoords⟩
    · rintro ⟨hzN, hcoords⟩
      have hz_eq : orbitGraphF Λ.recip L_n (projSubspace J z) = z := by
        apply Cn.ext
        intro j
        by_cases hj : j ∈ J
        · rw [orbitGraphF_of_mem hj]
          simp [projSubspace, hj]
        · have h1 := hcoords j hj
          rw [orbitGraphF_of_notMem hj] at h1 ⊢
          dsimp only [J] at h1 ⊢
          rw [projSubspace_idem]
          exact h1.symm
      rw [← hz_eq]
      exact hN_to_M (projSubspace J z) hzN

private theorem graphEquations_step4 {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hm : 3 ≤ orbitDim L_n)
    (hStep3 :
      let J := orbitIdxJ Λ.recip L_n
      orbitM Λ.recip L_n =
        orbitGraphF Λ.recip L_n '' orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
      orbitM Λ.recip L_n =
        {z : Cn n |
          projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
          ∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j})
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
      if hk : k.val < J.card - 1 then
        (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
      else if k.val = J.card - 1 then
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
      else
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
    (0 : Cn n) ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
    (∀ a : Fin (J.card - 1), sSub a 0 = 0) ∧
    (∀ k : Fin (J.card + 1), tSub k 0 = 0) := by
  dsimp only
  set J := orbitIdxJ Λ.recip L_n
  have h0M : (0 : Cn n) ∈ orbitM Λ.recip L_n := zero_mem_orbitM Λ.recip L_n
  have h0N : (0 : Cn n) ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n := by
    have h := (show (0 : Cn n) ∈ {z : Cn n |
        projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
        ∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j} from hStep3.2 ▸ h0M).1
    simpa [projSubspace_zero] using h
  obtain ⟨_, hemb_mem_JPrime, _, _, _⟩ := indexJ_aux B Λ hT L_n hLn hm
  refine ⟨h0N, fun a => ?_, fun k => ?_⟩
  · dsimp only [orbitDefS]
    rw [map_zero]
    exact h0N.2 _ (hemb_mem_JPrime a)
  · split_ifs <;> simp

end Helpers

/-- [c84:aux:W3-graph] Defining equations `s_j = r_j ∘ f` (`j ∈ J'`) of `N = {z_J : ∀ j ∈ J', s_j(z_J) = 0}`: triangular weighted decomposition `s_j = 2 Re z_j + σ_j ∈ ℋ(1/λ_j; λ_J)`, polynomial coordinate bijection `Θ` with unipotent triangular complex Jacobian `(∂s_j/∂z_i)`, graph identification `M = f(N)`, and `0 ∈ N`, `Θ(0) = 0`. -/
theorem graphEquations {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let J := orbitIdxJ Λ.recip L_n
    let hJpos : 0 < J.card :=
      Finset.card_pos.mpr ⟨⟨n - 1, hT.hv⟩, mem_orbitIdxJ_last B.hn Λ.recip L_n⟩
    let sSub : Fin (J.card - 1) → Cn J.card → ℝ := fun a u =>
      orbitDefS B.toBoundaryData Λ.recip L_n
        (J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))) (embedSubspace J u)
    let tSub : Fin (J.card + 1) → Cn J.card → ℝ := fun k u =>
      if hk : k.val < J.card - 1 then
        (u ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.sub_le J.card 1)⟩).im
      else if k.val = J.card - 1 then
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).re
      else
        (u ⟨J.card - 1, Nat.sub_lt hJpos Nat.zero_lt_one⟩).im
    (∀ a : Fin (J.card - 1),
      let j := J.orderEmbOfFin rfl (a.castLE (Nat.sub_le J.card 1))
      ∃ S σ : Poly (Fin J.card),
        cplx (sSub a) = Poly.toFn S ∧
        S ∈ Hclass (fun r => Λ.recip (J.orderEmbOfFin rfl r)) (Λ.recip j) ∧
        W2.DependsOnZ {r : Fin J.card | Λ j < Λ (J.orderEmbOfFin rfl r)} σ ∧
        ∀ u : Cn J.card,
          cplx (sSub a) u =
            ((2 * (u (a.castLE (Nat.sub_le J.card 1))).re : ℝ) : ℂ) + Poly.toFn σ u) ∧
    ((∃ Ψ : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ) → Cn J.card,
        DF78.IsRealPolyMap Ψ ∧
        (∀ u : Cn J.card, Ψ (fun a => sSub a u, fun k => tSub k u) = u) ∧
        (∀ y : (Fin (J.card - 1) → ℝ) × (Fin (J.card + 1) → ℝ),
          (fun a => sSub a (Ψ y), fun k => tSub k (Ψ y)) = y)) ∧
      (∀ u : Cn J.card,
        (∀ a : Fin (J.card - 1), DF78.graphMatrixU sSub u a a = 1) ∧
        (∀ a b : Fin (J.card - 1), b < a → DF78.graphMatrixU sSub u a b = 0) ∧
        IsUnit (DF78.graphMatrixU sSub u))) ∧
    (orbitM Λ.recip L_n =
        orbitGraphF Λ.recip L_n '' orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
      orbitM Λ.recip L_n =
        {z : Cn n |
          projSubspace J z ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
          ∀ j ∉ J, z j = orbitGraphF Λ.recip L_n z j}) ∧
    ((0 : Cn n) ∈ orbitSubmanifoldN B.toBoundaryData Λ.recip L_n ∧
      (∀ a : Fin (J.card - 1), sSub a 0 = 0) ∧
      (∀ k : Fin (J.card + 1), tSub k 0 = 0)) := by
  dsimp only
  -- Step 1 (a): Triangular weighted decomposition `s_j = 2 Re z_j + σ_j ∈ ℋ(1/λ_j; λ_J)`.
  have step1 := graphEquations_step1 B Λ hT L_n hLn hm
  -- Step 2 (b): Polynomial inverse `Ψ` of `Θ = (sSub, tSub)` and unipotent triangular `graphMatrixU`.
  have step2 := graphEquations_step2 B Λ hT L_n hLn step1
  -- Step 3 (c): Graph identification `M = f(N) = {z : z_J ∈ N ∧ ∀ j ∉ J, z_j = f_j(z_J)}`.
  have step3 := graphEquations_step3 B Λ hT L_n hLn hm step2
  -- Step 4 (d): Origin normalization `0 ∈ N`, `sSub a 0 = 0`, `tSub k 0 = 0`.
  have step4 := graphEquations_step4 B Λ hT L_n hm step3 hLn
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C84.W3

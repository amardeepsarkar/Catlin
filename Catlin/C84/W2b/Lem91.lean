import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.KmapStructure
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.Lem65
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.AclassComp
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.PullbackClasses
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.NF
import Catlin.C84.W2b.PshOps
import Catlin.C84.W2b.NoAnnihilator
import Catlin.Cited.WirtingerChain
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem zHead_add_smul_e {n v : ℕ} {j : Fin n} (hj : v ≤ j.val) (z : Cn n) (c : ℂ) :
    W2.zHead v (z + c • Cn.e j) = W2.zHead v z := by
  apply Cn.ext
  intro k
  by_cases hk : k.val < v
  · have hkj : k ≠ j := fun h => by subst h; omega
    simp only [W2.zHead_apply, hk, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
      Cn.e_apply, hkj, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  · simp [hk]

private theorem toFnParam_zHead_indep_theta {n N : ℕ} (v : ℕ) (q : Poly (Fin n ⊕ Fin N))
    (hq : ∀ α β γ δ, Poly.zcoeffParam q α β γ δ ≠ 0 →
      (∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0) → γ = 0 ∧ δ = 0)
    (ζ : Cn n) (θ : Cn N) :
    Poly.toFnParam q (W2.zHead v ζ, θ) = Poly.toFnParam q (W2.zHead v ζ, 0) := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [Poly.toFnParam, Poly.zeval, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s
    rcases s with (j | l) | (j | l) <;> rfl
  have hc : Poly.zcoeffParam q α β γ δ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  by_cases htail : ∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0
  · obtain ⟨hγ, hδ⟩ := hq α β γ δ hc htail
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases s with (j | l) | (j | l)
    · rfl
    · have hdl : d (Sum.inl (Sum.inr l)) = 0 := congrFun hγ l
      simp [hdl]
    · rfl
    · have hdl : d (Sum.inr (Sum.inr l)) = 0 := congrFun hδ l
      simp [hdl]
  · push Not at htail
    obtain ⟨j, hj, hne⟩ := htail
    have hzero : ∀ θ' : Cn N,
        MvPolynomial.eval
          (Sum.elim
            (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l))
            (fun i => conj (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l) i)))
          (MvPolynomial.monomial d (q.coeff d)) = 0 := by
      intro θ'
      have hz0 : W2.zHead v ζ j = 0 := by simp [show ¬ j.val < v by omega]
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      by_cases hαj : α j ≠ 0
      · have hmem : Sum.inl (Sum.inl j) ∈ d.support := Finsupp.mem_support_iff.mpr hαj
        have hpow0 : ((Sum.elim
            (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l))
            (fun i => conj (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l) i)))
            (Sum.inl (Sum.inl j))) ^ d (Sum.inl (Sum.inl j)) = 0 := by
          simp only [Sum.elim_inl, hz0]
          exact zero_pow hαj
        rw [Finset.prod_eq_zero hmem hpow0, mul_zero]
      · have hβj : β j ≠ 0 := hne (Classical.not_not.mp hαj)
        have hmem : Sum.inr (Sum.inl j) ∈ d.support := Finsupp.mem_support_iff.mpr hβj
        have hpow0 : ((Sum.elim
            (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l))
            (fun i => conj (Sum.elim (fun k => (W2.zHead v ζ) k) (fun l => θ' l) i)))
            (Sum.inr (Sum.inl j))) ^ d (Sum.inr (Sum.inl j)) = 0 := by
          simp only [Sum.elim_inr, Sum.elim_inl, hz0, map_zero]
          exact zero_pow hβj
        rw [Finset.prod_eq_zero hmem hpow0, mul_zero]
    rw [hzero θ, hzero 0]

private theorem toFnParam_eq_zero_theta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (hp : ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → γ = 0 ∧ δ = 0)
    (ζ : Cn n) (θ : Cn N) :
    Poly.toFnParam p (ζ, θ) = Poly.toFnParam p (ζ, 0) := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [Poly.toFnParam, Poly.zeval, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s'
    rcases s' with (j | l) | (j | l) <;> rfl
  have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨hγ, hδ⟩ := hp α β γ δ hc
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  refine Finset.prod_congr rfl fun s' _ => ?_
  rcases s' with (j | l) | (j | l)
  · rfl
  · have hdl : d (Sum.inl (Sum.inr l)) = 0 := congrFun hγ l
    simp [hdl]
  · rfl
  · have hdl : d (Sum.inr (Sum.inr l)) = 0 := congrFun hδ l
    simp [hdl]

private theorem toFnParam_aeval_substVar_lem91 {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) (q : Poly (Fin n ⊕ Fin N))
    (w : Cn n) (θ : Cn N) :
    let sv : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
      Sum.elim (Sum.elim F Poly.theta)
        (Sum.elim (fun i => Poly.conjPoly (F i)) Poly.thetabar)
    Poly.toFnParam (MvPolynomial.aeval sv q) (w, θ) =
      Poly.toFnParam q (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ) := by
  intro sv
  let u : Cn n := Cn.mk (fun i => Poly.toFnParam (F i) (w, θ))
  change Poly.toFnParam (MvPolynomial.aeval sv q) (w, θ) = Poly.toFnParam q (u, θ)
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFnParam_C, Poly.toFnParam_C]
  | add p r hp hr =>
    rw [map_add, Poly.toFnParam_add, Poly.toFnParam_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, Poly.toFnParam_mul, Poly.toFnParam_mul, ih]
    congr 1
    rw [MvPolynomial.aeval_X]
    rcases s with (i | l) | (i | l)
    · simp only [sv, Sum.elim_inl]
      exact (Poly.toFnParam_zParam i (u, θ)).symm
    · simp only [sv, Sum.elim_inl, Sum.elim_inr, Poly.toFnParam_theta]
      exact (Poly.toFnParam_theta l (u, θ)).symm
    · simp only [sv, Sum.elim_inr, Sum.elim_inl, Poly.toFnParam_conjPoly]
      exact (Poly.toFnParam_zbarParam i (u, θ)).symm
    · simp only [sv, Sum.elim_inr, Poly.toFnParam_thetabar]
      exact (Poly.toFnParam_thetabar l (u, θ)).symm

private theorem comp_poly_holInZ_lem91 {n N : ℕ} {Ls : W2.ParamWeight n} {Λ' : W2.CnWeight n}
    {χ : Cn n × Cn N → Cn n} (hχ : χ ∈ Ls.kmaps N)
    {ψ₀ : Cn n → Cn n} (hψ₀ : ψ₀ ∈ Λ'.kmaps) :
    ∀ i : Fin n, ∃ q : Poly (Fin n ⊕ Fin N),
      q.IsHolomorphicInZ ∧ (fun x : Cn n × Cn N => χ (ψ₀ x.1, x.2) i) = Poly.toFnParam q := by
  choose Fχ _ hFχ using hχ.1
  choose Pψ _ hPψ_hol hPψ_fn using hψ₀.1
  let G : Fin n → Poly (Fin n ⊕ Fin N) := fun k =>
    MvPolynomial.rename (Sum.map Sum.inl Sum.inl) (Pψ k)
  have hG_fn : ∀ (k : Fin n) (x : Cn n × Cn N),
      Poly.toFnParam (G k) x = Poly.toFn (Pψ k) x.1 := by
    intro k x
    simp only [G, Poly.toFnParam, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
    exact congrArg (fun f => MvPolynomial.eval f (Pψ k)) (funext fun s => by cases s <;> rfl)
  let sv : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
    Sum.elim
      (Sum.elim G Poly.theta)
      (Sum.elim (fun k => Poly.conjPoly (G k)) Poly.thetabar)
  intro i
  let q : Poly (Fin n ⊕ Fin N) := MvPolynomial.aeval sv (Fχ i)
  have hq_fn : (fun x : Cn n × Cn N => χ (ψ₀ x.1, x.2) i) = Poly.toFnParam q := by
    funext ⟨u, θ⟩
    have heval := toFnParam_aeval_substVar_lem91 G (Fχ i) u θ
    have hu : Cn.mk (fun k => Poly.toFnParam (G k) (u, θ)) = ψ₀ u := by
      apply Cn.ext
      intro k
      rw [Cn.mk_apply, hG_fn k (u, θ)]
      exact (congrFun (hPψ_fn k) u).symm
    change (χ (ψ₀ u, θ)).ofLp i = Poly.toFnParam (MvPolynomial.aeval sv (Fχ i)) (u, θ)
    rw [heval, hu]
    exact congrFun (hFχ i).2 (ψ₀ u, θ)
  have hq_holZ : q.IsHolomorphicInZ := by
    rw [Poly.isHolomorphicInZ_iff_dzbarParam]
    intro j
    funext x
    rw [← hq_fn]
    have hχ_diff : DifferentiableAt ℝ χ (ψ₀ x.1, x.2) := by
      have hsum : χ = fun y => ∑ k : Fin n, (χ y k) • (Cn.e k : Cn n) :=
        funext fun y => Cn.eq_sum_smul_e (χ y)
      rw [hsum]
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hsmul : (fun y => (χ y k) • (Cn.e k : Cn n)) =
          fun y => (Poly.toFnParam (Fχ k) y) • (Cn.e k : Cn n) :=
        funext fun y => by rw [congrFun (hFχ k).2 y]
      rw [hsmul]
      exact (((Poly.contDiff_toFnParam (k := ∞) (Fχ k)).contDiffAt).differentiableAt (by simp)).smul_const _
    have hχ_i_diff : DifferentiableAt ℝ (fun y => χ y i) (ψ₀ x.1, x.2) :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp _ hχ_diff
    have hψ_diff : DifferentiableAt ℝ (fun y : Cn n × Cn N => ψ₀ y.1) x :=
      ((Kmaps.differentiable hψ₀ x.1).restrictScalars ℝ).comp x
        (ContinuousLinearMap.fst ℝ (Cn n) (Cn N)).differentiableAt
    have hchain := dzbarParam_comp_fiber hχ_i_diff hψ_diff j
    change dzbarParam j (fun y : Cn n × Cn N => χ (ψ₀ y.1, y.2) i) x = _ at hchain
    rw [hchain]
    apply Finset.sum_eq_zero
    intro k _
    have hbar1 : dzbarParam k (fun y => χ y i) (ψ₀ x.1, x.2) = 0 := by
      rw [(hFχ i).2]
      exact congrFun ((Poly.isHolomorphicInZ_iff_dzbarParam (Fχ i)).mp (hFχ i).1 k) _
    have hbar2 : dzbarParam j (fun y : Cn n × Cn N => ψ₀ y.1 k) x = 0 := by
      rw [dzbarParam_fst j (fun u => ψ₀ u k) x, hPψ_fn k]
      exact congrFun ((Poly.isHolomorphic_iff_dzbar_toFn (Pψ k)).mp (hPψ_hol k) j) x.1
    rw [hbar1, hbar2, mul_zero, zero_mul, add_zero]
  exact ⟨q, hq_holZ, hq_fn⟩

/-- [c84:lem:9.1] Repaired Lemma 9.1: if `r ∈ ℋ(1; Λ*)` is plurisubharmonic on `ℂⁿ × ℂᴺ` (`N ≥ 1`,
`1 ≤ v ≤ n - 1`) with slices in `𝒜(1; Λ')` (`λ_v ≤ λ'`) and `0`-slice satisfying `r(0, 0) = 0`,
`d_z r(0, 0) ≠ 0`, and `NF(r(·, 0); λ_1, …, λ_v)`, then any `Φ ∈ 𝒦(Λ*)` with slices in `𝒦(Λ')`
fixing tail coordinates `i ≥ v + 1`, making `r(Φ(w, θ), θ)` independent of `w_{v+1}, …, w_n`, and
satisfying `(viii₀)` is holomorphic on `ℂⁿ × ℂᴺ`. -/
theorem lem91 {n N v : ℕ} (hN : 1 ≤ N) (hv1 : 1 ≤ v) (hvn : v < n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    {ε : ℝ} (hε : 0 < ε)
    {lam' : ℝ} (hlam' : Λ₀.toRealTuple ⟨v - 1, by omega⟩ ≤ lam')
    (Λ' : W2.CnWeight n)
    (hΛ' : ∀ j : Fin n, Λ' j = if j.val < v then Λ₀.toRealTuple j else lam')
    {r : Cn n × Cn N → ℝ}
    (hpsh : IsPshParam r)
    (hi : cplx r ∈ (W2.ParamWeight.ofWeight hfin hε).hclassFn N 1)
    (hii : ∀ θ : Cn N, cplx (paramSlice r θ) ∈ Aclass Λ'.recip 1)
    (hiii : r (0, 0) = 0 ∧ fderiv ℝ (paramSlice r 0) 0 ≠ 0 ∧
      W2.NF (paramSlice r 0) (Λ₀.prefixTuple v))
    {Φ : Cn n × Cn N → Cn n}
    (hiv : Φ ∈ (W2.ParamWeight.ofWeight hfin hε).kmaps N)
    (hv : ∀ θ : Cn N, paramSlice Φ θ ∈ Λ'.kmaps)
    (hvi : ∀ i : Fin n, v ≤ i.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) i = w i)
    (hvii : ∀ (θ : Cn N) (w : Cn n), r (Φ (w, θ), θ) = r (Φ (W2.zHead v w, θ), θ))
    (hviii₀ :
      lam' < Λ₀.toRealTuple ⟨v, hvn⟩ ∨
      ∀ i : Fin n, i.val < v →
        ∃ p : Poly (Fin n),
          (fun w => Φ (w, 0) i) = Poly.toFn p ∧
          W2.DependsOnZ {j : Fin n | j.val < v} p) :
    let Ls := W2.ParamWeight.ofWeight hfin hε
    Differentiable ℂ Φ ∧
    ∀ i : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip i),
      q.IsHolomorphic ∧ (fun x => Φ x i) = Poly.toFnParam q := by
  intro Ls
  have hrecip_lt : ∀ i : Fin n, i.val < v → Λ'.recip i = Ls.recip i := by
    intro i hi_lt
    change (Λ' i)⁻¹ = ((W2.CnWeight.ofWeight hfin) i)⁻¹
    rw [hΛ' i]
    simp only [hi_lt, ↓reduceIte, W2.CnWeight.coe_ofWeight hfin]
  have hlam'_pos : 0 < lam' := by
    have h1 : 1 ≤ Λ₀.toRealTuple ⟨v - 1, by omega⟩ := (W2.CnWeight.ofWeight hfin).one_le _
    linarith
  have hrecip_ge : ∀ j : Fin n, v ≤ j.val → Λ'.recip j = (lam')⁻¹ := by
    intro j hj
    have hnot : ¬ j.val < v := by omega
    rw [W2.CnWeight.recip_apply, hΛ' j]
    simp only [hnot, ↓reduceIte]
  let Φ₀ : Cn n → Cn n := paramSlice Φ 0
  -- Step 1: `Φ₀ := Φ(·, 0) ∈ 𝒦(Λ₀) ∩ 𝒦(Λ')`.
  have step1 : Φ₀ ∈ Ls.base.kmaps ∧ Φ₀ ∈ Λ'.kmaps :=
    ⟨(W2.KmapStructure Ls hiv).2.1, hv 0⟩
  -- Step 1(a): For `i < v`, `Φ₀_i` depends only on `w_{< v}`.
  have step1a : ∀ i : Fin n, i.val < v →
      ∃ p₀ ∈ Hclass Ls.recip (Ls.recip i),
        p₀.IsHolomorphic ∧ (fun w => Φ₀ w i) = Poly.toFn p₀ ∧
        W2.DependsOnZ {j : Fin n | j.val < v} p₀ := by
    intro i hi_lt
    obtain ⟨p₀, hp₀_mem, hp₀_hol, hp₀_fn⟩ := step1.1.1 i
    refine ⟨p₀, hp₀_mem, hp₀_hol, hp₀_fn, ?_⟩
    rcases hviii₀ with hlt | hdep
    · obtain ⟨p', hp'_mem, _, hp'_fn⟩ := step1.2.1 i
      have hp_eq : p₀ = p' := Poly.toFn_injective (hp₀_fn.symm.trans hp'_fn)
      subst hp_eq
      intro α β hc j hj
      have hj_ge : v ≤ j.val := by
        change ¬ j.val < v at hj
        omega
      have hw0 : wt Ls.recip α β = Ls.recip i := (mem_Hclass_iff.mp hp₀_mem) α β hc
      have hw' : wt Λ'.recip α β = Λ'.recip i := (mem_Hclass_iff.mp hp'_mem) α β hc
      rw [hrecip_lt i hi_lt] at hw'
      have hdiff : ∑ k : Fin n, ((α k : ℝ) + (β k : ℝ)) * (Λ'.recip k - Ls.recip k) = 0 := by
        have hsub : wt Λ'.recip α β - wt Ls.recip α β = 0 := by rw [hw', hw0, sub_self]
        simpa [wt, mul_sub, Finset.sum_sub_distrib] using hsub
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ((α k : ℝ) + (β k : ℝ)) * (Λ'.recip k - Ls.recip k) := by
        intro k _
        by_cases hk : k.val < v
        · rw [hrecip_lt k hk, sub_self, mul_zero]
        · have hk_ge : v ≤ k.val := by omega
          have hmono : Λ₀.toRealTuple ⟨v, hvn⟩ ≤ Λ₀.toRealTuple k :=
            (W2.CnWeight.ofWeight hfin).mono (Fin.mk_le_mk.mpr hk_ge)
          have hlt_k : lam' < Λ₀.toRealTuple k := lt_of_lt_of_le hlt hmono
          have hrec_lt : Ls.recip k < Λ'.recip k := by
            rw [hrecip_ge k hk_ge]
            change (Λ₀.toRealTuple k)⁻¹ < (lam')⁻¹
            exact inv_strictAnti₀ hlam'_pos hlt_k
          have h1 : 0 ≤ (α k : ℝ) + (β k : ℝ) := by positivity
          exact mul_nonneg h1 (sub_nonneg.mpr hrec_lt.le)
      have hj_zero : ((α j : ℝ) + (β j : ℝ)) * (Λ'.recip j - Ls.recip j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff j (Finset.mem_univ j)
      have hmono_j : Λ₀.toRealTuple ⟨v, hvn⟩ ≤ Λ₀.toRealTuple j :=
        (W2.CnWeight.ofWeight hfin).mono (Fin.mk_le_mk.mpr hj_ge)
      have hlt_j : lam' < Λ₀.toRealTuple j := lt_of_lt_of_le hlt hmono_j
      have hrec_lt_j : Ls.recip j < Λ'.recip j := by
        rw [hrecip_ge j hj_ge]
        change (Λ₀.toRealTuple j)⁻¹ < (lam')⁻¹
        exact inv_strictAnti₀ hlam'_pos hlt_j
      have hsum0 : (α j : ℝ) + (β j : ℝ) = 0 :=
        (mul_eq_zero.mp hj_zero).resolve_right (sub_ne_zero.mpr hrec_lt_j.ne')
      have hα0 : (α j : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ α j by positivity, show (0 : ℝ) ≤ β j by positivity]
      have hβ0 : (β j : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ α j by positivity, show (0 : ℝ) ≤ β j by positivity]
      exact ⟨Nat.cast_eq_zero.mp hα0, Nat.cast_eq_zero.mp hβ0⟩
    · obtain ⟨p, hp_fn, hp_dep⟩ := hdep i hi_lt
      have hp_eq : p₀ = p := Poly.toFn_injective (hp₀_fn.symm.trans hp_fn)
      rwa [hp_eq]
  -- Step 1(b): `Φ₀` is a bijection with inverse in `𝒦(Λ₀) ∩ 𝒦(Λ')` fixing tail coordinates and commuting with `zHead`.
  have step1b :
      Function.Bijective Φ₀ ∧
      kmapInvCn Φ₀ ∈ Ls.base.kmaps ∧
      kmapInvCn Φ₀ ∈ Λ'.kmaps ∧
      (∀ i : Fin n, v ≤ i.val → ∀ ζ : Cn n, kmapInvCn Φ₀ ζ i = ζ i) ∧
      (∀ ζ : Cn n, kmapInvCn Φ₀ (W2.zHead v ζ) = W2.zHead v (kmapInvCn Φ₀ ζ)) := by
    obtain ⟨hBij, hInvBase⟩ := (lem51 Ls.base).2 Φ₀ step1.1
    obtain ⟨_, hInvLam'⟩ := (lem51 Λ').2 Φ₀ step1.2
    have htail : ∀ i : Fin n, v ≤ i.val → ∀ ζ : Cn n, kmapInvCn Φ₀ ζ i = ζ i := by
      intro i hi ζ
      have happly := apply_kmapInvCn_self hBij ζ
      have hi_fix : Φ₀ (kmapInvCn Φ₀ ζ) i = kmapInvCn Φ₀ ζ i :=
        hvi i hi (kmapInvCn Φ₀ ζ) 0
      rw [← hi_fix, happly]
    have hzhead : ∀ ζ : Cn n, kmapInvCn Φ₀ (W2.zHead v ζ) = W2.zHead v (kmapInvCn Φ₀ ζ) := by
      intro ζ
      let w := kmapInvCn Φ₀ ζ
      have hΦw : Φ₀ (W2.zHead v w) = W2.zHead v ζ := by
        apply Cn.ext
        intro i
        by_cases hi : i.val < v
        · obtain ⟨p₀, _, _, hp₀_fn, hp₀_dep⟩ := step1a i hi
          calc Φ₀ (W2.zHead v w) i
              = Poly.toFn p₀ (W2.zHead v w) := congrFun hp₀_fn (W2.zHead v w)
            _ = Poly.toFn p₀ w := hp₀_dep.toFn_projCoords w
            _ = Φ₀ w i := (congrFun hp₀_fn w).symm
            _ = ζ i := congrArg (fun z : Cn n => z i) (apply_kmapInvCn_self hBij ζ)
            _ = (W2.zHead v ζ) i := by simp [hi]
        · have hi_ge : v ≤ i.val := by omega
          calc Φ₀ (W2.zHead v w) i
              = (W2.zHead v w) i := hvi i hi_ge (W2.zHead v w) 0
            _ = 0 := by simp [hi]
            _ = (W2.zHead v ζ) i := by simp [hi]
      apply hBij.injective
      rw [apply_kmapInvCn_self hBij (W2.zHead v ζ), hΦw]
    exact ⟨hBij, hInvBase, hInvLam', htail, hzhead⟩
  -- Step 1(c): `ψ(ζ, θ) := Φ(Φ₀⁻¹(ζ), θ)` lies in `𝒦(Λ*)` with slices in `𝒦(Λ')`, fixes tail and `0`-slice, and `r(ψ(ζ, θ), θ)` depends only on `(ζ_{< v}, θ)`.
  let ψ : Cn n × Cn N → Cn n := kmapComp Φ (fun x => kmapInvCn Φ₀ x.1)
  have step1c :
      ψ ∈ Ls.kmaps N ∧
      (∀ θ : Cn N, paramSlice ψ θ ∈ Λ'.kmaps) ∧
      (∀ i : Fin n, v ≤ i.val → ∀ (ζ : Cn n) (θ : Cn N), ψ (ζ, θ) i = ζ i) ∧
      (∀ ζ : Cn n, ψ (ζ, 0) = ζ) ∧
      (∀ (θ : Cn N) (ζ : Cn n), r (ψ (ζ, θ), θ) = r (ψ (W2.zHead v ζ, θ), θ)) ∧
      (∀ (w : Cn n) (θ : Cn N), Φ (w, θ) = ψ (Φ₀ w, θ)) := by
    have hInv_kmap : (fun x : Cn n × Cn N => kmapInvCn Φ₀ x.1) ∈ Ls.kmaps N :=
      (W2.KmapStructure Ls hiv).2.2 (kmapInvCn Φ₀) step1b.2.1
    have hψ_mem : ψ ∈ Ls.kmaps N := (lem65 hN Ls).1 Φ hiv _ hInv_kmap
    have hψ_slice : ∀ θ : Cn N, paramSlice ψ θ ∈ Λ'.kmaps := by
      intro θ
      change (paramSlice Φ θ ∘ kmapInvCn Φ₀) ∈ Λ'.kmaps
      exact (lem51 Λ').1 (paramSlice Φ θ) (hv θ) (kmapInvCn Φ₀) step1b.2.2.1
    have hψ_tail : ∀ i : Fin n, v ≤ i.val → ∀ (ζ : Cn n) (θ : Cn N), ψ (ζ, θ) i = ζ i := by
      intro i hi ζ θ
      change Φ (kmapInvCn Φ₀ ζ, θ) i = ζ i
      rw [hvi i hi (kmapInvCn Φ₀ ζ) θ, step1b.2.2.2.1 i hi ζ]
    have hψ_zero : ∀ ζ : Cn n, ψ (ζ, 0) = ζ := by
      intro ζ
      exact apply_kmapInvCn_self step1b.1 ζ
    have hψ_indep : ∀ (θ : Cn N) (ζ : Cn n), r (ψ (ζ, θ), θ) = r (ψ (W2.zHead v ζ, θ), θ) := by
      intro θ ζ
      change r (Φ (kmapInvCn Φ₀ ζ, θ), θ) = r (Φ (kmapInvCn Φ₀ (W2.zHead v ζ), θ), θ)
      rw [step1b.2.2.2.2 ζ]
      exact hvii θ (kmapInvCn Φ₀ ζ)
    have hΦ_eq : ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) = ψ (Φ₀ w, θ) := by
      intro w θ
      change Φ (w, θ) = Φ (kmapInvCn Φ₀ (Φ₀ w), θ)
      rw [kmapInvCn_apply_self step1b.1 w]
    exact ⟨hψ_mem, hψ_slice, hψ_tail, hψ_zero, hψ_indep, hΦ_eq⟩
  -- Step 1(d): Catlin (viii): `ψ((ζ_{< v}, 0), θ) = (ζ_{< v}, 0)`.
  have step1d : ∀ (ζ : Cn n) (θ : Cn N), ψ (W2.zHead v ζ, θ) = W2.zHead v ζ := by
    intro ζ θ
    apply Cn.ext
    intro i
    by_cases hi : i.val < v
    · obtain ⟨q, hq_mem, _, hq_fn⟩ := step1c.1.1 i
      have hslice_mem : ∀ θ' : Cn N, Poly.slice q θ' ∈ Hclass Λ'.recip (Λ'.recip i) := by
        intro θ'
        obtain ⟨pθ, hpθ_mem, _, hpθ_fn⟩ := (step1c.2.1 θ').1 i
        have hfn_eq : Poly.toFn (Poly.slice q θ') = Poly.toFn pθ := by
          funext z
          rw [Poly.toFn_slice]
          exact (congrFun hq_fn (z, θ')).symm.trans (congrFun hpθ_fn z)
        rwa [Poly.toFn_injective hfn_eq]
      have hwt_lam' := ((W2.monomialCalculus Ls q 0 (Λ'.recip i) 0).2.2.2.2.2.2.1 Λ').1 hslice_mem
      have hq_indep : ∀ α β γ δ, Poly.zcoeffParam q α β γ δ ≠ 0 →
          (∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0) → γ = 0 ∧ δ = 0 := by
        intro α β γ δ hc htail
        have h1 : Λ'.monomWt α β = Λ'.recip i := by
          by_contra hne
          exact hc (hwt_lam' α β γ δ hne)
        rw [hrecip_lt i hi] at h1
        have h2 : Ls.wt α β γ δ = Ls.recip i :=
          (mem_HclassParam_iff Ls.recip Ls.eps (Ls.recip i) q).mp hq_mem α β γ δ hc
        have hwt_eq : Λ'.monomWt α β = wt Ls.recip α β := by
          unfold W2.CnWeight.monomWt Catlin.wt
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < v
          · rw [hrecip_lt j hj]
          · obtain ⟨hαj, hβj⟩ := htail j (by omega)
            simp [hαj, hβj]
        have h2' : wt Ls.recip α β + ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = Ls.recip i := by
          rw [← wtParam_eq Ls.recip Ls.eps α β γ δ]
          exact h2
        have hsum_zero : ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 := by
          linarith [h1, hwt_eq, h2']
        have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin N)),
            0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := fun l _ =>
          div_nonneg (by positivity) Ls.eps_pos.le
        have hterm0 : ∀ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 := fun l =>
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero l (Finset.mem_univ l)
        refine ⟨funext fun l => ?_, funext fun l => ?_⟩
        · have hl := (div_eq_zero_iff.mp (hterm0 l)).resolve_right Ls.eps_pos.ne'
          have h0 : (γ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ γ l by positivity, show (0 : ℝ) ≤ δ l by positivity]
          exact Nat.cast_eq_zero.mp h0
        · have hl := (div_eq_zero_iff.mp (hterm0 l)).resolve_right Ls.eps_pos.ne'
          have h0 : (δ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ γ l by positivity, show (0 : ℝ) ≤ δ l by positivity]
          exact Nat.cast_eq_zero.mp h0
      have heval := toFnParam_zHead_indep_theta v q hq_indep ζ θ
      have hψθ : ψ (W2.zHead v ζ, θ) i = Poly.toFnParam q (W2.zHead v ζ, θ) :=
        congrFun hq_fn (W2.zHead v ζ, θ)
      have hψ0 : ψ (W2.zHead v ζ, 0) i = Poly.toFnParam q (W2.zHead v ζ, 0) :=
        congrFun hq_fn (W2.zHead v ζ, 0)
      rw [hψθ, heval, ← hψ0, step1c.2.2.2.1 (W2.zHead v ζ)]
    · exact step1c.2.2.1 i (by omega) (W2.zHead v ζ) θ
  -- Step 1(e): `Rψ(ζ, θ) := r(ψ(ζ, θ), θ)` is `θ`-independent and depends only on `ζ_{< v}`.
  let Rψ : Cn n × Cn N → ℝ := fun x => r (ψ x, x.2)
  have step1e :
      ∃ P_R ∈ Ls.hclass N 1,
        cplx Rψ = Poly.toFnParam P_R ∧
        (∀ θ : Cn N, cplx (paramSlice Rψ θ) ∈ Aclass Λ'.recip 1) ∧
        (∀ α β γ δ, Poly.zcoeffParam P_R α β γ δ ≠ 0 →
          (∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0) ∧ γ = 0 ∧ δ = 0) := by
    have hR_hclass : cplx Rψ ∈ Ls.hclassFn N 1 :=
      (W2.pullbackClasses Ls step1c.1).1 1 (cplx r) hi
    obtain ⟨P_R, hPR_mem, hPR_fn⟩ := hR_hclass
    have hR_aclass : ∀ θ : Cn N, cplx (paramSlice Rψ θ) ∈ Aclass Λ'.recip 1 := by
      intro θ
      have heq : cplx (paramSlice Rψ θ) = cplx (paramSlice r θ) ∘ paramSlice ψ θ := rfl
      rw [heq]
      exact ((W2.AclassComp Λ' (hii θ)).2 (paramSlice ψ θ) (step1c.2.1 θ)).2
    have hPR_mono : ∀ α β γ δ, Poly.zcoeffParam P_R α β γ δ ≠ 0 →
        (∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0) ∧ γ = 0 ∧ δ = 0 := by
      have htail : ∀ α β γ δ, Poly.zcoeffParam P_R α β γ δ ≠ 0 →
          ∀ j : Fin n, v ≤ j.val → α j = 0 ∧ β j = 0 := by
        intro α β γ δ hc j hj
        have hindep : ∀ (θ : Cn N) (z : Cn n) (c : ℂ),
            Poly.toFn (Poly.slice P_R θ) (z + c • Cn.e j) = Poly.toFn (Poly.slice P_R θ) z := by
          intro θ z c
          rw [Poly.toFn_slice P_R θ]
          change Poly.toFnParam P_R (z + c • Cn.e j, θ) = Poly.toFnParam P_R (z, θ)
          have h1 : Poly.toFnParam P_R (z + c • Cn.e j, θ) = cplx Rψ (z + c • Cn.e j, θ) :=
            (congrFun hPR_fn (z + c • Cn.e j, θ)).symm
          have h2 : Poly.toFnParam P_R (z, θ) = cplx Rψ (z, θ) :=
            (congrFun hPR_fn (z, θ)).symm
          rw [h1, h2]
          change (r (ψ (z + c • Cn.e j, θ), θ) : ℂ) = (r (ψ (z, θ), θ) : ℂ)
          rw [step1c.2.2.2.2.1 θ (z + c • Cn.e j), step1c.2.2.2.2.1 θ z, zHead_add_smul_e hj z c]
        have hdz0 : dzParam j (Poly.toFnParam P_R) = 0 := by
          funext ⟨z, θ⟩
          have hdiff : DifferentiableAt ℝ (Poly.toFnParam P_R) (z, θ) :=
            ((Poly.contDiff_toFnParam (k := ∞) P_R).contDiffAt).differentiableAt (by simp)
          rw [dzParam_eq_dz_slice hdiff j]
          have hps : paramSlice (Poly.toFnParam P_R) θ = Poly.toFn (Poly.slice P_R θ) :=
            (Poly.toFn_slice P_R θ).symm
          rw [hps, dz_eq_zero_of_indep (hindep θ)]
          rfl
        have hdzbar0 : dzbarParam j (Poly.toFnParam P_R) = 0 := by
          funext ⟨z, θ⟩
          have hdiff : DifferentiableAt ℝ (Poly.toFnParam P_R) (z, θ) :=
            ((Poly.contDiff_toFnParam (k := ∞) P_R).contDiffAt).differentiableAt (by simp)
          rw [dzbarParam_eq_dzbar_slice hdiff j]
          have hps : paramSlice (Poly.toFnParam P_R) θ = Poly.toFn (Poly.slice P_R θ) :=
            (Poly.toFn_slice P_R θ).symm
          rw [hps, dzbar_eq_zero_of_indep (hindep θ)]
          rfl
        rw [Poly.dzParam_toFnParam, Poly.toFnParam_eq_zero_iff, Poly.pderivZ_eq_zero_iff] at hdz0
        rw [Poly.dzbarParam_toFnParam, Poly.toFnParam_eq_zero_iff, Poly.pderivZbar_eq_zero_iff] at hdzbar0
        have hc' : Poly.zcoeff P_R (Sum.elim α γ) (Sum.elim β δ) ≠ 0 := hc
        exact ⟨hdz0 _ _ hc', hdzbar0 _ _ hc'⟩
      intro α β γ δ hc
      have htail' := htail α β γ δ hc
      refine ⟨htail', ?_⟩
      have hA : ∀ θ : Cn N, paramSlice (Poly.toFnParam P_R) θ ∈ Aclass Λ'.recip 1 := by
        intro θ
        have heq : paramSlice (Poly.toFnParam P_R) θ = cplx (paramSlice Rψ θ) := by
          funext z
          exact (congrFun hPR_fn (z, θ)).symm
        rw [heq]
        exact hR_aclass θ
      have hwt_ge : 1 ≤ Λ'.monomWt α β := by
        by_contra hlt
        push Not at hlt
        exact hc (((W2.monomialCalculus Ls P_R 0 1 0).2.2.2.2.2.2.1 Λ').2 hA α β γ δ hlt)
      have hwt_eq : Λ'.monomWt α β = wt Ls.recip α β := by
        unfold W2.CnWeight.monomWt Catlin.wt
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < v
        · rw [hrecip_lt j hj]
        · obtain ⟨hαj, hβj⟩ := htail' j (by omega)
          simp [hαj, hβj]
      have hhom : Ls.wt α β γ δ = 1 :=
        (mem_HclassParam_iff Ls.recip Ls.eps 1 P_R).mp hPR_mem α β γ δ hc
      have hhom' : wt Ls.recip α β + ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 1 := by
        rw [← wtParam_eq Ls.recip Ls.eps α β γ δ]
        exact hhom
      have hsum_le : ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps ≤ 0 := by
        linarith [hwt_ge, hwt_eq, hhom']
      have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps := fun l _ =>
        div_nonneg (by positivity) Ls.eps_pos.le
      have hsum_zero : ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
      have hterm0 : ∀ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps = 0 := fun l =>
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero l (Finset.mem_univ l)
      refine ⟨funext fun l => ?_, funext fun l => ?_⟩
      · have hl := (div_eq_zero_iff.mp (hterm0 l)).resolve_right Ls.eps_pos.ne'
        have h0 : (γ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ γ l by positivity, show (0 : ℝ) ≤ δ l by positivity]
        exact Nat.cast_eq_zero.mp h0
      · have hl := (div_eq_zero_iff.mp (hterm0 l)).resolve_right Ls.eps_pos.ne'
        have h0 : (δ l : ℝ) = 0 := by linarith [show (0 : ℝ) ≤ γ l by positivity, show (0 : ℝ) ≤ δ l by positivity]
        exact Nat.cast_eq_zero.mp h0
    exact ⟨P_R, hPR_mem, hPR_fn, hR_aclass, hPR_mono⟩
  -- Step 1(f): `s(ζ) := Rψ(ζ, 0) = r(ζ, 0)` satisfies `NF`, `P_s ∈ ℋ(1; Λ')`, and `Rψ(ζ, θ) = s(ζ)`.
  let s : Cn n → ℝ := paramSlice r 0
  have step1f :
      ∃ P_s : Poly (Fin n),
        P_s ∈ Hclass Λ'.recip 1 ∧
        cplx s = Poly.toFn P_s ∧
        W2.DependsOnZ {j : Fin n | j.val < v} P_s ∧
        s 0 = 0 ∧
        fderiv ℝ s 0 ≠ 0 ∧
        W2.NF s (Λ₀.prefixTuple v) ∧
        (∀ (ζ : Cn n) (θ : Cn N), Rψ (ζ, θ) = s ζ) := by
    obtain ⟨P_R, hPR_mem, hPR_fn, _, hPR_mono⟩ := step1e
    let P_s : Poly (Fin n) := Poly.slice P_R 0
    have hPs_dep : W2.DependsOnZ {j : Fin n | j.val < v} P_s := by
      intro α β hc j hj
      rw [Poly.zcoeff_slice_zero] at hc
      exact (hPR_mono α β 0 0 hc).1 j (by change ¬ j.val < v at hj; omega)
    have hPs_hom0 : P_s ∈ Hclass Ls.recip 1 := HclassParam.slice_zero hPR_mem
    have hPs_hom' : P_s ∈ Hclass Λ'.recip 1 := by
      rw [mem_Hclass_iff]
      intro α β hc
      have h0 := (mem_Hclass_iff.mp hPs_hom0) α β hc
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < v
      · rw [hrecip_lt j hj]
      · obtain ⟨hαj, hβj⟩ := hPs_dep α β hc j hj
        simp [hαj, hβj]
    have hs_eq : cplx s = Poly.toFn P_s := by
      funext ζ
      rw [Poly.toFn_slice]
      have hs0 : s ζ = Rψ (ζ, 0) := by
        change r (ζ, 0) = r (ψ (ζ, 0), 0)
        rw [step1c.2.2.2.1 ζ]
      have hPR0 := congrFun hPR_fn (ζ, 0)
      change (Rψ (ζ, 0) : ℂ) = Poly.toFnParam P_R (ζ, 0) at hPR0
      change (s ζ : ℂ) = Poly.toFnParam P_R (ζ, 0)
      rw [hs0, hPR0]
    have hRψ_indep : ∀ (ζ : Cn n) (θ : Cn N), Rψ (ζ, θ) = s ζ := by
      intro ζ θ
      have hPR_eq := toFnParam_eq_zero_theta P_R (fun α β γ δ hc => (hPR_mono α β γ δ hc).2) ζ θ
      have hcplx : (Rψ (ζ, θ) : ℂ) = (s ζ : ℂ) := by
        calc (Rψ (ζ, θ) : ℂ) = Poly.toFnParam P_R (ζ, θ) := congrFun hPR_fn (ζ, θ)
          _ = Poly.toFnParam P_R (ζ, 0) := hPR_eq
          _ = Poly.toFn P_s ζ := by rw [Poly.toFn_slice]
          _ = (s ζ : ℂ) := (congrFun hs_eq ζ).symm
      exact Complex.ofReal_inj.mp hcplx
    exact ⟨P_s, hPs_hom', hs_eq, hPs_dep, hiii.1, hiii.2.1, hiii.2.2, hRψ_indep⟩
  -- Step 1(g): Catlin (9.1): with `χ := ψ⁻¹ ∈ 𝒦(Λ*)`, `r(z, θ) = s(χ(z, θ))`.
  let χ : Cn n × Cn N → Cn n := kmapInv ψ
  have step1g :
      χ ∈ Ls.kmaps N ∧
      (∀ θ : Cn N, paramSlice χ θ ∈ Λ'.kmaps) ∧
      (∀ (z : Cn n) (θ : Cn N), ψ (χ (z, θ), θ) = z) ∧
      (∀ (w : Cn n) (θ : Cn N), χ (ψ (w, θ), θ) = w) ∧
      (∀ (z : Cn n) (θ : Cn N), χ (W2.zHead v z, θ) = W2.zHead v z) ∧
      (∀ i : Fin n, v ≤ i.val → ∀ (z : Cn n) (θ : Cn N), χ (z, θ) i = z i) ∧
      (∀ (z : Cn n) (θ : Cn N), r (z, θ) = s (χ (z, θ))) := by
    obtain ⟨_, hψχ, hχψ, hχ_mem⟩ := (lem65 hN Ls).2 ψ step1c.1
    have hχ_slice : ∀ θ : Cn N, paramSlice χ θ ∈ Λ'.kmaps := by
      intro θ
      rw [paramSlice_kmapInv]
      exact ((lem51 Λ').2 (paramSlice ψ θ) (step1c.2.1 θ)).2
    have hχ_zhead : ∀ (z : Cn n) (θ : Cn N), χ (W2.zHead v z, θ) = W2.zHead v z := by
      intro z θ
      calc χ (W2.zHead v z, θ)
          = χ (ψ (W2.zHead v z, θ), θ) := by rw [step1d z θ]
        _ = W2.zHead v z := hχψ (W2.zHead v z) θ
    have hχ_tail : ∀ i : Fin n, v ≤ i.val → ∀ (z : Cn n) (θ : Cn N), χ (z, θ) i = z i := by
      intro i hi z θ
      calc χ (z, θ) i
          = ψ (χ (z, θ), θ) i := (step1c.2.2.1 i hi (χ (z, θ)) θ).symm
        _ = z i := congrArg (fun w : Cn n => w i) (hψχ z θ)
    have hr_eq : ∀ (z : Cn n) (θ : Cn N), r (z, θ) = s (χ (z, θ)) := by
      intro z θ
      obtain ⟨_, _, _, _, _, _, _, hRψ_indep⟩ := step1f
      calc r (z, θ)
          = r (ψ (χ (z, θ), θ), θ) := by rw [hψχ z θ]
        _ = Rψ (χ (z, θ), θ) := rfl
        _ = s (χ (z, θ)) := hRψ_indep (χ (z, θ)) θ
    exact ⟨hχ_mem, hχ_slice, hψχ, hχψ, hχ_zhead, hχ_tail, hr_eq⟩
  -- Part B: mixed derivatives vanish.
  let φ : Cn N → Cn n × Cn N → Cn n := fun θ₀ x => χ (ψ (x.1, θ₀), x.2)
  let ρ : Cn N → Cn n × Cn N → ℝ := fun θ₀ x => r (ψ (x.1, θ₀), x.2)
  -- Step 2(a): Properties of `φ`.
  have step2a : ∀ θ₀ : Cn N,
      (∀ i : Fin n, ∃ q : Poly (Fin n ⊕ Fin N),
        q.IsHolomorphicInZ ∧ (fun x => φ θ₀ x i) = Poly.toFnParam q) ∧
      (∀ θ : Cn N, paramSlice (φ θ₀) θ ∈ Λ'.kmaps) ∧
      (∀ u : Cn n, φ θ₀ (u, θ₀) = u) ∧
      (∀ i : Fin n, v ≤ i.val → ∀ (u : Cn n) (θ : Cn N), φ θ₀ (u, θ) i = u i) := by
    intro θ₀
    have hpoly := comp_poly_holInZ_lem91 step1g.1 (step1c.2.1 θ₀)
    have hslice : ∀ θ : Cn N, paramSlice (φ θ₀) θ ∈ Λ'.kmaps := by
      intro θ
      change (paramSlice χ θ ∘ paramSlice ψ θ₀) ∈ Λ'.kmaps
      exact (lem51 Λ').1 (paramSlice χ θ) (step1g.2.1 θ) (paramSlice ψ θ₀) (step1c.2.1 θ₀)
    have hdiag : ∀ u : Cn n, φ θ₀ (u, θ₀) = u := fun u => step1g.2.2.2.1 u θ₀
    have htail : ∀ i : Fin n, v ≤ i.val → ∀ (u : Cn n) (θ : Cn N), φ θ₀ (u, θ) i = u i := by
      intro i hi u θ
      calc φ θ₀ (u, θ) i
          = χ (ψ (u, θ₀), θ) i := rfl
        _ = ψ (u, θ₀) i := step1g.2.2.2.2.2.1 i hi (ψ (u, θ₀)) θ
        _ = u i := step1c.2.2.1 i hi u θ₀
    exact ⟨hpoly, hslice, hdiag, htail⟩
  -- Smoothness helpers for `φ`, `s`, and `ρ`.
  have hφ_cd : ∀ θ₀ : Cn N, ContDiff ℝ ∞ (φ θ₀) := by
    intro θ₀
    choose qφ _ hqφ_fn using (step2a θ₀).1
    have hsum : φ θ₀ = fun x => ∑ i : Fin n, (Poly.toFnParam (qφ i) x) • (Cn.e i : Cn n) := by
      funext x
      rw [Cn.eq_sum_smul_e (φ θ₀ x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [congrFun (hqφ_fn i) x]
    rw [hsum]
    exact ContDiff.sum fun i _ => (Poly.contDiff_toFnParam (qφ i)).smul contDiff_const
  -- Step 2(b): Catlin (9.2): `ρ = s ∘ φ`.
  have step2b : ∀ (θ₀ : Cn N) (u : Cn n) (θ : Cn N),
      ρ θ₀ (u, θ) = s (φ θ₀ (u, θ)) := fun θ₀ u θ => step1g.2.2.2.2.2.2 (ψ (u, θ₀)) θ
  have hρ_cd : ∀ θ₀ : Cn N, ContDiff ℝ ∞ (cplx (ρ θ₀)) := by
    intro θ₀
    obtain ⟨P_s, _, hs_eq, _, _, _, _, _⟩ := step1f
    have heq : cplx (ρ θ₀) = (Poly.toFn P_s) ∘ φ θ₀ := by
      funext ⟨u, θ⟩
      change (ρ θ₀ (u, θ) : ℂ) = Poly.toFn P_s (φ θ₀ (u, θ))
      rw [step2b θ₀ u θ]
      exact congrFun hs_eq (φ θ₀ (u, θ))
    rw [heq]
    exact (Poly.contDiff_toFn P_s).comp (hφ_cd θ₀)
  -- Step 2(c): `ρ` is plurisubharmonic on `ℂⁿ × ℂᴺ`.
  have step2c : ∀ θ₀ : Cn N, IsPshParam (ρ θ₀) := by
    intro θ₀
    let G : Cn n × Cn N → Cn n × Cn N := fun x => (paramSlice ψ θ₀ x.1, x.2)
    let Ginv : Cn n × Cn N → Cn n × Cn N := fun x => (paramSlice χ θ₀ x.1, x.2)
    let F : Cn (n + N) → Cn (n + N) := paramEquiv ∘ G ∘ paramEquiv.symm
    let Finv : Cn (n + N) → Cn (n + N) := paramEquiv ∘ Ginv ∘ paramEquiv.symm
    have hG_diff : Differentiable ℂ G :=
      ((Kmaps.differentiable (step1c.2.1 θ₀)).comp differentiable_fst).prodMk differentiable_snd
    have hGinv_diff : Differentiable ℂ Ginv :=
      ((Kmaps.differentiable (step1g.2.1 θ₀)).comp differentiable_fst).prodMk differentiable_snd
    have hF_diff : DifferentiableOn ℂ F Set.univ :=
      (paramEquiv.differentiable.comp (hG_diff.comp paramEquiv.symm.differentiable)).differentiableOn
    have hFinv_diff : DifferentiableOn ℂ Finv Set.univ :=
      (paramEquiv.differentiable.comp (hGinv_diff.comp paramEquiv.symm.differentiable)).differentiableOn
    have hLeft : ∀ y ∈ Set.univ, Finv (F y) = y := by
      intro y _
      simp only [F, Finv, Function.comp_apply, paramEquiv.symm_apply_apply]
      have hGG : Ginv (G (paramEquiv.symm y)) = paramEquiv.symm y := by
        ext1
        · exact step1g.2.2.2.1 (paramEquiv.symm y).1 θ₀
        · rfl
      rw [hGG, paramEquiv.apply_symm_apply]
    have hRight : ∀ y ∈ Set.univ, F (Finv y) = y := by
      intro y _
      simp only [F, Finv, Function.comp_apply, paramEquiv.symm_apply_apply]
      have hGG : G (Ginv (paramEquiv.symm y)) = paramEquiv.symm y := by
        ext1
        · exact step1g.2.2.1 (paramEquiv.symm y).1 θ₀
        · rfl
      rw [hGG, paramEquiv.apply_symm_apply]
    have hBi : IsBiholomorphOn F Set.univ Set.univ :=
      ⟨isOpen_univ, isOpen_univ, hF_diff, Set.mapsTo_univ _ _,
        Finv, hFinv_diff, Set.mapsTo_univ _ _, hLeft, hRight⟩
    have hpshF := (W2.pshOps (by omega : 1 ≤ n + N)).1 hpsh |>.1 hBi
    have heq : (r ∘ paramEquiv.symm) ∘ F = ρ θ₀ ∘ paramEquiv.symm := by
      funext y
      simp only [F, G, Function.comp_apply, paramEquiv.symm_apply_apply, ρ]
    rwa [heq] at hpshF
  -- Step 2(d): Catlin (9.3): `∂_{u_j} ∂_{θ̄_l} ρ(u, θ₀) = 0`.
  have step2d : ∀ (θ₀ : Cn N) (j : Fin n), v ≤ j.val → ∀ (l : Fin N) (u : Cn n),
      dthetabar l (dzParam j (cplx (ρ θ₀))) (u, θ₀) = 0 := by
    intro θ₀ j hj l u
    obtain ⟨P_s, _, hs_eq, hPs_dep, _, _, _, _⟩ := step1f
    have hdzbar_eq : dzbar (Fin.castAdd N j) (cplx (ρ θ₀ ∘ paramEquiv.symm)) =
        (dzbarParam j (cplx (ρ θ₀))) ∘ paramEquiv.symm := by
      funext y
      have h := dzbarParam_eq_dzbar_paramEquiv j (cplx (ρ θ₀)) (paramEquiv.symm y)
      rw [paramEquiv.apply_symm_apply] at h
      exact h.symm
    have hdz_dzbar_0 : dz (Fin.castAdd N j)
        (dzbar (Fin.castAdd N j) (cplx (ρ θ₀ ∘ paramEquiv.symm))) (paramEquiv (u, θ₀)) = 0 := by
      rw [hdzbar_eq, ← dzParam_eq_dz_paramEquiv]
      have hg_cd : ContDiff ℝ ∞ (dzbarParam j (cplx (ρ θ₀))) :=
        contDiffOn_univ.mp ((hρ_cd θ₀).contDiffOn.dzbarParam isOpen_univ j)
      rw [dzParam_eq_dz_slice (hg_cd.contDiffAt.differentiableAt (by simp)) j]
      have hslice_zero : paramSlice (dzbarParam j (cplx (ρ θ₀))) θ₀ = 0 := by
        funext u'
        rw [paramSlice_apply, dzbarParam_eq_dzbar_slice
          (((hρ_cd θ₀).contDiffAt).differentiableAt (by simp)) j]
        have hslice_s : paramSlice (cplx (ρ θ₀)) θ₀ = cplx s := by
          funext w
          change (ρ θ₀ (w, θ₀) : ℂ) = (s w : ℂ)
          rw [step2b θ₀ w θ₀, (step2a θ₀).2.2.1 w]
        rw [hslice_s, hs_eq]
        have hindep : ∀ (z : Cn n) (c : ℂ), Poly.toFn P_s (z + c • Cn.e j) = Poly.toFn P_s z := by
          intro z c
          rw [← hPs_dep.toFn_projCoords (z + c • Cn.e j), ← hPs_dep.toFn_projCoords z]
          change Poly.toFn P_s (W2.zHead v (z + c • Cn.e j)) = Poly.toFn P_s (W2.zHead v z)
          rw [zHead_add_smul_e hj z c]
        rw [dzbar_eq_zero_of_indep hindep]
      rw [hslice_zero]
      exact dz_const j 0 u
    have hmixed := ((W2.pshOps (by omega : 1 ≤ n + N)).2.2.2 (step2c θ₀)
      (paramEquiv (u, θ₀)) (Fin.castAdd N j) (Fin.natAdd n l) hdz_dzbar_0).1
    have hdthetabar_eq : dzbar (Fin.natAdd n l) (cplx (ρ θ₀ ∘ paramEquiv.symm)) =
        (dthetabar l (cplx (ρ θ₀))) ∘ paramEquiv.symm := by
      funext y
      have h := dthetabar_eq_dzbar_paramEquiv l (cplx (ρ θ₀)) (paramEquiv.symm y)
      rw [paramEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hdthetabar_eq, ← dzParam_eq_dz_paramEquiv] at hmixed
    rw [← dzParam_dthetabar_comm ((hρ_cd θ₀).contDiffAt.of_le (by simp)) j l]
    exact hmixed
  -- Step 2(e): Catlin (9.4): chain rule for `∂_{u_j} ρ`.
  have step2e : ∀ (θ₀ : Cn N) (j : Fin n), v ≤ j.val → ∀ x : Cn n × Cn N,
      dzParam j (cplx (ρ θ₀)) x =
        ∑ i : Fin v,
          dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) (φ θ₀ x) *
            dzParam j (fun y => φ θ₀ y ⟨i.val, lt_trans i.isLt hvn⟩) x := by
    intro θ₀ j _ x
    obtain ⟨P_s, _, hs_eq, hPs_dep, _, _, _, _⟩ := step1f
    choose qφ hqφ_holZ hqφ_fn using (step2a θ₀).1
    have hs_diff : DifferentiableAt ℝ (cplx s) (φ θ₀ x) := by
      rw [hs_eq]
      exact ((Poly.contDiff_toFn (k := ∞) P_s).contDiffAt).differentiableAt (by simp)
    have hφ_diff : DifferentiableAt ℝ (φ θ₀) x :=
      ((hφ_cd θ₀).contDiffAt).differentiableAt (by simp)
    have hbar : ∀ i : Fin n, dzbarParam j (fun y => φ θ₀ y i) x = 0 := by
      intro i
      rw [hqφ_fn i]
      exact congrFun ((Poly.isHolomorphicInZ_iff_dzbarParam (qφ i)).mp (hqφ_holZ i) j) x
    have hcomp : cplx (ρ θ₀) = (cplx s) ∘ φ θ₀ := by
      funext ⟨u, θ⟩
      exact congrArg Complex.ofReal (step2b θ₀ u θ)
    rw [hcomp, dzParam_comp_cn_of_dzbarParam_eq_zero hs_diff hφ_diff hbar]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n => i.val < v)]
    have htail_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < v),
        dz i (cplx s) (φ θ₀ x) * dzParam j (fun y => φ θ₀ y i) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi_ge : v ≤ i.val := by
        have := (Finset.mem_filter.mp hi).2
        omega
      have hindep : ∀ (z : Cn n) (c : ℂ), cplx s (z + c • Cn.e i) = cplx s z := by
        intro z c
        rw [hs_eq, ← hPs_dep.toFn_projCoords (z + c • Cn.e i), ← hPs_dep.toFn_projCoords z]
        change Poly.toFn P_s (W2.zHead v (z + c • Cn.e i)) = Poly.toFn P_s (W2.zHead v z)
        rw [zHead_add_smul_e hi_ge z c]
      rw [dz_eq_zero_of_indep hindep, Pi.zero_apply, zero_mul]
    rw [htail_zero, add_zero]
    refine (Finset.sum_bij (fun (i : Fin v) _ => (⟨i.val, lt_trans i.isLt hvn⟩ : Fin n))
      (fun (i : Fin v) _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm
  -- Step 2(f): Catlin (9.5): apply `∂_{θ̄_l}` at `θ = θ₀`.
  have step2f : ∀ (θ₀ : Cn N) (j : Fin n), v ≤ j.val → ∀ (l : Fin N)
      (qφ : Fin n → Poly (Fin n ⊕ Fin N)),
      (∀ i : Fin n, (qφ i).IsHolomorphicInZ ∧ (fun x => φ θ₀ x i) = Poly.toFnParam (qφ i)) →
      ∀ u : Cn n,
        ∑ i : Fin v,
          dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) u *
            Poly.toFn (Poly.slice
              (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
                (MvPolynomial.pderiv (Sum.inl (Sum.inl j))
                  (qφ ⟨i.val, lt_trans i.isLt hvn⟩))) θ₀) u = 0 := by
    intro θ₀ j hj l qφ hqφ u
    obtain ⟨P_s, _, hs_eq, _, _, _, _, _⟩ := step1f
    have hfun : dzParam j (cplx (ρ θ₀)) = fun y =>
        ∑ i : Fin v,
          dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) (φ θ₀ y) *
            dzParam j (fun z => φ θ₀ z ⟨i.val, lt_trans i.isLt hvn⟩) y :=
      funext fun y => step2e θ₀ j hj y
    have hd := step2d θ₀ j hj l u
    rw [hfun] at hd
    have hterm_diff : ∀ i : Fin v,
        DifferentiableAt ℝ
          (fun y => dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) (φ θ₀ y)) (u, θ₀) ∧
        DifferentiableAt ℝ
          (fun y => dzParam j (fun z => φ θ₀ z ⟨i.val, lt_trans i.isLt hvn⟩) y) (u, θ₀) := by
      intro i
      let i' : Fin n := ⟨i.val, lt_trans i.isLt hvn⟩
      refine ⟨?_, ?_⟩
      · have hdz_cd : ContDiff ℝ ∞ (dz i' (cplx s)) := by
          rw [hs_eq, Poly.dz_toFn]
          exact Poly.contDiff_toFn _
        exact ((hdz_cd.contDiffAt).differentiableAt (by simp)).comp (u, θ₀)
          (((hφ_cd θ₀).contDiffAt).differentiableAt (by simp))
      · have heq : (fun z => φ θ₀ z i') = Poly.toFnParam (qφ i') := (hqφ i').2
        rw [heq, Poly.dzParam_toFnParam]
        exact ((Poly.contDiff_toFnParam (k := ∞) _).contDiffAt).differentiableAt (by simp)
    have hsum_d := dthetabar_finset_sum Finset.univ
      (F := fun (i : Fin v) y =>
        dz ⟨i.val, lt_trans i.isLt hvn⟩ (cplx s) (φ θ₀ y) *
          dzParam j (fun z => φ θ₀ z ⟨i.val, lt_trans i.isLt hvn⟩) y)
      (fun i _ => (hterm_diff i).1.mul (hterm_diff i).2) l
    rw [hsum_d] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    let i' : Fin n := ⟨i.val, lt_trans i.isLt hvn⟩
    rw [dthetabar_mul (hterm_diff i).1 (hterm_diff i).2 l]
    have hdz0 : dzParam j (fun y => φ θ₀ y i') (u, θ₀) = 0 := by
      have hφi_diff : DifferentiableAt ℝ (fun y => φ θ₀ y i') (u, θ₀) := by
        rw [(hqφ i').2]
        exact ((Poly.contDiff_toFnParam (k := ∞) (qφ i')).contDiffAt).differentiableAt (by simp)
      rw [dzParam_eq_dz_slice hφi_diff j]
      have hslice_id : paramSlice (fun y => φ θ₀ y i') θ₀ = fun w => w i' := by
        funext w
        exact congrArg (fun z : Cn n => z i') ((step2a θ₀).2.2.1 w)
      rw [hslice_id, dz_coord]
      have hne : i' ≠ j := fun h => by
        have := congrArg Fin.val h
        change i.val = j.val at this
        omega
      simp [hne]
    have heval_s : dz i' (cplx s) (φ θ₀ (u, θ₀)) = dz i' (cplx s) u := by
      rw [(step2a θ₀).2.2.1 u]
    have hderiv_eq :
        dthetabar l (fun z => dzParam j (fun y => φ θ₀ y i') z) (u, θ₀) =
          Poly.toFn (Poly.slice
            (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
              (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i'))) θ₀) u := by
      have heq : (fun y => φ θ₀ y i') = Poly.toFnParam (qφ i') := (hqφ i').2
      rw [heq, Poly.dzParam_toFnParam, Poly.dthetabar_toFnParam, Poly.toFn_slice]
    rw [hdz0, mul_zero, zero_add, heval_s, hderiv_eq]
  -- Step 2(g): `h_i` is holomorphic and `Λ'`-homogeneous of weight `1/λ_i - 1/λ'`.
  have step2g : ∀ (θ₀ : Cn N) (j : Fin n), v ≤ j.val → ∀ (l : Fin N)
      (qφ : Fin n → Poly (Fin n ⊕ Fin N)),
      (∀ i : Fin n, (qφ i).IsHolomorphicInZ ∧ (fun x => φ θ₀ x i) = Poly.toFnParam (qφ i)) →
      let h : Fin v → Poly (Fin n) := fun i =>
        Poly.slice
          (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
            (MvPolynomial.pderiv (Sum.inl (Sum.inl j))
              (qφ ⟨i.val, lt_trans i.isLt hvn⟩))) θ₀
      (∀ i : Fin v, (h i).IsHolomorphic) ∧
      (∀ i : Fin v, h i ∈ Hclass Λ'.recip (Λ₀.recip ⟨i.val, lt_trans i.isLt hvn⟩ - (lam')⁻¹)) := by
    intro θ₀ j hj l qφ hqφ
    dsimp only
    refine ⟨fun i => ?_, fun i => ?_⟩
    · let i' : Fin n := ⟨i.val, lt_trans i.isLt hvn⟩
      let Q : Poly (Fin n ⊕ Fin N) :=
        MvPolynomial.pderiv (Sum.inr (Sum.inr l))
          (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i'))
      have hQ_holZ : Q.IsHolomorphicInZ := by
        rw [Poly.isHolomorphicInZ_iff_dzbarParam]
        intro k
        funext x
        change dzbarParam k (Poly.toFnParam
          (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
            (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i')))) x = 0
        rw [← Poly.dthetabar_toFnParam, ← Poly.dzParam_toFnParam]
        have hcd : ContDiff ℝ ∞ (Poly.toFnParam (qφ i')) := Poly.contDiff_toFnParam _
        have hdz_cd : ContDiff ℝ ∞ (dzParam j (Poly.toFnParam (qφ i'))) :=
          contDiffOn_univ.mp (hcd.contDiffOn.dzParam isOpen_univ j)
        rw [dzbarParam_dthetabar_comm (hdz_cd.contDiffAt.of_le (by simp)) k l]
        have hinner : dzbarParam k (dzParam j (Poly.toFnParam (qφ i'))) = 0 := by
          funext y
          rw [← dzParam_dzbarParam_comm (hcd.contDiffAt.of_le (by simp)) j k]
          have hzero : dzbarParam k (Poly.toFnParam (qφ i')) = 0 :=
            (Poly.isHolomorphicInZ_iff_dzbarParam (qφ i')).mp (hqφ i').1 k
          rw [hzero]
          exact dzParam_const j 0 y
        rw [hinner]
        change dthetabar l (fun _ => 0) x = 0
        exact dthetabar_const l 0 x
      exact hQ_holZ.slice θ₀
    · let i' : Fin n := ⟨i.val, lt_trans i.isLt hvn⟩
      let Q : Poly (Fin n ⊕ Fin N) :=
        MvPolynomial.pderiv (Sum.inr (Sum.inr l))
          (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i'))
      have hslice_mem : ∀ θ : Cn N, Poly.slice (qφ i') θ ∈ Hclass Λ'.recip (Λ'.recip i') := by
        intro θ
        obtain ⟨pθ, hpθ_mem, _, hpθ_fn⟩ := ((step2a θ₀).2.1 θ).1 i'
        have hfn_eq : Poly.toFn (Poly.slice (qφ i') θ) = Poly.toFn pθ := by
          funext z
          rw [Poly.toFn_slice]
          exact (congrFun (hqφ i').2 (z, θ)).symm.trans (congrFun hpθ_fn z)
        rwa [Poly.toFn_injective hfn_eq]
      have hwt_lam' := ((W2.monomialCalculus Ls (qφ i') 0 (Λ'.recip i') 0).2.2.2.2.2.2.1 Λ').1 hslice_mem
      rw [mem_Hclass_iff]
      intro α β hc
      obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
      have hQ_coeff :
          Poly.zcoeffParam Q α β γ δ =
            Poly.zcoeffParam (qφ i') (α + Pi.single j 1) β γ (δ + Pi.single l 1) *
              ((α j : ℂ) + 1) * ((δ l : ℂ) + 1) := by
        have hsum1 : Sum.elim α γ + Pi.single (Sum.inl j) 1 = Sum.elim (α + Pi.single j 1) γ := by
          ext s
          rcases s with k | m <;> simp [Pi.single_apply]
        have hsum2 : Sum.elim β δ + Pi.single (Sum.inr l) 1 = Sum.elim β (δ + Pi.single l 1) := by
          ext s
          rcases s with k | m <;> simp [Pi.single_apply]
        change Poly.zcoeff
          (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
            (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i')))
          (Sum.elim α γ) (Sum.elim β δ) = _
        rw [Poly.zcoeff_pderivZbar, hsum2, Poly.zcoeff_pderivZ, hsum1]
        simp only [Sum.elim_inl, Sum.elim_inr]
        change Poly.zcoeffParam (qφ i') (α + Pi.single j 1) β γ (δ + Pi.single l 1) * _ * _ = _
        ring
      have hne_orig : Poly.zcoeffParam (qφ i') (α + Pi.single j 1) β γ (δ + Pi.single l 1) ≠ 0 := by
        intro h0
        apply hγδ
        rw [hQ_coeff, h0, zero_mul, zero_mul]
      have hwt_orig : Λ'.monomWt (α + Pi.single j 1) β = Λ'.recip i' := by
        by_contra hne
        exact hne_orig (hwt_lam' _ _ _ _ hne)
      have hwt_add : Λ'.monomWt (α + Pi.single j 1) β = Λ'.monomWt α β + Λ'.recip j := by
        unfold W2.CnWeight.monomWt Catlin.wt
        have hsplit : (∑ k : Fin n, (((α + (Pi.single j (1 : ℕ) : Fin n → ℕ)) k : ℝ) + (β k : ℝ)) * Λ'.recip k) =
            (∑ k : Fin n, ((α k : ℝ) + (β k : ℝ)) * Λ'.recip k) +
              ∑ k : Fin n, (((Pi.single j (1 : ℕ) : Fin n → ℕ) k : ℝ)) * Λ'.recip k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.add_apply, Nat.cast_add]
          ring
        rw [hsplit]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hj_mem
          exact False.elim (hj_mem (Finset.mem_univ j))
      rw [hwt_add, hrecip_lt i' i.isLt, hrecip_ge j hj] at hwt_orig
      have hi'_rec : Ls.recip i' = Λ₀.recip i' := by
        rw [W2.ParamWeight.recip_ofWeight hfin hε]
      rw [hi'_rec] at hwt_orig
      linarith
  -- Step 2(h): `h_1 = … = h_v = 0` by `W2.noAnnihilator`.
  have step2h : ∀ (θ₀ : Cn N) (j : Fin n), v ≤ j.val → ∀ (l : Fin N) (i : Fin n),
      i.val < v → ∀ u : Cn n, dzParam j (dthetabar l (fun y => φ θ₀ y i)) (u, θ₀) = 0 := by
    intro θ₀ j hj l i hi u
    choose qφ hqφ_holZ hqφ_fn using (step2a θ₀).1
    have hqφ : ∀ m : Fin n, (qφ m).IsHolomorphicInZ ∧ (fun x => φ θ₀ x m) = Poly.toFnParam (qφ m) :=
      fun m => ⟨hqφ_holZ m, hqφ_fn m⟩
    obtain ⟨P_s, hPs_hom, hs_eq, hPs_dep, hs0, hds, hsNF, _⟩ := step1f
    let h : Fin v → Poly (Fin n) := fun m =>
      Poly.slice
        (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
          (MvPolynomial.pderiv (Sum.inl (Sum.inl j))
            (qφ ⟨m.val, lt_trans m.isLt hvn⟩))) θ₀
    obtain ⟨hh_hol, hh_hom⟩ := step2g θ₀ j hj l qφ hqφ
    have hpde := step2f θ₀ j hj l qφ hqφ
    have hzero_all := W2.noAnnihilator hv1 hvn hfin hlam' Λ' hΛ' hPs_hom hs_eq hPs_dep
      hs0 hds hsNF hh_hol hh_hom hpde
    have hzero_i : h ⟨i.val, hi⟩ = 0 := hzero_all ⟨i.val, hi⟩
    have hcd : ContDiff ℝ ∞ (fun y => φ θ₀ y i) := by
      rw [hqφ_fn i]
      exact Poly.contDiff_toFnParam _
    rw [dzParam_dthetabar_comm (hcd.contDiffAt.of_le (by simp)) j l]
    have hval : dthetabar l (dzParam j (fun y => φ θ₀ y i)) (u, θ₀) =
        Poly.toFn (h ⟨i.val, hi⟩) u := by
      change dthetabar l (dzParam j (fun y => φ θ₀ y i)) (u, θ₀) =
        Poly.toFn (Poly.slice
          (MvPolynomial.pderiv (Sum.inr (Sum.inr l))
            (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) (qφ i))) θ₀) u
      rw [hqφ_fn i, Poly.dzParam_toFnParam, Poly.dthetabar_toFnParam, Poly.toFn_slice]
    rw [hval, hzero_i]
    simp [Poly.toFn, Poly.zeval]
  -- Part C: holomorphy.
  -- Step 3(a): `Q_i(u) := ∂_{θ̄_l} φ_i(u, θ₀)` is `0` for `i ≥ v` and depends only on `u_{< v}` for `i < v`.
  have step3a : ∀ (θ₀ : Cn N) (l : Fin N) (i : Fin n),
      (v ≤ i.val → ∀ u : Cn n, dthetabar l (fun y => φ θ₀ y i) (u, θ₀) = 0) ∧
      (i.val < v → ∀ u : Cn n,
        dthetabar l (fun y => φ θ₀ y i) (u, θ₀) =
          dthetabar l (fun y => φ θ₀ y i) (W2.zHead v u, θ₀)) := by
    intro θ₀ l i
    refine ⟨fun hi u => ?_, fun hi u => ?_⟩
    · have heq : (fun y => φ θ₀ y i) = fun y => y.1 i := by
        funext ⟨w, θ⟩
        exact (step2a θ₀).2.2.2 i hi w θ
      rw [heq]
      exact dthetabar_fst l (fun z : Cn n => z i) (u, θ₀)
    · obtain ⟨qφ, hqφ_holZ, hqφ_fn⟩ := (step2a θ₀).1 i
      let Qp : Poly (Fin n ⊕ Fin N) := MvPolynomial.pderiv (Sum.inr (Sum.inr l)) qφ
      let Q : Poly (Fin n) := Poly.slice Qp θ₀
      have hQ_eq : ∀ w : Cn n, Poly.toFn Q w = dthetabar l (fun y => φ θ₀ y i) (w, θ₀) := by
        intro w
        rw [Poly.toFn_slice]
        change Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) qφ) (w, θ₀) = _
        rw [← Poly.dthetabar_toFnParam, ← hqφ_fn]
      have hQp_holZ : Qp.IsHolomorphicInZ := by
        rw [Poly.isHolomorphicInZ_iff_dzbarParam]
        intro k
        funext x
        change dzbarParam k (Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) qφ)) x = 0
        rw [← Poly.dthetabar_toFnParam]
        have hcd : ContDiff ℝ ∞ (Poly.toFnParam qφ) := Poly.contDiff_toFnParam _
        rw [dzbarParam_dthetabar_comm (hcd.contDiffAt.of_le (by simp)) k l]
        have hzero : dzbarParam k (Poly.toFnParam qφ) = 0 :=
          (Poly.isHolomorphicInZ_iff_dzbarParam qφ).mp hqφ_holZ k
        rw [hzero]
        change dthetabar l (fun _ => 0) x = 0
        exact dthetabar_const l 0 x
      have hQ_hol : Q.IsHolomorphic := hQp_holZ.slice θ₀
      have hQ_dep : W2.DependsOnZ {k : Fin n | k.val < v} Q := by
        intro α β hc j hj
        have hj_ge : v ≤ j.val := by
          change ¬ j.val < v at hj
          omega
        have hdz0 : dz j (Poly.toFn Q) = 0 := by
          funext w
          have hfn : Poly.toFn Q = paramSlice (dthetabar l (fun y => φ θ₀ y i)) θ₀ :=
            funext hQ_eq
          have hcd : ContDiff ℝ ∞ (dthetabar l (fun y => φ θ₀ y i)) := by
            have hcd0 : ContDiff ℝ ∞ (fun y => φ θ₀ y i) := by
              rw [hqφ_fn]
              exact Poly.contDiff_toFnParam _
            exact contDiffOn_univ.mp (hcd0.contDiffOn.dthetabar isOpen_univ l)
          rw [hfn, ← dzParam_eq_dz_slice (hcd.contDiffAt.differentiableAt (by simp)) j]
          exact step2h θ₀ j hj_ge l i hi w
        have hdzbar0 : dzbar j (Poly.toFn Q) = 0 :=
          (Poly.isHolomorphic_iff_dzbar_toFn Q).mp hQ_hol j
        exact Poly.zcoeff_eq_zero_of_dz_dzbar_eq_zero hdz0 hdzbar0 hc
      rw [← hQ_eq u, ← hQ_eq (W2.zHead v u)]
      exact (hQ_dep.toFn_projCoords u).symm
  -- Step 3(b): `φ((u_{< v}, 0), θ) = (u_{< v}, 0)`, so `Q_i ≡ 0`.
  have step3b : ∀ (θ₀ : Cn N) (l : Fin N) (i : Fin n) (u : Cn n),
      dthetabar l (fun y => φ θ₀ y i) (u, θ₀) = 0 := by
    intro θ₀ l i u
    by_cases hi : i.val < v
    · rw [(step3a θ₀ l i).2 hi u]
      have hφi_cd : ContDiff ℝ ∞ (fun y => φ θ₀ y i) :=
        ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp (hφ_cd θ₀)
      rw [dthetabar_eq_dzbar_thetaSlice (hφi_cd.contDiffAt.differentiableAt (by simp)) l]
      have hconst : (fun θ' : Cn N => φ θ₀ (W2.zHead v u, θ') i) =
          fun _ => (W2.zHead v u) i := by
        funext θ'
        change χ (ψ (W2.zHead v u, θ₀), θ') i = (W2.zHead v u) i
        rw [step1d u θ₀, step1g.2.2.2.2.1 u θ']
      rw [hconst]
      exact dzbar_const l ((W2.zHead v u) i) θ₀
    · exact (step3a θ₀ l i).1 (by omega) u
  -- Step 3(c): `χ` is holomorphic.
  have step3c : ∀ i : Fin n, ∃ qχ ∈ Ls.hclass N (Ls.recip i),
      qχ.IsHolomorphic ∧ (fun x => χ x i) = Poly.toFnParam qχ := by
    intro i
    obtain ⟨qχ, hqχ_mem, hqχ_holZ, hqχ_fn⟩ := step1g.1.1 i
    refine ⟨qχ, hqχ_mem, hqχ_holZ.isHolomorphic_of_dthetabar_eq_zero fun l ⟨z, θ₀⟩ => ?_, hqχ_fn⟩
    rw [← hqχ_fn]
    let u : Cn n := paramSlice χ θ₀ z
    have hψu : paramSlice ψ θ₀ u = z := step1g.2.2.1 z θ₀
    have hχi_diff : DifferentiableAt ℝ (fun y => χ y i) (paramSlice ψ θ₀ u, θ₀) := by
      rw [hqχ_fn]
      exact ((Poly.contDiff_toFnParam (k := ∞) qχ).contDiffAt).differentiableAt (by simp)
    have hψ_diff : DifferentiableAt ℝ (paramSlice ψ θ₀) u :=
      (Kmaps.differentiable (step1c.2.1 θ₀) u).restrictScalars ℝ
    have hcomp := dthetabar_comp_fst_map (k := n) (m := n) (N := N)
      (g := paramSlice ψ θ₀) (f := fun y => χ y i) (x := (u, θ₀)) hχi_diff hψ_diff l
    change dthetabar l (fun y => φ θ₀ y i) (u, θ₀) =
      dthetabar l (fun y => χ y i) (paramSlice ψ θ₀ u, θ₀) at hcomp
    rw [hψu] at hcomp
    rw [← hcomp]
    exact step3b θ₀ l i u
  -- Step 3(d): `ψ` is holomorphic.
  have step3d : ∀ i : Fin n, ∃ qψ ∈ Ls.hclass N (Ls.recip i),
      qψ.IsHolomorphic ∧ (fun x => ψ x i) = Poly.toFnParam qψ := by
    choose qχ _ hqχ_hol hqχ_fn using step3c
    choose qψ hqψ_mem hqψ_holZ hqψ_fn using step1c.1.1
    have hInv : ∀ (x : Cn n × Cn N) (k : Fin n),
        Poly.toFnParam (qχ k) (Cn.mk (fun i => Poly.toFnParam (qψ i) x), x.2) = x.1 k := by
      intro x k
      have hmk : Cn.mk (fun i => Poly.toFnParam (qψ i) x) = ψ x := by
        apply Cn.ext
        intro i
        exact (congrFun (hqψ_fn i) x).symm
      rw [hmk, ← hqχ_fn k]
      exact congrArg (fun w : Cn n => w k) (step1g.2.2.2.1 x.1 x.2)
    have hqψ_hol := Poly.isHolomorphic_of_fiber_right_inv hqχ_hol hqψ_holZ hInv
    exact fun i => ⟨qψ i, hqψ_mem i, hqψ_hol i, hqψ_fn i⟩
  -- Step 3(e): `Φ(w, θ) = ψ(Φ₀(w), θ)` is holomorphic in `(w, θ)`.
  have step3e :
      Differentiable ℂ Φ ∧
      ∀ i : Fin n, ∃ q ∈ Ls.hclass N (Ls.recip i),
        q.IsHolomorphic ∧ (fun x => Φ x i) = Poly.toFnParam q := by
    choose qψ _ hqψ_hol hqψ_fn using step3d
    have hψ_diff : Differentiable ℂ ψ := by
      intro x
      refine differentiableAt_complex_param_cn_iff.mpr fun i => ?_
      rw [hqψ_fn i]
      exact (hqψ_hol i).differentiable_toFnParam x
    have hΦ₀_diff : Differentiable ℂ Φ₀ := Kmaps.differentiable step1.1
    have hG_diff : Differentiable ℂ (fun x : Cn n × Cn N => (Φ₀ x.1, x.2)) :=
      (hΦ₀_diff.comp differentiable_fst).prodMk differentiable_snd
    have hΦ_eq : Φ = ψ ∘ fun x : Cn n × Cn N => (Φ₀ x.1, x.2) := by
      funext ⟨w, θ⟩
      exact step1c.2.2.2.2.2 w θ
    have hΦ_diff : Differentiable ℂ Φ := by
      rw [hΦ_eq]
      exact hψ_diff.comp hG_diff
    refine ⟨hΦ_diff, fun i => ?_⟩
    obtain ⟨q, hq_mem, hq_holZ, hq_fn⟩ := hiv.1 i
    refine ⟨q, hq_mem, hq_holZ.isHolomorphic_of_dthetabar_eq_zero fun l x => ?_, hq_fn⟩
    rw [← hq_fn]
    have hΦi_diff : DifferentiableAt ℂ (fun y => Φ y i) x :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt).comp x (hΦ_diff x)
    exact dthetabar_of_differentiableAt_complex hΦi_diff l
  exact step3e

end Catlin.C84

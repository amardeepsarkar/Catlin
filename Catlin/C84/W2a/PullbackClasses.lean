import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W2a.MonomialCalculus
import Catlin.Standard.Holomorphic.WirtingerChainParam

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem paramSlice_differentiable {n N : ℕ} {Ls : ParamWeight n}
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N) (θ : Cn N) :
    Differentiable ℂ (paramSlice Φ θ) := by
  have hcoord : ∀ m : Fin n, Differentiable ℂ (fun w => paramSlice Φ θ w m) := by
    intro m
    obtain ⟨q, _, hq_hol, hq_fn⟩ := hΦ.1 m
    have heq : (fun w => paramSlice Φ θ w m) = Poly.toFn (Poly.slice q θ) := by
      funext w
      rw [Poly.toFn_slice]
      exact congrFun hq_fn (w, θ)
    rw [heq]
    exact (hq_hol.slice θ).differentiable_toFn
  have hsum : paramSlice Φ θ = fun w => ∑ m : Fin n, (paramSlice Φ θ w m) • (Cn.e m : Cn n) :=
    funext fun w => Cn.eq_sum_smul_e (paramSlice Φ θ w)
  rw [hsum]
  intro w
  exact DifferentiableAt.fun_sum fun m _ => (hcoord m w).smul_const (Cn.e m)

private theorem hclassFn_sum {n N : ℕ} {ι : Type*} (Ls : ParamWeight n) (t : ℝ)
    (S : Finset ι) {g : ι → Cn n × Cn N → ℂ}
    (hg : ∀ i ∈ S, g i ∈ Ls.hclassFn N t) :
    (fun x => ∑ i ∈ S, g i x) ∈ Ls.hclassFn N t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, zero_mem_HclassParam Ls.recip Ls.eps t, ?_⟩
    funext x
    simp
  | insert a S ha ih =>
    obtain ⟨pa, hpa, hga⟩ := hg a (Finset.mem_insert_self a S)
    obtain ⟨ps, hps, hgs⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    refine ⟨pa + ps, (monomialCalculus Ls pa ps t t).1.2 rfl hpa hps, ?_⟩
    funext x
    rw [Finset.sum_insert ha, Poly.toFnParam_add, congrFun hga x, congrFun hgs x]

/-- [c84:aux:W2-pullback-classes] Fiberwise pullback along `Φ ∈ 𝒦(Λ*)` (`Ψ := Φ⁻¹`) preserves
`ℋ(t; Λ*)` on functions and pulls `(1,0)` vector fields with coefficients in `ℋ(1/λ_j - s; Λ*)`
back to fields with explicit Jacobian coefficients in `ℋ(1/λ_l - s; Λ*)`. -/
theorem pullbackClasses {n N : ℕ} (Ls : ParamWeight n) {Φ : Cn n × Cn N → Cn n}
    (hΦ : Φ ∈ Ls.kmaps N) :
    let Ψ : Cn n × Cn N → Cn n := kmapInv Φ
    (∀ (t : ℝ) (f : Cn n × Cn N → ℂ),
      f ∈ Ls.hclassFn N t → (fun x => f (Φ x, x.2)) ∈ Ls.hclassFn N t) ∧
    (∀ (s : ℝ) (L : Cn n × Cn N → Cn n),
      (∀ j : Fin n, (fun x => L x j) ∈ Ls.hclassFn N (Ls.recip j - s)) →
      let b : Fin n → Cn n × Cn N → ℂ := fun l x =>
        ∑ j : Fin n, dzParam j (fun y => Ψ y l) (Φ x, x.2) * L (Φ x, x.2) j
      (∀ (θ : Cn N) (w : Cn n) (l : Fin n),
        VField.pullback (paramSlice Φ θ) (paramSlice L θ) w l = b l (w, θ)) ∧
      (∀ l : Fin n, b l ∈ Ls.hclassFn N (Ls.recip l - s))) := by
  intro Ψ
  -- Step 1: (a) is Lemma `c84:aux:W2-subst` with `F = Φ`.
  have step1 : ∀ (t : ℝ) (f : Cn n × Cn N → ℂ),
      f ∈ Ls.hclassFn N t → (fun x => f (Φ x, x.2)) ∈ Ls.hclassFn N t := by
    choose F hF_mem hF_rest using hΦ.1
    have hF_fn : ∀ i : Fin n, (fun x => Φ x i) = Poly.toFnParam (F i) := fun i => (hF_rest i).2
    intro t f ⟨p, hp, hfp⟩
    obtain ⟨heval, hsub_mem, _⟩ := (subst Ls hp).1 F hF_mem
    refine ⟨_, hsub_mem, ?_⟩
    funext ⟨w, θ⟩
    have hu : Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)) = Φ (w, θ) := by
      apply Cn.ext
      intro i
      simpa using (congrFun (hF_fn i) (w, θ)).symm
    rw [hfp]
    exact ((heval w θ).trans (congrArg (fun u => Poly.toFnParam p (u, θ)) hu)).symm
  -- Step 2: `Ψ_θ` is a holomorphic inverse of `Φ_θ` (`KmapInv`), giving the displayed
  -- coefficients of `Φ_θ^* L(·, θ)`.
  have step2 : Ψ ∈ Ls.kmaps N ∧
      ∀ (L : Cn n × Cn N → Cn n) (θ : Cn N) (w : Cn n) (l : Fin n),
        VField.pullback (paramSlice Φ θ) (paramSlice L θ) w l =
          ∑ j : Fin n, dzParam j (fun y => Ψ y l) (Φ (w, θ), θ) * L (Φ (w, θ), θ) j := by
    obtain ⟨Ψ₀, hΨ₀_mem, hΦΨ₀, hΨ₀Φ, _, hΨ₀_eq, _⟩ := KmapInv Ls hΦ
    have hΨ_eq : Ψ₀ = Ψ := hΨ₀_eq
    rw [hΨ_eq] at hΨ₀_mem hΦΨ₀ hΨ₀Φ
    refine ⟨hΨ₀_mem, fun L θ w l => ?_⟩
    have hΦ_diff : DifferentiableOn ℂ (paramSlice Φ θ) Set.univ :=
      (paramSlice_differentiable hΦ θ).differentiableOn
    have hΨ_diff : DifferentiableOn ℂ (paramSlice Ψ θ) Set.univ :=
      (paramSlice_differentiable hΨ₀_mem θ).differentiableOn
    have hpull := VField.pullback_coeff_of_inv isOpen_univ isOpen_univ hΦ_diff hΨ_diff
      (Set.mapsTo_univ (paramSlice Φ θ) Set.univ)
      (fun y _ => hΨ₀Φ y θ) (fun z _ => hΦΨ₀ z θ)
      (paramSlice L θ) l (Set.mem_univ w)
    simp only [VField.coeff_apply] at hpull
    rw [hpull]
    obtain ⟨ql, _, _, hql_fn⟩ := hΨ₀_mem.1 l
    have hql_diff : DifferentiableAt ℝ (fun y : Cn n × Cn N => Ψ y l) (Φ (w, θ), θ) := by
      rw [hql_fn]
      exact ((Poly.contDiff_toFnParam (k := ∞) ql).contDiffAt).differentiableAt (by simp)
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact (dzParam_eq_dz_slice hql_diff j).symm
  -- Step 3: `∂_{z_j} Ψ_l ∈ ℋ(1/λ_l - 1/λ_j; Λ*)`, so `(∂_{z_j} Ψ_l) a_j ∈ ℋ(1/λ_l - s; Λ*)`;
  -- substituting `z = Φ_θ(w)` preserves the class.
  have step3 : ∀ (s : ℝ) (L : Cn n × Cn N → Cn n),
      (∀ j : Fin n, (fun x => L x j) ∈ Ls.hclassFn N (Ls.recip j - s)) →
      ∀ l : Fin n,
        (fun x : Cn n × Cn N =>
          ∑ j : Fin n, dzParam j (fun y => Ψ y l) (Φ x, x.2) * L (Φ x, x.2) j) ∈
          Ls.hclassFn N (Ls.recip l - s) := by
    intro s L hL l
    obtain ⟨ql, hql_mem, _, hql_fn⟩ := step2.1.1 l
    refine hclassFn_sum Ls (Ls.recip l - s) Finset.univ fun j _ => ?_
    have hdql_mem : Poly.pderivZ (Sum.inl j) ql ∈ Ls.hclass N (Ls.recip l - Ls.recip j) :=
      (((monomialCalculus Ls ql 0 (Ls.recip l) 0).2.2.1 hql_mem).1 j).1
    obtain ⟨aj, haj_mem, haj_fn⟩ := hL j
    have hprod_wt : (Ls.recip l - Ls.recip j) + (Ls.recip j - s) = Ls.recip l - s := by ring
    have hprod_mem : Poly.pderivZ (Sum.inl j) ql * aj ∈ Ls.hclass N (Ls.recip l - s) := by
      rw [← hprod_wt]
      exact (monomialCalculus Ls (Poly.pderivZ (Sum.inl j) ql) aj
        (Ls.recip l - Ls.recip j) (Ls.recip j - s)).1.1 hdql_mem haj_mem
    have hprod_fn : (fun y : Cn n × Cn N => dzParam j (fun z => Ψ z l) y * L y j) ∈
        Ls.hclassFn N (Ls.recip l - s) := by
      refine ⟨Poly.pderivZ (Sum.inl j) ql * aj, hprod_mem, ?_⟩
      funext y
      rw [Poly.toFnParam_mul, hql_fn, congrFun (Poly.dzParam_toFnParam j ql) y, congrFun haj_fn y]
    exact step1 (Ls.recip l - s) _ hprod_fn
  exact ⟨step1, fun s L hL => ⟨step2.2 L, step3 s L hL⟩⟩

end Catlin.C84.W2


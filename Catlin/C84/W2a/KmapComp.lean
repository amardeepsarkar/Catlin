import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Subst
import Catlin.Cited.ChainHolomorphic

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable abbrev substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
  Sum.elim
    (Sum.elim F (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
    (Sum.elim (fun i => Poly.conjPoly (F i))
      (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N)))

private theorem isHolomorphicInZ_zero {n N : ℕ} :
    (0 : Poly (Fin n ⊕ Fin N)).IsHolomorphicInZ := by
  simpa using Poly.isHolomorphicInZ_C (n := n) (N := N) 0

private theorem isHolomorphicInZ_one {n N : ℕ} :
    (1 : Poly (Fin n ⊕ Fin N)).IsHolomorphicInZ := by
  simpa using Poly.isHolomorphicInZ_C (n := n) (N := N) 1

private theorem isHolomorphicInZ_pow {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) : ∀ m : ℕ, (p ^ m).IsHolomorphicInZ
  | 0 => by simpa using isHolomorphicInZ_one
  | m + 1 => by
    rw [pow_succ]
    exact (isHolomorphicInZ_pow hp m).mul hp

private theorem isHolomorphicInZ_finset_prod {n N : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Poly (Fin n ⊕ Fin N))
    (hg : ∀ a ∈ s, (g a).IsHolomorphicInZ) :
    (∏ a ∈ s, g a).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isHolomorphicInZ_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_finset_sum {n N : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Poly (Fin n ⊕ Fin N))
    (hg : ∀ a ∈ s, (g a).IsHolomorphicInZ) :
    (∑ a ∈ s, g a).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isHolomorphicInZ_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_aeval_substVar {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} (hp : p.IsHolomorphicInZ)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ i : Fin n, (F i).IsHolomorphicInZ) :
    (MvPolynomial.aeval (substVar F) p).IsHolomorphicInZ := by
  classical
  have hsum : MvPolynomial.aeval (substVar F) p =
      ∑ d ∈ p.support, (MvPolynomial.aeval (substVar F)) (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  refine isHolomorphicInZ_finset_sum p.support _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (Poly.isHolomorphicInZ_C (p.coeff d)).mul ?_
  refine isHolomorphicInZ_finset_prod d.support _ fun s hs => ?_
  refine isHolomorphicInZ_pow ?_ (d s)
  rcases s with (i | l) | (i | l)
  · simp only [substVar, Sum.elim_inl]
    exact hF i
  · simp only [substVar, Sum.elim_inl, Sum.elim_inr]
    exact Poly.isHolomorphicInZ_theta l
  · exfalso
    let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
      ext x; rcases x with (j | m) | (j | m) <;> rfl
    have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
      rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    have hβ : β = 0 := hp α β γ δ hc
    exact (Finsupp.mem_support_iff.mp hs) (congrFun hβ i)
  · simp only [substVar, Sum.elim_inr]
    exact Poly.isHolomorphicInZ_thetabar l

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

private theorem paramSlice_coord_contDiff {n N : ℕ} {Ls : ParamWeight n}
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N) (θ : Cn N) (k : Fin n) :
    ContDiff ℝ ∞ (fun z => paramSlice Φ θ z k) := by
  obtain ⟨p, _, _, hp_fn⟩ := hΦ.1 k
  have heq : (fun z => paramSlice Φ θ z k) = Poly.toFn (Poly.slice p θ) := by
    funext z
    rw [Poly.toFn_slice]
    exact congrFun hp_fn (z, θ)
  rw [heq]
  exact Poly.contDiff_toFn (Poly.slice p θ)

/-- [c84:aux:W2-composition] If `Φ', Φ'' ∈ 𝒦(Λ*)` (`N ≥ 0`), then their fiberwise composition
`Φ' ∘ Φ''` belongs to `𝒦(Λ*)`. -/
theorem KmapComp {n N : ℕ} (Ls : ParamWeight n)
    {Φ' Φ'' : Cn n × Cn N → Cn n}
    (hΦ' : Φ' ∈ Ls.kmaps N) (hΦ'' : Φ'' ∈ Ls.kmaps N) :
    kmapComp Φ' Φ'' ∈ Ls.kmaps N := by
  -- Step 1: Each `(Φ' ∘ Φ'')_k(w, θ) = Φ'_k(Φ''(w, θ), θ)` belongs to `ℋ(1/λ_k; Λ*)` and is holomorphic in `w`.
  have step1 : ∀ k : Fin n, ∃ p ∈ Ls.hclass N (Ls.recip k),
      p.IsHolomorphicInZ ∧ (fun x => kmapComp Φ' Φ'' x k) = Poly.toFnParam p := by
    choose F hF_mem hF_rest using hΦ''.1
    have hF_hol : ∀ i : Fin n, (F i).IsHolomorphicInZ := fun i => (hF_rest i).1
    have hF_fn : ∀ i : Fin n, (fun x => Φ'' x i) = Poly.toFnParam (F i) := fun i => (hF_rest i).2
    intro k
    obtain ⟨p', hp'_mem, hp'_hol, hp'_fn⟩ := hΦ'.1 k
    obtain ⟨heval, hsub_mem, _⟩ := (subst Ls hp'_mem).1 F hF_mem
    refine ⟨MvPolynomial.aeval (substVar F) p', hsub_mem,
      isHolomorphicInZ_aeval_substVar hp'_hol hF_hol, ?_⟩
    funext ⟨w, θ⟩
    have hu : Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)) = Φ'' (w, θ) := by
      apply Cn.ext
      intro i
      simpa using (congrFun (hF_fn i) (w, θ)).symm
    have h1 := heval w θ
    change Poly.toFnParam (MvPolynomial.aeval (substVar F) p') (w, θ) =
      Poly.toFnParam p' (Cn.mk (fun i => Poly.toFnParam (F i) (w, θ)), θ) at h1
    rw [h1, hu]
    exact congrFun hp'_fn (Φ'' (w, θ), θ)
  -- Step 2: `(Φ' ∘ Φ'')(0, θ) = Φ'(0, θ) = 0`.
  have step2 : ∀ θ : Cn N, kmapComp Φ' Φ'' (0, θ) = 0 := by
    intro θ
    simp only [kmapComp, hΦ''.2.1 θ, hΦ'.2.1 θ]
  -- Step 3: `d(Φ'_θ ∘ Φ''_θ)(0) = dΦ'_θ(0) dΦ''_θ(0)` is invertible.
  have step3 : ∀ θ : Cn N, (holJacMatrix (paramSlice (kmapComp Φ' Φ'') θ) 0).det ≠ 0 := by
    intro θ
    let Ψ' : Cn n → Cn n := paramSlice Φ' θ
    let Ψ'' : Cn n → Cn n := paramSlice Φ'' θ
    have hΨ''_diff : Differentiable ℂ Ψ'' := paramSlice_differentiable hΦ'' θ
    have hΨ''_zero : Ψ'' 0 = 0 := hΦ''.2.1 θ
    have hchain := (Catlin.Cited.chainHolomorphic isOpen_univ isOpen_univ
      hΨ''_diff.differentiableOn (Set.mapsTo_univ Ψ'' Set.univ)).1
    have hjac : holJacMatrix (paramSlice (kmapComp Φ' Φ'') θ) 0 =
        holJacMatrix Ψ' 0 * holJacMatrix Ψ'' 0 := by
      ext k j
      simp only [holJacMatrix_apply, Matrix.mul_apply]
      have hdz := (hchain (paramSlice_coord_contDiff hΦ' θ k).contDiffOn
        (Set.mem_univ (0 : Cn n)) j).1
      rw [hΨ''_zero] at hdz
      exact hdz
    rw [hjac, Matrix.det_mul]
    exact mul_ne_zero (hΦ'.2.2 θ) (hΦ''.2.2 θ)
  exact ⟨step1, step2, step3⟩

end Catlin.C84.W2

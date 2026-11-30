import Mathlib
import Catlin.C84.W2b.Levels

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private noncomputable def liftZPoly {n N : ℕ} (q : Poly (Fin n)) : Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.rename
    (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)) q

private theorem toFnParam_liftZPoly {n N : ℕ} (q : Poly (Fin n)) (x : Cn n × Cn N) :
    Poly.toFnParam (liftZPoly q) x = Poly.toFn q x.1 := by
  simp only [liftZPoly, Poly.toFnParam, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
  exact congrArg (fun g => MvPolynomial.eval g q) (funext fun s => by cases s <;> rfl)

private theorem zcoeffParam_liftZPoly_ne_zero {n N : ℕ} {q : Poly (Fin n)}
    {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hc : Poly.zcoeffParam (liftZPoly q) α β γ δ ≠ 0) :
    γ = 0 ∧ δ = 0 ∧ Poly.zcoeff q α β ≠ 0 := by
  let f : Fin n ⊕ Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) :=
    Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)
  have hf : Function.Injective f := Sum.inl_injective.sumMap Sum.inl_injective
  obtain ⟨u, hu_eq, hu_ne⟩ := MvPolynomial.coeff_rename_ne_zero f q
    (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) hc
  have hα : (fun i => u (Sum.inl i)) = α := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inl i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hβ : (fun i => u (Sum.inr i)) = β := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inr i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hγ : γ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inl (Sum.inr l))) hu_eq
    have hnr : Sum.inl (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  have hδ : δ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inr (Sum.inr l))) hu_eq
    have hnr : Sum.inr (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  refine ⟨hγ, hδ, ?_⟩
  unfold Poly.zcoeff
  rw [← hα, ← hβ, Poly.biIdx_surj]
  exact hu_ne

private theorem hclassParam_liftZPoly {n N : ℕ} {μ : Fin n → ℝ} {ε t : ℝ}
    {q : Poly (Fin n)} (hq : q ∈ Hclass μ t) :
    liftZPoly (N := N) q ∈ HclassParam (N := N) μ ε t := by
  rw [mem_HclassParam_iff]
  intro α β γ δ hc
  obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  simp only [wtParam_eq, Pi.zero_apply, CharP.cast_eq_zero, add_zero, zero_div,
    Finset.sum_const_zero]
  exact (mem_Hclass_iff.mp hq) α β hq_ne

private theorem hclassParamFn_liftZPoly {n N : ℕ} {μ : Fin n → ℝ} {ε t : ℝ}
    {g : Cn n → ℂ} (hg : g ∈ HclassFn μ t) :
    (fun x : Cn n × Cn N => g x.1) ∈ HclassParamFn (N := N) μ ε t := by
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨liftZPoly q, hclassParam_liftZPoly hq, funext fun x => (toFnParam_liftZPoly q x).symm⟩

private theorem withoutPureTerms_liftZPoly {n N : ℕ} {q : Poly (Fin n)}
    (hq : WithoutPureTerms q) : WithoutPureTerms (liftZPoly (N := N) q) := by
  rw [withoutPureTerms_param_iff]
  intro α β γ δ hc hpure
  obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  apply hq α β hq_ne
  rcases hpure with ⟨hβ, _, hα | h0⟩ | ⟨hα, _, hβ | h0⟩
  · exact Or.inl ⟨hβ, hα⟩
  · exact absurd rfl h0
  · exact Or.inr ⟨hα, hβ⟩
  · exact absurd rfl h0

private theorem dependsOnZParam_liftZPoly {n N : ℕ} {S : Set (Fin n)} {q : Poly (Fin n)}
    (hq : DependsOnZ S q) : DependsOnZParam S (liftZPoly (N := N) q) := by
  intro α β γ δ hc i hi
  obtain ⟨_, _, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  exact hq α β hq_ne i hi

private theorem isPshParam_fst {n N : ℕ} {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshParam (fun x : Cn n × Cn N => r x.1) := by
  let projFst : Cn (n + N) → Cn n := fun y => (paramEquiv.symm y).1
  have hproj_hol : Differentiable ℂ projFst := by
    let L : Cn (n + N) →L[ℂ] Cn n :=
      (ContinuousLinearMap.fst ℂ (Cn n) (Cn N)).comp paramEquiv.symm.toContinuousLinearMap
    exact L.differentiable
  have hproj_c2 : ContDiff ℝ 2 projFst := by
    rw [← contDiffOn_univ]
    exact ((hproj_hol.differentiableOn).contDiffOn_complex isOpen_univ (by decide)).restrict_scalars ℝ
  have hfn : (fun x : Cn n × Cn N => r x.1) ∘ paramEquiv.symm = r ∘ projFst := rfl
  refine ⟨?_, fun y _ ξ => ?_⟩
  · rw [hfn, contDiffOn_univ]
    exact (contDiffOn_univ.mp hr.1).comp hproj_c2
  · have hrc2 : ContDiffAt ℝ 2 (cplx r) (projFst y) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.1).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hlev : LeviForm ((fun x : Cn n × Cn N => r x.1) ∘ paramEquiv.symm) y ξ ξ =
        leviAt (cplx r) (projFst y) (fderiv ℂ projFst y ξ) (fderiv ℂ projFst y ξ) := by
      unfold LeviForm
      exact leviAt_comp_holomorphic isOpen_univ hproj_hol.differentiableOn (Set.mem_univ y)
        hrc2 ξ ξ
    rw [hlev]
    exact hr.2 (projFst y) (Set.mem_univ _) (fderiv ℂ projFst y ξ)

/-- [c84:aux:W2-dummy-parameter] Extending a `0`-parameter family `ℬ_v` satisfying the hypotheses
of Theorem 6.4 trivially to `ℂⁿ × ℂ` (`N = 1`) via `ParamFamily.constOfBoundarySystem 1` yields a
`1`-parameter family `ℬ̂_v` satisfying the hypotheses of Theorem 6.4 for any `ε > 0` with every
slice equal to `ℬ_v`. -/
theorem dummyParameter {n p v : ℕ}
    {Λ₀ : Weight n} {ε₀ lam : ℝ} {Λ : Weight n}
    (F : ParamFamily n 0 p v)
    (hHyp : Thm64Hyp Λ₀ ε₀ lam Λ F)
    {ε : ℝ} (hε : 0 < ε) :
    let Fhat : ParamFamily n 1 p v := ParamFamily.constOfBoundarySystem 1 (F.slice 0)
    Thm64Hyp Λ₀ ε lam Λ Fhat ∧
    ∀ θ : Cn 1, Fhat.slice θ = F.slice 0 := by
  intro Fhat
  have step1 :
      Fhat ∈ HomogParamFamily n 1 p v Λ₀.recip ε ∧
      (∀ θ : Cn 1, Fhat.slice θ = F.slice 0) ∧
      (∀ θ : Cn 1,
        commutatorMultitypeV (Fhat.slice θ) = Λ₀.prefixTuple v ∧
        ((lam : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (Fhat.slice θ)) := by
    have hF_slice : F.slice 0 ∈ HomogeneousSystem p v Λ₀ :=
      (mem_HomogParamFamily_zero_iff hHyp.std.hasBaseWeights ε₀ F).mp hHyp.homog
    obtain ⟨_, hhom⟩ := hF_slice
    obtain ⟨hr1', hrk', hLk'⟩ := (isHomogRelativeTo_univ_iff Λ₀ (F.slice 0)).mp hhom
    have hslice_eq : ∀ θ : Cn 1, Fhat.slice θ = F.slice 0 :=
      fun θ => ParamFamily.slice_constOfBoundarySystem 1 (F.slice 0) θ
    refine ⟨⟨hclassParamFn_liftZPoly hr1',
      fun k hk1 hkv => hclassParamFn_liftZPoly (hrk' k hk1 hkv),
      fun k hk1 hkv j => hclassParamFn_liftZPoly (hLk' k hk1 hkv j)⟩,
      hslice_eq, fun θ => ?_⟩
    rw [hslice_eq θ]
    exact hHyp.slice_ctype 0
  have step2 :
      Fhat.IsNormalized ∧
      IsPshParam (Fhat.r ⟨0, Fhat.hn⟩) := by
    obtain ⟨W⟩ := hHyp.norm
    have hnorm : Fhat.IsNormalized := ⟨{
      hpv := W.hpv
      hvn := W.hvn
      f := fun i => liftZPoly (Poly.equivZero (W.f i))
      noPure := fun i hi =>
        withoutPureTerms_liftZPoly ((withoutPureTerms_equivZero_iff (W.f i)).mp (W.noPure i hi))
      dep_base := fun i hi =>
        dependsOnZParam_liftZPoly ((dependsOnZParam_equivZero_iff _ (W.f i)).mp (W.dep_base i hi))
      eq_rk := fun k hk1 hkv z θ => by
        rw [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right (W.f k) z (0 : Cn 0)]
        exact W.eq_rk k hk1 hkv z 0
      eq_r1 := fun z θ => by
        simp only [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right _ z (0 : Cn 0)]
        exact W.eq_r1 z 0
    }⟩
    have hpsh : IsPshParam (Fhat.r ⟨0, Fhat.hn⟩) :=
      isPshParam_fst (IsPshParam.slice hHyp.psh 0)
    exact ⟨hnorm, hpsh⟩
  exact ⟨{
    hvn_lt := hHyp.hvn_lt
    std := hHyp.std
    eps_pos := hε
    homog := step1.1
    lam_ge := hHyp.lam_ge
    tail_eq := hHyp.tail_eq
    slice_ctype := step1.2.2
    norm := step2.1
    psh := step2.2
  }, step1.2.1⟩

end Catlin.C84.W2

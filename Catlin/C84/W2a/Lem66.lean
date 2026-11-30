import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.PullbackClasses
import Catlin.C84.W2a.KmapInv
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.BoundarySystemPullback

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem paramSlice_differentiable {n N : ℕ} {Ls : W2.ParamWeight n}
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

private theorem paramSlice_isBiholomorphOn {n N : ℕ} {Ls : W2.ParamWeight n}
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N) (θ : Cn N) :
    IsBiholomorphOn (paramSlice Φ θ) Set.univ Set.univ := by
  obtain ⟨Ψ, hΨ_mem, hΦΨ, hΨΦ, _, _, _⟩ := W2.KmapInv Ls hΦ
  refine ⟨isOpen_univ, isOpen_univ,
    (paramSlice_differentiable hΦ θ).differentiableOn,
    Set.mapsTo_univ _ _,
    paramSlice Ψ θ,
    (paramSlice_differentiable hΨ_mem θ).differentiableOn,
    Set.mapsTo_univ _ _,
    fun w _ => hΨΦ w θ,
    fun z _ => hΦΨ z θ⟩

/-- [c84:lem:6.6] For `Λ* = (Λ; ε)` with `λ_1 = 1` and `λ_2 = ⋯ = λ_{p+1} = 2`, fiberwise
pull-back of `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` by `Φ ∈ 𝒦(Λ*)` lies in `ℋ_{p,n-v}(Λ*)` and preserves each
slice's commutator multitype and `c_{v+1}`. -/
theorem lem66 {n N p v : ℕ} (Ls : W2.ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    {F : ParamFamily n N p v} (hF : F ∈ Ls.homogFamily N p v)
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ Ls.kmaps N) :
    ∃ F' : ParamFamily n N p v,
      F'.toParamData = F.toParamData.pullback Φ ∧
      F' ∈ Ls.homogFamily N p v ∧
      ∀ θ : Cn N,
        commutatorMultitype (F'.slice θ) = commutatorMultitype (F.slice θ) ∧
        (∀ _ : v < n,
          (F'.slice θ).toBoundaryData.cStar Set.univ p v 0 =
            (F.slice θ).toBoundaryData.cStar Set.univ p v 0) := by
  let _ := h1
  let _ := hp
  let D' : ParamData n N := F.toParamData.pullback Φ
  -- Step 1: (i) `s_k(w, θ) = r_k(Φ_θ(w), θ) ∈ ℋ(1/λ_k; Λ*)` by `W2.pullbackClasses` (a).
  have step1 :
      cplx (D'.r ⟨0, F.hn⟩) ∈ Ls.hclassFn N (Ls.recip ⟨0, F.hn⟩) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx (D'.r k) ∈ Ls.hclassFn N (Ls.recip k)) :=
    ⟨(W2.pullbackClasses Ls hΦ).1 _ (cplx (F.r ⟨0, F.hn⟩)) hF.1,
      fun k hk1 hkv => (W2.pullbackClasses Ls hΦ).1 _ (cplx (F.r k)) (hF.2.1 k hk1 hkv)⟩
  -- Step 2: (ii) Coefficients of `L'_k(·, θ) = Φ_θ^* L_k(·, θ)` lie in `ℋ(1/λ_j - 1/λ_k; Λ*)`
  -- by `W2.pullbackClasses` (b) with `s = 1/λ_k`.
  have step2 :
      ∀ k : Fin n, 1 ≤ k.val → k.val < v → ∀ j : Fin n,
        (fun x => D'.L k x j) ∈ Ls.hclassFn N (Ls.recip j - Ls.recip k) := by
    intro k hk1 hkv j
    have hpull := (W2.pullbackClasses Ls hΦ).2 (Ls.recip k) (F.L k) (hF.2.2 k hk1 hkv)
    convert hpull.2 j using 1
    funext ⟨w, θ⟩
    exact hpull.1 θ w j
  -- Step 3: (iii) Each slice `Φ_θ` is a polynomial automorphism fixing `0`, so `Φ_θ^*(ℬ_v(θ))`
  -- is a boundary system about `0` with the same commutator multitype and `c_{v+1}`.
  have step3 :
      ∀ θ : Cn N,
        ∃ B' : BoundarySystem n Set.univ 0 p v,
          B'.toBoundaryData = D'.sliceData θ ∧
          commutatorMultitype B' = commutatorMultitype (F.slice θ) ∧
          (∀ _ : v < n,
            B'.toBoundaryData.cStar Set.univ p v 0 =
              (F.slice θ).toBoundaryData.cStar Set.univ p v 0) := by
    intro θ
    have hBi : IsBiholomorphOn (paramSlice Φ θ) Set.univ Set.univ :=
      paramSlice_isBiholomorphOn hΦ θ
    have hΦ0 : paramSlice Φ θ 0 = 0 := hΦ.2.1 θ
    exact (BoundarySystem.pullback (F.slice θ) hBi (Set.mem_univ (0 : Cn n)) hΦ0).2.2
  let F' : ParamFamily n N p v :=
    ParamFamily.ofPolyData D' F.hpv F.hvn
      (let ⟨P, _, hP⟩ := step1.1; ⟨P, hP⟩)
      (fun k hk1 hkv => let ⟨P, _, hP⟩ := step1.2 k hk1 hkv; ⟨P, hP⟩)
      (fun j hj1 hjv m => let ⟨P, _, hP⟩ := step2 j hj1 hjv m; ⟨P, hP⟩)
      (fun θ => let ⟨B', hB', _, _⟩ := step3 θ; ⟨B', hB'⟩)
  refine ⟨F', rfl, ⟨step1.1, step1.2, step2⟩, fun θ => ?_⟩
  obtain ⟨B', hB', hcomm, hcStar⟩ := step3 θ
  have hslice : F'.slice θ = B' := BoundarySystem.ext hB'.symm
  rw [hslice]
  exact ⟨hcomm, hcStar⟩

end Catlin.C84

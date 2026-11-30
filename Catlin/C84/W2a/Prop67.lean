import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Normalization

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- Real weights of `ParamWeight.ofWeight` agree with the extended weights where finite. -/
private theorem prop67_lam_coe {n : ℕ} {Λ : Weight n} (hΛ : Λ.IsFinite) {ε : ℝ} (hε : 0 < ε)
    (j : Fin n) : (((W2.ParamWeight.ofWeight hΛ hε).lam j : ℝ) : WithTop ℝ) = Λ j :=
  Λ.coe_toRealTuple_of_ne_top (hΛ j)

/-- Standard weight hypotheses of `W2.normalization` for `ParamWeight.ofWeight`. -/
private theorem prop67_weights {n p : ℕ} {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ hn : 0 < n, (W2.ParamWeight.ofWeight hstd.isFinite hε).lam ⟨0, hn⟩ = 1) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      (W2.ParamWeight.ofWeight hstd.isFinite hε).lam j = 2) ∧
    (∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ (W2.ParamWeight.ofWeight hstd.isFinite hε).lam j) := by
  refine ⟨fun hn => ?_, fun j hj1 hjp => ?_, fun j hj => ?_⟩
  · have h := prop67_lam_coe hstd.isFinite hε ⟨0, hn⟩
    rw [hstd.hasBaseWeights.1 hn] at h
    exact_mod_cast h
  · have h := prop67_lam_coe hstd.isFinite hε j
    rw [hstd.hasBaseWeights.2 j hj1 hjp] at h
    have h2 : ((2 : ℝ) : WithTop ℝ) = (2 : WithTop ℝ) := rfl
    exact WithTop.coe_injective (h.trans h2.symm)
  · have h := hstd.three_le hj
    rw [← prop67_lam_coe hstd.isFinite hε j] at h
    exact_mod_cast h

/-- Steps 2–3: the data produced by `W2.normalization` give a normalized family whose slices are
normalized. -/
private theorem prop67_good {n N p v : ℕ} (Ls : W2.ParamWeight n)
    {F : ParamFamily n N p v} {Φ : Cn n × Cn N → Cn n}
    (F' : ParamFamily n N p v) (f : Fin n → Poly (Fin n ⊕ Fin N))
    (hF'eq : F'.toParamData = F.toParamData.pullback Φ)
    (hmix : ∀ i : Fin n, i.val < v → W2.IsZMixedParam (f i))
    (hdep : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZParamFrom (p + 1) (f i))
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      W2.DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (f k) ∧
      ∀ (w : Cn n) (θ : Cn N),
        cplx (F'.r k) (w, θ) =
          ((2 * (w k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (w, θ))
    (hr1 : ∀ (w : Cn n) (θ : Cn N),
      cplx (F'.r ⟨0, F'.hn⟩) (w, θ) =
        ((2 * (w ⟨0, F'.hn⟩).re +
          ∑ j : Fin p,
            ‖w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFnParam (f ⟨0, F'.hn⟩) (w, θ) +
        ∑ j : Fin p,
          ((2 * (w ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
            Poly.toFnParam
              (f ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩) (w, θ)).re : ℝ) : ℂ)) :
    F'.IsNormalized ∧
      ∀ θ : Cn N, Normalized p v ((F.toParamData.pullback Φ).sliceData θ) := by
  have hpv := F.hpv
  have hvn := F.hvn
  -- Step 2: `z`-mixed polynomials have no pure terms, so `(6.1)`–`(6.2)` hold for `Φ^* ℬ_v`.
  have step2 : F'.IsNormalized :=
    ⟨{ hpv := hpv
       hvn := hvn
       f := f
       noPure := fun i hi => (hmix i hi).withoutPureTerms
       dep_base := hdep
       eq_rk := fun k hk1 hkv z θ => (hrk k hk1 hkv).2 z θ
       eq_r1 := fun z θ => hr1 z θ }⟩
  -- Step 3: every slice of a `z`-mixed polynomial is `z`-mixed, and `f_k` depends only on
  -- `z_{k+1}, …, z_n` because `λ_k < λ_j` forces `k < j`.
  have hsub : ∀ k : Fin n,
      {j : Fin n | Ls.lam k < Ls.lam j} ⊆ {j : Fin n | k.val + 1 ≤ j.val} := by
    intro k j hj
    simp only [Set.mem_ofPred_eq] at hj ⊢
    by_contra hcon
    have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
    have := Ls.base.mono hjk
    exact absurd hj (not_lt.mpr this)
  have step3 : ∀ θ : Cn N, Normalized p v ((F.toParamData.pullback Φ).sliceData θ) := by
    intro θ
    rw [← hF'eq]
    exact ⟨{ hpv := hpv
             hvn := hvn
             f := fun i => Poly.slice (f i) θ
             noPure := fun i hi => ((hmix i hi).slice θ).withoutPureTerms
             dep_base := fun i hi => (hdep i hi).slice θ
             dep_rk := fun k hk1 hkv => ((hrk k hk1 hkv).1.slice θ).mono (hsub k)
             eq_rk := fun k hk1 hkv z => by
               simp only [cplx_apply, ParamData.sliceData_r, Poly.toFn_slice]
               exact (hrk k hk1 hkv).2 z θ
             eq_r1 := fun z => by
               simp only [cplx_apply, ParamData.sliceData_r, Poly.toFn_slice]
               exact hr1 z θ }⟩
  exact ⟨step2, step3⟩

/-- [c84:prop:6.7] For `N ≥ 1`, standard finite `Λ ∈ Γ_n`, `ε > 0`, and `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` with
`r_1(·, 0)` plurisubharmonic, there exists `Φ ∈ 𝒦(Λ*)` normalizing `Φ^* ℬ_v` in `(6.1)`–`(6.2)` and
every slice `Φ_θ^*(ℬ_v(θ))` in `(5.1)`–`(5.2)`, with unitriangular / `Λ^♮`-natural `Φ` if `ℬ_v(0)` is
normalized. -/
theorem prop67 {n N p v : ℕ} (hN : 1 ≤ N) {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    {ε : ℝ} (hε : 0 < ε)
    {F : ParamFamily n N p v}
    (hF : F ∈ (W2.ParamWeight.ofWeight hstd.isFinite hε).homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1) :
    let Ls : W2.ParamWeight n := W2.ParamWeight.ofWeight hstd.isFinite hε
    let IsGood : (Cn n × Cn N → Cn n) → Prop := fun Φ =>
      Φ ∈ Ls.kmaps N ∧
      ∃ F' ∈ Ls.homogFamily N p v,
        F'.toParamData = F.toParamData.pullback Φ ∧
        F'.IsNormalized ∧
        ∀ θ : Cn N, Normalized p v ((F.toParamData.pullback Φ).sliceData θ)
    (∃ Φ : Cn n × Cn N → Cn n, IsGood Φ) ∧
    ((F.slice 0).IsNormalized →
      ∃ Φ : Cn n × Cn N → Cn n,
        IsGood Φ ∧
        paramSlice Φ 0 = id ∧
        (∀ k : Fin n, v ≤ k.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k) ∧
        (∀ k : Fin n, ∃ τ : Poly (Fin n ⊕ Fin N),
          W2.DependsOnZParamFrom (k.val + 1) τ ∧
          ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) k = w k + Poly.toFnParam τ (w, θ)) ∧
        (∀ Λnat : W2.CnWeight n,
          (∀ j : Fin n, j.val < v → Λnat j = Ls.lam j) →
          (∀ θ : Cn N,
            cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
            ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
              cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k)) →
          ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps)) := by
  intro Ls IsGood
  -- The hypothesis `N ≥ 1` is not used by the argument.
  have _hN : 1 ≤ N := hN
  obtain ⟨h1, hp, h3⟩ := prop67_weights hstd hε
  -- Step 1: take `Φ` from Proposition `c84:aux:W2-normalization`.
  obtain ⟨⟨Φ, hΦ, F', f, hF'eq, hF'mem, hmix, hdep, hrk, hr1⟩, hsupp, -⟩ :=
    W2.normalization Ls h1 hp h3 F hF hpsh
  -- Steps 2–3: a normalizing `Φ` is good (`prop67_good`).
  refine ⟨⟨Φ, hΦ, F', hF'mem, hF'eq, prop67_good Ls F' f hF'eq hmix hdep hrk hr1⟩, fun h0 => ?_⟩
  -- Step 4: the supplement is that of Proposition `c84:aux:W2-normalization` (c), (d).
  obtain ⟨Ψ, ⟨hΨ, G', g, hG'eq, hG'mem, hmix', hdep', hrk', hr1'⟩, hid, hfix, htri, hnat⟩ :=
    hsupp h0
  exact ⟨Ψ, ⟨hΨ, G', hG'mem, hG'eq, prop67_good Ls G' g hG'eq hmix' hdep' hrk' hr1'⟩,
    hid, hfix, htri, hnat⟩

end Catlin.C84

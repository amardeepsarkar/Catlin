import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Normalized
import Catlin.C84.W2a.Normalization
import Catlin.C84.W2a.SliceNormalized
import Catlin.C84.W2a.Lem52

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:prop:5.3] For a standard finite weight `Λ ∈ Γ_n` and a homogeneous boundary system
`ℬ_v ∈ ℋ_{p,n-v}(Λ)` with `r_1` plurisubharmonic on `ℂⁿ`, there exists `Φ ∈ 𝒦(Λ)` such that
`Φ^* ℬ_v` is normalized (`NormalizedSystem p v Λ`). -/
theorem prop53 {n p v : ℕ} {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    {B : BoundarySystem n Set.univ 0 p v} (hB : B ∈ HomogeneousSystem p v Λ)
    (hpsh : IsPshOn Set.univ B.r1) :
    ∃ Φ ∈ Λ.kmaps, ∃ B' ∈ NormalizedSystem p v Λ,
      B'.toBoundaryData = B.toBoundaryData.pullback Φ := by
  -- Setup: the `N = 0` parameter weight `Λ* = (Λ; 1)` and the constant family induced by `B`.
  have hε : (0 : ℝ) < 1 := one_pos
  let Ls : W2.ParamWeight n := W2.ParamWeight.ofWeight hstd.isFinite hε
  have hLs_recip : Ls.recip = Λ.recip := W2.ParamWeight.recip_ofWeight hstd.isFinite hε
  have hLs_lam : ∀ j : Fin n, ((Ls.lam j : ℝ) : WithTop ℝ) = Λ j := fun j =>
    Λ.coe_toRealTuple_of_ne_top (hstd.isFinite j)
  have h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1 := by
    intro hn
    have h := hLs_lam ⟨0, hn⟩
    rw [hstd.hasBaseWeights.1 hn] at h
    exact_mod_cast h
  have hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2 := by
    intro j hj1 hjp
    have h := hLs_lam j
    rw [hstd.hasBaseWeights.2 j hj1 hjp] at h
    have h2 : ((2 : ℝ) : WithTop ℝ) = (2 : WithTop ℝ) := by
      rfl
    exact WithTop.coe_injective (h.trans h2.symm)
  have h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j := by
    intro j hj
    have h := hstd.three_le hj
    rw [← hLs_lam j] at h
    exact_mod_cast h
  let F : ParamFamily n 0 p v := ParamFamily.constOfBoundarySystem 0 B
  have hF0 : F.slice 0 = B := ParamFamily.slice_constOfBoundarySystem 0 B 0
  have hF : F ∈ Ls.homogFamily 0 p v := by
    show F ∈ HomogParamFamily n 0 p v Ls.recip Ls.eps
    rw [hLs_recip, mem_HomogParamFamily_zero_iff hstd.hasBaseWeights, hF0]
    exact hB
  have hpshF : IsPshOn Set.univ (F.slice 0).r1 := by
    rw [hF0]
    exact hpsh
  -- Step 1: Proposition `c84:aux:W2-normalization` with `N = 0`.
  obtain ⟨⟨Φ, hΦ, F', f, hF'eq, hF'mem, hmix, hdep, hrk, hr1⟩, -⟩ :=
    W2.normalization Ls h1 hp h3 F hF hpshF
  have hΦ0 : paramSlice Φ 0 ∈ Λ.kmaps := by
    have h := KmapsParam.slice_zero_mem_Kmaps hΦ
    rw [hLs_recip] at h
    exact h
  have hdata : (F'.slice 0).toBoundaryData = B.toBoundaryData.pullback (paramSlice Φ 0) := by
    rw [ParamFamily.slice_toBoundaryData, hF'eq]
    rfl
  -- Step 2: for `N = 0`, `(5.1)`–`(5.2)` hold and `s_1 = r_1 ∘ Φ` is plurisubharmonic.
  have hnorm : F'.IsNormalized :=
    ⟨{ hpv := F'.hpv
       hvn := F'.hvn
       f := f
       noPure := fun i hi => (hmix i hi).withoutPureTerms
       dep_base := hdep
       eq_rk := fun k hk1 hkv z θ => (hrk k hk1 hkv).2 z θ
       eq_r1 := hr1 }⟩
  have hpsh' : IsPshOn Set.univ (F'.slice 0).r1 := by
    obtain ⟨B'', hB''data, -, -, -, hB''psh⟩ :=
      (lem52 hstd.isFinite hstd.hasBaseWeights).1 B hB (paramSlice Φ 0) hΦ0
    have hr : (F'.slice 0).r1 = B''.r1 := by
      show (F'.slice 0).toBoundaryData.r ⟨0, (F'.slice 0).hn⟩ = B''.toBoundaryData.r ⟨0, B''.hn⟩
      rw [hdata, hB''data]
    rw [hr]
    exact hB''psh hpsh
  exact ⟨paramSlice Φ 0, hΦ0, F'.slice 0,
    W2.sliceNormalized hstd hε hF'mem hnorm hpsh', hdata⟩

end Catlin.C84

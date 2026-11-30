import Mathlib
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.DummyParameter
import Catlin.C84.W2b.LevelI64
import Catlin.C84.W4a.MasterInduction

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:thm:6.4] Every normalized homogeneous `N`-parameter family of boundary systems
`ℬ_v ∈ ℋ_{p,n-v}(Λ*)` (`p + 1 ≤ v ≤ n - 1`) with `r_1` plurisubharmonic on `ℂⁿ × ℂᴺ` and slice
commutator invariants `𝒞^v(ℬ_v(θ)) = (λ_1, …, λ_v)` and `c_{v+1}(θ) ≥ λ` (`λ_v ≤ λ`,
`Λ = (λ_1, …, λ_v, λ, …, λ) ∈ Γ_{n,v+1}`) satisfies `ℬ_v(θ) ∈ 𝒜_{p,n-v}(Λ)` for all `θ ∈ ℂᴺ`. -/
theorem thm64 {n N p v : ℕ} (hv : v < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p v)
    (hF : F ∈ HomogParamFamily n N p v Λ₀.recip ε)
    (lam : ℝ)
    (hlam : Λ₀.toRealTuple ⟨v - 1, by have := F.hpv; omega⟩ ≤ lam)
    (Λ : Weight n)
    (htail : W2.IsTailReplacedWeight v Λ₀ lam Λ)
    (ha : ∀ θ : Cn N,
      commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple v ∧
      ((lam : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (F.slice θ))
    (hb : F.IsNormalized)
    (hc : IsPshParam (F.r ⟨0, F.hn⟩)) :
    ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λ := by
  -- Step 1: If `N = 0`, reduce to `N = 1` (`1 ≤ N`) via `W2.dummyParameter`.
  have step1 : W2.Thm64PosParamAtRankLevel p v → W2.Thm64AtRankLevel p v := by
    intro hPos n' N' Λ₀' ε' lam' Λ' F' hHyp
    cases N' with
    | zero =>
      obtain ⟨hFhat, hSlice⟩ := W2.dummyParameter F' hHyp hHyp.eps_pos
      have hConcl := hPos (show 1 ≤ 1 from le_rfl) Λ₀' ε' lam' Λ'
        (ParamFamily.constOfBoundarySystem 1 (F'.slice 0)) hFhat
      intro θ
      have h0 : θ = 0 := Cn.eq_zero_of_zero θ
      rw [h0, ← hSlice 0]
      exact hConcl 0
    | succ N'' =>
      exact hPos (Nat.succ_pos N'') Λ₀' ε' lam' Λ' F' hHyp
  -- Step 2: From `P_p(v)` (`P_p(v - 1)` and `(6.1)_v`), obtain `(6.4)_v` for `1 ≤ N`
  -- via `W2.levelI64` (which invokes `W2.thm64Step`).
  have step2 : W4.levelPredicate p v → W2.Thm64PosParamAtRankLevel p v := by
    intro hP n' N' _ Λ₀' ε' lam' Λ' F' hHyp
    have ⟨hPrev, hTop⟩ := (W4.levelPredicate_succ_iff F.hpv).mp hP
    have h64 : W4.Level64 p v := W2.levelI64 p v F.hpv hPrev hTop.thm61
    refine h64 Λ₀' ε' F' lam' Λ'
      ⟨hHyp.hvn_lt, hHyp.std, hHyp.eps_pos, hHyp.homog, hHyp.lam_ge, fun i => ?_,
        fun θ => (hHyp.slice_ctype θ).1,
        fun θ => by simpa [commutatorNextEntry, hHyp.hvn_lt] using (hHyp.slice_ctype θ).2,
        hHyp.norm, hHyp.psh⟩
    by_cases hi : i.val < v
    · simp [hi, hHyp.tail_eq.eq_of_lt hi]
    · simp [hi, hHyp.tail_eq.eq_of_ge (not_lt.mp hi)]
  -- Step 3: Well-founded master induction (`W4.masterInduction p v`) yields `P_p(v)`;
  -- assemble `W2.Thm64Hyp` for `F` and conclude via Steps 1–2.
  have step3 : W4.levelPredicate p v := W4.masterInduction p v
  exact step1 (step2 step3) Λ₀ ε lam Λ F
    { hvn_lt := hv
      std := hstd
      eps_pos := hε
      homog := hF
      lam_ge := hlam
      tail_eq := htail
      slice_ctype := ha
      norm := hb
      psh := hc }

end Catlin.C84

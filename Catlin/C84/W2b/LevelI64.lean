import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W2b.DummyParameter
import Catlin.C84.W2b.Thm64Step

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem zHead_eq_headProj {n : ℕ} (v : ℕ) (z : Cn n) :
    zHead v z = W4.headProj v z := by
  apply Cn.ext
  intro i
  by_cases hi : i.val < v <;> simp [zHead, projCoords, W4.headProj, Cn.mk, hi]

private theorem thm64Hyp_to_w2 {n N p v : ℕ} {Λ₀ : Weight n} {ε lam : ℝ} {Λ : Weight n}
    {F : ParamFamily n N p v} (h : W4.Thm64Hyp p v Λ₀ ε F lam Λ) :
    Thm64Hyp Λ₀ ε lam Λ F where
  hvn_lt := h.hv
  std := h.isStandard
  eps_pos := h.eps_pos
  homog := h.isHomog
  lam_ge := h.lam_ge
  tail_eq := ⟨fun i hi => by simp [h.Λ_eq i, hi], fun i hi => by simp [h.Λ_eq i, not_lt.mpr hi]⟩
  slice_ctype := fun θ =>
    ⟨h.slice_commutator θ, by simpa [commutatorNextEntry, h.hv] using h.slice_cStar θ⟩
  norm := h.isNormalized
  psh := h.isPsh

private theorem thm64Hyp_to_w4 {n N p v : ℕ} {Λ₀ : Weight n} {ε lam : ℝ} {Λ : Weight n}
    {F : ParamFamily n N p v} (h : Thm64Hyp Λ₀ ε lam Λ F) :
    W4.Thm64Hyp p v Λ₀ ε F lam Λ where
  hv := h.hvn_lt
  isStandard := h.std
  eps_pos := h.eps_pos
  isHomog := h.homog
  lam_ge := h.lam_ge
  Λ_eq := fun i => by
    by_cases hi : i.val < v
    · simp [hi, h.tail_eq.eq_of_lt hi]
    · simp [hi, h.tail_eq.eq_of_ge (not_lt.mp hi)]
  slice_commutator := fun θ => (h.slice_ctype θ).1
  slice_cStar := fun θ => by
    simpa [commutatorNextEntry, h.hvn_lt] using (h.slice_ctype θ).2
  isNormalized := h.norm
  isPsh := h.psh

private theorem thm61Hyp_to_w4 {n p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n Set.univ 0 p v} (h : Thm61Hyp Λ B) :
    W4.Thm61Hyp p v Λ B where
  hv := h.hvn_lt
  inGammaNV := h.inGammaNV
  isStandard := h.std
  isHomog := h.homog
  isNormalized := h.norm
  isPsh := h.psh
  commutator_eq := h.ctype_eq
  lists_vanish := fun _ w X hord hadm hX hT => h.lists_vanish w X hord hadm hX hT

private theorem thm61Concl_to_w2 {n p v : ℕ} {B : BoundarySystem n Set.univ 0 p v}
    (h : W4.Thm61Concl p v B.toBoundaryData) :
    Thm61Concl B := by
  refine ⟨fun z => ?_, fun k hk1 hkv z => ?_⟩
  · rw [zHead_eq_headProj]
    exact h.r1 B.hn z
  · rw [zHead_eq_headProj]
    exact h.rk hk1 hkv z

/-- [c84:aux:W2-I64] Level implication `(I-6.4)` of the master induction: for every `p ≥ 0` and
`η ≥ p + 1`, `P_p(η - 1)` together with `(6.1)_η` implies `(6.4)_η` across all `n ≥ η + 1` and
`N ≥ 0` (including the equality case `λ = λ_η`). -/
theorem levelI64 (p η : ℕ) (hη : p + 1 ≤ η)
    (hPrev : W4.levelPredicate p (η - 1))
    (h61 : W4.Level61 p η) :
    W4.Level64 p η := by
  have _ := hη
  have step1 : Thm64PosParamAtRankLevel p η → W4.Level64 p η := by
    intro hPos n N Λ₀ ε F lam Λ hHyp
    have hHypW2 : Thm64Hyp Λ₀ ε lam Λ F := thm64Hyp_to_w2 hHyp
    cases N with
    | zero =>
      obtain ⟨hFhat, hSlice⟩ := dummyParameter F hHypW2 hHyp.eps_pos
      have hConcl := hPos (show 1 ≤ 1 from le_rfl) Λ₀ ε lam Λ
        (ParamFamily.constOfBoundarySystem 1 (F.slice 0)) hFhat
      intro θ
      have h0 : θ = 0 := Cn.eq_zero_of_zero θ
      rw [h0, ← hSlice 0]
      exact hConcl 0
    | succ N' =>
      exact hPos (Nat.succ_pos N') Λ₀ ε lam Λ F hHypW2
  have step2 : p + 2 ≤ η → Thm64AtRankLevel p (η - 1) := by
    intro hge n N Λ₀ ε lam Λ F hHyp
    exact hPrev.thm64 (by omega) le_rfl Λ₀ ε F lam Λ (thm64Hyp_to_w4 hHyp)
  have step3 : Thm61AtRankLevel p η := by
    intro n Λ B hHyp
    exact thm61Concl_to_w2 (h61 Λ B (thm61Hyp_to_w4 hHyp))
  have step4 : Thm64PosParamAtRankLevel p η := by
    intro n N hN Λ₀ ε lam Λ F hHyp
    exact thm64Step hN ⟨step2, step3⟩ hHyp
  exact step1 step4

end Catlin.C84.W2

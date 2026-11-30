import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Lem52
import Catlin.C84.W2a.HomListTransfer
import Catlin.C84.W1b.LambdaTriangularProps

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

/-- [c84:aux:W3-linear-pullback] Pull-back of a system satisfying `(T1)`–`(T6)` by an invertible
`Λ`-block-diagonal complex linear map `Φ(w) = C w` (`C_{kj} = 0` unless `λ_j = λ_k`) lies in
`𝒦(Λ)`, satisfies `(T1)`, `(T2)`, `(T4)`, `(T5)`, `(T6)`, and satisfies `(T3)` as well whenever
`r_k ∘ Φ` is normalized as in `(5.1)`–`(5.2)`. -/
theorem linearPullback {n p v : ℕ}
    {B : BoundarySystem n Set.univ 0 p v} {Λ : Weight n}
    (h : W4.Thm61Hyp p v Λ B)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC_inv : IsUnit C)
    (hC_diag : LambdaBlockDiag Λ C) :
    let Φ : Cn n → Cn n := psiMap C
    Φ ∈ Λ.kmaps ∧
    ∃ B' : BoundarySystem n Set.univ 0 p v,
      B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
      B' ∈ HomogeneousSystem p v Λ ∧
      commutatorMultitypeV B' = Λ.prefixTuple v ∧
      W4.AllHomogAdmissibleListsVanish p v Λ B'.toBoundaryData ∧
      IsPshOn Set.univ B'.r1 ∧
      (Normalized p v (B.toBoundaryData.pullback Φ) → W4.Thm61Hyp p v Λ B') := by
  intro Φ
  -- Step 1: Φ ∈ 𝒦(Λ), and (T1), (T2), (T4), (T6) hold for Φ^* ℬ_v via Lemma 5.2.
  have step1 :
      Φ ∈ Λ.kmaps ∧
      ∃ B' : BoundarySystem n Set.univ 0 p v,
        B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
        B' ∈ HomogeneousSystem p v Λ ∧
        commutatorMultitypeV B' = Λ.prefixTuple v ∧
        IsPshOn Set.univ B'.r1 := by
    have hΦ : Φ ∈ Λ.kmaps :=
      psiMap_mem_Kmaps hC_inv ((lambdaBlockDiag_iff_recip Λ C).mp hC_diag)
    obtain ⟨B', hB'_data, hB'_homog, hB'_mt, _, hB'_psh⟩ :=
      (lem52 h.isStandard.isFinite h.isStandard.hasBaseWeights).1 B h.isHomog Φ hΦ
    have hB'_mtV : commutatorMultitypeV B' = Λ.prefixTuple v := by
      rw [← h.commutator_eq]
      apply WeightTuple.ext
      intro i
      have hi : i.val < n := lt_trans i.isLt h.hv
      have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) hB'_mt
      simpa [commutatorMultitypeV_get, commutatorMultitype_get] using hget
    exact ⟨hΦ, B', hB'_data, hB'_homog, hB'_mtV, hB'_psh h.isPsh⟩
  rcases step1 with ⟨hΦ, B', hB'_data, hB'_homog, hB'_mt, hB'_psh⟩
  -- Step 2: Pushing forward along Φ (pullback by Φ⁻¹ = ψ_{C⁻¹}) preserves `ℋ^{vf}(s; Λ)`.
  have step2 :
      ∀ (s : ℝ) (L : VField n),
        L ∈ HclassVF10 Λ.recip s →
        VField.pullback (psiMap C⁻¹) L ∈ HclassVF10 Λ.recip s :=
    ((LambdaTriangular.props Λ).2.2 C hC_inv).2.2 hC_diag
  -- Step 3: (T5) transfers to Φ^* ℬ_v via `homListTransfer`, and adding (T3) yields `Thm61Hyp`.
  have step3 :
      W4.AllHomogAdmissibleListsVanish p v Λ B'.toBoundaryData := by
    intro hv w X hord hadm hX hT
    have hVanishB :
        ∀ (w₀ : Word n) (X₀ : VField n),
          w₀.IsOrdered →
          w₀.IsAdmissible p ⟨v, hv⟩ B.c →
          IsHomogStepField Λ.recip ⟨v, hv⟩ X₀ →
          B.toBoundaryData.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X₀ →
          evalListD (cplx (B.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hv⟩))
            (Word.realizeWith B.toBoundaryData.L ⟨v, hv⟩ X₀ w₀) 0 = 0 := by
      intro w₀ X₀ hord₀ hadm₀ hX₀ hT₀
      have hadm_std : w₀.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple :=
        (W4.isAdmissible_c_iff_toRealTuple hv h.isStandard.isFinite h.commutator_eq w₀).mp hadm₀
      exact h.lists_vanish hv w₀ X₀ hord₀ hadm_std hX₀ hT₀
    have hVanishPull :=
      W2.homListTransfer hv h.isStandard.isFinite h.inGammaNV h.isHomog hΦ hVanishB
    have hadm' : w.IsAdmissible p ⟨v, hv⟩ (B.toBoundaryData.pullback Φ).c := by
      rw [BoundaryData.pullback_c]
      exact (W4.isAdmissible_c_iff_toRealTuple hv h.isStandard.isFinite h.commutator_eq w).mpr hadm
    rw [hB'_data] at hT ⊢
    exact hVanishPull w X hord hadm' hX hT
  refine ⟨hΦ, B', hB'_data, hB'_homog, hB'_mt, step3, hB'_psh, fun hnorm => ?_⟩
  exact {
    hv := h.hv
    inGammaNV := h.inGammaNV
    isStandard := h.isStandard
    isHomog := hB'_homog
    isNormalized := hB'_data ▸ hnorm
    isPsh := hB'_psh
    commutator_eq := hB'_mt
    lists_vanish := step3
  }

end Catlin.C84.W3

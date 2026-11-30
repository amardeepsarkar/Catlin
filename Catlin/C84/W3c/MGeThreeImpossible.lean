import Mathlib
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W3c.BarLambdaProps
import Catlin.C84.W3c.R1
import Catlin.C84.W3c.ScalingContradiction

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

/-- [c84:aux:W3-mge3] In the codimension-one setting under the lower-level induction hypothesis `P_p(n - 2)` (`n = η + 1`), the dimension `m = orbitDim L_n` of the orbit manifold `M` equals `2` (`m ≥ 3` is impossible). -/
theorem mGeThreeImpossible {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (hP : W4.levelPredicate p (n - 2))
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n) :
    orbitDim L_n = 2 := by
  have hm_ge : 2 ≤ orbitDim L_n := IsCodimOneField.two_le_orbitDim hLn.toIsCodimOneField
  by_contra hne
  have hm : 3 ≤ orbitDim L_n := by omega
  let j₁ := orbitFirstIdx B.hn Λ.recip L_n
  let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
  let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
  let R := axisR Λ.recip L_n
  let μ := defMu p L' j₁
  let ν := defNu p μ Λ.recip L' ρ₁ R
  let barLam := barLambda p μ ν Λ.recip L' ρ₁ R
  obtain ⟨hμ3, hμn, _, _, _, _⟩ := existsNu B Λ hT L_n hLn hm
  change p + 3 ≤ μ at hμ3
  change μ ≤ n at hμn
  obtain ⟨hν_pos, hν_lt, hbarProps, _, _⟩ := barLambdaProps B Λ hT L_n hLn hm
  obtain ⟨_, _, _, _, hbar_lt_ν, hbar_ge_3, hbar_rat, _⟩ := hbarProps
  obtain ⟨barLamQ, hbarLamQ⟩ := hbar_rat
  have hbarQ_pos : 0 < barLamQ := by
    have hreal : (0 : ℝ) < (barLamQ : ℝ) := by linarith
    exact_mod_cast hreal
  have hfin : Λ.IsFinite := hT.isStandard.isFinite
  have hrat_lam : ∀ k : Fin (μ - 1),
      ∃ q : ℚ, 1 ≤ q ∧ Λ ⟨k.val, by omega⟩ = ((q : ℝ) : WithTop ℝ) := by
    intro k
    have hk_n : k.val < n := by omega
    rcases Λ.exists_rat ⟨k.val, hk_n⟩ with htop | hex
    · exact False.elim (hfin ⟨k.val, hk_n⟩ htop)
    · exact hex
  choose lam hlam_spec using hrat_lam
  have hlam_pos : ∀ k : Fin (μ - 1), 0 < lam k := fun k =>
    lt_of_lt_of_le (by norm_num) (hlam_spec k).1
  have hlt_tail : ∀ k : Fin (μ - 1), ν ≤ k.val → barLamQ < lam k := by
    intro k hkν
    have hk_n : k.val < n := by omega
    let νIdx : Fin n := ⟨ν, hν_lt⟩
    let kIdx : Fin n := ⟨k.val, hk_n⟩
    have hle_wt : Λ νIdx ≤ Λ kIdx := Λ.mono (Fin.mk_le_mk.mpr hkν)
    have hle_coe : ((Λ.toRealTuple νIdx : ℝ) : WithTop ℝ) ≤ ((lam k : ℝ) : WithTop ℝ) := by
      rw [Λ.coe_toRealTuple_of_ne_top (hfin νIdx), ← (hlam_spec k).2]
      exact hle_wt
    have hle_real : Λ.toRealTuple νIdx ≤ (lam k : ℝ) := WithTop.coe_le_coe.mp hle_coe
    have hlt_real : (barLamQ : ℝ) < (lam k : ℝ) := by
      have hbar_lt' : barLam < Λ.toRealTuple νIdx := hbar_lt_ν
      linarith
    exact_mod_cast hlt_real
  have hbarRecip_eq :
      (fun k : Fin (μ - 1) =>
        if k.val < ν then ((lam k : ℝ))⁻¹ else ((barLamQ : ℝ))⁻¹) =
      barLambdaRecip μ ν Λ.recip barLam := by
    funext k
    by_cases hk : k.val < ν
    · have hk_n : k.val < n := by omega
      simp only [hk, ↓reduceIte]
      rw [barLambdaRecip_of_lt Λ.recip barLam hk hk_n, Weight.recip_apply, (hlam_spec k).2,
        wtRecip_coe]
    · simp only [hk, ↓reduceIte]
      rw [barLambdaRecip_of_ge Λ.recip barLam (not_lt.mp hk), hbarLamQ]
  have hR1 := R1 B Λ hT hP L_n hLn hm
  have hSc := scalingContradiction lam barLamQ hlam_pos hbarQ_pos hlt_tail
  dsimp only at hSc
  rw [hbarRecip_eq] at hSc
  exact hSc hR1

end Catlin.C84.W3

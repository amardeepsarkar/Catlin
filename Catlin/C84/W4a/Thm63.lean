import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4a.MasterInduction

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

/-- [c84:thm:6.3] Catlin 1984, Theorem 6.3 (p. 552, with repaired pivot hypothesis `(3')` of
Erratum `c84:aux:W4-err-63`): local smooth data `D` at `z₀ ∈ U` satisfying `(1)`, `(2)`, `(3)`,
`(3')`, and `(4)` for a finite standard weight `Λ ∈ Γ_{n, v+1}` (`p + 1 ≤ v ≤ n`) form a boundary
system `B` of rank `p` and codimension `n - v` with `𝒞^v(B) = (λ_1, …, λ_v)` and, if `v < n`,
`c*_{v+1}(B; z₀) ≥ λ_{v+1}`. -/
theorem thm63 {n : ℕ} (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ)
    (hpv : p + 1 ≤ v) (hvn : v ≤ n) (hz₀ : z₀ ∈ U)
    (Λ : Weight n) (D : BoundaryData n)
    (hrk_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiffOn ℝ ∞ (D.r k) U)
    (hLj_smooth : ∀ j : Fin n, 1 ≤ j.val → ContDiffOn ℝ ∞ (D.L j) U)
    (hNV : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (hc_eq : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → D.c j = Λ.toRealTuple j)
    (hr1_zero : D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩ z₀ = 0)
    (hr1_def :
      IsLocalDefining U (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
    (hr1_psc :
      LeviPscNear U (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩) z₀)
    (hlevi_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
      CVField.ddbar
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (CVField.ofHol (D.L ⟨i.val + 1, by omega⟩))
        (CVField.ofBar (D.L ⟨j.val + 1, by omega⟩)) z₀).det)
    (hlevi_zero_at : ∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val →
      (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
      CVField.ddbar
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (CVField.ofHol (D.L i)) (CVField.ofBar (D.L j)) z₀ = 0)
    (hlevi_mixed_on : ∀ i j : Fin n, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ z ∈ U,
      CVField.ddbar
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (CVField.ofHol (D.L i)) (CVField.ofBar (D.L j)) z = 0)
    (htang_lower : ∀ k j : Fin n, W4.IsActiveSystemIdx p v k → 1 ≤ j.val → k.val < j.val →
      ∀ z ∈ U, (D.L j).apply (cplx (D.r k)) z = 0)
    (hlinIndep : LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => D.L i.1 z₀))
    (hword_props : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
      (D.w j).IsStepWord p j ∧
      (D.w j).IsOrdered ∧
      (D.w j).head?.map Prod.fst = some j ∧
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
        ((D.w j).countIdx k : ℝ) * Λ.recip k) = 1)
    (hword_eval : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
      evalListD
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (Word.realize D.L (D.w j)) z₀ ≠ 0)
    (hrj_eq : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → ∀ z ∈ U,
      D.r j z = realPartChoice (D.useIm j)
        (evalListD
          (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
          (Word.realize D.L (D.w j).tail) z))
    (hpivot : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
      (D.L j).apply (cplx (D.r j)) z₀ ≠ 0)
    (hsubwt_zero : ∀ w : Word n,
      w.IsRangeWord (p + 1) (n - 1) →
      w.IsOrdered →
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
        (w.countIdx k : ℝ) * Λ.recip k) < 1 →
      evalListD
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (Word.realize D.L w) z₀ = 0) :
    ∃ B : BoundarySystem n U z₀ p v,
      B.toBoundaryData = D ∧
      commutatorMultitypeV B = Λ.prefixTuple v ∧
      ∀ hv : v < n, Λ ⟨v, hv⟩ ≤ D.cStar U p v z₀ := by
  -- Assemble the bundled Theorem 6.3 hypotheses `W4.Thm63Hyp`.
  have hHyp : W4.Thm63Hyp U z₀ p v Λ D := {
    hpv := hpv
    hvn := hvn
    hz₀ := hz₀
    rk_smooth := hrk_smooth
    Lj_smooth := hLj_smooth
    inGammaNV := hNV
    isStandard := hStd
    c_eq := hc_eq
    r1_zero := hr1_zero
    r1_def := hr1_def
    r1_psc := hr1_psc
    levi_special_inv := hlevi_inv
    levi_nonspecial_zero_at := hlevi_zero_at
    levi_mixed_zero_on := hlevi_mixed_on
    tang_lower := htang_lower
    fields_linIndep := hlinIndep
    word_props := hword_props
    word_eval_ne_zero := hword_eval
    rj_eq := hrj_eq
    pivot_ne_zero := hpivot
    subweight_lists_zero := hsubwt_zero
  }
  -- Apply `(6.3)_v` (`W4.Level63 p v`) from `c84:thm:induction` (`W4.masterInduction`).
  have h63 : W4.Level63 p v := (W4.masterInduction p v).thm63 hpv le_rfl
  exact h63 U z₀ Λ D hHyp

end Catlin.C84

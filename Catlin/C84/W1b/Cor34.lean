import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1b.VclassCalculus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

/-- [c84:cor:3.4] Iterated differentiation along germs in `𝒯_{η(i)}` or their conjugates shifts `Aclass` weights by `∑ 1/λ_{η(i)}` (Catlin 1984, Corollary 3.4). -/
theorem cor34 {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hWv : HypWv Λ B)
    (Ls : _root_.List (CVField n)) (hℓ : 1 ≤ Ls.length)
    (η : Fin Ls.length → Fin n)
    (hLs : ∀ i : Fin Ls.length, ∃ g : GermConvention n U 0,
      (((η i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
        (p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
          B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g)) ∧
      (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field))
    {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ Aclass Λ.recip t) :
    CVField.applyList Ls f ∈ Aclass Λ.recip (t - ∑ i : Fin Ls.length, Λ.recip (η i)) := by
  let _ := hℓ
  -- Step 1: L^i ∈ 𝒱(1/λ_{η(i)}; Λ) for every i, by letterWeights.
  have step1 : ∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (Λ.recip (η i)) := by
    intro i
    obtain ⟨g, hg_sec, hg_eq⟩ := hLs i
    have hboth := (letterWeights Λ B hWv).1 (η i) g hg_sec
    rcases hg_eq with hhol | hbar
    · rw [hhol]
      exact hboth.1
    · rw [hbar]
      exact hboth.2
  -- Step 2: Apply Vclass.calculus(f) to Ls and f ∈ Aclass(t; Λ).
  have step2 :
      CVField.applyList Ls f ∈ Aclass Λ.recip (t - ∑ i : Fin Ls.length, Λ.recip (η i)) :=
    ((Vclass.calculus Λ).1.2.2.2.2.2 t f hf).2 Ls (fun i => Λ.recip (η i)) step1
  exact step2

end Catlin.C84

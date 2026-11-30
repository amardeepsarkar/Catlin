import Mathlib
import Catlin.C84.W1c.HypT
import Catlin.C84.W1c.Lem42
import Catlin.C84.W1c.PiCalculus

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:prop:4.3] Under the hypotheses of Lemma 4.2, if `c_Λ(w) ≠ 1` then `(ℒ̃ ∂r̃₁)(0) = 0`, and
if `c_Λ(w) = 1` then `ℒ̃ ∂r̃₁` is the constant function `(ℒ ∂r₁)(0)` (in particular
`(ℒ̃ ∂r̃₁)(0) = (ℒ ∂r₁)(0)`). -/
theorem prop43 {n : ℕ} {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n}
    {B : BoundarySystem n U 0 p v} (hT : HypT Λ B) :
    let r1Tilde : Cn n → ℝ := truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩
    (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
      B.toBoundaryData.IsSectionT U p v B.hn 0 g →
      w.IsFullWord v →
      let Ls : _root_.List (CVField n) := Word.realizeWith B.L ⟨v, hv⟩ g.field w
      let LsTilde : _root_.List (CVField n) :=
        truncWordList Λ v B.toBoundaryData g.field w
      (w.weightVal Λ.recip ≠ 1 → evalListD (cplx r1Tilde) LsTilde 0 = 0) ∧
      (w.weightVal Λ.recip = 1 →
        (∀ z : Cn n, evalListD (cplx r1Tilde) LsTilde z = evalListD (cplx B.r1) Ls 0) ∧
        evalListD (cplx r1Tilde) LsTilde 0 = evalListD (cplx B.r1) Ls 0)) ∧
    (∀ w : Word n,
      2 ≤ w.length →
      (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
      let Ls : _root_.List (CVField n) := Word.realize B.L w
      let LsTilde : _root_.List (CVField n) :=
        Word.realize (truncSpecialField Λ B.toBoundaryData) w
      (w.weightVal Λ.recip ≠ 1 → evalListD (cplx r1Tilde) LsTilde 0 = 0) ∧
      (w.weightVal Λ.recip = 1 →
        (∀ z : Cn n, evalListD (cplx r1Tilde) LsTilde z = evalListD (cplx B.r1) Ls 0) ∧
        evalListD (cplx r1Tilde) LsTilde 0 = evalListD (cplx B.r1) Ls 0)) := by
  intro r1Tilde
  -- Step 1: L̃ ∂r̃₁ = Π_{1 - c_Λ(w)}(L ∂r₁) by Lemma 4.2(a)
  have step1 :
      (∀ (hv : v < n) (g : GermConvention n U 0) (w : Word n),
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        w.IsFullWord v →
        evalListD (cplx r1Tilde) (truncWordList Λ v B.toBoundaryData g.field w) =
          piFn Λ.recip (1 - w.weightVal Λ.recip)
            (evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w))) ∧
      (∀ w : Word n,
        2 ≤ w.length →
        (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v) →
        evalListD (cplx r1Tilde) (Word.realize (truncSpecialField Λ B.toBoundaryData) w) =
          piFn Λ.recip (1 - w.weightVal Λ.recip)
            (evalListD (cplx B.r1) (Word.realize B.L w))) := by
    have h42 := lem42 hT
    exact ⟨fun hv g w hg hw => (h42.1 hv g w hg hw).1,
      fun w hlen hw => (h42.2 w hlen hw).1⟩
  -- Step 2: If 1 - c ≠ 0 then Π_{1 - c} f vanishes at 0; if 1 - c = 0 it is the constant f(0)
  have step2 : ∀ (c : ℝ) (f : Cn n → ℂ),
      (c ≠ 1 → piFn Λ.recip (1 - c) f 0 = 0) ∧
      (c = 1 → (∀ z : Cn n, piFn Λ.recip (1 - c) f z = f 0) ∧
        piFn Λ.recip (1 - c) f 0 = f 0) := by
    have hcalc := (C84.pi.calculus hT.isFinite).1
    intro c f
    refine ⟨fun hc => hcalc.2.2.2.2.2.2.1 f (sub_ne_zero.mpr hc.symm), fun hc => ?_⟩
    have hconst : ∀ z : Cn n, piFn Λ.recip (1 - c) f z = f 0 := by
      intro z
      rw [hc, sub_self]
      unfold piFn
      rw [hcalc.2.2.2.2.2.1 f, Poly.toFn_C]
    exact ⟨hconst, hconst 0⟩
  refine ⟨fun hv g w hg hw => ?_, fun w hlen hw => ?_⟩
  · intro Ls LsTilde
    have heq : evalListD (cplx r1Tilde) LsTilde =
        piFn Λ.recip (1 - w.weightVal Λ.recip) (evalListD (cplx B.r1) Ls) :=
      step1.1 hv g w hg hw
    rw [heq]
    exact step2 (w.weightVal Λ.recip) (evalListD (cplx B.r1) Ls)
  · intro Ls LsTilde
    have heq : evalListD (cplx r1Tilde) LsTilde =
        piFn Λ.recip (1 - w.weightVal Λ.recip) (evalListD (cplx B.r1) Ls) :=
      step1.2 w hlen hw
    rw [heq]
    exact step2 (w.weightVal Λ.recip) (evalListD (cplx B.r1) Ls)

end Catlin.C84

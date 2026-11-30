import Mathlib
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.HypW
import Catlin.C84.W1b.LetterWeights
import Catlin.C84.W1b.VclassCalculus

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem length_realizeWith {n : ℕ} (L : Fin n → VField n) (k : Fin n) (X₀ : VField n)
    (w : Word n) : (Word.realizeWith L k X₀ w).length = w.length :=
  Word.length_realize (Function.update L k X₀) w

private theorem get_realizeWith {n : ℕ} (L : Fin n → VField n) (k : Fin n) (X₀ : VField n)
    (w : Word n) (i : Fin (Word.realizeWith L k X₀ w).length) :
    (Word.realizeWith L k X₀ w).get i =
      let xb := w.get (i.cast (length_realizeWith L k X₀ w))
      if xb.2 then CVField.ofBar (Function.update L k X₀ xb.1)
      else CVField.ofHol (Function.update L k X₀ xb.1) := by
  rw [_root_.List.get_eq_getElem]
  simp [Word.realizeWith, Word.realize]
  rfl

private theorem sum_get_eq_weightVal {n : ℕ} (μ : Fin n → ℝ) (w : Word n) :
    (∑ i : Fin w.length, μ (w.get i).1) = w.weightVal μ := by
  induction w with
  | nil =>
    simp [Word.weightVal, Word.countIdx]
  | cons a tail ih =>
    have hhead : (∑ i : Fin (a :: tail).length, μ ((a :: tail).get i).1) =
        μ a.1 + ∑ i : Fin tail.length, μ (tail.get i).1 := by
      change (∑ i : Fin (tail.length + 1), μ ((a :: tail).get i).1) =
        μ a.1 + ∑ i : Fin tail.length, μ (tail.get i).1
      rw [Fin.sum_univ_succ]
      simp
    have hterm : ∀ j : Fin n,
        (Word.countIdx (a :: tail) j : ℝ) * μ j =
          (if j = a.1 then μ j else 0) + (Word.countIdx tail j : ℝ) * μ j := by
      intro j
      by_cases hj : j = a.1
      · subst hj
        have hc : Word.countIdx (a :: tail) a.1 = Word.countIdx tail a.1 + 1 := by
          simp [Word.countIdx]
        simp [hc]
        ring
      · have hc : Word.countIdx (a :: tail) j = Word.countIdx tail j := by
          have hne : a.1 ≠ j := Ne.symm hj
          simp [Word.countIdx, hne]
        simp [hj, hc]
    rw [hhead, ih]
    unfold Word.weightVal
    simp_rw [hterm]
    simp [Finset.sum_add_distrib]

/-- [c84:cor:3.5] List evaluations `ℒ ∂r_1` lie in `𝒜(1 - ∑ 1/λ_{η(i)}; Λ)` and vanish at `0` below total weight `1` (Catlin 1984, Corollary 3.5). -/
theorem cor35 {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hWv : HypWv Λ B) :
    (∀ (Ls : _root_.List (CVField n)) (η : Fin Ls.length → Fin n),
      2 ≤ Ls.length →
      (∀ i : Fin Ls.length, ∃ g : GermConvention n U 0,
        (((η i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
          (p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
            B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g)) ∧
        (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
      evalListD (cplx B.r1) Ls ∈
        Aclass Λ.recip (1 - ∑ i : Fin Ls.length, Λ.recip (η i)) ∧
      ((∑ i : Fin Ls.length, Λ.recip (η i)) < 1 →
        evalListD (cplx B.r1) Ls 0 = 0)) ∧
    (∀ (hv : v < n) (w : Word n) (g : GermConvention n U 0),
      w.IsFullWord v →
      B.toBoundaryData.IsSectionT U p v B.hn 0 g →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) ∈
        Aclass Λ.recip (1 - w.weightVal Λ.recip) ∧
      (w.weightVal Λ.recip < 1 →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) 0 = 0)) := by
  -- Step 1: L^i ∈ Vclass(1 / λ_{η(i)}; Λ) by letterWeights.
  have step1 : ∀ (Ls : _root_.List (CVField n)) (η : Fin Ls.length → Fin n),
      (∀ i : Fin Ls.length, ∃ g : GermConvention n U 0,
        (((η i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
          (p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
            B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g)) ∧
        (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
      ∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (Λ.recip (η i)) := by
    intro Ls η hLs i
    rcases hLs i with ⟨g, hsec, hhol | hbar⟩
    · rw [hhol]
      exact ((letterWeights Λ B hWv).1 (η i) g hsec).1
    · rw [hbar]
      exact ((letterWeights Λ B hWv).1 (η i) g hsec).2
  -- Step 2: [X, Y] ∈ Vclass(w₁ + w₂; Λ) and ∂r_1([X, Y]) ∈ Aclass(1 - w₁ - w₂; Λ).
  have step2 : ∀ (w₁ w₂ : ℝ), ∀ X ∈ Vclass Λ.recip w₁, ∀ Y ∈ Vclass Λ.recip w₂,
      X.bracket Y ∈ Vclass Λ.recip (w₁ + w₂) ∧
      CVField.d (cplx B.r1) (X.bracket Y) ∈ Aclass Λ.recip (1 - w₁ - w₂) := by
    intro w₁ w₂ X hX Y hY
    have hbr : X.bracket Y ∈ Vclass Λ.recip (w₁ + w₂) :=
      (Vclass.calculus Λ).1.2.1 w₁ w₂ X hX Y hY
    have hd : CVField.d (cplx B.r1) (X.bracket Y) ∈ Aclass Λ.recip (1 - (w₁ + w₂)) :=
      (Vclass.calculus Λ).1.2.2.1 1 (w₁ + w₂) (cplx B.r1) hWv.r1_mem_one (X.bracket Y) hbr
    have heq : (1 : ℝ) - (w₁ + w₂) = 1 - w₁ - w₂ := by ring
    rw [heq] at hd
    exact ⟨hbr, hd⟩
  -- Step 3: Iterated differentiation along {L¹, …, L^{ℓ-2}} puts ℒ ∂r_1 in Aclass(1 - ∑ w_i; Λ).
  have step3 : ∀ (Ls : _root_.List (CVField n)) (w : Fin Ls.length → ℝ),
      2 ≤ Ls.length →
      (∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (w i)) →
      evalListD (cplx B.r1) Ls ∈ Aclass Λ.recip (1 - ∑ i : Fin Ls.length, w i) := by
    intro Ls
    induction Ls with
    | nil =>
      intro _ hℓ
      simp at hℓ
    | cons L rest ih =>
      cases rest with
      | nil =>
        intro _ hℓ
        simp at hℓ
      | cons X rest' =>
        cases rest' with
        | nil =>
          intro w _ hLs
          have hd := (step2 (w 0) (w 1) L (hLs 0) X (hLs 1)).2
          rw [evalListD_pair]
          have hsum : (1 : ℝ) - ∑ i : Fin 2, w i = 1 - w 0 - w 1 := by
            rw [Fin.sum_univ_two]
            ring
          change CVField.d (cplx B.r1) (L.bracket X) ∈ Aclass Λ.recip (1 - ∑ i : Fin 2, w i)
          rwa [hsum]
        | cons Y tail =>
          intro w _ hLs
          have hlen : 2 ≤ (X :: Y :: tail).length := by simp
          have htail : evalListD (cplx B.r1) (X :: Y :: tail) ∈
              Aclass Λ.recip (1 - ∑ i : Fin (X :: Y :: tail).length, w i.succ) :=
            ih (fun i => w i.succ) hlen (fun i => hLs i.succ)
          have happ := (Vclass.calculus Λ).1.1
            (1 - ∑ i : Fin (X :: Y :: tail).length, w i.succ) (w 0)
            (evalListD (cplx B.r1) (X :: Y :: tail)) htail L (hLs 0)
          rw [evalListD_cons_of_two_le (cplx B.r1) L hlen]
          have hsum : (1 : ℝ) - ∑ i : Fin ((X :: Y :: tail).length + 1), w i =
              (1 - ∑ i : Fin (X :: Y :: tail).length, w i.succ) - w 0 := by
            rw [Fin.sum_univ_succ]
            ring
          change L.apply (evalListD (cplx B.r1) (X :: Y :: tail)) ∈
            Aclass Λ.recip (1 - ∑ i : Fin ((X :: Y :: tail).length + 1), w i)
          rwa [hsum]
  -- Step 4: Vanishing at 0 when class index > 0, and the full-word case η(i) = σ_i.
  have step4 :
      (∀ (s : ℝ) (f : Cn n → ℂ),
        f ∈ Aclass Λ.recip (1 - s) → s < 1 → f 0 = 0) ∧
      (∀ (hv : v < n) (w : Word n) (g : GermConvention n U 0),
        w.IsFullWord v →
        B.toBoundaryData.IsSectionT U p v B.hn 0 g →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) ∈
          Aclass Λ.recip (1 - w.weightVal Λ.recip) ∧
        (w.weightVal Λ.recip < 1 →
          evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) 0 = 0)) := by
    have hvan : ∀ (s : ℝ) (f : Cn n → ℂ),
        f ∈ Aclass Λ.recip (1 - s) → s < 1 → f 0 = 0 := by
      intro s f hf hs
      exact (Aclass.basic Λ).2.2.2.1 (1 - s) (sub_pos.mpr hs) f hf
    refine ⟨hvan, fun hv w g hfull hg => ?_⟩
    let Ls := Word.realizeWith B.L ⟨v, hv⟩ g.field w
    have hlen_eq : Ls.length = w.length := length_realizeWith B.L ⟨v, hv⟩ g.field w
    have hℓ : 2 ≤ Ls.length := by
      rw [hlen_eq]
      exact hfull.1
    let η : Fin Ls.length → Fin n := fun i => (w.get (i.cast hlen_eq)).1
    have hletters : ∀ i : Fin Ls.length, Ls.get i ∈ Vclass Λ.recip (Λ.recip (η i)) := by
      intro i
      let i' : Fin w.length := i.cast hlen_eq
      have hmem_w : w.get i' ∈ w := by simp
      obtain ⟨h1, hle⟩ := hfull.2 (w.get i') hmem_w
      have hget : Ls.get i =
          if (w.get i').2 then CVField.ofBar (Function.update B.L ⟨v, hv⟩ g.field (η i))
          else CVField.ofHol (Function.update B.L ⟨v, hv⟩ g.field (η i)) :=
        get_realizeWith B.L ⟨v, hv⟩ g.field w i
      rw [hget]
      by_cases hjv : η i = ⟨v, hv⟩
      · rw [hjv, Function.update_self]
        have hboth := (letterWeights Λ B hWv).1 ⟨v, hv⟩ g (Or.inr ⟨B.hpv, le_rfl, hg⟩)
        cases (w.get i').2
        · exact hboth.1
        · exact hboth.2
      · rw [Function.update_of_ne hjv]
        have hlt : (η i).val < v :=
          Nat.lt_of_le_of_ne hle (fun hval => hjv (Fin.ext hval))
        have hboth := (letterWeights Λ B hWv).2 (η i) h1 hlt
        cases (w.get i').2
        · exact hboth.1
        · exact hboth.2
    have hmem_sum : evalListD (cplx B.r1) Ls ∈
        Aclass Λ.recip (1 - ∑ i : Fin Ls.length, Λ.recip (η i)) :=
      step3 Ls (fun i => Λ.recip (η i)) hℓ hletters
    have hsum_eq : (∑ i : Fin Ls.length, Λ.recip (η i)) = w.weightVal Λ.recip := by
      have hcast : (∑ i : Fin Ls.length, Λ.recip (η i)) =
           ∑ i : Fin w.length, Λ.recip (w.get i).1 :=
        Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun _ => rfl
      rw [hcast, sum_get_eq_weightVal]
    rw [hsum_eq] at hmem_sum
    exact ⟨hmem_sum, hvan (w.weightVal Λ.recip) _ hmem_sum⟩
  refine ⟨fun Ls η hℓ hLs => ?_, step4.2⟩
  have hmem : evalListD (cplx B.r1) Ls ∈
      Aclass Λ.recip (1 - ∑ i : Fin Ls.length, Λ.recip (η i)) :=
    step3 Ls (fun i => Λ.recip (η i)) hℓ (step1 Ls η hLs)
  exact ⟨hmem, step4.1 _ _ hmem⟩

end Catlin.C84

import Mathlib
import Catlin.C84.W1b.Cor35
import Catlin.C84.W1b.HypW

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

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

/-- [c84:aux:W1-cor35-multi] Multi-field variant of Corollary 3.5 allowing distinct germs of `𝒯_{v+1}(ℬ_v)_0` at different slots of a full `[2, v+1]`-word. -/
theorem cor35Multi {n : ℕ} {U : Set (Cn n)} {p v : ℕ}
    (Λ : Weight n) (B : BoundarySystem n U 0 p v) (hv : v < n) (hWv : HypWv Λ B) :
    (∀ (w : Word n), w.IsFullWord v →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (X : Fin m → GermConvention n U 0),
        (∀ r : Fin m, B.toBoundaryData.IsSectionT U p v B.hn 0 (X r)) →
      ∀ (φ : {i : Fin w.length // (w.get i).1 = ⟨v, hv⟩} → Fin m),
        let Ls : _root_.List (CVField n) :=
          _root_.List.ofFn fun i : Fin w.length =>
            if h : (w.get i).1 = ⟨v, hv⟩ then
              if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
              else CVField.ofHol (X (φ ⟨i, h⟩)).field
            else
              if (w.get i).2 then CVField.ofBar (B.L (w.get i).1)
              else CVField.ofHol (B.L (w.get i).1)
        evalListD (cplx B.r1) Ls ∈ Aclass Λ.recip (1 - w.weightVal Λ.recip) ∧
        (w.weightVal Λ.recip < 1 → evalListD (cplx B.r1) Ls 0 = 0)) ∧
    (∀ (w : Word n), w.IsFullWord v →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (X : Fin m → GermConvention n U 0),
        (∀ r : Fin m, B.toBoundaryData.IsSectionT U p v B.hn 0 (X r)) →
      ∀ (φ : {i : Fin w.length // (w.get i).1 = ⟨v, hv⟩} → Fin m)
        (G : {i : Fin w.length // (w.get i).1.val < v} → GermConvention n U 0),
        (∀ idx : {i : Fin w.length // (w.get i).1.val < v},
          ((w.get idx.1).1.val ≤ p ∧ IsSectionT2 B.r1 (G idx)) ∨
          (p + 1 ≤ (w.get idx.1).1.val ∧
            B.toBoundaryData.IsSectionT U p (w.get idx.1).1.val B.hn 0 (G idx))) →
        let Ls : _root_.List (CVField n) :=
          _root_.List.ofFn fun i : Fin w.length =>
            if h : (w.get i).1 = ⟨v, hv⟩ then
              if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
              else CVField.ofHol (X (φ ⟨i, h⟩)).field
            else if hlt : (w.get i).1.val < v then
              if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
              else CVField.ofHol (G ⟨i, hlt⟩).field
            else ⟨0, 0⟩
        evalListD (cplx B.r1) Ls ∈ Aclass Λ.recip (1 - w.weightVal Λ.recip) ∧
        (w.weightVal Λ.recip < 1 → evalListD (cplx B.r1) Ls 0 = 0)) := by
  have hn1 : 1 < n := by have := B.hpv; omega
  let η₀ : Fin n → Fin n := fun σ => if p + 1 ≤ σ.val then σ else ⟨1, hn1⟩
  -- Step 1: Each letter L^i lies in T_{η(i)} or its conjugate (by (BS1), (BS2)(a), and hypotheses).
  have step1 :
      (∀ (j : Fin n) (hj1 : 1 ≤ j.val) (hjv : j.val < v),
        let g := GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L j) (B.Lj_smooth j hj1 hjv)
        (j.val ≤ p ∧ IsSectionT2 B.r1 g) ∨
        (p + 1 ≤ j.val ∧ B.toBoundaryData.IsSectionT U p j.val B.hn 0 g)) ∧
      (∀ (w : Word n), w.IsFullWord v →
        ∀ (m : ℕ) (X : Fin m → GermConvention n U 0),
          (∀ r : Fin m, B.toBoundaryData.IsSectionT U p v B.hn 0 (X r)) →
        ∀ (φ : {i : Fin w.length // (w.get i).1 = ⟨v, hv⟩} → Fin m)
          (G : {i : Fin w.length // (w.get i).1.val < v} → GermConvention n U 0),
          (∀ idx : {i : Fin w.length // (w.get i).1.val < v},
            ((w.get idx.1).1.val ≤ p ∧ IsSectionT2 B.r1 (G idx)) ∨
            (p + 1 ≤ (w.get idx.1).1.val ∧
              B.toBoundaryData.IsSectionT U p (w.get idx.1).1.val B.hn 0 (G idx))) →
        ∀ i : Fin w.length, ∃ g : GermConvention n U 0,
          (((η₀ (w.get i).1).val = 1 ∧ IsSectionT2 B.r1 g) ∨
            (p + 1 ≤ (η₀ (w.get i).1).val ∧ (η₀ (w.get i).1).val ≤ v ∧
              B.toBoundaryData.IsSectionT U p (η₀ (w.get i).1).val B.hn 0 g)) ∧
          ((if h : (w.get i).1 = ⟨v, hv⟩ then
              if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
              else CVField.ofHol (X (φ ⟨i, h⟩)).field
            else if hlt : (w.get i).1.val < v then
              if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
              else CVField.ofHol (G ⟨i, hlt⟩).field
            else ⟨0, 0⟩) = CVField.ofHol g.field ∨
           (if h : (w.get i).1 = ⟨v, hv⟩ then
              if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
              else CVField.ofHol (X (φ ⟨i, h⟩)).field
            else if hlt : (w.get i).1.val < v then
              if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
              else CVField.ofHol (G ⟨i, hlt⟩).field
            else ⟨0, 0⟩) = CVField.ofBar g.field)) := by
    refine ⟨?_, ?_⟩
    · intro j hj1 hjv
      by_cases hjp : j.val ≤ p
      · exact Or.inl ⟨hjp, B.bs1_tang j hj1 hjp⟩
      · have hjp' : p + 1 ≤ j.val := by omega
        exact Or.inr ⟨hjp', B.bs2_a j hjp' hjv⟩
    · intro w hw m X hX φ G hG i
      by_cases h : (w.get i).1 = ⟨v, hv⟩
      · refine ⟨X (φ ⟨i, h⟩), ?_, ?_⟩
        · right
          have hη : η₀ (w.get i).1 = ⟨v, hv⟩ := by
            rw [h]
            dsimp only [η₀]
            exact ite_eq_left B.hpv
          rw [hη]
          exact ⟨B.hpv, le_rfl, hX (φ ⟨i, h⟩)⟩
        · rw [dite_eq_left h]
          cases (w.get i).2
          · exact Or.inl rfl
          · exact Or.inr rfl
      · have hle : (w.get i).1.val ≤ v := (hw.2 (w.get i) (by simp)).2
        have hlt : (w.get i).1.val < v :=
          Nat.lt_of_le_of_ne hle (fun hval => h (Fin.ext hval))
        refine ⟨G ⟨i, hlt⟩, ?_, ?_⟩
        · rcases hG ⟨i, hlt⟩ with ⟨hσp, hg2⟩ | ⟨hpσ, hgT⟩
          · left
            have hnot : ¬ (p + 1 ≤ (w.get i).1.val) := Nat.not_le_of_gt (Nat.lt_succ_of_le hσp)
            have hη : η₀ (w.get i).1 = ⟨1, hn1⟩ := by
              dsimp only [η₀]
              exact ite_eq_right hnot
            rw [hη]
            exact ⟨rfl, hg2⟩
          · right
            have hη : η₀ (w.get i).1 = (w.get i).1 := by
              dsimp only [η₀]
              exact ite_eq_left hpσ
            rw [hη]
            exact ⟨hpσ, Nat.le_of_lt hlt, hgT⟩
        · rw [dite_eq_right h, dite_eq_left hlt]
          cases (w.get i).2
          · exact Or.inl rfl
          · exact Or.inr rfl
  -- Step 2: 1 / λ_{η(i)} = 1 / λ_{σ_i} in all cases by (W), so ∑_i 1 / λ_{η(i)} = c_Λ(w).
  have step2 :
      (∀ σ : Fin n, 1 ≤ σ.val → Λ.recip (η₀ σ) = Λ.recip σ) ∧
      (∀ w : Word n, w.IsFullWord v →
        (∑ i : Fin w.length, Λ.recip (η₀ (w.get i).1)) = w.weightVal Λ.recip) := by
    have hrec : ∀ σ : Fin n, 1 ≤ σ.val → Λ.recip (η₀ σ) = Λ.recip σ := by
      intro σ hσ1
      dsimp only [η₀]
      by_cases hge : p + 1 ≤ σ.val
      · rw [ite_eq_left hge]
      · rw [ite_eq_right hge]
        have hσp : σ.val ≤ p := by omega
        exact (hWv.hypW.recip_eq_recip_one hσ1 hσp).symm
    refine ⟨hrec, fun w hw => ?_⟩
    have hcongr : (∑ i : Fin w.length, Λ.recip (η₀ (w.get i).1)) =
        ∑ i : Fin w.length, Λ.recip (w.get i).1 :=
      Finset.sum_congr rfl fun i _ => hrec (w.get i).1 (hw.2 (w.get i) (by simp)).1
    rw [hcongr, sum_get_eq_weightVal]
  -- Step 3: Corollary 3.5 gives ℒ ∂r_1 ∈ 𝒜(1 - ∑_i 1/λ_{η(i)}) and vanishing at 0 when < 1.
  have step3 :
      ∀ (k : ℕ) (f : Fin k → CVField n) (η : Fin k → Fin n),
        2 ≤ k →
        (∀ i : Fin k, ∃ g : GermConvention n U 0,
          (((η i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
            (p + 1 ≤ (η i).val ∧ (η i).val ≤ v ∧
              B.toBoundaryData.IsSectionT U p (η i).val B.hn 0 g)) ∧
          (f i = CVField.ofHol g.field ∨ f i = CVField.ofBar g.field)) →
        evalListD (cplx B.r1) (_root_.List.ofFn f) ∈
          Aclass Λ.recip (1 - ∑ i : Fin k, Λ.recip (η i)) ∧
        ((∑ i : Fin k, Λ.recip (η i)) < 1 →
          evalListD (cplx B.r1) (_root_.List.ofFn f) 0 = 0) := by
    intro k f η hk hf
    let Ls := _root_.List.ofFn f
    have hlen : Ls.length = k := by simp [Ls]
    have hℓ : 2 ≤ Ls.length := by
      rw [hlen]
      exact hk
    let η' : Fin Ls.length → Fin n := fun i => η (i.cast hlen)
    have hLs : ∀ i : Fin Ls.length, ∃ g : GermConvention n U 0,
        (((η' i).val = 1 ∧ IsSectionT2 B.r1 g) ∨
          (p + 1 ≤ (η' i).val ∧ (η' i).val ≤ v ∧
            B.toBoundaryData.IsSectionT U p (η' i).val B.hn 0 g)) ∧
        (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field) := by
      intro i
      have hget : Ls.get i = f (i.cast hlen) := by
        simp [Ls]
        rfl
      rw [hget]
      exact hf (i.cast hlen)
    have hcor := (cor35 Λ B hWv).1 Ls η' hℓ hLs
    have hsum : (∑ i : Fin Ls.length, Λ.recip (η' i)) = ∑ i : Fin k, Λ.recip (η i) :=
      Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
    rwa [hsum] at hcor
  have hgen :
      ∀ (w : Word n), w.IsFullWord v →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (X : Fin m → GermConvention n U 0),
        (∀ r : Fin m, B.toBoundaryData.IsSectionT U p v B.hn 0 (X r)) →
      ∀ (φ : {i : Fin w.length // (w.get i).1 = ⟨v, hv⟩} → Fin m)
        (G : {i : Fin w.length // (w.get i).1.val < v} → GermConvention n U 0),
        (∀ idx : {i : Fin w.length // (w.get i).1.val < v},
          ((w.get idx.1).1.val ≤ p ∧ IsSectionT2 B.r1 (G idx)) ∨
          (p + 1 ≤ (w.get idx.1).1.val ∧
            B.toBoundaryData.IsSectionT U p (w.get idx.1).1.val B.hn 0 (G idx))) →
        let Ls : _root_.List (CVField n) :=
          _root_.List.ofFn fun i : Fin w.length =>
            if h : (w.get i).1 = ⟨v, hv⟩ then
              if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
              else CVField.ofHol (X (φ ⟨i, h⟩)).field
            else if hlt : (w.get i).1.val < v then
              if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
              else CVField.ofHol (G ⟨i, hlt⟩).field
            else ⟨0, 0⟩
        evalListD (cplx B.r1) Ls ∈ Aclass Λ.recip (1 - w.weightVal Λ.recip) ∧
        (w.weightVal Λ.recip < 1 → evalListD (cplx B.r1) Ls 0 = 0) := by
    intro w hw m _ X hX φ G hG Ls
    have h3 := step3 w.length
      (fun i : Fin w.length =>
        if h : (w.get i).1 = ⟨v, hv⟩ then
          if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
          else CVField.ofHol (X (φ ⟨i, h⟩)).field
        else if hlt : (w.get i).1.val < v then
          if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
          else CVField.ofHol (G ⟨i, hlt⟩).field
        else ⟨0, 0⟩)
      (fun i => η₀ (w.get i).1) hw.1 (step1.2 w hw m X hX φ G hG)
    rw [step2.2 w hw] at h3
    exact h3
  refine ⟨?_, hgen⟩
  intro w hw m hm X hX φ Ls
  let G : {i : Fin w.length // (w.get i).1.val < v} → GermConvention n U 0 :=
    fun idx => GermConvention.ofGlobal B.isOpen_ambient B.hz₀ (B.L (w.get idx.1).1)
      (B.Lj_smooth (w.get idx.1).1 (hw.2 (w.get idx.1) (by simp)).1 idx.2)
  have hG : ∀ idx : {i : Fin w.length // (w.get i).1.val < v},
      ((w.get idx.1).1.val ≤ p ∧ IsSectionT2 B.r1 (G idx)) ∨
      (p + 1 ≤ (w.get idx.1).1.val ∧
        B.toBoundaryData.IsSectionT U p (w.get idx.1).1.val B.hn 0 (G idx)) :=
    fun idx => step1.1 (w.get idx.1).1 (hw.2 (w.get idx.1) (by simp)).1 idx.2
  have hLs : Ls =
      _root_.List.ofFn fun i : Fin w.length =>
        if h : (w.get i).1 = ⟨v, hv⟩ then
          if (w.get i).2 then CVField.ofBar (X (φ ⟨i, h⟩)).field
          else CVField.ofHol (X (φ ⟨i, h⟩)).field
        else if hlt : (w.get i).1.val < v then
          if (w.get i).2 then CVField.ofBar (G ⟨i, hlt⟩).field
          else CVField.ofHol (G ⟨i, hlt⟩).field
        else ⟨0, 0⟩ := by
    apply congrArg _root_.List.ofFn
    funext i
    by_cases h : (w.get i).1 = ⟨v, hv⟩
    · rw [dite_eq_left h, dite_eq_left h]
    · have hle : (w.get i).1.val ≤ v := (hw.2 (w.get i) (by simp)).2
      have hlt : (w.get i).1.val < v :=
        Nat.lt_of_le_of_ne hle (fun hval => h (Fin.ext hval))
      rw [dite_eq_right h, dite_eq_right h, dite_eq_left hlt]
      rfl
  rw [hLs]
  exact hgen w hw m hm X hX φ G hG

end Catlin.C84

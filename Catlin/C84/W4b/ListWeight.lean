import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.List
import Catlin.C84.W4b.FieldWeight
import Catlin.C84.W4b.Hcalculus

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem evalList_mem_HclassFn {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {f : Cn n → ℂ}
    (hbase : ∀ {sx sy : ℝ} {X Y : CVField n},
      X ∈ HclassVF Λ.recip sx → X.IsPure →
      Y ∈ HclassVF Λ.recip sy → Y.IsPure →
      evalListD f [X, Y] ∈ HclassFn Λ.recip (1 - sx - sy) ∧
      evalListDdbar f [X, Y] ∈ HclassFn Λ.recip (1 - sx - sy)) :
    ∀ (Ls : _root_.List (CVField n)), 2 ≤ Ls.length →
      ∀ (σ : Fin Ls.length → ℝ),
        (∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure) →
        evalListD f Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) ∧
        evalListDdbar f Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) := by
  intro Ls
  induction Ls with
  | nil =>
    intro hlen
    simp at hlen
  | cons L rest ih =>
    cases rest with
    | nil =>
      intro hlen
      simp at hlen
    | cons Y tl =>
      cases tl with
      | nil =>
        intro _ σ hLs
        have h0 : L ∈ HclassVF Λ.recip (σ 0) ∧ L.IsPure := hLs 0
        have h1 : Y ∈ HclassVF Λ.recip (σ 1) ∧ Y.IsPure := hLs 1
        have hp := hbase h0.1 h0.2 h1.1 h1.2
        have hsum : (1 - ∑ i : Fin ([L, Y] : _root_.List (CVField n)).length, σ i) =
            1 - σ 0 - σ 1 := by
          change (1 - ∑ i : Fin 2, σ i) = 1 - σ 0 - σ 1
          rw [Fin.sum_univ_two]
          ring
        rwa [hsum]
      | cons Z tl' =>
        intro _ σ hLs
        let rest' : _root_.List (CVField n) := Y :: Z :: tl'
        have hrest_len : 2 ≤ rest'.length := by simp [rest']
        have hL : L ∈ HclassVF Λ.recip (σ 0) ∧ L.IsPure := hLs 0
        let σ' : Fin rest'.length → ℝ := fun j => σ j.succ
        have hLs' : ∀ j : Fin rest'.length,
            rest'.get j ∈ HclassVF Λ.recip (σ' j) ∧ (rest'.get j).IsPure :=
          fun j => hLs j.succ
        have hrec := ih hrest_len σ' hLs'
        have happ := (fieldWeight Λ hfin hL.1 hL.2 hL.1 hL.2).1
        have hD : evalListD f (L :: rest') ∈
            HclassFn Λ.recip ((1 - ∑ j : Fin rest'.length, σ' j) - σ 0) := by
          rw [evalListD_cons_of_two_le f L hrest_len]
          exact happ _ _ hrec.1
        have hDdbar : evalListDdbar f (L :: rest') ∈
            HclassFn Λ.recip ((1 - ∑ j : Fin rest'.length, σ' j) - σ 0) := by
          rw [evalListDdbar_cons_of_two_le f L hrest_len]
          exact happ _ _ hrec.2
        have hsum : (1 - ∑ i : Fin (L :: rest').length, σ i) =
            (1 - ∑ j : Fin rest'.length, σ' j) - σ 0 := by
          change (1 - ∑ i : Fin (rest'.length + 1), σ i) =
            (1 - ∑ j : Fin rest'.length, σ j.succ) - σ 0
          rw [Fin.sum_univ_succ]
          ring
        rw [hsum]
        exact ⟨hD, hDdbar⟩

/-- [c84:aux:W4-list-weight] Weight homogeneity and vanishing/constancy trichotomy at `0` and on
`ℂⁿ` for list evaluations `ℒ ∂ρ` and `ℒ ∂∂̄ρ` of pure-type homogeneous vector fields. -/
theorem listWeight {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {ρ : Cn n → ℝ} (hρ : cplx ρ ∈ HclassFn Λ.recip 1)
    (Ls : _root_.List (CVField n)) (hlen : 2 ≤ Ls.length)
    (σ : Fin Ls.length → ℝ)
    (hLs : ∀ i : Fin Ls.length, Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure) :
    evalListD (cplx ρ) Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) ∧
    evalListDdbar (cplx ρ) Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) ∧
    ((∑ i : Fin Ls.length, σ i) < 1 →
      evalListD (cplx ρ) Ls 0 = 0 ∧ evalListDdbar (cplx ρ) Ls 0 = 0) ∧
    (1 < (∑ i : Fin Ls.length, σ i) →
      evalListD (cplx ρ) Ls = 0 ∧ evalListDdbar (cplx ρ) Ls = 0) ∧
    ((∑ i : Fin Ls.length, σ i) = 1 →
      (∃ c : ℂ, ∀ z : Cn n, evalListD (cplx ρ) Ls z = c) ∧
      (∃ c : ℂ, ∀ z : Cn n, evalListDdbar (cplx ρ) Ls z = c)) := by
  -- Step 1: ∂ρ([X, Y]) and ∂∂̄ρ(X, Y) lie in ℋ(1 - sx - sy; Λ) by fieldWeight (c)
  have step1 : ∀ {sx sy : ℝ} {X Y : CVField n},
      X ∈ HclassVF Λ.recip sx → X.IsPure →
      Y ∈ HclassVF Λ.recip sy → Y.IsPure →
      evalListD (cplx ρ) [X, Y] ∈ HclassFn Λ.recip (1 - sx - sy) ∧
      evalListDdbar (cplx ρ) [X, Y] ∈ HclassFn Λ.recip (1 - sx - sy) := by
    intro sx sy X Y hX hXp hY hYp
    simpa only [evalListD_pair, evalListDdbar_pair] using
      (fieldWeight Λ hfin hX hXp hY hYp).2.2 (cplx ρ) hρ
  -- Step 2: Applying L^{ℓ-2}, …, L¹ successively lowers weight by σ_{ℓ-2}, …, σ₁ (induction on ℓ)
  have step2 :
      evalListD (cplx ρ) Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) ∧
      evalListDdbar (cplx ρ) Ls ∈ HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) :=
    evalList_mem_HclassFn Λ hfin step1 Ls hlen σ hLs
  -- Step 3: Three consequences (< 1, > 1, = 1) from Hcalculus
  have step3 :
      ((∑ i : Fin Ls.length, σ i) < 1 →
        evalListD (cplx ρ) Ls 0 = 0 ∧ evalListDdbar (cplx ρ) Ls 0 = 0) ∧
      (1 < (∑ i : Fin Ls.length, σ i) →
        evalListD (cplx ρ) Ls = 0 ∧ evalListDdbar (cplx ρ) Ls = 0) ∧
      ((∑ i : Fin Ls.length, σ i) = 1 →
        (∃ c : ℂ, ∀ z : Cn n, evalListD (cplx ρ) Ls z = c) ∧
        (∃ c : ℂ, ∀ z : Cn n, evalListDdbar (cplx ρ) Ls z = c)) := by
    have hH := Hcalculus Λ hfin
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      have ht : 0 < 1 - ∑ i : Fin Ls.length, σ i := sub_pos.mpr hlt
      have hvan0 := (hH.2.2.2.1 _ ht).2
      exact ⟨hvan0 _ step2.1, hvan0 _ step2.2⟩
    · intro hgt
      have ht : 1 - ∑ i : Fin Ls.length, σ i < 0 := sub_neg.mpr hgt
      have heq0 : HclassFn Λ.recip (1 - ∑ i : Fin Ls.length, σ i) = {0} :=
        (hH.1.2.1 _ ht).2
      exact ⟨Set.mem_singleton_iff.mp (heq0 ▸ step2.1),
        Set.mem_singleton_iff.mp (heq0 ▸ step2.2)⟩
    · intro heq
      have ht0 : 1 - ∑ i : Fin Ls.length, σ i = 0 := sub_eq_zero.mpr heq.symm
      have hconst : HclassFn Λ.recip 0 = Set.range (fun c : ℂ => fun _ : Cn n => c) :=
        hH.1.2.2.2
      rcases hconst ▸ (ht0 ▸ step2.1) with ⟨c₁, hc₁⟩
      rcases hconst ▸ (ht0 ▸ step2.2) with ⟨c₂, hc₂⟩
      exact ⟨⟨c₁, fun z => (congrFun hc₁ z).symm⟩,
        ⟨c₂, fun z => (congrFun hc₂ z).symm⟩⟩
  exact ⟨step2.1, step2.2, step3⟩

end Catlin.C84.W4

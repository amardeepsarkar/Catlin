import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.PlaneChart

/-!
# Catlin.Standard.AnalyticGeometry.AnalyticGerms

Shared foundational definitions and proved lemmas supporting `found:analytic-germs`
(`Catlin.Cited.analyticGerms`) in local complex-analytic geometry over `Catlin.C87.W6`:

1. **Irreducible component lattice & decomposition helpers (`0 sorry`)**:
   finite-union analyticity, irredundancy of irreducible components, uniqueness of finite
   irredundant decompositions, `purePart` (`V_q`) and `lowerPart` (`V_{<q}`) consequences,
   monotonicity of `dimWithBot`, and derivation of `found:analytic-germs` (f) from (a) + (b).
2. **Linear forms & subspace codimension helpers (`0 sorry`)**:
   representation of complex linear subspaces `S ≤ ℂⁿ` of dimension `m` as common zero loci of
   `n - m` linear forms, and derivation of the linear-slice and subspace dimension lower bounds
   (including the `IsVarietyGerm k` bound needed by `c87:aux:W6-monotone`).
3. **Maximal-dimension completeness (`found:analytic-germs` (d), `0 sorry`)**:
   arbitrary-basepoint version `eq_top_of_isAnalyticGerm_dimWithBot_eq_ambient` via
   `SetGerm.isVarietyGerm_self_iff_eq_top`.
4. **Biholomorphism-germ invariance & `Z × {0}` stabilization (`found:analytic-germs` (e), `0 sorry`)**:
   full invariance of `IsAnalyticGerm`, `HasDimNear`, `dimWithBot`, `dim`, `IsVarietyGerm`, and
   `IsIrreducibleAnalyticGerm` under local biholomorphisms `(Φ, Ψ)` and injective continuous
   `ℂ`-linear embeddings `ι : ℂ^k →L[ℂ] ℂⁿ` (specializing to `prodZero : SetGerm0 n → SetGerm0 (n + m)`).
5. **Noetherianity of `HoloGerm 0` and `HoloGerm 1`, and common-ball generators (`0 sorry`)**:
   full proof that `HoloGerm 0` is a field (`≃+* ℂ`) and `HoloGerm 1` is a PID (hence Noetherian),
   plus derivation of common-ball holomorphic representatives from finite generation.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.AnalyticGerms

/-! ### 1. Irreducible component lattice and decomposition helpers -/

section IrredComponents

variable {n : ℕ} {z₀ : Cn n}

/-- A finite supremum (union) of analytic germs at `z₀` is an analytic germ. -/
theorem isAnalyticGerm_finset_sup {ι : Type*} (S : Finset ι) (f : ι → SetGerm n z₀)
    (hf : ∀ x ∈ S, (f x).IsAnalyticGerm) : (S.sup f).IsAnalyticGerm := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using SetGerm.isAnalyticGerm_bot
  | @insert a s has ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- If an irreducible analytic germ `U` is contained in a finite supremum of analytic germs,
then `U` is contained in one of the terms. -/
theorem irred_le_of_le_finset_sup {ι : Type*} {U : SetGerm n z₀}
    (hU : U.IsIrreducibleAnalyticGerm) (S : Finset ι) (f : ι → SetGerm n z₀)
    (hf : ∀ x ∈ S, (f x).IsAnalyticGerm) (hle : U ≤ S.sup f) :
    ∃ x ∈ S, U ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, le_bot_iff] at hle
    exact False.elim (hU.2.1 hle)
  | @insert a s has ih =>
    rw [Finset.sup_insert] at hle
    have hUeq : U = (U ⊓ f a) ⊔ (U ⊓ s.sup f) := by
      rw [← inf_sup_left]
      exact (inf_eq_left.mpr hle).symm
    have hUa : (U ⊓ f a).IsAnalyticGerm := hU.1.inf (hf a (Finset.mem_insert_self a s))
    have hUs : (U ⊓ s.sup f).IsAnalyticGerm :=
      hU.1.inf (isAnalyticGerm_finset_sup s f fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rcases hU.2.2 (U ⊓ f a) (U ⊓ s.sup f) hUa hUs hUeq with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, le_of_inf_eq h1.symm⟩
    · obtain ⟨x, hxs, hxle⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (le_of_inf_eq h2.symm)
      exact ⟨x, Finset.mem_insert_of_mem hxs, hxle⟩

/-- Irredundancy: no member of a finite subset of `V.irredComponents` is contained in the union
of the remaining members. -/
theorem irredComponents_irredundant [DecidableEq (SetGerm n z₀)] {V : SetGerm n z₀}
    (F : Finset (SetGerm n z₀)) (hF : (F : Set (SetGerm n z₀)) ⊆ V.irredComponents) :
    ∀ W ∈ F, ¬ (W ≤ (F.erase W).sup id) := by
  intro W hWF hle
  have hWcomp : W.IsIrredCompOf V := hF hWF
  have hirr : W.IsIrreducibleAnalyticGerm := hWcomp.1
  have hf_ana : ∀ W' ∈ F.erase W, (id W' : SetGerm n z₀).IsAnalyticGerm := fun W' hW' =>
    (hF (Finset.mem_of_mem_erase hW')).1.1
  obtain ⟨W', hW'mem, hWW'⟩ := irred_le_of_le_finset_sup hirr (F.erase W) id hf_ana hle
  have hW'comp : W'.IsIrredCompOf V := hF (Finset.mem_of_mem_erase hW'mem)
  have hWeq : W = W' := hWcomp.2.2 W' hW'comp.1 hWW' hW'comp.2.1
  exact (Finset.ne_of_mem_erase hW'mem) hWeq.symm

/-- Uniqueness of finite irredundant irreducible decompositions: if `S` is a finite irredundant
set of irreducible analytic germs with `V = S.sup id`, then `V.irredComponents = S`. -/
theorem irredComponents_eq_of_irredundant_sup {V : SetGerm n z₀}
    (S : Finset (SetGerm n z₀))
    (hSirr : ∀ W ∈ S, W.IsIrreducibleAnalyticGerm)
    (hV : V = S.sup id)
    (hirred : ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≤ W₂ → W₁ = W₂) :
    V.irredComponents = (S : Set (SetGerm n z₀)) := by
  ext U
  constructor
  · rintro ⟨hUirr, hUV, hUmax⟩
    rw [hV] at hUV
    obtain ⟨W, hWS, hUW⟩ := irred_le_of_le_finset_sup hUirr S id
      (fun x hx => (hSirr x hx).1) hUV
    have hWV : W ≤ V := by rw [hV]; exact Finset.le_sup (f := id) hWS
    have hWeq : U = W := hUmax W (hSirr W hWS) hUW hWV
    rwa [hWeq]
  · intro hUS
    refine ⟨hSirr U hUS, ?_, ?_⟩
    · rw [hV]; exact Finset.le_sup (f := id) hUS
    · intro U' hU'irr hUU' hU'V
      rw [hV] at hU'V
      obtain ⟨W, hWS, hU'W⟩ := irred_le_of_le_finset_sup hU'irr S id
        (fun x hx => (hSirr x hx).1) hU'V
      have hUW : U ≤ W := le_trans hUU' hU'W
      have hUeqW : U = W := hirred U hUS W hWS hUW
      exact le_antisymm hUU' (hUeqW ▸ hU'W)

/-- Every nonempty analytic germ at `0` contains `{0}` as a subgerm (`SetGerm.ofSet {0} ≤ V`). -/
theorem mem_base_ofSet_singleton_le {V : SetGerm0 n} (hV : V.IsAnalyticGerm) (hne : V ≠ ⊥) :
    SetGerm.ofSet {(0 : Cn n)} ≤ V := by
  have hm : V.MemBase := hV.memBase_of_ne_bot hne
  induction V using Quotient.inductionOn' with
  | h X =>
    change (SetGerm.ofSet X : SetGerm0 n).MemBase at hm
    change SetGerm.ofSet {(0 : Cn n)} ≤ (SetGerm.ofSet X : SetGerm0 n)
    rw [SetGerm.memBase_ofSet] at hm
    rw [SetGerm.ofSet_le_iff]
    refine Filter.Eventually.of_forall ?_
    rintro z rfl
    exact hm

/-- Whenever `V.dimWithBot ≠ ⊥`, `V.dimWithBot = (V.dim : WithBot ℕ)`. -/
theorem dimWithBot_eq_coe_dim_of_ne_bot {V : SetGerm n z₀} (hne : V.dimWithBot ≠ ⊥) :
    V.dimWithBot = (V.dim : WithBot ℕ) := by
  let S : Set ℕ := {d : ℕ | V.HasDimNear d}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have himg : ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]; exact hEmp
    have hbot : V.dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ⊥
      rw [himg, csSup_empty]
    exact hne hbot
  have hS_bdd : BddAbove S := ⟨n, fun _ hd => hd.le_ambient⟩
  have hmax : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hdim_def : V.dim = sSup S := rfl
  rw [hdim_def]
  apply le_antisymm
  · unfold SetGerm.dimWithBot
    refine csSup_le' ?_
    rintro _ ⟨d, hd, rfl⟩
    exact WithBot.coe_le_coe.mpr (le_csSup hS_bdd hd)
  · unfold SetGerm.dimWithBot
    refine le_csSup ?_ ⟨sSup S, hmax, rfl⟩
    refine ⟨(n : WithBot ℕ), ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact WithBot.coe_le_coe.mpr hd.le_ambient

/-- Monotonicity `A ≤ B → A.dimWithBot ≤ B.dimWithBot` for analytic germs derived from finite
irreducible decomposition and strict dimension drop on proper subgerms. -/
theorem dimWithBot_le_of_le_of_decomp_drop
    (hdecomp : ∀ V : SetGerm n z₀, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot)
    (hdrop : ∀ V A : SetGerm n z₀, V.IsIrreducibleAnalyticGerm → A.IsAnalyticGerm →
      A < V → A.dimWithBot < V.dimWithBot)
    {A B : SetGerm n z₀} (hA : A.IsAnalyticGerm) (hB : B.IsAnalyticGerm) (hAB : A ≤ B) :
    A.dimWithBot ≤ B.dimWithBot := by
  obtain ⟨hfinA, _, hdimA⟩ := hdecomp A hA
  obtain ⟨hfinB, hsupB, hdimB⟩ := hdecomp B hB
  rw [hdimA, hdimB]
  refine Finset.sup_le fun W hWA => ?_
  have hWcomp : W.IsIrredCompOf A := hfinA.mem_toFinset.mp hWA
  have hWB : W ≤ B := le_trans hWcomp.2.1 hAB
  rw [hsupB] at hWB
  obtain ⟨U, hUB, hWU⟩ := irred_le_of_le_finset_sup hWcomp.1 hfinB.toFinset id
    (fun U' hU' => (hfinB.mem_toFinset.mp hU').1.1) hWB
  have hWU_dim : W.dimWithBot ≤ U.dimWithBot := by
    by_cases heq : W = U
    · rw [heq]
    · exact le_of_lt (hdrop U W (hfinB.mem_toFinset.mp hUB).1 hWcomp.1.1 (lt_of_le_of_ne hWU heq))
  exact le_trans hWU_dim (Finset.le_sup (f := SetGerm.dimWithBot) hUB)

/-- Dimension-splitting consequences for `purePart q` (`V_q`) and `lowerPart q` (`V_{<q}`)
derived from the core decomposition and strict dimension drop. -/
theorem purePart_lowerPart_of_decomp
    (hdecomp : ∀ V : SetGerm n z₀, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot ∧
        (V ≠ ⊥ → V.dimWithBot ≠ ⊥))
    (hdrop : ∀ V A : SetGerm n z₀, V.IsIrreducibleAnalyticGerm → A.IsAnalyticGerm →
      A < V → A.dimWithBot < V.dimWithBot)
    {V : SetGerm n z₀} (hV : V.IsAnalyticGerm) {q : ℕ} (hq : V.dimWithBot = (q : WithBot ℕ)) :
    V = V.purePart q ⊔ V.lowerPart q ∧
    (V.purePart q).IsPureVarietyGerm q ∧
    (V.lowerPart q).IsAnalyticGerm ∧
    (V.lowerPart q = ⊥ ∨ (V.lowerPart q).dimWithBot < (q : WithBot ℕ)) ∧
    (1 ≤ q → V.lowerPart q ≠ ⊥ → (V.lowerPart q).dim ≤ q - 1) ∧
    (q = 0 → V.lowerPart 0 = ⊥) := by
  classical
  obtain ⟨hfin, hsup, hdim_eq, _⟩ := hdecomp V hV
  have hVne : V ≠ ⊥ := by
    intro h0
    rw [h0, SetGerm.dimWithBot_bot] at hq
    exact WithBot.coe_ne_bot hq.symm
  have hF_ne : hfin.toFinset.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.sup_empty] at hsup
    exact hVne hsup
  have hcomp_dim_le : ∀ W ∈ hfin.toFinset, W.dimWithBot ≤ (q : WithBot ℕ) := by
    intro W hW
    rw [← hq, hdim_eq]
    exact Finset.le_sup (f := SetGerm.dimWithBot) hW
  have hcomp_ne_bot : ∀ W ∈ hfin.toFinset, W.dimWithBot ≠ ⊥ := fun W hW =>
    (hdecomp W (hfin.mem_toFinset.mp hW).1.1).2.2.2 (hfin.mem_toFinset.mp hW).1.2.1
  let Fq := hfin.toFinset.filter (fun W => W.dimWithBot = (q : WithBot ℕ))
  let Flt := hfin.toFinset.filter (fun W => W.dimWithBot < (q : WithBot ℕ))
  have hpure_eq : V.purePart q = Fq.sup id := by
    simp [SetGerm.purePart, hfin, Fq]
  have hlow_eq : V.lowerPart q = Flt.sup id := by
    simp [SetGerm.lowerPart, hfin, Flt]
  have hsplit : V = V.purePart q ⊔ V.lowerPart q := by
    rw [hpure_eq, hlow_eq, hsup]
    apply le_antisymm
    · refine Finset.sup_le fun W hW => ?_
      rcases lt_or_eq_of_le (hcomp_dim_le W hW) with hlt | heq
      · exact le_trans (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hW, hlt⟩)) le_sup_right
      · exact le_trans (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hW, heq⟩)) le_sup_left
    · refine sup_le (Finset.sup_le fun W hW => Finset.le_sup (f := id) (Finset.mem_filter.mp hW).1)
        (Finset.sup_le fun W hW => Finset.le_sup (f := id) (Finset.mem_filter.mp hW).1)
  have hpure_ana : (V.purePart q).IsAnalyticGerm := by
    rw [hpure_eq]
    exact isAnalyticGerm_finset_sup Fq id fun W hW =>
      (hfin.mem_toFinset.mp (Finset.mem_filter.mp hW).1).1.1
  have hlow_ana : (V.lowerPart q).IsAnalyticGerm := by
    rw [hlow_eq]
    exact isAnalyticGerm_finset_sup Flt id fun W hW =>
      (hfin.mem_toFinset.mp (Finset.mem_filter.mp hW).1).1.1
  have hFq_ne : Fq.Nonempty := by
    obtain ⟨W₀, hW₀mem, hW₀max⟩ := Finset.exists_mem_eq_sup hfin.toFinset hF_ne SetGerm.dimWithBot
    refine ⟨W₀, Finset.mem_filter.mpr ⟨hW₀mem, ?_⟩⟩
    rw [← hW₀max, ← hdim_eq, hq]
  have hFq_irred : (V.purePart q).irredComponents = (Fq : Set (SetGerm n z₀)) := by
    refine irredComponents_eq_of_irredundant_sup Fq ?_ hpure_eq ?_
    · intro W hW
      exact (hfin.mem_toFinset.mp (Finset.mem_filter.mp hW).1).1
    · intro W₁ hW₁ W₂ hW₂ hle
      have h1 := hfin.mem_toFinset.mp (Finset.mem_filter.mp hW₁).1
      have h2 := hfin.mem_toFinset.mp (Finset.mem_filter.mp hW₂).1
      exact h1.2.2 W₂ h2.1 hle h2.2.1
  have hdecomp_core : ∀ X : SetGerm n z₀, X.IsAnalyticGerm →
      ∃ hf : X.irredComponents.Finite,
        X = hf.toFinset.sup id ∧ X.dimWithBot = hf.toFinset.sup SetGerm.dimWithBot := fun X hX =>
    let ⟨hf, hs, hd, _⟩ := hdecomp X hX
    ⟨hf, hs, hd⟩
  have hpure_le_V : V.purePart q ≤ V := by
    have hsup_le : V.purePart q ≤ V.purePart q ⊔ V.lowerPart q := le_sup_left
    rwa [← hsplit] at hsup_le
  have hpure_dim_le : (V.purePart q).dimWithBot ≤ (q : WithBot ℕ) :=
    (dimWithBot_le_of_le_of_decomp_drop hdecomp_core hdrop hpure_ana hV hpure_le_V).trans_eq hq
  have hpure_dim_ge : (q : WithBot ℕ) ≤ (V.purePart q).dimWithBot := by
    obtain ⟨W₀, hW₀⟩ := hFq_ne
    have hW₀_dim : W₀.dimWithBot = (q : WithBot ℕ) := (Finset.mem_filter.mp hW₀).2
    have hW₀_le : W₀ ≤ V.purePart q := by
      rw [hpure_eq]; exact Finset.le_sup (f := id) hW₀
    rw [← hW₀_dim]
    exact dimWithBot_le_of_le_of_decomp_drop hdecomp_core hdrop
      (hfin.mem_toFinset.mp (Finset.mem_filter.mp hW₀).1).1.1 hpure_ana hW₀_le
  have hpure_pure : (V.purePart q).IsPureVarietyGerm q := by
    refine ⟨⟨hpure_ana, le_antisymm hpure_dim_le hpure_dim_ge⟩, ?_⟩
    intro W hW
    rw [hFq_irred] at hW
    exact (Finset.mem_filter.mp hW).2
  have hlow_lt : V.lowerPart q = ⊥ ∨ (V.lowerPart q).dimWithBot < (q : WithBot ℕ) := by
    by_cases hbot : V.lowerPart q = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨hfinL, hsupL, hdimL, _⟩ := hdecomp (V.lowerPart q) hlow_ana
      have hL_ne : hfinL.toFinset.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Finset.sup_empty] at hsupL
        exact hbot hsupL
      rw [hdimL]
      obtain ⟨U, hUmem, hUeq⟩ := Finset.exists_mem_eq_sup hfinL.toFinset hL_ne SetGerm.dimWithBot
      rw [hUeq]
      have hUcomp := hfinL.mem_toFinset.mp hUmem
      have hUle : U ≤ Flt.sup id := hlow_eq ▸ hUcomp.2.1
      obtain ⟨W, hWmem, hUW⟩ := irred_le_of_le_finset_sup hUcomp.1 Flt id
        (fun W' hW' => (hfin.mem_toFinset.mp (Finset.mem_filter.mp hW').1).1.1) hUle
      have hUW_dim : U.dimWithBot ≤ W.dimWithBot :=
        dimWithBot_le_of_le_of_decomp_drop hdecomp_core hdrop hUcomp.1.1
          (hfin.mem_toFinset.mp (Finset.mem_filter.mp hWmem).1).1.1 hUW
      exact lt_of_le_of_lt hUW_dim (Finset.mem_filter.mp hWmem).2
  have hlow_dim_le : 1 ≤ q → V.lowerPart q ≠ ⊥ → (V.lowerPart q).dim ≤ q - 1 := by
    intro _ hne
    rcases hlow_lt with hbot | hlt
    · exact absurd hbot hne
    · have hne' : (V.lowerPart q).dimWithBot ≠ ⊥ := (hdecomp (V.lowerPart q) hlow_ana).2.2.2 hne
      rw [dimWithBot_eq_coe_dim_of_ne_bot hne'] at hlt
      have hlt_nat : (V.lowerPart q).dim < q := WithBot.coe_lt_coe.mp hlt
      omega
  have hlow_zero : q = 0 → V.lowerPart 0 = ⊥ := by
    rintro rfl
    have hFlt_empty : Flt = ∅ := by
      ext W
      simp only [Flt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hW hlt
      have hneW := hcomp_ne_bot W hW
      rw [dimWithBot_eq_coe_dim_of_ne_bot hneW] at hlt
      have : W.dim < 0 := WithBot.coe_lt_coe.mp hlt
      omega
    rw [hlow_eq, hFlt_empty, Finset.sup_empty]
  exact ⟨hsplit, hpure_pure, hlow_ana, hlow_lt, hlow_dim_le, hlow_zero⟩

/-- Derivation of `found:analytic-germs` (f) from finite irreducible decomposition (a) and
strict dimension drop on proper subgerms (b). -/
theorem partF_of_decomp_drop
    (hdecomp : ∀ V : SetGerm0 n, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite, V = hfin.toFinset.sup id)
    (hdrop : ∀ V A : SetGerm0 n, V.IsIrreducibleAnalyticGerm → A.IsAnalyticGerm →
      A < V → A.dimWithBot < V.dimWithBot)
    {X A C : SetGerm0 n} (hX : X.IsPureVarietyGerm 1) (_hA : A.IsAnalyticGerm) (hAX : A ≤ X)
    (hC : C ∈ A.irredComponents) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    C ∈ X.irredComponents := by
  obtain ⟨hfinX, hsupX⟩ := hdecomp X hX.1.1
  have hCX : C ≤ X := le_trans hC.2.1 hAX
  rw [hsupX] at hCX
  obtain ⟨W, hWX, hCW⟩ := irred_le_of_le_finset_sup hC.1 hfinX.toFinset id
    (fun W' hW' => (hfinX.mem_toFinset.mp hW').1.1) hCX
  have hWcomp : W ∈ X.irredComponents := hfinX.mem_toFinset.mp hWX
  have hWdim : W.dimWithBot = (1 : WithBot ℕ) := hX.2 W hWcomp
  by_cases hCW_eq : C = W
  · rwa [hCW_eq]
  · have hlt := hdrop W C hWcomp.1 hC.1.1 (lt_of_le_of_ne hCW hCW_eq)
    rw [hCdim, hWdim] at hlt
    exact False.elim (lt_irrefl _ hlt)

end IrredComponents

/-! ### 2. Linear forms and subspace codimension helpers -/

section LinearForms

variable {n : ℕ}

/-- Every `HoloGerm.ofLinear ℓ` vanishes at `0` and hence belongs to `maxIdeal n`. -/
theorem ofLinear_mem_maxIdeal (ℓ : Cn n →ₗ[ℂ] ℂ) : HoloGerm.ofLinear ℓ ∈ maxIdeal n := by
  rw [mem_maxIdeal_iff]
  change ℓ 0 = 0
  exact map_zero ℓ

/-- The common zero locus `{z : ℂⁿ | ∀ i : Fin s, ℓ i z = 0}` of `s` linear forms defines an
analytic germ at `0`. -/
theorem isAnalyticGerm_ker_linear {s : ℕ} (ℓ : Fin s → (Cn n →ₗ[ℂ] ℂ)) :
    (SetGerm.ofSet {z : Cn n | ∀ i : Fin s, ℓ i z = 0} : SetGerm0 n).IsAnalyticGerm := by
  refine ⟨Set.univ, {z : Cn n | ∀ i : Fin s, ℓ i z = 0}, Set.mem_univ 0, ?_, rfl⟩
  refine ⟨isOpen_univ, Set.subset_univ _, fun p _ => ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, Set.Subset.rfl, s, fun i z => ℓ i z,
    fun i => (ℓ i).toContinuousLinearMap.differentiable.differentiableOn, ?_⟩
  ext z
  simp

/-- A complex linear subspace `S ≤ ℂⁿ` of dimension `m` is the common zero locus of `n - m`
`ℂ`-linear forms on `ℂⁿ`. -/
theorem submodule_eq_iInf_ker_linear (S : Submodule ℂ (Cn n)) {m : ℕ}
    (hm : Module.finrank ℂ S = m) :
    ∃ ℓ : Fin (n - m) → (Cn n →ₗ[ℂ] ℂ),
      (S : Set (Cn n)) = {z : Cn n | ∀ i : Fin (n - m), ℓ i z = 0} := by
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hdim_cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  have hdim_ann : Module.finrank ℂ S.dualAnnihilator = n - m := by omega
  let b := Module.finBasisOfFinrankEq ℂ S.dualAnnihilator hdim_ann
  refine ⟨fun i => (b i : Module.Dual ℂ (Cn n)), ?_⟩
  ext z
  constructor
  · intro hz i
    exact (Submodule.mem_dualAnnihilator (b i)).mp (b i).2 z hz
  · intro hz
    change z ∈ S
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S z]
    intro φ hφ
    let φ_sub : S.dualAnnihilator := ⟨φ, hφ⟩
    have hcomb := b.sum_repr φ_sub
    have hval0 : φ = (∑ i : Fin (n - m), b.repr φ_sub i • b i : S.dualAnnihilator) :=
      congrArg Subtype.val hcomb.symm
    have hval : φ = ∑ i : Fin (n - m), b.repr φ_sub i • (b i : Module.Dual ℂ (Cn n)) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval0
    rw [hval]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [hz i, mul_zero]

/-- Derivation of the linear-forms intersection lower bound (`found:analytic-germs` (c), second
part) from finite irreducible decomposition (a) and the single-function principal-ideal bound (c). -/
theorem linearForms_inter_dim_ge_of_core
    (hdecomp : ∀ V : SetGerm0 n, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        ∀ W ∈ V.irredComponents, W.dimWithBot ≠ ⊥)
    (hkrull : ∀ (V : SetGerm0 n), V.IsAnalyticGerm → ∀ f ∈ maxIdeal n,
      ∀ C ∈ (V ⊓ f.zeroGerm).irredComponents, ∀ W ∈ V.irredComponents, C ≤ W →
        ((W.dim - 1 : ℕ) : WithBot ℕ) ≤ C.dimWithBot) :
    ∀ {q s : ℕ} {V : SetGerm0 n}, V.IsPureVarietyGerm q →
      ∀ (ℓ : Fin s → (Cn n →ₗ[ℂ] ℂ)),
        ∀ C ∈ (V ⊓ SetGerm.ofSet {z : Cn n | ∀ i : Fin s, ℓ i z = 0}).irredComponents,
          ((q - s : ℕ) : WithBot ℕ) ≤ C.dimWithBot := by
  intro q s V hV ℓ
  induction s with
  | zero =>
    have htop : (SetGerm.ofSet {z : Cn n | ∀ i : Fin 0, ℓ i z = 0} : SetGerm0 n) = ⊤ := by
      rw [← SetGerm.ofSet_univ]
      congr 1
      ext z
      simp
    rw [htop, inf_top_eq]
    intro C hC
    rw [hV.2 C hC, Nat.sub_zero]
  | succ s ih =>
    let ℓ' : Fin s → (Cn n →ₗ[ℂ] ℂ) := fun i => ℓ i.castSucc
    let Zs : SetGerm0 n := SetGerm.ofSet {z : Cn n | ∀ i : Fin s, ℓ' i z = 0}
    let V_prev : SetGerm0 n := V ⊓ Zs
    let g_last : HoloGerm n := HoloGerm.ofLinear (ℓ (Fin.last s))
    have hsplit_set : {z : Cn n | ∀ i : Fin (s + 1), ℓ i z = 0} =
        {z : Cn n | ∀ i : Fin s, ℓ' i z = 0} ∩ {z : Cn n | ℓ (Fin.last s) z = 0} := by
      ext z
      simp only [Set.mem_inter_iff, Fin.forall_fin_succ']
      rfl
    have hlast_eq : (SetGerm.ofSet {z : Cn n | ℓ (Fin.last s) z = 0} : SetGerm0 n) =
        g_last.zeroGerm := by
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff]
      have hev : g_last.repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ℓ (Fin.last s) z :=
        HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => ℓ (Fin.last s) z)
          isOpen_univ (Set.mem_univ 0)
          (ℓ (Fin.last s)).toContinuousLinearMap.differentiable.differentiableOn
      exact hev.mono fun z hz => propext (by simp [hz])
    have hV_prev_ana : V_prev.IsAnalyticGerm := hV.1.1.inf (isAnalyticGerm_ker_linear ℓ')
    have hV_curr_eq : V ⊓ SetGerm.ofSet {z : Cn n | ∀ i : Fin (s + 1), ℓ i z = 0} =
        V_prev ⊓ g_last.zeroGerm := by
      rw [hsplit_set, SetGerm.ofSet_inter, ← hlast_eq, inf_assoc]
    rw [hV_curr_eq]
    intro C hC
    obtain ⟨hfin_prev, hsup_prev, hne_prev⟩ := hdecomp V_prev hV_prev_ana
    have hC_le_prev : C ≤ V_prev := le_trans hC.2.1 inf_le_left
    rw [hsup_prev] at hC_le_prev
    obtain ⟨W, hWmem, hCW⟩ := irred_le_of_le_finset_sup hC.1 hfin_prev.toFinset id
      (fun W' hW' => (hfin_prev.mem_toFinset.mp hW').1.1) hC_le_prev
    have hWcomp : W ∈ V_prev.irredComponents := hfin_prev.mem_toFinset.mp hWmem
    have hk := hkrull V_prev hV_prev_ana g_last (ofLinear_mem_maxIdeal _) C hC W hWcomp hCW
    have hW_ge := ih ℓ' W hWcomp
    have hW_ne : W.dimWithBot ≠ ⊥ := hne_prev W hWcomp
    rw [dimWithBot_eq_coe_dim_of_ne_bot hW_ne] at hW_ge
    have hW_nat : q - s ≤ W.dim := WithBot.coe_le_coe.mp hW_ge
    have hsub_nat : q - (s + 1) ≤ W.dim - 1 := by omega
    have hsub_le : ((q - (s + 1) : ℕ) : WithBot ℕ) ≤ ((W.dim - 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr hsub_nat
    exact le_trans hsub_le hk

/-- Subspace version of `found:analytic-germs` (c): for a pure `q`-dimensional analytic germ `V`
and a complex subspace `S ≤ ℂⁿ` of dimension `m`, every irreducible component `C` of `V ⊓ S` has
dimension `≥ q - (n - m)`. -/
theorem subspace_inter_dim_ge_of_core
    (hdecomp : ∀ V : SetGerm0 n, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        ∀ W ∈ V.irredComponents, W.dimWithBot ≠ ⊥)
    (hkrull : ∀ (V : SetGerm0 n), V.IsAnalyticGerm → ∀ f ∈ maxIdeal n,
      ∀ C ∈ (V ⊓ f.zeroGerm).irredComponents, ∀ W ∈ V.irredComponents, C ≤ W →
        ((W.dim - 1 : ℕ) : WithBot ℕ) ≤ C.dimWithBot)
    {q m : ℕ} {V : SetGerm0 n} (hV : V.IsPureVarietyGerm q)
    (S : Submodule ℂ (Cn n)) (hm : Module.finrank ℂ S = m) :
    ∀ C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents,
      ((q - (n - m) : ℕ) : WithBot ℕ) ≤ C.dimWithBot := by
  obtain ⟨ℓ, hS_eq⟩ := submodule_eq_iInf_ker_linear S hm
  rw [hS_eq]
  exact linearForms_inter_dim_ge_of_core hdecomp hkrull hV ℓ

/-- Dimension lower bound for a `k`-dimensional analytic germ `V` (not necessarily pure)
intersected with a subspace `S ≤ ℂⁿ` of dimension `l` (directly serving `c87:aux:W6-monotone`
Step 5). -/
theorem variety_subspace_inter_dim_ge_of_core
    (hdecomp : ∀ V : SetGerm0 n, V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot ∧
        (V ≠ ⊥ → V.dimWithBot ≠ ⊥))
    (hdrop : ∀ V A : SetGerm0 n, V.IsIrreducibleAnalyticGerm → A.IsAnalyticGerm →
      A < V → A.dimWithBot < V.dimWithBot)
    (hkrull : ∀ (V : SetGerm0 n), V.IsAnalyticGerm → ∀ f ∈ maxIdeal n,
      ∀ C ∈ (V ⊓ f.zeroGerm).irredComponents, ∀ W ∈ V.irredComponents, C ≤ W →
        ((W.dim - 1 : ℕ) : WithBot ℕ) ≤ C.dimWithBot)
    {k l : ℕ} {V : SetGerm0 n} (hV : V.IsVarietyGerm k)
    (S : Submodule ℂ (Cn n)) (hl : Module.finrank ℂ S = l) :
    ((k - (n - l) : ℕ) : WithBot ℕ) ≤ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).dimWithBot := by
  classical
  have hsplit := purePart_lowerPart_of_decomp hdecomp hdrop hV.1 hV.2
  have hpure : (V.purePart k).IsPureVarietyGerm k := hsplit.2.1
  have hpure_le : V.purePart k ≤ V := by
    have hsup_le : V.purePart k ≤ V.purePart k ⊔ V.lowerPart k := le_sup_left
    rwa [← hsplit.1] at hsup_le
  have hS_ana : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n).IsAnalyticGerm :=
    SetGerm.isAnalyticGerm_submodule S
  let VqS : SetGerm0 n := V.purePart k ⊓ SetGerm.ofSet (S : Set (Cn n))
  have hVqS_ana : VqS.IsAnalyticGerm := hpure.1.1.inf hS_ana
  have hVqS_ne : VqS ≠ ⊥ := by
    intro hbot
    have hpure_sing := mem_base_ofSet_singleton_le hpure.1.1 hpure.1.ne_bot
    have hS_sing := mem_base_ofSet_singleton_le hS_ana (by
      intro hs0
      have hm : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n).MemBase := S.zero_mem
      rw [hs0] at hm
      exact hm)
    have hsing_le : SetGerm.ofSet {(0 : Cn n)} ≤ VqS := le_inf hpure_sing hS_sing
    rw [hbot, le_bot_iff] at hsing_le
    have hm : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).MemBase := Set.mem_singleton 0
    rw [hsing_le] at hm
    exact hm
  obtain ⟨hfin, hsup, _, _⟩ := hdecomp VqS hVqS_ana
  have hF_ne : hfin.toFinset.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.sup_empty] at hsup
    exact hVqS_ne hsup
  obtain ⟨C, hCmem⟩ := hF_ne
  have hCcomp : C ∈ VqS.irredComponents := hfin.mem_toFinset.mp hCmem
  have hdecomp_short : ∀ X : SetGerm0 n, X.IsAnalyticGerm →
      ∃ hf : X.irredComponents.Finite,
        X = hf.toFinset.sup id ∧ ∀ W ∈ X.irredComponents, W.dimWithBot ≠ ⊥ := by
    intro X hX
    obtain ⟨hf, hs, _, _⟩ := hdecomp X hX
    exact ⟨hf, hs, fun W hW => (hdecomp W hW.1.1).2.2.2 hW.1.2.1⟩
  have hC_ge := subspace_inter_dim_ge_of_core hdecomp_short hkrull hpure S hl C hCcomp
  have hdecomp_mid : ∀ X : SetGerm0 n, X.IsAnalyticGerm →
      ∃ hf : X.irredComponents.Finite,
        X = hf.toFinset.sup id ∧ X.dimWithBot = hf.toFinset.sup SetGerm.dimWithBot := by
    intro X hX
    obtain ⟨hf, hs, hd, _⟩ := hdecomp X hX
    exact ⟨hf, hs, hd⟩
  have hC_le : C.dimWithBot ≤ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).dimWithBot :=
    dimWithBot_le_of_le_of_decomp_drop hdecomp_mid hdrop hCcomp.1.1 (hV.1.inf hS_ana)
      (le_trans hCcomp.2.1 (inf_le_inf_right _ hpure_le))
  exact le_trans hC_ge hC_le

end LinearForms

/-! ### 3. Maximal-dimension completeness (`found:analytic-germs` (d)) -/

section MaximalDimension

/-- Arbitrary-basepoint version of `found:analytic-germs` (d): any `n`-dimensional analytic germ
at `z₀ ∈ ℂⁿ` equals `(ℂⁿ, z₀)` (`⊤`). -/
theorem eq_top_of_isAnalyticGerm_dimWithBot_eq_ambient {n : ℕ} {z₀ : Cn n} {V : SetGerm n z₀}
    (hV : V.IsAnalyticGerm) (hdim : V.dimWithBot = (n : WithBot ℕ)) : V = ⊤ := by
  have hvar : V.subBase.IsVarietyGerm n :=
    (SetGerm.isVarietyGerm_subBase_iff V).mpr ⟨hV, hdim⟩
  have htop : V.subBase = ⊤ := (SetGerm.isVarietyGerm_self_iff_eq_top V.subBase).mp hvar
  calc
    V = SetGerm.addBase z₀ V.subBase := (SetGerm.addBase_subBase V).symm
    _ = SetGerm.addBase z₀ ⊤ := by rw [htop]
    _ = ⊤ := by
      change SetGerm.addBase z₀ (SetGerm.ofSet Set.univ) = SetGerm.ofSet Set.univ
      rw [SetGerm.addBase_ofSet]
      rfl

end MaximalDimension

/-! ### 4. Biholomorphism-germ invariance and `Z × {0}` stabilization (`found:analytic-germs` (e)) -/

section InvarianceAndProduct

/-- Pullback of a set germ at `z₁ ∈ ℂⁿ` along a map `Ψ : ℂⁿ → ℂⁿ` continuous at `z₂` with
`Ψ z₂ = z₁`. -/
def comapGerm {n : ℕ} {z₁ z₂ : Cn n} (Ψ : Cn n → Cn n) (hΨ_cont : ContinuousAt Ψ z₂)
    (hΨ_pt : Ψ z₂ = z₁) (V : SetGerm n z₁) : SetGerm n z₂ :=
  Quotient.liftOn' V (fun X => SetGerm.ofSet (Ψ ⁻¹' X)) fun X₁ X₂ h => by
    rw [SetGerm.ofSet_eq_iff]
    have ht : Filter.Tendsto Ψ (𝓝 z₂) (𝓝 z₁) := hΨ_pt ▸ hΨ_cont.tendsto
    exact ht.eventually h

@[simp] theorem comapGerm_ofSet {n : ℕ} {z₁ z₂ : Cn n} (Ψ : Cn n → Cn n)
    (hΨ_cont : ContinuousAt Ψ z₂) (hΨ_pt : Ψ z₂ = z₁) (X : Set (Cn n)) :
    comapGerm Ψ hΨ_cont hΨ_pt (SetGerm.ofSet X) = SetGerm.ofSet (Ψ ⁻¹' X) := rfl

theorem comapGerm_bot {n : ℕ} {z₁ z₂ : Cn n} (Ψ : Cn n → Cn n) (hΨ_cont : ContinuousAt Ψ z₂)
    (hΨ_pt : Ψ z₂ = z₁) : comapGerm Ψ hΨ_cont hΨ_pt ⊥ = ⊥ := rfl

theorem comapGerm_sup {n : ℕ} {z₁ z₂ : Cn n} (Ψ : Cn n → Cn n) (hΨ_cont : ContinuousAt Ψ z₂)
    (hΨ_pt : Ψ z₂ = z₁) (V₁ V₂ : SetGerm n z₁) :
    comapGerm Ψ hΨ_cont hΨ_pt (V₁ ⊔ V₂) =
      comapGerm Ψ hΨ_cont hΨ_pt V₁ ⊔ comapGerm Ψ hΨ_cont hΨ_pt V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (Ψ ⁻¹' (X₁ ∪ X₂)) = SetGerm.ofSet (Ψ ⁻¹' X₁ ∪ Ψ ⁻¹' X₂)
      rfl

/-- Local biholomorphism data `(Φ, Ψ)` between open neighbourhoods `(U₁, z₁)` and `(U₂, z₂)`
in `ℂⁿ`. -/
structure IsLocalBiholo (n : ℕ) (U₁ U₂ : Set (Cn n)) (z₁ z₂ : Cn n)
    (Φ Ψ : Cn n → Cn n) : Prop where
  isOpen_left : IsOpen U₁
  isOpen_right : IsOpen U₂
  mem_left : z₁ ∈ U₁
  mem_right : z₂ ∈ U₂
  holo_fwd : DifferentiableOn ℂ Φ U₁
  holo_bwd : DifferentiableOn ℂ Ψ U₂
  map_pt : Φ z₁ = z₂
  inv_pt : Ψ z₂ = z₁
  left_inv : (Ψ ∘ Φ) =ᶠ[𝓝 z₁] id
  right_inv : (Φ ∘ Ψ) =ᶠ[𝓝 z₂] id

namespace IsLocalBiholo

variable {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n}

theorem symm (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) :
    IsLocalBiholo n U₂ U₁ z₂ z₁ Ψ Φ where
  isOpen_left := h.isOpen_right
  isOpen_right := h.isOpen_left
  mem_left := h.mem_right
  mem_right := h.mem_left
  holo_fwd := h.holo_bwd
  holo_bwd := h.holo_fwd
  map_pt := h.inv_pt
  inv_pt := h.map_pt
  left_inv := h.right_inv
  right_inv := h.left_inv

theorem continuousAt_fwd (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) : ContinuousAt Φ z₁ :=
  h.holo_fwd.continuousOn.continuousAt (h.isOpen_left.mem_nhds h.mem_left)

theorem continuousAt_bwd (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) : ContinuousAt Ψ z₂ :=
  h.holo_bwd.continuousOn.continuousAt (h.isOpen_right.mem_nhds h.mem_right)

theorem comapGerm_symm_comp (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    comapGerm Φ h.continuousAt_fwd h.map_pt (comapGerm Ψ h.continuousAt_bwd h.inv_pt V) = V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (Φ ⁻¹' (Ψ ⁻¹' X)) = SetGerm.ofSet X
    rw [SetGerm.ofSet_eq_iff]
    refine h.left_inv.mono fun z hz => ?_
    change (Ψ (Φ z) ∈ X) = (z ∈ X)
    have hzz : Ψ (Φ z) = z := hz
    rw [hzz]

theorem comapGerm_injective (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) :
    Function.Injective (comapGerm Ψ h.continuousAt_bwd h.inv_pt) := by
  intro V₁ V₂ hV
  have h' := congrArg (comapGerm Φ h.continuousAt_fwd h.map_pt) hV
  rwa [h.comapGerm_symm_comp, h.comapGerm_symm_comp] at h'

/-- On any sufficiently small open neighbourhood `N₁` of `z₁` where `Ψ ∘ Φ = id`, the pullback
germ `comapGerm Ψ V` coincides with the germ of the direct image `Φ '' (X ∩ N₁)`. -/
theorem comapGerm_eq_ofSet_image (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ)
    {N₁ : Set (Cn n)} (hN₁o : IsOpen N₁) (hz₁ : z₁ ∈ N₁) (hN₁_inv : ∀ z ∈ N₁, Ψ (Φ z) = z)
    (X : Set (Cn n)) :
    comapGerm Ψ h.continuousAt_bwd h.inv_pt (SetGerm.ofSet X) =
      SetGerm.ofSet (Φ '' (X ∩ N₁)) := by
  rw [comapGerm_ofSet, SetGerm.ofSet_eq_iff]
  have ht : Filter.Tendsto Ψ (𝓝 z₂) (𝓝 z₁) := h.inv_pt ▸ h.continuousAt_bwd.tendsto
  have h1 : ∀ᶠ w in 𝓝 z₂, Ψ w ∈ N₁ := ht (hN₁o.mem_nhds hz₁)
  refine (h1.and h.right_inv).mono fun w ⟨hwN, hw_inv⟩ => propext ?_
  have hw_eq : Φ (Ψ w) = w := hw_inv
  constructor
  · intro hwX
    exact ⟨Ψ w, ⟨hwX, hwN⟩, hw_eq⟩
  · rintro ⟨z, ⟨hzX, hzN⟩, rfl⟩
    change Ψ (Φ z) ∈ X
    rwa [hN₁_inv z hzN]

end IsLocalBiholo

/-- Local biholomorphisms preserve `IsAnalyticGerm`. -/
theorem isAnalyticGerm_comapGerm {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n}
    (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) {V : SetGerm n z₁} (hV : V.IsAnalyticGerm) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).IsAnalyticGerm := by
  obtain ⟨U, X, hz₁U, ha, rfl⟩ := hV
  let U' : Set (Cn n) := U₂ ∩ Ψ ⁻¹' U
  let X' : Set (Cn n) := {w ∈ U' | Ψ w ∈ X}
  have hU'o : IsOpen U' := h.holo_bwd.continuousOn.isOpen_inter_preimage h.isOpen_right ha.1
  have hz₂U' : z₂ ∈ U' := ⟨h.mem_right, by simpa [h.inv_pt] using hz₁U⟩
  refine ⟨U', X', hz₂U', ⟨hU'o, fun _ hw => hw.1, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨W, hWo, hpW, _, k, f, hf, hXW⟩ := ha.2.2 (Ψ p) hp.2
    let W' : Set (Cn n) := U' ∩ Ψ ⁻¹' W
    have hΨ_cont_U' : ContinuousOn Ψ U' := h.holo_bwd.continuousOn.mono Set.inter_subset_left
    have hW'o : IsOpen W' := hΨ_cont_U'.isOpen_inter_preimage hU'o hWo
    refine ⟨W', hW'o, ⟨hp, hpW⟩, Set.inter_subset_left, k, fun i w => f i (Ψ w),
      fun i => (hf i).comp (h.holo_bwd.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun _ hw => hw.2), ?_⟩
    ext w
    change (w ∈ X' ∧ w ∈ W') ↔ w ∈ W' ∧ ∀ i, f i (Ψ w) = 0
    constructor
    · rintro ⟨hwX', hwW'⟩
      have hΨw_in : Ψ w ∈ X ∩ W := ⟨hwX'.2, hwW'.2⟩
      rw [hXW] at hΨw_in
      exact ⟨hwW', hΨw_in.2⟩
    · rintro ⟨hwW', hzero⟩
      have hΨw_in : Ψ w ∈ {z ∈ W | ∀ i, f i z = 0} := ⟨hwW'.2, hzero⟩
      rw [← hXW] at hΨw_in
      exact ⟨⟨hwW'.1, hΨw_in.1⟩, hwW'⟩
  · rw [comapGerm_ofSet, SetGerm.ofSet_eq_iff]
    refine Filter.eventually_of_mem (hU'o.mem_nhds hz₂U') fun w hw => propext ?_
    simp [X', hw]

@[simp] theorem isAnalyticGerm_comapGerm_iff {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).IsAnalyticGerm ↔ V.IsAnalyticGerm := by
  constructor
  · intro hV'
    have hsym := isAnalyticGerm_comapGerm h.symm hV'
    rwa [h.comapGerm_symm_comp] at hsym
  · exact isAnalyticGerm_comapGerm h

/-- Local biholomorphisms preserve `HasDimNear d`. -/
theorem hasDimNear_comapGerm {n d : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n}
    (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) {V : SetGerm n z₁} (hV : V.HasDimNear d) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).HasDimNear d := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change (SetGerm.ofSet X : SetGerm n z₁).HasDimNear d at hV
    change (comapGerm Ψ h.continuousAt_bwd h.inv_pt (SetGerm.ofSet X)).HasDimNear d
    rw [comapGerm_ofSet, SetGerm.hasDimNear_ofSet]
    rw [SetGerm.hasDimNear_ofSet] at hV
    intro U_tgt hU_tgt hz₂U
    obtain ⟨M₁, hM₁_mem, hM₁_eq⟩ := Filter.eventually_iff_exists_mem.mp h.left_inv
    obtain ⟨N₁, hN₁_sub, hN₁o, hz₁N₁⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (h.isOpen_left.mem_nhds h.mem_left) hM₁_mem)
    obtain ⟨M₂, hM₂_mem, hM₂_eq⟩ := Filter.eventually_iff_exists_mem.mp h.right_inv
    obtain ⟨N₂, hN₂_sub, hN₂o, hz₂N₂⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem
        ((h.isOpen_right.inter hU_tgt).mem_nhds ⟨h.mem_right, hz₂U⟩) hM₂_mem)
    have hN₁_U₁ : N₁ ⊆ U₁ := fun z hz => (hN₁_sub hz).1
    have hN₁_inv : ∀ z ∈ N₁, Ψ (Φ z) = z := fun z hz => hM₁_eq z (hN₁_sub hz).2
    have hN₂_U₂ : N₂ ⊆ U₂ := fun w hw => (hN₂_sub hw).1.1
    have hN₂_tgt : N₂ ⊆ U_tgt := fun w hw => (hN₂_sub hw).1.2
    have hN₂_inv : ∀ w ∈ N₂, Φ (Ψ w) = w := fun w hw => hM₂_eq w (hN₂_sub hw).2
    let G₁ : Set (Cn n) := N₁ ∩ Φ ⁻¹' N₂
    have hΦ_cont_N₁ : ContinuousOn Φ N₁ := h.holo_fwd.continuousOn.mono hN₁_U₁
    have hG₁o : IsOpen G₁ := hΦ_cont_N₁.isOpen_inter_preimage hN₁o hN₂o
    have hz₁G₁ : z₁ ∈ G₁ := ⟨hz₁N₁, by simpa [h.map_pt] using hz₂N₂⟩
    obtain ⟨p₁, ⟨hp₁X, hp₁G₁⟩, _, W, O, φ, ψ, hWo, hp₁W, hOo, hφ, hψ, himg, hleft⟩ :=
      hV G₁ hG₁o hz₁G₁
    let p₂ : Cn n := Φ p₁
    have hp₂N₂ : p₂ ∈ N₂ := hp₁G₁.2
    have hΨp₂ : Ψ p₂ = p₁ := hN₁_inv p₁ hp₁G₁.1
    let W₂ : Set (Cn n) := N₂ ∩ Ψ ⁻¹' (W ∩ G₁)
    have hΨ_cont_N₂ : ContinuousOn Ψ N₂ := h.holo_bwd.continuousOn.mono hN₂_U₂
    have hW₂o : IsOpen W₂ := hΨ_cont_N₂.isOpen_inter_preimage hN₂o (hWo.inter hG₁o)
    have hp₂W₂ : p₂ ∈ W₂ := ⟨hp₂N₂, by simpa [hΨp₂] using hp₁W, by simpa [hΨp₂] using hp₁G₁⟩
    let O₂ : Set (Cn d) := {u ∈ O | φ u ∈ G₁}
    have hO₂o : IsOpen O₂ := hφ.continuousOn.isOpen_inter_preimage hOo hG₁o
    refine ⟨p₂, ⟨by simpa [hΨp₂] using hp₁X, hN₂_tgt hp₂N₂⟩,
      by simpa [hΨp₂] using hp₁X, W₂, O₂, fun u => Φ (φ u), fun w => ψ (Ψ w),
      hW₂o, hp₂W₂, hO₂o, ?_, ?_, ?_, ?_⟩
    · exact (h.holo_fwd.comp (hφ.mono fun _ hu => hu.1))
        fun u hu => hN₁_U₁ hu.2.1
    · exact (hψ.comp (h.holo_bwd.mono (Set.inter_subset_left.trans hN₂_U₂)))
        (fun w hw => hw.2.1)
    · ext w
      constructor
      · rintro ⟨u, ⟨huO, huG₁⟩, rfl⟩
        have hφW : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
        have hΨΦ : Ψ (Φ (φ u)) = φ u := hN₁_inv (φ u) huG₁.1
        refine ⟨by simpa [hΨΦ] using hφW.1, huG₁.2, ?_, ?_⟩
        · simpa [hΨΦ] using hφW.2
        · simpa [hΨΦ] using huG₁
      · rintro ⟨hwX, hwN₂, hwW, hwG₁⟩
        have hΨw_mem : Ψ w ∈ X ∩ W := ⟨hwX, hwW⟩
        rw [← himg] at hΨw_mem
        obtain ⟨u, huO, hu_eq⟩ := hΨw_mem
        have huG₁ : φ u ∈ G₁ := by rwa [hu_eq]
        refine ⟨u, ⟨huO, huG₁⟩, ?_⟩
        dsimp only
        rw [hu_eq, hN₂_inv w hwN₂]
    · intro u ⟨huO, huG₁⟩
      have hΨΦ : Ψ (Φ (φ u)) = φ u := hN₁_inv (φ u) huG₁.1
      dsimp only
      rw [hΨΦ]
      exact hleft u huO

@[simp] theorem hasDimNear_comapGerm_iff {n d : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).HasDimNear d ↔ V.HasDimNear d := by
  constructor
  · intro hV'
    have hsym := hasDimNear_comapGerm h.symm hV'
    rwa [h.comapGerm_symm_comp] at hsym
  · exact hasDimNear_comapGerm h

@[simp] theorem dimWithBot_comapGerm {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).dimWithBot = V.dimWithBot := by
  simp [SetGerm.dimWithBot, hasDimNear_comapGerm_iff h V]

@[simp] theorem dim_comapGerm {n : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).dim = V.dim := by
  simp [SetGerm.dim, hasDimNear_comapGerm_iff h V]

@[simp] theorem isVarietyGerm_comapGerm_iff {n q : ℕ} {U₁ U₂ : Set (Cn n)} {z₁ z₂ : Cn n}
    {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ) (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).IsVarietyGerm q ↔ V.IsVarietyGerm q := by
  simp [SetGerm.IsVarietyGerm, isAnalyticGerm_comapGerm_iff h, dimWithBot_comapGerm h]

@[simp] theorem isIrreducibleAnalyticGerm_comapGerm_iff {n : ℕ} {U₁ U₂ : Set (Cn n)}
    {z₁ z₂ : Cn n} {Φ Ψ : Cn n → Cn n} (h : IsLocalBiholo n U₁ U₂ z₁ z₂ Φ Ψ)
    (V : SetGerm n z₁) :
    (comapGerm Ψ h.continuousAt_bwd h.inv_pt V).IsIrreducibleAnalyticGerm ↔
      V.IsIrreducibleAnalyticGerm := by
  constructor
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨(isAnalyticGerm_comapGerm_iff h V).mp hana, fun h0 => hne (by simp [h0, comapGerm_bot]), ?_⟩
    intro V₁ V₂ hV₁ hV₂ hunion
    have hunion' : comapGerm Ψ h.continuousAt_bwd h.inv_pt V =
        comapGerm Ψ h.continuousAt_bwd h.inv_pt V₁ ⊔
        comapGerm Ψ h.continuousAt_bwd h.inv_pt V₂ := by
      rw [← comapGerm_sup, hunion]
    rcases hirr _ _ (isAnalyticGerm_comapGerm h hV₁) (isAnalyticGerm_comapGerm h hV₂)
      hunion' with h1 | h2
    · exact Or.inl (h.comapGerm_injective h1)
    · exact Or.inr (h.comapGerm_injective h2)
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨isAnalyticGerm_comapGerm h hana, ?_, ?_⟩
    · intro h0
      exact hne (h.comapGerm_injective (by simpa [comapGerm_bot] using h0))
    · intro W₁ W₂ hW₁ hW₂ hunion
      have hsym_union : V =
          comapGerm Φ h.continuousAt_fwd h.map_pt W₁ ⊔
          comapGerm Φ h.continuousAt_fwd h.map_pt W₂ := by
        rw [← h.comapGerm_symm_comp V, hunion, comapGerm_sup]
      rcases hirr _ _ (isAnalyticGerm_comapGerm h.symm hW₁)
        (isAnalyticGerm_comapGerm h.symm hW₂) hsym_union with h1 | h2
      · left
        have hcomp := congrArg (comapGerm Ψ h.continuousAt_bwd h.inv_pt) h1
        rw [h.symm.comapGerm_symm_comp] at hcomp
        exact hcomp
      · right
        have hcomp := congrArg (comapGerm Ψ h.continuousAt_bwd h.inv_pt) h2
        rw [h.symm.comapGerm_symm_comp] at hcomp
        exact hcomp

/-- Every injective `ℂ`-linear map `ι : ℂ^k →L[ℂ] ℂⁿ` admits a continuous `ℂ`-linear left
inverse `π : ℂⁿ →L[ℂ] ℂ^k`. -/
theorem exists_leftInv_clm_of_injective {k n : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) :
    ∃ π : Cn n →L[ℂ] Cn k, ∀ z : Cn k, π (ι z) = z := by
  obtain ⟨C, hc⟩ := (LinearMap.range ι.toLinearMap).exists_isCompl
  let proj : Cn n →ₗ[ℂ] LinearMap.range ι.toLinearMap :=
    Submodule.projectionOnto (LinearMap.range ι.toLinearMap) C hc
  let e : Cn k ≃ₗ[ℂ] LinearMap.range ι.toLinearMap := LinearEquiv.ofInjective ι.toLinearMap hι
  let π : Cn n →L[ℂ] Cn k := (e.symm.toLinearMap.comp proj).toContinuousLinearMap
  refine ⟨π, fun z => ?_⟩
  change e.symm (proj (ι z)) = z
  have hmem : ι z ∈ LinearMap.range ι.toLinearMap := ⟨z, rfl⟩
  have hproj : proj (ι z) = ⟨ι z, hmem⟩ :=
    Submodule.projectionOnto_apply_left hc ⟨ι z, hmem⟩
  rw [hproj]
  exact e.symm_apply_apply z

/-- Pushforward of a set germ `Z : SetGerm k z₀` along an injective continuous `ℂ`-linear
embedding `ι : ℂ^k →L[ℂ] ℂⁿ`. -/
noncomputable def mapLinearEmbed {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) (hι : Function.Injective ι)
    {z₀ : Cn k} (Z : SetGerm k z₀) : SetGerm n (ι z₀) :=
  Quotient.liftOn' Z (fun X => SetGerm.ofSet (ι '' X)) fun X₁ X₂ h => by
    obtain ⟨π, hπ⟩ := exists_leftInv_clm_of_injective ι hι
    have heq₁ : (ι '' X₁ : Set (Cn n)) = {w : Cn n | π w ∈ X₁ ∧ w = ι (π w)} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa [hπ] using hx, by simp [hπ]⟩
      · rintro ⟨hx, hw⟩; exact ⟨π w, hx, hw.symm⟩
    have heq₂ : (ι '' X₂ : Set (Cn n)) = {w : Cn n | π w ∈ X₂ ∧ w = ι (π w)} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa [hπ] using hx, by simp [hπ]⟩
      · rintro ⟨hx, hw⟩; exact ⟨π w, hx, hw.symm⟩
    rw [heq₁, heq₂, SetGerm.ofSet_eq_iff]
    have ht : Filter.Tendsto π (𝓝 (ι z₀)) (𝓝 z₀) := by
      simpa [hπ z₀] using π.continuous.continuousAt (x := ι z₀) |>.tendsto
    exact (ht.eventually h).mono fun w hw => propext (and_congr_left fun _ => Eq.to_iff hw)

@[simp] theorem mapLinearEmbed_ofSet {k n : ℕ} (ι : Cn k →L[ℂ] Cn n) (hι : Function.Injective ι)
    {z₀ : Cn k} (X : Set (Cn k)) :
    mapLinearEmbed ι hι (SetGerm.ofSet X : SetGerm k z₀) = SetGerm.ofSet (ι '' X) := rfl

/-- Linear embeddings preserve `IsAnalyticGerm` in both directions. -/
@[simp] theorem isAnalyticGerm_mapLinearEmbed_iff {k n : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) {z₀ : Cn k} (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).IsAnalyticGerm ↔ Z.IsAnalyticGerm := by
  induction Z using Quotient.inductionOn' with
  | h X =>
    change (mapLinearEmbed ι hι (SetGerm.ofSet X : SetGerm k z₀)).IsAnalyticGerm ↔
      (SetGerm.ofSet X : SetGerm k z₀).IsAnalyticGerm
    rw [mapLinearEmbed_ofSet]
    constructor
    · rintro ⟨U', Y', hzU', ha', heq⟩
      let U : Set (Cn k) := ι ⁻¹' U'
      have hUo : IsOpen U := ha'.1.preimage ι.continuous
      have hz₀U : z₀ ∈ U := by simpa [U] using hzU'
      obtain ⟨N, hNo, hz₀N, hNeq⟩ := SetGerm.ofSet_eq_iff_nhd.mp heq
      let U₁ : Set (Cn k) := U ∩ ι ⁻¹' N
      have hU₁o : IsOpen U₁ := hUo.inter (hNo.preimage ι.continuous)
      have hz₀U₁ : z₀ ∈ U₁ := ⟨hz₀U, hz₀N⟩
      let X₁ : Set (Cn k) := X ∩ U₁
      have hX₁_eq : (SetGerm.ofSet X₁ : SetGerm k z₀) = SetGerm.ofSet X := by
        rw [SetGerm.ofSet_eq_iff_nhd]
        exact ⟨U₁, hU₁o, hz₀U₁, by ext z; simp [X₁]⟩
      rw [← hX₁_eq]
      refine ⟨U₁, X₁, hz₀U₁, ⟨hU₁o, Set.inter_subset_right, fun p hp => ?_⟩, rfl⟩
      obtain ⟨W', hW'o, hpW', _, m, f, hf, hYW'⟩ := ha'.2.2 (ι p) hp.1
      refine ⟨U₁ ∩ ι ⁻¹' W', hU₁o.inter (hW'o.preimage ι.continuous), ⟨hp, hpW'⟩,
        Set.inter_subset_left, m, fun i z => f i (ι z),
        fun i => (hf i).comp ι.differentiable.differentiableOn (fun _ hz => hz.2), ?_⟩
      ext z
      constructor
      · rintro ⟨⟨hzX, hzU₁⟩, _, hzW'⟩
        have hιz_in : ι z ∈ (ι '' X) ∩ N := ⟨⟨z, hzX, rfl⟩, hzU₁.2⟩
        rw [← hNeq] at hιz_in
        have hιz_YW : ι z ∈ Y' ∩ W' := ⟨hιz_in.1, hzW'⟩
        rw [hYW'] at hιz_YW
        exact ⟨⟨hzU₁, hzW'⟩, hιz_YW.2⟩
      · rintro ⟨⟨hzU₁, hzW'⟩, hzero⟩
        have hιz_in : ι z ∈ Y' ∩ N := by
          have : ι z ∈ {w ∈ W' | ∀ i, f i w = 0} := ⟨hzW', hzero⟩
          rw [← hYW'] at this
          exact ⟨this.1, hzU₁.2⟩
        rw [hNeq] at hιz_in
        obtain ⟨x, hxX, hx_eq⟩ := hιz_in.1
        exact ⟨⟨hι hx_eq ▸ hxX, hzU₁⟩, hzU₁, hzW'⟩
    · rintro ⟨U, Y, hz₀U, ha, heq⟩
      obtain ⟨π, hπ⟩ := exists_leftInv_clm_of_injective ι hι
      obtain ⟨N, hNo, hz₀N, hNeq⟩ := SetGerm.ofSet_eq_iff_nhd.mp heq
      let U₁ : Set (Cn k) := U ∩ N
      have hU₁o : IsOpen U₁ := ha.1.inter hNo
      have hz₀U₁ : z₀ ∈ U₁ := ⟨hz₀U, hz₀N⟩
      let U' : Set (Cn n) := π ⁻¹' U₁
      let Y' : Set (Cn n) := {w ∈ U' | π w ∈ X ∧ w = ι (π w)}
      have hU'o : IsOpen U' := hU₁o.preimage π.continuous
      have hιz₀U' : ι z₀ ∈ U' := by simpa [U', hπ] using hz₀U₁
      have hgerm_eq : (SetGerm.ofSet Y' : SetGerm n (ι z₀)) = SetGerm.ofSet (ι '' X) := by
        rw [SetGerm.ofSet_eq_iff_nhd]
        refine ⟨U', hU'o, hιz₀U', ?_⟩
        ext w
        constructor
        · rintro ⟨⟨hwU', hwX, hw_eq⟩, _⟩
          exact ⟨⟨π w, hwX, hw_eq.symm⟩, hwU'⟩
        · rintro ⟨⟨x, hxX, rfl⟩, hxU'⟩
          refine ⟨⟨hxU', by simpa [hπ] using hxX, by simp [hπ]⟩, hxU'⟩
      rw [← hgerm_eq]
      refine ⟨U', Y', hιz₀U', ⟨hU'o, fun _ hw => hw.1, fun p hp => ?_⟩, rfl⟩
      have hπpU : π p ∈ U := hp.1
      obtain ⟨W, hWo, hπpW, _, m, f, hf, hYW⟩ := ha.2.2 (π p) hπpU
      let W' : Set (Cn n) := U' ∩ π ⁻¹' W
      have hW'o : IsOpen W' := hU'o.inter (hWo.preimage π.continuous)
      refine ⟨W', hW'o, ⟨hp, hπpW⟩, Set.inter_subset_left, m + n,
        Fin.addCases (fun i w => f i (π w)) (fun j w => (w - ι (π w)) j), ?_, ?_⟩
      · intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp only [Fin.addCases_left]
          exact (hf i).comp π.differentiable.differentiableOn (fun _ hw => hw.2)
        · simp only [Fin.addCases_right]
          exact ((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp
            (differentiable_id.sub (ι.differentiable.comp π.differentiable))).differentiableOn
      · ext w
        constructor
        · rintro ⟨⟨hwU', hwX, hw_eq⟩, _, hwW⟩
          refine ⟨⟨hwU', hwW⟩, Fin.addCases (fun i => ?_) (fun j => ?_)⟩
          · simp only [Fin.addCases_left]
            have hπw_in : π w ∈ X ∩ N := ⟨hwX, hwU'.2⟩
            rw [← hNeq] at hπw_in
            have hπw_YW : π w ∈ Y ∩ W := ⟨hπw_in.1, hwW⟩
            rw [hYW] at hπw_YW
            exact hπw_YW.2 i
          · simp only [Fin.addCases_right, ← hw_eq, sub_self]
            rfl
        · rintro ⟨⟨hwU', hwW⟩, hzero⟩
          have hw_eq : w = ι (π w) := by
            apply Cn.ext
            intro j
            have hj := hzero (Fin.natAdd m j)
            simp only [Fin.addCases_right, PiLp.sub_apply, sub_eq_zero] at hj
            exact hj
          have hπw_YW : π w ∈ {z ∈ W | ∀ i, f i z = 0} :=
            ⟨hwW, fun i => by simpa using hzero (Fin.castAdd n i)⟩
          rw [← hYW] at hπw_YW
          have hπw_XN : π w ∈ Y ∩ N := ⟨hπw_YW.1, hwU'.2⟩
          rw [hNeq] at hπw_XN
          exact ⟨⟨hwU', hπw_XN.1, hw_eq⟩, hwU', hwW⟩

/-- Linear embeddings preserve `HasDimNear d` in both directions. -/
@[simp] theorem hasDimNear_mapLinearEmbed_iff {k n d : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) {z₀ : Cn k} (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).HasDimNear d ↔ Z.HasDimNear d := by
  obtain ⟨π, hπ⟩ := exists_leftInv_clm_of_injective ι hι
  induction Z using Quotient.inductionOn' with
  | h X =>
    change (mapLinearEmbed ι hι (SetGerm.ofSet X : SetGerm k z₀)).HasDimNear d ↔
      (SetGerm.ofSet X : SetGerm k z₀).HasDimNear d
    rw [mapLinearEmbed_ofSet, SetGerm.hasDimNear_ofSet, SetGerm.hasDimNear_ofSet]
    constructor
    · intro h' U hUo hz₀U
      let U' : Set (Cn n) := π ⁻¹' U
      have hU'o : IsOpen U' := hUo.preimage π.continuous
      have hιz₀U' : ι z₀ ∈ U' := by simpa [U', hπ] using hz₀U
      obtain ⟨p', ⟨hp'X, hp'U'⟩, _, W', O, φ, ψ, hW'o, hp'W', hOo, hφ, hψ, himg, hleft⟩ :=
        h' U' hU'o hιz₀U'
      obtain ⟨p, hpX, rfl⟩ := hp'X
      have hpU : p ∈ U := by simpa [U', hπ] using hp'U'
      have hφ_eq : ∀ u ∈ O, ι (π (φ u)) = φ u := by
        intro u hu
        have hmem : φ u ∈ (ι '' X) ∩ W' := himg ▸ ⟨u, hu, rfl⟩
        obtain ⟨x, _, hx_eq⟩ := hmem.1
        rw [← hx_eq, hπ]
      refine ⟨p, ⟨hpX, hpU⟩, hpX, ι ⁻¹' W', O, fun u => π (φ u), fun z => ψ (ι z),
        hW'o.preimage ι.continuous, hp'W', hOo,
        π.differentiable.differentiableOn.comp hφ (Set.mapsTo_univ _ _),
        hψ.comp ι.differentiable.differentiableOn (fun _ hz => hz), ?_, ?_⟩
      · ext z
        constructor
        · rintro ⟨u, huO, rfl⟩
          have hmem : φ u ∈ (ι '' X) ∩ W' := himg ▸ ⟨u, huO, rfl⟩
          obtain ⟨x, hxX, hx_eq⟩ := hmem.1
          have hpx : π (φ u) = x := by rw [← hx_eq, hπ]
          refine ⟨by dsimp only; rw [hpx]; exact hxX, ?_⟩
          change ι (π (φ u)) ∈ W'
          rw [hφ_eq u huO]
          exact hmem.2
        · rintro ⟨hzX, hzW'⟩
          have hmem : ι z ∈ φ '' O := himg.symm ▸ ⟨⟨z, hzX, rfl⟩, hzW'⟩
          obtain ⟨u, huO, hu_eq⟩ := hmem
          exact ⟨u, huO, by dsimp only; rw [hu_eq, hπ]⟩
      · intro u hu
        dsimp only
        rw [hφ_eq u hu]
        exact hleft u hu
    · intro h U' hU'o hιz₀U'
      let U : Set (Cn k) := ι ⁻¹' U'
      have hUo : IsOpen U := hU'o.preimage ι.continuous
      obtain ⟨p, ⟨hpX, hpU⟩, _, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ :=
        h U hUo hιz₀U'
      refine ⟨ι p, ⟨⟨p, hpX, rfl⟩, hpU⟩, ⟨p, hpX, rfl⟩, π ⁻¹' W, O,
        fun u => ι (φ u), fun w => ψ (π w),
        hWo.preimage π.continuous, by simpa [hπ] using hpW, hOo,
        ι.differentiable.differentiableOn.comp hφ (Set.mapsTo_univ _ _),
        hψ.comp π.differentiable.differentiableOn (fun _ hw => hw), ?_,
        fun u hu => by dsimp only; rw [hπ]; exact hleft u hu⟩
      ext w
      constructor
      · rintro ⟨u, huO, rfl⟩
        have hmem : φ u ∈ X ∩ W := himg ▸ ⟨u, huO, rfl⟩
        exact ⟨⟨φ u, hmem.1, rfl⟩, by simpa [hπ] using hmem.2⟩
      · rintro ⟨⟨x, hxX, rfl⟩, hw⟩
        have hxW : x ∈ W := by simpa [hπ] using hw
        have hmem : x ∈ φ '' O := himg.symm ▸ ⟨hxX, hxW⟩
        obtain ⟨u, huO, rfl⟩ := hmem
        exact ⟨u, huO, rfl⟩

@[simp] theorem dimWithBot_mapLinearEmbed {k n : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) {z₀ : Cn k} (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).dimWithBot = Z.dimWithBot := by
  simp [SetGerm.dimWithBot, hasDimNear_mapLinearEmbed_iff]

@[simp] theorem dim_mapLinearEmbed {k n : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) {z₀ : Cn k} (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).dim = Z.dim := by
  simp [SetGerm.dim, hasDimNear_mapLinearEmbed_iff]

@[simp] theorem isVarietyGerm_mapLinearEmbed_iff {k n q : ℕ} (ι : Cn k →L[ℂ] Cn n)
    (hι : Function.Injective ι) {z₀ : Cn k} (Z : SetGerm k z₀) :
    (mapLinearEmbed ι hι Z).IsVarietyGerm q ↔ Z.IsVarietyGerm q := by
  simp [SetGerm.IsVarietyGerm]

/-- Standard coordinate embedding `z ↦ (z, 0) : ℂⁿ →L[ℂ] ℂ^{n + m}`. -/
noncomputable def embedLeft (n m : ℕ) : Cn n →L[ℂ] Cn (n + m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk (Fin.addCases z 0)
      map_add' := fun z₁ z₂ => by
        apply Cn.ext
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp
      map_smul' := fun c z => by
        apply Cn.ext
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp }

/-- Projection `ℂ^{n + m} →L[ℂ] ℂⁿ` onto the first `n` coordinates. -/
noncomputable def splitLeft (n m : ℕ) : Cn (n + m) →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Cn.mk fun i : Fin n => w (Fin.castAdd m i)
      map_add' := fun _ _ => by apply Cn.ext; intro i; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro i; simp }

/-- Projection `ℂ^{n + m} →L[ℂ] ℂᵐ` onto the last `m` coordinates. -/
noncomputable def splitRight (n m : ℕ) : Cn (n + m) →L[ℂ] Cn m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Cn.mk fun j : Fin m => w (Fin.natAdd n j)
      map_add' := fun _ _ => by apply Cn.ext; intro j; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro j; simp }

@[simp] theorem splitLeft_embedLeft (n m : ℕ) (z : Cn n) :
    splitLeft n m (embedLeft n m z) = z := by
  apply Cn.ext
  intro i
  simp [splitLeft, embedLeft]

@[simp] theorem splitRight_embedLeft (n m : ℕ) (z : Cn n) :
    splitRight n m (embedLeft n m z) = 0 := by
  apply Cn.ext
  intro j
  simp [splitRight, embedLeft]

theorem injective_embedLeft (n m : ℕ) : Function.Injective (embedLeft n m) := by
  intro z₁ z₂ h
  have := congrArg (splitLeft n m) h
  simpa using this

private def castSetGerm {n : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂) (V : SetGerm n z₁) :
    SetGerm n z₂ := by
  subst h
  exact V

private theorem castSetGerm_ofSet {n : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂) (Y : Set (Cn n)) :
    castSetGerm h (SetGerm.ofSet Y) = SetGerm.ofSet Y := by
  subst h; rfl

private theorem castSetGerm_isAnalyticGerm {n : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂)
    (V : SetGerm n z₁) : (castSetGerm h V).IsAnalyticGerm ↔ V.IsAnalyticGerm := by
  subst h; rfl

private theorem castSetGerm_hasDimNear {n d : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂)
    (V : SetGerm n z₁) : (castSetGerm h V).HasDimNear d ↔ V.HasDimNear d := by
  subst h; rfl

private theorem castSetGerm_dimWithBot {n : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂)
    (V : SetGerm n z₁) : (castSetGerm h V).dimWithBot = V.dimWithBot := by
  subst h; rfl

private theorem castSetGerm_dim {n : ℕ} {z₁ z₂ : Cn n} (h : z₁ = z₂)
    (V : SetGerm n z₁) : (castSetGerm h V).dim = V.dim := by
  subst h; rfl

/-- Stabilization `Z × {0}` in `ℂ^{n + m}` of a germ `Z` at `0 ∈ ℂⁿ`. -/
noncomputable def prodZero {n : ℕ} (m : ℕ) (Z : SetGerm0 n) : SetGerm0 (n + m) :=
  castSetGerm (map_zero (embedLeft n m))
    (mapLinearEmbed (embedLeft n m) (injective_embedLeft n m) Z)

theorem prodZero_ofSet {n : ℕ} (m : ℕ) (X : Set (Cn n)) :
    prodZero m (SetGerm.ofSet X : SetGerm0 n) =
      SetGerm.ofSet {w : Cn (n + m) | splitLeft n m w ∈ X ∧ splitRight n m w = 0} := by
  have hset : (embedLeft n m '' X) =
      {w : Cn (n + m) | splitLeft n m w ∈ X ∧ splitRight n m w = 0} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [hz]
    · rintro ⟨hwL, hwR⟩
      refine ⟨splitLeft n m w, hwL, ?_⟩
      apply Cn.ext
      intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [embedLeft, splitLeft]
      · have hj := congrArg (fun v : Cn m => v j) hwR
        simpa [embedLeft, splitRight] using hj.symm
  unfold prodZero
  rw [mapLinearEmbed_ofSet, castSetGerm_ofSet, hset]

@[simp] theorem isAnalyticGerm_prodZero_iff {n : ℕ} (m : ℕ) (Z : SetGerm0 n) :
    (prodZero m Z).IsAnalyticGerm ↔ Z.IsAnalyticGerm := by
  rw [prodZero, castSetGerm_isAnalyticGerm]
  exact isAnalyticGerm_mapLinearEmbed_iff (embedLeft n m) (injective_embedLeft n m) Z

@[simp] theorem hasDimNear_prodZero_iff {n d : ℕ} (m : ℕ) (Z : SetGerm0 n) :
    (prodZero m Z).HasDimNear d ↔ Z.HasDimNear d := by
  rw [prodZero, castSetGerm_hasDimNear]
  exact hasDimNear_mapLinearEmbed_iff (embedLeft n m) (injective_embedLeft n m) Z

@[simp] theorem dimWithBot_prodZero {n : ℕ} (m : ℕ) (Z : SetGerm0 n) :
    (prodZero m Z).dimWithBot = Z.dimWithBot := by
  rw [prodZero, castSetGerm_dimWithBot]
  exact dimWithBot_mapLinearEmbed (embedLeft n m) (injective_embedLeft n m) Z

@[simp] theorem dim_prodZero {n : ℕ} (m : ℕ) (Z : SetGerm0 n) :
    (prodZero m Z).dim = Z.dim := by
  rw [prodZero, castSetGerm_dim]
  exact dim_mapLinearEmbed (embedLeft n m) (injective_embedLeft n m) Z

@[simp] theorem isVarietyGerm_prodZero_iff {n q : ℕ} (m : ℕ) (Z : SetGerm0 n) :
    (prodZero m Z).IsVarietyGerm q ↔ Z.IsVarietyGerm q := by
  simp [SetGerm.IsVarietyGerm]

end InvarianceAndProduct

/-! ### 5. Noetherianity of `HoloGerm 0` and `HoloGerm 1`, and common-ball generators -/

section NoetherianAndCommonBall

/-- Given a finite generating set `S` of an ideal `I ≤ HoloGerm n`, produces indexed generators
`g : Fin M → HoloGerm n` and a common radius `ρ_I > 0` such that `Metric.ball 0 ρ_I ⊆ (g l).repDom`
for every `l` (so `(g l).repFn` is holomorphic on `Metric.ball 0 ρ_I`). -/
theorem exists_common_ball_of_finset_span {n : ℕ} {I : Ideal (HoloGerm n)}
    (S : Finset (HoloGerm n)) (hI : I = Ideal.span (S : Set (HoloGerm n))) :
    ∃ (M : ℕ) (g : Fin M → HoloGerm n) (ρ_I : ℝ),
      0 < ρ_I ∧
      I = Ideal.span (Set.range g) ∧
      (∀ l : Fin M, Metric.ball (0 : Cn n) ρ_I ⊆ (g l).repDom) ∧
      (∀ l : Fin M, DifferentiableOn ℂ (g l).repFn (Metric.ball (0 : Cn n) ρ_I)) := by
  let M := S.card
  let e : S ≃ Fin M := S.equivFin
  let g : Fin M → HoloGerm n := fun l => (e.symm l).1
  have hrange : Set.range g = (S : Set (HoloGerm n)) := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp [g]
  let U_all : Set (Cn n) := ⋂ l : Fin M, (g l).repDom
  have hUo : IsOpen U_all := isOpen_iInter_of_finite fun l => (g l).isOpen_repDom
  have h0U : (0 : Cn n) ∈ U_all := Set.mem_iInter.mpr fun l => (g l).zero_mem_repDom
  obtain ⟨ρ_I, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  refine ⟨M, g, ρ_I, hρ_pos, hI.trans (by rw [hrange]), ?_, ?_⟩
  · intro l z hz
    exact (Set.mem_iInter.mp (hball_sub hz)) l
  · intro l
    exact (g l).differentiableOn_repFn.mono fun z hz => (Set.mem_iInter.mp (hball_sub hz)) l

/-- Derivation of `found:analytic-germs` (g) (finite generation with common holomorphic ball) from
`IsNoetherianRing (HoloGerm n)`. -/
theorem partG_of_noetherian {n : ℕ} (hnoeth : IsNoetherianRing (HoloGerm n))
    (I : Ideal (HoloGerm n)) :
    ∃ (M : ℕ) (g : Fin M → HoloGerm n) (ρ_I : ℝ),
      0 < ρ_I ∧
      I = Ideal.span (Set.range g) ∧
      (∀ l : Fin M, Metric.ball (0 : Cn n) ρ_I ⊆ (g l).repDom) ∧
      (∀ l : Fin M, DifferentiableOn ℂ (g l).repFn (Metric.ball (0 : Cn n) ρ_I)) := by
  obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing I
  exact exists_common_ball_of_finset_span S hS.symm

/-- `HoloGerm 0` is ring-isomorphic to `ℂ` and therefore a Noetherian ring. -/
theorem isNoetherianRing_holoGerm_zero : IsNoetherianRing (HoloGerm 0) := by
  have hbij : Function.Bijective (HoloGerm.eval0AlgHom 0).toRingHom := by
    refine ⟨?_, HoloGerm.eval0AlgHom_surjective 0⟩
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro g hg
    ext1
    rw [← g.coe_repFn]
    have h0 : g.repFn 0 = 0 := by
      have hg' : g.1.value = 0 := hg
      rw [← g.coe_repFn] at hg'
      exact hg'
    have hfn0 : g.repFn = 0 := by
      funext z
      have hz : z = 0 := Subsingleton.elim z 0
      rw [hz, h0]
      rfl
    rw [hfn0]
    rfl
  let e : HoloGerm 0 ≃+* ℂ := RingEquiv.ofBijective (HoloGerm.eval0AlgHom 0).toRingHom hbij
  exact isNoetherianRing_of_ringEquiv ℂ e.symm

/-- `HoloGerm 1` is a principal ideal ring and therefore Noetherian. -/
theorem isPrincipalIdealRing_holoGerm_one : IsPrincipalIdealRing (HoloGerm 1) := by
  let toC : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  let ofC : ℂ →L[ℂ] Cn 1 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => Cn.mk (fun _ => w)
        map_add' := fun _ _ => by apply Cn.ext; intro i; simp
        map_smul' := fun _ _ => by apply Cn.ext; intro i; simp }
  have hof_to : ∀ z : Cn 1, ofC (toC z) = z := fun z => by
    apply Cn.ext
    intro i
    have hi : i = 0 := Fin.ext (Fin.val_eq_zero i)
    subst hi
    rfl
  let zCoord : HoloGerm 1 := HoloGerm.ofLinear toC.toLinearMap
  have hfactor : ∀ g : HoloGerm 1, g ≠ 0 →
      ∃ (m : ℕ) (u : HoloGerm 1), IsUnit u ∧ g = zCoord ^ m * u := by
    intro g hg0
    let f : ℂ → ℂ := fun w => g.repFn (ofC w)
    let Uf : Set ℂ := ofC ⁻¹' g.repDom
    have hUfo : IsOpen Uf := g.isOpen_repDom.preimage ofC.continuous
    have h0Uf : (0 : ℂ) ∈ Uf := by simpa [Uf] using g.zero_mem_repDom
    have hf_diff : DifferentiableOn ℂ f Uf :=
      g.differentiableOn_repFn.comp ofC.differentiable.differentiableOn (fun _ hw => hw)
    have hf_an : AnalyticAt ℂ f 0 :=
      (hf_diff.analyticOnNhd hUfo) 0 h0Uf
    have hf_ne0 : ¬ (f =ᶠ[𝓝 (0 : ℂ)] 0) := by
      intro hf0
      apply hg0
      ext1
      rw [← g.coe_repFn]
      change (↑g.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(0 : Cn 1 → ℂ)
      rw [Filter.Germ.coe_eq]
      have ht : Filter.Tendsto toC (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
        simpa using toC.continuous.continuousAt (x := (0 : Cn 1)) |>.tendsto
      refine (ht.eventually hf0).mono fun z hz => ?_
      change f (toC z) = 0 at hz
      dsimp [f] at hz
      rwa [hof_to z] at hz
    obtain ⟨m, u, hu_an, hu0, hm_eq⟩ := hf_an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hf_ne0
    obtain ⟨Vu, hVu_nhds, hu_an_Vu⟩ := Filter.eventually_iff_exists_mem.mp hu_an.eventually_analyticAt
    have hu_cont : ContinuousAt u 0 := hu_an.continuousAt
    have hu_ne_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), u w ≠ 0 := hu_cont.eventually_ne hu0
    obtain ⟨W, hW_sub, hWo, h0W⟩ := mem_nhds_iff.mp (Filter.inter_mem hVu_nhds hu_ne_nhds)
    have hu_diff : DifferentiableOn ℂ u W := fun w hw =>
      (hu_an_Vu w (hW_sub hw).1).differentiableAt.differentiableWithinAt
    have hu_ne_W : ∀ w ∈ W, u w ≠ 0 := fun w hw => (hW_sub hw).2
    have hinv_diff : DifferentiableOn ℂ (fun w => (u w)⁻¹) W :=
      hu_diff.inv hu_ne_W
    let Wz : Set (Cn 1) := toC ⁻¹' W
    have hWzo : IsOpen Wz := hWo.preimage toC.continuous
    have h0Wz : (0 : Cn 1) ∈ Wz := by simpa [Wz] using h0W
    let u_germ : HoloGerm 1 :=
      HoloGerm.ofHoloOn (fun z => u (toC z)) hWzo h0Wz
        (hu_diff.comp toC.differentiable.differentiableOn (fun _ hz => hz))
    let v_germ : HoloGerm 1 :=
      HoloGerm.ofHoloOn (fun z => (u (toC z))⁻¹) hWzo h0Wz
        (hinv_diff.comp toC.differentiable.differentiableOn (fun _ hz => hz))
    have huv : u_germ * v_germ = 1 := by
      ext1
      change (↑(fun z => u (toC z) * (u (toC z))⁻¹) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
        ↑(fun _ : Cn 1 => (1 : ℂ))
      rw [Filter.Germ.coe_eq]
      refine Filter.eventually_of_mem (hWzo.mem_nhds h0Wz) fun z hz => ?_
      exact mul_inv_cancel₀ (hu_ne_W (toC z) hz)
    refine ⟨m, u_germ, IsUnit.of_mul_eq_one v_germ huv, ?_⟩
    ext1
    rw [← g.coe_repFn]
    have hz_pow : ((zCoord ^ m : HoloGerm 1) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
        ↑(fun z : Cn 1 => (toC z) ^ m) := by
      have hz1 : (zCoord : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun z : Cn 1 => toC z) := rfl
      change ((zCoord : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) ^ m) = _
      rw [hz1]
      rfl
    change (↑g.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ((zCoord ^ m : HoloGerm 1) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) *
      (u_germ : Filter.Germ (𝓝 (0 : Cn 1)) ℂ)
    rw [hz_pow]
    change (↑g.repFn : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      (↑(fun z : Cn 1 => (toC z) ^ m) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) *
      (↑(fun z : Cn 1 => u (toC z)) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ)
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    have ht : Filter.Tendsto toC (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
      simpa using toC.continuous.continuousAt (x := (0 : Cn 1)) |>.tendsto
    refine (ht.eventually hm_eq).mono fun z hz => ?_
    change f (toC z) = (toC z - 0) ^ m • u (toC z) at hz
    simpa [f, hof_to z, sub_zero, smul_eq_mul] using hz
  refine ⟨fun I => ?_⟩
  by_cases hIbot : I = ⊥
  · rw [hIbot]
    exact ⟨0, by simp⟩
  · have hex_nz : ∃ g ∈ I, g ≠ 0 := by
      by_contra hall
      apply hIbot
      rw [eq_bot_iff]
      intro g hg
      exact Classical.not_not.mp fun hgnz => hall ⟨g, hg, hgnz⟩
    let S : Set ℕ := {m : ℕ | zCoord ^ m ∈ I}
    have hS_ne : S.Nonempty := by
      obtain ⟨g, hgI, hg0⟩ := hex_nz
      obtain ⟨m, u, ⟨u_inv, hu_inv⟩, rfl⟩ := hfactor g hg0
      refine ⟨m, ?_⟩
      have hmul : (zCoord ^ m * u) * (↑u_inv⁻¹ : HoloGerm 1) ∈ I :=
        I.mul_mem_right (↑u_inv⁻¹) hgI
      have heq : (zCoord ^ m * u) * (↑u_inv⁻¹ : HoloGerm 1) = zCoord ^ m := by
        rw [← hu_inv, mul_assoc, Units.mul_inv, mul_one]
      rwa [heq] at hmul
    classical
    let m₀ := Nat.find hS_ne
    have hm₀ : zCoord ^ m₀ ∈ I := Nat.find_spec hS_ne
    refine ⟨zCoord ^ m₀, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm₀))⟩
    intro h hhI
    by_cases hh0 : h = 0
    · rw [hh0]; exact Ideal.zero_mem _
    · obtain ⟨k, v, hv_unit, rfl⟩ := hfactor h hh0
      have hk_mem : zCoord ^ k ∈ I := by
        obtain ⟨v_u, rfl⟩ := hv_unit
        have hmul := I.mul_mem_right (↑v_u⁻¹ : HoloGerm 1) hhI
        rwa [mul_assoc, Units.mul_inv, mul_one] at hmul
      have hm₀_le_k : m₀ ≤ k := Nat.find_min' hS_ne hk_mem
      have hsplit : zCoord ^ k * v = (zCoord ^ m₀) * (zCoord ^ (k - m₀) * v) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm₀_le_k]
      rw [hsplit, mul_comm (zCoord ^ m₀)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem isNoetherianRing_holoGerm_one : IsNoetherianRing (HoloGerm 1) :=
  @PrincipalIdealRing.isNoetherianRing (HoloGerm 1) _ isPrincipalIdealRing_holoGerm_one

end NoetherianAndCommonBall

end Catlin.Standard.AnalyticGeometry.AnalyticGerms

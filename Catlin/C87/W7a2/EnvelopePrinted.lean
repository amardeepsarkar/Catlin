import Catlin.C87.W7a2.Eset

/-!
# Catlin.C87.W7a2.EnvelopePrinted

Catlin's printed (untruncated) coefficient envelope from Catlin 1987, (5.2)–(5.4), p. 160
(blueprint definition `c87:def:envelope-printed`, used in `c87:aux:W7a-envelope-counterexample`
and `c87:aux:W7a-envelope-basic` (2)):

* `FsetPrinted n Λ lam`: `F_{v+1}(λ) = {(α, β) : b(α + β) > 0, a(α + β) + b(α + β) / λ = 1}`.
* `printedTerm Λ r₁ lam ε α β`: `ε^{1/λ} ‖c_{αβ}‖^{-1/b(α+β)}`.
* `tauPrinted Λ r₁ lam ε`: `τ_{v+1}(λ, ε) = ⨅_{(α,β) ∈ F_{v+1}(λ), c_{αβ} ≠ 0} ...` in `ℝ≥0∞`
  (`⨅ ∅ = ⊤ = +∞`).
* `envelopePrinted Λ r₁ ε`: `D_{v+1}(ε) = ⨅_{λ ∈ Eset Λ} τ_{v+1}(λ, ε)` in `ℝ≥0∞`.
* Finiteness `FsetPrinted_finite` for all `λ > 0` (when entries of `Λ` are positive), strict
  positivity `tauPrinted_pos` (`τ_{v+1}(λ, ε) ∈ (0, +∞]`), and monotonicity/bound lemmas.
-/

set_option autoImplicit false

open scoped ENNReal
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87

/-- Index set `F_{v+1}(λ) := {(α, β) ∈ ℕⁿ × ℕⁿ : b(ν) > 0, a(ν) + b(ν) / λ = 1}` in
`c87:def:envelope-printed` (Catlin 1987, (5.2), p. 160). -/
def FsetPrinted (n : ℕ) (Λ : _root_.List ℝ) (lam : ℝ) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {p : (Fin n → ℕ) × (Fin n → ℕ) |
    0 < tailAbs Λ.length (p.1 + p.2) ∧
    headWt Λ (p.1 + p.2) + (tailAbs Λ.length (p.1 + p.2) : ℝ) / lam = 1}

/-- Individual envelope term `ε^{1/λ} |c_{αβ}|^{-1/b(ν)}` (`c87:def:envelope-printed`). -/
noncomputable def printedTerm {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam ε : ℝ)
    (α β : Fin n → ℕ) : ℝ :=
  Real.rpow ε (1 / lam) * Real.rpow ‖jetCoeff r₁ α β‖ (-(1 / (tailAbs Λ.length (α + β) : ℝ)))

/-- Printed weight-level envelope
`τ_{v+1}(λ, ε) := inf {ε^{1/λ} |c_{αβ}|^{-1/b(ν)} : (α, β) ∈ F_{v+1}(λ), c_{αβ} ≠ 0}` in `ℝ≥0∞`
with `inf ∅ = ⊤` (`c87:def:envelope-printed`, Catlin 1987, (5.3), p. 160). -/
noncomputable def tauPrinted {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam ε : ℝ) : ℝ≥0∞ :=
  ⨅ p ∈ {q ∈ FsetPrinted n Λ lam | jetCoeff r₁ q.1 q.2 ≠ 0},
    ENNReal.ofReal (printedTerm Λ r₁ lam ε p.1 p.2)

/-- [c87:def:envelope-printed] The printed untruncated envelope
`D_{v+1}(ε) := inf_{λ ∈ E_{v+1}(Λ_v)} τ_{v+1}(λ, ε)` in `ℝ≥0∞`, where `inf ∅ = ⊤`
(Catlin 1987, (5.2)–(5.4), p. 160). -/
noncomputable def envelopePrinted {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ lam ∈ Eset Λ, tauPrinted Λ r₁ lam ε

section EnvelopePrintedAPI

@[simp] theorem mem_FsetPrinted_iff {n : ℕ} {Λ : _root_.List ℝ} {lam : ℝ}
    {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ FsetPrinted n Λ lam ↔
      0 < tailAbs Λ.length (p.1 + p.2) ∧
      headWt Λ (p.1 + p.2) + (tailAbs Λ.length (p.1 + p.2) : ℝ) / lam = 1 := Iff.rfl

theorem mem_FsetPrinted_iff_listWt_append {n : ℕ} (Λ : _root_.List ℝ) (lam : ℝ)
    (α β : Fin n → ℕ) :
    (α, β) ∈ FsetPrinted n Λ lam ↔
      0 < tailAbs Λ.length (α + β) ∧ listWt (Λ ++ [lam]) (α + β) = 1 := by
  rw [mem_FsetPrinted_iff, listWt_append_singleton]

theorem printedTerm_pos {n : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam ε : ℝ}
    {α β : Fin n → ℕ} (hε : 0 < ε) (hc : jetCoeff r₁ α β ≠ 0) :
    0 < printedTerm Λ r₁ lam ε α β :=
  mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _)

theorem printedTerm_nonneg {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ) (lam : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (α β : Fin n → ℕ) :
    0 ≤ printedTerm Λ r₁ lam ε α β :=
  mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Total-degree upper bound `|α| + |β| ≤ M` for every `(α, β) ∈ FsetPrinted n Λ lam` when
`0 < Λ[i] ≤ M` and `0 < lam ≤ M` (`c87:aux:W7a-envelope-basic` (2) and
`c87:aux:W7a-envelope-counterexample` (3)). -/
theorem midxAbs_le_of_mem_FsetPrinted {n : ℕ} {Λ : _root_.List ℝ} {lam M : ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi)
    (hle_M : ∀ (i : ℕ) (hi : i < Λ.length), Λ[i]'hi ≤ M)
    (hlam_pos : 0 < lam) (hlam_M : lam ≤ M)
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ FsetPrinted n Λ lam) :
    ((midxAbs p.1 + midxAbs p.2 : ℕ) : ℝ) ≤ M := by
  have hM_pos : 0 < M := lt_of_lt_of_le hlam_pos hlam_M
  set ν : Fin n → ℕ := p.1 + p.2
  have hdeg : ((midxAbs p.1 + midxAbs p.2 : ℕ) : ℝ) = ∑ j : Fin n, (ν j : ℝ) := by
    simp [ν, midxAbs, Finset.sum_add_distrib]
  have hwt_eq : headWt Λ ν + (tailAbs Λ.length ν : ℝ) / lam =
      ∑ j : Fin n, (if h : j.val < Λ.length then (ν j : ℝ) / Λ[j.val] else (ν j : ℝ) / lam) := by
    unfold headWt tailAbs
    rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < Λ.length
    · have hnot : ¬ Λ.length ≤ j.val := Nat.not_le_of_lt hj
      simp [hj, hnot]
    · have hge : Λ.length ≤ j.val := Nat.le_of_not_lt hj
      simp [hj, hge]
  have hdiv_le : (∑ j : Fin n, (ν j : ℝ)) / M ≤ 1 := by
    rw [← hp.2, hwt_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.val < Λ.length
    · simp only [hj, ↓reduceDIte]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hpos j.val hj) (hle_M j.val hj)
    · simp only [hj, ↓reduceDIte]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlam_pos hlam_M
  rw [hdeg]
  exact (div_le_one hM_pos).mp hdiv_le

private theorem getElem_le_foldr_max :
    ∀ (l : _root_.List ℝ) (i : ℕ) (hi : i < l.length),
      l[i]'hi ≤ l.foldr max 0
  | [], _, hi => by simp at hi
  | a :: t, 0, _ => le_max_left a (t.foldr max 0)
  | a :: t, i + 1, hi =>
    (getElem_le_foldr_max t i (Nat.lt_of_succ_lt_succ hi)).trans (le_max_right a _)

/-- When all entries of `Λ` are positive and `0 < lam`, `FsetPrinted n Λ lam` is finite. -/
theorem FsetPrinted_finite {n : ℕ} {Λ : _root_.List ℝ} {lam : ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi) (hlam : 0 < lam) :
    (FsetPrinted n Λ lam).Finite := by
  let M : ℝ := max lam (Λ.foldr max 0)
  refine (biMidxLe n (Nat.floor M)).finite_toSet.subset ?_
  intro p hp
  rw [Finset.mem_coe, mem_biMidxLe]
  have hle_real : ((midxAbs p.1 + midxAbs p.2 : ℕ) : ℝ) ≤ M :=
    midxAbs_le_of_mem_FsetPrinted hpos
      (fun i hi => (getElem_le_foldr_max Λ i hi).trans (le_max_right lam _))
      hlam (le_max_left lam _) hp
  exact Nat.le_floor hle_real

private theorem biInf_finset_pos {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ≥0∞)
    (hf : ∀ x ∈ s, 0 < f x) :
    0 < ⨅ x ∈ (s : Set α), f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    have heq : (⨅ x ∈ ((insert a t : Finset α) : Set α), f x) =
        f a ⊓ (⨅ x ∈ (t : Set α), f x) := by
      apply le_antisymm
      · refine le_inf (iInf₂_le a (by simp)) ?_
        refine le_iInf₂ fun x hx => iInf₂_le x (by simp [hx])
      · refine le_iInf₂ fun x hx => ?_
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxt
        · exact inf_le_left
        · exact inf_le_of_right_le (iInf₂_le x hxt)
    rw [heq, lt_inf_iff]
    exact ⟨hf a (by simp), ih (fun x hx => hf x (by simp [hx]))⟩

/-- Strict positivity `0 < tauPrinted Λ r₁ lam ε` (`τ_{v+1}(λ, ε) ∈ (0, +∞]`) whenever all entries
of `Λ` are positive, `0 < lam`, and `0 < ε` (`c87:aux:W7a-envelope-counterexample` (3)). -/
theorem tauPrinted_pos {n : ℕ} {Λ : _root_.List ℝ} (r₁ : Cn n → ℝ) {lam ε : ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi) (hlam : 0 < lam) (hε : 0 < ε) :
    0 < tauPrinted Λ r₁ lam ε := by
  classical
  have hfin : {q ∈ FsetPrinted n Λ lam | jetCoeff r₁ q.1 q.2 ≠ 0}.Finite :=
    (FsetPrinted_finite hpos hlam).subset fun _ h => h.1
  unfold tauPrinted
  have hset : {q ∈ FsetPrinted n Λ lam | jetCoeff r₁ q.1 q.2 ≠ 0} =
      (hfin.toFinset : Set ((Fin n → ℕ) × (Fin n → ℕ))) :=
    (Set.Finite.coe_toFinset hfin).symm
  rw [hset]
  refine biInf_finset_pos hfin.toFinset _ fun p hp => ?_
  have hp_mem := (Set.Finite.mem_toFinset hfin).mp hp
  exact ENNReal.ofReal_pos.mpr (printedTerm_pos hε hp_mem.2)

theorem tauPrinted_eq_top_of_empty {n : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam : ℝ}
    (hemp : {q ∈ FsetPrinted n Λ lam | jetCoeff r₁ q.1 q.2 ≠ 0} = ∅) (ε : ℝ) :
    tauPrinted Λ r₁ lam ε = ⊤ := by
  unfold tauPrinted
  apply eq_top_iff.mpr
  refine le_iInf₂ fun p hp => ?_
  rw [hemp] at hp
  exact False.elim hp

@[simp] theorem tauPrinted_zero_fn {n : ℕ} (Λ : _root_.List ℝ) (lam ε : ℝ) :
    tauPrinted Λ (0 : Cn n → ℝ) lam ε = ⊤ := by
  apply tauPrinted_eq_top_of_empty
  ext p
  simp

@[simp] theorem envelopePrinted_zero_fn {n : ℕ} (Λ : _root_.List ℝ) (ε : ℝ) :
    envelopePrinted Λ (0 : Cn n → ℝ) ε = ⊤ := by
  simp [envelopePrinted]

theorem tauPrinted_le_of_mem {n : ℕ} {Λ : _root_.List ℝ} {r₁ : Cn n → ℝ} {lam ε : ℝ}
    {α β : Fin n → ℕ} (hp : (α, β) ∈ FsetPrinted n Λ lam) (hc : jetCoeff r₁ α β ≠ 0) :
    tauPrinted Λ r₁ lam ε ≤ ENNReal.ofReal (printedTerm Λ r₁ lam ε α β) :=
  iInf₂_le (α, β) ⟨hp, hc⟩

theorem envelopePrinted_le_tauPrinted {n : ℕ} {Λ : _root_.List ℝ} (r₁ : Cn n → ℝ)
    {lam : ℝ} (hlam : lam ∈ Eset Λ) (ε : ℝ) :
    envelopePrinted Λ r₁ ε ≤ tauPrinted Λ r₁ lam ε :=
  iInf₂_le lam hlam

theorem tauPrinted_mono_eps {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    tauPrinted Λ r₁ lam ε₁ ≤ tauPrinted Λ r₁ lam ε₂ := by
  unfold tauPrinted
  refine iInf₂_mono fun p _ => ?_
  apply ENNReal.ofReal_le_ofReal
  unfold printedTerm
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.rpow_le_rpow hε₁ hε (one_div_nonneg.mpr hlam)

theorem envelopePrinted_mono_eps {n : ℕ} (Λ : _root_.List ℝ) (r₁ : Cn n → ℝ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    envelopePrinted Λ r₁ ε₁ ≤ envelopePrinted Λ r₁ ε₂ := by
  unfold envelopePrinted
  exact iInf₂_mono fun lam hlam =>
    tauPrinted_mono_eps Λ r₁ (pos_of_mem_Eset hlam).le hε₁ hε

end EnvelopePrintedAPI

end Catlin.C87

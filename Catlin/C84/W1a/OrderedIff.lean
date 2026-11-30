import Mathlib
import Catlin.C84.W1a.List

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem get_mem_list {α : Type*} (l : _root_.List α) (j : Fin l.length) :
    l.get j ∈ l := by
  simp

private theorem exists_fin_get_of_mem {α : Type*} {x : α} {l : _root_.List α} (hx : x ∈ l) :
    ∃ i : Fin l.length, l.get i = x := by
  induction l with
  | nil => simp at hx
  | cons _ _ ih =>
    rcases _root_.List.mem_cons.mp hx with rfl | hbs
    · exact ⟨0, rfl⟩
    · rcases ih hbs with ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩

private theorem countIdx_eq_card_filter_get {n : ℕ} (w : Word n) (k : Fin n) :
    w.countIdx k = (Finset.univ.filter (fun j : Fin w.length => (w.get j).1 = k)).card := by
  induction w with
  | nil => simp [Word.countIdx]
  | cons a tail ih =>
    rw [Word.countIdx, _root_.List.filter_cons, Finset.card_filter]
    change _ = ∑ i : Fin (tail.length + 1), if ((a :: tail).get i).1 = k then 1 else 0
    rw [Fin.sum_univ_succ]
    have hrest :
        (∑ i : Fin tail.length, if ((a :: tail).get i.succ).1 = k then 1 else 0) =
          (Finset.univ.filter (fun j : Fin tail.length => (tail.get j).1 = k)).card := by
      rw [Finset.card_filter]
      rfl
    rw [hrest, ← ih]
    by_cases hk : a.1 = k
    · simp [Word.countIdx, hk, Nat.add_comm]
    · simp [Word.countIdx, hk]

private theorem sum_countIdx_ge_eq_card {n v : ℕ} {w : Word n}
    (hw_le : ∀ j : Fin w.length, (w.get j).1.val ≤ v) (c : ℕ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ k.val ∧ k.val ≤ v), w.countIdx k) =
      (Finset.univ.filter (fun j : Fin w.length => c ≤ (w.get j).1.val)).card := by
  have h1 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ k.val ∧ k.val ≤ v), w.countIdx k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ k.val ∧ k.val ≤ v),
          ∑ j : Fin w.length, if (w.get j).1 = k then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [countIdx_eq_card_filter_get, Finset.card_filter]
  rw [h1, Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ.filter (fun k : Fin n => c ≤ k.val ∧ k.val ≤ v))
    (w.get j).1 (fun _ => (1 : ℕ))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcond : (c ≤ (w.get j).1.val ∧ (w.get j).1.val ≤ v) ↔ c ≤ (w.get j).1.val :=
    ⟨fun h => h.1, fun h => ⟨h, hw_le j⟩⟩
  simp only [hcond]

private theorem isOrdered_iff_get_le {n : ℕ} (w : Word n) :
    w.IsOrdered ↔ ∀ j₁ j₂ : Fin w.length, j₁ ≤ j₂ → (w.get j₂).1 ≤ (w.get j₁).1 := by
  induction w with
  | nil =>
    simp only [Word.IsOrdered, _root_.List.map_nil, _root_.List.Pairwise.nil, true_iff]
    intro j₁
    exact Fin.elim0 j₁
  | cons a tail ih =>
    simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons]
    constructor
    · rintro ⟨hhead, htail⟩ j₁ j₂
      have htail' := ih.mp htail
      refine Fin.cases ?_ ?_ j₁
      · intro _
        refine Fin.cases ?_ ?_ j₂
        · exact le_rfl
        · intro i₂
          exact hhead (tail.get i₂).1
            (_root_.List.mem_map.mpr ⟨tail.get i₂, get_mem_list tail i₂, rfl⟩)
      · intro i₁
        refine Fin.cases ?_ ?_ j₂
        · intro hj_bad
          exact False.elim (Nat.not_succ_le_zero i₁.val hj_bad)
        · intro i₂ hj_succ
          exact htail' i₁ i₂ (Fin.succ_le_succ_iff.mp hj_succ)
    · intro h
      refine ⟨?_, ih.mpr fun i₁ i₂ hi => h i₁.succ i₂.succ (Fin.succ_le_succ_iff.mpr hi)⟩
      intro y hy
      rcases _root_.List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases exists_fin_get_of_mem hx with ⟨i, rfl⟩
      exact h 0 i.succ (Fin.zero_le _)

private theorem card_filter_lt_eq {L : ℕ} (m : ℕ) (hm : m ≤ L) :
    (Finset.univ.filter (fun a : Fin L => a.val < m)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmL : m < L := hm
    have hsplit : ∀ a : Fin L,
        (if a.val < m + 1 then (1 : ℕ) else 0) =
          (if a.val < m then (1 : ℕ) else 0) + (if (⟨m, hmL⟩ : Fin L) = a then (1 : ℕ) else 0) := by
      intro a
      by_cases ha : (⟨m, hmL⟩ : Fin L) = a
      · subst ha
        simp
      · have hne : a.val ≠ m := fun hval => ha (Fin.ext hval.symm)
        have hiff : (a.val < m + 1) ↔ (a.val < m) := by omega
        simp [ha, hiff]
    rw [Finset.card_filter]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ih (Nat.le_of_lt hmL),
      Finset.sum_ite_eq Finset.univ (⟨m, hmL⟩ : Fin L) (fun _ => (1 : ℕ))]
    simp

private theorem downward_closed_iff_lt_card {L : ℕ} (Q : Fin L → Prop) [DecidablePred Q]
    (hQ : ∀ a b : Fin L, a ≤ b → Q b → Q a) (j : Fin L) :
    Q j ↔ j.val < (Finset.univ.filter Q).card := by
  constructor
  · intro hj
    have hsub : Finset.univ.filter (fun a : Fin L => a.val < j.val + 1) ⊆
        Finset.univ.filter Q := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hQ a j (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp ha)) hj
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_eq (j.val + 1) j.isLt] at hle
    exact hle
  · intro hlt
    by_contra hnj
    have hsub : Finset.univ.filter Q ⊆
        Finset.univ.filter (fun a : Fin L => a.val < j.val) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      by_contra hge
      have hja : j ≤ a := Fin.le_iff_val_le_val.mpr (Nat.not_lt.mp hge)
      exact hnj (hQ j a hja ha)
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_eq j.val (Nat.le_of_lt j.isLt)] at hle
    omega

private theorem exists_step_interval (T : ℕ → ℕ) {a b x : ℕ}
    (hx_lo : T (b + 1) ≤ x) (hx_hi : x < T a) (hab : a ≤ b) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ T (m + 1) ≤ x ∧ x < T m := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨0, le_rfl, le_rfl, hx_lo, hx_hi⟩
  | succ b ih =>
    by_cases h : x < T (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hx_lo, h⟩
    · have hge : T (b + 1) ≤ x := Nat.not_lt.mp h
      have hab' : a ≤ b := by
        by_contra hnot
        have heq : a = b + 1 := by omega
        subst heq
        exact h hx_hi
      rcases ih hge hab' with ⟨m, ham, hmb, hlo, hhi⟩
      exact ⟨m, ham, by omega, hlo, hhi⟩

/-- [c84:aux:W1-ordered-equiv] A `(v + 1)`-word satisfies Catlin's block-index conditions
`(2.4)`–`(2.5)` if and only if its letter indices are nonincreasing (`Word.IsOrdered`). -/
theorem orderedIff {n p v : ℕ} (hv : v < n) {w : Word n}
    (hw : w.IsStepWord p ⟨v, hv⟩) :
    ((∀ j : Fin w.length, j.val < w.countIdx ⟨v, hv⟩ → (w.get j).1 = ⟨v, hv⟩) ∧
      (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        ∀ j : Fin w.length,
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val < k.val ∧ k.val ≤ v),
            w.countIdx k) ≤ j.val →
          j.val <
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val ≤ v),
              w.countIdx k) →
          (w.get j).1 = i)) ↔
      w.IsOrdered := by
  have hrange : ∀ j : Fin w.length, p + 1 ≤ (w.get j).1.val ∧ (w.get j).1.val ≤ v :=
    fun j => hw.2 (w.get j) (get_mem_list w j)
  let S_gt : ℕ → ℕ := fun m =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => m < k.val ∧ k.val ≤ v), w.countIdx k
  let S_ge : ℕ → ℕ := fun m =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val ≤ v), w.countIdx k
  have step1 :
      (S_gt v = 0 ∧ S_ge v = w.countIdx ⟨v, hv⟩) ∧
      (∀ c : ℕ, S_ge c = (Finset.univ.filter (fun j : Fin w.length => c ≤ (w.get j).1.val)).card) ∧
      (∀ c : ℕ, S_gt c = S_ge (c + 1)) ∧
      (∀ i₁ i₂ : Fin n, i₁ < i₂ → S_ge i₂.val ≤ S_gt i₁.val) ∧
      (∀ j : Fin w.length, ∃ i : Fin n,
        p + 1 ≤ i.val ∧ i.val ≤ v ∧ S_gt i.val ≤ j.val ∧ j.val < S_ge i.val) := by
    have hgt_v : S_gt v = 0 := by
      have hemp : Finset.univ.filter (fun k : Fin n => v < k.val ∧ k.val ≤ v) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      simp [S_gt, hemp]
    have hge_v : S_ge v = w.countIdx ⟨v, hv⟩ := by
      have hsing : Finset.univ.filter (fun k : Fin n => v ≤ k.val ∧ k.val ≤ v) = {⟨v, hv⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      simp [S_ge, hsing]
    have hge_card :
        ∀ c : ℕ, S_ge c = (Finset.univ.filter (fun j : Fin w.length => c ≤ (w.get j).1.val)).card :=
      fun c => sum_countIdx_ge_eq_card (fun j => (hrange j).2) c
    have hgt_eq_ge_succ : ∀ c : ℕ, S_gt c = S_ge (c + 1) := fun _ => rfl
    have hsep : ∀ i₁ i₂ : Fin n, i₁ < i₂ → S_ge i₂.val ≤ S_gt i₁.val := by
      intro i₁ i₂ hi
      apply Finset.sum_le_sum_of_subset
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hilt : i₁.val < i₂.val := hi
      omega
    have hpart : ∀ j : Fin w.length, ∃ i : Fin n,
        p + 1 ≤ i.val ∧ i.val ≤ v ∧ S_gt i.val ≤ j.val ∧ j.val < S_ge i.val := by
      intro j
      have hpv : p + 1 ≤ v := by
        have hlen : 2 ≤ w.length := hw.1
        have h0 := hrange ⟨0, by omega⟩
        omega
      have h_top : S_ge (v + 1) ≤ j.val := by
        rw [← hgt_eq_ge_succ v, hgt_v]
        exact Nat.zero_le _
      have h_bot : j.val < S_ge (p + 1) := by
        rw [hge_card (p + 1)]
        have huniv :
            Finset.univ.filter (fun idx : Fin w.length => p + 1 ≤ (w.get idx).1.val) =
              Finset.univ := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (hrange idx).1
        rw [huniv, Finset.card_univ, Fintype.card_fin]
        exact j.isLt
      rcases exists_step_interval S_ge h_top h_bot hpv with ⟨m, hpm, hmv, hlo, hhi⟩
      exact ⟨⟨m, by omega⟩, hpm, hmv, hlo, hhi⟩
    exact ⟨⟨hgt_v, hge_v⟩, hge_card, hgt_eq_ge_succ, hsep, hpart⟩
  have step2 :
      ((∀ j : Fin w.length, j.val < w.countIdx ⟨v, hv⟩ → (w.get j).1 = ⟨v, hv⟩) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ∀ j : Fin w.length, S_gt i.val ≤ j.val → j.val < S_ge i.val → (w.get j).1 = i)) →
      w.IsOrdered := by
    rintro ⟨h24, h25⟩
    have hblock : ∀ i : Fin n, p + 1 ≤ i.val → i.val ≤ v →
        ∀ j : Fin w.length, S_gt i.val ≤ j.val → j.val < S_ge i.val → (w.get j).1 = i := by
      intro i hpi hiv j hlo hhi
      rcases eq_or_lt_of_le hiv with heq | hlt
      · have hi_eq : i = ⟨v, hv⟩ := Fin.ext heq
        subst hi_eq
        rw [step1.1.2] at hhi
        exact h24 j hhi
      · exact h25 i hpi hlt j hlo hhi
    rw [isOrdered_iff_get_le]
    intro j₁ j₂ hj
    rcases step1.2.2.2.2 j₁ with ⟨i₁, hpi₁, hvi₁, hlo₁, hhi₁⟩
    rcases step1.2.2.2.2 j₂ with ⟨i₂, hpi₂, hvi₂, hlo₂, hhi₂⟩
    rw [hblock i₁ hpi₁ hvi₁ j₁ hlo₁ hhi₁, hblock i₂ hpi₂ hvi₂ j₂ hlo₂ hhi₂]
    by_contra hnot
    have hlt : i₁ < i₂ := lt_of_not_ge hnot
    have hsep : S_ge i₂.val ≤ S_gt i₁.val := step1.2.2.2.1 i₁ i₂ hlt
    have hj_le : j₁.val ≤ j₂.val := hj
    omega
  have step3 :
      w.IsOrdered →
      ((∀ j : Fin w.length, j.val < w.countIdx ⟨v, hv⟩ → (w.get j).1 = ⟨v, hv⟩) ∧
        (∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
          ∀ j : Fin w.length, S_gt i.val ≤ j.val → j.val < S_ge i.val → (w.get j).1 = i)) := by
    intro hord
    have hmono := (isOrdered_iff_get_le w).mp hord
    have hcard_iff : ∀ (c : ℕ) (j : Fin w.length), c ≤ (w.get j).1.val ↔ j.val < S_ge c := by
      intro c j
      rw [step1.2.1 c]
      refine downward_closed_iff_lt_card (Q := fun idx : Fin w.length => c ≤ (w.get idx).1.val) ?_ j
      intro a b hab hb
      have hba : (w.get b).1.val ≤ (w.get a).1.val := hmono a b hab
      omega
    constructor
    · intro j hj
      rw [← step1.1.2, ← hcard_iff v j] at hj
      have hle : (w.get j).1.val ≤ v := (hrange j).2
      exact Fin.ext (show (w.get j).1.val = v by omega)
    · intro i _ _ j hlo hhi
      rw [step1.2.2.1 i.val] at hlo
      have hge : i.val ≤ (w.get j).1.val := (hcard_iff i.val j).mpr hhi
      have hnot_gt : ¬ (i.val + 1 ≤ (w.get j).1.val) := by
        rw [hcard_iff (i.val + 1) j]
        omega
      exact Fin.ext (by omega)
  exact ⟨step2, step3⟩

end Catlin.C84

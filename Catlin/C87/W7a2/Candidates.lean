import Catlin.C87.W7a2.EnvelopeT
import Catlin.C87.W7a2.DeltaFiveOne

/-!
# Catlin.C87.W7a2.Candidates

Candidate next weights `𝒞 = E_{v+1}(Λ_v) ∩ [λ̃_v, T]`, their strictly increasing enumeration
`λ^1 < ⋯ < λ^N`, candidate scales `s_i = δ((Λ_v, λ^i))`, and attaining index sets `S_i`
(blueprint convention `c87:conv:W7a-candidates`, Catlin 1987, (5.17)–(5.18), p. 163):

* `candidateSet T Λ = Eset Λ ∩ Set.Icc (tildeLam Λ) (T : ℝ)` (`𝒞`).
* `candidates T Λ : List ℝ`: strictly increasing enumeration `[λ^1, …, λ^N]` of `candidateSet T Λ`
  (`[]` on out-of-domain inputs where `candidateSet T Λ` is infinite).
* `candidateCount T Λ = (candidates T Λ).length` (`N`).
* `candidateLam T Λ i` (`λ^{i+1}` for `0`-based `i : Fin N`) and
  `candidateSeq T Λ i = Λ ++ [candidateLam T Λ i]` (`(Λ_v, λ^{i+1})`).
* `candidateScale n q T δ₀ Λ i = deltaScale n q T δ₀ (candidateSeq T Λ i)` (`s_{i+1}`).
* `candidateMinSet q T δ₀ Λ r₁ i : Finset (Fin N)`:
  `S_{i+1} = {j : Fin N | D^{(T)}(s_{i+1}) = τ^{(T)}(λ^{j+1}, s_{i+1})}`.
* Complete API: finiteness, `Pairwise (· < ·)`, `StrictMono`, endpoint formulas `λ^1 = λ̃_v` and
  `λ^N = T`, `Γ'(T)` membership, strict monotonicity of `s_i`, `(5.6')` scale bounds, and
  `Sec5Standing` wrappers.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Candidate weight set `𝒞 := E_{v+1}(Λ_v) ∩ [λ̃_v, T]` (`c87:conv:W7a-candidates`). -/
def candidateSet (T : ℕ) (Λ : _root_.List ℝ) : Set ℝ :=
  Eset Λ ∩ Set.Icc (tildeLam Λ) (T : ℝ)

/-- [c87:conv:W7a-candidates] The strictly increasing list `[λ^1, …, λ^N]` enumerating the finite
set `𝒞 := E_{v+1}(Λ_v) ∩ [λ̃_v, T]` of candidate next weights (Catlin 1987, (5.17)–(5.18), p. 163;
`[]` on out-of-domain inputs where `𝒞` is infinite). -/
noncomputable def candidates (T : ℕ) (Λ : _root_.List ℝ) : _root_.List ℝ :=
  open Classical in
  if h : (candidateSet T Λ).Finite then h.toFinset.sort (· ≤ ·) else []

/-- Number `N` of candidate weights in `candidates T Λ` (`c87:conv:W7a-candidates`). -/
noncomputable def candidateCount (T : ℕ) (Λ : _root_.List ℝ) : ℕ :=
  (candidates T Λ).length

/-- The `(i + 1)`-th candidate weight `λ^{i+1}` (`0`-based `i : Fin (candidateCount T Λ)`,
`c87:conv:W7a-candidates`). -/
noncomputable def candidateLam (T : ℕ) (Λ : _root_.List ℝ) (i : Fin (candidateCount T Λ)) : ℝ :=
  (candidates T Λ)[i.val]'i.isLt

/-- Extended multitype `(Λ_v, λ^{i+1})` for `0`-based `i : Fin (candidateCount T Λ)`
(`c87:conv:W7a-candidates`). -/
noncomputable def candidateSeq (T : ℕ) (Λ : _root_.List ℝ)
    (i : Fin (candidateCount T Λ)) : _root_.List ℝ :=
  Λ ++ [candidateLam T Λ i]

/-- Candidate evaluation scale `s_{i+1} := δ((Λ_v, λ^{i+1}))` for `0`-based
`i : Fin (candidateCount T Λ)` (`c87:conv:W7a-candidates`, Catlin (5.17)). -/
noncomputable def candidateScale (n q T : ℕ) (δ₀ : ℝ) (Λ : _root_.List ℝ)
    (i : Fin (candidateCount T Λ)) : ℝ :=
  deltaScale n q T δ₀ (candidateSeq T Λ i)

/-- Attaining candidate-index set
`S_{i+1} := {j ∈ Fin N : D^{(T)}(s_{i+1}) = τ^{(T)}(λ^{j+1}, s_{i+1})}` for `0`-based
`i : Fin (candidateCount T Λ)` (`c87:conv:W7a-candidates`, Catlin (5.18)). -/
noncomputable def candidateMinSet {n : ℕ} (q T : ℕ) (δ₀ : ℝ) (Λ : _root_.List ℝ)
    (r₁ : Cn n → ℝ) (i : Fin (candidateCount T Λ)) : Finset (Fin (candidateCount T Λ)) :=
  open Classical in
  Finset.univ.filter fun j =>
    envelopeT T Λ r₁ (candidateScale n q T δ₀ Λ i) =
      tauT T Λ r₁ (candidateLam T Λ j) (candidateScale n q T δ₀ Λ i)

section CandidatesAPI

@[simp] theorem mem_candidateSet_iff {T : ℕ} {Λ : _root_.List ℝ} {lam : ℝ} :
    lam ∈ candidateSet T Λ ↔ lam ∈ Eset Λ ∧ tildeLam Λ ≤ lam ∧ lam ≤ (T : ℝ) := by
  simp [candidateSet, Set.mem_Icc]

theorem candidateSet_eq_empty_of_lt {T : ℕ} {Λ : _root_.List ℝ} (hlt : (T : ℝ) < tildeLam Λ) :
    candidateSet T Λ = ∅ := by
  ext lam
  simp only [mem_candidateSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h1 h2
  linarith

@[simp] theorem candidateSet_zero (Λ : _root_.List ℝ) :
    candidateSet 0 Λ = ∅ :=
  candidateSet_eq_empty_of_lt (by simpa using lt_of_lt_of_le zero_lt_two (two_le_tildeLam Λ))

theorem candidateSet_finite_of_pos {Λ : _root_.List ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 < Λ[i]'hi) (T : ℕ) :
    (candidateSet T Λ).Finite :=
  (Eset_inter_Iic_finite hpos (T : ℝ)).subset fun _ h => ⟨h.1, h.2.2⟩

theorem candidateSet_finite_of_mem_GammaPrime {n q T' : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T') (T : ℕ) :
    (candidateSet T Λ).Finite :=
  candidateSet_finite_of_pos (fun i hi _ => entry_pos_of_mem_GammaPrime hΛ i hi) T

/-- `candidates T Λ` is strictly increasing (`Pairwise (· < ·)`) unconditionally for all `T, Λ`. -/
theorem candidates_pairwise_lt (T : ℕ) (Λ : _root_.List ℝ) :
    (candidates T Λ).Pairwise (· < ·) := by
  classical
  unfold candidates
  split_ifs with hfin
  · have hle : (hfin.toFinset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      hfin.toFinset.pairwise_sort (· ≤ ·)
    have hnd : (hfin.toFinset.sort (· ≤ ·)).Pairwise (· ≠ ·) :=
      hfin.toFinset.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  · exact _root_.List.Pairwise.nil

theorem candidates_nodup (T : ℕ) (Λ : _root_.List ℝ) :
    (candidates T Λ).Nodup :=
  (candidates_pairwise_lt T Λ).imp fun h => ne_of_lt h

theorem mem_candidates_iff_of_finite {T : ℕ} {Λ : _root_.List ℝ}
    (hfin : (candidateSet T Λ).Finite) {lam : ℝ} :
    lam ∈ candidates T Λ ↔ lam ∈ candidateSet T Λ := by
  classical
  simp [candidates, hfin]

theorem mem_candidates_iff_of_pos {T : ℕ} {Λ : _root_.List ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 < Λ[i]'hi) {lam : ℝ} :
    lam ∈ candidates T Λ ↔ lam ∈ candidateSet T Λ :=
  mem_candidates_iff_of_finite (candidateSet_finite_of_pos hpos T)

theorem mem_candidates_iff_of_mem_GammaPrime {n q T' T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T') {lam : ℝ} :
    lam ∈ candidates T Λ ↔ lam ∈ candidateSet T Λ :=
  mem_candidates_iff_of_finite (candidateSet_finite_of_mem_GammaPrime hΛ T)

@[simp] theorem candidates_zero (Λ : _root_.List ℝ) :
    candidates 0 Λ = [] := by
  have hfin : (candidateSet 0 Λ).Finite := by rw [candidateSet_zero]; exact Set.finite_empty
  apply _root_.List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rw [mem_candidates_iff_of_finite hfin, candidateSet_zero] at hx
  exact hx

private theorem eq_of_pairwise_lt_iff_mem :
    ∀ {l₁ l₂ : _root_.List ℝ},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x : ℝ, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => False.elim ((_root_.List.not_mem_nil) ((hmem b).mpr (by simp)))
  | a :: _, [], _, _, hmem => False.elim ((_root_.List.not_mem_nil) ((hmem a).mp (by simp)))
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    rw [_root_.List.pairwise_cons] at hp₁ hp₂
    have ha_in₂ : a ∈ b :: t₂ := (hmem a).mp (by simp)
    have hb_in₁ : b ∈ a :: t₁ := (hmem b).mpr (by simp)
    have hab : a = b := by
      simp only [_root_.List.mem_cons] at ha_in₂ hb_in₁
      rcases ha_in₂ with rfl | hat₂
      · rfl
      · rcases hb_in₁ with rfl | hbt₁
        · rfl
        · exfalso
          exact lt_asymm (hp₁.1 b hbt₁) (hp₂.1 a hat₂)
    subst hab
    congr 1
    refine eq_of_pairwise_lt_iff_mem hp₁.2 hp₂.2 fun x => ?_
    constructor
    · intro hxt₁
      have hx₂ : x ∈ a :: t₂ := (hmem x).mp (by simp [hxt₁])
      simp only [_root_.List.mem_cons] at hx₂
      rcases hx₂ with rfl | hxt₂
      · exact False.elim ((lt_irrefl x) (hp₁.1 x hxt₁))
      · exact hxt₂
    · intro hxt₂
      have hx₁ : x ∈ a :: t₁ := (hmem x).mpr (by simp [hxt₂])
      simp only [_root_.List.mem_cons] at hx₁
      rcases hx₁ with rfl | hxt₁
      · exact False.elim ((lt_irrefl x) (hp₂.1 x hxt₂))
      · exact hxt₁

/-- Uniqueness characterization of `candidates T Λ`: any strictly increasing list with the same
membership equals `candidates T Λ`. -/
theorem candidates_eq_of_pairwise_lt {T : ℕ} {Λ l : _root_.List ℝ}
    (hfin : (candidateSet T Λ).Finite) (hp : l.Pairwise (· < ·))
    (hmem : ∀ x : ℝ, x ∈ l ↔ x ∈ candidateSet T Λ) :
    candidates T Λ = l :=
  eq_of_pairwise_lt_iff_mem (candidates_pairwise_lt T Λ) hp fun x =>
    (mem_candidates_iff_of_finite hfin).trans (hmem x).symm

theorem candidateLam_strictMono (T : ℕ) (Λ : _root_.List ℝ) :
    StrictMono (candidateLam T Λ) := by
  intro i j hij
  exact (_root_.List.pairwise_iff_getElem.mp (candidates_pairwise_lt T Λ))
    i.val j.val i.isLt j.isLt hij

theorem candidateLam_injective (T : ℕ) (Λ : _root_.List ℝ) :
    Function.Injective (candidateLam T Λ) :=
  (candidateLam_strictMono T Λ).injective

theorem candidateLam_mem_candidates (T : ℕ) (Λ : _root_.List ℝ)
    (i : Fin (candidateCount T Λ)) :
    candidateLam T Λ i ∈ candidates T Λ :=
  _root_.List.getElem_mem i.isLt

theorem candidateLam_mem_candidateSet (T : ℕ) (Λ : _root_.List ℝ)
    (i : Fin (candidateCount T Λ)) :
    candidateLam T Λ i ∈ candidateSet T Λ := by
  classical
  have hmem := candidateLam_mem_candidates T Λ i
  unfold candidates at hmem
  split_ifs at hmem with hfin
  · exact (Set.Finite.mem_toFinset hfin).mp ((Finset.mem_sort (· ≤ ·)).mp hmem)
  · simp at hmem

theorem candidateLam_mem_Eset (T : ℕ) (Λ : _root_.List ℝ) (i : Fin (candidateCount T Λ)) :
    candidateLam T Λ i ∈ Eset Λ :=
  (candidateLam_mem_candidateSet T Λ i).1

theorem tildeLam_le_candidateLam (T : ℕ) (Λ : _root_.List ℝ) (i : Fin (candidateCount T Λ)) :
    tildeLam Λ ≤ candidateLam T Λ i :=
  (candidateLam_mem_candidateSet T Λ i).2.1

theorem candidateLam_le_T (T : ℕ) (Λ : _root_.List ℝ) (i : Fin (candidateCount T Λ)) :
    candidateLam T Λ i ≤ (T : ℝ) :=
  (candidateLam_mem_candidateSet T Λ i).2.2

theorem candidateSeq_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q)
    (i : Fin (candidateCount T Λ)) :
    candidateSeq T Λ i ∈ GammaPrime n q T :=
  (append_mem_GammaPrime_iff hΛ hv (candidateLam T Λ i)).mpr
    (candidateLam_mem_candidateSet T Λ i)

private theorem append_singleton_lt_append_singleton :
    ∀ (Λ : _root_.List ℝ) {a b : ℝ}, a < b → Λ ++ [a] < Λ ++ [b]
  | [], _, _, hab => _root_.List.Lex.rel hab
  | _ :: t, _, _, hab => _root_.List.Lex.cons (append_singleton_lt_append_singleton t hab)

theorem candidateSeq_strictMono (T : ℕ) (Λ : _root_.List ℝ) :
    StrictMono (candidateSeq T Λ) := by
  intro i j hij
  exact append_singleton_lt_append_singleton Λ (candidateLam_strictMono T Λ hij)

/-- Endpoint memberships `λ̃_v ∈ candidates T Λ` and `T ∈ candidates T Λ` whenever `2 ≤ T` and
`Λ ∈ GammaPrime n q T` (`c87:aux:W7a-candidates-facts` (1)). -/
theorem tildeLam_mem_candidates {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    tildeLam Λ ∈ candidates T Λ := by
  rw [mem_candidates_iff_of_mem_GammaPrime hΛ]
  exact ⟨tildeLam_mem_Eset_of_mem_GammaPrime hΛ, ⟨le_rfl, tildeLam_le_T_of_mem_GammaPrime hT hΛ⟩⟩

theorem natCast_T_mem_candidates {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    (T : ℝ) ∈ candidates T Λ := by
  rw [mem_candidates_iff_of_mem_GammaPrime hΛ]
  exact ⟨natCast_mem_Eset Λ (by omega), ⟨tildeLam_le_T_of_mem_GammaPrime hT hΛ, le_rfl⟩⟩

theorem one_le_candidateCount {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    1 ≤ candidateCount T Λ := by
  have hmem := tildeLam_mem_candidates hT hΛ
  have hne : candidates T Λ ≠ [] := fun hnil => by rw [hnil] at hmem; simp at hmem
  exact _root_.List.length_pos_iff.mpr hne

theorem two_le_candidateCount_of_lt {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (hlt : tildeLam Λ < (T : ℝ)) :
    2 ≤ candidateCount T Λ := by
  have hm1 := tildeLam_mem_candidates hT hΛ
  have hm2 := natCast_T_mem_candidates hT hΛ
  obtain ⟨i, hi_lt, hi_eq⟩ := _root_.List.mem_iff_getElem.mp hm1
  obtain ⟨j, hj_lt, hj_eq⟩ := _root_.List.mem_iff_getElem.mp hm2
  have hij_ne : i ≠ j := by
    intro heq
    subst heq
    rw [hi_eq] at hj_eq
    linarith
  unfold candidateCount
  omega

/-- First candidate weight equals `λ̃_v` (`λ^1 = λ̃_v`, `c87:aux:W7a-candidates-facts` (1)). -/
theorem candidateLam_zero_eq_tildeLam {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    candidateLam T Λ ⟨0, one_le_candidateCount hT hΛ⟩ = tildeLam Λ := by
  apply le_antisymm
  · obtain ⟨k, hk_lt, hk_eq⟩ := _root_.List.mem_iff_getElem.mp (tildeLam_mem_candidates hT hΛ)
    have hle : candidateLam T Λ ⟨0, one_le_candidateCount hT hΛ⟩ ≤
        candidateLam T Λ ⟨k, hk_lt⟩ :=
      (candidateLam_strictMono T Λ).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
    exact hle.trans_eq hk_eq
  · exact tildeLam_le_candidateLam T Λ _

/-- Last candidate weight equals `T` (`λ^N = T`, `c87:aux:W7a-candidates-facts` (1)). -/
theorem candidateLam_last_eq_T {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    candidateLam T Λ
        ⟨candidateCount T Λ - 1, Nat.sub_lt (one_le_candidateCount hT hΛ) Nat.one_pos⟩ =
      (T : ℝ) := by
  apply le_antisymm
  · exact candidateLam_le_T T Λ _
  · obtain ⟨k, hk_lt, hk_eq⟩ := _root_.List.mem_iff_getElem.mp (natCast_T_mem_candidates hT hΛ)
    have hk_le : k ≤ candidateCount T Λ - 1 := by
      unfold candidateCount
      omega
    have hle : candidateLam T Λ ⟨k, hk_lt⟩ ≤
        candidateLam T Λ
          ⟨candidateCount T Λ - 1, Nat.sub_lt (one_le_candidateCount hT hΛ) Nat.one_pos⟩ :=
      (candidateLam_strictMono T Λ).monotone (Fin.mk_le_mk.mpr hk_le)
    exact hk_eq.symm.trans_le hle

/-- Strict monotonicity `s_1 < s_2 < ⋯ < s_N` (`c87:aux:W7a-candidates-facts` (2)). -/
theorem candidateScale_strictMono {n q T : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q) :
    StrictMono (candidateScale n q T δ₀ Λ) := by
  intro i j hij
  exact deltaScale_lt_of_lt hT hn hδ₀_pos hδ₀_lt
    (subset_GammaT n q T (candidateSeq_mem_GammaPrime hΛ hv j))
    (candidateSeq_strictMono T Λ hij)

/-- Every candidate scale `s_i` satisfies `(5.6')`:
`δ((Λ_v, λ̃_v)) ≤ s_i ≤ δ(Λ_v⁺)` (`c87:aux:W7a-candidates-facts` (2)). -/
theorem candidateScale_bounds {n q T : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q)
    (i : Fin (candidateCount T Λ)) :
    deltaScale n q T δ₀ (Λ ++ [tildeLam Λ]) ≤ candidateScale n q T δ₀ Λ i ∧
    candidateScale n q T δ₀ Λ i ≤ deltaScale n q T δ₀ (seqPlus T Λ) := by
  constructor
  · rcases eq_or_lt_of_le (tildeLam_le_candidateLam T Λ i) with heq | hlt
    · unfold candidateScale candidateSeq
      rw [← heq]
    · exact (deltaScale_lt_of_lt hT hn hδ₀_pos hδ₀_lt
        (subset_GammaT n q T (candidateSeq_mem_GammaPrime hΛ hv i))
        (append_singleton_lt_append_singleton Λ hlt)).le
  · rcases eq_or_lt_of_le (candidateLam_le_T T Λ i) with heq | hlt
    · unfold candidateScale candidateSeq seqPlus
      rw [heq]
    · exact (deltaScale_lt_of_lt hT hn hδ₀_pos hδ₀_lt
        (seqPlus_mem_GammaT hΛ)
        (append_singleton_lt_append_singleton Λ hlt)).le

theorem candidateScale_pos {n q T : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (Λ : _root_.List ℝ)
    (i : Fin (candidateCount T Λ)) :
    0 < candidateScale n q T δ₀ Λ i :=
  deltaScale_pos hδ₀ _

@[simp] theorem mem_candidateMinSet_iff {n q T : ℕ} {δ₀ : ℝ} {Λ : _root_.List ℝ}
    {r₁ : Cn n → ℝ} {i j : Fin (candidateCount T Λ)} :
    j ∈ candidateMinSet q T δ₀ Λ r₁ i ↔
      envelopeT T Λ r₁ (candidateScale n q T δ₀ Λ i) =
        tauT T Λ r₁ (candidateLam T Λ j) (candidateScale n q T δ₀ Λ i) := by
  simp [candidateMinSet]

end CandidatesAPI

namespace Sec5Standing

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Candidate list `candidates S.T H.Λ` for `H : Sec5Standing S B p v` (`c87:conv:W7a-candidates`). -/
noncomputable def candList (H : Sec5Standing S B p v) : _root_.List ℝ :=
  candidates S.T H.Λ

/-- Candidate count `N = candidateCount S.T H.Λ` (`c87:conv:W7a-candidates`). -/
noncomputable def candCount (H : Sec5Standing S B p v) : ℕ :=
  candidateCount S.T H.Λ

/-- `(i + 1)`-th candidate weight `λ^{i+1}` (`0`-based `i : Fin H.candCount`). -/
noncomputable def candLam (H : Sec5Standing S B p v) (i : Fin H.candCount) : ℝ :=
  candidateLam S.T H.Λ i

/-- `(i + 1)`-th extended sequence `(Λ_v, λ^{i+1})` (`0`-based `i : Fin H.candCount`). -/
noncomputable def candSeq (H : Sec5Standing S B p v) (i : Fin H.candCount) : _root_.List ℝ :=
  candidateSeq S.T H.Λ i

/-- `(i + 1)`-th candidate scale `s_{i+1} = δ((Λ_v, λ^{i+1}))` (`0`-based `i : Fin H.candCount`). -/
noncomputable def candScale (H : Sec5Standing S B p v) (i : Fin H.candCount) : ℝ :=
  candidateScale n S.q S.T S.δ₀ H.Λ i

/-- `(i + 1)`-th attaining candidate-index set `S_{i+1}` (`0`-based `i : Fin H.candCount`). -/
noncomputable def candMinSet (H : Sec5Standing S B p v)
    (i : Fin H.candCount) : Finset (Fin H.candCount) :=
  candidateMinSet S.q S.T S.δ₀ H.Λ H.r1 i

end Sec5Standing

end Catlin.C87

import Catlin.C87.W7a2.Sec5Standing

/-!
# Catlin.C87.W7a2.Eset

The set `E_{v+1}(Λ_v)` of admissible next weights and integer representations
(blueprint definition `c87:def:E-set`, Catlin 1987, p. 160):

* `IsEsetRep Λ lam a aLast`: `0 < lam`, `1 ≤ aLast`, and
  `(∑_{1 ≤ i < Λ.length} a_i / Λ[i]) + aLast / lam = 1` (`0`-based `1 ≤ i < v` corresponds to
  blueprint `2 ≤ k ≤ v`, and `aLast` corresponds to `a_{v+1}`).
* `Eset Λ`: the set `E_{v+1}(Λ_v)` of `λ > 0` admitting an integer representation `(a; a_{v+1})`.
* Bridges to `HasAdmArray` and `GammaPrime`, integer memberships (`natCast_mem_Eset`,
  `Eset_of_length_le_one`), multi-index weight ratios `b(ν) / (1 - a(ν))`, `λ_v` and `λ̃_v`
  memberships, characterization `Λ ++ [lam] ∈ GammaPrime n q T ↔ lam ∈ Eset Λ ∩ [λ̃_v, T]`, and
  bounded-above finiteness `(Eset Λ ∩ Set.Iic B).Finite`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Integer representation `(a_2, …, a_v; a_{v+1})` of `lam > 0` with respect to `Λ`
(`c87:def:E-set`): `0`-based indices `1 ≤ i < Λ.length` store `a_2, …, a_v ∈ ℕ`, and `aLast`
stores `a_{v+1} ≥ 1`. -/
def IsEsetRep (Λ : _root_.List ℝ) (lam : ℝ) (a : ℕ → ℕ) (aLast : ℕ) : Prop :=
  0 < lam ∧ 1 ≤ aLast ∧
    (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) + (aLast : ℝ) / lam = 1

/-- [c87:def:E-set] The set `E_{v+1}(Λ_v)` of positive real weights `λ > 0` for which there exist
integers `a_2, …, a_v ≥ 0` and `a_{v+1} ≥ 1` with `∑_{k=2}^v a_k / λ_k + a_{v+1} / λ = 1`
(Catlin 1987, p. 160). -/
def Eset (Λ : _root_.List ℝ) : Set ℝ :=
  {lam : ℝ | ∃ (a : ℕ → ℕ) (aLast : ℕ), IsEsetRep Λ lam a aLast}

section EsetAPI

private theorem list_getD_eq_getElem_real (l : _root_.List ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [hi]

private theorem getLastD_eq_getLast_real (l : _root_.List ℝ) (d : ℝ) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih (_root_.List.cons_ne_nil b u)

@[simp] theorem mem_Eset_iff {Λ : _root_.List ℝ} {lam : ℝ} :
    lam ∈ Eset Λ ↔ ∃ (a : ℕ → ℕ) (aLast : ℕ), IsEsetRep Λ lam a aLast := Iff.rfl

theorem IsEsetRep.lam_pos {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast : ℕ}
    (h : IsEsetRep Λ lam a aLast) : 0 < lam := h.1

theorem IsEsetRep.one_le_aLast {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast : ℕ}
    (h : IsEsetRep Λ lam a aLast) : 1 ≤ aLast := h.2.1

theorem IsEsetRep.sum_eq_one {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast : ℕ}
    (h : IsEsetRep Λ lam a aLast) :
    (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) + (aLast : ℝ) / lam = 1 := h.2.2

theorem pos_of_mem_Eset {Λ : _root_.List ℝ} {lam : ℝ} (h : lam ∈ Eset Λ) : 0 < lam := by
  rcases h with ⟨_, _, hrep⟩
  exact hrep.lam_pos

/-- Every positive integer `k ≥ 1` belongs to `Eset Λ` with representation `(0, …, 0; k)`
(giving `T ∈ Eset Λ` in `c87:aux:W7a-E-members` (2)). -/
theorem natCast_isEsetRep (Λ : _root_.List ℝ) {k : ℕ} (hk : 1 ≤ k) :
    IsEsetRep Λ (k : ℝ) 0 k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine ⟨hk_pos, hk, ?_⟩
  simp [div_self hk_pos.ne']

theorem natCast_mem_Eset (Λ : _root_.List ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ∈ Eset Λ :=
  ⟨0, k, natCast_isEsetRep Λ hk⟩

theorem one_mem_Eset (Λ : _root_.List ℝ) : (1 : ℝ) ∈ Eset Λ := by
  simpa using natCast_mem_Eset Λ le_rfl

theorem Eset_nonempty (Λ : _root_.List ℝ) : (Eset Λ).Nonempty :=
  ⟨1, one_mem_Eset Λ⟩

/-- When `Λ.length ≤ 1` (in particular for `Λ = [1]` and junk `Λ = []`), `Eset Λ` is the set of
positive integers `{k : ℕ | 1 ≤ k}` (`c87:aux:W7a-envelope-counterexample` (3)). -/
theorem Eset_of_length_le_one {Λ : _root_.List ℝ} (hlen : Λ.length ≤ 1) :
    Eset Λ = {lam : ℝ | ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ)} := by
  have hIco : Finset.Ico 1 Λ.length = ∅ := Finset.Ico_eq_empty (by omega)
  ext lam
  constructor
  · rintro ⟨_, aLast, hpos, ha1, hsum⟩
    rw [hIco, Finset.sum_empty, zero_add, div_eq_one_iff_eq hpos.ne'] at hsum
    exact ⟨aLast, ha1, hsum.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact natCast_mem_Eset Λ hk

@[simp] theorem Eset_singleton_one :
    Eset ([1] : _root_.List ℝ) = {lam : ℝ | ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ)} :=
  Eset_of_length_le_one (by simp)

@[simp] theorem Eset_nil :
    Eset ([] : _root_.List ℝ) = {lam : ℝ | ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℝ)} :=
  Eset_of_length_le_one (by simp)

/-- Upper bound `aLast ≤ lam` (hence `aLast ≤ T` when `lam ≤ T`, `c87:aux:W7a-E-members` (3))
whenever entries of `Λ` at indices `≥ 1` are nonnegative. -/
theorem IsEsetRep.aLast_le_real {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast : ℕ}
    (hnn : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 ≤ Λ[i]'hi)
    (hrep : IsEsetRep Λ lam a aLast) :
    (aLast : ℝ) ≤ lam := by
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0 := by
    refine Finset.sum_nonneg fun i hi => ?_
    obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
    rw [list_getD_eq_getElem_real Λ hilt]
    exact div_nonneg (Nat.cast_nonneg _) (hnn i hilt hi1)
  have hdiv_le : (aLast : ℝ) / lam ≤ 1 := by
    linarith [hrep.sum_eq_one]
  exact (div_le_one hrep.lam_pos).mp hdiv_le

theorem IsEsetRep.aLast_le_of_le_nat {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast T : ℕ}
    (hnn : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 ≤ Λ[i]'hi)
    (hrep : IsEsetRep Λ lam a aLast) (hle : lam ≤ (T : ℝ)) :
    aLast ≤ T := by
  have h := (hrep.aLast_le_real hnn).trans hle
  exact_mod_cast h

/-- Multi-index ratio `λ(ν) = b(ν) / (1 - a(ν))` belongs to `Eset Λ` with representation
`(ν_2, …, ν_v; b(ν))` whenever `a(ν) < 1` and `b(ν) ≥ 1` (`c87:aux:W7a-E-members` (1)). -/
theorem isEsetRep_of_headWt_lt_one {n : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ≠ []) (h0 : ∀ h : 0 < Λ.length, Λ[0]'h = 1)
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 0 < Λ[i]'hi)
    (hlen : Λ.length ≤ n) {ν : Fin n → ℕ}
    (ha : headWt Λ ν < 1) (hb : 1 ≤ tailAbs Λ.length ν) :
    (∀ hn : 0 < n, ν ⟨0, hn⟩ = 0) ∧
    IsEsetRep Λ ((tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν))
      (fun i => if h : i < n then ν ⟨i, h⟩ else 0) (tailAbs Λ.length ν) := by
  have hlen_pos : 0 < Λ.length := _root_.List.length_pos_iff.mpr hΛ
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hlen_pos hlen
  have hterm_nn : ∀ j : Fin n,
      0 ≤ (if h : j.val < Λ.length then (ν j : ℝ) / Λ[j.val] else 0) := by
    intro j
    by_cases hj : j.val < Λ.length
    · simp only [hj, ↓reduceDIte]
      exact div_nonneg (Nat.cast_nonneg _) (hpos j.val hj).le
    · simp [hj]
  have hν0 : ν ⟨0, hn_pos⟩ = 0 := by
    have hle_sum : (if h : (0 : ℕ) < Λ.length then (ν ⟨0, hn_pos⟩ : ℝ) / Λ[0] else 0) ≤
        headWt Λ ν := by
      unfold headWt
      exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ ⟨0, hn_pos⟩)
    simp only [hlen_pos, ↓reduceDIte, h0 hlen_pos, div_one] at hle_sum
    have hlt1 : (ν ⟨0, hn_pos⟩ : ℝ) < 1 := lt_of_le_of_lt hle_sum ha
    have hlt1_nat : ν ⟨0, hn_pos⟩ < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨fun _ => hν0, ?_⟩
  have h1a_pos : 0 < 1 - headWt Λ ν := sub_pos.mpr ha
  have hb_pos : (0 : ℝ) < (tailAbs Λ.length ν : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hlam_pos : 0 < (tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν) := div_pos hb_pos h1a_pos
  refine ⟨hlam_pos, hb, ?_⟩
  have hhead_eq : (∑ i ∈ Finset.Ico 1 Λ.length,
      ((if h : i < n then ν ⟨i, h⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0) = headWt Λ ν := by
    unfold headWt
    symm
    calc (∑ j : Fin n, if h : j.val < Λ.length then (ν j : ℝ) / Λ[j.val] else 0)
        = ∑ i ∈ Finset.range n,
            if h : i < Λ.length then
              ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ[i]
            else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [j.isLt]
      _ = ∑ i ∈ Finset.range Λ.length,
            ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0 := by
          have hsub : Finset.range Λ.length ⊆ Finset.range n := Finset.range_mono hlen
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hilt : i < Λ.length := Finset.mem_range.mp hi
            simp [hilt]
          · intro i _ hi_not
            have hnlt : ¬ i < Λ.length := fun h => hi_not (Finset.mem_range.mpr h)
            simp [hnlt]
      _ = ∑ i ∈ Finset.Ico 1 Λ.length,
            ((if hn' : i < n then ν ⟨i, hn'⟩ else 0 : ℕ) : ℝ) / Λ.getD i 0 := by
          have hsplit : Finset.range Λ.length = insert 0 (Finset.Ico 1 Λ.length) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp [hn_pos, hν0]
  rw [hhead_eq, div_div_cancel₀ hb_pos.ne']
  ring

/-- Bridge between `IsEsetRep` and `HasAdmArray` at index `Λ.length` (`v ≥ 1`). -/
theorem isEsetRep_iff_hasAdmArray {Λ : _root_.List ℝ} (hv : 1 ≤ Λ.length) {lam : ℝ}
    (hlam : 0 < lam) (b : ℕ → ℕ) :
    IsEsetRep Λ lam b (b Λ.length) ↔ HasAdmArray (Λ ++ [lam]) Λ.length b := by
  have hsplit : Finset.Icc 1 Λ.length = insert Λ.length (Finset.Ico 1 Λ.length) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : Λ.length ∉ Finset.Ico 1 Λ.length := by simp
  have hlast : (Λ ++ [lam]).getD Λ.length 0 = lam := by
    have hlt : Λ.length < (Λ ++ [lam]).length := by simp
    rw [list_getD_eq_getElem_real _ hlt]
    simp [_root_.List.getElem_append_right le_rfl]
  have hsum_eq :
      (∑ i ∈ Finset.Icc 1 Λ.length, (b i : ℝ) / (Λ ++ [lam]).getD i 0) =
      (∑ i ∈ Finset.Ico 1 Λ.length, (b i : ℝ) / Λ.getD i 0) + (b Λ.length : ℝ) / lam := by
    rw [hsplit, Finset.sum_insert hnotmem, hlast, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < Λ.length := (Finset.mem_Ico.mp hi).2
    have hilt' : i < (Λ ++ [lam]).length := by simp; omega
    rw [list_getD_eq_getElem_real _ hilt', list_getD_eq_getElem_real _ hilt,
      _root_.List.getElem_append_left hilt]
  unfold IsEsetRep HasAdmArray
  rw [hsum_eq]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hlam, h.1, h.2⟩⟩

theorem IsEsetRep.hasAdmArray_update {Λ : _root_.List ℝ} (hv : 1 ≤ Λ.length) {lam : ℝ}
    {a : ℕ → ℕ} {aLast : ℕ} (hrep : IsEsetRep Λ lam a aLast) :
    HasAdmArray (Λ ++ [lam]) Λ.length (Function.update a Λ.length aLast) := by
  rw [← isEsetRep_iff_hasAdmArray hv hrep.lam_pos]
  refine ⟨hrep.lam_pos, by simpa using hrep.one_le_aLast, ?_⟩
  rw [Function.update_self, ← hrep.sum_eq_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ Λ.length := ne_of_lt (Finset.mem_Ico.mp hi).2
  simp [Function.update_of_ne hne]

/-- If `Λ ∈ GammaPrime n q T` has length `v ≥ 2`, then `λ_v ∈ Eset Λ` with a representation having
`aLast = 1` (`c87:aux:W7a-E-members` (2), first assertion). -/
theorem getLast_isEsetRep_one_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (hv2 : 2 ≤ Λ.length) :
    ∃ a : ℕ → ℕ, IsEsetRep Λ (Λ.getLast (ne_nil_of_mem_GammaPrime hΛ)) a 1 := by
  set k : ℕ := Λ.length - 1
  have hk1 : 1 ≤ k := by omega
  have hk_lt : k < Λ.length := by omega
  obtain ⟨a₀, ha₀_pos, ha₀_sum⟩ := hΛ.2.2.2.2.2 k hk1 hk_lt
  have hlast_eq : Λ.getLast (ne_nil_of_mem_GammaPrime hΛ) = Λ[k]'hk_lt := by
    rw [_root_.List.getLast_eq_getElem]
  have hlam_pos : 0 < Λ.getLast (ne_nil_of_mem_GammaPrime hΛ) := by
    rw [hlast_eq]
    exact entry_pos_of_mem_GammaPrime hΛ k hk_lt
  refine ⟨Function.update a₀ k (a₀ k - 1), hlam_pos, le_rfl, ?_⟩
  have hIco_eq : Finset.Ico 1 Λ.length = insert k (Finset.Ico 1 k) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hIcc_eq : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : k ∉ Finset.Ico 1 k := by simp
  rw [hIco_eq, Finset.sum_insert hnotmem]
  have hrest : (∑ i ∈ Finset.Ico 1 k, (Function.update a₀ k (a₀ k - 1) i : ℝ) / Λ.getD i 0) =
      ∑ i ∈ Finset.Ico 1 k, (a₀ i : ℝ) / Λ.getD i 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k := ne_of_lt (Finset.mem_Ico.mp hi).2
    simp [Function.update_of_ne hne]
  rw [hrest, Function.update_self, list_getD_eq_getElem_real Λ hk_lt, hlast_eq]
  have ha₀_sum' : (a₀ k : ℝ) / Λ[k]'hk_lt +
      (∑ i ∈ Finset.Ico 1 k, (a₀ i : ℝ) / Λ.getD i 0) = 1 := by
    rwa [hIcc_eq, Finset.sum_insert hnotmem, list_getD_eq_getElem_real Λ hk_lt] at ha₀_sum
  have hsub_cast : ((a₀ k - 1 : ℕ) : ℝ) = (a₀ k : ℝ) - 1 := by
    rw [Nat.cast_sub ha₀_pos]
    simp
  rw [hsub_cast]
  simp only [Nat.cast_one]
  calc ((a₀ k : ℝ) - 1) / Λ[k]'hk_lt +
        (∑ i ∈ Finset.Ico 1 k, (a₀ i : ℝ) / Λ.getD i 0) + (1 : ℝ) / Λ[k]'hk_lt
      = ((a₀ k : ℝ) - 1 + 1) / Λ[k]'hk_lt +
          ∑ i ∈ Finset.Ico 1 k, (a₀ i : ℝ) / Λ.getD i 0 := by
        rw [sub_div, add_assoc, add_comm (∑ i ∈ Finset.Ico 1 k, (a₀ i : ℝ) / Λ.getD i 0),
          ← add_assoc]
        ring
    _ = 1 := by simpa using ha₀_sum'

theorem tildeLam_mem_Eset_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    tildeLam Λ ∈ Eset Λ := by
  have hm1 : 1 ≤ Λ.length := hΛ.1
  by_cases hv2 : 2 ≤ Λ.length
  · have hne := ne_nil_of_mem_GammaPrime hΛ
    have hk_lt : Λ.length - 1 < Λ.length := by omega
    have h2 : 2 ≤ Λ.getLast hne := by
      rw [_root_.List.getLast_eq_getElem]
      exact (hΛ.2.2.2.1 (Λ.length - 1) hk_lt (by omega)).1
    have htilde : tildeLam Λ = Λ.getLast hne := by
      unfold tildeLam
      rw [getLastD_eq_getLast_real Λ 1 hne, max_eq_right h2]
    rw [htilde]
    obtain ⟨a, hrep⟩ := getLast_isEsetRep_one_of_mem_GammaPrime hΛ hv2
    exact ⟨a, 1, hrep⟩
  · have hlen1 : Λ.length = 1 := by omega
    have hne := ne_nil_of_mem_GammaPrime hΛ
    have hlast1 : Λ.getLast hne = 1 := by
      rw [_root_.List.getLast_eq_getElem]
      simpa [hlen1] using hΛ.2.2.1 (by omega)
    have htilde2 : tildeLam Λ = (2 : ℝ) := by
      unfold tildeLam
      rw [getLastD_eq_getLast_real Λ 1 hne, hlast1]
      norm_num
    rw [htilde2]
    exact natCast_mem_Eset Λ (by decide : 1 ≤ 2)

theorem tildeLam_le_T_of_mem_GammaPrime {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    tildeLam Λ ≤ (T : ℝ) := by
  have hne := ne_nil_of_mem_GammaPrime hΛ
  unfold tildeLam
  rw [getLastD_eq_getLast_real Λ 1 hne]
  refine max_le (by exact_mod_cast hT) ?_
  rw [_root_.List.getLast_eq_getElem]
  by_cases h0 : Λ.length - 1 = 0
  · have hlen_pos : 0 < Λ.length := hΛ.1
    have heq1 : Λ[Λ.length - 1]'(by omega) = 1 := by
      simpa [h0] using hΛ.2.2.1 hlen_pos
    rw [heq1]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  · exact (hΛ.2.2.2.1 (Λ.length - 1) (by omega) (by omega)).2

/-- Exact characterization of one-step extensions in `Γ'(T)` (`c87:aux:W7a-E-members` (4)):
for `Λ ∈ Γ'(T)` of length `v ≤ n - q`, `Λ ++ [lam] ∈ Γ'(T)` iff
`lam ∈ Eset Λ ∩ [λ̃_v, T]`. -/
theorem append_mem_GammaPrime_iff {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q) (lam : ℝ) :
    Λ ++ [lam] ∈ GammaPrime n q T ↔ lam ∈ Eset Λ ∩ Set.Icc (tildeLam Λ) (T : ℝ) := by
  have hm1 : 1 ≤ Λ.length := hΛ.1
  have hne := ne_nil_of_mem_GammaPrime hΛ
  constructor
  · intro happ
    have hlt_app : Λ.length < (Λ ++ [lam]).length := by simp
    have hget_last : (Λ ++ [lam])[Λ.length]'hlt_app = lam := by
      simp [_root_.List.getElem_append_right le_rfl]
    have hbounds := happ.2.2.2.1 Λ.length hlt_app hm1
    rw [hget_last] at hbounds
    obtain ⟨b, hadm⟩ := happ.2.2.2.2.2 Λ.length hm1 hlt_app
    have hlam_pos : 0 < lam := by linarith [hbounds.1]
    have hrep : IsEsetRep Λ lam b (b Λ.length) :=
      (isEsetRep_iff_hasAdmArray hm1 hlam_pos b).mpr hadm
    have hge_tilde : tildeLam Λ ≤ lam := by
      unfold tildeLam
      rw [getLastD_eq_getLast_real Λ 1 hne]
      refine max_le hbounds.1 ?_
      rw [_root_.List.getLast_eq_getElem]
      by_cases hv2 : 2 ≤ Λ.length
      · have hi_lt : Λ.length - 1 < (Λ ++ [lam]).length := by
          rw [_root_.List.length_append, _root_.List.length_singleton]; omega
        have hmono := happ.2.2.2.2.1 (Λ.length - 1) Λ.length hi_lt hlt_app (by omega) (by omega)
        have hleft : (Λ ++ [lam])[Λ.length - 1]'hi_lt = Λ[Λ.length - 1]'(by omega) :=
          _root_.List.getElem_append_left (by omega)
        rwa [hleft, hget_last] at hmono
      · have h0 : Λ.length - 1 = 0 := by omega
        have heq1 : Λ[Λ.length - 1]'(by omega) = 1 := by simpa [h0] using hΛ.2.2.1 hm1
        linarith
    exact ⟨⟨b, b Λ.length, hrep⟩, ⟨hge_tilde, hbounds.2⟩⟩
  · rintro ⟨⟨a, aLast, hrep⟩, ⟨hge_tilde, hle_T⟩⟩
    have h2_le_lam : 2 ≤ lam := (two_le_tildeLam Λ).trans hge_tilde
    have hlast_le_lam : Λ.getLast hne ≤ lam := by
      have hle_t : Λ.getLastD 1 ≤ tildeLam Λ := le_max_right 2 _
      rw [getLastD_eq_getLast_real Λ 1 hne] at hle_t
      exact hle_t.trans hge_tilde
    refine ⟨by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro _
      rw [_root_.List.getElem_append_left hm1]
      exact hΛ.2.2.1 hm1
    · intro i hi h1
      simp only [_root_.List.length_append, _root_.List.length_singleton] at hi
      by_cases hilt : i < Λ.length
      · rw [_root_.List.getElem_append_left hilt]
        exact hΛ.2.2.2.1 i hilt h1
      · have hieq : i = Λ.length := by omega
        subst hieq
        simp only [_root_.List.getElem_append_right le_rfl, Nat.sub_self,
          _root_.List.getElem_singleton]
        exact ⟨h2_le_lam, hle_T⟩
    · intro i j hi hj h1 hij
      simp only [_root_.List.length_append, _root_.List.length_singleton] at hi hj
      by_cases hjlt : j < Λ.length
      · have hilt : i < Λ.length := Nat.lt_of_le_of_lt hij hjlt
        rw [_root_.List.getElem_append_left hilt, _root_.List.getElem_append_left hjlt]
        exact hΛ.2.2.2.2.1 i j hilt hjlt h1 hij
      · have hjeq : j = Λ.length := by omega
        subst hjeq
        by_cases hilt : i < Λ.length
        · rw [_root_.List.getElem_append_left hilt]
          simp only [_root_.List.getElem_append_right le_rfl, Nat.sub_self,
            _root_.List.getElem_singleton]
          have hle_last : Λ[i]'hilt ≤ Λ.getLast hne := by
            rw [_root_.List.getLast_eq_getElem]
            exact mono_of_mem_GammaPrime hΛ hilt (by omega) (by omega)
          exact hle_last.trans hlast_le_lam
        · have hieq : i = Λ.length := by omega
          subst hieq
          exact le_rfl
    · intro k hk1 hklt
      simp only [_root_.List.length_append, _root_.List.length_singleton] at hklt
      by_cases hk_old : k < Λ.length
      · obtain ⟨b, hb1, hbsum⟩ := hΛ.2.2.2.2.2 k hk1 hk_old
        refine ⟨b, hb1, ?_⟩
        rw [← hbsum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < Λ.length := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hk_old
        have hi_app : i < (Λ ++ [lam]).length := by simp; omega
        rw [list_getD_eq_getElem_real _ hi_app, list_getD_eq_getElem_real _ hi_lt,
          _root_.List.getElem_append_left hi_lt]
      · have hkeq : k = Λ.length := by omega
        subst hkeq
        exact ⟨Function.update a Λ.length aLast, hrep.hasAdmArray_update hm1⟩

/-- Whenever all entries of `Λ` at `0`-based indices `1 ≤ i < Λ.length` are positive (in particular
for every `Λ ∈ GammaPrime n q T`, `[]`, or `[x]`), `Eset Λ ∩ (-∞, B]` is finite for every `B : ℝ`. -/
theorem Eset_inter_Iic_finite {Λ : _root_.List ℝ}
    (hpos : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 < Λ[i]'hi) (B : ℝ) :
    (Eset Λ ∩ Set.Iic B).Finite := by
  by_cases hB : B ≤ 0
  · have hemp : Eset Λ ∩ Set.Iic B = ∅ := by
      ext lam
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro hmem hle
      linarith [pos_of_mem_Eset hmem, hB]
    rw [hemp]
    exact Set.finite_empty
  · let K : ℕ := max (Nat.floor B) (∑ i ∈ Finset.Ico 1 Λ.length, Nat.floor (Λ.getD i 0)) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    let evalTuple : (Fin Λ.length → Fin K) × Fin K → ℝ := fun p =>
      (p.2.val : ℝ) /
        (1 - ∑ i ∈ Finset.Ico 1 Λ.length,
          ((if hi : i < Λ.length then (p.1 ⟨i, hi⟩).val else 0 : ℕ) : ℝ) / Λ.getD i 0)
    refine (Set.finite_range evalTuple).subset ?_
    intro lam ⟨⟨a, aLast, hrep⟩, hleB⟩
    have haLast_le : aLast ≤ Nat.floor B :=
      Nat.le_floor ((hrep.aLast_le_real fun i hi h1 => (hpos i hi h1).le).trans hleB)
    have haLast_lt : aLast < K := by
      dsimp [K]; omega
    have hai_lt : ∀ i : Fin Λ.length, 1 ≤ i.val → a i.val < K := by
      intro i hi1
      have hterm_le : (a i.val : ℝ) / Λ.getD i.val 0 ≤ 1 := by
        have hnn : ∀ j ∈ Finset.Ico 1 Λ.length, 0 ≤ (a j : ℝ) / Λ.getD j 0 := by
          intro j hj
          obtain ⟨hj1, hjlt⟩ := Finset.mem_Ico.mp hj
          rw [list_getD_eq_getElem_real Λ hjlt]
          exact div_nonneg (Nat.cast_nonneg _) (hpos j hjlt hj1).le
        have hsingle : (a i.val : ℝ) / Λ.getD i.val 0 ≤
            ∑ j ∈ Finset.Ico 1 Λ.length, (a j : ℝ) / Λ.getD j 0 :=
          Finset.single_le_sum hnn (Finset.mem_Ico.mpr ⟨hi1, i.isLt⟩)
        have haLast_pos : 0 < (aLast : ℝ) / lam :=
          div_pos (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hrep.one_le_aLast))
            hrep.lam_pos
        linarith [hrep.sum_eq_one]
      have hget_pos : 0 < Λ.getD i.val 0 := by
        rw [list_getD_eq_getElem_real Λ i.isLt]
        exact hpos i.val i.isLt hi1
      have hai_le_floor : a i.val ≤ Nat.floor (Λ.getD i.val 0) :=
        Nat.le_floor ((div_le_one hget_pos).mp hterm_le)
      have hfloor_le_sum : Nat.floor (Λ.getD i.val 0) ≤
          ∑ j ∈ Finset.Ico 1 Λ.length, Nat.floor (Λ.getD j 0) :=
        Finset.single_le_sum (f := fun j => Nat.floor (Λ.getD j 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hi1, i.isLt⟩)
      dsimp [K]
      omega
    let f : Fin Λ.length → Fin K := fun i =>
      if hi1 : 1 ≤ i.val then ⟨a i.val, hai_lt i hi1⟩ else ⟨0, hK_pos⟩
    refine ⟨(f, ⟨aLast, haLast_lt⟩), ?_⟩
    dsimp only [evalTuple]
    have hsum_f : (∑ i ∈ Finset.Ico 1 Λ.length,
        ((if hi : i < Λ.length then (f ⟨i, hi⟩).val else 0 : ℕ) : ℝ) / Λ.getD i 0) =
        ∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
      simp [f, hilt, hi1]
    rw [hsum_f]
    have h1sub : 1 - (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) =
        (aLast : ℝ) / lam := by
      linarith [hrep.sum_eq_one]
    have haLast_ne : (aLast : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (aLast : ℝ) := by exact_mod_cast hrep.one_le_aLast
      linarith
    rw [h1sub, div_div_eq_mul_div, mul_div_cancel_left₀ _ haLast_ne]

end EsetAPI

end Catlin.C87

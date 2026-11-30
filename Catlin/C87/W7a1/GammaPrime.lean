import Mathlib
import Catlin.C87.W7a1.T0
import Catlin.Cited.ListLex

/-!
# Catlin.C87.W7a1.GammaPrime

Admissible multitype sequences `Γ'(T)` and `Γ(T)` and their lexicographic order
(blueprint definition `c87:def:GammaT`, Catlin 1987, pp. 156–157):

* `HasAdmArray Λ k a`: admissibility array `a_2, …, a_k ∈ ℕ` (stored at `0`-based indices
  `1 ≤ i ≤ k`) with `1 ≤ a k` and `∑_{i=1}^k a_i / Λ[i] = 1`.
* `GammaPrime n q T`: the set `Γ'(T)` of sequences `Λ = (τ_1, …, τ_m) : List ℝ` with
  `1 ≤ m ≤ n - q + 1`, `τ_1 = 1`, `2 ≤ τ_2 ≤ ⋯ ≤ τ_m ≤ T`, and an admissibility array at every
  index `1 ≤ k < m`.
* `seqPlus T Λ = Λ ++ [(T : ℝ)]` (`Λ⁺ = (τ_1, …, τ_m, T)`).
* `GammaT n q T = GammaPrime n q T ∪ seqPlus T '' GammaPrime n q T` (`Γ(T)`).
* `GammaPrimeLen n q T μ`: sequences in `Γ'(T)` of fixed length `μ` (`Γ'_μ(T)` in `W8b`).
* `tildeLam Λ = max 2 (Λ.getLastD 1)` (`λ̃_v = max(2, λ_v)` of `c87:aux:W7a-successor`).
* Lexicographic order `<` and `≤` on `List ℝ` is Mathlib's `LinearOrder (List ℝ)`, matching
  `Catlin.Cited.listLex` (`found:list-lex`).
* Unconditional finiteness `GammaPrime_finite` and `GammaT_finite` for all `(n, q, T : ℕ)`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Admissibility array condition at `0`-based index `k` (`1 ≤ k < Λ.length`, blueprint index
`k + 1 ∈ {2, …, m}`) for `c87:def:GammaT`: `1 ≤ a k` and `∑_{i=1}^k a_i / Λ[i] = 1`. -/
def HasAdmArray (Λ : _root_.List ℝ) (k : ℕ) (a : ℕ → ℕ) : Prop :=
  1 ≤ a k ∧ (∑ i ∈ Finset.Icc 1 k, (a i : ℝ) / Λ.getD i 0) = 1

/-- [c87:def:GammaT] The set `Γ'(T)` of finite sequences `Λ = (τ_1, …, τ_m)` of real numbers with
`1 ≤ m ≤ n - q + 1`, `τ_1 = 1`, `2 ≤ τ_2 ≤ ⋯ ≤ τ_m ≤ T`, and an admissibility array for every
`2 ≤ k ≤ m` (Catlin 1987, pp. 156–157). -/
def GammaPrime (n q T : ℕ) : Set (_root_.List ℝ) :=
  {Λ : _root_.List ℝ |
    1 ≤ Λ.length ∧
    Λ.length ≤ n - q + 1 ∧
    (∀ h0 : 0 < Λ.length, Λ[0]'h0 = 1) ∧
    (∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 2 ≤ Λ[i]'hi ∧ Λ[i]'hi ≤ (T : ℝ)) ∧
    (∀ (i j : ℕ) (hi : i < Λ.length) (hj : j < Λ.length), 1 ≤ i → i ≤ j → Λ[i]'hi ≤ Λ[j]'hj) ∧
    (∀ k : ℕ, 1 ≤ k → k < Λ.length → ∃ a : ℕ → ℕ, HasAdmArray Λ k a)}

/-- Appended sequence `Λ⁺ := (τ_1, …, τ_m, T)` (`c87:def:GammaT`). -/
def seqPlus (T : ℕ) (Λ : _root_.List ℝ) : _root_.List ℝ :=
  Λ ++ [(T : ℝ)]

/-- Extended sequence set `Γ(T) := Γ'(T) ∪ {Λ⁺ : Λ ∈ Γ'(T)}` (`c87:def:GammaT`). -/
def GammaT (n q T : ℕ) : Set (_root_.List ℝ) :=
  GammaPrime n q T ∪ seqPlus T '' GammaPrime n q T

/-- Fixed-length slice `Γ'_μ(T) := {Λ ∈ Γ'(T) : Λ.length = μ}` (`c87:aux:W8-lists`). -/
def GammaPrimeLen (n q T μ : ℕ) : Set (_root_.List ℝ) :=
  {Λ ∈ GammaPrime n q T | Λ.length = μ}

/-- Lower threshold `λ̃_v := max(2, λ_v)` for the next entry after `Λ_v` (`c87:aux:W7a-successor`,
defaulting to `2` on `[]`). -/
noncomputable def tildeLam (Λ : _root_.List ℝ) : ℝ :=
  max 2 (Λ.getLastD 1)

section BasicAPI

@[simp] theorem length_seqPlus (T : ℕ) (Λ : _root_.List ℝ) :
    (seqPlus T Λ).length = Λ.length + 1 := by
  simp [seqPlus]

@[simp] theorem seqPlus_ne_nil (T : ℕ) (Λ : _root_.List ℝ) :
    seqPlus T Λ ≠ [] := by
  simp [seqPlus]

@[simp] theorem lt_seqPlus (T : ℕ) (Λ : _root_.List ℝ) :
    Λ < seqPlus T Λ :=
  Catlin.Cited.listLex_lt_append_singleton Λ (T : ℝ)

theorem seqPlus_injective (T : ℕ) : Function.Injective (seqPlus T) := by
  intro Λ₁ Λ₂ h
  exact _root_.List.append_cancel_right h

theorem subset_GammaT (n q T : ℕ) : GammaPrime n q T ⊆ GammaT n q T :=
  Set.subset_union_left

theorem seqPlus_mem_GammaT {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) :
    seqPlus T Λ ∈ GammaT n q T :=
  Set.mem_union_right _ ⟨Λ, hΛ, rfl⟩

/-- `[1]` belongs to `Γ'(T)` unconditionally for all `(n, q, T : ℕ)`. -/
@[simp] theorem singleton_one_mem_GammaPrime (n q T : ℕ) :
    ([1] : _root_.List ℝ) ∈ GammaPrime n q T := by
  refine ⟨by simp, by simp, fun _ => rfl, fun i hi h1 => ?_, fun i j hi _ h1 _ => ?_,
    fun k h1 hk => ?_⟩
  · simp at hi; omega
  · simp at hi; omega
  · simp at hk; omega

theorem singleton_one_mem_GammaT (n q T : ℕ) :
    ([1] : _root_.List ℝ) ∈ GammaT n q T :=
  subset_GammaT n q T (singleton_one_mem_GammaPrime n q T)

theorem GammaPrime_nonempty (n q T : ℕ) : (GammaPrime n q T).Nonempty :=
  ⟨[1], singleton_one_mem_GammaPrime n q T⟩

theorem GammaT_nonempty (n q T : ℕ) : (GammaT n q T).Nonempty :=
  ⟨[1], singleton_one_mem_GammaT n q T⟩

theorem ne_nil_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) :
    Λ ≠ [] := by
  have hlen := hΛ.1
  intro hnil
  subst hnil
  simp at hlen

theorem ne_nil_of_mem_GammaT {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaT n q T) :
    Λ ≠ [] := by
  rcases hΛ with hp | ⟨Λ₀, _, rfl⟩
  · exact ne_nil_of_mem_GammaPrime hp
  · exact seqPlus_ne_nil T Λ₀

theorem one_le_entry_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (i : ℕ) (hi : i < Λ.length) :
    1 ≤ Λ[i]'hi := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hΛ.2.2.1 hi]
  · have h2 := (hΛ.2.2.2.1 i hi hpos).1
    linarith

theorem entry_pos_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) (i : ℕ) (hi : i < Λ.length) :
    0 < Λ[i]'hi :=
  lt_of_lt_of_le zero_lt_one (one_le_entry_of_mem_GammaPrime hΛ i hi)

theorem mono_of_mem_GammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) {i j : ℕ} (hi : i < Λ.length) (hj : j < Λ.length)
    (hij : i ≤ j) :
    Λ[i]'hi ≤ Λ[j]'hj := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hΛ.2.2.1 hi]
    exact one_le_entry_of_mem_GammaPrime hΛ j hj
  · exact hΛ.2.2.2.2.1 i j hi hj hpos hij

/-- Remark after `c87:def:GammaT`: when `2 ≤ T`, every element `(τ_1, …, τ_m)` of `Γ(T)` satisfies
`τ_1 = 1` and `2 ≤ τ_2 ≤ ⋯ ≤ τ_m ≤ T`. -/
theorem mem_GammaT_bounds {n q T : ℕ} (hT : 2 ≤ T) {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaT n q T) :
    1 ≤ Λ.length ∧
    (∀ h0 : 0 < Λ.length, Λ[0]'h0 = 1) ∧
    (∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 2 ≤ Λ[i]'hi ∧ Λ[i]'hi ≤ (T : ℝ)) ∧
    (∀ (i j : ℕ) (hi : i < Λ.length) (hj : j < Λ.length), i ≤ j → Λ[i]'hi ≤ Λ[j]'hj) := by
  rcases hΛ with hp | ⟨Λ₀, hp, rfl⟩
  · exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, fun i j hi hj hij => mono_of_mem_GammaPrime hp hi hj hij⟩
  · have hlen₀ := hp.1
    refine ⟨by simp [seqPlus], fun _ => ?_, fun i hi h1 => ?_, fun i j hi hj hij => ?_⟩
    · simp only [seqPlus]
      rw [_root_.List.getElem_append_left hlen₀]
      exact hp.2.2.1 hlen₀
    · simp only [seqPlus, _root_.List.length_append, _root_.List.length_singleton] at hi
      by_cases hi₀ : i < Λ₀.length
      · simp only [seqPlus, _root_.List.getElem_append_left hi₀]
        exact hp.2.2.2.1 i hi₀ h1
      · have hieq : i = Λ₀.length := by omega
        subst hieq
        simp only [seqPlus, _root_.List.getElem_append_right le_rfl, Nat.sub_self,
          _root_.List.getElem_singleton]
        exact ⟨by exact_mod_cast hT, le_rfl⟩
    · simp only [seqPlus, _root_.List.length_append, _root_.List.length_singleton] at hi hj
      by_cases hj₀ : j < Λ₀.length
      · have hi₀ : i < Λ₀.length := Nat.lt_of_le_of_lt hij hj₀
        simp only [seqPlus, _root_.List.getElem_append_left hi₀,
          _root_.List.getElem_append_left hj₀]
        exact mono_of_mem_GammaPrime hp hi₀ hj₀ hij
      · have hjeq : j = Λ₀.length := by omega
        subst hjeq
        by_cases hi₀ : i < Λ₀.length
        · simp only [seqPlus, _root_.List.getElem_append_left hi₀,
            _root_.List.getElem_append_right le_rfl, Nat.sub_self, _root_.List.getElem_singleton]
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [hp.2.2.1 hi₀]
            have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
            linarith
          · exact (hp.2.2.2.1 i hi₀ hipos).2
        · have hieq : i = Λ₀.length := by omega
          subst hieq
          exact le_rfl

theorem GammaPrime_mono_T {n q T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    GammaPrime n q T₁ ⊆ GammaPrime n q T₂ := by
  intro Λ hΛ
  refine ⟨hΛ.1, hΛ.2.1, hΛ.2.2.1, fun i hi h1 => ?_, hΛ.2.2.2.2.1, hΛ.2.2.2.2.2⟩
  obtain ⟨h2, hle⟩ := hΛ.2.2.2.1 i hi h1
  exact ⟨h2, hle.trans (by exact_mod_cast hT)⟩

@[simp] theorem tildeLam_singleton_one : tildeLam ([1] : _root_.List ℝ) = 2 := by
  simp [tildeLam]

theorem two_le_tildeLam (Λ : _root_.List ℝ) : 2 ≤ tildeLam Λ :=
  le_max_left 2 _

end BasicAPI

/-! ### Finiteness of `Γ'(T)` and `Γ(T)` -/

section Finiteness

private theorem list_getD_eq_getElem (l : _root_.List ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [hi]

private noncomputable def seqOfArray {m T : ℕ} (A : Fin m → Fin m → Fin (T + 1)) :
    ∀ k : ℕ, k ≤ m → _root_.List ℝ
  | 0, _ => []
  | 1, _ => [1]
  | r + 2, hk =>
    let prev := seqOfArray A (r + 1) (by omega)
    let kIdx : Fin m := ⟨r + 1, hk⟩
    let s : ℝ := ∑ i ∈ Finset.Ico 1 (r + 1),
      (if hi : i < m then ((A kIdx ⟨i, hi⟩).val : ℝ) else 0) / prev.getD i 0
    prev ++ [((A kIdx kIdx).val : ℝ) / (1 - s)]

private theorem mem_GammaPrime_eq_seqOfArray {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ GammaPrime n q T) :
    ∃ A : Fin Λ.length → Fin Λ.length → Fin (T + 1),
      Λ = seqOfArray A Λ.length le_rfl := by
  classical
  have hm1 : 1 ≤ Λ.length := hΛ.1
  have hadm_fin : ∀ k : Fin Λ.length, 1 ≤ k.val →
      ∃ a : ℕ → ℕ, HasAdmArray Λ k.val a ∧ ∀ i ∈ Finset.Icc 1 k.val, a i < T + 1 := by
    intro k hk1
    obtain ⟨a, ha1, hsum⟩ := hΛ.2.2.2.2.2 k.val hk1 k.isLt
    refine ⟨a, ⟨ha1, hsum⟩, fun i hi => ?_⟩
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hi_lt : i < Λ.length := Nat.lt_of_le_of_lt hik k.isLt
    have hget : Λ.getD i 0 = Λ[i]'hi_lt := list_getD_eq_getElem Λ hi_lt
    have h2 : 2 ≤ Λ[i]'hi_lt ∧ Λ[i]'hi_lt ≤ (T : ℝ) := hΛ.2.2.2.1 i hi_lt hi1
    have hpos : 0 < Λ.getD i 0 := by rw [hget]; linarith
    have hnonneg : ∀ j ∈ Finset.Icc 1 k.val, 0 ≤ (a j : ℝ) / Λ.getD j 0 := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hj_lt : j < Λ.length := Nat.lt_of_le_of_lt hjk k.isLt
      have hget_j : Λ.getD j 0 = Λ[j]'hj_lt := list_getD_eq_getElem Λ hj_lt
      have h2_j := (hΛ.2.2.2.1 j hj_lt hj1).1
      exact div_nonneg (Nat.cast_nonneg _) (by rw [hget_j]; linarith)
    have hsingle : (a i : ℝ) / Λ.getD i 0 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum hnonneg hi
    have hai_le : (a i : ℝ) ≤ (T : ℝ) := by
      have hle1 : (a i : ℝ) ≤ Λ.getD i 0 := (div_le_one hpos).mp hsingle
      rw [hget] at hle1
      exact hle1.trans h2.2
    have hai_nat : a i ≤ T := by exact_mod_cast hai_le
    omega
  let aFn : Fin Λ.length → ℕ → ℕ := fun k =>
    if hk : 1 ≤ k.val then Classical.choose (hadm_fin k hk) else fun _ => 0
  have haFn_spec : ∀ k : Fin Λ.length, (hk : 1 ≤ k.val) →
      HasAdmArray Λ k.val (aFn k) ∧ ∀ i ∈ Finset.Icc 1 k.val, aFn k i < T + 1 := by
    intro k hk
    dsimp only [aFn]
    simp only [hk, ↓reduceDIte]
    exact Classical.choose_spec (hadm_fin k hk)
  let A : Fin Λ.length → Fin Λ.length → Fin (T + 1) := fun k i =>
    if hki : 1 ≤ k.val ∧ 1 ≤ i.val ∧ i.val ≤ k.val then
      ⟨aFn k i.val, (haFn_spec k hki.1).2 i.val (Finset.mem_Icc.mpr ⟨hki.2.1, hki.2.2⟩)⟩
    else ⟨0, Nat.zero_lt_succ T⟩
  refine ⟨A, ?_⟩
  have htake : ∀ (k : ℕ) (hk : k ≤ Λ.length), seqOfArray A k hk = Λ.take k := by
    intro k
    induction k with
    | zero => intro _; simp [seqOfArray]
    | succ k' ih =>
      cases k' with
      | zero =>
        intro hk
        apply _root_.List.ext_getElem
        · simp [seqOfArray]; omega
        · intro i hi₁ hi₂
          have hi0 : i = 0 := by simp [seqOfArray] at hi₁; omega
          subst hi0
          rw [_root_.List.getElem_take, hΛ.2.2.1 hm1]
          rfl
      | succ r =>
        intro hk
        have hprev : seqOfArray A (r + 1) (by omega) = Λ.take (r + 1) := ih (by omega)
        let kIdx : Fin Λ.length := ⟨r + 1, hk⟩
        have hk1 : 1 ≤ kIdx.val := by simp [kIdx]
        obtain ⟨⟨hak_pos, hsum⟩, _⟩ := haFn_spec kIdx hk1
        have hs_eq : (∑ i ∈ Finset.Ico 1 (r + 1),
            (if hi : i < Λ.length then ((A kIdx ⟨i, hi⟩).val : ℝ) else 0) /
              (seqOfArray A (r + 1) (by omega)).getD i 0) =
            ∑ i ∈ Finset.Ico 1 (r + 1), (aFn kIdx i : ℝ) / Λ.getD i 0 := by
          rw [hprev]
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
          have hi_m : i < Λ.length := by omega
          have htake_len : i < (Λ.take (r + 1)).length := by simp; omega
          have hget_eq : (Λ.take (r + 1)).getD i 0 = Λ.getD i 0 := by
            rw [list_getD_eq_getElem _ htake_len, list_getD_eq_getElem _ hi_m,
              _root_.List.getElem_take]
          have hcond : 1 ≤ kIdx.val ∧ 1 ≤ (⟨i, hi_m⟩ : Fin Λ.length).val ∧
              (⟨i, hi_m⟩ : Fin Λ.length).val ≤ kIdx.val :=
            ⟨hk1, hi1, Nat.le_of_lt hilt⟩
          have hA_val : (A kIdx ⟨i, hi_m⟩).val = aFn kIdx i := by
            dsimp only [A]
            simp only [hcond, and_self, ↓reduceDIte]
          simp only [hi_m, ↓reduceDIte, hA_val, hget_eq]
        have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
          omega
        have hnotmem : r + 1 ∉ Finset.Ico 1 (r + 1) := by simp
        have hsum' : (aFn kIdx (r + 1) : ℝ) / Λ.getD (r + 1) 0 +
            (∑ i ∈ Finset.Ico 1 (r + 1), (aFn kIdx i : ℝ) / Λ.getD i 0) = 1 := by
          have hs := hsum
          change (∑ i ∈ Finset.Icc 1 (r + 1), (aFn kIdx i : ℝ) / Λ.getD i 0) = 1 at hs
          rwa [hsplit, Finset.sum_insert hnotmem] at hs
        have hr_lt : r + 1 < Λ.length := hk
        have hget_r : Λ.getD (r + 1) 0 = Λ[r + 1]'hr_lt := list_getD_eq_getElem Λ hr_lt
        have hak_ne : (aFn kIdx (r + 1) : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ (aFn kIdx (r + 1) : ℝ) := by exact_mod_cast hak_pos
          linarith
        have hA_diag : ((A kIdx kIdx).val : ℝ) = (aFn kIdx (r + 1) : ℝ) := by
          have hcond : 1 ≤ kIdx.val ∧ 1 ≤ kIdx.val ∧ kIdx.val ≤ kIdx.val :=
            ⟨hk1, hk1, le_rfl⟩
          dsimp only [A]
          simp only [hcond, and_self, ↓reduceDIte]
          rfl
        have hval : ((A kIdx kIdx).val : ℝ) /
            (1 - ∑ i ∈ Finset.Ico 1 (r + 1),
              (if hi : i < Λ.length then ((A kIdx ⟨i, hi⟩).val : ℝ) else 0) /
                (seqOfArray A (r + 1) (by omega)).getD i 0) = Λ[r + 1]'hr_lt := by
          rw [hs_eq, hA_diag]
          have h1s : 1 - (∑ i ∈ Finset.Ico 1 (r + 1), (aFn kIdx i : ℝ) / Λ.getD i 0) =
              (aFn kIdx (r + 1) : ℝ) / Λ[r + 1]'hr_lt := by
            rw [← hget_r]
            linarith
          rw [h1s, div_div_eq_mul_div, mul_div_cancel_left₀ _ hak_ne]
        dsimp only [seqOfArray]
        rw [hval, hprev, ← _root_.List.take_append_getElem hr_lt]
  simpa using (htake Λ.length le_rfl).symm

/-- Every `Γ'(T)` is finite (unconditionally for all `n, q, T : ℕ`). -/
theorem GammaPrime_finite (n q T : ℕ) : (GammaPrime n q T).Finite := by
  let U : Set (_root_.List ℝ) :=
    ⋃ m ∈ (Finset.Icc 1 (n - q + 1) : Set ℕ),
      Set.range (fun A : Fin m → Fin m → Fin (T + 1) => seqOfArray A m le_rfl)
  have hU_fin : U.Finite :=
    (Finset.finite_toSet _).biUnion fun m _ => Set.finite_range _
  refine hU_fin.subset fun Λ hΛ => ?_
  obtain ⟨A, hA⟩ := mem_GammaPrime_eq_seqOfArray hΛ
  refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hΛ.1, hΛ.2.1⟩)) ?_
  exact ⟨A, hA.symm⟩

/-- Every `Γ(T)` is finite (unconditionally for all `n, q, T : ℕ`). -/
theorem GammaT_finite (n q T : ℕ) : (GammaT n q T).Finite :=
  (GammaPrime_finite n q T).union ((GammaPrime_finite n q T).image (seqPlus T))

theorem GammaPrimeLen_finite (n q T μ : ℕ) : (GammaPrimeLen n q T μ).Finite :=
  (GammaPrime_finite n q T).subset fun _ h => h.1

end Finiteness

end Catlin.C87

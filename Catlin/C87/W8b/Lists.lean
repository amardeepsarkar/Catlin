import Catlin.C87.W6a.Dq
import Catlin.C87.W7a1.T0
import Catlin.C87.W7a1.GammaPrime
import Catlin.C87.W7a1.StandingData
import Catlin.C87.W8a.Setting
import Catlin.Cited.ListLex

/-!
# Catlin.C87.W8b.Lists

Admissible multitype lists `Γ'(T)`, `Γ'_μ(T)`, and `Γ(T)` and the truncation integer `T = T₀ + n`
for Chapter W8b (Catlin 1987, §9, Convention 34.1, blueprint label `c87:aux:W8-lists`):

* `listT0 r z₀ q`, `listT r z₀ q`, `Setting.T0`, `Setting.T`: reducible Chapter-W8 abbreviations
  for W7a's `Catlin.C87.W7a.T0` (`⌊2(D_q(z₀)/2)^{n-q} + 1⌋`) and `Catlin.C87.W7a.T` (`T₀ + n`).
* `gammaPrime`, `gammaPrimeLen`, `gammaPrimeTop`, `listPlus`, `gammaT`: reducible abbreviations
  matching `Catlin.C87.GammaPrime`, `Catlin.C87.GammaPrimeLen`, `Catlin.C87.seqPlus`, and
  `Catlin.C87.GammaT` definitionally (`rfl`), together with canonical `Finset` counterparts
  `gammaPrimeFinset`, `gammaPrimeLenFinset`, `gammaPrimeTopFinset`, and `gammaTFinset`.
* `HasAdmArrayRat`, `gammaPrimeRat`, `gammaPrimeLenRat`, `listPlusRat`, `gammaTRat`: rational
  `_root_.List ℚ` counterparts and kernel-proved order-preserving bijection
  `(_root_.List.map (Rat.cast : ℚ → ℝ)) '' gammaPrimeRat n q T = gammaPrime n q T`, certifying
  that Convention 34.1's rational-list formulation coincides with `c87:def:GammaT`.
* `constTailList`, `thetaMaxTop`, `thetaMax`, `thetaMin`: boundary lists `(1, T, …, T)` and
  `(1, 2, …, 2)` for `c87:aux:W8-order` and `c87:aux:W8-scale-facts`, proving nonemptiness of
  `Γ'_μ(T)` (`1 ≤ μ ≤ d`, `2 ≤ T`).
* `Catlin.C87.W8.lists`: primary convention predicate bundling `1 ≤ q ≤ n` and `2 ≤ T`.
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C87.W8

/-! ## 1. Truncation exponents `T₀` and `T` (`rfl` with `Catlin.C87.W7a`) -/

/-- Base contact integer `T₀ := ⌊2(D_q(z₀)/2)^{n-q} + 1⌋₊` from `Catlin.C87.W7a.T0`. -/
noncomputable abbrev listT0 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℕ :=
  Catlin.C87.W7a.T0 r z₀ q

/-- Truncation order `T := T₀ + n` from `Catlin.C87.W7a.T`. -/
noncomputable abbrev listT {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℕ :=
  Catlin.C87.W7a.T r z₀ q

/-- `Setting`-scoped base integer `S.T0 = W7a.T0 S.r S.z₀ S.q`. -/
noncomputable abbrev Setting.T0 {n : ℕ} (S : Setting n) : ℕ :=
  listT0 S.r S.z₀ S.q

/-- `Setting`-scoped truncation integer `S.T = W7a.T S.r S.z₀ S.q = S.T0 + n`. -/
noncomputable abbrev Setting.T {n : ℕ} (S : Setting n) : ℕ :=
  listT S.r S.z₀ S.q

section T0API

variable {n : ℕ}

theorem one_le_listT0 (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    1 ≤ listT0 r z₀ q :=
  Catlin.C87.W7a.one_le_T0 r z₀ q

theorem listT_eq_add (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    listT r z₀ q = listT0 r z₀ q + n := rfl

theorem two_le_listT_of_one_le_n (hn : 1 ≤ n) (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    2 ≤ listT r z₀ q := by
  have h0 := one_le_listT0 r z₀ q
  rw [listT_eq_add]
  omega

theorem Setting.one_le_T0 (S : Setting n) : 1 ≤ S.T0 :=
  one_le_listT0 S.r S.z₀ S.q

theorem Setting.two_le_T (S : Setting n) : 2 ≤ S.T :=
  two_le_listT_of_one_le_n S.one_le_n S.r S.z₀ S.q

theorem Setting.n_add_one_le_T (S : Setting n) : n + 1 ≤ S.T := by
  have h0 := S.one_le_T0
  change n + 1 ≤ S.T0 + n
  omega

theorem Setting.intCast_T0 (S : Setting n) :
    (S.T0 : ℤ) = Int.floor (2 * ((Catlin.C87.Dq S.r S.z₀ S.q).toReal / 2) ^ (n - S.q) + 1) :=
  Catlin.C87.W7a.intCast_T0_eq_floor S.r S.z₀ S.q

end T0API

/-! ## 2. Admissible list sets `Γ'(T)`, `Γ'_μ(T)`, `Γ'_d(T)`, `Λ⁺`, `Γ(T)` (`rfl` with `W7a1`) -/

/-- Set `Γ'(T)` of admissible lists of length `1 ≤ μ ≤ d = n - q + 1`, definitionally equal to
`Catlin.C87.GammaPrime n q T`. -/
abbrev gammaPrime (n q T : ℕ) : Set (_root_.List ℝ) :=
  Catlin.C87.GammaPrime n q T

/-- Fixed-length slice `Γ'_μ(T) := {Λ ∈ Γ'(T) : Λ.length = μ}`, definitionally equal to
`Catlin.C87.GammaPrimeLen n q T μ`. -/
abbrev gammaPrimeLen (n q T μ : ℕ) : Set (_root_.List ℝ) :=
  Catlin.C87.GammaPrimeLen n q T μ

/-- Top-length slice `Γ'_d(T) := Γ'_{n - q + 1}(T)` (`d = topDim n q = n - q + 1`). -/
abbrev gammaPrimeTop (n q T : ℕ) : Set (_root_.List ℝ) :=
  Catlin.C87.GammaPrimeLen n q T (topDim n q)

/-- Appended sequence `Λ⁺ := (λ_1, …, λ_μ, T)`, definitionally equal to `Catlin.C87.seqPlus T Λ`. -/
abbrev listPlus (T : ℕ) (Λ : _root_.List ℝ) : _root_.List ℝ :=
  Catlin.C87.seqPlus T Λ

/-- Extended list set `Γ(T) := Γ'(T) ∪ {Λ⁺ : Λ ∈ Γ'(T)}`, definitionally equal to
`Catlin.C87.GammaT n q T`. -/
abbrev gammaT (n q T : ℕ) : Set (_root_.List ℝ) :=
  Catlin.C87.GammaT n q T

/-- Canonical `Finset` version of `Γ'(T)` (via `Catlin.C87.GammaPrime_finite`). -/
noncomputable def gammaPrimeFinset (n q T : ℕ) : Finset (_root_.List ℝ) :=
  (Catlin.C87.GammaPrime_finite n q T).toFinset

/-- Canonical `Finset` version of `Γ'_μ(T)` (via `Catlin.C87.GammaPrimeLen_finite`). -/
noncomputable def gammaPrimeLenFinset (n q T μ : ℕ) : Finset (_root_.List ℝ) :=
  (Catlin.C87.GammaPrimeLen_finite n q T μ).toFinset

/-- Canonical `Finset` version of `Γ'_d(T)` (`d = topDim n q`). -/
noncomputable def gammaPrimeTopFinset (n q T : ℕ) : Finset (_root_.List ℝ) :=
  gammaPrimeLenFinset n q T (topDim n q)

/-- Canonical `Finset` version of `Γ(T)` (via `Catlin.C87.GammaT_finite`). -/
noncomputable def gammaTFinset (n q T : ℕ) : Finset (_root_.List ℝ) :=
  (Catlin.C87.GammaT_finite n q T).toFinset

section FinsetAPI

@[simp] theorem mem_gammaPrimeFinset {n q T : ℕ} {Λ : _root_.List ℝ} :
    Λ ∈ gammaPrimeFinset n q T ↔ Λ ∈ gammaPrime n q T :=
  Set.Finite.mem_toFinset _

@[simp] theorem mem_gammaPrimeLenFinset {n q T μ : ℕ} {Λ : _root_.List ℝ} :
    Λ ∈ gammaPrimeLenFinset n q T μ ↔ Λ ∈ gammaPrimeLen n q T μ :=
  Set.Finite.mem_toFinset _

@[simp] theorem mem_gammaPrimeTopFinset {n q T : ℕ} {Λ : _root_.List ℝ} :
    Λ ∈ gammaPrimeTopFinset n q T ↔ Λ ∈ gammaPrimeTop n q T :=
  Set.Finite.mem_toFinset _

@[simp] theorem mem_gammaTFinset {n q T : ℕ} {Λ : _root_.List ℝ} :
    Λ ∈ gammaTFinset n q T ↔ Λ ∈ gammaT n q T :=
  Set.Finite.mem_toFinset _

@[simp] theorem coe_gammaPrimeFinset (n q T : ℕ) :
    (gammaPrimeFinset n q T : Set (_root_.List ℝ)) = gammaPrime n q T :=
  Set.Finite.coe_toFinset _

@[simp] theorem coe_gammaPrimeLenFinset (n q T μ : ℕ) :
    (gammaPrimeLenFinset n q T μ : Set (_root_.List ℝ)) = gammaPrimeLen n q T μ :=
  Set.Finite.coe_toFinset _

@[simp] theorem coe_gammaPrimeTopFinset (n q T : ℕ) :
    (gammaPrimeTopFinset n q T : Set (_root_.List ℝ)) = gammaPrimeTop n q T :=
  Set.Finite.coe_toFinset _

@[simp] theorem coe_gammaTFinset (n q T : ℕ) :
    (gammaTFinset n q T : Set (_root_.List ℝ)) = gammaT n q T :=
  Set.Finite.coe_toFinset _

theorem ncard_gammaPrime_eq_card (n q T : ℕ) :
    (gammaPrime n q T).ncard = (gammaPrimeFinset n q T).card := by
  rw [← coe_gammaPrimeFinset, Set.ncard_coe_finset]

theorem ncard_gammaPrimeLen_eq_card (n q T μ : ℕ) :
    (gammaPrimeLen n q T μ).ncard = (gammaPrimeLenFinset n q T μ).card := by
  rw [← coe_gammaPrimeLenFinset, Set.ncard_coe_finset]

theorem ncard_gammaPrimeTop_eq_card (n q T : ℕ) :
    (gammaPrimeTop n q T).ncard = (gammaPrimeTopFinset n q T).card := by
  rw [← coe_gammaPrimeTopFinset, Set.ncard_coe_finset]

theorem ncard_gammaT_eq_card (n q T : ℕ) :
    (gammaT n q T).ncard = (gammaTFinset n q T).card := by
  rw [← coe_gammaTFinset, Set.ncard_coe_finset]

@[simp] theorem gammaPrimeLen_zero (n q T : ℕ) :
    gammaPrimeLen n q T 0 = ∅ := by
  ext Λ
  simp only [gammaPrimeLen, Catlin.C87.GammaPrimeLen, Set.mem_sep_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hΛ hlen
  have h1 := hΛ.1
  omega

theorem gammaPrimeLen_of_gt {n q T μ : ℕ} (hμ : topDim n q < μ) :
    gammaPrimeLen n q T μ = ∅ := by
  ext Λ
  simp only [gammaPrimeLen, Catlin.C87.GammaPrimeLen, Set.mem_sep_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hΛ hlen
  have hle : Λ.length ≤ topDim n q := hΛ.2.1
  omega

/-- Strict total order on `_root_.List ℝ` from leaf `found:list-lex`. -/
theorem listLex_strictTotalOrder :
    IsStrictTotalOrder (_root_.List ℝ) (· < ·) :=
  Catlin.Cited.listLex_isStrictTotalOrder ℝ

end FinsetAPI

/-! ## 3. Prefix stability and boundary lists `Θ_max`, `Θ_min` -/

private theorem list_getD_eq_getElem {α : Type*} (l : _root_.List α) (d : α) {i : ℕ}
    (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa using hi)

/-- Prefix stability (`c87:aux:W8-count` Step 2): any prefix of length `1 ≤ μ ≤ Λ.length` of
`Λ ∈ Γ'(T)` lies in `Γ'_μ(T)`. -/
theorem take_mem_gammaPrimeLen {n q T μ : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ gammaPrime n q T) (h1 : 1 ≤ μ) (hμ : μ ≤ Λ.length) :
    Λ.take μ ∈ gammaPrimeLen n q T μ := by
  have hlen_eq : (Λ.take μ).length = μ := _root_.List.length_take_of_le hμ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hlen_eq⟩
  · omega
  · have htop := hΛ.2.1
    omega
  · intro h0
    rw [_root_.List.getElem_take]
    exact hΛ.2.2.1 (by omega)
  · intro i hi hi1
    rw [_root_.List.getElem_take]
    exact hΛ.2.2.2.1 i (by omega) hi1
  · intro i j hi hj hi1 hij
    rw [_root_.List.getElem_take, _root_.List.getElem_take]
    exact hΛ.2.2.2.2.1 i j (by omega) (by omega) hi1 hij
  · intro k hk1 hklt
    rw [hlen_eq] at hklt
    obtain ⟨a, hak, hsum⟩ := hΛ.2.2.2.2.2 k hk1 (Nat.lt_of_lt_of_le hklt hμ)
    refine ⟨a, hak, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_, hik⟩ := Finset.mem_Icc.mp hi
    have hi_take : i < (Λ.take μ).length := by omega
    have hi_full : i < Λ.length := by omega
    rw [list_getD_eq_getElem _ 0 hi_take, list_getD_eq_getElem _ 0 hi_full,
      _root_.List.getElem_take]

/-- Constant-tail list `(1, val, …, val)` of length `μ` (`[]` when `μ = 0`). -/
def constTailList (μ : ℕ) (val : ℝ) : _root_.List ℝ :=
  if μ = 0 then [] else (1 : ℝ) :: _root_.List.replicate (μ - 1) val

/-- Maximum top-length list `Θ_1 := (1, T, …, T)` of length `d`. -/
def thetaMaxTop (d T : ℕ) : _root_.List ℝ :=
  constTailList d (T : ℝ)

/-- Maximum extended list `Θ_max := (1, T, …, T)` of length `d + 1` (`c87:aux:W8-order` (a)). -/
def thetaMax (d T : ℕ) : _root_.List ℝ :=
  (1 : ℝ) :: _root_.List.replicate d (T : ℝ)

/-- Minimum top-length list `Θ_min := (1, 2, …, 2)` of length `d` (`c87:aux:W8-order` (d)). -/
def thetaMin (d : ℕ) : _root_.List ℝ :=
  constTailList d 2

section BoundaryListsAPI

@[simp] theorem length_constTailList (μ : ℕ) (val : ℝ) :
    (constTailList μ val).length = μ := by
  by_cases hμ : μ = 0
  · simp [constTailList, hμ]
  · simp [constTailList, hμ]
    omega

@[simp] theorem length_thetaMaxTop (d T : ℕ) :
    (thetaMaxTop d T).length = d :=
  length_constTailList d (T : ℝ)

@[simp] theorem length_thetaMax (d T : ℕ) :
    (thetaMax d T).length = d + 1 := by
  simp [thetaMax]

@[simp] theorem length_thetaMin (d : ℕ) :
    (thetaMin d).length = d :=
  length_constTailList d 2

theorem listPlus_thetaMaxTop {d : ℕ} (hd : 1 ≤ d) (T : ℕ) :
    listPlus T (thetaMaxTop d T) = thetaMax d T := by
  have hd0 : d ≠ 0 := by omega
  simp only [listPlus, Catlin.C87.seqPlus, thetaMaxTop, constTailList, hd0, ↓reduceIte, thetaMax,
    _root_.List.cons_append, _root_.List.cons.injEq, true_and]
  have hrep : d = (d - 1) + 1 := by omega
  conv_rhs => rw [hrep, _root_.List.replicate_succ']

private theorem getElem_constTailList_zero {μ : ℕ} (val : ℝ) (h0 : 0 < (constTailList μ val).length) :
    (constTailList μ val)[0]'h0 = 1 := by
  have hμ : μ ≠ 0 := by rw [length_constTailList] at h0; omega
  simp [constTailList, hμ]

private theorem getElem_constTailList_pos {μ : ℕ} (val : ℝ) {i : ℕ}
    (hi : i < (constTailList μ val).length) (h1 : 1 ≤ i) :
    (constTailList μ val)[i]'hi = val := by
  have hμ : μ ≠ 0 := by rw [length_constTailList] at hi; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [constTailList, hμ]

/-- Every `(1, m, …, m)` of length `1 ≤ μ ≤ n - q + 1` with `m ∈ {2, …, T}` lies in `Γ'_μ(T)`
(`c87:aux:W8-order` Step 1). -/
theorem constTailList_mem_gammaPrimeLen {n q T μ m : ℕ}
    (h1 : 1 ≤ μ) (hμ : μ ≤ topDim n q) (hm2 : 2 ≤ m) (hmT : m ≤ T) :
    constTailList μ (m : ℝ) ∈ gammaPrimeLen n q T μ := by
  have hlen : (constTailList μ (m : ℝ)).length = μ := length_constTailList μ (m : ℝ)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hlen⟩
  · omega
  · simpa [hlen, topDim] using hμ
  · intro h0
    exact getElem_constTailList_zero (m : ℝ) h0
  · intro i hi hi1
    rw [getElem_constTailList_pos (m : ℝ) hi hi1]
    exact ⟨by exact_mod_cast hm2, by exact_mod_cast hmT⟩
  · intro i j hi hj hi1 hij
    have hj1 : 1 ≤ j := le_trans hi1 hij
    rw [getElem_constTailList_pos (m : ℝ) hi hi1, getElem_constTailList_pos (m : ℝ) hj hj1]
  · intro k hk1 hklt
    refine ⟨fun i => if i = k then m else 0, by simp; omega, ?_⟩
    rw [Finset.sum_eq_single k]
    · have hget : (constTailList μ (m : ℝ)).getD k 0 = (m : ℝ) := by
        rw [list_getD_eq_getElem _ 0 hklt, getElem_constTailList_pos (m : ℝ) hklt hk1]
      have hm_ne : (m : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      dsimp only
      simp only [↓reduceIte]
      rw [hget, div_self hm_ne]
    · intro i _ hik
      simp [hik]
    · intro hk_not
      exact False.elim (hk_not (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩))

theorem thetaMin_mem_gammaPrimeTop {n q T : ℕ} (hT : 2 ≤ T) :
    thetaMin (topDim n q) ∈ gammaPrimeTop n q T :=
  constTailList_mem_gammaPrimeLen (one_le_topDim n q) le_rfl le_rfl hT

theorem thetaMaxTop_mem_gammaPrimeTop {n q T : ℕ} (hT : 2 ≤ T) :
    thetaMaxTop (topDim n q) T ∈ gammaPrimeTop n q T :=
  constTailList_mem_gammaPrimeLen (one_le_topDim n q) le_rfl hT le_rfl

theorem thetaMax_mem_gammaT {n q T : ℕ} (hT : 2 ≤ T) :
    thetaMax (topDim n q) T ∈ gammaT n q T := by
  rw [← listPlus_thetaMaxTop (one_le_topDim n q) T]
  exact Catlin.C87.seqPlus_mem_GammaT (thetaMaxTop_mem_gammaPrimeTop hT).1

theorem gammaPrimeTop_nonempty {n q T : ℕ} (hT : 2 ≤ T) :
    (gammaPrimeTop n q T).Nonempty :=
  ⟨thetaMin (topDim n q), thetaMin_mem_gammaPrimeTop hT⟩

theorem gammaPrimeTopFinset_nonempty {n q T : ℕ} (hT : 2 ≤ T) :
    (gammaPrimeTopFinset n q T).Nonempty :=
  ⟨thetaMin (topDim n q), mem_gammaPrimeTopFinset.mpr (thetaMin_mem_gammaPrimeTop hT)⟩

end BoundaryListsAPI

/-! ## 4. Rational-list equivalence (`_root_.List ℚ` ↔ `_root_.List ℝ`) -/

/-- Rational admissibility array condition at `0`-based index `k` (`1 ≤ k < Λ.length`):
`1 ≤ a k` and `∑_{i=1}^k a_i / Λ[i] = 1` in `ℚ`. -/
def HasAdmArrayRat (Λ : _root_.List ℚ) (k : ℕ) (a : ℕ → ℕ) : Prop :=
  1 ≤ a k ∧ (∑ i ∈ Finset.Icc 1 k, (a i : ℚ) / Λ.getD i 0) = 1

/-- Rational-entry formulation of `Γ'(T)` from Convention 34.1. -/
def gammaPrimeRat (n q T : ℕ) : Set (_root_.List ℚ) :=
  {Λ : _root_.List ℚ |
    1 ≤ Λ.length ∧
    Λ.length ≤ n - q + 1 ∧
    (∀ h0 : 0 < Λ.length, Λ[0]'h0 = 1) ∧
    (∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 2 ≤ Λ[i]'hi ∧ Λ[i]'hi ≤ (T : ℚ)) ∧
    (∀ (i j : ℕ) (hi : i < Λ.length) (hj : j < Λ.length), 1 ≤ i → i ≤ j → Λ[i]'hi ≤ Λ[j]'hj) ∧
    (∀ k : ℕ, 1 ≤ k → k < Λ.length → ∃ a : ℕ → ℕ, HasAdmArrayRat Λ k a)}

/-- Fixed-length slice `Γ'_μ(T)` over `ℚ`. -/
def gammaPrimeLenRat (n q T μ : ℕ) : Set (_root_.List ℚ) :=
  {Λ ∈ gammaPrimeRat n q T | Λ.length = μ}

/-- Appended rational sequence `Λ⁺ := (λ_1, …, λ_μ, T)`. -/
def listPlusRat (T : ℕ) (Λ : _root_.List ℚ) : _root_.List ℚ :=
  Λ ++ [(T : ℚ)]

/-- Extended rational list set `Γ(T)` over `ℚ`. -/
def gammaTRat (n q T : ℕ) : Set (_root_.List ℚ) :=
  gammaPrimeRat n q T ∪ listPlusRat T '' gammaPrimeRat n q T

section RationalEquiv

/-- Order-embedding `_root_.List ℚ ↪o _root_.List ℝ` induced by `Rat.cast : ℚ → ℝ`. -/
noncomputable def ratToRealListOrderEmb : _root_.List ℚ ↪o _root_.List ℝ :=
  Catlin.Cited.listLex_mapOrderEmbedding Rat.cast_strictMono

private theorem map_ratCast_getD_zero (Λ : _root_.List ℚ) (i : ℕ) :
    (Λ.map (Rat.cast : ℚ → ℝ)).getD i 0 = ((Λ.getD i 0 : ℚ) : ℝ) := by
  induction Λ generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j => simpa using ih j

theorem hasAdmArray_map_ratCast_iff (Λ : _root_.List ℚ) (k : ℕ) (a : ℕ → ℕ) :
    Catlin.C87.HasAdmArray (Λ.map (Rat.cast : ℚ → ℝ)) k a ↔ HasAdmArrayRat Λ k a := by
  unfold Catlin.C87.HasAdmArray HasAdmArrayRat
  refine and_congr_right fun _ => ?_
  have hsum :
      (∑ i ∈ Finset.Icc 1 k, (a i : ℝ) / (Λ.map (Rat.cast : ℚ → ℝ)).getD i 0) =
        (((∑ i ∈ Finset.Icc 1 k, (a i : ℚ) / Λ.getD i 0) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_ratCast_getD_zero, Rat.cast_div, Rat.cast_natCast]
  rw [hsum, ← Rat.cast_one, Rat.cast_inj]

theorem map_ratCast_mem_gammaPrime_iff {n q T : ℕ} {Λ : _root_.List ℚ} :
    Λ.map (Rat.cast : ℚ → ℝ) ∈ gammaPrime n q T ↔ Λ ∈ gammaPrimeRat n q T := by
  simp only [gammaPrime, Catlin.C87.GammaPrime, gammaPrimeRat, Set.mem_ofPred_eq,
    _root_.List.length_map]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, h2T, hmono, hadm⟩
    refine ⟨fun hlen => ?_, fun i hi hi1 => ?_, fun i j hi hj hi1 hij => ?_,
      fun k hk1 hk => ?_⟩
    · have h := h0 (by simpa using hlen)
      rw [_root_.List.getElem_map] at h
      exact Rat.cast_injective (by simpa using h)
    · obtain ⟨h2, hT⟩ := h2T i (by simpa using hi) hi1
      rw [_root_.List.getElem_map] at h2 hT
      exact ⟨by exact_mod_cast h2, by exact_mod_cast hT⟩
    · have hm := hmono i j (by simpa using hi) (by simpa using hj) hi1 hij
      rw [_root_.List.getElem_map, _root_.List.getElem_map] at hm
      exact_mod_cast hm
    · obtain ⟨a, ha⟩ := hadm k hk1 (by simpa using hk)
      exact ⟨a, (hasAdmArray_map_ratCast_iff Λ k a).mp ha⟩
  · rintro ⟨h0, h2T, hmono, hadm⟩
    refine ⟨fun hlen => ?_, fun i hi hi1 => ?_, fun i j hi hj hi1 hij => ?_,
      fun k hk1 hk => ?_⟩
    · rw [_root_.List.getElem_map, h0 (by simpa using hlen)]
      simp
    · rw [_root_.List.getElem_map]
      obtain ⟨h2, hT⟩ := h2T i hi hi1
      exact ⟨by exact_mod_cast h2, by exact_mod_cast hT⟩
    · rw [_root_.List.getElem_map, _root_.List.getElem_map]
      exact_mod_cast hmono i j hi hj hi1 hij
    · obtain ⟨a, ha⟩ := hadm k hk1 hk
      exact ⟨a, (hasAdmArray_map_ratCast_iff Λ k a).mpr ha⟩

/-- Every real list `Λ ∈ Γ'(T)` has rational entries. -/
theorem exists_ratList_of_mem_gammaPrime {n q T : ℕ} {Λ : _root_.List ℝ}
    (hΛ : Λ ∈ gammaPrime n q T) :
    ∃ Λq : _root_.List ℚ, Λq.map (Rat.cast : ℚ → ℝ) = Λ := by
  suffices ∀ m ≤ Λ.length, ∃ Λq : _root_.List ℚ, Λq.map (Rat.cast : ℚ → ℝ) = Λ.take m by
    obtain ⟨Λq, hq⟩ := this Λ.length le_rfl
    exact ⟨Λq, by simpa using hq⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], by simp⟩
  | succ k ih =>
    intro hk_le
    cases k with
    | zero =>
      refine ⟨[1], ?_⟩
      apply _root_.List.ext_getElem
      · simp [hk_le]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        rw [_root_.List.getElem_take, hΛ.2.2.1 (by omega)]
        simp
    | succ r =>
      let k₀ := r + 1
      have hk₀_pos : 1 ≤ k₀ := by omega
      have hk₀_lt : k₀ < Λ.length := hk_le
      obtain ⟨p, hp⟩ := ih (Nat.le_of_lt hk₀_lt)
      obtain ⟨a, hak_pos, hsum⟩ := hΛ.2.2.2.2.2 k₀ hk₀_pos hk₀_lt
      let s : ℚ := ∑ i ∈ Finset.Ico 1 k₀, (a i : ℚ) / p.getD i 0
      have hs_eq : (s : ℝ) = ∑ i ∈ Finset.Ico 1 k₀, (a i : ℝ) / Λ.getD i 0 := by
        dsimp [s]
        rw [Rat.cast_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨_, hilt⟩ := Finset.mem_Ico.mp hi
        rw [Rat.cast_div, Rat.cast_natCast, ← map_ratCast_getD_zero p i, hp]
        have hi_take : i < (Λ.take (r + 1)).length := by simp; omega
        have hi_full : i < Λ.length := by omega
        rw [list_getD_eq_getElem _ 0 hi_take, list_getD_eq_getElem _ 0 hi_full,
          _root_.List.getElem_take]
      have hsplit : Finset.Icc 1 k₀ = insert k₀ (Finset.Ico 1 k₀) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hnotmem : k₀ ∉ Finset.Ico 1 k₀ := by simp
      have hsum' : (a k₀ : ℝ) / Λ[k₀]'hk₀_lt + (s : ℝ) = 1 := by
        have hs1 := hsum
        rw [hsplit, Finset.sum_insert hnotmem, ← hs_eq] at hs1
        have hget : Λ.getD k₀ 0 = Λ[k₀]'hk₀_lt := list_getD_eq_getElem Λ 0 hk₀_lt
        rwa [hget] at hs1
      have hak_ne : (a k₀ : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (a k₀ : ℝ) := by exact_mod_cast hak_pos
        linarith
      have hlam_pos : 0 < Λ[k₀]'hk₀_lt :=
        Catlin.C87.entry_pos_of_mem_GammaPrime hΛ k₀ hk₀_lt
      have h1s_eq : 1 - (s : ℝ) = (a k₀ : ℝ) / Λ[k₀]'hk₀_lt := by linarith
      have hval : ((((a k₀ : ℚ) / (1 - s)) : ℚ) : ℝ) = Λ[k₀]'hk₀_lt := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one, h1s_eq,
          div_div_eq_mul_div, mul_div_cancel_left₀ _ hak_ne]
      refine ⟨p ++ [(a k₀ : ℚ) / (1 - s)], ?_⟩
      rw [_root_.List.map_append, hp, _root_.List.map_singleton, hval]
      exact _root_.List.take_append_getElem hk₀_lt

/-- Exact equality `(_root_.List.map Rat.cast) '' gammaPrimeRat n q T = gammaPrime n q T`,
reconciling Convention 34.1's rational lists with W7a's `Catlin.C87.GammaPrime`. -/
theorem image_map_ratCast_gammaPrimeRat (n q T : ℕ) :
    (_root_.List.map (Rat.cast : ℚ → ℝ)) '' gammaPrimeRat n q T = gammaPrime n q T := by
  ext Λ
  constructor
  · rintro ⟨Λq, hq, rfl⟩
    exact map_ratCast_mem_gammaPrime_iff.mpr hq
  · intro hΛ
    obtain ⟨Λq, rfl⟩ := exists_ratList_of_mem_gammaPrime hΛ
    exact ⟨Λq, map_ratCast_mem_gammaPrime_iff.mp hΛ, rfl⟩

theorem image_map_ratCast_gammaPrimeLenRat (n q T μ : ℕ) :
    (_root_.List.map (Rat.cast : ℚ → ℝ)) '' gammaPrimeLenRat n q T μ = gammaPrimeLen n q T μ := by
  ext Λ
  constructor
  · rintro ⟨Λq, ⟨hq, hlen⟩, rfl⟩
    exact ⟨map_ratCast_mem_gammaPrime_iff.mpr hq, by simp [hlen]⟩
  · rintro ⟨hΛ, hlen⟩
    obtain ⟨Λq, rfl⟩ := exists_ratList_of_mem_gammaPrime hΛ
    exact ⟨Λq, ⟨map_ratCast_mem_gammaPrime_iff.mp hΛ, by simpa using hlen⟩, rfl⟩

theorem image_map_ratCast_gammaTRat (n q T : ℕ) :
    (_root_.List.map (Rat.cast : ℚ → ℝ)) '' gammaTRat n q T = gammaT n q T := by
  ext Λ
  constructor
  · rintro ⟨Λq, hq | ⟨Λ₀, h₀, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ (map_ratCast_mem_gammaPrime_iff.mpr hq)
    · refine Set.mem_union_right _ ⟨Λ₀.map (Rat.cast : ℚ → ℝ),
        map_ratCast_mem_gammaPrime_iff.mpr h₀, ?_⟩
      simp [listPlusRat, Catlin.C87.seqPlus]
  · rintro (hΛ | ⟨Λ₀, h₀, rfl⟩)
    · obtain ⟨Λq, rfl⟩ := exists_ratList_of_mem_gammaPrime hΛ
      exact ⟨Λq, Set.mem_union_left _ (map_ratCast_mem_gammaPrime_iff.mp hΛ), rfl⟩
    · obtain ⟨Λq, rfl⟩ := exists_ratList_of_mem_gammaPrime h₀
      refine ⟨listPlusRat T Λq,
        Set.mem_union_right _ ⟨Λq, map_ratCast_mem_gammaPrime_iff.mp h₀, rfl⟩, ?_⟩
      simp [listPlusRat, Catlin.C87.seqPlus]

end RationalEquiv

/-! ## 5. Primary convention predicate `Catlin.C87.W8.lists` (`c87:aux:W8-lists`) -/

/-- [c87:aux:W8-lists] Standing dimension and truncation-order convention for admissible multitype
lists `Γ'(T)`, `Γ'_μ(T)`, and `Γ(T)` in Chapter W8b: `1 ≤ q ≤ n` (`d = n - q + 1 ∈ [1, n]`) and
`2 ≤ T` (satisfied in particular by `T = W7a.T r z₀ q = T₀ + n` when `Dq r z₀ q < ⊤`; Catlin 1987,
pp. 156–157, Convention 34.1). -/
structure lists (n q T : ℕ) : Prop where
  /-- Form degree satisfies `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Form degree satisfies `q ≤ n`. -/
  hq_le : q ≤ n
  /-- Truncation parameter satisfies `2 ≤ T`. -/
  two_le_T : 2 ≤ T

namespace lists

variable {n q T : ℕ}

/-- Top dimension `d := n - q + 1`. -/
def d (_ : lists n q T) : ℕ :=
  topDim n q

theorem one_le_n (h : lists n q T) : 1 ≤ n :=
  le_trans h.hq_pos h.hq_le

theorem n_pos (h : lists n q T) : 0 < n :=
  h.one_le_n

theorem one_le_d (_ : lists n q T) : 1 ≤ topDim n q :=
  Nat.le_add_left 1 (n - q)

theorem d_le_n (h : lists n q T) : topDim n q ≤ n :=
  topDim_le_self h.hq_pos h.hq_le

theorem d_add_q (h : lists n q T) : topDim n q + q = n + 1 :=
  topDim_add_eq h.hq_le

theorem one_le_T (h : lists n q T) : 1 ≤ T :=
  le_trans (by decide : 1 ≤ 2) h.two_le_T

theorem T_pos (h : lists n q T) : 0 < T :=
  h.one_le_T

theorem not_dim_zero (q T : ℕ) : ¬ lists 0 q T := by
  intro h
  have := h.one_le_n
  omega

/-- Construct `lists n S.q T` from a W8 `Setting` and `2 ≤ T`. -/
theorem ofSetting (S : Setting n) (hT : 2 ≤ T) : lists n S.q T :=
  ⟨S.hq_pos, S.hq_le, hT⟩

/-- Canonical instantiation `lists n S.q S.T` at `S.T = T₀ + n` in any W8 `Setting`. -/
theorem ofSettingT (S : Setting n) : lists n S.q S.T :=
  ⟨S.hq_pos, S.hq_le, S.two_le_T⟩

/-- Instantiation under `Dq S.r S.z₀ S.q < ⊤` (`c87:aux:W8-lists`). -/
theorem ofDq (S : Setting n) (_hDq : Catlin.C87.Dq S.r S.z₀ S.q < ⊤) :
    lists n S.q S.T :=
  ofSettingT S

/-- Instantiation from `Catlin.C87.W7a.T0Params`. -/
theorem ofT0Params {T₀ : ℕ} (hp : Catlin.C87.W7a.T0Params n q T₀ T) :
    lists n q T :=
  ⟨hp.one_le_q, hp.q_le_n, hp.two_le_T⟩

/-- Instantiation from `Catlin.C87.StandingData`. -/
theorem ofStandingData (S₇ : Catlin.C87.StandingData n) :
    lists n S₇.q S₇.T :=
  ofT0Params S₇.params

end lists

end Catlin.C87.W8

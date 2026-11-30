import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Fin.Basic
import Mathlib.Order.PiLex

/-!
# Catlin.Cited.ListLex

Lexicographic order on finite sequences (blueprint leaf `found:list-lex`, Chapter W7a), proved from
Mathlib's `LinearOrder (List X)` (`Mathlib.Data.List.Lex`), together with prefix, singleton-append,
first-differing-index, order-embedding, tuple-bridge, and finite-chain rank / immediate-successor
helpers for `c87:aux:W7a-delta-properties`, `c87:aux:W7a-successor`, and `c87:aux:W8-lists`
(as well as `c87:aux:W8-order` and `c87:aux:W8-scale-facts`).
-/

set_option autoImplicit false

namespace Catlin.Cited

/-! ### Private pure-list helpers -/

private theorem eq_of_isPrefix_of_length_eq {α : Type*} {s s' : _root_.List α}
    (hp : s <+: s') (hlen : s.length = s'.length) : s = s' := by
  rcases hp with ⟨t, rfl⟩
  rw [_root_.List.length_append] at hlen
  have ht : t = [] := _root_.List.eq_nil_of_length_eq_zero (by omega)
  simp [ht]

private theorem isPrefix_and_ne_iff_take {α : Type*} {s s' : _root_.List α} :
    (s <+: s' ∧ s ≠ s') ↔ (s = s'.take s.length ∧ s.length < s'.length) := by
  constructor
  · rintro ⟨⟨t, rfl⟩, hne⟩
    refine ⟨by simp, ?_⟩
    cases t with
    | nil => exact False.elim (hne (by simp))
    | cons _ _ => simp
  · rintro ⟨heq, hlen⟩
    have hpre : s'.take s.length <+: s' :=
      ⟨s'.drop s.length, _root_.List.take_append_drop s.length s'⟩
    refine ⟨heq ▸ hpre, ?_⟩
    rintro rfl
    exact Nat.lt_irrefl _ hlen

private theorem isPrefix_append_singleton_and_ne_iff {α : Type*} {y s : _root_.List α} {a : α} :
    (y <+: s ++ [a] ∧ y ≠ s ++ [a]) ↔ y <+: s := by
  induction s generalizing y with
  | nil =>
    constructor
    · rintro ⟨⟨t, ht⟩, hne⟩
      cases y with
      | nil => exact _root_.List.nil_prefix
      | cons b y' =>
        simp only [_root_.List.cons_append] at ht
        injection ht with hb hyt
        have hy' : y' = [] := (_root_.List.append_eq_nil_iff.mp hyt).1
        subst hb; subst hy'
        exact False.elim (hne rfl)
    · intro hy
      rw [_root_.List.prefix_nil.mp hy]
      exact ⟨_root_.List.nil_prefix, by simp⟩
  | cons b s' ih =>
    cases y with
    | nil => simp
    | cons c y' =>
      simp only [_root_.List.cons_append, _root_.List.cons_prefix_cons, ne_eq,
        _root_.List.cons.injEq]
      constructor
      · rintro ⟨⟨rfl, hp⟩, hne⟩
        exact ⟨rfl, ih.mp ⟨hp, fun h => hne ⟨rfl, h⟩⟩⟩
      · rintro ⟨rfl, hp⟩
        obtain ⟨hp', hne'⟩ := ih.mpr hp
        exact ⟨⟨rfl, hp'⟩, fun h => hne' h.2⟩

/-! ### Main leaf statement (`found:list-lex`) -/

/-- [found:list-lex] Lexicographic order on finite sequences: for any linearly ordered type `X`,
the standard strict order `<` (`List.Lex (· < ·)`) on `_root_.List X` satisfies `s < s'` if and
only if either `s` is a proper initial segment of `s'` (`s <+: s' ∧ s ≠ s'`) or there is an index
`k < min s.length s'.length` with `s[i] = s'[i]` for all `i < k` and `s[k] < s'[k]`; moreover `<`
is a strict linear order (irreflexive, transitive, and any two distinct sequences are comparable).
Reference: Bourbaki, *Theory of Sets*, III §2 Ex. -/
theorem listLex (X : Type*) [LinearOrder X] :
    (∀ s s' : _root_.List X,
      s < s' ↔
        (s <+: s' ∧ s ≠ s') ∨
          ∃ (k : ℕ) (hk : k < s.length) (hk' : k < s'.length),
            (∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk')) ∧
            s[k]'hk < s'[k]'hk') ∧
    (∀ s : _root_.List X, ¬ s < s) ∧
    (∀ {s₁ s₂ s₃ : _root_.List X}, s₁ < s₂ → s₂ < s₃ → s₁ < s₃) ∧
    (∀ s s' : _root_.List X, s ≠ s' → s < s' ∨ s' < s) := by
  refine ⟨fun s s' => ?_, fun s => lt_irrefl s, fun h₁ h₂ => lt_trans h₁ h₂,
    fun s s' hne => lt_or_gt_of_ne hne⟩
  rw [_root_.List.lt_iff_exists, isPrefix_and_ne_iff_take]

/-! ### Part 1: Characterizations of `<` and `≤` and strict total order properties -/

/-- Explicit prefix / first-differing-index characterization of `<` on `_root_.List X`
(`Catlin.Cited.listLex` clause 1 with implicit arguments). -/
theorem listLex_iff {X : Type*} [LinearOrder X] {s s' : _root_.List X} :
    s < s' ↔
      (s <+: s' ∧ s ≠ s') ∨
        ∃ (k : ℕ) (hk : k < s.length) (hk' : k < s'.length),
          (∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk')) ∧
          s[k]'hk < s'[k]'hk' :=
  (listLex X).1 s s'

/-- Explicit prefix / first-differing-index characterization of `≤` on `_root_.List X`
(with respect to Mathlib's `LinearOrder (_root_.List X)`). -/
theorem listLex_le_iff {X : Type*} [LinearOrder X] {s s' : _root_.List X} :
    s ≤ s' ↔
      s <+: s' ∨
        ∃ (k : ℕ) (hk : k < s.length) (hk' : k < s'.length),
          (∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk')) ∧
          s[k]'hk < s'[k]'hk' := by
  rw [le_iff_lt_or_eq, listLex_iff]
  constructor
  · rintro ((⟨hp, _⟩ | hex) | rfl)
    · exact .inl hp
    · exact .inr hex
    · exact .inl (_root_.List.prefix_refl s)
  · rintro (hp | hex)
    · by_cases h : s = s'
      · exact .inr h
      · exact .inl (.inl ⟨hp, h⟩)
    · exact .inl (.inr hex)

/-- Definitional agreement between `<` on `_root_.List X` and `List.Lex (· < ·)`. -/
theorem listLex_iff_lex {X : Type*} [LinearOrder X] {s s' : _root_.List X} :
    s < s' ↔ _root_.List.Lex (· < ·) s s' :=
  Iff.rfl

/-- Irreflexivity of the lexicographic order on `_root_.List X`. -/
theorem listLex_irrefl {X : Type*} [LinearOrder X] (s : _root_.List X) : ¬ s < s :=
  (listLex X).2.1 s

/-- Transitivity of the lexicographic order on `_root_.List X`. -/
theorem listLex_trans {X : Type*} [LinearOrder X] {s₁ s₂ s₃ : _root_.List X}
    (h₁ : s₁ < s₂) (h₂ : s₂ < s₃) : s₁ < s₃ :=
  (listLex X).2.2.1 h₁ h₂

/-- Asymmetry of the lexicographic order on `_root_.List X`. -/
theorem listLex_asymm {X : Type*} [LinearOrder X] {s s' : _root_.List X} (h : s < s') :
    ¬ s' < s :=
  lt_asymm h

/-- Comparability of distinct sequences under the lexicographic order on `_root_.List X`. -/
theorem listLex_lt_or_gt_of_ne {X : Type*} [LinearOrder X] {s s' : _root_.List X} (h : s ≠ s') :
    s < s' ∨ s' < s :=
  (listLex X).2.2.2 s s' h

/-- Full trichotomy of the lexicographic order on `_root_.List X`. -/
theorem listLex_trichotomous {X : Type*} [LinearOrder X] (s s' : _root_.List X) :
    s < s' ∨ s = s' ∨ s' < s :=
  lt_trichotomy s s'

/-- `(_root_.List X, <)` is a `IsStrictTotalOrder` whenever `X` is linearly ordered. -/
theorem listLex_isStrictTotalOrder (X : Type*) [LinearOrder X] :
    IsStrictTotalOrder (_root_.List X) (· < ·) :=
  inferInstance

/-! ### Part 2: Prefix, append, singleton-extension, and first-differing-index helpers -/

/-- The empty list is minimal in `LinearOrder (_root_.List X)`. -/
@[simp] theorem listLex_nil_le {X : Type*} [LinearOrder X] (s : _root_.List X) : [] ≤ s :=
  listLex_le_iff.mpr (.inl _root_.List.nil_prefix)

/-- Only the empty list is `≤ []` in `LinearOrder (_root_.List X)`. -/
@[simp] theorem listLex_le_nil_iff {X : Type*} [LinearOrder X] {s : _root_.List X} :
    s ≤ [] ↔ s = [] :=
  ⟨fun h => le_antisymm h (listLex_nil_le s), fun h => h ▸ le_rfl⟩

/-- `[] < s` holds iff `s` is nonempty. -/
@[simp] theorem listLex_nil_lt_iff {X : Type*} [LinearOrder X] {s : _root_.List X} :
    [] < s ↔ s ≠ [] := by
  rw [lt_iff_le_and_ne, and_iff_right (listLex_nil_le s), ne_comm]

/-- Any proper prefix strictly precedes its extension. -/
theorem listLex_lt_of_isPrefix {X : Type*} [LinearOrder X] {s s' : _root_.List X}
    (hp : s <+: s') (hne : s ≠ s') : s < s' :=
  listLex_iff.mpr (.inl ⟨hp, hne⟩)

/-- Any prefix of strictly smaller length strictly precedes its extension. -/
theorem listLex_lt_of_isPrefix_length_lt {X : Type*} [LinearOrder X] {s s' : _root_.List X}
    (hp : s <+: s') (hlen : s.length < s'.length) : s < s' :=
  listLex_lt_of_isPrefix hp (fun h => Nat.lt_irrefl _ (h ▸ hlen))

/-- Any prefix is `≤` its extension in `LinearOrder (_root_.List X)`. -/
theorem listLex_le_of_isPrefix {X : Type*} [LinearOrder X] {s s' : _root_.List X}
    (hp : s <+: s') : s ≤ s' :=
  listLex_le_iff.mpr (.inl hp)

/-- Witnessing `s < s'` from a first differing index `k` where `s[k] < s'[k]`. -/
theorem listLex_lt_of_first_diff {X : Type*} [LinearOrder X] {s s' : _root_.List X}
    {k : ℕ} (hk : k < s.length) (hk' : k < s'.length)
    (heq : ∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk'))
    (hlt : s[k]'hk < s'[k]'hk') : s < s' :=
  listLex_iff.mpr (.inr ⟨k, hk, hk', heq, hlt⟩)

/-- If `s < s'` and `s` is not a prefix of `s'`, there is a first differing index `k` with
`s[k] < s'[k]`. -/
theorem listLex_exists_first_diff_of_lt_of_not_isPrefix {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlt : s < s') (hnp : ¬ s <+: s') :
    ∃ (k : ℕ) (hk : k < s.length) (hk' : k < s'.length),
      (∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk')) ∧
      s[k]'hk < s'[k]'hk' := by
  rcases listLex_iff.mp hlt with ⟨hp, _⟩ | hex
  · exact False.elim (hnp hp)
  · exact hex

/-- If `s < s'` and `s'.length ≤ s.length` (in particular when `s.length = s'.length`), `s` is not
a proper prefix of `s'`, so there is a first differing index `k` with `s[k] < s'[k]`. -/
theorem listLex_exists_first_diff_of_lt_of_length_ge {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlt : s < s') (hlen : s'.length ≤ s.length) :
    ∃ (k : ℕ) (hk : k < s.length) (hk' : k < s'.length),
      (∀ i (hi : i < k), s[i]'(Nat.lt_trans hi hk) = s'[i]'(Nat.lt_trans hi hk')) ∧
      s[k]'hk < s'[k]'hk' := by
  rcases listLex_iff.mp hlt with ⟨hp, hne⟩ | hex
  · exact False.elim (hne (eq_of_isPrefix_of_length_eq hp (Nat.le_antisymm hp.length_le hlen)))
  · exact hex

/-- Appending any nonempty tail strictly increases a sequence (`s < s ++ t` for `t ≠ []`). -/
theorem listLex_lt_append_of_ne_nil {X : Type*} [LinearOrder X] (s : _root_.List X)
    {t : _root_.List X} (ht : t ≠ []) : s < s ++ t := by
  refine listLex_lt_of_isPrefix ⟨t, rfl⟩ ?_
  intro h
  have hlen : s.length = (s ++ t).length := congrArg _root_.List.length h
  rw [_root_.List.length_append] at hlen
  exact ht (_root_.List.eq_nil_of_length_eq_zero (by omega))

/-- Appending a single entry strictly increases a sequence (`s < s ++ [a]`, used for `Λ < (Λ, λ̃)`
in `c87:aux:W7a-successor` and `Θ < Θ⁺` in `c87:aux:W8-order`). -/
@[simp] theorem listLex_lt_append_singleton {X : Type*} [LinearOrder X] (s : _root_.List X)
    (a : X) : s < s ++ [a] :=
  listLex_lt_append_of_ne_nil s (_root_.List.cons_ne_nil a [])

/-- Appending any tail gives an extension `s ≤ s ++ t`. -/
@[simp] theorem listLex_le_append {X : Type*} [LinearOrder X] (s t : _root_.List X) :
    s ≤ s ++ t :=
  listLex_le_of_isPrefix ⟨t, rfl⟩

/-- Left-append cancellation for `<` on `_root_.List X`. -/
@[simp] theorem listLex_append_left_lt_iff {X : Type*} [LinearOrder X]
    (s t₁ t₂ : _root_.List X) : s ++ t₁ < s ++ t₂ ↔ t₁ < t₂ := by
  induction s with
  | nil => simp
  | cons a s' ih => simp [_root_.List.cons_lt_cons_self, ih]

/-- Left-append cancellation for `≤` on `_root_.List X`. -/
@[simp] theorem listLex_append_left_le_iff {X : Type*} [LinearOrder X]
    (s t₁ t₂ : _root_.List X) : s ++ t₁ ≤ s ++ t₂ ↔ t₁ ≤ t₂ := by
  rw [← not_lt, ← not_lt, listLex_append_left_lt_iff]

/-- Comparing two single-entry extensions of the same prefix (`(s, a) < (s, b) ↔ a < b`). -/
@[simp] theorem listLex_append_singleton_lt_iff {X : Type*} [LinearOrder X]
    (s : _root_.List X) (a b : X) : s ++ [a] < s ++ [b] ↔ a < b := by
  rw [listLex_append_left_lt_iff, ← _root_.List.lex_lt, _root_.List.lex_singleton_iff]

/-- Non-strict comparison of two single-entry extensions (`(s, a) ≤ (s, b) ↔ a ≤ b`). -/
@[simp] theorem listLex_append_singleton_le_iff {X : Type*} [LinearOrder X]
    (s : _root_.List X) (a b : X) : s ++ [a] ≤ s ++ [b] ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, listLex_append_singleton_lt_iff]

/-- If `s < s'` and `s` is not a prefix of `s'`, the strict comparison persists after appending
arbitrary tails `t₁, t₂` on the right (`s ++ t₁ < s' ++ t₂`). -/
theorem listLex_append_lt_append_of_not_isPrefix {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlt : s < s') (hnp : ¬ s <+: s') (t₁ t₂ : _root_.List X) :
    s ++ t₁ < s' ++ t₂ := by
  obtain ⟨k, hk, hk', heq, hlt_k⟩ := listLex_exists_first_diff_of_lt_of_not_isPrefix hlt hnp
  have hk₁ : k < (s ++ t₁).length := by rw [_root_.List.length_append]; omega
  have hk₂ : k < (s' ++ t₂).length := by rw [_root_.List.length_append]; omega
  refine listLex_lt_of_first_diff hk₁ hk₂ (fun i hi => ?_) ?_
  · rw [_root_.List.getElem_append_left (Nat.lt_trans hi hk),
      _root_.List.getElem_append_left (Nat.lt_trans hi hk')]
    exact heq i hi
  · rw [_root_.List.getElem_append_left hk, _root_.List.getElem_append_left hk']
    exact hlt_k

/-- For sequences of equal length, appending any tail preserves `<` (`Θ < Θ' ↔ Θ⁺ < Θ'⁺` in
`c87:aux:W8-order`). -/
theorem listLex_append_lt_append_of_length_eq {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlen : s.length = s'.length) (t : _root_.List X) :
    s ++ t < s' ++ t ↔ s < s' := by
  constructor
  · intro h
    rcases lt_trichotomy s s' with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ h)
    · have hnp : ¬ s' <+: s := fun hp =>
        ne_of_lt hgt (eq_of_isPrefix_of_length_eq hp hlen.symm)
      exact False.elim (lt_asymm h (listLex_append_lt_append_of_not_isPrefix hgt hnp t t))
  · intro hlt
    have hnp : ¬ s <+: s' := fun hp =>
      ne_of_lt hlt (eq_of_isPrefix_of_length_eq hp hlen)
    exact listLex_append_lt_append_of_not_isPrefix hlt hnp t t

/-- Non-strict version of `listLex_append_lt_append_of_length_eq`. -/
theorem listLex_append_le_append_of_length_eq {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlen : s.length = s'.length) (t : _root_.List X) :
    s ++ t ≤ s' ++ t ↔ s ≤ s' := by
  rw [← not_lt, ← not_lt, listLex_append_lt_append_of_length_eq hlen.symm t]

/-- Exact characterization of all sequences strictly between `s` and `s ++ [a]`:
`s < y ∧ y < s ++ [a]` holds iff `y` extends `s` with next entry strictly below `a`
(`y = s ++ x :: t` with `x < a`). Used in `c87:aux:W7a-successor` Steps 3–4. -/
theorem listLex_between_append_singleton_iff {X : Type*} [LinearOrder X]
    {s y : _root_.List X} {a : X} :
    (s < y ∧ y < s ++ [a]) ↔ ∃ (x : X) (t : _root_.List X), y = s ++ x :: t ∧ x < a := by
  induction s generalizing y with
  | nil =>
    simp only [_root_.List.nil_append]
    constructor
    · rintro ⟨h1, h2⟩
      cases y with
      | nil => exact False.elim (lt_irrefl [] h1)
      | cons x t =>
        rw [_root_.List.cons_lt_cons_iff] at h2
        rcases h2 with hxa | ⟨_, ht⟩
        · exact ⟨x, t, rfl, hxa⟩
        · exact False.elim (_root_.List.not_lt_nil t ht)
    · rintro ⟨x, t, rfl, hxa⟩
      exact ⟨_root_.List.nil_lt_cons x t, _root_.List.Lex.rel hxa⟩
  | cons b s' ih =>
    cases y with
    | nil =>
      simp only [_root_.List.cons_append]
      constructor
      · rintro ⟨h1, _⟩
        exact False.elim (_root_.List.not_lt_nil _ h1)
      · rintro ⟨x, t, h, _⟩
        simp at h
    | cons c y' =>
      simp only [_root_.List.cons_append, _root_.List.cons_lt_cons_iff, _root_.List.cons.injEq]
      constructor
      · rintro ⟨hbc | ⟨rfl, hs'⟩, hcb | ⟨heq, hy'⟩⟩
        · exact False.elim (lt_asymm hbc hcb)
        · subst heq
          exact False.elim (lt_irrefl _ hbc)
        · exact False.elim (lt_irrefl _ hcb)
        · obtain ⟨x, t, rfl, hxa⟩ := ih.mp ⟨hs', hy'⟩
          exact ⟨x, t, ⟨rfl, rfl⟩, hxa⟩
      · rintro ⟨x, t, ⟨rfl, rfl⟩, hxa⟩
        obtain ⟨hs', hy'⟩ := ih.mpr ⟨x, t, rfl, hxa⟩
        exact ⟨.inr ⟨rfl, hs'⟩, .inr ⟨rfl, hy'⟩⟩

/-- Criterion for `s ++ [a]` to have no intermediate sequence `y`: if every extension `s ++ x :: t`
equal to `y` satisfies `a ≤ x`, then `¬ (s < y ∧ y < s ++ [a])` (`c87:aux:W7a-successor`). -/
theorem listLex_not_between_append_singleton {X : Type*} [LinearOrder X]
    {s y : _root_.List X} {a : X}
    (h : ∀ (x : X) (t : _root_.List X), y = s ++ x :: t → a ≤ x) :
    ¬ (s < y ∧ y < s ++ [a]) := by
  rw [listLex_between_append_singleton_iff]
  rintro ⟨x, t, hy, hlt⟩
  exact not_lt_of_ge (h x t hy) hlt

/-- Entrywise dominance with shorter-or-equal length implies lexicographic `≤`
(used for maximality of `Θ_max` and minimality of `Θ_min` in `c87:aux:W8-order`). -/
theorem listLex_le_of_length_le_of_getElem_le {X : Type*} [LinearOrder X]
    {s s' : _root_.List X} (hlen : s.length ≤ s'.length)
    (h : ∀ (i : ℕ) (hi : i < s.length), s[i]'hi ≤ s'[i]'(Nat.lt_of_lt_of_le hi hlen)) :
    s ≤ s' := by
  induction s generalizing s' with
  | nil => exact listLex_nil_le s'
  | cons a s₁ ih =>
    cases s' with
    | nil => simp at hlen
    | cons b s'₁ =>
      have hlen' : s₁.length ≤ s'₁.length := Nat.le_of_succ_le_succ hlen
      have h0 : a ≤ b := h 0 (by simp)
      rcases lt_or_eq_of_le h0 with hab | rfl
      · exact le_of_lt (_root_.List.Lex.rel hab)
      · refine _root_.List.cons_le_cons a (ih hlen' fun i hi => ?_)
        exact h (i + 1) (Nat.succ_lt_succ hi)

/-- If every entry of `y` at shared indices is at least the corresponding entry of `s ++ [a]`, then
`y < s ++ [a]` holds iff `y` is a prefix of `s` (used in `c87:aux:W8-order` (d) for elements below
`Θ_min⁺`). -/
theorem listLex_lt_append_singleton_iff_isPrefix {X : Type*} [LinearOrder X]
    {s y : _root_.List X} {a : X}
    (hge : ∀ (i : ℕ) (hi : i < y.length) (his : i < (s ++ [a]).length),
      (s ++ [a])[i]'his ≤ y[i]'hi) :
    y < s ++ [a] ↔ y <+: s := by
  rw [listLex_iff]
  constructor
  · rintro (hpre | ⟨k, hky, hks, _, hlt⟩)
    · exact isPrefix_append_singleton_and_ne_iff.mp hpre
    · exact False.elim (not_lt_of_ge (hge k hky hks) hlt)
  · intro hp
    exact .inl (isPrefix_append_singleton_and_ne_iff.mpr hp)

/-! ### Part 3: Order-preserving maps (`List ℚ` ↔ `List ℝ`) and `Fin m → X` tuple bridges -/

/-- Mapping by a `StrictMono` function preserves and reflects `<` on `_root_.List`
(for example `Rat.cast : ℚ → ℝ` between `c87:aux:W8-lists` and `c87:def:GammaT`). -/
theorem listLex_map_lt_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y] {f : X → Y}
    (hf : StrictMono f) {s s' : _root_.List X} :
    s.map f < s'.map f ↔ s < s' := by
  constructor
  · intro h
    rcases lt_trichotomy s s' with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (_root_.List.map_lt (fun _ _ hxy => hf hxy) hgt))
  · exact _root_.List.map_lt (fun _ _ hxy => hf hxy)

/-- Mapping by a `StrictMono` function preserves and reflects `≤` on `_root_.List`. -/
theorem listLex_map_le_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y] {f : X → Y}
    (hf : StrictMono f) {s s' : _root_.List X} :
    s.map f ≤ s'.map f ↔ s ≤ s' := by
  rw [← not_lt, ← not_lt, listLex_map_lt_iff hf]

/-- Order embedding `_root_.List X ↪o _root_.List Y` induced by a `StrictMono` map `f : X → Y`. -/
def listLex_mapOrderEmbedding {X Y : Type*} [LinearOrder X] [LinearOrder Y] {f : X → Y}
    (hf : StrictMono f) : _root_.List X ↪o _root_.List Y :=
  OrderEmbedding.ofMapLEIff (_root_.List.map f) fun _ _ => listLex_map_le_iff hf

/-- Lexicographic `<` on `_root_.List.ofFn` agrees with `Pi.Lex` on `Lex (Fin m → X)`
(connecting `_root_.List X` with `Catlin.C84.WeightTuple m`). -/
theorem listLex_ofFn_lt_iff {X : Type*} [LinearOrder X] {m : ℕ} {f g : Fin m → X} :
    _root_.List.ofFn f < _root_.List.ofFn g ↔ toLex f < toLex g := by
  rw [listLex_iff]
  change _ ↔ ∃ k : Fin m, (∀ j < k, f j = g j) ∧ f k < g k
  constructor
  · rintro (⟨hp, hne⟩ | ⟨k, hkf, hkg, heq, hlt⟩)
    · exfalso
      apply hne
      apply eq_of_isPrefix_of_length_eq hp
      simp
    · rw [_root_.List.length_ofFn] at hkf hkg
      refine ⟨⟨k, hkf⟩, fun j hj => ?_, ?_⟩
      · simpa using heq j.val hj
      · simpa using hlt
  · rintro ⟨k, heq, hlt⟩
    refine .inr ⟨k.val, by simp, by simp, fun i hi => ?_, ?_⟩
    · have hi' : (⟨i, Nat.lt_trans hi k.isLt⟩ : Fin m) < k := hi
      simpa using heq ⟨i, Nat.lt_trans hi k.isLt⟩ hi'
    · simpa using hlt

/-- Order embedding `Lex (Fin m → X) ↪o _root_.List X` sending `toLex f` to `List.ofFn f`. -/
noncomputable def listLex_ofFnOrderEmbedding {X : Type*} [LinearOrder X] (m : ℕ) :
    Lex (Fin m → X) ↪o _root_.List X :=
  OrderEmbedding.ofStrictMono (fun a => _root_.List.ofFn (ofLex a))
    fun _ _ h => listLex_ofFn_lt_iff.mpr h

/-- Non-strict `≤` agreement between `_root_.List.ofFn` and `Pi.Lex` on `Lex (Fin m → X)`. -/
theorem listLex_ofFn_le_iff {X : Type*} [LinearOrder X] {m : ℕ} {f g : Fin m → X} :
    _root_.List.ofFn f ≤ _root_.List.ofFn g ↔ toLex f ≤ toLex g :=
  (listLex_ofFnOrderEmbedding m).le_iff_le

/-! ### Part 4: Finite-chain rank `m(Λ) = #{Λ' ∈ S : Λ < Λ'}` and immediate-successor helpers -/

/-- Strict antimonotonicity of the upper-tail count `m(x) = #{z ∈ S : x < z}` on any finite subset
`S` of a linear order (`c87:aux:W7a-delta-properties` Step 2 and `c87:aux:W8-scale-facts` (b)):
if `y ∈ S` and `x < y`, then `#(S.filter (y < ·)) + 1 ≤ #(S.filter (x < ·))`. -/
theorem finset_card_gt_add_one_le {α : Type*} [LinearOrder α] (S : Finset α) {x y : α}
    (hy : y ∈ S) (hxy : x < y) :
    (S.filter (y < ·)).card + 1 ≤ (S.filter (x < ·)).card := by
  have hy_not_mem : y ∉ S.filter (y < ·) := by simp
  have hsub : insert y (S.filter (y < ·)) ⊆ S.filter (x < ·) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨hy, hxy⟩
    · obtain ⟨hzS, hyz⟩ := Finset.mem_filter.mp hz'
      exact Finset.mem_filter.mpr ⟨hzS, lt_trans hxy hyz⟩
  rw [← Finset.card_insert_of_notMem hy_not_mem]
  exact Finset.card_le_card hsub

/-- If `y ∈ S` is the immediate successor of `x` in `S` (`x < y` and no `z ∈ S` satisfies
`x < z ∧ z < y`), then `{z ∈ S : x < z} = insert y {z ∈ S : y < z}`
(`c87:aux:W7a-delta-properties` Step 4). -/
theorem finset_filter_gt_eq_insert_of_succ {α : Type*} [LinearOrder α] (S : Finset α) {x y : α}
    (hy : y ∈ S) (hxy : x < y) (hsucc : ∀ z ∈ S, ¬ (x < z ∧ z < y)) :
    S.filter (x < ·) = insert y (S.filter (y < ·)) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hzS, hxz⟩
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · exact False.elim (hsucc z hzS ⟨hxz, hzy⟩)
    · exact .inl rfl
    · exact .inr ⟨hzS, hyz⟩
  · rintro (rfl | ⟨hzS, hyz⟩)
    · exact ⟨hy, hxy⟩
    · exact ⟨hzS, lt_trans hxy hyz⟩

/-- Immediate-successor step identity `m(x) = m(y) + 1` on a finite subset `S` of a linear order
(`c87:aux:W7a-delta-properties` (3) and `c87:aux:W8-scale-facts` (a)). -/
theorem finset_card_gt_eq_add_one_of_succ {α : Type*} [LinearOrder α] (S : Finset α) {x y : α}
    (hy : y ∈ S) (hxy : x < y) (hsucc : ∀ z ∈ S, ¬ (x < z ∧ z < y)) :
    (S.filter (x < ·)).card = (S.filter (y < ·)).card + 1 := by
  rw [finset_filter_gt_eq_insert_of_succ S hy hxy hsucc,
    Finset.card_insert_of_notMem (by simp)]

/-- At an upper bound `m` of `S` (in particular at the maximum `Λ_max`), `m(Λ_max) = 0`
(`c87:aux:W7a-delta-properties` (4) and `c87:aux:W8-scale-facts` (a)). -/
theorem finset_card_gt_eq_zero_of_max {α : Type*} [LinearOrder α] (S : Finset α) {m : α}
    (hm : ∀ z ∈ S, z ≤ m) :
    (S.filter (m < ·)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz
  exact not_lt_of_ge (hm z hz)

/-- Partition identity `#{z ∈ S : x < z} + #{z ∈ S : z < x} + 1 = |S|` for `x ∈ S`
(used in `c87:aux:W8-scale-facts` (d) to deduce `m(Θ_L⁺) = |Γ(T)| - d - 1`). -/
theorem finset_card_gt_add_card_lt_add_one {α : Type*} [LinearOrder α] (S : Finset α) {x : α}
    (hx : x ∈ S) :
    (S.filter (x < ·)).card + (S.filter (· < x)).card + 1 = S.card := by
  have hdisj : Disjoint (S.filter (x < ·)) (S.filter (· < x)) := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    exact lt_asymm h1 h2
  have hx_not : x ∉ S.filter (x < ·) ∪ S.filter (· < x) := by
    simp
  have heq : insert x (S.filter (x < ·) ∪ S.filter (· < x)) = S := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _⟩)
      · exact hx
      · exact hz
      · exact hz
    · intro hz
      rcases lt_trichotomy x z with hxz | rfl | hzx
      · exact .inr (.inl ⟨hz, hxz⟩)
      · exact .inl rfl
      · exact .inr (.inr ⟨hz, hzx⟩)
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hx_not, Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- Every element `x` strictly below some element of a `Finset S` has a unique immediate successor
in `S`, namely `(S.filter (x < ·)).min'`. -/
theorem finset_exists_unique_succ_of_lt {α : Type*} [LinearOrder α] (S : Finset α) {x : α}
    (hex : ∃ z ∈ S, x < z) :
    ∃! y, y ∈ S ∧ x < y ∧ ∀ z ∈ S, ¬ (x < z ∧ z < y) := by
  have hne : (S.filter (x < ·)).Nonempty := by
    obtain ⟨z, hzS, hxz⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨hzS, hxz⟩⟩
  let y := (S.filter (x < ·)).min' hne
  obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  refine ⟨y, ⟨hyS, hxy, fun z hzS ⟨hxz, hzy⟩ => ?_⟩, fun y' ⟨hy'S, hxy', hsucc'⟩ => ?_⟩
  · exact not_lt_of_ge (Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hzS, hxz⟩)) hzy
  · have hy_le : y ≤ y' := Finset.min'_le _ y' (Finset.mem_filter.mpr ⟨hy'S, hxy'⟩)
    rcases lt_or_eq_of_le hy_le with hyy' | heq
    · exact False.elim (hsucc' y hyS ⟨hxy, hyy'⟩)
    · exact heq.symm

/-- Downward-induction uniqueness along a nonempty finite chain `(S, <)`
(`c87:aux:W7a-delta-properties` uniqueness of `δ` satisfying Catlin's (4.3)–(4.4)): any two
functions agreeing at `S.max'` and closed under immediate-successor transitions agree on all of `S`. -/
theorem finset_unique_of_max_and_succ {α β : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.Nonempty) {f g : α → β}
    (hmax : f (S.max' hS) = g (S.max' hS))
    (hstep : ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, ¬ (x < z ∧ z < y)) → f y = g y → f x = g x) :
    ∀ x ∈ S, f x = g x := by
  have key : ∀ n : ℕ, ∀ x ∈ S, (S.filter (x < ·)).card = n → f x = g x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxS hcard
      by_cases hne : (S.filter (x < ·)).Nonempty
      · set y := (S.filter (x < ·)).min' hne
        obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        have hsucc : ∀ z ∈ S, ¬ (x < z ∧ z < y) := fun z hzS ⟨hxz, hzy⟩ =>
          not_lt_of_ge (Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hzS, hxz⟩)) hzy
        have hlt_card : (S.filter (y < ·)).card < n :=
          Nat.lt_of_succ_le (hcard ▸ finset_card_gt_add_one_le S hyS hxy)
        exact hstep x hxS y hyS hxy hsucc (ih _ hlt_card y hyS rfl)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hle : x ≤ S.max' hS := Finset.le_max' S x hxS
        have hnot_lt : ¬ x < S.max' hS := by
          intro hlt
          have hmem : S.max' hS ∈ S.filter (x < ·) :=
            Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, hlt⟩
          rw [hne] at hmem
          exact Finset.notMem_empty _ hmem
        have hx_eq : x = S.max' hS := le_antisymm hle (not_lt.mp hnot_lt)
        rw [hx_eq, hmax]
  exact fun x hxS => key _ x hxS rfl

end Catlin.Cited

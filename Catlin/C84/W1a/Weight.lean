import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.C84.W1a.Weight

Weights `Λ ∈ Γ_n`, the subsets `Γ_{n,v}`, monomial weights, and the lexicographic order on tuples
in `[1, ∞]^m` (blueprint `c84:def:weight`, Catlin 1984 (1.1)–(1.2), pp. 529–530 and p. 544).

* Extended entries in `[1, ∞]` have type `WithTop ℝ`, with `1 / ∞ = 0` realized by `wtRecip`.
  Every finite entry of a `Weight n` is rational (`Weight.exists_rat`), while `WithTop ℝ` and
  `Weight.recip : Fin n → ℝ` compose directly with `Catlin.wt`, `Catlin.Poly.IsHomog`, and the
  real weights of chapter W2.
* Tuples of length `m` ordered lexicographically have type `WeightTuple m := Lex (Fin m → WithTop ℝ)`,
  so `<` and `≤` on `WeightTuple m` and on `Weight n` are always the lexicographic linear order
  (never the pointwise partial order).
* Index convention: blueprint `λ_1, …, λ_n` correspond to `Λ 0, …, Λ (n - 1)` on `Fin n`. In
  `Weight.InGammaNV v Λ`, `v` is the 1-based blueprint count (`1 ≤ v ≤ n`, or `v + 1` in `Γ_{n,v+1}`):
  entries with 0-based index `i.val ≥ v - 1` coincide.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- Reciprocal map `[1, ∞] → ℝ` sending `⊤` (`+∞`) to `0` and finite `r : ℝ` to `r⁻¹`
(`0⁻¹ = 0` in `ℝ`). -/
noncomputable def wtRecip : WithTop ℝ → ℝ
  | ⊤ => 0
  | (r : ℝ) => r⁻¹

@[simp] theorem wtRecip_top : wtRecip ⊤ = 0 := rfl

@[simp] theorem wtRecip_coe (r : ℝ) : wtRecip (r : WithTop ℝ) = r⁻¹ := rfl

@[simp] theorem wtRecip_one : wtRecip (1 : WithTop ℝ) = 1 := by
  change (1 : ℝ)⁻¹ = 1
  norm_num

@[simp] theorem wtRecip_ofNat (k : ℕ) [ k.AtLeastTwo ] :
    wtRecip (OfNat.ofNat k : WithTop ℝ) = (OfNat.ofNat k : ℝ)⁻¹ := rfl

theorem wtRecip_nonneg {x : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x) : 0 ≤ wtRecip x := by
  cases x with
  | top => simp
  | coe r =>
    have hr : (1 : ℝ) ≤ r := WithTop.coe_le_coe.mp hx
    exact inv_nonneg.mpr (by linarith)

theorem wtRecip_le_one {x : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x) : wtRecip x ≤ 1 := by
  cases x with
  | top => norm_num
  | coe r =>
    have hr : (1 : ℝ) ≤ r := WithTop.coe_le_coe.mp hx
    exact inv_le_one_of_one_le₀ hr

theorem wtRecip_eq_zero_iff {x : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x) :
    wtRecip x = 0 ↔ x = ⊤ := by
  cases x with
  | top => simp
  | coe r =>
    have hr : (1 : ℝ) ≤ r := WithTop.coe_le_coe.mp hx
    simp only [wtRecip_coe, inv_eq_zero, WithTop.coe_ne_top, iff_false]
    linarith

theorem wtRecip_pos_iff {x : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x) :
    0 < wtRecip x ↔ x ≠ ⊤ := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h => (wtRecip_eq_zero_iff hx).not.mp h.2,
    fun h => ⟨wtRecip_nonneg hx, (wtRecip_eq_zero_iff hx).not.mpr h⟩⟩

theorem wtRecip_le_wtRecip_iff {x y : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x)
    (hy : (1 : WithTop ℝ) ≤ y) : wtRecip y ≤ wtRecip x ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe s =>
      have hs : (1 : ℝ) ≤ s := WithTop.coe_le_coe.mp hy
      have hpos : 0 < s⁻¹ := inv_pos.mpr (by linarith)
      simp only [wtRecip_coe, wtRecip_top, top_le_iff, WithTop.coe_ne_top, iff_false]
      linarith
  | coe r =>
    have hr : (1 : ℝ) ≤ r := WithTop.coe_le_coe.mp hx
    cases y with
    | top =>
      simp only [wtRecip_top, wtRecip_coe, le_top, iff_true]
      exact inv_nonneg.mpr (by linarith)
    | coe s =>
      have hs : (1 : ℝ) ≤ s := WithTop.coe_le_coe.mp hy
      simp only [wtRecip_coe, WithTop.coe_le_coe]
      exact inv_le_inv₀ (by linarith) (by linarith)

theorem wtRecip_lt_wtRecip_iff {x y : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x)
    (hy : (1 : WithTop ℝ) ≤ y) : wtRecip y < wtRecip x ↔ x < y := by
  rw [← not_le, ← not_le, wtRecip_le_wtRecip_iff hy hx]

theorem wtRecip_inj {x y : WithTop ℝ} (hx : (1 : WithTop ℝ) ≤ x)
    (hy : (1 : WithTop ℝ) ≤ y) (h : wtRecip x = wtRecip y) : x = y :=
  le_antisymm ((wtRecip_le_wtRecip_iff hx hy).mp h.ge) ((wtRecip_le_wtRecip_iff hy hx).mp h.le)

/-- Order-embedding conversion `ℝ≥0∞ → WithTop ℝ` sending `⊤ ↦ ⊤` and finite `x ↦ x.toReal`. -/
noncomputable def ennrealToWithTopReal (x : ENNReal) : WithTop ℝ :=
  if x = ⊤ then ⊤ else ((x.toReal : ℝ) : WithTop ℝ)

@[simp] theorem ennrealToWithTopReal_top : ennrealToWithTopReal ⊤ = ⊤ := rfl

@[simp] theorem ennrealToWithTopReal_zero : ennrealToWithTopReal 0 = 0 := by
  simp [ennrealToWithTopReal]

theorem ennrealToWithTopReal_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennrealToWithTopReal (ENNReal.ofReal r) = (r : WithTop ℝ) := by
  simp [ennrealToWithTopReal, ENNReal.toReal_ofReal hr]

@[simp] theorem ennrealToWithTopReal_natCast (k : ℕ) :
    ennrealToWithTopReal (k : ENNReal) = (k : WithTop ℝ) := by
  simp [ennrealToWithTopReal]

theorem ennrealToWithTopReal_eq_top_iff {x : ENNReal} :
    ennrealToWithTopReal x = ⊤ ↔ x = ⊤ := by
  by_cases hx : x = ⊤ <;> simp [ennrealToWithTopReal, hx]

theorem ennrealToWithTopReal_le_iff {x y : ENNReal} :
    ennrealToWithTopReal x ≤ ennrealToWithTopReal y ↔ x ≤ y := by
  by_cases hx : x = ⊤
  · subst hx; simp [top_le_iff, ennrealToWithTopReal_eq_top_iff]
  · by_cases hy : y = ⊤
    · subst hy; simp
    · simp only [ennrealToWithTopReal, hx, hy, ↓reduceIte, WithTop.coe_le_coe]
      exact ENNReal.toReal_le_toReal hx hy

theorem ennrealToWithTopReal_lt_iff {x y : ENNReal} :
    ennrealToWithTopReal x < ennrealToWithTopReal y ↔ x < y := by
  rw [← not_le, ← not_le, ennrealToWithTopReal_le_iff]

/-- Lexicographically ordered `m`-tuples in `WithTop ℝ` (`Pi.Lex` linear order). -/
abbrev WeightTuple (m : ℕ) := Lex (Fin m → WithTop ℝ)

namespace WeightTuple

/-- Build a lexicographically ordered `m`-tuple from `Fin m → WithTop ℝ`. -/
def mk {m : ℕ} (f : Fin m → WithTop ℝ) : WeightTuple m := toLex f

/-- Read entry `i` of a `WeightTuple m`. -/
def get {m : ℕ} (A : WeightTuple m) (i : Fin m) : WithTop ℝ := ofLex A i

@[simp] theorem get_mk {m : ℕ} (f : Fin m → WithTop ℝ) (i : Fin m) :
    (mk f).get i = f i := rfl

@[ext] theorem ext {m : ℕ} {A B : WeightTuple m} (h : ∀ i, A.get i = B.get i) : A = B := by
  change toLex (ofLex A) = toLex (ofLex B)
  congr 1
  funext i
  exact h i

theorem lt_iff {m : ℕ} {A B : WeightTuple m} :
    A < B ↔ ∃ k : Fin m, (∀ j < k, A.get j = B.get j) ∧ A.get k < B.get k := Iff.rfl

theorem le_iff {m : ℕ} {A B : WeightTuple m} :
    A ≤ B ↔ A < B ∨ A = B := le_iff_lt_or_eq

end WeightTuple

/-- Predicate characterizing weight tuples `Λ ∈ Γ_n` inside `Fin n → WithTop ℝ`
(Catlin 1984 (1.1)–(1.2)). -/
def IsWeightTuple {n : ℕ} (Λ : Fin n → WithTop ℝ) : Prop :=
  (∀ i, (1 : WithTop ℝ) ≤ Λ i) ∧
  Monotone Λ ∧
  ∀ k : Fin n, Λ k = ⊤ ∨
    ∃ a : Fin n → ℕ, 1 ≤ a k ∧ (∑ j ∈ Finset.Iic k, (a j : ℝ) * wtRecip (Λ j)) = 1

/-- The set `Γ_n` of weight tuples in `(WithTop ℝ)^n`. -/
def GammaN (n : ℕ) : Set (Fin n → WithTop ℝ) := {Λ | IsWeightTuple Λ}

/-- [c84:def:weight] A Catlin weight `Λ = (λ_1, …, λ_n) ∈ Γ_n`: an `n`-tuple in `[1, ∞]`
satisfying (1.1) `λ_1 ≤ ⋯ ≤ λ_n` and (1.2) for each `k`, either `λ_k = ∞` or
`∑_{j ≤ k} a_j / λ_j = 1` for natural numbers `a_j` with `a_k ≥ 1`. -/
@[ext] structure Weight (n : ℕ) where
  /-- The underlying `n`-tuple `λ : Fin n → WithTop ℝ` (0-indexed: `val 0 = λ_1`). -/
  val : Fin n → WithTop ℝ
  /-- Every entry satisfies `1 ≤ λ_i`. -/
  one_le : ∀ i : Fin n, (1 : WithTop ℝ) ≤ val i
  /-- Condition (1.1): `λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n`. -/
  mono : Monotone val
  /-- Condition (1.2): each finite entry is an admissible rational combination of earlier ones. -/
  adm : ∀ k : Fin n, val k = ⊤ ∨
    ∃ a : Fin n → ℕ, 1 ≤ a k ∧ (∑ j ∈ Finset.Iic k, (a j : ℝ) * wtRecip (val j)) = 1

namespace Weight

variable {n : ℕ}

instance : CoeFun (Weight n) (fun _ => Fin n → WithTop ℝ) where
  coe := Weight.val

@[simp] theorem val_eq_coe (Λ : Weight n) : Λ.val = ⇑Λ := rfl

theorem isWeightTuple (Λ : Weight n) : IsWeightTuple (⇑Λ) :=
  ⟨Λ.one_le, Λ.mono, Λ.adm⟩

/-- Construct a `Weight n` from a tuple satisfying `IsWeightTuple`. -/
def ofIsWeightTuple {Λ : Fin n → WithTop ℝ} (h : IsWeightTuple Λ) : Weight n :=
  ⟨Λ, h.1, h.2.1, h.2.2⟩

/-- View `Λ : Weight n` as a lexicographically ordered `n`-tuple `WeightTuple n`. -/
def toTuple (Λ : Weight n) : WeightTuple n := WeightTuple.mk Λ.val

theorem toTuple_injective : Function.Injective (toTuple (n := n)) := by
  intro Λ₁ Λ₂ h
  ext i
  exact congrArg (fun T => WeightTuple.get T i) h

noncomputable instance : LinearOrder (Weight n) :=
  LinearOrder.lift' toTuple toTuple_injective

theorem le_def {Λ₁ Λ₂ : Weight n} : Λ₁ ≤ Λ₂ ↔ Λ₁.toTuple ≤ Λ₂.toTuple := Iff.rfl

theorem lt_def {Λ₁ Λ₂ : Weight n} : Λ₁ < Λ₂ ↔ Λ₁.toTuple < Λ₂.toTuple := Iff.rfl

theorem lt_iff_lex {Λ₁ Λ₂ : Weight n} :
    Λ₁ < Λ₂ ↔ ∃ k : Fin n, (∀ j < k, Λ₁ j = Λ₂ j) ∧ Λ₁ k < Λ₂ k := Iff.rfl

/-- The top weight `(∞, …, ∞) ∈ Γ_n`. -/
def topWeight (n : ℕ) : Weight n where
  val := fun _ => ⊤
  one_le := fun _ => le_top
  mono := monotone_const
  adm := fun _ => Or.inl rfl

/-- The bottom weight `(1, …, 1) ∈ Γ_n`. -/
def oneWeight (n : ℕ) : Weight n where
  val := fun _ => 1
  one_le := fun _ => le_rfl
  mono := monotone_const
  adm := fun k => Or.inr ⟨Pi.single k 1, by simp, by simp [Pi.single_apply]⟩

noncomputable instance : OrderTop (Weight n) where
  top := topWeight n
  le_top Λ := by
    rw [le_def, WeightTuple.le_iff]
    by_cases h : Λ = topWeight n
    · exact Or.inr (congrArg toTuple h)
    · left
      rw [WeightTuple.lt_iff]
      have hex : ∃ i : Fin n, Λ i ≠ ⊤ := by
        by_contra hall
        rw [not_exists] at hall
        exact h (Weight.ext (funext fun i => not_not.mp (hall i)))
      let k := Finset.min' (Finset.univ.filter fun i : Fin n => Λ i ≠ ⊤)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hk_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin n => Λ i ≠ ⊤)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      refine ⟨k, fun j hj => ?_, ?_⟩
      · change Λ j = ⊤
        by_contra hj_ne
        exact not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
      · change Λ k < ⊤
        exact lt_top_iff_ne_top.mpr (Finset.mem_filter.mp hk_mem).2

noncomputable instance : OrderBot (Weight n) where
  bot := oneWeight n
  bot_le Λ := by
    rw [le_def, WeightTuple.le_iff]
    by_cases h : oneWeight n = Λ
    · exact Or.inr (congrArg toTuple h)
    · left
      rw [WeightTuple.lt_iff]
      have hex : ∃ i : Fin n, (1 : WithTop ℝ) ≠ Λ i := by
        by_contra hall
        rw [not_exists] at hall
        exact h (Weight.ext (funext fun i => not_not.mp (hall i)))
      let k := Finset.min' (Finset.univ.filter fun i : Fin n => (1 : WithTop ℝ) ≠ Λ i)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hk_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin n => (1 : WithTop ℝ) ≠ Λ i)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      refine ⟨k, fun j hj => ?_, ?_⟩
      · change (1 : WithTop ℝ) = Λ j
        by_contra hj_ne
        exact not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
      · change (1 : WithTop ℝ) < Λ k
        exact lt_of_le_of_ne (Λ.one_le k) (Finset.mem_filter.mp hk_mem).2

@[simp] theorem coe_top (i : Fin n) : (⊤ : Weight n) i = ⊤ := rfl

@[simp] theorem coe_bot (i : Fin n) : (⊥ : Weight n) i = 1 := rfl

/-- The tuple of reciprocal weights `μ_i = 1 / λ_i ∈ [0, 1]` (`0` when `λ_i = ∞`),
interfacing directly with `Catlin.wt` and `Catlin.Poly.IsHomog`. -/
noncomputable def recip (Λ : Weight n) : Fin n → ℝ := fun i => wtRecip (Λ i)

@[simp] theorem recip_apply (Λ : Weight n) (i : Fin n) : Λ.recip i = wtRecip (Λ i) := rfl

theorem recip_nonneg (Λ : Weight n) (i : Fin n) : 0 ≤ Λ.recip i :=
  wtRecip_nonneg (Λ.one_le i)

theorem recip_le_one (Λ : Weight n) (i : Fin n) : Λ.recip i ≤ 1 :=
  wtRecip_le_one (Λ.one_le i)

theorem antitone_recip (Λ : Weight n) : Antitone Λ.recip := fun i j hij =>
  (wtRecip_le_wtRecip_iff (Λ.one_le i) (Λ.one_le j)).mpr (Λ.mono hij)

/-- The `Λ`-weight `∑_i (α_i + β_i) / λ_i` of a pair of multi-indices `(α, β)`
(`c84:def:weight` (3), delegating to `Catlin.wt`). -/
noncomputable abbrev monomWt (Λ : Weight n) (α β : Fin n → ℕ) : ℝ :=
  Catlin.wt Λ.recip α β

/-- `Λ` is finite if every entry satisfies `λ_i < ∞` (`c84:def:weight` (1)). -/
def IsFinite (Λ : Weight n) : Prop := ∀ i : Fin n, Λ i ≠ ⊤

theorem isFinite_iff_recip_pos (Λ : Weight n) :
    Λ.IsFinite ↔ ∀ i : Fin n, 0 < Λ.recip i :=
  forall_congr' fun i => (wtRecip_pos_iff (Λ.one_le i)).symm

/-- Real-entry extraction `(λ_1, …, λ_n) : Fin n → ℝ` for finite weights (`0` on `⊤` entries). -/
noncomputable def toRealTuple (Λ : Weight n) : Fin n → ℝ := fun i => (Λ.recip i)⁻¹

theorem coe_toRealTuple_of_ne_top (Λ : Weight n) {i : Fin n} (hi : Λ i ≠ ⊤) :
    ((Λ.toRealTuple i : ℝ) : WithTop ℝ) = Λ i := by
  cases h : Λ i with
  | top => exact False.elim (hi h)
  | coe r => simp [toRealTuple, recip, h]

theorem one_le_toRealTuple (Λ : Weight n) {i : Fin n} (hi : Λ i ≠ ⊤) :
    1 ≤ Λ.toRealTuple i := by
  have hpos : 0 < Λ.recip i := (wtRecip_pos_iff (Λ.one_le i)).mpr hi
  exact one_le_inv₀ hpos |>.mpr (Λ.recip_le_one i)

/-- Membership in `Γ_{n,v}` (`c84:def:weight` (2)), for 1-based `v`: all entries with 1-based
index `≥ v` (i.e. 0-based `i.val ≥ v - 1`) coincide. -/
def InGammaNV (v : ℕ) (Λ : Weight n) : Prop :=
  ∀ i j : Fin n, v - 1 ≤ i.val → v - 1 ≤ j.val → Λ i = Λ j

/-- The subset `Γ_{n,v} ⊆ Γ_n` (`1 ≤ v ≤ n`). -/
def GammaNV (n v : ℕ) : Set (Weight n) := {Λ | Λ.InGammaNV v}

theorem inGammaNV_iff {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (Λ : Weight n) :
    Λ.InGammaNV v ↔ ∀ i : Fin n, v - 1 ≤ i.val → Λ i = Λ ⟨v - 1, by omega⟩ := by
  constructor
  · intro h i hi
    exact h i ⟨v - 1, by omega⟩ hi le_rfl
  · intro h i j hi hj
    rw [h i hi, h j hj]

theorem inGammaNV_self (Λ : Weight n) : Λ.InGammaNV n := by
  intro i j hi hj
  have : i = j := Fin.ext (by omega)
  rw [this]

/-- Prefix `Λ^v = (λ_1, …, λ_v)` (`c84:def:weight` (4)), padded with `⊤` if `v > n`. -/
def prefixTuple (v : ℕ) (Λ : Weight n) : WeightTuple v :=
  WeightTuple.mk fun i : Fin v => if h : i.val < n then Λ ⟨i.val, h⟩ else ⊤

@[simp] theorem prefixTuple_get_of_lt {v : ℕ} (Λ : Weight n) (i : Fin v) (h : i.val < n) :
    (Λ.prefixTuple v).get i = Λ ⟨i.val, h⟩ := by
  simp [prefixTuple, h]

@[simp] theorem prefixTuple_self (Λ : Weight n) : Λ.prefixTuple n = Λ.toTuple := by
  ext i
  simp [prefixTuple, toTuple]

/-- Every finite entry of a `Weight n` is a rational number `≥ 1` (by induction on `k` using (1.2)). -/
theorem exists_rat (Λ : Weight n) (k : Fin n) :
    Λ k = ⊤ ∨ ∃ q : ℚ, 1 ≤ q ∧ Λ k = ((q : ℝ) : WithTop ℝ) := by
  suffices hrec : ∀ m : ℕ, ∀ i : Fin n, i.val = m →
      Λ i = ⊤ ∨ ∃ q : ℚ, 0 < q ∧ q ≤ 1 ∧ Λ.recip i = (q : ℝ) by
    rcases hrec k.val k rfl with htop | ⟨q, hq_pos, hq_le, hrecip⟩
    · exact Or.inl htop
    · right
      refine ⟨q⁻¹, one_le_inv₀ hq_pos |>.mpr hq_le, ?_⟩
      apply wtRecip_inj (Λ.one_le k)
      · change ((1 : ℝ) : WithTop ℝ) ≤ ((q⁻¹ : ℚ) : ℝ)
        rw [WithTop.coe_le_coe]
        exact_mod_cast (one_le_inv₀ hq_pos |>.mpr hq_le)
      · rw [← Weight.recip_apply, hrecip, wtRecip_coe]
        push_cast
        rw [inv_inv]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i him
    by_cases hi_ne_top : Λ i = ⊤
    · exact Or.inl hi_ne_top
    · right
      rcases Λ.adm i with htop | ⟨a, ha_pos, hsum⟩
      · exact False.elim (hi_ne_top htop)
      · have hprev : ∀ j : Fin n, j ∈ Finset.Iio i → ∃ q : ℚ, Λ.recip j = (q : ℝ) := by
          intro j hj
          have hj_lt : j < i := by simpa using hj
          have hlt : j.val < m := him ▸ hj_lt
          rcases ih j.val hlt j rfl with hj_top | ⟨q, _, _, hq⟩
          · exact False.elim (hi_ne_top (top_le_iff.mp (hj_top ▸ Λ.mono (le_of_lt hj_lt))))
          · exact ⟨q, hq⟩
        choose qf hqf using fun j : Finset.Iio i => hprev j.1 j.2
        have hsplit : Finset.Iic i = insert i (Finset.Iio i) := by
          ext x
          simp [Finset.mem_Iic, le_iff_eq_or_lt, eq_comm]
        have hnotmem : i ∉ Finset.Iio i := by simp
        rw [hsplit, Finset.sum_insert hnotmem] at hsum
        let S : ℚ := ∑ j ∈ (Finset.Iio i).attach, (a j.1 : ℚ) * qf j
        have hsub_rat : ∑ j ∈ Finset.Iio i, (a j : ℝ) * wtRecip (Λ j) = (S : ℝ) := by
          rw [← Finset.sum_attach (Finset.Iio i)]
          dsimp [S]
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hqf j, Weight.recip_apply]
        let q_num : ℚ := 1 - S
        let q_i : ℚ := q_num / (a i : ℚ)
        have ha_ne : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h_eq : Λ.recip i = (q_i : ℝ) := by
          have h1 : wtRecip (Λ.val i) * (a i : ℝ) = (q_num : ℝ) := by
            rw [hsub_rat] at hsum
            dsimp [q_num]
            rw [Rat.cast_sub, Rat.cast_one]
            linear_combination hsum
          change wtRecip (Λ.val i) = _
          dsimp [q_i]
          push_cast
          exact (eq_div_iff ha_ne).mpr h1
        have hpos_r : 0 < Λ.recip i := (wtRecip_pos_iff (Λ.one_le i)).mpr hi_ne_top
        have hle_r : Λ.recip i ≤ 1 := Λ.recip_le_one i
        refine ⟨q_i, ?_, ?_, h_eq⟩
        · exact_mod_cast (h_eq ▸ hpos_r)
        · exact_mod_cast (h_eq ▸ hle_r)

end Weight

end Catlin.C84

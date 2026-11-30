import Catlin.C84.W3c.DefMu
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4b.Adm

/-!
# Catlin.C84.W3c.BarLambda

The modified weight entry `λ̄_{ν+1}` (`Catlin.C84.W3.barLambda`, blueprint
`c84:aux:W3-def-barlambda`, Catlin 1984, p. 568) and the constant-tail weight
`Λ̄ = (λ_1, …, λ_ν, λ̄_{ν+1}, …, λ̄_{ν+1}) ∈ ℝ^{μ-1}` (`barLambdaTuple`, `barLambdaRecip`,
`barLambdaWeight`).

## Index & Weight Conventions
* `p`, `μ`, and `ν` follow the 1-based prefix/count convention of `BoundarySystem`, `InGammaNV`,
  `DefMu`, and `W4.extendWeight`:
  - `p + 2 ≤ k_bp ≤ ν` corresponds to `0`-based `p + 1 ≤ k.val ∧ k.val < ν` (`barLowerFinset`).
  - `ν + 1 ≤ k_bp ≤ μ - 1` corresponds to `0`-based `ν ≤ k.val ∧ k.val + 1 < μ` (`barUpperFinset`).
  - Property `(ν + 1)` corresponds to `Word.HasPropertyJNat p μ (ν + 1) recip w` (`0`-based slot
    `⟨ν, hν⟩ : Fin n`).
* `barLambda` is defined totally as `sInf (barLambdaSet p μ ν recip L' ρ₁ R)`, returning `0` when
  `barLambdaSet` is empty. Whenever `0 < recip ⟨ν, hν⟩`, `barLambdaSet` is proved finite
  (`finite_barLambdaSet`), so `barLambda` is attained as the minimum (`isLeast_barLambda`) whenever
  a candidate word exists (`ExistsNonzeroPropJOn`).
* `barLambdaWeight` bridges directly to `Catlin.C84.W4.{prefixWeight,extendWeight}`, yielding
  membership in `Γ_{μ-1, ν+1}`, finiteness, and `IsStandardWeight` for `c84:aux:W3-barlambda` (c).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

variable {n : ℕ}

/-! ## 1. Lower/upper letter-count sums and `wordLambda` (`λ(ℒ)`) -/

/-- `0`-based index set `{k : Fin n | p + 1 ≤ k.val ∧ k.val < ν}` corresponding to blueprint
indices `p + 2 ≤ k ≤ ν`. -/
def barLowerFinset (n p ν : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => p + 1 ≤ k.val ∧ k.val < ν

/-- `0`-based index set `{k : Fin n | ν ≤ k.val ∧ k.val + 1 < μ}` corresponding to blueprint
indices `ν + 1 ≤ k ≤ μ - 1`. -/
def barUpperFinset (n ν μ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => ν ≤ k.val ∧ k.val + 1 < μ

@[simp] theorem mem_barLowerFinset_iff {n p ν : ℕ} {k : Fin n} :
    k ∈ barLowerFinset n p ν ↔ p + 1 ≤ k.val ∧ k.val < ν := by
  simp [barLowerFinset]

@[simp] theorem mem_barUpperFinset_iff {n ν μ : ℕ} {k : Fin n} :
    k ∈ barUpperFinset n ν μ ↔ ν ≤ k.val ∧ k.val + 1 < μ := by
  simp [barUpperFinset]

theorem disjoint_barLowerFinset_barUpperFinset (n p ν μ : ℕ) :
    Disjoint (barLowerFinset n p ν) (barUpperFinset n ν μ) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [mem_barLowerFinset_iff] at hk1
  rw [mem_barUpperFinset_iff] at hk2
  omega

theorem barLowerFinset_union_barUpperFinset {n p ν μ : ℕ} (hpν : p + 1 ≤ ν) (hνμ : ν < μ) :
    barLowerFinset n p ν ∪ barUpperFinset n ν μ = fieldZeroFinset n p (μ - 1) := by
  ext k
  simp only [Finset.mem_union, mem_barLowerFinset_iff, mem_barUpperFinset_iff,
    mem_fieldZeroFinset_sub_one_iff]
  omega

@[simp] theorem barLowerFinset_eq_empty_of_le {n p ν : ℕ} (h : ν ≤ p + 1) :
    barLowerFinset n p ν = ∅ := by
  ext k
  simp only [mem_barLowerFinset_iff, Finset.notMem_empty, iff_false]
  omega

/-- Lower weight sum `∑_{k=p+2}^ν l_k(w) / λ_k` in `c84:aux:W3-def-barlambda`, written via
reciprocal weights `recip k = 1 / λ_k`. -/
def barLowerSum (p ν : ℕ) (recip : Fin n → ℝ) (w : Word n) : ℝ :=
  ∑ k ∈ barLowerFinset n p ν, (w.countIdx k : ℝ) * recip k

/-- Upper letter count `∑_{k=ν+1}^{μ-1} l_k(w)` in `c84:aux:W3-def-barlambda`. -/
def barUpperCount (ν μ : ℕ) (w : Word n) : ℕ :=
  ∑ k ∈ barUpperFinset n ν μ, w.countIdx k

/-- Candidate value `λ(w) := (∑_{k=ν+1}^{μ-1} l_k(w)) / (1 - ∑_{k=p+2}^ν l_k(w) / λ_k)` solving
`∑_{k=p+2}^ν l_k / λ_k + λ(w)⁻¹ ∑_{k=ν+1}^{μ-1} l_k = 1` (`c84:aux:W3-def-barlambda`). -/
noncomputable def wordLambda (p μ ν : ℕ) (recip : Fin n → ℝ) (w : Word n) : ℝ :=
  (barUpperCount ν μ w : ℝ) / (1 - barLowerSum p ν recip w)

theorem barLowerSum_nonneg (p ν : ℕ) {recip : Fin n → ℝ} (hrecip : ∀ k, 0 ≤ recip k)
    (w : Word n) :
    0 ≤ barLowerSum p ν recip w :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hrecip k)

@[simp] theorem barLowerSum_self (p : ℕ) (recip : Fin n → ℝ) (w : Word n) :
    barLowerSum p (p + 1) recip w = 0 := by
  simp [barLowerSum]

theorem barUpperCount_self_eq_length {p μ : ℕ} {w : Word n}
    (hw : ∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ) :
    barUpperCount (p + 1) μ w = w.length := by
  have heq : barUpperFinset n (p + 1) μ = fieldZeroFinset n p (μ - 1) := by
    ext k
    simp only [mem_barUpperFinset_iff, mem_fieldZeroFinset_sub_one_iff]
  rw [barUpperCount, heq]
  exact Word.sum_countIdx_finset_of_subset fun x hx =>
    mem_fieldZeroFinset_sub_one_iff.mpr (hw x hx)

/-- When `ν = p + 1`, `λ(w)` equals the word length `w.length` (`c84:aux:W3-barlambda` Step 3). -/
theorem wordLambda_self_eq_length {p μ : ℕ} (recip : Fin n → ℝ) {w : Word n}
    (hw : ∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ) :
    wordLambda p μ (p + 1) recip w = (w.length : ℝ) := by
  simp [wordLambda, barUpperCount_self_eq_length hw]

/-- Split formula identifying `propJWeightSum p μ recip ⟨ν, hν⟩ w` at index `ν + 1` with
`barLowerSum p ν recip w + barUpperCount ν μ w * recip ⟨ν, hν⟩` when `Antitone recip`. -/
theorem propJWeightSum_eq_barLower_add_barUpper {p μ ν : ℕ} {recip : Fin n → ℝ}
    (hanti : Antitone recip) (hpν : p + 1 ≤ ν) (hνμ : ν < μ) (hν : ν < n) (w : Word n) :
    propJWeightSum p μ recip ⟨ν, hν⟩ w =
      barLowerSum p ν recip w + (barUpperCount ν μ w : ℝ) * recip ⟨ν, hν⟩ := by
  unfold propJWeightSum
  rw [← barLowerFinset_union_barUpperFinset hpν hνμ,
    Finset.sum_union (disjoint_barLowerFinset_barUpperFinset n p ν μ)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k.val < ν := (mem_barLowerFinset_iff.mp hk).2
    have hrec : recip ⟨ν, hν⟩ ≤ recip k := hanti (Fin.mk_le_mk.mpr (le_of_lt hklt))
    rw [max_eq_left hrec]
  · rw [barUpperCount, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkge : ν ≤ k.val := (mem_barUpperFinset_iff.mp hk).1
    have hrec : recip k ≤ recip ⟨ν, hν⟩ := hanti (Fin.mk_le_mk.mpr hkge)
    rw [max_eq_right hrec]

theorem wordLambda_pos {p μ ν : ℕ} {recip : Fin n → ℝ} {w : Word n}
    (hup : 1 ≤ barUpperCount ν μ w) (hlo : barLowerSum p ν recip w < 1) :
    0 < wordLambda p μ ν recip w := by
  unfold wordLambda
  have hnum : (0 : ℝ) < (barUpperCount ν μ w : ℝ) := by
    have : (1 : ℝ) ≤ (barUpperCount ν μ w : ℝ) := by exact_mod_cast hup
    linarith
  exact div_pos hnum (by linarith)

/-- Defining linear equation of `λ(w)` in `c84:aux:W3-def-barlambda`:
`∑_{k=p+2}^ν l_k / λ_k + λ(w)⁻¹ ∑_{k=ν+1}^{μ-1} l_k = 1`. -/
theorem barLowerSum_add_inv_wordLambda_mul_eq_one {p μ ν : ℕ} {recip : Fin n → ℝ} {w : Word n}
    (hup : 1 ≤ barUpperCount ν μ w) (hlo : barLowerSum p ν recip w < 1) :
    barLowerSum p ν recip w + (wordLambda p μ ν recip w)⁻¹ * (barUpperCount ν μ w : ℝ) = 1 := by
  unfold wordLambda
  have hup_ne : (barUpperCount ν μ w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (barUpperCount ν μ w : ℝ) := by exact_mod_cast hup
    linarith
  have hden_ne : 1 - barLowerSum p ν recip w ≠ 0 := by linarith
  rw [inv_div]
  field_simp
  ring

/-- Strict upper bound `λ(w) < λ_{ν+1}` (`= (recip ⟨ν, hν⟩)⁻¹`) for any word `w` with property
`(ν + 1)` and `barUpperCount ν μ w ≥ 1` (`c84:aux:W3-barlambda` (a)). -/
theorem wordLambda_lt_inv_recip {p μ ν : ℕ} {recip : Fin n → ℝ} (hanti : Antitone recip)
    (hν : ν < n) (hrec_pos : 0 < recip ⟨ν, hν⟩) {w : Word n}
    (hw : Word.HasPropertyJ p μ recip ⟨ν, hν⟩ w) (hup : 1 ≤ barUpperCount ν μ w) :
    wordLambda p μ ν recip w < (recip ⟨ν, hν⟩)⁻¹ := by
  have hpν : p + 1 ≤ ν := hw.1
  have hνμ_succ : ν + 1 < μ := hw.2.1
  have hνμ : ν < μ := by omega
  have hsum_lt : barLowerSum p ν recip w + (barUpperCount ν μ w : ℝ) * recip ⟨ν, hν⟩ < 1 := by
    rw [← propJWeightSum_eq_barLower_add_barUpper hanti hpν hνμ hν w]
    exact hw.2.2.2.2.2
  have hup_pos : (0 : ℝ) < (barUpperCount ν μ w : ℝ) := by
    have : (1 : ℝ) ≤ (barUpperCount ν μ w : ℝ) := by exact_mod_cast hup
    linarith
  have hlo_lt : barLowerSum p ν recip w < 1 := by
    have hprod_pos : 0 < (barUpperCount ν μ w : ℝ) * recip ⟨ν, hν⟩ := mul_pos hup_pos hrec_pos
    linarith
  have hden_pos : 0 < 1 - barLowerSum p ν recip w := by linarith
  unfold wordLambda
  rw [div_lt_iff₀ hden_pos]
  have hmul := mul_lt_mul_of_pos_right
    (show (barUpperCount ν μ w : ℝ) * recip ⟨ν, hν⟩ < 1 - barLowerSum p ν recip w by linarith)
    (inv_pos.mpr hrec_pos)
  rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hrec_pos), mul_one, mul_comm] at hmul

/-- If a word `w` with property `(ν + 1)` has `barUpperCount ν μ w = 0`, then `ν ≥ p + 2` and `w`
already has property `(ν)` (`0`-based `⟨ν - 1, _⟩`, used in `c84:aux:W3-barlambda` Step 1). -/
theorem hasPropertyJ_pred_of_barUpperCount_eq_zero {p μ ν : ℕ} {recip : Fin n → ℝ}
    (hanti : Antitone recip) (hν : ν < n) {w : Word n}
    (hw : Word.HasPropertyJ p μ recip ⟨ν, hν⟩ w) (hup0 : barUpperCount ν μ w = 0) :
    p + 2 ≤ ν ∧ Word.HasPropertyJ p μ recip ⟨ν - 1, by omega⟩ w := by
  rcases hw with ⟨hpν, hνμ, hlen, hord, hletters, hsum⟩
  change p + 1 ≤ ν at hpν
  change ν + 1 < μ at hνμ
  have hall_lt : ∀ x ∈ w, x.1.val < ν := by
    intro x hx
    by_contra hge
    have hx_up : x.1 ∈ barUpperFinset n ν μ :=
      mem_barUpperFinset_iff.mpr ⟨not_lt.mp hge, (hletters x hx).2⟩
    have hpos : 0 < w.countIdx x.1 := Word.countIdx_pos_of_mem hx
    have hle : w.countIdx x.1 ≤ barUpperCount ν μ w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx_up
    omega
  have hex_letter : ∃ x ∈ w, True := by
    cases w with
    | nil => simp at hlen
    | cons y rest => exact ⟨y, by simp, trivial⟩
  rcases hex_letter with ⟨x₀, hx₀, _⟩
  have hp2 : p + 2 ≤ ν := by
    have h1 := (hletters x₀ hx₀).1
    have h2 := hall_lt x₀ hx₀
    omega
  refine ⟨hp2, ?_, ?_, hlen, hord, hletters, ?_⟩
  · dsimp; omega
  · dsimp; omega
  · have hpred_eq : propJWeightSum p μ recip ⟨ν - 1, by omega⟩ w = barLowerSum p ν recip w := by
      unfold propJWeightSum barLowerSum
      have hsub : ∑ k ∈ fieldZeroFinset n p (μ - 1),
          (w.countIdx k : ℝ) * max (recip k) (recip ⟨ν - 1, by omega⟩) =
          ∑ k ∈ barLowerFinset n p ν,
            (w.countIdx k : ℝ) * max (recip k) (recip ⟨ν - 1, by omega⟩) := by
        symm
        refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk_not => ?_)
        · rw [mem_barLowerFinset_iff] at hk
          rw [mem_fieldZeroFinset_sub_one_iff]
          omega
        · have hcnt0 : w.countIdx k = 0 :=
            Word.countIdx_eq_zero_of_forall_ne fun x hx hxk =>
              hk_not (mem_barLowerFinset_iff.mpr ⟨hxk ▸ (hletters x hx).1, hxk ▸ hall_lt x hx⟩)
          simp [hcnt0]
      rw [hsub]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k.val ≤ ν - 1 := by
        have := (mem_barLowerFinset_iff.mp hk).2
        omega
      have hrec : recip ⟨ν - 1, by omega⟩ ≤ recip k := hanti (Fin.mk_le_mk.mpr hkle)
      rw [max_eq_left hrec]
    have hsplit := propJWeightSum_eq_barLower_add_barUpper (p := p) (μ := μ) (ν := ν)
      hanti hpν (by omega) hν w
    rw [hup0, Nat.cast_zero, zero_mul, add_zero] at hsplit
    rw [hpred_eq, ← hsplit]
    exact hsum

/-! ## 2. `barLambdaSet`, total `barLambda` (`c84:aux:W3-def-barlambda`), and attainment -/

/-- Candidate word predicate for `c84:aux:W3-def-barlambda`: `w` has property `(ν + 1)` and
`ℒ(w) ∂ρ₁` does not vanish identically on `R`. -/
def IsBarLambdaWord (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) (w : Word n) : Prop :=
  Word.HasPropertyJNat p μ (ν + 1) recip w ∧
    ∃ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z ≠ 0

/-- Set of candidate values `{λ(w) | IsBarLambdaWord p μ ν recip L' ρ₁ R w}` minimized in
`c84:aux:W3-def-barlambda`. -/
def barLambdaSet (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) : Set ℝ :=
  {t : ℝ | ∃ w : Word n, IsBarLambdaWord p μ ν recip L' ρ₁ R w ∧ t = wordLambda p μ ν recip w}

/-- [c84:aux:W3-def-barlambda] The modified weight entry `λ̄_{ν+1} := min_ℒ λ(ℒ)` (Catlin 1984,
p. 568) over all lists `ℒ = ℒ(w; L')` with property `(ν + 1)` such that `ℒ ∂ρ₁` is not identically
zero on `R` (`0` when no such list exists). -/
noncomputable def barLambda (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) : ℝ :=
  sInf (barLambdaSet p μ ν recip L' ρ₁ R)

theorem barLambda_def (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) :
    barLambda p μ ν recip L' ρ₁ R = sInf (barLambdaSet p μ ν recip L' ρ₁ R) := rfl

theorem barLambdaSet_nonempty_iff (p μ ν : ℕ) (recip : Fin n → ℝ) (L' : Fin n → VField n)
    (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) :
    (barLambdaSet p μ ν recip L' ρ₁ R).Nonempty ↔ ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R := by
  constructor
  · rintro ⟨_, w, hw, rfl⟩
    exact ⟨w, hw.1, hw.2⟩
  · rintro ⟨w, hw1, hw2⟩
    exact ⟨wordLambda p μ ν recip w, w, ⟨hw1, hw2⟩, rfl⟩

theorem barLambdaSet_eq_empty_of_not_exists {p μ ν : ℕ} {recip : Fin n → ℝ}
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (h : ¬ ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R) :
    barLambdaSet p μ ν recip L' ρ₁ R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨w, hw, _⟩
  exact h ⟨w, hw.1, hw.2⟩

theorem barLambda_eq_zero_of_not_exists {p μ ν : ℕ} {recip : Fin n → ℝ}
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (h : ¬ ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R) :
    barLambda p μ ν recip L' ρ₁ R = 0 := by
  simp [barLambda, barLambdaSet_eq_empty_of_not_exists h]

theorem barLambda_eq_zero_of_ge_dim {p μ ν : ℕ} (hν : n ≤ ν) (recip : Fin n → ℝ)
    (L' : Fin n → VField n) (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) :
    barLambda p μ ν recip L' ρ₁ R = 0 := by
  apply barLambda_eq_zero_of_not_exists
  rintro ⟨w, hw, _⟩
  rw [Word.hasPropertyJNat_succ_iff] at hw
  rcases hw with ⟨hνlt, _⟩
  omega

/-- Finiteness of `barLambdaSet` whenever `recip ⟨ν, hν⟩ > 0` (`c84:aux:W3-barlambda` (a)): every
active letter count `l_k(w)` is bounded above by `⌊(recip ⟨ν, hν⟩)⁻¹⌋₊`. -/
theorem finite_barLambdaSet (p μ ν : ℕ) {recip : Fin n → ℝ}
    (hrec : ∀ hν : ν < n, 0 < recip ⟨ν, hν⟩)
    (L' : Fin n → VField n) (ρ₁ : Cn n → ℝ) (R : Set (Cn n)) :
    (barLambdaSet p μ ν recip L' ρ₁ R).Finite := by
  by_cases hν : ν < n
  · have hc₀ : 0 < recip ⟨ν, hν⟩ := hrec hν
    let box : Set (Fin n → ℕ) :=
      Set.pi Set.univ fun _ : Fin n => Set.Iic ⌊(recip ⟨ν, hν⟩)⁻¹⌋₊
    have hbox_fin : box.Finite := Set.Finite.pi fun _ => Set.finite_le_nat _
    let F : (Fin n → ℕ) → ℝ := fun cnt =>
      ((∑ k ∈ barUpperFinset n ν μ, cnt k : ℕ) : ℝ) /
        (1 - ∑ k ∈ barLowerFinset n p ν, (cnt k : ℝ) * recip k)
    refine (hbox_fin.image F).subset ?_
    rintro t ⟨w, ⟨hwNat, _⟩, rfl⟩
    obtain ⟨_, hw⟩ := (Word.hasPropertyJNat_succ_iff p μ ν recip w).mp hwNat
    refine ⟨w.countIdx, ?_, rfl⟩
    intro k _
    simp only [Set.mem_Iic]
    by_cases hk : k ∈ fieldZeroFinset n p (μ - 1)
    · have hnonneg : ∀ m ∈ fieldZeroFinset n p (μ - 1),
          0 ≤ (w.countIdx m : ℝ) * max (recip m) (recip ⟨ν, hν⟩) := fun m _ =>
        mul_nonneg (Nat.cast_nonneg _) (le_trans (le_of_lt hc₀) (le_max_right _ _))
      have hterm_le : (w.countIdx k : ℝ) * recip ⟨ν, hν⟩ ≤
          propJWeightSum p μ recip ⟨ν, hν⟩ w := by
        calc (w.countIdx k : ℝ) * recip ⟨ν, hν⟩
            ≤ (w.countIdx k : ℝ) * max (recip k) (recip ⟨ν, hν⟩) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
          _ ≤ propJWeightSum p μ recip ⟨ν, hν⟩ w :=
              Finset.single_le_sum hnonneg hk
      have hlt1 : (w.countIdx k : ℝ) * recip ⟨ν, hν⟩ < 1 :=
        lt_of_le_of_lt hterm_le hw.2.2.2.2.2
      have hle_inv : (w.countIdx k : ℝ) ≤ (recip ⟨ν, hν⟩)⁻¹ := by
        have hmul := mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr hc₀)
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hc₀), mul_one, one_mul] at hmul
        exact le_of_lt hmul
      exact Nat.le_floor hle_inv
    · have h0 : w.countIdx k = 0 :=
        Word.countIdx_eq_zero_of_forall_ne fun x hx hxk =>
          hk (hxk ▸ hw.mem_fieldZeroFinset hx)
      simp [h0]
  · have hemp : barLambdaSet p μ ν recip L' ρ₁ R = ∅ := by
      apply barLambdaSet_eq_empty_of_not_exists
      rintro ⟨w, hw, _⟩
      obtain ⟨hνlt, _⟩ := (Word.hasPropertyJNat_succ_iff p μ ν recip w).mp hw
      exact hν hνlt
    simp [hemp]

/-- Attainment of the minimum in `c84:aux:W3-def-barlambda` (`c84:aux:W3-barlambda` (a)): whenever
`recip ⟨ν, hν⟩ > 0` and a candidate word exists, `barLambda` is the least element of
`barLambdaSet`. -/
theorem isLeast_barLambda {p μ ν : ℕ} {recip : Fin n → ℝ}
    (hrec : ∀ hν : ν < n, 0 < recip ⟨ν, hν⟩)
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (hne : ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R) :
    IsLeast (barLambdaSet p μ ν recip L' ρ₁ R) (barLambda p μ ν recip L' ρ₁ R) := by
  have hfin := finite_barLambdaSet p μ ν hrec L' ρ₁ R
  have htf_ne : hfin.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty hfin).mpr
      ((barLambdaSet_nonempty_iff p μ ν recip L' ρ₁ R).mpr hne)
  let m : ℝ := hfin.toFinset.min' htf_ne
  have hm_least : IsLeast (barLambdaSet p μ ν recip L' ρ₁ R) m :=
    ⟨(Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem _ htf_ne),
      fun x hx => Finset.min'_le _ x ((Set.Finite.mem_toFinset hfin).mpr hx)⟩
  rwa [barLambda_def, hm_least.csInf_eq]

theorem exists_word_eq_barLambda {p μ ν : ℕ} {recip : Fin n → ℝ}
    (hrec : ∀ hν : ν < n, 0 < recip ⟨ν, hν⟩)
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    (hne : ExistsNonzeroPropJOn p μ ν recip L' ρ₁ R) :
    ∃ w₀ : Word n, IsBarLambdaWord p μ ν recip L' ρ₁ R w₀ ∧
      wordLambda p μ ν recip w₀ = barLambda p μ ν recip L' ρ₁ R := by
  obtain ⟨w₀, hw₀, heq⟩ := (isLeast_barLambda hrec hne).1
  exact ⟨w₀, hw₀, heq.symm⟩

theorem barLambda_le_wordLambda {p μ ν : ℕ} {recip : Fin n → ℝ}
    (hrec : ∀ hν : ν < n, 0 < recip ⟨ν, hν⟩)
    {L' : Fin n → VField n} {ρ₁ : Cn n → ℝ} {R : Set (Cn n)}
    {w : Word n} (hw : IsBarLambdaWord p μ ν recip L' ρ₁ R w) :
    barLambda p μ ν recip L' ρ₁ R ≤ wordLambda p μ ν recip w :=
  (isLeast_barLambda hrec ⟨w, hw.1, hw.2⟩).2 ⟨w, hw, rfl⟩

/-! ## 3. Constant-tail tuple `Λ̄ ∈ ℝ^{μ-1}` and `Weight (μ - 1)` bridge (`W4.extendWeight`) -/

/-- Constant-tail real tuple `Λ̄ = (λ_1, …, λ_ν, λ̄_{ν+1}, …, λ̄_{ν+1}) ∈ ℝ^{μ-1}` of
`c84:aux:W3-def-barlambda`. -/
def barLambdaTuple (μ ν : ℕ) (lam : Fin n → ℝ) (barLam : ℝ) (i : Fin (μ - 1)) : ℝ :=
  if hi : i.val < ν ∧ i.val < n then lam ⟨i.val, hi.2⟩ else barLam

/-- Reciprocal weight tuple `(1/λ_1, …, 1/λ_ν, 1/λ̄_{ν+1}, …, 1/λ̄_{ν+1}) : Fin (μ - 1) → ℝ`
corresponding to `Λ̄`. -/
noncomputable def barLambdaRecip (μ ν : ℕ) (recip : Fin n → ℝ) (barLam : ℝ)
    (i : Fin (μ - 1)) : ℝ :=
  if hi : i.val < ν ∧ i.val < n then recip ⟨i.val, hi.2⟩ else barLam⁻¹

@[simp] theorem barLambdaTuple_of_lt {μ ν : ℕ} (lam : Fin n → ℝ) (barLam : ℝ)
    {i : Fin (μ - 1)} (hiν : i.val < ν) (hin : i.val < n) :
    barLambdaTuple μ ν lam barLam i = lam ⟨i.val, hin⟩ := by
  simp [barLambdaTuple, hiν, hin]

@[simp] theorem barLambdaTuple_of_ge {μ ν : ℕ} (lam : Fin n → ℝ) (barLam : ℝ)
    {i : Fin (μ - 1)} (hi : ν ≤ i.val) :
    barLambdaTuple μ ν lam barLam i = barLam := by
  have hnot : ¬ (i.val < ν ∧ i.val < n) := fun h => not_lt_of_ge hi h.1
  simp [barLambdaTuple, hnot]

@[simp] theorem barLambdaRecip_of_lt {μ ν : ℕ} (recip : Fin n → ℝ) (barLam : ℝ)
    {i : Fin (μ - 1)} (hiν : i.val < ν) (hin : i.val < n) :
    barLambdaRecip μ ν recip barLam i = recip ⟨i.val, hin⟩ := by
  simp [barLambdaRecip, hiν, hin]

@[simp] theorem barLambdaRecip_of_ge {μ ν : ℕ} (recip : Fin n → ℝ) (barLam : ℝ)
    {i : Fin (μ - 1)} (hi : ν ≤ i.val) :
    barLambdaRecip μ ν recip barLam i = barLam⁻¹ := by
  have hnot : ¬ (i.val < ν ∧ i.val < n) := fun h => not_lt_of_ge hi h.1
  simp [barLambdaRecip, hnot]

/-- Admissibility of `wordLambda p μ ν Λ.recip w` in `W4.adm (W4.prefixWeight ν Λ)` whenever
`barUpperCount ν μ w ≥ 1`, `barLowerSum p ν Λ.recip w < 1`, and `λ_ν ≤ wordLambda`
(`c84:aux:W3-barlambda` (c)). -/
theorem wordLambda_mem_adm {p μ ν : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    (hpν : p + 1 ≤ ν) (hνn : ν ≤ n) {w : Word n}
    (hup : 1 ≤ barUpperCount ν μ w) (hlo : barLowerSum p ν Λ.recip w < 1)
    (hle_last : Λ.toRealTuple ⟨ν - 1, by omega⟩ ≤ wordLambda p μ ν Λ.recip w) :
    wordLambda p μ ν Λ.recip w ∈ W4.adm (W4.prefixWeight ν Λ) := by
  have hν_pos : 0 < ν := by omega
  have hpref_fin : (W4.prefixWeight ν Λ).IsFinite :=
    W4.prefixWeight_isFinite_of_ne_top hν_pos hνn (hfin ⟨ν - 1, by omega⟩)
  let c : Fin ν → ℕ := fun i =>
    if p + 1 ≤ i.val then w.countIdx ⟨i.val, lt_of_lt_of_le i.isLt hνn⟩ else 0
  have hc_sum : (∑ i : Fin ν, (c i : ℝ) * (W4.prefixWeight ν Λ).recip i) =
      barLowerSum p ν Λ.recip w := by
    unfold barLowerSum
    have h1 : (∑ i : Fin ν, (c i : ℝ) * (W4.prefixWeight ν Λ).recip i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ν => p + 1 ≤ i.val),
          (w.countIdx ⟨i.val, lt_of_lt_of_le i.isLt hνn⟩ : ℝ) *
            Λ.recip ⟨i.val, lt_of_lt_of_le i.isLt hνn⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hin : i.val < n := lt_of_lt_of_le i.isLt hνn
      have hrec : (W4.prefixWeight ν Λ).recip i = Λ.recip ⟨i.val, hin⟩ := by
        simp [Weight.recip, hin]
      by_cases hi : p + 1 ≤ i.val
      · simp only [c, hi, ↓reduceIte]
        rw [hrec]
      · simp only [c, hi, ↓reduceIte, Nat.cast_zero, zero_mul]
    rw [h1]
    refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hνn⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_barLowerFinset_iff.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_barLowerFinset_iff.mp hk
      exact ⟨⟨k.val, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
    · intro _ _
      rfl
  have hlast_eq : (W4.prefixWeight ν Λ).toRealTuple ⟨ν - 1, by omega⟩ =
      Λ.toRealTuple ⟨ν - 1, by omega⟩ := by
    simp [Weight.toRealTuple, Weight.recip, show ν - 1 < n by omega]
  have hadm := W4.div_one_sub_mem_adm_of_last_le hν_pos hpref_fin c hup
    (by rwa [hc_sum]) (by rw [hlast_eq, hc_sum]; exact hle_last)
  rw [hc_sum] at hadm
  exact hadm

/-- Constant-tail Catlin weight `Λ̄ ∈ Γ_{μ-1, ν+1}` built from `Λ : Weight n` and an admissible
entry `barLam ∈ W4.adm (W4.prefixWeight ν Λ)` (`c84:aux:W3-def-barlambda`,
`c84:aux:W3-barlambda` (c)). -/
def barLambdaWeight {Λ : Weight n} (μ ν : ℕ) {barLam : ℝ}
    (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)) : Weight (μ - 1) :=
  W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) hbar

theorem barLambdaWeight_inGammaNV {Λ : Weight n} (μ ν : ℕ) {barLam : ℝ}
    (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)) :
    (barLambdaWeight μ ν hbar).InGammaNV (ν + 1) :=
  W4.extendWeight_inGammaNV (W4.prefixWeight ν Λ) hbar

theorem barLambdaWeight_isFinite {Λ : Weight n} (μ ν : ℕ) {barLam : ℝ}
    (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)) :
    (barLambdaWeight μ ν hbar).IsFinite :=
  W4.extendWeight_isFinite (W4.prefixWeight ν Λ) hbar

theorem barLambdaWeight_recip_eq {Λ : Weight n} (μ : ℕ) {ν : ℕ} (hνn : ν ≤ n) {barLam : ℝ}
    (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)) :
    (barLambdaWeight μ ν hbar).recip = barLambdaRecip μ ν Λ.recip barLam := by
  funext i
  by_cases hi : i.val < ν
  · have hin : i.val < n := lt_of_lt_of_le hi hνn
    rw [barLambdaWeight, W4.extendWeight_recip_of_lt _ hbar i hi, barLambdaRecip_of_lt _ _ hi hin]
    simp [Weight.recip, hin]
  · rw [barLambdaWeight, W4.extendWeight_recip_of_ge _ hbar i (not_lt.mp hi),
      barLambdaRecip_of_ge _ _ (not_lt.mp hi)]

theorem barLambdaWeight_isStandardWeight {p : ℕ} {Λ : Weight n} (hstd : IsStandardWeight p Λ)
    (μ : ℕ) {ν : ℕ} (hpν : p + 1 ≤ ν) (hνn : ν ≤ n) {barLam : ℝ}
    (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)) (h3 : 3 ≤ barLam) :
    IsStandardWeight p (barLambdaWeight μ ν hbar) := by
  refine ⟨barLambdaWeight_isFinite μ ν hbar, ⟨?_, ?_⟩, ?_⟩
  · intro hpos
    have h0ν : (0 : ℕ) < ν := by omega
    have h0n : (0 : ℕ) < n := by omega
    rw [barLambdaWeight, W4.extendWeight_apply_of_lt _ hbar ⟨0, hpos⟩ h0ν,
      W4.prefixWeight_apply_of_lt Λ ⟨0, h0ν⟩ h0n]
    exact hstd.2.1.1 h0n
  · intro j hj1 hjp
    have hjν : j.val < ν := by omega
    have hjn : j.val < n := by omega
    rw [barLambdaWeight, W4.extendWeight_apply_of_lt _ hbar j hjν,
      W4.prefixWeight_apply_of_lt Λ ⟨j.val, hjν⟩ hjn]
    exact hstd.2.1.2 ⟨j.val, hjn⟩ hj1 hjp
  · intro j hj
    by_cases hjν : j.val < ν
    · have hjn : j.val < n := lt_of_lt_of_le hjν hνn
      rw [barLambdaWeight, W4.extendWeight_apply_of_lt _ hbar j hjν,
        W4.prefixWeight_apply_of_lt Λ ⟨j.val, hjν⟩ hjn]
      exact hstd.2.2 ⟨j.val, hjn⟩ hj
    · rw [barLambdaWeight, W4.extendWeight_apply_of_ge _ hbar j (not_lt.mp hjν)]
      exact WithTop.coe_le_coe.mpr h3

end Catlin.C84.W3

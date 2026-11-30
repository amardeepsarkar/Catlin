import Mathlib
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.CommutatorMultitype

/-!
# Catlin.C84.W2b.NF

The no-forbidden-distinguished-weight condition `NF(ρ; λ_1, …, λ_v)` (`Catlin.C84.W2.NF`, blueprint
`c84:aux:W2-def-NF`, Catlin 1984 §9, Definition 6.5), together with its ambient setting bundle
`NFSetting`, the base-rank prefix tuple `basePrefixTuple p = (1, 2, …, 2)`, downward pointwise
monotonicity of `Distinguished`, the prefix-capping operator `capWeightAt`, and equivalence /
monotonicity / multitype-bound API.

* `Catlin.C84.W2.NF ρ π` (`c84:aux:W2-def-NF`): parameterized by `ρ : Cn n → ℝ` and
  `π : WeightTuple v = Lex (Fin v → WithTop ℝ)`, matching `Weight.prefixTuple v`,
  `multitypePrefix v ρ 0`, and `commutatorMultitypeV B` directly without casts across all downstream
  nodes (`c84:aux:W2-NF-sources`, `c84:aux:W2-contradiction`, `c84:aux:W2-no-annihilator`,
  `c84:lem:9.1`).
* `nf_iff_forall_real`: whenever `π` is nondecreasing (`Monotone (ofLex π)` — automatic for every
  `Λ.prefixTuple v`), `NF ρ π` is equivalent to forbidding only finite real tail values `μ : ℝ`
  (`nf_iff_forall_real_prefixTuple`).
* `nf_iff_forall_distinguished_prefixTuple_le`: for `v ≤ n`, `NF ρ π` is equivalent to
  `∀ Λbar ∈ Distinguished ρ 0, Λbar.prefixTuple v ≤ π`; consequently `NF` is unconditionally
  monotone in `π` with respect to the lexicographic order (`NF.mono`) and follows immediately from
  `multitypePrefix v ρ 0 ≤ π` (`NF.of_multitypePrefix_le`, `c84:aux:W2-NF-sources` (a)).

Index convention:
* `1`-based prefix length `1 ≤ v ≤ n` corresponds to `WeightTuple v` indexed by `0 ≤ i.val < v`.
* `1`-based `1 ≤ m ≤ v` corresponds to `0`-based `m : Fin n` with `hm : m.val < v`: entries `< m`
  are `λ_1, …, λ_{m_bp - 1}`, and entries `≥ m` equal `μ := Λbar m > λ_{m_bp}`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

/-! ## 1. Primary definition `Catlin.C84.W2.NF` (`c84:aux:W2-def-NF`) and companions -/

/-- [c84:aux:W2-def-NF] The no-forbidden-distinguished-weight condition `NF(ρ; λ_1, …, λ_v)` at
`0 ∈ ℂⁿ` (Catlin 1984 §9, Definition 6.5): there is no pair `(m, Λbar)` with `1`-based
`1 ≤ m ≤ v` (`0`-based `m : Fin n` with `hm : m.val < v`),
`Λbar = (λ_1, …, λ_{m-1}, μ, …, μ) ∈ Γ_n`, and `μ = Λbar m > λ_m` such that `Λbar` is
distinguished for `ρ` at `0` (`Λbar ∈ Distinguished ρ 0`). -/
def NF {n v : ℕ} (ρ : Cn n → ℝ) (π : WeightTuple v) : Prop :=
  ∀ (m : Fin n) (hm : m.val < v) (Λbar : Weight n),
    (∀ j : Fin n, (hjm : j < m) → Λbar j = π.get ⟨j.val, Nat.lt_trans hjm hm⟩) →
    (∀ j : Fin n, m ≤ j → Λbar j = Λbar m) →
    π.get ⟨m.val, hm⟩ < Λbar m →
    Λbar ∉ Distinguished ρ 0

/-- Convenience abbreviation `NFOfWeight ρ v Λ := NF ρ (Λ.prefixTuple v)` for `Λ : Weight n`. -/
abbrev NFOfWeight {n : ℕ} (ρ : Cn n → ℝ) (v : ℕ) (Λ : Weight n) : Prop :=
  NF ρ (Λ.prefixTuple v)

/-- Convenience abbreviation `NFReal ρ lam` for an unbundled real prefix `lam : Fin v → ℝ`. -/
def NFReal {n v : ℕ} (ρ : Cn n → ℝ) (lam : Fin v → ℝ) : Prop :=
  NF ρ (WeightTuple.mk fun i => (lam i : WithTop ℝ))

/-- Bundled ambient setting of Definition `c84:aux:W2-def-NF` ("Let `ρ` be a real smooth function
near `0 ∈ ℂⁿ` with `ρ(0) = 0`, `dρ(0) ≠ 0`, and let `(λ_1, …, λ_v)` be the first `v` entries of a
finite weight in `Γ_n`, `1 ≤ v ≤ n`"). -/
structure NFSetting {n v : ℕ} (ρ : Cn n → ℝ) (π : WeightTuple v) : Prop where
  /-- Lower prefix bound `1 ≤ v`. -/
  one_le_v : 1 ≤ v
  /-- Upper prefix bound `v ≤ n`. -/
  v_le_n : v ≤ n
  /-- `ρ` is `C^∞` on an open neighbourhood of `0 ∈ ℂⁿ`. -/
  smooth : SmoothNear ρ 0
  /-- `ρ(0) = 0`. -/
  zero_eq : ρ 0 = 0
  /-- `dρ(0) ≠ 0`. -/
  d_ne_zero : fderiv ℝ ρ 0 ≠ 0
  /-- `π = (λ_1, …, λ_v)` is the length-`v` prefix of a finite weight in `Γ_n`. -/
  exists_finite_weight : ∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple v = π

/-- Base-rank weight prefix `(1, 2, …, 2) : WeightTuple (p + 1)` (`1` followed by `p` entries `2`),
appearing in `c84:aux:W2-NF-sources` (c). -/
def basePrefixTuple (p : ℕ) : WeightTuple (p + 1) :=
  WeightTuple.mk fun i : Fin (p + 1) => if i.val = 0 then 1 else 2

@[simp] theorem basePrefixTuple_get_zero (p : ℕ) :
    (basePrefixTuple p).get ⟨0, Nat.zero_lt_succ p⟩ = 1 := rfl

theorem basePrefixTuple_get_of_pos {p : ℕ} {i : Fin (p + 1)} (hi : 1 ≤ i.val) :
    (basePrefixTuple p).get i = 2 := by
  change (if i.val = 0 then (1 : WithTop ℝ) else 2) = 2
  split_ifs with h0
  · omega
  · rfl

/-- Standard finite weight `(1, 2, …, 2) ∈ Γ_n` (`1` at index `0`, `2` at all indices `≥ 1`). -/
noncomputable def oneTwoWeight (n : ℕ) : Weight n where
  val := fun i => if i.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)
  one_le i := by
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        exact WithTop.coe_le_coe.mpr (by norm_num)
    · have hj : j.val ≠ 0 := by omega
      simp [hi, hj]
  adm k := by
    right
    by_cases hk : k.val = 0
    · let a1 : Fin n → ℕ := Pi.single k 1
      refine ⟨a1, by simp [a1], ?_⟩
      have hsub : ∀ j ∈ Finset.Iic k,
          (a1 j : ℝ) * wtRecip (if j.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) =
            if j = k then 1 else 0 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk; simp [a1, hk]
        · simp [a1, hjk]
      rw [Finset.sum_congr rfl hsub]
      simp
    · let a2 : Fin n → ℕ := Pi.single k 2
      refine ⟨a2, by simp [a2], ?_⟩
      have hsub : ∀ j ∈ Finset.Iic k,
          (a2 j : ℝ) * wtRecip (if j.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) =
            if j = k then 1 else 0 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk
          simp only [a2, Pi.single_eq_same, Nat.cast_ofNat, hk, ↓reduceIte, wtRecip_coe]
          norm_num
        · simp [a2, hjk]
      rw [Finset.sum_congr rfl hsub]
      simp

theorem oneTwoWeight_isFinite (n : ℕ) : (oneTwoWeight n).IsFinite := by
  intro i
  by_cases h0 : i.val = 0 <;> simp [oneTwoWeight, h0]

theorem basePrefixTuple_eq_prefixTuple {n p : ℕ} (hp : p + 1 ≤ n) {Λ : Weight n}
    (hb : HasBaseWeights p Λ) : Λ.prefixTuple (p + 1) = basePrefixTuple p := by
  ext i
  have hi_lt : i.val < n := lt_of_lt_of_le i.isLt hp
  rw [Weight.prefixTuple_get_of_lt (v := p + 1) Λ i hi_lt]
  change Λ ⟨i.val, hi_lt⟩ = if i.val = 0 then (1 : WithTop ℝ) else 2
  split_ifs with h0
  · have hidx : (⟨i.val, hi_lt⟩ : Fin n) = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext h0
    rw [hidx, hb.1 (Nat.zero_lt_of_lt hp)]
  · have h1 : 1 ≤ i.val := by omega
    have hle : i.val ≤ p := by have := i.isLt; omega
    exact hb.2 ⟨i.val, hi_lt⟩ h1 hle

@[simp] theorem oneTwoWeight_prefixTuple {n p : ℕ} (hp : p + 1 ≤ n) :
    (oneTwoWeight n).prefixTuple (p + 1) = basePrefixTuple p := by
  apply basePrefixTuple_eq_prefixTuple hp
  refine ⟨fun _ => rfl, fun j hj1 _ => ?_⟩
  have hne : j.val ≠ 0 := by omega
  simp [oneTwoWeight, hne]

/-! ## 2. Pointwise monotonicity of `Distinguished` and prefix-capping weights -/

/-- Pointwise downward closure of `Distinguished`: if `Λ₁ i ≤ Λ₂ i` for every coordinate `i`, then
`Λ₂.recip i ≤ Λ₁.recip i`, so `𝒜(1; Λ₂) ⊆ 𝒜(1; Λ₁)` and `Λ₂ ∈ Distinguished ρ z₀` implies
`Λ₁ ∈ Distinguished ρ z₀`. -/
theorem distinguished_of_pointwise_le {n : ℕ} {ρ : Cn n → ℝ} {z₀ : Cn n}
    {Λ₁ Λ₂ : Weight n} (hle : ∀ i : Fin n, Λ₁ i ≤ Λ₂ i)
    (hΛ₂ : Λ₂ ∈ Distinguished ρ z₀) : Λ₁ ∈ Distinguished ρ z₀ := by
  rcases hΛ₂ with ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hsm, hvan⟩
  refine ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, hsm, fun α β hwt => hvan α β ?_⟩
  have hwt_le : wt Λ₂.recip α β ≤ wt Λ₁.recip α β := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hrec : Λ₂.recip i ≤ Λ₁.recip i :=
      (wtRecip_le_wtRecip_iff (Λ₁.one_le i) (Λ₂.one_le i)).mpr (hle i)
    exact mul_le_mul_of_nonneg_left hrec (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact lt_of_le_of_lt hwt_le hwt

/-- Underlying tuple `(λ_1, …, λ_k, λ_k, …, λ_k)` capping `Λ : Weight n` at coordinate `k`. -/
def capTuple {n : ℕ} (Λ : Weight n) (k : Fin n) : Fin n → WithTop ℝ :=
  fun j => if j ≤ k then Λ j else Λ k

theorem isWeightTuple_capTuple {n : ℕ} (Λ : Weight n) (k : Fin n) :
    IsWeightTuple (capTuple Λ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hik : i ≤ k <;> simp [capTuple, hik, Λ.one_le]
  · intro i j hij
    by_cases hjk : j ≤ k
    · have hik : i ≤ k := le_trans hij hjk
      simp [capTuple, hik, hjk, Λ.mono hij]
    · by_cases hik : i ≤ k
      · simp [capTuple, hik, hjk, Λ.mono hik]
      · simp [capTuple, hik, hjk]
  · intro j
    by_cases hjk : j ≤ k
    · rcases Λ.adm j with htop | ⟨a, haj, hsum⟩
      · left
        simpa [capTuple, hjk] using htop
      · right
        refine ⟨a, haj, ?_⟩
        rw [← hsum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := le_trans (Finset.mem_Iic.mp hi) hjk
        simp [capTuple, hik]
    · have hkj : k < j := not_le.mp hjk
      rcases Λ.adm k with htop | ⟨a, hak, hsum⟩
      · left
        simpa [capTuple, hjk] using htop
      · right
        let a' : Fin n → ℕ := fun i => if i < k then a i else if i = j then a k else 0
        have haj' : 1 ≤ a' j := by
          have hnjk : ¬ j < k := not_lt.mpr (le_of_lt hkj)
          simpa [a', hnjk] using hak
        refine ⟨a', haj', ?_⟩
        have hsplit_j : Finset.Iic j = insert j ((Finset.Iic j).erase j) :=
          (Finset.insert_erase (Finset.mem_Iic.mpr le_rfl)).symm
        rw [hsplit_j, Finset.sum_insert (Finset.notMem_erase j _)]
        have hnjk : ¬ j < k := not_lt.mpr (le_of_lt hkj)
        have hterm_j : (a' j : ℝ) * wtRecip (capTuple Λ k j) = (a k : ℝ) * wtRecip (Λ k) := by
          simp [a', hnjk, capTuple, hjk]
        have hrest : ∑ i ∈ (Finset.Iic j).erase j, (a' i : ℝ) * wtRecip (capTuple Λ k i) =
            ∑ i ∈ Finset.Iio k, (a i : ℝ) * wtRecip (Λ i) := by
          have hsub : Finset.Iio k ⊆ (Finset.Iic j).erase j := by
            intro i hi
            have hik_lt : i < k := Finset.mem_Iio.mp hi
            exact Finset.mem_erase.mpr
              ⟨ne_of_lt (lt_trans hik_lt hkj), Finset.mem_Iic.mpr (le_of_lt (lt_trans hik_lt hkj))⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hik_lt : i < k := Finset.mem_Iio.mp hi
            have hik_le : i ≤ k := le_of_lt hik_lt
            simp [a', hik_lt, capTuple, hik_le]
          · intro i hi hni
            have hnik : ¬ i < k := fun h => hni (Finset.mem_Iio.mpr h)
            have hij_ne : i ≠ j := Finset.ne_of_mem_erase hi
            simp [a', hnik, hij_ne]
        have hsplit_k : Finset.Iic k = insert k (Finset.Iio k) := by
          ext i
          simp [Finset.mem_Iic, le_iff_eq_or_lt, eq_comm]
        rw [hsplit_k, Finset.sum_insert (by simp)] at hsum
        rw [hterm_j, hrest]
        exact hsum

/-- Weight `(λ_1, …, λ_k, λ_k, …, λ_k) ∈ Γ_{n, k+1}` obtained by capping `Λ` at coordinate `k`. -/
def capWeightAt {n : ℕ} (Λ : Weight n) (k : Fin n) : Weight n :=
  Weight.ofIsWeightTuple (isWeightTuple_capTuple Λ k)

@[simp] theorem capWeightAt_apply_of_le {n : ℕ} (Λ : Weight n) {k j : Fin n} (h : j ≤ k) :
    capWeightAt Λ k j = Λ j := by
  change capTuple Λ k j = Λ j
  simp [capTuple, h]

@[simp] theorem capWeightAt_apply_of_ge {n : ℕ} (Λ : Weight n) {k j : Fin n} (h : k ≤ j) :
    capWeightAt Λ k j = Λ k := by
  change capTuple Λ k j = Λ k
  by_cases hjk : j ≤ k
  · have heq : j = k := le_antisymm hjk h
    subst heq; simp [capTuple]
  · simp [capTuple, hjk]

theorem capWeightAt_pointwise_le {n : ℕ} (Λ : Weight n) (k j : Fin n) :
    capWeightAt Λ k j ≤ Λ j := by
  by_cases hjk : j ≤ k
  · simp [hjk]
  · rw [capWeightAt_apply_of_ge Λ (le_of_not_ge hjk)]
    exact Λ.mono (le_of_not_ge hjk)

/-! ## 3. Unfolding, real-`μ` equivalence, prefix order, monotonicity, and boundary API -/

theorem nf_iff_not_exists {n v : ℕ} (ρ : Cn n → ℝ) (π : WeightTuple v) :
    NF ρ π ↔
      ¬ ∃ (m : Fin n) (hm : m.val < v) (Λbar : Weight n),
        (∀ j : Fin n, (hjm : j < m) → Λbar j = π.get ⟨j.val, Nat.lt_trans hjm hm⟩) ∧
        (∀ j : Fin n, m ≤ j → Λbar j = Λbar m) ∧
        π.get ⟨m.val, hm⟩ < Λbar m ∧
        Λbar ∈ Distinguished ρ 0 := by
  constructor
  · rintro hNF ⟨m, hm, Λbar, hhead, htail, hgt, hdist⟩
    exact hNF m hm Λbar hhead htail hgt hdist
  · intro hne m hm Λbar hhead htail hgt hdist
    exact hne ⟨m, hm, Λbar, hhead, htail, hgt, hdist⟩

/-- Direct elimination rule for finite real tail values `μ : ℝ` (`c84:aux:W2-contradiction` Step 6):
if `NF ρ π` holds and `Λbar = (λ_1, …, λ_{m-1}, μ, …, μ) ∈ Γ_n` satisfies `λ_m < μ`, then
`Λbar ∉ Distinguished ρ 0`. -/
theorem NF.not_distinguished_of_real {n v : ℕ} {ρ : Cn n → ℝ} {π : WeightTuple v}
    (hNF : NF ρ π) (m : Fin n) (hm : m.val < v) (Λbar : Weight n) {μ : ℝ}
    (hhead : ∀ j : Fin n, (hjm : j < m) → Λbar j = π.get ⟨j.val, Nat.lt_trans hjm hm⟩)
    (htail : ∀ j : Fin n, m ≤ j → Λbar j = (μ : WithTop ℝ))
    (hgt : π.get ⟨m.val, hm⟩ < (μ : WithTop ℝ)) :
    Λbar ∉ Distinguished ρ 0 := by
  have hm_eq : Λbar m = (μ : WithTop ℝ) := htail m le_rfl
  exact hNF m hm Λbar hhead (fun j hj => by rw [htail j hj, hm_eq]) (hm_eq ▸ hgt)

/-- Whenever `π` is nondecreasing (`Monotone (ofLex π)`), `NF ρ π` is equivalent to forbidding only
finite real tail entries `μ : ℝ` (any distinguished tail `⊤ > π_m` lowers to an integer
`N = ⌊max r_m 1⌋₊ + 1 > r_m` via `distinguished_of_pointwise_le`). -/
theorem nf_iff_forall_real {n v : ℕ} (ρ : Cn n → ℝ) {π : WeightTuple v}
    (hmono : Monotone (ofLex π)) :
    NF ρ π ↔
      ∀ (m : Fin n) (hm : m.val < v) (Λbar : Weight n) (μ : ℝ),
        (∀ j : Fin n, (hjm : j < m) → Λbar j = π.get ⟨j.val, Nat.lt_trans hjm hm⟩) →
        (∀ j : Fin n, m ≤ j → Λbar j = (μ : WithTop ℝ)) →
        π.get ⟨m.val, hm⟩ < (μ : WithTop ℝ) →
        Λbar ∉ Distinguished ρ 0 := by
  constructor
  · intro hNF m hm Λbar μ hhead htail hgt
    exact hNF.not_distinguished_of_real m hm Λbar hhead htail hgt
  · intro hreal m hm Λbar hhead htail hgt hdist
    cases hval : Λbar m with
    | coe μ =>
      exact hreal m hm Λbar μ hhead (fun j hj => by rw [htail j hj, hval]) (hval ▸ hgt) hdist
    | top =>
      have hπ_lt_top : π.get ⟨m.val, hm⟩ < ⊤ := hval ▸ hgt
      obtain ⟨r_m, hr_m⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hπ_lt_top)
      let N : ℕ := Nat.floor (max r_m 1) + 1
      have hN1_nat : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
      have hN_cast : (N : ℝ) = (Nat.floor (max r_m 1) : ℝ) + 1 := by
        dsimp [N]; push_cast; rfl
      have hrm_lt_N : r_m < (N : ℝ) := by
        rw [hN_cast]
        exact lt_of_le_of_lt (le_max_left r_m 1) (Nat.lt_floor_add_one (max r_m 1))
      have hhead_le_rm : ∀ j : Fin n, j < m → Λbar j ≤ (r_m : WithTop ℝ) := by
        intro j hjm
        rw [hhead j hjm, hr_m]
        exact hmono (Fin.mk_le_mk.mpr (le_of_lt hjm))
      let tildeTuple : Fin n → WithTop ℝ :=
        fun j => if j < m then Λbar j else ((N : ℝ) : WithTop ℝ)
      have hwt : IsWeightTuple tildeTuple := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          by_cases hjm : j < m
          · simp [tildeTuple, hjm, Λbar.one_le j]
          · simp only [tildeTuple, hjm, ↓reduceIte]
            exact WithTop.coe_le_coe.mpr hN1_real
        · intro i j hij
          by_cases hjm : j < m
          · have him : i < m := lt_of_le_of_lt hij hjm
            simp [tildeTuple, him, hjm, Λbar.mono hij]
          · by_cases him : i < m
            · simp only [tildeTuple, him, hjm, ↓reduceIte]
              exact le_trans (hhead_le_rm i him) (WithTop.coe_le_coe.mpr (le_of_lt hrm_lt_N))
            · simp [tildeTuple, him, hjm]
        · intro j
          by_cases hjm : j < m
          · rcases Λbar.adm j with htop | ⟨a, haj, hsum⟩
            · exfalso
              have hle := hhead_le_rm j hjm
              rw [htop, top_le_iff] at hle
              exact WithTop.coe_ne_top hle
            · right
              refine ⟨a, haj, ?_⟩
              rw [← hsum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have him : i < m := lt_of_le_of_lt (Finset.mem_Iic.mp hi) hjm
              simp [tildeTuple, him]
          · right
            let aN : Fin n → ℕ := Pi.single j N
            refine ⟨aN, by simp [aN, hN1_nat], ?_⟩
            have hN_ne : (N : ℝ) ≠ 0 := by linarith
            have hsub : ∀ i ∈ Finset.Iic j,
                (aN i : ℝ) * wtRecip (tildeTuple i) = if i = j then 1 else 0 := by
              intro i _
              by_cases hij : i = j
              · rw [hij]
                simp only [↓reduceIte]
                have ha : aN j = N := by simp [aN]
                have ht : tildeTuple j = ((N : ℝ) : WithTop ℝ) := by
                  simp only [tildeTuple, hjm, ↓reduceIte]
                rw [ha, ht, wtRecip_coe]
                exact mul_inv_cancel₀ hN_ne
              · simp [aN, hij]
            rw [Finset.sum_congr rfl hsub]
            simp
      let tildeΛ : Weight n := Weight.ofIsWeightTuple hwt
      have htilde_le : ∀ j : Fin n, tildeΛ j ≤ Λbar j := by
        intro j
        by_cases hjm : j < m
        · change tildeTuple j ≤ Λbar j
          simp [tildeTuple, hjm]
        · change tildeTuple j ≤ Λbar j
          rw [htail j (not_lt.mp hjm), hval]
          exact le_top
      have htilde_dist : tildeΛ ∈ Distinguished ρ 0 :=
        distinguished_of_pointwise_le htilde_le hdist
      refine hreal m hm tildeΛ (N : ℝ) (fun j hjm => ?_) (fun j hj => ?_) ?_ htilde_dist
      · change tildeTuple j = _
        simp only [tildeTuple, hjm, ↓reduceIte]
        exact hhead j hjm
      · have hnjm : ¬ j < m := not_lt.mpr hj
        change tildeTuple j = _
        simp [tildeTuple, hnjm]
      · rw [← hr_m]
        exact WithTop.coe_lt_coe.mpr hrm_lt_N

theorem monotone_prefixTuple {n : ℕ} (v : ℕ) (Λ : Weight n) :
    Monotone (ofLex (Λ.prefixTuple v)) := by
  intro i j hij
  change (Λ.prefixTuple v).get i ≤ (Λ.prefixTuple v).get j
  by_cases hj : j.val < n
  · have hi : i.val < n := lt_of_le_of_lt hij hj
    simpa [Weight.prefixTuple, hi, hj] using Λ.mono (Fin.mk_le_mk.mpr hij)
  · simp [Weight.prefixTuple, hj]

theorem nf_iff_forall_real_prefixTuple {n : ℕ} (ρ : Cn n → ℝ) (v : ℕ) (Λ : Weight n) :
    NF ρ (Λ.prefixTuple v) ↔
      ∀ (m : Fin n), m.val < v → ∀ (Λbar : Weight n) (μ : ℝ),
        (∀ j : Fin n, j < m → Λbar j = Λ j) →
        (∀ j : Fin n, m ≤ j → Λbar j = (μ : WithTop ℝ)) →
        Λ m < (μ : WithTop ℝ) →
        Λbar ∉ Distinguished ρ 0 := by
  rw [nf_iff_forall_real ρ (monotone_prefixTuple v Λ)]
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun Λbar =>
    forall_congr' fun μ => ?_
  have hm_eq : (Λ.prefixTuple v).get ⟨m.val, hm⟩ = Λ m :=
    Weight.prefixTuple_get_of_lt (v := v) Λ ⟨m.val, hm⟩ m.isLt
  have hhead_iff :
      (∀ j : Fin n, (hjm : j < m) → Λbar j = (Λ.prefixTuple v).get ⟨j.val, Nat.lt_trans hjm hm⟩) ↔
      (∀ j : Fin n, j < m → Λbar j = Λ j) := by
    constructor
    · intro hh j hjm
      have h1 := hh j hjm
      rwa [Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, Nat.lt_trans hjm hm⟩ j.isLt] at h1
    · intro hh j hjm
      rw [Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, Nat.lt_trans hjm hm⟩ j.isLt]
      exact hh j hjm
  rw [hhead_iff, hm_eq]

/-- Truncating `Λ₁ ≤ Λ₂` on `Weight n` to any prefix length `v` preserves lexicographic `≤`
(`c84:aux:W2-NF-sources` Step 2). -/
theorem prefixTuple_mono {n : ℕ} (v : ℕ) {Λ₁ Λ₂ : Weight n} (h : Λ₁ ≤ Λ₂) :
    Λ₁.prefixTuple v ≤ Λ₂.prefixTuple v := by
  rw [Weight.le_def, WeightTuple.le_iff] at h
  rw [WeightTuple.le_iff]
  rcases h with hlt | heq
  · rw [WeightTuple.lt_iff] at hlt
    obtain ⟨k, hk_eq, hk_lt⟩ := hlt
    by_cases hkv : k.val < v
    · left
      rw [WeightTuple.lt_iff]
      refine ⟨⟨k.val, hkv⟩, fun j hj => ?_, ?_⟩
      · have hjn : j.val < n := lt_trans hj k.isLt
        rw [Weight.prefixTuple_get_of_lt (v := v) _ j hjn,
          Weight.prefixTuple_get_of_lt (v := v) _ j hjn]
        exact hk_eq ⟨j.val, hjn⟩ hj
      · rw [Weight.prefixTuple_get_of_lt (v := v) _ ⟨k.val, hkv⟩ k.isLt,
          Weight.prefixTuple_get_of_lt (v := v) _ ⟨k.val, hkv⟩ k.isLt]
        exact hk_lt
    · right
      have hvk : v ≤ k.val := Nat.le_of_not_lt hkv
      ext j
      have hjn : j.val < n := lt_of_lt_of_le j.isLt (le_trans hvk (le_of_lt k.isLt))
      rw [Weight.prefixTuple_get_of_lt (v := v) _ j hjn,
        Weight.prefixTuple_get_of_lt (v := v) _ j hjn]
      exact hk_eq ⟨j.val, hjn⟩ (Fin.mk_lt_mk.mpr (lt_of_lt_of_le j.isLt hvk))
  · right
    have hΛ : Λ₁ = Λ₂ := Weight.toTuple_injective heq
    rw [hΛ]

/-- Structural characterization of `NF ρ π` when `v ≤ n`: `NF ρ π` holds if and only if every
distinguished weight `Λbar ∈ Distinguished ρ 0` satisfies `Λbar.prefixTuple v ≤ π`
lexicographically. -/
theorem nf_iff_forall_distinguished_prefixTuple_le {n v : ℕ} (ρ : Cn n → ℝ) (π : WeightTuple v)
    (hvn : v ≤ n) :
    NF ρ π ↔ ∀ Λbar ∈ Distinguished ρ 0, Λbar.prefixTuple v ≤ π := by
  constructor
  · intro hNF Λbar hdist
    by_contra hnot
    have hlt : π < Λbar.prefixTuple v := not_le.mp hnot
    rw [WeightTuple.lt_iff] at hlt
    obtain ⟨i, hi_eq, hi_lt⟩ := hlt
    have hin : i.val < n := lt_of_lt_of_le i.isLt hvn
    let m : Fin n := ⟨i.val, hin⟩
    let Λcap : Weight n := capWeightAt Λbar m
    have hcap_dist : Λcap ∈ Distinguished ρ 0 :=
      distinguished_of_pointwise_le (capWeightAt_pointwise_le Λbar m) hdist
    refine hNF m i.isLt Λcap (fun j hjm => ?_) (fun j hj => ?_) ?_ hcap_dist
    · rw [capWeightAt_apply_of_le Λbar (le_of_lt hjm)]
      have hj_eq := hi_eq ⟨j.val, Nat.lt_trans hjm i.isLt⟩ hjm
      rw [Weight.prefixTuple_get_of_lt (v := v) Λbar ⟨j.val, Nat.lt_trans hjm i.isLt⟩ j.isLt]
        at hj_eq
      exact hj_eq.symm
    · rw [capWeightAt_apply_of_ge Λbar hj, capWeightAt_apply_of_le Λbar le_rfl]
    · rw [capWeightAt_apply_of_le Λbar le_rfl]
      rw [Weight.prefixTuple_get_of_lt (v := v) Λbar i hin] at hi_lt
      exact hi_lt
  · intro hall m hm Λbar hhead _ hgt hdist
    have hle : Λbar.prefixTuple v ≤ π := hall Λbar hdist
    have hlt : π < Λbar.prefixTuple v := by
      rw [WeightTuple.lt_iff]
      refine ⟨⟨m.val, hm⟩, fun j hj => ?_, ?_⟩
      · have hjn : j.val < n := lt_trans hj m.isLt
        rw [Weight.prefixTuple_get_of_lt (v := v) Λbar j hjn, ← hhead ⟨j.val, hjn⟩ hj]
      · rw [Weight.prefixTuple_get_of_lt (v := v) Λbar ⟨m.val, hm⟩ m.isLt]
        exact hgt
    exact not_le_of_gt hlt hle

/-- Unconditional lexicographic monotonicity of `NF` in `π`: if `π₁ ≤ π₂` on `WeightTuple v`, then
`NF ρ π₁` implies `NF ρ π₂`. -/
theorem NF.mono {n v : ℕ} {ρ : Cn n → ℝ} {π₁ π₂ : WeightTuple v}
    (hle : π₁ ≤ π₂) (hNF : NF ρ π₁) : NF ρ π₂ := by
  rw [WeightTuple.le_iff] at hle
  rcases hle with hlt | rfl
  · rw [WeightTuple.lt_iff] at hlt
    obtain ⟨k₀, hk_eq, hk_lt⟩ := hlt
    intro m hm Λbar hhead htail hgt hdist
    by_cases hmk : m.val < k₀.val
    · refine hNF m hm Λbar (fun j hjm => ?_) htail ?_ hdist
      · rw [hhead j hjm,
          hk_eq ⟨j.val, Nat.lt_trans hjm hm⟩ (Fin.mk_lt_mk.mpr (Nat.lt_trans hjm hmk))]
      · rwa [hk_eq ⟨m.val, hm⟩ (Fin.mk_lt_mk.mpr hmk)]
    · by_cases heq_mk : m.val = k₀.val
      · have hmk_fin : (⟨m.val, hm⟩ : Fin v) = k₀ := Fin.ext heq_mk
        refine hNF m hm Λbar (fun j hjm => ?_) htail ?_ hdist
        · have hjk₀ : j.val < k₀.val := by
            have : j.val < m.val := hjm
            omega
          rw [hhead j hjm, hk_eq ⟨j.val, Nat.lt_trans hjm hm⟩ (Fin.mk_lt_mk.mpr hjk₀)]
        · rw [hmk_fin] at hgt ⊢
          exact lt_trans hk_lt hgt
      · have hk_lt_m : k₀.val < m.val := by omega
        have hkn : k₀.val < n := lt_trans hk_lt_m m.isLt
        let kFin : Fin n := ⟨k₀.val, hkn⟩
        let Λcap : Weight n := capWeightAt Λbar kFin
        have hcap_dist : Λcap ∈ Distinguished ρ 0 :=
          distinguished_of_pointwise_le (capWeightAt_pointwise_le Λbar kFin) hdist
        refine hNF kFin k₀.isLt Λcap (fun j hjk => ?_) (fun j hj => ?_) ?_ hcap_dist
        · rw [capWeightAt_apply_of_le Λbar (le_of_lt hjk),
            hhead j (lt_trans hjk hk_lt_m),
            hk_eq ⟨j.val, Nat.lt_trans hjk k₀.isLt⟩ (Fin.mk_lt_mk.mpr hjk)]
        · rw [capWeightAt_apply_of_ge Λbar hj, capWeightAt_apply_of_le Λbar le_rfl]
        · rw [capWeightAt_apply_of_le Λbar le_rfl, hhead kFin hk_lt_m]
          exact hk_lt
  · exact hNF

/-- Core implication of `c84:aux:W2-NF-sources` (a): if `multitype ρ 0` is an upper bound of
`Distinguished ρ 0` (supplied unconditionally by `c84:aux:W1-multitype-exists`) and
`multitypePrefix v ρ 0 ≤ π`, then `NF ρ π` holds. -/
theorem NF.of_multitypePrefix_le {n v : ℕ} {ρ : Cn n → ℝ} {π : WeightTuple v}
    (hub : ∀ Λ ∈ Distinguished ρ 0, Λ ≤ multitype ρ 0)
    (hle : multitypePrefix v ρ 0 ≤ π) : NF ρ π := by
  intro m hm Λbar hhead _ hgt hdist
  have hΛ_le : Λbar.prefixTuple v ≤ π :=
    le_trans (prefixTuple_mono v (hub Λbar hdist)) hle
  have hlt : π < Λbar.prefixTuple v := by
    rw [WeightTuple.lt_iff]
    refine ⟨⟨m.val, hm⟩, fun j hj => ?_, ?_⟩
    · have hjn : j.val < n := lt_trans hj m.isLt
      rw [Weight.prefixTuple_get_of_lt (v := v) Λbar j hjn, ← hhead ⟨j.val, hjn⟩ hj]
    · rw [Weight.prefixTuple_get_of_lt (v := v) Λbar ⟨m.val, hm⟩ m.isLt]
      exact hgt
  exact not_le_of_gt hlt hΛ_le

/-- Prefix-shortening monotonicity: if `NF ρ (Λ.prefixTuple v)` holds and `v' ≤ v`, then
`NF ρ (Λ.prefixTuple v')` holds. -/
theorem NF.of_prefixTuple_le {n v' v : ℕ} {ρ : Cn n → ℝ} {Λ : Weight n}
    (hvv' : v' ≤ v) (hNF : NF ρ (Λ.prefixTuple v)) : NF ρ (Λ.prefixTuple v') := by
  intro m hm' Λbar hhead htail hgt
  have hm : m.val < v := lt_of_lt_of_le hm' hvv'
  refine hNF m hm Λbar (fun j hjm => ?_) htail ?_
  · rw [hhead j hjm,
      Weight.prefixTuple_get_of_lt (v := v') Λ ⟨j.val, Nat.lt_trans hjm hm'⟩ j.isLt,
      Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, Nat.lt_trans hjm hm⟩ j.isLt]
  · rw [Weight.prefixTuple_get_of_lt (v := v') Λ ⟨m.val, hm'⟩ m.isLt] at hgt
    rwa [Weight.prefixTuple_get_of_lt (v := v) Λ ⟨m.val, hm⟩ m.isLt]

/-- Germ invariance: `NF ρ π` depends only on the `nhds 0` germ of `ρ`. -/
theorem NF.congr_of_eventuallyEq {n v : ℕ} {ρ₁ ρ₂ : Cn n → ℝ} (h : ρ₁ =ᶠ[nhds 0] ρ₂)
    (π : WeightTuple v) : NF ρ₁ π ↔ NF ρ₂ π := by
  simp only [NF, Distinguished.congr_of_eventuallyEq h]

/-! ## 4. Degenerate / boundary regimes (`v = 0`, `n = 0`, `v > n`, `π = ⊤`, `ρ 0 ≠ 0`, `ρ = 0`) -/

@[simp] theorem nf_zero_right {n : ℕ} (ρ : Cn n → ℝ) (π : WeightTuple 0) : NF ρ π :=
  fun _ hm => False.elim (Nat.not_lt_zero _ hm)

@[simp] theorem nf_zero_dim {v : ℕ} (ρ : Cn 0 → ℝ) (π : WeightTuple v) : NF ρ π :=
  fun m => Fin.elim0 m

theorem nf_prefixTuple_of_ge {n v : ℕ} (ρ : Cn n → ℝ) (Λ : Weight n) (h : n ≤ v) :
    NF ρ (Λ.prefixTuple v) ↔ NF ρ Λ.toTuple := by
  constructor
  · intro hNF m hm Λbar hhead htail hgt
    refine hNF m (lt_of_lt_of_le hm h) Λbar (fun j hjm => ?_) htail ?_
    · rw [hhead j hjm,
        Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, Nat.lt_trans hjm (lt_of_lt_of_le hm h)⟩
          j.isLt]
      rfl
    · rw [Weight.prefixTuple_get_of_lt (v := v) Λ ⟨m.val, lt_of_lt_of_le hm h⟩ m.isLt]
      exact hgt
  · intro hNF m hm Λbar hhead htail hgt
    refine hNF m m.isLt Λbar (fun j hjm => ?_) htail ?_
    · rw [hhead j hjm,
        Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, Nat.lt_trans hjm hm⟩ j.isLt]
      rfl
    · rw [Weight.prefixTuple_get_of_lt (v := v) Λ ⟨m.val, hm⟩ m.isLt] at hgt
      exact hgt

@[simp] theorem nf_top_prefixTuple {n v : ℕ} (ρ : Cn n → ℝ) :
    NF ρ ((⊤ : Weight n).prefixTuple v) := by
  intro m hm Λbar _ _ hgt
  by_cases hmn : m.val < n
  · rw [Weight.prefixTuple_get_of_lt (v := v) (⊤ : Weight n) ⟨m.val, hm⟩ hmn,
      Weight.coe_top] at hgt
    exact False.elim (not_top_lt hgt)
  · exact False.elim (hmn m.isLt)

/-- If `ρ 0 ≠ 0`, no weight is distinguished for `ρ` at `0` (`Distinguished ρ 0 = ∅`), so `NF ρ π`
holds vacuously. -/
theorem distinguished_eq_empty_of_ne_zero {n : ℕ} {ρ : Cn n → ℝ} {z₀ : Cn n} (hne : ρ z₀ ≠ 0) :
    Distinguished ρ z₀ = ∅ := by
  ext Λ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨V, V', Φ, Ψ, hbi, hz₀V, hΦ0, _, hvan⟩
  have h0_lt : wt Λ.recip 0 0 < 1 := by
    rw [wt_zero]
    exact zero_lt_one
  have hw0 := hvan 0 0 h0_lt
  rw [wirt_zero, hbi.inv_zero_eq hz₀V hΦ0] at hw0
  exact hne (Complex.ofReal_eq_zero.mp hw0)

theorem nf_of_eval_zero_ne_zero {n v : ℕ} {ρ : Cn n → ℝ} (hne : ρ 0 ≠ 0) (π : WeightTuple v) :
    NF ρ π := by
  intro m hm Λbar _ _ _ hdist
  rw [distinguished_eq_empty_of_ne_zero hne] at hdist
  exact hdist

/-- For the identically zero function `ρ = 0` (`dρ(0) = 0`), `(⊤ : Weight n)` is distinguished at
`0`, so `NF 0 π` is `False` whenever `0 < n`, `0 < v`, and `π_0 < ⊤`. -/
theorem not_nf_zero_fn {n v : ℕ} (hn : 0 < n) (hv : 0 < v) {π : WeightTuple v}
    (h0 : π.get ⟨0, hv⟩ < ⊤) : ¬ NF (0 : Cn n → ℝ) π := by
  intro hNF
  have htop_dist : (⊤ : Weight n) ∈ Distinguished (0 : Cn n → ℝ) 0 := by
    refine ⟨Set.univ, Set.univ, id, id, IsBiholomorphismOn.refl isOpen_univ,
      Set.mem_univ 0, rfl, ?_⟩
    have h0_cplx : (fun w : Cn n => cplx (0 : Cn n → ℝ) (id w)) = 0 := by
      funext w
      simp [cplx]
    rw [h0_cplx]
    exact zero_mem_Aclass (⊤ : Weight n).recip 1
  exact hNF ⟨0, hn⟩ hv ⊤ (fun j hjm => False.elim (Nat.not_lt_zero _ hjm))
    (fun _ _ => rfl) h0 htop_dist

end Catlin.C84.W2

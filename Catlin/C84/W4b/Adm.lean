import Mathlib
import Catlin.C84.W1a.Weight

/-!
# Catlin.C84.W4b.Adm

Admissible next weight entries `adm(π)` and the successor operation `succ_π(μ)` (`admSucc`) for
Catlin weights `π = (λ_1, …, λ_v) ∈ Γ_v` (blueprint node `c84:aux:W4-def-adm`, Chapter W4b,
Definition 11.18), together with prefix truncation `prefixWeight` (`Λ^v ∈ Γ_v`) and constant-tail
extension `extendWeight` (`(λ_1, …, λ_v, μ, …, μ) ∈ Γ_{n, v+1}`).

## Design and Junk-Value Summary

* **Underlying type of `adm` and `succ`:** For `π : Weight v`, `adm π : Set ℝ` is the set of real
  numbers `μ` such that `Fin.snoc (⇑π) (μ : WithTop ℝ)` belongs to `Γ_{v+1}` (`IsWeightTuple`),
  and `succ π μ : ℝ` (aliased as `admSucc π μ`) is `sInf (adm π ∩ Set.Ioi μ)`.
* **Finite `π` with `1 ≤ v`:** `adm π = {μ ∈ [λ_v, ∞) | (λ_1, …, λ_v, μ) ∈ Γ_{v+1}}`
  (`adm_eq_sep_Ici`), `λ_v ∈ adm π` is its least element (`isLeast_adm`), every integer `N ≥ λ_v`
  lies in `adm π` (`natCast_mem_adm`, `intCast_mem_adm`), `adm π ∩ (-∞, T]` is finite for all
  `T : ℝ` (`finite_adm_inter_Iic`), and `succ π μ` is the unique least element of
  `adm π ∩ (μ, ∞)` (`isLeast_succ`) for every `μ : ℝ` (both for `μ ∈ adm π` and for `μ ∉ adm π`).
* **Empty prefix `v = 0`:** `π : Weight 0` is vacuously finite, `adm π = {N : ℝ | N ∈ ℕ, 1 ≤ N}`
  (`adm_zero`, matching the `k = 1` convention `λ ≥ 1` of `c84:aux:W1-Gamma-discrete`), and
  `isLeast_succ` still holds (`succ π μ = ⌊max 0 μ⌋₊ + 1` on `μ ≥ 0`, `1` on `μ < 1`).
* **Non-finite `π` (`¬ π.IsFinite`):** Since `π` is monotone and `0 < v`, its last entry is `⊤`,
  so `Fin.snoc (⇑π) (μ : WithTop ℝ)` is never monotone; hence `adm π = ∅` (`adm_of_not_isFinite`)
  and `succ π μ = sInf ∅ = 0` (`succ_of_not_isFinite`), which never belongs to `adm π`
  (`zero_notMem_adm`).
-/

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. Core definitions (`adm`, `succ`, `admSucc`) -/

/-- [c84:aux:W4-def-adm] The set `adm(π) ⊆ ℝ` of admissible next weight entries `μ ∈ [λ_v, ∞)`
for a finite weight `π = (λ_1, …, λ_v) ∈ Γ_v`, consisting of all `μ : ℝ` such that
`(λ_1, …, λ_v, μ) ∈ Γ_{v+1}` (`∅` when `π` has an infinite entry; `ℤ_{≥ 1}` when `v = 0`). -/
def adm {v : ℕ} (π : Weight v) : Set ℝ :=
  {μ : ℝ | IsWeightTuple (Fin.snoc (⇑π) (μ : WithTop ℝ))}

/-- The next admissible weight entry `succ_π(μ) = min (adm(π) ∩ (μ, ∞))` after `μ` for a finite
weight `π ∈ Γ_v`, defined totally via `sInf (adm π ∩ Set.Ioi μ)` (`0` when `π` is not finite; see
`c84:aux:W4-def-adm` and `isLeast_succ`). -/
noncomputable def succ {v : ℕ} (π : Weight v) (μ : ℝ) : ℝ :=
  sInf (adm π ∩ Set.Ioi μ)

/-- Alias for `Catlin.C84.W4.succ` (`succ_π(μ)` in `c84:aux:W4-def-adm`). -/
noncomputable abbrev admSucc {v : ℕ} (π : Weight v) (μ : ℝ) : ℝ :=
  succ π μ

/-! ## 2. Unfolding, bounds, junk values, and explicit witness characterization -/

theorem mem_adm_iff {v : ℕ} {π : Weight v} {μ : ℝ} :
    μ ∈ adm π ↔ IsWeightTuple (Fin.snoc (⇑π) (μ : WithTop ℝ)) := Iff.rfl

theorem mem_adm_iff_mem_gammaN {v : ℕ} {π : Weight v} {μ : ℝ} :
    μ ∈ adm π ↔ Fin.snoc (⇑π) (μ : WithTop ℝ) ∈ GammaN (v + 1) := Iff.rfl

theorem succ_def {v : ℕ} (π : Weight v) (μ : ℝ) :
    succ π μ = sInf (adm π ∩ Set.Ioi μ) := rfl

theorem one_le_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) : 1 ≤ μ := by
  have h1 := hμ.1 (Fin.last v)
  rw [Fin.snoc_last] at h1
  exact WithTop.coe_le_coe.mp h1

theorem pos_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) : 0 < μ :=
  lt_of_lt_of_le zero_lt_one (one_le_of_mem_adm hμ)

@[simp] theorem zero_notMem_adm {v : ℕ} (π : Weight v) : (0 : ℝ) ∉ adm π :=
  fun h => by linarith [one_le_of_mem_adm h]

theorem notMem_adm_of_lt_one {v : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ < 1) : μ ∉ adm π :=
  fun h => by linarith [one_le_of_mem_adm h]

theorem entry_le_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) (i : Fin v) :
    π i ≤ (μ : WithTop ℝ) := by
  have hle := hμ.2.1 (Fin.le_last (Fin.castSucc i))
  simpa using hle

theorem isFinite_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) : π.IsFinite := by
  intro i htop
  have hle := entry_le_of_mem_adm hμ i
  rw [htop, top_le_iff] at hle
  exact WithTop.coe_ne_top hle

theorem adm_of_not_isFinite {v : ℕ} {π : Weight v} (h : ¬ π.IsFinite) : adm π = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hμ => h (isFinite_of_mem_adm hμ)

theorem succ_of_not_isFinite {v : ℕ} {π : Weight v} (h : ¬ π.IsFinite) (μ : ℝ) :
    succ π μ = 0 := by
  simp [succ, adm_of_not_isFinite h]

@[simp] theorem adm_top {v : ℕ} (hv : 0 < v) : adm (⊤ : Weight v) = ∅ := by
  apply adm_of_not_isFinite
  intro hfin
  exact hfin ⟨0, hv⟩ rfl

@[simp] theorem succ_top {v : ℕ} (hv : 0 < v) (μ : ℝ) : succ (⊤ : Weight v) μ = 0 := by
  simp [succ, adm_top hv]

theorem toRealTuple_le_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) (i : Fin v) :
    π.toRealTuple i ≤ μ := by
  have hfin := isFinite_of_mem_adm hμ
  have hle := entry_le_of_mem_adm hμ i
  rw [← π.coe_toRealTuple_of_ne_top (hfin i)] at hle
  exact WithTop.coe_le_coe.mp hle

theorem last_le_of_mem_adm {v : ℕ} {π : Weight v} (hv : 0 < v) {μ : ℝ} (hμ : μ ∈ adm π) :
    π.toRealTuple ⟨v - 1, by omega⟩ ≤ μ :=
  toRealTuple_le_of_mem_adm hμ ⟨v - 1, by omega⟩

/-- For `1 ≤ v`, `adm π` coincides with the blueprint set comprehension
`{μ ∈ [λ_v, ∞) : (λ_1, …, λ_v, μ) ∈ Γ_{v+1}}`. -/
theorem adm_eq_sep_Ici {v : ℕ} (π : Weight v) (hv : 0 < v) :
    adm π = {μ ∈ Set.Ici (π.toRealTuple ⟨v - 1, by omega⟩) |
      IsWeightTuple (Fin.snoc (⇑π) (μ : WithTop ℝ))} := by
  ext μ
  simp only [Set.mem_Ici, ← mem_adm_iff]
  exact ⟨fun h => ⟨last_le_of_mem_adm hv h, h⟩, fun h => h.2⟩

/-- Explicit arithmetic characterization of `μ ∈ adm π`: `1 ≤ μ`, every entry of `π` is `≤ μ`, and
there exist natural numbers `c_1, …, c_v` and `b ≥ 1` with `(∑_i c_i / λ_i) + b / μ = 1`. -/
theorem mem_adm_iff_exists {v : ℕ} {π : Weight v} {μ : ℝ} :
    μ ∈ adm π ↔
      1 ≤ μ ∧ (∀ i : Fin v, π i ≤ (μ : WithTop ℝ)) ∧
      ∃ (c : Fin v → ℕ) (b : ℕ), 1 ≤ b ∧
        (∑ i : Fin v, (c i : ℝ) * π.recip i) + (b : ℝ) * μ⁻¹ = 1 := by
  constructor
  · intro hμ
    refine ⟨one_le_of_mem_adm hμ, entry_le_of_mem_adm hμ, ?_⟩
    rcases hμ.2.2 (Fin.last v) with htop | ⟨a, hb, hsum⟩
    · simp at htop
    · refine ⟨fun i => a (Fin.castSucc i), a (Fin.last v), hb, ?_⟩
      have hIic : Finset.Iic (Fin.last v) = Finset.univ := by
        ext j
        simp [Fin.le_last]
      rw [hIic, Fin.sum_univ_castSucc] at hsum
      simpa [Weight.recip] using hsum
  · rintro ⟨h1, hle, c, b, hb, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_)
      · simpa using (WithTop.coe_le_coe.mpr h1)
      · simpa using π.one_le i
    · intro j₁ j₂ hj
      revert hj
      refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ => ?_) j₂
      · intro _; exact le_rfl
      · intro hj; exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last i₂))
      · intro _; simpa using hle i₁
      · intro hj; simpa using π.mono (Fin.castSucc_le_castSucc_iff.mp hj)
    · refine Fin.lastCases ?_ (fun i => ?_)
      · right
        refine ⟨Fin.snoc c b, by simpa using hb, ?_⟩
        have hIic : Finset.Iic (Fin.last v) = Finset.univ := by
          ext j
          simp [Fin.le_last]
        rw [hIic, Fin.sum_univ_castSucc]
        simpa [Weight.recip] using hsum
      · rcases π.adm i with htop | ⟨a, ha, hai⟩
        · left
          simpa using htop
        · right
          refine ⟨Fin.snoc a 0, by simpa using ha, ?_⟩
          have hmap : Finset.Iic (Fin.castSucc i) =
              (Finset.Iic i).map Fin.castSuccEmb := by
            ext j
            simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
            refine Fin.lastCases ?_ (fun i' => ?_) j
            · simp [not_le_of_gt (Fin.castSucc_lt_last i)]
            · simp
          rw [hmap, Finset.sum_map]
          simpa using hai

/-- On the empty prefix `v = 0`, `adm π` is the set of positive integers `{1, 2, 3, …}`. -/
theorem adm_zero (π : Weight 0) : adm π = {μ : ℝ | ∃ N : ℕ, 1 ≤ N ∧ μ = (N : ℝ)} := by
  ext μ
  rw [mem_adm_iff_exists]
  simp only [IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty, zero_add, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, _, b, hb, hbm⟩
    have hμ_ne : μ ≠ 0 := by linarith
    have hb_eq : (b : ℝ) = 1 * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp hbm
    exact ⟨b, hb, by linarith⟩
  · rintro ⟨N, hN, rfl⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := by linarith
    exact ⟨hN1, 0, N, hN, mul_inv_cancel₀ hN_ne⟩

/-- Every element of `adm π` is a rational number `≥ 1`. -/
theorem exists_rat_of_mem_adm {v : ℕ} {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) :
    ∃ q : ℚ, 1 ≤ q ∧ μ = (q : ℝ) := by
  let Λ : Weight (v + 1) := Weight.ofIsWeightTuple hμ
  rcases Λ.exists_rat (Fin.last v) with htop | ⟨q, hq, hval⟩
  · simp [Λ, Weight.ofIsWeightTuple] at htop
  · refine ⟨q, hq, ?_⟩
    have hcoe : ((μ : ℝ) : WithTop ℝ) = ((q : ℝ) : WithTop ℝ) := by
      simpa [Λ, Weight.ofIsWeightTuple] using hval
    exact WithTop.coe_inj.mp hcoe

/-- Admissibility criterion from rational combinations (`c84:aux:W4-adm` (e)): if `π` is finite,
`b ≥ 1`, `a := ∑_i c_i / λ_i < 1`, and `μ'' := b / (1 - a)` dominates every entry of `π`, then
`μ'' ∈ adm π`. -/
theorem div_one_sub_mem_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (c : Fin v → ℕ)
    {b : ℕ} (hb : 1 ≤ b) (ha : (∑ i : Fin v, (c i : ℝ) * π.recip i) < 1)
    (hle : ∀ i : Fin v,
      π.toRealTuple i ≤ (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i)) :
    (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) ∈ adm π := by
  set a : ℝ := ∑ i : Fin v, (c i : ℝ) * π.recip i
  have ha_nonneg : 0 ≤ a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (π.recip_nonneg i)
  have h1a_pos : 0 < 1 - a := by linarith
  have h1a_le : 1 - a ≤ 1 := by linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hμ1 : 1 ≤ (b : ℝ) / (1 - a) := by
    rw [one_le_div h1a_pos]
    linarith
  rw [mem_adm_iff_exists]
  refine ⟨hμ1, fun i => ?_, c, b, hb, ?_⟩
  · rw [← π.coe_toRealTuple_of_ne_top (hfin i)]
    exact WithTop.coe_le_coe.mpr (hle i)
  · have hb_ne : (b : ℝ) ≠ 0 := by linarith
    have h1a_ne : 1 - a ≠ 0 := ne_of_gt h1a_pos
    change a + (b : ℝ) * ((b : ℝ) / (1 - a))⁻¹ = 1
    rw [inv_div]
    field_simp
    ring

theorem div_one_sub_mem_adm_of_last_le {v : ℕ} {π : Weight v} (hv : 0 < v) (hfin : π.IsFinite)
    (c : Fin v → ℕ) {b : ℕ} (hb : 1 ≤ b) (ha : (∑ i : Fin v, (c i : ℝ) * π.recip i) < 1)
    (hle : π.toRealTuple ⟨v - 1, by omega⟩ ≤
      (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i)) :
    (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) ∈ adm π := by
  refine div_one_sub_mem_adm hfin c hb ha fun i => ?_
  let lastV : Fin v := ⟨v - 1, by omega⟩
  have himono : π i ≤ π lastV := π.mono (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
  have h1 := π.coe_toRealTuple_of_ne_top (hfin i)
  have h2 := π.coe_toRealTuple_of_ne_top (hfin lastV)
  rw [← h1, ← h2, WithTop.coe_le_coe] at himono
  exact le_trans himono hle

/-- Every natural number `N ≥ 1` dominating `π` belongs to `adm π` (`c84:aux:W4-adm` (c)). -/
theorem natCast_mem_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {N : ℕ} (hN1 : 1 ≤ N)
    (hle : ∀ i : Fin v, π.toRealTuple i ≤ (N : ℝ)) : (N : ℝ) ∈ adm π := by
  simpa using div_one_sub_mem_adm hfin (fun _ => 0) hN1 (by simp) (by simpa using hle)

theorem natCast_mem_adm_of_last_le {v : ℕ} {π : Weight v} (hv : 0 < v) (hfin : π.IsFinite)
    {N : ℕ} (hle : π.toRealTuple ⟨v - 1, by omega⟩ ≤ (N : ℝ)) : (N : ℝ) ∈ adm π := by
  have h1 : (1 : ℝ) ≤ π.toRealTuple ⟨v - 1, by omega⟩ :=
    π.one_le_toRealTuple (hfin ⟨v - 1, by omega⟩)
  have hN1 : 1 ≤ N := by exact_mod_cast le_trans h1 hle
  simpa using div_one_sub_mem_adm_of_last_le hv hfin (fun _ => 0) hN1 (by simp) (by simpa using hle)

/-- Every integer `N ≥ 1` dominating `π` belongs to `adm π` (`c84:aux:W4-adm` (c)). -/
theorem intCast_mem_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {N : ℤ} (hN1 : 1 ≤ N)
    (hle : ∀ i : Fin v, π.toRealTuple i ≤ (N : ℝ)) : (N : ℝ) ∈ adm π := by
  have htoNat : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
    have h0 : 0 ≤ N := by omega
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [← htoNat]
  refine natCast_mem_adm hfin (by omega) ?_
  simpa [htoNat] using hle

theorem intCast_mem_adm_of_last_le {v : ℕ} {π : Weight v} (hv : 0 < v) (hfin : π.IsFinite)
    {N : ℤ} (hle : π.toRealTuple ⟨v - 1, by omega⟩ ≤ (N : ℝ)) : (N : ℝ) ∈ adm π := by
  let lastV : Fin v := ⟨v - 1, by omega⟩
  have h1 : (1 : ℝ) ≤ π.toRealTuple lastV := π.one_le_toRealTuple (hfin lastV)
  have hN1 : 1 ≤ N := by exact_mod_cast le_trans h1 hle
  refine intCast_mem_adm hfin hN1 fun i => ?_
  have himono : π i ≤ π lastV := π.mono (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
  have hc1 := π.coe_toRealTuple_of_ne_top (hfin i)
  have hc2 := π.coe_toRealTuple_of_ne_top (hfin lastV)
  rw [← hc1, ← hc2, WithTop.coe_le_coe] at himono
  exact le_trans himono hle

/-- For finite `π ∈ Γ_v` with `0 < v`, the last entry `λ_v` belongs to `adm π`. -/
theorem last_mem_adm {v : ℕ} {π : Weight v} (hv : 0 < v) (hfin : π.IsFinite) :
    π.toRealTuple ⟨v - 1, by omega⟩ ∈ adm π := by
  let lastV : Fin v := ⟨v - 1, by omega⟩
  rcases π.adm lastV with htop | ⟨a, ha, hsum⟩
  · exact False.elim (hfin lastV htop)
  · rw [mem_adm_iff_exists]
    refine ⟨π.one_le_toRealTuple (hfin lastV), ?_,
      fun i => if i = lastV then 0 else a i, a lastV, ha, ?_⟩
    · intro i
      rw [π.coe_toRealTuple_of_ne_top (hfin lastV)]
      exact π.mono (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
    · have hIic : Finset.Iic lastV = Finset.univ := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
        exact Fin.mk_le_mk.mpr (by have := i.isLt; omega)
      rw [hIic] at hsum
      have hinv : (π.toRealTuple lastV)⁻¹ = π.recip lastV := by
        simp [Weight.toRealTuple]
      rw [hinv]
      have h1 : (∑ i : Fin v, ((if i = lastV then 0 else a i : ℕ) : ℝ) * π.recip i) =
          ∑ i ∈ Finset.univ.erase lastV, (a i : ℝ) * π.recip i := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastV)]
        simp only [↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ lastV := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [h1, Finset.sum_erase_add _ _ (Finset.mem_univ lastV)]
      simpa [Weight.recip] using hsum

/-- For finite `π ∈ Γ_v` with `0 < v`, `λ_v` is the least element of `adm π`. -/
theorem isLeast_adm {v : ℕ} {π : Weight v} (hv : 0 < v) (hfin : π.IsFinite) :
    IsLeast (adm π) (π.toRealTuple ⟨v - 1, by omega⟩) :=
  ⟨last_mem_adm hv hfin, fun _ hμ => last_le_of_mem_adm hv hμ⟩

/-- Unboundedness of `adm π` (`c84:aux:W4-adm` (c)): for any finite `π` and real `T`, there is a
natural number `N` with `(N : ℝ) ∈ adm π` and `T < N`. -/
theorem exists_nat_mem_adm_gt {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (T : ℝ) :
    ∃ N : ℕ, (N : ℝ) ∈ adm π ∧ T < (N : ℝ) := by
  by_cases hv : 0 < v
  · let B : ℝ := max (max T 1) (π.toRealTuple ⟨v - 1, by omega⟩)
    obtain ⟨N, hBN⟩ := exists_nat_gt B
    have hlast : π.toRealTuple ⟨v - 1, by omega⟩ ≤ (N : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hBN)
    have hT : T < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left T 1) (le_max_left _ _)) hBN
    exact ⟨N, natCast_mem_adm_of_last_le hv hfin hlast, hT⟩
  · have hv0 : v = 0 := by omega
    subst hv0
    obtain ⟨N, hBN⟩ := exists_nat_gt (max T 1)
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right T 1) hBN
      exact_mod_cast le_of_lt this
    have hT : T < (N : ℝ) := lt_of_le_of_lt (le_max_left T 1) hBN
    exact ⟨N, natCast_mem_adm hfin hN1 (fun i => Fin.elim0 i), hT⟩

theorem adm_nonempty {v : ℕ} {π : Weight v} (hfin : π.IsFinite) : (adm π).Nonempty :=
  let ⟨N, hN, _⟩ := exists_nat_mem_adm_gt hfin 0
  ⟨(N : ℝ), hN⟩

theorem not_bddAbove_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) : ¬ BddAbove (adm π) := by
  rintro ⟨T, hT⟩
  obtain ⟨N, hN_mem, hN_gt⟩ := exists_nat_mem_adm_gt hfin T
  exact not_lt_of_ge (hT hN_mem) hN_gt

/-! ## 3. Discreteness of `adm π` and minimum properties of `succ` -/

/-- Discreteness of `adm π` (`c84:aux:W4-adm` (d)): for every weight `π` (finite or not) and every
real `T`, `adm π ∩ (-∞, T]` is finite. -/
theorem finite_adm_inter_Iic {v : ℕ} (π : Weight v) (T : ℝ) :
    (adm π ∩ Set.Iic T).Finite := by
  by_cases hfin : π.IsFinite
  · by_cases hT : 1 ≤ T
    · let boxC : Set (Fin v → ℕ) :=
        Set.pi Set.univ fun i => Set.Iic (Nat.floor (π.toRealTuple i) + 1)
      have hboxC_fin : boxC.Finite :=
        Set.Finite.pi fun i => Set.finite_le_nat _
      let boxB : Set ℕ := Set.Icc 1 (Nat.floor T)
      have hboxB_fin : boxB.Finite := Set.finite_Icc _ _
      let f : (Fin v → ℕ) × ℕ → ℝ :=
        fun p => (p.2 : ℝ) / (1 - ∑ i : Fin v, (p.1 i : ℝ) * π.recip i)
      refine ((hboxC_fin.prod hboxB_fin).image f).subset ?_
      rintro μ ⟨hμ_adm, hμ_le⟩
      have hμ_le' : μ ≤ T := Set.mem_Iic.mp hμ_le
      rw [mem_adm_iff_exists] at hμ_adm
      rcases hμ_adm with ⟨h1μ, _, c, b, hb1, hsum⟩
      have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one h1μ
      have hbμ_pos : 0 < (b : ℝ) * μ⁻¹ :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr hμ_pos)
      set s : ℝ := ∑ i : Fin v, (c i : ℝ) * π.recip i
      have hs_lt : s < 1 := by linarith
      have hs_nonneg : 0 ≤ s :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (π.recip_nonneg i)
      have hc_mem : c ∈ boxC := by
        intro i _
        simp only [Set.mem_Iic]
        have hterm_le : (c i : ℝ) * π.recip i ≤ s :=
          Finset.single_le_sum
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (π.recip_nonneg j))
            (Finset.mem_univ i)
        have hterm_lt : (c i : ℝ) * π.recip i < 1 := lt_of_le_of_lt hterm_le hs_lt
        have hrec_pos : 0 < π.recip i := (π.isFinite_iff_recip_pos.mp hfin) i
        have hci_lt : (c i : ℝ) < π.toRealTuple i := by
          have hmul := mul_lt_mul_of_pos_right hterm_lt (inv_pos.mpr hrec_pos)
          rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hrec_pos), mul_one, one_mul] at hmul
        have hfl : (c i : ℝ) < ((Nat.floor (π.toRealTuple i) + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact lt_trans hci_lt (Nat.lt_floor_add_one _)
        have hci_lt_nat : c i < Nat.floor (π.toRealTuple i) + 1 := by exact_mod_cast hfl
        exact le_of_lt hci_lt_nat
      have hb_eq : (b : ℝ) = μ * (1 - s) := by
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        have h1 : (b : ℝ) * μ⁻¹ = 1 - s := by linarith
        have h2 : (b : ℝ) = (1 - s) * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp h1
        linarith
      have hb_le_T : (b : ℝ) ≤ T := by
        have h1s_le : 1 - s ≤ 1 := by linarith
        calc (b : ℝ) = μ * (1 - s) := hb_eq
          _ ≤ μ * 1 := mul_le_mul_of_nonneg_left h1s_le (le_of_lt hμ_pos)
          _ = μ := mul_one μ
          _ ≤ T := hμ_le'
      have hb_mem : b ∈ boxB :=
        ⟨hb1, Nat.le_floor hb_le_T⟩
      refine ⟨(c, b), ⟨hc_mem, hb_mem⟩, ?_⟩
      have h1s_ne : 1 - s ≠ 0 := by linarith
      change (b : ℝ) / (1 - s) = μ
      exact ((eq_div_iff h1s_ne).mpr hb_eq.symm).symm
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro μ ⟨hμ_adm, hμ_le⟩
      have hμ_le' : μ ≤ T := Set.mem_Iic.mp hμ_le
      linarith [one_le_of_mem_adm hμ_adm]
  · simp [adm_of_not_isFinite hfin]

theorem finite_adm_inter_Icc {v : ℕ} (π : Weight v) (a T : ℝ) :
    (adm π ∩ Set.Icc a T).Finite :=
  (finite_adm_inter_Iic π T).subset fun _ h => ⟨h.1, h.2.2⟩

theorem finite_adm_inter_Ioc {v : ℕ} (π : Weight v) (a T : ℝ) :
    (adm π ∩ Set.Ioc a T).Finite :=
  (finite_adm_inter_Iic π T).subset fun _ h => ⟨h.1, h.2.2⟩

/-- Existence and attainment of `succ_π(μ)` (`c84:aux:W4-def-adm`, `c84:aux:W4-adm` (d)): for every
finite `π ∈ Γ_v` and every `μ : ℝ`, `succ π μ` is the least element of `adm π ∩ (μ, ∞)`. -/
theorem isLeast_succ {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ : ℝ) :
    IsLeast (adm π ∩ Set.Ioi μ) (succ π μ) := by
  obtain ⟨N, hN_adm, hN_gt⟩ := exists_nat_mem_adm_gt hfin μ
  let S₀ : Set ℝ := (adm π ∩ Set.Ioi μ) ∩ Set.Iic (N : ℝ)
  have hS₀_fin : S₀.Finite :=
    (finite_adm_inter_Iic π (N : ℝ)).subset fun _ h => ⟨h.1.1, h.2⟩
  have hS₀_nonempty : hS₀_fin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact ⟨(N : ℝ), ⟨hN_adm, hN_gt⟩, Set.mem_Iic.mpr le_rfl⟩
  let m : ℝ := hS₀_fin.toFinset.min' hS₀_nonempty
  have hm_mem : m ∈ S₀ :=
    (Set.Finite.mem_toFinset hS₀_fin).mp (Finset.min'_mem _ hS₀_nonempty)
  have hm_least : IsLeast (adm π ∩ Set.Ioi μ) m := by
    refine ⟨hm_mem.1, fun ν hν => ?_⟩
    by_cases hνN : ν ≤ (N : ℝ)
    · exact Finset.min'_le _ ν ((Set.Finite.mem_toFinset hS₀_fin).mpr ⟨hν, hνN⟩)
    · exact le_trans (Set.mem_Iic.mp hm_mem.2) (le_of_not_ge hνN)
  rwa [succ_def, hm_least.csInf_eq]

theorem succ_mem_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ : ℝ) :
    succ π μ ∈ adm π :=
  (isLeast_succ hfin μ).1.1

theorem lt_succ {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ : ℝ) :
    μ < succ π μ :=
  (isLeast_succ hfin μ).1.2

theorem succ_le {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {μ ν : ℝ}
    (hν : ν ∈ adm π) (hμν : μ < ν) : succ π μ ≤ ν :=
  (isLeast_succ hfin μ).2 ⟨hν, hμν⟩

theorem notMem_adm_of_Ioo_succ {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {μ ν : ℝ}
    (h : ν ∈ Set.Ioo μ (succ π μ)) : ν ∉ adm π :=
  fun hν => not_lt_of_ge (succ_le hfin hν h.1) h.2

@[simp] theorem adm_inter_Ioo_succ_eq_empty {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ : ℝ) :
    adm π ∩ Set.Ioo μ (succ π μ) = ∅ := by
  ext ν
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hν hIoo => notMem_adm_of_Ioo_succ hfin hIoo hν

theorem succ_eq_iff_isLeast {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {μ ν : ℝ} :
    succ π μ = ν ↔ IsLeast (adm π ∩ Set.Ioi μ) ν :=
  ⟨fun h => h ▸ isLeast_succ hfin μ, fun h => (isLeast_succ hfin μ).unique h⟩

/-- Uniqueness criterion for computing `succ π μ = ν` on concrete weights without needing a separate
`π.IsFinite` proof (`hν : ν ∈ adm π` entails `π.IsFinite`). -/
theorem succ_eq_of_mem_of_forall_le {v : ℕ} {π : Weight v} {μ ν : ℝ}
    (hν : ν ∈ adm π) (hlt : μ < ν) (hmin : ∀ ξ ∈ adm π, μ < ξ → ν ≤ ξ) :
    succ π μ = ν :=
  (succ_eq_iff_isLeast (isFinite_of_mem_adm hν)).mpr
    ⟨⟨hν, hlt⟩, fun _ h => hmin _ h.1 h.2⟩

theorem succ_mono {v : ℕ} {π : Weight v} (hfin : π.IsFinite) : Monotone (succ π) :=
  fun _ _ hle => succ_le hfin (succ_mem_adm hfin _) (lt_of_le_of_lt hle (lt_succ hfin _))

theorem succ_lt_succ_of_mem_adm {v : ℕ} {π : Weight v} {μ₁ μ₂ : ℝ}
    (hμ₂ : μ₂ ∈ adm π) (hlt : μ₁ < μ₂) : succ π μ₁ < succ π μ₂ := by
  have hfin := isFinite_of_mem_adm hμ₂
  exact lt_of_le_of_lt (succ_le hfin hμ₂ hlt) (lt_succ hfin μ₂)

/-- Iterates `(succ π)^[k] μ₀` stay in `adm π` when `μ₀ ∈ adm π` and `π` is finite. -/
theorem iterate_succ_mem_adm {v : ℕ} {π : Weight v} (hfin : π.IsFinite) {μ₀ : ℝ}
    (h₀ : μ₀ ∈ adm π) : ∀ k : ℕ, (succ π)^[k] μ₀ ∈ adm π
  | 0 => h₀
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact succ_mem_adm hfin _

/-- The sequence `k ↦ (succ π)^[k] μ₀` is strictly increasing for finite `π`. -/
theorem strictMono_iterate_succ {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ₀ : ℝ) :
    StrictMono (fun k : ℕ => (succ π)^[k] μ₀) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact lt_succ hfin _

/-- The sequence `k ↦ (succ π)^[k] μ₀` is unbounded above for finite `π` (used in `W4e`). -/
theorem exists_iterate_succ_gt {v : ℕ} {π : Weight v} (hfin : π.IsFinite) (μ₀ T : ℝ) :
    ∃ k : ℕ, T < (succ π)^[k] μ₀ := by
  by_contra hnot
  have hall : ∀ k : ℕ, (succ π)^[k] μ₀ ≤ T := fun k => not_lt.mp fun hk => hnot ⟨k, hk⟩
  let f : ℕ → ℝ := fun k => (succ π)^[k + 1] μ₀
  have hf_inj : Function.Injective f :=
    (strictMono_iterate_succ hfin μ₀).injective.comp (add_left_injective 1)
  have hf_range : Set.range f ⊆ adm π ∩ Set.Iic T := by
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, Set.mem_Iic.mpr (hall (k + 1))⟩
    change (succ π)^[k + 1] μ₀ ∈ adm π
    rw [Function.iterate_succ_apply']
    exact succ_mem_adm hfin _
  exact Set.infinite_range_of_injective hf_inj ((finite_adm_inter_Iic π T).subset hf_range)

/-! ## 4. Prefix weights `prefixWeight` (`Λ^v ∈ Γ_v`) and tail extensions `extendWeight` -/

/-- Every prefix `Λ^v` (`Weight.prefixTuple v Λ`) of a weight `Λ ∈ Γ_n` satisfies `IsWeightTuple`
(`c84:aux:W4-adm` (a)). -/
theorem isWeightTuple_prefixTuple {n : ℕ} (v : ℕ) (Λ : Weight n) :
    IsWeightTuple (ofLex (Λ.prefixTuple v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (1 : WithTop ℝ) ≤ (Λ.prefixTuple v).get i
    by_cases h : i.val < n
    · simpa [Weight.prefixTuple, h] using Λ.one_le ⟨i.val, h⟩
    · simp [Weight.prefixTuple, h]
  · intro i j hij
    change (Λ.prefixTuple v).get i ≤ (Λ.prefixTuple v).get j
    by_cases hj : j.val < n
    · have hi : i.val < n := lt_of_le_of_lt hij hj
      simpa [Weight.prefixTuple, hi, hj] using Λ.mono (Fin.mk_le_mk.mpr hij)
    · simp [Weight.prefixTuple, hj]
  · intro k
    change (Λ.prefixTuple v).get k = ⊤ ∨ _
    by_cases hk : k.val < n
    · rcases Λ.adm ⟨k.val, hk⟩ with htop | ⟨a, ha, hsum⟩
      · left
        simpa [Weight.prefixTuple, hk] using htop
      · right
        refine ⟨fun j => if hj : j.val < n then a ⟨j.val, hj⟩ else 0,
          by simpa [hk] using ha, ?_⟩
        rw [← hsum]
        refine Finset.sum_bij (fun (j : Fin v) (hj : j ∈ Finset.Iic k) =>
          ⟨j.val, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) hk⟩)
          ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
        · intro m hm
          have hmv : m.val < v := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm)) k.isLt
          exact ⟨⟨m.val, hmv⟩,
            Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm))), rfl⟩
        · intro j hj
          have hj_lt : j.val < n :=
            lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) hk
          change ((if h : j.val < n then a ⟨j.val, h⟩ else 0 : ℕ) : ℝ) *
              wtRecip ((Λ.prefixTuple v).get j) = _
          simp [Weight.prefixTuple, hj_lt]
    · left
      simp [Weight.prefixTuple, hk]

/-- Prefix weight `Λ^v ∈ Γ_v` of `Λ : Weight n` (`c84:aux:W4-adm` (a); padded with `⊤` if `v > n`,
agreeing with `Weight.prefixTuple v Λ`). -/
def prefixWeight {n : ℕ} (v : ℕ) (Λ : Weight n) : Weight v :=
  Weight.ofIsWeightTuple (isWeightTuple_prefixTuple v Λ)

@[simp] theorem prefixWeight_apply_of_lt {n v : ℕ} (Λ : Weight n) (i : Fin v) (h : i.val < n) :
    prefixWeight v Λ i = Λ ⟨i.val, h⟩ := by
  change (Λ.prefixTuple v).get i = _
  simp [Weight.prefixTuple, h]

@[simp] theorem prefixWeight_apply_of_ge {n v : ℕ} (Λ : Weight n) (i : Fin v) (h : n ≤ i.val) :
    prefixWeight v Λ i = ⊤ := by
  have hnot : ¬ i.val < n := not_lt.mpr h
  change (Λ.prefixTuple v).get i = ⊤
  simp [Weight.prefixTuple, hnot]

@[simp] theorem prefixWeight_toTuple {n : ℕ} (v : ℕ) (Λ : Weight n) :
    (prefixWeight v Λ).toTuple = Λ.prefixTuple v := rfl

@[simp] theorem prefixWeight_self {n : ℕ} (Λ : Weight n) : prefixWeight n Λ = Λ := by
  ext i
  simp

theorem prefixWeight_isFinite_of_ne_top {n v : ℕ} {Λ : Weight n} (hv : 0 < v) (hvn : v ≤ n)
    (hlast : Λ ⟨v - 1, by omega⟩ ≠ ⊤) : (prefixWeight v Λ).IsFinite := by
  intro i htop
  have hi_lt : i.val < n := lt_of_lt_of_le i.isLt hvn
  rw [prefixWeight_apply_of_lt Λ i hi_lt] at htop
  have hle : Λ ⟨i.val, hi_lt⟩ ≤ Λ ⟨v - 1, by omega⟩ :=
    Λ.mono (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
  exact hlast (top_le_iff.mp (htop ▸ hle))

/-- If `v < n` and the `(v + 1)`-st entry `Λ ⟨v, hv⟩` of `Λ ∈ Γ_n` is finite, then its real value
belongs to `adm (prefixWeight v Λ)` (used in `c84:aux:W4-no-tail-free`, `W4d`, and `W4e`). -/
theorem toRealTuple_mem_adm_prefixWeight {n v : ℕ} (Λ : Weight n) (hv : v < n)
    (hfin : Λ ⟨v, hv⟩ ≠ ⊤) : Λ.toRealTuple ⟨v, hv⟩ ∈ adm (prefixWeight v Λ) := by
  have heq : Fin.snoc (⇑(prefixWeight v Λ)) ((Λ.toRealTuple ⟨v, hv⟩ : ℝ) : WithTop ℝ) =
      ofLex (Λ.prefixTuple (v + 1)) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last, Λ.coe_toRealTuple_of_ne_top hfin]
      change Λ ⟨v, hv⟩ = (Λ.prefixTuple (v + 1)).get (Fin.last v)
      simp [Weight.prefixTuple, hv]
    · have hi_lt : i.val < n := lt_trans i.isLt hv
      simp only [Fin.snoc_castSucc, prefixWeight_apply_of_lt Λ i hi_lt]
      change Λ ⟨i.val, hi_lt⟩ = (Λ.prefixTuple (v + 1)).get (Fin.castSucc i)
      simp [Weight.prefixTuple, hi_lt]
  rw [mem_adm_iff, heq]
  exact isWeightTuple_prefixTuple (v + 1) Λ

/-- Tuple `(π_1, …, π_v, x, …, x)` of length `n`: agrees with `π` on indices `< v` and equals `x`
on indices `≥ v` (truncating `π` when `n ≤ v`). -/
def extendTuple {v : ℕ} (n : ℕ) (π : Fin v → WithTop ℝ) (x : WithTop ℝ) : Fin n → WithTop ℝ :=
  fun i => if h : i.val < v then π ⟨i.val, h⟩ else x

@[simp] theorem extendTuple_apply_of_lt {v n : ℕ} (π : Fin v → WithTop ℝ) (x : WithTop ℝ)
    (i : Fin n) (h : i.val < v) : extendTuple n π x i = π ⟨i.val, h⟩ := by
  simp [extendTuple, h]

@[simp] theorem extendTuple_apply_of_ge {v n : ℕ} (π : Fin v → WithTop ℝ) (x : WithTop ℝ)
    (i : Fin n) (h : v ≤ i.val) : extendTuple n π x i = x := by
  have hnot : ¬ i.val < v := not_lt.mpr h
  simp [extendTuple, hnot]

theorem extendTuple_succ_eq_snoc {v : ℕ} (π : Fin v → WithTop ℝ) (x : WithTop ℝ) :
    extendTuple (v + 1) π x = Fin.snoc π x := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [extendTuple]
  · simp [extendTuple, i.isLt]

/-- Constant-tail extension property (`c84:aux:W4-adm` (b)): if `μ ∈ adm π`, then
`(λ_1, …, λ_v, μ, …, μ)` belongs to `Γ_n` for every `n : ℕ`. -/
theorem isWeightTuple_extendTuple {v : ℕ} (n : ℕ) {π : Weight v} {μ : ℝ} (hμ : μ ∈ adm π) :
    IsWeightTuple (extendTuple n (⇑π) (μ : WithTop ℝ)) := by
  rcases mem_adm_iff_exists.mp hμ with ⟨h1μ, hle, c, b, hb, hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < v
    · simpa [extendTuple, hi] using π.one_le ⟨i.val, hi⟩
    · simpa [extendTuple, hi] using WithTop.coe_le_coe.mpr h1μ
  · intro i j hij
    by_cases hj : j.val < v
    · have hi : i.val < v := lt_of_le_of_lt hij hj
      simpa [extendTuple, hi, hj] using π.mono (Fin.mk_le_mk.mpr hij)
    · by_cases hi : i.val < v
      · simpa [extendTuple, hi, hj] using hle ⟨i.val, hi⟩
      · simp [extendTuple, hi, hj]
  · intro k
    by_cases hk : k.val < v
    · rcases π.adm ⟨k.val, hk⟩ with htop | ⟨a, ha, hai⟩
      · exact False.elim (isFinite_of_mem_adm hμ ⟨k.val, hk⟩ htop)
      · right
        refine ⟨fun j => if hj : j.val < v then a ⟨j.val, hj⟩ else 0,
          by simpa [hk] using ha, ?_⟩
        rw [← hai]
        refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.Iic k) =>
          ⟨j.val, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) hk⟩)
          ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (fun x : Fin v => x.val) heq)
        · intro m hm
          have hmn : m.val < n := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm)) k.isLt
          exact ⟨⟨m.val, hmn⟩,
            Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hm))), rfl⟩
        · intro j hj
          have hj_lt : j.val < v :=
            lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)) hk
          simp [extendTuple, hj_lt]
    · right
      let aExt : Fin n → ℕ := fun j =>
        if hj : j.val < v then c ⟨j.val, hj⟩ else if j = k then b else 0
      refine ⟨aExt, by simp [aExt, hk]; exact hb, ?_⟩
      have hk_ge : v ≤ k.val := not_lt.mp hk
      have hsplit : Finset.Iic k = insert k ((Finset.Iic k).erase k) :=
        (Finset.insert_erase (Finset.mem_Iic.mpr le_rfl)).symm
      rw [hsplit, Finset.sum_insert (Finset.notMem_erase k _)]
      have hk_term : (aExt k : ℝ) * wtRecip (extendTuple n (⇑π) (μ : WithTop ℝ) k) =
          (b : ℝ) * μ⁻¹ := by
        simp [aExt, hk, extendTuple]
      have hrest : ∑ j ∈ (Finset.Iic k).erase k,
          (aExt j : ℝ) * wtRecip (extendTuple n (⇑π) (μ : WithTop ℝ) j) =
          ∑ i : Fin v, (c i : ℝ) * π.recip i := by
        have hsub : ∑ j ∈ (Finset.Iic k).erase k,
            (aExt j : ℝ) * wtRecip (extendTuple n (⇑π) (μ : WithTop ℝ) j) =
            ∑ j ∈ ((Finset.Iic k).erase k).filter (fun j : Fin n => j.val < v),
              (aExt j : ℝ) * wtRecip (extendTuple n (⇑π) (μ : WithTop ℝ) j) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
          have hj_nv : ¬ j.val < v := fun hvj => hnot (Finset.mem_filter.mpr ⟨hj, hvj⟩)
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          simp [aExt, hj_nv, hjk]
        rw [hsub]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (fun x : Fin v => x.val) heq)
        · intro i _
          have hi_lt_n : i.val < n := lt_of_lt_of_le i.isLt (le_trans hk_ge (le_of_lt k.isLt))
          let j : Fin n := ⟨i.val, hi_lt_n⟩
          have hjk : j ≠ k := fun he => by
            have := congrArg Fin.val he
            dsimp [j] at this
            omega
          have hj_le : j ≤ k := Fin.mk_le_mk.mpr (le_trans (le_of_lt i.isLt) hk_ge)
          exact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hjk, Finset.mem_Iic.mpr hj_le⟩, i.isLt⟩, rfl⟩
        · intro j hj
          have hj_lt : j.val < v := (Finset.mem_filter.mp hj).2
          simp [aExt, extendTuple, hj_lt, Weight.recip]
      rw [hk_term, hrest, add_comm]
      exact hsum

/-- The constant-tail weight `(λ_1, …, λ_v, μ, …, μ) ∈ Γ_{n, v+1}` attached to `π ∈ Γ_v` and
`μ ∈ adm π` (`c84:aux:W4-adm` (b)). -/
def extendWeight {v : ℕ} (n : ℕ) (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π) : Weight n :=
  Weight.ofIsWeightTuple (isWeightTuple_extendTuple n hμ)

@[simp] theorem extendWeight_apply_of_lt {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (i : Fin n) (h : i.val < v) : extendWeight n π hμ i = π ⟨i.val, h⟩ := by
  change extendTuple n (⇑π) (μ : WithTop ℝ) i = _
  simp [extendTuple, h]

@[simp] theorem extendWeight_apply_of_ge {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (i : Fin n) (h : v ≤ i.val) : extendWeight n π hμ i = (μ : WithTop ℝ) := by
  have hnot : ¬ i.val < v := not_lt.mpr h
  change extendTuple n (⇑π) (μ : WithTop ℝ) i = _
  simp [extendTuple, hnot]

theorem extendWeight_inGammaNV {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π) :
    (extendWeight n π hμ).InGammaNV (v + 1) := by
  intro i j hi hj
  rw [extendWeight_apply_of_ge π hμ i (by omega), extendWeight_apply_of_ge π hμ j (by omega)]

theorem extendWeight_isFinite {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π) :
    (extendWeight n π hμ).IsFinite := by
  intro i
  by_cases hi : i.val < v
  · rw [extendWeight_apply_of_lt π hμ i hi]
    exact isFinite_of_mem_adm hμ ⟨i.val, hi⟩
  · rw [extendWeight_apply_of_ge π hμ i (not_lt.mp hi)]
    exact WithTop.coe_ne_top

@[simp] theorem extendWeight_recip_of_lt {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (i : Fin n) (h : i.val < v) : (extendWeight n π hμ).recip i = π.recip ⟨i.val, h⟩ := by
  simp [Weight.recip, h]

@[simp] theorem extendWeight_recip_of_ge {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (i : Fin n) (h : v ≤ i.val) : (extendWeight n π hμ).recip i = μ⁻¹ := by
  simp [Weight.recip, h]

@[simp] theorem prefixWeight_extendWeight {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (hvn : v ≤ n) : prefixWeight v (extendWeight n π hμ) = π := by
  ext i
  have hi_lt : i.val < n := lt_of_lt_of_le i.isLt hvn
  rw [prefixWeight_apply_of_lt _ i hi_lt, extendWeight_apply_of_lt π hμ ⟨i.val, hi_lt⟩ i.isLt]

theorem extendWeight_lt_extendWeight_iff {v n : ℕ} (π : Weight v) {μ₁ μ₂ : ℝ}
    (h₁ : μ₁ ∈ adm π) (h₂ : μ₂ ∈ adm π) (hvn : v < n) :
    extendWeight n π h₁ < extendWeight n π h₂ ↔ μ₁ < μ₂ := by
  rw [Weight.lt_iff_lex]
  constructor
  · rintro ⟨k, _, hlt⟩
    by_cases hkv : k.val < v
    · rw [extendWeight_apply_of_lt π h₁ k hkv, extendWeight_apply_of_lt π h₂ k hkv] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [extendWeight_apply_of_ge π h₁ k (not_lt.mp hkv),
        extendWeight_apply_of_ge π h₂ k (not_lt.mp hkv), WithTop.coe_lt_coe] at hlt
      exact hlt
  · intro hlt
    refine ⟨⟨v, hvn⟩, fun j hj => ?_, ?_⟩
    · have hjv : j.val < v := hj
      rw [extendWeight_apply_of_lt π h₁ j hjv, extendWeight_apply_of_lt π h₂ j hjv]
    · rw [extendWeight_apply_of_ge π h₁ ⟨v, hvn⟩ le_rfl,
        extendWeight_apply_of_ge π h₂ ⟨v, hvn⟩ le_rfl]
      exact WithTop.coe_lt_coe.mpr hlt

theorem lt_extendWeight_of_prefixWeight_eq {v n : ℕ} {M : Weight n} {π : Weight v} {μ : ℝ}
    (hμ : μ ∈ adm π) (hv : v < n) (hpref : prefixWeight v M = π)
    (hlt : M ⟨v, hv⟩ < (μ : WithTop ℝ)) : M < extendWeight n π hμ := by
  rw [Weight.lt_iff_lex]
  refine ⟨⟨v, hv⟩, fun j hj => ?_, ?_⟩
  · have hjv : j.val < v := hj
    have hjn : j.val < n := lt_trans hjv hv
    have hpj : prefixWeight v M ⟨j.val, hjv⟩ = π ⟨j.val, hjv⟩ := by rw [hpref]
    rw [prefixWeight_apply_of_lt M ⟨j.val, hjv⟩ hjn] at hpj
    rw [extendWeight_apply_of_lt π hμ j hjv, ← hpj]
  · rwa [extendWeight_apply_of_ge π hμ ⟨v, hv⟩ le_rfl]

end Catlin.C84.W4

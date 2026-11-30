import Mathlib
import Catlin.C84.W4b.Adm

/-!
# Catlin.Sanity.W4b

Non-vacuity, concrete successor computation, and junk-value sanity suite for chapter `W4b`
(`Catlin.C84.W4.adm`, `Catlin.C84.W4.succ` / `admSucc`, `prefixWeight`, and `extendWeight` in
`Catlin/C84/W4b/Adm.lean`, blueprint node `c84:aux:W4-def-adm`):

1. Exact characterization `adm (⊥ : Weight 1) = {N : ℝ | N ∈ ℕ, 1 ≤ N}` for `π = (1) ∈ Γ_1`, with
   `succ (⊥ : Weight 1) N = N + 1` for every `N ≥ 1` and `(3 / 2 : ℝ) ∉ adm (⊥ : Weight 1)`.
2. Exact characterization of `adm weight13` for `weight13 = (1, 3) ∈ Γ_2`:
   `adm (1, 3) = {3, 4, 9/2, 5, 6, 7, 15/2, …}`, verifying non-trivial fractional admissibility
   `(9 / 2 : ℝ) ∈ adm weight13`, non-membership `(7 / 2 : ℝ) ∉ adm weight13`, concrete successor
   chain `3 ↦ 4 ↦ 9/2 ↦ 5` (`succ weight13 4 = 9 / 2 ∉ ℤ`), and lexicographic comparison of
   constant-tail extensions `(1, 3, 4, 4) < (1, 3, 9/2, 9/2)` in `Γ_{4, 3}`.
3. Degenerate / junk-value checks: empty prefix `v = 0`, partially infinite weight `(1, ∞) ∈ Γ_2`
   (`adm = ∅`, `succ = 0`), and `μ ∉ adm weight13` (`succ weight13 (7 / 2) = 4`,
   `succ weight13 0 = 3`).
-/

set_option autoImplicit false

open Catlin Catlin.C84 Catlin.C84.W4

namespace Catlin.Sanity.W4b

/-! ## 1. Concrete calculations for `π = (1) ∈ Γ_1` -/

theorem adm_weight1_eq :
    adm (⊥ : Weight 1) = {μ : ℝ | ∃ N : ℕ, 1 ≤ N ∧ μ = (N : ℝ)} := by
  ext μ
  constructor
  · intro hμ
    rw [mem_adm_iff_exists] at hμ
    rcases hμ with ⟨h1μ, _, c, b, hb, hsum⟩
    rw [Fin.sum_univ_one] at hsum
    have hrec0 : (⊥ : Weight 1).recip 0 = 1 := by simp [Weight.recip]
    rw [hrec0, mul_one] at hsum
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one h1μ
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hbm_pos : 0 < (b : ℝ) * μ⁻¹ :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr hμ_pos)
    have hc0_lt : (c 0 : ℝ) < 1 := by linarith
    have hc0_eq : c 0 = 0 := by
      have : c 0 < 1 := by exact_mod_cast hc0_lt
      omega
    rw [hc0_eq, Nat.cast_zero, zero_add] at hsum
    have hb_eq : (b : ℝ) = 1 * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp hsum
    exact ⟨b, hb, by linarith⟩
  · rintro ⟨N, hN1, rfl⟩
    have hfin : (⊥ : Weight 1).IsFinite := fun i => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp
    refine natCast_mem_adm hfin hN1 fun i => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hto : (⊥ : Weight 1).toRealTuple 0 = 1 := by simp [Weight.toRealTuple, Weight.recip]
    rw [hto]
    exact_mod_cast hN1

theorem three_halves_notMem_adm_weight1 : (3 / 2 : ℝ) ∉ adm (⊥ : Weight 1) := by
  rw [adm_weight1_eq]
  rintro ⟨N, _, hN⟩
  have h2 : (2 * N : ℕ) = (3 : ℕ) := by
    have hr : (2 : ℝ) * (N : ℝ) = 3 := by linarith
    exact_mod_cast hr
  omega

theorem succ_weight1_nat {N : ℕ} (hN1 : 1 ≤ N) :
    succ (⊥ : Weight 1) (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
  apply succ_eq_of_mem_of_forall_le
  · rw [adm_weight1_eq]
    exact ⟨N + 1, by omega, rfl⟩
  · exact_mod_cast Nat.lt_succ_self N
  · intro ξ hξ hlt
    rw [adm_weight1_eq] at hξ
    rcases hξ with ⟨M, _, rfl⟩
    have hNM : N < M := by exact_mod_cast hlt
    exact_mod_cast (by omega : N + 1 ≤ M)

theorem succ_weight1_one : succ (⊥ : Weight 1) 1 = 2 := by
  simpa using succ_weight1_nat (N := 1) le_rfl

/-! ## 2. Concrete calculations for `weight13 = (1, 3) ∈ Γ_2` -/

@[simp] private theorem wtRecip_three : wtRecip (3 : WithTop ℝ) = (3 : ℝ)⁻¹ := rfl

/-- The finite weight `π = (1, 3) ∈ Γ_2`. -/
noncomputable def weight13 : Weight 2 where
  val := fun k => if k.val = 0 then 1 else ((3 : ℝ) : WithTop ℝ)
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp
    · change (1 : WithTop ℝ) ≤ ((3 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · right
      refine ⟨![1, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · right
      refine ⟨![0, 3], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      simp

@[simp] theorem weight13_zero : weight13 0 = 1 := rfl

@[simp] theorem weight13_one : weight13 1 = ((3 : ℝ) : WithTop ℝ) := rfl

theorem weight13_isFinite : weight13.IsFinite := by
  intro i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

@[simp] theorem weight13_recip_zero : weight13.recip 0 = 1 := by
  simp [Weight.recip]

@[simp] theorem weight13_recip_one : weight13.recip 1 = (3 : ℝ)⁻¹ := by
  change wtRecip ((3 : ℝ) : WithTop ℝ) = (3 : ℝ)⁻¹
  rfl

@[simp] theorem weight13_toRealTuple_zero : weight13.toRealTuple 0 = 1 := by
  simp [Weight.toRealTuple]

@[simp] theorem weight13_toRealTuple_one : weight13.toRealTuple 1 = 3 := by
  rw [Weight.toRealTuple, weight13_recip_one]
  norm_num

/-- Full closed-form characterization of `adm (1, 3)`:
`adm (1, 3) = {N : ℕ | 3 ≤ N} ∪ {3 k / 2 | k : ℕ, 2 ≤ k}`. -/
theorem mem_adm_weight13_iff {μ : ℝ} :
    μ ∈ adm weight13 ↔
      (∃ N : ℕ, 3 ≤ N ∧ μ = (N : ℝ)) ∨ (∃ k : ℕ, 2 ≤ k ∧ μ = 3 * (k : ℝ) / 2) := by
  constructor
  · intro hμ
    have h3μ : 3 ≤ μ := by
      simpa using last_le_of_mem_adm (by decide : 0 < 2) hμ
    rw [mem_adm_iff_exists] at hμ
    rcases hμ with ⟨_, _, c, b, hb1, hsum⟩
    rw [Fin.sum_univ_two, weight13_recip_zero, weight13_recip_one] at hsum
    have hμ_pos : 0 < μ := by linarith
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hbm_pos : 0 < (b : ℝ) * μ⁻¹ :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr hμ_pos)
    have h3lt : (3 * c 0 + c 1 : ℕ) < 3 := by
      have hr : (3 * (c 0 : ℝ) + (c 1 : ℝ)) < 3 := by linarith
      exact_mod_cast hr
    have hc0 : c 0 = 0 := by omega
    have hc1 : c 1 ≤ 2 := by omega
    rw [hc0] at hsum
    interval_cases hc1_val : c 1
    · left
      have hbm : (b : ℝ) * μ⁻¹ = 1 := by linarith
      have hb_eq : (b : ℝ) = 1 * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp hbm
      have hμb : μ = (b : ℝ) := by linarith
      have hb3 : 3 ≤ b := by exact_mod_cast (hμb ▸ h3μ)
      exact ⟨b, hb3, hμb⟩
    · right
      have hbm : (b : ℝ) * μ⁻¹ = 2 / 3 := by linarith
      have hμb : μ = 3 * (b : ℝ) / 2 := by
        have h1 : (b : ℝ) = 2 / 3 * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp hbm
        linarith
      have hb2 : 2 ≤ b := by
        have hr : (2 : ℝ) ≤ (b : ℝ) := by linarith
        exact_mod_cast hr
      exact ⟨b, hb2, hμb⟩
    · left
      have hbm : (b : ℝ) * μ⁻¹ = 1 / 3 := by linarith
      have hμb : μ = ((3 * b : ℕ) : ℝ) := by
        have h1 : (b : ℝ) = 1 / 3 * μ := (mul_inv_eq_iff_eq_mul₀ hμ_ne).mp hbm
        push_cast
        linarith
      exact ⟨3 * b, by omega, hμb⟩
  · rintro (⟨N, hN3, rfl⟩ | ⟨k, hk2, rfl⟩)
    · refine natCast_mem_adm_of_last_le (by decide : 0 < 2) weight13_isFinite ?_
      change weight13.toRealTuple 1 ≤ (N : ℝ)
      rw [weight13_toRealTuple_one]
      exact_mod_cast hN3
    · have hk1 : 1 ≤ k := by omega
      have hsum : (∑ i : Fin 2, ((![0, 1] : Fin 2 → ℕ) i : ℝ) * weight13.recip i) = (3 : ℝ)⁻¹ := by
        rw [Fin.sum_univ_two, weight13_recip_zero, weight13_recip_one]
        norm_num
      have hdiv : (k : ℝ) / (1 - ∑ i : Fin 2, ((![0, 1] : Fin 2 → ℕ) i : ℝ) * weight13.recip i) =
          3 * (k : ℝ) / 2 := by
        rw [hsum]
        ring
      rw [← hdiv]
      refine div_one_sub_mem_adm_of_last_le (by decide : 0 < 2) weight13_isFinite ![0, 1] hk1 ?_ ?_
      · rw [hsum]
        norm_num
      · rw [hdiv]
        change weight13.toRealTuple 1 ≤ 3 * (k : ℝ) / 2
        rw [weight13_toRealTuple_one]
        have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith

theorem three_mem_adm_weight13 : (3 : ℝ) ∈ adm weight13 :=
  mem_adm_weight13_iff.mpr (Or.inl ⟨3, le_rfl, rfl⟩)

theorem seven_halves_notMem_adm_weight13 : (7 / 2 : ℝ) ∉ adm weight13 := by
  rw [mem_adm_weight13_iff]
  rintro (⟨N, _, hN⟩ | ⟨k, _, hk⟩)
  · have h2 : (2 * N : ℕ) = 7 := by
      have hr : (2 : ℝ) * (N : ℝ) = 7 := by linarith
      exact_mod_cast hr
    omega
  · have h3 : (3 * k : ℕ) = 7 := by
      have hr : (3 : ℝ) * (k : ℝ) = 7 := by linarith
      exact_mod_cast hr
    omega

theorem four_mem_adm_weight13 : (4 : ℝ) ∈ adm weight13 :=
  mem_adm_weight13_iff.mpr (Or.inl ⟨4, by omega, rfl⟩)

theorem nine_halves_mem_adm_weight13 : (9 / 2 : ℝ) ∈ adm weight13 :=
  mem_adm_weight13_iff.mpr (Or.inr ⟨3, by omega, by ring⟩)

theorem five_mem_adm_weight13 : (5 : ℝ) ∈ adm weight13 :=
  mem_adm_weight13_iff.mpr (Or.inl ⟨5, by omega, rfl⟩)

theorem succ_weight13_three : succ weight13 3 = 4 := by
  refine succ_eq_of_mem_of_forall_le four_mem_adm_weight13 (by norm_num) fun ξ hξ hlt => ?_
  rcases mem_adm_weight13_iff.mp hξ with ⟨N, _, rfl⟩ | ⟨k, _, rfl⟩
  · have hN : 3 < N := by exact_mod_cast hlt
    exact_mod_cast (by omega : 4 ≤ N)
  · have hk : 2 < k := by
      by_contra hle
      have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast not_lt.mp hle
      linarith
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    linarith

/-- Non-integer rational successor: `succ_{(1, 3)}(4) = 9 / 2`. -/
theorem succ_weight13_four : succ weight13 4 = 9 / 2 := by
  refine succ_eq_of_mem_of_forall_le nine_halves_mem_adm_weight13 (by norm_num) fun ξ hξ hlt => ?_
  rcases mem_adm_weight13_iff.mp hξ with ⟨N, _, rfl⟩ | ⟨k, _, rfl⟩
  · have hN : 4 < N := by exact_mod_cast hlt
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 5 ≤ N)
    linarith
  · have hk : 3 ≤ k := by
      by_contra hlt3
      have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
      linarith
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

theorem succ_weight13_nine_halves : succ weight13 (9 / 2) = 5 := by
  refine succ_eq_of_mem_of_forall_le five_mem_adm_weight13 (by norm_num) fun ξ hξ hlt => ?_
  rcases mem_adm_weight13_iff.mp hξ with ⟨N, _, rfl⟩ | ⟨k, _, rfl⟩
  · have hN : 4 < N := by
      by_contra hle4
      have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (not_lt.mp hle4)
      linarith
    exact_mod_cast (by omega : 5 ≤ N)
  · have hk : 4 ≤ k := by
      by_contra hlt4
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
      linarith
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

theorem iterate_succ_weight13_chain :
    (succ weight13)^[1] 3 = 4 ∧
    (succ weight13)^[2] 3 = 9 / 2 ∧
    (succ weight13)^[3] 3 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [succ_weight13_three]
  · simp [Function.iterate_succ_apply', succ_weight13_three, succ_weight13_four]
  · simp [Function.iterate_succ_apply', succ_weight13_three, succ_weight13_four,
      succ_weight13_nine_halves]

/-- Constant-tail extensions `(1, 3, 4, 4)` and `(1, 3, 9/2, 9/2)` in `Γ_{4, 3}` satisfy strict
lexicographic inequality and recover `weight13` under `prefixWeight 2`. -/
theorem extendWeight_weight13_lex_and_prefix :
    let Λ₁ := extendWeight 4 weight13 four_mem_adm_weight13
    let Λ₂ := extendWeight 4 weight13 nine_halves_mem_adm_weight13
    Λ₁.InGammaNV 3 ∧ Λ₂.InGammaNV 3 ∧ Λ₁.IsFinite ∧ Λ₂.IsFinite ∧
      prefixWeight 2 Λ₁ = weight13 ∧ Λ₁ < Λ₂ := by
  dsimp only
  refine ⟨extendWeight_inGammaNV _ _, extendWeight_inGammaNV _ _,
    extendWeight_isFinite _ _, extendWeight_isFinite _ _,
    prefixWeight_extendWeight _ _ (by decide), ?_⟩
  rw [extendWeight_lt_extendWeight_iff _ _ _ (by decide)]
  norm_num

/-! ## 3. Boundary and junk-value checks -/

/-- Empty prefix `v = 0`: `succ` maps `0 ↦ 1` and `1 ↦ 2`. -/
theorem succ_weight0_values :
    succ (⊥ : Weight 0) 0 = 1 ∧ succ (⊥ : Weight 0) 1 = 2 := by
  refine ⟨?_, ?_⟩
  · refine succ_eq_of_mem_of_forall_le ?_ zero_lt_one fun ξ hξ _ => one_le_of_mem_adm hξ
    rw [adm_zero]
    exact ⟨1, le_rfl, by norm_num⟩
  · refine succ_eq_of_mem_of_forall_le ?_ (by norm_num) fun ξ hξ hlt => ?_
    · rw [adm_zero]
      exact ⟨2, by omega, by norm_num⟩
    · rw [adm_zero] at hξ
      rcases hξ with ⟨N, _, rfl⟩
      have hN : 1 < N := by exact_mod_cast hlt
      exact_mod_cast (by omega : 2 ≤ N)

/-- Partially infinite weight `(1, ∞) ∈ Γ_2`: `adm = ∅` and `succ = 0`. -/
noncomputable def weight1Top : Weight 2 where
  val := fun k => if k.val = 0 then 1 else ⊤
  one_le i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · right
      refine ⟨![1, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · left; rfl

theorem adm_and_succ_weight1Top :
    ¬ weight1Top.IsFinite ∧ adm weight1Top = ∅ ∧ succ weight1Top 3 = 0 ∧
      (0 : ℝ) ∉ adm weight1Top := by
  have hnf : ¬ weight1Top.IsFinite := fun h => h 1 rfl
  exact ⟨hnf, adm_of_not_isFinite hnf, succ_of_not_isFinite hnf 3, zero_notMem_adm weight1Top⟩

/-- Out-of-`adm` inputs on finite `weight13`: `succ` still returns the least admissible entry
strictly above `μ`. -/
theorem succ_weight13_nonMem_inputs :
    succ weight13 0 = 3 ∧ succ weight13 (7 / 2) = 4 := by
  refine ⟨?_, ?_⟩
  · refine succ_eq_of_mem_of_forall_le three_mem_adm_weight13 (by norm_num) fun ξ hξ _ => ?_
    simpa using last_le_of_mem_adm (by decide : 0 < 2) hξ
  · refine succ_eq_of_mem_of_forall_le four_mem_adm_weight13 (by norm_num) fun ξ hξ hlt => ?_
    rcases mem_adm_weight13_iff.mp hξ with ⟨N, _, rfl⟩ | ⟨k, _, rfl⟩
    · have hN : 3 < N := by
        by_contra hle3
        have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast not_lt.mp hle3
        linarith
      exact_mod_cast (by omega : 4 ≤ N)
    · have hk : 3 ≤ k := by
        by_contra hlt3
        have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
        linarith
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith

end Catlin.Sanity.W4b

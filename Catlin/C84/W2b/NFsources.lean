import Mathlib
import Catlin.C84.W2b.NF
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W1b.Thm37

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem weightTuple_le_of_succ {v : ℕ} {A B : WeightTuple (v + 1)} {A' B' : WeightTuple v}
    (hA : ∀ i : Fin v, A'.get i = A.get ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    (hB : ∀ i : Fin v, B'.get i = B.get ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    (hle : A ≤ B) : A' ≤ B' := by
  rw [WeightTuple.le_iff] at hle ⊢
  rcases hle with hlt | heq
  · rw [WeightTuple.lt_iff] at hlt
    obtain ⟨k, hk_eq, hk_lt⟩ := hlt
    by_cases hkv : k.val < v
    · left
      rw [WeightTuple.lt_iff]
      refine ⟨⟨k.val, hkv⟩, fun j hj => ?_, ?_⟩
      · rw [hA j, hB j]
        exact hk_eq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.mk_lt_mk.mpr hj)
      · rw [hA ⟨k.val, hkv⟩, hB ⟨k.val, hkv⟩]
        exact hk_lt
    · right
      have hvk : v ≤ k.val := Nat.le_of_not_lt hkv
      ext i
      rw [hA i, hB i]
      exact hk_eq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt hvk))
  · right
    ext i
    rw [hA i, hB i, heq]

private theorem exists_isLocalDefining_of_smoothNear {n : ℕ} {ρ : Cn n → ℝ}
    (hsm : SmoothNear ρ 0) (hd : fderiv ℝ ρ 0 ≠ 0) :
    ∃ U : Set (Cn n), (0 : Cn n) ∈ U ∧ IsLocalDefining U ρ := by
  obtain ⟨U₀, hU₀_open, h0U₀, hρ_smooth⟩ := hsm
  have hcontAt : ContinuousAt (fderiv ℝ ρ) 0 :=
    (hρ_smooth.continuousOn_fderiv_of_isOpen hU₀_open (by simp)).continuousAt
      (hU₀_open.mem_nhds h0U₀)
  have hnhds : (U₀ ∩ {z : Cn n | fderiv ℝ ρ z ≠ 0}) ∈ nhds (0 : Cn n) :=
    Filter.inter_mem (hU₀_open.mem_nhds h0U₀)
      (hcontAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hd))
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hnhds
  exact ⟨U, h0U, hU_open, hρ_smooth.mono fun z hz => (hU_sub hz).1,
    fun z hz => (hU_sub hz).2⟩

/-- [c84:aux:W2-NF-sources] Sufficient conditions for `NF(ρ; λ_1, …, λ_v)` at `0 ∈ ℂⁿ`:
`(a)` `ℳ^v(0) ≤ (λ_1, …, λ_v)` lexicographically; `(b)` existence of a boundary system `ℬ_v`
(`v ≤ n - 1`) for `ρ` at `0` with `𝒞^v(ℬ_v) = (λ_1, …, λ_v)`; `(c)` `leviRank ρ 0 = p` (`p + 1 ≤ n`)
for `(1, 2, …, 2)`. -/
theorem NFsources {n : ℕ} {ρ : Cn n → ℝ}
    (hsm : SmoothNear ρ 0) (h0 : ρ 0 = 0) (hd : fderiv ℝ ρ 0 ≠ 0) :
    (∀ {v : ℕ} (_ : 1 ≤ v) (_ : v ≤ n) {π : WeightTuple v},
      (∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple v = π) →
      multitypePrefix v ρ 0 ≤ π →
      NF ρ π) ∧
    (∀ {p v : ℕ} (_ : v < n) {π : WeightTuple v} {U : Set (Cn n)}
        (B : BoundarySystem n U 0 p v),
      (∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple v = π) →
      B.r1 = ρ →
      commutatorMultitypeV B = π →
      NF ρ π) ∧
    (∀ {p : ℕ}, leviRank ρ 0 = p → p + 1 ≤ n →
      NF ρ (basePrefixTuple p)) := by
  -- Step 1: Every distinguished weight Λbar for ρ at 0 satisfies Λbar ≤ multitype ρ 0.
  have step1 : ∀ Λbar ∈ Distinguished ρ 0, Λbar ≤ multitype ρ 0 := by
    obtain ⟨M, hLUB, -, -, -⟩ := multitypeExists (Distinguished.nonempty hsm h0)
    exact fun _ hΛ => le_multitype ⟨M, hLUB⟩ hΛ
  -- Step 2: Truncating Λbar ≤ multitype ρ 0 to length v gives Λbar^v ≤ M^v(0) ≤ π,
  -- contradicting π < Λbar^v when Λbar has head π_{<m} and Λbar_m > π_m; hence (a) holds.
  have step2 :
      ∀ {v : ℕ} (_ : 1 ≤ v) (_ : v ≤ n) {π : WeightTuple v},
        (∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple v = π) →
        multitypePrefix v ρ 0 ≤ π →
        NF ρ π := by
    intro v _ _ π _ hle
    exact NF.of_multitypePrefix_le step1 hle
  -- Step 3: Theorem 3.7 gives M^{v+1}(0) ≤ C^{v+1}(B); truncating to v entries gives
  -- M^v(0) ≤ C^v(B) = π, so (a) yields NF ρ π.
  have step3 :
      ∀ {p v : ℕ} (_ : v < n) {π : WeightTuple v} {U : Set (Cn n)}
          (B : BoundarySystem n U 0 p v),
        (∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple v = π) →
        B.r1 = ρ →
        commutatorMultitypeV B = π →
        NF ρ π := by
    intro p v hvn π U B hfin hr1 hcm
    have h1v : 1 ≤ v := by
      have := B.hpv
      omega
    have h37 : multitypePrefix (v + 1) B.r1 0 ≤ commutatorMultitypeSucc B := thm37 B hvn
    have htrunc : multitypePrefix v B.r1 0 ≤ commutatorMultitypeV B :=
      weightTuple_le_of_succ (fun _ => rfl)
        (fun i => (commutatorMultitypeSucc_get_of_lt B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt).symm)
        h37
    rw [hr1, hcm] at htrunc
    exact step2 h1v (Nat.le_of_lt hvn) hfin htrunc
  -- Step 4: Low-entry multitype formula gives M^{p+1}(0) = (1, 2, …, 2); apply (a) with v = p + 1.
  have step4 :
      ∀ {p : ℕ}, leviRank ρ 0 = p → p + 1 ≤ n →
        NF ρ (basePrefixTuple p) := by
    intro p hp_eq hp_le
    obtain ⟨U, h0U, hr₁⟩ := exists_isLocalDefining_of_smoothNear hsm hd
    have hlow := (multitypeLowEntries hr₁ h0U h0).2.2
    have hbase : HasBaseWeights p (multitype ρ 0) :=
      ⟨hlow.1, fun j hj1 hjp => hlow.2.1 j hj1 (hp_eq.symm ▸ hjp)⟩
    have hM_eq : multitypePrefix (p + 1) ρ 0 = basePrefixTuple p :=
      basePrefixTuple_eq_prefixTuple hp_le hbase
    have hfin : ∃ Λ : Weight n, Λ.IsFinite ∧ Λ.prefixTuple (p + 1) = basePrefixTuple p :=
      ⟨oneTwoWeight n, oneTwoWeight_isFinite n, oneTwoWeight_prefixTuple hp_le⟩
    exact step2 (Nat.le_add_left 1 p) hp_le hfin (le_of_eq hM_eq)
  exact ⟨step2, step3, step4⟩

end Catlin.C84.W2

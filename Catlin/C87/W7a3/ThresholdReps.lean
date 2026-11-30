import Catlin.C87.W7a1.ApproxBoundarySystem

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-thresholds] Representation `t = 1 - ∑_{j=2}^v m_j / λ_j` (`m_j ∈ ℕ`, `t ≤ 1`) for the reciprocal thresholds `1 / λ_i` (`i ∈ {1, p+2, …, v}`) and `1 / λ_k - 1 / λ_i` (`1 ≤ k ≤ v`, `2 ≤ i ≤ v`) of an approximate boundary system. -/
theorem thresholdReps {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (sys : ApproxBoundarySystem S B p v) :
    (∀ (i : Fin n) (hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)),
      let t : ℝ := 1 / (sys.Λ[i.val]'(by rw [sys.cl_i_len]; have := sys.one_le_v; omega))
      (∃ m : ℕ → ℕ, t = 1 - ∑ j ∈ Finset.Ico 1 sys.Λ.length, (m j : ℝ) / sys.Λ.getD j 0) ∧
      t ≤ 1) ∧
    (∀ (k i : Fin n) (hk : k.val < v), 1 ≤ i.val → (hiv : i.val < v) →
      let t : ℝ :=
        1 / (sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hk)) -
          1 / (sys.Λ[i.val]'(by rw [sys.cl_i_len]; exact hiv))
      (∃ m : ℕ → ℕ, t = 1 - ∑ j ∈ Finset.Ico 1 sys.Λ.length, (m j : ℝ) / sys.Λ.getD j 0) ∧
      t ≤ 1) := by
  -- Step 1: For every 1 ≤ k ≤ v (0-based k.val < v), 1 / λ_k has the form 1 - ∑_{j=2}^v s_j / λ_j
  have hrep : ∀ (k : Fin n) (hk : k.val < v),
      ∃ s : ℕ → ℕ,
        1 / (sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hk)) =
          1 - ∑ j ∈ Finset.Ico 1 sys.Λ.length, (s j : ℝ) / sys.Λ.getD j 0 := by
    intro k hk
    have hk_len : k.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hk
    by_cases hk0 : k.val = 0
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : sys.Λ[k.val]'hk_len = 1 := by
        have h0' := sys.lam_first_eq_one
        simpa [hk0] using h0'
      simp [h0]
    · by_cases hkp : k.val ≤ p
      · refine ⟨fun j => if j = k.val then 1 else 0, ?_⟩
        have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
        have hk2 : sys.Λ[k.val]'hk_len = 2 := sys.cl_i_two k.val hk_len hk1 hkp
        have hk_mem : k.val ∈ Finset.Ico 1 sys.Λ.length := Finset.mem_Ico.mpr ⟨hk1, hk_len⟩
        have hsum :
            (∑ j ∈ Finset.Ico 1 sys.Λ.length,
              ((if j = k.val then 1 else 0 : ℕ) : ℝ) / sys.Λ.getD j 0) =
              1 / sys.Λ.getD k.val 0 := by
          rw [Finset.sum_eq_single k.val]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact absurd hk_mem hnot
        have hget : sys.Λ.getD k.val 0 = 2 := by simp [hk_len, hk2]
        rw [hsum, hget, hk2]
        norm_num
      · have hp1k : p + 1 ≤ k.val := by omega
        obtain ⟨hcnt, hgamma⟩ := sys.cl_xi_gamma k hp1k hk
        let s : ℕ → ℕ := fun j =>
          if hj : p + 1 ≤ j ∧ j ≤ k.val then
            (sys.w k).countIdx ⟨j, Nat.lt_of_le_of_lt hj.2 (Nat.lt_of_lt_of_le hk sys.hvn)⟩ -
              (if j = k.val then 1 else 0)
          else 0
        refine ⟨s, ?_⟩
        let f : ℕ → ℝ := fun j =>
          if hj : p + 1 ≤ j ∧ j ≤ k.val then
            ((sys.w k).countIdx ⟨j, Nat.lt_of_le_of_lt hj.2 (Nat.lt_of_lt_of_le hk sys.hvn)⟩ : ℝ) /
              sys.Λ.getD j 0
          else 0
        have hpoint : ∀ j ∈ Finset.Ico 1 sys.Λ.length,
            (s j : ℝ) / sys.Λ.getD j 0 =
              f j - (if j = k.val then 1 / sys.Λ.getD k.val 0 else 0) := by
          intro j _
          by_cases hj : p + 1 ≤ j ∧ j ≤ k.val
          · by_cases hjk : j = k.val
            · subst hjk
              have hfin :
                  (⟨k.val, Nat.lt_of_le_of_lt hj.2 (Nat.lt_of_lt_of_le hk sys.hvn)⟩ : Fin n) = k :=
                Fin.eta k _
              simp only [s, f, hj, and_self, ↓reduceDIte, ↓reduceIte, hfin, Nat.cast_sub hcnt,
                Nat.cast_one, sub_div]
            · simp only [s, f, hj, and_self, ↓reduceDIte, hjk, ↓reduceIte, Nat.sub_zero, sub_zero]
          · have hjk : j ≠ k.val := fun heq => hj ⟨heq ▸ hp1k, heq ▸ le_rfl⟩
            simp only [s, f, hj, ↓reduceDIte, hjk, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero]
        have hsum_Ico_f :
            (∑ j ∈ Finset.Ico 1 sys.Λ.length, f j) = ∑ j ∈ Finset.Icc (p + 1) k.val, f j := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            rw [Finset.mem_Icc] at hj
            rw [Finset.mem_Ico]
            exact ⟨by omega, by rw [sys.cl_i_len]; omega⟩
          · intro j _ hj
            rw [Finset.mem_Icc] at hj
            simp only [f, hj, ↓reduceDIte]
        have hsum_range_f :
            (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.Icc (p + 1) k.val, f j := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            rw [Finset.mem_Icc] at hj
            rw [Finset.mem_range]
            have := sys.hvn
            omega
          · intro j _ hj
            rw [Finset.mem_Icc] at hj
            simp only [f, hj, ↓reduceDIte]
        have hgamma_eq : (∑ j ∈ Finset.range n, f j) = 1 := by
          rw [← Fin.sum_univ_eq_sum_range f n, ← hgamma]
          refine Finset.sum_congr rfl fun μ _ => ?_
          by_cases hcond : p + 1 ≤ μ.val ∧ μ.val ≤ k.val
          · have hcond_fin : p + 1 ≤ μ.val ∧ μ ≤ k := ⟨hcond.1, Fin.le_def.mpr hcond.2⟩
            have hfin :
                (⟨μ.val, Nat.lt_of_le_of_lt hcond.2 (Nat.lt_of_lt_of_le hk sys.hvn)⟩ : Fin n) = μ :=
              Fin.eta μ _
            simp only [f, hcond, hcond_fin, and_self, ↓reduceDIte, ↓reduceIte, hfin]
          · have hnot : ¬ (p + 1 ≤ μ.val ∧ μ ≤ k) := fun ⟨h1, h2⟩ => hcond ⟨h1, Fin.le_def.mp h2⟩
            simp only [f, hcond, hnot, ↓reduceDIte, ↓reduceIte]
        have hsum_f : (∑ j ∈ Finset.Ico 1 sys.Λ.length, f j) = 1 := by
          rw [hsum_Ico_f, ← hsum_range_f, hgamma_eq]
        have hk_mem : k.val ∈ Finset.Ico 1 sys.Λ.length :=
          Finset.mem_Ico.mpr ⟨by omega, hk_len⟩
        have hsum_single :
            (∑ j ∈ Finset.Ico 1 sys.Λ.length,
              (if j = k.val then 1 / sys.Λ.getD k.val 0 else 0)) =
              1 / (sys.Λ[k.val]'hk_len) := by
          rw [Finset.sum_eq_single k.val]
          · simp [hk_len]
          · intro j _ hj; simp [hj]
          · intro hnot; exact absurd hk_mem hnot
        have hsum_s :
            (∑ j ∈ Finset.Ico 1 sys.Λ.length, (s j : ℝ) / sys.Λ.getD j 0) =
              1 - 1 / (sys.Λ[k.val]'hk_len) := by
          rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, hsum_f, hsum_single]
        linarith
  -- Any value of the form 1 - ∑_{j=2}^v m_j / λ_j with m_j ∈ ℕ satisfies ≤ 1
  have hle : ∀ m : ℕ → ℕ,
      1 - ∑ j ∈ Finset.Ico 1 sys.Λ.length, (m j : ℝ) / sys.Λ.getD j 0 ≤ 1 := by
    intro m
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.Ico 1 sys.Λ.length, (m j : ℝ) / sys.Λ.getD j 0 := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hj_lt : j < sys.Λ.length := (Finset.mem_Ico.mp hj).2
      have hpos : 0 < sys.Λ.getD j 0 := by
        simpa [hj_lt] using entry_pos_of_mem_GammaPrime sys.cl_i_mem j hj_lt
      exact div_nonneg (Nat.cast_nonneg _) hpos.le
    linarith
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp only
    have hi_lt : i.val < v := by
      have := sys.one_le_v
      omega
    obtain ⟨m, hm⟩ := hrep i hi_lt
    exact ⟨⟨m, hm⟩, hm ▸ hle m⟩
  · intro k i hk hi1 hiv
    dsimp only
    obtain ⟨s, hs⟩ := hrep k hk
    have hm :
        1 / (sys.Λ[k.val]'(by rw [sys.cl_i_len]; exact hk)) -
          1 / (sys.Λ[i.val]'(by rw [sys.cl_i_len]; exact hiv)) =
        1 - ∑ j ∈ Finset.Ico 1 sys.Λ.length,
          ((s j + if j = i.val then 1 else 0 : ℕ) : ℝ) / sys.Λ.getD j 0 := by
      have hi_len : i.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hiv
      have hi_mem : i.val ∈ Finset.Ico 1 sys.Λ.length := Finset.mem_Ico.mpr ⟨hi1, hi_len⟩
      have hsplit :
          (∑ j ∈ Finset.Ico 1 sys.Λ.length,
            ((s j + if j = i.val then 1 else 0 : ℕ) : ℝ) / sys.Λ.getD j 0) =
          (∑ j ∈ Finset.Ico 1 sys.Λ.length, (s j : ℝ) / sys.Λ.getD j 0) +
            ∑ j ∈ Finset.Ico 1 sys.Λ.length,
              ((if j = i.val then 1 else 0 : ℕ) : ℝ) / sys.Λ.getD j 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [add_div]
      have hsingle :
          (∑ j ∈ Finset.Ico 1 sys.Λ.length,
            ((if j = i.val then 1 else 0 : ℕ) : ℝ) / sys.Λ.getD j 0) =
            1 / (sys.Λ[i.val]'hi_len) := by
        rw [Finset.sum_eq_single i.val]
        · simp [hi_len]
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd hi_mem hnot
      rw [hsplit, hsingle, hs]
      ring
    exact ⟨⟨fun j => s j + if j = i.val then 1 else 0, hm⟩, hm ▸ hle _⟩

end Catlin.C87

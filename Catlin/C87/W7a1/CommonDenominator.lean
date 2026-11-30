import Catlin.C87.W7a1.GammaPrime
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

namespace Catlin.C87

/-- [c87:aux:W7a-common-denominator] Every sequence `Λ = (τ_1, …, τ_m) ∈ Γ'(T)` admits integers
`P` and `m_2, …, m_m` with `1 ≤ P ≤ T^(m - 1)` and `1 / τ_i = m_i / P` for `2 ≤ i ≤ m`. -/
theorem commonDenominator {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) :
    ∃ (P : ℤ) (m : ℕ → ℤ),
      1 ≤ P ∧
      P ≤ (T : ℤ) ^ (Λ.length - 1) ∧
      ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i →
        1 / (Λ[i]'hi) = (m i : ℝ) / (P : ℝ) := by
  classical
  let d : ℕ := Λ.length - 1
  have hd : d + 1 = Λ.length := by
    have := hΛ.1
    omega
  have hadm : ∀ k : Fin d, ∃ a : ℕ → ℕ, HasAdmArray Λ (k.val + 1) a := fun k =>
    hΛ.2.2.2.2.2 (k.val + 1) (by omega) (by omega)
  let aFn : Fin d → ℕ → ℕ := fun k => Classical.choose (hadm k)
  have haFn : ∀ k : Fin d, HasAdmArray Λ (k.val + 1) (aFn k) :=
    fun k => Classical.choose_spec (hadm k)
  let B : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun k i => if i ≤ k then (aFn k (i.val + 1) : ℤ) else 0
  let x : Fin d → ℝ := fun i => 1 / (Λ[i.val + 1]'(by omega))
  -- Step 1: B x = 1 from the admissibility arrays in Γ'(T)
  have step1 : ∀ k : Fin d, ∑ i : Fin d, (B k i : ℝ) * x i = 1 := by
    intro k
    have hsum : (∑ j ∈ Finset.Icc 1 (k.val + 1), (aFn k j : ℝ) / Λ.getD j 0) = 1 :=
      (haFn k).2
    rw [← hsum]
    have hB : ∑ i : Fin d, (B k i : ℝ) * x i =
        ∑ i ∈ Finset.univ.filter (· ≤ k), (aFn k (i.val + 1) : ℝ) / Λ.getD (i.val + 1) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [B, x, Matrix.of_apply]
      split_ifs with hik
      · have hi_lt : i.val + 1 < Λ.length := by omega
        simp [hi_lt, div_eq_mul_inv]
      · simp
    rw [hB]
    refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_succ hi⟩
    · intro i₁ _ i₂ _ heq
      ext
      omega
    · intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      refine ⟨⟨j - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.le_def.mpr (by simp; omega)
    · intro i _
      rfl
  -- Step 2: B is lower triangular with 1 ≤ B k k ≤ T, so P := det B satisfies 1 ≤ P ≤ T^(m - 1)
  have step2 : 1 ≤ B.det ∧ B.det ≤ (T : ℤ) ^ d := by
    have hB_lt : B.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      dsimp only [B, Matrix.of_apply]
      simp only [ite_eq_right_iff]
      intro hji
      exfalso
      have hji' : j.val ≤ i.val := Fin.le_def.mp hji
      omega
    have hdet : B.det = ∏ k : Fin d, B k k :=
      Catlin.Cited.detLeibniz_lowerTriangular hB_lt
    have hdiag : ∀ k : Fin d, 1 ≤ aFn k (k.val + 1) ∧ aFn k (k.val + 1) ≤ T := by
      intro k
      have hk_lt : k.val + 1 < Λ.length := by omega
      refine ⟨(haFn k).1, ?_⟩
      have hnonneg : ∀ j ∈ Finset.Icc 1 (k.val + 1), 0 ≤ (aFn k j : ℝ) / Λ.getD j 0 := by
        intro j hj
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        have hj_lt : j < Λ.length := by omega
        have h2 := (hΛ.2.2.2.1 j hj_lt hj1).1
        have hget : Λ.getD j 0 = Λ[j]'hj_lt := by simp [hj_lt]
        exact div_nonneg (Nat.cast_nonneg _) (by rw [hget]; linarith)
      have hsingle : (aFn k (k.val + 1) : ℝ) / Λ.getD (k.val + 1) 0 ≤ 1 := by
        rw [← (haFn k).2]
        exact Finset.single_le_sum hnonneg (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hget : Λ.getD (k.val + 1) 0 = Λ[k.val + 1]'hk_lt := by simp [hk_lt]
      have hbounds := hΛ.2.2.2.1 (k.val + 1) hk_lt (by omega)
      have hpos : 0 < Λ.getD (k.val + 1) 0 := by rw [hget]; linarith
      have hle_R : (aFn k (k.val + 1) : ℝ) ≤ (T : ℝ) := by
        have hle1 : (aFn k (k.val + 1) : ℝ) ≤ Λ.getD (k.val + 1) 0 := (div_le_one hpos).mp hsingle
        rw [hget] at hle1
        exact hle1.trans hbounds.2
      exact_mod_cast hle_R
    have hprod_eq : B.det = ((∏ k : Fin d, aFn k (k.val + 1) : ℕ) : ℤ) := by
      rw [hdet, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [B]
    rw [hprod_eq]
    have h1 : 1 ≤ ∏ k : Fin d, aFn k (k.val + 1) :=
      Finset.one_le_prod fun k _ => (hdiag k).1
    have h2 : ∏ k : Fin d, aFn k (k.val + 1) ≤ T ^ d := by
      calc
        ∏ k : Fin d, aFn k (k.val + 1) ≤ ∏ _k : Fin d, T :=
          Finset.prod_le_prod fun k _ => (hdiag k).2
        _ = T ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Step 3: adj(B) * B = (det B) • 1 gives (det B) * x = adj(B) * 1 ∈ ℤ^d
  have step3 : ∀ i : Fin d, x i = ((∑ k : Fin d, B.adjugate i k : ℤ) : ℝ) / (B.det : ℝ) := by
    intro i
    have hdet_ne : B.det ≠ 0 := by linarith [step2.1]
    exact Catlin.Cited.detLeibniz_intCast_eq_adjugate_sum_div_det B hdet_ne step1 i
  refine ⟨B.det, fun i => if h : 1 ≤ i ∧ i < Λ.length then
      ∑ k : Fin d, B.adjugate ⟨i - 1, by omega⟩ k else 0,
    step2.1, step2.2, ?_⟩
  intro i hi h1
  have hidx : i - 1 < d := by omega
  have hval : (⟨i - 1, hidx⟩ : Fin d).val + 1 = i := by simp; omega
  have hres := step3 ⟨i - 1, hidx⟩
  have hx : x ⟨i - 1, hidx⟩ = 1 / (Λ[i]'hi) := by
    dsimp only [x]
    simp_rw [hval]
  rw [← hx, hres]
  simp [h1, hi]

end Catlin.C87

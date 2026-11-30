import Catlin.C87.W7a1.GammaPrime
import Catlin.C87.W7a1.CommonDenominator

set_option autoImplicit false

namespace Catlin.C87

/-- [c87:aux:W7a-reciprocal-gap] For `Λ_v ∈ Γ'(T)` and `ν ∈ ℕ^n` with `ν_1 = 0`, `a(ν) < 1`,
`1 ≤ b(ν) ≤ T`, and `λ = b(ν) / (1 - a(ν))`, any integer `1 ≤ M ≤ T` with `λ ≠ M` satisfies
`|1 / M - 1 / λ| ≥ T^(-(v + 1))`. -/
theorem reciprocalGap {n q T : ℕ} (hn : 0 < n)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T)
    {ν : Fin n → ℕ} (hν0 : ν ⟨0, hn⟩ = 0) (ha : headWt Λ ν < 1)
    (hb1 : 1 ≤ tailAbs Λ.length ν) (hbT : tailAbs Λ.length ν ≤ T)
    {M : ℕ} (hM1 : 1 ≤ M) (hMT : M ≤ T)
    (hne : (tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν) ≠ (M : ℝ)) :
    ((T : ℝ) ^ (Λ.length + 1))⁻¹ ≤
      |1 / (M : ℝ) - 1 / ((tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν))| := by
  obtain ⟨P, m, hP1, hPT, hm⟩ := commonDenominator hΛ
  let b : ℕ := tailAbs Λ.length ν
  let S : ℤ := ∑ i : Fin n, if 1 ≤ i.val ∧ i.val < Λ.length then (ν i : ℤ) * m i.val else 0
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    linarith [show (1 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP1]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    linarith [show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast (hM1.trans hMT)]
  have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  -- Step 1: a(ν) = S / P and 1 / λ = (P - S) / (P * b)
  have step1 : headWt Λ ν = (S : ℝ) / (P : ℝ) ∧
      1 / ((b : ℝ) / (1 - headWt Λ ν)) = ((P - S : ℤ) : ℝ) / ((P : ℝ) * (b : ℝ)) := by
    have hhead : headWt Λ ν = (S : ℝ) / (P : ℝ) := by
      unfold headWt
      dsimp only [S]
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < Λ.length
      · by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
          subst hi_eq
          simp [hν0]
        · have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
          simp only [hi, ↓reduceDIte, hi1, and_self, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
          rw [div_eq_mul_one_div, hm i.val hi hi1]
          ring
      · simp [hi]
    refine ⟨hhead, ?_⟩
    rw [one_div_div, hhead]
    push_cast
    field_simp
  -- Step 2: 1 / M - 1 / λ = N / (M * P * b) with N ≠ 0, giving |1 / M - 1 / λ| ≥ T^(-(v + 1))
  let N : ℤ := P * (b : ℤ) - (M : ℤ) * (P - S)
  have step2 : 1 / (M : ℝ) - 1 / ((b : ℝ) / (1 - headWt Λ ν)) =
        (N : ℝ) / ((M : ℝ) * (P : ℝ) * (b : ℝ)) ∧
      N ≠ 0 ∧
      ((T : ℝ) ^ (Λ.length + 1))⁻¹ ≤
        |1 / (M : ℝ) - 1 / ((b : ℝ) / (1 - headWt Λ ν))| := by
    have hdiff : 1 / (M : ℝ) - 1 / ((b : ℝ) / (1 - headWt Λ ν)) =
        (N : ℝ) / ((M : ℝ) * (P : ℝ) * (b : ℝ)) := by
      rw [step1.2]
      dsimp only [N]
      push_cast
      field_simp
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hzero : 1 / (M : ℝ) - 1 / ((b : ℝ) / (1 - headWt Λ ν)) = 0 := by
        rw [hdiff, hN0]
        simp
      have heq_inv : 1 / (M : ℝ) = 1 / ((b : ℝ) / (1 - headWt Λ ν)) := sub_eq_zero.mp hzero
      have h1a_ne : 1 - headWt Λ ν ≠ 0 := (sub_pos.mpr ha).ne'
      have hlam_eq : (b : ℝ) / (1 - headWt Λ ν) = (M : ℝ) := by
        have hlam_ne : (b : ℝ) / (1 - headWt Λ ν) ≠ 0 := div_ne_zero hb_ne h1a_ne
        field_simp [hM_ne, hlam_ne] at heq_inv
        exact (div_eq_iff h1a_ne).mpr heq_inv
      exact hne hlam_eq
    refine ⟨hdiff, hN_ne, ?_⟩
    have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
      rw [← Int.cast_abs]
      exact_mod_cast h1
    have hden_pos : 0 < (M : ℝ) * (P : ℝ) * (b : ℝ) :=
      mul_pos (mul_pos hM_pos hP_pos) hb_pos
    have hden_le : (M : ℝ) * (P : ℝ) * (b : ℝ) ≤ (T : ℝ) ^ (Λ.length + 1) := by
      have hM_le : (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMT
      have hP_le : (P : ℝ) ≤ (T : ℝ) ^ (Λ.length - 1) := by exact_mod_cast hPT
      have hb_le : (b : ℝ) ≤ (T : ℝ) := by exact_mod_cast hbT
      have hmul : (M : ℝ) * (P : ℝ) * (b : ℝ) ≤
          (T : ℝ) * (T : ℝ) ^ (Λ.length - 1) * (T : ℝ) := by
        refine mul_le_mul (mul_le_mul hM_le hP_le hP_pos.le hT_pos.le) hb_le hb_pos.le ?_
        exact mul_nonneg hT_pos.le (pow_nonneg hT_pos.le _)
      have hexp : (T : ℝ) * (T : ℝ) ^ (Λ.length - 1) * (T : ℝ) = (T : ℝ) ^ (Λ.length + 1) := by
        have hlen : 1 ≤ Λ.length := hΛ.1
        calc
          (T : ℝ) * (T : ℝ) ^ (Λ.length - 1) * (T : ℝ)
              = (T : ℝ) ^ (Λ.length - 1 + 1 + 1) := by ring
          _ = (T : ℝ) ^ (Λ.length + 1) := by congr 1; omega
      exact hmul.trans_eq hexp
    calc
      ((T : ℝ) ^ (Λ.length + 1))⁻¹
          = 1 / (T : ℝ) ^ (Λ.length + 1) := (one_div _).symm
      _ ≤ 1 / ((M : ℝ) * (P : ℝ) * (b : ℝ)) :=
          one_div_le_one_div_of_le hden_pos hden_le
      _ ≤ |(N : ℝ)| / ((M : ℝ) * (P : ℝ) * (b : ℝ)) :=
          div_le_div_of_nonneg_right hN_abs hden_pos.le
      _ = |(N : ℝ) / ((M : ℝ) * (P : ℝ) * (b : ℝ))| := by
          rw [abs_div, abs_of_pos hden_pos]
      _ = |1 / (M : ℝ) - 1 / ((b : ℝ) / (1 - headWt Λ ν))| := by
          rw [hdiff]
  exact step2.2.2

end Catlin.C87

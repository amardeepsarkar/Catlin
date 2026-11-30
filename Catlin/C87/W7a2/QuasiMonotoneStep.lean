import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.Prop53

set_option autoImplicit false

open Catlin

namespace Catlin.C87

private theorem getLastD_eq_getElem {α : Type*} (l : _root_.List α) (d : α) (hl : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t' ih => simpa using ih b (by simp)

/-- [c87:aux:W7a-quasi-monotone-step] Preservation of coordinate-scale quasi-monotonicity under `M̃_i = M_i N_i` with factor `C_ord m_T⁻¹` (Catlin 1987, §5, Erratum 4.5). -/
theorem quasiMonotoneStep {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {i₀ : Fin H.candCount} {hi_succ : i₀.val + 1 < H.candCount}
    (hi₀ : IsLeast
      {i : Fin H.candCount |
        ∃ hi : i.val + 1 < H.candCount,
          ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1} i₀)
    {M : Fin n → ℝ} (hM_pos : ∀ j : Fin n, 0 < M j)
    (hM_b : ∀ j : Fin n, v - 1 ≤ j.val →
      M j = M ⟨v - 1, by have := H.one_le_v; have := H.v_lt_n; omega⟩)
    {C_ord : ℝ} (hM_c : ∀ i j : Fin n, i ≤ j → M i ≤ C_ord * M j)
    (hM_le : ∀ j : Fin n, M j ≤ 1)
    {γ : ℝ}
    (hγ : γ ∈ Set.Icc
      (S.delta (H.Λ ++ [H.candLam i₀]))
      (S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]))) :
    let N : Fin n → ℝ := fun i =>
      if hi : i.val < v then
        Real.rpow γ (1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi)))
      else H.DReal γ
    let Mtilde : Fin n → ℝ := fun i => M i * N i
    (∀ j : Fin n, v ≤ j.val → Mtilde j = Mtilde ⟨v, H.v_lt_n⟩) ∧
    (∀ j : Fin n, Mtilde j ≤ 1) ∧
    (∀ i j : Fin n, i ≤ j → Mtilde i ≤ C_ord * H.mT⁻¹ * Mtilde j) := by
  extract_lets N Mtilde
  obtain ⟨i₀', hi_succ', hi₀', hstep1, hstep2, _, _, _, _, hσ_bounds, _, _⟩ :=
    Prop53 H hδ₀
  have hi_eq : i₀' = i₀ := hi₀'.unique hi₀
  subst i₀'
  have hδ''_pos : 0 < S.delta (H.Λ ++ [H.candLam i₀]) := hstep2.1
  have hδ'_lt_one : S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]) < 1 :=
    lt_of_le_of_lt hstep2.2.2.2.1 (S.delta_lt_one _)
  have hγ_pos : 0 < γ := lt_of_lt_of_le hδ''_pos hγ.1
  have hγ_lt_one : γ < 1 := lt_of_le_of_lt hγ.2 hδ'_lt_one
  have hγ_bounds := hσ_bounds γ hγ
  have hmT_rpow : H.mT * Real.rpow γ (1 / H.candLam i₀) ≤ H.DReal γ := hγ_bounds.1
  have hD_le_one : H.DReal γ ≤ 1 := hγ_bounds.2.1.trans hγ_bounds.2.2.1
  have hD_nonneg : 0 ≤ H.DReal γ :=
    le_trans (mul_nonneg H.mT_pos.le (Real.rpow_nonneg hγ_pos.le _)) hmT_rpow
  have hlam_next_ge : H.tildeLamV ≤ H.candLam i₀ := hstep1.1
  have hC_ge_one : 1 ≤ C_ord := by
    let i0 : Fin n := ⟨0, S.n_pos⟩
    exact (le_mul_iff_one_le_left (hM_pos i0)).mp (hM_c i0 i0 le_rfl)
  have hC_nonneg : 0 ≤ C_ord := le_trans zero_le_one hC_ge_one
  have hmT_inv_ge_one : 1 ≤ H.mT⁻¹ :=
    (one_le_inv₀ H.mT_pos).mpr H.mT_le_one
  have hN_nonneg : ∀ j : Fin n, 0 ≤ N j := by
    intro j
    by_cases hj : j.val < v
    · simp only [N, hj, ↓reduceDIte]
      exact Real.rpow_nonneg hγ_pos.le _
    · simp only [N, hj, ↓reduceDIte]
      exact hD_nonneg
  have hN_le_one : ∀ j : Fin n, N j ≤ 1 := by
    intro j
    by_cases hj : j.val < v
    · simp only [N, hj, ↓reduceDIte]
      have hlam_pos : 0 < H.Λ[j.val]'(by rw [H.cl_i_len]; exact hj) :=
        entry_pos_of_mem_GammaPrime H.cl_i_mem j.val (by rw [H.cl_i_len]; exact hj)
      exact Real.rpow_le_one hγ_pos.le hγ_lt_one.le (one_div_nonneg.mpr hlam_pos.le)
    · simp only [N, hj, ↓reduceDIte]
      exact hD_le_one
  -- Step 1: `Mtilde` is constant on `{j | v ≤ j.val}` and bounded by `1`.
  have hstep1_const : ∀ j : Fin n, v ≤ j.val → Mtilde j = Mtilde ⟨v, H.v_lt_n⟩ := by
    intro j hvj
    have hnj : ¬ j.val < v := Nat.not_lt.mpr hvj
    have hnv : ¬ (⟨v, H.v_lt_n⟩ : Fin n).val < v := Nat.lt_irrefl v
    have hMj : M j = M ⟨v - 1, by have := H.one_le_v; have := H.v_lt_n; omega⟩ :=
      hM_b j (by omega)
    have hMv : M ⟨v, H.v_lt_n⟩ = M ⟨v - 1, by have := H.one_le_v; have := H.v_lt_n; omega⟩ :=
      hM_b ⟨v, H.v_lt_n⟩ (by omega)
    simp only [Mtilde, N, hnj, hnv, ↓reduceDIte]
    rw [hMj, hMv]
  have hstep1_le_one : ∀ j : Fin n, Mtilde j ≤ 1 := fun j =>
    (mul_le_mul (hM_le j) (hN_le_one j) (hN_nonneg j) zero_le_one).trans (one_mul 1).le
  refine ⟨hstep1_const, hstep1_le_one, ?_⟩
  -- Steps 2–4: Quasi-monotonicity `Mtilde i ≤ C_ord * H.mT⁻¹ * Mtilde j` for `i ≤ j`.
  intro i j hij
  by_cases hi : i.val < v
  · have hN_le : N i ≤ H.mT⁻¹ * N j := by
      have hlami_pos : 0 < H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi) :=
        entry_pos_of_mem_GammaPrime H.cl_i_mem i.val (by rw [H.cl_i_len]; exact hi)
      by_cases hj : j.val < v
      · -- Step 2: `i ≤ j < v` (1-based `i ≤ j ≤ v`).
        simp only [N, hi, hj, ↓reduceDIte]
        have hlam_mono : H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi) ≤
            H.Λ[j.val]'(by rw [H.cl_i_len]; exact hj) :=
          mono_of_mem_GammaPrime H.cl_i_mem
            (by rw [H.cl_i_len]; exact hi) (by rw [H.cl_i_len]; exact hj) hij
        have hexp_le : 1 / (H.Λ[j.val]'(by rw [H.cl_i_len]; exact hj)) ≤
            1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi)) :=
          one_div_le_one_div_of_le hlami_pos hlam_mono
        have hrpow_le : Real.rpow γ (1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi))) ≤
            Real.rpow γ (1 / (H.Λ[j.val]'(by rw [H.cl_i_len]; exact hj))) :=
          Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt_one.le hexp_le
        exact hrpow_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hγ_pos.le _) hmT_inv_ge_one)
      · -- Step 3: `i < v ≤ j` (1-based `i ≤ v < j`).
        simp only [N, hi, hj, ↓reduceDIte]
        have hv_len_pos : 0 < H.Λ.length := by rw [H.cl_i_len]; exact H.one_le_v
        have hlast_lt : H.Λ.length - 1 < H.Λ.length := Nat.sub_lt hv_len_pos Nat.one_pos
        have hle_last : H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi) ≤ H.Λ[H.Λ.length - 1]'hlast_lt :=
          mono_of_mem_GammaPrime H.cl_i_mem
            (by rw [H.cl_i_len]; exact hi) hlast_lt (by rw [H.cl_i_len]; omega)
        have hlast_le_tilde : H.Λ[H.Λ.length - 1]'hlast_lt ≤ H.tildeLamV := by
          rw [← getLastD_eq_getElem H.Λ 1 hv_len_pos]
          exact le_max_right 2 _
        have hlami_le_next : H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi) ≤ H.candLam i₀ :=
          hle_last.trans (hlast_le_tilde.trans hlam_next_ge)
        have hexp_le : 1 / H.candLam i₀ ≤ 1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi)) :=
          one_div_le_one_div_of_le hlami_pos hlami_le_next
        have hrpow_le : Real.rpow γ (1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi))) ≤
            Real.rpow γ (1 / H.candLam i₀) :=
          Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt_one.le hexp_le
        have hrpow_le_D : Real.rpow γ (1 / H.candLam i₀) ≤ H.mT⁻¹ * H.DReal γ := by
          calc Real.rpow γ (1 / H.candLam i₀)
              = H.mT⁻¹ * (H.mT * Real.rpow γ (1 / H.candLam i₀)) := by
                rw [← mul_assoc, inv_mul_cancel₀ H.mT_pos.ne', one_mul]
            _ ≤ H.mT⁻¹ * H.DReal γ :=
                mul_le_mul_of_nonneg_left hmT_rpow (inv_nonneg.mpr H.mT_pos.le)
        exact hrpow_le.trans hrpow_le_D
    calc Mtilde i = M i * N i := rfl
      _ ≤ (C_ord * M j) * N i := mul_le_mul_of_nonneg_right (hM_c i j hij) (hN_nonneg i)
      _ ≤ (C_ord * M j) * (H.mT⁻¹ * N j) :=
          mul_le_mul_of_nonneg_left hN_le (mul_nonneg hC_nonneg (hM_pos j).le)
      _ = C_ord * H.mT⁻¹ * Mtilde j := by dsimp only [Mtilde]; ring
  · -- Step 4: `v ≤ i ≤ j` (1-based `v < i ≤ j`).
    have hvi : v ≤ i.val := Nat.not_lt.mp hi
    have hvj : v ≤ j.val := le_trans hvi hij
    have heq_ij : Mtilde i = Mtilde j := (hstep1_const i hvi).trans (hstep1_const j hvj).symm
    have hMtilde_j_nonneg : 0 ≤ Mtilde j := mul_nonneg (hM_pos j).le (hN_nonneg j)
    have hC_mT_ge_one : 1 ≤ C_ord * H.mT⁻¹ :=
      (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hC_ge_one hmT_inv_ge_one zero_le_one hC_nonneg)
    rw [heq_ij]
    exact le_mul_of_one_le_left hMtilde_j_nonneg hC_mT_ge_one

end Catlin.C87

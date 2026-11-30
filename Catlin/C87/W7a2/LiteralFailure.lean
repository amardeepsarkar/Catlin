import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.Prop53

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-literal-failure] Ratio formula for `M̃_{v+1} / M̃_v` and strict failure `M̃_{v+1} < M̃_v` of literal coordinate-scale monotonicity when `λ_{v+1} = λ_v` and an active jet exceeds `1` (Catlin 1987, §5, Erratum 4.5). -/
theorem literalFailure {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hv2 : 2 ≤ v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne)
    {i₀ : Fin H.candCount} {hi_succ : i₀.val + 1 < H.candCount}
    (hi₀ : IsLeast
      {i : Fin H.candCount |
        ∃ hi : i.val + 1 < H.candCount,
          ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1} i₀)
    {M : Fin n → ℝ} (hM_pos : ∀ j : Fin n, 0 < M j)
    (hM_b : ∀ j : Fin n, v - 1 ≤ j.val →
      M j = M ⟨v - 1, by have := H.v_lt_n; omega⟩)
    {γ : ℝ}
    (hγ : γ ∈ Set.Icc
      (S.delta (H.Λ ++ [H.candLam i₀]))
      (S.delta (H.Λ ++ [H.candLam ⟨i₀.val + 1, hi_succ⟩]))) :
    let lam_next : ℝ := H.candLam i₀
    let lam_v : ℝ := H.Λ[v - 1]'(by rw [H.cl_i_len]; omega)
    let N : Fin n → ℝ := fun i =>
      if hi : i.val < v then
        Real.rpow γ (1 / (H.Λ[i.val]'(by rw [H.cl_i_len]; exact hi)))
      else H.DReal γ
    let Mtilde : Fin n → ℝ := fun i => M i * N i
    Mtilde ⟨v, H.v_lt_n⟩ / Mtilde ⟨v - 1, by have := H.v_lt_n; omega⟩ =
      ampTReal S.T H.Λ H.r1 lam_next * Real.rpow γ (1 / lam_next - 1 / lam_v) ∧
    (lam_next = lam_v →
      (∃ α β : Fin n → ℕ, (α, β) ∈ H.Fset lam_v ∧ 1 < ‖H.c α β‖) →
      Mtilde ⟨v, H.v_lt_n⟩ < Mtilde ⟨v - 1, by have := H.v_lt_n; omega⟩) := by
  intro lam_next lam_v N Mtilde
  obtain ⟨i₀', hi_succ', hi₀'_least, _, hstep2, _, αBar, βBar, hBar, _⟩ := Prop53 H hδ₀
  have hi₀_eq : i₀' = i₀ := hi₀'_least.unique hi₀
  subst hi₀_eq
  have hγ_pos : 0 < γ := lt_of_lt_of_le hstep2.1 hγ.1
  have hD_eq_tau : H.D γ = H.tau lam_next γ := (hBar.2.2.2 γ hγ).1
  let iv : Fin n := ⟨v, H.v_lt_n⟩
  let ivm1 : Fin n := ⟨v - 1, by have := H.v_lt_n; omega⟩
  have hM_eq : M iv = M ivm1 := hM_b iv (by dsimp [iv]; omega)
  have hN_v : N iv = H.DReal γ := by
    have hnot : ¬ iv.val < v := by dsimp [iv]; omega
    simp only [N, hnot, ↓reduceDIte]
  have hN_vm1 : N ivm1 = Real.rpow γ (1 / lam_v) := by
    have hlt : ivm1.val < v := by dsimp [ivm1]; omega
    simp only [N, hlt, ↓reduceDIte]
    rfl
  -- Step 1: `M_{v+1} = M_v` by (iii-b) and `D^{(T)}(γ) = A(λ_{v+1}) γ^{1/λ_{v+1}}` by Prop. 5.3(4); divide.
  have step1 :
      Mtilde iv / Mtilde ivm1 =
        ampTReal S.T H.Λ H.r1 lam_next * Real.rpow γ (1 / lam_next - 1 / lam_v) := by
    have hDReal_amp :
        H.DReal γ = ampTReal S.T H.Λ H.r1 lam_next * Real.rpow γ (1 / lam_next) := by
      have hnn : 0 ≤ Real.rpow γ (1 / lam_next) := Real.rpow_nonneg hγ_pos.le _
      change (H.D γ).toReal = _
      rw [hD_eq_tau]
      change (ampT S.T H.Λ H.r1 lam_next * ENNReal.ofReal (Real.rpow γ (1 / lam_next))).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
      rfl
    have hsub :
        Real.rpow γ (1 / lam_next) / Real.rpow γ (1 / lam_v) =
          Real.rpow γ (1 / lam_next - 1 / lam_v) :=
      (Real.rpow_sub hγ_pos (1 / lam_next) (1 / lam_v)).symm
    have hM_ne : M ivm1 ≠ 0 := (hM_pos ivm1).ne'
    calc Mtilde iv / Mtilde ivm1
        = (M iv * N iv) / (M ivm1 * N ivm1) := rfl
      _ = (M ivm1 * H.DReal γ) / (M ivm1 * Real.rpow γ (1 / lam_v)) := by
          rw [hM_eq, hN_v, hN_vm1]
      _ = H.DReal γ / Real.rpow γ (1 / lam_v) :=
          mul_div_mul_left (H.DReal γ) (Real.rpow γ (1 / lam_v)) hM_ne
      _ = (ampTReal S.T H.Λ H.r1 lam_next * Real.rpow γ (1 / lam_next)) /
            Real.rpow γ (1 / lam_v) := by
          rw [hDReal_amp]
      _ = ampTReal S.T H.Λ H.r1 lam_next *
            (Real.rpow γ (1 / lam_next) / Real.rpow γ (1 / lam_v)) := by
          rw [mul_div_assoc]
      _ = ampTReal S.T H.Λ H.r1 lam_next * Real.rpow γ (1 / lam_next - 1 / lam_v) := by
          rw [hsub]
  -- Step 2: if `λ_{v+1} = λ_v` then `γ^{1/λ_{v+1} - 1/λ_v} = 1` and `A(λ_v) ≤ |c_{αβ}|^{-1/b} < 1`.
  have step2 :
      lam_next = lam_v →
        (∃ α β : Fin n → ℕ, (α, β) ∈ H.Fset lam_v ∧ 1 < ‖H.c α β‖) →
        Mtilde iv < Mtilde ivm1 := by
    intro hlam_eq ⟨α, β, hF_ab, hc_gt⟩
    have hMtilde_vm1_pos : 0 < Mtilde ivm1 := by
      change 0 < M ivm1 * N ivm1
      rw [hN_vm1]
      exact mul_pos (hM_pos ivm1) (Real.rpow_pos_of_pos hγ_pos _)
    have hzero : Real.rpow γ 0 = 1 := Real.rpow_zero γ
    have hratio_eq : Mtilde iv / Mtilde ivm1 = ampTReal S.T H.Λ H.r1 lam_v := by
      rw [step1, hlam_eq, sub_self, hzero, mul_one]
    have hb_pos : (0 : ℝ) < (tailAbs H.Λ.length (α + β) : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hF_ab.1.2.2.1)
    have hamp_le :
        ampT S.T H.Λ H.r1 lam_v ≤
          ENNReal.ofReal (Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ)))) :=
      iInf₂_le (α, β) hF_ab
    have hampReal_le :
        ampTReal S.T H.Λ H.r1 lam_v ≤
          Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) := by
      have hnn : 0 ≤ Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc ampTReal S.T H.Λ H.r1 lam_v
          = (ampT S.T H.Λ H.r1 lam_v).toReal := rfl
        _ ≤ (ENNReal.ofReal
              (Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hamp_le
        _ = Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) :=
            ENNReal.toReal_ofReal hnn
    have hpow_lt :
        Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) < 1 := by
      have hc_pos : 0 < ‖H.c α β‖ := lt_trans zero_lt_one hc_gt
      have hexp_pos : 0 < 1 / (tailAbs H.Λ.length (α + β) : ℝ) := one_div_pos.mpr hb_pos
      have hneg :
          Real.rpow ‖H.c α β‖ (-(1 / (tailAbs H.Λ.length (α + β) : ℝ))) =
            (Real.rpow ‖H.c α β‖ (1 / (tailAbs H.Λ.length (α + β) : ℝ)))⁻¹ :=
        Real.rpow_neg hc_pos.le _
      rw [hneg]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hc_gt hexp_pos)
    have hratio_lt : Mtilde iv / Mtilde ivm1 < 1 := by
      rw [hratio_eq]
      exact lt_of_le_of_lt hampReal_le hpow_lt
    exact (div_lt_one hMtilde_vm1_pos).mp hratio_lt
  exact ⟨step1, step2⟩

end Catlin.C87

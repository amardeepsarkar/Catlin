import Catlin.C87.W7a3.ScaleData
import Catlin.C87.W7a1.NonLeviWeights

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-scale-facts] Elementary bounds, quasi-monotonicity, and non-Levi product smallness `ε / (d_j d_k) ≤ c_τ⁻² ε^{T⁻ⁿ}` for the anisotropic coordinate scale vector `d` of `ScaleData`. -/
theorem scaleFacts {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (D : ScaleData S B p v) :
    (∀ j : Fin n,
      0 < D.d j ∧ D.d j ≤ 1 ∧
      D.c_tau *
        Real.rpow D.ε
          (1 / (D.Λ[min j.val (v - 1)]'(by
            rw [D.cl_i_len]
            have := D.toApproxBoundarySystem.one_le_v
            omega))) ≤ D.d j) ∧
    (2 ≤ v → ∀ j : Fin n, 1 ≤ j.val →
      D.c_tau * Real.rpow D.ε (1 / 2) ≤ D.d j) ∧
    (∀ (η : ℕ), 1 ≤ η → (hη : η ≤ min v (n - 1)) →
      ∀ l : Fin n, η ≤ l.val →
        D.c_tau * D.d ⟨η, by have := S.one_le_n; omega⟩ ≤ D.d l) ∧
    (p + 2 ≤ v → ∀ (j k : Fin n), p + 1 ≤ j.val → p + 1 ≤ k.val →
      D.ε / (D.d j * D.d k) ≤
        (D.c_tau ^ 2)⁻¹ * Real.rpow D.ε (((S.T : ℝ) ^ n)⁻¹)) := by
  have step1 : ∀ j : Fin n,
      0 < D.d j ∧ D.d j ≤ 1 ∧
      D.c_tau *
        Real.rpow D.ε
          (1 / (D.Λ[min j.val (v - 1)]'(by
            rw [D.cl_i_len]
            have := D.toApproxBoundarySystem.one_le_v
            omega))) ≤ D.d j := by
    intro j
    refine ⟨D.d_pos j, D.d_le_one j, ?_⟩
    by_cases hj : j.val < v
    · have hmin : min j.val (v - 1) = j.val := Nat.min_eq_left (by omega)
      have hj_len : j.val < D.Λ.length := by rw [D.cl_i_len]; exact hj
      have hrpow_nonneg : 0 ≤ Real.rpow D.ε (1 / (D.Λ[j.val]'hj_len)) :=
        Real.rpow_nonneg D.ε_pos.le _
      have hmin_eq :
          D.Λ[min j.val (v - 1)]'(by
            rw [D.cl_i_len]
            have := D.toApproxBoundarySystem.one_le_v
            omega) = D.Λ[j.val]'hj_len := by
        simp only [hmin]
      rw [hmin_eq, D.d_of_lt hj]
      calc D.c_tau * Real.rpow D.ε (1 / (D.Λ[j.val]'hj_len))
          ≤ 1 * Real.rpow D.ε (1 / (D.Λ[j.val]'hj_len)) :=
            mul_le_mul_of_nonneg_right D.c_tau_le_one hrpow_nonneg
        _ = Real.rpow D.ε (1 / (D.Λ[j.val]'hj_len)) := one_mul _
    · have hjge : v ≤ j.val := Nat.le_of_not_lt hj
      have hvn : v < n := lt_of_le_of_lt hjge j.isLt
      have hmin : min j.val (v - 1) = v - 1 := by
        have := D.toApproxBoundarySystem.one_le_v
        omega
      have hv1_len : v - 1 < D.Λ.length := by
        rw [D.cl_i_len]
        exact Nat.sub_lt D.toApproxBoundarySystem.one_le_v Nat.zero_lt_one
      have hmin_eq :
          D.Λ[min j.val (v - 1)]'(by
            rw [D.cl_i_len]
            have := D.toApproxBoundarySystem.one_le_v
            omega) = D.lamV := by
        have hstep :
            D.Λ[min j.val (v - 1)]'(by
              rw [D.cl_i_len]
              have := D.toApproxBoundarySystem.one_le_v
              omega) = D.Λ[v - 1]'hv1_len := by
          simp only [hmin]
        rw [hstep]
        exact D.toApproxBoundarySystem.lamV_eq_getElem.symm
      rw [hmin_eq, D.d_of_ge hjge]
      exact D.tau_ge_lamV hvn
  have step2 : 2 ≤ v → ∀ j : Fin n, 1 ≤ j.val →
      D.c_tau * Real.rpow D.ε (1 / 2) ≤ D.d j := by
    intro hv2 j hj1
    have hm1 : 1 ≤ min j.val (v - 1) := by omega
    have hm_len : min j.val (v - 1) < D.Λ.length := by
      rw [D.cl_i_len]
      omega
    have hlam_ge2 : (2 : ℝ) ≤ D.Λ[min j.val (v - 1)]'hm_len :=
      (D.cl_i_mem.2.2.2.1 (min j.val (v - 1)) hm_len hm1).1
    have hexp : 1 / (D.Λ[min j.val (v - 1)]'hm_len) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) hlam_ge2
    have hrpow : Real.rpow D.ε (1 / 2) ≤
        Real.rpow D.ε (1 / (D.Λ[min j.val (v - 1)]'hm_len)) :=
      Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp
    have hmul : D.c_tau * Real.rpow D.ε (1 / 2) ≤
        D.c_tau * Real.rpow D.ε (1 / (D.Λ[min j.val (v - 1)]'hm_len)) :=
      mul_le_mul_of_nonneg_left hrpow D.c_tau_pos.le
    exact hmul.trans (step1 j).2.2
  have step3 : ∀ (η : ℕ), 1 ≤ η → (hη : η ≤ min v (n - 1)) →
      ∀ l : Fin n, η ≤ l.val →
        D.c_tau * D.d ⟨η, by have := S.one_le_n; omega⟩ ≤ D.d l := by
    intro η _ hη l hl
    have hη_le_v : η ≤ v := le_trans hη (min_le_left v (n - 1))
    by_cases hlv : l.val < v
    · have hηv : η < v := lt_of_le_of_lt hl hlv
      have hη_len : η < D.Λ.length := by rw [D.cl_i_len]; exact hηv
      have hl_len : l.val < D.Λ.length := by rw [D.cl_i_len]; exact hlv
      have hlam_pos : 0 < D.Λ[η]'hη_len := entry_pos_of_mem_GammaPrime D.cl_i_mem η hη_len
      have hlam_mono : D.Λ[η]'hη_len ≤ D.Λ[l.val]'hl_len :=
        mono_of_mem_GammaPrime D.cl_i_mem hη_len hl_len hl
      have hexp : 1 / (D.Λ[l.val]'hl_len) ≤ 1 / (D.Λ[η]'hη_len) :=
        one_div_le_one_div_of_le hlam_pos hlam_mono
      have hd_le : D.d ⟨η, by have := S.one_le_n; omega⟩ ≤ D.d l := by
        rw [D.d_of_lt (j := ⟨η, _⟩) hηv, D.d_of_lt hlv]
        exact Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp
      have hc_le : D.c_tau * D.d ⟨η, by have := S.one_le_n; omega⟩ ≤
          D.d ⟨η, by have := S.one_le_n; omega⟩ := by
        simpa using mul_le_mul_of_nonneg_right D.c_tau_le_one (D.d_nonneg _)
      exact hc_le.trans hd_le
    · have hlv_ge : v ≤ l.val := Nat.le_of_not_lt hlv
      rw [D.d_of_ge hlv_ge]
      rcases eq_or_lt_of_le hη_le_v with hη_eq | hηv
      · rw [D.d_of_ge (j := ⟨η, _⟩) hη_eq.ge]
        simpa using mul_le_mul_of_nonneg_right D.c_tau_le_one D.τ_pos.le
      · have hvn : v < n := lt_of_le_of_lt hlv_ge l.isLt
        have hv1 : 1 ≤ v := D.toApproxBoundarySystem.one_le_v
        have hη_le_v1 : η ≤ v - 1 := by omega
        have hη_len : η < D.Λ.length := by rw [D.cl_i_len]; exact hηv
        have hv1_len : v - 1 < D.Λ.length := by rw [D.cl_i_len]; omega
        have hlam_pos : 0 < D.Λ[η]'hη_len := entry_pos_of_mem_GammaPrime D.cl_i_mem η hη_len
        have hlam_mono : D.Λ[η]'hη_len ≤ D.Λ[v - 1]'hv1_len :=
          mono_of_mem_GammaPrime D.cl_i_mem hη_len hv1_len hη_le_v1
        have hlamV : D.Λ[η]'hη_len ≤ D.lamV := by
          change D.Λ[η]'hη_len ≤ D.toApproxBoundarySystem.lamV
          rw [D.toApproxBoundarySystem.lamV_eq_getElem]
          exact hlam_mono
        have hexp : 1 / D.lamV ≤ 1 / (D.Λ[η]'hη_len) :=
          one_div_le_one_div_of_le hlam_pos hlamV
        have hrpow : Real.rpow D.ε (1 / (D.Λ[η]'hη_len)) ≤ Real.rpow D.ε (1 / D.lamV) :=
          Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp
        rw [D.d_of_lt (j := ⟨η, _⟩) hηv]
        exact (mul_le_mul_of_nonneg_left hrpow D.c_tau_pos.le).trans (D.tau_ge_lamV hvn)
  have step4 : p + 2 ≤ v → ∀ (j k : Fin n), p + 1 ≤ j.val → p + 1 ≤ k.val →
      D.ε / (D.d j * D.d k) ≤
        (D.c_tau ^ 2)⁻¹ * Real.rpow D.ε (((S.T : ℝ) ^ n)⁻¹) := by
    intro hpv2 j k hj hk
    have hv1 : 1 ≤ v := D.toApproxBoundarySystem.one_le_v
    let j' : ℕ := min j.val (v - 1)
    let k' : ℕ := min k.val (v - 1)
    have hj'_lb : p + 1 ≤ j' := by dsimp [j']; omega
    have hk'_lb : p + 1 ≤ k' := by dsimp [k']; omega
    have hj'_lt : j' < v := by dsimp [j']; omega
    have hk'_lt : k' < v := by dsimp [k']; omega
    have hj'_len : j' < D.Λ.length := by rw [D.cl_i_len]; exact hj'_lt
    have hk'_len : k' < D.Λ.length := by rw [D.cl_i_len]; exact hk'_lt
    have hp1_lt_v : p + 1 < v := by omega
    have hp1_lt_n : p + 1 < n := lt_of_lt_of_le hp1_lt_v D.hvn
    have hp1_len : p + 1 < D.Λ.length := by rw [D.cl_i_len]; exact hp1_lt_v
    have hlam_p1_pos : 0 < D.Λ[p + 1]'hp1_len :=
      entry_pos_of_mem_GammaPrime D.cl_i_mem (p + 1) hp1_len
    have hj'_mono : D.Λ[p + 1]'hp1_len ≤ D.Λ[j']'hj'_len :=
      mono_of_mem_GammaPrime D.cl_i_mem hp1_len hj'_len hj'_lb
    have hk'_mono : D.Λ[p + 1]'hp1_len ≤ D.Λ[k']'hk'_len :=
      mono_of_mem_GammaPrime D.cl_i_mem hp1_len hk'_len hk'_lb
    have hinv_j : 1 / (D.Λ[j']'hj'_len) ≤ 1 / (D.Λ[p + 1]'hp1_len) :=
      one_div_le_one_div_of_le hlam_p1_pos hj'_mono
    have hinv_k : 1 / (D.Λ[k']'hk'_len) ≤ 1 / (D.Λ[p + 1]'hp1_len) :=
      one_div_le_one_div_of_le hlam_p1_pos hk'_mono
    have hnlw := (nonLeviWeights D.toApproxBoundarySystem).1 ⟨p + 1, hp1_lt_n⟩ le_rfl hp1_lt_v
    have hgap : ((S.T : ℝ) ^ n)⁻¹ ≤ 1 - 2 / (D.Λ[p + 1]'hp1_len) := hnlw.2.2.2
    have hexp_ge : ((S.T : ℝ) ^ n)⁻¹ ≤
        1 - (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len)) := by
      have h2 : 2 / (D.Λ[p + 1]'hp1_len) =
          1 / (D.Λ[p + 1]'hp1_len) + 1 / (D.Λ[p + 1]'hp1_len) := by ring
      linarith
    have h1j : D.c_tau * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len)) ≤ D.d j := (step1 j).2.2
    have h1k : D.c_tau * Real.rpow D.ε (1 / (D.Λ[k']'hk'_len)) ≤ D.d k := (step1 k).2.2
    have hpos_j : 0 < D.c_tau * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len)) :=
      mul_pos D.c_tau_pos (Real.rpow_pos_of_pos D.ε_pos _)
    have hpos_k : 0 < D.c_tau * Real.rpow D.ε (1 / (D.Λ[k']'hk'_len)) :=
      mul_pos D.c_tau_pos (Real.rpow_pos_of_pos D.ε_pos _)
    have hprod_ge :
        D.c_tau ^ 2 * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len)) ≤
          D.d j * D.d k := by
      have hmul := mul_le_mul h1j h1k hpos_k.le (hpos_j.le.trans h1j)
      have hrew :
          (D.c_tau * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len))) *
              (D.c_tau * Real.rpow D.ε (1 / (D.Λ[k']'hk'_len))) =
            D.c_tau ^ 2 * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len)) := by
        change (D.c_tau * D.ε ^ (1 / (D.Λ[j']'hj'_len))) *
            (D.c_tau * D.ε ^ (1 / (D.Λ[k']'hk'_len))) =
          D.c_tau ^ 2 * D.ε ^ (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))
        rw [Real.rpow_add D.ε_pos]
        ring
      linarith
    have hprod_pos :
        0 < D.c_tau ^ 2 * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len)) :=
      mul_pos (pow_pos D.c_tau_pos 2) (Real.rpow_pos_of_pos D.ε_pos _)
    have hdiv_le :
        D.ε / (D.d j * D.d k) ≤
          D.ε / (D.c_tau ^ 2 * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) :=
      div_le_div_of_nonneg_left D.ε_pos.le hprod_pos hprod_ge
    have hrhs_eq :
        D.ε / (D.c_tau ^ 2 * Real.rpow D.ε (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) =
          (D.c_tau ^ 2)⁻¹ * Real.rpow D.ε (1 - (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) := by
      change D.ε / (D.c_tau ^ 2 * D.ε ^ (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) =
        (D.c_tau ^ 2)⁻¹ * D.ε ^ (1 - (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len)))
      rw [Real.rpow_sub D.ε_pos, Real.rpow_one]
      ring
    have hrpow_le :
        Real.rpow D.ε (1 - (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) ≤
          Real.rpow D.ε (((S.T : ℝ) ^ n)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge D.ε_pos D.ε_lt_one.le hexp_ge
    have hmul_le :
        (D.c_tau ^ 2)⁻¹ * Real.rpow D.ε (1 - (1 / (D.Λ[j']'hj'_len) + 1 / (D.Λ[k']'hk'_len))) ≤
          (D.c_tau ^ 2)⁻¹ * Real.rpow D.ε (((S.T : ℝ) ^ n)⁻¹) :=
      mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr (sq_nonneg D.c_tau))
    exact hdiv_le.trans (hrhs_eq ▸ hmul_le)
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C87

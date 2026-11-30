import Catlin.C83.W9c.AmpObjects

/-!
# Catlin.C83.W9c.IH

Induction hypothesis `Catlin.C83.W9.IH` (`IH(k, C)`) of the subelliptic amplification on shells
(Definition 21.12, blueprint `c83:aux:W9-IH`).

## Main declarations

* Primary blueprint node `Catlin.C83.W9.IH ao k C` (`[c83:aux:W9-IH]`): for `0 ≤ k ≤ m` and `C > 0`,
  `|||ζ_k W|||_{(k+1)ε} ≤ C σ^{-(k+1)} ν_W` and `|||ζ_k v|||_{k ε} ≤ C σ^{-(k+1)} ν_W` in `ENNReal`
  (guaranteeing genuine `< ⊤` finiteness rather than `⊤.toReal = 0` junk).
* Complete API:
  - `IH_iff_real`: equivalence with finiteness + `tangentialNormReal` inequalities;
  - `IH_iff_vec`: equivalence with component-vector `vecTangentialNorm` inequalities;
  - `IH.bound_W_rpow` and `IH.bound_v_rpow`: `Real.rpow` exponent `-((k : ℝ) + 1)` reformulations;
  - `IH.mono_C`: monotonicity in `C` (`c83:aux:W9-amplification` Step 4);
  - `IH_zero_of_bounds`: base-case constructor at `k = 0` (`c83:aux:W9-amplification` Step 2);
  - `IH_of_zero_forms`, `not_IH_of_gt_m`, and `not_IH_of_nonpos_C`.
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C83.W9

/-- [c83:aux:W9-IH] Induction hypothesis `IH(k, C)` for `0 ≤ k ≤ m` and `C > 0` on
`ao : ampObjects ac σ`: `|||ζ_k W|||_{(k+1)ε} ≤ C σ^{-(k+1)} ν_W` and
`|||ζ_k v|||_{k ε} ≤ C σ^{-(k+1)} ν_W` in `ENNReal` (Definition 21.12). -/
def IH {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ}
    (ao : ampObjects ac σ) (k : ℕ) (C : ℝ) : Prop :=
  k ≤ m ∧
    0 < C ∧
    tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
      ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW) ∧
    tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
      ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW)

/-- Reducible dot-projection `ao.IH k C` for `Catlin.C83.W9.IH`. -/
abbrev ampObjects.IH {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ}
    (ao : ampObjects ac σ) (k : ℕ) (C : ℝ) : Prop :=
  W9.IH ao k C

section IHAPI

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
  {ac : admissibleConstants fs m} {σ : ℝ} {ao : ampObjects ac σ}

namespace IH

theorem k_le_m {k : ℕ} {C : ℝ} (h : IH ao k C) : k ≤ m :=
  h.1

theorem C_pos {k : ℕ} {C : ℝ} (h : IH ao k C) : 0 < C :=
  h.2.1

theorem bound_W {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
      ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
  h.2.2.1

theorem bound_v {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
      ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
  h.2.2.2

theorem rhs_nonneg (ao : ampObjects ac σ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ C * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  have hσ : 0 < σ := ao.hσ.σ_pos
  have hnu : 0 ≤ ao.nuW := ao.nuW_nonneg
  positivity

theorem rhs_eq_rpow (ao : ampObjects ac σ) (k : ℕ) (C : ℝ) :
    C * (σ ^ (k + 1))⁻¹ * ao.nuW = C * σ ^ (-((k : ℝ) + 1)) * ao.nuW := by
  have hσ : 0 ≤ σ := ao.hσ.σ_pos.le
  rw [Real.rpow_neg hσ, ← Nat.cast_add_one, Real.rpow_natCast]

theorem bound_W_rpow {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
      ENNReal.ofReal (C * σ ^ (-((k : ℝ) + 1)) * ao.nuW) := by
  rw [← rhs_eq_rpow]
  exact h.bound_W

theorem bound_v_rpow {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
      ENNReal.ofReal (C * σ ^ (-((k : ℝ) + 1)) * ao.nuW) := by
  rw [← rhs_eq_rpow]
  exact h.bound_v

theorem norm_W_ne_top {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound_W

theorem norm_v_ne_top {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound_v

theorem bound_W_real {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNormReal fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
      C * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  unfold tangentialNormReal
  have hnn : 0 ≤ C * (σ ^ (k + 1))⁻¹ * ao.nuW := rhs_nonneg ao k h.C_pos.le
  exact (ENNReal.toReal_le_toReal h.norm_W_ne_top ENNReal.ofReal_ne_top).mpr h.bound_W
    |>.trans_eq (ENNReal.toReal_ofReal hnn)

theorem bound_v_real {k : ℕ} {C : ℝ} (h : IH ao k C) :
    tangentialNormReal fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
      C * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  unfold tangentialNormReal
  have hnn : 0 ≤ C * (σ ^ (k + 1))⁻¹ * ao.nuW := rhs_nonneg ao k h.C_pos.le
  exact (ENNReal.toReal_le_toReal h.norm_v_ne_top ENNReal.ofReal_ne_top).mpr h.bound_v
    |>.trans_eq (ENNReal.toReal_ofReal hnn)

/-- Monotonicity in `C`: `C₁ ≤ C₂ ⟹ IH(k, C₁) → IH(k, C₂)` (`c83:aux:W9-amplification` Step 4). -/
theorem mono_C {k : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (h : IH ao k C₁) :
    IH ao k C₂ := by
  have hσ : 0 < σ := ao.hσ.σ_pos
  have hnu : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hrhs : C₁ * (σ ^ (k + 1))⁻¹ * ao.nuW ≤ C₂ * (σ ^ (k + 1))⁻¹ * ao.nuW :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) hnu
  exact ⟨h.k_le_m, h.C_pos.trans_le hC,
    h.bound_W.trans (ENNReal.ofReal_le_ofReal hrhs),
    h.bound_v.trans (ENNReal.ofReal_le_ofReal hrhs)⟩

end IH

/-- Real-valued equivalence (`< ⊤` finiteness + `tangentialNormReal` bounds). -/
theorem IH_iff_real (ao : ampObjects ac σ) (k : ℕ) (C : ℝ) :
    IH ao k C ↔
      k ≤ m ∧
        0 < C ∧
        tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≠ ⊤ ∧
        tangentialNormReal fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
          C * (σ ^ (k + 1))⁻¹ * ao.nuW ∧
        tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≠ ⊤ ∧
        tangentialNormReal fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
          C * (σ ^ (k + 1))⁻¹ * ao.nuW := by
  constructor
  · intro h
    exact ⟨h.k_le_m, h.C_pos, h.norm_W_ne_top, h.bound_W_real, h.norm_v_ne_top, h.bound_v_real⟩
  · rintro ⟨hk, hC, hW_fin, hW_le, hv_fin, hv_le⟩
    refine ⟨hk, hC, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hW_fin]
      exact ENNReal.ofReal_le_ofReal hW_le
    · rw [← ENNReal.ofReal_toReal hv_fin]
      exact ENNReal.ofReal_le_ofReal hv_le

/-- Component-vector equivalence (`vecTangentialNorm`). -/
theorem IH_iff_vec (ao : ampObjects ac σ) (k : ℕ) (C : ℝ) :
    IH ao k C ↔
      k ≤ m ∧
        0 < C ∧
        vecTangentialNorm (((k : ℝ) + 1) * fs.st.ε)
            (tildeVec fs.st.stdSys (ao.zetaForm k ao.W)) ≤
          ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW) ∧
        vecTangentialNorm ((k : ℝ) * fs.st.ε)
            (tildeVec fs.st.stdSys (ao.zetaForm k ao.v)) ≤
          ENNReal.ofReal (C * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  simp only [IH, vecTangentialNorm_tildeVec]

/-- Base-step constructor at `k = 0` (`c83:aux:W9-amplification` Step 2). -/
theorem IH_zero_of_bounds (ao : ampObjects ac σ) {Cb Cv0 : ℝ} (hC0 : 0 < max Cb Cv0)
    (hW : tangentialNorm fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W) ≤
      ENNReal.ofReal (Cb * σ⁻¹ * ao.nuW))
    (hv : tangentialNorm fs.st.stdSys 0 (ao.zetaForm 0 ao.v) ≤
      ENNReal.ofReal (Cv0 * σ⁻¹ * ao.nuW)) :
    IH ao 0 (max Cb Cv0) := by
  have hσ : 0 < σ := ao.hσ.σ_pos
  have hnu : 0 ≤ ao.nuW := ao.nuW_nonneg
  refine ⟨Nat.zero_le m, hC0, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_add, one_mul, pow_one] using
      hW.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cb Cv0) (inv_nonneg.mpr hσ.le)) hnu))
  · simpa only [Nat.cast_zero, zero_mul, zero_add, pow_one] using
      hv.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right Cb Cv0) (inv_nonneg.mpr hσ.le)) hnu))

/-- Trivial satisfaction when `W = 0` and `v = 0` (`k ≤ m`, `0 < C`). -/
theorem IH_of_zero_forms (ao : ampObjects ac σ) (hW : ao.W = 0) (hv : ao.v = 0)
    {k : ℕ} (hk : k ≤ m) {C : ℝ} (hC : 0 < C) :
    IH ao k C := by
  refine ⟨hk, hC, ?_, ?_⟩
  · simp [ampObjects.zetaForm, hW]
  · simp [ampObjects.zetaForm, hv]

/-! ### Degenerate-case falsity checks -/

theorem not_IH_of_gt_m (ao : ampObjects ac σ) {k : ℕ} (hk : m < k) (C : ℝ) :
    ¬ IH ao k C :=
  fun h => not_le_of_gt hk h.k_le_m

theorem not_IH_of_nonpos_C (ao : ampObjects ac σ) (k : ℕ) {C : ℝ} (hC : C ≤ 0) :
    ¬ IH ao k C :=
  fun h => not_lt_of_ge hC h.C_pos

end IHAPI

end Catlin.C83.W9

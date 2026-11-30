import Catlin.C87.W7a3.ScaleData

/-!
# Catlin.C87.W7a3.EpsSixTwo

The pivot smallness threshold `ε_{6.2}(n, T, c_τ, c_viii, K_r, C_0, B^*_2)` for triangular
elimination in Proposition 6.2 (blueprint definition `c87:def:eps62`, Catlin 1987, §6):

* `epsSixTwoR0 n C_0 Bstar2 = max(1, B^*_2, n B^*_2 C_0)` (`R_0 ≥ 1`).
* `epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2`: the target upper bound
  `min(1/2, (c_viii c_τ²) / (2 n² n! R_0^{n-1} K_r C_0))` for `ε^{T^{-n}}`.
* `epsSixTwo n T c_tau c_viii K_r C_0 Bstar2 = epsSixTwoBase ... ^ (T ^ n)`.
* Exact defining identity `epsSixTwo_rpow_neg_nat` (`ε_{6.2}^{T^{-n}} = epsSixTwoBase`),
  positivity and `< 1` bounds, Proposition 6.2 Step 5 pivot inequality `epsSixTwo_pivot_bound`,
  parameter monotonicity/antimonotonicity, and `BoundDatum`/`ScaleData` specializations.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-! ### 1. Matrix-entry bound `R_0` and exponentiated base `epsSixTwoBase` -/

/-- Entry modulus bound `R_0 := max(1, B^*_2, n B^*_2 C_0)` in `c87:def:eps62`
(`c87:prop:6.2` Step 5). -/
noncomputable def epsSixTwoR0 (n : ℕ) (C_0 Bstar2 : ℝ) : ℝ :=
  max 1 (max Bstar2 ((n : ℝ) * Bstar2 * C_0))

/-- Base quantity `min(1/2, (c_viii c_τ²) / (2 n² n! R_0^{n-1} K_r C_0))` equal to
`ε_{6.2}^{T^{-n}}` in `c87:def:eps62`. -/
noncomputable def epsSixTwoBase (n : ℕ) (c_tau c_viii K_r C_0 Bstar2 : ℝ) : ℝ :=
  min (1 / 2)
    ((c_viii * c_tau ^ 2) /
      (2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) * K_r * C_0))

/-- [c87:def:eps62] The pivot smallness threshold
`ε_{6.2}(n, T, c_τ, c_viii, K_r, C_0, B^*_2) ∈ (0, 1)`, defined by
`ε_{6.2}^{T^{-n}} = min(1/2, (c_viii c_τ²) / (2 n² n! R_0^{n-1} K_r C_0))`
with `R_0 = max(1, B^*_2, n B^*_2 C_0)` (Catlin 1987, §6, Prop. 6.2). -/
noncomputable def epsSixTwo (n T : ℕ) (c_tau c_viii K_r C_0 Bstar2 : ℝ) : ℝ :=
  epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ^ (T ^ n)

section EpsSixTwoAPI

theorem one_le_epsSixTwoR0 (n : ℕ) (C_0 Bstar2 : ℝ) :
    1 ≤ epsSixTwoR0 n C_0 Bstar2 :=
  le_max_left 1 _

theorem epsSixTwoR0_pos (n : ℕ) (C_0 Bstar2 : ℝ) :
    0 < epsSixTwoR0 n C_0 Bstar2 :=
  lt_of_lt_of_le zero_lt_one (one_le_epsSixTwoR0 n C_0 Bstar2)

theorem epsSixTwoR0_nonneg (n : ℕ) (C_0 Bstar2 : ℝ) :
    0 ≤ epsSixTwoR0 n C_0 Bstar2 :=
  (epsSixTwoR0_pos n C_0 Bstar2).le

theorem le_epsSixTwoR0_Bstar2 (n : ℕ) (C_0 Bstar2 : ℝ) :
    Bstar2 ≤ epsSixTwoR0 n C_0 Bstar2 :=
  (le_max_left _ _).trans (le_max_right 1 _)

theorem le_epsSixTwoR0_mul (n : ℕ) (C_0 Bstar2 : ℝ) :
    (n : ℝ) * Bstar2 * C_0 ≤ epsSixTwoR0 n C_0 Bstar2 :=
  (le_max_right _ _).trans (le_max_right 1 _)

theorem epsSixTwoR0_mono (n : ℕ) {C₁ C₂ B₁ B₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hB₁ : 0 ≤ B₁) (hC : C₁ ≤ C₂) (hB : B₁ ≤ B₂) :
    epsSixTwoR0 n C₁ B₁ ≤ epsSixTwoR0 n C₂ B₂ := by
  unfold epsSixTwoR0
  refine max_le_max le_rfl (max_le_max hB ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB
  calc (n : ℝ) * B₁ * C₁
      ≤ (n : ℝ) * B₂ * C₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hn) hC₁
    _ ≤ (n : ℝ) * B₂ * C₂ :=
        mul_le_mul_of_nonneg_left hC (mul_nonneg hn hB₂)

theorem epsSixTwoBase_le_half (n : ℕ) (c_tau c_viii K_r C_0 Bstar2 : ℝ) :
    epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ≤ 1 / 2 :=
  min_le_left _ _

theorem epsSixTwoBase_le_frac (n : ℕ) (c_tau c_viii K_r C_0 Bstar2 : ℝ) :
    epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ≤
      (c_viii * c_tau ^ 2) /
        (2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) * K_r * C_0) :=
  min_le_right _ _

@[simp] theorem epsSixTwoBase_zero_n (c_tau c_viii K_r C_0 Bstar2 : ℝ) :
    epsSixTwoBase 0 c_tau c_viii K_r C_0 Bstar2 = 0 := by
  simp [epsSixTwoBase]

@[simp] theorem epsSixTwo_zero_n (T : ℕ) (c_tau c_viii K_r C_0 Bstar2 : ℝ) :
    epsSixTwo 0 T c_tau c_viii K_r C_0 Bstar2 = 0 := by
  simp [epsSixTwo]

theorem epsSixTwoBase_nonneg (n : ℕ) (c_tau : ℝ) {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    0 ≤ epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 := by
  unfold epsSixTwoBase
  refine le_min (by norm_num) (div_nonneg (mul_nonneg hc_viii (sq_nonneg c_tau)) ?_)
  have hR : 0 ≤ epsSixTwoR0 n C_0 Bstar2 := epsSixTwoR0_nonneg n C_0 Bstar2
  positivity

theorem epsSixTwoBase_pos {n : ℕ} (hn : 1 ≤ n)
    {c_tau c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_tau : 0 < c_tau) (hc_viii : 0 < c_viii) (hKr : 0 < K_r) (hC0 : 0 < C_0) :
    0 < epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hR_pos : 0 < epsSixTwoR0 n C_0 Bstar2 := epsSixTwoR0_pos n C_0 Bstar2
  unfold epsSixTwoBase
  refine lt_min (by norm_num) (div_pos (mul_pos hc_viii (sq_pos_of_pos hc_tau)) ?_)
  positivity

theorem epsSixTwo_nonneg (n T : ℕ) (c_tau : ℝ) {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    0 ≤ epsSixTwo n T c_tau c_viii K_r C_0 Bstar2 :=
  pow_nonneg (epsSixTwoBase_nonneg n c_tau Bstar2 hc_viii hKr hC0) _

/-- Strict positivity `0 < ε_{6.2}` whenever `1 ≤ n` and `(c_τ, c_viii, K_r, C_0)` are positive
(`c87:def:eps62`). -/
theorem epsSixTwo_pos {n : ℕ} (hn : 1 ≤ n) (T : ℕ)
    {c_tau c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_tau : 0 < c_tau) (hc_viii : 0 < c_viii) (hKr : 0 < K_r) (hC0 : 0 < C_0) :
    0 < epsSixTwo n T c_tau c_viii K_r C_0 Bstar2 :=
  pow_pos (epsSixTwoBase_pos hn Bstar2 hc_tau hc_viii hKr hC0) _

/-- Upper bound `ε_{6.2} ≤ 1 / 2` whenever `1 ≤ T` and `(c_viii, K_r, C_0)` are nonnegative. -/
theorem epsSixTwo_le_half (n : ℕ) {T : ℕ} (hT : 1 ≤ T) (c_tau : ℝ)
    {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    epsSixTwo n T c_tau c_viii K_r C_0 Bstar2 ≤ 1 / 2 := by
  have hb_nn : 0 ≤ epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 :=
    epsSixTwoBase_nonneg n c_tau Bstar2 hc_viii hKr hC0
  have hb_le : epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ≤ 1 / 2 :=
    epsSixTwoBase_le_half n c_tau c_viii K_r C_0 Bstar2
  have hTn : 1 ≤ T ^ n := Nat.one_le_pow n T hT
  unfold epsSixTwo
  calc epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ^ (T ^ n)
      ≤ (1 / 2 : ℝ) ^ (T ^ n) := pow_le_pow_left₀ hb_nn hb_le _
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hTn
    _ = 1 / 2 := pow_one _

theorem epsSixTwo_lt_one (n : ℕ) {T : ℕ} (hT : 1 ≤ T) (c_tau : ℝ)
    {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    epsSixTwo n T c_tau c_viii K_r C_0 Bstar2 < 1 :=
  lt_of_le_of_lt (epsSixTwo_le_half n hT c_tau Bstar2 hc_viii hKr hC0) (by norm_num)

/-- Exact defining equation `ε_{6.2}^{1 / T^n} = epsSixTwoBase` (`c87:def:eps62`). -/
theorem epsSixTwo_rpow_inv_pow (n : ℕ) {T : ℕ} (hT : 1 ≤ T) (c_tau : ℝ)
    {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    Real.rpow (epsSixTwo n T c_tau c_viii K_r C_0 Bstar2) (1 / ((T ^ n : ℕ) : ℝ)) =
      epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 := by
  have hb_nn : 0 ≤ epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 :=
    epsSixTwoBase_nonneg n c_tau Bstar2 hc_viii hKr hC0
  have hTn_pos : (0 : ℝ) < ((T ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := Nat.one_le_pow n T hT; omega)
  unfold epsSixTwo
  change (epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 ^ (T ^ n)) ^ (1 / ((T ^ n : ℕ) : ℝ)) =
    epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2
  rw [← Real.rpow_natCast _ (T ^ n), ← Real.rpow_mul hb_nn, mul_one_div_cancel hTn_pos.ne',
    Real.rpow_one]

/-- Real-exponent defining equation `ε_{6.2}^{T^{-n}} = epsSixTwoBase` (`c87:def:eps62`). -/
theorem epsSixTwo_rpow_neg_nat (n : ℕ) {T : ℕ} (hT : 1 ≤ T) (c_tau : ℝ)
    {c_viii K_r C_0 : ℝ} (Bstar2 : ℝ)
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0) :
    Real.rpow (epsSixTwo n T c_tau c_viii K_r C_0 Bstar2) (Real.rpow (T : ℝ) (-(n : ℝ))) =
      epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 := by
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hexp : Real.rpow (T : ℝ) (-(n : ℝ)) = 1 / ((T ^ n : ℕ) : ℝ) := by
    change (T : ℝ) ^ (-(n : ℝ)) = 1 / ((T ^ n : ℕ) : ℝ)
    rw [Real.rpow_neg hT_nn, Real.rpow_natCast, Nat.cast_pow, one_div]
  rw [hexp]
  exact epsSixTwo_rpow_inv_pow n hT c_tau Bstar2 hc_viii hKr hC0

/-- Monotone consequence of `0 ≤ ε ≤ ε_{6.2}`: `ε^{T^{-n}} ≤ epsSixTwoBase`. -/
theorem rpow_le_epsSixTwoBase_of_le (n : ℕ) {T : ℕ} (hT : 1 ≤ T) (c_tau : ℝ)
    {c_viii K_r C_0 Bstar2 ε : ℝ}
    (hc_viii : 0 ≤ c_viii) (hKr : 0 ≤ K_r) (hC0 : 0 ≤ C_0)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ epsSixTwo n T c_tau c_viii K_r C_0 Bstar2) :
    Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ))) ≤
      epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 := by
  have hexp_nn : 0 ≤ Real.rpow (T : ℝ) (-(n : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg T) _
  calc Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ)))
      ≤ Real.rpow (epsSixTwo n T c_tau c_viii K_r C_0 Bstar2) (Real.rpow (T : ℝ) (-(n : ℝ))) :=
        Real.rpow_le_rpow hε_nn hε_le hexp_nn
    _ = epsSixTwoBase n c_tau c_viii K_r C_0 Bstar2 :=
        epsSixTwo_rpow_neg_nat n hT c_tau Bstar2 hc_viii hKr hC0

/-- Pivot determinant perturbation inequality for `c87:prop:6.2` Step 5: if
`0 ≤ ε ≤ ε_{6.2}(n, T, c_τ, c_viii, K_r, C_0, B^*_2)`, then
`n * n! * R_0^{n-1} * (n * K_r * c_τ^{-2} * C_0 * ε^{T^{-n}}) ≤ c_viii / 2`. -/
theorem epsSixTwo_pivot_bound {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {c_tau c_viii K_r C_0 Bstar2 ε : ℝ}
    (hc_tau : 0 < c_tau) (hc_viii : 0 < c_viii) (hKr : 0 < K_r) (hC0 : 0 < C_0)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ epsSixTwo n T c_tau c_viii K_r C_0 Bstar2) :
    (n : ℝ) * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) *
      ((n : ℝ) * K_r * (c_tau ^ 2)⁻¹ * C_0 *
        Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ)))) ≤ c_viii / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hR_pos : 0 < epsSixTwoR0 n C_0 Bstar2 := epsSixTwoR0_pos n C_0 Bstar2
  have hrpow_le :
      Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ))) ≤
        (c_viii * c_tau ^ 2) /
          (2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) * K_r * C_0) :=
    (rpow_le_epsSixTwoBase_of_le n hT c_tau hc_viii.le hKr.le hC0.le hε_nn hε_le).trans
      (epsSixTwoBase_le_frac n c_tau c_viii K_r C_0 Bstar2)
  set P : ℝ :=
    (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) * K_r * C_0
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hct_pos : 0 < c_tau ^ 2 := sq_pos_of_pos hc_tau
  have hfac_nn : 0 ≤ P * (c_tau ^ 2)⁻¹ := mul_nonneg hP_pos.le (inv_nonneg.mpr hct_pos.le)
  have hden_eq :
      2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) * K_r * C_0 =
        2 * P := by
    dsimp [P]; ring
  rw [hden_eq] at hrpow_le
  calc (n : ℝ) * (n.factorial : ℝ) * epsSixTwoR0 n C_0 Bstar2 ^ (n - 1) *
          ((n : ℝ) * K_r * (c_tau ^ 2)⁻¹ * C_0 *
            Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ))))
      = (P * (c_tau ^ 2)⁻¹) * Real.rpow ε (Real.rpow (T : ℝ) (-(n : ℝ))) := by
        dsimp [P]; ring
    _ ≤ (P * (c_tau ^ 2)⁻¹) * ((c_viii * c_tau ^ 2) / (2 * P)) :=
        mul_le_mul_of_nonneg_left hrpow_le hfac_nn
    _ = c_viii / 2 := by
        have hP_ne : P ≠ 0 := hP_pos.ne'
        have hct_ne : c_tau ^ 2 ≠ 0 := hct_pos.ne'
        field_simp

/-- Parameter monotonicity/antimonotonicity of `epsSixTwoBase`: nondecreasing in `(c_τ, c_viii)`
and nonincreasing in `(K_r, C_0, B^*_2)`. -/
theorem epsSixTwoBase_mono_anti (n : ℕ)
    {ct₁ ct₂ cv₁ cv₂ Kr₁ Kr₂ C0₁ C0₂ B₁ B₂ : ℝ}
    (hct₂ : 0 ≤ ct₂) (hcv₂ : 0 ≤ cv₂)
    (hKr₁ : 0 < Kr₁) (hC0₁ : 0 < C0₁) (hB₁ : 0 ≤ B₁)
    (hct : ct₂ ≤ ct₁) (hcv : cv₂ ≤ cv₁)
    (hKr : Kr₁ ≤ Kr₂) (hC0 : C0₁ ≤ C0₂) (hB : B₁ ≤ B₂) :
    epsSixTwoBase n ct₂ cv₂ Kr₂ C0₂ B₂ ≤ epsSixTwoBase n ct₁ cv₁ Kr₁ C0₁ B₁ := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hR₁_pos : 0 < epsSixTwoR0 n C0₁ B₁ := epsSixTwoR0_pos n C0₁ B₁
    have hR_le : epsSixTwoR0 n C0₁ B₁ ≤ epsSixTwoR0 n C0₂ B₂ :=
      epsSixTwoR0_mono n hC0₁.le hB₁ hC0 hB
    have hR_pow : epsSixTwoR0 n C0₁ B₁ ^ (n - 1) ≤ epsSixTwoR0 n C0₂ B₂ ^ (n - 1) :=
      pow_le_pow_left₀ hR₁_pos.le hR_le _
    have hct_sq : ct₂ ^ 2 ≤ ct₁ ^ 2 := pow_le_pow_left₀ hct₂ hct 2
    have hnum_nn : 0 ≤ cv₂ * ct₂ ^ 2 := mul_nonneg hcv₂ (sq_nonneg ct₂)
    have hnum_le : cv₂ * ct₂ ^ 2 ≤ cv₁ * ct₁ ^ 2 := by
      calc cv₂ * ct₂ ^ 2
          ≤ cv₁ * ct₂ ^ 2 := mul_le_mul_of_nonneg_right hcv (sq_nonneg ct₂)
        _ ≤ cv₁ * ct₁ ^ 2 := mul_le_mul_of_nonneg_left hct_sq (hcv₂.trans hcv)
    set D₁ : ℝ := 2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₁ B₁ ^ (n - 1) * Kr₁ * C0₁
    set D₂ : ℝ := 2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₂ B₂ ^ (n - 1) * Kr₂ * C0₂
    have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
    have hD_le : D₁ ≤ D₂ := by
      dsimp [D₁, D₂]
      have hconst_nn : 0 ≤ 2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) := by positivity
      have h1 : 2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₁ B₁ ^ (n - 1) ≤
          2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₂ B₂ ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hR_pow hconst_nn
      have h2 : 2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₁ B₁ ^ (n - 1) * Kr₁ ≤
          2 * (n : ℝ) ^ 2 * (n.factorial : ℝ) * epsSixTwoR0 n C0₂ B₂ ^ (n - 1) * Kr₂ :=
        mul_le_mul h1 hKr hKr₁.le (by have := epsSixTwoR0_pos n C0₂ B₂; positivity)
      exact mul_le_mul h2 hC0 hC0₁.le
        (by have := epsSixTwoR0_pos n C0₂ B₂; have := hKr₁.le.trans hKr; positivity)
    unfold epsSixTwoBase
    refine min_le_min le_rfl ?_
    calc (cv₂ * ct₂ ^ 2) / D₂
        ≤ (cv₂ * ct₂ ^ 2) / D₁ := div_le_div_of_nonneg_left hnum_nn hD₁_pos hD_le
      _ ≤ (cv₁ * ct₁ ^ 2) / D₁ := div_le_div_of_nonneg_right hnum_le hD₁_pos.le

/-- Parameter monotonicity/antimonotonicity of `epsSixTwo`: nondecreasing in `(c_τ, c_viii)`
and nonincreasing in `(K_r, C_0, B^*_2)`. -/
theorem epsSixTwo_mono_anti (n T : ℕ)
    {ct₁ ct₂ cv₁ cv₂ Kr₁ Kr₂ C0₁ C0₂ B₁ B₂ : ℝ}
    (hct₂ : 0 ≤ ct₂) (hcv₂ : 0 ≤ cv₂)
    (hKr₁ : 0 < Kr₁) (hC0₁ : 0 < C0₁) (hB₁ : 0 ≤ B₁)
    (hct : ct₂ ≤ ct₁) (hcv : cv₂ ≤ cv₁)
    (hKr : Kr₁ ≤ Kr₂) (hC0 : C0₁ ≤ C0₂) (hB : B₁ ≤ B₂) :
    epsSixTwo n T ct₂ cv₂ Kr₂ C0₂ B₂ ≤ epsSixTwo n T ct₁ cv₁ Kr₁ C0₁ B₁ := by
  have hb_nn : 0 ≤ epsSixTwoBase n ct₂ cv₂ Kr₂ C0₂ B₂ :=
    epsSixTwoBase_nonneg n ct₂ B₂ hcv₂ (hKr₁.le.trans hKr) (hC0₁.le.trans hC0)
  exact pow_le_pow_left₀ hb_nn
    (epsSixTwoBase_mono_anti n hct₂ hcv₂ hKr₁ hC0₁ hB₁ hct hcv hKr hC0 hB) _

end EpsSixTwoAPI

/-! ### 2. `BoundDatum` and `ScaleData` specializations -/

namespace BoundDatum

/-- Specialization `ε_{6.2}(n, T, c_τ, B.c_viii, K_r, B.C 0, B^*_2)` for `B : BoundDatum`. -/
noncomputable def epsSixTwo (B : BoundDatum) (n T : ℕ) (c_tau K_r : ℝ) : ℝ :=
  Catlin.C87.epsSixTwo n T c_tau B.c_viii K_r (B.C 0) (B.derivBoundMax n 2)

theorem epsSixTwo_pos (B : BoundDatum) {n : ℕ} (hn : 1 ≤ n) (T : ℕ)
    {c_tau K_r : ℝ} (hct : 0 < c_tau) (hKr : 0 < K_r) :
    0 < B.epsSixTwo n T c_tau K_r :=
  Catlin.C87.epsSixTwo_pos hn T _ hct B.c_viii_pos hKr (B.C_pos 0)

theorem epsSixTwo_lt_one (B : BoundDatum) (n : ℕ) {T : ℕ} (hT : 1 ≤ T)
    (c_tau : ℝ) {K_r : ℝ} (hKr : 0 ≤ K_r) :
    B.epsSixTwo n T c_tau K_r < 1 :=
  Catlin.C87.epsSixTwo_lt_one n hT c_tau _ B.c_viii_pos.le hKr (B.C_pos 0).le

theorem Dominates.epsSixTwo_ge {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n T : ℕ)
    {ct₁ ct₂ Kr₁ Kr₂ : ℝ} (hct₂ : 0 ≤ ct₂) (hKr₁ : 0 < Kr₁)
    (hct : ct₂ ≤ ct₁) (hKr : Kr₁ ≤ Kr₂) :
    B₂.epsSixTwo n T ct₂ Kr₂ ≤ B₁.epsSixTwo n T ct₁ Kr₁ :=
  epsSixTwo_mono_anti n T hct₂ B₂.c_viii_pos.le hKr₁ (B₁.C_pos 0)
    (B₁.derivBoundMax_pos n 2).le hct hdom.c_viii_ge hKr (hdom.C_le 0)
    (hdom.derivBoundMax_le n 2)

end BoundDatum

namespace ScaleData

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Pivot threshold `ε_{6.2}(n, S.T, D.c_tau, B.c_viii, K_r, B.C 0, B^*_2)` for `D : ScaleData`
(`c87:prop:6.2` (H4)). -/
noncomputable def epsSixTwo (D : ScaleData S B p v) (K_r : ℝ) : ℝ :=
  B.epsSixTwo n S.T D.c_tau K_r

theorem epsSixTwo_pos (D : ScaleData S B p v) {K_r : ℝ} (hKr : 0 < K_r) :
    0 < D.epsSixTwo K_r :=
  B.epsSixTwo_pos S.one_le_n S.T D.c_tau_pos hKr

theorem epsSixTwo_lt_one (D : ScaleData S B p v) {K_r : ℝ} (hKr : 0 ≤ K_r) :
    D.epsSixTwo K_r < 1 :=
  B.epsSixTwo_lt_one n S.one_le_T D.c_tau hKr

end ScaleData

end Catlin.C87

import Catlin.C87.W7a2.Sec5Standing

/-!
# Catlin.C87.W7a2.DeltaFiveOne

The smallness threshold `δ_{5.1}(n, q, T, B^*_T, C_x) > 0` and its four consequences `(T1)`–`(T4)`
(blueprint definition `c87:def:delta51`, Catlin 1987, §5):

* `deltaFiveOne n q T Bstar Cx`: minimum of `(4 (2q)^T B^*_T)^{-T}`,
  `(m_T / (2 C_ct))^{T^{n+1}}`, `C_ct^{-T} / (2 C_x)`, and `C_ct^{-T²}`, where
  `m_T = mOfBstar Bstar = min(1, 1 / B^*_T)` and `C_ct = contactConst q T = 2 T^{2q}`.
* `BoundDatum.deltaFiveOne B n q T` and `Sec5Standing.deltaFiveOne`: bound-datum and standing-data
  specializations.
* Strict positivity `0 < deltaFiveOne`, upper bound `deltaFiveOne ≤ 1 / 2 < 1`, antimonotonicity in
  `BoundDatum.Dominates`, and all four threshold inequalities `deltaFiveOne_T1`–`deltaFiveOne_T4`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:def:delta51] The smallness threshold `δ_{5.1}(n, q, T, B^*_T, C_x) > 0`, defined as the
minimum of `(4 (2q)^T B^*_T)^{-T}`, `(m_T / (2 C_ct))^{T^{n+1}}`, `C_ct^{-T} / (2 C_x)`, and
`C_ct^{-T²}`, where `m_T = min(1, 1 / B^*_T)` and `C_ct = 2 T^{2q}` (Catlin 1987, §5). -/
noncomputable def deltaFiveOne (n q T : ℕ) (Bstar Cx : ℝ) : ℝ :=
  min
    (min (((4 * (2 * (q : ℝ)) ^ T * Bstar) ^ T)⁻¹)
         ((mOfBstar Bstar / (2 * contactConst q T)) ^ (T ^ (n + 1))))
    (min ((contactConst q T ^ T)⁻¹ / (2 * Cx))
         ((contactConst q T ^ (T ^ 2))⁻¹))

section DeltaFiveOneAPI

theorem deltaFiveOne_le_first (n q T : ℕ) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx ≤ ((4 * (2 * (q : ℝ)) ^ T * Bstar) ^ T)⁻¹ :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem deltaFiveOne_le_second (n q T : ℕ) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx ≤
      (mOfBstar Bstar / (2 * contactConst q T)) ^ (T ^ (n + 1)) :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem deltaFiveOne_le_third (n q T : ℕ) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx ≤ (contactConst q T ^ T)⁻¹ / (2 * Cx) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem deltaFiveOne_le_fourth (n q T : ℕ) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx ≤ (contactConst q T ^ (T ^ 2))⁻¹ :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Strict positivity `0 < δ_{5.1}(n, q, T, B^*_T, C_x)` whenever `1 ≤ q`, `1 ≤ T`, `0 < B^*_T`,
and `0 < C_x` (`c87:def:delta51`). -/
theorem deltaFiveOne_pos (n : ℕ) {q T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T)
    {Bstar Cx : ℝ} (hB : 0 < Bstar) (hCx : 0 < Cx) :
    0 < deltaFiveOne n q T Bstar Cx := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_pos : 0 < mOfBstar Bstar := mOfBstar_pos hB
  have hCct_pos : 0 < contactConst q T := contactConst_pos q hT
  unfold deltaFiveOne
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
  · exact inv_pos.mpr (pow_pos (mul_pos (mul_pos (by norm_num) (pow_pos (mul_pos zero_lt_two hq_pos) T)) hB) T)
  · exact pow_pos (div_pos hm_pos (mul_pos zero_lt_two hCct_pos)) _
  · exact div_pos (inv_pos.mpr (pow_pos hCct_pos T)) (mul_pos zero_lt_two hCx)
  · exact inv_pos.mpr (pow_pos hCct_pos _)

/-- Upper bound `δ_{5.1} ≤ 1 / 2` whenever `1 ≤ T`. -/
theorem deltaFiveOne_le_half (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx ≤ 1 / 2 := by
  have hCct : 2 ≤ contactConst q T := two_le_contactConst q hT
  have hT2 : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
  have hpow : (2 : ℝ) ≤ contactConst q T ^ (T ^ 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ contactConst q T ^ 1 := pow_le_pow_left₀ (by norm_num) hCct 1
      _ ≤ contactConst q T ^ (T ^ 2) :=
          pow_le_pow_right₀ (by linarith) hT2
  have hinv : (contactConst q T ^ (T ^ 2))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  exact (deltaFiveOne_le_fourth n q T Bstar Cx).trans hinv

theorem deltaFiveOne_lt_one (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) (Bstar Cx : ℝ) :
    deltaFiveOne n q T Bstar Cx < 1 :=
  lt_of_le_of_lt (deltaFiveOne_le_half n q hT Bstar Cx) (by norm_num)

private theorem rpow_le_of_le_pow {δ a : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hN : 1 ≤ N) (hle : δ ≤ a ^ N) :
    Real.rpow δ (1 / (N : ℝ)) ≤ a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h1 : δ ^ (1 / (N : ℝ)) ≤ (a ^ N) ^ (1 / (N : ℝ)) :=
    Real.rpow_le_rpow hδ hle (one_div_nonneg.mpr hN_pos.le)
  rw [← Real.rpow_natCast a N, ← Real.rpow_mul ha, mul_one_div_cancel hN_pos.ne',
    Real.rpow_one] at h1
  exact h1

/-- Consequence `(T1)` of `c87:def:delta51`: if `0 ≤ δ₀ ≤ δ_{5.1}`, then
`(2q)^T B^*_T δ₀^{1/T} ≤ 1/4`. -/
theorem deltaFiveOne_T1 {n q T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T)
    {Bstar Cx δ₀ : ℝ} (hB : 0 < Bstar) (hδ₀_nn : 0 ≤ δ₀)
    (hδ₀ : δ₀ ≤ deltaFiveOne n q T Bstar Cx) :
    (2 * (q : ℝ)) ^ T * Bstar * Real.rpow δ₀ (1 / (T : ℝ)) ≤ 1 / 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set K : ℝ := (2 * (q : ℝ)) ^ T * Bstar
  have hK_pos : 0 < K := mul_pos (pow_pos (mul_pos zero_lt_two hq_pos) T) hB
  have h4K_pos : 0 < 4 * K := by linarith
  have hle_pow : δ₀ ≤ (4 * K)⁻¹ ^ T := by
    have h1 := hδ₀.trans (deltaFiveOne_le_first n q T Bstar Cx)
    have hrew : 4 * (2 * (q : ℝ)) ^ T * Bstar = 4 * K := by dsimp [K]; ring
    rwa [hrew, ← inv_pow] at h1
  have hrpow : Real.rpow δ₀ (1 / (T : ℝ)) ≤ (4 * K)⁻¹ :=
    rpow_le_of_le_pow hδ₀_nn (inv_nonneg.mpr h4K_pos.le) hT hle_pow
  calc K * Real.rpow δ₀ (1 / (T : ℝ))
      ≤ K * (4 * K)⁻¹ := mul_le_mul_of_nonneg_left hrpow hK_pos.le
    _ = 1 / 4 := by
        have hK_ne : K ≠ 0 := hK_pos.ne'
        field_simp

/-- Consequence `(T2)` of `c87:def:delta51`: if `0 ≤ δ₀ ≤ δ_{5.1}`, then
`δ₀^{1 / T^{n+1}} < m_T / C_ct`. -/
theorem deltaFiveOne_T2 {n q T : ℕ} (hT : 1 ≤ T)
    {Bstar Cx δ₀ : ℝ} (hB : 0 < Bstar) (hδ₀_nn : 0 ≤ δ₀)
    (hδ₀ : δ₀ ≤ deltaFiveOne n q T Bstar Cx) :
    Real.rpow δ₀ (1 / ((T ^ (n + 1) : ℕ) : ℝ)) < mOfBstar Bstar / contactConst q T := by
  have hm_pos : 0 < mOfBstar Bstar := mOfBstar_pos hB
  have hCct_pos : 0 < contactConst q T := contactConst_pos q hT
  have hN : 1 ≤ T ^ (n + 1) := Nat.one_le_pow (n + 1) T hT
  set a : ℝ := mOfBstar Bstar / (2 * contactConst q T)
  have ha_pos : 0 < a := div_pos hm_pos (mul_pos zero_lt_two hCct_pos)
  have hle_pow : δ₀ ≤ a ^ (T ^ (n + 1)) :=
    hδ₀.trans (deltaFiveOne_le_second n q T Bstar Cx)
  have hrpow : Real.rpow δ₀ (1 / ((T ^ (n + 1) : ℕ) : ℝ)) ≤ a :=
    rpow_le_of_le_pow hδ₀_nn ha_pos.le hN hle_pow
  have hlt : a < mOfBstar Bstar / contactConst q T := by
    have hq_pos : 0 < mOfBstar Bstar / contactConst q T := div_pos hm_pos hCct_pos
    have ha_eq : a = (mOfBstar Bstar / contactConst q T) / 2 := by
      dsimp [a]; ring
    linarith
  exact lt_of_le_of_lt hrpow hlt

/-- Real-exponent variant `δ₀^{T^{-(n+1)}} < m_T / C_ct` of `(T2)`. -/
theorem deltaFiveOne_T2_rpow {n q T : ℕ} (hT : 1 ≤ T)
    {Bstar Cx δ₀ : ℝ} (hB : 0 < Bstar) (hδ₀_nn : 0 ≤ δ₀)
    (hδ₀ : δ₀ ≤ deltaFiveOne n q T Bstar Cx) :
    Real.rpow δ₀ (Real.rpow (T : ℝ) (-((n + 1 : ℕ) : ℝ))) <
      mOfBstar Bstar / contactConst q T := by
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hexp : (T : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = 1 / ((T ^ (n + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_neg hT_nn, Real.rpow_natCast, Nat.cast_pow, one_div]
  change Real.rpow δ₀ ((T : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) < _
  rw [hexp]
  exact deltaFiveOne_T2 hT hB hδ₀_nn hδ₀

/-- Consequence `(T3)` of `c87:def:delta51`: if `δ₀ ≤ δ_{5.1}`, then `δ₀ < C_ct^{-T} / C_x`. -/
theorem deltaFiveOne_T3 {n q T : ℕ} (hT : 1 ≤ T)
    {Bstar Cx δ₀ : ℝ} (hCx : 0 < Cx)
    (hδ₀ : δ₀ ≤ deltaFiveOne n q T Bstar Cx) :
    δ₀ < (contactConst q T ^ T)⁻¹ / Cx := by
  have hCct_pos : 0 < contactConst q T := contactConst_pos q hT
  have hrhs_pos : 0 < (contactConst q T ^ T)⁻¹ / Cx :=
    div_pos (inv_pos.mpr (pow_pos hCct_pos T)) hCx
  have hle : δ₀ ≤ ((contactConst q T ^ T)⁻¹ / Cx) / 2 := by
    calc δ₀ ≤ (contactConst q T ^ T)⁻¹ / (2 * Cx) :=
          hδ₀.trans (deltaFiveOne_le_third n q T Bstar Cx)
      _ = ((contactConst q T ^ T)⁻¹ / Cx) / 2 := by ring
  linarith

/-- Consequence `(T4)` of `c87:def:delta51`: if `0 ≤ δ₀ ≤ δ_{5.1}`, then
`C_ct δ₀^{1 / T²} ≤ 1`. -/
theorem deltaFiveOne_T4 {n q T : ℕ} (hT : 1 ≤ T)
    {Bstar Cx δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀)
    (hδ₀ : δ₀ ≤ deltaFiveOne n q T Bstar Cx) :
    contactConst q T * Real.rpow δ₀ (1 / ((T : ℝ) ^ 2)) ≤ 1 := by
  have hCct_pos : 0 < contactConst q T := contactConst_pos q hT
  have hT2 : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
  have hle_pow : δ₀ ≤ (contactConst q T)⁻¹ ^ (T ^ 2) := by
    have h1 := hδ₀.trans (deltaFiveOne_le_fourth n q T Bstar Cx)
    rwa [← inv_pow] at h1
  have hrpow : Real.rpow δ₀ (1 / ((T ^ 2 : ℕ) : ℝ)) ≤ (contactConst q T)⁻¹ :=
    rpow_le_of_le_pow hδ₀_nn (inv_nonneg.mpr hCct_pos.le) hT2 hle_pow
  rw [Nat.cast_pow] at hrpow
  calc contactConst q T * Real.rpow δ₀ (1 / ((T : ℝ) ^ 2))
      ≤ contactConst q T * (contactConst q T)⁻¹ :=
        mul_le_mul_of_nonneg_left hrpow hCct_pos.le
    _ = 1 := mul_inv_cancel₀ hCct_pos.ne'

/-- Antimonotonicity of `deltaFiveOne` in `(Bstar, Cx)`. -/
theorem deltaFiveOne_anti (n q T : ℕ) {B₁ B₂ Cx₁ Cx₂ : ℝ}
    (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) (hCx₁ : 0 < Cx₁) (hCx : Cx₁ ≤ Cx₂) :
    deltaFiveOne n q T B₂ Cx₂ ≤ deltaFiveOne n q T B₁ Cx₁ := by
  unfold deltaFiveOne
  refine min_le_min (min_le_min ?_ ?_) (min_le_min ?_ le_rfl)
  · by_cases hq0 : q = 0
    · subst hq0
      by_cases hT0 : T = 0 <;> simp [hT0]
    · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
      have hpos1 : 0 < (4 * (2 * (q : ℝ)) ^ T * B₁) ^ T := by positivity
      have hpow : (4 * (2 * (q : ℝ)) ^ T * B₁) ^ T ≤ (4 * (2 * (q : ℝ)) ^ T * B₂) ^ T := by
        refine pow_le_pow_left₀ (by positivity) ?_ T
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      exact inv_anti₀ hpos1 hpow
  · have hm : mOfBstar B₂ ≤ mOfBstar B₁ := mOfBstar_anti hB₁ hB
    have hnn_den : 0 ≤ 2 * contactConst q T := by
      have := contactConst_nonneg q T; linarith
    have hm_pos₂ : 0 ≤ mOfBstar B₂ := (mOfBstar_pos (lt_of_lt_of_le hB₁ hB)).le
    exact pow_le_pow_left₀ (div_nonneg hm_pos₂ hnn_den)
      (div_le_div_of_nonneg_right hm hnn_den) _
  · have hnn_num : 0 ≤ (contactConst q T ^ T)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (contactConst_nonneg q T) T)
    exact div_le_div_of_nonneg_left hnn_num (mul_pos zero_lt_two hCx₁) (by linarith [hCx])

end DeltaFiveOneAPI

namespace BoundDatum

/-- Smallness threshold `δ_{5.1}(n, q, T, B^*_T, B.C_x)` associated to `B : BoundDatum`
(`c87:def:delta51`). -/
noncomputable def deltaFiveOne (B : BoundDatum) (n q T : ℕ) : ℝ :=
  Catlin.C87.deltaFiveOne n q T (B.derivBoundMax n T) B.C_x

theorem deltaFiveOne_pos (B : BoundDatum) (n : ℕ) {q T : ℕ} (hq : 1 ≤ q) (hT : 1 ≤ T) :
    0 < B.deltaFiveOne n q T :=
  Catlin.C87.deltaFiveOne_pos n hq hT (B.derivBoundMax_pos n T) B.C_x_pos

theorem deltaFiveOne_lt_one (B : BoundDatum) (n q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    B.deltaFiveOne n q T < 1 :=
  Catlin.C87.deltaFiveOne_lt_one n q hT _ _

theorem Dominates.deltaFiveOne_ge {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n q T : ℕ) :
    B₂.deltaFiveOne n q T ≤ B₁.deltaFiveOne n q T :=
  deltaFiveOne_anti n q T (B₁.derivBoundMax_pos n T) (hdom.derivBoundMax_le n T)
    B₁.C_x_pos hdom.C_x_le

end BoundDatum

namespace Sec5Standing

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Smallness threshold `δ_{5.1}` for `H : Sec5Standing S B p v` (`c87:def:delta51`). -/
noncomputable def deltaFiveOne (_ : Sec5Standing S B p v) : ℝ :=
  B.deltaFiveOne n S.q S.T

theorem deltaFiveOne_pos (H : Sec5Standing S B p v) : 0 < H.deltaFiveOne :=
  B.deltaFiveOne_pos n S.one_le_q S.one_le_T

theorem deltaFiveOne_lt_one (H : Sec5Standing S B p v) : H.deltaFiveOne < 1 :=
  B.deltaFiveOne_lt_one n S.q S.one_le_T

end Sec5Standing

end Catlin.C87

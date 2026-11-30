import Mathlib
import Catlin.C87.W7a1.Notation
import Catlin.C87.W6c.TNotation

/-!
# Catlin.C87.W7a1.T0

The exponent `T'` and the positive integers `T₀` and `T` shared across chapters `W6`, `W7a`, `W7b`,
and `W8` (blueprint convention `c87:conv:W7a-T0`, Catlin 1987 (4.2), p. 156), reusing
`Catlin.C87.W6.TNotation` (`Catlin/C87/W6c/TNotation.lean`) directly by definitional equality:

1. `TPrimeOfD D n q = W6.thm34T' n q D = (D / 2) ^ (n - q)` and
   `TPrime r z₀ q = (W6.TNotation.ofDq r z₀ q).T'`.
2. `T0OfD D n q = W6.thm34T0 n q D = ⌊2 (D / 2) ^ (n - q) + 1⌋₊` and
   `T0 r z₀ q = (W6.TNotation.ofDq r z₀ q).T₀` (Catlin's integer `T'` of (4.2); since
   `(Dq r z₀ q).toReal ≥ 0`, `2 T' + 1 ≥ 1`, so `Nat.floor` and `Int.floor` coincide and
   `1 ≤ T0 r z₀ q` holds unconditionally).
3. `TOfT0 T₀ n = T₀ + n`, `TOfD D n q = W6.thm34T n q D = T0OfD D n q + n`, and
   `T r z₀ q = (W6.TNotation.ofDq r z₀ q).T = T0 r z₀ q + n`.
4. `T0Params n q T₀ T`: bundled standing chapter hypotheses for `W7a` (`2 ≤ n`, `1 ≤ q ≤ n`,
   `1 ≤ T₀`, `T = T₀ + n`, implying `3 ≤ T`), instantiated from `Dq` via `T0Params.of_Dq`.
-/

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W7a

/-- Real exponent `T' := (D / 2)^{n - q}` from a real type value `D` (`c87:conv:W7a-T0` (1),
reusing `W6.thm34T'`). -/
noncomputable def TPrimeOfD (D : ℝ) (n q : ℕ) : ℝ :=
  W6.thm34T' n q D

/-- Real exponent `T' := (D_q(z₀) / 2)^{n - q}` (`c87:conv:W7a-T0` (1), reusing
`W6.TNotation.ofDq`). -/
noncomputable def TPrime {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℝ :=
  (W6.TNotation.ofDq r z₀ q).T'

/-- Integer `T₀ := ⌊2 (D / 2)^{n - q} + 1⌋₊` from a real value `D` (`c87:conv:W7a-T0` (2),
reusing `W6.thm34T0`). -/
noncomputable def T0OfD (D : ℝ) (n q : ℕ) : ℕ :=
  W6.thm34T0 n q D

/-- [c87:conv:W7a-T0] The positive integer `T₀ := ⌊2 (D_q(z₀) / 2)^{n - q} + 1⌋` (Catlin's `T'` of
(4.2), shared across chapters W6, W7a, W7b, and W8). -/
noncomputable def T0 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℕ :=
  (W6.TNotation.ofDq r z₀ q).T₀

/-- Jet truncation order `T := T₀ + n` from an integer `T₀` (`c87:conv:W7a-T0` (3)). -/
def TOfT0 (T₀ n : ℕ) : ℕ :=
  T₀ + n

/-- Jet truncation order `T := T₀ + n` from a real value `D` (`c87:conv:W7a-T0` (3), reusing
`W6.thm34T`). -/
noncomputable def TOfD (D : ℝ) (n q : ℕ) : ℕ :=
  W6.thm34T n q D

/-- Jet truncation order `T := T₀ + n` associated to `(r, z₀, q)` (`c87:conv:W7a-T0` (3), reusing
`W6.TNotation.ofDq`). -/
noncomputable def T {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℕ :=
  (W6.TNotation.ofDq r z₀ q).T

/-- Bundled parameter convention of `c87:conv:W7a-T0` for chapters `W7a1`–`W7a3`:
`2 ≤ n`, `1 ≤ q ≤ n`, `1 ≤ T₀`, and `T = T₀ + n`. -/
structure T0Params (n q T₀ T : ℕ) : Prop extends Notation n q where
  /-- Positivity `1 ≤ T₀`. -/
  one_le_T0 : 1 ≤ T₀
  /-- Defining relation `T = T₀ + n`. -/
  T_eq : T = T₀ + n

section API

theorem TPrimeOfD_eq (D : ℝ) (n q : ℕ) : TPrimeOfD D n q = (D / 2) ^ (n - q) := rfl

theorem TPrime_eq {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    TPrime r z₀ q = TPrimeOfD (Dq r z₀ q).toReal n q := rfl

theorem T0OfD_eq (D : ℝ) (n q : ℕ) :
    T0OfD D n q = Nat.floor (2 * TPrimeOfD D n q + 1) := rfl

theorem T0_eq {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    T0 r z₀ q = T0OfD (Dq r z₀ q).toReal n q := rfl

theorem TOfD_eq (D : ℝ) (n q : ℕ) : TOfD D n q = T0OfD D n q + n := rfl

theorem T_eq_add {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    T r z₀ q = T0 r z₀ q + n := rfl

/-- Definitional bridge `W7a.T0 = (W6.TNotation.ofDq r z₀ q).T₀` (`c87:conv:W6-T-notation` ↔
`c87:conv:W7a-T0`). -/
theorem T0_eq_w6_ofDq {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    T0 r z₀ q = (W6.TNotation.ofDq r z₀ q).T₀ := rfl

/-- Definitional bridge `W7a.T = (W6.TNotation.ofDq r z₀ q).T`. -/
theorem T_eq_w6_ofDq {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    T r z₀ q = (W6.TNotation.ofDq r z₀ q).T := rfl

theorem TPrimeOfD_nonneg {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    0 ≤ TPrimeOfD D n q :=
  W6.thm34T'_nonneg hD

theorem TPrime_nonneg {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    0 ≤ TPrime r z₀ q :=
  (W6.TNotation.ofDq r z₀ q).T'_nonneg

@[simp] theorem TPrimeOfD_of_ge (D : ℝ) {n q : ℕ} (hq : n ≤ q) :
    TPrimeOfD D n q = 1 :=
  W6.thm34T'_of_ge hq D

theorem one_le_two_mul_TPrimeOfD_add_one {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    1 ≤ 2 * TPrimeOfD D n q + 1 := by
  have hnn := TPrimeOfD_nonneg hD n q
  linarith

theorem one_le_T0OfD {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    1 ≤ T0OfD D n q :=
  W6.one_le_thm34T0 hD

theorem one_le_T0 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    1 ≤ T0 r z₀ q :=
  (W6.TNotation.ofDq r z₀ q).one_le_T₀

/-- Exact agreement between `Nat.floor` in `T0OfD` and `Int.floor` for `0 ≤ D`. -/
theorem intCast_T0OfD_eq_floor {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    (T0OfD D n q : ℤ) = Int.floor (2 * TPrimeOfD D n q + 1) :=
  W6.intCast_thm34T0 hD

/-- Exact agreement between `(T0 r z₀ q : ℤ)` and `⌊2 T' + 1⌋` (`Int.floor`). -/
theorem intCast_T0_eq_floor {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    (T0 r z₀ q : ℤ) = Int.floor (2 * TPrime r z₀ q + 1) :=
  (W6.TNotation.ofDq r z₀ q).intCast_T₀

/-- Strict gap `2 T' < T₀`, used in `c87:aux:W6-thm34-uniform` to pass from `2 T' + ε` to `T₀`. -/
theorem two_mul_TPrimeOfD_lt_T0OfD {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    2 * TPrimeOfD D n q < (T0OfD D n q : ℝ) := by
  have hpos := W6.thm34Eps0_pos (n := n) (q := q) hD
  have hsum := W6.two_mul_thm34T'_add_thm34Eps0 n q D
  change 2 * W6.thm34T' n q D < (W6.thm34T0 n q D : ℝ)
  linarith

theorem T0OfD_le_two_mul_TPrimeOfD_add_one {D : ℝ} (hD : 0 ≤ D) (n q : ℕ) :
    (T0OfD D n q : ℝ) ≤ 2 * TPrimeOfD D n q + 1 := by
  have hpos : 0 ≤ 2 * TPrimeOfD D n q + 1 := by
    linarith [one_le_two_mul_TPrimeOfD_add_one hD n q]
  exact Nat.floor_le hpos

theorem two_mul_TPrime_lt_T0 {n : ℕ} (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    2 * TPrime r z₀ q < (T0 r z₀ q : ℝ) :=
  two_mul_TPrimeOfD_lt_T0OfD ENNReal.toReal_nonneg n q

theorem T0OfD_mono_D {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) (n q : ℕ) :
    T0OfD D₁ n q ≤ T0OfD D₂ n q := by
  rw [T0OfD_eq, T0OfD_eq]
  apply Nat.floor_mono
  have hp : TPrimeOfD D₁ n q ≤ TPrimeOfD D₂ n q := by
    rw [TPrimeOfD_eq, TPrimeOfD_eq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith

@[simp] theorem T0OfD_zero {n q : ℕ} (hq : q < n) :
    T0OfD 0 n q = 1 := by
  have hsub : n - q ≠ 0 := Nat.sub_ne_zero_of_lt hq
  rw [T0OfD_eq, TPrimeOfD_eq]
  simp [zero_pow hsub]

@[simp] theorem T0OfD_of_ge (D : ℝ) {n q : ℕ} (hq : n ≤ q) :
    T0OfD D n q = 3 :=
  W6.thm34T0_of_ge hq D

/-- Junk-value formula when `Dq r z₀ q = ⊤`: `(⊤ : ℝ≥0∞).toReal = 0`, so `T0 = 1` for `q < n`
and `T0 = 3` for `n ≤ q`. -/
theorem T0_of_Dq_eq_top {n q : ℕ} {r : Cn n → ℝ} {z₀ : Cn n} (htop : Dq r z₀ q = ⊤) :
    T0 r z₀ q = if q < n then 1 else 3 := by
  rw [T0_eq, htop, ENNReal.toReal_top]
  by_cases hlt : q < n
  · simp [hlt, T0OfD_zero hlt]
  · simp [hlt, T0OfD_of_ge 0 (Nat.le_of_not_lt hlt)]

theorem three_le_T_of_two_le {n : ℕ} (hn : 2 ≤ n) (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    3 ≤ T r z₀ q :=
  (W6.TNotation.ofDq r z₀ q).three_le_T hn

namespace T0Params

variable {n q T₀ T : ℕ}

theorem three_le_T (h : T0Params n q T₀ T) : 3 ≤ T := by
  have hn := h.two_le_n
  have h0 := h.one_le_T0
  have heq := h.T_eq
  omega

theorem two_le_T (h : T0Params n q T₀ T) : 2 ≤ T :=
  Nat.le_trans (by decide : 2 ≤ 3) h.three_le_T

theorem one_le_T (h : T0Params n q T₀ T) : 1 ≤ T :=
  Nat.le_trans (by decide : 1 ≤ 3) h.three_le_T

theorem T_pos (h : T0Params n q T₀ T) : 0 < T :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one h.one_le_T

theorem n_lt_T (h : T0Params n q T₀ T) : n < T := by
  have h0 := h.one_le_T0
  have heq := h.T_eq
  omega

/-- Canonical instantiation of `T0Params` from `T0 r z₀ q` and `T r z₀ q` (`c87:conv:W7a-T0`). -/
theorem of_Dq (hnot : Notation n q) (r : Cn n → ℝ) (z₀ : Cn n) :
    T0Params n q (Catlin.C87.W7a.T0 r z₀ q) (Catlin.C87.W7a.T r z₀ q) :=
  { toNotation := hnot
    one_le_T0 := Catlin.C87.W7a.one_le_T0 r z₀ q
    T_eq := rfl }

end T0Params

end API

end Catlin.C87.W7a

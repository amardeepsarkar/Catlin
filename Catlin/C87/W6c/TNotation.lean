import Catlin.C87.W6c.Thm34Setting

/-!
# Catlin.C87.W6c.TNotation

Exponent notation relating Chapter W6's real exponent `T'` and integer `N = T''` to the integers
`T₀` and `T` of §§4–8 (blueprint convention `c87:conv:W6-T-notation` and `c87:conv:W7a-T0`;
Catlin 1987, §§3–4, pp. 148, 157).

* Standalone functions for `n, q : ℕ` and `D : ℝ`:
  `thm34T0 n q D = ⌊2 * thm34T' n q D + 1⌋₊` (Catlin's integer `T'` of (4.2)),
  `thm34T n q D = thm34T0 n q D + n`, and
  `thm34Eps0 n q D = (thm34T0 n q D : ℝ) - 2 * thm34T' n q D`.
* Primary structure `Catlin.C87.W6.TNotation n q` packaging `D ≥ 0` together with projections
  `T'`, `N` (`T''`), `T₀`, `T`, and `ε₀ ∈ Set.Ioc 0 1` satisfying `2 * T' + ε₀ = (T₀ : ℝ)`.
* Bridges from `Catlin.C87.Dq` (`TNotation.ofDq`) and `thm34Setting` (`toTNotation`, `withEps0`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-! ### Standalone exponent functions of convention `c87:conv:W6-T-notation` -/

/-- The integer `T₀ := ⌊2 * T' + 1⌋₊ = ⌊2 * (D / 2) ^ (n - q) + 1⌋₊` of `c87:conv:W6-T-notation`
and `c87:aux:W6-thm34-uniform` (denoted `T'` in Catlin's (4.2)). -/
noncomputable def thm34T0 (n q : ℕ) (D : ℝ) : ℕ :=
  ⌊2 * thm34T' n q D + 1⌋₊

/-- The shifted integer `T := T₀ + n` of `c87:conv:W6-T-notation` and `c87:conv:W7a-T0`. -/
noncomputable def thm34T (n q : ℕ) (D : ℝ) : ℕ :=
  thm34T0 n q D + n

/-- The canonical slack `ε₀ := (T₀ : ℝ) - 2 * T'` satisfying `ε₀ ∈ Set.Ioc 0 1` and
`2 * T' + ε₀ = T₀` (`c87:conv:W6-T-notation`, Step 1 of `c87:aux:W6-thm34-uniform`). -/
noncomputable def thm34Eps0 (n q : ℕ) (D : ℝ) : ℝ :=
  (thm34T0 n q D : ℝ) - 2 * thm34T' n q D

section StandaloneTNotationAPI

theorem thm34T0_def (n q : ℕ) (D : ℝ) :
    thm34T0 n q D = ⌊2 * thm34T' n q D + 1⌋₊ := rfl

theorem thm34T0_eq_floor_pow (n q : ℕ) (D : ℝ) :
    thm34T0 n q D = ⌊2 * (D / 2) ^ (n - q) + 1⌋₊ := rfl

theorem thm34T_def (n q : ℕ) (D : ℝ) :
    thm34T n q D = thm34T0 n q D + n := rfl

theorem thm34Eps0_def (n q : ℕ) (D : ℝ) :
    thm34Eps0 n q D = (thm34T0 n q D : ℝ) - 2 * thm34T' n q D := rfl

@[simp] theorem two_mul_thm34T'_add_thm34Eps0 (n q : ℕ) (D : ℝ) :
    2 * thm34T' n q D + thm34Eps0 n q D = (thm34T0 n q D : ℝ) := by
  rw [thm34Eps0]
  ring

theorem thm34T0_eq_floor_two_thm34T'_add_one {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    thm34T0 n q D = ⌊2 * thm34T' n q D⌋₊ + 1 := by
  have hnn : 0 ≤ 2 * thm34T' n q D := by linarith [thm34T'_nonneg (n := n) (q := q) hD]
  exact Nat.floor_add_one hnn

theorem one_le_thm34T0 {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) : 1 ≤ thm34T0 n q D := by
  rw [thm34T0_eq_floor_two_thm34T'_add_one hD]
  exact Nat.le_add_left 1 _

theorem thm34T0_pos {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) : 0 < thm34T0 n q D :=
  lt_of_lt_of_le Nat.one_pos (one_le_thm34T0 hD)

theorem intCast_thm34T0 {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    (thm34T0 n q D : ℤ) = ⌊2 * thm34T' n q D + 1⌋ :=
  Int.natCast_floor_eq_floor (by linarith [thm34T'_nonneg (n := n) (q := q) hD])

theorem n_add_one_le_thm34T {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    n + 1 ≤ thm34T n q D := by
  have h1 := one_le_thm34T0 (n := n) (q := q) hD
  dsimp [thm34T]
  omega

theorem three_le_thm34T {n q : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 0 ≤ D) :
    3 ≤ thm34T n q D := by
  have h := n_add_one_le_thm34T (n := n) (q := q) hD
  omega

theorem two_mul_thm34N_add_one_le_thm34T0 {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    2 * thm34N n q D + 1 ≤ thm34T0 n q D := by
  have harg_nn : 0 ≤ 2 * thm34T' n q D + 1 := by
    linarith [thm34T'_nonneg (n := n) (q := q) hD]
  rw [thm34T0, Nat.le_floor_iff harg_nn]
  have hle := thm34N_le_thm34T' (n := n) (q := q) hD
  push_cast
  linarith

theorem thm34T0_le_two_mul_thm34N_add_two {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    thm34T0 n q D ≤ 2 * thm34N n q D + 2 := by
  have harg_nn : 0 ≤ 2 * thm34T' n q D + 1 := by
    linarith [thm34T'_nonneg (n := n) (q := q) hD]
  have hlt_real : 2 * thm34T' n q D + 1 < ((2 * thm34N n q D + 3 : ℕ) : ℝ) := by
    have hlt := thm34T'_lt_thm34N_add_one n q D
    push_cast
    linarith
  have hlt_nat : thm34T0 n q D < 2 * thm34N n q D + 3 :=
    (Nat.floor_lt harg_nn).mpr hlt_real
  omega

theorem thm34Eps0_pos {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) : 0 < thm34Eps0 n q D := by
  rw [thm34Eps0, thm34T0_eq_floor_two_thm34T'_add_one hD]
  have hlt : 2 * thm34T' n q D < (⌊2 * thm34T' n q D⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (2 * thm34T' n q D)
  push_cast
  linarith

theorem thm34Eps0_le_one {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) : thm34Eps0 n q D ≤ 1 := by
  rw [thm34Eps0, thm34T0]
  have hle : (⌊2 * thm34T' n q D + 1⌋₊ : ℝ) ≤ 2 * thm34T' n q D + 1 :=
    Nat.floor_le (by linarith [thm34T'_nonneg (n := n) (q := q) hD])
  linarith

theorem thm34Eps0_mem_Ioc {n q : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    thm34Eps0 n q D ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨thm34Eps0_pos hD, thm34Eps0_le_one hD⟩

@[simp] theorem thm34T0_of_ge {n q : ℕ} (hq : n ≤ q) (D : ℝ) :
    thm34T0 n q D = 3 := by
  have h3 : (2 : ℝ) * 1 + 1 = ((3 : ℕ) : ℝ) := by norm_num
  rw [thm34T0, thm34T'_of_ge hq, h3, Nat.floor_natCast]

@[simp] theorem thm34T0_self (n : ℕ) (D : ℝ) : thm34T0 n n D = 3 :=
  thm34T0_of_ge le_rfl D

@[simp] theorem thm34T_of_ge {n q : ℕ} (hq : n ≤ q) (D : ℝ) :
    thm34T n q D = 3 + n := by
  simp [thm34T, thm34T0_of_ge hq]

@[simp] theorem thm34T_self (n : ℕ) (D : ℝ) : thm34T n n D = 3 + n :=
  thm34T_of_ge le_rfl D

@[simp] theorem thm34Eps0_of_ge {n q : ℕ} (hq : n ≤ q) (D : ℝ) :
    thm34Eps0 n q D = 1 := by
  rw [thm34Eps0, thm34T0_of_ge hq, thm34T'_of_ge hq]
  norm_num

@[simp] theorem thm34Eps0_self (n : ℕ) (D : ℝ) : thm34Eps0 n n D = 1 :=
  thm34Eps0_of_ge le_rfl D

end StandaloneTNotationAPI

/-! ### Primary convention `Catlin.C87.W6.TNotation` -/

/-- [c87:conv:W6-T-notation] Exponent notation relating Chapter W6's real contact exponent
`T' = (D / 2) ^ (n - q)` and integer `N = T'' = ⌊T'⌋` to the §§4–8 integers
`T₀ = ⌊2(D / 2) ^ (n - q) + 1⌋ = ⌊2T' + 1⌋` and `T = T₀ + n`, with slack `ε₀ = T₀ - 2T'` in
`Set.Ioc 0 1` satisfying `T₀ = 2T' + ε₀`. -/
@[ext] structure TNotation (n q : ℕ) where
  /-- Nonnegative real value `D` of the `q`-type `D_q(z₀)`. -/
  D : ℝ
  /-- Nonnegativity `0 ≤ D`. -/
  D_nonneg : 0 ≤ D

namespace TNotation

variable {n q : ℕ}

/-- Canonical `TNotation n q` attached to `Catlin.C87.Dq r z₀ q` (`D := (Dq r z₀ q).toReal`). -/
noncomputable def ofDq (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : TNotation n q where
  D := (Catlin.C87.Dq r z₀ q).toReal
  D_nonneg := ENNReal.toReal_nonneg

@[simp] theorem D_ofDq (r : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) :
    (ofDq r z₀ q).D = (Catlin.C87.Dq r z₀ q).toReal := rfl

section Projections

variable (tn : TNotation n q)

/-- Chapter W6 real exponent `T' := (D / 2) ^ (n - q)`. -/
noncomputable def T' : ℝ :=
  thm34T' n q tn.D

/-- Chapter W6 integer part `N := ⌊T'⌋₊` (Catlin's `T''`). -/
noncomputable def N : ℕ :=
  thm34N n q tn.D

/-- Alias `T''` for `N = ⌊T'⌋₊`. -/
noncomputable abbrev T'' : ℕ :=
  tn.N

/-- The §§4–8 integer exponent `T₀ := ⌊2 * T' + 1⌋₊` (Catlin's `T'` of (4.2)). -/
noncomputable def T₀ : ℕ :=
  thm34T0 n q tn.D

/-- Shifted integer `T := T₀ + n`. -/
noncomputable def T : ℕ :=
  thm34T n q tn.D

/-- Canonical slack `ε₀ := (T₀ : ℝ) - 2 * T'` in `Set.Ioc 0 1`. -/
noncomputable def ε₀ : ℝ :=
  thm34Eps0 n q tn.D

theorem T'_eq : tn.T' = (tn.D / 2) ^ (n - q) := rfl

theorem N_eq : tn.N = ⌊tn.T'⌋₊ := rfl

theorem T₀_eq : tn.T₀ = ⌊2 * tn.T' + 1⌋₊ := rfl

theorem T₀_eq_floor_pow : tn.T₀ = ⌊2 * (tn.D / 2) ^ (n - q) + 1⌋₊ := rfl

theorem T_eq : tn.T = tn.T₀ + n := rfl

theorem ε₀_eq : tn.ε₀ = (tn.T₀ : ℝ) - 2 * tn.T' := rfl

theorem T'_nonneg : 0 ≤ tn.T' :=
  thm34T'_nonneg tn.D_nonneg

theorem N_le_T' : (tn.N : ℝ) ≤ tn.T' :=
  thm34N_le_thm34T' tn.D_nonneg

theorem T'_lt_N_add_one : tn.T' < (tn.N : ℝ) + 1 :=
  thm34T'_lt_thm34N_add_one n q tn.D

theorem intCast_N : (tn.N : ℤ) = ⌊tn.T'⌋ :=
  intCast_thm34N tn.D_nonneg

theorem T₀_eq_floor_two_T'_add_one : tn.T₀ = ⌊2 * tn.T'⌋₊ + 1 :=
  thm34T0_eq_floor_two_thm34T'_add_one tn.D_nonneg

theorem one_le_T₀ : 1 ≤ tn.T₀ :=
  one_le_thm34T0 tn.D_nonneg

theorem T₀_pos : 0 < tn.T₀ :=
  thm34T0_pos tn.D_nonneg

theorem intCast_T₀ : (tn.T₀ : ℤ) = ⌊2 * tn.T' + 1⌋ :=
  intCast_thm34T0 tn.D_nonneg

theorem n_add_one_le_T : n + 1 ≤ tn.T :=
  n_add_one_le_thm34T tn.D_nonneg

theorem three_le_T (hn : 2 ≤ n) : 3 ≤ tn.T :=
  three_le_thm34T hn tn.D_nonneg

theorem two_mul_N_add_one_le_T₀ : 2 * tn.N + 1 ≤ tn.T₀ :=
  two_mul_thm34N_add_one_le_thm34T0 tn.D_nonneg

theorem T₀_le_two_mul_N_add_two : tn.T₀ ≤ 2 * tn.N + 2 :=
  thm34T0_le_two_mul_thm34N_add_two tn.D_nonneg

@[simp] theorem two_mul_T'_add_ε₀ : 2 * tn.T' + tn.ε₀ = (tn.T₀ : ℝ) :=
  two_mul_thm34T'_add_thm34Eps0 n q tn.D

theorem ε₀_pos : 0 < tn.ε₀ :=
  thm34Eps0_pos tn.D_nonneg

theorem ε₀_le_one : tn.ε₀ ≤ 1 :=
  thm34Eps0_le_one tn.D_nonneg

theorem ε₀_mem_Ioc : tn.ε₀ ∈ Set.Ioc (0 : ℝ) 1 :=
  thm34Eps0_mem_Ioc tn.D_nonneg

end Projections

end TNotation

/-! ### Bridges between `thm34Setting` and `TNotation` -/

namespace thm34Setting

variable {n q : ℕ} (S : thm34Setting n q)

/-- Extract the `TNotation n q` bundle associated to `S : thm34Setting n q`. -/
noncomputable def toTNotation : TNotation n q where
  D := S.D
  D_nonneg := S.D_nonneg

@[simp] theorem toTNotation_D : S.toTNotation.D = S.D := rfl

@[simp] theorem toTNotation_T' : S.toTNotation.T' = S.T' := rfl

@[simp] theorem toTNotation_N : S.toTNotation.N = S.N := rfl

/-- Integer exponent `T₀ = ⌊2T' + 1⌋₊` of `S`. -/
noncomputable def T₀ : ℕ :=
  S.toTNotation.T₀

/-- Shifted integer `T = T₀ + n` of `S`. -/
noncomputable def T : ℕ :=
  S.toTNotation.T

/-- Canonical slack `ε₀ = T₀ - 2T' ∈ Set.Ioc 0 1` of `S`. -/
noncomputable def ε₀ : ℝ :=
  S.toTNotation.ε₀

theorem one_le_T₀ : 1 ≤ S.T₀ :=
  S.toTNotation.one_le_T₀

theorem two_mul_T'_add_ε₀ : 2 * S.T' + S.ε₀ = (S.T₀ : ℝ) :=
  S.toTNotation.two_mul_T'_add_ε₀

theorem ε₀_mem_Ioc : S.ε₀ ∈ Set.Ioc (0 : ℝ) 1 :=
  S.toTNotation.ε₀_mem_Ioc

/-- Instantiate `thm34Setting n q` at the canonical slack `ε := ε₀ ∈ Set.Ioc 0 1` so that
`2T' + ε = T₀` (used in Step 2 of `c87:aux:W6-thm34-uniform`). -/
noncomputable def withEps0 {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ 0 r) (hDq : Catlin.C87.Dq r 0 q < ⊤)
    {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) : thm34Setting n q :=
  ofSetting hset hDq (TNotation.ofDq r 0 q).ε₀_pos hC₀ hc₀

@[simp] theorem two_mul_T'_add_ε_withEps0 {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hset : setting n q Ω U₀ 0 r) (hDq : Catlin.C87.Dq r 0 q < ⊤)
    {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    2 * (withEps0 hset hDq hC₀ hc₀).T' + (withEps0 hset hDq hC₀ hc₀).ε =
      ((TNotation.ofDq r 0 q).T₀ : ℝ) :=
  (TNotation.ofDq r 0 q).two_mul_T'_add_ε₀

end thm34Setting

end Catlin.C87.W6

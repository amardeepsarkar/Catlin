import Mathlib
import Catlin.C87.W7a1.ApproxBoundarySystem

/-!
# Catlin.C87.W7a2.Sec5Standing

Standing assumptions and derived scalar quantities for Catlin 1987, §5
(blueprint convention `c87:conv:W7a-sec5`, Catlin 1987, pp. 160–164):

* `jetCoeff f α β = wirt α β (cplx f) 0`: raw Wirtinger jet coefficient `c_{αβ} := D^α D̄^β r_1(0)`
  at the origin (without factorials, as printed on p. 160).
* `BoundDatum.derivBound B n k = B.C k + n + 2` (`B_k` of `c87:aux:W7a-derivative-bounds`) and
  `BoundDatum.derivBoundMax B n N = max_{0 ≤ k ≤ N} B_k` (`B^*_N`, giving `B^*_T` at `N = T` and
  `B^*_2` at `N = 2` in `W7a3`).
* `mOfBstar Bstar = min 1 (1 / Bstar)` and `BoundDatum.mScale B n T = mOfBstar (B.derivBoundMax n T)`
  (`m_T := min(1, 1 / B^*_T)`).
* `contactConst q T = 2 * (T : ℝ) ^ (2 * q)` (`C_ct := 2 T^{2q}`).
* `Sec5Standing S B p v`: extends `ApproxBoundarySystem S B p v` by the non-terminal dimension
  bound `v ≤ n - S.q` (`1 ≤ v` follows from `1 ≤ p + 1 ≤ v`), implying `S.q ≤ n - 1`, `v ≤ n - 1`,
  and `S.T₀ + v < S.T`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-! ### 1. Raw origin jet coefficients `c_{αβ}` and scalar constants `B_k`, `B^*_N`, `m_T`, `C_ct` -/

/-- Raw Wirtinger derivative `c_{αβ} := D^α D̄^β f(0)` at `0 ∈ ℂⁿ` without factorial denominators,
as printed on Catlin 1987, p. 160 (`c87:conv:W7a-sec5`). -/
noncomputable def jetCoeff {n : ℕ} (f : Cn n → ℝ) (α β : Fin n → ℕ) : ℂ :=
  wirt α β (cplx f) 0

@[simp] theorem jetCoeff_zero_zero {n : ℕ} (f : Cn n → ℝ) :
    jetCoeff f 0 0 = (f 0 : ℂ) := by
  simp [jetCoeff, wirt_zero, cplx]

@[simp] theorem norm_jetCoeff_zero_zero {n : ℕ} (f : Cn n → ℝ) :
    ‖jetCoeff f 0 0‖ = |f 0| := by
  simp [jetCoeff_zero_zero]

@[simp] theorem jetCoeff_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    jetCoeff (0 : Cn n → ℝ) α β = 0 := by
  have hcplx : cplx (0 : Cn n → ℝ) = 0 := by
    funext z
    simp [cplx]
  have hdz : ∀ (v : Cn n) (m : ℕ), (dzDir v)^[m] (0 : Cn n → ℂ) = 0 := by
    intro v m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [dzDir]
  have hdzb : ∀ (v : Cn n) (m : ℕ), (dzbarDir v)^[m] (0 : Cn n → ℂ) = 0 := by
    intro v m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [dzbarDir]
  have hfold_b : ∀ l : _root_.List (Fin n),
      l.foldr (fun k h => (dzbarDir (Cn.e k))^[β k] h) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [_root_.List.foldr_cons, ih, hdzb]
  have hfold_a : ∀ l : _root_.List (Fin n),
      l.foldr (fun k h => (dzDir (Cn.e k))^[α k] h) (0 : Cn n → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [_root_.List.foldr_cons, ih, hdz]
  simp only [jetCoeff, hcplx, wirt, wirtDir, hfold_b, hfold_a]
  rfl

/-- Envelope lower-bound factor `m_T := min(1, 1 / B^*_T)` as an explicit scalar function of
`B^*_T` (`c87:conv:W7a-sec5`, `c87:def:delta51`). -/
noncomputable def mOfBstar (Bstar : ℝ) : ℝ :=
  min 1 (1 / Bstar)

/-- Contact pigeonhole constant `C_ct := 2 T^{2q}` (`c87:conv:W7a-sec5`). -/
def contactConst (q T : ℕ) : ℝ :=
  2 * (T : ℝ) ^ (2 * q)

section ScalarConstantAPI

theorem mOfBstar_le_one (Bstar : ℝ) : mOfBstar Bstar ≤ 1 :=
  min_le_left 1 (1 / Bstar)

theorem mOfBstar_le_one_div (Bstar : ℝ) : mOfBstar Bstar ≤ 1 / Bstar :=
  min_le_right 1 (1 / Bstar)

theorem mOfBstar_pos {Bstar : ℝ} (hB : 0 < Bstar) : 0 < mOfBstar Bstar :=
  lt_min zero_lt_one (one_div_pos.mpr hB)

theorem mOfBstar_eq_one_div_of_one_le {Bstar : ℝ} (hB : 1 ≤ Bstar) :
    mOfBstar Bstar = 1 / Bstar :=
  min_eq_right (div_le_one_of_le₀ hB (by linarith))

theorem mOfBstar_anti {B₁ B₂ : ℝ} (h₁ : 0 < B₁) (h₁₂ : B₁ ≤ B₂) :
    mOfBstar B₂ ≤ mOfBstar B₁ :=
  min_le_min_left 1 (one_div_le_one_div_of_le h₁ h₁₂)

@[simp] theorem contactConst_zero_q (T : ℕ) : contactConst 0 T = 2 := by
  simp [contactConst]

@[simp] theorem contactConst_zero_T {q : ℕ} (hq : 1 ≤ q) : contactConst q 0 = 0 := by
  have hne : 2 * q ≠ 0 := by omega
  simp [contactConst, zero_pow hne]

theorem contactConst_nonneg (q T : ℕ) : 0 ≤ contactConst q T := by
  unfold contactConst
  positivity

theorem two_le_contactConst (q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    2 ≤ contactConst q T := by
  unfold contactConst
  have hpow : (1 : ℝ) ≤ (T : ℝ) ^ (2 * q) :=
    one_le_pow₀ (by exact_mod_cast hT)
  linarith

theorem one_lt_contactConst (q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    1 < contactConst q T :=
  lt_of_lt_of_le one_lt_two (two_le_contactConst q hT)

theorem contactConst_pos (q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    0 < contactConst q T :=
  lt_of_lt_of_le zero_lt_two (two_le_contactConst q hT)

end ScalarConstantAPI

namespace BoundDatum

/-- Order-`k` uniform derivative bound `B_k := C_k + n + 2` for `r_1, r_k` on `𝔻ⁿ`
(`c87:conv:W7a-sec5`, `c87:aux:W7a-derivative-bounds`). -/
def derivBound (B : BoundDatum) (n k : ℕ) : ℝ :=
  B.C k + (n : ℝ) + 2

/-- Running maximum `B^*_N := max_{0 ≤ k ≤ N} B_k` (`c87:conv:W7a-sec5`,
`c87:aux:W7a-derivative-bounds`). -/
noncomputable def derivBoundMax (B : BoundDatum) (n N : ℕ) : ℝ :=
  (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩ (B.derivBound n)

/-- Envelope lower-bound factor `m_T := min(1, 1 / B^*_T)` associated to `(B, n, T)`
(`c87:conv:W7a-sec5`). -/
noncomputable def mScale (B : BoundDatum) (n T : ℕ) : ℝ :=
  mOfBstar (B.derivBoundMax n T)

theorem two_lt_derivBound (B : BoundDatum) (n k : ℕ) : 2 < B.derivBound n k := by
  have hc : 0 < B.C k := B.C_pos k
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold derivBound
  linarith

theorem derivBound_pos (B : BoundDatum) (n k : ℕ) : 0 < B.derivBound n k :=
  lt_trans zero_lt_two (B.two_lt_derivBound n k)

theorem le_derivBoundMax (B : BoundDatum) (n : ℕ) {k N : ℕ} (hk : k ≤ N) :
    B.derivBound n k ≤ B.derivBoundMax n N :=
  Finset.le_sup' (B.derivBound n) (Finset.mem_Iic.mpr hk)

theorem derivBoundMax_le_iff (B : BoundDatum) (n N : ℕ) {M : ℝ} :
    B.derivBoundMax n N ≤ M ↔ ∀ k : ℕ, k ≤ N → B.derivBound n k ≤ M := by
  constructor
  · intro h k hk
    exact (B.le_derivBoundMax n hk).trans h
  · intro h
    exact Finset.sup'_le _ _ fun k hk => h k (Finset.mem_Iic.mp hk)

@[simp] theorem derivBoundMax_zero (B : BoundDatum) (n : ℕ) :
    B.derivBoundMax n 0 = B.derivBound n 0 := by
  apply le_antisymm
  · rw [derivBoundMax_le_iff]
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact le_rfl
  · exact B.le_derivBoundMax n le_rfl

theorem two_lt_derivBoundMax (B : BoundDatum) (n N : ℕ) : 2 < B.derivBoundMax n N :=
  lt_of_lt_of_le (B.two_lt_derivBound n 0) (B.le_derivBoundMax n (Nat.zero_le N))

theorem one_lt_derivBoundMax (B : BoundDatum) (n N : ℕ) : 1 < B.derivBoundMax n N :=
  lt_trans one_lt_two (B.two_lt_derivBoundMax n N)

theorem derivBoundMax_pos (B : BoundDatum) (n N : ℕ) : 0 < B.derivBoundMax n N :=
  lt_trans zero_lt_two (B.two_lt_derivBoundMax n N)

theorem derivBoundMax_mono (B : BoundDatum) (n : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    B.derivBoundMax n N₁ ≤ B.derivBoundMax n N₂ := by
  rw [derivBoundMax_le_iff]
  intro k hk
  exact B.le_derivBoundMax n (hk.trans hN)

theorem mScale_eq_one_div (B : BoundDatum) (n T : ℕ) :
    B.mScale n T = 1 / B.derivBoundMax n T :=
  mOfBstar_eq_one_div_of_one_le (B.one_lt_derivBoundMax n T).le

theorem mScale_pos (B : BoundDatum) (n T : ℕ) : 0 < B.mScale n T :=
  mOfBstar_pos (B.derivBoundMax_pos n T)

theorem mScale_lt_half (B : BoundDatum) (n T : ℕ) : B.mScale n T < 1 / 2 := by
  rw [B.mScale_eq_one_div n T]
  exact one_div_lt_one_div_of_lt zero_lt_two (B.two_lt_derivBoundMax n T)

theorem mScale_le_one (B : BoundDatum) (n T : ℕ) : B.mScale n T ≤ 1 :=
  mOfBstar_le_one _

theorem Dominates.derivBound_le {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n k : ℕ) :
    B₁.derivBound n k ≤ B₂.derivBound n k := by
  unfold derivBound
  linarith [hdom.C_le k]

theorem Dominates.derivBoundMax_le {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n N : ℕ) :
    B₁.derivBoundMax n N ≤ B₂.derivBoundMax n N := by
  rw [derivBoundMax_le_iff]
  intro k hk
  exact (hdom.derivBound_le n k).trans (B₂.le_derivBoundMax n hk)

theorem Dominates.mScale_ge {B₁ B₂ : BoundDatum} (hdom : B₁.Dominates B₂) (n T : ℕ) :
    B₂.mScale n T ≤ B₁.mScale n T :=
  mOfBstar_anti (B₁.derivBoundMax_pos n T) (hdom.derivBoundMax_le n T)

end BoundDatum

namespace ApproxBoundarySystem

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

@[simp] theorem jetCoeff_r1_zero_zero (sys : ApproxBoundarySystem S B p v) :
    jetCoeff sys.r1 0 0 = 0 := by
  simp [jetCoeff_zero_zero, sys.r1_zero_eq_zero]

end ApproxBoundarySystem

/-! ### 2. Standing chapter assumption `Sec5Standing` (`c87:conv:W7a-sec5`) -/

/-- [c87:conv:W7a-sec5] Standing assumptions for Chapter W7a2 (Catlin 1987, §5): an approximate
boundary system `ℬ_v = {r_1, r_{p+2}, …, r_v; L_2, …, L_v}` of rank `p` and dimension `v` with
bound datum `B`, multitype `Λ_v`, and `1 ≤ v ≤ n - q` (so `q ≤ n - 1` and `v ≤ n - 1`). -/
structure Sec5Standing {n : ℕ} (S : StandingData n) (B : BoundDatum) (p v : ℕ)
    extends ApproxBoundarySystem S B p v where
  /-- Non-terminal dimension condition `v ≤ n - q` (`1 ≤ v` follows from `1 ≤ p + 1 ≤ v`). -/
  v_le_n_sub_q : v ≤ n - S.q

namespace Sec5Standing

variable {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}

/-- Package an `ApproxBoundarySystem S B p v` with `v ≤ n - S.q` as `Sec5Standing S B p v`. -/
def ofSystem (sys : ApproxBoundarySystem S B p v) (hv : v ≤ n - S.q) :
    Sec5Standing S B p v where
  toApproxBoundarySystem := sys
  v_le_n_sub_q := hv

@[simp] theorem ofSystem_toApproxBoundarySystem (sys : ApproxBoundarySystem S B p v)
    (hv : v ≤ n - S.q) :
    (ofSystem sys hv).toApproxBoundarySystem = sys := rfl

theorem one_le_v (H : Sec5Standing S B p v) : 1 ≤ v :=
  H.toApproxBoundarySystem.one_le_v

theorem q_lt_n (H : Sec5Standing S B p v) : S.q < n := by
  have h1 := H.one_le_v
  have hv := H.v_le_n_sub_q
  omega

theorem q_le_n_sub_one (H : Sec5Standing S B p v) : S.q ≤ n - 1 := by
  have hlt := H.q_lt_n
  omega

theorem v_lt_n (H : Sec5Standing S B p v) : v < n := by
  have hq := S.one_le_q
  have hv := H.v_le_n_sub_q
  have hn := S.two_le_n
  omega

theorem v_le_n_sub_one (H : Sec5Standing S B p v) : v ≤ n - 1 := by
  have hlt := H.v_lt_n
  omega

theorem T0_add_v_le_T_sub_one (H : Sec5Standing S B p v) :
    S.T₀ + v ≤ S.T - 1 := by
  have hTeq := S.params.T_eq
  have hv := H.v_lt_n
  omega

theorem T0_add_v_lt_T (H : Sec5Standing S B p v) :
    S.T₀ + v < S.T := by
  have hTeq := S.params.T_eq
  have hv := H.v_lt_n
  omega

theorem two_le_T0_add_v (H : Sec5Standing S B p v) :
    2 ≤ S.T₀ + v := by
  have h0 := S.one_le_T₀
  have hv := H.one_le_v
  omega

/-- Primary function `r_1 = H.rSys ⟨0, S.n_pos⟩` (`c87:conv:W7a-sec5`). -/
def r1 (H : Sec5Standing S B p v) : Cn n → ℝ :=
  H.toApproxBoundarySystem.r1

/-- Raw jet coefficient `c_{αβ} := D^α D̄^β r_1(0)` (`c87:conv:W7a-sec5`). -/
noncomputable def c (H : Sec5Standing S B p v) (α β : Fin n → ℕ) : ℂ :=
  jetCoeff H.r1 α β

@[simp] theorem c_zero_zero (H : Sec5Standing S B p v) : H.c 0 0 = 0 :=
  H.toApproxBoundarySystem.jetCoeff_r1_zero_zero

/-- Head weight `a(ν) = ∑_{i=1}^v ν_i / λ_i` (`c87:conv:W7a-sec5`). -/
noncomputable def a (H : Sec5Standing S B p v) (ν : Fin n → ℕ) : ℝ :=
  headWt H.Λ ν

/-- Tail degree `b(ν) = ∑_{i=v+1}^n ν_i` (`c87:conv:W7a-sec5`). -/
def b (_ : Sec5Standing S B p v) (ν : Fin n → ℕ) : ℕ :=
  tailAbs v ν

theorem b_eq_tailAbs_len (H : Sec5Standing S B p v) (ν : Fin n → ℕ) :
    H.b ν = tailAbs H.Λ.length ν := by
  rw [b, H.cl_i_len]

/-- Lower next-weight threshold `λ̃_v = max(2, λ_v)` (`c87:conv:W7a-sec5`). -/
noncomputable def tildeLamV (H : Sec5Standing S B p v) : ℝ :=
  tildeLam H.Λ

/-- Order-`k` derivative bound `B_k = C_k + n + 2` (`c87:conv:W7a-sec5`). -/
def Bk (_ : Sec5Standing S B p v) (k : ℕ) : ℝ :=
  B.derivBound n k

/-- Truncated derivative-bound maximum `B^*_T = max_{k ≤ T} B_k` (`c87:conv:W7a-sec5`). -/
noncomputable def BstarT (_ : Sec5Standing S B p v) : ℝ :=
  B.derivBoundMax n S.T

/-- Envelope lower-bound factor `m_T = min(1, 1 / B^*_T)` (`c87:conv:W7a-sec5`). -/
noncomputable def mT (_ : Sec5Standing S B p v) : ℝ :=
  B.mScale n S.T

/-- Contact pigeonhole constant `C_ct = 2 T^{2q}` (`c87:conv:W7a-sec5`). -/
def Cct (_ : Sec5Standing S B p v) : ℝ :=
  contactConst S.q S.T

theorem mT_pos (H : Sec5Standing S B p v) : 0 < H.mT :=
  B.mScale_pos n S.T

theorem mT_le_one (H : Sec5Standing S B p v) : H.mT ≤ 1 :=
  B.mScale_le_one n S.T

theorem two_le_Cct (H : Sec5Standing S B p v) : 2 ≤ H.Cct :=
  two_le_contactConst S.q S.one_le_T

theorem Cct_pos (H : Sec5Standing S B p v) : 0 < H.Cct :=
  contactConst_pos S.q S.one_le_T

/-- Direct access to repaired clause (iv) on `tailDisc n S.q η` (active automatically under
`Sec5Standing` since `v ≤ n - S.q`). -/
theorem contact_tailDisc (H : Sec5Standing S B p v)
    {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) (Real.rpow (S.delta (seqPlus S.T H.Λ))
      (((S.T₀ + v : ℕ) : ℝ)⁻¹))) :
    η ^ (S.T₀ + v) ≤ sSup ((fun z => |H.r1 z|) '' tailDisc n S.q η) :=
  H.cl_iv H.v_le_n_sub_q η hη

/-- Upward closure of `Sec5Standing` in the bound datum `B`. -/
def mono_boundDatum (H : Sec5Standing S B p v) {B' : BoundDatum} (hdom : B.Dominates B') :
    Sec5Standing S B' p v where
  toApproxBoundarySystem := H.toApproxBoundarySystem.mono_boundDatum hdom
  v_le_n_sub_q := H.v_le_n_sub_q

end Sec5Standing

end Catlin.C87

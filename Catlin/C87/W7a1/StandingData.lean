import Mathlib
import Catlin.C87.W7a1.DeltaScale

/-!
# Catlin.C87.W7a1.StandingData

Standing ambient data `(n, q, T₀, T, δ₀, Ω, U₀, r, z₀')` and bound datum `BoundDatum` (`𝔅`) for
Catlin's repaired Definition 4.1 (blueprint convention `c87:conv:W7a-data`, Catlin 1987, §4,
p. 157):

* `BoundDatum`: tuple `((C_k)_{k ∈ ℕ}, C_iii, c_iii, C_ord, C_x, c_viii, C_viii, c_xi, C_xi)` of
  positive reals with `1 ≤ C_iii, C_ord, C_x, C_viii, C_xi` and `c_iii, c_viii, c_xi ≤ 1`,
  together with `CSharp = max C_iii C_ord`, `withCxOne`, and upward dominance `Dominates`.
* `StandingData n`: bundled parameters `(q, T₀, T)`, `W7a.T0Params n q T₀ T`, scale parameter
  `δ₀ ∈ (0, 1)`, local defining triple `(Ω, U₀, r)` satisfying `IsDefiningOn Ω U₀ r` and
  `LeviPscOn r U₀`, and boundary base point `z₀' ∈ bΩ ∩ U₀`.
* Boundary equivalence `IsDefiningOn.mem_frontier_iff_eq_zero` (`z ∈ frontier Ω ↔ r z = 0` for
  `z ∈ U₀`), yielding `StandingData.r_z₀'_eq_zero` and constructor `StandingData.mkOfEqZero`.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin

namespace Catlin.C87

/-- A bound datum `𝔅 = ((C_k)_{k ∈ ℕ}, C_iii, c_iii, C_ord, C_x, c_viii, C_viii, c_xi, C_xi)`
making explicit the implicit constants of Catlin's Definition 4.1 (`c87:conv:W7a-data`). -/
structure BoundDatum where
  /-- Order-`k` uniform derivative bounds `C_k > 0` (`k ∈ ℕ`) in clauses (v-d), (vi-c), (vii). -/
  C : ℕ → ℝ
  /-- Positivity `0 < C_k` for every `k ∈ ℕ`. -/
  C_pos : ∀ k : ℕ, 0 < C k
  /-- Upper Jacobian and determinant constant `C_iii ≥ 1` in clauses (iii-d,e). -/
  C_iii : ℝ
  /-- Lower Jacobian determinant constant `c_iii ∈ (0, 1]` in clause (iii-e). -/
  c_iii : ℝ
  /-- Quasi-monotonicity constant `C_ord ≥ 1` in clause (iii-c). -/
  C_ord : ℝ
  /-- Sub-weight jet bound constant `C_x ≥ 1` in clause (x). -/
  C_x : ℝ
  /-- Lower Levi and subdeterminant constant `c_viii ∈ (0, 1]` in clause (viii). -/
  c_viii : ℝ
  /-- Upper Levi and subdeterminant constant `C_viii ≥ 1` in clause (viii). -/
  C_viii : ℝ
  /-- Lower list amplitude constant `c_xi ∈ (0, 1]` in clause (xi-δ). -/
  c_xi : ℝ
  /-- Upper list amplitude constant `C_xi ≥ 1` in clause (xi-δ). -/
  C_xi : ℝ
  /-- `1 ≤ C_iii`. -/
  one_le_C_iii : 1 ≤ C_iii
  /-- `0 < c_iii`. -/
  c_iii_pos : 0 < c_iii
  /-- `c_iii ≤ 1`. -/
  c_iii_le_one : c_iii ≤ 1
  /-- `1 ≤ C_ord`. -/
  one_le_C_ord : 1 ≤ C_ord
  /-- `1 ≤ C_x`. -/
  one_le_C_x : 1 ≤ C_x
  /-- `0 < c_viii`. -/
  c_viii_pos : 0 < c_viii
  /-- `c_viii ≤ 1`. -/
  c_viii_le_one : c_viii ≤ 1
  /-- `1 ≤ C_viii`. -/
  one_le_C_viii : 1 ≤ C_viii
  /-- `0 < c_xi`. -/
  c_xi_pos : 0 < c_xi
  /-- `c_xi ≤ 1`. -/
  c_xi_le_one : c_xi ≤ 1
  /-- `1 ≤ C_xi`. -/
  one_le_C_xi : 1 ≤ C_xi

namespace BoundDatum

theorem C_iii_pos (B : BoundDatum) : 0 < B.C_iii :=
  lt_of_lt_of_le zero_lt_one B.one_le_C_iii

theorem C_ord_pos (B : BoundDatum) : 0 < B.C_ord :=
  lt_of_lt_of_le zero_lt_one B.one_le_C_ord

theorem C_x_pos (B : BoundDatum) : 0 < B.C_x :=
  lt_of_lt_of_le zero_lt_one B.one_le_C_x

theorem C_viii_pos (B : BoundDatum) : 0 < B.C_viii :=
  lt_of_lt_of_le zero_lt_one B.one_le_C_viii

theorem C_xi_pos (B : BoundDatum) : 0 < B.C_xi :=
  lt_of_lt_of_le zero_lt_one B.one_le_C_xi

theorem c_iii_le_C_iii (B : BoundDatum) : B.c_iii ≤ B.C_iii :=
  B.c_iii_le_one.trans B.one_le_C_iii

theorem c_viii_le_C_viii (B : BoundDatum) : B.c_viii ≤ B.C_viii :=
  B.c_viii_le_one.trans B.one_le_C_viii

theorem c_xi_le_C_xi (B : BoundDatum) : B.c_xi ≤ B.C_xi :=
  B.c_xi_le_one.trans B.one_le_C_xi

/-- Combined scale constant `C♯ := max(C_iii, C_ord)` used in `c87:aux:W7b-def41-reading`. -/
noncomputable def CSharp (B : BoundDatum) : ℝ :=
  max B.C_iii B.C_ord

theorem one_le_CSharp (B : BoundDatum) : 1 ≤ B.CSharp :=
  B.one_le_C_iii.trans (le_max_left _ _)

/-- Specialization `(S-a)` (`C_x = 1`) of `c87:aux:W7b-def41-reading`. -/
def withCxOne (B : BoundDatum) : BoundDatum :=
  { B with C_x := 1, one_le_C_x := le_rfl }

@[simp] theorem withCxOne_C_x (B : BoundDatum) : B.withCxOne.C_x = 1 := rfl

/-- Trivial unit bound datum with all scalar constants equal to `1` and `C_k = c` (`c > 0`). -/
def constUnit (c : ℝ) (hc : 0 < c) : BoundDatum where
  C := fun _ => c
  C_pos := fun _ => hc
  C_iii := 1
  c_iii := 1
  C_ord := 1
  C_x := 1
  c_viii := 1
  C_viii := 1
  c_xi := 1
  C_xi := 1
  one_le_C_iii := le_rfl
  c_iii_pos := zero_lt_one
  c_iii_le_one := le_rfl
  one_le_C_ord := le_rfl
  one_le_C_x := le_rfl
  c_viii_pos := zero_lt_one
  c_viii_le_one := le_rfl
  one_le_C_viii := le_rfl
  c_xi_pos := zero_lt_one
  c_xi_le_one := le_rfl
  one_le_C_xi := le_rfl

@[simp] theorem constUnit_C (c : ℝ) (hc : 0 < c) (k : ℕ) : (constUnit c hc).C k = c := rfl
@[simp] theorem constUnit_C_iii (c : ℝ) (hc : 0 < c) : (constUnit c hc).C_iii = 1 := rfl
@[simp] theorem constUnit_c_iii (c : ℝ) (hc : 0 < c) : (constUnit c hc).c_iii = 1 := rfl
@[simp] theorem constUnit_C_ord (c : ℝ) (hc : 0 < c) : (constUnit c hc).C_ord = 1 := rfl
@[simp] theorem constUnit_C_x (c : ℝ) (hc : 0 < c) : (constUnit c hc).C_x = 1 := rfl
@[simp] theorem constUnit_c_viii (c : ℝ) (hc : 0 < c) : (constUnit c hc).c_viii = 1 := rfl
@[simp] theorem constUnit_C_viii (c : ℝ) (hc : 0 < c) : (constUnit c hc).C_viii = 1 := rfl
@[simp] theorem constUnit_c_xi (c : ℝ) (hc : 0 < c) : (constUnit c hc).c_xi = 1 := rfl
@[simp] theorem constUnit_C_xi (c : ℝ) (hc : 0 < c) : (constUnit c hc).C_xi = 1 := rfl

/-- Upward dominance relation `B₁ ≤ B₂` on bound data (`c87:aux:W7b-order` Stage 4): every upper
constant of `B₂` is at least that of `B₁`, and every lower constant of `B₂` is at most that of `B₁`. -/
structure Dominates (B₁ B₂ : BoundDatum) : Prop where
  C_le : ∀ k : ℕ, B₁.C k ≤ B₂.C k
  C_iii_le : B₁.C_iii ≤ B₂.C_iii
  c_iii_ge : B₂.c_iii ≤ B₁.c_iii
  C_ord_le : B₁.C_ord ≤ B₂.C_ord
  C_x_le : B₁.C_x ≤ B₂.C_x
  c_viii_ge : B₂.c_viii ≤ B₁.c_viii
  C_viii_le : B₁.C_viii ≤ B₂.C_viii
  c_xi_ge : B₂.c_xi ≤ B₁.c_xi
  C_xi_le : B₁.C_xi ≤ B₂.C_xi

theorem Dominates.refl (B : BoundDatum) : Dominates B B :=
  ⟨fun _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem Dominates.trans {B₁ B₂ B₃ : BoundDatum} (h₁₂ : Dominates B₁ B₂)
    (h₂₃ : Dominates B₂ B₃) : Dominates B₁ B₃ :=
  { C_le := fun k => (h₁₂.C_le k).trans (h₂₃.C_le k)
    C_iii_le := h₁₂.C_iii_le.trans h₂₃.C_iii_le
    c_iii_ge := h₂₃.c_iii_ge.trans h₁₂.c_iii_ge
    C_ord_le := h₁₂.C_ord_le.trans h₂₃.C_ord_le
    C_x_le := h₁₂.C_x_le.trans h₂₃.C_x_le
    c_viii_ge := h₂₃.c_viii_ge.trans h₁₂.c_viii_ge
    C_viii_le := h₁₂.C_viii_le.trans h₂₃.C_viii_le
    c_xi_ge := h₂₃.c_xi_ge.trans h₁₂.c_xi_ge
    C_xi_le := h₁₂.C_xi_le.trans h₂₃.C_xi_le }

end BoundDatum

/-- Local boundary characterization: for any smooth local defining function `r` of `Ω` on an open
set `U₀` (`IsDefiningOn Ω U₀ r`) and any `z ∈ U₀`, `z ∈ frontier Ω ↔ r z = 0`
(reusing `Catlin.IsDefiningOn.mem_frontier_iff` from `Catlin/C87/W6c/Thm34Setting.lean`). -/
theorem _root_.Catlin.IsDefiningOn.mem_frontier_iff_eq_zero {n : ℕ} {Ω U₀ : Set (Cn n)}
    {r : Cn n → ℝ} (h : IsDefiningOn Ω U₀ r) {z : Cn n} (hzU : z ∈ U₀) :
    z ∈ frontier Ω ↔ r z = 0 :=
  h.mem_frontier_iff hzU

/-- [c87:conv:W7a-data] Standing ambient parameters `(n, q, T₀, T)`, scale parameter `δ₀ ∈ (0, 1)`,
local defining data `(Ω, U₀, r)` with Levi pseudoconvex boundary, and boundary base point
`z₀' ∈ bΩ ∩ U₀` for Catlin's Definition 4.1 (`Catlin.C87.ApproxBoundarySystem`). -/
structure StandingData (n : ℕ) where
  /-- Form degree `q` (`1 ≤ q ≤ n`). -/
  q : ℕ
  /-- Base contact integer `T₀ ≥ 1` (Catlin's `T'` of (4.2)). -/
  T₀ : ℕ
  /-- Jet truncation order `T = T₀ + n`. -/
  T : ℕ
  /-- Standing parameter constraints (`2 ≤ n`, `1 ≤ q ≤ n`, `1 ≤ T₀`, `T = T₀ + n`). -/
  params : W7a.T0Params n q T₀ T
  /-- Scale parameter `δ₀ ∈ (0, 1)`. -/
  δ₀ : ℝ
  /-- `0 < δ₀`. -/
  δ₀_pos : 0 < δ₀
  /-- `δ₀ < 1`. -/
  δ₀_lt_one : δ₀ < 1
  /-- Ambient domain `Ω ⊆ ℂⁿ`. -/
  Ω : Set (Cn n)
  /-- Open chart neighbourhood `U₀ ⊆ ℂⁿ`. -/
  U₀ : Set (Cn n)
  /-- Smooth local defining function `r : ℂⁿ → ℝ` of `Ω` on `U₀`. -/
  r : Cn n → ℝ
  /-- `r` is a smooth local defining function of `Ω` on the open set `U₀`. -/
  isDefiningOn : IsDefiningOn Ω U₀ r
  /-- `bΩ ∩ U₀` is Levi pseudoconvex (`LeviPscOn r U₀`). -/
  leviPscOn : LeviPscOn r U₀
  /-- Boundary base point `z₀' ∈ bΩ ∩ U₀`. -/
  z₀' : Cn n
  /-- `z₀' ∈ U₀`. -/
  z₀'_mem_U₀ : z₀' ∈ U₀
  /-- `z₀' ∈ bΩ` (`frontier Ω`). -/
  z₀'_mem_frontier : z₀' ∈ frontier Ω

namespace StandingData

variable {n : ℕ}

theorem two_le_n (S : StandingData n) : 2 ≤ n := S.params.two_le_n

theorem one_le_n (S : StandingData n) : 1 ≤ n := S.params.one_le_n

theorem n_pos (S : StandingData n) : 0 < n := S.params.n_pos

theorem one_le_q (S : StandingData n) : 1 ≤ S.q := S.params.one_le_q

theorem q_le_n (S : StandingData n) : S.q ≤ n := S.params.q_le_n

theorem one_le_T₀ (S : StandingData n) : 1 ≤ S.T₀ := S.params.one_le_T0

theorem three_le_T (S : StandingData n) : 3 ≤ S.T := S.params.three_le_T

theorem two_le_T (S : StandingData n) : 2 ≤ S.T := S.params.two_le_T

theorem one_le_T (S : StandingData n) : 1 ≤ S.T := S.params.one_le_T

theorem isOpen_U₀ (S : StandingData n) : IsOpen S.U₀ := S.isDefiningOn.isOpen

theorem r_z₀'_eq_zero (S : StandingData n) : S.r S.z₀' = 0 :=
  (S.isDefiningOn.mem_frontier_iff_eq_zero S.z₀'_mem_U₀).mp S.z₀'_mem_frontier

theorem leviPscAt_z₀' (S : StandingData n) : LeviPscAt S.r S.z₀' :=
  S.leviPscOn S.z₀' S.z₀'_mem_U₀ S.r_z₀'_eq_zero

/-- Shorthand `S.delta Λ = deltaScale n S.q S.T S.δ₀ Λ` (`δ(Λ)` in `S`). -/
noncomputable def delta (S : StandingData n) (Λ : _root_.List ℝ) : ℝ :=
  deltaScale n S.q S.T S.δ₀ Λ

theorem delta_pos (S : StandingData n) (Λ : _root_.List ℝ) : 0 < S.delta Λ :=
  deltaScale_pos S.δ₀_pos Λ

theorem delta_le_δ₀ (S : StandingData n) (Λ : _root_.List ℝ) : S.delta Λ ≤ S.δ₀ :=
  deltaScale_le_self S.one_le_T S.δ₀_pos.le S.δ₀_lt_one.le Λ

theorem delta_lt_one (S : StandingData n) (Λ : _root_.List ℝ) : S.delta Λ < 1 :=
  deltaScale_lt_one S.one_le_T S.δ₀_pos.le S.δ₀_lt_one Λ

/-- Construct `StandingData n` directly from `z₀' ∈ U₀` and `r z₀' = 0` (inferring
`z₀' ∈ frontier Ω` automatically from `IsDefiningOn.mem_frontier_iff_eq_zero`). -/
def mkOfEqZero {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀)
    {z₀' : Cn n} (hzU : z₀' ∈ U₀) (hz0 : r z₀' = 0) : StandingData n where
  q := q
  T₀ := T₀
  T := T
  params := params
  δ₀ := δ₀
  δ₀_pos := hδ₀_pos
  δ₀_lt_one := hδ₀_lt
  Ω := Ω
  U₀ := U₀
  r := r
  isDefiningOn := hdef
  leviPscOn := hpsc
  z₀' := z₀'
  z₀'_mem_U₀ := hzU
  z₀'_mem_frontier := (hdef.mem_frontier_iff_eq_zero hzU).mpr hz0

@[simp] theorem mkOfEqZero_q {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).q = q := rfl

@[simp] theorem mkOfEqZero_T₀ {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).T₀ = T₀ := rfl

@[simp] theorem mkOfEqZero_T {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).T = T := rfl

@[simp] theorem mkOfEqZero_δ₀ {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).δ₀ = δ₀ := rfl

@[simp] theorem mkOfEqZero_Ω {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).Ω = Ω := rfl

@[simp] theorem mkOfEqZero_U₀ {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).U₀ = U₀ := rfl

@[simp] theorem mkOfEqZero_r {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).r = r := rfl

@[simp] theorem mkOfEqZero_z₀' {q T₀ T : ℕ} (params : W7a.T0Params n q T₀ T)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) {Ω U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hdef : IsDefiningOn Ω U₀ r) (hpsc : LeviPscOn r U₀) {z₀' : Cn n} (hzU : z₀' ∈ U₀)
    (hz0 : r z₀' = 0) :
    (mkOfEqZero params hδ₀_pos hδ₀_lt hdef hpsc hzU hz0).z₀' = z₀' := rfl

/-- Replace the boundary base point `z₀'` of `S` while keeping `(q, T₀, T, δ₀, Ω, U₀, r)` fixed. -/
def withPoint (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    StandingData n :=
  { S with z₀' := p, z₀'_mem_U₀ := hpU, z₀'_mem_frontier := hpf }

@[simp] theorem withPoint_q (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).q = S.q := rfl
@[simp] theorem withPoint_T₀ (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).T₀ = S.T₀ := rfl
@[simp] theorem withPoint_T (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).T = S.T := rfl
@[simp] theorem withPoint_δ₀ (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).δ₀ = S.δ₀ := rfl
@[simp] theorem withPoint_Ω (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).Ω = S.Ω := rfl
@[simp] theorem withPoint_U₀ (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).U₀ = S.U₀ := rfl
@[simp] theorem withPoint_r (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).r = S.r := rfl
@[simp] theorem withPoint_z₀' (S : StandingData n) (p : Cn n) (hpU : p ∈ S.U₀) (hpf : p ∈ frontier S.Ω) :
    (S.withPoint p hpU hpf).z₀' = p := rfl

/-- Replace the scale parameter `δ₀` of `S` while keeping `(q, T₀, T, Ω, U₀, r, z₀')` fixed. -/
def withDelta0 (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    StandingData n :=
  { S with δ₀ := δ₀', δ₀_pos := hpos, δ₀_lt_one := hlt }

@[simp] theorem withDelta0_q (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).q = S.q := rfl
@[simp] theorem withDelta0_T₀ (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).T₀ = S.T₀ := rfl
@[simp] theorem withDelta0_T (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).T = S.T := rfl
@[simp] theorem withDelta0_δ₀ (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).δ₀ = δ₀' := rfl
@[simp] theorem withDelta0_Ω (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).Ω = S.Ω := rfl
@[simp] theorem withDelta0_U₀ (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).U₀ = S.U₀ := rfl
@[simp] theorem withDelta0_r (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).r = S.r := rfl
@[simp] theorem withDelta0_z₀' (S : StandingData n) (δ₀' : ℝ) (hpos : 0 < δ₀') (hlt : δ₀' < 1) :
    (S.withDelta0 δ₀' hpos hlt).z₀' = S.z₀' := rfl

end StandingData

end Catlin.C87

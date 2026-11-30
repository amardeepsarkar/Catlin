import Mathlib
import Catlin.Core.Param
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.BoundarySystem
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.C84.W2a.Conventions

Finite `ℂⁿ`-weights, parameter weights `Λ* = (Λ; ε)`, pure and `z`-mixed polynomials, coordinate
blocks `z'` / `z''`, and pull-back of boundary-system data for Catlin 1984 §§5–6 (blueprint
`c84:conv:W2-weights`), building directly on `Catlin.Core.Param`, `Catlin.C84.W1a`, and
`Catlin.Standard.Holomorphic.WirtingerChain`.

Index convention:
* Coordinates `z_1, …, z_n` on `ℂⁿ = Cn n` correspond to `0, …, n - 1` in `Fin n`; parameter
  coordinates `θ_1, …, θ_N` on `ℂᴺ = Cn N` correspond to `0, …, N - 1` in `Fin N`.
* Given `p ≥ 0` with `p + 1 ≤ n`, `z' = (z_2, …, z_{p+1})` corresponds to `1 ≤ i.val ≤ p` and
  `z'' = (z_{p+2}, …, z_n)` corresponds to `p + 1 ≤ i.val`.
* Following `Catlin.Core` and `Catlin.C84.W1a`, unbundled `(Fin n → ℝ)` weight arguments `μ` are
  always reciprocal weights `μ_i = 1 / λ_i`; direct finite real weights `Λ = (λ_1, …, λ_n)` and
  parameter weights `Λ* = (Λ; ε)` (`0 < ε`) have dedicated structures `CnWeight n` and
  `ParamWeight n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

/-- Pull-back `Φ^* D = (r_k ∘ Φ; Φ^* L_j; c_k; w_k; ε_k)` of raw boundary-system data `D` along a
map `Φ : ℂⁿ → ℂⁿ` (`c84:conv:W2-weights` (9), `c84:def:param-family` (f)). -/
noncomputable def BoundaryData.pullback {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n) :
    BoundaryData n where
  r := fun k w => D.r k (Φ w)
  L := fun j => VField.pullback Φ (D.L j)
  c := D.c
  w := D.w
  useIm := D.useIm

@[simp] theorem BoundaryData.pullback_r {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n)
    (k : Fin n) (w : Cn n) : (D.pullback Φ).r k w = D.r k (Φ w) := rfl

@[simp] theorem BoundaryData.pullback_L {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n)
    (j : Fin n) : (D.pullback Φ).L j = VField.pullback Φ (D.L j) := rfl

@[simp] theorem BoundaryData.pullback_c {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n) :
    (D.pullback Φ).c = D.c := rfl

@[simp] theorem BoundaryData.pullback_w {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n) :
    (D.pullback Φ).w = D.w := rfl

@[simp] theorem BoundaryData.pullback_useIm {n : ℕ} (Φ : Cn n → Cn n) (D : BoundaryData n) :
    (D.pullback Φ).useIm = D.useIm := rfl

@[simp] theorem BoundaryData.pullback_id {n : ℕ} (D : BoundaryData n) :
    D.pullback (id : Cn n → Cn n) = D := by
  cases D with
  | mk r L c w useIm =>
    simp only [BoundaryData.pullback, id_eq]
    congr 1
    funext j z
    have hid : (id : Cn n → Cn n) = ContinuousLinearMap.id ℂ (Cn n) := rfl
    have hf : fderiv ℂ (id : Cn n → Cn n) z = ContinuousLinearMap.id ℂ (Cn n) := by
      rw [hid]
      exact (ContinuousLinearMap.id ℂ (Cn n)).fderiv
    have hbij : Function.Bijective (ContinuousLinearMap.id ℂ (Cn n)) := Function.bijective_id
    change clmInv (fderiv ℂ (id : Cn n → Cn n) z) (L j z) = L j z
    rw [hf]
    exact clmInv_apply hbij (L j z)

/-- Extract the unique `BoundarySystem` witnessing `D.IsSystemAt U z₀ p v`, keeping
`toBoundaryData` definitionally equal to `D`. -/
def BoundaryData.IsSystemAt.toSystem {n : ℕ} {D : BoundaryData n} {U : Set (Cn n)} {z₀ : Cn n}
    {p v : ℕ} (h : D.IsSystemAt U z₀ p v) : BoundarySystem n U z₀ p v where
  toBoundaryData := D
  hn := by obtain ⟨B, _⟩ := h; exact B.hn
  hpv := by obtain ⟨B, _⟩ := h; exact B.hpv
  hvn := by obtain ⟨B, _⟩ := h; exact B.hvn
  hz₀ := by obtain ⟨B, _⟩ := h; exact B.hz₀
  r1_def := by obtain ⟨B, rfl⟩ := h; exact B.r1_def
  r1_zero := by obtain ⟨B, rfl⟩ := h; exact B.r1_zero
  rank_eq := by obtain ⟨B, rfl⟩ := h; exact B.rank_eq
  rk_smooth := by obtain ⟨B, rfl⟩ := h; exact B.rk_smooth
  Lj_smooth := by obtain ⟨B, rfl⟩ := h; exact B.Lj_smooth
  ck_pos := by obtain ⟨B, rfl⟩ := h; exact B.ck_pos
  bs1_tang := by obtain ⟨B, rfl⟩ := h; exact B.bs1_tang
  bs1_inv := by obtain ⟨B, rfl⟩ := h; exact B.bs1_inv
  bs2_a := by obtain ⟨B, rfl⟩ := h; exact B.bs2_a
  bs2_b := by obtain ⟨B, rfl⟩ := h; exact B.bs2_b
  bs2_c := by obtain ⟨B, rfl⟩ := h; exact B.bs2_c
  bs2_d := by obtain ⟨B, rfl⟩ := h; exact B.bs2_d
  bs2_e := by obtain ⟨B, rfl⟩ := h; exact B.bs2_e

@[simp] theorem BoundaryData.IsSystemAt.toSystem_toBoundaryData {n : ℕ} {D : BoundaryData n}
    {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ} (h : D.IsSystemAt U z₀ p v) :
    h.toSystem.toBoundaryData = D := rfl

@[ext] theorem BoundarySystem.ext {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    {B₁ B₂ : BoundarySystem n U z₀ p v} (h : B₁.toBoundaryData = B₂.toBoundaryData) :
    B₁ = B₂ := by
  cases B₁
  cases B₂
  cases h
  rfl

namespace W2

/-! ## 1. Finite `ℂⁿ`-weights, parameter weights, and `Conventions` -/

/-- Predicate for a finite `ℂⁿ`-weight tuple `Λ = (λ_1, …, λ_n)` in `ℝⁿ`:
`1 ≤ λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n < ∞` (`c84:conv:W2-weights` (2)). -/
def IsCnWeight {n : ℕ} (Λ : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 1 ≤ Λ i) ∧ Monotone Λ

/-- Reciprocal-weight counterpart of `IsCnWeight`: `0 < μ_i ≤ 1` and `μ_1 ≥ μ_2 ≥ ⋯ ≥ μ_n`. -/
def IsRecipCnWeight {n : ℕ} (μ : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < μ i ∧ μ i ≤ 1) ∧ Antitone μ

/-- Coordinatewise reciprocal `μ_i = (λ_i)⁻¹` of a real tuple `Λ : Fin n → ℝ`. -/
noncomputable def cnRecip {n : ℕ} (Λ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (Λ i)⁻¹

@[simp] theorem cnRecip_apply {n : ℕ} (Λ : Fin n → ℝ) (i : Fin n) :
    cnRecip Λ i = (Λ i)⁻¹ := rfl

@[simp] theorem cnRecip_cnRecip {n : ℕ} (Λ : Fin n → ℝ) :
    cnRecip (cnRecip Λ) = Λ := by
  funext i
  simp [cnRecip]

@[simp] theorem cnRecip_toRealTuple {n : ℕ} (W : Weight n) :
    cnRecip W.toRealTuple = W.recip := by
  funext i
  simp [cnRecip, Weight.toRealTuple]

/-- Predicate for a parameter weight `(Λ; ε)` (`c84:conv:W2-weights` (3)): `Λ` is a `ℂⁿ`-weight
and the parameter weight scale satisfies `0 < ε`. -/
def IsParamWeight {n : ℕ} (Λ : Fin n → ℝ) (ε : ℝ) : Prop :=
  IsCnWeight Λ ∧ 0 < ε

/-- [c84:conv:W2-weights] Standing dimension, `ℂⁿ`-weight, and parameter-weight conventions of
Catlin 1984 §§5–6 (Chapters W2a–W2b): `n ≥ 2`, `N ≥ 0`, `Λ = (λ_1, …, λ_n)` is a finite real
`ℂⁿ`-weight (`1 ≤ λ_1 ≤ ⋯ ≤ λ_n`), and `Λ* = (Λ; ε)` has positive parameter weight `0 < ε`. -/
structure Conventions (n N : ℕ) (Λ : Fin n → ℝ) (ε : ℝ) : Prop where
  /-- Ambient complex dimension satisfies `2 ≤ n` (`N : ℕ` automatically satisfies `0 ≤ N`). -/
  two_le_n : 2 ≤ n
  /-- Every coordinate weight satisfies `1 ≤ λ_i`. -/
  one_le : ∀ i : Fin n, 1 ≤ Λ i
  /-- Coordinate weights are nondecreasing: `λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n`. -/
  mono : Monotone Λ
  /-- Parameter weight scale is strictly positive: `0 < ε`. -/
  eps_pos : 0 < ε

theorem Conventions.hn {n N : ℕ} {Λ : Fin n → ℝ} {ε : ℝ} (h : Conventions n N Λ ε) : 0 < n := by
  have := h.two_le_n; omega

theorem Conventions.isCnWeight {n N : ℕ} {Λ : Fin n → ℝ} {ε : ℝ} (h : Conventions n N Λ ε) :
    IsCnWeight Λ :=
  ⟨h.one_le, h.mono⟩

theorem Conventions.isParamWeight {n N : ℕ} {Λ : Fin n → ℝ} {ε : ℝ} (h : Conventions n N Λ ε) :
    IsParamWeight Λ ε :=
  ⟨h.isCnWeight, h.eps_pos⟩

theorem IsCnWeight.pos {n : ℕ} {Λ : Fin n → ℝ} (hΛ : IsCnWeight Λ) (i : Fin n) : 0 < Λ i :=
  lt_of_lt_of_le zero_lt_one (hΛ.1 i)

theorem IsCnWeight.recip_pos {n : ℕ} {Λ : Fin n → ℝ} (hΛ : IsCnWeight Λ) (i : Fin n) :
    0 < cnRecip Λ i :=
  inv_pos.mpr (hΛ.pos i)

theorem IsCnWeight.recip_le_one {n : ℕ} {Λ : Fin n → ℝ} (hΛ : IsCnWeight Λ) (i : Fin n) :
    cnRecip Λ i ≤ 1 :=
  inv_le_one_of_one_le₀ (hΛ.1 i)

theorem IsCnWeight.antitone_recip {n : ℕ} {Λ : Fin n → ℝ} (hΛ : IsCnWeight Λ) :
    Antitone (cnRecip Λ) :=
  fun i _ hij => inv_anti₀ (hΛ.pos i) (hΛ.2 hij)

theorem IsCnWeight.isRecipCnWeight {n : ℕ} {Λ : Fin n → ℝ} (hΛ : IsCnWeight Λ) :
    IsRecipCnWeight (cnRecip Λ) :=
  ⟨fun i => ⟨hΛ.recip_pos i, hΛ.recip_le_one i⟩, hΛ.antitone_recip⟩

theorem IsRecipCnWeight.isCnWeight_cnRecip {n : ℕ} {μ : Fin n → ℝ} (hμ : IsRecipCnWeight μ) :
    IsCnWeight (cnRecip μ) :=
  ⟨fun i => one_le_inv₀ (hμ.1 i).1 |>.mpr (hμ.1 i).2,
   fun _ j hij => inv_anti₀ (hμ.1 j).1 (hμ.2 hij)⟩

theorem isCnWeight_toRealTuple {n : ℕ} {W : Weight n} (hW : W.IsFinite) :
    IsCnWeight W.toRealTuple := by
  refine ⟨fun i => W.one_le_toRealTuple (hW i), fun i j hij => ?_⟩
  have hpos : 0 < W.recip j := (W.isFinite_iff_recip_pos.mp hW) j
  exact inv_anti₀ hpos (W.antitone_recip hij)

/-- Bundled `ℂⁿ`-weight `Λ = (λ_1, …, λ_n)` with real entries `1 ≤ λ_1 ≤ ⋯ ≤ λ_n`
(`c84:conv:W2-weights` (2)). -/
@[ext] structure CnWeight (n : ℕ) where
  /-- Coordinate weights `λ_1, …, λ_n` (`0`-indexed). -/
  val : Fin n → ℝ
  /-- Every entry satisfies `1 ≤ λ_i`. -/
  one_le : ∀ i : Fin n, 1 ≤ val i
  /-- Entries are nondecreasing: `λ_1 ≤ ⋯ ≤ λ_n`. -/
  mono : Monotone val

namespace CnWeight

variable {n : ℕ}

instance : CoeFun (CnWeight n) (fun _ => Fin n → ℝ) where
  coe := CnWeight.val

@[simp] theorem val_eq_coe (Λ : CnWeight n) : Λ.val = ⇑Λ := rfl

theorem isCnWeight (Λ : CnWeight n) : IsCnWeight (⇑Λ) :=
  ⟨Λ.one_le, Λ.mono⟩

theorem pos (Λ : CnWeight n) (i : Fin n) : 0 < Λ i :=
  Λ.isCnWeight.pos i

/-- Reciprocal tuple `μ_i = 1 / λ_i ∈ (0, 1]` of a `ℂⁿ`-weight `Λ`. -/
noncomputable def recip (Λ : CnWeight n) : Fin n → ℝ :=
  cnRecip Λ.val

@[simp] theorem recip_apply (Λ : CnWeight n) (i : Fin n) : Λ.recip i = (Λ i)⁻¹ := rfl

theorem recip_pos (Λ : CnWeight n) (i : Fin n) : 0 < Λ.recip i :=
  Λ.isCnWeight.recip_pos i

theorem recip_le_one (Λ : CnWeight n) (i : Fin n) : Λ.recip i ≤ 1 :=
  Λ.isCnWeight.recip_le_one i

theorem antitone_recip (Λ : CnWeight n) : Antitone Λ.recip :=
  Λ.isCnWeight.antitone_recip

theorem isRecipCnWeight (Λ : CnWeight n) : IsRecipCnWeight Λ.recip :=
  Λ.isCnWeight.isRecipCnWeight

/-- Monomial weight `wt_Λ(α, β) = ∑_i (α_i + β_i) / λ_i` (`c84:conv:W2-weights` (4)). -/
noncomputable abbrev monomWt (Λ : CnWeight n) (α β : Fin n → ℕ) : ℝ :=
  Catlin.wt Λ.recip α β

/-- Convert any finite Catlin weight `W ∈ Γ_n` (`W.IsFinite`) into a `CnWeight n`
(`c84:conv:W2-weights` (2): "Every finite element of `Γ_n` is a `ℂⁿ`-weight"). -/
noncomputable def ofWeight {W : Weight n} (hW : W.IsFinite) : CnWeight n where
  val := W.toRealTuple
  one_le := (isCnWeight_toRealTuple hW).1
  mono := (isCnWeight_toRealTuple hW).2

@[simp] theorem coe_ofWeight {W : Weight n} (hW : W.IsFinite) :
    ⇑(ofWeight hW) = W.toRealTuple := rfl

@[simp] theorem recip_ofWeight {W : Weight n} (hW : W.IsFinite) :
    (ofWeight hW).recip = W.recip :=
  cnRecip_toRealTuple W

end CnWeight

/-- Bundled parameter weight `Λ* = (λ_1, …, λ_n; ε)` consisting of an underlying `ℂⁿ`-weight `Λ`
and a strictly positive parameter scale `ε ∈ (0, ∞)` (`c84:conv:W2-weights` (3)). -/
@[ext] structure ParamWeight (n : ℕ) where
  /-- Underlying `ℂⁿ`-weight `Λ = (λ_1, …, λ_n)`. -/
  base : CnWeight n
  /-- Parameter weight `ε ∈ (0, ∞)`. -/
  eps : ℝ
  /-- Strict positivity `0 < ε`. -/
  eps_pos : 0 < eps

namespace ParamWeight

variable {n : ℕ}

/-- Underlying coordinate weight tuple `λ : Fin n → ℝ`. -/
def lam (Ls : ParamWeight n) : Fin n → ℝ := Ls.base.val

/-- Underlying reciprocal `ℂⁿ`-weight tuple `μ_i = 1 / λ_i`. -/
noncomputable def recip (Ls : ParamWeight n) : Fin n → ℝ := Ls.base.recip

/-- Combined reciprocal weight `Sum.elim μ (fun _ => 1 / ε)` on `Fin n ⊕ Fin N`. -/
noncomputable abbrev paramRecip (Ls : ParamWeight n) (N : ℕ) : Fin n ⊕ Fin N → ℝ :=
  paramWt Ls.recip Ls.eps

/-- Monomial `Λ*`-weight `wt_{Λ*}(α, β, γ, δ)` (`c84:conv:W2-weights` (4)). -/
noncomputable abbrev wt {N : ℕ} (Ls : ParamWeight n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : ℝ :=
  wtParam Ls.recip Ls.eps α β γ δ

theorem isParamWeight (Ls : ParamWeight n) : IsParamWeight Ls.lam Ls.eps :=
  ⟨Ls.base.isCnWeight, Ls.eps_pos⟩

/-- Construct a `ParamWeight n` from a finite `W : Weight n` and `0 < ε`. -/
noncomputable def ofWeight {W : Weight n} (hW : W.IsFinite) {ε : ℝ} (hε : 0 < ε) :
    ParamWeight n where
  base := CnWeight.ofWeight hW
  eps := ε
  eps_pos := hε

@[simp] theorem recip_ofWeight {W : Weight n} (hW : W.IsFinite) {ε : ℝ} (hε : 0 < ε) :
    (ofWeight hW hε).recip = W.recip :=
  CnWeight.recip_ofWeight hW

@[simp] theorem eps_ofWeight {W : Weight n} (hW : W.IsFinite) {ε : ℝ} (hε : 0 < ε) :
    (ofWeight hW hε).eps = ε := rfl

theorem paramRecip_pos (Ls : ParamWeight n) (N : ℕ) (s : Fin n ⊕ Fin N) :
    0 < Ls.paramRecip N s := by
  cases s with
  | inl i => exact Ls.base.recip_pos i
  | inr _ => exact one_div_pos.mpr Ls.eps_pos

end ParamWeight

section WeightPosAPI

theorem paramWt_pos {n N : ℕ} {μ : Fin n → ℝ} {ε : ℝ} (hμ : ∀ i, 0 < μ i) (hε : 0 < ε)
    (s : Fin n ⊕ Fin N) : 0 < paramWt μ ε s := by
  cases s with
  | inl i => exact hμ i
  | inr _ => exact one_div_pos.mpr hε

theorem wt_eq_zero_iff_of_pos {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    (A B : ι → ℕ) : Catlin.wt μ A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h0
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ ((A i : ℝ) + (B i : ℝ)) * μ i :=
      fun i _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt (hμ i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have hi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (ne_of_gt (hμ i))
      have ha : (A i : ℝ) = 0 := by
        have : (0 : ℝ) ≤ A i := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ B i := Nat.cast_nonneg _
        linarith
      exact Nat.cast_eq_zero.mp ha
    · have hi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (ne_of_gt (hμ i))
      have hb : (B i : ℝ) = 0 := by
        have : (0 : ℝ) ≤ A i := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ B i := Nat.cast_nonneg _
        linarith
      exact Nat.cast_eq_zero.mp hb
  · rintro ⟨rfl, rfl⟩
    exact wt_zero μ

theorem wtParam_eq_zero_iff_of_pos {n N : ℕ} {μ : Fin n → ℝ} {ε : ℝ}
    (hμ : ∀ i, 0 < μ i) (hε : 0 < ε) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    wtParam μ ε α β γ δ = 0 ↔ α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  rw [wtParam, wt_eq_zero_iff_of_pos (paramWt_pos hμ hε)]
  constructor
  · rintro ⟨hAG, hBD⟩
    exact ⟨funext fun i => congrFun hAG (Sum.inl i),
      funext fun i => congrFun hBD (Sum.inl i),
      funext fun l => congrFun hAG (Sum.inr l),
      funext fun l => congrFun hBD (Sum.inr l)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by ext x; cases x <;> rfl, by ext x; cases x <;> rfl⟩

theorem ParamWeight.wt_nonneg {n N : ℕ} (Ls : ParamWeight n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : 0 ≤ Ls.wt α β γ δ :=
  wtParam_nonneg (fun i => le_of_lt (Ls.base.recip_pos i)) (le_of_lt Ls.eps_pos) α β γ δ

theorem ParamWeight.wt_eq_zero_iff {n N : ℕ} (Ls : ParamWeight n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Ls.wt α β γ δ = 0 ↔ α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 :=
  wtParam_eq_zero_iff_of_pos Ls.base.recip_pos Ls.eps_pos α β γ δ

end WeightPosAPI

/-! ## 2. Pure and `z`-mixed monomials and polynomials (`c84:conv:W2-weights` (7)) -/

/-- A multi-index pair `(A, B)` is pure if it is nonconstant (`(A, B) ≠ (0, 0)`) and either purely
holomorphic (`B = 0`) or purely antiholomorphic (`A = 0`) (`c84:conv:W2-weights` (7)). -/
def IsPureIdx {ι : Type*} (A B : ι → ℕ) : Prop :=
  (B = 0 ∧ A ≠ 0) ∨ (A = 0 ∧ B ≠ 0)

/-- Explicit parameter-space pure-monomial predicate (`c84:conv:W2-weights` (7)):
`(β = 0, δ = 0, (α, γ) ≠ 0)` or `(α = 0, γ = 0, (β, δ) ≠ 0)`. -/
def IsPureParamIdx {n N : ℕ} (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : Prop :=
  (β = 0 ∧ δ = 0 ∧ (α ≠ 0 ∨ γ ≠ 0)) ∨ (α = 0 ∧ γ = 0 ∧ (β ≠ 0 ∨ δ ≠ 0))

theorem isPureIdx_sumElim_iff {n N : ℕ} (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    IsPureIdx (Sum.elim α γ) (Sum.elim β δ) ↔ IsPureParamIdx α β γ δ := by
  have hz : ∀ (u : Fin n → ℕ) (v : Fin N → ℕ), Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
    intro u v
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun l => congrFun h (Sum.inr l)⟩
    · rintro ⟨rfl, rfl⟩
      ext x; cases x <;> rfl
  have hnz : ∀ (u : Fin n → ℕ) (v : Fin N → ℕ), Sum.elim u v ≠ 0 ↔ u ≠ 0 ∨ v ≠ 0 := by
    intro u v
    rw [ne_eq, hz, not_and_or]
  simp only [IsPureIdx, IsPureParamIdx, hz, hnz, and_assoc]

/-- A polynomial `p ∈ Poly ι` is without pure terms if no pure monomial occurs in `p`
(`c84:conv:W2-weights` (7)). Constants (`A = 0, B = 0`) are not pure. -/
def WithoutPureTerms {ι : Type*} [Finite ι] (p : Poly ι) : Prop :=
  ∀ A B : ι → ℕ, Poly.zcoeff p A B ≠ 0 → ¬ IsPureIdx A B

theorem withoutPureTerms_iff {ι : Type*} [Finite ι] (p : Poly ι) :
    WithoutPureTerms p ↔
      ∀ A B : ι → ℕ, Poly.zcoeff p A B ≠ 0 → (B = 0 → A = 0) ∧ (A = 0 → B = 0) := by
  unfold WithoutPureTerms IsPureIdx
  refine forall_congr' fun A => forall_congr' fun B => imp_congr_right fun _ => ?_
  tauto

theorem withoutPureTerms_param_iff {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    WithoutPureTerms p ↔
      ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
        Poly.zcoeffParam p α β γ δ ≠ 0 → ¬ IsPureParamIdx α β γ δ := by
  unfold WithoutPureTerms
  constructor
  · intro h α β γ δ hc
    rw [← isPureIdx_sumElim_iff]
    exact h (Sum.elim α γ) (Sum.elim β δ) hc
  · intro h A B hc
    have hA : Sum.elim (fun i => A (Sum.inl i)) (fun l => A (Sum.inr l)) = A := by
      ext s; cases s <;> rfl
    have hB : Sum.elim (fun i => B (Sum.inl i)) (fun l => B (Sum.inr l)) = B := by
      ext s; cases s <;> rfl
    rw [← hA, ← hB] at hc ⊢
    rw [isPureIdx_sumElim_iff]
    exact h _ _ _ _ hc

/-- A polynomial `p ∈ ℂ[z, z̄]` is `z`-mixed if every occurring monomial has `α ≠ 0` and `β ≠ 0`
(`c84:conv:W2-weights` (7)). -/
def IsZMixed {n : ℕ} (p : Poly (Fin n)) : Prop :=
  ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → α ≠ 0 ∧ β ≠ 0

/-- A polynomial `p ∈ ℂ[z, z̄, θ, θ̄]` is `z`-mixed if every occurring monomial has `α ≠ 0` and
`β ≠ 0` (`c84:conv:W2-weights` (7)). -/
def IsZMixedParam {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ), Poly.zcoeffParam p α β γ δ ≠ 0 → α ≠ 0 ∧ β ≠ 0

theorem IsZMixed.withoutPureTerms {n : ℕ} {p : Poly (Fin n)} (hp : IsZMixed p) :
    WithoutPureTerms p := by
  intro α β hc hpure
  obtain ⟨hα, hβ⟩ := hp α β hc
  rcases hpure with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hβ rfl
  · exact hα rfl

theorem IsZMixedParam.withoutPureTerms {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) : WithoutPureTerms p := by
  rw [withoutPureTerms_param_iff]
  intro α β γ δ hc hpure
  obtain ⟨hα, hβ⟩ := hp α β γ δ hc
  rcases hpure with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · exact hβ rfl
  · exact hα rfl

@[simp] theorem withoutPureTerms_zero {ι : Type*} [Finite ι] :
    WithoutPureTerms (0 : Poly ι) := by
  intro A B hc
  simp [Poly.zcoeff] at hc

theorem withoutPureTerms_C {ι : Type*} [Finite ι] (c : ℂ) :
    WithoutPureTerms (MvPolynomial.C c : Poly ι) := by
  classical
  intro A B hc
  simp only [Poly.zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : Poly.biIdx A B = 0
  · have hA : A = 0 := funext fun i => by
      simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl i)) h0
    have hB : B = 0 := funext fun i => by
      simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr i)) h0
    subst hA; subst hB
    rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne rfl
  · simp [Ne.symm h0] at hc

theorem WithoutPureTerms.add {ι : Type*} [Finite ι] {p q : Poly ι}
    (hp : WithoutPureTerms p) (hq : WithoutPureTerms q) : WithoutPureTerms (p + q) := by
  intro A B hc
  have hadd : Poly.zcoeff (p + q) A B = Poly.zcoeff p A B + Poly.zcoeff q A B := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p A B = 0
  · exact hq A B fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp A B h1

theorem WithoutPureTerms.smul {ι : Type*} [Finite ι] (c : ℂ) {p : Poly ι}
    (hp : WithoutPureTerms p) : WithoutPureTerms (c • p) := by
  intro A B hc
  apply hp A B
  intro h0
  apply hc
  simpa [Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

@[simp] theorem isZMixed_zero {n : ℕ} : IsZMixed (0 : Poly (Fin n)) := by
  intro α β hc
  simp [Poly.zcoeff] at hc

theorem IsZMixed.add {n : ℕ} {p q : Poly (Fin n)} (hp : IsZMixed p) (hq : IsZMixed q) :
    IsZMixed (p + q) := by
  intro α β hc
  have hadd : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p α β = 0
  · exact hq α β fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp α β h1

@[simp] theorem isZMixedParam_zero {n N : ℕ} : IsZMixedParam (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc
  simp [Poly.zcoeffParam, Poly.zcoeff] at hc

theorem IsZMixedParam.add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) (hq : IsZMixedParam q) : IsZMixedParam (p + q) := by
  intro α β γ δ hc
  have hadd : Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
    simp [Poly.zcoeffParam, Poly.zcoeff]
  by_cases h1 : Poly.zcoeffParam p α β γ δ = 0
  · exact hq α β γ δ fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp α β γ δ h1

/-- At `θ = 0`, a parameter polynomial without pure terms slices to a polynomial without pure
terms on `ℂⁿ` (`c84:aux:W2-slice-normalized` Step 2). -/
theorem WithoutPureTerms.slice_zero {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : WithoutPureTerms p) : WithoutPureTerms (Poly.slice p 0) := by
  intro α β hc
  rw [Poly.zcoeff_slice_zero] at hc
  have hnp := (withoutPureTerms_param_iff p).mp hp α β 0 0 hc
  rintro (⟨rfl, hα⟩ | ⟨rfl, hβ⟩)
  · exact hnp (Or.inl ⟨rfl, rfl, Or.inl hα⟩)
  · exact hnp (Or.inr ⟨rfl, rfl, Or.inl hβ⟩)

/-- Every formal slice `Poly.slice p θ` of a `z`-mixed parameter polynomial `p` is `z`-mixed on
`ℂⁿ` (hence has no pure terms). -/
theorem IsZMixedParam.slice {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) (θ : Cn N) : IsZMixed (Poly.slice p θ) := by
  intro α β hc
  obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
  exact hp α β γ δ hγδ

theorem withoutPureTerms_equivZero_iff {n : ℕ} (p : Poly (Fin n ⊕ Fin 0)) :
    WithoutPureTerms p ↔ WithoutPureTerms (Poly.equivZero p) := by
  rw [withoutPureTerms_param_iff]
  unfold WithoutPureTerms IsPureIdx IsPureParamIdx
  constructor
  · intro h α β hc
    have hc' : Poly.zcoeffParam p α β 0 0 ≠ 0 := by simpa using hc
    have h0 := h α β 0 0 hc'
    rintro (⟨rfl, hα⟩ | ⟨rfl, hβ⟩)
    · exact h0 (Or.inl ⟨rfl, rfl, Or.inl hα⟩)
    · exact h0 (Or.inr ⟨rfl, rfl, Or.inl hβ⟩)
  · intro h α β γ δ hc
    have hγ : γ = 0 := Subsingleton.elim γ 0
    have hδ : δ = 0 := Subsingleton.elim δ 0
    subst hγ; subst hδ
    have hc' : Poly.zcoeff (Poly.equivZero p) α β ≠ 0 := by simpa using hc
    have h0 := h α β hc'
    rintro (⟨rfl, _, hα | h0ne⟩ | ⟨rfl, _, hβ | h0ne⟩)
    · exact h0 (Or.inl ⟨rfl, hα⟩)
    · exact h0ne rfl
    · exact h0 (Or.inr ⟨rfl, hβ⟩)
    · exact h0ne rfl

theorem isZMixedParam_equivZero_iff {n : ℕ} (p : Poly (Fin n ⊕ Fin 0)) :
    IsZMixedParam p ↔ IsZMixed (Poly.equivZero p) := by
  unfold IsZMixedParam IsZMixed
  constructor
  · intro h α β hc
    exact h α β 0 0 (by simpa using hc)
  · intro h α β γ δ hc
    exact h α β (by simpa using hc)

/-! ## 3. Coordinate blocks `z'`, `z''` and polynomial variable dependence (`c84:conv:W2-weights` (8)) -/

/-- `p ∈ ℂ[z, z̄]` depends only on the `z`-coordinates in `S ⊆ Fin n`: every occurring monomial has
`α i = 0` and `β i = 0` for all `i ∉ S`. -/
def DependsOnZ {n : ℕ} (S : Set (Fin n)) (p : Poly (Fin n)) : Prop :=
  ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → ∀ i : Fin n, i ∉ S → α i = 0 ∧ β i = 0

/-- `p ∈ ℂ[z, z̄, θ, θ̄]` depends only on `(z_S, θ)`: every occurring monomial has `α i = 0` and
`β i = 0` for all `i ∉ S`. -/
def DependsOnZParam {n N : ℕ} (S : Set (Fin n)) (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
    Poly.zcoeffParam p α β γ δ ≠ 0 → ∀ i : Fin n, i ∉ S → α i = 0 ∧ β i = 0

/-- `p ∈ ℂ[z, z̄]` depends only on coordinates with `0`-based index `≥ m` (for `m = p + 1`, this is
`z'' = (z_{p+2}, …, z_n)`; for `m = k.val + 1`, this is `(z_{k+1}, …, z_n)`). -/
abbrev DependsOnZFrom {n : ℕ} (m : ℕ) (p : Poly (Fin n)) : Prop :=
  DependsOnZ {i : Fin n | m ≤ i.val} p

/-- `p ∈ ℂ[z, z̄, θ, θ̄]` depends only on `θ` and `z_i` with `0`-based index `≥ m`
(for `m = p + 1`, this is `(z'', θ)` in `c84:def:param-family` (g) (6.2)). -/
abbrev DependsOnZParamFrom {n N : ℕ} (m : ℕ) (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  DependsOnZParam {i : Fin n | m ≤ i.val} p

/-- Coordinate projection setting `z_i = 0` outside `S ⊆ Fin n`. -/
noncomputable def projCoords {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)] (z : Cn n) : Cn n :=
  Cn.mk fun i => if i ∈ S then z i else 0

/-- Coordinate projection onto `z' = (z_2, …, z_{p+1})` (`1 ≤ i.val ≤ p`, `c84:conv:W2-weights` (8)). -/
noncomputable def zPrime {n : ℕ} (p : ℕ) (z : Cn n) : Cn n :=
  projCoords {i : Fin n | 1 ≤ i.val ∧ i.val ≤ p} z

/-- Coordinate projection onto `z'' = (z_{p+2}, …, z_n)` (`p + 1 ≤ i.val`, `c84:conv:W2-weights` (8)). -/
noncomputable def zDoublePrime {n : ℕ} (p : ℕ) (z : Cn n) : Cn n :=
  projCoords {i : Fin n | p + 1 ≤ i.val} z

/-- Coordinate projection onto `(z_{k+1}, …, z_n)` (`k.val + 1 ≤ i.val`, `c84:def:normalized` (5.1)). -/
noncomputable def zTailAfter {n : ℕ} (k : Fin n) (z : Cn n) : Cn n :=
  projCoords {i : Fin n | k.val + 1 ≤ i.val} z

@[simp] theorem projCoords_apply {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)]
    (z : Cn n) (i : Fin n) : projCoords S z i = if i ∈ S then z i else 0 := rfl

@[simp] theorem dependsOnZ_zero {n : ℕ} (S : Set (Fin n)) :
    DependsOnZ S (0 : Poly (Fin n)) := by
  intro α β hc
  simp [Poly.zcoeff] at hc

theorem dependsOnZ_C {n : ℕ} (S : Set (Fin n)) (c : ℂ) :
    DependsOnZ S (MvPolynomial.C c : Poly (Fin n)) := by
  classical
  intro α β hc i _
  simp only [Poly.zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : Poly.biIdx α β = 0
  · exact ⟨by simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl i)) h0,
      by simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr i)) h0⟩
  · simp [Ne.symm h0] at hc

theorem DependsOnZ.mono {n : ℕ} {S T : Set (Fin n)} {p : Poly (Fin n)}
    (hp : DependsOnZ S p) (hST : S ⊆ T) : DependsOnZ T p :=
  fun α β hc i hiT => hp α β hc i fun hiS => hiT (hST hiS)

theorem DependsOnZ.add {n : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n)}
    (hp : DependsOnZ S p) (hq : DependsOnZ S q) : DependsOnZ S (p + q) := by
  intro α β hc i hi
  have hadd : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
    simp [Poly.zcoeff]
  by_cases h1 : Poly.zcoeff p α β = 0
  · exact hq α β (fun h2 => hc (by rw [hadd, h1, h2, add_zero])) i hi
  · exact hp α β h1 i hi

@[simp] theorem dependsOnZParam_zero {n N : ℕ} (S : Set (Fin n)) :
    DependsOnZParam S (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc
  simp [Poly.zcoeffParam, Poly.zcoeff] at hc

theorem DependsOnZParam.mono {n N : ℕ} {S T : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (hST : S ⊆ T) : DependsOnZParam T p :=
  fun α β γ δ hc i hiT => hp α β γ δ hc i fun hiS => hiT (hST hiS)

theorem DependsOnZParam.add {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (hq : DependsOnZParam S q) : DependsOnZParam S (p + q) := by
  intro α β γ δ hc i hi
  have hadd : Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
    simp [Poly.zcoeffParam, Poly.zcoeff]
  by_cases h1 : Poly.zcoeffParam p α β γ δ = 0
  · exact hq α β γ δ (fun h2 => hc (by rw [hadd, h1, h2, add_zero])) i hi
  · exact hp α β γ δ h1 i hi

theorem DependsOnZParam.slice {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (θ : Cn N) : DependsOnZ S (Poly.slice p θ) := by
  intro α β hc i hi
  obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
  exact hp α β γ δ hγδ i hi

theorem dependsOnZParam_equivZero_iff {n : ℕ} (S : Set (Fin n)) (p : Poly (Fin n ⊕ Fin 0)) :
    DependsOnZParam S p ↔ DependsOnZ S (Poly.equivZero p) := by
  unfold DependsOnZParam DependsOnZ
  constructor
  · intro h α β hc i hi
    exact h α β 0 0 (by simpa using hc) i hi
  · intro h α β γ δ hc i hi
    exact h α β (by simpa using hc) i hi

/-- If `p` depends only on `z_i` with `i ∈ S`, evaluating `Poly.toFn p` at `projCoords S z` equals
`Poly.toFn p z`. -/
theorem DependsOnZ.toFn_projCoords {n : ℕ} {S : Set (Fin n)} [DecidablePred (· ∈ S)]
    {p : Poly (Fin n)} (hp : DependsOnZ S p) (z : Cn n) :
    Poly.toFn p (projCoords S z) = Poly.toFn p z := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [Poly.toFn, Poly.zeval, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_ne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  let α : Fin n → ℕ := fun i => d (Sum.inl i)
  let β : Fin n → ℕ := fun i => d (Sum.inr i)
  have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
  have hc : Poly.zcoeff p α β ≠ 0 := by rwa [Poly.zcoeff, hbi]
  have hind := hp α β hc
  rw [← hbi, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, Poly.biIdx_inl, (hind i hi).1]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, Poly.biIdx_inr, (hind i hi).2]

/-- Parameter-space counterpart: if `p` depends only on `(z_S, θ)`, evaluating `Poly.toFnParam p`
at `(projCoords S z, θ)` equals `Poly.toFnParam p (z, θ)`. -/
theorem DependsOnZParam.toFnParam_projCoords {n N : ℕ} {S : Set (Fin n)} [DecidablePred (· ∈ S)]
    {p : Poly (Fin n ⊕ Fin N)} (hp : DependsOnZParam S p) (z : Cn n) (θ : Cn N) :
    Poly.toFnParam p (projCoords S z, θ) = Poly.toFnParam p (z, θ) := by
  change paramSlice (Poly.toFnParam p) θ (projCoords S z) = paramSlice (Poly.toFnParam p) θ z
  rw [← Poly.toFn_slice]
  exact (hp.slice θ).toFn_projCoords z

end W2

end Catlin.C84

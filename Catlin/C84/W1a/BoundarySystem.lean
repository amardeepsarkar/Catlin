import Mathlib
import Catlin.C84.W1a.List
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.GermConvention

/-!
# Catlin.C84.W1a.BoundarySystem

Boundary-system data `(D1)`, the germ spaces `𝒯_2(z)`, `𝒯_{μ+1}(ℬ_μ)_z` and pointwise subspaces
`T_{μ+1,z}` `(D2)`, the infimum `c*_{μ+1}(ℬ_μ; z)` `(D3)`, and Catlin's `BoundarySystem` of rank
`p` and codimension `n − v` `(BS1)`–`(BS2)` (blueprint `c84:def:boundary-system`, Catlin 1984 §2,
pp. 533–536, (2.9)).

Index convention:
* `r ⟨0, hn⟩` is `r_1`; `r k` for `p + 1 ≤ k.val < v` is `r_{p+2}, …, r_v`.
* `L j` for `1 ≤ j.val ≤ p` is `L_2, …, L_{p+1}`; `L k` for `p + 1 ≤ k.val < v` is `L_{p+2}, …, L_v`.
* `c k`, `w k`, `useIm k` for `p + 1 ≤ k.val < v` are `c_{p+2..v}`, `w_{p+2..v}`, `ε_{p+2..v}`.
* In `SatisfiesTOn`, `IsSectionT`, `pointwiseT`, and `cStar`, the parameter `μ : ℕ` is the 1-based
  blueprint prefix length (`p + 1 ≤ μ ≤ v`), so `𝒯_{μ+1}(ℬ_μ)` and `c*_{μ+1}(ℬ_μ; z)` place the
  test field `X` at 0-based slot `⟨μ, _⟩ : Fin n` (blueprint index `μ + 1`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- Real or imaginary part selector `ε_k ∈ {Re, Im}` (`false ↦ Re`, `true ↦ Im`). -/
def realPartChoice (useIm : Bool) (z : ℂ) : ℝ :=
  if useIm then z.im else z.re

@[simp] theorem realPartChoice_false (z : ℂ) : realPartChoice false z = z.re := rfl

@[simp] theorem realPartChoice_true (z : ℂ) : realPartChoice true z = z.im := rfl

/-- `(D1)` Raw data tuple `ℬ` of a boundary system on `ℂⁿ`, before imposing `(BS1)`–`(BS2)`.
Values outside the active index ranges are unread junk. -/
structure BoundaryData (n : ℕ) where
  /-- Defining functions: `r 0 = r_1`, and `r k` (`p + 1 ≤ k.val < v`) for `r_{p+2}, …, r_v`. -/
  r : Fin n → Cn n → ℝ
  /-- Special `(1,0)` vector fields `L j` (`1 ≤ j.val < v`) for `L_2, …, L_v`. -/
  L : Fin n → VField n
  /-- Positive real numbers `c k` (`p + 1 ≤ k.val < v`) for `c_{p+2}, …, c_v`. -/
  c : Fin n → ℝ
  /-- Ordered admissible words `w k` (`p + 1 ≤ k.val < v`) for `w_{p+2}, …, w_v`. -/
  w : Fin n → Word n
  /-- Choice `ε_k ∈ {Re, Im}` (`false = Re`, `true = Im`) for `p + 1 ≤ k.val < v`. -/
  useIm : Fin n → Bool

/-- `(D2)` Membership in `𝒯_2(z)`: `g = (U', X)` is a smooth `(1,0)` field germ at `z` inside `U`
satisfying `X r₁ ≡ 0` on `U'`. -/
def IsSectionT2 {U : Set (Cn n)} (r₁ : Cn n → ℝ) {z : Cn n} (g : GermConvention n U z) : Prop :=
  ∀ w ∈ g.nhd, g.field.apply (cplx r₁) w = 0

namespace BoundaryData

/-- Identities defining `𝒯_{μ+1}(ℬ_μ)` on a set `S ⊆ ℂⁿ` (`(D2)`, for 1-based `μ`):
`X r_1 ≡ 0`, `∂∂̄r_1(X, L̄_j) ≡ 0` (`2 ≤ j ≤ p+1`), and `X r_k ≡ 0` (`p+2 ≤ k ≤ μ`). -/
def SatisfiesTOn (D : BoundaryData n) (p μ : ℕ) (hn : 0 < n) (S : Set (Cn n))
    (X : VField n) : Prop :=
  (∀ w ∈ S, X.apply (cplx (D.r ⟨0, hn⟩)) w = 0) ∧
  (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → ∀ w ∈ S,
    CVField.ddbar (cplx (D.r ⟨0, hn⟩)) (CVField.ofHol X) (CVField.ofBar (D.L j)) w = 0) ∧
  (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ∀ w ∈ S, X.apply (cplx (D.r k)) w = 0)

theorem SatisfiesTOn.mono {D : BoundaryData n} {p μ : ℕ} {hn : 0 < n} {S S' : Set (Cn n)}
    {X : VField n} (h : D.SatisfiesTOn p μ hn S X) (hsub : S' ⊆ S) :
    D.SatisfiesTOn p μ hn S' X :=
  ⟨fun w hw => h.1 w (hsub hw),
   fun j hj1 hjp w hw => h.2.1 j hj1 hjp w (hsub hw),
   fun k hk1 hkμ w hw => h.2.2 k hk1 hkμ w (hsub hw)⟩

/-- `(D2)` Membership of a germ representative `g = (U', X)` at `z` in `𝒯_{μ+1}(ℬ_μ)_z`
(for 1-based `μ` with `p + 1 ≤ μ ≤ min(v, n - 1)`). -/
def IsSectionT (D : BoundaryData n) (U : Set (Cn n)) (p μ : ℕ) (hn : 0 < n) (z : Cn n)
    (g : GermConvention n U z) : Prop :=
  D.SatisfiesTOn p μ hn g.nhd g.field

/-- `(D2)` Pointwise complex subspace `T_{μ+1, z} ⊆ ℂⁿ` (defined for all `p, μ`, including `μ = n`):
`{ξ ∈ ℂⁿ : ∂r_1(z)ξ = 0, ∂∂̄r_1(z)(ξ, L̄_j(z)) = 0 (2 ≤ j ≤ p+1), ∂r_k(z)ξ = 0 (p+2 ≤ k ≤ μ)}`. -/
noncomputable def pointwiseT (D : BoundaryData n) (p μ : ℕ) (z : Cn n) :
    Submodule ℂ (Cn n) where
  carrier := {ξ : Cn n |
    (∀ hn : 0 < n, dAt (cplx (D.r ⟨0, hn⟩)) z ξ = 0) ∧
    (∀ hn : 0 < n, ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      LeviForm (D.r ⟨0, hn⟩) z ξ (D.L j z) = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → dAt (cplx (D.r k)) z ξ = 0)}
  zero_mem' := by
    refine ⟨fun _ => by simp [dAt_def], fun _ _ _ _ => LeviForm_zero_left _ _ _,
      fun _ _ _ => by simp [dAt_def]⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩
    refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun k hk1 hkμ => ?_⟩
    · simp only [dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      have e1 := h1a hn; have e2 := h2a hn
      simp only [dAt_def] at e1 e2
      rw [e1, e2, add_zero]
    · rw [LeviForm_add_left, h1b hn j hj1 hjp, h2b hn j hj1 hjp, add_zero]
    · simp only [dAt_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      have e1 := h1c k hk1 hkμ; have e2 := h2c k hk1 hkμ
      simp only [dAt_def] at e1 e2
      rw [e1, e2, add_zero]
  smul_mem' := by
    rintro c ξ ⟨ha, hb, hc⟩
    refine ⟨fun hn => ?_, fun hn j hj1 hjp => ?_, fun k hk1 hkμ => ?_⟩
    · have e := ha hn
      rw [dAt_eq_dzDir, dzDir_smul_dir, ← dAt_eq_dzDir, e, mul_zero]
    · rw [LeviForm_smul_left, hb hn j hj1 hjp, mul_zero]
    · have e := hc k hk1 hkμ
      rw [dAt_eq_dzDir, dzDir_smul_dir, ← dAt_eq_dzDir, e, mul_zero]

theorem mem_pointwiseT_of_satisfiesTOn {D : BoundaryData n} {p μ : ℕ} (hn : 0 < n)
    {S : Set (Cn n)} {X : VField n} (h : D.SatisfiesTOn p μ hn S X)
    {z : Cn n} (hz : z ∈ S) : X z ∈ D.pointwiseT p μ z := by
  refine ⟨fun _ => ?_, fun _ j hj1 hjp => ?_, fun k hk1 hkμ => ?_⟩
  · rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
    exact h.1 z hz
  · rw [LeviForm, ← CVField.ddbar_ofHol_ofBar]
    exact h.2.1 j hj1 hjp z hz
  · rw [dAt_eq_dzDir, ← VField.apply_eq_dzDir]
    exact h.2.2 k hk1 hkμ z hz

/-- `(D3)` `ENNReal`-valued infimum `c*_{μ+1}(ℬ_μ; z)` over ordered `(μ+1)`-admissible words `w`
and germs `g ∈ 𝒯_{μ+1}(ℬ_μ)_z` with `(ℒ(w; L_{p+2}, …, L_μ, X) ∂r_1)(z) ≠ 0`
(`⊤` when empty or when `μ ≥ n` or `n = 0`). -/
noncomputable def cStarENNReal (D : BoundaryData n) (U : Set (Cn n)) (p μ : ℕ)
    (z : Cn n) : ℝ≥0∞ :=
  if hμ : 0 < n ∧ μ < n then
    let μIdx : Fin n := ⟨μ, hμ.2⟩
    sInf {t : ℝ≥0∞ | ∃ (w : Word n) (g : GermConvention n U z),
      w.IsOrdered ∧
      w.IsAdmissible p μIdx D.c ∧
      D.IsSectionT U p μ hμ.1 z g ∧
      evalListD (cplx (D.r ⟨0, hμ.1⟩)) (Word.realizeWith D.L μIdx g.field w) z ≠ 0 ∧
      t = ENNReal.ofReal (w.cVal p μIdx D.c)}
  else ⊤

/-- `(D3)` The infimum `c*_{μ+1}(ℬ_μ; z) ∈ (0, ∞]` (`WithTop ℝ`), with `inf ∅ = ⊤`. -/
noncomputable def cStar (D : BoundaryData n) (U : Set (Cn n)) (p μ : ℕ)
    (z : Cn n) : WithTop ℝ :=
  ennrealToWithTopReal (D.cStarENNReal U p μ z)

theorem cStar_of_ge (D : BoundaryData n) (U : Set (Cn n)) (p : ℕ) {μ : ℕ}
    (hμ : n ≤ μ) (z : Cn n) : D.cStar U p μ z = ⊤ := by
  have hn : ¬ (0 < n ∧ μ < n) := fun h => by omega
  simp [cStar, cStarENNReal, hn]

theorem cStar_le_of_witness (D : BoundaryData n) {U : Set (Cn n)} {p μ : ℕ}
    (hn : 0 < n) (hμ : μ < n) {z : Cn n} {w : Word n} {g : GermConvention n U z}
    (hord : w.IsOrdered) (hadm : w.IsAdmissible p ⟨μ, hμ⟩ D.c)
    (hsec : D.IsSectionT U p μ hn z g)
    (hne : evalListD (cplx (D.r ⟨0, hn⟩)) (Word.realizeWith D.L ⟨μ, hμ⟩ g.field w) z ≠ 0) :
    D.cStar U p μ z ≤ ((w.cVal p ⟨μ, hμ⟩ D.c : ℝ) : WithTop ℝ) := by
  have hcpos : 0 ≤ w.cVal p ⟨μ, hμ⟩ D.c := le_of_lt (Word.cVal_pos hadm)
  rw [cStar, ← ennrealToWithTopReal_ofReal hcpos, ennrealToWithTopReal_le_iff]
  have hcond : 0 < n ∧ μ < n := ⟨hn, hμ⟩
  simp only [cStarENNReal, hcond]
  exact sInf_le ⟨w, g, hord, hadm, hsec, hne, rfl⟩

end BoundaryData

/-- [c84:def:boundary-system] A boundary system `ℬ_v` of rank `p` and codimension `n − v` for
`r₁ = r ⟨0, hn⟩` at `z₀` on `U` (Catlin 1984 §2, pp. 533–536, (2.9)). -/
structure BoundarySystem (n : ℕ) (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ)
    extends BoundaryData n where
  /-- Ambient dimension is positive (`1 ≤ p + 1 ≤ v ≤ n`). -/
  hn : 0 < n
  /-- Range lower bound `p + 1 ≤ v`. -/
  hpv : p + 1 ≤ v
  /-- Range upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Base point lies in `U`. -/
  hz₀ : z₀ ∈ U
  /-- `U` is open, `r_1` is smooth on `U`, and `dr_1 ≠ 0` on `U`. -/
  r1_def : IsLocalDefining U (r ⟨0, hn⟩)
  /-- `z₀` lies on the level set `{r_1 = 0}`. -/
  r1_zero : r ⟨0, hn⟩ z₀ = 0
  /-- `p` is the Levi rank of `r_1` at `z₀`. -/
  rank_eq : leviRank (r ⟨0, hn⟩) z₀ = p
  /-- Smoothness of `r_{p+2}, …, r_v` on `U`. -/
  rk_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiffOn ℝ ∞ (r k) U
  /-- Smoothness of special `(1,0)` fields `L_2, …, L_v` on `U`. -/
  Lj_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiffOn ℝ ∞ (L j) U
  /-- Positivity `c_k ∈ (0, ∞)` for `p + 2 ≤ k ≤ v`. -/
  ck_pos : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → 0 < c k
  /-- `(BS1)` Tangency `L_j r_1 ≡ 0` on `U` for `2 ≤ j ≤ p + 1`. -/
  bs1_tang : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
    ∀ z ∈ U, (L j).apply (cplx (r ⟨0, hn⟩)) z = 0
  /-- `(BS1)` Invertibility of the `p × p` Levi matrix `(∂∂̄r_1(L_i, L̄_j)(z₀))_{2 ≤ i, j ≤ p+1}`. -/
  bs1_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
    CVField.ddbar (cplx (r ⟨0, hn⟩))
      (CVField.ofHol (L ⟨i.val + 1, by omega⟩))
      (CVField.ofBar (L ⟨j.val + 1, by omega⟩)) z₀).det
  /-- `(BS2)(a)` `L_k` satisfies on all of `U` the identities defining `𝒯_k(ℬ_{k-1})`. -/
  bs2_a : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    toBoundaryData.SatisfiesTOn p k.val hn U (L k)
  /-- `(BS2)(b)` `w_k` is an ordered `k`-admissible word of length `≥ 3` with `c(w_k) = c_k` and
  `(ℒ(w_k; L_{p+2}, …, L_k) ∂r_1)(z₀) ≠ 0`. -/
  bs2_b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    3 ≤ (w k).length ∧ (w k).IsOrdered ∧ (w k).IsAdmissible p k c ∧
    (w k).cVal p k c = c k ∧
    evalListD (cplx (r ⟨0, hn⟩)) (Word.realize L (w k)) z₀ ≠ 0
  /-- `(BS2)(c)` Optimality `c_k = c*_k(ℬ_{k-1}; z₀)`. -/
  bs2_c : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ((c k : ℝ) : WithTop ℝ) = toBoundaryData.cStar U p k.val z₀
  /-- `(BS2)(d)` Defining equation `r_k = ε_k(ℒ(w_k'; L_{p+2}, …, L_k) ∂r_1)` on `U`. -/
  bs2_d : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z ∈ U,
    r k z = realPartChoice (useIm k)
      (evalListD (cplx (r ⟨0, hn⟩)) (Word.realize L (w k).tail) z)
  /-- `(BS2)(e)` Nondegeneracy `(L_k r_k)(z₀) ≠ 0`. -/
  bs2_e : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    (L k).apply (cplx (r k)) z₀ ≠ 0

namespace BoundaryData

/-- Predicate stating that the data tuple `D` forms a valid `BoundarySystem` of rank `p` and
codimension `n − v` at `z` on `U` ("`ℬ_v` is a boundary system at `z`",
`c84:def:boundary-system`). -/
def IsSystemAt (D : BoundaryData n) (U : Set (Cn n)) (z : Cn n) (p v : ℕ) : Prop :=
  ∃ B : BoundarySystem n U z p v, B.toBoundaryData = D

end BoundaryData

namespace BoundarySystem

/-- Primary defining function `r_1 = B.r ⟨0, B.hn⟩` of a boundary system `B`. -/
def r1 {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ} (B : BoundarySystem n U z₀ p v) : Cn n → ℝ :=
  B.r ⟨0, B.hn⟩

theorem isOpen_ambient {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) : IsOpen U :=
  B.r1_def.isOpen

theorem isSystemAt {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U z₀ p v) : B.toBoundaryData.IsSystemAt U z₀ p v :=
  ⟨B, rfl⟩

end BoundarySystem

end Catlin.C84

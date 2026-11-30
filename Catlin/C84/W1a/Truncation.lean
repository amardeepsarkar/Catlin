import Mathlib
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.List

/-!
# Catlin.C84.W1a.Truncation

Truncation `B̃_v` of boundary-system data with respect to a weight `Λ`, truncated test fields
`L̃ = Π^{\mathrm{vf}}_{1/λ_{v+1}}(L)`, truncated lists `ℒ̃`, and the weighted dilation `Λ_t`
(blueprint `c84:def:truncation`, Catlin 1984 (4.3)–(4.5), p. 544, with Erratum `c84:err:W1-p544`).

* `truncation Λ D : BoundaryData n` is total for any `Λ : Weight n` and `D : BoundaryData n`
  (including `B.toBoundaryData` for `B : BoundarySystem n U 0 p v`). When `Λ` is not finite,
  `pi` returns `0` (`Hclass.pi_of_not_pos`), so `r̃_k = 0` and `L̃_k = 0`.
* That `truncation Λ B.toBoundaryData` satisfies `(BS1)`–`(BS2)` on `ℂⁿ` when `𝒞^v(ℬ_v) = Λ^v`
  is Proposition 4.4 (`c84:prop:4.4`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- Polynomial truncation `Π_{1/λ_k}(r_k) ∈ ℋ(1/λ_k; Λ)` (`c84:def:truncation`). -/
noncomputable def truncPolyR (Λ : Weight n) (D : BoundaryData n) (k : Fin n) : Poly (Fin n) :=
  pi Λ.recip (Λ.recip k) (cplx (D.r k))

/-- Real-valued function `r̃_k(z) := Re(Π_{1/λ_k}(r_k)(z))` on `ℂⁿ` (`c84:def:truncation`).
(When `r_k` is smooth near `0`, `Π_{1/λ_k}(cplx r_k)` is already real-valued on `ℂⁿ`,
`c84:aux:W1-pi-calculus` (1).) -/
noncomputable def truncFunR (Λ : Weight n) (D : BoundaryData n) (k : Fin n) (z : Cn n) : ℝ :=
  (Poly.toFn (truncPolyR Λ D k) z).re

/-- Truncated special `(1,0)` vector field `L̃_k := Π^{\mathrm{vf}}_{1/λ_k}(L_k)`
(`c84:def:truncation`). -/
noncomputable def truncSpecialField (Λ : Weight n) (D : BoundaryData n) (k : Fin n) : VField n :=
  piVF10 Λ.recip (Λ.recip k) (D.L k)

/-- Truncated step `(1,0)` field `L̃ := Π^{\mathrm{vf}}_{1/λ_{v+1}}(L)` at 0-based slot `v`
(blueprint `v + 1`, returning `0` if `v ≥ n`). -/
noncomputable def truncStepField (Λ : Weight n) (v : ℕ) (L : VField n) : VField n :=
  if hv : v < n then piVF10 Λ.recip (Λ.recip ⟨v, hv⟩) L else 0

/-- Truncated list `ℒ̃ := ℒ(w; L̃_2, …, L̃_v, L̃)` associated to a word `w` (`c84:def:truncation`). -/
noncomputable def truncWordList (Λ : Weight n) (v : ℕ) (D : BoundaryData n) (L : VField n)
    (w : Word n) : _root_.List (CVField n) :=
  if hv : v < n then
    Word.realizeWith (truncSpecialField Λ D) ⟨v, hv⟩ (truncStepField Λ v L) w
  else
    Word.realize (truncSpecialField Λ D) w

/-- Weighted anisotropic dilation `Λ_t(z) := (t^{1/λ_1} z_1, …, t^{1/λ_n} z_n)` parameterized by
reciprocal weights `μ_i = 1 / λ_i` (`c84:def:truncation`, `c84:lem:4.1`). -/
noncomputable def weightDilation (μ : Fin n → ℝ) (t : ℝ) (z : Cn n) : Cn n :=
  Cn.mk fun i => ((Real.rpow t (μ i) : ℝ) : ℂ) * z i

/-- [c84:def:truncation] Truncation `B̃_v` of a boundary-system data tuple `D` with respect to a
weight `Λ` (Catlin 1984 (4.3)–(4.5), p. 544), replacing each `r_k` by `Re(Π_{1/λ_k}(r_k))` and
each `L_k` by `Π^{\mathrm{vf}}_{1/λ_k}(L_k)` while preserving `c`, `w`, and `useIm`. -/
noncomputable def truncation (Λ : Weight n) (D : BoundaryData n) : BoundaryData n where
  r := truncFunR Λ D
  L := truncSpecialField Λ D
  c := D.c
  w := D.w
  useIm := D.useIm

section API

@[simp] theorem truncation_r (Λ : Weight n) (D : BoundaryData n) :
    (truncation Λ D).r = truncFunR Λ D := rfl

@[simp] theorem truncation_L (Λ : Weight n) (D : BoundaryData n) :
    (truncation Λ D).L = truncSpecialField Λ D := rfl

@[simp] theorem truncation_c (Λ : Weight n) (D : BoundaryData n) :
    (truncation Λ D).c = D.c := rfl

@[simp] theorem truncation_w (Λ : Weight n) (D : BoundaryData n) :
    (truncation Λ D).w = D.w := rfl

@[simp] theorem truncation_useIm (Λ : Weight n) (D : BoundaryData n) :
    (truncation Λ D).useIm = D.useIm := rfl

theorem truncPolyR_mem_Hclass (Λ : Weight n) (D : BoundaryData n) (k : Fin n) :
    truncPolyR Λ D k ∈ Hclass Λ.recip (Λ.recip k) :=
  pi_mem_Hclass Λ.recip (Λ.recip k) (cplx (D.r k))

theorem truncSpecialField_mem_HclassVF10 (Λ : Weight n) (D : BoundaryData n) (k : Fin n) :
    truncSpecialField Λ D k ∈ HclassVF10 Λ.recip (Λ.recip k) :=
  piVF10_mem_HclassVF10 Λ.recip (Λ.recip k) (D.L k)

theorem truncStepField_mem_HclassVF10 (Λ : Weight n) {v : ℕ} (hv : v < n) (L : VField n) :
    truncStepField Λ v L ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) := by
  simp only [truncStepField, hv]
  exact piVF10_mem_HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) L

@[simp] theorem weightDilation_apply (μ : Fin n → ℝ) (t : ℝ) (z : Cn n) (i : Fin n) :
    weightDilation μ t z i = ((Real.rpow t (μ i) : ℝ) : ℂ) * z i := rfl

@[simp] theorem weightDilation_one (μ : Fin n → ℝ) (z : Cn n) :
    weightDilation μ 1 z = z := by
  apply Cn.ext
  intro i
  simp [weightDilation]

end API

end Catlin.C84

import Mathlib
import Catlin.C84.W1a.Weight

/-!
# Catlin.C84.W1a.LambdaTriangular

`Λ`-triangular and `Λ`-block-diagonal matrices and their associated `ℂ`-linear maps `ψ_A(z) = A z`
(blueprint `c84:aux:W1-def-triangular`).

* `LambdaTriangular Λ A`: `A k j = 0` whenever `Λ k < Λ j` (row `k`, column `j`).
* `LambdaBlockDiag Λ A`: `A k j = 0` whenever `Λ j ≠ Λ k`.
* `psiMap A : Cn n → Cn n`: the linear map `(ψ_A(z))_k = ∑_j A_{k,j} z_j`.
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:aux:W1-def-triangular] A matrix `A = (a^k_j) ∈ M_n(ℂ)` (row `k`, column `j`) is
`Λ`-triangular if `a^k_j = 0` whenever `λ_j > λ_k` (`Λ k < Λ j`). -/
def LambdaTriangular (Λ : Fin n → WithTop ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k j : Fin n, Λ k < Λ j → A k j = 0

/-- A matrix `A = (a^k_j) ∈ M_n(ℂ)` is `Λ`-block-diagonal if `a^k_j = 0` whenever `λ_j ≠ λ_k`. -/
def LambdaBlockDiag (Λ : Fin n → WithTop ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k j : Fin n, Λ j ≠ Λ k → A k j = 0

/-- The `ℂ`-linear map `ψ_A(z) = A z` on `ℂⁿ`, with coordinates `(ψ_A(z))_k = ∑_j a^k_j z_j`. -/
def psiMap (A : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) : Cn n :=
  Cn.mk fun k => ∑ j, A k j * z j

@[simp] theorem psiMap_apply (A : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) (k : Fin n) :
    psiMap A z k = ∑ j, A k j * z j := rfl

@[simp] theorem psiMap_one (z : Cn n) : psiMap (1 : Matrix (Fin n) (Fin n) ℂ) z = z := by
  apply Cn.ext
  intro k
  simp [psiMap, Matrix.one_apply]

@[simp] theorem psiMap_zero (z : Cn n) : psiMap (0 : Matrix (Fin n) (Fin n) ℂ) z = 0 := by
  apply Cn.ext
  intro k
  simp [psiMap]

theorem psiMap_add_vec (A : Matrix (Fin n) (Fin n) ℂ) (z w : Cn n) :
    psiMap A (z + w) = psiMap A z + psiMap A w := by
  apply Cn.ext
  intro k
  simp [psiMap, mul_add, Finset.sum_add_distrib]

theorem psiMap_smul_vec (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (z : Cn n) :
    psiMap A (c • z) = c • psiMap A z := by
  apply Cn.ext
  intro k
  simp only [psiMap_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem psiMap_mul (A B : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) :
    psiMap (A * B) z = psiMap A (psiMap B z) := by
  apply Cn.ext
  intro k
  simp only [psiMap_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring

theorem differentiable_psiMap (A : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ (psiMap A) := by
  let L : Cn n →ₗ[ℂ] Cn n :=
    { toFun := psiMap A
      map_add' := psiMap_add_vec A
      map_smul' := psiMap_smul_vec A }
  exact L.toContinuousLinearMap.differentiable

theorem contDiff_psiMap (A : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ (psiMap A) := by
  let L : Cn n →ₗ[ℂ] Cn n :=
    { toFun := psiMap A
      map_add' := psiMap_add_vec A
      map_smul' := psiMap_smul_vec A }
  exact (L.toContinuousLinearMap.restrictScalars ℝ).contDiff

namespace LambdaBlockDiag

theorem toLambdaTriangular {Λ : Fin n → WithTop ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : LambdaBlockDiag Λ A) : LambdaTriangular Λ A :=
  fun k j hlt => h k j (ne_of_gt hlt)

theorem zero (Λ : Fin n → WithTop ℝ) : LambdaBlockDiag Λ (0 : Matrix (Fin n) (Fin n) ℂ) :=
  fun _ _ _ => rfl

theorem one (Λ : Fin n → WithTop ℝ) : LambdaBlockDiag Λ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro k j hne
  have hjk : k ≠ j := fun h => hne (h ▸ rfl)
  simp [hjk]

theorem add {Λ : Fin n → WithTop ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaBlockDiag Λ A) (hB : LambdaBlockDiag Λ B) : LambdaBlockDiag Λ (A + B) := by
  intro k j hne
  simp [hA k j hne, hB k j hne]

theorem smul {Λ : Fin n → WithTop ℝ} (c : ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaBlockDiag Λ A) : LambdaBlockDiag Λ (c • A) := by
  intro k j hne
  simp [hA k j hne]

theorem mul {Λ : Fin n → WithTop ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaBlockDiag Λ A) (hB : LambdaBlockDiag Λ B) : LambdaBlockDiag Λ (A * B) := by
  intro k j hne
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hmk : Λ m = Λ k
  · have hjm : Λ j ≠ Λ m := fun h => hne (h.trans hmk)
    simp [hB m j hjm]
  · simp [hA k m hmk]

end LambdaBlockDiag

namespace LambdaTriangular

theorem zero (Λ : Fin n → WithTop ℝ) : LambdaTriangular Λ (0 : Matrix (Fin n) (Fin n) ℂ) :=
  fun _ _ _ => rfl

theorem one (Λ : Fin n → WithTop ℝ) : LambdaTriangular Λ (1 : Matrix (Fin n) (Fin n) ℂ) :=
  (LambdaBlockDiag.one Λ).toLambdaTriangular

theorem add {Λ : Fin n → WithTop ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaTriangular Λ A) (hB : LambdaTriangular Λ B) : LambdaTriangular Λ (A + B) := by
  intro k j hlt
  simp [hA k j hlt, hB k j hlt]

theorem smul {Λ : Fin n → WithTop ℝ} (c : ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaTriangular Λ A) : LambdaTriangular Λ (c • A) := by
  intro k j hlt
  simp [hA k j hlt]

theorem mul {Λ : Fin n → WithTop ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : LambdaTriangular Λ A) (hB : LambdaTriangular Λ B) : LambdaTriangular Λ (A * B) := by
  intro k j hlt
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hkm : Λ k < Λ m
  · simp [hA k m hkm]
  · have hmj : Λ m < Λ j := lt_of_le_of_lt (le_of_not_gt hkm) hlt
    simp [hB m j hmj]

end LambdaTriangular

/-- For a weight `W : Weight n`, `Λ`-triangularity in `WithTop ℝ` is equivalent to
`W.recip j < W.recip k → A k j = 0`. -/
theorem lambdaTriangular_iff_recip (W : Weight n) (A : Matrix (Fin n) (Fin n) ℂ) :
    LambdaTriangular W A ↔ ∀ k j : Fin n, W.recip j < W.recip k → A k j = 0 :=
  forall_congr' fun k => forall_congr' fun j => by
    rw [Weight.recip_apply, Weight.recip_apply, wtRecip_lt_wtRecip_iff (W.one_le k) (W.one_le j)]

/-- For a weight `W : Weight n`, `Λ`-block-diagonality in `WithTop ℝ` is equivalent to
`W.recip j ≠ W.recip k → A k j = 0`. -/
theorem lambdaBlockDiag_iff_recip (W : Weight n) (A : Matrix (Fin n) (Fin n) ℂ) :
    LambdaBlockDiag W A ↔ ∀ k j : Fin n, W.recip j ≠ W.recip k → A k j = 0 :=
  forall_congr' fun k => forall_congr' fun j => by
    have hiff : W j = W k ↔ W.recip j = W.recip k :=
      ⟨fun h => by simp [h], fun h => wtRecip_inj (W.one_le j) (W.one_le k) h⟩
    rw [ne_eq, ne_eq, hiff]

end Catlin.C84

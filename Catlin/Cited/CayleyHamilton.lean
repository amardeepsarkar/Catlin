import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Catlin.Cited.CayleyHamilton

Cayley–Hamilton theorem and polynomial expression for the inverse of an invertible complex matrix
(blueprint leaf `found:cayley-hamilton`, Chapter W1).
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:cayley-hamilton] Every square complex matrix `A` satisfies its characteristic
polynomial, and if `A` is invertible then `A⁻¹` is a polynomial in `A` with complex coefficients. -/
theorem cayleyHamilton {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Polynomial.aeval A A.charpoly = 0 ∧
      (IsUnit A → ∃ p : Polynomial ℂ, Polynomial.aeval A p = A⁻¹) := by
  refine ⟨Matrix.aeval_self_charpoly A, fun hA => ?_⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hc₀ : A.charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hdet.ne_zero
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hdiv : Polynomial.aeval A A.charpoly.divX * A +
      A.charpoly.coeff 0 • (1 : Matrix ι ι ℂ) = 0 := by
    have h := congrArg (Polynomial.aeval A) (Polynomial.divX_mul_X_add A.charpoly)
    rwa [Matrix.aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h
  have hdiv' : Polynomial.aeval A A.charpoly.divX * A =
      -(A.charpoly.coeff 0 • (1 : Matrix ι ι ℂ)) :=
    eq_neg_of_add_eq_zero_left hdiv
  refine ⟨(-(A.charpoly.coeff 0)⁻¹) • A.charpoly.divX, ?_⟩
  have hmul : Polynomial.aeval A ((-(A.charpoly.coeff 0)⁻¹) • A.charpoly.divX) * A = 1 := by
    rw [map_smul, smul_mul_assoc, hdiv', smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hc₀, one_smul]
  calc
    Polynomial.aeval A ((-(A.charpoly.coeff 0)⁻¹) • A.charpoly.divX)
      = Polynomial.aeval A ((-(A.charpoly.coeff 0)⁻¹) • A.charpoly.divX) * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hdet, mul_one]
    _ = (Polynomial.aeval A ((-(A.charpoly.coeff 0)⁻¹) • A.charpoly.divX) * A) * A⁻¹ :=
          (mul_assoc _ A A⁻¹).symm
    _ = A⁻¹ := by rw [hmul, one_mul]

end Catlin.Cited

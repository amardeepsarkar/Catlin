import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField
import Catlin.Core.Poly
import Catlin.Core.Hermitian
import Catlin.Core.Domain

/-!
# Catlin.Sanity.Core

Examples that test the definitions of `Catlin/Core`: each one computes a value that a wrong
definition (a wrong sign, a swapped conjugation, a wrong index) would change.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Sanity

open Catlin

variable {n : ℕ}

/-- The real derivative of the coordinate function `z ↦ z_j`. -/
theorem fderiv_coord (j : Fin n) (x : Cn n) :
    fderiv ℝ (fun z : Cn n => z j) x =
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ : Cn n →L[ℝ] ℂ) :=
  ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).fderiv

/-- `∂z_j/∂z_k = δ_{jk}`. -/
theorem dz_coord (j k : Fin n) (x : Cn n) : dz k (fun z => z j) x = if j = k then 1 else 0 := by
  simp only [dz, dzDir, fderiv_coord]
  by_cases h : j = k
  · subst h
    simp [Cn.e]
    ring_nf
  · simp [Cn.e, h]

/-- `∂z_j/∂z̄_k = 0`: coordinates are holomorphic. -/
theorem dzbar_coord (j k : Fin n) (x : Cn n) : dzbar k (fun z => z j) x = 0 := by
  simp only [dzbar, dzbarDir, fderiv_coord]
  by_cases h : j = k
  · subst h
    simp [Cn.e]
  · simp [Cn.e, h]

/-- `∂z̄_j/∂z̄_j = 1`, from `dz_coord` and `conj_dz`. -/
example (j : Fin n) (x : Cn n) : dzbar j (fun z => conj (z j)) x = 1 := by
  rw [← conj_dz, dz_coord]
  simp

/-- A coordinate field acts as the coordinate derivative. -/
example (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : (VField.coord j).apply f z = dz j f z := by simp

/-- Conjugation of fields is an involution and exchanges the two pure types. -/
example (L : VField n) : (CVField.ofHol L).conjugate.conjugate = CVField.ofHol L := rfl

example (L : VField n) : (CVField.ofHol L).conjugate.IsAntiHol := rfl

/-- The coefficient `Z^{k̄}` of the conjugate of `L = ∑ a_k ∂/∂z_k` is `conj a_k`. -/
example (L : VField n) (k : Fin n) (z : Cn n) :
    (CVField.ofBar L).coeffBar k z = conj (L z k) := rfl

/-- `|z_i|² = z_i z̄_i` is weighted homogeneous of weight `2 μ_i` and defines the function `|z_i|²`. -/
example (μ : Fin n → ℝ) (i : Fin n) : Poly.IsHomog μ (μ i + μ i) (Poly.z i * Poly.zbar i) :=
  Poly.IsHomog.mul (MvPolynomial.isWeightedHomogeneous_X ℂ _ _)
    (MvPolynomial.isWeightedHomogeneous_X ℂ _ _)

example (i : Fin n) (x : Cn n) : Poly.toFn (Poly.z i * Poly.zbar i) x = x i * conj (x i) := by
  simp [Poly.toFn]

/-- The monomial `z^α z̄^β` has coefficient `1` at `(α, β)`. -/
example (α β : Fin n → ℕ) : Poly.zcoeff (Poly.zmono α β) α β = 1 := by
  rw [Poly.zcoeff_zmono]
  simp

/-- The sum of the `n` smallest eigenvalues of a Hermitian matrix is the sum of all of them, and the
sum of the `q` smallest ones is attained on some `q` indices. -/
example (A : Matrix (Fin n) (Fin n) ℂ) (h : A.IsHermitian) :
    sumSmallestEig A n = ∑ i, h.eigenvalues i := sumSmallestEig_self h

example (A : Matrix (Fin n) (Fin n) ℂ) (h : A.IsHermitian) (q : ℕ) (hq : q ≤ n) :
    ∃ S : Finset (Fin n), S.card = q ∧ sumSmallestEig A q = ∑ i ∈ S, h.eigenvalues i :=
  exists_sumSmallestEig_eq h hq

/-- The Levi condition of Core is the one of CConvexGromov. -/
example (r : Cn n → ℝ) (z : Cn n) :
    LeviPscAt r z ↔
      ∀ ξ : Cn n, CConvexGromov.dFormReal r z ξ = 0 → 0 ≤ CConvexGromov.leviFormVec r z ξ :=
  leviPscAt_iff_leviFormVec r z

end Catlin.Sanity

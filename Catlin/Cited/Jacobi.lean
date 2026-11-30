import Catlin.Standard.Calculus.Jacobi

/-!
# Jacobi identity (`found:jacobi`)

Formalizes `Catlin.Cited.jacobi` (blueprint `found:jacobi`, Lee Prop. 8.28) via
`Catlin.Standard.Calculus.Jacobi`, together with pointwise, cyclic-sum, coefficient,
derivation-action, germ (`SmoothNear`), finite-regularity (`C^2` / `C^r`), global `C^∞`, real
vector field (`VectorField.lieBracket ℝ`), and `Derivation` / `LieRing` companions.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.Standard.Calculus.Jacobi

namespace Catlin.Cited

/-- [found:jacobi] Jacobi identity for `C^∞` vector fields on an open set `U ⊆ ℂⁿ`:
`[[X, Y], Z] = [X, [Y, Z]] - [Y, [X, Z]]` on `U` (in both `(1,0)` and conjugate `(0,1)`
components: `((X.bracket Y).bracket Z).hol z = (X.bracket (Y.bracket Z)).hol z -
(Y.bracket (X.bracket Z)).hol z` and likewise for `.bar z` at every `z ∈ U`).
Reference: J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Prop. 8.28. -/
theorem jacobi {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U) :
    ∀ z ∈ U,
      ((X.bracket Y).bracket Z).hol z =
        (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
      ((X.bracket Y).bracket Z).bar z =
        (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_smoothOn hU hX hY hZ

/-! ### Direct projections and companion forms -/

/-- Pointwise open-set projection of `Catlin.Cited.jacobi` taking `z` and `hz : z ∈ U` directly
(matching the call pattern of `Catlin.DF78.rightNormedClosed`). -/
theorem jacobi_at {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    {z : Cn n} (hz : z ∈ U) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  jacobi hU hX hY hZ z hz

/-- Cyclic-sum Jacobi identity `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` on open `U ⊆ ℂⁿ`. -/
theorem jacobi_cyclic {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    {z : Cn n} (hz : z ∈ U) :
    (X.bracket (Y.bracket Z)).hol z + (Y.bracket (Z.bracket X)).hol z +
      (Z.bracket (X.bracket Y)).hol z = 0 ∧
    (X.bracket (Y.bracket Z)).bar z + (Y.bracket (Z.bracket X)).bar z +
      (Z.bracket (X.bracket Y)).bar z = 0 :=
  cvfield_jacobi_cyclic_of_contDiffOn hU
    ⟨hX.1.of_le (by simp), hX.2.of_le (by simp)⟩
    ⟨hY.1.of_le (by simp), hY.2.of_le (by simp)⟩
    ⟨hZ.1.of_le (by simp), hZ.2.of_le (by simp)⟩ hz

/-- Coordinatewise `(1,0)` coefficient form `[[X, Y], Z]^k = [X, [Y, Z]]^k - [Y, [X, Z]]^k`
on `U`. -/
theorem jacobi_coeff {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    ((X.bracket Y).bracket Z).coeff k z =
      (X.bracket (Y.bracket Z)).coeff k z - (Y.bracket (X.bracket Z)).coeff k z :=
  (cvfield_jacobi_coeff_of_contDiffOn hU
    ⟨hX.1.of_le (by simp), hX.2.of_le (by simp)⟩
    ⟨hY.1.of_le (by simp), hY.2.of_le (by simp)⟩
    ⟨hZ.1.of_le (by simp), hZ.2.of_le (by simp)⟩ hz k).1

/-- Coordinatewise `(0,1)` coefficient form `[[X, Y], Z]^{k̄} = [X, [Y, Z]]^{k̄} - [Y, [X, Z]]^{k̄}`
on `U`. -/
theorem jacobi_coeffBar {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    ((X.bracket Y).bracket Z).coeffBar k z =
      (X.bracket (Y.bracket Z)).coeffBar k z - (Y.bracket (X.bracket Z)).coeffBar k z :=
  (cvfield_jacobi_coeff_of_contDiffOn hU
    ⟨hX.1.of_le (by simp), hX.2.of_le (by simp)⟩
    ⟨hY.1.of_le (by simp), hY.2.of_le (by simp)⟩
    ⟨hZ.1.of_le (by simp), hZ.2.of_le (by simp)⟩ hz k).2

/-- Derivation-action form `[[X, Y], Z] f (z) = [X, [Y, Z]] f (z) - [Y, [X, Z]] f (z)` on `U`. -/
theorem jacobi_apply {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ U) :
    ((X.bracket Y).bracket Z).apply f z =
      (X.bracket (Y.bracket Z)).apply f z - (Y.bracket (X.bracket Z)).apply f z :=
  cvfield_jacobi_apply_of_contDiffOn hU
    ⟨hX.1.of_le (by simp), hX.2.of_le (by simp)⟩
    ⟨hY.1.of_le (by simp), hY.2.of_le (by simp)⟩
    ⟨hZ.1.of_le (by simp), hZ.2.of_le (by simp)⟩ f hz

/-- Cyclic derivation-action form `[X, [Y, Z]] f (z) + [Y, [Z, X]] f (z) + [Z, [X, Y]] f (z) = 0`
on `U`. -/
theorem jacobi_apply_cyclic {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ U) :
    (X.bracket (Y.bracket Z)).apply f z + (Y.bracket (Z.bracket X)).apply f z +
      (Z.bracket (X.bracket Y)).apply f z = 0 :=
  cvfield_jacobi_apply_cyclic_of_contDiffOn hU
    ⟨hX.1.of_le (by simp), hX.2.of_le (by simp)⟩
    ⟨hY.1.of_le (by simp), hY.2.of_le (by simp)⟩
    ⟨hZ.1.of_le (by simp), hZ.2.of_le (by simp)⟩ f hz

/-- Germ (`CVField.SmoothNear`) form of `Catlin.Cited.jacobi` at a point `z ∈ ℂⁿ`. -/
theorem jacobi_smoothNear {n : ℕ} {X Y Z : CVField n} {z : Cn n}
    (hX : X.SmoothNear z) (hY : Y.SmoothNear z) (hZ : Z.SmoothNear z) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_smoothNear hX hY hZ

/-- Sharp `C^2` pointwise form (`ContDiffAt ℝ 2`) of `Catlin.Cited.jacobi`. -/
theorem jacobi_contDiffAt {n : ℕ} {X Y Z : CVField n} {z : Cn n}
    (hX : ContDiffAt ℝ 2 X.hol z ∧ ContDiffAt ℝ 2 X.bar z)
    (hY : ContDiffAt ℝ 2 Y.hol z ∧ ContDiffAt ℝ 2 Y.bar z)
    (hZ : ContDiffAt ℝ 2 Z.hol z ∧ ContDiffAt ℝ 2 Z.bar z) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_of_contDiffAt hX hY hZ

/-- General finite-regularity `C^r` (`2 ≤ r`) form of `Catlin.Cited.jacobi` on open `U ⊆ ℂⁿ`. -/
theorem jacobi_contDiffOn {n : ℕ} {r : ℕ∞ω} (hr : 2 ≤ r) {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U)
    (hZ : ContDiffOn ℝ r Z.hol U ∧ ContDiffOn ℝ r Z.bar U) :
    ∀ z ∈ U,
      ((X.bracket Y).bracket Z).hol z =
        (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
      ((X.bracket Y).bracket Z).bar z =
        (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_of_contDiffOn_le hr hU hX hY hZ

/-- Global `C^∞` form of `Catlin.Cited.jacobi` on `ℂⁿ`. -/
theorem jacobi_global {n : ℕ} {X Y Z : CVField n}
    (hX : ContDiff ℝ ∞ X.hol ∧ ContDiff ℝ ∞ X.bar)
    (hY : ContDiff ℝ ∞ Y.hol ∧ ContDiff ℝ ∞ Y.bar)
    (hZ : ContDiff ℝ ∞ Z.hol ∧ ContDiff ℝ ∞ Z.bar) :
    ((X.bracket Y).bracket Z).hol =
      (X.bracket (Y.bracket Z)).hol - (Y.bracket (X.bracket Z)).hol ∧
    ((X.bracket Y).bracket Z).bar =
      (X.bracket (Y.bracket Z)).bar - (Y.bracket (X.bracket Z)).bar :=
  cvfield_jacobi_global hX hY hZ

/-- Smooth real vector fields on an open set `U ⊆ E` (any real normed space `E`, via Mathlib's
`VectorField.lieBracket ℝ`): Lee, *Introduction to Smooth Manifolds*, Prop. 8.28. -/
theorem jacobi_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {X Y Z : E → E}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U) :
    ∀ z ∈ U,
      VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z z =
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) z -
          VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) z :=
  real_jacobi_of_contDiffOn (by simp) hU hX hY hZ

/-- Euclidean-space `ℝ^N` specialization of `jacobi_real`. -/
theorem jacobi_real_euclidean {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {X Y Z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U) :
    ∀ z ∈ U,
      VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z z =
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) z -
          VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) z :=
  jacobi_real hU hX hY hZ

/-- Global `C^∞` real vector field form on any real normed space `E`. -/
theorem jacobi_real_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y Z : E → E} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z =
      VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) -
        VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) :=
  real_jacobi_global (by simp) hX hY hZ

/-- Abstract `LieRing` Jacobi identity (`lie_lie`). -/
theorem jacobi_lieRing {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  lieRing_jacobi x y z

/-- Abstract `Derivation` / `LieAlgebra` Jacobi identity (`Derivation.instLieAlgebra` + `lie_lie`). -/
theorem jacobi_derivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ D₃ : Derivation R A A) :
    ⁅⁅D₁, D₂⁆, D₃⁆ = ⁅D₁, ⁅D₂, D₃⁆⁆ - ⁅D₂, ⁅D₁, D₃⁆⁆ :=
  derivation_jacobi D₁ D₂ D₃

end Catlin.Cited

import Catlin.Standard.Calculus.MinGradient

/-!
# Fermat's rule (`found:min-gradient`)

Canonical formalization of textbook leaf `found:min-gradient` (Fermat's rule, Chapter W3
Foundations) in `Catlin.Cited.minGradient`, backed by `Catlin.Standard.Calculus.MinGradient`
and Mathlib's `IsLocalMin.fderiv_eq_zero` / `IsLocalMin.hasFDerivAt_eq_zero`.

* `Catlin.Cited.minGradient` (`found:min-gradient`): if `U ⊆ E` is open, `φ ∈ C¹(U; ℝ)`,
  `φ ≥ 0` on `U`, and `φ z = 0` at `z ∈ U`, then `fderiv ℝ φ z = 0`.
* Ergonomic specializations and variants for downstream users (including `df78:prop:2`):
  - Hypothesis-free open-set nonnegative / interior min / interior max forms, plus
    `HasFDerivAt`, `IsLocalMin`, `IsLocalMax`, `IsLocalExtr`, and `fderivWithin` forms on
    arbitrary real normed spaces `E`;
  - 1D `HasDerivAt` / `deriv` forms on `ℝ`;
  - Hilbert-space `HasGradientAt` / `gradient` (`∇ φ z = 0`) and `EuclideanSpace ℝ (Fin N)`
    coordinate partial derivative forms;
  - `Cn N = EuclideanSpace ℂ (Fin N)` and complex-normed-space `cplx` and Wirtinger
    (`dz`, `dzbar`, `dzDir`, `dzbarDir`) forms.
-/

set_option autoImplicit false

open scoped ContDiff Gradient Topology
open Catlin
open Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:min-gradient] Fermat's rule (vanishing of the differential at a minimum).
If `U ⊆ E` is open, `φ : E → ℝ` is `C¹` on `U` (`ContDiffOn ℝ 1 φ U`), `φ ≥ 0` on `U`, and
`z ∈ U` satisfies `φ z = 0`, then `fderiv ℝ φ z = 0`.
Reference: Any calculus text; Mathlib `IsLocalMin.fderiv_eq_zero`. -/
theorem minGradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_contDiffOn_nonneg hU hφ hnonneg hzU hz0

/-! ### General real normed-space variants (`fderiv`, `HasFDerivAt`, `IsLocalMin`, `IsLocalMax`) -/

/-- Open-set nonnegative variant without requiring `ContDiffOn ℝ 1`. -/
theorem minGradient_nonneg_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_nonneg_on hU hnonneg hzU hz0

/-- `HasFDerivAt` variant for `φ ≥ 0` on an open set `U` with `φ z = 0` at `z ∈ U`. -/
theorem minGradient_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {φ' : E →L[ℝ] ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0)
    (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  MinGradient.hasFDerivAt_eq_zero_of_nonneg_on hU hnonneg hzU hz0 hφ'

/-- General local minimum form for `fderiv`. -/
theorem minGradient_localMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z : E} (hmin : IsLocalMin φ z) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_isLocalMin hmin

/-- General local minimum form for `HasFDerivAt`. -/
theorem minGradient_localMin_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E} (hmin : IsLocalMin φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  MinGradient.hasFDerivAt_eq_zero_of_isLocalMin hmin hφ'

/-- Interior minimum form on an open set `U` (`∀ w ∈ U, φ z ≤ φ w`). -/
theorem minGradient_min_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmin : ∀ w ∈ U, φ z ≤ φ w) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_min_on hU hzU hmin

/-- General local maximum form for `fderiv`. -/
theorem minGradient_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z : E} (hmax : IsLocalMax φ z) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_isLocalMax hmax

/-- General local maximum form for `HasFDerivAt`. -/
theorem minGradient_localMax_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E} (hmax : IsLocalMax φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  MinGradient.hasFDerivAt_eq_zero_of_isLocalMax hmax hφ'

/-- Interior maximum form on an open set `U` (`∀ w ∈ U, φ w ≤ φ z`). -/
theorem minGradient_max_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmax : ∀ w ∈ U, φ w ≤ φ z) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_max_on hU hzU hmax

/-- General local extremum form for `fderiv`. -/
theorem minGradient_localExtr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z : E} (hextr : IsLocalExtr φ z) :
    fderiv ℝ φ z = 0 :=
  MinGradient.fderiv_eq_zero_of_isLocalExtr hextr

/-- General local extremum form for `HasFDerivAt`. -/
theorem minGradient_localExtr_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E} (hextr : IsLocalExtr φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  MinGradient.hasFDerivAt_eq_zero_of_isLocalExtr hextr hφ'

/-- Directional derivative evaluation `fderiv ℝ φ z v = 0` for `φ ≥ 0` on open `U` with `φ z = 0`. -/
theorem minGradient_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) (v : E) :
    fderiv ℝ φ z v = 0 :=
  MinGradient.fderiv_apply_eq_zero_of_nonneg_on hU hnonneg hzU hz0 v

/-- `fderivWithin` vanishing at an interior local minimum within an open set `U`. -/
theorem minGradient_fderivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmin : IsLocalMinOn φ U z) :
    fderivWithin ℝ φ U z = 0 :=
  MinGradient.fderivWithin_eq_zero_of_isLocalMinOn_of_isOpen hU hzU hmin

/-! ### 1D real derivatives (`deriv`, `HasDerivAt`) -/

/-- 1D specialization (`deriv φ z = 0`) when `φ ≥ 0` on open `U ⊆ ℝ` and `φ z = 0`. -/
theorem minGradient_deriv
    {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : ℝ} (hzU : z ∈ U) (hz0 : φ z = 0) :
    deriv φ z = 0 :=
  MinGradient.deriv_eq_zero_of_nonneg_on hU hnonneg hzU hz0

/-- 1D `HasDerivAt` specialization when `φ ≥ 0` on open `U ⊆ ℝ` and `φ z = 0`. -/
theorem minGradient_hasDerivAt
    {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ} {φ' : ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : ℝ} (hzU : z ∈ U) (hz0 : φ z = 0)
    (hφ' : HasDerivAt φ φ' z) :
    φ' = 0 :=
  MinGradient.hasDerivAt_eq_zero_of_nonneg_on hU hnonneg hzU hz0 hφ'

/-- 1D local minimum form (`deriv φ z = 0`). -/
theorem minGradient_deriv_localMin {φ : ℝ → ℝ} {z : ℝ} (hmin : IsLocalMin φ z) :
    deriv φ z = 0 :=
  MinGradient.deriv_eq_zero_of_isLocalMin hmin

/-- 1D local maximum form (`deriv φ z = 0`). -/
theorem minGradient_deriv_localMax {φ : ℝ → ℝ} {z : ℝ} (hmax : IsLocalMax φ z) :
    deriv φ z = 0 :=
  MinGradient.deriv_eq_zero_of_isLocalMax hmax

/-! ### Hilbert-space gradients and `EuclideanSpace ℝ (Fin N)` coordinate partials -/

/-- Gradient vanishing (`∇ φ z = 0`) on a real Hilbert space when `φ ≥ 0` on open `U` and `φ z = 0`. -/
theorem minGradient_gradient
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U : Set F} (hU : IsOpen U) {φ : F → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : F} (hzU : z ∈ U) (hz0 : φ z = 0) :
    ∇ φ z = 0 :=
  MinGradient.gradient_eq_zero_of_nonneg_on hU hnonneg hzU hz0

/-- `HasGradientAt` vanishing at a local minimum on a real Hilbert space. -/
theorem minGradient_hasGradientAt_localMin
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : F → ℝ} {g z : F} (hmin : IsLocalMin φ z) (hg : HasGradientAt φ g z) :
    g = 0 :=
  MinGradient.hasGradientAt_eq_zero_of_isLocalMin hmin hg

/-- Gradient vanishing (`∇ φ z = 0`) at a local minimum on a real Hilbert space. -/
theorem minGradient_gradient_localMin
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : F → ℝ} {z : F} (hmin : IsLocalMin φ z) :
    ∇ φ z = 0 :=
  MinGradient.gradient_eq_zero_of_isLocalMin hmin

/-- Gradient vanishing (`∇ φ z = 0`) at a local maximum on a real Hilbert space. -/
theorem minGradient_gradient_localMax
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : F → ℝ} {z : F} (hmax : IsLocalMax φ z) :
    ∇ φ z = 0 :=
  MinGradient.gradient_eq_zero_of_isLocalMax hmax

/-- Gradient vanishing (`∇ φ z = 0`) at a local extremum on a real Hilbert space. -/
theorem minGradient_gradient_localExtr
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : F → ℝ} {z : F} (hextr : IsLocalExtr φ z) :
    ∇ φ z = 0 :=
  MinGradient.gradient_eq_zero_of_isLocalExtr hextr

/-- `ℝ^N` (`EuclideanSpace ℝ (Fin N)`) specialization of `minGradient`. -/
theorem minGradient_euclidean
    {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : EuclideanSpace ℝ (Fin N)} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 :=
  minGradient hU hφ hnonneg hzU hz0

/-- Coordinate partial derivatives `fderiv ℝ φ z (EuclideanSpace.single i 1) = 0` on `ℝ^N`. -/
theorem minGradient_euclidean_partial
    {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : EuclideanSpace ℝ (Fin N)} (hzU : z ∈ U) (hz0 : φ z = 0)
    (i : Fin N) :
    fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 :=
  MinGradient.euclidean_partial_eq_zero_of_nonneg_on hU hnonneg hzU hz0 i

/-- Gradient vanishing (`∇ φ z = 0`) on `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
theorem minGradient_euclidean_gradient
    {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : EuclideanSpace ℝ (Fin N)} (hzU : z ∈ U) (hz0 : φ z = 0) :
    ∇ φ z = 0 :=
  MinGradient.gradient_eq_zero_of_nonneg_on hU hnonneg hzU hz0

/-! ### `ℂ^N = EuclideanSpace ℂ (Fin N)` and Wirtinger variants (including `df78:prop:2`) -/

/-- `ℂ^N` (`Cn N = EuclideanSpace ℂ (Fin N)`) specialization of `minGradient`. -/
theorem minGradient_cn
    {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {φ : Cn N → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : Cn N} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 :=
  minGradient hU hφ hnonneg hzU hz0

/-- Complexified real differential `fderiv ℝ (cplx φ) z = 0` on `ℂ^N` (or any real normed space). -/
theorem minGradient_cplx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ (cplx φ) z = 0 :=
  MinGradient.fderiv_cplx_eq_zero (MinGradient.fderiv_eq_zero_of_nonneg_on hU hnonneg hzU hz0)

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z_j(z) = 0` on `ℂ^N = EuclideanSpace ℂ (Fin N)`. -/
theorem minGradient_dz
    {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {φ : Cn N → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : Cn N} (hzU : z ∈ U) (hz0 : φ z = 0) (j : Fin N) :
    dz j (cplx φ) z = 0 :=
  MinGradient.dz_cplx_eq_zero_of_nonneg_on hU hnonneg hzU hz0 j

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z̄_j(z) = 0` on `ℂ^N = EuclideanSpace ℂ (Fin N)`
(matching Step 8 of `df78:prop:2`). -/
theorem minGradient_dzbar
    {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {φ : Cn N → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : Cn N} (hzU : z ∈ U) (hz0 : φ z = 0) (j : Fin N) :
    dzbar j (cplx φ) z = 0 :=
  MinGradient.dzbar_cplx_eq_zero_of_nonneg_on hU hnonneg hzU hz0 j

/-- Coordinate Wirtinger derivatives `∂(cplx φ)/∂z_j(z) = 0 = ∂(cplx φ)/∂z̄_j(z)` at a local
minimum on `ℂ^N = EuclideanSpace ℂ (Fin N)`. -/
theorem minGradient_wirtinger_localMin
    {N : ℕ} {φ : Cn N → ℝ} {z : Cn N} (hmin : IsLocalMin φ z) (j : Fin N) :
    dz j (cplx φ) z = 0 ∧ dzbar j (cplx φ) z = 0 :=
  ⟨MinGradient.dz_cplx_eq_zero_of_isLocalMin hmin j,
   MinGradient.dzbar_cplx_eq_zero_of_isLocalMin hmin j⟩

/-- Coordinate Wirtinger derivatives `∂(cplx φ)/∂z_j(z) = 0 = ∂(cplx φ)/∂z̄_j(z)` at a local
maximum on `ℂ^N = EuclideanSpace ℂ (Fin N)`. -/
theorem minGradient_wirtinger_localMax
    {N : ℕ} {φ : Cn N → ℝ} {z : Cn N} (hmax : IsLocalMax φ z) (j : Fin N) :
    dz j (cplx φ) z = 0 ∧ dzbar j (cplx φ) z = 0 :=
  MinGradient.wirtinger_cplx_eq_zero_of_isLocalMax hmax j

/-- Directional Wirtinger derivatives `∂_v(cplx φ)(z) = 0 = ∂̄_v(cplx φ)(z)` at a local minimum
on any complex normed space `E`. -/
theorem minGradient_wirtingerDir_localMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : E} (hmin : IsLocalMin φ z) (v : E) :
    dzDir v (cplx φ) z = 0 ∧ dzbarDir v (cplx φ) z = 0 :=
  MinGradient.wirtingerDir_cplx_eq_zero_of_isLocalMin hmin v

end Catlin.Cited

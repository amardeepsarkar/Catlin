import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger

/-!
# Catlin.Standard.Calculus.MinGradient

Fermat's rule (vanishing of derivatives and gradients at local extrema) for real-valued functions,
supporting the foundational leaf `found:min-gradient` (`Catlin.Cited.minGradient` in
`Catlin/Cited/MinGradient.lean`) and downstream user `df78:prop:2`.

* **Section 1 (Topological local extrema):** Open-set nonnegative-with-zero and min/max criteria
  for `IsLocalMin` and `IsLocalMax`.
* **Section 2 (Real normed spaces):** Local minimum, local maximum, local extremum, open-set
  nonnegative-with-zero, and open-set min/max variants for `HasFDerivAt`, `fderiv`, and
  `fderivWithin` over any real normed vector space `E`.
* **Section 3 (1D real functions):** `HasDerivAt` and `deriv` variants on `ℝ`.
* **Section 4 (Real Hilbert spaces and `ℝ^N`):** `HasGradientAt`, `gradient`, `gradientWithin`,
  and coordinate partial derivative variants on `EuclideanSpace ℝ (Fin N)`.
* **Section 5 (Complex normed spaces and `ℂ^N`):** `cplx` Fréchet derivative vanishing,
  directional Wirtinger (`dzDir`, `dzbarDir`), and coordinate Wirtinger (`dz`, `dzbar`) variants
  on `Cn N = EuclideanSpace ℂ (Fin N)`.
-/

set_option autoImplicit false

open scoped ContDiff Gradient Topology
open Catlin

namespace Catlin.Standard.Calculus.MinGradient

/-! ### 1. Topological local extremum helpers on open sets -/

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- A function `φ ≥ 0` on an open set `U` vanishing at `z ∈ U` attains a local minimum at `z`. -/
theorem isLocalMin_of_nonneg_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    IsLocalMin φ z :=
  Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => by rw [hz0]; exact hnonneg w hw

/-- A function attaining its minimum over an open set `U` at `z ∈ U` has a local minimum at `z`. -/
theorem isLocalMin_of_min_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmin : ∀ w ∈ U, φ z ≤ φ w) :
    IsLocalMin φ z :=
  Filter.eventually_of_mem (hU.mem_nhds hzU) hmin

/-- A function `φ ≤ 0` on an open set `U` vanishing at `z ∈ U` attains a local maximum at `z`. -/
theorem isLocalMax_of_nonpos_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonpos : ∀ w ∈ U, φ w ≤ 0) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    IsLocalMax φ z :=
  Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => by rw [hz0]; exact hnonpos w hw

/-- A function attaining its maximum over an open set `U` at `z ∈ U` has a local maximum at `z`. -/
theorem isLocalMax_of_max_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmax : ∀ w ∈ U, φ w ≤ φ z) :
    IsLocalMax φ z :=
  Filter.eventually_of_mem (hU.mem_nhds hzU) hmax

end Topological

/-! ### 2. General real normed vector spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fermat's rule for `HasFDerivAt` at a local minimum. -/
theorem hasFDerivAt_eq_zero_of_isLocalMin {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E}
    (hmin : IsLocalMin φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  hmin.hasFDerivAt_eq_zero hφ'

/-- Fermat's rule for `HasFDerivAt` at a local maximum. -/
theorem hasFDerivAt_eq_zero_of_isLocalMax {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E}
    (hmax : IsLocalMax φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  hmax.hasFDerivAt_eq_zero hφ'

/-- Fermat's rule for `HasFDerivAt` at a local extremum. -/
theorem hasFDerivAt_eq_zero_of_isLocalExtr {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z : E}
    (hextr : IsLocalExtr φ z) (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  hextr.hasFDerivAt_eq_zero hφ'

/-- Fermat's rule for `fderiv` at a local minimum. -/
theorem fderiv_eq_zero_of_isLocalMin {φ : E → ℝ} {z : E} (hmin : IsLocalMin φ z) :
    fderiv ℝ φ z = 0 :=
  hmin.fderiv_eq_zero

/-- Fermat's rule for `fderiv` at a local maximum. -/
theorem fderiv_eq_zero_of_isLocalMax {φ : E → ℝ} {z : E} (hmax : IsLocalMax φ z) :
    fderiv ℝ φ z = 0 :=
  hmax.fderiv_eq_zero

/-- Fermat's rule for `fderiv` at a local extremum. -/
theorem fderiv_eq_zero_of_isLocalExtr {φ : E → ℝ} {z : E} (hextr : IsLocalExtr φ z) :
    fderiv ℝ φ z = 0 :=
  hextr.fderiv_eq_zero

/-- Fermat's rule for `HasFDerivAt` when `φ ≥ 0` on open `U` and `φ z = 0` at `z ∈ U`. -/
theorem hasFDerivAt_eq_zero_of_nonneg_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {φ' : E →L[ℝ] ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0)
    (hφ' : HasFDerivAt φ φ' z) :
    φ' = 0 :=
  (isLocalMin_of_nonneg_on hU hnonneg hzU hz0).hasFDerivAt_eq_zero hφ'

/-- Fermat's rule for `fderiv` when `φ ≥ 0` on open `U` and `φ z = 0` at `z ∈ U`. -/
theorem fderiv_eq_zero_of_nonneg_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 :=
  (isLocalMin_of_nonneg_on hU hnonneg hzU hz0).fderiv_eq_zero

/-- Fermat's rule for `C¹` functions `φ ≥ 0` on open `U` vanishing at `z ∈ U`. -/
theorem fderiv_eq_zero_of_contDiffOn_nonneg {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U)
    (hz0 : φ z = 0) :
    fderiv ℝ φ z = 0 := by
  have hdiff : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  exact hasFDerivAt_eq_zero_of_nonneg_on hU hnonneg hzU hz0 hdiff.hasFDerivAt

/-- Fermat's rule for `fderiv` at an interior minimum over an open set `U`. -/
theorem fderiv_eq_zero_of_min_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmin : ∀ w ∈ U, φ z ≤ φ w) :
    fderiv ℝ φ z = 0 :=
  (isLocalMin_of_min_on hU hzU hmin).fderiv_eq_zero

/-- Fermat's rule for `C¹` functions at an interior minimum over an open set `U`. -/
theorem fderiv_eq_zero_of_contDiffOn_min {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) {z : E} (hzU : z ∈ U) (hmin : ∀ w ∈ U, φ z ≤ φ w) :
    fderiv ℝ φ z = 0 := by
  have hdiff : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  exact (isLocalMin_of_min_on hU hzU hmin).hasFDerivAt_eq_zero hdiff.hasFDerivAt

/-- Fermat's rule for `fderiv` at an interior maximum over an open set `U`. -/
theorem fderiv_eq_zero_of_max_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ} {z : E} (hzU : z ∈ U)
    (hmax : ∀ w ∈ U, φ w ≤ φ z) :
    fderiv ℝ φ z = 0 :=
  (isLocalMax_of_max_on hU hzU hmax).fderiv_eq_zero

/-- Fermat's rule for `C¹` functions at an interior maximum over an open set `U`. -/
theorem fderiv_eq_zero_of_contDiffOn_max {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) {z : E} (hzU : z ∈ U) (hmax : ∀ w ∈ U, φ w ≤ φ z) :
    fderiv ℝ φ z = 0 := by
  have hdiff : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  exact (isLocalMax_of_max_on hU hzU hmax).hasFDerivAt_eq_zero hdiff.hasFDerivAt

/-- Directional derivative `fderiv ℝ φ z v = 0` at a local minimum. -/
theorem fderiv_apply_eq_zero_of_isLocalMin {φ : E → ℝ} {z : E} (hmin : IsLocalMin φ z) (v : E) :
    fderiv ℝ φ z v = 0 := by
  simp [hmin.fderiv_eq_zero]

/-- Directional derivative `fderiv ℝ φ z v = 0` when `φ ≥ 0` on open `U` and `φ z = 0`. -/
theorem fderiv_apply_eq_zero_of_nonneg_on {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : E} (hzU : z ∈ U) (hz0 : φ z = 0) (v : E) :
    fderiv ℝ φ z v = 0 := by
  simp [fderiv_eq_zero_of_nonneg_on hU hnonneg hzU hz0]

/-- `fderivWithin` vanishes at a local minimum within an open set `U` at `z ∈ U`. -/
theorem fderivWithin_eq_zero_of_isLocalMinOn_of_isOpen {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    {z : E} (hzU : z ∈ U) (hmin : IsLocalMinOn φ U z) :
    fderivWithin ℝ φ U z = 0 := by
  have hloc : IsLocalMin φ z := hmin.isLocalMin (hU.mem_nhds hzU)
  rw [fderivWithin_of_isOpen hU hzU, hloc.fderiv_eq_zero]

end NormedSpace

/-! ### 3. One-dimensional real functions -/

section Real1D

/-- 1D Fermat's rule for `HasDerivAt` at a local minimum. -/
theorem hasDerivAt_eq_zero_of_isLocalMin {φ : ℝ → ℝ} {φ' z : ℝ}
    (hmin : IsLocalMin φ z) (hφ' : HasDerivAt φ φ' z) :
    φ' = 0 :=
  hmin.hasDerivAt_eq_zero hφ'

/-- 1D Fermat's rule for `HasDerivAt` at a local maximum. -/
theorem hasDerivAt_eq_zero_of_isLocalMax {φ : ℝ → ℝ} {φ' z : ℝ}
    (hmax : IsLocalMax φ z) (hφ' : HasDerivAt φ φ' z) :
    φ' = 0 :=
  hmax.hasDerivAt_eq_zero hφ'

/-- 1D Fermat's rule for `HasDerivAt` at a local extremum. -/
theorem hasDerivAt_eq_zero_of_isLocalExtr {φ : ℝ → ℝ} {φ' z : ℝ}
    (hextr : IsLocalExtr φ z) (hφ' : HasDerivAt φ φ' z) :
    φ' = 0 :=
  hextr.hasDerivAt_eq_zero hφ'

/-- 1D Fermat's rule for `deriv` at a local minimum. -/
theorem deriv_eq_zero_of_isLocalMin {φ : ℝ → ℝ} {z : ℝ} (hmin : IsLocalMin φ z) :
    deriv φ z = 0 :=
  hmin.deriv_eq_zero

/-- 1D Fermat's rule for `deriv` at a local maximum. -/
theorem deriv_eq_zero_of_isLocalMax {φ : ℝ → ℝ} {z : ℝ} (hmax : IsLocalMax φ z) :
    deriv φ z = 0 :=
  hmax.deriv_eq_zero

/-- 1D Fermat's rule for `deriv` at a local extremum. -/
theorem deriv_eq_zero_of_isLocalExtr {φ : ℝ → ℝ} {z : ℝ} (hextr : IsLocalExtr φ z) :
    deriv φ z = 0 :=
  hextr.deriv_eq_zero

/-- 1D Fermat's rule for `deriv` when `φ ≥ 0` on open `U ⊆ ℝ` and `φ z = 0` at `z ∈ U`. -/
theorem deriv_eq_zero_of_nonneg_on {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : ℝ} (hzU : z ∈ U) (hz0 : φ z = 0) :
    deriv φ z = 0 :=
  (isLocalMin_of_nonneg_on hU hnonneg hzU hz0).deriv_eq_zero

/-- 1D Fermat's rule for `HasDerivAt` when `φ ≥ 0` on open `U ⊆ ℝ` and `φ z = 0` at `z ∈ U`. -/
theorem hasDerivAt_eq_zero_of_nonneg_on {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ} {φ' : ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : ℝ} (hzU : z ∈ U) (hz0 : φ z = 0)
    (hφ' : HasDerivAt φ φ' z) :
    φ' = 0 :=
  (isLocalMin_of_nonneg_on hU hnonneg hzU hz0).hasDerivAt_eq_zero hφ'

end Real1D

/-! ### 4. Real Hilbert spaces (`gradient`) and `EuclideanSpace ℝ (Fin N)` -/

section Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Fermat's rule for `HasGradientAt` at a local minimum. -/
theorem hasGradientAt_eq_zero_of_isLocalMin {φ : F → ℝ} {g z : F}
    (hmin : IsLocalMin φ z) (hg : HasGradientAt φ g z) :
    g = 0 :=
  (InnerProductSpace.toDual ℝ F).injective <| by
    rw [map_zero]
    exact hmin.hasFDerivAt_eq_zero hg.hasFDerivAt

/-- Fermat's rule for `HasGradientAt` at a local maximum. -/
theorem hasGradientAt_eq_zero_of_isLocalMax {φ : F → ℝ} {g z : F}
    (hmax : IsLocalMax φ z) (hg : HasGradientAt φ g z) :
    g = 0 :=
  (InnerProductSpace.toDual ℝ F).injective <| by
    rw [map_zero]
    exact hmax.hasFDerivAt_eq_zero hg.hasFDerivAt

/-- Fermat's rule for `HasGradientAt` at a local extremum. -/
theorem hasGradientAt_eq_zero_of_isLocalExtr {φ : F → ℝ} {g z : F}
    (hextr : IsLocalExtr φ z) (hg : HasGradientAt φ g z) :
    g = 0 :=
  hextr.elim (fun h => hasGradientAt_eq_zero_of_isLocalMin h hg)
    (fun h => hasGradientAt_eq_zero_of_isLocalMax h hg)

/-- Fermat's rule for `gradient` (`∇ φ z = 0`) at a local minimum. -/
theorem gradient_eq_zero_of_isLocalMin {φ : F → ℝ} {z : F} (hmin : IsLocalMin φ z) :
    ∇ φ z = 0 := by
  simp [gradient, hmin.fderiv_eq_zero]

/-- Fermat's rule for `gradient` (`∇ φ z = 0`) at a local maximum. -/
theorem gradient_eq_zero_of_isLocalMax {φ : F → ℝ} {z : F} (hmax : IsLocalMax φ z) :
    ∇ φ z = 0 := by
  simp [gradient, hmax.fderiv_eq_zero]

/-- Fermat's rule for `gradient` (`∇ φ z = 0`) at a local extremum. -/
theorem gradient_eq_zero_of_isLocalExtr {φ : F → ℝ} {z : F} (hextr : IsLocalExtr φ z) :
    ∇ φ z = 0 := by
  simp [gradient, hextr.fderiv_eq_zero]

/-- Fermat's rule for `gradient` when `φ ≥ 0` on open `U` and `φ z = 0` at `z ∈ U`. -/
theorem gradient_eq_zero_of_nonneg_on {U : Set F} (hU : IsOpen U) {φ : F → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : F} (hzU : z ∈ U) (hz0 : φ z = 0) :
    ∇ φ z = 0 :=
  gradient_eq_zero_of_isLocalMin (isLocalMin_of_nonneg_on hU hnonneg hzU hz0)

/-- Fermat's rule for `gradient` when `φ ∈ C¹(U; ℝ)`, `φ ≥ 0` on open `U`, and `φ z = 0`. -/
theorem gradient_eq_zero_of_contDiffOn_nonneg {U : Set F} (hU : IsOpen U) {φ : F → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : F} (hzU : z ∈ U)
    (hz0 : φ z = 0) :
    ∇ φ z = 0 := by
  simp [gradient, fderiv_eq_zero_of_contDiffOn_nonneg hU hφ hnonneg hzU hz0]

/-- `gradientWithin` vanishes at a local minimum within an open set `U` at `z ∈ U`. -/
theorem gradientWithin_eq_zero_of_isLocalMinOn_of_isOpen {U : Set F} (hU : IsOpen U) {φ : F → ℝ}
    {z : F} (hzU : z ∈ U) (hmin : IsLocalMinOn φ U z) :
    gradientWithin φ U z = 0 := by
  simp [gradientWithin, fderivWithin_eq_zero_of_isLocalMinOn_of_isOpen hU hzU hmin]

end Gradient

section Euclidean

/-- Coordinate partial derivatives vanish at a local minimum on `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
theorem euclidean_partial_eq_zero_of_isLocalMin {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : EuclideanSpace ℝ (Fin N)} (hmin : IsLocalMin φ z) (i : Fin N) :
    fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 :=
  fderiv_apply_eq_zero_of_isLocalMin hmin (EuclideanSpace.single i 1)

/-- Coordinate partial derivatives vanish when `φ ≥ 0` on open `U ⊆ ℝ^N` and `φ z = 0`. -/
theorem euclidean_partial_eq_zero_of_nonneg_on {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : EuclideanSpace ℝ (Fin N)} (hzU : z ∈ U) (hz0 : φ z = 0)
    (i : Fin N) :
    fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 :=
  fderiv_apply_eq_zero_of_nonneg_on hU hnonneg hzU hz0 (EuclideanSpace.single i 1)

/-- Gradient coordinates vanish at a local minimum on `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
theorem euclidean_gradient_coord_eq_zero_of_isLocalMin {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : EuclideanSpace ℝ (Fin N)} (hmin : IsLocalMin φ z) (i : Fin N) :
    (∇ φ z) i = 0 := by
  simp [gradient_eq_zero_of_isLocalMin hmin]

end Euclidean

/-! ### 5. Complex normed spaces, `ℂ^N`, and Wirtinger derivatives -/

section ComplexWirtinger

/-- Real Fréchet derivative of `cplx φ` equals `(fderiv ℝ φ z v : ℂ)` unconditionally on any
real normed space `E`. -/
theorem fderiv_cplx_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z v : E) :
    fderiv ℝ (cplx φ) z v = (fderiv ℝ φ z v : ℂ) := by
  by_cases hφ : DifferentiableAt ℝ φ z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ φ) z v = _
    rw [h]
    rfl
  · have hc : ¬ DifferentiableAt ℝ (cplx φ) z := by
      intro hcr
      exact hφ (Complex.reCLM.differentiableAt.comp z hcr)
    simp [fderiv_zero_of_not_differentiableAt hφ, fderiv_zero_of_not_differentiableAt hc]

/-- Vanishing of `fderiv ℝ φ z` implies vanishing of `fderiv ℝ (cplx φ) z`. -/
theorem fderiv_cplx_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z : E} (h : fderiv ℝ φ z = 0) :
    fderiv ℝ (cplx φ) z = 0 := by
  ext v
  simp [fderiv_cplx_apply, h]

/-- Directional Wirtinger derivative `∂_v (cplx φ)(z) = 0` when `fderiv ℝ φ z = 0`. -/
theorem dzDir_cplx_eq_zero_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : E} (h : fderiv ℝ φ z = 0) (v : E) :
    dzDir v (cplx φ) z = 0 := by
  simp [dzDir, fderiv_cplx_eq_zero h]

/-- Directional Wirtinger derivative `∂̄_v (cplx φ)(z) = 0` when `fderiv ℝ φ z = 0`. -/
theorem dzbarDir_cplx_eq_zero_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : E} (h : fderiv ℝ φ z = 0) (v : E) :
    dzbarDir v (cplx φ) z = 0 := by
  simp [dzbarDir, fderiv_cplx_eq_zero h]

/-- Directional Wirtinger derivatives vanish at a local minimum on any complex normed space `E`. -/
theorem wirtingerDir_cplx_eq_zero_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : E} (hmin : IsLocalMin φ z) (v : E) :
    dzDir v (cplx φ) z = 0 ∧ dzbarDir v (cplx φ) z = 0 :=
  ⟨dzDir_cplx_eq_zero_of_fderiv_eq_zero hmin.fderiv_eq_zero v,
   dzbarDir_cplx_eq_zero_of_fderiv_eq_zero hmin.fderiv_eq_zero v⟩

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z_j(z) = 0` at a local minimum on `ℂ^N`. -/
theorem dz_cplx_eq_zero_of_isLocalMin {N : ℕ} {φ : Cn N → ℝ} {z : Cn N}
    (hmin : IsLocalMin φ z) (j : Fin N) :
    dz j (cplx φ) z = 0 :=
  dzDir_cplx_eq_zero_of_fderiv_eq_zero hmin.fderiv_eq_zero (Cn.e j)

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z̄_j(z) = 0` at a local minimum on `ℂ^N`. -/
theorem dzbar_cplx_eq_zero_of_isLocalMin {N : ℕ} {φ : Cn N → ℝ} {z : Cn N}
    (hmin : IsLocalMin φ z) (j : Fin N) :
    dzbar j (cplx φ) z = 0 :=
  dzbarDir_cplx_eq_zero_of_fderiv_eq_zero hmin.fderiv_eq_zero (Cn.e j)

/-- Coordinate Wirtinger derivatives vanish at a local maximum on `ℂ^N`. -/
theorem wirtinger_cplx_eq_zero_of_isLocalMax {N : ℕ} {φ : Cn N → ℝ} {z : Cn N}
    (hmax : IsLocalMax φ z) (j : Fin N) :
    dz j (cplx φ) z = 0 ∧ dzbar j (cplx φ) z = 0 :=
  ⟨dzDir_cplx_eq_zero_of_fderiv_eq_zero hmax.fderiv_eq_zero (Cn.e j),
   dzbarDir_cplx_eq_zero_of_fderiv_eq_zero hmax.fderiv_eq_zero (Cn.e j)⟩

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z_j(z) = 0` when `φ ≥ 0` on open `U ⊆ ℂ^N`
and `φ z = 0`. -/
theorem dz_cplx_eq_zero_of_nonneg_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {φ : Cn N → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : Cn N} (hzU : z ∈ U) (hz0 : φ z = 0) (j : Fin N) :
    dz j (cplx φ) z = 0 :=
  dz_cplx_eq_zero_of_isLocalMin (isLocalMin_of_nonneg_on hU hnonneg hzU hz0) j

/-- Coordinate Wirtinger derivative `∂(cplx φ)/∂z̄_j(z) = 0` when `φ ≥ 0` on open `U ⊆ ℂ^N`
and `φ z = 0` (matching Step 8 of `df78:prop:2`). -/
theorem dzbar_cplx_eq_zero_of_nonneg_on {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {φ : Cn N → ℝ}
    (hnonneg : ∀ w ∈ U, 0 ≤ φ w) {z : Cn N} (hzU : z ∈ U) (hz0 : φ z = 0) (j : Fin N) :
    dzbar j (cplx φ) z = 0 :=
  dzbar_cplx_eq_zero_of_isLocalMin (isLocalMin_of_nonneg_on hU hnonneg hzU hz0) j

end ComplexWirtinger

end Catlin.Standard.Calculus.MinGradient

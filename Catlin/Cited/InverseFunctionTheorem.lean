import Catlin.Core.Domain
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Calculus.RegularValue

/-!
# Catlin.Cited.InverseFunctionTheorem

Foundational result `found:inverse-function-theorem` (Chapter W5): the real `C^∞` inverse function
theorem on open subsets of `ℝ^N` (`EuclideanSpace ℝ (Fin N)`), proved from Mathlib
(`ContDiffAt.toOpenPartialHomeomorph` and `OpenPartialHomeomorph.contDiffAt_symm` over `ℝ`) via
`Catlin.Standard.Holomorphic.InverseFunction` and `Catlin.Standard.Calculus.RegularValue`.

In addition to `Catlin.Cited.inverseFunctionTheorem`, this file provides:
* standard-basis real Jacobian matrix (`iftJacMatrix`) and determinant / `IsUnit` / injectivity /
  surjectivity / germ (`SmoothNear`) variants on `EuclideanSpace ℝ (Fin N)`;
* general Banach and finite-dimensional `C^r` / `C^∞` local and global-on-injective diffeomorphism
  theorems (`inverseFunctionTheorem_banach`, `inverseFunctionTheorem_finDim`,
  `inverseFunctionTheorem_of_injective_finrank_eq`, `inverseFunctionTheorem_injOn_finDim`,
  `inverseFunctionTheorem_open_subset`);
* precompact open-ball shrinking (`inverseFunctionTheorem_exists_precompact_ball`), covector-basis
  completion (`inverseFunctionTheorem_exists_covector_complement`), and smooth boundary-defining
  straightening charts (`inverseFunctionTheorem_boundary_chart_prod` into
  `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` and `inverseFunctionTheorem_boundary_chart_euclidean`
  into `EuclideanSpace ℝ (Fin (2 * n))`) tailored to `pde:lem:chart-exists`
  (`Catlin.C87.existsBoundaryChart`).
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-! ### Real linear equivalences and Jacobian matrices on `ℝ^N` -/

section RealJacobian

private noncomputable def iftCleOfBij {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Function.Bijective A) :
    E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv

@[simp] private theorem iftCleOfBij_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Function.Bijective A) :
    (iftCleOfBij h : E →L[ℝ] F) = A := by
  ext v
  rfl

private noncomputable def iftClmMatrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j => A (EuclideanSpace.single j (1 : ℝ)) i

@[simp] private theorem iftClmMatrix_apply {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) (i : Fin N) (j : Fin M) :
    iftClmMatrix A i j = A (EuclideanSpace.single j (1 : ℝ)) i := rfl

private noncomputable def iftMatrixToCLM {M N : ℕ} (M₀ : Matrix (Fin N) (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' M₀).comp (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp] private theorem iftMatrixToCLM_apply {M N : ℕ} (M₀ : Matrix (Fin N) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    iftMatrixToCLM M₀ v i = ∑ j : Fin M, M₀ i j * v j := by
  simp [iftMatrixToCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private theorem euclidean_eq_sum_smul_single {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    v = ∑ j : Fin M, v j • EuclideanSpace.single j (1 : ℝ) := by
  apply (WithLp.equiv 2 (Fin M → ℝ)).injective
  funext i
  have hproj :
      (∑ j : Fin M, v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i =
        ∑ j : Fin M, (v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i :=
    map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) _ _
  change v i = (∑ j : Fin M, v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i
  rw [hproj]
  simp [EuclideanSpace.single]

private theorem iftClm_apply_eq_sum_matrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    A v i = ∑ j : Fin M, iftClmMatrix A i j * v j := by
  have hv : A v = ∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [euclidean_eq_sum_smul_single v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul A (v j) (EuclideanSpace.single j (1 : ℝ))
  have hi : A v i = (∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ))) i :=
    congrArg (fun u : EuclideanSpace ℝ (Fin N) => u i) hv
  rw [hi]
  have hproj :
      (∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ))) i =
        ∑ j : Fin M, (v j • A (EuclideanSpace.single j (1 : ℝ))) i :=
    map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) _ _
  rw [hproj]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v j * A (EuclideanSpace.single j (1 : ℝ)) i = iftClmMatrix A i j * v j
  rw [iftClmMatrix_apply, mul_comm]

@[simp] private theorem iftClmMatrix_iftMatrixToCLM {M N : ℕ} (M₀ : Matrix (Fin N) (Fin M) ℝ) :
    iftClmMatrix (iftMatrixToCLM M₀) = M₀ := by
  ext i j
  simp [iftClmMatrix]

@[simp] private theorem iftMatrixToCLM_iftClmMatrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    iftMatrixToCLM (iftClmMatrix A) = A := by
  ext v i
  rw [iftMatrixToCLM_apply, iftClm_apply_eq_sum_matrix]

@[simp] private theorem iftClmMatrix_id (N : ℕ) :
    iftClmMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
      (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp [iftClmMatrix, Matrix.one_apply]

private theorem iftClmMatrix_comp {L M N : ℕ}
    (B : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    iftClmMatrix (B.comp A) = iftClmMatrix B * iftClmMatrix A := by
  ext i k
  simp only [iftClmMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  exact iftClm_apply_eq_sum_matrix B (A (EuclideanSpace.single k (1 : ℝ))) i

private theorem linearMap_det_eq_iftClmMatrix_det {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    LinearMap.det A.toLinearMap = (iftClmMatrix A).det := by
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  have hconj :
      ((e : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ A.toLinearMap ∘ₗ
        (e.symm : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))) =
        Matrix.toLin' (iftClmMatrix A) := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    exact iftClm_apply_eq_sum_matrix A (e.symm v) i
  rw [← LinearMap.det_conj A.toLinearMap e, hconj, LinearMap.det_toLin']

private theorem bijective_iff_iftClmMatrix_det_ne_zero {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Function.Bijective A ↔ (iftClmMatrix A).det ≠ 0 := by
  constructor
  · intro hBij
    let e := iftCleOfBij hBij
    have hcomp : A.comp (e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
      ContinuousLinearMap.ext fun v => by
        change A (e.symm v) = v
        have : A (e.symm v) = e (e.symm v) := by rw [← iftCleOfBij_coe hBij]; rfl
        rw [this, e.apply_symm_apply]
    have hmul :
        iftClmMatrix A *
          iftClmMatrix (e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) = 1 := by
      rw [← iftClmMatrix_comp, hcomp, iftClmMatrix_id]
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  · intro hdet
    have hdetU : IsUnit (iftClmMatrix A).det := isUnit_iff_ne_zero.mpr hdet
    let B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      iftMatrixToCLM (iftClmMatrix A)⁻¹
    have hBA : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      apply Function.Injective.eq_iff (f := iftClmMatrix)
        (fun X Y hXY => by rw [← iftMatrixToCLM_iftClmMatrix X, hXY, iftMatrixToCLM_iftClmMatrix]) |>.mp
      rw [iftClmMatrix_comp, iftClmMatrix_iftMatrixToCLM, Matrix.nonsing_inv_mul _ hdetU,
        iftClmMatrix_id]
    have hAB : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      apply Function.Injective.eq_iff (f := iftClmMatrix)
        (fun X Y hXY => by rw [← iftMatrixToCLM_iftClmMatrix X, hXY, iftMatrixToCLM_iftClmMatrix]) |>.mp
      rw [iftClmMatrix_comp, iftClmMatrix_iftMatrixToCLM, Matrix.mul_nonsing_inv _ hdetU,
        iftClmMatrix_id]
    refine ⟨fun u v huv => ?_, fun y => ⟨B y, ?_⟩⟩
    · have := congrArg B huv
      simpa [← ContinuousLinearMap.comp_apply, hBA] using this
    · have := ContinuousLinearMap.ext_iff.mp hAB y
      simpa using this

/-- Standard-basis `N × M` real Jacobian matrix `(∂F_i / ∂y_j)(y₀)` (row `i`, column `j`) of a map
`F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)` at `y₀`. -/
noncomputable def iftJacMatrix {M N : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j => fderiv ℝ F y₀ (EuclideanSpace.single j (1 : ℝ)) i

@[simp] theorem iftJacMatrix_apply {M N : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin M)) (i : Fin N) (j : Fin M) :
    iftJacMatrix F y₀ i j = fderiv ℝ F y₀ (EuclideanSpace.single j (1 : ℝ)) i := rfl

private theorem iftClmMatrix_fderiv_eq_iftJacMatrix {M N : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin M)) :
    iftClmMatrix (fderiv ℝ F y₀) = iftJacMatrix F y₀ := rfl

/-- The linear-map determinant of `fderiv ℝ F y₀` equals `(iftJacMatrix F y₀).det`. -/
theorem inverseFunctionTheorem_det_fderiv_eq {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    LinearMap.det (fderiv ℝ F y₀).toLinearMap = (iftJacMatrix F y₀).det :=
  linearMap_det_eq_iftClmMatrix_det (fderiv ℝ F y₀)

/-- `fderiv ℝ F y₀` is bijective iff `(iftJacMatrix F y₀).det ≠ 0`. -/
theorem inverseFunctionTheorem_bijective_iff_det_ne_zero {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ F y₀) ↔ (iftJacMatrix F y₀).det ≠ 0 :=
  bijective_iff_iftClmMatrix_det_ne_zero (fderiv ℝ F y₀)

/-- `fderiv ℝ F y₀` is bijective iff `IsUnit (iftJacMatrix F y₀)`. -/
theorem inverseFunctionTheorem_bijective_iff_isUnit {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ F y₀) ↔ IsUnit (iftJacMatrix F y₀) := by
  rw [inverseFunctionTheorem_bijective_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- `fderiv ℝ F y₀` is bijective iff `LinearMap.det (fderiv ℝ F y₀).toLinearMap ≠ 0`. -/
theorem inverseFunctionTheorem_bijective_iff_linearMap_det_ne_zero {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ F y₀) ↔ LinearMap.det (fderiv ℝ F y₀).toLinearMap ≠ 0 := by
  rw [inverseFunctionTheorem_bijective_iff_det_ne_zero, inverseFunctionTheorem_det_fderiv_eq]

end RealJacobian

/-! ### General Banach and finite-dimensional `C^r` / `C^∞` inverse function theorems -/

section GeneralRealIFT

/-- General Banach-space `C^r` (`r ≠ 0`, in particular `r = ∞`) local inverse function theorem over
`ℝ`: if `Φ : E → F` (`[CompleteSpace E]`) is `ContDiffOn ℝ r` on an open set `U ∋ z₀` and has
invertible Fréchet derivative `e₀ : E ≃L[ℝ] F` at `z₀`, then `Φ` restricts to a `C^r` diffeomorphism
from an open neighbourhood `W ⊆ U` of `z₀` onto an open neighbourhood `W' = Φ '' W` of `Φ z₀`, with
a `C^r` two-sided inverse `Ψ` (`Ψ = Function.invFunOn Φ W` on `W'`) whose derivative inverts
`fderiv ℝ Φ` everywhere on `W`. -/
theorem inverseFunctionTheorem_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : WithTop ℕ∞} {U : Set E} {Φ : E → F} {z₀ : E} {e₀ : E ≃L[ℝ] F}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΦ : ContDiffOn ℝ r Φ U)
    (he₀ : HasFDerivAt Φ (e₀ : E →L[ℝ] F) z₀) (hr : r ≠ 0) :
    ∃ (W : Set E) (W' : Set F) (Ψ : F → E),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ r Φ W ∧ ContDiffOn ℝ r Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) ∧
      HasFDerivAt Ψ (e₀.symm : F →L[ℝ] E) (Φ z₀) ∧
      (∀ w ∈ W, ∃ e : E ≃L[ℝ] F,
        HasFDerivAt Φ (e : E →L[ℝ] F) w ∧ HasFDerivAt Ψ (e.symm : F →L[ℝ] E) (Φ w)) := by
  obtain ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hΦW, hΨW',
    hMΦ, hMΨ, hL, hR, hΨ₀, hDeriv⟩ :=
    contDiffOn_inverse_function hU hz₀ hΦ he₀ hr
  have hBijOn : Set.BijOn Φ W W' := Set.InvOn.bijOn ⟨hL, hR⟩ hMΦ hMΨ
  have hLeftInvFun : ∀ w ∈ W, Function.invFunOn Φ W (Φ w) = w :=
    fun w hw => hBijOn.injOn.bijOn_image.invOn_invFunOn.1 hw
  have hΨ_invFun : ∀ y ∈ W', Ψ y = Function.invFunOn Φ W y := by
    intro y hy
    rw [hW'eq] at hy
    rcases hy with ⟨w, hw, rfl⟩
    rw [hL w hw, hLeftInvFun w hw]
  exact ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, hΨ₀, hDeriv⟩

/-- Finite-dimensional `C^∞` local inverse function theorem between arbitrary finite-dimensional
real normed spaces `E` and `F` (e.g. `E = Cn n` and `F = EuclideanSpace ℝ (Fin (2 * n))` or
`EuclideanSpace ℝ (Fin d) × ℝ`): if `Φ` is smooth on an open set `U ∋ z₀` and `fderiv ℝ Φ z₀` is
bijective, then `Φ` restricts to a `C^∞` diffeomorphism `W ↔ W' = Φ '' W` (`z₀ ∈ W ⊆ U`) with
smooth two-sided inverse `Ψ` (`Ψ = Function.invFunOn Φ W` on `W'`) and mutually inverse derivatives
on `W` and `W'`. -/
theorem inverseFunctionTheorem_finDim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {Φ : E → F} {z₀ : E}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hBij : Function.Bijective (fderiv ℝ Φ z₀)) :
    ∃ (W : Set E) (W' : Set F) (Ψ : F → E),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) ∧
      (∀ w ∈ W, Function.Bijective (fderiv ℝ Φ w) ∧
        Function.Bijective (fderiv ℝ Ψ (Φ w)) ∧
        (fderiv ℝ Ψ (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ E ∧
        (fderiv ℝ Φ w).comp (fderiv ℝ Ψ (Φ w)) = ContinuousLinearMap.id ℝ F) ∧
      (∀ y ∈ W', Function.Bijective (fderiv ℝ Ψ y) ∧
        (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ F ∧
        (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ E) := by
  have hΦz₀ : DifferentiableAt ℝ Φ z₀ :=
    (hΦ.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp)
  let e₀ : E ≃L[ℝ] F := iftCleOfBij hBij
  have he₀ : HasFDerivAt Φ (e₀ : E →L[ℝ] F) z₀ := by
    rw [iftCleOfBij_coe]
    exact hΦz₀.hasFDerivAt
  obtain ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, _, hDeriv⟩ :=
    inverseFunctionTheorem_banach hU hz₀ hΦ he₀ (by simp)
  have hOnW : ∀ w ∈ W, Function.Bijective (fderiv ℝ Φ w) ∧
      Function.Bijective (fderiv ℝ Ψ (Φ w)) ∧
      (fderiv ℝ Ψ (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ Φ w).comp (fderiv ℝ Ψ (Φ w)) = ContinuousLinearMap.id ℝ F := by
    intro w hw
    obtain ⟨e, hΦw, hΨw⟩ := hDeriv w hw
    rw [hΦw.fderiv, hΨw.fderiv]
    exact ⟨e.bijective, e.symm.bijective,
      ContinuousLinearMap.ext fun x => e.symm_apply_apply x,
      ContinuousLinearMap.ext fun y => e.apply_symm_apply y⟩
  have hOnW' : ∀ y ∈ W', Function.Bijective (fderiv ℝ Ψ y) ∧
      (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ F ∧
      (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ E := by
    intro y hy
    have hw : Ψ y ∈ W := hMΨ hy
    obtain ⟨_, hBijΨ, hComp1, hComp2⟩ := hOnW (Ψ y) hw
    rw [hR y hy] at hBijΨ hComp1 hComp2
    exact ⟨hBijΨ, hComp2, hComp1⟩
  exact ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, hOnW, hOnW'⟩

/-- Equal-dimension injective-derivative variant of `inverseFunctionTheorem_finDim`: if `E` and `F`
have equal real `finrank` and `fderiv ℝ Φ z₀` is injective, then `fderiv ℝ Φ z₀` is automatically
bijective and `Φ` restricts to a local `C^∞` diffeomorphism around `z₀`. -/
theorem inverseFunctionTheorem_of_injective_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {Φ : E → F} {z₀ : E}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hInj : Function.Injective (fderiv ℝ Φ z₀))
    (hrank : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ (W : Set E) (W' : Set F) (Ψ : F → E),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) ∧
      (∀ w ∈ W, Function.Bijective (fderiv ℝ Φ w) ∧
        Function.Bijective (fderiv ℝ Ψ (Φ w)) ∧
        (fderiv ℝ Ψ (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ E ∧
        (fderiv ℝ Φ w).comp (fderiv ℝ Ψ (Φ w)) = ContinuousLinearMap.id ℝ F) := by
  have hBij : Function.Bijective (fderiv ℝ Φ z₀) :=
    ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hInj⟩
  obtain ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, hOnW, _⟩ :=
    inverseFunctionTheorem_finDim hU hz₀ hΦ hBij
  exact ⟨W, W', Ψ, hW, hz₀W, hWU, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, hOnW⟩

/-- Global-on-injective `C^∞` inverse function theorem between finite-dimensional real normed
spaces: if `Φ : E → F` is smooth and injective on an open set `U` with bijective derivative
`fderiv ℝ Φ z` at every `z ∈ U`, then `Φ '' U` is open and `Function.invFunOn Φ U` is a `C^∞`
two-sided inverse on `Φ '' U` with mutually inverse derivatives everywhere. -/
theorem inverseFunctionTheorem_injOn_finDim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {Φ : E → F}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hInj : Set.InjOn Φ U)
    (hBij : ∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) :
    IsOpen (Φ '' U) ∧
    Set.BijOn Φ U (Φ '' U) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn Φ U) (Φ '' U) ∧
    Set.MapsTo (Function.invFunOn Φ U) (Φ '' U) U ∧
    (∀ z ∈ U, Function.invFunOn Φ U (Φ z) = z) ∧
    (∀ y ∈ Φ '' U, Φ (Function.invFunOn Φ U y) = y) ∧
    (∀ z ∈ U,
      Function.Bijective (fderiv ℝ (Function.invFunOn Φ U) (Φ z)) ∧
      (fderiv ℝ (Function.invFunOn Φ U) (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ Φ z).comp (fderiv ℝ (Function.invFunOn Φ U) (Φ z)) = ContinuousLinearMap.id ℝ F) := by
  have hInv : ∀ z ∈ U, ∃ e : E ≃L[ℝ] F, HasFDerivAt Φ (e : E →L[ℝ] F) z := by
    intro z hz
    have hΦz : DifferentiableAt ℝ Φ z :=
      (hΦ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    refine ⟨iftCleOfBij (hBij z hz), ?_⟩
    rw [iftCleOfBij_coe]
    exact hΦz.hasFDerivAt
  obtain ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hL, hR, hFDerivInv⟩ :=
    contDiffOn_injOn_inverse_function hU hΦ hInj hInv (by simp)
  refine ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hL, hR, fun z hz => ?_⟩
  obtain ⟨e, hΦz⟩ := hInv z hz
  have hΨz := hFDerivInv z hz e hΦz
  rw [hΦz.fderiv, hΨz.fderiv]
  exact ⟨e.symm.bijective,
    ContinuousLinearMap.ext fun x => e.symm_apply_apply x,
    ContinuousLinearMap.ext fun y => e.apply_symm_apply y⟩

/-- Restricting a `C^∞` diffeomorphism `(Φ, Ψ)` between open sets `W` and `W'` to an open subset
`W₁ ⊆ W` yields an open image `Φ '' W₁ = W' ∩ Ψ ⁻¹' W₁ ⊆ W'` and a `C^∞` diffeomorphism
`W₁ ↔ Φ '' W₁` with inverse `Ψ` (`Function.invFunOn Φ W₁ = Ψ` on `Φ '' W₁`). -/
theorem inverseFunctionTheorem_open_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΦ : ContDiffOn ℝ ∞ Φ W) (hΨ : ContDiffOn ℝ ∞ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W')
    (hLeft : ∀ z ∈ W, Ψ (Φ z) = z) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {W₁ : Set E} (hW₁ : IsOpen W₁) (hW₁W : W₁ ⊆ W) :
    IsOpen (Φ '' W₁) ∧
    Φ '' W₁ ⊆ W' ∧
    Φ '' W₁ = W' ∩ Ψ ⁻¹' W₁ ∧
    Set.BijOn Φ W₁ (Φ '' W₁) ∧
    ContDiffOn ℝ ∞ Φ W₁ ∧
    ContDiffOn ℝ ∞ Ψ (Φ '' W₁) ∧
    Set.MapsTo Φ W₁ (Φ '' W₁) ∧
    Set.MapsTo Ψ (Φ '' W₁) W₁ ∧
    (∀ z ∈ W₁, Ψ (Φ z) = z) ∧
    (∀ y ∈ Φ '' W₁, Φ (Ψ y) = y) ∧
    (∀ y ∈ Φ '' W₁, Function.invFunOn Φ W₁ y = Ψ y) := by
  have hEq : Φ '' W₁ = W' ∩ Ψ ⁻¹' W₁ := by
    ext y
    constructor
    · rintro ⟨z, hzW₁, rfl⟩
      exact ⟨hMapsΦ (hW₁W hzW₁), by simpa [hLeft z (hW₁W hzW₁)] using hzW₁⟩
    · rintro ⟨hyW', hΨy⟩
      exact ⟨Ψ y, hΨy, hRight y hyW'⟩
  have hImgOpen : IsOpen (Φ '' W₁) := by
    rw [hEq]
    exact hΨ.continuousOn.isOpen_inter_preimage hW' hW₁
  have hImgSub : Φ '' W₁ ⊆ W' := by
    rw [hEq]
    exact Set.inter_subset_left
  have hMapsΨ₁ : Set.MapsTo Ψ (Φ '' W₁) W₁ := by
    intro y hy
    rw [hEq] at hy
    exact hy.2
  have hL₁ : ∀ z ∈ W₁, Ψ (Φ z) = z := fun z hz => hLeft z (hW₁W hz)
  have hR₁ : ∀ y ∈ Φ '' W₁, Φ (Ψ y) = y := fun y hy => hRight y (hImgSub hy)
  have hBij₁ : Set.BijOn Φ W₁ (Φ '' W₁) :=
    Set.InvOn.bijOn ⟨hL₁, hR₁⟩ (Set.mapsTo_image Φ W₁) hMapsΨ₁
  have hInvEq : ∀ y ∈ Φ '' W₁, Function.invFunOn Φ W₁ y = Ψ y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hBij₁.injOn.bijOn_image.invOn_invFunOn.1 hz, hL₁ z hz]
  exact ⟨hImgOpen, hImgSub, hEq, hBij₁, hΦ.mono hW₁W, hΨ.mono hImgSub,
    Set.mapsTo_image Φ W₁, hMapsΨ₁, hL₁, hR₁, hInvEq⟩

end GeneralRealIFT

/-! ### Main textbook leaf (`Catlin.Cited.inverseFunctionTheorem`) and `ℝ^N` variants -/

/-- [found:inverse-function-theorem] Inverse function theorem.
If `F : ℝ^N → ℝ^N` (`EuclideanSpace ℝ (Fin N)`) is `C^∞` (`ContDiffOn ℝ ∞ F U`) on an open set
`U ⊆ ℝ^N` and `DF(y₀)` (`fderiv ℝ F y₀`) is invertible (`Function.Bijective (fderiv ℝ F y₀)`) at
`y₀ ∈ U`, then there exist open sets `U₀ ⊆ U` (`y₀ ∈ U₀`) and `V₀ = F '' U₀` (`F y₀ ∈ V₀`) and a
`C^∞` map `G : ℝ^N → ℝ^N` (`ContDiffOn ℝ ∞ G V₀`) such that `F` restricts on `U₀` to a `C^∞`
diffeomorphism onto `V₀` with two-sided inverse `G` (`G = Function.invFunOn F U₀` on `V₀`) and
mutually inverse derivatives `DG(F x) ∘ DF(x) = id` and `DF(x) ∘ DG(F x) = id` at every `x ∈ U₀`.
Reference: W. Rudin, *Principles of Mathematical Analysis* (3rd ed.), Thm. 9.24. -/
theorem inverseFunctionTheorem {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hDF : Function.Bijective (fderiv ℝ F y₀)) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ F y₀ ∈ V₀ ∧ V₀ = F '' U₀ ∧
      Set.BijOn F U₀ V₀ ∧
      ContDiffOn ℝ ∞ F U₀ ∧ ContDiffOn ℝ ∞ G V₀ ∧
      Set.MapsTo F U₀ V₀ ∧ Set.MapsTo G V₀ U₀ ∧
      (∀ x ∈ U₀, G (F x) = x) ∧ (∀ y ∈ V₀, F (G y) = y) ∧
      (∀ y ∈ V₀, G y = Function.invFunOn F U₀ y) ∧
      (∀ x ∈ U₀, Function.Bijective (fderiv ℝ F x) ∧
        (fderiv ℝ G (F x)).comp (fderiv ℝ F x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
        (fderiv ℝ F x).comp (fderiv ℝ G (F x)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
  obtain ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, hOnU₀, _⟩ :=
    inverseFunctionTheorem_finDim hU hy₀ hF hDF
  exact ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun,
    fun x hx => ⟨(hOnU₀ x hx).1, (hOnU₀ x hx).2.2.1, (hOnU₀ x hx).2.2.2⟩⟩

/-- Jacobian-determinant form of `Catlin.Cited.inverseFunctionTheorem`: assuming
`(iftJacMatrix F y₀).det ≠ 0`, also yields `(iftJacMatrix F x).det ≠ 0` and
`iftJacMatrix G (F x) = (iftJacMatrix F x)⁻¹` on `U₀`. -/
theorem inverseFunctionTheorem_det {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hdet : (iftJacMatrix F y₀).det ≠ 0) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ F y₀ ∈ V₀ ∧ V₀ = F '' U₀ ∧
      Set.BijOn F U₀ V₀ ∧
      ContDiffOn ℝ ∞ F U₀ ∧ ContDiffOn ℝ ∞ G V₀ ∧
      Set.MapsTo F U₀ V₀ ∧ Set.MapsTo G V₀ U₀ ∧
      (∀ x ∈ U₀, G (F x) = x) ∧ (∀ y ∈ V₀, F (G y) = y) ∧
      (∀ y ∈ V₀, G y = Function.invFunOn F U₀ y) ∧
      (∀ x ∈ U₀, (iftJacMatrix F x).det ≠ 0 ∧
        iftJacMatrix G (F x) = (iftJacMatrix F x)⁻¹) := by
  have hDF : Function.Bijective (fderiv ℝ F y₀) :=
    (inverseFunctionTheorem_bijective_iff_det_ne_zero F y₀).mpr hdet
  obtain ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, hOnU₀⟩ :=
    inverseFunctionTheorem hU hy₀ hF hDF
  refine ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, fun x hx => ?_⟩
  obtain ⟨hBijx, hCompL, _⟩ := hOnU₀ x hx
  have hdetx : (iftJacMatrix F x).det ≠ 0 :=
    (inverseFunctionTheorem_bijective_iff_det_ne_zero F x).mp hBijx
  have hdetU : IsUnit (iftJacMatrix F x).det := isUnit_iff_ne_zero.mpr hdetx
  have hmul : iftJacMatrix G (F x) * iftJacMatrix F x = 1 := by
    rw [← iftClmMatrix_fderiv_eq_iftJacMatrix, ← iftClmMatrix_fderiv_eq_iftJacMatrix,
      ← iftClmMatrix_comp, hCompL, iftClmMatrix_id]
  have hInvMat : iftJacMatrix G (F x) = (iftJacMatrix F x)⁻¹ := by
    calc iftJacMatrix G (F x)
        = iftJacMatrix G (F x) * (iftJacMatrix F x * (iftJacMatrix F x)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdetU, mul_one]
      _ = (iftJacMatrix G (F x) * iftJacMatrix F x) * (iftJacMatrix F x)⁻¹ :=
            (mul_assoc _ _ _).symm
      _ = (iftJacMatrix F x)⁻¹ := by rw [hmul, one_mul]
  exact ⟨hdetx, hInvMat⟩

/-- `IsUnit (iftJacMatrix F y₀)` variant of `Catlin.Cited.inverseFunctionTheorem`. -/
theorem inverseFunctionTheorem_isUnit {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hUnit : IsUnit (iftJacMatrix F y₀)) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ F y₀ ∈ V₀ ∧ V₀ = F '' U₀ ∧
      Set.BijOn F U₀ V₀ ∧
      ContDiffOn ℝ ∞ F U₀ ∧ ContDiffOn ℝ ∞ G V₀ ∧
      Set.MapsTo F U₀ V₀ ∧ Set.MapsTo G V₀ U₀ ∧
      (∀ x ∈ U₀, G (F x) = x) ∧ (∀ y ∈ V₀, F (G y) = y) ∧
      (∀ y ∈ V₀, G y = Function.invFunOn F U₀ y) ∧
      (∀ x ∈ U₀, IsUnit (iftJacMatrix F x) ∧
        iftJacMatrix G (F x) = (iftJacMatrix F x)⁻¹) := by
  have hdet : (iftJacMatrix F y₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  obtain ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, hJac⟩ :=
    inverseFunctionTheorem_det hU hy₀ hF hdet
  refine ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, fun x hx => ?_⟩
  obtain ⟨hd, hi⟩ := hJac x hx
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd), hi⟩

/-- `LinearMap.det (fderiv ℝ F y₀).toLinearMap ≠ 0` variant of
`Catlin.Cited.inverseFunctionTheorem`. -/
theorem inverseFunctionTheorem_linearMap_det {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hdet : LinearMap.det (fderiv ℝ F y₀).toLinearMap ≠ 0) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ F y₀ ∈ V₀ ∧ V₀ = F '' U₀ ∧
      Set.BijOn F U₀ V₀ ∧
      ContDiffOn ℝ ∞ F U₀ ∧ ContDiffOn ℝ ∞ G V₀ ∧
      Set.MapsTo F U₀ V₀ ∧ Set.MapsTo G V₀ U₀ ∧
      (∀ x ∈ U₀, G (F x) = x) ∧ (∀ y ∈ V₀, F (G y) = y) ∧
      (∀ y ∈ V₀, G y = Function.invFunOn F U₀ y) ∧
      (∀ x ∈ U₀, LinearMap.det (fderiv ℝ F x).toLinearMap ≠ 0) := by
  have hDF : Function.Bijective (fderiv ℝ F y₀) :=
    (inverseFunctionTheorem_bijective_iff_linearMap_det_ne_zero F y₀).mpr hdet
  obtain ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, hOnU₀⟩ :=
    inverseFunctionTheorem hU hy₀ hF hDF
  exact ⟨U₀, V₀, G, hU₀, hy₀U₀, hU₀U, hV₀, hFy₀V₀, hV₀eq, hBijOn,
    hFU₀, hGV₀, hMF, hMG, hL, hR, hG_invFun, fun x hx =>
      (inverseFunctionTheorem_bijective_iff_linearMap_det_ne_zero F x).mp (hOnU₀ x hx).1⟩

/-- Germ (`SmoothNear`) variant of `inverseFunctionTheorem_finDim`. -/
theorem inverseFunctionTheorem_smoothNear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {z₀ : E}
    (hNear : SmoothNear Φ z₀) (hBij : Function.Bijective (fderiv ℝ Φ z₀)) :
    ∃ (W : Set E) (W' : Set F) (Ψ : F → E),
      IsOpen W ∧ z₀ ∈ W ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) := by
  obtain ⟨U, hU, hz₀, hΦ⟩ := hNear
  obtain ⟨W, W', Ψ, hW, hz₀W, _, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, _, _⟩ :=
    inverseFunctionTheorem_finDim hU hz₀ hΦ hBij
  exact ⟨W, W', Ψ, hW, hz₀W, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun⟩

/-! ### Boundary-chart straightening and precompact-ball helpers (`pde:lem:chart-exists`) -/

section BoundaryChartHelpers

/-- In any finite-dimensional real normed space `E`, every open neighbourhood `W` of `z₀` contains
an open ball `V = Metric.ball z₀ δ` (`δ > 0`) whose closure is compact and satisfies
`closure V ⊆ W` (discharging the choice of `V` in Step 6 of `pde:lem:chart-exists`). -/
theorem inverseFunctionTheorem_exists_precompact_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} {z₀ : E} (hW : IsOpen W) (hz₀ : z₀ ∈ W) :
    ∃ δ > 0, IsOpen (Metric.ball z₀ δ) ∧ z₀ ∈ Metric.ball z₀ δ ∧
      IsCompact (closure (Metric.ball z₀ δ)) ∧ closure (Metric.ball z₀ δ) ⊆ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  refine ⟨ε / 2, half_pos hε, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε), ?_, ?_⟩
  · exact (isCompact_closedBall z₀ (ε / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)

/-- Covector basis completion (Step 5 of `pde:lem:chart-exists`): for any finite-dimensional real
normed space `E`, `d : ℕ` with `d + 1 = Module.finrank ℝ E`, and nonzero continuous real linear
functional `α : E →L[ℝ] ℝ` (`α ≠ 0`), there exist `d` continuous real linear functionals
`ℓ : Fin d → (E →L[ℝ] ℝ)` such that `z ↦ (WithLp.toLp 2 (fun i => ℓ i z), α z)` is a bijective
continuous linear map `E →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem inverseFunctionTheorem_exists_covector_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : d + 1 = Module.finrank ℝ E)
    {α : E →L[ℝ] ℝ} (hα : α ≠ 0) :
    ∃ ℓ : Fin d → (E →L[ℝ] ℝ),
      Function.Bijective
        ((covectorTupleCLM ℓ).prod α : E →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) := by
  have hlin1 : LinearIndependent ℝ (fun _ : Fin 1 => α) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
    rcases smul_eq_zero.mp hc with hc0 | hα0
    · exact hc0
    · exact False.elim (hα hα0)
  obtain ⟨_, hker_dim_1⟩ := finrank_ker_covectors_add hlin1
  let K : Submodule ℝ E := LinearMap.ker α.toLinearMap
  have hK_eq : (⨅ _ : Fin 1, LinearMap.ker α.toLinearMap : Submodule ℝ E) = K := by
    ext v
    simp [K]
  rw [hK_eq] at hker_dim_1
  have hK_dim : Module.finrank ℝ K = d := by omega
  have hK_euc : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hK_dim, finrank_euclideanSpace_fin]
  let eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin d)) hK_euc).toContinuousLinearEquiv
  obtain ⟨C, hKC⟩ := K.exists_isCompl
  let π_lin : E →ₗ[ℝ] K :=
    (LinearMap.fst ℝ K C).comp (Submodule.prodEquivOfIsCompl K C hKC).symm.toLinearMap
  have hπ : ∀ u : K, π_lin u = u := by
    intro u
    have hprod : Submodule.prodEquivOfIsCompl K C hKC (u, 0) = (u : E) := by
      change (K.subtype.coprod C.subtype) (u, 0) = (u : E)
      simp
    calc π_lin (u : E)
        = ((Submodule.prodEquivOfIsCompl K C hKC).symm
            (Submodule.prodEquivOfIsCompl K C hKC (u, 0))).1 := by
          rw [hprod]; rfl
      _ = u := by simp
  let π : E →L[ℝ] K := π_lin.toContinuousLinearMap
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin d) := eK.toContinuousLinearMap.comp π
  let ℓ : Fin d → (E →L[ℝ] ℝ) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp P
  have hcov : covectorTupleCLM ℓ = P := by
    ext v i
    rfl
  refine ⟨ℓ, ?_⟩
  rw [hcov]
  have hInj : Function.Injective ((P.prod α).toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : P v = 0 ∧ α v = 0 := Prod.ext_iff.mp hv
    have hvK : v ∈ K := hv'.2
    have heK0 : eK ⟨v, hvK⟩ = 0 := by
      have hPv : P v = eK ⟨v, hvK⟩ := by
        change eK (π_lin v) = eK ⟨v, hvK⟩
        rw [hπ ⟨v, hvK⟩]
      rw [← hPv, hv'.1]
    exact congrArg Subtype.val (eK.injective (heK0.trans (map_zero eK).symm))
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  exact ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hInj⟩

/-- Boundary-chart diffeomorphism construction into `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ`
(Steps 5–6 of `pde:lem:chart-exists`): given `0 < n`, an open neighbourhood `B ⊆ Cn n` of `z₀`, and
`r : Cn n → ℝ` smooth on `B` with `fderiv ℝ r z₀ ≠ 0`, there exist linear forms
`ℓ : Fin (2 * n - 1) → (Cn n →L[ℝ] ℝ)`, open sets `W ⊆ B` (`z₀ ∈ W`), `V` (`z₀ ∈ V`,
`IsCompact (closure V)`, `closure V ⊆ W`), and `W' = Φ '' W`, and a smooth inverse `Ψ` such that
`Φ z := (WithLp.toLp 2 (fun i => ℓ i z), r z)` restricts on `W` to a `C^∞` diffeomorphism onto `W'`
with second component `r`. -/
theorem inverseFunctionTheorem_boundary_chart_prod {n : ℕ} (hn : 0 < n)
    {B : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hB : IsOpen B) (hz₀ : z₀ ∈ B) (hr : ContDiffOn ℝ ∞ r B)
    (hdr : fderiv ℝ r z₀ ≠ 0) :
    ∃ (ℓ : Fin (2 * n - 1) → (Cn n →L[ℝ] ℝ))
      (W V : Set (Cn n))
      (W' : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ))
      (Ψ : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ → Cn n),
      let Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ :=
        fun z => (WithLp.toLp 2 (fun i => ℓ i z), r z)
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen V ∧ z₀ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ W ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ z ∈ W, Ψ (Φ z) = z) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) ∧
      (∀ z : Cn n, (Φ z).2 = r z) ∧
      Φ '' {z ∈ W | r z < 0} = {y ∈ W' | y.2 < 0} ∧
      Φ '' {z ∈ W | r z = 0} = {y ∈ W' | y.2 = 0} ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ Φ z)) := by
  have hdim : (2 * n - 1) + 1 = Module.finrank ℝ (Cn n) := by
    have hfr : Module.finrank ℝ (Cn n) = 2 * n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Cn n), Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
    omega
  obtain ⟨ℓ, hBijL⟩ := inverseFunctionTheorem_exists_covector_complement hdim hdr
  let L₁ : Cn n →L[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)) := covectorTupleCLM ℓ
  let Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ := fun z => (L₁ z, r z)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ B := L₁.contDiff.contDiffOn.prodMk hr
  have hr_diff : DifferentiableAt ℝ r z₀ :=
    (hr.contDiffAt (hB.mem_nhds hz₀)).differentiableAt (by simp)
  have hΦ_fderiv : HasFDerivAt Φ (L₁.prod (fderiv ℝ r z₀)) z₀ :=
    L₁.hasFDerivAt.prodMk hr_diff.hasFDerivAt
  have hBij_z₀ : Function.Bijective (fderiv ℝ Φ z₀) := by
    rwa [hΦ_fderiv.fderiv]
  obtain ⟨W, W', Ψ, hW, hz₀W, hWB, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, hOnW, _⟩ :=
    inverseFunctionTheorem_finDim hB hz₀ hΦ_smooth hBij_z₀
  obtain ⟨δ, _, hV_open, hz₀V, hV_comp, hV_sub⟩ :=
    inverseFunctionTheorem_exists_precompact_ball hW hz₀W
  have hSubNeg : Φ '' {z ∈ W | r z < 0} = {y ∈ W' | y.2 < 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzW, hrz⟩, rfl⟩
      exact ⟨hMΦ hzW, hrz⟩
    · rintro ⟨hyW', hy2⟩
      refine ⟨Ψ y, ⟨hMΨ hyW', ?_⟩, hR y hyW'⟩
      have h2 := congrArg Prod.snd (hR y hyW')
      simpa using h2.trans_lt hy2
  have hSubZero : Φ '' {z ∈ W | r z = 0} = {y ∈ W' | y.2 = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzW, hrz⟩, rfl⟩
      exact ⟨hMΦ hzW, hrz⟩
    · rintro ⟨hyW', hy2⟩
      refine ⟨Ψ y, ⟨hMΨ hyW', ?_⟩, hR y hyW'⟩
      have h2 := congrArg Prod.snd (hR y hyW')
      simpa using h2.trans hy2
  exact ⟨ℓ, W, Metric.ball z₀ δ, W', Ψ, hW, hz₀W, hWB,
    hV_open, hz₀V, hV_comp, hV_sub, hW', hΦz₀W', hW'eq, hBijOn,
    hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun, fun _ => rfl, hSubNeg, hSubZero,
    fun z hz => (hOnW z hz).1⟩

/-- Boundary-chart diffeomorphism construction into `EuclideanSpace ℝ (Fin (2 * n))` (Steps 5–6 of
`pde:lem:chart-exists`): same hypotheses as `inverseFunctionTheorem_boundary_chart_prod`, producing
`Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n))` whose first `2 * n - 1` components are real linear forms
`ℓ i z` and whose last component `⟨2 * n - 1, _⟩` is `r z`. -/
theorem inverseFunctionTheorem_boundary_chart_euclidean {n : ℕ} (hn : 0 < n)
    {B : Set (Cn n)} {z₀ : Cn n} {r : Cn n → ℝ}
    (hB : IsOpen B) (hz₀ : z₀ ∈ B) (hr : ContDiffOn ℝ ∞ r B)
    (hdr : fderiv ℝ r z₀ ≠ 0) :
    ∃ (ℓ : Fin (2 * n - 1) → (Cn n →L[ℝ] ℝ))
      (W V : Set (Cn n))
      (W' : Set (EuclideanSpace ℝ (Fin (2 * n))))
      (Ψ : EuclideanSpace ℝ (Fin (2 * n)) → Cn n),
      let Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n)) := fun z =>
        WithLp.toLp 2 fun j : Fin (2 * n) =>
          if hj : j.val < 2 * n - 1 then ℓ ⟨j.val, hj⟩ z else r z
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen V ∧ z₀ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ W ∧
      IsOpen W' ∧ Φ z₀ ∈ W' ∧ W' = Φ '' W ∧
      Set.BijOn Φ W W' ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ z ∈ W, Ψ (Φ z) = z) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      (∀ y ∈ W', Ψ y = Function.invFunOn Φ W y) ∧
      (∀ z : Cn n, Φ z ⟨2 * n - 1, by omega⟩ = r z) ∧
      Φ '' {z ∈ W | r z < 0} = {y ∈ W' | y ⟨2 * n - 1, by omega⟩ < 0} ∧
      Φ '' {z ∈ W | r z = 0} = {y ∈ W' | y ⟨2 * n - 1, by omega⟩ = 0} ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ Φ z)) := by
  obtain ⟨ℓ, W, V, W₀', Ψ₀, hW, hz₀W, hWB, hV_open, hz₀V, hV_comp, hV_sub,
    hW₀', _, _, _, hΦ₀W, hΨ₀W₀', hMΦ₀, hMΨ₀, hL₀, hR₀, _,
    _, _, _, hBijΦ₀⟩ :=
    inverseFunctionTheorem_boundary_chart_prod hn hB hz₀ hr hdr
  let joinLin :
      (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    { toFun := fun p => WithLp.toLp 2 fun j : Fin (2 * n) =>
        if hj : j.val < 2 * n - 1 then p.1 ⟨j.val, hj⟩ else p.2
      map_add' := fun p q => by
        ext j
        by_cases hj : j.val < 2 * n - 1 <;> simp [hj]
      map_smul' := fun c p => by
        ext j
        by_cases hj : j.val < 2 * n - 1 <;> simp [hj] }
  let splitLin :
      EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ) :=
    { toFun := fun y =>
        (WithLp.toLp 2 fun i : Fin (2 * n - 1) => y ⟨i.val, by omega⟩,
         y ⟨2 * n - 1, by omega⟩)
      map_add' := fun y₁ y₂ => by ext i <;> simp
      map_smul' := fun c y => by ext i <;> simp }
  have hsplit_join : ∀ p, splitLin (joinLin p) = p := by
    intro p
    ext i <;> simp [splitLin, joinLin]
  have hjoin_split : ∀ y, joinLin (splitLin y) = y := by
    intro y
    ext j
    by_cases hj : j.val < 2 * n - 1
    · simp [joinLin, splitLin, hj]
    · have hj_eq : j = ⟨2 * n - 1, by omega⟩ := by
        apply Fin.ext
        have hj_lt : j.val < 2 * n := j.isLt
        change j.val = 2 * n - 1
        omega
      rw [hj_eq]
      simp [joinLin, splitLin]
  let e : (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    (LinearEquiv.mk joinLin splitLin hsplit_join hjoin_split).toContinuousLinearEquiv
  let Φ₀ : Cn n → EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ :=
    fun z => (WithLp.toLp 2 (fun i => ℓ i z), r z)
  let Φ : Cn n → EuclideanSpace ℝ (Fin (2 * n)) := fun z =>
    WithLp.toLp 2 fun j : Fin (2 * n) =>
      if hj : j.val < 2 * n - 1 then ℓ ⟨j.val, hj⟩ z else r z
  have hΦ_eq : Φ = fun z => e (Φ₀ z) := by
    funext z
    rfl
  let W' : Set (EuclideanSpace ℝ (Fin (2 * n))) := e.symm ⁻¹' W₀'
  have hW'_open : IsOpen W' := hW₀'.preimage e.symm.continuous
  let Ψ : EuclideanSpace ℝ (Fin (2 * n)) → Cn n := fun y => Ψ₀ (e.symm y)
  have hΦW : ContDiffOn ℝ ∞ Φ W := by
    rw [hΦ_eq]
    exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hΦ₀W
  have hΨW' : ContDiffOn ℝ ∞ Ψ W' :=
    hΨ₀W₀'.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hy => hy
  have hMΦ : Set.MapsTo Φ W W' := by
    intro z hz
    change e.symm (Φ z) ∈ W₀'
    rw [hΦ_eq, e.symm_apply_apply]
    exact hMΦ₀ hz
  have hMΨ : Set.MapsTo Ψ W' W := fun y hy => hMΨ₀ hy
  have hL : ∀ z ∈ W, Ψ (Φ z) = z := by
    intro z hz
    change Ψ₀ (e.symm (Φ z)) = z
    rw [hΦ_eq, e.symm_apply_apply]
    exact hL₀ z hz
  have hR : ∀ y ∈ W', Φ (Ψ y) = y := by
    intro y hy
    rw [hΦ_eq]
    change e (Φ₀ (Ψ₀ (e.symm y))) = y
    have h0 : Φ₀ (Ψ₀ (e.symm y)) = e.symm y := hR₀ (e.symm y) hy
    rw [h0, e.apply_symm_apply]
  have hW'eq : W' = Φ '' W := by
    ext y
    constructor
    · intro hy
      exact ⟨Ψ y, hMΨ hy, hR y hy⟩
    · rintro ⟨z, hz, rfl⟩
      exact hMΦ hz
  have hBijOn : Set.BijOn Φ W W' := Set.InvOn.bijOn ⟨hL, hR⟩ hMΦ hMΨ
  have hLeftInvFun : ∀ z ∈ W, Function.invFunOn Φ W (Φ z) = z :=
    fun z hz => hBijOn.injOn.bijOn_image.invOn_invFunOn.1 hz
  have hΨ_invFun : ∀ y ∈ W', Ψ y = Function.invFunOn Φ W y := by
    intro y hy
    rw [hW'eq] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [hL z hz, hLeftInvFun z hz]
  have hLast : ∀ z : Cn n, Φ z ⟨2 * n - 1, by omega⟩ = r z := by
    intro z
    simp [Φ]
  have hSubNeg : Φ '' {z ∈ W | r z < 0} = {y ∈ W' | y ⟨2 * n - 1, by omega⟩ < 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzW, hrz⟩, rfl⟩
      exact ⟨hMΦ hzW, by simpa only [hLast z] using hrz⟩
    · rintro ⟨hyW', hyLast⟩
      refine ⟨Ψ y, ⟨hMΨ hyW', ?_⟩, hR y hyW'⟩
      rw [← hLast (Ψ y), hR y hyW']
      exact hyLast
  have hSubZero : Φ '' {z ∈ W | r z = 0} = {y ∈ W' | y ⟨2 * n - 1, by omega⟩ = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzW, hrz⟩, rfl⟩
      exact ⟨hMΦ hzW, by simpa only [hLast z] using hrz⟩
    · rintro ⟨hyW', hyLast⟩
      refine ⟨Ψ y, ⟨hMΨ hyW', ?_⟩, hR y hyW'⟩
      rw [← hLast (Ψ y), hR y hyW']
      exact hyLast
  have hBijΦ : ∀ z ∈ W, Function.Bijective (fderiv ℝ Φ z) := by
    intro z hz
    have hDiff₀ : DifferentiableAt ℝ Φ₀ z :=
      (hΦ₀W.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have hComp : HasFDerivAt Φ (e.toContinuousLinearMap.comp (fderiv ℝ Φ₀ z)) z := by
      rw [hΦ_eq]
      exact e.toContinuousLinearMap.hasFDerivAt.comp z hDiff₀.hasFDerivAt
    rw [hComp.fderiv]
    exact e.bijective.comp (hBijΦ₀ z hz)
  exact ⟨ℓ, W, V, W', Ψ, hW, hz₀W, hWB, hV_open, hz₀V, hV_comp, hV_sub,
    hW'_open, hMΦ hz₀W, hW'eq, hBijOn, hΦW, hΨW', hMΦ, hMΨ, hL, hR, hΨ_invFun,
    hLast, hSubNeg, hSubZero, hBijΦ⟩

end BoundaryChartHelpers

end Catlin.Cited

import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Cited.W9Ift

Foundational result `found:W9-ift` (Chapter W9, Inverse function theorems):
* **(a) (`C^∞`)** If `U ⊆ ℝ^N` is open, `f ∈ C^∞(U; ℝ^N)` and `Df(x₀)` is invertible at `x₀ ∈ U`,
  then `f` restricts to a `C^∞` diffeomorphism from an open neighbourhood `U₀ ⊆ U` of `x₀` onto an
  open neighbourhood `V₀ = f '' U₀` of `f(x₀)`.
* **(b) (holomorphic)** If `U ⊆ ℂ^q` is open, `f : U → ℂ^q` is holomorphic and `Df(y₀)` is
  invertible at `y₀ ∈ U`, then there are open sets `U₀ ⊆ U` (`y₀ ∈ U₀`) and `V₀` (`f(y₀) ∈ V₀`)
  such that `f : U₀ → V₀` is bijective with holomorphic inverse.

Proved from Mathlib (`ContDiffAt.toOpenPartialHomeomorph` and `OpenPartialHomeomorph.contDiffAt_symm`
over `ℝ` and `ℂ`) via `Catlin.Standard.Holomorphic.InverseFunction`. Also provides real Jacobian
matrix / determinant bridges, general finite-dimensional and Banach global-on-injective `C^∞`
diffeomorphism theorems, Neumann-series perturbation invertibility and inverse operator-norm bounds,
and holomorphy / derivative bounds for continuous right inverses used by `c83:aux:W9-slice-diffeo`,
`c83:aux:W9-normal-coords`, and `c83:aux:W9-straightening`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-! ### Real linear equivalences and standard-basis Jacobian matrices on `ℝ^N` -/

section RealLinearAndJacobian

/-- Package a bijective continuous `ℝ`-linear map between finite-dimensional real normed spaces as
a continuous linear equivalence `E ≃L[ℝ] F`. -/
noncomputable def realClmOfBij {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Function.Bijective A) :
    E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv

@[simp] theorem realClmOfBij_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Function.Bijective A) :
    (realClmOfBij h : E →L[ℝ] F) = A := by
  ext v
  rfl

@[simp] theorem realClmOfBij_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Function.Bijective A) (v : E) :
    realClmOfBij h v = A v := rfl

/-- Package an injective continuous `ℝ`-linear map between finite-dimensional real normed spaces of
equal `finrank` as a continuous linear equivalence `E ≃L[ℝ] F`. -/
noncomputable def realClmOfInj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (hInj : Function.Injective A)
    (hrank : Module.finrank ℝ E = Module.finrank ℝ F) :
    E ≃L[ℝ] F :=
  (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hInj hrank).toContinuousLinearEquiv

@[simp] theorem realClmOfInj_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (hInj : Function.Injective A)
    (hrank : Module.finrank ℝ E = Module.finrank ℝ F) :
    (realClmOfInj hInj hrank : E →L[ℝ] F) = A := by
  ext v
  rfl

/-- Total pointwise inverse of a continuous `ℝ`-linear endomorphism of `EuclideanSpace ℝ (Fin N)`:
the inverse continuous linear map when `A` is bijective, and `0` otherwise. -/
noncomputable def realClmInv {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  open Classical in
  if h : Function.Bijective A then
    (realClmOfBij h).symm.toContinuousLinearMap
  else 0

theorem apply_realClmInv {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (h : Function.Bijective A) (v : EuclideanSpace ℝ (Fin N)) :
    A (realClmInv A v) = v := by
  unfold realClmInv
  split_ifs
  exact (LinearEquiv.ofBijective A.toLinearMap h).apply_symm_apply v

theorem realClmInv_apply {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (h : Function.Bijective A) (v : EuclideanSpace ℝ (Fin N)) :
    realClmInv A (A v) = v := by
  unfold realClmInv
  split_ifs
  exact (LinearEquiv.ofBijective A.toLinearMap h).symm_apply_apply v

theorem realClmOfBij_symm_coe {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (h : Function.Bijective A) :
    ((realClmOfBij h).symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      realClmInv A := by
  simp only [realClmInv, h, ↓reduceDIte]

theorem realClmInv_eq_of_comp_eq_id {N : ℕ}
    {A B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hAB : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    Function.Bijective A ∧ realClmInv A = B := by
  have hbij : Function.Bijective A := by
    refine ⟨fun u v huv => ?_, fun y => ⟨B y, ?_⟩⟩
    · have := congrArg B huv
      simpa [← ContinuousLinearMap.comp_apply, hBA] using this
    · have := ContinuousLinearMap.ext_iff.mp hAB y
      simpa using this
  refine ⟨hbij, ContinuousLinearMap.ext fun y => ?_⟩
  have hy : (B.comp A) (realClmInv A y) = B y := congrArg B (apply_realClmInv hbij y)
  simpa [hBA] using hy

/-- Standard-basis `N × M` real matrix of a continuous `ℝ`-linear map
`A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)`. -/
noncomputable def realClmMatrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j => A (EuclideanSpace.single j (1 : ℝ)) i

@[simp] theorem realClmMatrix_apply {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) (i : Fin N) (j : Fin M) :
    realClmMatrix A i j = A (EuclideanSpace.single j (1 : ℝ)) i := rfl

/-- Continuous `ℝ`-linear map `EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)` associated
to an `N × M` real matrix `A`. -/
noncomputable def realMatrixToCLM {M N : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' A).comp (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp] theorem realMatrixToCLM_apply {M N : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    realMatrixToCLM A v i = ∑ j : Fin M, A i j * v j := by
  simp [realMatrixToCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private theorem euclidean_eq_sum_smul_single {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    v = ∑ j : Fin M, v j • EuclideanSpace.single j (1 : ℝ) := by
  apply (WithLp.equiv 2 (Fin M → ℝ)).injective
  funext i
  have hproj : (∑ j : Fin M, v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i =
      ∑ j : Fin M, (v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i :=
    map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) _ _
  change v i = (∑ j : Fin M, v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin M))) i
  rw [hproj]
  simp [EuclideanSpace.single]

theorem realClm_apply_eq_sum_realClmMatrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    A v i = ∑ j : Fin M, realClmMatrix A i j * v j := by
  have hv : A v = ∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [euclidean_eq_sum_smul_single v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul A (v j) _
  have hi : A v i = (∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ))) i :=
    congrArg (fun u : EuclideanSpace ℝ (Fin N) => u i) hv
  rw [hi]
  have hproj : (∑ j : Fin M, v j • A (EuclideanSpace.single j (1 : ℝ))) i =
      ∑ j : Fin M, (v j • A (EuclideanSpace.single j (1 : ℝ))) i :=
    map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) _ _
  rw [hproj]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v j * A (EuclideanSpace.single j (1 : ℝ)) i = realClmMatrix A i j * v j
  rw [realClmMatrix_apply, mul_comm]

@[simp] theorem realClmMatrix_realMatrixToCLM {M N : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    realClmMatrix (realMatrixToCLM A) = A := by
  ext i j
  simp [realClmMatrix, EuclideanSpace.single]

@[simp] theorem realMatrixToCLM_realClmMatrix {M N : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    realMatrixToCLM (realClmMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro v
  apply (WithLp.equiv 2 (Fin N → ℝ)).injective
  funext i
  change realMatrixToCLM (realClmMatrix A) v i = A v i
  rw [realMatrixToCLM_apply, realClm_apply_eq_sum_realClmMatrix]

@[simp] theorem realClmMatrix_id (N : ℕ) :
    realClmMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
      (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp [realClmMatrix, EuclideanSpace.single, Matrix.one_apply]

theorem realClmMatrix_comp {L M N : ℕ}
    (B : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    realClmMatrix (B.comp A) = realClmMatrix B * realClmMatrix A := by
  ext i k
  simp only [realClmMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  exact realClm_apply_eq_sum_realClmMatrix B (A (EuclideanSpace.single k (1 : ℝ))) i

theorem linearMap_det_eq_realClmMatrix_det {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    LinearMap.det A.toLinearMap = (realClmMatrix A).det := by
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  have hconj :
      ((e : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ A.toLinearMap ∘ₗ
          (e.symm : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))) =
        Matrix.toLin' (realClmMatrix A) := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    exact realClm_apply_eq_sum_realClmMatrix A (e.symm v) i
  rw [← LinearMap.det_conj A.toLinearMap e, hconj, LinearMap.det_toLin']

theorem bijective_iff_realClmMatrix_det_ne_zero {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Function.Bijective A ↔ (realClmMatrix A).det ≠ 0 := by
  constructor
  · intro hBij
    have hcomp : A.comp (realClmInv A) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      apply ContinuousLinearMap.ext
      intro v
      exact apply_realClmInv hBij v
    have hmul : realClmMatrix A * realClmMatrix (realClmInv A) = 1 := by
      rw [← realClmMatrix_comp, hcomp, realClmMatrix_id]
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  · intro hdet
    have hdetU : IsUnit (realClmMatrix A).det := isUnit_iff_ne_zero.mpr hdet
    let B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      realMatrixToCLM (realClmMatrix A)⁻¹
    have hBA : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      apply Function.Injective.eq_iff (f := realClmMatrix)
        (fun X Y hXY => by rw [← realMatrixToCLM_realClmMatrix X, hXY, realMatrixToCLM_realClmMatrix]) |>.mp
      rw [realClmMatrix_comp, realClmMatrix_realMatrixToCLM, Matrix.nonsing_inv_mul _ hdetU,
        realClmMatrix_id]
    have hAB : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      apply Function.Injective.eq_iff (f := realClmMatrix)
        (fun X Y hXY => by rw [← realMatrixToCLM_realClmMatrix X, hXY, realMatrixToCLM_realClmMatrix]) |>.mp
      rw [realClmMatrix_comp, realClmMatrix_realMatrixToCLM, Matrix.mul_nonsing_inv _ hdetU,
        realClmMatrix_id]
    exact (realClmInv_eq_of_comp_eq_id hBA hAB).1

theorem realClmMatrix_realClmInv {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (h : Function.Bijective A) :
    realClmMatrix (realClmInv A) = (realClmMatrix A)⁻¹ := by
  have hdetU : IsUnit (realClmMatrix A).det :=
    isUnit_iff_ne_zero.mpr ((bijective_iff_realClmMatrix_det_ne_zero A).mp h)
  have hcomp : (realClmInv A).comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact realClmInv_apply h v
  have hmul : realClmMatrix (realClmInv A) * realClmMatrix A = 1 := by
    rw [← realClmMatrix_comp, hcomp, realClmMatrix_id]
  calc realClmMatrix (realClmInv A)
      = realClmMatrix (realClmInv A) * (realClmMatrix A * (realClmMatrix A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetU, mul_one]
    _ = (realClmMatrix (realClmInv A) * realClmMatrix A) * (realClmMatrix A)⁻¹ :=
          (mul_assoc _ _ _).symm
    _ = (realClmMatrix A)⁻¹ := by rw [hmul, one_mul]

/-- The `N × M` real Jacobian matrix `(∂f_i / ∂x_j)(x₀)` (row `i`, column `j`) of a map
`f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)` at `x₀`. -/
noncomputable def realJacMatrix {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin N) (Fin M) ℝ :=
  realClmMatrix (fderiv ℝ f x₀)

@[simp] theorem realJacMatrix_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin M)) (i : Fin N) (j : Fin M) :
    realJacMatrix f x₀ i j = fderiv ℝ f x₀ (EuclideanSpace.single j (1 : ℝ)) i := rfl

theorem linearMap_det_fderiv_real_eq_realJacMatrix_det {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    LinearMap.det (fderiv ℝ f x₀).toLinearMap = (realJacMatrix f x₀).det :=
  linearMap_det_eq_realClmMatrix_det (fderiv ℝ f x₀)

theorem bijective_fderiv_real_iff_det_ne_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ f x₀) ↔ (realJacMatrix f x₀).det ≠ 0 :=
  bijective_iff_realClmMatrix_det_ne_zero (fderiv ℝ f x₀)

theorem bijective_fderiv_real_iff_linearMap_det_ne_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ f x₀) ↔ LinearMap.det (fderiv ℝ f x₀).toLinearMap ≠ 0 := by
  rw [bijective_fderiv_real_iff_det_ne_zero, linearMap_det_fderiv_real_eq_realJacMatrix_det]

theorem bijective_fderiv_real_iff_isUnit_realJacMatrix {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    Function.Bijective (fderiv ℝ f x₀) ↔ IsUnit (realJacMatrix f x₀) := by
  rw [bijective_fderiv_real_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem fderiv_inv_of_real_inv {N : ℕ} {U₀ V₀ : Set (EuclideanSpace ℝ (Fin N))}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    {f g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : DifferentiableOn ℝ f U₀) (hg : DifferentiableOn ℝ g V₀)
    (hMaps : Set.MapsTo f U₀ V₀)
    (hLeft : ∀ x ∈ U₀, g (f x) = x) (hRight : ∀ y ∈ V₀, f (g y) = y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U₀) :
    Function.Bijective (fderiv ℝ f x) ∧
      fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x) ∧
      realJacMatrix g (f x) = (realJacMatrix f x)⁻¹ := by
  have hfx : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiableAt (hU₀.mem_nhds hx)).hasFDerivAt
  have hgy : HasFDerivAt g (fderiv ℝ g (f x)) (f x) :=
    (hg.differentiableAt (hV₀.mem_nhds (hMaps hx))).hasFDerivAt
  have hevL : (g ∘ f) =ᶠ[nhds x] id := by
    filter_upwards [hU₀.mem_nhds hx] with z hz
    exact hLeft z hz
  have hevR : (f ∘ g) =ᶠ[nhds (f x)] id := by
    filter_upwards [hV₀.mem_nhds (hMaps hx)] with w hw
    exact hRight w hw
  have hBA : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    have h1 := (hgy.comp x hfx).congr_of_eventuallyEq hevL.symm
    exact h1.unique ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).hasFDerivAt)
  have hf_at_g : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
    rw [hLeft x hx]
    exact hfx
  have hAB : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    have h2 := (hf_at_g.comp (f x) hgy).congr_of_eventuallyEq hevR.symm
    exact h2.unique ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).hasFDerivAt)
  obtain ⟨hBij, hInv⟩ := realClmInv_eq_of_comp_eq_id hBA hAB
  refine ⟨hBij, hInv.symm, ?_⟩
  simp only [realJacMatrix, ← hInv, realClmMatrix_realClmInv hBij]

end RealLinearAndJacobian

/-! ### Foundational Leaf: Inverse Function Theorems -/

/-- [found:W9-ift] Inverse function theorems.
(a) (`C^∞`) If `U ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`) is open, `f ∈ C^∞(U; ℝ^N)` (`ContDiffOn ℝ ∞ f U`),
and `Df(x₀)` (`fderiv ℝ f x₀`) is invertible at `x₀ ∈ U`, then `f` restricts to a `C^∞`
diffeomorphism from an open neighbourhood `U₀ ⊆ U` of `x₀` onto an open neighbourhood
`V₀ = f '' U₀` of `f x₀`, witnessed by a `C^∞` two-sided inverse `g` with
`Dg(f x) = (Df(x))⁻¹` (`fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x)` and
`realJacMatrix g (f x) = (realJacMatrix f x)⁻¹`) on `U₀`.
(b) (holomorphic) If `U ⊆ ℂ^q` (`Cn q`) is open, `f : U → ℂ^q` is holomorphic
(`DifferentiableOn ℂ f U`), and `Df(y₀)` (`fderiv ℂ f y₀`) is invertible at `y₀ ∈ U`, then there
are open sets `U₀ ⊆ U` (`y₀ ∈ U₀`) and `V₀ = f '' U₀` (`f y₀ ∈ V₀`) such that `f : U₀ → V₀` is
bijective (`Set.BijOn f U₀ V₀`, `IsBiholomorphOn f U₀ V₀`) with holomorphic two-sided inverse `g`
satisfying `Dg(f y) = (Df(y))⁻¹` (`fderiv ℂ g (f y) = clmInv (fderiv ℂ f y)` and
`holJacMatrix g (f y) = (holJacMatrix f y)⁻¹`) on `U₀`.
References: Rudin, *Principles of Mathematical Analysis* (3rd ed.), Thm. 9.24; Gunning–Rossi,
*Analytic Functions of Several Complex Variables*, Ch. I. -/
theorem w9Ift :
    (∀ {N : ℕ} ⦃U : Set (EuclideanSpace ℝ (Fin N))⦄
      ⦃f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)⦄
      ⦃x₀ : EuclideanSpace ℝ (Fin N)⦄,
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U →
      Function.Bijective (fderiv ℝ f x₀) →
      ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
        (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧
        IsOpen V₀ ∧ f x₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
        Set.BijOn f U₀ V₀ ∧
        ContDiffOn ℝ ∞ f U₀ ∧ ContDiffOn ℝ ∞ g V₀ ∧
        Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
        (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
        (∀ x ∈ U₀, Function.Bijective (fderiv ℝ f x) ∧
          fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x) ∧
          realJacMatrix g (f x) = (realJacMatrix f x)⁻¹)) ∧
    (∀ {q : ℕ} ⦃U : Set (Cn q)⦄ ⦃f : Cn q → Cn q⦄ ⦃y₀ : Cn q⦄,
      IsOpen U → y₀ ∈ U → DifferentiableOn ℂ f U →
      Function.Bijective (fderiv ℂ f y₀) →
      ∃ (U₀ V₀ : Set (Cn q)) (g : Cn q → Cn q),
        IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
        IsOpen V₀ ∧ f y₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
        Set.BijOn f U₀ V₀ ∧
        IsBiholomorphOn f U₀ V₀ ∧
        DifferentiableOn ℂ g V₀ ∧
        Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
        (∀ y ∈ U₀, g (f y) = y) ∧ (∀ w ∈ V₀, f (g w) = w) ∧
        (∀ y ∈ U₀, Function.Bijective (fderiv ℂ f y) ∧
          fderiv ℂ g (f y) = clmInv (fderiv ℂ f y) ∧
          holJacMatrix g (f y) = (holJacMatrix f y)⁻¹)) := by
  refine ⟨?_, ?_⟩
  · intro N U f x₀ hU hx₀ hf hBij
    have hfx₀ : DifferentiableAt ℝ f x₀ :=
      (hf.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)
    let e₀ : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) := realClmOfBij hBij
    have he₀ : HasFDerivAt f (e₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) x₀ := by
      rw [realClmOfBij_coe]
      exact hfx₀.hasFDerivAt
    obtain ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hfU₀, hgV₀,
      hMf, hMg, hL, hR, _, _⟩ :=
      contDiffOn_inverse_function hU hx₀ hf he₀ (by simp)
    have hBijOn : Set.BijOn f U₀ V₀ := Set.InvOn.bijOn ⟨hL, hR⟩ hMf hMg
    refine ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hBijOn,
      hfU₀, hgV₀, hMf, hMg, hL, hR, fun x hx => ?_⟩
    exact fderiv_inv_of_real_inv hU₀ hV₀ (hfU₀.differentiableOn (by simp))
      (hgV₀.differentiableOn (by simp)) hMf hL hR hx
  · intro q U f y₀ hU hy₀ hf hBij
    obtain ⟨U₀, V₀, g, hU₀, hy₀U₀, hU₀U, hV₀, hfy₀V₀, hV₀eq, hBihol, _, hg,
      hMf, hMg, hL, hR, hInv⟩ :=
      holomorphic_inverse_function_of_bijective hU hy₀ hf hBij
    exact ⟨U₀, V₀, g, hU₀, hy₀U₀, hU₀U, hV₀, hfy₀V₀, hV₀eq, hBihol.bijOn,
      hBihol, hg, hMf, hMg, hL, hR,
      fun y hy => ⟨(hInv y hy).2.1, (hInv y hy).2.2.1, (hInv y hy).2.2.2⟩⟩

/-! ### Direct projections and determinant / matrix-unit variants of Parts (a) and (b) -/

/-- Part (a) of `Catlin.Cited.w9Ift`: local `C^∞` inverse function theorem on `ℝ^N`. -/
theorem w9Ift_a {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hBij : Function.Bijective (fderiv ℝ f x₀)) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f x₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      ContDiffOn ℝ ∞ f U₀ ∧ ContDiffOn ℝ ∞ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
      (∀ x ∈ U₀, Function.Bijective (fderiv ℝ f x) ∧
        fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x) ∧
        realJacMatrix g (f x) = (realJacMatrix f x)⁻¹) :=
  w9Ift.1 hU hx₀ hf hBij

/-- Variant of `w9Ift_a` assuming `(realJacMatrix f x₀).det ≠ 0`. -/
theorem w9Ift_a_det {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hdet : (realJacMatrix f x₀).det ≠ 0) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f x₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      ContDiffOn ℝ ∞ f U₀ ∧ ContDiffOn ℝ ∞ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
      (∀ x ∈ U₀, (realJacMatrix f x).det ≠ 0 ∧
        fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x) ∧
        realJacMatrix g (f x) = (realJacMatrix f x)⁻¹) := by
  obtain ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hBijOn, hfU₀, hgV₀,
    hMf, hMg, hL, hR, hInv⟩ :=
    w9Ift_a hU hx₀ hf ((bijective_fderiv_real_iff_det_ne_zero f x₀).mpr hdet)
  refine ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hBijOn, hfU₀, hgV₀,
    hMf, hMg, hL, hR, fun x hx => ?_⟩
  obtain ⟨hBx, hfd, hJM⟩ := hInv x hx
  exact ⟨(bijective_fderiv_real_iff_det_ne_zero f x).mp hBx, hfd, hJM⟩

/-- Variant of `w9Ift_a` assuming `LinearMap.det (fderiv ℝ f x₀).toLinearMap ≠ 0`. -/
theorem w9Ift_a_linearMap_det {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hdet : LinearMap.det (fderiv ℝ f x₀).toLinearMap ≠ 0) :
    ∃ (U₀ V₀ : Set (EuclideanSpace ℝ (Fin N)))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f x₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      ContDiffOn ℝ ∞ f U₀ ∧ ContDiffOn ℝ ∞ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
      (∀ x ∈ U₀, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 ∧
        fderiv ℝ g (f x) = realClmInv (fderiv ℝ f x) ∧
        realJacMatrix g (f x) = (realJacMatrix f x)⁻¹) := by
  rw [linearMap_det_fderiv_real_eq_realJacMatrix_det] at hdet
  obtain ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hBijOn, hfU₀, hgV₀,
    hMf, hMg, hL, hR, hInv⟩ := w9Ift_a_det hU hx₀ hf hdet
  refine ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hBijOn, hfU₀, hgV₀,
    hMf, hMg, hL, hR, fun x hx => ?_⟩
  obtain ⟨hdx, hfd, hJM⟩ := hInv x hx
  rw [← linearMap_det_fderiv_real_eq_realJacMatrix_det] at hdx
  exact ⟨hdx, hfd, hJM⟩

/-- Part (b) of `Catlin.Cited.w9Ift`: local holomorphic inverse function theorem on `ℂ^q`. -/
theorem w9Ift_b {q : ℕ} {U : Set (Cn q)} {f : Cn q → Cn q} {y₀ : Cn q}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hBij : Function.Bijective (fderiv ℂ f y₀)) :
    ∃ (U₀ V₀ : Set (Cn q)) (g : Cn q → Cn q),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f y₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      IsBiholomorphOn f U₀ V₀ ∧
      DifferentiableOn ℂ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ y ∈ U₀, g (f y) = y) ∧ (∀ w ∈ V₀, f (g w) = w) ∧
      (∀ y ∈ U₀, Function.Bijective (fderiv ℂ f y) ∧
        fderiv ℂ g (f y) = clmInv (fderiv ℂ f y) ∧
        holJacMatrix g (f y) = (holJacMatrix f y)⁻¹) :=
  w9Ift.2 hU hy₀ hf hBij

/-- Variant of `w9Ift_b` assuming `(holJacMatrix f y₀).det ≠ 0`. -/
theorem w9Ift_b_det {q : ℕ} {U : Set (Cn q)} {f : Cn q → Cn q} {y₀ : Cn q}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hdet : (holJacMatrix f y₀).det ≠ 0) :
    ∃ (U₀ V₀ : Set (Cn q)) (g : Cn q → Cn q),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f y₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      IsBiholomorphOn f U₀ V₀ ∧
      DifferentiableOn ℂ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ y ∈ U₀, g (f y) = y) ∧ (∀ w ∈ V₀, f (g w) = w) ∧
      (∀ y ∈ U₀, (holJacMatrix f y).det ≠ 0 ∧
        fderiv ℂ g (f y) = clmInv (fderiv ℂ f y) ∧
        holJacMatrix g (f y) = (holJacMatrix f y)⁻¹) := by
  have hfy₀ : DifferentiableAt ℂ f y₀ := hf.differentiableAt (hU.mem_nhds hy₀)
  obtain ⟨U₀, V₀, g, hU₀, hy₀U₀, hU₀U, hV₀, hfy₀V₀, hV₀eq, hBijOn, hBi, hg,
    hMf, hMg, hL, hR, hInv⟩ :=
    w9Ift_b hU hy₀ hf ((bijective_fderiv_complex_iff_det_ne_zero hfy₀).mpr hdet)
  refine ⟨U₀, V₀, g, hU₀, hy₀U₀, hU₀U, hV₀, hfy₀V₀, hV₀eq, hBijOn, hBi, hg,
    hMf, hMg, hL, hR, fun y hy => ?_⟩
  have hfy : DifferentiableAt ℂ f y := (hf.mono hU₀U).differentiableAt (hU₀.mem_nhds hy)
  obtain ⟨hBy, hfd, hJM⟩ := hInv y hy
  exact ⟨(bijective_fderiv_complex_iff_det_ne_zero hfy).mp hBy, hfd, hJM⟩

/-! ### General finite-dimensional and global-on-injective `C^∞` diffeomorphism corollaries -/

section GlobalRealDiffeomorph

/-- Local `C^∞` inverse function theorem between finite-dimensional real normed spaces `E, F`
(e.g. `Cn n` and `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` or `EuclideanSpace ℝ (Fin (2 * n))`). -/
theorem w9Ift_local_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {f : E → F} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hBij : Function.Bijective (fderiv ℝ f x₀)) :
    ∃ (U₀ : Set E) (V₀ : Set F) (g : F → E),
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f x₀ ∈ V₀ ∧ V₀ = f '' U₀ ∧
      Set.BijOn f U₀ V₀ ∧
      ContDiffOn ℝ ∞ f U₀ ∧ ContDiffOn ℝ ∞ g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
      (∀ x ∈ U₀, ∃ e : E ≃L[ℝ] F,
        HasFDerivAt f (e : E →L[ℝ] F) x ∧ HasFDerivAt g (e.symm : F →L[ℝ] E) (f x)) := by
  have hfx₀ : DifferentiableAt ℝ f x₀ :=
    (hf.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)
  let e₀ : E ≃L[ℝ] F := realClmOfBij hBij
  have he₀ : HasFDerivAt f (e₀ : E →L[ℝ] F) x₀ := by
    rw [realClmOfBij_coe]
    exact hfx₀.hasFDerivAt
  obtain ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq, hfU₀, hgV₀,
    hMf, hMg, hL, hR, _, hDeriv⟩ :=
    contDiffOn_inverse_function hU hx₀ hf he₀ (by simp)
  exact ⟨U₀, V₀, g, hU₀, hx₀U₀, hU₀U, hV₀, hfx₀V₀, hV₀eq,
    Set.InvOn.bijOn ⟨hL, hR⟩ hMf hMg, hfU₀, hgV₀, hMf, hMg, hL, hR, hDeriv⟩

/-- Global-on-injective `C^∞` diffeomorphism theorem between finite-dimensional real normed spaces
`E, F`: if `f` is smooth and injective on an open set `U ⊆ E` and `fderiv ℝ f x` is bijective at
every `x ∈ U`, then `f '' U` is open and `Function.invFunOn f U` is a `C^∞` two-sided inverse on
`f '' U`. -/
theorem w9Ift_injOn_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hInj : Set.InjOn f U)
    (hBij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) :
    IsOpen (f '' U) ∧
    Set.BijOn f U (f '' U) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn f U) (f '' U) ∧
    Set.MapsTo (Function.invFunOn f U) (f '' U) U ∧
    (∀ x ∈ U, Function.invFunOn f U (f x) = x) ∧
    (∀ y ∈ f '' U, f (Function.invFunOn f U y) = y) ∧
    (∀ x (hx : x ∈ U), HasFDerivAt (Function.invFunOn f U)
      ((realClmOfBij (hBij x hx)).symm : F →L[ℝ] E) (f x)) := by
  have hInv : ∀ x ∈ U, ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) x := by
    intro x hx
    have hfx : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    refine ⟨realClmOfBij (hBij x hx), ?_⟩
    rw [realClmOfBij_coe]
    exact hfx.hasFDerivAt
  obtain ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, hInvDeriv⟩ :=
    contDiffOn_injOn_inverse_function hU hf hInj hInv (by simp)
  refine ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, fun x hx => ?_⟩
  have hfx : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  refine hInvDeriv x hx (realClmOfBij (hBij x hx)) ?_
  rw [realClmOfBij_coe]
  exact hfx.hasFDerivAt

/-- Equal-dimension global-on-injective `C^∞` diffeomorphism theorem (suited for
`Ψ(z) = (x'(z), r(z))` in `c83:aux:W9-normal-coords`): when `Module.finrank ℝ E = Module.finrank ℝ F`,
injectivity of `fderiv ℝ f x` at each `x ∈ U` suffices. -/
theorem w9Ift_injOn_finrank_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hrank : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hInj : Set.InjOn f U)
    (hDerivInj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    IsOpen (f '' U) ∧
    Set.BijOn f U (f '' U) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn f U) (f '' U) ∧
    Set.MapsTo (Function.invFunOn f U) (f '' U) U ∧
    (∀ x ∈ U, Function.invFunOn f U (f x) = x) ∧
    (∀ y ∈ f '' U, f (Function.invFunOn f U y) = y) ∧
    (∀ x (hx : x ∈ U), HasFDerivAt (Function.invFunOn f U)
      ((realClmOfInj (hDerivInj x hx) hrank).symm : F →L[ℝ] E) (f x)) := by
  have hBij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x) := fun x hx =>
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f x).toLinearMap (hDerivInj x hx) hrank).bijective
  obtain ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, hInvDeriv⟩ :=
    w9Ift_injOn_real hU hf hInj hBij
  refine ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, fun x hx => ?_⟩
  have heq : ((realClmOfBij (hBij x hx)).symm : F →L[ℝ] E) =
      ((realClmOfInj (hDerivInj x hx) hrank).symm : F →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro y
    apply (hDerivInj x hx)
    change (realClmOfBij (hBij x hx)) ((realClmOfBij (hBij x hx)).symm y) =
      (realClmOfInj (hDerivInj x hx) hrank) ((realClmOfInj (hDerivInj x hx) hrank).symm y)
    simp
  rw [← heq]
  exact hInvDeriv x hx

/-- Global-on-injective `C^∞` diffeomorphism theorem on `EuclideanSpace ℝ (Fin N)` with explicit
`realClmInv`, `realJacMatrix`, and `LinearMap.det` formulas for `Function.invFunOn f U`. -/
theorem w9Ift_injOn_euclidean {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hInj : Set.InjOn f U)
    (hBij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) :
    IsOpen (f '' U) ∧
    Set.BijOn f U (f '' U) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn f U) (f '' U) ∧
    Set.MapsTo (Function.invFunOn f U) (f '' U) U ∧
    (∀ x ∈ U, Function.invFunOn f U (f x) = x) ∧
    (∀ y ∈ f '' U, f (Function.invFunOn f U y) = y) ∧
    (∀ x ∈ U, fderiv ℝ (Function.invFunOn f U) (f x) = realClmInv (fderiv ℝ f x) ∧
      realJacMatrix (Function.invFunOn f U) (f x) = (realJacMatrix f x)⁻¹ ∧
      LinearMap.det (fderiv ℝ (Function.invFunOn f U) (f x)).toLinearMap =
        (LinearMap.det (fderiv ℝ f x).toLinearMap)⁻¹) := by
  obtain ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, _⟩ :=
    w9Ift_injOn_real hU hf hInj hBij
  refine ⟨hImgOpen, hBijOn, hInvCD, hMapsInv, hLeft, hRight, fun x hx => ?_⟩
  obtain ⟨_, hfd, hJM⟩ := fderiv_inv_of_real_inv hU hImgOpen
    (hf.differentiableOn (by simp)) (hInvCD.differentiableOn (by simp))
    (Set.mapsTo_image f U) hLeft hRight hx
  refine ⟨hfd, hJM, ?_⟩
  rw [linearMap_det_fderiv_real_eq_realJacMatrix_det,
    linearMap_det_fderiv_real_eq_realJacMatrix_det, hJM, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- Open-subset restriction for a global-on-injective `C^∞` map (e.g. restricting `κ` from `B₃` to
`B₂` in `c83:aux:W9-slice-diffeo`): for any open `W ⊆ U`, `f '' W` is open, `Function.invFunOn f W`
is `C^∞` on `f '' W`, and `Function.invFunOn f W` agrees with `Function.invFunOn f U` on `f '' W`. -/
theorem w9Ift_injOn_open_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U W : Set E} {f : E → F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hInj : Set.InjOn f U)
    (hBij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x))
    (hW : IsOpen W) (hWU : W ⊆ U) :
    IsOpen (f '' W) ∧
    f '' W ⊆ f '' U ∧
    Set.BijOn f W (f '' W) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn f W) (f '' W) ∧
    Set.MapsTo (Function.invFunOn f W) (f '' W) W ∧
    (∀ x ∈ W, Function.invFunOn f W (f x) = x) ∧
    (∀ y ∈ f '' W, f (Function.invFunOn f W y) = y) ∧
    (∀ y ∈ f '' W, Function.invFunOn f W y = Function.invFunOn f U y) := by
  obtain ⟨_, _, _, _, hLeftU, _, _⟩ := w9Ift_injOn_real hU hf hInj hBij
  obtain ⟨hOpenW, hBijW, hInvCDW, hMapsW, hLeftW, hRightW, _⟩ :=
    w9Ift_injOn_real hW (hf.mono hWU) (hInj.mono hWU) (fun x hx => hBij x (hWU hx))
  refine ⟨hOpenW, Set.image_mono hWU, hBijW, hInvCDW, hMapsW, hLeftW, hRightW, ?_⟩
  rintro _ ⟨x, hxW, rfl⟩
  rw [hLeftW x hxW, hLeftU x (hWU hxW)]

end GlobalRealDiffeomorph

/-! ### Neumann-series invertibility and continuous right-inverse theorems -/

section NeumannAndRightInverse

/-- Neumann-series perturbation of a continuous linear equivalence `A₀ : E ≃L[𝕂] F` (`E` complete):
if `‖id - A₀.symm.comp B‖ ≤ θ` with `θ < 1`, then `B` extends to a continuous linear equivalence
`e : E ≃L[𝕂] F` with `(e : E →L[𝕂] F) = B` and `‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(A₀.symm : F →L[𝕂] E)‖`. -/
theorem cle_of_opNorm_id_sub_comp_le {𝕂 : Type*} [RCLike 𝕂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    (A₀ : E ≃L[𝕂] F) {B : E →L[𝕂] F} {θ : ℝ}
    (hθ_lt : θ < 1)
    (hB : ‖ContinuousLinearMap.id 𝕂 E - (A₀.symm : F →L[𝕂] E).comp B‖ ≤ θ) :
    ∃ e : E ≃L[𝕂] F,
      (e : E →L[𝕂] F) = B ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(A₀.symm : F →L[𝕂] E)‖ := by
  let T : E →L[𝕂] E := ContinuousLinearMap.id 𝕂 E - (A₀.symm : F →L[𝕂] E).comp B
  have hT_lt : ‖T‖ < 1 := hB.trans_lt hθ_lt
  let u : (E →L[𝕂] E)ˣ := Units.oneSub T hT_lt
  have hu_val : (u : E →L[𝕂] E) = (A₀.symm : F →L[𝕂] E).comp B := by
    change (1 : E →L[𝕂] E) - T = (A₀.symm : F →L[𝕂] E).comp B
    change ContinuousLinearMap.id 𝕂 E -
      (ContinuousLinearMap.id 𝕂 E - (A₀.symm : F →L[𝕂] E).comp B) = _
    exact sub_sub_cancel _ _
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hu_inv_norm : ‖(↑u⁻¹ : E →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1θ_pos.le) fun v => ?_
    let w : E := (↑u⁻¹ : E →L[𝕂] E) v
    have hw_eq : w - T w = v := by
      have hmul : ((u : E →L[𝕂] E).comp (↑u⁻¹ : E →L[𝕂] E)) v = v := by
        have h1 : (u : E →L[𝕂] E) * (↑u⁻¹ : E →L[𝕂] E) = 1 := u.mul_inv
        exact ContinuousLinearMap.ext_iff.mp h1 v
      change ((1 : E →L[𝕂] E) - T) w = v
      exact hmul
    have hv_add : w = v + T w := eq_add_of_sub_eq hw_eq
    have hTw : ‖T w‖ ≤ θ * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm T w).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg w))
    have htri : ‖w‖ ≤ ‖v‖ + θ * ‖w‖ := by
      calc ‖w‖ = ‖v + T w‖ := congrArg norm hv_add
        _ ≤ ‖v‖ + ‖T w‖ := norm_add_le v (T w)
        _ ≤ ‖v‖ + θ * ‖w‖ := add_le_add_right hTw ‖v‖
    have hsub : (1 - θ) * ‖w‖ ≤ ‖v‖ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀' h1θ_pos]
    exact hsub
  let eu : E ≃L[𝕂] E := ContinuousLinearEquiv.equivOfInverse'
    (u : E →L[𝕂] E) (↑u⁻¹ : E →L[𝕂] E) u.mul_inv u.inv_mul
  let e : E ≃L[𝕂] F := eu.trans A₀
  have he_coe : (e : E →L[𝕂] F) = B := by
    ext x
    change A₀ ((u : E →L[𝕂] E) x) = B x
    rw [hu_val]
    exact A₀.apply_symm_apply (B x)
  have he_symm_coe : (e.symm : F →L[𝕂] E) =
      (↑u⁻¹ : E →L[𝕂] E).comp (A₀.symm : F →L[𝕂] E) := by
    ext y
    rfl
  refine ⟨e, he_coe, ?_⟩
  rw [he_symm_coe]
  calc ‖(↑u⁻¹ : E →L[𝕂] E).comp (A₀.symm : F →L[𝕂] E)‖
      ≤ ‖(↑u⁻¹ : E →L[𝕂] E)‖ * ‖(A₀.symm : F →L[𝕂] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - θ)⁻¹ * ‖(A₀.symm : F →L[𝕂] E)‖ :=
        mul_le_mul_of_nonneg_right hu_inv_norm (norm_nonneg _)

/-- Half-inverse-norm perturbation criterion (matching Step 2 of `c83:aux:W9-slice-diffeo`):
if `‖B - A₀‖ ≤ (2 * ‖A₀.symm‖)⁻¹`, then `B` extends to `e : E ≃L[𝕂] F` with
`‖e.symm‖ ≤ 2 * ‖A₀.symm‖`. -/
theorem cle_of_opNorm_sub_le_half_inv {𝕂 : Type*} [RCLike 𝕂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    (A₀ : E ≃L[𝕂] F) {B : E →L[𝕂] F}
    (hB : ‖B - (A₀ : E →L[𝕂] F)‖ ≤ (2 * ‖(A₀.symm : F →L[𝕂] E)‖)⁻¹) :
    ∃ e : E ≃L[𝕂] F,
      (e : E →L[𝕂] F) = B ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ 2 * ‖(A₀.symm : F →L[𝕂] E)‖ := by
  have hid_sub : ContinuousLinearMap.id 𝕂 E - (A₀.symm : F →L[𝕂] E).comp B =
      -(A₀.symm : F →L[𝕂] E).comp (B - (A₀ : E →L[𝕂] F)) := by
    ext v
    simp [sub_eq_add_neg]
  have hnorm_le : ‖ContinuousLinearMap.id 𝕂 E - (A₀.symm : F →L[𝕂] E).comp B‖ ≤ (1 / 2 : ℝ) := by
    rw [hid_sub, norm_neg]
    calc ‖(A₀.symm : F →L[𝕂] E).comp (B - (A₀ : E →L[𝕂] F))‖
        ≤ ‖(A₀.symm : F →L[𝕂] E)‖ * ‖B - (A₀ : E →L[𝕂] F)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 / 2 := by
          rcases eq_or_lt_of_le (norm_nonneg (A₀.symm : F →L[𝕂] E)) with h0 | hpos
          · rw [← h0, zero_mul]
            norm_num
          · calc ‖(A₀.symm : F →L[𝕂] E)‖ * ‖B - (A₀ : E →L[𝕂] F)‖
                ≤ ‖(A₀.symm : F →L[𝕂] E)‖ * (2 * ‖(A₀.symm : F →L[𝕂] E)‖)⁻¹ :=
                  mul_le_mul_of_nonneg_left hB hpos.le
              _ = 1 / 2 := by
                  have hne : ‖(A₀.symm : F →L[𝕂] E)‖ ≠ 0 := hpos.ne'
                  field_simp [hne]
  obtain ⟨e, he, hnorm⟩ := cle_of_opNorm_id_sub_comp_le A₀ (by norm_num : (1 / 2 : ℝ) < 1) hnorm_le
  refine ⟨e, he, ?_⟩
  simpa only [show ((1 : ℝ) - 1 / 2)⁻¹ = (2 : ℝ) by norm_num] using hnorm

/-- Direct slice-diffeomorphism corollary for Step 2 of `c83:aux:W9-slice-diffeo`: if `κ : E → F`
(`E` complete) is `C^∞` and injective on `U`, and `‖fderiv ℝ κ x - A₀‖ ≤ (2 * ‖A₀⁻¹‖)⁻¹` on `U`,
then for every open `W ⊆ U` (such as `B₂ ⊆ B₃`), `κ '' W` is open and `Function.invFunOn κ W` is a
`C^∞` two-sided inverse on `κ '' W` with `‖fderiv ℝ (Function.invFunOn κ W) y‖ ≤ 2 * ‖A₀⁻¹‖`. -/
theorem w9Ift_slice_diffeo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Set E} {κ : E → F} (A₀ : E ≃L[ℝ] F)
    (hκ : ContDiffOn ℝ ∞ κ U) (hInj : Set.InjOn κ U)
    (hPert : ∀ x ∈ U, ‖fderiv ℝ κ x - (A₀ : E →L[ℝ] F)‖ ≤ (2 * ‖(A₀.symm : F →L[ℝ] E)‖)⁻¹)
    (hW : IsOpen W) (hWU : W ⊆ U) :
    IsOpen (κ '' W) ∧
    Set.BijOn κ W (κ '' W) ∧
    ContDiffOn ℝ ∞ (Function.invFunOn κ W) (κ '' W) ∧
    Set.MapsTo (Function.invFunOn κ W) (κ '' W) W ∧
    (∀ x ∈ W, Function.invFunOn κ W (κ x) = x) ∧
    (∀ y ∈ κ '' W, κ (Function.invFunOn κ W y) = y) ∧
    (∀ y ∈ κ '' W, ‖fderiv ℝ (Function.invFunOn κ W) y‖ ≤ 2 * ‖(A₀.symm : F →L[ℝ] E)‖) := by
  have hCLE : ∀ x ∈ W, ∃ e : E ≃L[ℝ] F,
      HasFDerivAt κ (e : E →L[ℝ] F) x ∧
      ‖(e.symm : F →L[ℝ] E)‖ ≤ 2 * ‖(A₀.symm : F →L[ℝ] E)‖ := by
    intro x hx
    have hκx : DifferentiableAt ℝ κ x :=
      ((hκ.mono hWU).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    obtain ⟨e, he, hnorm⟩ := cle_of_opNorm_sub_le_half_inv A₀ (hPert x (hWU hx))
    refine ⟨e, ?_, hnorm⟩
    rw [he]
    exact hκx.hasFDerivAt
  obtain ⟨hOpenW, hBijW, hInvCD, hMapsW, hLeftW, hRightW, hInvDeriv⟩ :=
    contDiffOn_injOn_inverse_function hW (hκ.mono hWU) (hInj.mono hWU)
      (fun x hx => ⟨(hCLE x hx).choose, (hCLE x hx).choose_spec.1⟩) (by simp)
  refine ⟨hOpenW, hBijW, hInvCD, hMapsW, hLeftW, hRightW, ?_⟩
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨e, hex, hnorm⟩ := hCLE x hxW
  have hfd := (hInvDeriv x hxW e hex).fderiv
  rw [hfd]
  exact hnorm

/-- Complex `Cn q` Neumann-series bound via `clmInv`: if `A : Cn q →L[ℂ] Cn q` is bijective and
`‖id - (clmInv A).comp B‖ ≤ θ` with `θ < 1`, then `B` is bijective and
`‖clmInv B‖ ≤ (1 - θ)⁻¹ * ‖clmInv A‖`. -/
theorem bijective_clm_of_norm_id_sub_clmInv_comp_le {q : ℕ}
    {A B : Cn q →L[ℂ] Cn q} (hA : Function.Bijective A) {θ : ℝ} (hθ_lt : θ < 1)
    (hB : ‖ContinuousLinearMap.id ℂ (Cn q) - (clmInv A).comp B‖ ≤ θ) :
    Function.Bijective B ∧ ‖clmInv B‖ ≤ (1 - θ)⁻¹ * ‖clmInv A‖ := by
  let A₀ : Cn q ≃L[ℂ] Cn q := clmOfBij hA
  have hA₀_symm : (A₀.symm : Cn q →L[ℂ] Cn q) = clmInv A := clmOfBij_symm_coe hA
  rw [← hA₀_symm] at hB
  obtain ⟨e, he, hnorm⟩ := cle_of_opNorm_id_sub_comp_le A₀ hθ_lt hB
  have hBijB : Function.Bijective B := by
    rw [← he]
    exact e.bijective
  have hclmInvB : clmInv B = (e.symm : Cn q →L[ℂ] Cn q) := by
    refine (clmInv_eq_of_comp_eq_id ?_ ?_).2
    · apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.comp_apply, ← he]
      exact e.symm_apply_apply v
    · apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.comp_apply, ← he]
      exact e.apply_symm_apply v
  refine ⟨hBijB, ?_⟩
  rw [hclmInvB, ← hA₀_symm]
  exact hnorm

/-- Holomorphy and inverse-derivative formula for a continuous right inverse of a holomorphic map
(core mechanism of Step 6 of `c83:aux:W9-straightening`): if `U, W ⊆ Cn q` are open, `F` is
holomorphic on `U`, `ψ : Cn q → Cn q` is continuous on `W` mapping `W` into `U` with
`F (ψ ξ) = ξ` and `Df(ψ ξ)` bijective for every `ξ ∈ W`, then `ψ` is holomorphic on `W` with
`fderiv ℂ ψ ξ = clmInv (fderiv ℂ F (ψ ξ))` and `holJacMatrix ψ ξ = (holJacMatrix F (ψ ξ))⁻¹`. -/
theorem w9Ift_holomorphic_rightInv {q : ℕ} {U W : Set (Cn q)} {F ψ : Cn q → Cn q}
    (hU : IsOpen U) (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F U)
    (hψ_cont : ContinuousOn ψ W) (hψ_maps : Set.MapsTo ψ W U)
    (hRightInv : ∀ ξ ∈ W, F (ψ ξ) = ξ)
    (hBij : ∀ ξ ∈ W, Function.Bijective (fderiv ℂ F (ψ ξ))) :
    DifferentiableOn ℂ ψ W ∧
    (∀ ξ ∈ W, fderiv ℂ ψ ξ = clmInv (fderiv ℂ F (ψ ξ)) ∧
      holJacMatrix ψ ξ = (holJacMatrix F (ψ ξ))⁻¹) := by
  have hLocal : ∀ ξ ∈ W, DifferentiableAt ℂ ψ ξ ∧
      fderiv ℂ ψ ξ = clmInv (fderiv ℂ F (ψ ξ)) ∧
      holJacMatrix ψ ξ = (holJacMatrix F (ψ ξ))⁻¹ := by
    intro ξ hξ
    obtain ⟨U₀, V₀, g, hU₀, hψξ_U₀, _, hV₀, hFψξ_V₀, _, _, _, hg, _, _, hL, _, hInv⟩ :=
      w9Ift_b hU (hψ_maps hξ) hF (hBij ξ hξ)
    have hξ_V₀ : ξ ∈ V₀ := by rwa [hRightInv ξ hξ] at hFψξ_V₀
    have hψ_at : ContinuousAt ψ ξ := hψ_cont.continuousAt (hW.mem_nhds hξ)
    have hpre : ψ ⁻¹' U₀ ∈ nhds ξ := hψ_at.preimage_mem_nhds (hU₀.mem_nhds hψξ_U₀)
    have hev : ψ =ᶠ[nhds ξ] g := by
      filter_upwards [hW.mem_nhds hξ, hpre] with ζ hζW hζU₀
      have h1 : g (F (ψ ζ)) = ψ ζ := hL (ψ ζ) hζU₀
      rw [hRightInv ζ hζW] at h1
      exact h1.symm
    have hg_diff : DifferentiableAt ℂ g ξ := hg.differentiableAt (hV₀.mem_nhds hξ_V₀)
    have hψ_diff : DifferentiableAt ℂ ψ ξ :=
      (hg_diff.hasFDerivAt.congr_of_eventuallyEq hev).differentiableAt
    have hfderiv_eq : fderiv ℂ ψ ξ = fderiv ℂ g ξ := Filter.EventuallyEq.fderiv_eq hev
    obtain ⟨_, hfd_g, hJM_g⟩ := hInv (ψ ξ) hψξ_U₀
    rw [hRightInv ξ hξ] at hfd_g hJM_g
    have hJM_eq : holJacMatrix ψ ξ = holJacMatrix g ξ := by
      rw [← clmMatrix_fderiv_eq_holJacMatrix hψ_diff,
        ← clmMatrix_fderiv_eq_holJacMatrix hg_diff, hfderiv_eq]
    exact ⟨hψ_diff, hfderiv_eq.trans hfd_g, hJM_eq.trans hJM_g⟩
  exact ⟨fun ξ hξ => (hLocal ξ hξ).1.differentiableWithinAt,
    fun ξ hξ => ⟨(hLocal ξ hξ).2.1, (hLocal ξ hξ).2.2⟩⟩

/-- Combined Neumann-series and continuous right-inverse theorem for Step 6 of
`c83:aux:W9-straightening`: if `A : Cn q →L[ℂ] Cn q` is bijective with `‖clmInv A‖ ≤ M₀`, `F` is
holomorphic on open `U ⊆ Cn q`, `ψ` is continuous on open `W ⊆ Cn q` mapping `W` into `U` with
`F (ψ ξ) = ξ`, and `‖id - (clmInv A).comp (fderiv ℂ F (ψ ξ))‖ ≤ θ` (`θ < 1`) on `W`, then `ψ` is
holomorphic on `W` and `‖fderiv ℂ ψ ξ‖ ≤ (1 - θ)⁻¹ * M₀` on `W` (in particular `≤ 2 * M₀` when
`θ = 1 / 2`). -/
theorem w9Ift_holomorphic_rightInv_bound {q : ℕ} {U W : Set (Cn q)} {F ψ : Cn q → Cn q}
    {A : Cn q →L[ℂ] Cn q} (hA : Function.Bijective A) {M₀ θ : ℝ}
    (hM₀ : ‖clmInv A‖ ≤ M₀) (hθ_lt : θ < 1)
    (hU : IsOpen U) (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F U)
    (hψ_cont : ContinuousOn ψ W) (hψ_maps : Set.MapsTo ψ W U)
    (hRightInv : ∀ ξ ∈ W, F (ψ ξ) = ξ)
    (hPert : ∀ ξ ∈ W, ‖ContinuousLinearMap.id ℂ (Cn q) - (clmInv A).comp (fderiv ℂ F (ψ ξ))‖ ≤ θ) :
    DifferentiableOn ℂ ψ W ∧
    (∀ ξ ∈ W, fderiv ℂ ψ ξ = clmInv (fderiv ℂ F (ψ ξ))) ∧
    (∀ ξ ∈ W, ‖fderiv ℂ ψ ξ‖ ≤ (1 - θ)⁻¹ * M₀) := by
  have hNeumann : ∀ ξ ∈ W, Function.Bijective (fderiv ℂ F (ψ ξ)) ∧
      ‖clmInv (fderiv ℂ F (ψ ξ))‖ ≤ (1 - θ)⁻¹ * ‖clmInv A‖ :=
    fun ξ hξ => bijective_clm_of_norm_id_sub_clmInv_comp_le hA hθ_lt (hPert ξ hξ)
  obtain ⟨hHol, hDeriv⟩ := w9Ift_holomorphic_rightInv hU hW hF hψ_cont hψ_maps hRightInv
    (fun ξ hξ => (hNeumann ξ hξ).1)
  refine ⟨hHol, fun ξ hξ => (hDeriv ξ hξ).1, fun ξ hξ => ?_⟩
  rw [(hDeriv ξ hξ).1]
  have hpos : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ_lt).le
  exact (hNeumann ξ hξ).2.trans (mul_le_mul_of_nonneg_left hM₀ hpos)

end NeumannAndRightInverse

end Catlin.Cited

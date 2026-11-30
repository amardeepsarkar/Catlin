import Mathlib
import Catlin.Core.Poly
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.Standard.Holomorphic.InverseFunction

General `C^r` and holomorphic inverse function theorems, complex Jacobian matrix equivalences on
`ℂⁿ`, biholomorphism restriction/inversion combinators, holomorphy of `Catlin.Poly.toFn` for
holomorphic polynomials, and the quadratic-shear biholomorphism near `0` with `O(‖ζ‖²)` inverse
remainder.

This module provides the shared foundation for the overlapping inverse-function leaves
(`found:inverse-function-holomorphic`, `found:holomorphic-inverse-function`, `found:W9-ift`,
and `found:inverse-function-theorem`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Asymptotics

namespace Catlin

/-! ### Complex linear equivalences and Jacobian matrices on `ℂⁿ` -/

section LinearAndJacobian

/-- Package a bijective continuous `ℂ`-linear endomorphism of `ℂⁿ` as a continuous linear
equivalence `Cn n ≃L[ℂ] Cn n`. -/
noncomputable def clmOfBij {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) :
    Cn n ≃L[ℂ] Cn n :=
  (LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv

@[simp] theorem clmOfBij_coe {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) :
    (clmOfBij h : Cn n →L[ℂ] Cn n) = A := by
  ext v
  rfl

@[simp] theorem clmOfBij_apply {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A)
    (v : Cn n) : clmOfBij h v = A v := rfl

theorem clmOfBij_symm_coe {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) :
    ((clmOfBij h).symm : Cn n →L[ℂ] Cn n) = clmInv A := by
  simp only [clmInv, clmOfBij, h, ↓reduceDIte]

@[simp] theorem clmOfBij_symm_apply {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A)
    (v : Cn n) : (clmOfBij h).symm v = clmInv A v := by
  rw [← ContinuousLinearEquiv.coe_coe, clmOfBij_symm_coe]

theorem exists_cle_iff_bijective {n : ℕ} (A : Cn n →L[ℂ] Cn n) :
    (∃ e : Cn n ≃L[ℂ] Cn n, (e : Cn n →L[ℂ] Cn n) = A) ↔ Function.Bijective A := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.bijective
  · intro h
    exact ⟨clmOfBij h, clmOfBij_coe h⟩

/-- Standard-basis `n × m` matrix of a continuous `ℂ`-linear map `A : Cn m →L[ℂ] Cn n`, with
entry `(i, j)` equal to `(A (Cn.e j)) i`. -/
noncomputable def clmMatrix {m n : ℕ} (A : Cn m →L[ℂ] Cn n) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => A (Cn.e j) i

@[simp] theorem clmMatrix_apply {m n : ℕ} (A : Cn m →L[ℂ] Cn n) (i : Fin n) (j : Fin m) :
    clmMatrix A i j = A (Cn.e j) i := rfl

/-- Continuous `ℂ`-linear map `Cn m →L[ℂ] Cn n` associated to an `n × m` complex matrix `M`. -/
noncomputable def matrixToCLM {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) : Cn m →L[ℂ] Cn n :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).toLinearMap)).toContinuousLinearMap

@[simp] theorem matrixToCLM_apply {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (v : Cn m) (i : Fin n) :
    matrixToCLM M v i = ∑ j : Fin m, M i j * v j := by
  simp [matrixToCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem clm_apply_eq_sum_clmMatrix {m n : ℕ} (A : Cn m →L[ℂ] Cn n) (v : Cn m) (i : Fin n) :
    A v i = ∑ j : Fin m, clmMatrix A i j * v j := by
  have hv : A v = ∑ j : Fin m, v j • A (Cn.e j) := by
    conv_lhs => rw [Cn.eq_sum_smul_e v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul A (v j) (Cn.e j)
  have hi : A v i = (∑ j : Fin m, v j • A (Cn.e j)) i := congrArg (fun u : Cn n => u i) hv
  rw [hi]
  have hproj : (∑ j : Fin m, v j • A (Cn.e j)) i = ∑ j : Fin m, (v j • A (Cn.e j)) i :=
    map_sum (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) _ _
  rw [hproj]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v j * A (Cn.e j) i = clmMatrix A i j * v j
  rw [clmMatrix_apply, mul_comm]

@[simp] theorem clmMatrix_matrixToCLM {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    clmMatrix (matrixToCLM M) = M := by
  ext i j
  simp [clmMatrix]

@[simp] theorem matrixToCLM_clmMatrix {m n : ℕ} (A : Cn m →L[ℂ] Cn n) :
    matrixToCLM (clmMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro v
  apply Cn.ext
  intro i
  rw [matrixToCLM_apply, clm_apply_eq_sum_clmMatrix]

@[simp] theorem clmMatrix_id (n : ℕ) :
    clmMatrix (ContinuousLinearMap.id ℂ (Cn n)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [clmMatrix, Matrix.one_apply]

theorem clmMatrix_comp {l m n : ℕ} (B : Cn m →L[ℂ] Cn n) (A : Cn l →L[ℂ] Cn m) :
    clmMatrix (B.comp A) = clmMatrix B * clmMatrix A := by
  ext i k
  simp only [clmMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  exact clm_apply_eq_sum_clmMatrix B (A (Cn.e k)) i

theorem linearMap_det_eq_clmMatrix_det {n : ℕ} (A : Cn n →L[ℂ] Cn n) :
    LinearMap.det A.toLinearMap = (clmMatrix A).det := by
  let e : Cn n ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  have hconj :
      ((e : Cn n →ₗ[ℂ] (Fin n → ℂ)) ∘ₗ A.toLinearMap ∘ₗ (e.symm : (Fin n → ℂ) →ₗ[ℂ] Cn n)) =
        Matrix.toLin' (clmMatrix A) := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    exact clm_apply_eq_sum_clmMatrix A (e.symm v) i
  rw [← LinearMap.det_conj A.toLinearMap e, hconj, LinearMap.det_toLin']

theorem bijective_iff_clmMatrix_det_ne_zero {n : ℕ} (A : Cn n →L[ℂ] Cn n) :
    Function.Bijective A ↔ (clmMatrix A).det ≠ 0 := by
  constructor
  · intro hBij
    have hcomp : A.comp (clmInv A) = ContinuousLinearMap.id ℂ (Cn n) := by
      apply ContinuousLinearMap.ext
      intro v
      exact apply_clmInv hBij v
    have hmul : clmMatrix A * clmMatrix (clmInv A) = 1 := by
      rw [← clmMatrix_comp, hcomp, clmMatrix_id]
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  · intro hdet
    have hdetU : IsUnit (clmMatrix A).det := isUnit_iff_ne_zero.mpr hdet
    let B : Cn n →L[ℂ] Cn n := matrixToCLM (clmMatrix A)⁻¹
    have hBA : B.comp A = ContinuousLinearMap.id ℂ (Cn n) := by
      apply Function.Injective.eq_iff (f := clmMatrix)
        (fun X Y hXY => by rw [← matrixToCLM_clmMatrix X, hXY, matrixToCLM_clmMatrix]) |>.mp
      rw [clmMatrix_comp, clmMatrix_matrixToCLM, Matrix.nonsing_inv_mul _ hdetU, clmMatrix_id]
    have hAB : A.comp B = ContinuousLinearMap.id ℂ (Cn n) := by
      apply Function.Injective.eq_iff (f := clmMatrix)
        (fun X Y hXY => by rw [← matrixToCLM_clmMatrix X, hXY, matrixToCLM_clmMatrix]) |>.mp
      rw [clmMatrix_comp, clmMatrix_matrixToCLM, Matrix.mul_nonsing_inv _ hdetU, clmMatrix_id]
    exact (clmInv_eq_of_comp_eq_id hBA hAB).1

theorem bijective_iff_isUnit_clmMatrix {n : ℕ} (A : Cn n →L[ℂ] Cn n) :
    Function.Bijective A ↔ IsUnit (clmMatrix A) := by
  rw [bijective_iff_clmMatrix_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem clmMatrix_clmInv {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) :
    clmMatrix (clmInv A) = (clmMatrix A)⁻¹ := by
  have hdetU : IsUnit (clmMatrix A).det :=
    isUnit_iff_ne_zero.mpr ((bijective_iff_clmMatrix_det_ne_zero A).mp h)
  have hcomp : (clmInv A).comp A = ContinuousLinearMap.id ℂ (Cn n) := by
    apply ContinuousLinearMap.ext
    intro v
    exact clmInv_apply h v
  have hmul : clmMatrix (clmInv A) * clmMatrix A = 1 := by
    rw [← clmMatrix_comp, hcomp, clmMatrix_id]
  calc clmMatrix (clmInv A)
      = clmMatrix (clmInv A) * (clmMatrix A * (clmMatrix A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetU, mul_one]
    _ = (clmMatrix (clmInv A) * clmMatrix A) * (clmMatrix A)⁻¹ := (mul_assoc _ _ _).symm
    _ = (clmMatrix A)⁻¹ := by rw [hmul, one_mul]

/-- The `n × m` complex Jacobian matrix `(∂F_i / ∂z_j)(z₀)` (row `i`, column `j`) of a map
`F : Cn m → Cn n` at `z₀`. -/
noncomputable def holJacMatrix {m n : ℕ} (F : Cn m → Cn n) (z₀ : Cn m) :
    Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => dz j (fun z => F z i) z₀

theorem holJacMatrix_def {m n : ℕ} (F : Cn m → Cn n) (z₀ : Cn m) :
    holJacMatrix F z₀ = Matrix.of fun i j => dz j (fun z => F z i) z₀ := rfl

@[simp] theorem holJacMatrix_apply {m n : ℕ} (F : Cn m → Cn n) (z₀ : Cn m)
    (i : Fin n) (j : Fin m) :
    holJacMatrix F z₀ i j = dz j (fun z => F z i) z₀ := rfl

theorem clmMatrix_fderiv_eq_holJacMatrix {m n : ℕ} {F : Cn m → Cn n} {z₀ : Cn m}
    (hF : DifferentiableAt ℂ F z₀) :
    clmMatrix (fderiv ℂ F z₀) = holJacMatrix F z₀ := by
  ext i j
  rw [clmMatrix_apply, holJacMatrix_apply, fderiv_complex_coord hF, dz]

theorem fderiv_complex_apply_eq_mulVec_holJacMatrix {m n : ℕ} {F : Cn m → Cn n} {z₀ : Cn m}
    (hF : DifferentiableAt ℂ F z₀) (ξ : Cn m) (i : Fin n) :
    (fderiv ℂ F z₀ ξ) i = (holJacMatrix F z₀).mulVec (fun j => ξ j) i := by
  simp only [Matrix.mulVec, dotProduct, holJacMatrix_apply]
  exact fderiv_complex_apply_eq_sum_dz hF ξ i

theorem linearMap_det_fderiv_eq_holJacMatrix_det {n : ℕ} {F : Cn n → Cn n} {z₀ : Cn n}
    (hF : DifferentiableAt ℂ F z₀) :
    LinearMap.det (fderiv ℂ F z₀).toLinearMap = (holJacMatrix F z₀).det := by
  rw [linearMap_det_eq_clmMatrix_det, clmMatrix_fderiv_eq_holJacMatrix hF]

theorem bijective_fderiv_complex_iff_det_ne_zero {n : ℕ} {F : Cn n → Cn n} {z₀ : Cn n}
    (hF : DifferentiableAt ℂ F z₀) :
    Function.Bijective (fderiv ℂ F z₀) ↔ (holJacMatrix F z₀).det ≠ 0 := by
  rw [bijective_iff_clmMatrix_det_ne_zero, clmMatrix_fderiv_eq_holJacMatrix hF]

theorem bijective_fderiv_complex_iff_isUnit_holJacMatrix {n : ℕ} {F : Cn n → Cn n} {z₀ : Cn n}
    (hF : DifferentiableAt ℂ F z₀) :
    Function.Bijective (fderiv ℂ F z₀) ↔ IsUnit (holJacMatrix F z₀) := by
  rw [bijective_iff_isUnit_clmMatrix, clmMatrix_fderiv_eq_holJacMatrix hF]

theorem exists_cle_fderiv_complex_iff_det_ne_zero {n : ℕ} {F : Cn n → Cn n} {z₀ : Cn n}
    (hF : DifferentiableAt ℂ F z₀) :
    (∃ e : Cn n ≃L[ℂ] Cn n, (e : Cn n →L[ℂ] Cn n) = fderiv ℂ F z₀) ↔
      (holJacMatrix F z₀).det ≠ 0 := by
  rw [exists_cle_iff_bijective, bijective_fderiv_complex_iff_det_ne_zero hF]

theorem holJacMatrix_inv_of_holomorphic_inv {n : ℕ} {V U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {Φ Ψ : Cn n → Cn n}
    (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMaps : Set.MapsTo Φ V U)
    (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    {w : Cn n} (hw : w ∈ V) :
    holJacMatrix Ψ (Φ w) = (holJacMatrix Φ w)⁻¹ := by
  have hΦw : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hV.mem_nhds hw)
  have hΨz : DifferentiableAt ℂ Ψ (Φ w) := hΨ.differentiableAt (hU.mem_nhds (hMaps hw))
  obtain ⟨hBij, hInv⟩ := fderiv_inv_of_holomorphic_inv hV hU hΦ hΨ hMaps hLeft hRight hw
  rw [← clmMatrix_fderiv_eq_holJacMatrix hΨz, ← hInv, clmMatrix_clmInv hBij,
    clmMatrix_fderiv_eq_holJacMatrix hΦw]

end LinearAndJacobian

/-! ### Biholomorphism restriction, symmetry, and translation combinators -/

section BiholomorphCombinators

theorem IsBiholomorphOn.symm_of_inv {n : ℕ} {Φ Ψ : Cn n → Cn n} {V U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMapsΦ : Set.MapsTo Φ V U) (hMapsΨ : Set.MapsTo Ψ U V)
    (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z) :
    IsBiholomorphOn Ψ U V :=
  ⟨hU, hV, hΨ, hMapsΨ, Φ, hΦ, hMapsΦ, hRight, hLeft⟩

theorem IsBiholomorphOn.exists_symm {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) :
    ∃ Ψ : Cn n → Cn n, IsBiholomorphOn Ψ U V ∧
      (∀ w ∈ V, Ψ (Φ w) = w) ∧ (∀ z ∈ U, Φ (Ψ z) = z) := by
  obtain ⟨hV, hU, hΦ, hMapsΦ, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩ := h
  exact ⟨Ψ, ⟨hU, hV, hΨ, hMapsΨ, Φ, hΦ, hMapsΦ, hRight, hLeft⟩, hLeft, hRight⟩

/-- Restricting a biholomorphism `Φ : V → U` to an open subset `W ⊆ V` yields an open image
`Φ '' W ⊆ U` and a biholomorphism `IsBiholomorphOn Φ W (Φ '' W)`. -/
theorem IsBiholomorphOn.restr_source {n : ℕ} {Φ : Cn n → Cn n} {V U W : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) (hW : IsOpen W) (hWV : W ⊆ V) :
    IsOpen (Φ '' W) ∧ Φ '' W ⊆ U ∧ IsBiholomorphOn Φ W (Φ '' W) := by
  obtain ⟨_, hU, hΦ, hMapsΦ, Ψ, hΨ, _, hLeft, hRight⟩ := h
  have hEq : Φ '' W = U ∩ Ψ ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨w, hwW, rfl⟩
      exact ⟨hMapsΦ (hWV hwW), by simp [hLeft w (hWV hwW), hwW]⟩
    · rintro ⟨hzU, hΨz⟩
      exact ⟨Ψ z, hΨz, hRight z hzU⟩
  have hImgOpen : IsOpen (Φ '' W) := by
    rw [hEq]
    exact hΨ.continuousOn.isOpen_inter_preimage hU hW
  have hImgSub : Φ '' W ⊆ U := by
    rw [hEq]
    exact Set.inter_subset_left
  refine ⟨hImgOpen, hImgSub, hW, hImgOpen, hΦ.mono hWV, Set.mapsTo_image Φ W,
    Ψ, hΨ.mono hImgSub, ?_, fun w hw => hLeft w (hWV hw), fun z hz => hRight z (hImgSub hz)⟩
  intro z hz
  rw [hEq] at hz
  exact hz.2

/-- Restricting a biholomorphism `Φ : V → U` to an open subset `U' ⊆ U` on the target side yields
an open preimage `V ∩ Φ ⁻¹' U'` and a biholomorphism `IsBiholomorphOn Φ (V ∩ Φ ⁻¹' U') U'`. -/
theorem IsBiholomorphOn.restr_target {n : ℕ} {Φ : Cn n → Cn n} {V U U' : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) (hU' : IsOpen U') (hU'U : U' ⊆ U) :
    IsOpen (V ∩ Φ ⁻¹' U') ∧ IsBiholomorphOn Φ (V ∩ Φ ⁻¹' U') U' := by
  obtain ⟨hV, _, hΦ, _, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩ := h
  have hOpenPre : IsOpen (V ∩ Φ ⁻¹' U') := hΦ.continuousOn.isOpen_inter_preimage hV hU'
  refine ⟨hOpenPre, hOpenPre, hU', hΦ.mono Set.inter_subset_left,
    fun w hw => hw.2, Ψ, hΨ.mono hU'U, ?_, fun w hw => hLeft w hw.1, fun z hz => hRight z (hU'U hz)⟩
  intro z hz
  refine ⟨hMapsΨ (hU'U hz), ?_⟩
  show Φ (Ψ z) ∈ U'
  rw [hRight z (hU'U hz)]
  exact hz

theorem IsBiholomorphOn.add_const {n : ℕ} (c : Cn n) :
    IsBiholomorphOn (fun z : Cn n => z + c) Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, (differentiable_id.add (differentiable_const c)).differentiableOn,
    Set.mapsTo_univ _ _, fun z => z - c,
    (differentiable_id.sub (differentiable_const c)).differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => add_sub_cancel_right w c, fun z _ => sub_add_cancel z c⟩

theorem IsBiholomorphOn.sub_const {n : ℕ} (c : Cn n) :
    IsBiholomorphOn (fun z : Cn n => z - c) Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, (differentiable_id.sub (differentiable_const c)).differentiableOn,
    Set.mapsTo_univ _ _, fun z => z + c,
    (differentiable_id.add (differentiable_const c)).differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => sub_add_cancel w c, fun z _ => add_sub_cancel_right z c⟩

end BiholomorphCombinators

/-! ### General `C^r` inverse function theorems over `ℝ` or `ℂ` -/

section GeneralContDiffIFT

private theorem one_le_of_ne_zero_withTop_enat {r : WithTop ℕ∞} (hr : r ≠ 0) :
    (1 : WithTop ℕ∞) ≤ r := by
  cases r with
  | top => exact le_top
  | coe m =>
    cases m with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hk : k ≠ 0 := by
        intro hk0
        apply hr
        subst hk0
        rfl
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      exact_mod_cast hk1

/-- Local `C^r` (`r ≠ 0`, e.g. `r = ∞`) inverse function theorem over `𝕂` (`ℝ` or `ℂ`) between
Banach spaces (`E` complete): if `f` is `ContDiffOn 𝕂 r` on an open set `U ∋ a` and has invertible
Fréchet derivative `f' : E ≃L[𝕂] G` at `a`, then there exist open neighbourhoods `U₀ ⊆ U` of `a`
and `V₀ = f '' U₀` of `f a` together with a `C^r` two-sided inverse `g : G → E` whose derivative at
each `f x` (`x ∈ U₀`) inverts `fderiv 𝕂 f x`. -/
theorem contDiffOn_inverse_function {𝕂 : Type*} [RCLike 𝕂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]
    {r : WithTop ℕ∞} {U : Set E} {f : E → G} {a : E} {f' : E ≃L[𝕂] G}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn 𝕂 r f U)
    (hf' : HasFDerivAt f (f' : E →L[𝕂] G) a) (hr : r ≠ 0) :
    ∃ (U₀ : Set E) (V₀ : Set G) (g : G → E),
      IsOpen U₀ ∧ a ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen V₀ ∧ f a ∈ V₀ ∧ V₀ = f '' U₀ ∧
      ContDiffOn 𝕂 r f U₀ ∧ ContDiffOn 𝕂 r g V₀ ∧
      Set.MapsTo f U₀ V₀ ∧ Set.MapsTo g V₀ U₀ ∧
      (∀ x ∈ U₀, g (f x) = x) ∧ (∀ y ∈ V₀, f (g y) = y) ∧
      HasFDerivAt g (f'.symm : G →L[𝕂] E) (f a) ∧
      (∀ x ∈ U₀, ∃ e : E ≃L[𝕂] G,
        HasFDerivAt f (e : E →L[𝕂] G) x ∧ HasFDerivAt g (e.symm : G →L[𝕂] E) (f x)) := by
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_withTop_enat hr
  have hf_at : ContDiffAt 𝕂 r f a := hf.contDiffAt (hU.mem_nhds ha)
  let φ : OpenPartialHomeomorph E G := hf_at.toOpenPartialHomeomorph f hf' hr
  have hφ_symm_f : ∀ {x : E}, x ∈ φ.source → φ.symm (f x) = x := fun hx => φ.left_inv hx
  have ha_src : a ∈ φ.source := hf_at.mem_toOpenPartialHomeomorph_source hf' hr
  obtain ⟨O, hO_sub, hO_open, hf'_O⟩ := mem_nhds_iff.mp f'.nhds
  have hf_c1 : ContDiffOn 𝕂 1 f U := hf.of_le h1r
  have hcont_df : ContinuousOn (fderiv 𝕂 f) U :=
    hf_c1.continuousOn_fderiv_of_isOpen hU le_rfl
  let W : Set E := U ∩ fderiv 𝕂 f ⁻¹' O
  have hW_open : IsOpen W := hcont_df.isOpen_inter_preimage hU hO_open
  have ha_W : a ∈ W := ⟨ha, by simpa [hf'.fderiv] using hf'_O⟩
  let U₀ : Set E := φ.source ∩ W
  have hU₀_open : IsOpen U₀ := φ.open_source.inter hW_open
  have ha_U₀ : a ∈ U₀ := ⟨ha_src, ha_W⟩
  have hU₀_sub : U₀ ⊆ U := fun _ hx => hx.2.1
  let V₀ : Set G := φ.target ∩ φ.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := φ.isOpen_inter_preimage_symm hU₀_open
  let g : G → E := φ.symm
  have hMaps_f : Set.MapsTo f U₀ V₀ := by
    intro x hx
    refine ⟨φ.map_source hx.1, ?_⟩
    show φ.symm (f x) ∈ U₀
    rw [hφ_symm_f hx.1]
    exact hx
  have hMaps_g : Set.MapsTo g V₀ U₀ := fun _ hy => hy.2
  have hLeft : ∀ x ∈ U₀, g (f x) = x := fun _ hx => hφ_symm_f hx.1
  have hRight : ∀ y ∈ V₀, f (g y) = y := fun _ hy => φ.right_inv hy.1
  have hV₀_eq : V₀ = f '' U₀ := by
    ext y
    constructor
    · intro hy
      exact ⟨g y, hMaps_g hy, hRight y hy⟩
    · rintro ⟨x, hx, rfl⟩
      exact hMaps_f hx
  have hDeriv : ∀ x ∈ U₀, ∃ e : E ≃L[𝕂] G,
      HasFDerivAt f (e : E →L[𝕂] G) x ∧ HasFDerivAt g (e.symm : G →L[𝕂] E) (f x) := by
    intro x hx
    obtain ⟨e, he⟩ := hO_sub hx.2.2
    have hfx_diff : DifferentiableAt 𝕂 f x :=
      (hf_c1.contDiffAt (hU.mem_nhds (hU₀_sub hx))).differentiableAt one_ne_zero
    have hfx : HasFDerivAt f (e : E →L[𝕂] G) x := by
      rw [he]
      exact hfx_diff.hasFDerivAt
    have hgx : HasFDerivAt g (e.symm : G →L[𝕂] E) (f x) := by
      refine φ.hasFDerivAt_symm (hMaps_f hx).1 ?_
      rw [hφ_symm_f hx.1]
      exact hfx
    exact ⟨e, hfx, hgx⟩
  have hg_contDiff : ContDiffOn 𝕂 r g V₀ := by
    intro y hy
    have hxU₀ : φ.symm y ∈ U₀ := hy.2
    obtain ⟨e, he⟩ := hO_sub hxU₀.2.2
    have hfx_diff : DifferentiableAt 𝕂 f (φ.symm y) :=
      (hf_c1.contDiffAt (hU.mem_nhds (hU₀_sub hxU₀))).differentiableAt one_ne_zero
    have hfx : HasFDerivAt f (e : E →L[𝕂] G) (φ.symm y) := by
      rw [he]
      exact hfx_diff.hasFDerivAt
    have hcf : ContDiffAt 𝕂 r f (φ.symm y) := hf.contDiffAt (hU.mem_nhds (hU₀_sub hxU₀))
    exact (φ.contDiffAt_symm hy.1 hfx hcf).contDiffWithinAt
  have hga : HasFDerivAt g (f'.symm : G →L[𝕂] E) (f a) := by
    refine φ.hasFDerivAt_symm (hMaps_f ha_U₀).1 ?_
    rw [hφ_symm_f ha_U₀.1]
    exact hf'
  exact ⟨U₀, V₀, g, hU₀_open, ha_U₀, hU₀_sub, hV₀_open, hMaps_f ha_U₀, hV₀_eq,
    hf.mono hU₀_sub, hg_contDiff, hMaps_f, hMaps_g, hLeft, hRight, hga, hDeriv⟩

/-- Global-on-injective `C^r` (`r ≠ 0`) inverse function theorem over `𝕂` (`ℝ` or `ℂ`): if `f` is
`ContDiffOn 𝕂 r` and injective on an open set `U`, and its Fréchet derivative is invertible at every
point of `U`, then `f '' U` is open and `Function.invFunOn f U` is a `C^r` two-sided inverse on
`f '' U` with `HasFDerivAt (Function.invFunOn f U) e.symm (f x)` at every `x ∈ U`. -/
theorem contDiffOn_injOn_inverse_function {𝕂 : Type*} [RCLike 𝕂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]
    {r : WithTop ℕ∞} {U : Set E} {f : E → G}
    (hU : IsOpen U) (hf : ContDiffOn 𝕂 r f U) (hInj : Set.InjOn f U)
    (hInv : ∀ x ∈ U, ∃ e : E ≃L[𝕂] G, HasFDerivAt f (e : E →L[𝕂] G) x)
    (hr : r ≠ 0) :
    IsOpen (f '' U) ∧
    Set.BijOn f U (f '' U) ∧
    ContDiffOn 𝕂 r (Function.invFunOn f U) (f '' U) ∧
    Set.MapsTo (Function.invFunOn f U) (f '' U) U ∧
    (∀ x ∈ U, Function.invFunOn f U (f x) = x) ∧
    (∀ y ∈ f '' U, f (Function.invFunOn f U y) = y) ∧
    (∀ x ∈ U, ∀ (e : E ≃L[𝕂] G), HasFDerivAt f (e : E →L[𝕂] G) x →
      HasFDerivAt (Function.invFunOn f U) (e.symm : G →L[𝕂] E) (f x)) := by
  have hBij : Set.BijOn f U (f '' U) := hInj.bijOn_image
  have hLeft : ∀ x ∈ U, Function.invFunOn f U (f x) = x := fun x hx => hBij.invOn_invFunOn.1 hx
  have hRight : ∀ y ∈ f '' U, f (Function.invFunOn f U y) = y :=
    fun y hy => hBij.invOn_invFunOn.2 hy
  have hMapsInv : Set.MapsTo (Function.invFunOn f U) (f '' U) U := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hLeft x hx]
    exact hx
  have hLocal : ∀ x ∈ U, ∀ (e : E ≃L[𝕂] G), HasFDerivAt f (e : E →L[𝕂] G) x →
      ∃ V₀ : Set G, IsOpen V₀ ∧ f x ∈ V₀ ∧ V₀ ⊆ f '' U ∧
        ContDiffAt 𝕂 r (Function.invFunOn f U) (f x) ∧
        HasFDerivAt (Function.invFunOn f U) (e.symm : G →L[𝕂] E) (f x) := by
    intro x hx e hfx
    obtain ⟨U₀, V₀, g₀, _, _, hU₀_sub, hV₀_open, hfx_V₀, hV₀_eq, _, hg₀_cd,
      _, hg₀_maps, _, hg₀_right, hg₀_fderiv, _⟩ :=
      contDiffOn_inverse_function hU hx hf hfx hr
    have hV₀_sub : V₀ ⊆ f '' U := by
      rw [hV₀_eq]
      exact Set.image_mono hU₀_sub
    have heq_on : ∀ z ∈ V₀, Function.invFunOn f U z = g₀ z := fun z hz =>
      hInj (hMapsInv (hV₀_sub hz)) (hU₀_sub (hg₀_maps hz))
        ((hRight z (hV₀_sub hz)).trans (hg₀_right z hz).symm)
    have hev : Function.invFunOn f U =ᶠ[nhds (f x)] g₀ := by
      filter_upwards [hV₀_open.mem_nhds hfx_V₀] with z hz
      exact heq_on z hz
    exact ⟨V₀, hV₀_open, hfx_V₀, hV₀_sub,
      (hg₀_cd.contDiffAt (hV₀_open.mem_nhds hfx_V₀)).congr_of_eventuallyEq hev,
      hg₀_fderiv.congr_of_eventuallyEq hev⟩
  have hImgOpen : IsOpen (f '' U) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, hfx⟩ := hInv x hx
    obtain ⟨V₀, hV₀_open, hfx_V₀, hV₀_sub, _, _⟩ := hLocal x hx e hfx
    exact ⟨V₀, hV₀_sub, hV₀_open, hfx_V₀⟩
  have hInvCD : ContDiffOn 𝕂 r (Function.invFunOn f U) (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, hfx⟩ := hInv x hx
    exact (hLocal x hx e hfx).choose_spec.2.2.2.1.contDiffWithinAt
  refine ⟨hImgOpen, hBij, hInvCD, hMapsInv, hLeft, hRight, fun x hx e hfx => ?_⟩
  exact (hLocal x hx e hfx).choose_spec.2.2.2.2

end GeneralContDiffIFT

/-! ### Holomorphic inverse function theorems on `ℂⁿ` -/

section HolomorphicIFT

/-- Local holomorphic inverse function theorem on `ℂⁿ` assuming `Function.Bijective (fderiv ℂ F a)`. -/
theorem holomorphic_inverse_function_of_bijective {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n}
    {a : Cn n} (hU : IsOpen U) (ha : a ∈ U) (hF : DifferentiableOn ℂ F U)
    (hBij : Function.Bijective (fderiv ℂ F a)) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ F a ∈ V' ∧ V' = F '' V ∧
      IsBiholomorphOn F V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
      (∀ w ∈ V, (holJacMatrix F w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ F w) ∧
        fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
        holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹) := by
  have hF_cd : ContDiffOn ℂ ∞ F U := hF.contDiffOn_complex hU le_rfl
  have hFa : DifferentiableAt ℂ F a := hF.differentiableAt (hU.mem_nhds ha)
  let e₀ : Cn n ≃L[ℂ] Cn n := clmOfBij hBij
  have hFa' : HasFDerivAt F (e₀ : Cn n →L[ℂ] Cn n) a := by
    rw [clmOfBij_coe]
    exact hFa.hasFDerivAt
  obtain ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hV'_eq, _, hΨ_cd, hMapsF, hMapsΨ,
    hLeft, hRight, _, _⟩ :=
    contDiffOn_inverse_function hU ha hF_cd hFa' (by simp)
  have hFV : DifferentiableOn ℂ F V := hF.mono hVU
  have hΨV' : DifferentiableOn ℂ Ψ V' := hΨ_cd.differentiableOn (by simp)
  have hBiF : IsBiholomorphOn F V V' :=
    ⟨hV, hV', hFV, hMapsF, Ψ, hΨV', hMapsΨ, hLeft, hRight⟩
  have hBiΨ : IsBiholomorphOn Ψ V' V :=
    ⟨hV', hV, hΨV', hMapsΨ, F, hFV, hMapsF, hRight, hLeft⟩
  refine ⟨V, V', Ψ, hV, haV, hVU, hV', hFaV', hV'_eq, hBiF, hBiΨ, hΨV', hMapsF, hMapsΨ,
    hLeft, hRight, fun w hw => ?_⟩
  have hFw : DifferentiableAt ℂ F w := hFV.differentiableAt (hV.mem_nhds hw)
  obtain ⟨hBij_w, hInv_w⟩ := fderiv_inv_of_holomorphic_inv hV hV' hFV hΨV' hMapsF hLeft hRight hw
  exact ⟨(bijective_fderiv_complex_iff_det_ne_zero hFw).mp hBij_w, hBij_w, hInv_w.symm,
    holJacMatrix_inv_of_holomorphic_inv hV hV' hFV hΨV' hMapsF hLeft hRight hw⟩

/-- Local holomorphic inverse function theorem on `ℂⁿ` phrased via `(holJacMatrix F a).det ≠ 0`. -/
theorem holomorphic_inverse_function_on {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n}
    {a : Cn n} (hU : IsOpen U) (ha : a ∈ U) (hF : DifferentiableOn ℂ F U)
    (hdet : (holJacMatrix F a).det ≠ 0) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ F a ∈ V' ∧ V' = F '' V ∧
      IsBiholomorphOn F V V' ∧
      IsBiholomorphOn Ψ V' V ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) ∧
      (∀ w ∈ V, (holJacMatrix F w).det ≠ 0 ∧
        Function.Bijective (fderiv ℂ F w) ∧
        fderiv ℂ Ψ (F w) = clmInv (fderiv ℂ F w) ∧
        holJacMatrix Ψ (F w) = (holJacMatrix F w)⁻¹) :=
  holomorphic_inverse_function_of_bijective hU ha hF
    ((bijective_fderiv_complex_iff_det_ne_zero (hF.differentiableAt (hU.mem_nhds ha))).mpr hdet)

/-- Germ-near-`a` form of `holomorphic_inverse_function_on`. -/
theorem holomorphic_inverse_function_near {n : ℕ} {F : Cn n → Cn n} {a : Cn n}
    (hNear : ∃ U : Set (Cn n), IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ F U)
    (hdet : (holJacMatrix F a).det ≠ 0) :
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ a ∈ V ∧
      IsOpen V' ∧ F a ∈ V' ∧ V' = F '' V ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      (∀ w ∈ V, Ψ (F w) = w) ∧ (∀ z ∈ V', F (Ψ z) = z) := by
  obtain ⟨U, hU, ha, hF⟩ := hNear
  obtain ⟨V, V', Ψ, hV, haV, _, hV', hFaV', hV'eq, hBi, _, hΨ, hMF, hMΨ, hL, hR, _⟩ :=
    holomorphic_inverse_function_on hU ha hF hdet
  exact ⟨V, V', Ψ, hV, haV, hV', hFaV', hV'eq, hBi, hΨ, hMF, hMΨ, hL, hR⟩

/-- Global-on-injective holomorphic inverse function theorem on an open subset `U ⊆ ℂⁿ`
(shared core for `found:holomorphic-inverse-function`): if `ψ : ℂⁿ → ℂⁿ` is holomorphic and
injective on `U` with `det Dψ ≠ 0` on `U`, then `ψ '' U` is open and `Function.invFunOn ψ U` is a
holomorphic inverse on `ψ '' U` with `D(ψ⁻¹)(ψ w) = (Dψ(w))⁻¹`. -/
theorem holomorphic_injOn_inverse_function {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → Cn n}
    (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hInj : Set.InjOn ψ U)
    (hdet : ∀ w ∈ U, (holJacMatrix ψ w).det ≠ 0) :
    IsOpen (ψ '' U) ∧
    IsBiholomorphOn ψ U (ψ '' U) ∧
    DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) ∧
    Set.MapsTo (Function.invFunOn ψ U) (ψ '' U) U ∧
    (∀ w ∈ U, Function.invFunOn ψ U (ψ w) = w) ∧
    (∀ z ∈ ψ '' U, ψ (Function.invFunOn ψ U z) = z) ∧
    (∀ w ∈ U, fderiv ℂ (Function.invFunOn ψ U) (ψ w) = clmInv (fderiv ℂ ψ w) ∧
      holJacMatrix (Function.invFunOn ψ U) (ψ w) = (holJacMatrix ψ w)⁻¹) := by
  have hψ_cd : ContDiffOn ℂ ∞ ψ U := hψ.contDiffOn_complex hU le_rfl
  have hInv : ∀ w ∈ U, ∃ e : Cn n ≃L[ℂ] Cn n, HasFDerivAt ψ (e : Cn n →L[ℂ] Cn n) w := by
    intro w hw
    have hψw : DifferentiableAt ℂ ψ w := hψ.differentiableAt (hU.mem_nhds hw)
    have hBij : Function.Bijective (fderiv ℂ ψ w) :=
      (bijective_fderiv_complex_iff_det_ne_zero hψw).mpr (hdet w hw)
    refine ⟨clmOfBij hBij, ?_⟩
    rw [clmOfBij_coe]
    exact hψw.hasFDerivAt
  obtain ⟨hImgOpen, _, hInvCD, hMapsInv, hLeft, hRight, _⟩ :=
    contDiffOn_injOn_inverse_function hU hψ_cd hInj hInv (by simp)
  have hInvHol : DifferentiableOn ℂ (Function.invFunOn ψ U) (ψ '' U) :=
    hInvCD.differentiableOn (by simp)
  have hBihol : IsBiholomorphOn ψ U (ψ '' U) :=
    ⟨hU, hImgOpen, hψ, Set.mapsTo_image ψ U, Function.invFunOn ψ U, hInvHol,
      hMapsInv, hLeft, hRight⟩
  refine ⟨hImgOpen, hBihol, hInvHol, hMapsInv, hLeft, hRight, fun w hw => ?_⟩
  exact ⟨(fderiv_inv_of_holomorphic_inv hU hImgOpen hψ hInvHol
      (Set.mapsTo_image ψ U) hLeft hRight hw).2.symm,
    holJacMatrix_inv_of_holomorphic_inv hU hImgOpen hψ hInvHol
      (Set.mapsTo_image ψ U) hLeft hRight hw⟩

end HolomorphicIFT

/-! ### Holomorphic polynomials and quadratic-shear biholomorphisms near `0` -/

section HolomorphicPolyAndQuadraticShear

/-- Monomial expansion of `p.toFn` on `ℂⁿ` for a holomorphic polynomial `p : Poly (Fin n)`. -/
theorem Poly.IsHolomorphic.toFn_eq_sum_support {n : ℕ} {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) (u : Cn n) :
    p.toFn u = ∑ d ∈ p.support, p.coeff d * ∏ i : Fin n, u i ^ d (Sum.inl i) := by
  unfold Poly.toFn Poly.zeval
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  let α : Fin n → ℕ := fun i => d (Sum.inl i)
  let β : Fin n → ℕ := fun i => d (Sum.inr i)
  have hd_eq : Poly.biIdx α β = d := Poly.biIdx_surj d
  have hcoeff_ne : Poly.zcoeff p α β ≠ 0 := by
    rw [Poly.zcoeff, hd_eq]
    exact MvPolynomial.mem_support_iff.mp hd
  have hβ : β = 0 := hp α β hcoeff_ne
  have hd_eq0 : d = Poly.biIdx α 0 := by
    rw [← hd_eq, hβ]
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * Poly.zmono α 0 := by
    rw [hd_eq0, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, MvPolynomial.eval_C]
  have hm := Poly.zeval_mono α 0 (fun i => u i)
  unfold Poly.zeval at hm
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hm
  rw [hm]

/-- Every holomorphic polynomial `p : Poly (Fin n)` defines an entire holomorphic function on `ℂⁿ`. -/
theorem Poly.IsHolomorphic.differentiable_toFn {n : ℕ} {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) : Differentiable ℂ p.toFn := by
  have heq : p.toFn = fun u : Cn n =>
      ∑ d ∈ p.support, p.coeff d * ∏ i : Fin n, u i ^ d (Sum.inl i) := by
    funext u
    exact hp.toFn_eq_sum_support u
  rw [heq]
  intro u
  refine DifferentiableAt.fun_sum fun d _ => ?_
  refine DifferentiableAt.const_mul ?_ (p.coeff d)
  have hprod : DifferentiableAt ℂ (fun w : Cn n => ∏ i ∈ Finset.univ, w i ^ d (Sum.inl i)) u := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableAt_const 1
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt).pow (d (Sum.inl i))).mul ih
  exact hprod

/-- Degree-`k` norm bound `‖p.toFn u‖ ≤ (∑ d ∈ p.support, ‖p.coeff d‖) * ‖u‖ ^ k` for any
holomorphic polynomial `p : Poly (Fin n)` homogeneous of degree `k` (`p.IsHomog (fun _ => 1) k`). -/
theorem Poly.IsHolomorphic.norm_toFn_le_of_isHomog_nat {n : ℕ} {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) {k : ℕ} (hhom : p.IsHomog (fun _ => 1) (k : ℝ)) (u : Cn n) :
    ‖p.toFn u‖ ≤ (∑ d ∈ p.support, ‖p.coeff d‖) * ‖u‖ ^ k := by
  rw [hp.toFn_eq_sum_support u]
  calc ‖∑ d ∈ p.support, p.coeff d * ∏ i : Fin n, u i ^ d (Sum.inl i)‖
      ≤ ∑ d ∈ p.support, ‖p.coeff d * ∏ i : Fin n, u i ^ d (Sum.inl i)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * ‖u‖ ^ k := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        let α : Fin n → ℕ := fun i => d (Sum.inl i)
        let β : Fin n → ℕ := fun i => d (Sum.inr i)
        have hd_eq : Poly.biIdx α β = d := Poly.biIdx_surj d
        have hcoeff_ne : Poly.zcoeff p α β ≠ 0 := by
          rw [Poly.zcoeff, hd_eq]
          exact MvPolynomial.mem_support_iff.mp hd
        have hβ : β = 0 := hp α β hcoeff_ne
        have hwt : wt (fun _ => 1) α β = (k : ℝ) := (Poly.isHomog_iff _ _ _).mp hhom α β hcoeff_ne
        have hsum_nat : ∑ i : Fin n, α i = k := by
          rw [hβ] at hwt
          unfold wt at hwt
          simp only [Pi.zero_apply, Nat.cast_zero, add_zero, mul_one] at hwt
          exact_mod_cast hwt
        calc ‖∏ i : Fin n, u i ^ α i‖
            = ∏ i : Fin n, ‖u i‖ ^ α i := by simp [norm_prod]
          _ ≤ ∏ i : Fin n, ‖u‖ ^ α i := by
              gcongr with i
              exact PiLp.norm_apply_le u i
          _ = ‖u‖ ^ (∑ i : Fin n, α i) := Finset.prod_pow_eq_pow_sum Finset.univ α ‖u‖
          _ = ‖u‖ ^ k := by rw [hsum_nat]
    _ = (∑ d ∈ p.support, ‖p.coeff d‖) * ‖u‖ ^ k := (Finset.sum_mul _ _ _).symm

/-- Canonical `Poly (Fin n)` representing the homogeneous holomorphic quadratic form
`u ↦ ∑ j, ∑ k, c j k * u j * u k`. -/
noncomputable def quadFormPoly {n : ℕ} (c : Fin n → Fin n → ℂ) : Poly (Fin n) :=
  ∑ j : Fin n, ∑ k : Fin n, MvPolynomial.C (c j k) * Poly.z j * Poly.z k

@[simp] theorem quadFormPoly_toFn {n : ℕ} (c : Fin n → Fin n → ℂ) (u : Cn n) :
    (quadFormPoly c).toFn u = ∑ j : Fin n, ∑ k : Fin n, c j k * u j * u k := by
  simp [quadFormPoly, Poly.toFn, Poly.zeval, Poly.z]

theorem quadFormPoly_isHolomorphic {n : ℕ} (c : Fin n → Fin n → ℂ) :
    (quadFormPoly c).IsHolomorphic := by
  intro α β hne
  unfold quadFormPoly Poly.zcoeff at hne
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [MvPolynomial.coeff_sum] at hj
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have hterm : MvPolynomial.C (c j k) * Poly.z j * Poly.z k =
      MvPolynomial.monomial (Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inl k) 1) (c j k) := by
    simp [Poly.z, MvPolynomial.X, MvPolynomial.C_mul_monomial]
  rw [hterm, MvPolynomial.coeff_monomial] at hk
  split_ifs at hk with heq
  · funext i
    have hi := congrArg (fun d => d (Sum.inr i)) heq.symm
    simpa [Poly.biIdx_inr] using hi
  · exact absurd rfl hk

theorem quadFormPoly_isHomog {n : ℕ} (c : Fin n → Fin n → ℂ) :
    Poly.IsHomog (fun _ => 1) 2 (quadFormPoly c) := by
  unfold quadFormPoly
  have hz : ∀ m : Fin n, Poly.IsHomog (fun _ => 1) 1 (Poly.z m : Poly (Fin n)) := by
    intro m
    have hzm : (Poly.z m : Poly (Fin n)) = Poly.zmono (Pi.single m 1) 0 := by
      simp [Poly.z, Poly.zmono, MvPolynomial.X]
      ext x
      cases x with
      | inl i => simp [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm]
      | inr i => simp [Poly.biIdx_inr]
    have hwt : wt (fun _ : Fin n => (1 : ℝ)) (Pi.single m 1) 0 = 1 := by
      simp [wt, Pi.single_apply]
    have hzm_hom := Poly.isHomog_zmono (fun _ : Fin n => (1 : ℝ)) (Pi.single m 1) 0
    rwa [hwt, ← hzm] at hzm_hom
  have hsum1 : ∀ j : Fin n,
      Poly.IsHomog (fun _ => 1) 2 (∑ k : Fin n, MvPolynomial.C (c j k) * Poly.z j * Poly.z k) := by
    intro j
    refine Finset.sum_induction _ (fun p : Poly (Fin n) => Poly.IsHomog (fun _ => 1) 2 p)
      (fun _ _ hp hq => Poly.IsHomog.add hp hq) (Poly.isHomog_zero _ _) fun k _ => ?_
    have hc : Poly.IsHomog (fun _ => 1) 0 (MvPolynomial.C (c j k) : Poly (Fin n)) :=
      MvPolynomial.isWeightedHomogeneous_C _ _
    have hmul := Poly.IsHomog.mul (Poly.IsHomog.mul hc (hz j)) (hz k)
    rwa [show (0 : ℝ) + 1 + 1 = 2 by norm_num] at hmul
  exact Finset.sum_induction _ (fun p : Poly (Fin n) => Poly.IsHomog (fun _ => 1) 2 p)
    (fun _ _ hp hq => Poly.IsHomog.add hp hq) (Poly.isHomog_zero _ _) fun j _ => hsum1 j

/-- General quadratic-order holomorphic shear theorem: if `q : Cn n → ℂ` is holomorphic on an open
neighbourhood `U` of `0` with `‖q u‖ ≤ M * ‖u‖ ^ 2` on `U` (`M ≥ 0`), then `F u = u + q u • Cn.e i₀`
restricts to a biholomorphism between open neighbourhoods `V ⊆ U` and `V'` of `0`, and its
holomorphic inverse `Ψ` satisfies `Ψ 0 = 0`, `fderiv ℂ Ψ 0 = id`, `Ψ ζ - ζ = -(q (Ψ ζ)) • Cn.e i₀`
on `V'`, `(fun ζ => Ψ ζ - ζ) =O[nhds 0] (fun ζ => ‖ζ‖ ^ 2)`, and `‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2` on `V'`. -/
theorem holomorphic_shear_biholomorph {n : ℕ} (i₀ : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    (h0U : (0 : Cn n) ∈ U) {q : Cn n → ℂ} (hq : DifferentiableOn ℂ q U)
    {M : ℝ} (hM : 0 ≤ M) (hq_bound : ∀ u ∈ U, ‖q u‖ ≤ M * ‖u‖ ^ 2) :
    let F : Cn n → Cn n := fun u => u + q u • Cn.e i₀
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ (0 : Cn n) ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ (0 : Cn n) ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      Ψ 0 = 0 ∧ fderiv ℂ Ψ 0 = ContinuousLinearMap.id ℂ (Cn n) ∧
      (∀ u ∈ V, Ψ (F u) = u) ∧ (∀ ζ ∈ V', F (Ψ ζ) = ζ) ∧
      (∀ ζ ∈ V', Ψ ζ - ζ = -(q (Ψ ζ)) • Cn.e i₀) ∧
      (∀ ζ ∈ V', ∀ j : Fin n, j ≠ i₀ → Ψ ζ j = ζ j) ∧
      ((fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2) ∧
      ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
  intro F
  have hq0 : q 0 = 0 := by
    have h0 := hq_bound 0 h0U
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      norm_le_zero_iff] at h0
    exact h0
  have hF0 : F 0 = 0 := by simp [F, hq0]
  have hNorm_e : ‖(Cn.e i₀ : Cn n)‖ = 1 := by
    simp [Cn.e]
  have hF_fderiv0 : HasFDerivAt F (ContinuousLinearMap.id ℂ (Cn n)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsimp : (fun h : Cn n => F (0 + h) - F 0 - (ContinuousLinearMap.id ℂ (Cn n)) h) =
        fun h => q h • (Cn.e i₀ : Cn n) := by
      funext h
      simp [F, hF0]
    rw [hsimp, Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < ε / (M + 1) := div_pos hε (by linarith)
    filter_upwards [hU.mem_nhds h0U, Metric.ball_mem_nhds (0 : Cn n) hδ] with u huU huB
    have hu_norm : ‖u‖ < ε / (M + 1) := by simpa [Metric.mem_ball, dist_zero_right] using huB
    rw [norm_smul, hNorm_e, mul_one]
    calc ‖q u‖ ≤ M * ‖u‖ ^ 2 := hq_bound u huU
      _ = (M * ‖u‖) * ‖u‖ := by ring
      _ ≤ (M * (ε / (M + 1))) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_norm.le hM) (norm_nonneg u)
      _ ≤ ε * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
          have hM1 : 0 < M + 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hM1]
          linarith
  have hF_hol : DifferentiableOn ℂ F U :=
    differentiableOn_id.add (hq.smul_const (Cn.e i₀))
  have hBij0 : Function.Bijective (fderiv ℂ F 0) := by
    rw [hF_fderiv0.fderiv]
    exact Function.bijective_id
  obtain ⟨V₁, V₁', Ψ, hV₁, h0V₁, hV₁U, hV₁', hF0V₁', _, hBi₁, _, hΨ₁, _, hMΨ₁,
    hLeft₁, hRight₁, hInv₁⟩ :=
    holomorphic_inverse_function_of_bijective hU h0U hF_hol hBij0
  have h0V₁' : (0 : Cn n) ∈ V₁' := by rwa [hF0] at hF0V₁'
  have hΨ0 : Ψ 0 = 0 := by
    have := hLeft₁ 0 h0V₁
    rwa [hF0] at this
  have hΨ_fderiv0_eq : fderiv ℂ Ψ 0 = ContinuousLinearMap.id ℂ (Cn n) := by
    have h1 := (hInv₁ 0 h0V₁).2.2.1
    rw [hF0, hF_fderiv0.fderiv] at h1
    rw [h1]
    exact (clmInv_eq_of_comp_eq_id rfl rfl).2
  have hΨ_diff0 : DifferentiableAt ℂ Ψ 0 := hΨ₁.differentiableAt (hV₁'.mem_nhds h0V₁')
  have hΨ_has0 : HasFDerivAt Ψ (ContinuousLinearMap.id ℂ (Cn n)) 0 := by
    rw [← hΨ_fderiv0_eq]
    exact hΨ_diff0.hasFDerivAt
  have hnhds_lip : ∀ᶠ ζ in nhds (0 : Cn n), ‖Ψ ζ - ζ‖ ≤ ‖ζ‖ := by
    have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hΨ_has0
    have h1 := Asymptotics.isLittleO_iff.mp ho zero_lt_one
    filter_upwards [h1] with ζ hζ
    simpa [hΨ0] using hζ
  obtain ⟨W₀, hW₀_sub, hW₀_open, h0W₀⟩ := mem_nhds_iff.mp hnhds_lip
  let V' : Set (Cn n) := V₁' ∩ W₀
  have hV'_open : IsOpen V' := hV₁'.inter hW₀_open
  have h0V' : (0 : Cn n) ∈ V' := ⟨h0V₁', h0W₀⟩
  have hV'_sub : V' ⊆ V₁' := Set.inter_subset_left
  obtain ⟨hV_open, _⟩ := hBi₁.restr_target hV'_open hV'_sub
  let V : Set (Cn n) := V₁ ∩ F ⁻¹' V'
  have h0V : (0 : Cn n) ∈ V := ⟨h0V₁, by simp [hF0, h0V']⟩
  have hVU : V ⊆ U := Set.inter_subset_left.trans hV₁U
  have hMF : Set.MapsTo F V V' := fun _ hu => hu.2
  have hMΨ : Set.MapsTo Ψ V' V := fun ζ hζ =>
    ⟨hMΨ₁ (hV'_sub hζ), by show F (Ψ ζ) ∈ V'; rw [hRight₁ ζ (hV'_sub hζ)]; exact hζ⟩
  have hLeft : ∀ u ∈ V, Ψ (F u) = u := fun u hu => hLeft₁ u hu.1
  have hRight : ∀ ζ ∈ V', F (Ψ ζ) = ζ := fun ζ hζ => hRight₁ ζ (hV'_sub hζ)
  have hΨV' : DifferentiableOn ℂ Ψ V' := hΨ₁.mono hV'_sub
  have hBiF : IsBiholomorphOn F V V' :=
    ⟨hV_open, hV'_open, hF_hol.mono hVU, hMF, Ψ, hΨV', hMΨ, hLeft, hRight⟩
  have hDiffEq : ∀ ζ ∈ V', Ψ ζ - ζ = -(q (Ψ ζ)) • Cn.e i₀ := by
    intro ζ hζ
    have hr : Ψ ζ + q (Ψ ζ) • Cn.e i₀ = ζ := hRight ζ hζ
    calc Ψ ζ - ζ = Ψ ζ - (Ψ ζ + q (Ψ ζ) • Cn.e i₀) := by rw [hr]
      _ = -(q (Ψ ζ) • Cn.e i₀) := sub_add_cancel_left _ _
      _ = -(q (Ψ ζ)) • Cn.e i₀ := (neg_smul _ _).symm
  have hCoordEq : ∀ ζ ∈ V', ∀ j : Fin n, j ≠ i₀ → Ψ ζ j = ζ j := by
    intro ζ hζ j hj
    have hd := congrArg (fun v : Cn n => v j) (hDiffEq ζ hζ)
    have hsub : (Ψ ζ - ζ) j = Ψ ζ j - ζ j := rfl
    have hsm : (-(q (Ψ ζ)) • (Cn.e i₀ : Cn n)) j = -(q (Ψ ζ)) * (Cn.e i₀ : Cn n) j := rfl
    rw [hsub, hsm] at hd
    simp only [Cn.e_apply, hj, ↓reduceIte, mul_zero, sub_eq_zero] at hd
    exact hd
  let C : ℝ := 4 * M + 1
  have hC_pos : 0 < C := by positivity
  have hBound : ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
    intro ζ hζ
    have hlip : ‖Ψ ζ‖ ≤ 2 * ‖ζ‖ := by
      have hw : ‖Ψ ζ - ζ‖ ≤ ‖ζ‖ := hW₀_sub hζ.2
      have htri : ‖Ψ ζ‖ ≤ ‖Ψ ζ - ζ‖ + ‖ζ‖ := by
        calc ‖Ψ ζ‖ = ‖(Ψ ζ - ζ) + ζ‖ := by rw [sub_add_cancel]
          _ ≤ ‖Ψ ζ - ζ‖ + ‖ζ‖ := norm_add_le _ _
      linarith
    have hΨ_in_U : Ψ ζ ∈ U := hVU (hMΨ hζ)
    calc ‖Ψ ζ - ζ‖ = ‖-(q (Ψ ζ)) • (Cn.e i₀ : Cn n)‖ := by rw [hDiffEq ζ hζ]
      _ = ‖q (Ψ ζ)‖ := by rw [norm_smul, norm_neg, hNorm_e, mul_one]
      _ ≤ M * ‖Ψ ζ‖ ^ 2 := hq_bound (Ψ ζ) hΨ_in_U
      _ ≤ M * (2 * ‖ζ‖) ^ 2 := by
          gcongr
      _ = (4 * M) * ‖ζ‖ ^ 2 := by ring
      _ ≤ (4 * M + 1) * ‖ζ‖ ^ 2 := by
          gcongr
          linarith
  have hBigO : (fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hV'_open.mem_nhds h0V'] with ζ hζ
    simpa [Real.norm_of_nonneg (sq_nonneg ‖ζ‖)] using hBound ζ hζ
  exact ⟨V, V', Ψ, hV_open, h0V, hVU, hV'_open, h0V', hBiF, hΨV', hMF, hMΨ, hΨ0, hΨ_fderiv0_eq,
    hLeft, hRight, hDiffEq, hCoordEq, hBigO, C, hC_pos, hBound⟩

/-- Specialization of `holomorphic_shear_biholomorph` to any holomorphic homogeneous quadratic
polynomial `q : Poly (Fin n)` (`q.IsHolomorphic`, `q.IsHomog (fun _ => 1) 2`) and basis direction
`Cn.e i₀`, inside any open neighbourhood `U` of `0`. -/
theorem holomorphic_quadratic_shear_biholomorph {n : ℕ} (i₀ : Fin n)
    {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    {q : Poly (Fin n)} (hq_hol : q.IsHolomorphic) (hq_hom : q.IsHomog (fun _ => 1) 2) :
    let F : Cn n → Cn n := fun u => u + q.toFn u • Cn.e i₀
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ (0 : Cn n) ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ (0 : Cn n) ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      Ψ 0 = 0 ∧ fderiv ℂ Ψ 0 = ContinuousLinearMap.id ℂ (Cn n) ∧
      (∀ u ∈ V, Ψ (F u) = u) ∧ (∀ ζ ∈ V', F (Ψ ζ) = ζ) ∧
      (∀ ζ ∈ V', Ψ ζ - ζ = -(q.toFn (Ψ ζ)) • Cn.e i₀) ∧
      (∀ ζ ∈ V', ∀ j : Fin n, j ≠ i₀ → Ψ ζ j = ζ j) ∧
      ((fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2) ∧
      ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 :=
  holomorphic_shear_biholomorph i₀ hU h0U hq_hol.differentiable_toFn.differentiableOn
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun u _ => hq_hol.norm_toFn_le_of_isHomog_nat (k := 2) (by simpa using hq_hom) u)

/-- Direct coordinate quadratic-form version of `holomorphic_quadratic_shear_biholomorph` for
`q u = ∑ j, ∑ k, c j k * u j * u k` (matching Step 4 of `c84:aux:W1-low-multitype` directly without
constructing a `Poly`). -/
theorem holomorphic_quadForm_shear_biholomorph {n : ℕ} (i₀ : Fin n)
    {U : Set (Cn n)} (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U)
    (c : Fin n → Fin n → ℂ) :
    let q : Cn n → ℂ := fun u => ∑ j : Fin n, ∑ k : Fin n, c j k * u j * u k
    let F : Cn n → Cn n := fun u => u + q u • Cn.e i₀
    ∃ V V' : Set (Cn n), ∃ Ψ : Cn n → Cn n,
      IsOpen V ∧ (0 : Cn n) ∈ V ∧ V ⊆ U ∧
      IsOpen V' ∧ (0 : Cn n) ∈ V' ∧
      IsBiholomorphOn F V V' ∧
      DifferentiableOn ℂ Ψ V' ∧ Set.MapsTo F V V' ∧ Set.MapsTo Ψ V' V ∧
      Ψ 0 = 0 ∧ fderiv ℂ Ψ 0 = ContinuousLinearMap.id ℂ (Cn n) ∧
      (∀ u ∈ V, Ψ (F u) = u) ∧ (∀ ζ ∈ V', F (Ψ ζ) = ζ) ∧
      (∀ ζ ∈ V', Ψ ζ - ζ = -(q (Ψ ζ)) • Cn.e i₀) ∧
      (∀ ζ ∈ V', ∀ j : Fin n, j ≠ i₀ → Ψ ζ j = ζ j) ∧
      ((fun ζ => Ψ ζ - ζ) =O[nhds 0] fun ζ => ‖ζ‖ ^ 2) ∧
      ∃ C > 0, ∀ ζ ∈ V', ‖Ψ ζ - ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
  simpa only [quadFormPoly_toFn] using
    holomorphic_quadratic_shear_biholomorph i₀ hU h0U
      (quadFormPoly_isHolomorphic c) (quadFormPoly_isHomog c)

end HolomorphicPolyAndQuadraticShear

end Catlin

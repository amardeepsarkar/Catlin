import Mathlib
import Catlin.Core.Forms
import Catlin.Standard.Algebra.GramSchmidt

/-!
# Catlin.Standard.Algebra.HermitianExterior

Induced Hermitian structure on `Λ^{p,q} = Λ^p E^* ⊗ Λ^q Ē^*`, Cauchy–Binet congruence and unitary
invariance, basis independence, uniqueness, coordinate-permutation pullback isometry, and smooth
(`C^k`, in particular `C^∞`) parametric dependence.

Supports `Catlin.Cited.hermitianExterior` (`found:hermitian-exterior`) and its downstream users:
* `c87:def:W5-forms` (`Catlin/C87/W5a/Forms.lean`)
* `pde:def:frame-coefficients` (`Catlin/C87/W5a/FrameCoeff.lean`)
* `pde:lem:car` (`Catlin/C87/W5a/Car.lean`)
* `c83:aux:W9-def-equiv` (`Catlin/C83/W9a/DefEquiv.lean`)
* `c87:aux:W8-permute` (`Catlin/C87/W8c/PermuteCoordinates.lean`)
as well as `c83:aux:W9-pullback` (`Catlin/C83/W9a/UnitaryPullback.lean`) and
`found:exterior-algebra-contraction` (a).

## Definitional (`rfl`) compatibility with `C87` and `C83.W9`

Without importing `Catlin.C87` or `Catlin.C83`, all shared primitives are **definitionally (`rfl`)
equal** to their chapter counterparts:
* `hermInner`, `hermNormSq`, `hermNorm` (from `Catlin.Standard.Algebra.GramSchmidt`) `= rfl`
  `Catlin.C87.metricInnerAt`, `metricNormSqAt`, `metricNormAt`.
* `covectorPair`, `covectorInner`, `covectorNormSq`, `covectorNorm`, `coframeMatrix`,
  `dualFrameAt`, `dualCoframeAt`, `IsOrthonormalCoframeAt` `= rfl` `Catlin.C83.W9.*`.
* `frameMatrix`, `IsOrthonormalAt`, `exteriorMap`, `frameCoeff`, `ofFrameCoeff`, `orthoInner`
  `= rfl` `Catlin.C87.*`.
* `exteriorInner`, `exteriorNormSq`, `exteriorNorm` `= rfl`
  `Catlin.C87.fiberMetricInner`, `fiberMetricNormSq`, `fiberMetricNorm`.
* `permMatrix` `= rfl` the permutation matrix `P` in `Catlin.C87.W8.permuteCoordinates`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder BigOperators

namespace Catlin.Standard.Algebra

/-! ## 1. Dual covectors, frames, dual coframes, and `(1,0)` metric duality -/

section FramesAndCoframes

variable {n : ℕ}

/-- Canonical bilinear pairing `α(X) = ∑_i α_i X^i` between a `(1,0)`-covector `α` and a
`(1,0)`-vector `X` on `ℂⁿ` (definitionally equal to `Catlin.C83.W9.covectorPair`). -/
def covectorPair (α X : Cn n) : ℂ :=
  ∑ i : Fin n, α i * X i

/-- Dual Hermitian inner product `g^*(α, β) = ∑_{i,k} (G⁻¹)ᵀ_{ik} α_i conj(β_k)` on `(ℂⁿ)^* ≅ ℂⁿ`,
`ℂ`-linear in `α` and conjugate-linear in `β` (definitionally equal to
`Catlin.C83.W9.covectorInnerAt`). -/
noncomputable def covectorInner (G : Matrix (Fin n) (Fin n) ℂ) (α β : Cn n) : ℂ :=
  hermInner (G⁻¹).transpose α β

/-- Squared dual Hermitian norm `|α|_{g^*}² = Re g^*(α, α)` (definitionally equal to
`Catlin.C83.W9.covectorNormSqAt`). -/
noncomputable def covectorNormSq (G : Matrix (Fin n) (Fin n) ℂ) (α : Cn n) : ℝ :=
  hermNormSq (G⁻¹).transpose α

/-- Dual Hermitian norm `|α|_{g^*} = √(Re g^*(α, α))` (definitionally equal to
`Catlin.C83.W9.covectorNormAt`). -/
noncomputable def covectorNorm (G : Matrix (Fin n) (Fin n) ℂ) (α : Cn n) : ℝ :=
  hermNorm (G⁻¹).transpose α

/-- Column matrix `M_{ia} = (L_a)_i` of an `n`-tuple `L` of `(1,0)`-vectors (definitionally equal
to `Catlin.C87.frameMatrix`). -/
def frameMatrix (L : Fin n → Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i a => L a i

/-- Row matrix `A_{ai} = (om_a)_i` of an `n`-tuple `om` of `(1,0)`-covectors (definitionally equal
to `Catlin.C83.W9.coframeMatrix`). -/
def coframeMatrix (om : Fin n → Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  fun a i => om a i

/-- Dual `(1,0)`-coframe `ω_a = ∑_i ((frameMatrix L)⁻¹)_{ai} dz_i` associated to `L`
(definitionally equal to `Catlin.C83.W9.dualCoframeAt`). -/
noncomputable def dualCoframeAt (L : Fin n → Cn n) : Fin n → Cn n :=
  fun a => Cn.mk fun i => (frameMatrix L)⁻¹ a i

/-- Dual `(1,0)`-frame `L_b = ∑_i ((coframeMatrix om)⁻¹)_{ib} ∂_{z_i}` associated to `om`
(definitionally equal to `Catlin.C83.W9.dualFrameAt`). -/
noncomputable def dualFrameAt (om : Fin n → Cn n) : Fin n → Cn n :=
  fun b => Cn.mk fun i => (coframeMatrix om)⁻¹ i b

/-- Pointwise `G`-orthonormality `g(L_a, L_b) = δ_{ab}` of `L : Fin n → Cn n` (definitionally
equal to `Catlin.C87.IsOrthonormalAt`). -/
def IsOrthonormalAt (G : Matrix (Fin n) (Fin n) ℂ) (L : Fin n → Cn n) : Prop :=
  ∀ a b : Fin n, hermInner G (L a) (L b) = if a = b then 1 else 0

/-- Pointwise dual-metric `G`-orthonormality `g^*(ω_a, ω_b) = δ_{ab}` of `om : Fin n → Cn n`
(definitionally equal to `Catlin.C83.W9.IsOrthonormalCoframeAt`). -/
def IsOrthonormalCoframeAt (G : Matrix (Fin n) (Fin n) ℂ) (om : Fin n → Cn n) : Prop :=
  ∀ a b : Fin n, covectorInner G (om a) (om b) = if a = b then 1 else 0

/-- Duality relation `ω_a(L_b) = δ_{ab}` between a frame `L` and a coframe `om`. -/
def IsDualCoframeAt (L om : Fin n → Cn n) : Prop :=
  ∀ a b : Fin n, covectorPair (om a) (L b) = if a = b then 1 else 0

@[simp] theorem frameMatrix_coord : frameMatrix (Cn.e : Fin n → Cn n) = 1 := by
  ext i a
  simp [frameMatrix, Cn.e, Matrix.one_apply]

@[simp] theorem coframeMatrix_coord : coframeMatrix (Cn.e : Fin n → Cn n) = 1 := by
  ext a i
  simp [coframeMatrix, Cn.e, Matrix.one_apply, eq_comm]

theorem coframeMatrix_dualCoframeAt (L : Fin n → Cn n) :
    coframeMatrix (dualCoframeAt L) = (frameMatrix L)⁻¹ := by
  ext a i
  rfl

theorem frameMatrix_dualFrameAt (om : Fin n → Cn n) :
    frameMatrix (dualFrameAt om) = (coframeMatrix om)⁻¹ := by
  ext i b
  rfl

theorem map_conj_one : (1 : Matrix (Fin n) (Fin n) ℂ).map conj = 1 := by
  ext i a
  by_cases hia : i = a <;> simp [Matrix.one_apply, hia]

theorem det_map_conj (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.map conj).det = conj M.det :=
  (RingHom.map_det (starRingEnd ℂ) M).symm

theorem isUnit_det_map_conj {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M.det) :
    IsUnit (M.map conj).det := by
  rw [det_map_conj]
  exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (RingHom.injective _) |>.mpr h.ne_zero)

theorem map_conj_nonsing_inv {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det) :
    (M⁻¹).map conj = (M.map conj)⁻¹ := by
  have hMm : IsUnit (M.map conj).det := isUnit_det_map_conj hM
  have hprod : M.map conj * (M⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM, map_conj_one]
  calc (M⁻¹).map conj
      = ((M.map conj)⁻¹ * M.map conj) * (M⁻¹).map conj := by
          rw [Matrix.nonsing_inv_mul _ hMm, Matrix.one_mul]
    _ = (M.map conj)⁻¹ * (M.map conj * (M⁻¹).map conj) := by rw [Matrix.mul_assoc]
    _ = (M.map conj)⁻¹ := by rw [hprod, Matrix.mul_one]

theorem transpose_map_conj (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.map conj).transpose = M.conjTranspose := by
  ext i j
  rfl

theorem transpose_conjTranspose (M : Matrix (Fin n) (Fin n) ℂ) :
    M.conjTranspose.transpose = M.map conj := by
  ext i j
  rfl

theorem conjTranspose_map_conj (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.map conj).conjTranspose = M.transpose := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem isDualCoframeAt_iff_matrix (L om : Fin n → Cn n) :
    IsDualCoframeAt L om ↔ coframeMatrix om * frameMatrix L = 1 := by
  have hentry : ∀ a b : Fin n,
      (coframeMatrix om * frameMatrix L) a b = covectorPair (om a) (L b) := by
    intro a b
    simp [Matrix.mul_apply, coframeMatrix, frameMatrix, covectorPair]
  constructor
  · intro h
    ext a b
    rw [hentry, h a b, Matrix.one_apply]
  · intro h a b
    rw [← hentry, congrFun (congrFun h a) b, Matrix.one_apply]

theorem isDualCoframeAt_coord : IsDualCoframeAt (Cn.e : Fin n → Cn n) Cn.e := by
  rw [isDualCoframeAt_iff_matrix, coframeMatrix_coord, frameMatrix_coord, Matrix.mul_one]

theorem isDualCoframeAt_dualCoframeAt {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0) :
    IsDualCoframeAt L (dualCoframeAt L) := by
  rw [isDualCoframeAt_iff_matrix, coframeMatrix_dualCoframeAt]
  exact Matrix.nonsing_inv_mul _ hdet.isUnit

theorem isDualCoframeAt_dualFrameAt {om : Fin n → Cn n} (hdet : (coframeMatrix om).det ≠ 0) :
    IsDualCoframeAt (dualFrameAt om) om := by
  rw [isDualCoframeAt_iff_matrix, frameMatrix_dualFrameAt]
  exact Matrix.mul_nonsing_inv _ hdet.isUnit

theorem IsDualCoframeAt.det_frameMatrix_ne_zero {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : (frameMatrix L).det ≠ 0 := by
  have hd := congrArg Matrix.det ((isDualCoframeAt_iff_matrix L om).mp h)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

theorem IsDualCoframeAt.det_coframeMatrix_ne_zero {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : (coframeMatrix om).det ≠ 0 := by
  have hd := congrArg Matrix.det ((isDualCoframeAt_iff_matrix L om).mp h)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul] at hd
  exact zero_ne_one hd

theorem IsDualCoframeAt.coframeMatrix_eq_inv {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : coframeMatrix om = (frameMatrix L)⁻¹ := by
  have hm := (isDualCoframeAt_iff_matrix L om).mp h
  have hdet : IsUnit (frameMatrix L).det := h.det_frameMatrix_ne_zero.isUnit
  calc coframeMatrix om
      = coframeMatrix om * (frameMatrix L * (frameMatrix L)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (coframeMatrix om * frameMatrix L) * (frameMatrix L)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = (frameMatrix L)⁻¹ := by rw [hm, Matrix.one_mul]

theorem IsDualCoframeAt.eq_dualCoframeAt {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : om = dualCoframeAt L := by
  funext a
  apply Cn.ext
  intro i
  exact congrFun (congrFun h.coframeMatrix_eq_inv a) i

theorem IsDualCoframeAt.frameMatrix_eq_inv {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : frameMatrix L = (coframeMatrix om)⁻¹ := by
  have hm := (isDualCoframeAt_iff_matrix L om).mp h
  have hdet : IsUnit (coframeMatrix om).det := h.det_coframeMatrix_ne_zero.isUnit
  calc frameMatrix L
      = ((coframeMatrix om)⁻¹ * coframeMatrix om) * frameMatrix L := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (coframeMatrix om)⁻¹ * (coframeMatrix om * frameMatrix L) := by
          rw [Matrix.mul_assoc]
    _ = (coframeMatrix om)⁻¹ := by rw [hm, Matrix.mul_one]

theorem IsDualCoframeAt.eq_dualFrameAt {L om : Fin n → Cn n}
    (h : IsDualCoframeAt L om) : L = dualFrameAt om := by
  funext b
  apply Cn.ext
  intro i
  exact congrFun (congrFun h.frameMatrix_eq_inv i) b

theorem isOrthonormalAt_one_coord : IsOrthonormalAt (1 : Matrix (Fin n) (Fin n) ℂ) Cn.e := by
  intro a b
  rw [hermInner_one, Fintype.sum_eq_single a]
  · by_cases hab : a = b <;> simp [Cn.e, hab]
  · intro j hja
    simp [Cn.e, hja]

theorem isOrthonormalAt_iff_matrix (G : Matrix (Fin n) (Fin n) ℂ) (L : Fin n → Cn n) :
    IsOrthonormalAt G L ↔
      (frameMatrix L).transpose * G * (frameMatrix L).map conj = 1 := by
  have hentry : ∀ a b : Fin n,
      ((frameMatrix L).transpose * G * (frameMatrix L).map conj) a b =
        hermInner G (L a) (L b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, frameMatrix, hermInner]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro h
    ext a b
    rw [hentry a b, h a b, Matrix.one_apply]
  · intro h a b
    rw [← hentry a b, congrFun (congrFun h a) b, Matrix.one_apply]

theorem isOrthonormalCoframeAt_iff_matrix (G : Matrix (Fin n) (Fin n) ℂ) (om : Fin n → Cn n) :
    IsOrthonormalCoframeAt G om ↔
      coframeMatrix om * (G⁻¹).transpose * (coframeMatrix om).conjTranspose = 1 := by
  have hentry : ∀ a b : Fin n,
      (coframeMatrix om * (G⁻¹).transpose * (coframeMatrix om).conjTranspose) a b =
        covectorInner G (om a) (om b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, coframeMatrix,
      covectorInner, hermInner]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro h
    ext a b
    rw [hentry a b, h a b, Matrix.one_apply]
  · intro h a b
    rw [← hentry a b, congrFun (congrFun h a) b, Matrix.one_apply]

theorem IsOrthonormalAt.det_frameMatrix_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    (frameMatrix L).det ≠ 0 := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalAt.det_G_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    G.det ≠ 0 := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalAt.inv_G_eq {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    G⁻¹ = (frameMatrix L).map conj * (frameMatrix L).transpose := by
  set M := frameMatrix L
  have hm : M.transpose * G * M.map conj = 1 := (isOrthonormalAt_iff_matrix G L).mp h
  have hdetMT : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]
    exact h.det_frameMatrix_ne_zero.isUnit
  have hdetG : IsUnit G.det := h.det_G_ne_zero.isUnit
  calc G⁻¹
      = G⁻¹ * ((M.transpose)⁻¹ * M.transpose) := by
          rw [Matrix.nonsing_inv_mul _ hdetMT, Matrix.mul_one]
    _ = G⁻¹ * (M.transpose)⁻¹ * 1 * M.transpose := by
          simp [Matrix.mul_assoc]
    _ = G⁻¹ * (M.transpose)⁻¹ * (M.transpose * G * M.map conj) * M.transpose := by
          rw [hm]
    _ = G⁻¹ * ((M.transpose)⁻¹ * M.transpose) * G * M.map conj * M.transpose := by
          simp only [Matrix.mul_assoc]
    _ = (G⁻¹ * G) * M.map conj * M.transpose := by
          rw [Matrix.nonsing_inv_mul _ hdetMT, Matrix.mul_one]
    _ = M.map conj * M.transpose := by
          rw [Matrix.nonsing_inv_mul _ hdetG, Matrix.one_mul]

theorem IsOrthonormalAt.transpose_inv_G_eq {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    (G⁻¹).transpose = frameMatrix L * (frameMatrix L).conjTranspose := by
  rw [h.inv_G_eq, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_map_conj]

theorem IsOrthonormalAt.isDualCoframeAt_dualCoframeAt {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (h : IsOrthonormalAt G L) :
    IsDualCoframeAt L (dualCoframeAt L) :=
  Standard.Algebra.isDualCoframeAt_dualCoframeAt h.det_frameMatrix_ne_zero

theorem IsOrthonormalAt.isOrthonormalCoframeAt_of_dual {G : Matrix (Fin n) (Fin n) ℂ}
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om) :
    IsOrthonormalCoframeAt G om := by
  rw [isOrthonormalCoframeAt_iff_matrix, hdual.coframeMatrix_eq_inv, hL.transpose_inv_G_eq]
  set M := frameMatrix L
  have hdetM : IsUnit M.det := hL.det_frameMatrix_ne_zero.isUnit
  have hconj : M⁻¹ * M * (M.conjTranspose * (M⁻¹).conjTranspose) = 1 := by
    rw [Matrix.nonsing_inv_mul _ hdetM, ← Matrix.conjTranspose_mul,
      Matrix.nonsing_inv_mul _ hdetM, Matrix.conjTranspose_one, Matrix.mul_one]
  calc M⁻¹ * (M * M.conjTranspose) * (M⁻¹).conjTranspose
      = M⁻¹ * M * (M.conjTranspose * (M⁻¹).conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = 1 := hconj

theorem IsOrthonormalAt.isOrthonormalCoframeAt_dualCoframeAt {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) :
    IsOrthonormalCoframeAt G (dualCoframeAt L) :=
  hL.isOrthonormalCoframeAt_of_dual hL.isDualCoframeAt_dualCoframeAt

theorem IsOrthonormalCoframeAt.det_coframeMatrix_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {om : Fin n → Cn n} (h : IsOrthonormalCoframeAt G om) :
    (coframeMatrix om).det ≠ 0 := by
  have hm := (isOrthonormalCoframeAt_iff_matrix G om).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalCoframeAt.isOrthonormalAt_of_dual {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) {L om : Fin n → Cn n} (hom : IsOrthonormalCoframeAt G om)
    (hdual : IsDualCoframeAt L om) :
    IsOrthonormalAt G L := by
  rw [isOrthonormalAt_iff_matrix, hdual.frameMatrix_eq_inv]
  have hm := (isOrthonormalCoframeAt_iff_matrix G om).mp hom
  set A := coframeMatrix om
  have hdetA : IsUnit A.det := hom.det_coframeMatrix_ne_zero.isUnit
  have hdetAC : IsUnit A.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdetA.ne_zero)
  have hGinvT : (G⁻¹).transpose = A⁻¹ * (A.conjTranspose)⁻¹ := by
    calc (G⁻¹).transpose
        = (A⁻¹ * A) * (G⁻¹).transpose * (A.conjTranspose * (A.conjTranspose)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hdetA, Matrix.mul_nonsing_inv _ hdetAC,
              Matrix.one_mul, Matrix.mul_one]
      _ = A⁻¹ * (A * (G⁻¹).transpose * A.conjTranspose) * (A.conjTranspose)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A.conjTranspose)⁻¹ := by rw [hm, Matrix.mul_one]
  have hG_eq : G = A.transpose * A.map conj := by
    have hGinv : G⁻¹ = ((A.conjTranspose)⁻¹).transpose * (A⁻¹).transpose := by
      have ht := congrArg Matrix.transpose hGinvT
      rwa [Matrix.transpose_transpose, Matrix.transpose_mul] at ht
    have hprod : G⁻¹ * (A.transpose * A.map conj) = 1 := by
      have h1 : ((A.conjTranspose)⁻¹).transpose = (A.map conj)⁻¹ := by
        rw [← transpose_map_conj, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      rw [hGinv, h1]
      have hdetAm : IsUnit (A.map conj).det := isUnit_det_map_conj hdetA
      have hdetAT : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
      calc (A.map conj)⁻¹ * (A⁻¹).transpose * (A.transpose * A.map conj)
          = (A.map conj)⁻¹ * ((A⁻¹).transpose * A.transpose) * A.map conj := by
              simp only [Matrix.mul_assoc]
        _ = (A.map conj)⁻¹ * (A * A⁻¹).transpose * A.map conj := by
              rw [← Matrix.transpose_mul]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.transpose_one, Matrix.mul_one,
                Matrix.nonsing_inv_mul _ hdetAm]
    calc G = G * (G⁻¹ * (A.transpose * A.map conj)) := by rw [hprod, Matrix.mul_one]
      _ = (G * G⁻¹) * (A.transpose * A.map conj) := by rw [Matrix.mul_assoc]
      _ = A.transpose * A.map conj := by rw [Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
  rw [hG_eq]
  have hdetAm : IsUnit (A.map conj).det := isUnit_det_map_conj hdetA
  calc (A⁻¹).transpose * (A.transpose * A.map conj) * (A⁻¹).map conj
      = ((A⁻¹).transpose * A.transpose) * (A.map conj * (A⁻¹).map conj) := by
          simp only [Matrix.mul_assoc]
    _ = (A * A⁻¹).transpose * (A.map conj * (A.map conj)⁻¹) := by
          rw [← Matrix.transpose_mul, map_conj_nonsing_inv hdetA]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.transpose_one,
            Matrix.mul_nonsing_inv _ hdetAm, Matrix.one_mul]

/-- Any positive definite Hermitian matrix `G` admits a `G`-orthonormal basis of `ℂⁿ`
(constructed canonically via Gram–Schmidt on the standard basis `Cn.e`, valid for all `n : ℕ`
including `n = 0`). -/
theorem exists_isOrthonormalAt_of_posDef {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    ∃ L : Fin n → Cn n, IsOrthonormalAt G L := by
  have hlin : LinearIndependent ℂ (Cn.e : Fin n → Cn n) := by
    have hb : (Cn.e : Fin n → Cn n) = ⇑(EuclideanSpace.basisFun (Fin n) ℂ).toBasis := by
      funext i
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hb]
    exact (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.linearIndependent
  exact ⟨gramSchmidtNormedAt G Cn.e, fun a b => hermInner_gramSchmidtNormedAt hG hlin a b⟩

/-- Any frame `L` with `(frameMatrix L).det ≠ 0` is a `ℂ`-basis of `Cn n`. -/
noncomputable def basisOfFrame {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0) :
    Module.Basis (Fin n) ℂ (Cn n) := by
  refine Module.Basis.mk (v := L) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hmul : (frameMatrix L).mulVec c = 0 := by
      ext i
      have hi := congrArg (fun v : Cn n => v i) hc
      have hsum : (∑ b : Fin n, c b • L b) i = ∑ b : Fin n, L b i * c b := by
        change (WithLp.equiv 2 (Fin n → ℂ) (∑ b : Fin n, c b • L b)) i = _
        simp [mul_comm]
      simpa [Matrix.mulVec, dotProduct, frameMatrix, hsum] using hi
    have hc0 : c = (frameMatrix L)⁻¹.mulVec ((frameMatrix L).mulVec c) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
    rw [hc0, hmul, Matrix.mulVec_zero, Pi.zero_apply]
  · intro v _
    let c : Fin n → ℂ := (frameMatrix L)⁻¹.mulVec v.ofLp
    have hv : v = ∑ a : Fin n, c a • L a := by
      have hMc : (frameMatrix L).mulVec c = v.ofLp := by
        simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit]
      apply Cn.ext
      intro i
      have hi := congrFun hMc i
      have hsum : (∑ a : Fin n, c a • L a) i = ∑ a : Fin n, frameMatrix L i a * c a := by
        change (WithLp.equiv 2 (Fin n → ℂ) (∑ a : Fin n, c a • L a)) i = _
        simp [frameMatrix, mul_comm]
      rw [hsum]
      exact hi.symm
    rw [hv]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

@[simp] theorem basisOfFrame_apply {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0)
    (a : Fin n) : basisOfFrame hdet a = L a := by
  simp [basisOfFrame]

/-- Transition matrix between two `G`-orthonormal frames is unitary. -/
theorem unitary_transition_of_isOrthonormalAt {G : Matrix (Fin n) (Fin n) ℂ}
    {L L' : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hL' : IsOrthonormalAt G L') :
    let U : Matrix (Fin n) (Fin n) ℂ := (frameMatrix L)⁻¹ * frameMatrix L'
    frameMatrix L' = frameMatrix L * U ∧ U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro U
  have hdetL : IsUnit (frameMatrix L).det := hL.det_frameMatrix_ne_zero.isUnit
  have hfac : frameMatrix L' = frameMatrix L * U := by
    dsimp [U]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mul]
  refine ⟨hfac, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  have hmL := (isOrthonormalAt_iff_matrix G L).mp hL
  have hmL' := (isOrthonormalAt_iff_matrix G L').mp hL'
  rw [hfac, Matrix.transpose_mul, Matrix.map_mul] at hmL'
  have h1 : U.transpose * ((frameMatrix L).transpose * G * (frameMatrix L).map conj) *
      U.map conj = 1 := by
    simpa only [Matrix.mul_assoc] using hmL'
  rw [hmL, Matrix.mul_one] at h1
  have ht := congrArg Matrix.transpose h1
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_map_conj,
    Matrix.transpose_one] at ht

/-- Determinant-norm identity (`c83:aux:W9-def-equiv` Step 5): for any `G`-orthonormal frame `L`,
`G.det * ‖(frameMatrix L).det‖² = 1`. -/
theorem det_mul_norm_sq_det_frameMatrix {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) :
    G.det * ((‖(frameMatrix L).det‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have hm := congrArg Matrix.det ((isOrthonormalAt_iff_matrix G L).mp hL)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_conj, Matrix.det_one] at hm
  have hnorm : (frameMatrix L).det * conj (frameMatrix L).det =
      ((‖(frameMatrix L).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  linear_combination hm - G.det * hnorm

/-- Coframe determinant-norm identity (`c83:aux:W9-def-equiv` Step 5): if `om` is a `G`-orthonormal
coframe and `IsUnit G.det`, then `G.det = ‖(coframeMatrix om).det‖²` and
`G.det.re = ‖(coframeMatrix om).det‖²`. -/
theorem det_eq_norm_sq_det_coframeMatrix {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) {om : Fin n → Cn n} (hom : IsOrthonormalCoframeAt G om) :
    G.det = ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) ∧
      G.det.re = ‖(coframeMatrix om).det‖ ^ 2 := by
  have hdual : IsDualCoframeAt (dualFrameAt om) om :=
    isDualCoframeAt_dualFrameAt hom.det_coframeMatrix_ne_zero
  have hL : IsOrthonormalAt G (dualFrameAt om) := hom.isOrthonormalAt_of_dual hG hdual
  have hprod := det_mul_norm_sq_det_frameMatrix hL
  rw [frameMatrix_dualFrameAt, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv,
    inv_pow, Complex.ofReal_inv] at hprod
  have hne : ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    simp [hom.det_coframeMatrix_ne_zero]
  have hdet : G.det = ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) := by
    calc G.det = G.det * ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ)⁻¹ *
          ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = ((‖(coframeMatrix om).det‖ ^ 2 : ℝ) : ℂ) := by rw [hprod, one_mul]
  exact ⟨hdet, by rw [hdet, Complex.ofReal_re]⟩

end FramesAndCoframes

/-! ## 2. Cauchy–Binet on `MultiIdx`, `exteriorMap`, `frameCoeff`, and wedge basis `ω_I ∧ ω̄_J` -/

section ExteriorAndWedgeBasis

variable {n p q : ℕ}

theorem sum_formIdx_comm
    (F : MultiIdx n p → MultiIdx n q → MultiIdx n p → MultiIdx n q → ℂ) :
    (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      F I J I' J') =
    (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      F I J I' J') := by
  calc (∑ I, ∑ J, ∑ I', ∑ J', F I J I' J')
      = ∑ I, ∑ I', ∑ J, ∑ J', F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ I', ∑ I, ∑ J, ∑ J', F I J I' J' := Finset.sum_comm
    _ = ∑ I', ∑ I, ∑ J', ∑ J, F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ I', ∑ J', ∑ I, ∑ J, F I J I' J' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Minor of `1 : Matrix (Fin n) (Fin n) ℂ` on strictly increasing multi-indices `I, I'` is
`δ_{I, I'}`. -/
theorem det_submatrix_one_toTuple {r : ℕ} (I I' : MultiIdx n r) :
    ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix I.toTuple I'.toTuple).det =
      if I = I' then 1 else 0 := by
  by_cases hII : I = I'
  · subst hII
    simp only [↓reduceIte]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix I.toTuple I.toTuple = 1 := by
      ext a b
      simp [Matrix.one_apply, I.injective_toTuple.eq_iff]
    rw [h1, Matrix.det_one]
  · simp only [hII, ↓reduceIte]
    have hnot_sub : ¬ (I.1 ⊆ I'.1) := by
      intro hsub
      apply hII
      apply MultiIdx.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I'.2])
    obtain ⟨x, hxI, hxI'⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨a, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hxI
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    have hne : I.toTuple a ≠ I'.toTuple b := fun heq => hxI' (heq ▸ I'.toTuple_mem b)
    simp [hne]

/-- Bijection `(K, π) ↦ K.toTuple ∘ π` onto injective `r`-tuples in `Fin n`. -/
noncomputable def multiIdxPermEquivInj (n r : ℕ) :
    MultiIdx n r × Equiv.Perm (Fin r) ≃ {t : Fin r → Fin n // Function.Injective t} := by
  refine Equiv.ofBijective
    (fun ⟨K, π⟩ => ⟨K.toTuple ∘ π, K.injective_toTuple.comp π.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨K₁, π₁⟩ ⟨K₂, π₂⟩ heq
    have hfn : K₁.toTuple ∘ π₁ = K₂.toTuple ∘ π₂ := Subtype.ext_iff.mp heq
    have hK : K₁ = K₂ := by
      apply MultiIdx.ext
      ext x
      rw [K₁.mem_iff_exists_toTuple, K₂.mem_iff_exists_toTuple]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨π₂ (π₁.symm i), ?_⟩
        have h := congrFun hfn (π₁.symm i)
        simpa [Function.comp] using h.symm
      · rintro ⟨j, rfl⟩
        refine ⟨π₁ (π₂.symm j), ?_⟩
        have h := congrFun hfn (π₂.symm j)
        simpa [Function.comp] using h
    subst hK
    refine Prod.ext rfl (Equiv.ext fun i => K₁.injective_toTuple ?_)
    exact congrFun hfn i
  · rintro ⟨t, ht⟩
    let s : Finset (Fin n) := Finset.univ.image t
    have hcard : s.card = r := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    let K : MultiIdx n r := ⟨s, hcard⟩
    have hmem : ∀ i : Fin r, ∃ j : Fin r, K.toTuple j = t i := fun i =>
      (K.mem_iff_exists_toTuple (t i)).mp (Finset.mem_image_of_mem t (Finset.mem_univ i))
    choose g hg using hmem
    have hginj : Function.Injective g := fun i₁ i₂ hgi =>
      ht (by rw [← hg i₁, ← hg i₂, hgi])
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨⟨K, π⟩, Subtype.ext (funext fun i => hg i)⟩

theorem det_submatrix_comp_perm {r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin r → Fin n) (k : Fin r → Fin n) (π : Equiv.Perm (Fin r)) :
    (A.submatrix i (k ∘ π)).det =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (A.submatrix i k).det := by
  have hsub : A.submatrix i (k ∘ π) = ((A.submatrix i k).transpose.submatrix π id).transpose := by
    ext a b
    rfl
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]

/-- **Cauchy–Binet formula** for `(A * B)` on strictly increasing multi-indices `I, I' : MultiIdx n r`. -/
theorem det_submatrix_mul_multiIdx {r : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (I I' : MultiIdx n r) :
    ((A * B).submatrix I.toTuple I'.toTuple).det =
      ∑ K : MultiIdx n r,
        (A.submatrix I.toTuple K.toTuple).det * (B.submatrix K.toTuple I'.toTuple).det := by
  classical
  have hexp : ((A * B).submatrix I.toTuple I'.toTuple).det =
      ∑ t : Fin r → Fin n,
        (A.submatrix I.toTuple t).det * ∏ a : Fin r, B (t a) (I'.toTuple a) := by
    rw [Matrix.det_apply]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ a : Fin r, ∑ k : Fin n, A (I.toTuple (σ a)) k * B k (I'.toTuple a)) =
        ∑ t : Fin r → Fin n,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ a : Fin r, A (I.toTuple (σ a)) (t a)) * (∏ a : Fin r, B (t a) (I'.toTuple a)) := by
      intro σ
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  let term : (Fin r → Fin n) → ℂ := fun t =>
    (A.submatrix I.toTuple t).det * ∏ a : Fin r, B (t a) (I'.toTuple a)
  have hvanish : ∀ t : Fin r → Fin n, ¬ Function.Injective t → term t = 0 := by
    intro t hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a₁, a₂, hta, hne⟩ := hnot
    have hd0 : (A.submatrix I.toTuple t).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hta])
    simp [term, hd0]
  have hfilt : (∑ t : Fin r → Fin n, term t) =
      ∑ t : {t : Fin r → Fin n // Function.Injective t}, term t.1 := by
    calc (∑ t : Fin r → Fin n, term t)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin r → Fin n => Function.Injective t), term t := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : Function.Injective t
            · simp [ht]
            · simp [ht, hvanish t ht]
      _ = ∑ t : {t : Fin r → Fin n // Function.Injective t}, term t.1 :=
            Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) term
  rw [hfilt, ← (multiIdxPermEquivInj n r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hK : ∀ π : Equiv.Perm (Fin r),
      term (multiIdxPermEquivInj n r (K, π)).1 =
        (A.submatrix I.toTuple K.toTuple).det *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ a : Fin r, B (K.toTuple (π a)) (I'.toTuple a)) := by
    intro π
    have hval : (multiIdxPermEquivInj n r (K, π)).1 = K.toTuple ∘ π := rfl
    simp only [term, hval, det_submatrix_comp_perm, Function.comp_apply]
    ring
  simp_rw [hK, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

/-- Functorial `(p,q)` exterior-power map on `FormFiber n p q` induced by `A, B : Matrix (Fin n) (Fin n) ℂ`
(definitionally equal to `Catlin.C87.exteriorMap`). -/
noncomputable def exteriorMap (A B : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    FormFiber n p q :=
  FormFiber.ofCoeff fun I J =>
    ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      FormFiber.coeff f I' J' *
        (A.submatrix I'.toTuple I.toTuple).det *
        (B.submatrix J'.toTuple J.toTuple).det

@[simp] theorem exteriorMap_one (f : FormFiber n p q) :
    exteriorMap (1 : Matrix (Fin n) (Fin n) ℂ) 1 f = f := by
  apply FormFiber.ext
  intro I J
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, det_submatrix_one_toTuple]
  rw [Fintype.sum_eq_single I (fun I' hI' => by simp [hI'])]
  rw [Fintype.sum_eq_single J (fun J' hJ' => by simp [hJ'])]
  simp

@[simp] theorem exteriorMap_zero (A B : Matrix (Fin n) (Fin n) ℂ) :
    exteriorMap A B (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [exteriorMap]

theorem exteriorMap_add (A B : Matrix (Fin n) (Fin n) ℂ) (f₁ f₂ : FormFiber n p q) :
    exteriorMap A B (f₁ + f₂) = exteriorMap A B f₁ + exteriorMap A B f₂ := by
  apply FormFiber.ext
  intro I J
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

theorem exteriorMap_smul (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (f : FormFiber n p q) :
    exteriorMap A B (c • f) = c • exteriorMap A B f := by
  apply FormFiber.ext
  intro I J
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

theorem exteriorMap_sum {α : Type*} (A B : Matrix (Fin n) (Fin n) ℂ) (s : Finset α)
    (g : α → FormFiber n p q) :
    exteriorMap A B (∑ x ∈ s, g x) = ∑ x ∈ s, exteriorMap A B (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, exteriorMap_add, ih]

private theorem mul_sum_mul_sum {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (P : α → ℂ) (Q : β → ℂ) :
    c * (∑ i : α, P i) * (∑ j : β, Q j) = ∑ i : α, ∑ j : β, c * P i * Q j := by
  have h1 : c * (∑ i : α, P i) = ∑ i : α, c * P i := Finset.mul_sum _ _ _
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

theorem exteriorMap_comp (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    exteriorMap A₂ B₂ (exteriorMap A₁ B₁ f) = exteriorMap (A₁ * A₂) (B₁ * B₂) f := by
  apply FormFiber.ext
  intro I₀ J₀
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, det_submatrix_mul_multiIdx]
  calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' * (A₁.submatrix I'.toTuple I.toTuple).det *
            (B₁.submatrix J'.toTuple J.toTuple).det) *
          (A₂.submatrix I.toTuple I₀.toTuple).det *
          (B₂.submatrix J.toTuple J₀.toTuple).det)
      = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' *
            ((A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            ((B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
    _ = ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          FormFiber.coeff f I' J' *
            ((A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            ((B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) :=
          sum_formIdx_comm _
    _ = ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' *
            (∑ I : MultiIdx n p,
              (A₁.submatrix I'.toTuple I.toTuple).det * (A₂.submatrix I.toTuple I₀.toTuple).det) *
            (∑ J : MultiIdx n q,
              (B₁.submatrix J'.toTuple J.toTuple).det * (B₂.submatrix J.toTuple J₀.toTuple).det) := by
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
          exact (mul_sum_mul_sum _ _ _).symm

/-- `exteriorMap A B` bundled as a `ℂ`-linear map on `FormFiber n p q`. -/
noncomputable def exteriorLinearMap (A B : Matrix (Fin n) (Fin n) ℂ) :
    FormFiber n p q →ₗ[ℂ] FormFiber n p q where
  toFun := exteriorMap A B
  map_add' := exteriorMap_add A B
  map_smul' c f := by simpa using exteriorMap_smul A B c f

/-- `exteriorMap A B` bundled as a `ℂ`-linear equivalence when `A` and `B` are invertible. -/
noncomputable def exteriorLinearEquiv {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    FormFiber n p q ≃ₗ[ℂ] FormFiber n p q where
  toLinearMap := exteriorLinearMap A B
  invFun := exteriorMap A⁻¹ B⁻¹
  left_inv f := by
    change exteriorMap A⁻¹ B⁻¹ (exteriorMap A B f) = f
    rw [exteriorMap_comp, Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hB,
      exteriorMap_one]
  right_inv f := by
    change exteriorMap A B (exteriorMap A⁻¹ B⁻¹ f) = f
    rw [exteriorMap_comp, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB,
      exteriorMap_one]

/-- Pointwise frame coefficients `(f_{I,J})` of `f ∈ Λ^{p,q}_z` wrt a frame `L`
(definitionally equal to `Catlin.C87.frameCoeff`). -/
noncomputable def frameCoeff (L : Fin n → Cn n) (f : FormFiber n p q) : FormFiber n p q :=
  exteriorMap (frameMatrix L) ((frameMatrix L).map conj) f

/-- Reconstruction `f = ∑' c_{I,J} ω_I ∧ ω̄_J` of a covector from its frame coefficients `c`
(definitionally equal to `Catlin.C87.ofFrameCoeff`). -/
noncomputable def ofFrameCoeff (L : Fin n → Cn n) (c : FormFiber n p q) : FormFiber n p q :=
  exteriorMap (frameMatrix L)⁻¹ ((frameMatrix L)⁻¹.map conj) c

/-- The wedge basis element `ω_I ∧ ω̄_J ∈ FormFiber n p q` associated to a `(1,0)`-coframe
`om = (ω_1, …, ω_n)` and strictly increasing multi-indices `I : MultiIdx n p`,
`J : MultiIdx n q`. -/
noncomputable def wedgeBasisElem (om : Fin n → Cn n) (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber n p q :=
  exteriorMap (coframeMatrix om) ((coframeMatrix om).map conj) (EuclideanSpace.single (I, J) 1)

theorem coeff_single_formIdx (I I' : MultiIdx n p) (J J' : MultiIdx n q) :
    FormFiber.coeff (EuclideanSpace.single (I, J) (1 : ℂ) : FormFiber n p q) I' J' =
      if I' = I ∧ J' = J then 1 else 0 := by
  unfold FormFiber.coeff EuclideanSpace.single
  rw [PiLp.single_apply]
  by_cases h1 : I' = I <;> by_cases h2 : J' = J <;> simp [h1, h2]

/-- Explicit coordinate formula for `ω_I ∧ ω̄_J` in `dz_{I₀} ∧ dz̄_{J₀}` via minors of
`coframeMatrix om`. -/
theorem coeff_wedgeBasisElem (om : Fin n → Cn n) (I I₀ : MultiIdx n p) (J J₀ : MultiIdx n q) :
    FormFiber.coeff (wedgeBasisElem om I J) I₀ J₀ =
      ((coframeMatrix om).submatrix I.toTuple I₀.toTuple).det *
        (((coframeMatrix om).map conj).submatrix J.toTuple J₀.toTuple).det := by
  simp only [wedgeBasisElem, exteriorMap, FormFiber.coeff_ofCoeff, coeff_single_formIdx]
  rw [Fintype.sum_eq_single I (fun I' hI' => by simp [hI'])]
  rw [Fintype.sum_eq_single J (fun J' hJ' => by simp [hJ'])]
  simp

@[simp] theorem wedgeBasisElem_coord (I : MultiIdx n p) (J : MultiIdx n q) :
    wedgeBasisElem (Cn.e : Fin n → Cn n) I J = EuclideanSpace.single (I, J) 1 := by
  simp [wedgeBasisElem, coframeMatrix_coord]

theorem ofFrameCoeff_frameCoeff {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0)
    (f : FormFiber n p q) :
    ofFrameCoeff L (frameCoeff L f) = f := by
  unfold ofFrameCoeff frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet.isUnit, map_conj_one,
    exteriorMap_one]

theorem frameCoeff_ofFrameCoeff {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0)
    (c : FormFiber n p q) :
    frameCoeff L (ofFrameCoeff L c) = c := by
  unfold ofFrameCoeff frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet.isUnit, map_conj_one,
    exteriorMap_one]

theorem frameCoeff_mul_matrix {L L' : Fin n → Cn n} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : frameMatrix L' = frameMatrix L * U) (f : FormFiber n p q) :
    frameCoeff L' f = exteriorMap U (U.map conj) (frameCoeff L f) := by
  unfold frameCoeff
  rw [exteriorMap_comp, ← Matrix.map_mul, ← hU]

theorem coeff_sum_finset {α : Type*} (s : Finset α) (g : α → FormFiber n p q)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) :
    FormFiber.coeff (∑ x ∈ s, g x) I₀ J₀ = ∑ x ∈ s, FormFiber.coeff (g x) I₀ J₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FormFiber.coeff_add, ih]

theorem formFiber_eq_sum_single (c : FormFiber n p q) :
    c = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff c I J • (EuclideanSpace.single (I, J) 1 : FormFiber n p q) := by
  apply FormFiber.ext
  intro I₀ J₀
  simp_rw [coeff_sum_finset, FormFiber.coeff_smul, coeff_single_formIdx]
  rw [Fintype.sum_eq_single I₀ (fun I hI => by simp [Ne.symm hI])]
  rw [Fintype.sum_eq_single J₀ (fun J hJ => by simp [Ne.symm hJ])]
  simp

theorem IsDualCoframeAt.wedgeBasisElem_eq_ofFrameCoeff {L om : Fin n → Cn n}
    (hdual : IsDualCoframeAt L om) (I : MultiIdx n p) (J : MultiIdx n q) :
    wedgeBasisElem om I J = ofFrameCoeff L (EuclideanSpace.single (I, J) 1) := by
  simp [wedgeBasisElem, ofFrameCoeff, hdual.coframeMatrix_eq_inv]

theorem IsDualCoframeAt.frameCoeff_wedgeBasisElem {L om : Fin n → Cn n}
    (hdual : IsDualCoframeAt L om) (I : MultiIdx n p) (J : MultiIdx n q) :
    frameCoeff L (wedgeBasisElem om I J) = EuclideanSpace.single (I, J) 1 := by
  rw [hdual.wedgeBasisElem_eq_ofFrameCoeff, frameCoeff_ofFrameCoeff hdual.det_frameMatrix_ne_zero]

theorem IsDualCoframeAt.ofFrameCoeff_eq_sum_wedgeBasisElem {L om : Fin n → Cn n}
    (hdual : IsDualCoframeAt L om) (c : FormFiber n p q) :
    ofFrameCoeff L c =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        FormFiber.coeff c I J • wedgeBasisElem om I J := by
  conv_lhs => rw [formFiber_eq_sum_single c]
  unfold ofFrameCoeff
  rw [exteriorMap_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [exteriorMap_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [exteriorMap_smul, ← hdual.coframeMatrix_eq_inv]
  rfl

theorem IsDualCoframeAt.eq_sum_frameCoeff_wedgeBasisElem {L om : Fin n → Cn n}
    (hdual : IsDualCoframeAt L om) (f : FormFiber n p q) :
    f = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff (frameCoeff L f) I J • wedgeBasisElem om I J := by
  calc f = ofFrameCoeff L (frameCoeff L f) :=
        (ofFrameCoeff_frameCoeff hdual.det_frameMatrix_ne_zero f).symm
    _ = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          FormFiber.coeff (frameCoeff L f) I J • wedgeBasisElem om I J :=
        hdual.ofFrameCoeff_eq_sum_wedgeBasisElem (frameCoeff L f)

/-- For any coframe `om` with `(coframeMatrix om).det ≠ 0`, the elements `ω_I ∧ ω̄_J` form a
`ℂ`-basis of `FormFiber n p q` indexed by `FormIdx n p q`. -/
noncomputable def wedgeBasis {om : Fin n → Cn n} (hdet : (coframeMatrix om).det ≠ 0) :
    Module.Basis (FormIdx n p q) ℂ (FormFiber n p q) :=
  (EuclideanSpace.basisFun (FormIdx n p q) ℂ).toBasis.map
    (exteriorLinearEquiv hdet.isUnit (isUnit_det_map_conj hdet.isUnit))

@[simp] theorem wedgeBasis_apply {om : Fin n → Cn n} (hdet : (coframeMatrix om).det ≠ 0)
    (IJ : FormIdx n p q) :
    wedgeBasis hdet IJ = wedgeBasisElem om IJ.1 IJ.2 := by
  rw [wedgeBasis, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  rfl

end ExteriorAndWedgeBasis

/-! ## 3. Induced Hermitian inner product `exteriorInner`, congruence, and uniqueness -/

section ExteriorInnerAndUniqueness

variable {n p q : ℕ}

/-- Standard `ℓ²` Hermitian inner product on coefficient space `FormFiber n p q`, `ℂ`-linear in
the first slot (definitionally equal to `Catlin.C87.orthoInner`). -/
noncomputable def orthoInner (c d : FormFiber n p q) : ℂ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, FormFiber.coeff c I J * conj (FormFiber.coeff d I J)

/-- Induced Hermitian inner product `⟨f, h⟩_g` on `Λ^{p,q} = FormFiber n p q` associated to a
Hermitian metric matrix `G` on `ℂⁿ`, **linear in the first slot `f`** and conjugate-linear in `h`
(definitionally equal to `Catlin.C87.fiberMetricInner`). -/
noncomputable def exteriorInner (G : Matrix (Fin n) (Fin n) ℂ)
    (f h : FormFiber n p q) : ℂ :=
  ∑ I : MultiIdx n p, ∑ I' : MultiIdx n p, ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
    ((G⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
      ((G⁻¹).submatrix J.toTuple J'.toTuple).det *
      FormFiber.coeff f I J * conj (FormFiber.coeff h I' J')

/-- Squared induced metric norm `|f|_g² = Re⟨f, f⟩_g` on `FormFiber n p q`
(definitionally equal to `Catlin.C87.fiberMetricNormSq`). -/
noncomputable def exteriorNormSq (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) : ℝ :=
  (exteriorInner G f f).re

/-- Induced metric norm `|f|_g = √(Re⟨f, f⟩_g)` on `FormFiber n p q`
(definitionally equal to `Catlin.C87.fiberMetricNorm`). -/
noncomputable def exteriorNorm (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) : ℝ :=
  Real.sqrt (exteriorNormSq G f)

/-- Predicate that `ip : FormFiber n p q → FormFiber n p q → ℂ` is sesquilinear (`ℂ`-linear in
slot 1, conjugate-`ℂ`-linear in slot 2). -/
def IsSesquilinearForm (ip : FormFiber n p q → FormFiber n p q → ℂ) : Prop :=
  (∀ f₁ f₂ h, ip (f₁ + f₂) h = ip f₁ h + ip f₂ h) ∧
  (∀ c : ℂ, ∀ f h, ip (c • f) h = c * ip f h) ∧
  (∀ f h₁ h₂, ip f (h₁ + h₂) = ip f h₁ + ip f h₂) ∧
  (∀ c : ℂ, ∀ f h, ip f (c • h) = conj c * ip f h)

/-- Predicate that `ip : FormFiber n p q → FormFiber n p q → ℂ` is a Hermitian inner product
(`ℂ`-linear in slot 1, conjugate-linear in slot 2, conjugate-symmetric, real nonnegative on the
diagonal, and strictly positive definite). -/
def IsHermitianInnerForm (ip : FormFiber n p q → FormFiber n p q → ℂ) : Prop :=
  IsSesquilinearForm ip ∧
  (∀ f h, ip h f = conj (ip f h)) ∧
  (∀ f, (ip f f).im = 0 ∧ 0 ≤ (ip f f).re ∧ (ip f f = 0 ↔ f = 0))

/-- Predicate that the wedge elements `{ω_I ∧ ω̄_J}` of a coframe `om` are orthonormal wrt `ip`. -/
def IsOrthonormalWedge (ip : FormFiber n p q → FormFiber n p q → ℂ)
    (om : Fin n → Cn n) : Prop :=
  ∀ (I I' : MultiIdx n p) (J J' : MultiIdx n q),
    ip (wedgeBasisElem om I J) (wedgeBasisElem om I' J') = if I = I' ∧ J = J' then 1 else 0

theorem orthoInner_eq_inner (c d : FormFiber n p q) :
    orthoInner c d = inner ℂ d c := by
  rw [orthoInner, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  simp [FormFiber.coeff, RCLike.inner_apply]

theorem orthoInner_single (I I' : MultiIdx n p) (J J' : MultiIdx n q) :
    orthoInner (EuclideanSpace.single (I, J) 1 : FormFiber n p q)
      (EuclideanSpace.single (I', J') 1) = if I = I' ∧ J = J' then 1 else 0 := by
  unfold orthoInner
  simp_rw [coeff_single_formIdx]
  rw [Fintype.sum_eq_single I (fun I₀ hI₀ => by simp [hI₀])]
  rw [Fintype.sum_eq_single J (fun J₀ hJ₀ => by simp [hJ₀])]
  by_cases h : I = I' ∧ J = J' <;> simp [h]

theorem orthoInner_single_right (c : FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    orthoInner c (EuclideanSpace.single (I, J) 1) = FormFiber.coeff c I J := by
  unfold orthoInner
  simp_rw [coeff_single_formIdx]
  rw [Fintype.sum_eq_single I (fun I₀ hI₀ => by simp [hI₀])]
  rw [Fintype.sum_eq_single J (fun J₀ hJ₀ => by simp [hJ₀])]
  simp

@[simp] theorem exteriorInner_zero_left (G : Matrix (Fin n) (Fin n) ℂ) (h : FormFiber n p q) :
    exteriorInner G 0 h = 0 := by
  simp [exteriorInner]

@[simp] theorem exteriorInner_zero_right (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    exteriorInner G f 0 = 0 := by
  simp [exteriorInner]

@[simp] theorem exteriorNormSq_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    exteriorNormSq G (0 : FormFiber n p q) = 0 := by
  simp [exteriorNormSq]

@[simp] theorem exteriorNorm_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    exteriorNorm G (0 : FormFiber n p q) = 0 := by
  simp [exteriorNorm]

theorem exteriorInner_add_left (G : Matrix (Fin n) (Fin n) ℂ) (f₁ f₂ h : FormFiber n p q) :
    exteriorInner G (f₁ + f₂) h = exteriorInner G f₁ h + exteriorInner G f₂ h := by
  simp only [exteriorInner, FormFiber.coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exteriorInner_add_right (G : Matrix (Fin n) (Fin n) ℂ) (f h₁ h₂ : FormFiber n p q) :
    exteriorInner G f (h₁ + h₂) = exteriorInner G f h₁ + exteriorInner G f h₂ := by
  simp only [exteriorInner, FormFiber.coeff_add, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exteriorInner_smul_left (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f h : FormFiber n p q) :
    exteriorInner G (c • f) h = c * exteriorInner G f h := by
  simp only [exteriorInner, FormFiber.coeff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exteriorInner_smul_right (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f h : FormFiber n p q) :
    exteriorInner G f (c • h) = conj c * exteriorInner G f h := by
  simp only [exteriorInner, FormFiber.coeff_smul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isSesquilinearForm_exteriorInner (G : Matrix (Fin n) (Fin n) ℂ) :
    IsSesquilinearForm (exteriorInner (p := p) (q := q) G) :=
  ⟨exteriorInner_add_left G, exteriorInner_smul_left G,
   exteriorInner_add_right G, exteriorInner_smul_right G⟩

/-- Bundled sesquilinear map `FormFiber n p q →ₗ[ℂ] FormFiber n p q →ₗ⋆[ℂ] ℂ` for `exteriorInner G`. -/
noncomputable def exteriorSesqForm (G : Matrix (Fin n) (Fin n) ℂ) :
    FormFiber n p q →ₗ[ℂ] FormFiber n p q →ₗ⋆[ℂ] ℂ where
  toFun f :=
    { toFun := fun h => exteriorInner G f h
      map_add' := fun h₁ h₂ => exteriorInner_add_right G f h₁ h₂
      map_smul' := fun c h => exteriorInner_smul_right G c f h }
  map_add' f₁ f₂ := by ext h; exact exteriorInner_add_left G f₁ f₂ h
  map_smul' c f := by ext h; simpa using exteriorInner_smul_left G c f h

@[simp] theorem exteriorSesqForm_apply (G : Matrix (Fin n) (Fin n) ℂ) (f h : FormFiber n p q) :
    exteriorSesqForm G f h = exteriorInner G f h := rfl

theorem conj_det_submatrix_eq {r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (I I' : MultiIdx n r) :
    conj ((A.submatrix I.toTuple I'.toTuple).det) =
      (A.conjTranspose.submatrix I'.toTuple I.toTuple).det := by
  rw [← RCLike.star_def, ← Matrix.det_conjTranspose, Matrix.conjTranspose_submatrix]

theorem conj_det_submatrix_of_isHermitian {r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (I I' : MultiIdx n r) :
    conj ((A.submatrix I.toTuple I'.toTuple).det) = (A.submatrix I'.toTuple I.toTuple).det := by
  rw [conj_det_submatrix_eq, hA.eq]

/-- Conjugate symmetry `⟨h, f⟩_g = conj ⟨f, h⟩_g` whenever `G` is Hermitian. -/
theorem exteriorInner_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f h : FormFiber n p q) :
    exteriorInner G h f = conj (exteriorInner G f h) := by
  have hGi : (G⁻¹).IsHermitian := by
    change (G⁻¹).conjTranspose = G⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hG.eq]
  have hGiT : ((G⁻¹).transpose).IsHermitian := by
    ext j k
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hGi k) j
  unfold exteriorInner
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conj_det_submatrix_of_isHermitian hGi, conj_det_submatrix_of_isHermitian hGiT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

theorem exteriorInner_self_im {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f : FormFiber n p q) :
    (exteriorInner G f f).im = 0 := by
  have h := congrArg Complex.im (exteriorInner_symm hG f f)
  simp only [Complex.conj_im] at h
  linarith

theorem exteriorInner_self_eq_normSq {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (f : FormFiber n p q) :
    exteriorInner G f f = (exteriorNormSq G f : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using exteriorInner_self_im hG f

@[simp] theorem exteriorInner_one (f h : FormFiber n p q) :
    exteriorInner (1 : Matrix (Fin n) (Fin n) ℂ) f h = orthoInner f h := by
  unfold exteriorInner orthoInner
  simp only [inv_one, Matrix.transpose_one, det_submatrix_one_toTuple]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_eq_single I (fun I' hI' => by simp [Ne.symm hI'])]
  simp only [↓reduceIte, one_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fintype.sum_eq_single J (fun J' hJ' => by simp [Ne.symm hJ'])]
  simp

@[simp] theorem exteriorNormSq_one (f : FormFiber n p q) :
    exteriorNormSq (1 : Matrix (Fin n) (Fin n) ℂ) f = ‖f‖ ^ 2 := by
  rw [exteriorNormSq, exteriorInner_one, FormFiber.norm_sq_eq]
  unfold orthoInner
  have h : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      FormFiber.coeff f I J * conj (FormFiber.coeff f I J)) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ((‖FormFiber.coeff f I J‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]
  simp only [Complex.re_sum, Complex.ofReal_re]

@[simp] theorem exteriorNorm_one (f : FormFiber n p q) :
    exteriorNorm (1 : Matrix (Fin n) (Fin n) ℂ) f = ‖f‖ := by
  rw [exteriorNorm, exteriorNormSq_one, Real.sqrt_sq (norm_nonneg f)]

private theorem sum_formIdx_mul_sum_formIdx (c : ℂ)
    (P Q : MultiIdx n p → MultiIdx n q → ℂ) :
    c * (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, P I J) *
      (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, Q I' J') =
    ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, c * P I J * Q I' J' := by
  rw [mul_sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  calc (∑ I' : MultiIdx n p, c * (∑ J : MultiIdx n q, P I J) * (∑ J' : MultiIdx n q, Q I' J'))
      = ∑ I' : MultiIdx n p, ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q, c * P I J * Q I' J' :=
          Finset.sum_congr rfl fun I' _ => mul_sum_mul_sum c (P I) (Q I')
    _ = ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, c * P I J * Q I' J' :=
          Finset.sum_comm

/-- **Master Cauchy–Binet Congruence Identity**: for any invertible matrices `G, M ∈ M_n(ℂ)`,
`exteriorMap M (M.map conj)` is an isometry from `exteriorInner G` to
`exteriorInner (Mᵀ * G * M̄)`. Unifies orthonormal-frame Parseval (`M = frameMatrix L`),
unitary pullback (`M = U`), and coordinate-permutation pullback (`M = permMatrix σ`). -/
theorem exteriorInner_congruence {G M : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) (hM : IsUnit M.det) (f h : FormFiber n p q) :
    exteriorInner (M.transpose * G * M.map conj)
      (exteriorMap M (M.map conj) f) (exteriorMap M (M.map conj) h) =
      exteriorInner G f h := by
  set B := M.map conj
  set G' := M.transpose * G * B
  have hMT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
  have hB : IsUnit B.det := isUnit_det_map_conj hM
  have hG' : IsUnit G'.det := by
    dsimp [G']
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hMT.mul hG).mul hB
  have hG'_inv : G'⁻¹ = B⁻¹ * G⁻¹ * (M.transpose)⁻¹ := by
    have hmul : G' * (B⁻¹ * G⁻¹ * (M.transpose)⁻¹) = 1 := by
      dsimp [G']
      calc M.transpose * G * B * (B⁻¹ * G⁻¹ * (M.transpose)⁻¹)
          = M.transpose * G * (B * B⁻¹) * G⁻¹ * (M.transpose)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = M.transpose * (G * G⁻¹) * (M.transpose)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hMT]
    calc G'⁻¹ = G'⁻¹ * (G' * (B⁻¹ * G⁻¹ * (M.transpose)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = (G'⁻¹ * G') * (B⁻¹ * G⁻¹ * (M.transpose)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * G⁻¹ * (M.transpose)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hG', Matrix.one_mul]
  have hJ_mat : B * G'⁻¹ * B.conjTranspose = G⁻¹ := by
    have hBc : B.conjTranspose = M.transpose := conjTranspose_map_conj M
    rw [hG'_inv, hBc]
    calc B * (B⁻¹ * G⁻¹ * (M.transpose)⁻¹) * M.transpose
        = (B * B⁻¹) * G⁻¹ * ((M.transpose)⁻¹ * M.transpose) := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hMT,
            Matrix.one_mul, Matrix.mul_one]
  have hI_mat : M * (G'⁻¹).transpose * M.conjTranspose = (G⁻¹).transpose := by
    have htr : (G'⁻¹).transpose =
        ((M.transpose)⁻¹).transpose * (G⁻¹).transpose * (B⁻¹).transpose := by
      rw [hG'_inv, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h1 : M * ((M.transpose)⁻¹).transpose = 1 := by
      have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul M.transpose hMT)
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
    have h2 : (B⁻¹).transpose * M.conjTranspose = 1 := by
      have ht := congrArg Matrix.transpose (Matrix.mul_nonsing_inv B hB)
      rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
      have hBt : B.transpose = M.conjTranspose := transpose_map_conj M
      rwa [hBt] at ht
    rw [htr]
    calc M * (((M.transpose)⁻¹).transpose * (G⁻¹).transpose * (B⁻¹).transpose) * M.conjTranspose
        = (M * ((M.transpose)⁻¹).transpose) * (G⁻¹).transpose *
            ((B⁻¹).transpose * M.conjTranspose) := by simp only [Matrix.mul_assoc]
      _ = (G⁻¹).transpose := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hminorI : ∀ I I' : MultiIdx n p,
      (∑ I₁ : MultiIdx n p, ∑ I₂ : MultiIdx n p,
        (M.submatrix I.toTuple I₁.toTuple).det *
          ((G'⁻¹).transpose.submatrix I₁.toTuple I₂.toTuple).det *
          conj ((M.submatrix I'.toTuple I₂.toTuple).det)) =
        ((G⁻¹).transpose.submatrix I.toTuple I'.toTuple).det := by
    intro I I'
    simp_rw [conj_det_submatrix_eq M I', mul_assoc, ← Finset.mul_sum,
      ← det_submatrix_mul_multiIdx ((G'⁻¹).transpose) M.conjTranspose,
      ← det_submatrix_mul_multiIdx M ((G'⁻¹).transpose * M.conjTranspose),
      ← Matrix.mul_assoc, hI_mat]
  have hminorJ : ∀ J J' : MultiIdx n q,
      (∑ J₁ : MultiIdx n q, ∑ J₂ : MultiIdx n q,
        (B.submatrix J.toTuple J₁.toTuple).det *
          (G'⁻¹.submatrix J₁.toTuple J₂.toTuple).det *
          conj ((B.submatrix J'.toTuple J₂.toTuple).det)) =
        (G⁻¹.submatrix J.toTuple J'.toTuple).det := by
    intro J J'
    simp_rw [conj_det_submatrix_eq B J', mul_assoc, ← Finset.mul_sum,
      ← det_submatrix_mul_multiIdx G'⁻¹ B.conjTranspose,
      ← det_submatrix_mul_multiIdx B (G'⁻¹ * B.conjTranspose),
      ← Matrix.mul_assoc, hJ_mat]
  unfold exteriorInner
  simp only [exteriorMap, FormFiber.coeff_ofCoeff, map_sum, map_mul]
  have hexpand :
      (∑ I₁ : MultiIdx n p, ∑ I₂ : MultiIdx n p, ∑ J₁ : MultiIdx n q, ∑ J₂ : MultiIdx n q,
        ((G'⁻¹).transpose.submatrix I₁.toTuple I₂.toTuple).det *
          (G'⁻¹.submatrix J₁.toTuple J₂.toTuple).det *
          (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            FormFiber.coeff f I J * (M.submatrix I.toTuple I₁.toTuple).det *
              (B.submatrix J.toTuple J₁.toTuple).det) *
          (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            conj (FormFiber.coeff h I' J') * conj ((M.submatrix I'.toTuple I₂.toTuple).det) *
              conj ((B.submatrix J'.toTuple J₂.toTuple).det))) =
      ∑ I₁ : MultiIdx n p, ∑ J₁ : MultiIdx n q, ∑ I₂ : MultiIdx n p, ∑ J₂ : MultiIdx n q,
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I J * conj (FormFiber.coeff h I' J') *
            ((M.submatrix I.toTuple I₁.toTuple).det *
              ((G'⁻¹).transpose.submatrix I₁.toTuple I₂.toTuple).det *
              conj ((M.submatrix I'.toTuple I₂.toTuple).det)) *
            ((B.submatrix J.toTuple J₁.toTuple).det *
              (G'⁻¹.submatrix J₁.toTuple J₂.toTuple).det *
              conj ((B.submatrix J'.toTuple J₂.toTuple).det)) := by
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun I₂ _ =>
      Finset.sum_congr rfl fun J₂ _ => ?_
    rw [sum_formIdx_mul_sum_formIdx]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
  rw [hexpand]
  let T : MultiIdx n p → MultiIdx n q → MultiIdx n p → MultiIdx n q →
      MultiIdx n p → MultiIdx n q → MultiIdx n p → MultiIdx n q → ℂ :=
    fun I₁ J₁ I₂ J₂ I J I' J' =>
      FormFiber.coeff f I J * conj (FormFiber.coeff h I' J') *
        ((M.submatrix I.toTuple I₁.toTuple).det *
          ((G'⁻¹).transpose.submatrix I₁.toTuple I₂.toTuple).det *
          conj ((M.submatrix I'.toTuple I₂.toTuple).det)) *
        ((B.submatrix J.toTuple J₁.toTuple).det *
          (G'⁻¹.submatrix J₁.toTuple J₂.toTuple).det *
          conj ((B.submatrix J'.toTuple J₂.toTuple).det))
  have hswap :
      (∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, ∑ I, ∑ J, ∑ I', ∑ J', T I₁ J₁ I₂ J₂ I J I' J') =
      ∑ I, ∑ J, ∑ I', ∑ J', ∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, T I₁ J₁ I₂ J₂ I J I' J' := by
    calc (∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, ∑ I, ∑ J, ∑ I', ∑ J', T I₁ J₁ I₂ J₂ I J I' J')
        = ∑ I₁, ∑ J₁, ∑ I, ∑ J, ∑ I₂, ∑ J₂, ∑ I', ∑ J', T I₁ J₁ I₂ J₂ I J I' J' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            sum_formIdx_comm _
      _ = ∑ I, ∑ J, ∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, ∑ I', ∑ J', T I₁ J₁ I₂ J₂ I J I' J' :=
          sum_formIdx_comm _
      _ = ∑ I, ∑ J, ∑ I₁, ∑ J₁, ∑ I', ∑ J', ∑ I₂, ∑ J₂, T I₁ J₁ I₂ J₂ I J I' J' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              sum_formIdx_comm _
      _ = ∑ I, ∑ J, ∑ I', ∑ J', ∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, T I₁ J₁ I₂ J₂ I J I' J' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            sum_formIdx_comm _
  change (∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, ∑ I, ∑ J, ∑ I', ∑ J', T I₁ J₁ I₂ J₂ I J I' J') = _
  rw [hswap]
  have hinner : ∀ I J I' J',
      (∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, T I₁ J₁ I₂ J₂ I J I' J') =
        ((G⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
          (G⁻¹.submatrix J.toTuple J'.toTuple).det *
          FormFiber.coeff f I J * conj (FormFiber.coeff h I' J') := by
    intro I J I' J'
    have hfac :
        (∑ I₁, ∑ J₁, ∑ I₂, ∑ J₂, T I₁ J₁ I₂ J₂ I J I' J') =
        (FormFiber.coeff f I J * conj (FormFiber.coeff h I' J')) *
          (∑ I₁ : MultiIdx n p, ∑ I₂ : MultiIdx n p,
            (M.submatrix I.toTuple I₁.toTuple).det *
              ((G'⁻¹).transpose.submatrix I₁.toTuple I₂.toTuple).det *
              conj ((M.submatrix I'.toTuple I₂.toTuple).det)) *
          (∑ J₁ : MultiIdx n q, ∑ J₂ : MultiIdx n q,
            (B.submatrix J.toTuple J₁.toTuple).det *
              (G'⁻¹.submatrix J₁.toTuple J₂.toTuple).det *
              conj ((B.submatrix J'.toTuple J₂.toTuple).det)) := by
      rw [mul_sum_mul_sum]
      refine Finset.sum_congr rfl fun I₁ _ => Finset.sum_congr rfl fun J₁ _ => ?_
      rw [mul_sum_mul_sum]
    rw [hfac, hminorI, hminorJ]
    ring
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]

theorem exteriorNormSq_congruence {G M : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) (hM : IsUnit M.det) (f : FormFiber n p q) :
    exteriorNormSq (M.transpose * G * M.map conj) (exteriorMap M (M.map conj) f) =
      exteriorNormSq G f := by
  simp [exteriorNormSq, exteriorInner_congruence hG hM]

theorem exteriorNorm_congruence {G M : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) (hM : IsUnit M.det) (f : FormFiber n p q) :
    exteriorNorm (M.transpose * G * M.map conj) (exteriorMap M (M.map conj) f) =
      exteriorNorm G f := by
  simp [exteriorNorm, exteriorNormSq_congruence hG hM]

/-- Unitary invariance of `orthoInner` (`found:hermitian-exterior` Lean note). -/
theorem orthoInner_exteriorMap_unitary {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c d : FormFiber n p q) :
    orthoInner (exteriorMap U (U.map conj) c) (exteriorMap U (U.map conj) d) = orthoInner c d := by
  have hmul : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : U.transpose * (1 : Matrix (Fin n) (Fin n) ℂ) * U.map conj = 1 := by
    have ht := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, transpose_conjTranspose, Matrix.transpose_one] at ht
    rwa [Matrix.mul_one]
  have hdetU : IsUnit U.det := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have h := exteriorInner_congruence (G := 1) (by simp) hdetU c d
  rwa [htr, exteriorInner_one, exteriorInner_one] at h

theorem norm_exteriorMap_unitary {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c : FormFiber n p q) :
    ‖exteriorMap U (U.map conj) c‖ = ‖c‖ := by
  have hmul : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : U.transpose * (1 : Matrix (Fin n) (Fin n) ℂ) * U.map conj = 1 := by
    have ht := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, transpose_conjTranspose, Matrix.transpose_one] at ht
    rwa [Matrix.mul_one]
  have hdetU : IsUnit U.det := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have h := exteriorNorm_congruence (G := 1) (by simp) hdetU c
  rwa [htr, exteriorNorm_one, exteriorNorm_one] at h

/-- **Parseval / Frame Coefficient Isometry**: in any `G`-orthonormal frame `L`,
`⟨f, h⟩_g = orthoInner (frameCoeff L f) (frameCoeff L h)` (`pde:def:frame-coefficients`). -/
theorem exteriorInner_eq_orthoInner_frameCoeff {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f h : FormFiber n p q) :
    exteriorInner G f h = orthoInner (frameCoeff L f) (frameCoeff L h) := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp hL
  have h := exteriorInner_congruence hL.det_G_ne_zero.isUnit hL.det_frameMatrix_ne_zero.isUnit f h
  rw [hm, exteriorInner_one] at h
  exact h.symm

theorem exteriorNormSq_eq_norm_sq_frameCoeff {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f : FormFiber n p q) :
    exteriorNormSq G f = ‖frameCoeff L f‖ ^ 2 := by
  have hm := (isOrthonormalAt_iff_matrix G L).mp hL
  have h := exteriorNormSq_congruence hL.det_G_ne_zero.isUnit hL.det_frameMatrix_ne_zero.isUnit f
  rw [hm, exteriorNormSq_one] at h
  exact h.symm

theorem exteriorNorm_eq_norm_frameCoeff {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (f : FormFiber n p q) :
    exteriorNorm G f = ‖frameCoeff L f‖ := by
  rw [exteriorNorm, exteriorNormSq_eq_norm_sq_frameCoeff hL, Real.sqrt_sq (norm_nonneg _)]

/-- Orthonormality of `{ω_I ∧ ω̄_J}` wrt `exteriorInner G` in any `G`-orthonormal frame `L` with
dual coframe `om`. -/
theorem isOrthonormalWedge_exteriorInner {G : Matrix (Fin n) (Fin n) ℂ}
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om) :
    IsOrthonormalWedge (exteriorInner (p := p) (q := q) G) om := by
  intro I I' J J'
  rw [exteriorInner_eq_orthoInner_frameCoeff hL, hdual.frameCoeff_wedgeBasisElem,
    hdual.frameCoeff_wedgeBasisElem, orthoInner_single]

/-- Frame coefficients as metric inner products `f_{I,J} = ⟨f, ω_I ∧ ω̄_J⟩_g`
(`pde:def:frame-coefficients`). -/
theorem exteriorInner_wedgeBasisElem_right {G : Matrix (Fin n) (Fin n) ℂ}
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om)
    (f : FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    exteriorInner G f (wedgeBasisElem om I J) = FormFiber.coeff (frameCoeff L f) I J := by
  rw [exteriorInner_eq_orthoInner_frameCoeff hL, hdual.frameCoeff_wedgeBasisElem,
    orthoInner_single_right]

/-- Orthonormal wedge expansion `f = ∑_{I,J} ⟨f, ω_I ∧ ω̄_J⟩_g • (ω_I ∧ ω̄_J)`. -/
theorem eq_sum_exteriorInner_wedgeBasisElem {G : Matrix (Fin n) (Fin n) ℂ}
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om)
    (f : FormFiber n p q) :
    f = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      exteriorInner G f (wedgeBasisElem om I J) • wedgeBasisElem om I J := by
  simp_rw [exteriorInner_wedgeBasisElem_right hL hdual]
  exact hdual.eq_sum_frameCoeff_wedgeBasisElem f

/-- Positive definiteness and Hilbert geometry of `exteriorInner G` when `G.PosDef`. -/
theorem exteriorNormSq_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : 0 ≤ exteriorNormSq G f := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
  rw [exteriorNormSq_eq_norm_sq_frameCoeff hL]
  exact sq_nonneg _

theorem exteriorNormSq_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : exteriorNormSq G f = 0 ↔ f = 0 := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
  rw [exteriorNormSq_eq_norm_sq_frameCoeff hL, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h0
    calc f = ofFrameCoeff L (frameCoeff L f) :=
          (ofFrameCoeff_frameCoeff hL.det_frameMatrix_ne_zero f).symm
      _ = ofFrameCoeff L 0 := by rw [h0]
      _ = 0 := exteriorMap_zero _ _
  · rintro rfl
    exact exteriorMap_zero _ _

theorem exteriorNormSq_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {f : FormFiber n p q} (hf : f ≠ 0) : 0 < exteriorNormSq G f :=
  lt_of_le_of_ne (exteriorNormSq_nonneg hG f)
    (fun h0 => hf ((exteriorNormSq_eq_zero_iff hG f).mp h0.symm))

theorem exteriorInner_self_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : exteriorInner G f f = 0 ↔ f = 0 := by
  rw [exteriorInner_self_eq_normSq hG.isHermitian, Complex.ofReal_eq_zero,
    exteriorNormSq_eq_zero_iff hG]

theorem exteriorNorm_nonneg (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q) :
    0 ≤ exteriorNorm G f :=
  Real.sqrt_nonneg _

theorem sq_exteriorNorm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (f : FormFiber n p q) :
    exteriorNorm G f ^ 2 = exteriorNormSq G f :=
  Real.sq_sqrt (exteriorNormSq_nonneg hG f)

theorem exteriorNorm_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f : FormFiber n p q) : exteriorNorm G f = 0 ↔ f = 0 := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
  rw [exteriorNorm_eq_norm_frameCoeff hL, norm_eq_zero]
  constructor
  · intro h0
    calc f = ofFrameCoeff L (frameCoeff L f) :=
          (ofFrameCoeff_frameCoeff hL.det_frameMatrix_ne_zero f).symm
      _ = ofFrameCoeff L 0 := by rw [h0]
      _ = 0 := exteriorMap_zero _ _
  · rintro rfl
    exact exteriorMap_zero _ _

theorem exteriorNorm_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {f : FormFiber n p q} (hf : f ≠ 0) : 0 < exteriorNorm G f :=
  Real.sqrt_pos.mpr (exteriorNormSq_pos hG hf)

/-- Cauchy–Schwarz inequality for `exteriorInner G`. -/
theorem norm_exteriorInner_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f h : FormFiber n p q) :
    ‖exteriorInner G f h‖ ≤ exteriorNorm G f * exteriorNorm G h := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
  rw [exteriorInner_eq_orthoInner_frameCoeff hL, orthoInner_eq_inner,
    exteriorNorm_eq_norm_frameCoeff hL, exteriorNorm_eq_norm_frameCoeff hL, mul_comm]
  exact norm_inner_le_norm (frameCoeff L h) (frameCoeff L f)

/-- Triangle inequality for `exteriorNorm G`. -/
theorem exteriorNorm_add_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (f h : FormFiber n p q) :
    exteriorNorm G (f + h) ≤ exteriorNorm G f + exteriorNorm G h := by
  obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
  rw [exteriorNorm_eq_norm_frameCoeff hL, exteriorNorm_eq_norm_frameCoeff hL,
    exteriorNorm_eq_norm_frameCoeff hL]
  change ‖exteriorMap _ _ (f + h)‖ ≤ _
  rw [exteriorMap_add]
  exact norm_add_le _ _

/-- `exteriorInner G` satisfies all axioms of a Hermitian inner product whenever `G.PosDef`. -/
theorem isHermitianInnerForm_exteriorInner {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    IsHermitianInnerForm (exteriorInner (p := p) (q := q) G) :=
  ⟨isSesquilinearForm_exteriorInner G, exteriorInner_symm hG.isHermitian,
   fun f => ⟨exteriorInner_self_im hG.isHermitian f,
     exteriorNormSq_nonneg hG f, exteriorInner_self_eq_zero_iff hG f⟩⟩

/-- Finite-sum linearity in slot 1 for any sesquilinear form `ip`. -/
theorem IsSesquilinearForm.sum_left {α : Type*} {ip : FormFiber n p q → FormFiber n p q → ℂ}
    (hip : IsSesquilinearForm ip) (s : Finset α) (g : α → FormFiber n p q)
    (h : FormFiber n p q) :
    ip (∑ x ∈ s, g x) h = ∑ x ∈ s, ip (g x) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hip.2.1 0 0 h
    rw [zero_smul, zero_mul] at h0
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hip.1, ih]

/-- Finite-sum conjugate-linearity in slot 2 for any sesquilinear form `ip`. -/
theorem IsSesquilinearForm.sum_right {α : Type*} {ip : FormFiber n p q → FormFiber n p q → ℂ}
    (hip : IsSesquilinearForm ip) (f : FormFiber n p q) (s : Finset α)
    (g : α → FormFiber n p q) :
    ip f (∑ x ∈ s, g x) = ∑ x ∈ s, ip f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hip.2.2.2 0 f 0
    rw [zero_smul, map_zero, zero_mul] at h0
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hip.2.2.1, ih]

/-- Any two sesquilinear forms agreeing on the wedge basis `{ω_I ∧ ω̄_J}` of a dual pair `(L, om)`
coincide everywhere on `FormFiber n p q` (`c83:aux:W9-def-equiv` Step 5). -/
theorem sesquilinear_eq_of_eq_on_wedgeBasis
    {ip₁ ip₂ : FormFiber n p q → FormFiber n p q → ℂ}
    (hip₁ : IsSesquilinearForm ip₁) (hip₂ : IsSesquilinearForm ip₂)
    {L om : Fin n → Cn n} (hdual : IsDualCoframeAt L om)
    (heq : ∀ (I I' : MultiIdx n p) (J J' : MultiIdx n q),
      ip₁ (wedgeBasisElem om I J) (wedgeBasisElem om I' J') =
        ip₂ (wedgeBasisElem om I J) (wedgeBasisElem om I' J'))
    (f h : FormFiber n p q) :
    ip₁ f h = ip₂ f h := by
  conv_lhs => rw [hdual.eq_sum_frameCoeff_wedgeBasisElem f, hdual.eq_sum_frameCoeff_wedgeBasisElem h]
  conv_rhs => rw [hdual.eq_sum_frameCoeff_wedgeBasisElem f, hdual.eq_sum_frameCoeff_wedgeBasisElem h]
  rw [hip₁.sum_left, hip₂.sum_left]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hip₁.sum_left, hip₂.sum_left]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hip₁.2.1, hip₂.2.1]
  congr 1
  rw [hip₁.sum_right, hip₂.sum_right]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [hip₁.sum_right, hip₂.sum_right]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [hip₁.2.2.2, hip₂.2.2.2, heq I I' J J']

/-- **Uniqueness**: if a sesquilinear form `ip` makes `{ω_I ∧ ω̄_J}` orthonormal for *some*
`G`-orthonormal basis `L` with dual basis `om`, then `ip = exteriorInner G`. -/
theorem eq_exteriorInner_of_orthonormal_wedge
    {G : Matrix (Fin n) (Fin n) ℂ}
    {ip : FormFiber n p q → FormFiber n p q → ℂ} (hip : IsSesquilinearForm ip)
    {L om : Fin n → Cn n} (hL : IsOrthonormalAt G L) (hdual : IsDualCoframeAt L om)
    (horth : IsOrthonormalWedge ip om) (f h : FormFiber n p q) :
    ip f h = exteriorInner G f h :=
  sesquilinear_eq_of_eq_on_wedgeBasis hip (isSesquilinearForm_exteriorInner G) hdual
    (fun I I' J J' => by rw [horth, isOrthonormalWedge_exteriorInner hL hdual]) f h

/-- **Basis independence ("for some ⇔ for every") and uniqueness** when `G.PosDef`:
for any sesquilinear form `ip` on `FormFiber n p q`, making `{ω_I ∧ ω̄_J}` orthonormal for *some*
`G`-orthonormal basis is equivalent to making `{ω_I ∧ ω̄_J}` orthonormal for *every*
`G`-orthonormal basis, and both are equivalent to `ip = exteriorInner G`. -/
theorem orthonormalWedge_some_iff_every_and_unique
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {ip : FormFiber n p q → FormFiber n p q → ℂ} (hip : IsSesquilinearForm ip) :
    ((∃ L om : Fin n → Cn n,
        IsOrthonormalAt G L ∧ IsDualCoframeAt L om ∧ IsOrthonormalWedge ip om) ↔
      (∀ L om : Fin n → Cn n,
        IsOrthonormalAt G L → IsDualCoframeAt L om → IsOrthonormalWedge ip om)) ∧
    ((∃ L om : Fin n → Cn n,
        IsOrthonormalAt G L ∧ IsDualCoframeAt L om ∧ IsOrthonormalWedge ip om) ↔
      ∀ f h : FormFiber n p q, ip f h = exteriorInner G f h) := by
  have hex : (∃ L om : Fin n → Cn n,
      IsOrthonormalAt G L ∧ IsDualCoframeAt L om ∧ IsOrthonormalWedge ip om) ↔
      ∀ f h : FormFiber n p q, ip f h = exteriorInner G f h := by
    constructor
    · rintro ⟨L, om, hL, hdual, horth⟩ f h
      exact eq_exteriorInner_of_orthonormal_wedge hip hL hdual horth f h
    · intro heq
      obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
      refine ⟨L, dualCoframeAt L, hL, hL.isDualCoframeAt_dualCoframeAt, ?_⟩
      intro I I' J J'
      rw [heq]
      exact isOrthonormalWedge_exteriorInner hL hL.isDualCoframeAt_dualCoframeAt I I' J J'
  refine ⟨⟨?_, ?_⟩, hex⟩
  · intro hsome L' om' hL' hdual' I I' J J'
    rw [hex.mp hsome]
    exact isOrthonormalWedge_exteriorInner hL' hdual' I I' J J'
  · intro hall
    obtain ⟨L, hL⟩ := exists_isOrthonormalAt_of_posDef hG
    exact ⟨L, dualCoframeAt L, hL, hL.isDualCoframeAt_dualCoframeAt,
      hall L (dualCoframeAt L) hL hL.isDualCoframeAt_dualCoframeAt⟩

end ExteriorInnerAndUniqueness

/-! ## 4. Coordinate-permutation pullback (`c87:aux:W8-permute` Steps 6, 8, 9, 12, 13) -/

section CoordinatePermutation

variable {n p q : ℕ}

/-- Permutation matrix `P_{ab} = 1` if `b = σ(a)` and `0` otherwise
(definitionally equal to `P` in `Catlin.C87.W8.permuteCoordinates`). -/
def permMatrix (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => if b = σ a then 1 else 0

theorem permMatrix_eq_submatrix_one (σ : Equiv.Perm (Fin n)) :
    permMatrix σ = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id := by
  ext a b
  simp [permMatrix, Matrix.one_apply, eq_comm]

@[simp] theorem permMatrix_map_conj (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).map conj = permMatrix σ := by
  ext a b
  by_cases h : b = σ a <;> simp [permMatrix, h]

theorem permMatrix_transpose (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose = permMatrix σ.symm := by
  ext a b
  simp only [Matrix.transpose_apply, permMatrix, Matrix.of_apply]
  have hiff : a = σ b ↔ b = σ.symm a := ⟨fun h => by rw [h, σ.symm_apply_apply],
    fun h => by rw [h, σ.apply_symm_apply]⟩
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

theorem permMatrix_mul (σ τ : Equiv.Perm (Fin n)) :
    permMatrix σ * permMatrix τ = permMatrix (τ * σ) := by
  ext a c
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Fintype.sum_eq_single (σ a)]
  · simp only [↓reduceIte, one_mul]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · intro b hb
    simp [hb]

@[simp] theorem permMatrix_one : permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext a b
  simp [permMatrix, Matrix.one_apply, eq_comm]

@[simp] theorem permMatrix_transpose_mul_self (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose * permMatrix σ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul]
  have h : σ * σ.symm = 1 := by ext x; simp
  rw [h, permMatrix_one]

@[simp] theorem permMatrix_mul_transpose_self (σ : Equiv.Perm (Fin n)) :
    permMatrix σ * (permMatrix σ).transpose = 1 := by
  rw [permMatrix_transpose, permMatrix_mul]
  have h : σ.symm * σ = 1 := by ext x; simp
  rw [h, permMatrix_one]

theorem det_permMatrix (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [permMatrix_eq_submatrix_one, Matrix.det_permute, Matrix.det_one]
  simp

theorem isUnit_det_permMatrix (σ : Equiv.Perm (Fin n)) :
    IsUnit (permMatrix σ).det := by
  have hd := congrArg Matrix.det (permMatrix_transpose_mul_self σ)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd

theorem det_perm_congruence (G : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) :
    ((permMatrix σ).transpose * G * permMatrix σ).det = G.det := by
  calc ((permMatrix σ).transpose * G * permMatrix σ).det
      = (permMatrix σ).transpose.det * G.det * (permMatrix σ).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = G.det * ((permMatrix σ).transpose * permMatrix σ).det := by
          rw [Matrix.det_mul]; ring
    _ = G.det := by rw [permMatrix_transpose_mul_self, Matrix.det_one, mul_one]

theorem posDef_perm_congruence {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (σ : Equiv.Perm (Fin n)) :
    ((permMatrix σ).transpose * G * permMatrix σ).PosDef := by
  have hc : (permMatrix σ).conjTranspose = (permMatrix σ).transpose := by
    rw [← conjTranspose_map_conj, permMatrix_map_conj]
  rw [← hc]
  exact hG.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_permMatrix σ)))

/-- Minor of `permMatrix σ` on strictly increasing multi-indices `I, I'` equals `tupleSign` when
`I = mapPerm σ.symm I'` and `0` otherwise. -/
theorem det_submatrix_permMatrix_toTuple {r : ℕ} (σ : Equiv.Perm (Fin n))
    (I I' : MultiIdx n r) :
    ((permMatrix σ).submatrix I.toTuple I'.toTuple).det =
      if I = MultiIdx.mapPerm σ.symm I' then tupleSign (σ.symm ∘ I'.toTuple) else 0 := by
  let ht : Function.Injective (σ.symm ∘ I'.toTuple) :=
    σ.symm.injective.comp I'.injective_toTuple
  let I₀ : MultiIdx n r := MultiIdx.mapPerm σ.symm I'
  have hof : MultiIdx.ofTuple ht = I₀ := MultiIdx.ofTuple_comp_perm_left σ.symm I' ht
  by_cases hI : I = MultiIdx.mapPerm σ.symm I'
  · rw [hI]
    simp only [↓reduceIte]
    change ((permMatrix σ).submatrix I₀.toTuple I'.toTuple).det = _
    have hsub : (permMatrix σ).submatrix I₀.toTuple I'.toTuple =
        (1 : Matrix (Fin r) (Fin r) ℂ).submatrix (sortPerm ht).symm id := by
      ext a b
      simp only [Matrix.submatrix_apply, permMatrix, Matrix.of_apply, id_eq, Matrix.one_apply]
      have hsort : I₀.toTuple (sortPerm ht b) = σ.symm (I'.toTuple b) := by
        simpa [hof] using toTuple_sortPerm_apply ht b
      have hiff : I'.toTuple b = σ (I₀.toTuple a) ↔ (sortPerm ht).symm a = b := by
        constructor
        · intro heq
          have h1 : σ.symm (I'.toTuple b) = I₀.toTuple a := by
            rw [heq, σ.symm_apply_apply]
          rw [← hsort] at h1
          have h2 : sortPerm ht b = a := I₀.injective_toTuple h1
          rw [← h2, Equiv.symm_apply_apply]
        · intro heq
          rw [← heq, Equiv.apply_symm_apply] at hsort
          rw [hsort, σ.apply_symm_apply, heq]
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    rw [hsub, Matrix.det_permute, Matrix.det_one, tupleSign_of_injective ht]
    have hsign : Equiv.Perm.sign (sortPerm ht).symm = Equiv.Perm.sign (sortPerm ht) := by
      rw [← Equiv.Perm.inv_def, map_inv, Int.units_inv_eq_self]
    simp [hsign]
  · simp only [hI, ↓reduceIte]
    have hnot_sub : ¬ (I₀.1 ⊆ I.1) := by
      intro hsub
      apply hI
      symm
      apply MultiIdx.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [I₀.2, I.2])
    obtain ⟨x, hxI₀, hxI⟩ := Finset.not_subset.mp hnot_sub
    have hx' : x ∈ (MultiIdx.ofTuple ht).1 := hof.symm ▸ hxI₀
    obtain ⟨b, hb⟩ := (MultiIdx.mem_ofTuple ht x).mp hx'
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro a
    simp only [Matrix.submatrix_apply, permMatrix, Matrix.of_apply, ite_eq_right_iff]
    intro heq
    exfalso
    apply hxI
    have hxa : x = I.toTuple a := by
      calc x = σ.symm (I'.toTuple b) := hb.symm
        _ = σ.symm (σ (I.toTuple a)) := by rw [heq]
        _ = I.toTuple a := σ.symm_apply_apply _
    exact hxa ▸ I.toTuple_mem a

/-- `FormFiber.pullbackPerm σ` coincides unconditionally with `exteriorMap (permMatrix σ) (permMatrix σ)`. -/
theorem pullbackPerm_eq_exteriorMap (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    FormFiber.pullbackPerm σ f = exteriorMap (permMatrix σ) (permMatrix σ) f := by
  apply FormFiber.ext
  intro I' J'
  simp only [FormFiber.coeff_pullbackPerm, exteriorMap, FormFiber.coeff_ofCoeff,
    det_submatrix_permMatrix_toTuple]
  rw [Fintype.sum_eq_single (MultiIdx.mapPerm σ.symm I')
    (fun I hI => by simp [hI])]
  rw [Fintype.sum_eq_single (MultiIdx.mapPerm σ.symm J')
    (fun J hJ => by simp [hJ])]
  have hI : Function.Injective (σ.symm ∘ I'.toTuple) :=
    σ.symm.injective.comp I'.injective_toTuple
  have hJ : Function.Injective (σ.symm ∘ J'.toTuple) :=
    σ.symm.injective.comp J'.injective_toTuple
  simp only [↓reduceIte, FormFiber.tupleCoeff, tupleExt_eq, hI, hJ, ↓reduceDIte,
    MultiIdx.ofTuple_comp_perm_left]
  ring

/-- **Fibrewise Isometry of Coordinate Permutation Pullback** (`c87:aux:W8-permute` Step 8):
`⟨σ^* f, σ^* h⟩_{Pᵀ G P} = ⟨f, h⟩_g`. -/
theorem exteriorInner_pullbackPerm {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (σ : Equiv.Perm (Fin n)) (f h : FormFiber n p q) :
    exteriorInner ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) (FormFiber.pullbackPerm σ h) =
      exteriorInner G f h := by
  have hc := exteriorInner_congruence hG (isUnit_det_permMatrix σ) f h
  rwa [permMatrix_map_conj σ, ← pullbackPerm_eq_exteriorMap, ← pullbackPerm_eq_exteriorMap] at hc

theorem exteriorNormSq_pullbackPerm {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    exteriorNormSq ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) = exteriorNormSq G f := by
  simp [exteriorNormSq, exteriorInner_pullbackPerm hG]

theorem exteriorNorm_pullbackPerm {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (σ : Equiv.Perm (Fin n)) (f : FormFiber n p q) :
    exteriorNorm ((permMatrix σ).transpose * G * permMatrix σ)
      (FormFiber.pullbackPerm σ f) = exteriorNorm G f := by
  simp [exteriorNorm, exteriorNormSq_pullbackPerm hG]

/-- Frame-coefficient invariance under coordinate permutation (`c87:aux:W8-permute` Step 13):
if `L_j = P L'_j` (`frameMatrix L = permMatrix σ * frameMatrix L'`), then
`frameCoeff L' (FormFiber.pullbackPerm σ f) = frameCoeff L f`. -/
theorem frameCoeff_pullbackPerm {L L' : Fin n → Cn n} (σ : Equiv.Perm (Fin n))
    (hL : ∀ j : Fin n, L j = Cn.mk ((permMatrix σ).mulVec (L' j).ofLp))
    (f : FormFiber n p q) :
    frameCoeff L' (FormFiber.pullbackPerm σ f) = frameCoeff L f := by
  have hmat : frameMatrix L = permMatrix σ * frameMatrix L' := by
    ext i j
    simp [frameMatrix, hL j, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  unfold frameCoeff
  rw [hmat, Matrix.map_mul, permMatrix_map_conj, ← exteriorMap_comp, ← pullbackPerm_eq_exteriorMap]

end CoordinatePermutation

/-! ## 5. Smooth dependence on a parameter (`found:hermitian-exterior` final clause) -/

section SmoothDependence

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n p q : ℕ}

/-- Entrywise `C^k` smoothness of `(G x)⁻¹` on `U` whenever `G` is entrywise `C^k` on `U` with
`(G x).det ≠ 0` on `U`. -/
theorem contDiffOn_inv_entry_of_det_ne_zero {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_det : ∀ x ∈ U, (G x).det ≠ 0) (j l : Fin n) :
    ContDiffOn ℝ k (fun x => (G x)⁻¹ j l) U := by
  have hdet_smooth : ContDiffOn ℝ k (fun x => (G x).det) U := by
    have heq : (fun x => (G x).det) =
        fun x => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, G x (σ i) i := by
      funext x
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun i _ => hG_smooth (σ i) i)
  have hadj : ContDiffOn ℝ k (fun x => (G x).adjugate j l) U := by
    have heq : (fun x => (G x).adjugate j l) =
        fun x => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin n, Matrix.updateRow (G x) l (Pi.single j 1) (σ i) i := by
      funext x
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
    by_cases hσ : σ i = l
    · simp [hσ, Matrix.updateRow_self, contDiffOn_const]
    · simp [Matrix.updateRow_ne hσ, hG_smooth (σ i) i]
  have hinv_eq : (fun x => (G x)⁻¹ j l) =
      fun x => ((G x).det)⁻¹ * (G x).adjugate j l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_smooth.inv hG_det).mul hadj

/-- `C^k` smoothness of each Cauchy–Binet minor entry of `(G x)⁻¹` on `U`. -/
theorem contDiffOn_submatrix_inv_det {r : ℕ} {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_det : ∀ x ∈ U, (G x).det ≠ 0) (I I' : MultiIdx n r) :
    ContDiffOn ℝ k (fun x => (((G x)⁻¹).submatrix I.toTuple I'.toTuple).det) U ∧
      ContDiffOn ℝ k (fun x => (((G x)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) U := by
  have hinv := contDiffOn_inv_entry_of_det_ne_zero hG_smooth hG_det
  constructor
  · have heq : (fun x => (((G x)⁻¹).submatrix I.toTuple I'.toTuple).det) =
        fun x => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin r, (G x)⁻¹ (I.toTuple (σ a)) (I'.toTuple a) := by
      funext x
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun a _ => hinv _ _)
  · have heq : (fun x => (((G x)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun x => ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin r, (G x)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext x
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun a _ => hinv _ _)

/-- **Smooth dependence on a parameter** (`found:hermitian-exterior`): if `G` is entrywise `C^k` on
`U ⊆ P` with `(G x).det ≠ 0` on `U`, and `u, v : P → FormFiber n p q` are `C^k` on `U`, then
`x ↦ exteriorInner (G x) (u x) (v x)` and `x ↦ exteriorNormSq (G x) (u x)` are `C^k` on `U`. -/
theorem contDiffOn_exteriorInner_of_det_ne_zero {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_det : ∀ x ∈ U, (G x).det ≠ 0)
    {u v : P → FormFiber n p q} (hu : ContDiffOn ℝ k u U) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun x => exteriorInner (G x) (u x) (v x)) U := by
  unfold exteriorInner
  refine ContDiffOn.sum fun I _ => ContDiffOn.sum fun I' _ =>
    ContDiffOn.sum fun J _ => ContDiffOn.sum fun J' _ => ?_
  have hd1 := (contDiffOn_submatrix_inv_det hG_smooth hG_det I I').2
  have hd2 := (contDiffOn_submatrix_inv_det hG_smooth hG_det J J').1
  have huIJ : ContDiffOn ℝ k (fun x => FormFiber.coeff (u x) I J) U :=
    ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hu
  have hvIJ : ContDiffOn ℝ k (fun x => conj (FormFiber.coeff (v x) I' J')) U :=
    Complex.conjCLE.contDiff.comp_contDiffOn
      (((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hv)
  exact ((hd1.mul hd2).mul huIJ).mul hvIJ

theorem contDiffOn_exteriorInner {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    {u v : P → FormFiber n p q} (hu : ContDiffOn ℝ k u U) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun x => exteriorInner (G x) (u x) (v x)) U :=
  contDiffOn_exteriorInner_of_det_ne_zero hG_smooth
    (fun x hx => det_ne_zero_of_posDef (hG_pos x hx)) hu hv

theorem contDiffOn_exteriorInner_const {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    (f h : FormFiber n p q) :
    ContDiffOn ℝ k (fun x => exteriorInner (G x) f h) U :=
  contDiffOn_exteriorInner hG_smooth hG_pos contDiffOn_const contDiffOn_const

theorem contDiffOn_exteriorNormSq {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    {u : P → FormFiber n p q} (hu : ContDiffOn ℝ k u U) :
    ContDiffOn ℝ k (fun x => exteriorNormSq (G x) (u x)) U :=
  Complex.reCLM.contDiff.comp_contDiffOn
    (contDiffOn_exteriorInner hG_smooth hG_pos hu hu)

theorem contDiffOn_exteriorNormSq_const {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    (f : FormFiber n p q) :
    ContDiffOn ℝ k (fun x => exteriorNormSq (G x) f) U :=
  contDiffOn_exteriorNormSq hG_smooth hG_pos contDiffOn_const

theorem contDiffOn_exteriorNorm {k : WithTop ℕ∞} {U : Set P}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiffOn ℝ k (fun x => G x j l) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    {u : P → FormFiber n p q} (hu : ContDiffOn ℝ k u U)
    (hu_ne : ∀ x ∈ U, u x ≠ 0) :
    ContDiffOn ℝ k (fun x => exteriorNorm (G x) (u x)) U := by
  intro x hx
  exact (Real.contDiffAt_sqrt
    (exteriorNormSq_pos (hG_pos x hx) (hu_ne x hx)).ne').comp_contDiffWithinAt x
    (contDiffOn_exteriorNormSq hG_smooth hG_pos hu x hx)

theorem contDiff_exteriorInner {k : WithTop ℕ∞}
    {G : P → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j l : Fin n, ContDiff ℝ k (fun x => G x j l))
    (hG_pos : ∀ x : P, (G x).PosDef)
    {u v : P → FormFiber n p q} (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x => exteriorInner (G x) (u x) (v x)) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_exteriorInner (fun j l => (hG_smooth j l).contDiffOn)
    (fun x _ => hG_pos x) hu.contDiffOn hv.contDiffOn

end SmoothDependence

/-! ## 6. Abstract `n`-dimensional complex vector space Gram bridge -/

section AbstractVectorSpace

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Gram matrix `G_{jk} = g(b_j, b_k)` of a sesquilinear form `g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ` with
respect to a `ℂ`-basis `b : Module.Basis (Fin n) ℂ E`. -/
noncomputable def gramMatrixOfBasis (b : Module.Basis (Fin n) ℂ E) (g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => g (b j) (b k)

theorem gramMatrixOfBasis_inner_eq (b : Module.Basis (Fin n) ℂ E) (g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (x y : E) :
    g x y = hermInner (gramMatrixOfBasis b g) (Cn.mk (b.equivFun x)) (Cn.mk (b.equivFun y)) := by
  calc g x y
      = g (∑ j : Fin n, b.equivFun x j • b j) (∑ k : Fin n, b.equivFun y k • b k) := by
          rw [b.sum_equivFun x, b.sum_equivFun y]
    _ = ∑ j : Fin n, b.equivFun x j * g (b j) (∑ k : Fin n, b.equivFun y k • b k) := by
          rw [_root_.map_sum g, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [g.map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          gramMatrixOfBasis b g j k * b.equivFun x j * conj (b.equivFun y k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [LinearMap.map_smulₛₗ, smul_eq_mul, gramMatrixOfBasis]
          ring
    _ = hermInner (gramMatrixOfBasis b g) (Cn.mk (b.equivFun x)) (Cn.mk (b.equivFun y)) := rfl

theorem posDef_gramMatrixOfBasis (b : Module.Basis (Fin n) ℂ E) (g : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (hsymm : ∀ x y : E, g y x = conj (g x y))
    (hpos : ∀ x : E, x ≠ 0 → 0 < (g x x).re) :
    (gramMatrixOfBasis b g).PosDef := by
  have hherm : (gramMatrixOfBasis b g).IsHermitian := by
    ext j k
    simpa [Matrix.conjTranspose_apply, gramMatrixOfBasis] using (hsymm (b k) (b j)).symm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, ?_⟩
  intro c hc
  let x : E := b.equivFun.symm (star c)
  have hbx : b.equivFun x = star c := b.equivFun.apply_symm_apply (star c)
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hc
    have hsc : star c = 0 := by rw [← hbx, hx0, map_zero]
    simpa using congrArg star hsc
  have hgx : g x x = dotProduct (star c) ((gramMatrixOfBasis b g).mulVec c) := by
    rw [gramMatrixOfBasis_inner_eq b g x x, hbx, hermInner_self_eq_dotProduct]
    simp
  rw [← hgx, Complex.lt_def]
  have him : (g x x).im = 0 := by
    have h := congrArg Complex.im (hsymm x x)
    simp only [Complex.conj_im] at h
    linarith
  exact ⟨hpos x hx_ne, him.symm⟩

end AbstractVectorSpace

end Catlin.Standard.Algebra

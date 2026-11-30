import Catlin.C83.W9a.Setting
import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5a.Hq

/-!
# Catlin.C83.W9a.AdmissibleSystem

Admissible systems `(Uc, Ψ, coframe)` at `z₀ ∈ bΩ`, dual `(1,0)` frames `L`, chart pushforward
coefficients `b_{ji}`, normal gradient factor `a = |∂r|_g ∘ Ψ⁻¹`, and chart volume density
`κ̃ = (κ ∘ Ψ⁻¹) |det DΨ⁻¹|` (Definition 19.4, blueprint `c83:aux:W9-admissible`).

## Main declarations

* `(1,0)`-covector algebra: `covectorPair`, `delCovector`, `delR`, `covectorInnerAt`,
  `covectorNormSqAt`, `covectorNormAt`, `delRNorm`, `coframeMatrix`, `dualFrameAt`,
  `IsOrthonormalCoframeAt`, `IsAdaptedCoframeAt`, and duality with `C87.IsOrthonormalAt`
  (`isOrthonormalCoframeAt_iff_dual`).
* `Catlin.C83.W9.AdmissibleSystem S` (`[c83:aux:W9-admissible]`): bundles open `Uc ⊆ S.Vr ∩ S.Nhd`
  with `S.z₀ ∈ Uc`, `C^∞` diffeomorphism `Ψ : Uc → Ψ '' Uc ⊆ ℝ^{2n-1} × ℝ` (with inverse `Ψinv`
  and `(Ψ z).2 = S.r z`), and `C^∞` `g`-orthonormal `(1,0)`-coframe `coframe` on `Uc` with
  `coframe S.normalIdx z = |∂r(z)|_g⁻¹ • ∂r(z)`.
* Dual `(1,0)` frame `AdmissibleSystem.L`, satisfying `L_j r = L̄_j r = 0` for `j ≠ S.normalIdx`
  and `L_n r = L̄_n r = |∂r|_g > 0` on `Uc`.
* Chart coefficients `AdmissibleSystem.bCoeff` (`L̄_j = ∑_{i=1}^{2n} b_{ji}(y) ∂_{y_i}`,
  `L_j = ∑_i conj(b_{ji}(y)) ∂_{y_i}`), `AdmissibleSystem.aFn` (`a = |∂r|_g ∘ Ψ⁻¹ > 0`),
  and `AdmissibleSystem.tildeKappa` (`κ̃ = (κ ∘ Ψ⁻¹) |det DΨ⁻¹| > 0`), with proved boundary
  identities `b_{j, 2n} = 0` (`j ≠ S.normalIdx`) and `b_{n, 2n} = a > 0`.
* Restriction `AdmissibleSystem.restrict`, frame components `formCoeff` / `coeffIJ` / `ofCoeff`,
  and two-way bridges `AdmissibleSystem.ofBoundaryChart` / `AdmissibleSystem.toBoundaryChart`
  with `C87.BoundaryChart` (`c83:aux:W9-def-equiv` Steps 1–3).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C83.W9

/-! ## 1. `(1,0)`-covector metric, `∂r`, and dual `(1,0)`-frames -/

section CovectorsAndCoframes

variable {n : ℕ}

/-- Pairing `α(X) = ∑_i α_i X^i` between a `(1,0)`-covector `α = ∑_i α_i dz_i` and a `(1,0)`-vector
`X = ∑_i X^i ∂_{z_i}` in `ℂⁿ`. -/
def covectorPair (α X : Cn n) : ℂ :=
  ∑ i : Fin n, α i * X i

/-- `(1,0)`-differential `∂f(z) = ∑_i (∂_{z_i} f)(z) dz_i` as a covector in `ℂⁿ`. -/
noncomputable def delCovector (f : Cn n → ℂ) (z : Cn n) : Cn n :=
  Cn.mk fun i => dz i f z

/-- `(1,0)`-differential `∂r(z)` of the local defining function `S.r`. -/
noncomputable def delR (S : Setting n) (z : Cn n) : Cn n :=
  delCovector (cplx S.r) z

/-- Induced Hermitian inner product `⟨α, β⟩_g = ∑_{i,k} (G⁻¹)ᵀ_{ik} α_i conj(β_k)` on `Λ^{1,0}_z`
(`ℂ`-linear in `α`, conjugate-linear in `β`). -/
noncomputable def covectorInnerAt (G : Matrix (Fin n) (Fin n) ℂ) (α β : Cn n) : ℂ :=
  C87.metricInnerAt (G⁻¹).transpose α β

/-- Squared induced metric norm `|α|_g² = Re⟨α, α⟩_g` on `Λ^{1,0}_z`. -/
noncomputable def covectorNormSqAt (G : Matrix (Fin n) (Fin n) ℂ) (α : Cn n) : ℝ :=
  C87.metricNormSqAt (G⁻¹).transpose α

/-- Induced metric norm `|α|_g = √(|α|_g²)` on `Λ^{1,0}_z`. -/
noncomputable def covectorNormAt (G : Matrix (Fin n) (Fin n) ℂ) (α : Cn n) : ℝ :=
  C87.metricNormAt (G⁻¹).transpose α

/-- Pointwise `g`-norm `|∂r(z)|_g` of `∂r(z)` (`c83:aux:W9-admissible`). -/
noncomputable def delRNorm (S : Setting n) (z : Cn n) : ℝ :=
  covectorNormAt (S.G z) (delR S z)

/-- Row matrix `A_{ai} = (om a)_i` of an `n`-tuple `om` of `(1,0)`-covectors (`ω_a = ∑_i A_{ai} dz_i`). -/
def coframeMatrix (om : Fin n → Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  fun a i => om a i

/-- Dual `(1,0)`-frame `L_b = ∑_i (A⁻¹)_{ib} ∂_{z_i}` associated to a `(1,0)`-coframe `om`. -/
noncomputable def dualFrameAt (om : Fin n → Cn n) : Fin n → Cn n :=
  fun b => Cn.mk fun i => (coframeMatrix om)⁻¹ i b

/-- Dual `(1,0)`-coframe `ω_a = ∑_i ((frameMatrix L)⁻¹)_{ai} dz_i` associated to a `(1,0)`-frame `L`. -/
noncomputable def dualCoframeAt (L : Fin n → Cn n) : Fin n → Cn n :=
  fun a => Cn.mk fun i => (C87.frameMatrix L)⁻¹ a i

/-- Pointwise `G`-orthonormality of a `(1,0)`-coframe `om = (ω_1, …, ω_n)`:
`⟨ω_a, ω_b⟩_g = δ_{ab}` (`c83:aux:W9-admissible` (3)). -/
def IsOrthonormalCoframeAt (G : Matrix (Fin n) (Fin n) ℂ) (om : Fin n → Cn n) : Prop :=
  ∀ a b : Fin n, covectorInnerAt G (om a) (om b) = if a = b then 1 else 0

/-- Pointwise `g_z`-orthonormal `(1,0)`-coframe adapted to `r` (`ω_n = ∂r / |∂r|_g`,
`c83:aux:W9-admissible` (3), `c83:aux:W9-subelliptic`). -/
def IsAdaptedCoframeAt (S : Setting n) (z : Cn n) (om : Fin n → Cn n) : Prop :=
  IsOrthonormalCoframeAt (S.G z) om ∧
    om S.normalIdx = ((delRNorm S z)⁻¹ : ℂ) • delR S z

@[simp] theorem covectorPair_delCovector (f : Cn n → ℂ) (z X : Cn n) :
    covectorPair (delCovector f z) X = dAt f z X := by
  simp [covectorPair, delCovector, dAt_def]

theorem covectorPair_delCovector_vfield (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    covectorPair (delCovector f z) (L z) = L.apply f z := by
  simp [covectorPair, delCovector, VField.apply_def, mul_comm]

theorem covectorPair_smul_left (c : ℂ) (α X : Cn n) :
    covectorPair (c • α) X = c * covectorPair α X := by
  simp only [covectorPair, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem frameMatrix_dualFrameAt (om : Fin n → Cn n) :
    C87.frameMatrix (dualFrameAt om) = (coframeMatrix om)⁻¹ := by
  ext i b
  rfl

theorem coframeMatrix_dualCoframeAt (L : Fin n → Cn n) :
    coframeMatrix (dualCoframeAt L) = (C87.frameMatrix L)⁻¹ := by
  ext a i
  rfl

theorem dualFrameAt_dualCoframeAt {L : Fin n → Cn n} (hdet : IsUnit (C87.frameMatrix L).det) :
    dualFrameAt (dualCoframeAt L) = L := by
  funext b
  apply Cn.ext
  intro i
  change ((coframeMatrix (dualCoframeAt L))⁻¹) i b = L b i
  rw [coframeMatrix_dualCoframeAt, Matrix.nonsing_inv_nonsing_inv _ hdet]
  rfl

theorem coframeMatrix_coord : coframeMatrix (Cn.e : Fin n → Cn n) = 1 := by
  ext a i
  simp [coframeMatrix, Cn.e, Matrix.one_apply, eq_comm]

theorem isOrthonormalCoframeAt_iff_matrix (G : Matrix (Fin n) (Fin n) ℂ) (om : Fin n → Cn n) :
    IsOrthonormalCoframeAt G om ↔
      coframeMatrix om * (G⁻¹).transpose * (coframeMatrix om).conjTranspose = 1 := by
  have hentry : ∀ a b : Fin n,
      (coframeMatrix om * (G⁻¹).transpose * (coframeMatrix om).conjTranspose) a b =
        covectorInnerAt G (om a) (om b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, coframeMatrix,
      covectorInnerAt, C87.metricInnerAt]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro h
    ext a b
    rw [hentry a b, h a b, Matrix.one_apply]
  · intro h a b
    rw [← hentry a b, congrFun (congrFun h a) b, Matrix.one_apply]

theorem IsOrthonormalCoframeAt.det_coframeMatrix_ne_zero {G : Matrix (Fin n) (Fin n) ℂ}
    {om : Fin n → Cn n} (h : IsOrthonormalCoframeAt G om) :
    (coframeMatrix om).det ≠ 0 := by
  have hm := (isOrthonormalCoframeAt_iff_matrix G om).mp h
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul, zero_mul] at hd
  exact zero_ne_one hd

theorem IsOrthonormalCoframeAt.covectorPair_dualFrameAt {G : Matrix (Fin n) (Fin n) ℂ}
    {om : Fin n → Cn n} (h : IsOrthonormalCoframeAt G om) (a b : Fin n) :
    covectorPair (om a) (dualFrameAt om b) = if a = b then 1 else 0 := by
  have hmul : coframeMatrix om * (coframeMatrix om)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ h.det_coframeMatrix_ne_zero.isUnit
  have hab := congrFun (congrFun hmul a) b
  simpa [Matrix.mul_apply, coframeMatrix, dualFrameAt, covectorPair, Matrix.one_apply] using hab

/-- When `G` and `coframeMatrix om` are invertible, `om` is a `G`-orthonormal `(1,0)`-coframe iff
its dual `(1,0)`-frame `dualFrameAt om` is `G`-orthonormal (`c83:aux:W9-def-equiv` Step 1). -/
theorem isOrthonormalCoframeAt_iff_dual {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (om : Fin n → Cn n) (hdetA : IsUnit (coframeMatrix om).det) :
    IsOrthonormalCoframeAt G om ↔ C87.IsOrthonormalAt G (dualFrameAt om) := by
  rw [isOrthonormalCoframeAt_iff_matrix, C87.isOrthonormalAt_iff_matrix, frameMatrix_dualFrameAt]
  set A := coframeMatrix om
  have hdetInv : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hdetA.ringInverse
  have hdetInvT : IsUnit (A⁻¹.transpose).det := by
    rw [Matrix.det_transpose]
    exact hdetInv
  constructor
  · intro h
    have hGiT : (G⁻¹).transpose = A⁻¹ * (A⁻¹).conjTranspose := by
      have hH : A.conjTranspose * (A⁻¹).conjTranspose = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul A hdetA, Matrix.conjTranspose_one]
      calc (G⁻¹).transpose
          = (A⁻¹ * A) * (G⁻¹).transpose * (A.conjTranspose * (A⁻¹).conjTranspose) := by
            rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul, hH, Matrix.mul_one]
        _ = A⁻¹ * (A * (G⁻¹).transpose * A.conjTranspose) * (A⁻¹).conjTranspose := by
            simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A⁻¹).conjTranspose := by rw [h, Matrix.mul_one]
    have hGi : G⁻¹ = (A⁻¹).map conj * (A⁻¹).transpose := by
      have ht := congrArg Matrix.transpose hGiT
      rw [Matrix.transpose_transpose, Matrix.transpose_mul] at ht
      have hc : ((A⁻¹).conjTranspose).transpose = (A⁻¹).map conj := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
      rwa [hc] at ht
    calc A⁻¹.transpose * G * (A⁻¹).map conj
        = A⁻¹.transpose * G * (A⁻¹).map conj * (A⁻¹.transpose * (A⁻¹.transpose)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetInvT, Matrix.mul_one]
      _ = A⁻¹.transpose * (G * ((A⁻¹).map conj * A⁻¹.transpose)) * (A⁻¹.transpose)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = A⁻¹.transpose * (G * G⁻¹) * (A⁻¹.transpose)⁻¹ := by rw [← hGi]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetInvT]
  · intro h
    have hL : C87.IsOrthonormalAt G (dualFrameAt om) :=
      (C87.isOrthonormalAt_iff_matrix G (dualFrameAt om)).mpr (by rwa [frameMatrix_dualFrameAt])
    rw [hL.transpose_inv_G_eq, frameMatrix_dualFrameAt]
    have hH : A⁻¹.conjTranspose * A.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv A hdetA, Matrix.conjTranspose_one]
    calc A * (A⁻¹ * A⁻¹.conjTranspose) * A.conjTranspose
        = (A * A⁻¹) * (A⁻¹.conjTranspose * A.conjTranspose) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hdetA, hH, Matrix.mul_one]

theorem IsOrthonormalCoframeAt.isOrthonormalAt_dual {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : IsUnit G.det) {om : Fin n → Cn n} (h : IsOrthonormalCoframeAt G om) :
    C87.IsOrthonormalAt G (dualFrameAt om) :=
  (isOrthonormalCoframeAt_iff_dual hG om h.det_coframeMatrix_ne_zero.isUnit).mp h

theorem isOrthonormalCoframeAt_dualCoframeAt {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : C87.IsOrthonormalAt G L) :
    IsOrthonormalCoframeAt G (dualCoframeAt L) := by
  have hdetL : IsUnit (C87.frameMatrix L).det := hL.det_frameMatrix_ne_zero.isUnit
  have hdetG : IsUnit G.det := hL.det_G_ne_zero.isUnit
  have hdetA : IsUnit (coframeMatrix (dualCoframeAt L)).det := by
    rw [coframeMatrix_dualCoframeAt, Matrix.det_nonsing_inv]
    exact hdetL.ringInverse
  rw [isOrthonormalCoframeAt_iff_dual hdetG (dualCoframeAt L) hdetA,
    dualFrameAt_dualCoframeAt hdetL]
  exact hL

/-- Positive definiteness of `covectorNormSqAt G` whenever `G.PosDef`. -/
theorem covectorNormSqAt_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {α : Cn n} (hα : α ≠ 0) :
    0 < covectorNormSqAt G α := by
  have hL := C87.isOrthonormalAt_canonicalFrame hG
  set M := C87.frameMatrix (C87.canonicalFrame G)
  let w : Cn n := Cn.mk fun b => ∑ i : Fin n, α i * M i b
  have hw_eq : covectorInnerAt G α α = ∑ b : Fin n, w b * conj (w b) := by
    unfold covectorInnerAt C87.metricInnerAt
    rw [hL.transpose_inv_G_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, w, map_sum, map_mul]
    calc (∑ i : Fin n, ∑ k : Fin n, (∑ b : Fin n, M i b * conj (M k b)) * α i * conj (α k))
        = ∑ i : Fin n, ∑ k : Fin n, ∑ b : Fin n, (α i * M i b) * (conj (α k) * conj (M k b)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin n, ∑ i : Fin n, ∑ k : Fin n, (α i * M i b) * (conj (α k) * conj (M k b)) := by
          trans (∑ i : Fin n, ∑ b : Fin n, ∑ k : Fin n, (α i * M i b) * (conj (α k) * conj (M k b)))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ b : Fin n, (∑ i : Fin n, α i * M i b) * (∑ k : Fin n, conj (α k) * conj (M k b)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hα
    have hmul : M.transpose.mulVec α.ofLp = 0 := by
      ext b
      have hb : w b = 0 := congrArg (fun v : Cn n => v b) hw0
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, w, mul_comm] using hb
    have hdetT : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]
      exact hL.det_frameMatrix_ne_zero.isUnit
    have hα0 : α.ofLp = 0 := by
      calc α.ofLp = (M.transpose⁻¹ * M.transpose).mulVec α.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
        _ = M.transpose⁻¹.mulVec (M.transpose.mulVec α.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact Cn.ext fun i => congrFun hα0 i
  have hnorm : covectorNormSqAt G α = ‖w‖ ^ 2 := by
    change (covectorInnerAt G α α).re = ‖w‖ ^ 2
    rw [hw_eq, PiLp.norm_sq_eq_of_L2]
    have h : (∑ b : Fin n, w b * conj (w b)) = ∑ b : Fin n, ((‖w b‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hnorm]
  exact pow_pos (norm_pos_iff.mpr hw_ne) 2

theorem delR_ne_zero (S : Setting n) {z : Cn n} (hz : z ∈ S.Vr) :
    delR S z ≠ 0 := by
  intro h0
  apply S.isDefining_r.dr_ne z hz
  have hdiffr : DifferentiableAt ℝ S.r z :=
    (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
      (S.isDefining_r.isOpen.mem_nhds hz)
  have hfcplx : ∀ u : Cn n, fderiv ℝ (cplx S.r) z u = (fderiv ℝ S.r z u : ℂ) := by
    intro u
    have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffr
    rw [Complex.ofRealCLM.fderiv] at hcomp
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
  have hcoord : ∀ i : Fin n, fderiv ℝ S.r z (Cn.e i) = 0 ∧
      fderiv ℝ S.r z (Complex.I • Cn.e i) = 0 := by
    intro i
    have hi : dz i (cplx S.r) z = 0 := congrArg (fun v : Cn n => v i) h0
    simp only [dz, dzDir, hfcplx] at hi
    have hre := congrArg Complex.re hi
    have him := congrArg Complex.im hi
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    norm_num at hre him
    exact ⟨by linarith, by linarith⟩
  ext u
  rw [Cn.eq_sum_smul_e u, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc : u i • (Cn.e i : Cn n) =
      ((u i).re : ℝ) • Cn.e i + ((u i).im : ℝ) • (Complex.I • Cn.e i) := by
    conv_lhs => rw [← Complex.re_add_im (u i)]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  rw [hc, map_add, map_smul, map_smul, (hcoord i).1, (hcoord i).2]
  simp

theorem delRNorm_pos (S : Setting n) {z : Cn n} (hzVr : z ∈ S.Vr) (hzNhd : z ∈ S.Nhd) :
    0 < delRNorm S z :=
  Real.sqrt_pos.mpr (covectorNormSqAt_pos (S.posDef_G z hzNhd) (delR_ne_zero S hzVr))

theorem contDiffOn_delRNorm (S : Setting n) :
    ContDiffOn ℝ ∞ (delRNorm S) (S.Vr ∩ S.Nhd) := by
  have hopen : IsOpen (S.Vr ∩ S.Nhd) := S.isDefining_r.isOpen.inter S.isOpen_Nhd
  have hdzr : ∀ i : Fin n, ContDiffOn ℝ ∞ (dz i (cplx S.r)) (S.Vr ∩ S.Nhd) := fun i =>
    ((S.isDefining_r.smooth.cplx).mono Set.inter_subset_left).dz hopen i
  have hinvG : ∀ i k : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ k i) (S.Vr ∩ S.Nhd) :=
    fun i k => (S.contDiffOn_inv_G k i).mono Set.inter_subset_right
  have hsq : ContDiffOn ℝ ∞ (fun z => covectorNormSqAt (S.G z) (delR S z)) (S.Vr ∩ S.Nhd) := by
    have heq : (fun z => covectorNormSqAt (S.G z) (delR S z)) =
        fun z => (∑ i : Fin n, ∑ k : Fin n,
          (S.G z)⁻¹ k i * dz i (cplx S.r) z * conj (dz k (cplx S.r) z)).re := rfl
    rw [heq]
    refine Complex.reCLM.contDiff.comp_contDiffOn ?_
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
      ((hinvG i k).mul (hdzr i)).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hdzr k))
  intro z hz
  exact (Real.contDiffAt_sqrt
    (covectorNormSqAt_pos (S.posDef_G z hz.2) (delR_ne_zero S hz.1)).ne').comp_contDiffWithinAt
      z (hsq z hz)

end CovectorsAndCoframes

/-! ## 2. Admissible systems (`c83:aux:W9-admissible`) and derived frame / chart objects -/

/-- [c83:aux:W9-admissible] An admissible system `(Uc, Ψ, coframe)` at `S.z₀ ∈ bΩ` consists of an
open neighbourhood `Uc ⊆ S.Vr` (inside `S.Nhd`, where `g` is smooth and positive definite) of
`S.z₀`, a `C^∞` diffeomorphism `Ψ = (Ψ', r) : Uc → Ψ '' Uc ⊆ ℝ^{2n-1} × ℝ` onto an open set with
inverse `Ψinv` and last component `S.r`, and a `C^∞` `g`-orthonormal `(1,0)`-coframe `coframe` on
`Uc` satisfying `coframe S.normalIdx = ∂r / |∂r|_g` (Definition 19.4). -/
structure AdmissibleSystem {n : ℕ} (S : Setting n) where
  /-- Open chart domain `U_c` (`c83:aux:W9-admissible` (1)). -/
  Uc : Set (Cn n)
  /-- Boundary-flattening chart map `Ψ : U_c → ℝ^{2n-1} × ℝ` (`c83:aux:W9-admissible` (2)). -/
  Ψ : Cn n → C87.ChartSpace n
  /-- Inverse chart map `Ψ⁻¹` on `Ψ '' U_c` (`c83:aux:W9-admissible` (2)). -/
  Ψinv : C87.ChartSpace n → Cn n
  /-- Orthonormal `(1,0)`-coframe `ω = (ω_1, …, ω_n)` on `U_c` (`c83:aux:W9-admissible` (3)). -/
  coframe : Fin n → Cn n → Cn n
  isOpen_Uc : IsOpen Uc
  z₀_mem_Uc : S.z₀ ∈ Uc
  Uc_sub_Vr : Uc ⊆ S.Vr
  Uc_sub_Nhd : Uc ⊆ S.Nhd
  isOpen_image : IsOpen (Ψ '' Uc)
  smooth_Ψ : ContDiffOn ℝ ∞ Ψ Uc
  smooth_Ψinv : ContDiffOn ℝ ∞ Ψinv (Ψ '' Uc)
  left_inv : ∀ z ∈ Uc, Ψinv (Ψ z) = z
  last_eq_r : ∀ z ∈ Uc, (Ψ z).2 = S.r z
  smooth_coframe : ∀ a : Fin n, ContDiffOn ℝ ∞ (coframe a) Uc
  orthonormal_coframe : ∀ z ∈ Uc, IsOrthonormalCoframeAt (S.G z) (fun a => coframe a z)
  normal_coframe : ∀ z ∈ Uc, coframe S.normalIdx z = ((delRNorm S z)⁻¹ : ℂ) • delR S z

namespace AdmissibleSystem

variable {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)

theorem mapsTo_Ψ : Set.MapsTo sys.Ψ sys.Uc (sys.Ψ '' sys.Uc) :=
  Set.mapsTo_image sys.Ψ sys.Uc

theorem mapsTo_Ψinv : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
  rintro _ ⟨z, hz, rfl⟩
  rw [sys.left_inv z hz]
  exact hz

theorem right_inv {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    sys.Ψ (sys.Ψinv y) = y := by
  rcases hy with ⟨z, hz, rfl⟩
  rw [sys.left_inv z hz]

theorem injOn_Ψ : Set.InjOn sys.Ψ sys.Uc := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [← sys.left_inv z₁ hz₁, ← sys.left_inv z₂ hz₂, heq]

theorem bijOn_Ψ : Set.BijOn sys.Ψ sys.Uc (sys.Ψ '' sys.Uc) :=
  sys.injOn_Ψ.bijOn_image

theorem r_Ψinv {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    S.r (sys.Ψinv y) = y.2 := by
  rcases hy with ⟨z, hz, rfl⟩
  rw [sys.left_inv z hz, sys.last_eq_r z hz]

@[simp] theorem snd_Ψ_z₀ : (sys.Ψ S.z₀).2 = 0 := by
  rw [sys.last_eq_r S.z₀ sys.z₀_mem_Uc, S.r_z₀]

/-- `Ψ(Ω ∩ U_c) = Ψ(U_c) ∩ {t < 0}` (`c83:aux:W9-admissible` (2)). -/
theorem image_inter_Ω :
    sys.Ψ '' (S.Ω ∩ sys.Uc) = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
    refine ⟨⟨z, hzUc, rfl⟩, ?_⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z hzUc]
    exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mp hzΩ
  · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
    refine ⟨z, ⟨(S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mpr ?_, hzUc⟩, rfl⟩
    change (sys.Ψ z).2 < 0 at hy
    rwa [sys.last_eq_r z hzUc] at hy

/-- `Ψ(Ω̄ ∩ U_c) = Ψ(U_c) ∩ {t ≤ 0}`. -/
theorem image_inter_closure :
    sys.Ψ '' (closure S.Ω ∩ sys.Uc) = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 ≤ 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzcl, hzUc⟩, rfl⟩
    refine ⟨⟨z, hzUc, rfl⟩, ?_⟩
    change (sys.Ψ z).2 ≤ 0
    rw [sys.last_eq_r z hzUc]
    exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hzcl
  · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
    refine ⟨z, ⟨(S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_, hzUc⟩, rfl⟩
    change (sys.Ψ z).2 ≤ 0 at hy
    rwa [sys.last_eq_r z hzUc] at hy

/-- `Ψ(bΩ ∩ U_c) = Ψ(U_c) ∩ {t = 0}`. -/
theorem image_inter_frontier :
    sys.Ψ '' (frontier S.Ω ∩ sys.Uc) = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 = 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzf, hzUc⟩, rfl⟩
    refine ⟨⟨z, hzUc, rfl⟩, ?_⟩
    change (sys.Ψ z).2 = 0
    rw [sys.last_eq_r z hzUc]
    exact (S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hzf
  · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
    refine ⟨z, ⟨(S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_, hzUc⟩, rfl⟩
    change (sys.Ψ z).2 = 0 at hy
    rwa [sys.last_eq_r z hzUc] at hy

theorem isAdaptedCoframeAt {z : Cn n} (hz : z ∈ sys.Uc) :
    IsAdaptedCoframeAt S z (fun a => sys.coframe a z) :=
  ⟨sys.orthonormal_coframe z hz, sys.normal_coframe z hz⟩

/-- Dual `(1,0)`-frame `(L_1, …, L_n)` of `sys.coframe` (`c83:aux:W9-admissible`). -/
noncomputable def L : Fin n → VField n :=
  fun b z => dualFrameAt (fun a => sys.coframe a z) b

theorem orthonormal_L {z : Cn n} (hz : z ∈ sys.Uc) :
    C87.IsOrthonormalAt (S.G z) (fun b => sys.L b z) :=
  (sys.orthonormal_coframe z hz).isOrthonormalAt_dual (S.isUnit_det_G (sys.Uc_sub_Nhd hz))

theorem smooth_L (b : Fin n) : ContDiffOn ℝ ∞ (sys.L b) sys.Uc := by
  rw [show ContDiffOn ℝ ∞ (sys.L b) sys.Uc ↔
      ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z => sys.L b z i) sys.Uc from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  intro i
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => coframeMatrix (fun a => sys.coframe a z)
  have hA : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => A z r c) sys.Uc := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe r) c
  have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) sys.Uc := by
    have heq : (fun z => (A z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, A z (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA (σ c) c)
  have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate i b) sys.Uc := by
    have heq : (fun z => (A z).adjugate i b) =
        fun z => (Matrix.updateRow (A z) b (Pi.single i 1)).det := by
      funext z
      rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet' : (fun z => (Matrix.updateRow (A z) b (Pi.single i 1)).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n, Matrix.updateRow (A z) b (Pi.single i 1) (σ c) c := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet']
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
    by_cases hσ : σ c = b
    · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single i 1) (σ c) c) =
          fun _ => (Pi.single i (1 : ℂ) : Fin n → ℂ) c :=
        funext fun z => by rw [hσ, Matrix.updateRow_self]
      rw [hfn]
      exact contDiffOn_const
    · have hfn : (fun z => Matrix.updateRow (A z) b (Pi.single i 1) (σ c) c) =
          fun z => A z (σ c) c :=
        funext fun z => congrFun (Matrix.updateRow_ne hσ) c
      rw [hfn]
      exact hA (σ c) c
  have hinv : (fun z => sys.L b z i) =
      fun z => ((A z).det)⁻¹ * (A z).adjugate i b := by
    funext z
    simp [L, dualFrameAt, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, A]
  rw [hinv]
  exact (hdet.inv fun z hz => (sys.orthonormal_coframe z hz).det_coframeMatrix_ne_zero).mul hadj

/-- `∂r(L_j) = |∂r|_g ω_n(L_j)` on `Uc`, so `L_j r = 0` for `j ≠ S.normalIdx` (`c83:aux:W9-admissible`). -/
theorem L_apply_r {j : Fin n} {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L j).apply (cplx S.r) z =
      if j = S.normalIdx then (delRNorm S z : ℂ) else 0 := by
  have hpos : 0 < delRNorm S z := delRNorm_pos S (sys.Uc_sub_Vr hz) (sys.Uc_sub_Nhd hz)
  have hpair := (sys.orthonormal_coframe z hz).covectorPair_dualFrameAt S.normalIdx j
  rw [sys.normal_coframe z hz, covectorPair_smul_left] at hpair
  change ((delRNorm S z)⁻¹ : ℂ) * covectorPair (delR S z) (sys.L j z) =
    (if S.normalIdx = j then 1 else 0) at hpair
  have happ : covectorPair (delR S z) (sys.L j z) = (sys.L j).apply (cplx S.r) z :=
    covectorPair_delCovector_vfield (sys.L j) (cplx S.r) z
  rw [happ, ← Complex.ofReal_inv] at hpair
  have hmul := congrArg ((delRNorm S z : ℂ) * ·) hpair
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
    one_mul] at hmul
  by_cases hj : j = S.normalIdx
  · subst hj; simpa using hmul
  · have hne' : S.normalIdx ≠ j := fun h => hj h.symm
    simpa [hj, hne'] using hmul

theorem L_apply_r_tangential {j : Fin n} (hj : j ≠ S.normalIdx) {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L j).apply (cplx S.r) z = 0 := by
  simp only [sys.L_apply_r hz, hj, ↓reduceIte]

theorem L_apply_r_normal {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L S.normalIdx).apply (cplx S.r) z = (delRNorm S z : ℂ) := by
  simp only [sys.L_apply_r hz, ↓reduceIte]

theorem L_applyBar_r {j : Fin n} {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L j).applyBar (cplx S.r) z =
      if j = S.normalIdx then (delRNorm S z : ℂ) else 0 := by
  have hcplx : (fun w => conj (cplx S.r w)) = cplx S.r := funext fun w => by simp [cplx]
  have hconj := VField.conj_apply (sys.L j) (cplx S.r) z
  rw [hcplx, sys.L_apply_r hz] at hconj
  by_cases hj : j = S.normalIdx
  · subst hj; simpa using hconj.symm
  · simpa [hj] using hconj.symm

theorem L_applyBar_r_tangential {j : Fin n} (hj : j ≠ S.normalIdx) {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L j).applyBar (cplx S.r) z = 0 := by
  simp only [sys.L_applyBar_r hz, hj, ↓reduceIte]

theorem L_applyBar_r_normal {z : Cn n} (hz : z ∈ sys.Uc) :
    (sys.L S.normalIdx).applyBar (cplx S.r) z = (delRNorm S z : ℂ) := by
  simp only [sys.L_applyBar_r hz, ↓reduceIte]

/-- Pushforward coefficient `b_{ji}(y)` of `L̄_j = ∑_{i=1}^{2n} b_{ji}(y) ∂_{y_i}` in chart
coordinates `y = Ψ(z)` (`c83:aux:W9-admissible`; `L_j = ∑_i conj(b_{ji}(y)) ∂_{y_i}`). -/
noncomputable def bCoeff (j : Fin n) (i : Fin (2 * n)) (y : C87.ChartSpace n) : ℂ :=
  let z := sys.Ψinv y
  let v₁ := fderiv ℝ sys.Ψ z (sys.L j z)
  let v₂ := fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)
  (1 / 2 : ℂ) * ((C87.chartCoordCLM n i v₁ : ℂ) + Complex.I * (C87.chartCoordCLM n i v₂ : ℂ))

/-- Normal gradient factor `a(y) = |∂r|_g(Ψ⁻¹(y)) > 0` (`c83:aux:W9-admissible`). -/
noncomputable def aFn (y : C87.ChartSpace n) : ℝ :=
  delRNorm S (sys.Ψinv y)

/-- Signed Jacobian determinant `det DΨ⁻¹(y)` in standard real coordinates. -/
noncomputable def signedDet (y : C87.ChartSpace n) : ℝ :=
  LinearMap.det
    (((C87.cnToChartCLE S.hn : Cn n →L[ℝ] C87.ChartSpace n)).comp (fderiv ℝ sys.Ψinv y)).toLinearMap

/-- Absolute Jacobian determinant `|det DΨ⁻¹(y)|`. -/
noncomputable def jacobianDet (y : C87.ChartSpace n) : ℝ :=
  |sys.signedDet y|

/-- Chart volume density `κ̃(y) = κ(Ψ⁻¹(y)) |det DΨ⁻¹(y)| > 0` (`c83:aux:W9-admissible`). -/
noncomputable def tildeKappa (y : C87.ChartSpace n) : ℝ :=
  S.kappa (sys.Ψinv y) * sys.jacobianDet y

theorem aFn_pos {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    0 < sys.aFn y :=
  delRNorm_pos S (sys.Uc_sub_Vr (sys.mapsTo_Ψinv hy)) (sys.Uc_sub_Nhd (sys.mapsTo_Ψinv hy))

theorem contDiffOn_aFn : ContDiffOn ℝ ∞ sys.aFn (sys.Ψ '' sys.Uc) :=
  (contDiffOn_delRNorm S).comp sys.smooth_Ψinv fun _ hy =>
    ⟨sys.Uc_sub_Vr (sys.mapsTo_Ψinv hy), sys.Uc_sub_Nhd (sys.mapsTo_Ψinv hy)⟩

theorem bCoeff_normal_eq_applyBar_r (j : Fin n) {y : C87.ChartSpace n}
    (hy : y ∈ sys.Ψ '' sys.Uc) :
    sys.bCoeff j (C87.chartNormalIdx S.hn) y =
      (sys.L j).applyBar (cplx S.r) (sys.Ψinv y) := by
  dsimp only [bCoeff]
  set z := sys.Ψinv y
  have hz : z ∈ sys.Uc := sys.mapsTo_Ψinv hy
  have hdiffΨ : DifferentiableAt ℝ sys.Ψ z :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hz)
  have hev : (Prod.snd ∘ sys.Ψ) =ᶠ[nhds z] S.r := by
    filter_upwards [sys.isOpen_Uc.mem_nhds hz] with w hw
    exact sys.last_eq_r w hw
  have hsnd : ∀ u : Cn n, (fderiv ℝ sys.Ψ z u).2 = fderiv ℝ S.r z u := by
    intro u
    have hcomp : fderiv ℝ (Prod.snd ∘ sys.Ψ) z =
        (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).comp (fderiv ℝ sys.Ψ z) :=
      hdiffΨ.hasFDerivAt.snd.fderiv
    rw [hev.fderiv_eq] at hcomp
    exact (congrArg (fun T : Cn n →L[ℝ] ℝ => T u) hcomp).symm
  have hdiffr : DifferentiableAt ℝ S.r z :=
    (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
      (S.isDefining_r.isOpen.mem_nhds (sys.Uc_sub_Vr hz))
  have hfcplx : ∀ u : Cn n, fderiv ℝ (cplx S.r) z u = (fderiv ℝ S.r z u : ℂ) := by
    intro u
    have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffr
    rw [Complex.ofRealCLM.fderiv] at hcomp
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
  have hcplx_conj : (fun w => conj (cplx S.r w)) = cplx S.r := funext fun w => by simp [cplx]
  have hbar : (sys.L j).applyBar (cplx S.r) z = conj ((sys.L j).apply (cplx S.r) z) := by
    have hc := VField.conj_apply (sys.L j) (cplx S.r) z
    rw [hcplx_conj] at hc
    exact hc.symm
  rw [hbar, VField.apply_eq_dzDir, dzDir]
  simp only [C87.chartCoordCLM_normal, hsnd, hfcplx, map_mul, map_sub, map_div₀, map_one,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `b_{j, 2n} = 0` on `Ψ(U_c)` for `j ≠ S.normalIdx` (`c83:aux:W9-admissible`). -/
theorem bCoeff_normal_tangential {j : Fin n} (hj : j ≠ S.normalIdx)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    sys.bCoeff j (C87.chartNormalIdx S.hn) y = 0 := by
  rw [sys.bCoeff_normal_eq_applyBar_r j hy, sys.L_applyBar_r_tangential hj (sys.mapsTo_Ψinv hy)]

/-- `b_{n, 2n}(y) = a(y) = |∂r|_g(Ψ⁻¹(y))` on `Ψ(U_c)` (`c83:aux:W9-admissible`). -/
theorem bCoeff_normal_eq_aFn {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    sys.bCoeff S.normalIdx (C87.chartNormalIdx S.hn) y = (sys.aFn y : ℂ) := by
  rw [sys.bCoeff_normal_eq_applyBar_r S.normalIdx hy, sys.L_applyBar_r_normal (sys.mapsTo_Ψinv hy)]
  rfl

theorem contDiffOn_bCoeff (j : Fin n) (i : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (sys.bCoeff j i) (sys.Ψ '' sys.Uc) := by
  have hΨ' : ContDiffOn ℝ ∞ (fderiv ℝ sys.Ψ) sys.Uc :=
    sys.smooth_Ψ.fderiv_of_isOpen sys.isOpen_Uc le_rfl
  have hΨ'_comp : ContDiffOn ℝ ∞ (fun y => fderiv ℝ sys.Ψ (sys.Ψinv y)) (sys.Ψ '' sys.Uc) :=
    hΨ'.comp sys.smooth_Ψinv sys.mapsTo_Ψinv
  have hLj : ContDiffOn ℝ ∞ (fun y => sys.L j (sys.Ψinv y)) (sys.Ψ '' sys.Uc) :=
    (sys.smooth_L j).comp sys.smooth_Ψinv sys.mapsTo_Ψinv
  have hv1 : ContDiffOn ℝ ∞
      (fun y => (C87.chartCoordCLM n i
        (fderiv ℝ sys.Ψ (sys.Ψinv y) (sys.L j (sys.Ψinv y))) : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((C87.chartCoordCLM n i).contDiff.comp_contDiffOn (hΨ'_comp.clm_apply hLj))
  have hv2 : ContDiffOn ℝ ∞
      (fun y => (C87.chartCoordCLM n i
        (fderiv ℝ sys.Ψ (sys.Ψinv y) (Complex.I • sys.L j (sys.Ψinv y))) : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((C87.chartCoordCLM n i).contDiff.comp_contDiffOn
        (hΨ'_comp.clm_apply (hLj.const_smul Complex.I)))
  exact contDiffOn_const.mul (hv1.add (contDiffOn_const.mul hv2))

theorem signedDet_ne_zero {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    sys.signedDet y ≠ 0 := by
  set z := sys.Ψinv y
  have hz : z ∈ sys.Uc := sys.mapsTo_Ψinv hy
  have hdiffΨ : DifferentiableAt ℝ sys.Ψ z :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hz)
  have hdiffΨinv : DifferentiableAt ℝ sys.Ψinv y :=
    (sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds hy)
  have hev : (sys.Ψ ∘ sys.Ψinv) =ᶠ[nhds y] (fun x => x) := by
    filter_upwards [sys.isOpen_image.mem_nhds hy] with y' hy'
    exact sys.right_inv hy'
  have hcomp : (fderiv ℝ sys.Ψ z).comp (fderiv ℝ sys.Ψinv y) =
      ContinuousLinearMap.id ℝ (C87.ChartSpace n) := by
    rw [← fderiv_comp y hdiffΨ hdiffΨinv, hev.fderiv_eq, fderiv_fun_id]
  let e := C87.cnToChartCLE S.hn
  let A : C87.ChartSpace n →L[ℝ] C87.ChartSpace n :=
    (fderiv ℝ sys.Ψ z).comp (e.symm : C87.ChartSpace n →L[ℝ] Cn n)
  let B : C87.ChartSpace n →L[ℝ] C87.ChartSpace n :=
    (e : Cn n →L[ℝ] C87.ChartSpace n).comp (fderiv ℝ sys.Ψinv y)
  have hAB : A.toLinearMap.comp B.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun T : C87.ChartSpace n →L[ℝ] C87.ChartSpace n => T v) hcomp
    simpa [A, B, e, ContinuousLinearMap.comp_apply] using hv
  have hdet := congrArg LinearMap.det hAB
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro h0
  change B.toLinearMap.det = 0 at h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem jacobianDet_pos {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    0 < sys.jacobianDet y :=
  abs_pos.mpr (sys.signedDet_ne_zero hy)

/-- `κ̃(y) > 0` on `Ψ(U_c)` (`c83:aux:W9-admissible`). -/
theorem tildeKappa_pos {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' sys.Uc) :
    0 < sys.tildeKappa y :=
  mul_pos (S.kappa_pos (sys.Uc_sub_Nhd (sys.mapsTo_Ψinv hy))) (sys.jacobianDet_pos hy)

theorem contDiffOn_signedDet : ContDiffOn ℝ ∞ sys.signedDet (sys.Ψ '' sys.Uc) := by
  let b := C87.chartSpaceBasis S.hn
  let B : C87.ChartSpace n → C87.ChartSpace n →L[ℝ] C87.ChartSpace n :=
    fun y => ((C87.cnToChartCLE S.hn : Cn n →L[ℝ] C87.ChartSpace n)).comp (fderiv ℝ sys.Ψinv y)
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ sys.Ψinv) (sys.Ψ '' sys.Uc) :=
    sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image le_rfl
  have hentry : ∀ i j : Fin (2 * n),
      ContDiffOn ℝ ∞ (fun y => LinearMap.toMatrix b b (B y).toLinearMap i j) (sys.Ψ '' sys.Uc) := by
    intro i j
    have heq : (fun y => LinearMap.toMatrix b b (B y).toLinearMap i j) =
        fun y => ((C87.chartCoordCLM n i).comp (C87.cnToChartCLE S.hn : Cn n →L[ℝ] C87.ChartSpace n))
          (fderiv ℝ sys.Ψinv y (b j)) := by
      funext y
      simp [LinearMap.toMatrix_apply, b, C87.chartSpaceBasis, B]
    rw [heq]
    exact ((C87.chartCoordCLM n i).comp
      (C87.cnToChartCLE S.hn : Cn n →L[ℝ] C87.ChartSpace n)).contDiff.comp_contDiffOn
      (hfderiv.clm_apply contDiffOn_const)
  have hdet : sys.signedDet =
      fun y => ∑ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin (2 * n), LinearMap.toMatrix b b (B y).toLinearMap (σ j) j := by
    funext y
    rw [signedDet, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul, B]
  rw [hdet]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hentry (σ j) j)

theorem contDiffOn_tildeKappa : ContDiffOn ℝ ∞ sys.tildeKappa (sys.Ψ '' sys.Uc) := by
  have hk : ContDiffOn ℝ ∞ (fun y => S.kappa (sys.Ψinv y)) (sys.Ψ '' sys.Uc) :=
    S.contDiffOn_kappa.comp sys.smooth_Ψinv (sys.mapsTo_Ψinv.mono_right sys.Uc_sub_Nhd)
  have hsq : ContDiffOn ℝ ∞ (fun y => (sys.signedDet y) ^ 2) (sys.Ψ '' sys.Uc) := by
    simpa [sq] using sys.contDiffOn_signedDet.mul sys.contDiffOn_signedDet
  have hj : ContDiffOn ℝ ∞ sys.jacobianDet (sys.Ψ '' sys.Uc) := by
    have heq : sys.jacobianDet = fun y => Real.sqrt ((sys.signedDet y) ^ 2) :=
      funext fun y => (Real.sqrt_sq_eq_abs _).symm
    rw [heq]
    intro y hy
    exact (Real.contDiffAt_sqrt (sq_pos_of_ne_zero (sys.signedDet_ne_zero hy)).ne').comp_contDiffWithinAt
      y (hsq y hy)
  exact hk.mul hj

/-- Frame-coefficient form `(u_{IJ})` of `u` in `sys.coframe` (`c83:aux:W9-admissible`). -/
noncomputable def formCoeff {p q : ℕ} (u : PQForm n p q) : PQForm n p q :=
  C87.formFrameCoeff sys.L u

/-- Individual `(I, J)` frame component `u_{IJ}` of `u` in `sys.coframe`. -/
noncomputable def coeffIJ {p q : ℕ} (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    Cn n → ℂ :=
  C87.formFrameCoeffIJ sys.L u I J

/-- Reconstruct a `(p,q)`-form from its frame components `c` in `sys.coframe`. -/
noncomputable def ofCoeff {p q : ℕ} (c : PQForm n p q) : PQForm n p q :=
  C87.ofFormFrameCoeff sys.L c

theorem fiberInner_eq_orthoInner {p q : ℕ} (u w : PQForm n p q) {z : Cn n} (hz : z ∈ sys.Uc) :
    S.fiberInner z (u z) (w z) = C87.orthoInner (sys.formCoeff u z) (sys.formCoeff w z) :=
  C87.fiberMetricInner_eq_orthoInner_frameCoeff (sys.orthonormal_L hz) (u z) (w z)

theorem fiberNormSq_eq_norm_sq {p q : ℕ} (u : PQForm n p q) {z : Cn n} (hz : z ∈ sys.Uc) :
    S.fiberNormSq z (u z) = ‖sys.formCoeff u z‖ ^ 2 :=
  C87.fiberMetricNormSq_eq_norm_sq_frameCoeff (sys.orthonormal_L hz) (u z)

/-- Restrict an `AdmissibleSystem` to a smaller open neighbourhood `Uc' ⊆ sys.Uc` of `S.z₀`. -/
def restrict {Uc' : Set (Cn n)} (hopen : IsOpen Uc') (hz₀ : S.z₀ ∈ Uc') (hsub : Uc' ⊆ sys.Uc) :
    AdmissibleSystem S :=
  have himg_eq : sys.Ψ '' Uc' = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' Uc' := by
    ext y
    constructor
    · rintro ⟨z, hz', rfl⟩
      refine ⟨⟨z, hsub hz', rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ Uc'
      rw [sys.left_inv z (hsub hz')]
      exact hz'
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ Uc' at hy
      rwa [sys.left_inv z hz] at hy
  have himg_open : IsOpen (sys.Ψ '' Uc') := by
    rw [himg_eq]
    exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hopen
  { Uc := Uc'
    Ψ := sys.Ψ
    Ψinv := sys.Ψinv
    coframe := sys.coframe
    isOpen_Uc := hopen
    z₀_mem_Uc := hz₀
    Uc_sub_Vr := hsub.trans sys.Uc_sub_Vr
    Uc_sub_Nhd := hsub.trans sys.Uc_sub_Nhd
    isOpen_image := himg_open
    smooth_Ψ := sys.smooth_Ψ.mono hsub
    smooth_Ψinv := sys.smooth_Ψinv.mono (Set.image_mono hsub)
    left_inv := fun z hz => sys.left_inv z (hsub hz)
    last_eq_r := fun z hz => sys.last_eq_r z (hsub hz)
    smooth_coframe := fun a => (sys.smooth_coframe a).mono hsub
    orthonormal_coframe := fun z hz => sys.orthonormal_coframe z (hsub hz)
    normal_coframe := fun z hz => sys.normal_coframe z (hsub hz) }

/-! ## 3. Bridges between `C87.BoundaryChart` (`W5a`) and `AdmissibleSystem` (`c83:aux:W9-def-equiv`) -/

/-- Convert an admissible boundary chart `chart : C87.BoundaryChart S87 S.z₀` (`W5a`) into a
`W9` `AdmissibleSystem S` (`c83:aux:W9-def-equiv` (a), Steps 1–3). -/
noncomputable def ofBoundaryChart (S87 : C87.Setting n) (chart : C87.BoundaryChart S87 S.z₀)
    (hG : S.G = S87.G) (hNhd : S87.Nhd = S.Nhd) (hW_Vr : chart.W ⊆ S.Vr)
    (hr : Set.EqOn S.r S87.r chart.W) :
    AdmissibleSystem S where
  Uc := chart.W
  Ψ := chart.Φ
  Ψinv := chart.Φinv
  coframe a z := dualCoframeAt (fun j => chart.L j z) a
  isOpen_Uc := chart.isOpen_W
  z₀_mem_Uc := chart.z₀_mem_W
  Uc_sub_Vr := hW_Vr
  Uc_sub_Nhd := hNhd ▸ chart.W_sub
  isOpen_image := chart.isOpen_image
  smooth_Ψ := chart.smooth_Φ
  smooth_Ψinv := chart.smooth_Φinv
  left_inv := chart.left_inv
  last_eq_r z hz := (chart.last_eq_r z hz).trans (hr hz).symm
  smooth_coframe a := by
    rw [show ContDiffOn ℝ ∞ (fun z => dualCoframeAt (fun j => chart.L j z) a) chart.W ↔
        ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z => C87.dualCoframeMatrix chart.L z a i) chart.W from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    exact fun i => chart.adapted.contDiffOn_dualCoframeMatrix a i
  orthonormal_coframe z hz := by
    rw [hG]
    exact isOrthonormalCoframeAt_dualCoframeAt (chart.adapted.orthonormal z hz)
  normal_coframe z hz := by
    -- In the dual basis of `chart.L`, `∂r(z) = ∑_b (L_b r)(z) ω_b(z) = ν_r(z) ω_n(z)`:
    have horthL : C87.IsOrthonormalAt (S.G z) (fun j => chart.L j z) :=
      hG ▸ chart.adapted.orthonormal z hz
    have hdetL : IsUnit (C87.frameMatrix fun j => chart.L j z).det :=
      horthL.det_frameMatrix_ne_zero.isUnit
    have heq_r : S.r =ᶠ[nhds z] S87.r :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨chart.W, chart.isOpen_W.mem_nhds hz, hr⟩
    have hdelR_eq : delR S z = delCovector (cplx S87.r) z := by
      apply Cn.ext
      intro i
      exact dz_congr_of_eventuallyEq (heq_r.fun_comp (fun x : ℝ => (x : ℂ))) i
    let om := dualCoframeAt (fun j => chart.L j z)
    have hSn : S.normalIdx = S87.normalIdx := rfl
    have hdecomp : delCovector (cplx S87.r) z =
        (C87.nu_r S87 chart.L z : ℂ) • om S87.normalIdx := by
      have hmul : C87.frameMatrix (fun j => chart.L j z) *
          coframeMatrix om = 1 := by
        rw [coframeMatrix_dualCoframeAt]
        exact Matrix.mul_nonsing_inv _ hdetL
      apply Cn.ext
      intro i
      have hi : (∑ b : Fin n, ((chart.L b).apply (cplx S87.r) z) * om b i) =
          dz i (cplx S87.r) z := by
        calc (∑ b : Fin n, ((chart.L b).apply (cplx S87.r) z) * om b i)
            = ∑ b : Fin n, (∑ k : Fin n, chart.L b z k * dz k (cplx S87.r) z) * om b i := rfl
          _ = ∑ k : Fin n, dz k (cplx S87.r) z *
                (∑ b : Fin n, C87.frameMatrix (fun j => chart.L j z) k b * coframeMatrix om b i) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by simp [C87.frameMatrix, coframeMatrix]; ring
          _ = ∑ k : Fin n, dz k (cplx S87.r) z * (1 : Matrix (Fin n) (Fin n) ℂ) k i := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hki := congrFun (congrFun hmul k) i
              simpa [Matrix.mul_apply] using congrArg (dz k (cplx S87.r) z * ·) hki
          _ = dz i (cplx S87.r) z := by
              rw [Fintype.sum_eq_single i (fun k hki => by simp [Matrix.one_apply_ne hki])]
              simp
      change dz i (cplx S87.r) z = ((C87.nu_r S87 chart.L z : ℂ) • om S87.normalIdx) i
      rw [← hi, Fintype.sum_eq_single S87.normalIdx]
      · simp [chart.adapted.apply_normal_eq_nu_r hz, PiLp.smul_apply]
      · intro b hb
        simp [chart.adapted.tangential b hb z hz]
    have hdelR_om : delR S z = (C87.nu_r S87 chart.L z : ℂ) • om S.normalIdx := by
      rw [hdelR_eq, hdecomp, hSn]
    have horth_om : IsOrthonormalCoframeAt (S.G z) om :=
      isOrthonormalCoframeAt_dualCoframeAt horthL
    have hnu_pos : 0 < C87.nu_r S87 chart.L z := chart.adapted.nu_r_pos hz
    have hnorm_eq : delRNorm S z = C87.nu_r S87 chart.L z := by
      unfold delRNorm covectorNormAt C87.metricNormAt C87.metricNormSqAt
      rw [hdelR_om]
      have him : covectorInnerAt (S.G z)
          ((C87.nu_r S87 chart.L z : ℂ) • om S.normalIdx)
          ((C87.nu_r S87 chart.L z : ℂ) • om S.normalIdx) =
          ((C87.nu_r S87 chart.L z ^ 2 : ℝ) : ℂ) := by
        unfold covectorInnerAt
        rw [C87.metricInnerAt_smul_left, C87.metricInnerAt_smul_right]
        change (C87.nu_r S87 chart.L z : ℂ) *
          (conj (C87.nu_r S87 chart.L z : ℂ) * covectorInnerAt (S.G z) (om S.normalIdx) (om S.normalIdx)) = _
        have hdiag : covectorInnerAt (S.G z) (om S.normalIdx) (om S.normalIdx) = 1 := by
          simpa using horth_om S.normalIdx S.normalIdx
        rw [hdiag, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      change Real.sqrt (covectorInnerAt (S.G z)
          ((C87.nu_r S87 chart.L z : ℂ) • om S.normalIdx)
          ((C87.nu_r S87 chart.L z : ℂ) • om S.normalIdx)).re = C87.nu_r S87 chart.L z
      rw [him, Complex.ofReal_re, Real.sqrt_sq hnu_pos.le]
    rw [hdelR_om, hnorm_eq, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hnu_pos.ne', Complex.ofReal_one, one_smul]

/-- Convert a `W9` `AdmissibleSystem S` together with a precompact open `V' ∋ S.z₀` (`closure V' ⊆ sys.Uc`)
into a `W5a` `C87.BoundaryChart S87 S.z₀` (`c83:aux:W9-def-equiv` (b), Steps 1–3). -/
noncomputable def toBoundaryChart (S87 : C87.Setting n) (hz₀ : S.z₀ ∈ frontier S87.Ω)
    (hG : S.G = S87.G) (hNhd : S.Nhd = S87.Nhd) (hr : Set.EqOn S.r S87.r sys.Uc)
    {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : S.z₀ ∈ V')
    (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys.Uc) :
    C87.BoundaryChart S87 S.z₀ where
  W := sys.Uc
  V := V'
  Φ := sys.Ψ
  Φinv := sys.Ψinv
  L := sys.L
  hz₀ := hz₀
  isOpen_W := sys.isOpen_Uc
  W_sub := hNhd ▸ sys.Uc_sub_Nhd
  isOpen_image := sys.isOpen_image
  smooth_Φ := sys.smooth_Ψ
  smooth_Φinv := sys.smooth_Ψinv
  left_inv := sys.left_inv
  last_eq_r z hz := (sys.last_eq_r z hz).trans (hr hz)
  adapted :=
    { isOpen_W := sys.isOpen_Uc
      W_sub := hNhd ▸ sys.Uc_sub_Nhd
      smooth_L := sys.smooth_L
      orthonormal := fun z hz => hG ▸ sys.orthonormal_L hz
      tangential := fun j hj z hz => by
        have heq_r : S87.r =ᶠ[nhds z] S.r :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz, hr.symm⟩
        have happ : (sys.L j).apply (cplx S87.r) z = (sys.L j).apply (cplx S.r) z := by
          simp only [VField.apply_def]
          exact Finset.sum_congr rfl fun k _ =>
            congrArg (sys.L j z k * ·)
              (dz_congr_of_eventuallyEq (heq_r.fun_comp (fun x : ℝ => (x : ℂ))) k)
        rw [happ]
        exact sys.L_apply_r_tangential hj hz
      normal_im := fun z hz => by
        have heq_r : S87.r =ᶠ[nhds z] S.r :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz, hr.symm⟩
        have happ : (sys.L S87.normalIdx).apply (cplx S87.r) z =
            (sys.L S.normalIdx).apply (cplx S.r) z := by
          simp only [VField.apply_def]
          exact Finset.sum_congr rfl fun k _ =>
            congrArg (sys.L S.normalIdx z k * ·)
              (dz_congr_of_eventuallyEq (heq_r.fun_comp (fun x : ℝ => (x : ℂ))) k)
        rw [happ, sys.L_apply_r_normal hz, Complex.ofReal_im]
      normal_pos := fun z hz => by
        have heq_r : S87.r =ᶠ[nhds z] S.r :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz, hr.symm⟩
        have happ : (sys.L S87.normalIdx).apply (cplx S87.r) z =
            (sys.L S.normalIdx).apply (cplx S.r) z := by
          simp only [VField.apply_def]
          exact Finset.sum_congr rfl fun k _ =>
            congrArg (sys.L S.normalIdx z k * ·)
              (dz_congr_of_eventuallyEq (heq_r.fun_comp (fun x : ℝ => (x : ℂ))) k)
        rw [happ, sys.L_apply_r_normal hz, Complex.ofReal_re]
        exact delRNorm_pos S (sys.Uc_sub_Vr hz) (sys.Uc_sub_Nhd hz) }
  isOpen_V := hV'
  z₀_mem_V := hz₀V'
  compact_clV := hcomp
  clV_sub_W := hcl

end AdmissibleSystem

end Catlin.C83.W9

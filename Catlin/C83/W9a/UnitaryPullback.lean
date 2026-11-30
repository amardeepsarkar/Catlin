import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.NormalizedFamily
import Catlin.C83.W9a.BidegreeParameter
import Catlin.Standard.Algebra.W9Hadamard
import Catlin.Standard.Calculus.ChangeOfVariables
import Catlin.Standard.Holomorphic.ExteriorCalculus
import CConvexGromov.Standard.Mkh.PartLHessian

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C83.W9

section UnitaryPullbackHelpers

open scoped BigOperators Topology ComplexOrder

/-! ### 1. Unitary matrices, affine map `T`, `Setting` invariance -/

private theorem unitary_conjTranspose_mul_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.conjTranspose * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)

private theorem unitary_mul_conjTranspose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U * U.conjTranspose = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)

private theorem unitary_transpose_mul_map_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.transpose * U.map conj = 1 := by
  have ht := congrArg Matrix.transpose (unitary_conjTranspose_mul_self hU)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  have hct : U.conjTranspose.transpose = U.map conj := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rwa [hct] at ht

private theorem unitary_map_conj_mul_transpose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.map conj * U.transpose = 1 := by
  have ht := congrArg Matrix.transpose (unitary_mul_conjTranspose hU)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  have hct : U.conjTranspose.transpose = U.map conj := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rwa [hct] at ht

private theorem unitary_star_mem {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    star U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [star_star] using (Matrix.mem_unitaryGroup_iff'.mp hU)

private theorem unitary_det_transpose_mul_map_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.transpose.det * (U.map conj).det = 1 := by
  rw [← Matrix.det_mul, unitary_transpose_mul_map_conj hU, Matrix.det_one]

private theorem norm_mulVec_of_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (z : Cn n) :
    ‖Cn.mk (U.mulVec z.ofLp)‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hre : ∀ w : Cn n, (∑ i : Fin n, ‖w i‖ ^ 2) =
      (dotProduct (star w.ofLp) w.ofLp).re := by
    intro w
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    have hsum : (∑ i : Fin n, (conj (w i) * w i).re) =
        ∑ i : Fin n, ‖w i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simpa [Complex.re_sum] using hsum.symm
  rw [hre, hre]
  congr 1
  change dotProduct (star (U.mulVec z.ofLp)) (U.mulVec z.ofLp) = dotProduct (star z.ofLp) z.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    unitary_conjTranspose_mul_self hU, Matrix.vecMul_one]

private noncomputable def unitaryLIE {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Cn n ≃ₗᵢ[ℂ] Cn n where
  toFun z := Cn.mk (U.mulVec z.ofLp)
  invFun w := Cn.mk ((star U).mulVec w.ofLp)
  map_add' x y := by
    apply Cn.ext; intro i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    apply Cn.ext; intro i
    simp [Matrix.mulVec_smul]
  left_inv z := by
    apply Cn.ext; intro i
    change ((star U).mulVec (U.mulVec z.ofLp)) i = z i
    rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mulVec]
  right_inv w := by
    apply Cn.ext; intro i
    change (U.mulVec ((star U).mulVec w.ofLp)) i = w i
    rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mulVec]
  norm_map' z := norm_mulVec_of_unitary hU z

private noncomputable def unitaryLIE_R {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Cn n ≃ₗᵢ[ℝ] Cn n where
  toFun z := unitaryLIE U hU z
  invFun w := (unitaryLIE U hU).symm w
  map_add' x y := (unitaryLIE U hU).map_add x y
  map_smul' c x := by
    change unitaryLIE U hU ((c : ℂ) • x) = (c : ℂ) • unitaryLIE U hU x
    exact (unitaryLIE U hU).map_smul (c : ℂ) x
  left_inv := (unitaryLIE U hU).left_inv
  right_inv := (unitaryLIE U hU).right_inv
  norm_map' := (unitaryLIE U hU).norm_map

private theorem unitaryAffine_left_inv {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (z : Cn n) :
    Cn.mk ((star U).mulVec ((z₀ + Cn.mk (U.mulVec z.ofLp)) - z₀).ofLp) = z := by
  have hsub : (z₀ + Cn.mk (U.mulVec z.ofLp)) - z₀ = Cn.mk (U.mulVec z.ofLp) := add_sub_cancel_left z₀ _
  rw [hsub]
  exact (unitaryLIE U hU).left_inv z

private theorem unitaryAffine_right_inv {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (w : Cn n) :
    z₀ + Cn.mk (U.mulVec (Cn.mk ((star U).mulVec (w - z₀).ofLp)).ofLp) = w := by
  have h1 : Cn.mk (U.mulVec (Cn.mk ((star U).mulVec (w - z₀).ofLp)).ofLp) = w - z₀ :=
    (unitaryLIE U hU).right_inv (w - z₀)
  rw [h1, add_sub_cancel]

private noncomputable def unitaryAffineHomeo {n : ℕ} (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Cn n ≃ₜ Cn n where
  toFun z := z₀ + Cn.mk (U.mulVec z.ofLp)
  invFun w := Cn.mk ((star U).mulVec (w - z₀).ofLp)
  left_inv := unitaryAffine_left_inv z₀ hU
  right_inv := unitaryAffine_right_inv z₀ hU
  continuous_toFun := continuous_const.add (unitaryLIE_R U hU).continuous
  continuous_invFun := by
    have h : (fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) =
        fun w => (unitaryLIE_R U hU).symm (w - z₀) := rfl
    rw [h]
    exact (unitaryLIE_R U hU).symm.continuous.comp (continuous_id.sub continuous_const)

private theorem contDiff_unitaryAffine {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) :=
  contDiff_const.add (unitaryLIE_R U hU).toContinuousLinearEquiv.contDiff

private theorem contDiff_unitaryAffineInv {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) := by
  have h : (fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) =
      fun w => (unitaryLIE_R U hU).symm (w - z₀) := rfl
  rw [h]
  exact (unitaryLIE_R U hU).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem differentiable_unitaryAffine_complex {n : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Differentiable ℂ (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) :=
  (differentiable_const z₀).add (unitaryLIE U hU).toContinuousLinearEquiv.differentiable

private theorem differentiable_unitaryAffineInv_complex {n : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Differentiable ℂ (fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) := by
  have h : (fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) =
      fun w => (unitaryLIE U hU).symm (w - z₀) := rfl
  rw [h]
  exact (unitaryLIE U hU).symm.toContinuousLinearEquiv.differentiable.comp
    (differentiable_id.sub (differentiable_const z₀))

private theorem hasFDerivAt_unitaryAffine {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (z : Cn n) :
    HasFDerivAt (fun x : Cn n => z₀ + Cn.mk (U.mulVec x.ofLp))
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) z := by
  have h : (fun x : Cn n => z₀ + Cn.mk (U.mulVec x.ofLp)) =
      fun x => z₀ + (unitaryLIE_R U hU) x := rfl
  rw [h]
  exact ((unitaryLIE_R U hU).toContinuousLinearEquiv.hasFDerivAt (x := z)).const_add z₀

private theorem fderiv_unitaryAffine {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (z : Cn n) :
    fderiv ℝ (fun x : Cn n => z₀ + Cn.mk (U.mulVec x.ofLp)) z =
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) :=
  (hasFDerivAt_unitaryAffine z₀ hU z).fderiv

private theorem hasFDerivAt_unitaryAffineInv {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (w : Cn n) :
    HasFDerivAt (fun x : Cn n => Cn.mk ((star U).mulVec (x - z₀).ofLp))
      ((unitaryLIE_R U hU).symm.toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) w := by
  have h1 : HasFDerivAt (fun x : Cn n => x - z₀) (ContinuousLinearMap.id ℝ (Cn n)) w :=
    (hasFDerivAt_id w).sub_const z₀
  have h2 := ((unitaryLIE_R U hU).symm.toContinuousLinearEquiv.hasFDerivAt (x := w - z₀)).comp w h1
  rw [ContinuousLinearMap.comp_id] at h2
  exact h2

private theorem fderiv_unitaryAffineInv {n : ℕ} (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (w : Cn n) :
    fderiv ℝ (fun x : Cn n => Cn.mk ((star U).mulVec (x - z₀).ofLp)) w =
      ((unitaryLIE_R U hU).symm.toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) :=
  (hasFDerivAt_unitaryAffineInv z₀ hU w).fderiv

private theorem measurePreserving_unitaryAffine {n : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    MeasureTheory.MeasurePreserving (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
      MeasureTheory.volume MeasureTheory.volume :=
  (MeasureTheory.measurePreserving_add_left MeasureTheory.volume z₀).comp
    (unitaryLIE_R U hU).measurePreserving

private theorem posDef_conj_unitary {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hG : G.PosDef) :
    (U.transpose * G * U.map conj).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (U.transpose * G * U.map conj).conjTranspose = U.transpose * G * U.map conj
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.isHermitian.eq]
    have h1 : (U.map conj).conjTranspose = U.transpose := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have h2 : U.transpose.conjTranspose = U.map conj := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1, h2, Matrix.mul_assoc]
  · let y : Fin n → ℂ := (U.map conj).mulVec x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      calc x = (U.transpose * U.map conj).mulVec x := by
              rw [unitary_transpose_mul_map_conj hU, Matrix.one_mulVec]
        _ = U.transpose.mulVec y := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ (U.transpose * G * U.map conj).mulVec x = star y ⬝ᵥ G.mulVec y := by
      have hst : star y = Matrix.vecMul (star x) U.transpose := by
        ext i
        simp [y, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      have hvec : (U.transpose * G * U.map conj).mulVec x = U.transpose.mulVec (G.mulVec y) := by
        rw [Matrix.mul_assoc]
        simp only [y, Matrix.mulVec_mulVec]
      rw [hvec, Matrix.dotProduct_mulVec, ← hst]
    rw [hdot]
    exact hG.dotProduct_mulVec_pos hy_ne

private theorem det_conj_unitary {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (U.transpose * G * U.map conj).det = G.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  calc U.transpose.det * G.det * (U.map conj).det
      = (U.transpose.det * (U.map conj).det) * G.det := by ring
    _ = G.det := by rw [unitary_det_transpose_mul_map_conj hU, one_mul]

private theorem hasSmoothBoundary_preimage_unitaryAffine {n : ℕ} {Ω : Set (Cn n)} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hs : CConvexGromov.HasSmoothBoundary Ω) :
    CConvexGromov.HasSmoothBoundary ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' Ω) := by
  let e := unitaryAffineHomeo z₀ U hU
  intro p hp
  have hep : e p ∈ frontier Ω := by
    have hp' : p ∈ frontier (e ⁻¹' Ω) := hp
    rwa [← e.preimage_frontier Ω] at hp'
  obtain ⟨ρ, V, hV, hcd, hiff, hne⟩ := hs (e p) hep
  refine ⟨ρ ∘ e, e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV,
    hcd.comp (contDiff_unitaryAffine z₀ hU).contDiffOn (Set.mapsTo_preimage _ _),
    fun x hx => hiff (e x) hx, ?_⟩
  have hdiff_ρ : DifferentiableAt ℝ ρ (e p) := by
    obtain ⟨W, hWV, hW, hepW⟩ := mem_nhds_iff.mp hV
    exact ((hcd.mono hWV).contDiffAt (hW.mem_nhds hepW)).differentiableAt (by simp)
  have hfd : fderiv ℝ (ρ ∘ e) p =
      (fderiv ℝ ρ (e p)).comp ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) :=
    (hdiff_ρ.hasFDerivAt.comp p (hasFDerivAt_unitaryAffine z₀ hU p)).fderiv
  change fderiv ℝ (ρ ∘ e) p ≠ 0
  rw [hfd]
  intro h0
  apply hne
  ext v
  have hv := DFunLike.congr_fun h0 ((unitaryLIE_R U hU).symm v)
  simpa using hv

private theorem isDefiningOn_preimage_unitaryAffine {n : ℕ} {Ω Vr : Set (Cn n)} {r : Cn n → ℝ}
    (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hr : IsDefiningOn Ω Vr r) :
    IsDefiningOn
      ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' Ω)
      ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' Vr)
      (r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  let e := unitaryAffineHomeo z₀ U hU
  refine ⟨⟨hr.isOpen.preimage e.continuous,
    hr.smooth.comp (contDiff_unitaryAffine z₀ hU).contDiffOn (Set.mapsTo_preimage _ _),
    fun z hz => ?_⟩, fun z hz => hr.mem_iff (e z) hz⟩
  have hdiff_r : DifferentiableAt ℝ r (e z) :=
    (hr.smooth.differentiableOn (by simp)).differentiableAt (hr.isOpen.mem_nhds hz)
  have hfd : fderiv ℝ (r ∘ e) z =
      (fderiv ℝ r (e z)).comp ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) :=
    (hdiff_r.hasFDerivAt.comp z (hasFDerivAt_unitaryAffine z₀ hU z)).fderiv
  change fderiv ℝ (r ∘ e) z ≠ 0
  rw [hfd]
  intro h0
  apply hr.dr_ne (e z) hz
  ext v
  have hv := DFunLike.congr_fun h0 ((unitaryLIE_R U hU).symm v)
  simpa using hv

private theorem dFormReal_eq_zero_iff' {n : ℕ} (ρ : Cn n → ℝ) (p t : Cn n) :
    CConvexGromov.dFormReal ρ p t = 0 ↔
      fderiv ℝ ρ p t = 0 ∧ fderiv ℝ ρ p (Complex.I • t) = 0 := by
  rw [CConvexGromov.Standard.Mkh.dFormReal_eq_fderiv]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] at hre him
    norm_num at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

private theorem isLeviPseudoconvex_preimage_unitaryAffine {n : ℕ} {Ω : Set (Cn n)} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hlevi : IsLeviPseudoconvex Ω) :
    IsLeviPseudoconvex ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' Ω) := by
  let e := unitaryAffineHomeo z₀ U hU
  let L_R : Cn n →L[ℝ] Cn n := (unitaryLIE_R U hU).toContinuousLinearEquiv
  let Linv_R : Cn n →L[ℝ] Cn n := (unitaryLIE_R U hU).symm.toContinuousLinearEquiv
  intro p hp ρ hρ
  have hep_fr : e p ∈ frontier Ω := by
    have hp' : p ∈ frontier (e ⁻¹' Ω) := hp
    rwa [← e.preimage_frontier Ω] at hp'
  rcases hρ with ⟨V₀, hV₀, hcd, hiff, hne⟩
  let ρ₀ : Cn n → ℝ := ρ ∘ e.symm
  have he_inv : e.symm (e p) = p := e.left_inv p
  let V : Set (Cn n) := e.symm ⁻¹' V₀
  have hV_nhds : V ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [he_inv] using hV₀)
  have hcd₀ : ContDiffOn ℝ 2 ρ₀ V :=
    hcd.comp ((contDiff_unitaryAffineInv z₀ hU).of_le (by simp)).contDiffOn fun _ hx => hx
  have hiff₀ : ∀ x ∈ V, x ∈ Ω ↔ ρ₀ x < 0 := by
    intro x hx
    have hx' : e.symm x ∈ e ⁻¹' Ω ↔ ρ₀ x < 0 := hiff (e.symm x) hx
    have hx_mem : e.symm x ∈ e ⁻¹' Ω ↔ x ∈ Ω := by
      show e (e.symm x) ∈ Ω ↔ x ∈ Ω
      rw [e.apply_symm_apply x]
    exact hx_mem.symm.trans hx'
  have hev_fd : fderiv ℝ ρ₀ =ᶠ[𝓝 (e p)] fun y => (fderiv ℝ ρ (e.symm y)).comp Linv_R := by
    obtain ⟨W, hWV₀, hW_open, hpW⟩ := mem_nhds_iff.mp hV₀
    have hW'_open : IsOpen (e.symm ⁻¹' W) := hW_open.preimage e.symm.continuous
    have hepW : e p ∈ e.symm ⁻¹' W := by simpa [he_inv] using hpW
    filter_upwards [hW'_open.mem_nhds hepW] with y hy
    have hdiff_ρ : DifferentiableAt ℝ ρ (e.symm y) :=
      ((hcd.mono hWV₀).contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by norm_num)
    exact (hdiff_ρ.hasFDerivAt.comp y (hasFDerivAt_unitaryAffineInv z₀ hU y)).fderiv
  have hne₀ : fderiv ℝ ρ₀ (e p) ≠ 0 := by
    rw [hev_fd.eq_of_nhds, he_inv]
    intro h0
    apply hne
    ext v
    have h1 := DFunLike.congr_fun h0 (L_R v)
    have hLR : Linv_R (L_R v) = v := (unitaryLIE_R U hU).left_inv v
    simpa [ContinuousLinearMap.comp_apply, hLR] using h1
  have hρ₀ : CConvexGromov.IsLocalDefiningFunction 2 Ω (e p) ρ₀ :=
    ⟨V, hV_nhds, hcd₀, hiff₀, hne₀⟩
  have hlevi₀ := (leviPscAt_iff_leviFormVec ρ₀ (e p)).mp (hlevi (e p) hep_fr ρ₀ hρ₀)
  have hfd_ρ_diff : DifferentiableAt ℝ (fderiv ℝ ρ) p := by
    obtain ⟨W, hWV₀, hW_open, hpW⟩ := mem_nhds_iff.mp hV₀
    exact (((hcd.mono hWV₀).fderiv_of_isOpen hW_open (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hW_open.mem_nhds hpW)
  have hcomp_fd : HasFDerivAt (fun y : Cn n => (fderiv ℝ ρ (e.symm y)).comp Linv_R)
      (((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) ℝ).flip Linv_R).comp
        ((fderiv ℝ (fderiv ℝ ρ) p).comp Linv_R)) (e p) := by
    have h1 : HasFDerivAt (fun y : Cn n => fderiv ℝ ρ (e.symm y))
        ((fderiv ℝ (fderiv ℝ ρ) p).comp Linv_R) (e p) := by
      have hp' : HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) p) (e.symm (e p)) := by
        rw [he_inv]; exact hfd_ρ_diff.hasFDerivAt
      exact hp'.comp (e p) (hasFDerivAt_unitaryAffineInv z₀ hU (e p))
    exact ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) ℝ).flip Linv_R).hasFDerivAt.comp (e p) h1
  have h2nd : ∀ v : Cn n,
      fderiv ℝ (fderiv ℝ ρ₀) (e p) v v = fderiv ℝ (fderiv ℝ ρ) p (Linv_R v) (Linv_R v) := by
    intro v
    rw [hev_fd.fderiv_eq, hcomp_fd.fderiv]
    rfl
  rw [leviPscAt_iff_leviFormVec]
  intro ξ hξ
  have hξ_d := (dFormReal_eq_zero_iff' ρ p ξ).mp hξ
  have hLR_I : Linv_R (Complex.I • L_R ξ) = Complex.I • ξ := by
    change (unitaryLIE U hU).symm (Complex.I • (unitaryLIE U hU) ξ) = Complex.I • ξ
    rw [map_smul, (unitaryLIE U hU).symm_apply_apply]
  have hLR_xi : Linv_R (L_R ξ) = ξ := (unitaryLIE_R U hU).left_inv ξ
  have hη_d : CConvexGromov.dFormReal ρ₀ (e p) (L_R ξ) = 0 := by
    rw [dFormReal_eq_zero_iff', hev_fd.eq_of_nhds, he_inv]
    refine ⟨?_, ?_⟩
    · simpa [ContinuousLinearMap.comp_apply, hLR_xi] using hξ_d.1
    · rw [ContinuousLinearMap.comp_apply, hLR_I]
      exact hξ_d.2
  have hρ_at : ContDiffAt ℝ 2 ρ p := hcd.contDiffAt hV₀
  have hρ₀_at : ContDiffAt ℝ 2 ρ₀ (e p) := hcd₀.contDiffAt hV_nhds
  have hform_eq : CConvexGromov.leviFormVec ρ p ξ = CConvexGromov.leviFormVec ρ₀ (e p) (L_R ξ) := by
    rw [CConvexGromov.Standard.Mkh.leviFormVec_eq_hessian ρ p hρ_at ξ,
      CConvexGromov.Standard.Mkh.leviFormVec_eq_hessian ρ₀ (e p) hρ₀_at (L_R ξ),
      h2nd (L_R ξ), h2nd (Complex.I • L_R ξ), hLR_I, hLR_xi]
  rw [hform_eq]
  exact hlevi₀ (L_R ξ) hη_d

/-! ### 2. `FormFiber` exterior-map invariance and `L²` / `dVg` invariance -/

private theorem exteriorMap_continuous {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (C87.exteriorMap (n := n) (p := p) (q := q) A B) := by
  have heq : C87.exteriorMap (n := n) (p := p) (q := q) A B =
      (WithLp.toLp 2) ∘ fun f (IJ : FormIdx n p q) =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          FormFiber.coeff f I' J' *
            (A.submatrix I'.toTuple IJ.1.toTuple).det *
            (B.submatrix J'.toTuple IJ.2.toTuple).det := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : FormIdx n p q => ℂ)).comp ?_
  refine continuous_pi fun IJ => continuous_finsetSum Finset.univ fun I' _ =>
    continuous_finsetSum Finset.univ fun J' _ => ?_
  have hcoeff : Continuous fun f : FormFiber n p q => FormFiber.coeff f I' J' :=
    (EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous
  exact (hcoeff.mul continuous_const).mul continuous_const

private noncomputable def exteriorMapCLM {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    FormFiber n p q →L[ℝ] FormFiber n p q where
  toFun := C87.exteriorMap A B
  map_add' f₁ f₂ := by
    apply FormFiber.ext; intro I J
    simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
  map_smul' c f := by
    apply FormFiber.ext; intro I J
    simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, RingHom.id_apply]
    change (∑ I', ∑ J', ((c : ℂ) * FormFiber.coeff f I' J') *
        (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix J'.toTuple J.toTuple).det) =
      (c : ℂ) * ∑ I', ∑ J', FormFiber.coeff f I' J' *
        (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix J'.toTuple J.toTuple).det
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
  cont := exteriorMap_continuous A B

private theorem pushforward_pullback_eq {n p q : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (u : PQForm n p q) :
    (fun w => C87.exteriorMap (star U) ((star U).map conj)
      (C87.exteriorMap U (U.map conj)
        (u (z₀ + Cn.mk (U.mulVec (Cn.mk ((star U).mulVec (w - z₀).ofLp)).ofLp))))) = u := by
  funext w
  rw [unitaryAffine_right_inv z₀ hU w, C87.exteriorMap_comp, ← Matrix.map_mul,
    Matrix.mem_unitaryGroup_iff.mp hU, C87.map_conj_one, C87.exteriorMap_one]

private theorem pullback_pushforward_eq {n p q : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (v : PQForm n p q) :
    (fun z => C87.exteriorMap U (U.map conj)
      (C87.exteriorMap (star U) ((star U).map conj)
        (v (Cn.mk ((star U).mulVec ((z₀ + Cn.mk (U.mulVec z.ofLp)) - z₀).ofLp))))) = v := by
  funext z
  rw [unitaryAffine_left_inv z₀ hU z, C87.exteriorMap_comp, ← Matrix.map_mul,
    Matrix.mem_unitaryGroup_iff'.mp hU, C87.map_conj_one, C87.exteriorMap_one]

private theorem fiberInner_unitary_eq {n p q : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hG : G.PosDef)
    (f h : FormFiber n p q) :
    C87.fiberMetricInner (U.transpose * G * U.map conj)
        (C87.exteriorMap U (U.map conj) f) (C87.exteriorMap U (U.map conj) h) =
      C87.fiberMetricInner G f h := by
  let L := C87.canonicalFrame G
  have hL : C87.IsOrthonormalAt G L := C87.isOrthonormalAt_canonicalFrame hG
  let L' : Fin n → Cn n := fun a => Cn.mk ((star U).mulVec (L a).ofLp)
  have hM' : C87.frameMatrix L' = star U * C87.frameMatrix L := by
    ext i a
    simp [L', C87.frameMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hst_tr : (star U).transpose = U.map conj := by
    ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have hst_conj : (star U).map conj = U.transpose := by
    ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have hL' : C87.IsOrthonormalAt (U.transpose * G * U.map conj) L' := by
    rw [C87.isOrthonormalAt_iff_matrix, hM', Matrix.transpose_mul, Matrix.map_mul,
      hst_tr, hst_conj]
    have hmL := (C87.isOrthonormalAt_iff_matrix G L).mp hL
    calc (C87.frameMatrix L).transpose * U.map conj * (U.transpose * G * U.map conj) *
          (U.transpose * (C87.frameMatrix L).map conj)
        = (C87.frameMatrix L).transpose * ((U.map conj * U.transpose) * G *
            (U.map conj * U.transpose)) * (C87.frameMatrix L).map conj := by
            simp only [Matrix.mul_assoc]
      _ = (C87.frameMatrix L).transpose * G * (C87.frameMatrix L).map conj := by
            rw [unitary_map_conj_mul_transpose hU, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := hmL
  have hfc : ∀ x : FormFiber n p q,
      C87.frameCoeff L' (C87.exteriorMap U (U.map conj) x) = C87.frameCoeff L x := by
    intro x
    unfold C87.frameCoeff
    rw [C87.exteriorMap_comp, hM', Matrix.map_mul, hst_conj, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul, ← Matrix.mul_assoc,
      unitary_map_conj_mul_transpose hU, Matrix.one_mul]
  rw [C87.fiberMetricInner_eq_orthoInner_frameCoeff hL',
    C87.fiberMetricInner_eq_orthoInner_frameCoeff hL, hfc f, hfc h]

private theorem fiberNormSq_unitary_eq {n p q : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hG : G.PosDef) (f : FormFiber n p q) :
    C87.fiberMetricNormSq (U.transpose * G * U.map conj) (C87.exteriorMap U (U.map conj) f) =
      C87.fiberMetricNormSq G f := by
  simp only [C87.fiberMetricNormSq, fiberInner_unitary_eq hU hG]

private theorem kappa_unitary_eq {n : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (z : Cn n) :
    ST.kappa z = S.kappa (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  simp only [Setting.kappa, C87.metricDensity, hG, det_conj_unitary hU]

private theorem measurePreserving_dVg {n : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj) :
    MeasureTheory.MeasurePreserving
      (unitaryAffineHomeo z₀ U hU) ST.dVg S.dVg := by
  let e := unitaryAffineHomeo z₀ U hU
  have hmp_vol : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_unitaryAffine z₀ hU
  refine ⟨e.continuous.measurable, MeasureTheory.Measure.ext fun s hs => ?_⟩
  rw [MeasureTheory.Measure.map_apply e.continuous.measurable hs]
  simp only [Setting.dVg]
  rw [MeasureTheory.withDensity_apply _ (hs.preimage e.continuous.measurable),
    MeasureTheory.withDensity_apply _ hs]
  have hkap : (fun z => ENNReal.ofReal (ST.kappa z)) =
      fun z => ENNReal.ofReal (S.kappa (e z)) := by
    funext z; exact congrArg ENNReal.ofReal (kappa_unitary_eq S ST z₀ U hU hG z)
  rw [hkap]
  exact hmp_vol.setLIntegral_comp_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun w => ENNReal.ofReal (S.kappa w)) s

private theorem memL2Form_pullback_iff {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) :
    MemL2Form ST (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ↔
      MemL2Form S u := by
  let e := unitaryAffineHomeo z₀ U hU
  let pullbackForm : PQForm n p q := fun z => C87.exteriorMap U (U.map conj) (u (e z))
  have hmp : MeasureTheory.MeasurePreserving e ST.dVg S.dVg := measurePreserving_dVg S ST z₀ U hU hG
  have hmp_res := hmp.restrict_preimage_emb e.toMeasurableEquiv.measurableEmbedding S.Ω
  have hm_eq : ST.dVg.restrict ST.Ω = ST.dVg.restrict (e ⁻¹' S.Ω) := by rw [hΩ]; rfl
  have haesm : MeasureTheory.AEStronglyMeasurable pullbackForm (ST.dVg.restrict ST.Ω) ↔
      MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω) := by
    rw [hm_eq]
    have hcomp_ext : MeasureTheory.AEStronglyMeasurable pullbackForm (ST.dVg.restrict (e ⁻¹' S.Ω)) ↔
        MeasureTheory.AEStronglyMeasurable (fun z => u (e z)) (ST.dVg.restrict (e ⁻¹' S.Ω)) := by
      constructor
      · intro h
        have h1 := (exteriorMap_continuous (n := n) (p := p) (q := q) (star U) ((star U).map conj)).comp_aestronglyMeasurable h
        have hfun : (fun z => C87.exteriorMap (star U) ((star U).map conj) (pullbackForm z)) =
            fun z => u (e z) := by
          funext z
          simp only [pullbackForm]
          rw [C87.exteriorMap_comp, ← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp hU,
            C87.map_conj_one, C87.exteriorMap_one]
        rwa [hfun] at h1
      · intro h
        exact (exteriorMap_continuous (n := n) (p := p) (q := q) U (U.map conj)).comp_aestronglyMeasurable h
    rw [hcomp_ext]
    exact hmp_res.aestronglyMeasurable_comp_iff e.toMeasurableEquiv.measurableEmbedding
  have hint_eq : MeasureTheory.IntegrableOn (fun z => ST.fiberNormSq z (pullbackForm z)) ST.Ω ST.dVg ↔
      MeasureTheory.IntegrableOn (fun w => S.fiberNormSq w (u w)) S.Ω S.dVg := by
    rw [MeasureTheory.IntegrableOn, MeasureTheory.IntegrableOn, hm_eq]
    have hcongr : (fun z => ST.fiberNormSq z (pullbackForm z)) =ᶠ[MeasureTheory.ae (ST.dVg.restrict (e ⁻¹' S.Ω))]
        fun z => S.fiberNormSq (e z) (u (e z)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem (S.isOpen_Ω.preimage e.continuous).measurableSet] with z hz
      have hzNhd : e z ∈ S.Nhd := S.sub_Nhd hz
      simp only [Setting.fiberNormSq, pullbackForm, hG]
      exact fiberNormSq_unitary_eq hU (S.posDef_G (e z) hzNhd) (u (e z))
    rw [MeasureTheory.integrable_congr hcongr]
    exact hmp_res.integrable_comp_emb (g := fun w => S.fiberNormSq w (u w))
      e.toMeasurableEquiv.measurableEmbedding
  exact and_congr haesm hint_eq

private theorem l2Inner_pullback_eq {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u w : PQForm n p q) :
    ST.l2Inner
        (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp))))
        (fun z => C87.exteriorMap U (U.map conj) (w (z₀ + Cn.mk (U.mulVec z.ofLp)))) =
      S.l2Inner u w := by
  let e := unitaryAffineHomeo z₀ U hU
  have hmp : MeasureTheory.MeasurePreserving e ST.dVg S.dVg := measurePreserving_dVg S ST z₀ U hU hG
  unfold Setting.l2Inner
  rw [hΩ]
  have hcongr : (fun z => ST.fiberInner z
        (C87.exteriorMap U (U.map conj) (u (e z)))
        (C87.exteriorMap U (U.map conj) (w (e z)))) =ᶠ[MeasureTheory.ae (ST.dVg.restrict (e ⁻¹' S.Ω))]
      fun z => S.fiberInner (e z) (u (e z)) (w (e z)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (S.isOpen_Ω.preimage e.continuous).measurableSet] with z hz
    have hzNhd : e z ∈ S.Nhd := S.sub_Nhd hz
    simp only [Setting.fiberInner, hG]
    exact fiberInner_unitary_eq hU (S.posDef_G (e z) hzNhd) (u (e z)) (w (e z))
  change ∫ z in e ⁻¹' S.Ω,
      ST.fiberInner z (C87.exteriorMap U (U.map conj) (u (e z)))
        (C87.exteriorMap U (U.map conj) (w (e z))) ∂ST.dVg =
    ∫ z in S.Ω, S.fiberInner z (u z) (w z) ∂S.dVg
  rw [MeasureTheory.integral_congr_ae hcongr]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z => S.fiberInner z (u z) (w z)) S.Ω

private theorem l2NormSq_pullback_eq {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) :
    ST.l2NormSq
        (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) =
      S.l2NormSq u := by
  let e := unitaryAffineHomeo z₀ U hU
  have hmp : MeasureTheory.MeasurePreserving e ST.dVg S.dVg := measurePreserving_dVg S ST z₀ U hU hG
  unfold Setting.l2NormSq
  rw [hΩ]
  have hcongr : (fun z => ST.fiberNormSq z (C87.exteriorMap U (U.map conj) (u (e z)))) =ᶠ[MeasureTheory.ae (ST.dVg.restrict (e ⁻¹' S.Ω))]
      fun z => S.fiberNormSq (e z) (u (e z)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (S.isOpen_Ω.preimage e.continuous).measurableSet] with z hz
    have hzNhd : e z ∈ S.Nhd := S.sub_Nhd hz
    simp only [Setting.fiberNormSq, hG]
    exact fiberNormSq_unitary_eq hU (S.posDef_G (e z) hzNhd) (u (e z))
  change ∫ z in e ⁻¹' S.Ω,
      ST.fiberNormSq z (C87.exteriorMap U (U.map conj) (u (e z))) ∂ST.dVg =
    ∫ z in S.Ω, S.fiberNormSq z (u z) ∂S.dVg
  rw [MeasureTheory.integral_congr_ae hcongr]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z => S.fiberNormSq z (u z)) S.Ω

/-! ### 3. `fderivLim`, `dzLim`, `dzbarLim`, `dbar`, and `vartheta` commutation -/

private theorem fderiv_comp_unitaryAffine {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (f : Cn n → F) (z : Cn n) :
    fderiv ℝ (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      (fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
        ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) := by
  let e := unitaryAffineHomeo z₀ U hU
  change fderiv ℝ (fun x => f (e x)) z =
    (fderiv ℝ f (e z)).comp ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n)
  by_cases hf : DifferentiableAt ℝ f (e z)
  · exact (hf.hasFDerivAt.comp z (hasFDerivAt_unitaryAffine z₀ hU z)).fderiv
  · have hnt : ¬ DifferentiableAt ℝ (fun x => f (e x)) z := by
      intro hft
      apply hf
      have hft' : DifferentiableAt ℝ (fun x => f (e x)) (e.symm (e z)) := by
        simpa [e.symm_apply_apply z] using hft
      have hcomp : DifferentiableAt ℝ (fun w => f (e (e.symm w))) (e z) :=
        hft'.comp (e z) (hasFDerivAt_unitaryAffineInv z₀ hU (e z)).differentiableAt
      have heq : (fun w => f (e (e.symm w))) = f :=
        funext fun w => congrArg f (e.apply_symm_apply w)
      simpa [heq] using hcomp
    rw [fderiv_zero_of_not_differentiableAt hnt, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.zero_comp]

private theorem hasInteriorFDerivLimit_comp_unitaryAffine {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set (Cn n)) (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (f : Cn n → F) (z : Cn n) :
    HasInteriorFDerivLimit ((fun x => z₀ + Cn.mk (U.mulVec x.ofLp)) ⁻¹' Ω)
        (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z ↔
      HasInteriorFDerivLimit Ω f (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  let e := unitaryAffineHomeo z₀ U hU
  let L_R : Cn n →L[ℝ] Cn n := (unitaryLIE_R U hU).toContinuousLinearEquiv
  let Linv_R : Cn n →L[ℝ] Cn n := (unitaryLIE_R U hU).symm.toContinuousLinearEquiv
  change HasInteriorFDerivLimit (e ⁻¹' Ω) (fun x => f (e x)) z ↔
    HasInteriorFDerivLimit Ω f (e z)
  have hcl : z ∈ closure (e ⁻¹' Ω) ↔ e z ∈ closure Ω := by
    rw [← e.preimage_closure Ω]; exact Iff.rfl
  have htend_e : Filter.Tendsto e (𝓝[e ⁻¹' Ω] z) (𝓝[Ω] (e z)) :=
    e.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ hx => hx
  have htend_es : Filter.Tendsto e.symm (𝓝[Ω] (e z)) (𝓝[e ⁻¹' Ω] z) := by
    have h0 : Filter.Tendsto e.symm (𝓝[Ω] (e z)) (𝓝[e ⁻¹' Ω] (e.symm (e z))) :=
      (e.symm.continuous.continuousWithinAt (s := Ω) (x := e z)).tendsto_nhdsWithin
        fun w hw => by change e (e.symm w) ∈ Ω; rwa [e.apply_symm_apply]
    simpa [e.symm_apply_apply z] using h0
  have hcomp_contR : Continuous fun M : Cn n →L[ℝ] F => M.comp L_R :=
    ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) F).flip L_R).continuous
  have hcomp_contL : Continuous fun M : Cn n →L[ℝ] F => M.comp Linv_R :=
    ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) F).flip Linv_R).continuous
  have hLR_inv : ∀ M : Cn n →L[ℝ] F, (M.comp L_R).comp Linv_R = M := fun M => by
    ext v; exact congrArg M ((unitaryLIE_R U hU).right_inv v)
  constructor
  · rintro ⟨hzcl, M, hM⟩
    refine ⟨hcl.mp hzcl, M.comp Linv_R, ?_⟩
    have h1 : Filter.Tendsto (fun w => (fderiv ℝ (fun x => f (e x)) (e.symm w)).comp Linv_R)
        (𝓝[Ω] (e z)) (𝓝 (M.comp Linv_R)) :=
      (hcomp_contL.tendsto M).comp (hM.comp htend_es)
    refine h1.congr fun w => ?_
    have hfd : fderiv ℝ (fun x => f (e x)) (e.symm w) =
        (fderiv ℝ f (e (e.symm w))).comp L_R :=
      fderiv_comp_unitaryAffine z₀ hU f (e.symm w)
    rw [hfd, e.apply_symm_apply w, hLR_inv]
  · rintro ⟨hzcl, M, hM⟩
    refine ⟨hcl.mpr hzcl, M.comp L_R, ?_⟩
    have h1 : Filter.Tendsto (fun x => (fderiv ℝ f (e x)).comp L_R)
        (𝓝[e ⁻¹' Ω] z) (𝓝 (M.comp L_R)) :=
      (hcomp_contR.tendsto M).comp (hM.comp htend_e)
    refine h1.congr fun x => ?_
    exact (fderiv_comp_unitaryAffine z₀ hU f x).symm

private theorem fderivLim_comp_unitaryAffine {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set (Cn n)) (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (f : Cn n → F) (z : Cn n) :
    fderivLim ((fun x => z₀ + Cn.mk (U.mulVec x.ofLp)) ⁻¹' Ω)
        (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      (fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
        ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) := by
  classical
  let e := unitaryAffineHomeo z₀ U hU
  let L_R : Cn n →L[ℝ] Cn n := (unitaryLIE_R U hU).toContinuousLinearEquiv
  change fderivLim (e ⁻¹' Ω) (fun x => f (e x)) z = (fderivLim Ω f (e z)).comp L_R
  by_cases h : HasInteriorFDerivLimit Ω f (e z)
  · have hT : HasInteriorFDerivLimit (e ⁻¹' Ω) (fun x => f (e x)) z :=
      (hasInteriorFDerivLimit_comp_unitaryAffine Ω z₀ hU f z).mpr h
    have htend_e : Filter.Tendsto e (𝓝[e ⁻¹' Ω] z) (𝓝[Ω] (e z)) :=
      e.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ hx => hx
    have hcomp_contR : Continuous fun M : Cn n →L[ℝ] F => M.comp L_R :=
      ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) F).flip L_R).continuous
    have hL : Filter.Tendsto (fun x => fderiv ℝ (fun x' => f (e x')) x)
        (𝓝[e ⁻¹' Ω] z) (𝓝 ((fderivLim Ω f (e z)).comp L_R)) := by
      have h0 : Filter.Tendsto (fderiv ℝ f) (𝓝[Ω] (e z)) (𝓝 (fderivLim Ω f (e z))) := by
        simp only [fderivLim, h, ↓reduceDIte]
        exact h.2.choose_spec
      exact ((hcomp_contR.tendsto _).comp (h0.comp htend_e)).congr fun x =>
        (fderiv_comp_unitaryAffine z₀ hU f x).symm
    exact fderivLim_eq_of_tendsto hT.1 hL
  · have hnot : ¬ HasInteriorFDerivLimit (e ⁻¹' Ω) (fun x => f (e x)) z := by
      intro hT
      exact h ((hasInteriorFDerivLimit_comp_unitaryAffine Ω z₀ hU f z).mp hT)
    change (if h' : HasInteriorFDerivLimit (e ⁻¹' Ω) (fun x => f (e x)) z then h'.2.choose else
        fderiv ℝ (fun x => f (e x)) z) =
      (if h' : HasInteriorFDerivLimit Ω f (e z) then h'.2.choose else fderiv ℝ f (e z)).comp L_R
    rw [show (if h' : HasInteriorFDerivLimit (e ⁻¹' Ω) (fun x => f (e x)) z then h'.2.choose else
          fderiv ℝ (fun x => f (e x)) z) = fderiv ℝ (fun x => f (e x)) z by simp [hnot],
      show (if h' : HasInteriorFDerivLimit Ω f (e z) then h'.2.choose else fderiv ℝ f (e z)) =
          fderiv ℝ f (e z) by simp [h]]
    exact fderiv_comp_unitaryAffine z₀ hU f z

private noncomputable def dzOfFDeriv {n : ℕ} (F : Cn n →L[ℝ] ℂ) (v : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (F v - Complex.I * F (Complex.I • v))

private noncomputable def dzbarOfFDeriv {n : ℕ} (F : Cn n →L[ℝ] ℂ) (v : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (F v + Complex.I * F (Complex.I • v))

private theorem dzOfFDeriv_add_vec {n : ℕ} (F : Cn n →L[ℝ] ℂ) (v w : Cn n) :
    dzOfFDeriv F (v + w) = dzOfFDeriv F v + dzOfFDeriv F w := by
  simp only [dzOfFDeriv, smul_add, map_add]; ring

private theorem dzbarOfFDeriv_add_vec {n : ℕ} (F : Cn n →L[ℝ] ℂ) (v w : Cn n) :
    dzbarOfFDeriv F (v + w) = dzbarOfFDeriv F v + dzbarOfFDeriv F w := by
  simp only [dzbarOfFDeriv, smul_add, map_add]; ring

private theorem dzOfFDeriv_smul_vec {n : ℕ} (F : Cn n →L[ℝ] ℂ) (c : ℂ) (v : Cn n) :
    dzOfFDeriv F (c • v) = c * dzOfFDeriv F v := by
  have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  have hc' : Complex.I • (c • v) = (c.re : ℝ) • (Complex.I • v) - (c.im : ℝ) • v := by
    rw [hc, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ), smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  simp only [dzOfFDeriv]
  rw [hc', hc]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

private theorem dzbarOfFDeriv_smul_vec {n : ℕ} (F : Cn n →L[ℝ] ℂ) (c : ℂ) (v : Cn n) :
    dzbarOfFDeriv F (c • v) = conj c * dzbarOfFDeriv F v := by
  have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  have hc' : Complex.I • (c • v) = (c.re : ℝ) • (Complex.I • v) - (c.im : ℝ) • v := by
    rw [hc, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ), smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  simp only [dzbarOfFDeriv]
  rw [hc', hc]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

private theorem dzOfFDeriv_sum_vec {n : ℕ} {ι : Type*} (F : Cn n →L[ℝ] ℂ)
    (s : Finset ι) (v : ι → Cn n) :
    dzOfFDeriv F (∑ i ∈ s, v i) = ∑ i ∈ s, dzOfFDeriv F (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzOfFDeriv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dzOfFDeriv_add_vec, ih]

private theorem dzbarOfFDeriv_sum_vec {n : ℕ} {ι : Type*} (F : Cn n →L[ℝ] ℂ)
    (s : Finset ι) (v : ι → Cn n) :
    dzbarOfFDeriv F (∑ i ∈ s, v i) = ∑ i ∈ s, dzbarOfFDeriv F (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzbarOfFDeriv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dzbarOfFDeriv_add_vec, ih]

private theorem dzOfFDeriv_sum_map {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Cn n →L[ℝ] ℂ) (v : Cn n) :
    dzOfFDeriv (∑ i ∈ s, F i) v = ∑ i ∈ s, dzOfFDeriv (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzOfFDeriv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [dzOfFDeriv, add_apply] at ih ⊢
    linear_combination ih

private theorem dzbarOfFDeriv_sum_map {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Cn n →L[ℝ] ℂ) (v : Cn n) :
    dzbarOfFDeriv (∑ i ∈ s, F i) v = ∑ i ∈ s, dzbarOfFDeriv (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzbarOfFDeriv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [dzbarOfFDeriv, add_apply] at ih ⊢
    linear_combination ih

private theorem dzOfFDeriv_smul_map {n : ℕ} (c : ℂ) (F : Cn n →L[ℝ] ℂ) (v : Cn n) :
    dzOfFDeriv (c • F) v = c * dzOfFDeriv F v := by
  simp only [dzOfFDeriv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private theorem dzbarOfFDeriv_smul_map {n : ℕ} (c : ℂ) (F : Cn n →L[ℝ] ℂ) (v : Cn n) :
    dzbarOfFDeriv (c • F) v = c * dzbarOfFDeriv F v := by
  simp only [dzbarOfFDeriv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private theorem unitaryLIE_e {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (unitaryLIE_R U hU : Cn n → Cn n) (Cn.e j) = ∑ m : Fin n, U m j • Cn.e m := by
  apply Cn.ext
  intro i
  change (U.mulVec (Cn.e j : Cn n).ofLp) i = (∑ m : Fin n, U m j • (Cn.e m : Cn n)).ofLp i
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ m : Fin n, U i m * (Cn.e j : Cn n).ofLp m) = U i j := by
    rw [Fintype.sum_eq_single j (fun m hm => by simp [hm])]
    simp
  have h2 : (∑ m : Fin n, U m j • (Cn.e m : Cn n)).ofLp i = U i j := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single i (fun m hm => by simp [hm.symm])]
    simp
  rw [h1, h2]

private theorem unitaryLIE_R_smul_I {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : Cn n) :
    (unitaryLIE_R U hU : Cn n → Cn n) (Complex.I • v) =
      Complex.I • (unitaryLIE_R U hU : Cn n → Cn n) v :=
  (unitaryLIE U hU).map_smul Complex.I v

private theorem dzLim_comp_unitaryAffine {n : ℕ} (Ω : Set (Cn n)) (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    dzLim ((fun x => z₀ + Cn.mk (U.mulVec x.ofLp)) ⁻¹' Ω) j
        (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      ∑ m : Fin n, U m j * dzLim Ω m f (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  change dzOfFDeriv (fderivLim _ _ z) (Cn.e j) =
    ∑ m : Fin n, U m j * dzOfFDeriv (fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))) (Cn.e m)
  rw [fderivLim_comp_unitaryAffine Ω z₀ hU f z]
  have hcomp : dzOfFDeriv ((fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n)) (Cn.e j) =
      dzOfFDeriv (fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))) ((unitaryLIE_R U hU) (Cn.e j)) := by
    simp only [dzOfFDeriv, ContinuousLinearMap.comp_apply]
    congr 2
    rw [← unitaryLIE_R_smul_I]
    rfl
  rw [hcomp, unitaryLIE_e hU j, dzOfFDeriv_sum_vec]
  refine Finset.sum_congr rfl fun m _ => dzOfFDeriv_smul_vec _ _ _

private theorem dzbarLim_comp_unitaryAffine {n : ℕ} (Ω : Set (Cn n)) (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    dzbarLim ((fun x => z₀ + Cn.mk (U.mulVec x.ofLp)) ⁻¹' Ω) j
        (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      ∑ m : Fin n, conj (U m j) * dzbarLim Ω m f (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  change dzbarOfFDeriv (fderivLim _ _ z) (Cn.e j) =
    ∑ m : Fin n, conj (U m j) * dzbarOfFDeriv (fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))) (Cn.e m)
  rw [fderivLim_comp_unitaryAffine Ω z₀ hU f z]
  have hcomp : dzbarOfFDeriv ((fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n)) (Cn.e j) =
      dzbarOfFDeriv (fderivLim Ω f (z₀ + Cn.mk (U.mulVec z.ofLp))) ((unitaryLIE_R U hU) (Cn.e j)) := by
    simp only [dzbarOfFDeriv, ContinuousLinearMap.comp_apply]
    congr 2
    rw [← unitaryLIE_R_smul_I]
    rfl
  rw [hcomp, unitaryLIE_e hU j, dzbarOfFDeriv_sum_vec]
  refine Finset.sum_congr rfl fun m _ => dzbarOfFDeriv_smul_vec _ _ _

private theorem dzbar_comp_unitaryAffine {n : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    dzbar j (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      ∑ m : Fin n, conj (U m j) * dzbar m f (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  change dzbarOfFDeriv (fderiv ℝ _ z) (Cn.e j) =
    ∑ m : Fin n, conj (U m j) * dzbarOfFDeriv (fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))) (Cn.e m)
  rw [fderiv_comp_unitaryAffine z₀ hU f z]
  have hcomp : dzbarOfFDeriv ((fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n)) (Cn.e j) =
      dzbarOfFDeriv (fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))) ((unitaryLIE_R U hU) (Cn.e j)) := by
    simp only [dzbarOfFDeriv, ContinuousLinearMap.comp_apply]
    congr 2
    rw [← unitaryLIE_R_smul_I]
    rfl
  rw [hcomp, unitaryLIE_e hU j, dzbarOfFDeriv_sum_vec]
  refine Finset.sum_congr rfl fun m _ => dzbarOfFDeriv_smul_vec _ _ _

private theorem dz_comp_unitaryAffine {n : ℕ} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    dz j (fun x => f (z₀ + Cn.mk (U.mulVec x.ofLp))) z =
      ∑ m : Fin n, U m j * dz m f (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  change dzOfFDeriv (fderiv ℝ _ z) (Cn.e j) =
    ∑ m : Fin n, U m j * dzOfFDeriv (fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))) (Cn.e m)
  rw [fderiv_comp_unitaryAffine z₀ hU f z]
  have hcomp : dzOfFDeriv ((fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))).comp
      ((unitaryLIE_R U hU).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n)) (Cn.e j) =
      dzOfFDeriv (fderiv ℝ f (z₀ + Cn.mk (U.mulVec z.ofLp))) ((unitaryLIE_R U hU) (Cn.e j)) := by
    simp only [dzOfFDeriv, ContinuousLinearMap.comp_apply]
    congr 2
    rw [← unitaryLIE_R_smul_I]
    rfl
  rw [hcomp, unitaryLIE_e hU j, dzOfFDeriv_sum_vec]
  refine Finset.sum_congr rfl fun m _ => dzOfFDeriv_smul_vec _ _ _

private theorem fderivLim_congr_of_eventuallyEq_nhds {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set (Cn n)) {f g : Cn n → F}
    {z : Cn n} (heq : f =ᶠ[𝓝 z] g) :
    fderivLim Ω f z = fderivLim Ω g z := by
  classical
  have hfd_nhds : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g := heq.eventuallyEq_nhds.mono fun y hy => hy.fderiv_eq
  have hfd_within : fderiv ℝ f =ᶠ[𝓝[Ω] z] fderiv ℝ g := hfd_nhds.filter_mono nhdsWithin_le_nhds
  by_cases hf : HasInteriorFDerivLimit Ω f z
  · have hg : HasInteriorFDerivLimit Ω g z :=
      ⟨hf.1, hf.2.choose, hf.2.choose_spec.congr' hfd_within⟩
    have hf_eq : fderivLim Ω f z = hf.2.choose := by
      simp only [fderivLim, hf, ↓reduceDIte]
    rw [hf_eq]
    exact (fderivLim_eq_of_tendsto hf.1 (hf.2.choose_spec.congr' hfd_within)).symm
  · have hng : ¬ HasInteriorFDerivLimit Ω g z := fun hg =>
      hf ⟨hg.1, hg.2.choose, hg.2.choose_spec.congr' hfd_within.symm⟩
    simp only [fderivLim, hf, hng, ↓reduceDIte]
    exact heq.fderiv_eq

private theorem fderivLim_sum_const_mul_of_lim {n : ℕ} {ι : Type*} (Ω : Set (Cn n))
    (s : Finset ι) (c : ι → ℂ) (f : ι → Cn n → ℂ) (z : Cn n)
    (hzcl : z ∈ closure Ω)
    (hdiff : ∀ a ∈ s, ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (f a) w)
    (hlim : ∀ a ∈ s, HasInteriorFDerivLimit Ω (f a) z) :
    (∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (fun x => ∑ a ∈ s, c a * f a x) w) ∧
      HasInteriorFDerivLimit Ω (fun x => ∑ a ∈ s, c a * f a x) z ∧
      fderivLim Ω (fun x => ∑ a ∈ s, c a * f a x) z =
        ∑ a ∈ s, c a • fderivLim Ω (f a) z := by
  classical
  by_cases hne : s.Nonempty
  · have hdiff_all : ∀ᶠ w in 𝓝[Ω] z, ∀ a ∈ s, DifferentiableAt ℝ (f a) w := by
      rw [Filter.eventually_all_finset]
      exact hdiff
    have hsum_diff : ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (fun x => ∑ a ∈ s, c a * f a x) w := by
      filter_upwards [hdiff_all] with w hw
      exact DifferentiableAt.fun_sum fun a ha => (hw a ha).const_mul (c a)
    have hsum_tend : Filter.Tendsto (fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x))
        (𝓝[Ω] z) (𝓝 (∑ a ∈ s, c a • fderivLim Ω (f a) z)) := by
      have hev : (fun w => ∑ a ∈ s, c a • fderiv ℝ (f a) w) =ᶠ[𝓝[Ω] z]
          fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) := by
        filter_upwards [hdiff_all] with w hw
        have hsum_fd : fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) w =
            ∑ a ∈ s, fderiv ℝ (fun x => c a * f a x) w :=
          fderiv_fun_sum fun a ha => (hw a ha).const_mul (c a)
        rw [hsum_fd]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hfun : (fun x => c a * f a x) = c a • f a := rfl
        rw [hfun]
        exact ((hw a ha).hasFDerivAt.const_smul (c a)).fderiv.symm
      refine (tendsto_finsetSum s fun a ha => ?_).congr' hev
      have hta : Filter.Tendsto (fderiv ℝ (f a)) (𝓝[Ω] z) (𝓝 (fderivLim Ω (f a) z)) := by
        have h := hlim a ha
        simp only [fderivLim, h, ↓reduceDIte]
        exact h.2.choose_spec
      exact tendsto_const_nhds.smul hta
    refine ⟨hsum_diff, ⟨hzcl, _, hsum_tend⟩, fderivLim_eq_of_tendsto hzcl hsum_tend⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (fun x : Cn n => ∑ a ∈ (∅ : Finset ι), c a * f a x) = fun _ => 0 := by
      funext x; simp
    rw [h0]
    simp only [Finset.sum_empty]
    have hd0 : ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (fun _ : Cn n => (0 : ℂ)) w :=
      Filter.Eventually.of_forall fun _ => differentiableAt_const 0
    have h0_tend : Filter.Tendsto (fderiv ℝ (fun _ : Cn n => (0 : ℂ)))
        (𝓝[Ω] z) (𝓝 (0 : Cn n →L[ℝ] ℂ)) := by
      have hev : fderiv ℝ (fun _ : Cn n => (0 : ℂ)) =ᶠ[𝓝[Ω] z] fun _ => (0 : Cn n →L[ℝ] ℂ) :=
        Filter.Eventually.of_forall fun _ => by simp
      exact tendsto_const_nhds.congr' hev.symm
    exact ⟨hd0, ⟨hzcl, 0, h0_tend⟩, fderivLim_eq_of_tendsto hzcl h0_tend⟩

private theorem dzbarLim_sum_const_mul_of_lim {n : ℕ} {ι : Type*} (Ω : Set (Cn n))
    (s : Finset ι) (c : ι → ℂ) (f : ι → Cn n → ℂ) (j : Fin n) (z : Cn n)
    (hzcl : z ∈ closure Ω)
    (hdiff : ∀ a ∈ s, ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (f a) w)
    (hlim : ∀ a ∈ s, HasInteriorFDerivLimit Ω (f a) z) :
    dzbarLim Ω j (fun x => ∑ a ∈ s, c a * f a x) z =
      ∑ a ∈ s, c a * dzbarLim Ω j (f a) z := by
  have h := (fderivLim_sum_const_mul_of_lim Ω s c f z hzcl hdiff hlim).2.2
  change dzbarOfFDeriv (fderivLim Ω (fun x => ∑ a ∈ s, c a * f a x) z) (Cn.e j) =
    ∑ a ∈ s, c a * dzbarOfFDeriv (fderivLim Ω (f a) z) (Cn.e j)
  rw [h, dzbarOfFDeriv_sum_map]
  refine Finset.sum_congr rfl fun a _ => dzbarOfFDeriv_smul_map _ _ _

private theorem dzLim_sum_const_mul_of_lim {n : ℕ} {ι : Type*} (Ω : Set (Cn n))
    (s : Finset ι) (c : ι → ℂ) (f : ι → Cn n → ℂ) (j : Fin n) (z : Cn n)
    (hzcl : z ∈ closure Ω)
    (hdiff : ∀ a ∈ s, ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (f a) w)
    (hlim : ∀ a ∈ s, HasInteriorFDerivLimit Ω (f a) z) :
    dzLim Ω j (fun x => ∑ a ∈ s, c a * f a x) z =
      ∑ a ∈ s, c a * dzLim Ω j (f a) z := by
  have h := (fderivLim_sum_const_mul_of_lim Ω s c f z hzcl hdiff hlim).2.2
  change dzOfFDeriv (fderivLim Ω (fun x => ∑ a ∈ s, c a * f a x) z) (Cn.e j) =
    ∑ a ∈ s, c a * dzOfFDeriv (fderivLim Ω (f a) z) (Cn.e j)
  rw [h, dzOfFDeriv_sum_map]
  refine Finset.sum_congr rfl fun a _ => dzOfFDeriv_smul_map _ _ _

private theorem dzbar_sum_const_mul {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Cn n → ℂ) (j : Fin n) (z : Cn n)
    (hdiff : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) :
    dzbar j (fun x => ∑ a ∈ s, c a * f a x) z = ∑ a ∈ s, c a * dzbar j (f a) z := by
  have hfd : fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) z =
      ∑ a ∈ s, c a • fderiv ℝ (f a) z := by
    rw [fderiv_fun_sum (fun a ha => (hdiff a ha).const_mul (c a))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfun : (fun x => c a * f a x) = c a • f a := rfl
    rw [hfun]
    exact ((hdiff a ha).hasFDerivAt.const_smul (c a)).fderiv
  change dzbarOfFDeriv (fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) z) (Cn.e j) =
    ∑ a ∈ s, c a * dzbarOfFDeriv (fderiv ℝ (f a) z) (Cn.e j)
  rw [hfd, dzbarOfFDeriv_sum_map]
  refine Finset.sum_congr rfl fun a _ => dzbarOfFDeriv_smul_map _ _ _

private theorem dz_sum_const_mul {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Cn n → ℂ) (j : Fin n) (z : Cn n)
    (hdiff : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) :
    dz j (fun x => ∑ a ∈ s, c a * f a x) z = ∑ a ∈ s, c a * dz j (f a) z := by
  have hfd : fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) z =
      ∑ a ∈ s, c a • fderiv ℝ (f a) z := by
    rw [fderiv_fun_sum (fun a ha => (hdiff a ha).const_mul (c a))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfun : (fun x => c a * f a x) = c a • f a := rfl
    rw [hfun]
    exact ((hdiff a ha).hasFDerivAt.const_smul (c a)).fderiv
  change dzOfFDeriv (fderiv ℝ (fun x => ∑ a ∈ s, c a * f a x) z) (Cn.e j) =
    ∑ a ∈ s, c a * dzOfFDeriv (fderiv ℝ (f a) z) (Cn.e j)
  rw [hfd, dzOfFDeriv_sum_map]
  refine Finset.sum_congr rfl fun a _ => dzOfFDeriv_smul_map _ _ _

private theorem dz_const_mul {n : ℕ} (c : ℂ) (f : Cn n → ℂ) (j : Fin n) (z : Cn n)
    (hdiff : DifferentiableAt ℝ f z) :
    dz j (fun x => c * f x) z = c * dz j f z := by
  have h := dz_sum_const_mul (Finset.univ : Finset Unit) (fun _ => c) (fun _ => f) j z
    (fun _ _ => hdiff)
  simpa using h

private theorem multiIdx_zero_eq {n : ℕ} (I₁ I₂ : MultiIdx n 0) : I₁ = I₂ := by
  apply MultiIdx.ext
  have h1 : I₁.1 = ∅ := Finset.card_eq_zero.mp I₁.2
  have h2 : I₂.1 = ∅ := Finset.card_eq_zero.mp I₂.2
  rw [h1, h2]

private theorem multiIdxSingleton_inj {n : ℕ} {j k : Fin n}
    (h : Standard.Holomorphic.multiIdxSingleton j = Standard.Holomorphic.multiIdxSingleton k) :
    j = k := by
  have h0 := congrArg (fun M : MultiIdx n 1 => M.toTuple 0) h
  simpa [Standard.Holomorphic.multiIdxSingleton_toTuple] using h0

private noncomputable def dzbarBasis {n : ℕ} (k : Fin n) : FormFiber n 0 1 :=
  FormFiber.ofCoeff fun _ L =>
    if L = Standard.Holomorphic.multiIdxSingleton k then 1 else 0

private theorem coeff_sum' {n p q : ℕ} {α : Type*} (s : Finset α)
    (f : α → FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (∑ x ∈ s, f x) I J = ∑ x ∈ s, FormFiber.coeff (f x) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FormFiber.coeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FormFiber.coeff_add, ih]

private theorem exteriorMap_sum' {n p q : ℕ} {α : Type*} (A B : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset α) (f : α → FormFiber n p q) :
    C87.exteriorMap A B (∑ x ∈ s, f x) = ∑ x ∈ s, C87.exteriorMap A B (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change exteriorMapCLM A B 0 = 0
    exact (exteriorMapCLM A B).map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change exteriorMapCLM A B (f a + ∑ x ∈ s, f x) = exteriorMapCLM A B (f a) + _
    rw [(exteriorMapCLM A B).map_add]
    exact congrArg (exteriorMapCLM A B (f a) + ·) ih

private theorem exteriorMap_dzbarBasis_coeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (k m : Fin n) :
    FormFiber.coeff (C87.exteriorMap A B (dzbarBasis k)) default
        (Standard.Holomorphic.multiIdxSingleton m) = B k m := by
  change ∑ I' : MultiIdx n 0, ∑ J' : MultiIdx n 1,
      FormFiber.coeff (dzbarBasis k) I' J' *
        (A.submatrix I'.toTuple (default : MultiIdx n 0).toTuple).det *
        (B.submatrix J'.toTuple (Standard.Holomorphic.multiIdxSingleton m).toTuple).det = B k m
  rw [Fintype.sum_eq_single (default : MultiIdx n 0)
    (fun I' hI' => False.elim (hI' (multiIdx_zero_eq I' default)))]
  have hdet0 : (A.submatrix (default : MultiIdx n 0).toTuple
      (default : MultiIdx n 0).toTuple).det = 1 := Matrix.det_isEmpty
  simp only [hdet0, mul_one]
  rw [Fintype.sum_eq_single (Standard.Holomorphic.multiIdxSingleton k) (fun J' hJ' => by
    simp [dzbarBasis, hJ'])]
  simp only [dzbarBasis, FormFiber.coeff_ofCoeff, ↓reduceIte, one_mul]
  rw [Matrix.det_unique]
  simp [Standard.Holomorphic.multiIdxSingleton_toTuple]

private noncomputable def dbarOfDir {n p q : ℕ} (d : Fin n → FormFiber n p q) :
    FormFiber n p (q + 1) :=
  ∑ k : Fin n, Standard.Holomorphic.wedgeZeroOne (dzbarBasis k) (d k)

private theorem dbarOfDir_coeff {n p q : ℕ} (d : Fin n → FormFiber n p q)
    (I : MultiIdx n p) (J : MultiIdx n (q + 1)) :
    FormFiber.coeff (dbarOfDir d) I J =
      koszulSign p *
        ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * FormFiber.coeff (d k.1) I (MultiIdx.erase J k.1 k.2) := by
  classical
  unfold dbarOfDir
  rw [coeff_sum']
  simp only [Standard.Holomorphic.wedgeZeroOne, FormFiber.coeff_ofCoeff, dzbarBasis]
  have hswap : (∑ x : Fin n, koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 *
          (if Standard.Holomorphic.multiIdxSingleton k.1 = Standard.Holomorphic.multiIdxSingleton x then (1 : ℂ) else 0) *
          FormFiber.coeff (d x) I (MultiIdx.erase J k.1 k.2)) =
      koszulSign p * ∑ k ∈ J.1.attach, ∑ x : Fin n,
        (if Standard.Holomorphic.multiIdxSingleton k.1 = Standard.Holomorphic.multiIdxSingleton x then (1 : ℂ) else 0) *
          (wedgeSign J.1 k.1 * FormFiber.coeff (d x) I (MultiIdx.erase J k.1 k.2)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring)
  rw [hswap]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [Fintype.sum_eq_single k.1 (fun x hx => by
    split_ifs with h
    · exact absurd (multiIdxSingleton_inj h).symm hx
    · simp)]
  simp

private theorem exteriorMap_dbarOfDir {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → FormFiber n p q) :
    C87.exteriorMap A B (dbarOfDir d) =
      dbarOfDir (fun m => ∑ k : Fin n, B k m • C87.exteriorMap A B (d k)) := by
  unfold dbarOfDir
  have hex : ∀ k : Fin n,
      C87.exteriorMap A B (Standard.Holomorphic.wedgeZeroOne (dzbarBasis k) (d k)) =
        Standard.Holomorphic.wedgeZeroOne (C87.exteriorMap A B (dzbarBasis k))
          (C87.exteriorMap A B (d k)) :=
    fun k => Standard.Holomorphic.exteriorMap_wedgeZeroOne A B (dzbarBasis k) (d k)
  rw [exteriorMap_sum']
  simp_rw [hex]
  apply FormFiber.ext
  intro I J
  rw [coeff_sum', coeff_sum']
  simp only [Standard.Holomorphic.wedgeZeroOne, FormFiber.coeff_ofCoeff,
    exteriorMap_dzbarBasis_coeff, coeff_sum', FormFiber.coeff_smul]
  calc (∑ k : Fin n, koszulSign p * ∑ j ∈ J.1.attach,
        wedgeSign J.1 j.1 * B k j.1 *
          FormFiber.coeff (C87.exteriorMap A B (d k)) I (MultiIdx.erase J j.1 j.2))
      = koszulSign p * ∑ j ∈ J.1.attach, ∑ k : Fin n,
          wedgeSign J.1 j.1 * (B k j.1 *
            FormFiber.coeff (C87.exteriorMap A B (d k)) I (MultiIdx.erase J j.1 j.2)) := by
          rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := J.1.attach)]
          refine congrArg (koszulSign p * ·) (Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring)
    _ = ∑ m : Fin n, koszulSign p * ∑ j ∈ J.1.attach,
          wedgeSign J.1 j.1 *
            (if Standard.Holomorphic.multiIdxSingleton j.1 =
                Standard.Holomorphic.multiIdxSingleton m then (1 : ℂ) else 0) *
            ∑ k : Fin n, B k m *
              FormFiber.coeff (C87.exteriorMap A B (d k)) I (MultiIdx.erase J j.1 j.2) := by
          rw [← Finset.mul_sum]
          refine congrArg (koszulSign p * ·) ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := J.1.attach)]
          refine Finset.sum_congr rfl fun j _ => ?_
          symm
          rw [Fintype.sum_eq_single j.1 (fun m hm => by
            have hne : Standard.Holomorphic.multiIdxSingleton j.1 ≠
                Standard.Holomorphic.multiIdxSingleton m := fun h =>
              hm (multiIdxSingleton_inj h).symm
            simp [hne])]
          simp only [↓reduceIte, mul_one, Finset.mul_sum]

private noncomputable def bilinearPair {n p q : ℕ} (f g : FormFiber n p q) : ℂ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, FormFiber.coeff f I J * FormFiber.coeff g I J

private theorem bilinearPair_comm {n p q : ℕ} (f g : FormFiber n p q) :
    bilinearPair f g = bilinearPair g f := by
  unfold bilinearPair
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem bilinearPair_exteriorMap {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (f g : FormFiber n p q) :
    bilinearPair (C87.exteriorMap A B f) g =
      bilinearPair f (C87.exteriorMap A.transpose B.transpose g) := by
  unfold bilinearPair C87.exteriorMap
  simp only [FormFiber.coeff_ofCoeff]
  have hL : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        FormFiber.coeff f I' J' * (A.submatrix I'.toTuple I.toTuple).det *
          (B.submatrix J'.toTuple J.toTuple).det) * FormFiber.coeff g I J) =
      ∑ x : MultiIdx n p × MultiIdx n q, ∑ y : MultiIdx n p × MultiIdx n q,
        FormFiber.coeff f y.1 y.2 * (A.submatrix y.1.toTuple x.1.toTuple).det *
          (B.submatrix y.2.toTuple x.2.toTuple).det * FormFiber.coeff g x.1 x.2 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_prod_type', Finset.sum_mul]
  have hR : (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      FormFiber.coeff f I' J' *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          FormFiber.coeff g I J * (A.transpose.submatrix I.toTuple I'.toTuple).det *
            (B.transpose.submatrix J.toTuple J'.toTuple).det)) =
      ∑ y : MultiIdx n p × MultiIdx n q, ∑ x : MultiIdx n p × MultiIdx n q,
        FormFiber.coeff f y.1 y.2 * (A.submatrix y.1.toTuple x.1.toTuple).det *
          (B.submatrix y.2.toTuple x.2.toTuple).det * FormFiber.coeff g x.1 x.2 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hAt : (A.transpose.submatrix x.1.toTuple y.1.toTuple).det =
        (A.submatrix y.1.toTuple x.1.toTuple).det := by
      have hm : A.transpose.submatrix x.1.toTuple y.1.toTuple =
          (A.submatrix y.1.toTuple x.1.toTuple).transpose := by ext a b; rfl
      rw [hm, Matrix.det_transpose]
    have hBt : (B.transpose.submatrix x.2.toTuple y.2.toTuple).det =
        (B.submatrix y.2.toTuple x.2.toTuple).det := by
      have hm : B.transpose.submatrix x.2.toTuple y.2.toTuple =
          (B.submatrix y.2.toTuple x.2.toTuple).transpose := by ext a b; rfl
      rw [hm, Matrix.det_transpose]
    rw [hAt, hBt]
    ring
  rw [hL, hR, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

private noncomputable def contractionDir {n p r : ℕ} (c : Fin n → ℂ)
    (f : FormFiber n p (r + 1)) : FormFiber n p r :=
  FormFiber.ofCoeff fun I K => ∑ m : Fin n, c m * FormFiber.prependBar f I m K

private theorem wedgeSign_insert_self {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    wedgeSign (insert k S) k = wedgeSign S k := by
  change CConvexGromov.wedgeSign (insert k S) k = CConvexGromov.wedgeSign S k
  simp only [CConvexGromov.wedgeSign]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl x)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

private theorem prependBar_succ_eq {n p r : ℕ} (f : FormFiber n p (r + 1))
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    FormFiber.prependBar f I k K =
      open Classical in
      if hk : k ∉ K.1 then wedgeSign K.1 k * FormFiber.coeff f I (MultiIdx.insert k K hk) else 0 := by
  classical
  change prependCoeff (FormFiber.coeff f I) k K = _
  simp only [prependCoeff, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceDIte]
  by_cases hk : k ∈ K.1
  · simp [hk]
  · simp [hk, MultiIdx.insertPred, MultiIdx.insert]

private theorem prependBar_succ_of_mem {n p r : ℕ} (f : FormFiber n p (r + 1))
    (I : MultiIdx n p) {k : Fin n} {K : MultiIdx n r} (hk : k ∈ K.1) :
    FormFiber.prependBar f I k K = 0 := by
  rw [prependBar_succ_eq]; simp [hk]

private theorem prependBar_succ_of_notMem {n p r : ℕ} (f : FormFiber n p (r + 1))
    (I : MultiIdx n p) {k : Fin n} {K : MultiIdx n r} (hk : k ∉ K.1) :
    FormFiber.prependBar f I k K = wedgeSign K.1 k * FormFiber.coeff f I (MultiIdx.insert k K hk) := by
  rw [prependBar_succ_eq]; simp [hk]

private theorem bilinearPair_wedgeZeroOne {n p r : ℕ} (c : Fin n → ℂ)
    (β : FormFiber n p r) (f : FormFiber n p (r + 1)) :
    bilinearPair (Standard.Holomorphic.wedgeZeroOne
        (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
          (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) β) f =
      koszulSign p * bilinearPair β (contractionDir c f) := by
  classical
  unfold bilinearPair Standard.Holomorphic.wedgeZeroOne contractionDir
  simp only [FormFiber.coeff_ofCoeff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hα : ∀ k : Fin n,
      (∑ m : Fin n, c m * (if Standard.Holomorphic.multiIdxSingleton k =
          Standard.Holomorphic.multiIdxSingleton m then (1 : ℂ) else 0)) = c k := fun k => by
    rw [Fintype.sum_eq_single k (fun m hm => by
      split_ifs with h
      · exact absurd (multiIdxSingleton_inj h).symm hm
      · simp)]
    simp
  calc (∑ J : MultiIdx n (r + 1),
        (koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 *
            (∑ m : Fin n, c m * (if Standard.Holomorphic.multiIdxSingleton k.1 =
              Standard.Holomorphic.multiIdxSingleton m then (1 : ℂ) else 0)) *
            FormFiber.coeff β I (MultiIdx.erase J k.1 k.2)) * FormFiber.coeff f I J)
      = ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
          koszulSign p * (wedgeSign J.1 k.1 * c k.1 *
            FormFiber.coeff β I (MultiIdx.erase J k.1 k.2) * FormFiber.coeff f I J) := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hα k.1]
    _ = koszulSign p * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * c k.1 *
            FormFiber.coeff β I (MultiIdx.erase J k.1 k.2) * FormFiber.coeff f I J := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => (Finset.mul_sum _ _ _).symm
    _ = koszulSign p * ∑ K : MultiIdx n r, FormFiber.coeff β I K *
          ∑ m : Fin n, c m * FormFiber.prependBar f I m K := by
          refine congrArg (koszulSign p * ·) ?_
          rw [MultiIdx.sum_attach_eq_sum_insert (fun k J hk =>
            wedgeSign J.1 k * c k * FormFiber.coeff β I (MultiIdx.erase J k hk) * FormFiber.coeff f I J)]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ∉ K.1
          · rw [prependBar_succ_of_notMem _ _ hk]
            rw [dite_eq_left_of_eq_true (eq_true hk)]
            have her : MultiIdx.erase (MultiIdx.insert k K hk) k (MultiIdx.mem_insert_self k K hk) = K := by
              apply MultiIdx.ext
              rw [MultiIdx.coe_erase, MultiIdx.coe_insert, Finset.erase_insert hk]
            rw [her, MultiIdx.coe_insert, wedgeSign_insert_self]
            ring
          · have hk' : k ∈ K.1 := not_not.mp hk
            rw [prependBar_succ_of_mem _ _ hk']
            simp [hk]

private theorem contractionDir_exteriorMap {n p r : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin n → ℂ) (f : FormFiber n p (r + 1)) :
    contractionDir c (C87.exteriorMap A B f) =
      C87.exteriorMap A B (contractionDir (fun k => ∑ m : Fin n, B k m * c m) f) := by
  apply FormFiber.ext
  intro I K
  let β : FormFiber n p r := (EuclideanSpace.single (I, K) (1 : ℂ) : FormFiber n p r)
  have hpair : ∀ g : FormFiber n p r, bilinearPair β g = FormFiber.coeff g I K := fun g => by
    unfold bilinearPair
    rw [Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun J' _ => by
      simp [β, FormFiber.coeff, hI'])]
    rw [Fintype.sum_eq_single K (fun J' hJ' => by simp [β, FormFiber.coeff, hJ'])]
    simp [β, FormFiber.coeff]
  rw [← hpair (contractionDir c (C87.exteriorMap A B f)),
    ← hpair (C87.exteriorMap A B (contractionDir (fun k => ∑ m : Fin n, B k m * c m) f))]
  have hkos : koszulSign p ≠ 0 := by
    change ((-1 : ℂ) ^ p) ≠ 0
    exact pow_ne_zero p (by norm_num)
  apply mul_left_cancel₀ hkos
  have h3 : koszulSign p * bilinearPair β
      (C87.exteriorMap A B (contractionDir (fun k => ∑ m : Fin n, B k m * c m) f)) =
      koszulSign p * bilinearPair (C87.exteriorMap A.transpose B.transpose β)
        (contractionDir (fun k => ∑ m : Fin n, B k m * c m) f) := by
    rw [bilinearPair_comm, bilinearPair_exteriorMap, bilinearPair_comm]
  rw [← bilinearPair_wedgeZeroOne c β (C87.exteriorMap A B f), h3,
    ← bilinearPair_wedgeZeroOne (fun k => ∑ m : Fin n, B k m * c m)
      (C87.exteriorMap A.transpose B.transpose β) f]
  have h1 : bilinearPair (Standard.Holomorphic.wedgeZeroOne
        (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
          (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) β)
      (C87.exteriorMap A B f) =
      bilinearPair (Standard.Holomorphic.wedgeZeroOne
        (C87.exteriorMap A.transpose B.transpose
          (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
            (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)))
        (C87.exteriorMap A.transpose B.transpose β)) f := by
    rw [bilinearPair_comm, bilinearPair_exteriorMap, bilinearPair_comm]
    have hex := Standard.Holomorphic.exteriorMap_wedgeZeroOne A.transpose B.transpose
      (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
        (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) β
    have h1' : C87.exteriorMap A.transpose B.transpose
        (Standard.Holomorphic.wedgeZeroOne
          (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
            (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) β) =
        Standard.Holomorphic.wedgeZeroOne
          (C87.exteriorMap A.transpose B.transpose
            (FormFiber.ofCoeff fun _ L => ∑ m : Fin n, c m *
              (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)))
          (C87.exteriorMap A.transpose B.transpose β) := hex
    rw [h1']
  have h2 : C87.exteriorMap A.transpose B.transpose
      (FormFiber.ofCoeff (fun (_ : MultiIdx n 0) L => ∑ m : Fin n, c m *
        (if L = Standard.Holomorphic.multiIdxSingleton m then 1 else 0))) =
      FormFiber.ofCoeff (fun (_ : MultiIdx n 0) L => ∑ k : Fin n, (∑ m : Fin n, B k m * c m) *
        (if L = Standard.Holomorphic.multiIdxSingleton k then 1 else 0)) := by
    apply FormFiber.ext
    intro I0 L0
    change ∑ I' : MultiIdx n 0, ∑ J' : MultiIdx n 1,
        (∑ m : Fin n, c m * (if J' = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) *
          (A.transpose.submatrix I'.toTuple I0.toTuple).det *
          (B.transpose.submatrix J'.toTuple L0.toTuple).det =
        ∑ k : Fin n, (∑ m : Fin n, B k m * c m) *
          (if L0 = Standard.Holomorphic.multiIdxSingleton k then 1 else 0)
    rw [Fintype.sum_eq_single I0 (fun I' hI' => False.elim (hI' (multiIdx_zero_eq I' I0)))]
    have hdet0 : (A.transpose.submatrix I0.toTuple I0.toTuple).det = 1 := Matrix.det_isEmpty
    simp only [hdet0, mul_one]
    have hL0 : ∃ k₀ : Fin n, L0 = Standard.Holomorphic.multiIdxSingleton k₀ := by
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp L0.2
      refine ⟨k₀, MultiIdx.ext ?_⟩
      simpa [Standard.Holomorphic.multiIdxSingleton] using hk₀
    obtain ⟨k₀, rfl⟩ := hL0
    have hR : (∑ k : Fin n, (∑ m : Fin n, B k m * c m) *
        (if Standard.Holomorphic.multiIdxSingleton k₀ = Standard.Holomorphic.multiIdxSingleton k then (1 : ℂ) else 0)) =
        ∑ m : Fin n, B k₀ m * c m := by
      rw [Fintype.sum_eq_single k₀ (fun k hk => by
        split_ifs with h
        · exact absurd (multiIdxSingleton_inj h).symm hk
        · simp)]
      simp
    rw [hR]
    have hJ' : ∀ m : Fin n,
        (B.transpose.submatrix (Standard.Holomorphic.multiIdxSingleton m).toTuple
          (Standard.Holomorphic.multiIdxSingleton k₀).toTuple).det = B k₀ m := fun m => by
      rw [Matrix.det_unique]
      simp [Standard.Holomorphic.multiIdxSingleton_toTuple]
    have hL : (∑ J' : MultiIdx n 1,
        (∑ m : Fin n, c m * (if J' = Standard.Holomorphic.multiIdxSingleton m then 1 else 0)) *
          (B.transpose.submatrix J'.toTuple (Standard.Holomorphic.multiIdxSingleton k₀).toTuple).det) =
        ∑ m : Fin n, c m * B k₀ m := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n 1))) (t := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_eq_single (Standard.Holomorphic.multiIdxSingleton m) (fun J' hJ' => by
        simp [hJ'])]
      simp only [↓reduceIte, mul_one, hJ' m]
    rw [hL]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [← h2]
  exact h1

private theorem unitary_conj_inv {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hGU : IsUnit G) :
    (U.transpose * G * U.map conj)⁻¹ = U.transpose * G⁻¹ * U.map conj := by
  have hdet : IsUnit G.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hGt : IsUnit (U.transpose * G * U.map conj) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_conj_unitary hU]
    exact hdet
  have : Invertible (U.transpose * G * U.map conj) := hGt.invertible
  have : Invertible G := hGU.invertible
  apply Matrix.inv_eq_right_inv
  calc (U.transpose * G * U.map conj) * (U.transpose * G⁻¹ * U.map conj)
      = U.transpose * G * (U.map conj * U.transpose) * G⁻¹ * U.map conj := by
          simp only [Matrix.mul_assoc]
    _ = U.transpose * G * 1 * G⁻¹ * U.map conj := by
          rw [unitary_map_conj_mul_transpose hU]
    _ = U.transpose * (G * G⁻¹) * U.map conj := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U.transpose * 1 * U.map conj := by
          rw [Matrix.mul_nonsing_inv G hdet]
    _ = 1 := by
          rw [Matrix.mul_one, unitary_transpose_mul_map_conj hU]

private theorem metricSharp_unitary {n p q : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hGU : IsUnit G) (f : FormFiber n p q) :
    metricSharp (U.transpose * G * U.map conj) (C87.exteriorMap U (U.map conj) f) =
      C87.exteriorMap U (U.map conj) (metricSharp G f) := by
  unfold metricSharp
  rw [unitary_conj_inv hU hGU]
  have htr : (U.transpose * G⁻¹ * U.map conj).transpose = star U * (G⁻¹).transpose * U := by
    have h1 : (U.map conj).transpose = star U := by
      ext a b; simp
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1,
      Matrix.mul_assoc]
  rw [htr, C87.exteriorMap_comp, C87.exteriorMap_comp]
  have hA : U * (star U * (G⁻¹).transpose * U) = (G⁻¹).transpose * U := by
    calc U * (star U * (G⁻¹).transpose * U)
        = (U * star U) * ((G⁻¹).transpose * U) := by simp only [Matrix.mul_assoc]
      _ = (G⁻¹).transpose * U := by
          rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hB : U.map conj * (U.transpose * G⁻¹ * U.map conj) = G⁻¹ * U.map conj := by
    calc U.map conj * (U.transpose * G⁻¹ * U.map conj)
        = (U.map conj * U.transpose) * (G⁻¹ * U.map conj) := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * U.map conj := by
          rw [unitary_map_conj_mul_transpose hU, Matrix.one_mul]
  rw [hA, hB]

private theorem metricFlat_unitary {n p q : ℕ} (G U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (c : FormFiber n p q) :
    metricFlat (U.transpose * G * U.map conj) (C87.exteriorMap U (U.map conj) c) =
      C87.exteriorMap U (U.map conj) (metricFlat G c) := by
  unfold metricFlat
  have htr : (U.transpose * G * U.map conj).transpose = star U * G.transpose * U := by
    have h1 : (U.map conj).transpose = star U := by
      ext a b; simp
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1,
      Matrix.mul_assoc]
  rw [htr, C87.exteriorMap_comp, C87.exteriorMap_comp]
  have hA : U * (star U * G.transpose * U) = G.transpose * U := by
    calc U * (star U * G.transpose * U)
        = (U * star U) * (G.transpose * U) := by simp only [Matrix.mul_assoc]
      _ = G.transpose * U := by
          rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hB : U.map conj * (U.transpose * G * U.map conj) = G * U.map conj := by
    calc U.map conj * (U.transpose * G * U.map conj)
        = (U.map conj * U.transpose) * (G * U.map conj) := by simp only [Matrix.mul_assoc]
      _ = G * U.map conj := by
          rw [unitary_map_conj_mul_transpose hU, Matrix.one_mul]
  rw [hA, hB]

private theorem exteriorMap_zero' {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    C87.exteriorMap A B (0 : FormFiber n p q) = 0 :=
  (exteriorMapCLM A B).map_zero

private theorem smoothUpToBoundaryW9_coeff_lim {n p q : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 Ω O u)
    {w : Cn n} (hw : w ∈ O ∩ closure Ω) (I : MultiIdx n p) (J : MultiIdx n q) :
    ContinuousOn (PQForm.coeff u I J) (O ∩ closure Ω) ∧
      (∀ᶠ x in 𝓝[Ω] w, DifferentiableAt ℝ (PQForm.coeff u I J) x) ∧
      HasInteriorFDerivLimit Ω (PQForm.coeff u I J) w := by
  have h1 := hu 1
  obtain ⟨hcd, hcont, hD⟩ := h1
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hD 1 le_rfl le_rfl
  let L : FormFiber n p q →L[ℝ] ℂ :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ
  have hcoeff_eq : PQForm.coeff u I J = fun x => L (u x) := rfl
  refine ⟨L.continuous.comp_continuousOn hcont, ?_, ?_⟩
  · have hmem : O ∩ Ω ∈ 𝓝[Ω] w := by
      simpa [Set.inter_comm] using inter_mem_nhdsWithin Ω (hO.mem_nhds hw.1)
    filter_upwards [hmem] with x hx
    exact (L.hasFDerivAt.comp x
      ((hcd.differentiableOn (by simp) x hx).differentiableAt
        ((hO.inter hΩ).mem_nhds hx)).hasFDerivAt).differentiableAt
  · refine ⟨hw.2, L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 w)), ?_⟩
    have ht1 : Filter.Tendsto (fun x => L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 x)))
        (𝓝[O ∩ closure Ω] w)
        (𝓝 (L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 w)))) := by
      have hcontD : ContinuousOn (fun x => L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 x)))
          (O ∩ closure Ω) :=
        ((ContinuousLinearMap.compL ℝ (Cn n) (FormFiber n p q) ℂ L).continuous.comp
          (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q)).continuous).comp_continuousOn hD1_cont
      exact hcontD.continuousWithinAt hw
    have ht2 : Filter.Tendsto (fun x => L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 x)))
        (𝓝[Ω] w)
        (𝓝 (L.comp (continuousMultilinearCurryFin1 ℝ (Cn n) (FormFiber n p q) (D1 w)))) := by
      have hsub : 𝓝[Ω] w ≤ 𝓝[O ∩ closure Ω] w := by
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hO.mem_nhds hw.1))]
        exact nhdsWithin_mono w fun x hx => ⟨hx.1, subset_closure hx.2⟩
      exact ht1.mono_left hsub
    refine ht2.congr' ?_
    have hmem : O ∩ Ω ∈ 𝓝[Ω] w := by
      simpa [Set.inter_comm] using inter_mem_nhdsWithin Ω (hO.mem_nhds hw.1)
    filter_upwards [hmem] with x hx
    have hdiff_u : DifferentiableAt ℝ u x :=
      (hcd.differentiableOn (by simp) x hx).differentiableAt ((hO.inter hΩ).mem_nhds hx)
    have hfd_coeff : fderiv ℝ (PQForm.coeff u I J) x = L.comp (fderiv ℝ u x) :=
      (L.hasFDerivAt.comp x hdiff_u.hasFDerivAt).fderiv
    rw [hfd_coeff]
    congr 1
    ext v
    rw [continuousMultilinearCurryFin1_apply, hD1_eq x hx, iteratedFDeriv_one_apply]
    simp

private theorem diffLim_mul_of_lim {n : ℕ} {Ω O U' : Set (Cn n)}
    (hO : IsOpen O) (hU' : IsOpen U')
    {φ g : Cn n → ℂ} {z : Cn n} (hzU' : z ∈ U') (hzO : z ∈ O ∩ closure Ω)
    (hφ : ContDiffOn ℝ ∞ φ U')
    (hg_cont : ContinuousOn g (O ∩ closure Ω))
    (hg_diff : ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ g w)
    (hg_lim : HasInteriorFDerivLimit Ω g z) :
    (∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (fun x => φ x * g x) w) ∧
      HasInteriorFDerivLimit Ω (fun x => φ x * g x) z := by
  have hzcl : z ∈ closure Ω := hzO.2
  have hφ_diff : ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ φ w := by
    filter_upwards [nhdsWithin_le_nhds (hU'.mem_nhds hzU')] with w hw
    exact (hφ.differentiableOn (by simp) w hw).differentiableAt (hU'.mem_nhds hw)
  have hmul_diff : ∀ᶠ w in 𝓝[Ω] z, DifferentiableAt ℝ (fun x => φ x * g x) w := by
    filter_upwards [hφ_diff, hg_diff] with w hw1 hw2
    exact hw1.mul hw2
  have hφ_tend : Filter.Tendsto φ (𝓝[Ω] z) (𝓝 (φ z)) :=
    (hφ.continuousOn.continuousAt (hU'.mem_nhds hzU')).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_fderiv_tend : Filter.Tendsto (fderiv ℝ φ) (𝓝[Ω] z) (𝓝 (fderiv ℝ φ z)) :=
    ((hφ.continuousOn_fderiv_of_isOpen hU' (by simp)).continuousAt
      (hU'.mem_nhds hzU')).tendsto.mono_left nhdsWithin_le_nhds
  have hg_tend : Filter.Tendsto g (𝓝[Ω] z) (𝓝 (g z)) := by
    have hsub : 𝓝[Ω] z ≤ 𝓝[O ∩ closure Ω] z := by
      rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hO.mem_nhds hzO.1))]
      exact nhdsWithin_mono z fun x hx => ⟨hx.1, subset_closure hx.2⟩
    exact (hg_cont.continuousWithinAt hzO).mono_left hsub
  have hg_fderiv_tend : Filter.Tendsto (fderiv ℝ g) (𝓝[Ω] z) (𝓝 (fderivLim Ω g z)) := by
    simp only [fderivLim, hg_lim, ↓reduceDIte]
    exact hg_lim.2.choose_spec
  have hprod_tend : Filter.Tendsto (fderiv ℝ (fun x => φ x * g x))
      (𝓝[Ω] z) (𝓝 (φ z • fderivLim Ω g z + g z • fderiv ℝ φ z)) := by
    have hev : (fun w => φ w • fderiv ℝ g w + g w • fderiv ℝ φ w) =ᶠ[𝓝[Ω] z]
        fderiv ℝ (fun x => φ x * g x) := by
      filter_upwards [hφ_diff, hg_diff] with w hw1 hw2
      exact (hw1.hasFDerivAt.mul hw2.hasFDerivAt).fderiv.symm
    exact ((hφ_tend.smul hg_fderiv_tend).add (hg_tend.smul hφ_fderiv_tend)).congr' hev
  exact ⟨hmul_diff, ⟨hzcl, _, hprod_tend⟩⟩

private theorem contDiffOn_finset_prod {n : ℕ} {ι : Type*} {U : Set (Cn n)}
    (s : Finset ι) {f : ι → Cn n → ℂ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun w => ∏ i ∈ s, f i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h1.mul h2

private theorem contDiffOn_matrix_det {n m : ℕ} {U : Set (Cn n)}
    {M : Cn n → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j : Fin m, ContDiffOn ℝ ∞ (fun w => M w i j) U) :
    ContDiffOn ℝ ∞ (fun w => (M w).det) U := by
  have heq : (fun w => (M w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, M w (σ i) i := by
    funext w; simp [Matrix.det_apply']
  rw [heq]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun i _ => hM (σ i) i)

private noncomputable def extWeight {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (I I' : MultiIdx n p) (J J' : MultiIdx n q) : ℂ :=
  (A.submatrix I'.toTuple I.toTuple).det * (B.submatrix J'.toTuple J.toTuple).det

private noncomputable def tildeHWeight {n p q : ℕ} (S : Setting n)
    (I I' : MultiIdx n p) (J J' : MultiIdx n q) (w : Cn n) : ℂ :=
  (S.kappa w : ℂ) *
    (((S.G w)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
    ((S.G w)⁻¹.submatrix J'.toTuple J.toTuple).det

private theorem contDiffOn_tildeHWeight {n p q : ℕ} (S : Setting n)
    (I I' : MultiIdx n p) (J J' : MultiIdx n q) :
    ContDiffOn ℝ ∞ (tildeHWeight S I I' J J') S.Nhd := by
  have hkap : ContDiffOn ℝ ∞ (fun w => (S.kappa w : ℂ)) S.Nhd :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
  have hdet1 : ContDiffOn ℝ ∞
      (fun w => (((S.G w)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) S.Nhd :=
    contDiffOn_matrix_det fun a b => S.contDiffOn_inv_G (I.toTuple b) (I'.toTuple a)
  have hdet2 : ContDiffOn ℝ ∞
      (fun w => ((S.G w)⁻¹.submatrix J'.toTuple J.toTuple).det) S.Nhd :=
    contDiffOn_matrix_det fun a b => S.contDiffOn_inv_G (J'.toTuple a) (J.toTuple b)
  exact (hkap.mul hdet1).mul hdet2

private theorem tildeH_coeff_eq {n p q : ℕ} (S : Setting n) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (w : Cn n) :
    FormFiber.coeff ((S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I J =
      ∑ p' : MultiIdx n p × MultiIdx n q,
        tildeHWeight S I p'.1 J p'.2 w * PQForm.coeff u p'.1 p'.2 w := by
  simp only [FormFiber.coeff_smul, metricSharp, C87.exteriorMap, FormFiber.coeff_ofCoeff,
    Fintype.sum_prod_type, Finset.mul_sum, tildeHWeight, PQForm.coeff_apply]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  change (S.kappa w : ℂ) * (FormFiber.coeff (u w) I' J' * _ * _) =
    (S.kappa w : ℂ) * _ * _ * FormFiber.coeff (u w) I' J'
  ring

private theorem tildeH_contDiffOn {n p q : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO_sub : O ⊆ S.Nhd) {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) O := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I J
  have heq : PQForm.coeff (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I J =
      fun w => ∑ p' : MultiIdx n p × MultiIdx n q,
        tildeHWeight S I p'.1 J p'.2 w * PQForm.coeff u p'.1 p'.2 w := by
    funext w; exact tildeH_coeff_eq S u I J w
  rw [heq]
  exact ContDiffOn.sum fun p' _ =>
    ((contDiffOn_tildeHWeight S I p'.1 J p'.2).mono hO_sub).mul
      ((PQForm.contDiffOn_iff_coeff u O).mp hu p'.1 p'.2)

private theorem tildeH_coeff_lim {n p q : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {w : Cn n} (hw : w ∈ O ∩ closure S.Ω) (I : MultiIdx n p) (J : MultiIdx n q) :
    (∀ᶠ x in 𝓝[S.Ω] w, DifferentiableAt ℝ
        (PQForm.coeff (fun y => (S.kappa y : ℂ) • metricSharp (S.G y) (u y)) I J) x) ∧
      HasInteriorFDerivLimit S.Ω
        (PQForm.coeff (fun y => (S.kappa y : ℂ) • metricSharp (S.G y) (u y)) I J) w := by
  have heq : PQForm.coeff (fun y => (S.kappa y : ℂ) • metricSharp (S.G y) (u y)) I J =
      fun y => ∑ p' : MultiIdx n p × MultiIdx n q,
        (1 : ℂ) * (tildeHWeight S I p'.1 J p'.2 y * PQForm.coeff u p'.1 p'.2 y) := by
    funext y
    change FormFiber.coeff ((S.kappa y : ℂ) • metricSharp (S.G y) (u y)) I J = _
    rw [tildeH_coeff_eq S u I J y]
    simp only [one_mul]
  rw [heq]
  have hterm : ∀ p' : MultiIdx n p × MultiIdx n q,
      (∀ᶠ x in 𝓝[S.Ω] w, DifferentiableAt ℝ
        (fun y => tildeHWeight S I p'.1 J p'.2 y * PQForm.coeff u p'.1 p'.2 y) x) ∧
      HasInteriorFDerivLimit S.Ω
        (fun y => tildeHWeight S I p'.1 J p'.2 y * PQForm.coeff u p'.1 p'.2 y) w := by
    intro p'
    have hcu := smoothUpToBoundaryW9_coeff_lim S.isOpen_Ω hO hu hw p'.1 p'.2
    exact diffLim_mul_of_lim hO S.isOpen_Nhd (S.closure_sub_Nhd hw.2) hw
      (contDiffOn_tildeHWeight S I p'.1 J p'.2) hcu.1 hcu.2.1 hcu.2.2
  have hsum := fderivLim_sum_const_mul_of_lim S.Ω Finset.univ
    (fun _ : MultiIdx n p × MultiIdx n q => (1 : ℂ))
    (fun p' y => tildeHWeight S I p'.1 J p'.2 y * PQForm.coeff u p'.1 p'.2 y) w hw.2
    (fun p' _ => (hterm p').1) (fun p' _ => (hterm p').2)
  exact ⟨hsum.1, hsum.2.1⟩

private theorem dzLim_zero' {n : ℕ} (Ω : Set (Cn n)) (k : Fin n) (w : Cn n) :
    dzLim Ω k (fun _ : Cn n => (0 : ℂ)) w = 0 := by
  classical
  change dzOfFDeriv (fderivLim Ω (fun _ : Cn n => (0 : ℂ)) w) (Cn.e k) = 0
  by_cases h : HasInteriorFDerivLimit Ω (fun _ : Cn n => (0 : ℂ)) w
  · have htend : Filter.Tendsto (fderiv ℝ (fun _ : Cn n => (0 : ℂ)))
        (𝓝[Ω] w) (𝓝 (0 : Cn n →L[ℝ] ℂ)) := by
      have hev : fderiv ℝ (fun _ : Cn n => (0 : ℂ)) =ᶠ[𝓝[Ω] w] fun _ => (0 : Cn n →L[ℝ] ℂ) :=
        Filter.Eventually.of_forall fun _ => by simp
      exact tendsto_const_nhds.congr' hev.symm
    rw [fderivLim_eq_of_tendsto h.1 htend]
    simp [dzOfFDeriv]
  · rw [fderivLim]
    simp only [h, ↓reduceDIte]
    simp [dzOfFDeriv]

private theorem dzLim_const_mul_of_diff_lim {n : ℕ} (Ω : Set (Cn n)) (k : Fin n)
    (c : ℂ) (f : Cn n → ℂ) (w : Cn n) (hwcl : w ∈ closure Ω)
    (hdiff : ∀ᶠ x in 𝓝[Ω] w, DifferentiableAt ℝ f x)
    (hlim : HasInteriorFDerivLimit Ω f w) :
    dzLim Ω k (fun x => c * f x) w = c * dzLim Ω k f w := by
  have h := dzLim_sum_const_mul_of_lim Ω (Finset.univ : Finset Unit) (fun _ => c)
    (fun _ => f) k w hwcl (fun _ _ => hdiff) (fun _ _ => hlim)
  simpa using h

private theorem dbar_pullback_contDiffOn {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {O : Set (Cn n)} (hO : IsOpen O) {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O)
    {z : Cn n} (hz : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ O) :
    C87.exteriorMap U (U.map conj) (S.dbar u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) =
      ST.dbar (fun x => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp)))) z := by
  let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
  let v : PQForm n p q := fun x => C87.exteriorMap U (U.map conj) (u (T x))
  let dS : Fin n → FormFiber n p q := fun k =>
    FormFiber.ofCoeff fun I' K' => dzbar k (PQForm.coeff u I' K') (T z)
  have hO_T : IsOpen (T ⁻¹' O) := hO.preimage (contDiff_unitaryAffine S.z₀ hU).continuous
  have hv_cd : ContDiffOn ℝ ∞ v (T ⁻¹' O) :=
    (exteriorMapCLM U (U.map conj)).contDiff.comp_contDiffOn
      (hu.comp (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _))
  have hdS_eq : S.dbar u (T z) = dbarOfDir dS := by
    apply FormFiber.ext
    intro I J
    rw [dbarOfDir_coeff]
    change koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbarLim S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (T z) = _
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hck := dzbarLim_eq_of_contDiffOn S.isOpen_Ω hO
      (((PQForm.contDiffOn_iff_coeff u O).mp hu I (MultiIdx.erase J k.1 k.2)).of_le (by simp)) k.1 hz
    rw [hck]
    rfl
  have hST_eq : ST.dbar v z =
      dbarOfDir (fun m => ∑ k : Fin n, conj (U k m) • C87.exteriorMap U (U.map conj) (dS k)) := by
    apply FormFiber.ext
    intro I J
    rw [dbarOfDir_coeff]
    change koszulSign p * ∑ m ∈ J.1.attach, wedgeSign J.1 m.1 *
        dzbarLim ST.Ω m.1 (PQForm.coeff v I (MultiIdx.erase J m.1 m.2)) z = _
    refine congrArg _ (Finset.sum_congr rfl fun m _ => congrArg (wedgeSign J.1 m.1 * ·) ?_)
    have hv_dz := dzbarLim_eq_of_contDiffOn ST.isOpen_Ω hO_T
      (((PQForm.contDiffOn_iff_coeff v (T ⁻¹' O)).mp hv_cd I (MultiIdx.erase J m.1 m.2)).of_le (by simp)) m.1 hz
    rw [hv_dz]
    have hcoeff_v : PQForm.coeff v I (MultiIdx.erase J m.1 m.2) =
        fun x => ∑ p' : MultiIdx n p × MultiIdx n q,
          extWeight U (U.map conj) I p'.1 (MultiIdx.erase J m.1 m.2) p'.2 *
            PQForm.coeff u p'.1 p'.2 (T x) := by
      funext x
      change FormFiber.coeff (C87.exteriorMap U (U.map conj) (u (T x))) I (MultiIdx.erase J m.1 m.2) = _
      simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => ?_
      change FormFiber.coeff (u (T x)) I' K' * _ * _ = _ * _ * FormFiber.coeff (u (T x)) I' K'
      ring
    rw [hcoeff_v, dzbar_sum_const_mul Finset.univ _ _ m.1 z (fun p' _ =>
      ((PQForm.contDiffOn_iff_coeff u O).mp hu p'.1 p'.2 |>.comp
        (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _) |>.differentiableOn
        (by simp) z hz).differentiableAt (hO_T.mem_nhds hz))]
    have h_comp : ∀ p' : MultiIdx n p × MultiIdx n q,
        dzbar m.1 (fun y => PQForm.coeff u p'.1 p'.2 (T y)) z =
          ∑ k : Fin n, conj (U k m.1) * dzbar k (PQForm.coeff u p'.1 p'.2) (T z) := fun p' =>
      dzbar_comp_unitaryAffine S.z₀ hU m.1 _ z
    simp_rw [h_comp]
    rw [coeff_sum']
    have h_ext : ∀ k : Fin n,
        FormFiber.coeff (conj (U k m.1) • C87.exteriorMap U (U.map conj) (dS k))
          I (MultiIdx.erase J m.1 m.2) =
          ∑ p' : MultiIdx n p × MultiIdx n q,
            conj (U k m.1) * (extWeight U (U.map conj) I p'.1 (MultiIdx.erase J m.1 m.2) p'.2 *
              dzbar k (PQForm.coeff u p'.1 p'.2) (T z)) := by
      intro k
      rw [FormFiber.coeff_smul]
      simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, dS, Fintype.sum_prod_type, extWeight,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => by ring
    simp_rw [h_ext, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n p × MultiIdx n q)))
      (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p' _ => by ring
  rw [hdS_eq, hST_eq]
  simpa using exteriorMap_dbarOfDir U (U.map conj) dS

private theorem dbar_pullback_smoothUpToBoundaryW9 {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    {O : Set (Cn n)} (hO : IsOpen O) {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {z : Cn n} (hz : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ O ∩ closure S.Ω) :
    C87.exteriorMap U (U.map conj) (S.dbar u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) =
      ST.dbar (fun x => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp)))) z := by
  let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
  let v : PQForm n p q := fun x => C87.exteriorMap U (U.map conj) (u (T x))
  let dS : Fin n → FormFiber n p q := fun k =>
    FormFiber.ofCoeff fun I' K' => dzbarLim S.Ω k (PQForm.coeff u I' K') (T z)
  have hzcl_T : z ∈ closure ST.Ω := by
    rw [hΩ]
    let e := unitaryAffineHomeo S.z₀ U hU
    change z ∈ closure (e ⁻¹' S.Ω)
    rw [← e.preimage_closure S.Ω]
    exact hz.2
  have hdS_eq : S.dbar u (T z) = dbarOfDir dS := by
    apply FormFiber.ext
    intro I J
    rw [dbarOfDir_coeff]
    rfl
  have hST_eq : ST.dbar v z =
      dbarOfDir (fun m => ∑ k : Fin n, conj (U k m) • C87.exteriorMap U (U.map conj) (dS k)) := by
    apply FormFiber.ext
    intro I J
    rw [dbarOfDir_coeff]
    change koszulSign p * ∑ m ∈ J.1.attach, wedgeSign J.1 m.1 *
        dzbarLim ST.Ω m.1 (PQForm.coeff v I (MultiIdx.erase J m.1 m.2)) z = _
    refine congrArg _ (Finset.sum_congr rfl fun m _ => congrArg (wedgeSign J.1 m.1 * ·) ?_)
    have hcoeff_v : PQForm.coeff v I (MultiIdx.erase J m.1 m.2) =
        fun x => ∑ p' : MultiIdx n p × MultiIdx n q,
          extWeight U (U.map conj) I p'.1 (MultiIdx.erase J m.1 m.2) p'.2 *
            PQForm.coeff u p'.1 p'.2 (T x) := by
      funext x
      change FormFiber.coeff (C87.exteriorMap U (U.map conj) (u (T x))) I (MultiIdx.erase J m.1 m.2) = _
      simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => ?_
      change FormFiber.coeff (u (T x)) I' K' * _ * _ = _ * _ * FormFiber.coeff (u (T x)) I' K'
      ring
    have hdiff_uT : ∀ p' : MultiIdx n p × MultiIdx n q,
        ∀ᶠ x in 𝓝[ST.Ω] z, DifferentiableAt ℝ (fun y => PQForm.coeff u p'.1 p'.2 (T y)) x := by
      intro p'
      have hu_diff := (smoothUpToBoundaryW9_coeff_lim S.isOpen_Ω hO hu hz p'.1 p'.2).2.1
      have htend : Filter.Tendsto T (𝓝[ST.Ω] z) (𝓝[S.Ω] (T z)) := by
        rw [hΩ]
        exact (contDiff_unitaryAffine S.z₀ hU).continuous.continuousWithinAt.tendsto_nhdsWithin
          fun _ hx => hx
      filter_upwards [htend.eventually hu_diff] with x hx
      exact hx.comp x (hasFDerivAt_unitaryAffine S.z₀ hU x).differentiableAt
    have hlim_uT : ∀ p' : MultiIdx n p × MultiIdx n q,
        HasInteriorFDerivLimit ST.Ω (fun y => PQForm.coeff u p'.1 p'.2 (T y)) z := by
      intro p'
      rw [hΩ]
      exact (hasInteriorFDerivLimit_comp_unitaryAffine S.Ω S.z₀ hU _ z).mpr
        (smoothUpToBoundaryW9_coeff_lim S.isOpen_Ω hO hu hz p'.1 p'.2).2.2
    rw [hcoeff_v, dzbarLim_sum_const_mul_of_lim ST.Ω Finset.univ _ _ m.1 z hzcl_T
      (fun p' _ => hdiff_uT p') (fun p' _ => hlim_uT p')]
    have h_comp : ∀ p' : MultiIdx n p × MultiIdx n q,
        dzbarLim ST.Ω m.1 (fun y => PQForm.coeff u p'.1 p'.2 (T y)) z =
          ∑ k : Fin n, conj (U k m.1) * dzbarLim S.Ω k (PQForm.coeff u p'.1 p'.2) (T z) := by
      intro p'
      rw [hΩ]
      exact dzbarLim_comp_unitaryAffine S.Ω S.z₀ hU m.1 _ z
    simp_rw [h_comp]
    rw [coeff_sum']
    have h_ext : ∀ k : Fin n,
        FormFiber.coeff (conj (U k m.1) • C87.exteriorMap U (U.map conj) (dS k))
          I (MultiIdx.erase J m.1 m.2) =
          ∑ p' : MultiIdx n p × MultiIdx n q,
            conj (U k m.1) * (extWeight U (U.map conj) I p'.1 (MultiIdx.erase J m.1 m.2) p'.2 *
              dzbarLim S.Ω k (PQForm.coeff u p'.1 p'.2) (T z)) := by
      intro k
      rw [FormFiber.coeff_smul]
      simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, dS, Fintype.sum_prod_type, extWeight,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => by ring
    simp_rw [h_ext, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n p × MultiIdx n q)))
      (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p' _ => by ring
  rw [hdS_eq, hST_eq]
  simpa using exteriorMap_dbarOfDir U (U.map conj) dS

private theorem exteriorMap_smul' {n p q : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f : FormFiber n p q) :
    C87.exteriorMap A B (c • f) = c • C87.exteriorMap A B f := by
  apply FormFiber.ext; intro I J
  simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem dzLim_congr_open {n : ℕ} (Ω : Set (Cn n)) (k : Fin n)
    {U : Set (Cn n)} (hU : IsOpen U) {f g : Cn n → ℂ} (heq : Set.EqOn f g U)
    {z : Cn n} (hz : z ∈ U) :
    dzLim Ω k f z = dzLim Ω k g z := by
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) heq
  change dzOfFDeriv (fderivLim Ω f z) (Cn.e k) = dzOfFDeriv (fderivLim Ω g z) (Cn.e k)
  rw [fderivLim_congr_of_eventuallyEq_nhds Ω hev]

private theorem tildeH_eqOn_Nhd {n p r : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p (r + 1)) :
    let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
    let tildeH_S : PQForm n p (r + 1) :=
      fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    let tildeH_T : PQForm n p (r + 1) :=
      fun x => (ST.kappa x : ℂ) • metricSharp (ST.G x) (C87.exteriorMap U (U.map conj) (u (T x)))
    ∀ x : Cn n, T x ∈ S.Nhd →
      tildeH_T x = C87.exteriorMap U (U.map conj) (tildeH_S (T x)) := by
  intro T tildeH_S tildeH_T x hx
  have hkap := kappa_unitary_eq S ST S.z₀ U hU hG x
  have hGU : IsUnit (S.G (T x)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact S.isUnit_det_G hx
  simp only [tildeH_T, tildeH_S, T] at *
  rw [hkap, hG, metricSharp_unitary hU hGU, exteriorMap_smul']

private theorem vartheta_succ_of_formulas {n p r : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p (r + 1)) (z : Cn n) (_ : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ S.Nhd)
    (h1 : ∀ I' k K', dzLim S.Ω k
        (PQForm.prependBar (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I' k K')
        (S.z₀ + Cn.mk (U.mulVec z.ofLp)) =
      FormFiber.prependBar
        (FormFiber.ofCoeff fun I0 J0 =>
          dzLim S.Ω k (PQForm.coeff (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I0 J0)
            (S.z₀ + Cn.mk (U.mulVec z.ofLp))) I' k K')
    (h2 : ∀ I m K, dzLim ST.Ω m
        (PQForm.prependBar (fun x => (ST.kappa x : ℂ) • metricSharp (ST.G x)
          (C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp))))) I m K) z =
      ∑ k : Fin n, U k m * FormFiber.prependBar
        (C87.exteriorMap U (U.map conj) (FormFiber.ofCoeff fun I0 J0 =>
          dzLim S.Ω k (PQForm.coeff (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I0 J0)
            (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) I m K) :
    C87.exteriorMap U (U.map conj) (S.vartheta u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) =
      ST.vartheta (fun x => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp)))) z := by
  let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
  let tildeH_S : PQForm n p (r + 1) :=
    fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
  let F : Fin n → FormFiber n p (r + 1) := fun k =>
    FormFiber.ofCoeff fun I0 J0 => dzLim S.Ω k (PQForm.coeff tildeH_S I0 J0) (T z)
  let cS : FormFiber n p r := FormFiber.ofCoeff fun I' K' =>
    -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH_S I' k K') (T z)
  let cT : FormFiber n p r := FormFiber.ofCoeff fun I K =>
    -koszulSign p * ∑ m : Fin n, dzLim ST.Ω m (PQForm.prependBar
      (fun x => (ST.kappa x : ℂ) • metricSharp (ST.G x)
        (C87.exteriorMap U (U.map conj) (u (T x)))) I m K) z
  have hc_eq : cT = C87.exteriorMap U (U.map conj) cS := by
    apply FormFiber.ext
    intro I K
    simp only [cT, FormFiber.coeff_ofCoeff, T]
    simp_rw [h2 I _ K]
    have hswap : (∑ m : Fin n, ∑ k : Fin n,
          U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj) (F k)) I m K) =
        ∑ k : Fin n, FormFiber.coeff
          (contractionDir (fun m => U k m) (C87.exteriorMap U (U.map conj) (F k))) I K := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rfl
    change -koszulSign p * ∑ m : Fin n, ∑ k : Fin n,
        U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj) (F k)) I m K =
      FormFiber.coeff (C87.exteriorMap U (U.map conj) cS) I K
    rw [hswap]
    have hcon : ∀ k : Fin n,
        contractionDir (fun m => U k m) (C87.exteriorMap U (U.map conj) (F k)) =
          C87.exteriorMap U (U.map conj)
            (contractionDir (fun l => ∑ m : Fin n, (U.map conj) l m * U k m) (F k)) :=
      fun k => contractionDir_exteriorMap U (U.map conj) (fun m => U k m) (F k)
    simp_rw [hcon]
    have hid : ∀ k l : Fin n, (∑ m : Fin n, (U.map conj) l m * U k m) = if l = k then 1 else 0 := by
      intro k l
      have hmul := congrFun (congrFun (unitary_map_conj_mul_transpose hU) l) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    have hct : ∀ k : Fin n,
        contractionDir (fun l => ∑ m : Fin n, (U.map conj) l m * U k m) (F k) =
          FormFiber.ofCoeff fun I' K' => dzLim S.Ω k (PQForm.prependBar tildeH_S I' k K') (T z) := by
      intro k
      apply FormFiber.ext
      intro I' K'
      simp only [contractionDir, FormFiber.coeff_ofCoeff, hid k]
      rw [Fintype.sum_eq_single k (fun l hl => by simp [hl])]
      simp only [↓reduceIte, one_mul]
      exact (h1 I' k K').symm
    simp_rw [hct]
    rw [← coeff_sum', ← exteriorMap_sum']
    have hcS_eq : cS = (-koszulSign p) •
        ∑ k : Fin n, FormFiber.ofCoeff fun I' K' =>
          dzLim S.Ω k (PQForm.prependBar tildeH_S I' k K') (T z) := by
      apply FormFiber.ext
      intro I' K'
      rw [FormFiber.coeff_smul, coeff_sum']
      simp [cS]
    rw [hcS_eq, exteriorMap_smul', FormFiber.coeff_smul]
  have hkap : ST.kappa z = S.kappa (T z) := kappa_unitary_eq S ST S.z₀ U hU hG z
  change C87.exteriorMap U (U.map conj) (((S.kappa (T z))⁻¹ : ℂ) • metricFlat (S.G (T z)) cS) =
    ((ST.kappa z)⁻¹ : ℂ) • metricFlat (ST.G z) cT
  rw [hc_eq, hkap, hG, metricFlat_unitary _ U hU, exteriorMap_smul']

private theorem vartheta_pullback_contDiffOn {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_Nhd : O ⊆ S.Nhd)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O)
    {z : Cn n} (hz : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ O) :
    C87.exteriorMap U (U.map conj) (S.vartheta u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) =
      ST.vartheta (fun x => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp)))) z := by
  let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
  cases q with
  | zero =>
    simp only [Setting.vartheta_zero_deg, Pi.zero_apply, exteriorMap_zero']
  | succ r =>
    let tildeH_S : PQForm n p (r + 1) :=
      fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    let tildeH_T : PQForm n p (r + 1) :=
      fun x => (ST.kappa x : ℂ) • metricSharp (ST.G x)
        (C87.exteriorMap U (U.map conj) (u (T x)))
    have hO_T : IsOpen (T ⁻¹' O) := hO.preimage (contDiff_unitaryAffine S.z₀ hU).continuous
    have hT_cd : ContDiffOn ℝ ∞ tildeH_S O := tildeH_contDiffOn S hO_Nhd hu
    have heqOn : Set.EqOn tildeH_T (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x)))
        (T ⁻¹' O) := fun x hx => tildeH_eqOn_Nhd S ST U hU hG u x (hO_Nhd hx)
    refine vartheta_succ_of_formulas S ST U hU hG u z (hO_Nhd hz) ?_ ?_
    · intro I' k K'
      by_cases hk : k ∈ K'.1
      · have h0 : PQForm.prependBar tildeH_S I' k K' = fun _ => 0 := by
          funext w; exact prependBar_succ_of_mem _ _ hk
        rw [h0, dzLim_zero']
        exact (prependBar_succ_of_mem _ _ hk).symm
      · have heq : PQForm.prependBar tildeH_S I' k K' =
            fun w => wedgeSign K'.1 k * PQForm.coeff tildeH_S I' (MultiIdx.insert k K' hk) w := by
          funext w; exact prependBar_succ_of_notMem _ _ hk
        rw [heq]
        have hcd1 : ContDiffOn ℝ ∞ (PQForm.coeff tildeH_S I' (MultiIdx.insert k K' hk)) O :=
          (PQForm.contDiffOn_iff_coeff tildeH_S O).mp hT_cd I' (MultiIdx.insert k K' hk)
        rw [dzLim_eq_of_contDiffOn S.isOpen_Ω hO ((contDiffOn_const.mul hcd1).of_le (by simp)) k hz,
          dz_const_mul (wedgeSign K'.1 k) (PQForm.coeff tildeH_S I' (MultiIdx.insert k K' hk)) k
            (T z) ((hcd1.differentiableOn (by simp) (T z) hz).differentiableAt (hO.mem_nhds hz)),
          ← dzLim_eq_of_contDiffOn S.isOpen_Ω hO (hcd1.of_le (by simp)) k hz]
        symm
        rw [prependBar_succ_of_notMem _ I' hk, FormFiber.coeff_ofCoeff]
    · intro I m K
      have hcongr : dzLim ST.Ω m (PQForm.prependBar (fun x => (ST.kappa x : ℂ) •
            metricSharp (ST.G x) (C87.exteriorMap U (U.map conj) (u (T x)))) I m K) z =
          dzLim ST.Ω m (PQForm.prependBar (fun x =>
            C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K) z :=
        dzLim_congr_open ST.Ω m hO_T (fun x hx => by
          change (tildeH_T x).prependBar I m K =
            (C87.exteriorMap U (U.map conj) (tildeH_S (T x))).prependBar I m K
          rw [heqOn hx]) hz
      change dzLim ST.Ω m (PQForm.prependBar (fun x => (ST.kappa x : ℂ) •
            metricSharp (ST.G x) (C87.exteriorMap U (U.map conj) (u (T x)))) I m K) z = _
      rw [hcongr]
      by_cases hm : m ∈ K.1
      · have h0 : PQForm.prependBar (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K =
            fun _ => 0 := by
          funext x; exact prependBar_succ_of_mem _ _ hm
        rw [h0, dzLim_zero']
        exact (Finset.sum_eq_zero fun k _ => by
          rw [prependBar_succ_of_mem _ I hm, mul_zero]).symm
      · have hpre : PQForm.prependBar
            (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K =
            fun x => ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
              (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                PQForm.coeff tildeH_S p'.1 p'.2 (T x) := by
          funext x
          rw [PQForm.prependBar, prependBar_succ_of_notMem _ _ hm]
          change wedgeSign K.1 m * FormFiber.coeff
              (C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I (MultiIdx.insert m K hm) = _
          simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
          change _ * (FormFiber.coeff (tildeH_S (T x)) I' J' * _ * _) =
            _ * _ * FormFiber.coeff (tildeH_S (T x)) I' J'
          ring
        have hT_pb_cd : ContDiffOn ℝ ∞
            (PQForm.prependBar (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K)
            (T ⁻¹' O) := by
          rw [hpre]
          exact ContDiffOn.sum fun p' _ => contDiffOn_const.mul
            (((PQForm.contDiffOn_iff_coeff tildeH_S O).mp hT_cd p'.1 p'.2).comp
              (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _))
        rw [dzLim_eq_of_contDiffOn ST.isOpen_Ω hO_T (hT_pb_cd.of_le (by simp)) m hz]
        rw [hpre, dz_sum_const_mul Finset.univ _ _ m z (fun p' _ =>
          (((PQForm.contDiffOn_iff_coeff tildeH_S O).mp hT_cd p'.1 p'.2).comp
            (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _) |>.differentiableOn
            (by simp) z hz).differentiableAt (hO_T.mem_nhds hz))]
        have h_comp : ∀ p' : MultiIdx n p × MultiIdx n (r + 1),
            dz m (fun y => PQForm.coeff tildeH_S p'.1 p'.2 (T y)) z =
              ∑ k : Fin n, U k m * dz k (PQForm.coeff tildeH_S p'.1 p'.2) (T z) := fun p' =>
          dz_comp_unitaryAffine S.z₀ hU m _ z
        simp_rw [h_comp]
        have hdz_eq : ∀ p' : MultiIdx n p × MultiIdx n (r + 1), ∀ k : Fin n,
            dz k (PQForm.coeff tildeH_S p'.1 p'.2) (T z) =
              dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z) := fun p' k =>
          (dzLim_eq_of_contDiffOn S.isOpen_Ω hO
            (((PQForm.contDiffOn_iff_coeff tildeH_S O).mp hT_cd p'.1 p'.2).of_le (by simp)) k hz).symm
        simp_rw [hdz_eq]
        have h_rhs : ∀ k : Fin n,
            U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj) (FormFiber.ofCoeff fun I0 J0 =>
              dzLim S.Ω k (PQForm.coeff tildeH_S I0 J0) (T z))) I m K =
              ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
                (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                  (U k m * dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z)) := by
          intro k
          rw [prependBar_succ_of_notMem _ I hm]
          change U k m * (wedgeSign K.1 m * FormFiber.coeff
              (C87.exteriorMap U (U.map conj) _) I (MultiIdx.insert m K hm)) = _
          simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
        have h_rhs_sum : (∑ k : Fin n, U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj)
              (FormFiber.ofCoeff fun I0 J0 =>
                dzLim S.Ω k (PQForm.coeff (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I0 J0)
                  (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) I m K) =
            ∑ k : Fin n, ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
              (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                (U k m * dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z)) :=
          Finset.sum_congr rfl fun k _ => h_rhs k
        rw [h_rhs_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n p × MultiIdx n (r + 1))))
          (t := (Finset.univ : Finset (Fin n)))]

private theorem vartheta_pullback_smoothUpToBoundaryW9 {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {O : Set (Cn n)} (hO : IsOpen O) {u : PQForm n p q} (hu : SmoothUpToBoundaryW9 S.Ω O u)
    {z : Cn n} (hz : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ O ∩ closure S.Ω) :
    C87.exteriorMap U (U.map conj) (S.vartheta u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) =
      ST.vartheta (fun x => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec x.ofLp)))) z := by
  let T (x : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec x.ofLp)
  cases q with
  | zero =>
    simp only [Setting.vartheta_zero_deg, Pi.zero_apply, exteriorMap_zero']
  | succ r =>
    let tildeH_S : PQForm n p (r + 1) :=
      fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    let tildeH_T : PQForm n p (r + 1) :=
      fun x => (ST.kappa x : ℂ) • metricSharp (ST.G x)
        (C87.exteriorMap U (U.map conj) (u (T x)))
    have hzcl_T : z ∈ closure ST.Ω := by
      rw [hΩ]
      let e := unitaryAffineHomeo S.z₀ U hU
      change z ∈ closure (e ⁻¹' S.Ω)
      rw [← e.preimage_closure S.Ω]
      exact hz.2
    have hzNhd : T z ∈ S.Nhd := S.closure_sub_Nhd hz.2
    have hO_Nhd_T : IsOpen (T ⁻¹' S.Nhd) :=
      S.isOpen_Nhd.preimage (contDiff_unitaryAffine S.z₀ hU).continuous
    have heqOn : Set.EqOn tildeH_T (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x)))
        (T ⁻¹' S.Nhd) := fun x hx => tildeH_eqOn_Nhd S ST U hU hG u x hx
    refine vartheta_succ_of_formulas S ST U hU hG u z hzNhd ?_ ?_
    · intro I' k K'
      by_cases hk : k ∈ K'.1
      · have h0 : PQForm.prependBar tildeH_S I' k K' = fun _ => 0 := by
          funext w; exact prependBar_succ_of_mem _ _ hk
        rw [h0, dzLim_zero']
        exact (prependBar_succ_of_mem _ _ hk).symm
      · have heq : PQForm.prependBar tildeH_S I' k K' =
            fun w => wedgeSign K'.1 k * PQForm.coeff tildeH_S I' (MultiIdx.insert k K' hk) w := by
          funext w; exact prependBar_succ_of_notMem _ _ hk
        rw [heq]
        have hlim := tildeH_coeff_lim S hO hu hz I' (MultiIdx.insert k K' hk)
        rw [dzLim_const_mul_of_diff_lim S.Ω k (wedgeSign K'.1 k) _ (T z) hz.2 hlim.1 hlim.2]
        symm
        rw [prependBar_succ_of_notMem _ I' hk, FormFiber.coeff_ofCoeff]
    · intro I m K
      have hcongr : dzLim ST.Ω m (PQForm.prependBar (fun x => (ST.kappa x : ℂ) •
            metricSharp (ST.G x) (C87.exteriorMap U (U.map conj) (u (T x)))) I m K) z =
          dzLim ST.Ω m (PQForm.prependBar (fun x =>
            C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K) z :=
        dzLim_congr_open ST.Ω m hO_Nhd_T (fun x hx => by
          change (tildeH_T x).prependBar I m K =
            (C87.exteriorMap U (U.map conj) (tildeH_S (T x))).prependBar I m K
          rw [heqOn hx]) hzNhd
      change dzLim ST.Ω m (PQForm.prependBar (fun x => (ST.kappa x : ℂ) •
            metricSharp (ST.G x) (C87.exteriorMap U (U.map conj) (u (T x)))) I m K) z = _
      rw [hcongr]
      by_cases hm : m ∈ K.1
      · have h0 : PQForm.prependBar (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K =
            fun _ => 0 := by
          funext x; exact prependBar_succ_of_mem _ _ hm
        rw [h0, dzLim_zero']
        exact (Finset.sum_eq_zero fun k _ => by
          rw [prependBar_succ_of_mem _ I hm, mul_zero]).symm
      · have hpre : PQForm.prependBar
            (fun x => C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I m K =
            fun x => ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
              (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                PQForm.coeff tildeH_S p'.1 p'.2 (T x) := by
          funext x
          rw [PQForm.prependBar, prependBar_succ_of_notMem _ _ hm]
          change wedgeSign K.1 m * FormFiber.coeff
              (C87.exteriorMap U (U.map conj) (tildeH_S (T x))) I (MultiIdx.insert m K hm) = _
          simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
          change _ * (FormFiber.coeff (tildeH_S (T x)) I' J' * _ * _) =
            _ * _ * FormFiber.coeff (tildeH_S (T x)) I' J'
          ring
        have hdiff_tT : ∀ p' : MultiIdx n p × MultiIdx n (r + 1),
            ∀ᶠ x in 𝓝[ST.Ω] z, DifferentiableAt ℝ (fun y => PQForm.coeff tildeH_S p'.1 p'.2 (T y)) x := by
          intro p'
          have ht_diff := (tildeH_coeff_lim S hO hu hz p'.1 p'.2).1
          have htend : Filter.Tendsto T (𝓝[ST.Ω] z) (𝓝[S.Ω] (T z)) := by
            rw [hΩ]
            exact (contDiff_unitaryAffine S.z₀ hU).continuous.continuousWithinAt.tendsto_nhdsWithin
              fun _ hx => hx
          filter_upwards [htend.eventually ht_diff] with x hx
          exact hx.comp x (hasFDerivAt_unitaryAffine S.z₀ hU x).differentiableAt
        have hlim_tT : ∀ p' : MultiIdx n p × MultiIdx n (r + 1),
            HasInteriorFDerivLimit ST.Ω (fun y => PQForm.coeff tildeH_S p'.1 p'.2 (T y)) z := by
          intro p'
          rw [hΩ]
          exact (hasInteriorFDerivLimit_comp_unitaryAffine S.Ω S.z₀ hU _ z).mpr
            (tildeH_coeff_lim S hO hu hz p'.1 p'.2).2
        rw [hpre, dzLim_sum_const_mul_of_lim ST.Ω Finset.univ _ _ m z hzcl_T
          (fun p' _ => hdiff_tT p') (fun p' _ => hlim_tT p')]
        have h_comp : ∀ p' : MultiIdx n p × MultiIdx n (r + 1),
            dzLim ST.Ω m (fun y => PQForm.coeff tildeH_S p'.1 p'.2 (T y)) z =
              ∑ k : Fin n, U k m * dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z) := by
          intro p'
          rw [hΩ]
          exact dzLim_comp_unitaryAffine S.Ω S.z₀ hU m _ z
        simp_rw [h_comp]
        have h_rhs : ∀ k : Fin n,
            U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj) (FormFiber.ofCoeff fun I0 J0 =>
              dzLim S.Ω k (PQForm.coeff tildeH_S I0 J0) (T z))) I m K =
              ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
                (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                  (U k m * dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z)) := by
          intro k
          rw [prependBar_succ_of_notMem _ I hm]
          change U k m * (wedgeSign K.1 m * FormFiber.coeff
              (C87.exteriorMap U (U.map conj) _) I (MultiIdx.insert m K hm)) = _
          simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, Fintype.sum_prod_type, extWeight,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
        have h_rhs_sum : (∑ k : Fin n, U k m * FormFiber.prependBar (C87.exteriorMap U (U.map conj)
              (FormFiber.ofCoeff fun I0 J0 =>
                dzLim S.Ω k (PQForm.coeff (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)) I0 J0)
                  (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) I m K) =
            ∑ k : Fin n, ∑ p' : MultiIdx n p × MultiIdx n (r + 1),
              (wedgeSign K.1 m * extWeight U (U.map conj) I p'.1 (MultiIdx.insert m K hm) p'.2) *
                (U k m * dzLim S.Ω k (PQForm.coeff tildeH_S p'.1 p'.2) (T z)) :=
          Finset.sum_congr rfl fun k _ => h_rhs k
        rw [h_rhs_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n p × MultiIdx n (r + 1))))
          (t := (Finset.univ : Finset (Fin n)))]

/-! ### 4. Weak `∂̄` and `∂̄*_g` domain invariance -/

private theorem kappa_pos_lower_bound {n : ℕ} (S : Setting n)
    (hΩ : (closure S.Ω).Nonempty) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ z ∈ closure S.Ω, κ₀ ≤ S.kappa z := by
  obtain ⟨z_min, hz_min, hmin⟩ :=
    S.isCompact_closure.exists_isMinOn hΩ S.continuousOn_kappa_closure
  exact ⟨S.kappa z_min, S.kappa_pos (S.closure_sub_Nhd hz_min), fun z hz => hmin hz⟩

private theorem fiberNormSq_continuousOn_Nhd {n p q : ℕ} (S : Setting n) :
    ContinuousOn (fun x : Cn n × FormFiber n p q => S.fiberNormSq x.1 x.2)
      (S.Nhd ×ˢ Set.univ) := by
  have hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun x : Cn n × FormFiber n p q => S.G x.1 j k)
      (S.Nhd ×ˢ Set.univ) := fun j k =>
    (S.smooth_G j k).comp contDiff_fst.contDiffOn fun x hx => hx.1
  have hcd := Standard.Algebra.contDiffOn_exteriorNormSq hG
    (fun x hx => S.posDef_G x.1 hx.1) contDiff_snd.contDiffOn
  exact hcd.continuousOn

private theorem fiberNormSq_lower_bound {n p q : ℕ} (S : Setting n)
    (hΩ : (closure S.Ω).Nonempty) (hne : Nonempty (MultiIdx n p × MultiIdx n q)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
      c₀ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f := by
  let S₁ : Set (FormFiber n p q) := Metric.sphere 0 1
  obtain ⟨z_ex, hz_ex⟩ := hΩ
  obtain ⟨ij_ex⟩ := hne
  let f_ex : FormFiber n p q := EuclideanSpace.single ij_ex (1 : ℂ)
  have hf_ex_norm : ‖f_ex‖ = 1 := by
    have hsq : ∑ ij : FormIdx n p q, ‖f_ex.ofLp ij‖ ^ 2 = 1 := by
      rw [Fintype.sum_eq_single ij_ex (fun j hj => by
        simp [f_ex, hj])]
      simp [f_ex]
    rw [EuclideanSpace.norm_eq]
    change √(∑ ij : FormIdx n p q, ‖f_ex.ofLp ij‖ ^ 2) = 1
    rw [hsq, Real.sqrt_one]
  have hf_ex_mem : f_ex ∈ S₁ := mem_sphere_zero_iff_norm.mpr hf_ex_norm
  have hprod_cpt : IsCompact (closure S.Ω ×ˢ S₁) :=
    S.isCompact_closure.prod (isCompact_sphere 0 1)
  have hprod_ne : (closure S.Ω ×ˢ S₁).Nonempty := ⟨(z_ex, f_ex), hz_ex, hf_ex_mem⟩
  let obj : Cn n × FormFiber n p q → ℝ := fun x => S.fiberNormSq x.1 x.2
  have hprod_cont : ContinuousOn obj (closure S.Ω ×ˢ S₁) :=
    (fiberNormSq_continuousOn_Nhd S).mono (Set.prod_mono S.closure_sub_Nhd (Set.subset_univ _))
  obtain ⟨⟨z_m, f_m⟩, hmem, hmin⟩ := hprod_cpt.exists_isMinOn hprod_ne hprod_cont
  have hf_m_norm : ‖f_m‖ = 1 := mem_sphere_zero_iff_norm.mp hmem.2
  have hf_m_ne : f_m ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hf_m_norm
    norm_num at hf_m_norm
  have hc₀_pos : 0 < obj (z_m, f_m) :=
    Standard.Algebra.exteriorNormSq_pos (S.posDef_G z_m (S.closure_sub_Nhd hmem.1)) hf_m_ne
  refine ⟨obj (z_m, f_m), hc₀_pos, fun z hz f => ?_⟩
  by_cases hf : f = 0
  · subst hf
    simp [Setting.fiberNormSq, C87.fiberMetricNormSq, C87.fiberMetricInner]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let g : FormFiber n p q := (‖f‖⁻¹ : ℂ) • f
    have hg_norm : ‖g‖ = 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ hfn.ne']
    have hg_mem : (z, g) ∈ closure S.Ω ×ˢ S₁ := ⟨hz, mem_sphere_zero_iff_norm.mpr hg_norm⟩
    have hge : obj (z_m, f_m) ≤ obj (z, g) := hmin hg_mem
    dsimp only [obj] at hge ⊢
    have hscale : S.fiberNormSq z g = (‖f‖ ^ 2)⁻¹ * S.fiberNormSq z f := by
      simp only [Setting.fiberNormSq, g]
      change (Standard.Algebra.exteriorInner (S.G z) ((‖f‖⁻¹ : ℂ) • f) ((‖f‖⁻¹ : ℂ) • f)).re = _
      rw [Standard.Algebra.exteriorInner_smul_left, Standard.Algebra.exteriorInner_smul_right]
      have hcc : ((‖f‖⁻¹ : ℂ) * conj (‖f‖⁻¹ : ℂ)) = (((‖f‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul]
        norm_cast
        ring
      rw [← mul_assoc, hcc]
      change ((((‖f‖ ^ 2)⁻¹ : ℝ) : ℂ) * Standard.Algebra.exteriorInner (S.G z) f f).re = _
      rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul]
      rfl
    rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos hfn), mul_comm (‖f‖ ^ 2)] at hge
    exact hge

private theorem volume_restrict_le_dVg {n : ℕ} (S : Setting n) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ MeasureTheory.volume.restrict S.Ω ≤ C • (S.dVg.restrict S.Ω) := by
  by_cases hΩ : S.Ω.Nonempty
  · have hcl_ne : (closure S.Ω).Nonempty := ⟨hΩ.some, subset_closure hΩ.some_mem⟩
    obtain ⟨κ₀, hκ₀, hκ⟩ := kappa_pos_lower_bound S hcl_ne
    refine ⟨(ENNReal.ofReal κ₀)⁻¹, ENNReal.inv_ne_top.mpr (by positivity),
      MeasureTheory.Measure.le_iff.mpr fun s hs => ?_⟩
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply hs, MeasureTheory.Measure.restrict_apply hs]
    simp only [Setting.dVg]
    rw [MeasureTheory.withDensity_apply _ (hs.inter S.isOpen_Ω.measurableSet)]
    have hκ_le : ∀ z ∈ s ∩ S.Ω, ENNReal.ofReal κ₀ ≤ ENNReal.ofReal (S.kappa z) :=
      fun z hz => ENNReal.ofReal_le_ofReal (hκ z (subset_closure hz.2))
    have hint_le : ENNReal.ofReal κ₀ * MeasureTheory.volume (s ∩ S.Ω) ≤
        ∫⁻ z in s ∩ S.Ω, ENNReal.ofReal (S.kappa z) ∂MeasureTheory.volume := by
      rw [← MeasureTheory.setLIntegral_const (s ∩ S.Ω) (ENNReal.ofReal κ₀)]
      exact MeasureTheory.setLIntegral_mono' (hs.inter S.isOpen_Ω.measurableSet) hκ_le
    have hm := mul_le_mul_right hint_le (ENNReal.ofReal κ₀)⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul] at hm
    exact hm
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ
    refine ⟨0, by simp, ?_⟩
    rw [hΩ, MeasureTheory.Measure.restrict_empty, zero_smul]

private theorem memL2Form_coeff_mul_integrable {n p q : ℕ} (S : Setting n)
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q)
    {ψ : Cn n → ℂ} (hψ_cont : Continuous ψ) (hψ_bdd : ∃ M : ℝ, ∀ z, ‖ψ z‖ ≤ M) :
    MeasureTheory.IntegrableOn (fun z => PQForm.coeff u I J z * ψ z) S.Ω MeasureTheory.volume := by
  by_cases hΩ : S.Ω.Nonempty
  · obtain ⟨C, hC_top, hle⟩ := volume_restrict_le_dVg S
    have hac : MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.volume.restrict S.Ω) (S.dVg.restrict S.Ω) :=
      MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 => by
        have h1 := MeasureTheory.Measure.le_iff.mp hle s hs
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, h0, mul_zero] at h1
        exact nonpos_iff_eq_zero.mp h1
    have haesm_u : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) :=
      hu.1.mono_ac hac
    have haesm_prod : MeasureTheory.AEStronglyMeasurable (fun z => PQForm.coeff u I J z * ψ z)
        (MeasureTheory.volume.restrict S.Ω) := by
      have hproj : Continuous fun f : FormFiber n p q => FormFiber.coeff f I J :=
        PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)
      exact (hproj.comp_aestronglyMeasurable haesm_u).mul hψ_cont.aestronglyMeasurable
    have hcl_ne : (closure S.Ω).Nonempty := ⟨hΩ.some, subset_closure hΩ.some_mem⟩
    obtain ⟨c₀, hc₀_pos, hlower⟩ := fiberNormSq_lower_bound S hcl_ne ⟨(I, J)⟩
    obtain ⟨M₀, hM₀⟩ := hψ_bdd
    let M : ℝ := max M₀ 0
    have hM : 0 ≤ M := le_max_right _ _
    have hM_bdd : ∀ z, ‖ψ z‖ ≤ M := fun z => (hM₀ z).trans (le_max_left _ _)
    have hint_f : MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (u z)) S.Ω
        MeasureTheory.volume := (hu.2.smul_measure hC_top).mono_measure hle
    have hint_const : MeasureTheory.IntegrableOn (fun _ : Cn n => M) S.Ω MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := S.isBounded_Ω.measure_lt_top.ne)
    have hint_dom : MeasureTheory.IntegrableOn
        (fun z => M + (M * c₀⁻¹) * S.fiberNormSq z (u z)) S.Ω MeasureTheory.volume :=
      hint_const.add (hint_f.const_mul (M * c₀⁻¹))
    refine hint_dom.mono' haesm_prod ?_
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have hcoeff_le : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
    have h2 : ‖u z‖ ≤ 1 + ‖u z‖ ^ 2 := by
      nlinarith [norm_nonneg (u z)]
    have hsq : ‖u z‖ ^ 2 ≤ c₀⁻¹ * S.fiberNormSq z (u z) := by
      rw [← mul_le_mul_iff_right₀ hc₀_pos]
      calc c₀ * ‖u z‖ ^ 2 ≤ S.fiberNormSq z (u z) := hlower z (subset_closure hz) (u z)
        _ = c₀ * (c₀⁻¹ * S.fiberNormSq z (u z)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc₀_pos.ne', one_mul]
    calc ‖PQForm.coeff u I J z * ψ z‖
        = ‖PQForm.coeff u I J z‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ ‖u z‖ * M := mul_le_mul hcoeff_le (hM_bdd z) (norm_nonneg _) (norm_nonneg _)
      _ ≤ (1 + c₀⁻¹ * S.fiberNormSq z (u z)) * M :=
          mul_le_mul_of_nonneg_right (by linarith [h2, hsq]) hM
      _ = M + (M * c₀⁻¹) * S.fiberNormSq z (u z) := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ
    rw [hΩ]
    exact MeasureTheory.integrableOn_empty

private theorem isTestFnOn_comp_Tinv {n : ℕ} {Ω : Set (Cn n)} (z₀ : Cn n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {ψ : Cn n → ℂ}
    (hψ : C87.IsTestFnOn ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' Ω) ψ) :
    C87.IsTestFnOn Ω (ψ ∘ fun w : Cn n => Cn.mk ((star U).mulVec (w - z₀).ofLp)) := by
  let e := unitaryAffineHomeo z₀ U hU
  refine ⟨hψ.1.comp (contDiff_unitaryAffineInv z₀ hU), hψ.2.1.comp_homeomorph e.symm, ?_⟩
  refine (tsupport_comp_subset_preimage ψ e.symm.continuous).trans ?_
  intro w hw
  have hmem : e.symm w ∈ e ⁻¹' Ω := hψ.2.2 hw
  simpa [e] using hmem

private theorem unitaryAffineInv_eq_affine {n : ℕ} (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (w : Cn n) :
    Cn.mk ((star U).mulVec (w - z₀).ofLp) =
      Cn.mk ((star U).mulVec (-z₀).ofLp) + Cn.mk ((star U).mulVec w.ofLp) := by
  ext i
  change ((star U).mulVec (w - z₀).ofLp) i =
    ((star U).mulVec (-z₀).ofLp) i + ((star U).mulVec w.ofLp) i
  have hsub : (w - z₀).ofLp = (-z₀).ofLp + w.ofLp := by
    ext j; change w.ofLp j - z₀.ofLp j = -z₀.ofLp j + w.ofLp j; ring
  rw [hsub, Matrix.mulVec_add]
  rfl

private theorem isWeakDbar_pullback_imp {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {u : PQForm n p q} {g : PQForm n p (q + 1)}
    (hu : IsWeakDbar S u g) :
    IsWeakDbar ST
      (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp))))
      (fun z => C87.exteriorMap U (U.map conj) (g (z₀ + Cn.mk (U.mulVec z.ofLp)))) := by
  let e := unitaryAffineHomeo z₀ U hU
  let z₀' : Cn n := Cn.mk ((star U).mulVec (-z₀).ofLp)
  have hU_star : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := unitary_star_mem hU
  have he_symm_eq : (fun w : Cn n => e.symm w) = fun w => z₀' + Cn.mk ((star U).mulVec w.ofLp) := by
    funext w; exact unitaryAffineInv_eq_affine z₀ U w
  have he_symm_pt : ∀ w : Cn n, e.symm w = z₀' + Cn.mk ((star U).mulVec w.ofLp) :=
    congrFun he_symm_eq
  let pullbackForm_u : PQForm n p q := fun z => C87.exteriorMap U (U.map conj) (u (e z))
  let pullbackForm_g : PQForm n p (q + 1) := fun z => C87.exteriorMap U (U.map conj) (g (e z))
  have hu_T : MemL2Form ST pullbackForm_u :=
    (memL2Form_pullback_iff S ST z₀ U hU hΩ hG u).mpr hu.1
  have hg_T : MemL2Form ST pullbackForm_g :=
    (memL2Form_pullback_iff S ST z₀ U hU hΩ hG g).mpr hu.2.1
  refine ⟨hu_T, hg_T, fun I₀ J₀ ψ hψ => ?_⟩
  have hφ : C87.IsTestFnOn S.Ω (ψ ∘ e.symm) := isTestFnOn_comp_Tinv z₀ hU (by rwa [← hΩ])
  have hψ_diff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hψ_cont : Continuous ψ := hψ.1.continuous
  obtain ⟨M₀, hM₀⟩ := hψ.2.1.exists_bound_of_continuous hψ_cont
  have hφ_cont : Continuous (ψ ∘ e.symm) := hψ_cont.comp e.symm.continuous
  have hφ_bdd : ∃ M, ∀ w, ‖(ψ ∘ e.symm) w‖ ≤ M := ⟨M₀, fun w => hM₀ (e.symm w)⟩
  have hdz_supp : ∀ m : Fin n, HasCompactSupport (dzbar m ψ) := fun m => by
    refine HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun x hx => ?_
    by_contra hxt
    have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxt
    have hfd : fderiv ℝ ψ x = 0 := by rw [hev.fderiv_eq]; simp
    exact hx (by
      change dzbarOfFDeriv (fderiv ℝ ψ x) (Cn.e m) = 0
      rw [hfd]
      simp [dzbarOfFDeriv])
  have hdz_cont : ∀ m : Fin n, Continuous (dzbar m ψ) := fun m => by
    have hfcont : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by simp)
    have heval : Continuous (fun w => fderiv ℝ ψ w (Cn.e m)) :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e m)).continuous.comp hfcont
    have hevalI : Continuous (fun w => fderiv ℝ ψ w (Complex.I • Cn.e m)) :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e m)).continuous.comp hfcont
    have heq_fn : dzbar m ψ =
        fun w => (1 / 2 : ℂ) * (fderiv ℝ ψ w (Cn.e m) + Complex.I * fderiv ℝ ψ w (Complex.I • Cn.e m)) := rfl
    rw [heq_fn]
    exact continuous_const.mul (heval.add ((continuous_const : Continuous fun _ : Cn n => Complex.I).mul hevalI))
  have hdz_bdd : ∀ m : Fin n, ∃ M, ∀ w, ‖dzbar m ψ (e.symm w)‖ ≤ M := fun m => by
    obtain ⟨M, hM⟩ := (hdz_supp m).exists_bound_of_continuous (hdz_cont m)
    exact ⟨M, fun w => hM (e.symm w)⟩
  have hint_g : ∀ I' : MultiIdx n p, ∀ J' : MultiIdx n (q + 1),
      MeasureTheory.IntegrableOn (fun w => PQForm.coeff g I' J' w * (ψ ∘ e.symm) w)
        S.Ω MeasureTheory.volume :=
    fun I' J' => memL2Form_coeff_mul_integrable S hu.2.1 I' J' hφ_cont hφ_bdd
  have hint_u : ∀ I' : MultiIdx n p, ∀ K' : MultiIdx n q, ∀ m : Fin n,
      MeasureTheory.IntegrableOn (fun w => PQForm.coeff u I' K' w * dzbar m ψ (e.symm w))
        S.Ω MeasureTheory.volume :=
    fun I' K' m => memL2Form_coeff_mul_integrable S hu.1 I' K'
      ((hdz_cont m).comp e.symm.continuous) (hdz_bdd m)
  have hmp_vol : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_unitaryAffine z₀ hU
  have hLHS : (∫ z in ST.Ω, PQForm.coeff pullbackForm_g I₀ J₀ z * ψ z) =
      ∫ w in S.Ω, FormFiber.coeff (C87.exteriorMap U (U.map conj) (g w)) I₀ J₀ *
        ψ (e.symm w) := by
    rw [hΩ]
    have hfun : (fun z => PQForm.coeff pullbackForm_g I₀ J₀ z * ψ z) =
        fun z => (fun w : Cn n => FormFiber.coeff (C87.exteriorMap U (U.map conj) (g w)) I₀ J₀ *
          ψ (e.symm w)) (e z) := by
      funext z; simp [pullbackForm_g, PQForm.coeff, e.symm_apply_apply]
    simp_rw [hfun]
    exact hmp_vol.setIntegral_preimage_emb e.measurableEmbedding
      (fun w : Cn n => FormFiber.coeff (C87.exteriorMap U (U.map conj) (g w)) I₀ J₀ * ψ (e.symm w)) S.Ω
  change (∫ z in ST.Ω, PQForm.coeff pullbackForm_g I₀ J₀ z * ψ z) = _
  rw [hLHS]
  have hexp_g : (fun w : Cn n => FormFiber.coeff (C87.exteriorMap U (U.map conj) (g w)) I₀ J₀ *
        ψ (e.symm w)) =
      fun w => ∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * (PQForm.coeff g p'.1 p'.2 w * (ψ ∘ e.symm) w) := by
    funext w
    change (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (q + 1),
        FormFiber.coeff (g w) I' J' * _ * _) * ψ (e.symm w) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    change FormFiber.coeff (g w) I' J' * _ * _ * ψ (e.symm w) =
      extWeight U (U.map conj) I₀ I' J₀ J' * (FormFiber.coeff (g w) I' J' * ψ (e.symm w))
    simp only [extWeight]
    ring
  rw [hexp_g, MeasureTheory.integral_finsetSum _ fun p' _ => (hint_g p'.1 p'.2).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  have hsub_weak : (∑ p' : MultiIdx n p × MultiIdx n (q + 1),
      extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 *
        ∫ w in S.Ω, PQForm.coeff g p'.1 p'.2 w * (ψ ∘ e.symm) w) =
      ∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 *
          (-(koszulSign p * ∑ k ∈ p'.2.1.attach, wedgeSign p'.2.1 k.1 *
            ∫ w in S.Ω, PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w *
              dzbar k.1 (ψ ∘ e.symm) w)) := by
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [hu.2.2 p'.1 p'.2 (ψ ∘ e.symm) hφ]
  rw [hsub_weak]
  have hdz_pull : ∀ (k : Fin n) (w : Cn n),
      dzbar k (ψ ∘ e.symm) w = ∑ m : Fin n, U k m * dzbar m ψ (e.symm w) := fun k w => by
    have h1 : dzbar k (ψ ∘ e.symm) w =
        dzbar k (fun y => ψ (z₀' + Cn.mk ((star U).mulVec y.ofLp))) w := by
      congr 1; funext y; change ψ (e.symm y) = _; rw [he_symm_pt y]
    rw [h1, dzbar_comp_unitaryAffine z₀' hU_star k ψ w]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconj : conj ((star U) m k) = U k m := by
      simp [Matrix.star_apply]
    rw [hconj, he_symm_pt w]
  have hint_term : ∀ (p' : MultiIdx n p × MultiIdx n (q + 1)) (k : p'.2.1),
      MeasureTheory.IntegrableOn
        (fun w => (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
          ∑ m : Fin n, U k.1 m * (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w)))
        S.Ω MeasureTheory.volume := fun p' k => by
    refine MeasureTheory.Integrable.const_mul ?_ _
    exact MeasureTheory.integrable_finsetSum _ fun m _ =>
      (hint_u p'.1 (p'.2.erase k.1 k.2) m).const_mul _
  have h_recombine : (∑ p' : MultiIdx n p × MultiIdx n (q + 1),
      extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 *
        (-(koszulSign p * ∑ k ∈ p'.2.1.attach, wedgeSign p'.2.1 k.1 *
          ∫ w in S.Ω, PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w *
            dzbar k.1 (ψ ∘ e.symm) w))) =
      -(koszulSign p * ∫ w in S.Ω, ∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        ∑ k ∈ p'.2.1.attach,
          (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
            ∑ m : Fin n, U k.1 m *
              (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w))) := by
    have hinner_int : ∀ (p' : MultiIdx n p × MultiIdx n (q + 1)) (k : p'.2.1),
        (∫ w in S.Ω, PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar k.1 (ψ ∘ e.symm) w) =
          ∫ w in S.Ω, ∑ m : Fin n, U k.1 m *
            (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w)) := by
      intro p' k
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [hdz_pull k.1 w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have h_step : ∀ p' : MultiIdx n p × MultiIdx n (q + 1),
        extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 *
          (-(koszulSign p * ∑ k ∈ p'.2.1.attach, wedgeSign p'.2.1 k.1 *
            ∫ w in S.Ω, PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w *
              dzbar k.1 (ψ ∘ e.symm) w)) =
          -(koszulSign p * ∑ k ∈ p'.2.1.attach,
            ∫ w in S.Ω, (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
              ∑ m : Fin n, U k.1 m *
                (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w))) := fun p' => by
      have hk : (∑ k ∈ p'.2.1.attach, wedgeSign p'.2.1 k.1 *
          ∫ w in S.Ω, PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w *
            dzbar k.1 (ψ ∘ e.symm) w) =
          ∑ k ∈ p'.2.1.attach, wedgeSign p'.2.1 k.1 *
            ∫ w in S.Ω, ∑ m : Fin n, U k.1 m *
              (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w)) :=
        Finset.sum_congr rfl fun k _ => congrArg _ (hinner_int p' k)
      rw [hk, mul_neg, ← mul_assoc,
        mul_comm (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2) (koszulSign p), mul_assoc]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl fun p' _ => h_step p', Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    rw [MeasureTheory.integral_finsetSum _ fun p' _ =>
      MeasureTheory.integrable_finsetSum _ fun k _ => hint_term p' k]
    refine Finset.sum_congr rfl fun p' _ => ?_
    exact (MeasureTheory.integral_finsetSum _ fun k _ => hint_term p' k).symm
  rw [h_recombine]
  have hpointwise : ∀ w : Cn n,
      (∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        ∑ k ∈ p'.2.1.attach,
          (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
            ∑ m : Fin n, U k.1 m *
              (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w))) =
      ∑ m ∈ J₀.1.attach, wedgeSign J₀.1 m.1 *
        FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
          dzbar m.1 ψ (e.symm w) := by
    intro w
    let e₀ : FormFiber n p (q + 1) := EuclideanSpace.single (I₀, J₀) (1 : ℂ)
    let c : Fin n → ℂ := fun m => dzbar m ψ (e.symm w)
    let f₀ : FormFiber n p (q + 1) := C87.exteriorMap U.transpose (U.map conj).transpose e₀
    let c₁ : Fin n → ℂ := fun k => ∑ m : Fin n, U k m * c m
    have hL_alg : (∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        ∑ k ∈ p'.2.1.attach,
          (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
            ∑ m : Fin n, U k.1 m *
              (PQForm.coeff u p'.1 (p'.2.erase k.1 k.2) w * dzbar m ψ (e.symm w))) =
        bilinearPair (u w) (contractionDir c₁ f₀) := by
      have hf₀_coeff : ∀ (I' : MultiIdx n p) (J' : MultiIdx n (q + 1)),
          FormFiber.coeff f₀ I' J' = extWeight U (U.map conj) I₀ I' J₀ J' := fun I' J' => by
        simp only [f₀, C87.exteriorMap, FormFiber.coeff_ofCoeff]
        rw [Fintype.sum_eq_single I₀ (fun I1 hI1 => Finset.sum_eq_zero fun J1 _ => by
          simp [e₀, FormFiber.coeff, hI1])]
        rw [Fintype.sum_eq_single J₀ (fun J1 hJ1 => by simp [e₀, FormFiber.coeff, hJ1])]
        have hA : U.transpose.submatrix I₀.toTuple I'.toTuple =
            (U.submatrix I'.toTuple I₀.toTuple).transpose := by ext a b; rfl
        have hB : (U.map conj).transpose.submatrix J₀.toTuple J'.toTuple =
            ((U.map conj).submatrix J'.toTuple J₀.toTuple).transpose := by ext a b; rfl
        simp only [e₀, FormFiber.coeff, PiLp.single_apply,
          ↓reduceIte, one_mul, hA, hB, Matrix.det_transpose]
        rfl
      unfold bilinearPair
      have hterm : ∀ (I' : MultiIdx n p) (K' : MultiIdx n q),
          FormFiber.coeff (u w) I' K' * FormFiber.coeff (contractionDir c₁ f₀) I' K' =
            ∑ m : Fin n, ∑ j ∈ (Finset.univ : Finset (MultiIdx n (q + 1))),
              if hk : m ∈ j.1 then
                if hK : j.erase m hk = K' then
                  extWeight U (U.map conj) I₀ I' J₀ j * wedgeSign j.1 m * c₁ m *
                    FormFiber.coeff (u w) I' K'
                else 0
              else 0 := by
        intro I' K'
        simp only [contractionDir, FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∉ K'.1
        · rw [prependBar_succ_of_notMem _ _ hm, hf₀_coeff]
          rw [Fintype.sum_eq_single (MultiIdx.insert m K' hm) ?_]
          · have hk : m ∈ (MultiIdx.insert m K' hm).1 := MultiIdx.mem_insert_self m K' hm
            have her : (MultiIdx.insert m K' hm).erase m hk = K' := by
              apply MultiIdx.ext
              rw [MultiIdx.coe_erase, MultiIdx.coe_insert, Finset.erase_insert hm]
            rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true her),
              MultiIdx.coe_insert, wedgeSign_insert_self]
            ring
          · intro j hj
            by_cases hm_j : m ∈ j.1
            · rw [dite_eq_left_of_eq_true (eq_true hm_j)]
              have hne : j.erase m hm_j ≠ K' := by
                intro heq
                apply hj
                apply MultiIdx.ext
                have hcoe := congrArg (fun x : MultiIdx n q => (x.1 : Finset (Fin n))) heq
                rw [MultiIdx.coe_erase] at hcoe
                rw [MultiIdx.coe_insert, ← hcoe, Finset.insert_erase hm_j]
              rw [dite_eq_right_of_eq_false (eq_false hne)]
            · simp [hm_j]
        · have hm' : m ∈ K'.1 := not_not.mp hm
          rw [prependBar_succ_of_mem _ _ hm', mul_zero, mul_zero]
          refine (Fintype.sum_eq_zero _ fun j => ?_).symm
          by_cases hm_j : m ∈ j.1
          · rw [dite_eq_left_of_eq_true (eq_true hm_j)]
            have hne : j.erase m hm_j ≠ K' := by
              intro heq
              have hcoe := congrArg (fun x : MultiIdx n q => m ∈ (x.1 : Finset (Fin n))) heq
              rw [MultiIdx.coe_erase] at hcoe
              exact absurd hm' (hcoe ▸ Finset.notMem_erase m j.1)
            rw [dite_eq_right_of_eq_false (eq_false hne)]
          · simp [hm_j]
      have hswap : (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (q + 1),
          ∑ k ∈ J'.1.attach, (extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 k.1) *
            ∑ m : Fin n, U k.1 m * (FormFiber.coeff (u w) I' (J'.erase k.1 k.2) * c m)) =
          ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q, ∑ m : Fin n, ∑ J' : MultiIdx n (q + 1),
            if hk : m ∈ J'.1 then
              if hK : J'.erase m hk = K' then
                extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 m * c₁ m *
                  FormFiber.coeff (u w) I' K'
              else 0
            else 0 := by
        refine Finset.sum_congr rfl fun I' _ => ?_
        have hrhs_eq : ∀ J' : MultiIdx n (q + 1),
            (∑ k ∈ J'.1.attach, (extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 k.1) *
              ∑ m : Fin n, U k.1 m * (FormFiber.coeff (u w) I' (J'.erase k.1 k.2) * c m)) =
              ∑ m : Fin n, if hk : m ∈ J'.1 then
                extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 m * c₁ m *
                  FormFiber.coeff (u w) I' (J'.erase m hk)
              else 0 := fun J' => by
          have h_c₁ : ∀ k ∈ J'.1.attach,
              extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 k.1 *
                ∑ m : Fin n, U k.1 m * (FormFiber.coeff (u w) I' (J'.erase k.1 k.2) * c m) =
                extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 k.1 * c₁ k.1 *
                  FormFiber.coeff (u w) I' (J'.erase k.1 k.2) := fun k _ => by
            simp only [c₁, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [Finset.sum_congr rfl h_c₁]
          let F : ∀ m : Fin n, m ∈ J'.1 → ℂ := fun m hm =>
            extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 m * c₁ m *
              FormFiber.coeff (u w) I' (J'.erase m hm)
          change (∑ x ∈ J'.1.attach, F x.1 x.2) =
            ∑ m : Fin n, if hk : m ∈ J'.1 then F m hk else 0
          trans ∑ m : Fin n, ∑ x ∈ J'.1.attach, if x.1 = m then F x.1 x.2 else 0
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp
          · refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m ∈ J'.1
            · rw [dite_eq_left_of_eq_true (eq_true hm)]
              rw [Finset.sum_eq_single ⟨m, hm⟩
                (fun y _ hy => by
                  have hne : y.1 ≠ m := fun h => hy (Subtype.ext h)
                  simp [hne])
                (fun h => False.elim (h (Finset.mem_attach _ ⟨m, hm⟩)))]
              simp
            · rw [dite_eq_right_of_eq_false (eq_false hm)]
              exact Finset.sum_eq_zero fun y _ => by simp [show y.1 ≠ m from fun h => hm (h ▸ y.2)]
        have hswap_K : (∑ K' : MultiIdx n q, ∑ m : Fin n, ∑ J' : MultiIdx n (q + 1),
            if hk : m ∈ J'.1 then
              if hK : J'.erase m hk = K' then
                extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 m * c₁ m *
                  FormFiber.coeff (u w) I' K'
              else 0
            else 0) =
            ∑ J' : MultiIdx n (q + 1), ∑ m : Fin n, ∑ K' : MultiIdx n q,
              if hk : m ∈ J'.1 then
                if hK : J'.erase m hk = K' then
                  extWeight U (U.map conj) I₀ I' J₀ J' * wedgeSign J'.1 m * c₁ m *
                    FormFiber.coeff (u w) I' K'
                else 0
              else 0 := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (MultiIdx n (q + 1))))]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n q)))
            (t := (Finset.univ : Finset (MultiIdx n (q + 1))))]
          refine Finset.sum_congr rfl fun J' _ => ?_
          exact Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n q)))
            (t := (Finset.univ : Finset (Fin n)))
        rw [hswap_K]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [hrhs_eq J']
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ J'.1
        · rw [dite_eq_left_of_eq_true (eq_true hm)]
          simp_rw [dite_eq_left_of_eq_true (eq_true hm)]
          rw [Fintype.sum_eq_single (J'.erase m hm) (fun K hK => by simp [Ne.symm hK])]
          simp
        · simp [hm]
      change (∑ p' : MultiIdx n p × MultiIdx n (q + 1),
        ∑ k ∈ p'.2.1.attach, (extWeight U (U.map conj) I₀ p'.1 J₀ p'.2 * wedgeSign p'.2.1 k.1) *
          ∑ m : Fin n, U k.1 m * (FormFiber.coeff (u w) p'.1 (p'.2.erase k.1 k.2) * c m)) = _
      rw [Fintype.sum_prod_type]
      change _ = ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q,
        FormFiber.coeff (u w) I' K' * FormFiber.coeff (contractionDir c₁ f₀) I' K'
      simp_rw [hterm]
      exact hswap
    have hcomp_inv : C87.exteriorMap (star U).transpose U f₀ = e₀ := by
      simp only [f₀, C87.exteriorMap_comp]
      have hA : U.transpose * (star U).transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.transpose_one]
      have hB_eq : (U.map conj).transpose = star U := by
        ext i j; simp [Matrix.star_apply]
      have hB : (U.map conj).transpose * U = 1 := by
        rw [hB_eq, Matrix.mem_unitaryGroup_iff'.mp hU]
      rw [hA, hB, C87.exteriorMap_one]
    have hcontr_eq : C87.exteriorMap U.transpose (U.map conj).transpose (contractionDir c e₀) =
        contractionDir c₁ f₀ := by
      have hc := contractionDir_exteriorMap (star U).transpose U c f₀
      rw [hcomp_inv] at hc
      have hc2 := congrArg (C87.exteriorMap U.transpose (U.map conj).transpose) hc
      rw [C87.exteriorMap_comp] at hc2
      have hA : (star U).transpose * U.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.transpose_one]
      have hB_eq : (U.map conj).transpose = star U := by
        ext i j; simp [Matrix.star_apply]
      have hB : U * (U.map conj).transpose = 1 := by
        rw [hB_eq, Matrix.mem_unitaryGroup_iff.mp hU]
      rw [hA, hB, C87.exteriorMap_one] at hc2
      exact hc2
    have hR_alg : bilinearPair (u w) (contractionDir c₁ f₀) =
        ∑ m ∈ J₀.1.attach, wedgeSign J₀.1 m.1 *
          FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
            dzbar m.1 ψ (e.symm w) := by
      rw [← hcontr_eq, bilinearPair_comm, bilinearPair_exteriorMap, bilinearPair_comm]
      have hext_uw : C87.exteriorMap U.transpose.transpose (U.map conj).transpose.transpose (u w) =
          C87.exteriorMap U (U.map conj) (u w) := by simp only [Matrix.transpose_transpose]
      rw [hext_uw]
      unfold bilinearPair
      rw [Fintype.sum_eq_single I₀ (fun I' hI' => Finset.sum_eq_zero fun K' _ => by
        simp only [contractionDir, FormFiber.coeff_ofCoeff]
        have hsum0 : (∑ m : Fin n, c m * FormFiber.prependBar e₀ I' m K') = 0 :=
          Fintype.sum_eq_zero _ fun m => by
            by_cases hm : m ∉ K'.1
            · rw [prependBar_succ_of_notMem _ _ hm]
              have h0 : FormFiber.coeff e₀ I' (MultiIdx.insert m K' hm) = 0 := by
                simp [e₀, FormFiber.coeff, hI']
              rw [h0, mul_zero, mul_zero]
            · rw [prependBar_succ_of_mem _ _ (not_not.mp hm), mul_zero]
        rw [hsum0, mul_zero])]
      have hinner_K : ∀ K' : MultiIdx n q,
          FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ K' *
            FormFiber.coeff (contractionDir c e₀) I₀ K' =
            ∑ m : Fin n, if hm : m ∈ J₀.1 then
              if hK : J₀.erase m hm = K' then
                wedgeSign J₀.1 m * FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ K' * c m
              else 0
            else 0 := fun K' => by
        simp only [contractionDir, FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmJ : m ∈ J₀.1
        · rw [dite_eq_left_of_eq_true (eq_true hmJ)]
          by_cases hK : J₀.erase m hmJ = K'
          · rw [dite_eq_left_of_eq_true (eq_true hK)]
            have hmK : m ∉ K'.1 := by
              rw [← hK, MultiIdx.coe_erase]
              exact Finset.notMem_erase m J₀.1
            have hins : MultiIdx.insert m K' hmK = J₀ := by
              apply MultiIdx.ext
              rw [MultiIdx.coe_insert, ← hK, MultiIdx.coe_erase, Finset.insert_erase hmJ]
            rw [prependBar_succ_of_notMem _ _ hmK, hins]
            simp only [e₀, FormFiber.coeff, PiLp.single_apply, ↓reduceIte, mul_one]
            have hw : wedgeSign K'.1 m = wedgeSign J₀.1 m := by
              have hJ_coe : (J₀.1 : Finset (Fin n)) = insert m K'.1 := by
                rw [← hK, MultiIdx.coe_erase, Finset.insert_erase hmJ]
              rw [hJ_coe, wedgeSign_insert_self]
            rw [hw]
            ring
          · rw [dite_eq_right_of_eq_false (eq_false hK)]
            by_cases hmK : m ∉ K'.1
            · rw [prependBar_succ_of_notMem _ _ hmK]
              have hne : MultiIdx.insert m K' hmK ≠ J₀ := by
                intro heq
                apply hK
                apply MultiIdx.ext
                have h2 := congrArg (fun x : MultiIdx n (q + 1) => (x.1 : Finset (Fin n))) heq
                rw [MultiIdx.coe_insert] at h2
                rw [MultiIdx.coe_erase, ← h2, Finset.erase_insert hmK]
              have h0 : FormFiber.coeff e₀ I₀ (MultiIdx.insert m K' hmK) = 0 := by
                simp [e₀, FormFiber.coeff, hne]
              rw [h0, mul_zero, mul_zero, mul_zero]
            · rw [prependBar_succ_of_mem _ _ (not_not.mp hmK), mul_zero, mul_zero]
        · rw [dite_eq_right_of_eq_false (eq_false hmJ)]
          by_cases hmK : m ∉ K'.1
          · rw [prependBar_succ_of_notMem _ _ hmK]
            have hne : MultiIdx.insert m K' hmK ≠ J₀ := by
              intro heq
              apply hmJ
              rw [← heq]
              exact MultiIdx.mem_insert_self m K' hmK
            have h0 : FormFiber.coeff e₀ I₀ (MultiIdx.insert m K' hmK) = 0 := by
              simp [e₀, FormFiber.coeff, hne]
            rw [h0, mul_zero, mul_zero, mul_zero]
          · rw [prependBar_succ_of_mem _ _ (not_not.mp hmK), mul_zero, mul_zero]
      simp_rw [hinner_K]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (MultiIdx n q)))
        (t := (Finset.univ : Finset (Fin n)))]
      let fm : Fin n → ℂ := fun m => if hm : m ∈ J₀.1 then
        wedgeSign J₀.1 m * FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m hm) * c m
      else 0
      trans ∑ m : Fin n, fm m
      · refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ J₀.1
        · simp only [fm, dite_eq_left_of_eq_true (eq_true hm)]
          rw [Fintype.sum_eq_single (J₀.erase m hm) (fun K' hK' => by simp [Ne.symm hK'])]
          simp
        · simp [fm, hm]
      · rw [← Finset.sum_subset (Finset.subset_univ J₀.1)
          (fun m _ hm => dite_eq_right_of_eq_false (eq_false hm))]
        rw [← Finset.sum_attach (s := J₀.1) (f := fm)]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [fm, m.2, c]
    exact hL_alg.trans hR_alg
  have hint_pull : ∀ (m : J₀.1),
      MeasureTheory.IntegrableOn
        (fun w => wedgeSign J₀.1 m.1 *
          FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
            dzbar m.1 ψ (e.symm w)) S.Ω MeasureTheory.volume := fun m => by
    have hfun : (fun w => wedgeSign J₀.1 m.1 *
          FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
            dzbar m.1 ψ (e.symm w)) =
        fun w => ∑ p' : MultiIdx n p × MultiIdx n q,
          (wedgeSign J₀.1 m.1 * extWeight U (U.map conj) I₀ p'.1 (J₀.erase m.1 m.2) p'.2) *
            (PQForm.coeff u p'.1 p'.2 w * dzbar m.1 ψ (e.symm w)) := by
      funext w
      change wedgeSign J₀.1 m.1 *
          (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q,
            FormFiber.coeff (u w) I' K' * _ * _) * dzbar m.1 ψ (e.symm w) = _
      simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => ?_
      change wedgeSign J₀.1 m.1 * (FormFiber.coeff (u w) I' K' * _ * _) * dzbar m.1 ψ (e.symm w) =
        (wedgeSign J₀.1 m.1 * extWeight U (U.map conj) I₀ I' (J₀.erase m.1 m.2) K') *
          (FormFiber.coeff (u w) I' K' * dzbar m.1 ψ (e.symm w))
      simp only [extWeight]
      ring
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun p' _ => (hint_u p'.1 p'.2 m.1).const_mul _
  simp_rw [hpointwise]
  rw [MeasureTheory.integral_finsetSum _ fun m _ => hint_pull m]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpull_w : (fun w => wedgeSign J₀.1 m.1 *
        FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
          dzbar m.1 ψ (e.symm w)) =
      fun w => wedgeSign J₀.1 m.1 *
        (FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
          dzbar m.1 ψ (e.symm w)) := funext fun w => by ring
  rw [hpull_w, MeasureTheory.integral_const_mul]
  congr 1
  rw [hΩ]
  have hcomp_m : (fun z => PQForm.coeff pullbackForm_u I₀ (J₀.erase m.1 m.2) z * dzbar m.1 ψ z) =
      fun z => (fun w : Cn n =>
        FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
          dzbar m.1 ψ (e.symm w)) (e z) := by
    funext z; simp [pullbackForm_u, PQForm.coeff, e.symm_apply_apply]
  change (∫ w in S.Ω,
      FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
        dzbar m.1 ψ (e.symm w)) =
    ∫ z in e ⁻¹' S.Ω, PQForm.coeff pullbackForm_u I₀ (J₀.erase m.1 m.2) z * dzbar m.1 ψ z
  simp_rw [hcomp_m]
  exact (hmp_vol.setIntegral_preimage_emb e.measurableEmbedding
    (fun w : Cn n => FormFiber.coeff (C87.exteriorMap U (U.map conj) (u w)) I₀ (J₀.erase m.1 m.2) *
      dzbar m.1 ψ (e.symm w)) S.Ω).symm

private theorem isWeakDbar_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) (g : PQForm n p (q + 1)) :
    IsWeakDbar ST
        (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp))))
        (fun z => C87.exteriorMap U (U.map conj) (g (z₀ + Cn.mk (U.mulVec z.ofLp)))) ↔
      IsWeakDbar S u g := by
  constructor
  · intro hST
    let e := unitaryAffineHomeo z₀ U hU
    let z₀' : Cn n := Cn.mk ((star U).mulVec (-z₀).ofLp)
    have hU_star : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := unitary_star_mem hU
    have hTinv_pt : ∀ w : Cn n, z₀' + Cn.mk ((star U).mulVec w.ofLp) =
        Cn.mk ((star U).mulVec (w - z₀).ofLp) := fun w => (unitaryAffineInv_eq_affine z₀ U w).symm
    have hTinv_eq : (fun w : Cn n => z₀' + Cn.mk ((star U).mulVec w.ofLp)) =
        fun w => Cn.mk ((star U).mulVec (w - z₀).ofLp) := funext hTinv_pt
    have hΩ' : S.Ω = (fun w : Cn n => z₀' + Cn.mk ((star U).mulVec w.ofLp)) ⁻¹' ST.Ω := by
      ext w
      rw [hTinv_eq, hΩ, Set.mem_preimage, Set.mem_preimage, unitaryAffine_right_inv z₀ hU w]
    have hG' : S.G = fun w => (star U).transpose *
        ST.G (z₀' + Cn.mk ((star U).mulVec w.ofLp)) * (star U).map conj := by
      funext w
      simp_rw [hTinv_pt]
      rw [hG]
      dsimp only
      rw [unitaryAffine_right_inv z₀ hU w]
      have hL : (star U).transpose * U.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.transpose_one]
      have hR : U.map conj * (star U).map conj = 1 := by
        rw [← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp hU, C87.map_conj_one]
      symm
      calc (star U).transpose * (U.transpose * S.G w * U.map conj) * (star U).map conj
          = ((star U).transpose * U.transpose) * S.G w * (U.map conj * (star U).map conj) := by
              simp only [Matrix.mul_assoc]
        _ = S.G w := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    have himp := isWeakDbar_pullback_imp ST S z₀' (star U) hU_star hΩ' hG' hST
    have hu_eq : (fun w => C87.exteriorMap (star U) ((star U).map conj)
        (C87.exteriorMap U (U.map conj)
          (u (z₀ + Cn.mk (U.mulVec (z₀' + Cn.mk ((star U).mulVec w.ofLp)).ofLp))))) = u := by
      simp_rw [hTinv_pt]; exact pushforward_pullback_eq z₀ hU u
    have hg_eq : (fun w => C87.exteriorMap (star U) ((star U).map conj)
        (C87.exteriorMap U (U.map conj)
          (g (z₀ + Cn.mk (U.mulVec (z₀' + Cn.mk ((star U).mulVec w.ofLp)).ofLp))))) = g := by
      simp_rw [hTinv_pt]; exact pushforward_pullback_eq z₀ hU g
    rwa [hu_eq, hg_eq] at himp
  · exact isWeakDbar_pullback_imp S ST z₀ U hU hΩ hG

private theorem domDbar_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) :
    (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ∈ DomDbar ST p q ↔
      u ∈ DomDbar S p q := by
  constructor
  · rintro ⟨gT, hgT⟩
    let g : PQForm n p (q + 1) :=
      fun w => C87.exteriorMap (star U) ((star U).map conj)
        (gT (Cn.mk ((star U).mulVec (w - z₀).ofLp)))
    refine ⟨g, (isWeakDbar_pullback_iff S ST z₀ U hU hΩ hG u g).mp ?_⟩
    rwa [pullback_pushforward_eq z₀ hU gT]
  · rintro ⟨g, hg⟩
    exact ⟨fun z => C87.exteriorMap U (U.map conj) (g (z₀ + Cn.mk (U.mulVec z.ofLp))),
      (isWeakDbar_pullback_iff S ST z₀ U hU hΩ hG u g).mpr hg⟩

private theorem isDbarStar_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) (w : PQForm n p (q - 1)) :
    IsDbarStar ST
        (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp))))
        (fun z => C87.exteriorMap U (U.map conj) (w (z₀ + Cn.mk (U.mulVec z.ofLp)))) ↔
      IsDbarStar S u w := by
  let pullback_u : PQForm n p q := fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))
  let pullback_w : PQForm n p (q - 1) := fun z => C87.exteriorMap U (U.map conj) (w (z₀ + Cn.mk (U.mulVec z.ofLp)))
  have hmem_u := memL2Form_pullback_iff S ST z₀ U hU hΩ hG u
  unfold IsDbarStar
  by_cases hq : 1 ≤ q
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
    simp only [hq, ↓reduceIte]
    have hmem_w := memL2Form_pullback_iff S ST z₀ U hU hΩ hG w
    constructor
    · rintro ⟨hrn, _, _, hpair⟩
      refine ⟨hrn, hmem_u.mp ‹_›, hmem_w.mp ‹_›, fun v g hvg => ?_⟩
      rw [isWeakDbarPred_succ] at hvg
      have hvg_T := (isWeakDbar_pullback_iff S ST z₀ U hU hΩ hG v g).mpr hvg
      rw [← isWeakDbarPred_succ] at hvg_T
      have h1 := hpair _ _ hvg_T
      rw [l2Inner_pullback_eq S ST z₀ U hU hΩ hG g u,
        l2Inner_pullback_eq S ST z₀ U hU hΩ hG v w] at h1
      exact h1
    · rintro ⟨hrn, hu, hw, hpair⟩
      refine ⟨hrn, hmem_u.mpr hu, hmem_w.mpr hw, fun vT gT hvg_T => ?_⟩
      let v : PQForm n p r := fun x => C87.exteriorMap (star U) ((star U).map conj)
        (vT (Cn.mk ((star U).mulVec (x - z₀).ofLp)))
      let g : PQForm n p (r + 1) := fun x => C87.exteriorMap (star U) ((star U).map conj)
        (gT (Cn.mk ((star U).mulVec (x - z₀).ofLp)))
      have hv_eq : (fun z => C87.exteriorMap U (U.map conj) (v (z₀ + Cn.mk (U.mulVec z.ofLp)))) = vT :=
        pullback_pushforward_eq z₀ hU vT
      have hg_eq : (fun z => C87.exteriorMap U (U.map conj) (g (z₀ + Cn.mk (U.mulVec z.ofLp)))) = gT :=
        pullback_pushforward_eq z₀ hU gT
      rw [isWeakDbarPred_succ, ← hv_eq, ← hg_eq,
        isWeakDbar_pullback_iff S ST z₀ U hU hΩ hG v g, ← isWeakDbarPred_succ] at hvg_T
      rw [← hg_eq, ← hv_eq, l2Inner_pullback_eq S ST z₀ U hU hΩ hG g u,
        l2Inner_pullback_eq S ST z₀ U hU hΩ hG v w]
      exact hpair v g hvg_T
  · simp only [hq, ↓reduceIte]
    constructor
    · rintro ⟨hqn, huT, hw0⟩
      refine ⟨hqn, hmem_u.mp huT, ?_⟩
      have hpt : ∀ x : Cn n,
          C87.exteriorMap U (U.map conj)
            (w (z₀ + Cn.mk (U.mulVec (Cn.mk ((star U).mulVec (x - z₀).ofLp)).ofLp))) = 0 :=
        fun x => congrFun hw0 (Cn.mk ((star U).mulVec (x - z₀).ofLp))
      have heq := (pushforward_pullback_eq z₀ hU w).symm
      rw [heq]
      simp_rw [hpt]
      funext x
      exact exteriorMap_zero' _ _
    · rintro ⟨hqn, hu, hw0⟩
      refine ⟨hqn, hmem_u.mpr hu, ?_⟩
      rw [hw0]
      funext z
      exact exteriorMap_zero' _ _

private theorem domDbarStar_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (u : PQForm n p q) :
    (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ∈ DomDbarStar ST p q ↔
      u ∈ DomDbarStar S p q := by
  constructor
  · rintro ⟨wT, hwT⟩
    let w : PQForm n p (q - 1) :=
      fun x => C87.exteriorMap (star U) ((star U).map conj)
        (wT (Cn.mk ((star U).mulVec (x - z₀).ofLp)))
    refine ⟨w, (isDbarStar_pullback_iff S ST z₀ U hU hΩ hG u w).mp ?_⟩
    rwa [pullback_pushforward_eq z₀ hU wT]
  · rintro ⟨w, hw⟩
    exact ⟨fun z => C87.exteriorMap U (U.map conj) (w (z₀ + Cn.mk (U.mulVec z.ofLp))),
      (isDbarStar_pullback_iff S ST z₀ U hU hΩ hG u w).mpr hw⟩

/-! ### 5. `𝒟^{p,q}(V)`, admissible systems, tangential norms, and subelliptic estimates -/

private noncomputable def unitaryCLM_R {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Cn n →L[ℝ] Cn n :=
  (unitaryLIE_R U hU).toContinuousLinearEquiv

private noncomputable def compDomainCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (L : E →L[ℝ] E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
  LinearMap.mkContinuous
    { toFun := fun D => D.compContinuousLinearMap (fun _ => L)
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl }
    (∏ _ : Fin m, ‖L‖)
    (fun D => by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖D (fun i => L (v i))‖ ≤ (∏ _ : Fin m, ‖L‖) * ‖D‖ * ∏ i : Fin m, ‖v i‖
      refine (D.le_opNorm _).trans ?_
      have h1 : (∏ i : Fin m, ‖L (v i)‖) ≤ (∏ _ : Fin m, ‖L‖) * ∏ i : Fin m, ‖v i‖ := by
        rw [← Finset.prod_mul_distrib]
        gcongr with i
        exact L.le_opNorm (v i)
      calc ‖D‖ * ∏ i : Fin m, ‖L (v i)‖
          ≤ ‖D‖ * ((∏ _ : Fin m, ‖L‖) * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg D)
        _ = (∏ _ : Fin m, ‖L‖) * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by ring)

private noncomputable def compCodomainCLM {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) (Φ : F →L[ℝ] G) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G :=
  LinearMap.mkContinuous
    { toFun := fun D => Φ.compContinuousMultilinearMap D
      map_add' := fun _ _ => by ext v; simp
      map_smul' := fun _ _ => by ext v; simp }
    ‖Φ‖
    (fun D => by
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg Φ) (norm_nonneg D)) fun v => ?_
      change ‖Φ (D v)‖ ≤ ‖Φ‖ * ‖D‖ * ∏ i : Fin m, ‖v i‖
      calc ‖Φ (D v)‖ ≤ ‖Φ‖ * ‖D v‖ := Φ.le_opNorm (D v)
        _ ≤ ‖Φ‖ * (‖D‖ * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg Φ)
        _ = ‖Φ‖ * ‖D‖ * ∏ i : Fin m, ‖v i‖ := by ring)

private theorem diffAt_iteratedFDeriv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsOpen V) {m : ℕ} {f : E → F}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f V) {x : E} (hx : x ∈ V) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x := by
  have h1 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ m f V) V x :=
    (hf x hx).differentiableWithinAt_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self m) (by rw [Set.insert_eq_of_mem hx]; exact hV.uniqueDiffOn)
  have hev : iteratedFDerivWithin ℝ m f V =ᶠ[𝓝 x] iteratedFDeriv ℝ m f := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      ((hf.contDiffAt (hV.mem_nhds hy)).of_le (by exact_mod_cast Nat.le_succ m)) hy
  exact (h1.differentiableAt (hV.mem_nhds hx)).congr_of_eventuallyEq hev.symm

private theorem iteratedFDeriv_comp_affine_R {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z₀ : E) (L : E →L[ℝ] E) {V : Set E} (hV : IsOpen V) :
    ∀ (m : ℕ) (f : E → F), ContDiffOn ℝ m f V → ∀ x : E, z₀ + L x ∈ V →
      iteratedFDeriv ℝ m (fun y => f (z₀ + L y)) x =
        (iteratedFDeriv ℝ m f (z₀ + L x)).compContinuousLinearMap (fun _ => L) := by
  intro m
  induction m with
  | zero =>
    intro f _ x _
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro f hf x hx
    ext v
    rw [iteratedFDeriv_succ_apply_left]
    change _ = (iteratedFDeriv ℝ (m + 1) f (z₀ + L x)) (fun i => L (v i))
    rw [iteratedFDeriv_succ_apply_left]
    have hV_pre : IsOpen ((fun y : E => z₀ + L y) ⁻¹' V) :=
      hV.preimage (continuous_const.add L.continuous)
    have hf_m : ContDiffOn ℝ m f V := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hev : (iteratedFDeriv ℝ m fun y => f (z₀ + L y)) =ᶠ[𝓝 x]
        fun y => compDomainCLM m L (iteratedFDeriv ℝ m f (z₀ + L y)) := by
      filter_upwards [hV_pre.mem_nhds hx] with y hy
      exact ih f hf_m y hy
    rw [hev.fderiv_eq]
    have hdiff_m : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (z₀ + L x) :=
      diffAt_iteratedFDeriv_of_isOpen hV hf hx
    have haff : HasFDerivAt (fun y => z₀ + L y) L x := L.hasFDerivAt.const_add z₀
    have hfd := (compDomainCLM m L).hasFDerivAt.comp x (hdiff_m.hasFDerivAt.comp x haff)
    change ((fderiv ℝ (⇑(compDomainCLM m L) ∘ iteratedFDeriv ℝ m f ∘ fun y => z₀ + L y) x) (v 0)) (Fin.tail v) = _
    rw [hfd.fderiv]
    change fderiv ℝ (iteratedFDeriv ℝ m f) (z₀ + L x) (L (v 0)) (fun i => L (Fin.tail v i)) =
      fderiv ℝ (iteratedFDeriv ℝ m f) (z₀ + L x) (L (v 0)) (Fin.tail fun i => L (v i))
    congr 1

private theorem ckInterClosureW9_pullback_imp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z₀ : Cn n) {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (k : ℕ) {I O : Set (Cn n)} (hI : IsOpen I) (hO : IsOpen O) (Φ : F →L[ℝ] F) (u : Cn n → F)
    (hu : CkInterClosureW9 k I O u) :
    CkInterClosureW9 k
      ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' I)
      ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' O)
      (fun z => Φ (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) := by
  let e := unitaryAffineHomeo z₀ U hU
  let L_R := unitaryCLM_R U hU
  have hT_cd : ContDiff ℝ ∞ (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) :=
    contDiff_unitaryAffine z₀ hU
  have hcd : ContDiffOn ℝ k (fun z => Φ (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) (e ⁻¹' O ∩ e ⁻¹' I) := by
    have hcomp : ContDiffOn ℝ k (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) (e ⁻¹' O ∩ e ⁻¹' I) :=
      hu.1.comp (hT_cd.of_le (by simp)).contDiffOn fun x hx => ⟨hx.1, hx.2⟩
    exact Φ.contDiff.comp_contDiffOn hcomp
  have hcl_eq : closure ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' I) =
      (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' closure I :=
    (e.preimage_closure I).symm
  have hcont : ContinuousOn (fun z => Φ (u (z₀ + Cn.mk (U.mulVec z.ofLp))))
      (e ⁻¹' O ∩ closure (e ⁻¹' I)) := by
    have hcl_e : closure (e ⁻¹' I) = e ⁻¹' closure I := hcl_eq
    rw [hcl_e]
    have hcomp : ContinuousOn (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) (e ⁻¹' O ∩ e ⁻¹' closure I) :=
      hu.2.1.comp (contDiff_unitaryAffine z₀ hU).continuous.continuousOn fun x hx => ⟨hx.1, hx.2⟩
    exact Φ.continuous.comp_continuousOn hcomp
  refine ⟨hcd, hcont, fun m hm₁ hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hu.2.2 m hm₁ hmk
  let Dm' : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin m => Cn n) F :=
    fun z => compCodomainCLM m Φ (compDomainCLM m L_R (Dm (z₀ + Cn.mk (U.mulVec z.ofLp))))
  refine ⟨Dm', ?_, fun x hx => ?_⟩
  · rw [hcl_eq]
    have hDm_comp : ContinuousOn (fun z => Dm (z₀ + Cn.mk (U.mulVec z.ofLp)))
        ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' O ∩
          (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' closure I) :=
      hDm_cont.comp (contDiff_unitaryAffine z₀ hU).continuous.continuousOn fun x hx => ⟨hx.1, hx.2⟩
    exact ((compCodomainCLM m Φ).continuous.comp (compDomainCLM m L_R).continuous).comp_continuousOn hDm_comp
  · have hxT : z₀ + Cn.mk (U.mulVec x.ofLp) ∈ O ∩ I := ⟨hx.1, hx.2⟩
    have hOI : IsOpen (O ∩ I) := hO.inter hI
    have hum : ContDiffOn ℝ m u (O ∩ I) := hu.1.of_le (by exact_mod_cast hmk)
    have hcomp_at : ContDiffAt ℝ m (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) x :=
      (hum.comp (hT_cd.of_le (by simp)).contDiffOn fun y hy => ⟨hy.1, hy.2⟩).contDiffAt
        ((hOI.preimage e.continuous).mem_nhds hxT)
    have hL_eq : (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) = fun z => u (z₀ + L_R z) := rfl
    have h_it1 : iteratedFDeriv ℝ m (fun z => Φ (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) x =
        Φ.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) x) :=
      Φ.iteratedFDeriv_comp_left hcomp_at le_rfl
    have h_it2 : iteratedFDeriv ℝ m (fun z => u (z₀ + Cn.mk (U.mulVec z.ofLp))) x =
        (iteratedFDeriv ℝ m u (z₀ + L_R x)).compContinuousLinearMap (fun _ => L_R) := by
      rw [hL_eq]
      exact iteratedFDeriv_comp_affine_R z₀ L_R hOI m u hum x hxT
    rw [h_it1, h_it2]
    dsimp only [Dm']
    rw [hDm_eq (z₀ + Cn.mk (U.mulVec x.ofLp)) hxT]
    rfl

private theorem smoothOnClosureW9_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (u : PQForm n p q) :
    SmoothOnClosureW9 ST.Ω (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ↔
      SmoothOnClosureW9 S.Ω u := by
  let Φ : FormFiber n p q →L[ℝ] FormFiber n p q := exteriorMapCLM U (U.map conj)
  let Φinv : FormFiber n p q →L[ℝ] FormFiber n p q := exteriorMapCLM (star U) ((star U).map conj)
  constructor
  · intro hST k
    let z₀' : Cn n := Cn.mk ((star U).mulVec (-z₀).ofLp)
    have hU_star : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := unitary_star_mem hU
    have hTinv_pt : ∀ w : Cn n, z₀' + Cn.mk ((star U).mulVec w.ofLp) =
        Cn.mk ((star U).mulVec (w - z₀).ofLp) := fun w => (unitaryAffineInv_eq_affine z₀ U w).symm
    have hΩ' : S.Ω = (fun w : Cn n => z₀' + Cn.mk ((star U).mulVec w.ofLp)) ⁻¹' ST.Ω := by
      ext w
      change w ∈ S.Ω ↔ z₀' + Cn.mk ((star U).mulVec w.ofLp) ∈ ST.Ω
      rw [hTinv_pt w, hΩ, Set.mem_preimage, unitaryAffine_right_inv z₀ hU w]
    have himp := ckInterClosureW9_pullback_imp z₀' hU_star k ST.isOpen_Ω isOpen_univ Φinv _ (hST k)
    rw [← hΩ', Set.preimage_univ] at himp
    have hu_eq : (fun w => Φinv (C87.exteriorMap U (U.map conj)
        (u (z₀ + Cn.mk (U.mulVec (z₀' + Cn.mk ((star U).mulVec w.ofLp)).ofLp))))) = u := by
      simp only [Φinv]
      change (fun w => C87.exteriorMap (star U) ((star U).map conj)
        (C87.exteriorMap U (U.map conj)
          (u (z₀ + Cn.mk (U.mulVec (z₀' + Cn.mk ((star U).mulVec w.ofLp)).ofLp))))) = u
      simp_rw [hTinv_pt]
      exact pushforward_pullback_eq z₀ hU u
    rwa [hu_eq] at himp
  · intro hS k
    have himp := ckInterClosureW9_pullback_imp z₀ hU k S.isOpen_Ω isOpen_univ Φ u (hS k)
    rw [← hΩ, Set.preimage_univ] at himp
    exact himp

private theorem vanishesOutsideCompactInClosure_pullback_iff {n p q : ℕ} (S ST : Setting n)
    (z₀ : Cn n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (V : Set (Cn n)) (u : PQForm n p q) :
    VanishesOutsideCompactInClosure ST.Ω
        ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' V)
        (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ↔
      VanishesOutsideCompactInClosure S.Ω V u := by
  let e := unitaryAffineHomeo z₀ U hU
  have hcl : closure ST.Ω = e ⁻¹' closure S.Ω := by
    rw [hΩ]; exact (e.preimage_closure S.Ω).symm
  constructor
  · rintro ⟨K', hK'_cpt, hK'_sub, hK'_van⟩
    refine ⟨e '' K', hK'_cpt.image e.continuous, ?_, fun w hw hwnK => ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      have hmem := hK'_sub hz
      rw [hcl] at hmem
      exact ⟨hmem.1, hmem.2⟩
    · have heinv_mem : e.symm w ∈ closure ST.Ω := by
        rw [hcl, Set.mem_preimage, e.apply_symm_apply]; exact hw
      have heinv_nK : e.symm w ∉ K' := fun h => hwnK ⟨e.symm w, h, e.apply_symm_apply w⟩
      have h0 := hK'_van (e.symm w) heinv_mem heinv_nK
      change C87.exteriorMap U (U.map conj) (u (e (e.symm w))) = 0 at h0
      have hinv_u := pushforward_pullback_eq z₀ hU u
      have hpt := congrFun hinv_u w
      change C87.exteriorMap (star U) ((star U).map conj)
        (C87.exteriorMap U (U.map conj) (u (e (e.symm w)))) = u w at hpt
      rw [← hpt, h0, exteriorMap_zero']
  · rintro ⟨K, hK_cpt, hK_sub, hK_van⟩
    refine ⟨e.symm '' K, hK_cpt.image e.symm.continuous, ?_, fun z hz hznK => ?_⟩
    · rintro z ⟨w, hw, rfl⟩
      have hmem := hK_sub hw
      rw [hcl]
      exact ⟨by change e (e.symm w) ∈ V; rw [e.apply_symm_apply]; exact hmem.1,
        by change e (e.symm w) ∈ closure S.Ω; rw [e.apply_symm_apply]; exact hmem.2⟩
    · have he_mem : e z ∈ closure S.Ω := by rwa [hcl, Set.mem_preimage] at hz
      have he_nK : e z ∉ K := fun h => hznK ⟨e z, h, e.symm_apply_apply z⟩
      have h0 := hK_van (e z) he_mem he_nK
      change C87.exteriorMap U (U.map conj) (u (e z)) = 0
      rw [h0, exteriorMap_zero']

private theorem dot_unitary_transpose_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (α v : Fin n → ℂ) :
    (U.transpose.mulVec α) ⬝ᵥ ((star U * M * U).mulVec ((star U).mulVec v)) = α ⬝ᵥ M.mulVec v := by
  have h1 : U.transpose.mulVec α = Matrix.vecMul α U := by rw [Matrix.mulVec_transpose]
  have h2 : (star U * M * U).mulVec ((star U).mulVec v) = (star U).mulVec (M.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (star U * M) U (star U),
      Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mem_unitaryGroup_iff.mp hU, Matrix.vecMul_one]

private theorem covectorInnerAt_unitary {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hGU : IsUnit G) (α β : Cn n) :
    covectorInnerAt (U.transpose * G * U.map conj)
      (Cn.mk (U.transpose.mulVec α.ofLp)) (Cn.mk (U.transpose.mulVec β.ofLp)) =
      covectorInnerAt G α β := by
  simp only [covectorInnerAt, C87.metricInnerAt, unitary_conj_inv hU hGU,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have hB : (U.map conj).transpose = star U := by ext i j; simp [Matrix.star_apply]
  rw [hB]
  have hdot : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (X Y : Fin n → ℂ),
      (∑ j, ∑ k, M j k * X j * conj (Y k)) =
        X ⬝ᵥ M.mulVec (fun k => conj (Y k)) := fun M X Y => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  trans (U.transpose.mulVec α.ofLp) ⬝ᵥ
      ((star U * (G⁻¹.transpose * U)).mulVec (fun k => conj (U.transpose.mulVec β.ofLp k)))
  · exact hdot (star U * (G⁻¹.transpose * U)) (U.transpose.mulVec α.ofLp) (U.transpose.mulVec β.ofLp)
  · have hconj_v : (fun k => conj (U.transpose.mulVec β.ofLp k)) =
        (star U).mulVec (fun b => conj (β.ofLp b)) := by
      funext k
      simp [Matrix.mulVec, dotProduct, map_sum, Matrix.star_apply]
    rw [← Matrix.mul_assoc (star U) G⁻¹.transpose U, hconj_v,
      dot_unitary_transpose_mulVec U hU G⁻¹.transpose α.ofLp (fun b => conj (β.ofLp b))]
    exact (hdot G⁻¹.transpose α.ofLp β.ofLp).symm

private theorem covectorNormAt_unitary {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hGU : IsUnit G) (α : Cn n) :
    covectorNormAt (U.transpose * G * U.map conj) (Cn.mk (U.transpose.mulVec α.ofLp)) =
      covectorNormAt G α := by
  simp only [covectorNormAt, C87.metricNormAt, C87.metricNormSqAt]
  change √(covectorInnerAt (U.transpose * G * U.map conj)
    (Cn.mk (U.transpose.mulVec α.ofLp)) (Cn.mk (U.transpose.mulVec α.ofLp))).re =
    √(covectorInnerAt G α α).re
  rw [covectorInnerAt_unitary hU hGU α α]

private theorem delR_unitary {n : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) (z : Cn n) :
    delR ST z = Cn.mk (U.transpose.mulVec (delR S (z₀ + Cn.mk (U.mulVec z.ofLp))).ofLp) := by
  ext i
  change dz i (cplx ST.r) z =
    ∑ j : Fin n, U.transpose i j * dz j (cplx S.r) (z₀ + Cn.mk (U.mulVec z.ofLp))
  have hcplx : cplx ST.r = fun x => cplx S.r (z₀ + Cn.mk (U.mulVec x.ofLp)) := by
    funext x; simp [cplx, hr]
  rw [hcplx, dz_comp_unitaryAffine z₀ hU]
  rfl

private theorem delRNorm_unitary {n : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {z : Cn n} (hz : z₀ + Cn.mk (U.mulVec z.ofLp) ∈ S.Nhd) :
    delRNorm ST z = delRNorm S (z₀ + Cn.mk (U.mulVec z.ofLp)) := by
  have hGU : IsUnit (S.G (z₀ + Cn.mk (U.mulVec z.ofLp))) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact S.isUnit_det_G hz
  simp only [delRNorm, hG, delR_unitary S ST z₀ U hU hr z]
  exact covectorNormAt_unitary hU hGU (delR S (z₀ + Cn.mk (U.mulVec z.ofLp)))

private theorem isOrthonormalCoframeAt_unitary {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hGU : IsUnit G) (om : Fin n → Cn n) :
    IsOrthonormalCoframeAt (U.transpose * G * U.map conj)
        (fun a => Cn.mk (U.transpose.mulVec (om a).ofLp)) ↔
      IsOrthonormalCoframeAt G om := by
  simp only [IsOrthonormalCoframeAt, covectorInnerAt_unitary hU hGU]

private theorem transpose_mulVec_smul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (x : Cn n) :
    c • Cn.mk (U.transpose.mulVec x.ofLp) = Cn.mk (U.transpose.mulVec (c • x).ofLp) := by
  ext i
  change c * U.transpose.mulVec x.ofLp i = U.transpose.mulVec (c • x.ofLp) i
  rw [Matrix.mulVec_smul]
  rfl

private theorem isAdaptedCoframeAt_unitary {n : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {z : Cn n} (hz : z₀ + Cn.mk (U.mulVec z.ofLp) ∈ S.Nhd) (om : Fin n → Cn n) :
    IsAdaptedCoframeAt ST z (fun a => Cn.mk (U.transpose.mulVec (om a).ofLp)) ↔
      IsAdaptedCoframeAt S (z₀ + Cn.mk (U.mulVec z.ofLp)) om := by
  let w := z₀ + Cn.mk (U.mulVec z.ofLp)
  have hGU : IsUnit (S.G w) := by rw [Matrix.isUnit_iff_isUnit_det]; exact S.isUnit_det_G hz
  have hnorm_idx : ST.normalIdx = S.normalIdx := Fin.ext rfl
  simp only [IsAdaptedCoframeAt, hG]
  rw [isOrthonormalCoframeAt_unitary hU hGU om,
    delRNorm_unitary S ST z₀ U hU hr hG hz, delR_unitary S ST z₀ U hU hr z,
    hnorm_idx, transpose_mulVec_smul]
  refine and_congr Iff.rfl ?_
  constructor
  · intro heq
    have hL : (star U).transpose * U.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.transpose_one]
    have hvec : U.transpose.mulVec (om S.normalIdx).ofLp =
        U.transpose.mulVec (((delRNorm S w : ℂ)⁻¹ • delR S w).ofLp) :=
      funext fun i => congrArg (fun v : Cn n => v.ofLp i) heq
    have h2 := congrArg ((star U).transpose.mulVec) hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    ext i
    exact congrFun h2 i
  · intro heq
    rw [heq]

private theorem coframeCoeff_unitary {n p q : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (om : Fin n → Cn n) (f : FormFiber n p q) :
    coframeCoeff (fun a => Cn.mk (U.transpose.mulVec (om a).ofLp))
      (C87.exteriorMap U (U.map conj) f) = coframeCoeff om f := by
  let om' : Fin n → Cn n := fun a => Cn.mk (U.transpose.mulVec (om a).ofLp)
  have hmat : coframeMatrix om' = coframeMatrix om * U := by
    ext a i
    simp only [om', coframeMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinv_U : U⁻¹ = star U := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hU)
  have hframe : C87.frameMatrix (dualFrameAt om') = star U * C87.frameMatrix (dualFrameAt om) := by
    rw [frameMatrix_dualFrameAt, frameMatrix_dualFrameAt, hmat, Matrix.mul_inv_rev, hinv_U]
  change C87.frameCoeff (dualFrameAt om') (C87.exteriorMap U (U.map conj) f) = _
  simp only [C87.frameCoeff, hframe]
  rw [C87.exteriorMap_comp]
  have hA : U * (star U * C87.frameMatrix (dualFrameAt om)) = C87.frameMatrix (dualFrameAt om) := by
    rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hB : U.map conj * (star U * C87.frameMatrix (dualFrameAt om)).map conj =
      (C87.frameMatrix (dualFrameAt om)).map conj := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp hU,
      C87.map_conj_one, Matrix.one_mul]
  rw [hA, hB]
  rfl

private theorem vanishesNormalAt_pullback_iff {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {z : Cn n} (hz : z₀ + Cn.mk (U.mulVec z.ofLp) ∈ S.Nhd) (f : FormFiber n p q) :
    VanishesNormalAt ST z (C87.exteriorMap U (U.map conj) f) ↔
      VanishesNormalAt S (z₀ + Cn.mk (U.mulVec z.ofLp)) f := by
  have hnorm_idx : ST.normalIdx = S.normalIdx := Fin.ext rfl
  let pushC : (Fin n → Cn n) → (Fin n → Cn n) := fun om a => Cn.mk (U.transpose.mulVec (om a).ofLp)
  let pullC : (Fin n → Cn n) → (Fin n → Cn n) :=
    fun om' a => Cn.mk ((star U).transpose.mulVec (om' a).ofLp)
  have hpush_pull : ∀ om', pushC (pullC om') = om' := fun om' => by
    funext a
    ext i
    change (U.transpose.mulVec ((star U).transpose.mulVec (om' a).ofLp)) i = (om' a).ofLp i
    have h1 : U.transpose * (star U).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.transpose_one]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  constructor
  · intro hST om hom I J hmem
    have hom' : IsAdaptedCoframeAt ST z (pushC om) :=
      (isAdaptedCoframeAt_unitary S ST z₀ U hU hr hG hz om).mpr hom
    have h0 := hST (pushC om) hom' I J (hnorm_idx ▸ hmem)
    simpa only [pushC, coframeCoeff_unitary U hU om f] using h0
  · intro hS om' hom' I J hmem
    have hom'_eq := hpush_pull om'
    have hom : IsAdaptedCoframeAt S (z₀ + Cn.mk (U.mulVec z.ofLp)) (pullC om') := by
      apply (isAdaptedCoframeAt_unitary S ST z₀ U hU hr hG hz (pullC om')).mp
      change IsAdaptedCoframeAt ST z (pushC (pullC om'))
      rwa [hom'_eq]
    have h0 := hS (pullC om') hom I J (hnorm_idx ▸ hmem)
    rw [← hom'_eq]
    simpa only [pushC, coframeCoeff_unitary U hU (pullC om') f] using h0

private theorem dpqW9_pullback_iff {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (V : Set (Cn n)) (u : PQForm n p q) :
    (fun z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ∈
        DpqW9 ST ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' V) p q ↔
      u ∈ DpqW9 S V p q := by
  let e := unitaryAffineHomeo z₀ U hU
  have hfr : frontier ST.Ω = e ⁻¹' frontier S.Ω := by
    rw [hΩ]; exact (e.preimage_frontier S.Ω).symm
  constructor
  · rintro ⟨hq1, hqn, hsm, hvan, hnorm⟩
    refine ⟨hq1, hqn,
      (smoothOnClosureW9_pullback_iff S ST z₀ U hU hΩ u).mp hsm,
      (vanishesOutsideCompactInClosure_pullback_iff S ST z₀ U hU hΩ V u).mp hvan,
      fun w ⟨hw_fr, hwV⟩ => ?_⟩
    have hz_mem : e.symm w ∈ frontier ST.Ω ∩ (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' V := by
      rw [hfr]
      exact ⟨by change e (e.symm w) ∈ frontier S.Ω; rw [e.apply_symm_apply]; exact hw_fr,
        by change e (e.symm w) ∈ V; rw [e.apply_symm_apply]; exact hwV⟩
    have hstep := hnorm (e.symm w) hz_mem
    have heq_w : z₀ + Cn.mk (U.mulVec (e.symm w).ofLp) = w := e.apply_symm_apply w
    have hzNhd : z₀ + Cn.mk (U.mulVec (e.symm w).ofLp) ∈ S.Nhd := by
      rw [heq_w]; exact S.frontier_sub_Nhd hw_fr
    have hvn := (vanishesNormalAt_pullback_iff S ST z₀ U hU hr hG hzNhd
      (u (z₀ + Cn.mk (U.mulVec (e.symm w).ofLp)))).mp hstep
    rwa [heq_w] at hvn
  · rintro ⟨hq1, hqn, hsm, hvan, hnorm⟩
    refine ⟨hq1, hqn,
      (smoothOnClosureW9_pullback_iff S ST z₀ U hU hΩ u).mpr hsm,
      (vanishesOutsideCompactInClosure_pullback_iff S ST z₀ U hU hΩ V u).mpr hvan,
      fun z ⟨hz_fr, hzV⟩ => ?_⟩
    have hw_fr : e z ∈ frontier S.Ω := by rwa [hfr, Set.mem_preimage] at hz_fr
    exact (vanishesNormalAt_pullback_iff S ST z₀ U hU hr hG (S.frontier_sub_Nhd hw_fr) (u (e z))).mpr
      (hnorm (e z) ⟨hw_fr, hzV⟩)

private theorem dpqW9_image_eq {n p q : ℕ} (S ST : Setting n) (z₀ : Cn n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hr : ST.r = S.r ∘ fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp))
    (hG : ST.G = fun z => U.transpose * S.G (z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (V : Set (Cn n)) :
    (fun (u : PQForm n p q) z => C87.exteriorMap U (U.map conj) (u (z₀ + Cn.mk (U.mulVec z.ofLp)))) ''
        DpqW9 S V p q =
      DpqW9 ST ((fun z : Cn n => z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' V) p q := by
  ext ϕ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (dpqW9_pullback_iff S ST z₀ U hU hΩ hr hG V u).mpr hu
  · intro hϕ
    let u : PQForm n p q := fun w => C87.exteriorMap (star U) ((star U).map conj)
      (ϕ (Cn.mk ((star U).mulVec (w - z₀).ofLp)))
    refine ⟨u, ?_, pullback_pushforward_eq z₀ hU ϕ⟩
    rw [← dpqW9_pullback_iff S ST z₀ U hU hΩ hr hG V u, pullback_pushforward_eq z₀ hU ϕ]
    exact hϕ

private noncomputable def pullbackAdmissibleSystem {n : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hz₀_ST : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp))
    (hNhd : ST.Nhd = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Nhd)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (sys : AdmissibleSystem S) : AdmissibleSystem ST :=
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  let Tinv : Cn n → Cn n := fun w => Cn.mk ((star U).mulVec (w - S.z₀).ofLp)
  let e := unitaryAffineHomeo S.z₀ U hU
  let UT_CLM : Cn n →L[ℝ] Cn n := (unitaryLIE_R U.transpose (by
    rw [Matrix.mem_unitaryGroup_iff]
    have hst : star U.transpose = (star U).transpose := by ext i j; simp [Matrix.star_apply]
    rw [hst, ← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU,
      Matrix.transpose_one])).toContinuousLinearEquiv
  have him_eq : (sys.Ψ ∘ T) '' (T ⁻¹' sys.Uc) = sys.Ψ '' sys.Uc := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨T z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hTTinv : T (Tinv w) = w := unitaryAffine_right_inv S.z₀ hU w
      refine ⟨Tinv w, ?_, by change sys.Ψ (T (Tinv w)) = sys.Ψ w; rw [hTTinv]⟩
      change T (Tinv w) ∈ sys.Uc
      rw [hTTinv]
      exact hw
  { Uc := T ⁻¹' sys.Uc
    Ψ := sys.Ψ ∘ T
    Ψinv := Tinv ∘ sys.Ψinv
    coframe := fun a z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)
    isOpen_Uc := sys.isOpen_Uc.preimage e.continuous
    z₀_mem_Uc := by
      rw [hz₀_ST, Set.mem_preimage]
      have hT0 : T 0 = S.z₀ := by ext i; simp [T]
      rw [hT0]
      exact sys.z₀_mem_Uc
    Uc_sub_Vr := fun z hz => by rw [hVr]; exact sys.Uc_sub_Vr hz
    Uc_sub_Nhd := fun z hz => by rw [hNhd]; exact sys.Uc_sub_Nhd hz
    isOpen_image := by rw [him_eq]; exact sys.isOpen_image
    smooth_Ψ := sys.smooth_Ψ.comp (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _)
    smooth_Ψinv := by
      rw [him_eq]
      exact (contDiff_unitaryAffineInv S.z₀ hU).contDiffOn.comp sys.smooth_Ψinv fun _ _ => Set.mem_univ _
    left_inv := fun z hz => by
      change Tinv (sys.Ψinv (sys.Ψ (T z))) = z
      rw [sys.left_inv (T z) hz]
      exact unitaryAffine_left_inv S.z₀ hU z
    last_eq_r := fun z hz => by
      change (sys.Ψ (T z)).2 = ST.r z
      rw [sys.last_eq_r (T z) hz, hr]
      rfl
    smooth_coframe := fun a => by
      have hcd : ContDiffOn ℝ ∞ (fun z => sys.coframe a (T z)) (T ⁻¹' sys.Uc) :=
        (sys.smooth_coframe a).comp (contDiff_unitaryAffine S.z₀ hU).contDiffOn (Set.mapsTo_preimage _ _)
      have hlin : (fun z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)) =
          fun z => UT_CLM (sys.coframe a (T z)) := rfl
      rw [hlin]
      exact UT_CLM.contDiff.comp_contDiffOn hcd
    orthonormal_coframe := fun z hz => by
      have hGU : IsUnit (S.G (T z)) := by
        rw [Matrix.isUnit_iff_isUnit_det]
        exact S.isUnit_det_G (sys.Uc_sub_Nhd hz)
      rw [hG]
      exact (isOrthonormalCoframeAt_unitary hU hGU _).mpr (sys.orthonormal_coframe (T z) hz)
    normal_coframe := fun z hz => by
      have hzNhd : T z ∈ S.Nhd := sys.Uc_sub_Nhd hz
      have hnorm_idx : ST.normalIdx = S.normalIdx := Fin.ext rfl
      rw [hnorm_idx, delRNorm_unitary S ST S.z₀ U hU hr hG hzNhd,
        delR_unitary S ST S.z₀ U hU hr z, transpose_mulVec_smul]
      dsimp only
      rw [sys.normal_coframe (T z) hz] }

private theorem tildeCoeff_pullback {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hz₀_ST : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp))
    (hNhd : ST.Nhd = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Nhd)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (sys : AdmissibleSystem S) (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q)
    (y : C87.ChartSpace n) :
    tildeCoeff (pullbackAdmissibleSystem S ST U hU hz₀_ST hVr hr hNhd hG sys)
        (fun z => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) I J y =
      tildeCoeff sys u I J y := by
  classical
  let sysT := pullbackAdmissibleSystem S ST U hU hz₀_ST hVr hr hNhd hG sys
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  let Tinv : Cn n → Cn n := fun w => Cn.mk ((star U).mulVec (w - S.z₀).ofLp)
  have him_eq : sysT.Ψ '' sysT.Uc = sys.Ψ '' sys.Uc := by
    ext y'
    change y' ∈ (sys.Ψ ∘ T) '' (T ⁻¹' sys.Uc) ↔ y' ∈ sys.Ψ '' sys.Uc
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨T z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hTTinv : T (Tinv w) = w := unitaryAffine_right_inv S.z₀ hU w
      refine ⟨Tinv w, ?_, by change sys.Ψ (T (Tinv w)) = sys.Ψ w; rw [hTTinv]⟩
      change T (Tinv w) ∈ sys.Uc
      rw [hTTinv]
      exact hw
  change (if y ∈ sysT.Ψ '' sysT.Uc ∧ y.2 ≤ 0 then
      sysT.coeffIJ (fun z => C87.exteriorMap U (U.map conj) (u (T z))) I J (sysT.Ψinv y) else 0) =
    if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then sys.coeffIJ u I J (sys.Ψinv y) else 0
  rw [him_eq]
  split_ifs with hcond
  · have hΨinv_eq : sysT.Ψinv y = Tinv (sys.Ψinv y) := rfl
    have hT_inv : T (sysT.Ψinv y) = sys.Ψinv y := by
      rw [hΨinv_eq]
      exact unitaryAffine_right_inv S.z₀ hU (sys.Ψinv y)
    have hcoeff_eq : ∀ w : Cn n,
        sysT.coeffIJ (fun z => C87.exteriorMap U (U.map conj) (u (T z))) I J w =
          sys.coeffIJ u I J (T w) := fun w => by
      change (coframeCoeff (fun a => Cn.mk (U.transpose.mulVec (sys.coframe a (T w)).ofLp))
        (C87.exteriorMap U (U.map conj) (u (T w)))).coeff I J =
        (coframeCoeff (fun a => sys.coframe a (T w)) (u (T w))).coeff I J
      rw [coframeCoeff_unitary U hU]
    rw [hcoeff_eq (sysT.Ψinv y), hT_inv]
  · rfl

private theorem tangentialNorm_pullback {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hz₀_ST : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp))
    (hNhd : ST.Nhd = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Nhd)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    tangentialNorm (pullbackAdmissibleSystem S ST U hU hz₀_ST hVr hr hNhd hG sys) s
        (fun z => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) =
      tangentialNorm sys s u := by
  simp only [tangentialNorm, tangentialNormSq]
  congr 1
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  congr 1
  funext y
  exact tildeCoeff_pullback S ST U hU hz₀_ST hVr hr hNhd hG sys u I J y

private theorem l2NormSq_congr_Omega {n p q : ℕ} (S : Setting n) {u v : PQForm n p q}
    (huv : ∀ z ∈ S.Ω, u z = v z) : S.l2NormSq u = S.l2NormSq v := by
  simp only [Setting.l2NormSq]
  exact MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => by
    rw [huv z hz]

private theorem classicalEnergy_pullback_of_mem_DpqW9 {n p q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {V : Set (Cn n)} {u : PQForm n p q} (hu : u ∈ DpqW9 S V p q) :
    ST.classicalEnergy (fun z => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec z.ofLp)))) =
      S.classicalEnergy u := by
  let pullback_u : PQForm n p q := fun z => C87.exteriorMap U (U.map conj) (u (S.z₀ + Cn.mk (U.mulVec z.ofLp)))
  have hsm : SmoothUpToBoundaryW9 S.Ω Set.univ u := hu.2.2.1
  have hdbar_eq : ∀ z ∈ ST.Ω, ST.dbar pullback_u z =
      C87.exteriorMap U (U.map conj) (S.dbar u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) := fun z hz => by
    have hzcl : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ Set.univ ∩ closure S.Ω := by
      rw [hΩ] at hz
      exact ⟨Set.mem_univ _, subset_closure hz⟩
    exact (dbar_pullback_smoothUpToBoundaryW9 S ST U hU hΩ isOpen_univ hsm hzcl).symm
  have hvart_eq : ∀ z ∈ ST.Ω, ST.vartheta pullback_u z =
      C87.exteriorMap U (U.map conj) (S.vartheta u (S.z₀ + Cn.mk (U.mulVec z.ofLp))) := fun z hz => by
    have hzcl : S.z₀ + Cn.mk (U.mulVec z.ofLp) ∈ Set.univ ∩ closure S.Ω := by
      rw [hΩ] at hz
      exact ⟨Set.mem_univ _, subset_closure hz⟩
    exact (vartheta_pullback_smoothUpToBoundaryW9 S ST U hU hΩ hG isOpen_univ hsm hzcl).symm
  simp only [Setting.classicalEnergy]
  rw [l2NormSq_congr_Omega ST hdbar_eq,
    l2NormSq_pullback_eq S ST S.z₀ U hU hΩ hG (S.dbar u),
    l2NormSq_congr_Omega ST hvart_eq,
    l2NormSq_pullback_eq S ST S.z₀ U hU hΩ hG (S.vartheta u),
    l2NormSq_pullback_eq S ST S.z₀ U hU hΩ hG u]

private theorem subellipticOn_pullback {n p q : ℕ} {ε Csub : ℝ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΩ : ST.Ω = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hz₀_ST : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp))
    (hNhd : ST.Nhd = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Nhd)
    (hG : ST.G = fun z => U.transpose * S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    (sys : AdmissibleSystem S) (V : Set (Cn n))
    (hsub : SubellipticOn S sys V p q ε Csub) :
    SubellipticOn ST (pullbackAdmissibleSystem S ST U hU hz₀_ST hVr hr hNhd hG sys)
      ((fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' V) p q ε Csub := by
  let sysT := pullbackAdmissibleSystem S ST U hU hz₀_ST hVr hr hNhd hG sys
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  let Tinv : Cn n → Cn n := fun w => Cn.mk ((star U).mulVec (w - S.z₀).ofLp)
  refine ⟨?_, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.1.preimage (contDiff_unitaryAffine S.z₀ hU).continuous,
    fun z hz => hsub.2.2.2.2.2.2.2.1 hz, fun ϕ hϕ => ?_⟩
  · rw [hz₀_ST, Set.mem_preimage]
    have hT0 : T 0 = S.z₀ := by ext i; simp [T]
    change T 0 ∈ V
    rw [hT0]
    exact hsub.1
  · let u : PQForm n p q := fun w => C87.exteriorMap (star U) ((star U).map conj) (ϕ (Tinv w))
    have hϕ_eq : (fun z => C87.exteriorMap U (U.map conj) (u (T z))) = ϕ :=
      pullback_pushforward_eq S.z₀ hU ϕ
    have hu_mem : u ∈ DpqW9 S V p q := by
      rw [← dpqW9_pullback_iff S ST S.z₀ U hU hΩ hr hG V u, hϕ_eq]
      exact hϕ
    have htan : tangentialNormSq sysT ε ϕ = tangentialNormSq sys ε u := by
      have h := tangentialNorm_pullback S ST U hU hz₀_ST hVr hr hNhd hG sys ε u
      rw [hϕ_eq] at h
      have hsq := congrArg (fun x : ENNReal => x ^ (2 : ℝ)) h
      simpa only [tangentialNorm, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hsq
    have henergy : ST.classicalEnergy ϕ = S.classicalEnergy u := by
      rw [← hϕ_eq]
      exact classicalEnergy_pullback_of_mem_DpqW9 S ST U hU hΩ hG hu_mem
    rw [htan, henergy]
    exact hsub.2.2.2.2.2.2.2.2 u hu_mem

/-! ### 6. Normalized holomorphic families and full Setting construction -/

private noncomputable def unitaryCLM_C {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) : Cn n →L[ℂ] Cn n :=
  LinearMap.mkContinuous
    { toFun := fun v => Cn.mk (A.mulVec v.ofLp)
      map_add' := fun v w => by
        ext i; change (A.mulVec (v.ofLp + w.ofLp)) i = _; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by
        ext i; change (A.mulVec (c • v.ofLp)) i = _; simp [Matrix.mulVec_smul] }
    1
    (fun v => by
      change ‖Cn.mk (A.mulVec v.ofLp)‖ ≤ 1 * ‖v‖
      rw [norm_mulVec_of_unitary hA v, one_mul])

private theorem normalizedFamily_pullback {n q : ℕ} (S ST : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hz₀_ST : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp))
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (hf : S.NormalizedFamily q S_idx g C₀ c₀ C₁ η) :
    ST.NormalizedFamily q S_idx
        (fun σ x => Cn.mk ((star U).mulVec (g σ x - S.z₀).ofLp))
        C₀ (c₀ * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) C₁ η := by
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  let Tinv : Cn n → Cn n := fun w => Cn.mk ((star U).mulVec (w - S.z₀).ofLp)
  have hU_star : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := unitary_star_mem hU
  let L_C : Cn n →L[ℂ] Cn n := unitaryCLM_C (star U) hU_star
  have hTinv_eq : ∀ w : Cn n, Tinv w = L_C (w - S.z₀) := fun _ => rfl
  have hc₀_pos : 0 < c₀ * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_pos hf.c₀_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hf.hq_le)) _)
  refine ⟨hf.hq_pos, hf.hq_le, hf.η_pos, hf.C₀_pos, hc₀_pos, hf.C₁_pos,
    hf.index_subset, hf.zero_mem_closure, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have hdiff_Tinv : Differentiable ℂ Tinv := fun w =>
      (L_C.differentiableAt.comp w ((differentiableAt_id).sub (differentiableAt_const S.z₀)))
    exact hdiff_Tinv.comp_differentiableOn (hf.holo σ hσ)
  · intro σ hσ x hx
    have hg_at : DifferentiableAt ℂ (g σ) x :=
      (hf.holo σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    have hsub : HasFDerivAt (fun w : Cn n => L_C (w - S.z₀)) L_C (g σ x) := by
      have h1 : HasFDerivAt (fun w : Cn n => L_C (w - S.z₀))
          (L_C.comp (ContinuousLinearMap.id ℂ (Cn n))) (g σ x) :=
        L_C.hasFDerivAt.comp (g σ x) ((hasFDerivAt_id (g σ x)).sub_const S.z₀)
      rwa [ContinuousLinearMap.comp_id] at h1
    have hcomp : HasFDerivAt (fun y => Tinv (g σ y)) (L_C.comp (fderiv ℂ (g σ) x)) x :=
      hsub.comp x hg_at.hasFDerivAt
    change ‖fderiv ℂ (fun y => Tinv (g σ y)) x‖ ≤ C₀
    rw [hcomp.fderiv]
    calc ‖L_C.comp (fderiv ℂ (g σ) x)‖
        ≤ ‖L_C‖ * ‖fderiv ℂ (g σ) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C₀ := mul_le_mul (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
          (hf.fderiv_le σ hσ x hx) (norm_nonneg _) (by norm_num)
      _ = C₀ := one_mul _
  · intro σ hσ
    have hσ_pos : 0 < σ := (hf.index_subset hσ).1
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
    have hg_0 : DifferentiableAt ℂ (g σ) 0 :=
      (hf.holo σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hg_R : DifferentiableAt ℝ (g σ) 0 := hg_0.restrictScalars ℝ
    let pk : Fin n → (Cn n →L[ℝ] ℂ) := fun k =>
      LinearMap.mkContinuous
        { toFun := fun v => v.ofLp k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun v => by change ‖v.ofLp k‖ ≤ 1 * ‖v‖; rw [one_mul]; exact PiLp.norm_apply_le v k)
    have hcomp_R0 : ∀ k : Fin n, DifferentiableAt ℝ (fun x => (g σ x).ofLp k) 0 := fun k => by
      change DifferentiableAt ℝ (fun x => (pk k) (g σ x)) 0
      exact (pk k).differentiableAt.comp 0 hg_R
    have hcomp_R : ∀ k : Fin n, DifferentiableAt ℝ (fun x => (g σ x).ofLp k - S.z₀.ofLp k) 0 := fun k =>
      (hcomp_R0 k).sub_const (S.z₀.ofLp k)
    have hdz_sub : ∀ k : Fin n, ∀ j : Fin q,
        dz j (fun x => (g σ x).ofLp k - S.z₀.ofLp k) 0 = dz j (fun x => (g σ x).ofLp k) 0 := fun k j => by
      have hfd_sub : fderiv ℝ (fun x => (g σ x).ofLp k - S.z₀.ofLp k) 0 =
          fderiv ℝ (fun x => (g σ x).ofLp k) 0 := by
        rw [((hcomp_R0 k).hasFDerivAt.sub_const (S.z₀.ofLp k)).fderiv,
          (hcomp_R0 k).hasFDerivAt.fderiv]
      change dzOfFDeriv (fderiv ℝ (fun x => (g σ x).ofLp k - S.z₀.ofLp k) 0) (Cn.e j) =
        dzOfFDeriv (fderiv ℝ (fun x => (g σ x).ofLp k) 0) (Cn.e j)
      rw [hfd_sub]
    have hjac : holJacMatrix (fun x => Tinv (g σ x)) 0 = (star U) * holJacMatrix (g σ) 0 := by
      ext i j
      simp only [holJacMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hfun : (fun x => (Tinv (g σ x)).ofLp i) =
          fun x => ∑ k : Fin n, (star U) i k * ((g σ x).ofLp k - S.z₀.ofLp k) := by
        funext x
        change ((star U).mulVec (g σ x - S.z₀).ofLp) i = _
        simp [Matrix.mulVec, dotProduct]
      rw [hfun, dz_sum_const_mul Finset.univ _ _ j 0 (fun k _ => hcomp_R k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdz_sub k j]
    obtain ⟨i₀, hi₀_mono, hci₀⟩ := hf.exists_minor σ hσ
    let J : Matrix (Fin n) (Fin q) ℂ := holJacMatrix (g σ) 0
    have hsq : c₀ ^ 2 ≤ ∑ I : MultiIdx n q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 :=
      (Standard.Algebra.sq_le_sum_norm_sq_minors_of_minor_ge J hi₀_mono hf.c₀_pos.le hci₀).1
    have hUU : (star U).conjTranspose * star U = 1 := by
      rw [← Matrix.star_eq_conjTranspose, star_star]
      exact Matrix.mem_unitaryGroup_iff.mp hU
    have hsum_eq := (Standard.Algebra.sum_norm_sq_minors_mul_of_conjTranspose_mul_self hUU J).2
    have hsq' : c₀ ^ 2 ≤ ∑ I : MultiIdx n q, ‖(((star U) * J).submatrix I.toTuple id).det‖ ^ 2 := by
      rw [hsum_eq]; exact hsq
    obtain ⟨I, hI⟩ := Standard.Algebra.exists_minor_ge_of_sum_norm_sq_ge hf.hq_le ((star U) * J)
      hf.c₀_pos.le hsq'
    refine ⟨I.toTuple, (I.1.orderEmbOfFin _).strictMono, ?_⟩
    change c₀ * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ‖((holJacMatrix (fun x => Tinv (g σ x)) 0).submatrix I.toTuple id).det‖
    rw [hjac]
    exact hI
  · rw [hz₀_ST]
    have hTinv_z₀ : Tinv S.z₀ = 0 := by ext i; simp [Tinv]
    rw [← hTinv_z₀]
    exact (L_C.continuous.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      hf.approaches
  · obtain ⟨σ₀, hσ₀_pos, hcon⟩ := hf.contact
    refine ⟨σ₀, hσ₀_pos, fun σ hσ hσ_le => ?_⟩
    obtain ⟨himg, hbd⟩ := hcon σ hσ hσ_le
    refine ⟨?_, fun x hx => ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hVr, Set.mem_preimage]
      have heq : T (Tinv (g σ x)) = g σ x := unitaryAffine_right_inv S.z₀ hU (g σ x)
      dsimp only [T, Tinv] at heq ⊢
      rw [heq]
      exact himg ⟨x, hx, rfl⟩
    · rw [hr, Function.comp_apply, unitaryAffine_right_inv S.z₀ hU (g σ x)]
      exact hbd x hx

private noncomputable def unitaryPullbackSetting {n : ℕ} (S : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Setting n :=
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  let e := unitaryAffineHomeo S.z₀ U hU
  { hn := S.hn
    Ω := T ⁻¹' S.Ω
    isOpen_Ω := S.isOpen_Ω.preimage (contDiff_unitaryAffine S.z₀ hU).continuous
    hasSmoothBoundary_Ω := hasSmoothBoundary_preimage_unitaryAffine S.z₀ hU S.hasSmoothBoundary_Ω
    D := S.D + ‖S.z₀‖
    D_pos := add_pos_of_pos_of_nonneg S.D_pos (norm_nonneg _)
    Ω_sub_ball := fun z hz => by
      have hTz : ‖T z‖ < S.D := by
        simpa [Metric.mem_ball, dist_zero_right] using S.Ω_sub_ball hz
      have hsub : Cn.mk (U.mulVec z.ofLp) = T z - S.z₀ := by
        ext i; simp [T]
      have hnz : ‖z‖ = ‖T z - S.z₀‖ := by
        rw [← hsub]
        exact (norm_mulVec_of_unitary hU z).symm
      rw [Metric.mem_ball, dist_zero_right, hnz]
      have htri : ‖T z - S.z₀‖ ≤ ‖T z‖ + ‖S.z₀‖ := norm_sub_le (T z) S.z₀
      linarith
    z₀ := 0
    hz₀ := by
      change (0 : Cn n) ∈ frontier (e ⁻¹' S.Ω)
      rw [← e.preimage_frontier S.Ω, Set.mem_preimage]
      have he0 : e 0 = S.z₀ := by ext i; simp [e, unitaryAffineHomeo]
      rw [he0]
      exact S.hz₀
    Vr := T ⁻¹' S.Vr
    z₀_mem_Vr := by
      have hT0 : T 0 = S.z₀ := by ext i; simp [T]
      change T 0 ∈ S.Vr
      rw [hT0]
      exact S.z₀_mem_Vr
    r := S.r ∘ T
    isDefining_r := isDefiningOn_preimage_unitaryAffine S.z₀ hU S.isDefining_r
    pseudoconvex_Ω := isLeviPseudoconvex_preimage_unitaryAffine S.z₀ hU S.pseudoconvex_Ω
    Nhd := T ⁻¹' S.Nhd
    isOpen_Nhd := S.isOpen_Nhd.preimage (contDiff_unitaryAffine S.z₀ hU).continuous
    closure_sub_Nhd := by
      change closure (e ⁻¹' S.Ω) ⊆ e ⁻¹' S.Nhd
      rw [← e.preimage_closure S.Ω]
      exact Set.preimage_mono S.closure_sub_Nhd
    G := fun z => U.transpose * S.G (T z) * U.map conj
    smooth_G := fun j k => by
      have hG_entry : (fun z => (U.transpose * S.G (T z) * U.map conj) j k) =
          fun z => ∑ a : Fin n, ∑ b : Fin n, (U a j * conj (U b k)) • S.G (T z) a b := by
        funext z
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul,
          Finset.sum_mul]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hG_entry]
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
      exact ((S.smooth_G a b).comp (contDiff_unitaryAffine S.z₀ hU).contDiffOn
        (Set.mapsTo_preimage _ _)).const_smul (U a j * conj (U b k))
    posDef_G := fun z hz => posDef_conj_unitary hU (S.posDef_G (T z) hz) }

end UnitaryPullbackHelpers

/-- [c83:aux:W9-pullback] Invariance of the W9 domain setting, `L²` space, `∂̄`, `∂̄*_g`, `ϑ_g`, `𝒟^{p,q}(V)`, admissible systems, tangential norms, subelliptic estimates, and normalized holomorphic families under a unitary affine map `T(z) = z_0 + U z`. -/
theorem unitaryPullback {n : ℕ} (S : Setting n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    let T (z : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec z.ofLp)
    let Tinv (w : Cn n) : Cn n := Cn.mk ((star U).mulVec (w - S.z₀).ofLp)
    let pullbackForm {p q : ℕ} (u : PQForm n p q) : PQForm n p q :=
      fun z => C87.exteriorMap U (U.map conj) (u (T z))
    let pushforwardForm {p q : ℕ} (v : PQForm n p q) : PQForm n p q :=
      fun w => C87.exteriorMap (star U) ((star U).map conj) (v (Tinv w))
    (∃ ST : Setting n,
      ST.Ω = T ⁻¹' S.Ω ∧
      ST.D = S.D + ‖S.z₀‖ ∧
      ST.z₀ = 0 ∧
      ST.Vr = T ⁻¹' S.Vr ∧
      ST.r = S.r ∘ T ∧
      ST.Nhd = T ⁻¹' S.Nhd ∧
      ST.G = fun z => U.transpose * S.G (T z) * U.map conj) ∧
    (∀ (ST : Setting n),
      ST.Ω = T ⁻¹' S.Ω →
      ST.z₀ = 0 →
      ST.Vr = T ⁻¹' S.Vr →
      ST.r = S.r ∘ T →
      ST.Nhd = T ⁻¹' S.Nhd →
      (ST.G = fun z => U.transpose * S.G (T z) * U.map conj) →
      (∀ {p q : ℕ}, bidegreeParameter n p q →
        (∀ u : PQForm n p q, pushforwardForm (pullbackForm u) = u) ∧
        (∀ v : PQForm n p q, pullbackForm (pushforwardForm v) = v) ∧
        (∀ u : PQForm n p q, MemL2Form ST (pullbackForm u) ↔ MemL2Form S u) ∧
        (∀ u w : PQForm n p q, ST.l2Inner (pullbackForm u) (pullbackForm w) = S.l2Inner u w) ∧
        (∀ u : PQForm n p q, ST.l2NormSq (pullbackForm u) = S.l2NormSq u) ∧
        (∀ {O : Set (Cn n)}, IsOpen O → ∀ u : PQForm n p q,
          (ContDiffOn ℝ ∞ u O →
            ∀ z ∈ T ⁻¹' O, pullbackForm (S.dbar u) z = ST.dbar (pullbackForm u) z) ∧
          (SmoothUpToBoundaryW9 S.Ω O u →
            ∀ z ∈ T ⁻¹' (O ∩ closure S.Ω),
              pullbackForm (S.dbar u) z = ST.dbar (pullbackForm u) z)) ∧
        (∀ (u : PQForm n p q) (g : PQForm n p (q + 1)),
          IsWeakDbar ST (pullbackForm u) (pullbackForm g) ↔ IsWeakDbar S u g) ∧
        (∀ u : PQForm n p q, pullbackForm u ∈ DomDbar ST p q ↔ u ∈ DomDbar S p q) ∧
        (∀ (u : PQForm n p q) (w : PQForm n p (q - 1)),
          IsDbarStar ST (pullbackForm u) (pullbackForm w) ↔ IsDbarStar S u w) ∧
        (∀ u : PQForm n p q, pullbackForm u ∈ DomDbarStar ST p q ↔ u ∈ DomDbarStar S p q) ∧
        (∀ {O : Set (Cn n)}, IsOpen O → ∀ u : PQForm n p q,
          (O ⊆ S.Nhd → ContDiffOn ℝ ∞ u O →
            ∀ z ∈ T ⁻¹' O, pullbackForm (S.vartheta u) z = ST.vartheta (pullbackForm u) z) ∧
          (SmoothUpToBoundaryW9 S.Ω O u →
            ∀ z ∈ T ⁻¹' (O ∩ closure S.Ω),
              pullbackForm (S.vartheta u) z = ST.vartheta (pullbackForm u) z)) ∧
        (∀ (V : Set (Cn n)) (u : PQForm n p q),
          pullbackForm u ∈ DpqW9 ST (T ⁻¹' V) p q ↔ u ∈ DpqW9 S V p q) ∧
        (∀ V : Set (Cn n), pullbackForm '' DpqW9 S V p q = DpqW9 ST (T ⁻¹' V) p q)) ∧
      (∀ sys : AdmissibleSystem S,
        ∃ sysT : AdmissibleSystem ST,
          sysT.Uc = T ⁻¹' sys.Uc ∧
          sysT.Ψ = sys.Ψ ∘ T ∧
          sysT.Ψinv = Tinv ∘ sys.Ψinv ∧
          (sysT.coframe = fun a z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)) ∧
          ∀ {p q : ℕ} (s : ℝ) (u : PQForm n p q),
            tangentialNorm sysT s (pullbackForm u) = tangentialNorm sys s u) ∧
      (∀ {p q : ℕ} {ε Csub : ℝ} (sys : AdmissibleSystem S) (V : Set (Cn n)),
        SubellipticOn S sys V p q ε Csub →
        ∃ sysT : AdmissibleSystem ST,
          sysT.Uc = T ⁻¹' sys.Uc ∧
          sysT.Ψ = sys.Ψ ∘ T ∧
          (sysT.coframe = fun a z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)) ∧
          SubellipticOn ST sysT (T ⁻¹' V) p q ε Csub) ∧
      (∀ {p q : ℕ} {ε : ℝ}, subelliptic S p q ε → subelliptic ST p q ε) ∧
      (∀ {q : ℕ} {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ},
        S.NormalizedFamily q S_idx g C₀ c₀ C₁ η →
        ST.NormalizedFamily q S_idx (fun σ x => Tinv (g σ x))
          C₀ (c₀ * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) C₁ η)) := by
  intro T Tinv pullbackForm pushforwardForm
  have hStep1_setting :
      ∃ ST : Setting n,
        ST.Ω = T ⁻¹' S.Ω ∧
        ST.D = S.D + ‖S.z₀‖ ∧
        ST.z₀ = 0 ∧
        ST.Vr = T ⁻¹' S.Vr ∧
        ST.r = S.r ∘ T ∧
        ST.Nhd = T ⁻¹' S.Nhd ∧
        ST.G = fun z => U.transpose * S.G (T z) * U.map conj :=
    ⟨unitaryPullbackSetting S U hU, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hStep1_setting, fun ST hΩ hSTz₀ hVr hr hNhd hG => ?_⟩
  have hStep2_pullback_inv : ∀ {p q : ℕ}, bidegreeParameter n p q →
      (∀ u : PQForm n p q, pushforwardForm (pullbackForm u) = u) ∧
      (∀ v : PQForm n p q, pullbackForm (pushforwardForm v) = v) := fun _ =>
    ⟨fun u => pushforward_pullback_eq S.z₀ hU u, fun v => pullback_pushforward_eq S.z₀ hU v⟩
  have hStep3_L2 : ∀ {p q : ℕ}, bidegreeParameter n p q →
      (∀ u : PQForm n p q, MemL2Form ST (pullbackForm u) ↔ MemL2Form S u) ∧
      (∀ u w : PQForm n p q, ST.l2Inner (pullbackForm u) (pullbackForm w) = S.l2Inner u w) ∧
      (∀ u : PQForm n p q, ST.l2NormSq (pullbackForm u) = S.l2NormSq u) := fun _ =>
    ⟨fun u => memL2Form_pullback_iff S ST S.z₀ U hU hΩ hG u,
      fun u w => l2Inner_pullback_eq S ST S.z₀ U hU hΩ hG u w,
      fun u => l2NormSq_pullback_eq S ST S.z₀ U hU hΩ hG u⟩
  have hStep4_dbar : ∀ {p q : ℕ}, bidegreeParameter n p q →
      ∀ {O : Set (Cn n)}, IsOpen O → ∀ u : PQForm n p q,
        (ContDiffOn ℝ ∞ u O →
          ∀ z ∈ T ⁻¹' O, pullbackForm (S.dbar u) z = ST.dbar (pullbackForm u) z) ∧
        (SmoothUpToBoundaryW9 S.Ω O u →
          ∀ z ∈ T ⁻¹' (O ∩ closure S.Ω),
            pullbackForm (S.dbar u) z = ST.dbar (pullbackForm u) z) := fun _ => fun {O} hO u =>
    ⟨fun hu z hz => dbar_pullback_contDiffOn S ST U hU hO hu hz,
      fun hu z hz => dbar_pullback_smoothUpToBoundaryW9 S ST U hU hΩ hO hu hz⟩
  have hStep5_weakDbar : ∀ {p q : ℕ}, bidegreeParameter n p q →
      (∀ (u : PQForm n p q) (g : PQForm n p (q + 1)),
        IsWeakDbar ST (pullbackForm u) (pullbackForm g) ↔ IsWeakDbar S u g) ∧
      (∀ u : PQForm n p q, pullbackForm u ∈ DomDbar ST p q ↔ u ∈ DomDbar S p q) := fun _ =>
    ⟨fun u g => isWeakDbar_pullback_iff S ST S.z₀ U hU hΩ hG u g,
      fun u => domDbar_pullback_iff S ST S.z₀ U hU hΩ hG u⟩
  have hStep6_dbarStar : ∀ {p q : ℕ}, bidegreeParameter n p q →
      (∀ (u : PQForm n p q) (w : PQForm n p (q - 1)),
        IsDbarStar ST (pullbackForm u) (pullbackForm w) ↔ IsDbarStar S u w) ∧
      (∀ u : PQForm n p q, pullbackForm u ∈ DomDbarStar ST p q ↔ u ∈ DomDbarStar S p q) := fun _ =>
    ⟨fun u w => isDbarStar_pullback_iff S ST S.z₀ U hU hΩ hG u w,
      fun u => domDbarStar_pullback_iff S ST S.z₀ U hU hΩ hG u⟩
  have hStep7_vartheta : ∀ {p q : ℕ}, bidegreeParameter n p q →
      ∀ {O : Set (Cn n)}, IsOpen O → ∀ u : PQForm n p q,
        (O ⊆ S.Nhd → ContDiffOn ℝ ∞ u O →
          ∀ z ∈ T ⁻¹' O, pullbackForm (S.vartheta u) z = ST.vartheta (pullbackForm u) z) ∧
        (SmoothUpToBoundaryW9 S.Ω O u →
          ∀ z ∈ T ⁻¹' (O ∩ closure S.Ω),
            pullbackForm (S.vartheta u) z = ST.vartheta (pullbackForm u) z) := fun _ => fun {O} hO u =>
    ⟨fun hON hu z hz => vartheta_pullback_contDiffOn S ST U hU hG hO hON hu hz,
      fun hu z hz => vartheta_pullback_smoothUpToBoundaryW9 S ST U hU hΩ hG hO hu hz⟩
  have hStep8_Dpq : ∀ {p q : ℕ}, bidegreeParameter n p q →
      (∀ (V : Set (Cn n)) (u : PQForm n p q),
        pullbackForm u ∈ DpqW9 ST (T ⁻¹' V) p q ↔ u ∈ DpqW9 S V p q) ∧
      (∀ V : Set (Cn n), pullbackForm '' DpqW9 S V p q = DpqW9 ST (T ⁻¹' V) p q) := fun _ =>
    ⟨fun V u => dpqW9_pullback_iff S ST S.z₀ U hU hΩ hr hG V u,
      fun V => dpqW9_image_eq S ST S.z₀ U hU hΩ hr hG V⟩
  have hStep9_sys_subelliptic :
      (∀ sys : AdmissibleSystem S,
        ∃ sysT : AdmissibleSystem ST,
          sysT.Uc = T ⁻¹' sys.Uc ∧
          sysT.Ψ = sys.Ψ ∘ T ∧
          sysT.Ψinv = Tinv ∘ sys.Ψinv ∧
          (sysT.coframe = fun a z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)) ∧
          ∀ {p q : ℕ} (s : ℝ) (u : PQForm n p q),
            tangentialNorm sysT s (pullbackForm u) = tangentialNorm sys s u) ∧
      (∀ {p q : ℕ} {ε Csub : ℝ} (sys : AdmissibleSystem S) (V : Set (Cn n)),
        SubellipticOn S sys V p q ε Csub →
        ∃ sysT : AdmissibleSystem ST,
          sysT.Uc = T ⁻¹' sys.Uc ∧
          sysT.Ψ = sys.Ψ ∘ T ∧
          (sysT.coframe = fun a z => Cn.mk (U.transpose.mulVec (sys.coframe a (T z)).ofLp)) ∧
          SubellipticOn ST sysT (T ⁻¹' V) p q ε Csub) ∧
      (∀ {p q : ℕ} {ε : ℝ}, subelliptic S p q ε → subelliptic ST p q ε) := by
    refine ⟨fun sys => ⟨pullbackAdmissibleSystem S ST U hU hSTz₀ hVr hr hNhd hG sys,
        rfl, rfl, rfl, rfl,
        fun s u => tangentialNorm_pullback S ST U hU hSTz₀ hVr hr hNhd hG sys s u⟩,
      fun sys V hsub => ⟨pullbackAdmissibleSystem S ST U hU hSTz₀ hVr hr hNhd hG sys,
        rfl, rfl, rfl,
        subellipticOn_pullback S ST U hU hΩ hSTz₀ hVr hr hNhd hG sys V hsub⟩,
      fun ⟨hp, hq1, hqn, hε, sys, V, Csub, hsub⟩ =>
        (subellipticOn_pullback S ST U hU hΩ hSTz₀ hVr hr hNhd hG sys V hsub).subelliptic⟩
  have hStep10_normFam :
      ∀ {q : ℕ} {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ},
        S.NormalizedFamily q S_idx g C₀ c₀ C₁ η →
        ST.NormalizedFamily q S_idx (fun σ x => Tinv (g σ x))
          C₀ (c₀ * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) C₁ η :=
    fun hf => normalizedFamily_pullback S ST U hU hSTz₀ hVr hr hf
  refine ⟨fun {p q} hpq =>
      ⟨(hStep2_pullback_inv hpq).1, (hStep2_pullback_inv hpq).2,
        (hStep3_L2 hpq).1, (hStep3_L2 hpq).2.1, (hStep3_L2 hpq).2.2,
        fun {O} hO u => hStep4_dbar hpq hO u,
        (hStep5_weakDbar hpq).1, (hStep5_weakDbar hpq).2,
        (hStep6_dbarStar hpq).1, (hStep6_dbarStar hpq).2,
        fun {O} hO u => hStep7_vartheta hpq hO u,
        (hStep8_Dpq hpq).1, (hStep8_Dpq hpq).2⟩,
    hStep9_sys_subelliptic.1, hStep9_sys_subelliptic.2.1,
    hStep9_sys_subelliptic.2.2, hStep10_normFam⟩

end Catlin.C83.W9

import Mathlib
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Standard.Mkh.PartLHessian
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.NullSpace
import Catlin.Standard.Polynomials.HarmonicHomogeneous

/-!
# Catlin.Standard.Psh.PshHessian

General `C²` plurisubharmonicity and one-variable subharmonicity theory via the complex Hessian
and real Laplacian (Hörmander, *An Introduction to Complex Analysis in Several Variables*,
Theorems 1.6.2 and 2.6.2), together with determinant and diagonal nonnegativity of positive
semidefinite Hermitian matrices.

This module serves as the shared `Catlin/Standard/Psh/` foundation for `found:psh-hessian`
(`Catlin.Cited.PshHessian`) and `found:W9-psh`(a).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Standard.Psh

/-! ## 1. Positive semidefinite Hermitian matrices: determinant and diagonal entries -/

section PosSemidef

/-- A positive semidefinite Hermitian matrix over `ℂ` has nonnegative determinant
(in `ComplexOrder`, i.e. `0 ≤ (H.det).re ∧ (H.det).im = 0`). -/
theorem posSemidef_det_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    0 ≤ H.det :=
  hH.det_nonneg

/-- Every diagonal entry of a positive semidefinite Hermitian matrix over `ℂ` is nonnegative
(in `ComplexOrder`, i.e. `0 ≤ (H i i).re ∧ (H i i).im = 0`). -/
theorem posSemidef_diag_nonneg {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (i : ι) :
    0 ≤ H i i := by
  classical
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
    hH.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))

/-- Combined determinant and diagonal nonnegativity for `H : Matrix (Fin N) (Fin N) ℂ`. -/
theorem posSemidef_det_and_diag_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.PosSemidef) :
    0 ≤ H.det ∧ ∀ i : Fin N, 0 ≤ H i i :=
  ⟨posSemidef_det_nonneg hH, posSemidef_diag_nonneg hH⟩

theorem posSemidef_det_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    0 ≤ (H.det).re :=
  (RCLike.nonneg_iff.mp (posSemidef_det_nonneg hH)).1

theorem posSemidef_det_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    (H.det).im = 0 :=
  (RCLike.nonneg_iff.mp (posSemidef_det_nonneg hH)).2

theorem posSemidef_det_eq_ofReal_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    H.det = ((H.det).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_det_im_zero hH]

theorem posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (i : ι) :
    0 ≤ (H i i).re :=
  (RCLike.nonneg_iff.mp (posSemidef_diag_nonneg hH i)).1

theorem posSemidef_diag_im_zero {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (i : ι) :
    (H i i).im = 0 :=
  (RCLike.nonneg_iff.mp (posSemidef_diag_nonneg hH i)).2

theorem posSemidef_diag_eq_ofReal_re {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (i : ι) :
    H i i = ((H i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_diag_im_zero hH i]

/-- If `(H.det).re < 0`, then `H` is not positive semidefinite. -/
theorem not_posSemidef_of_det_re_lt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hdet : (H.det).re < 0) :
    ¬ H.PosSemidef :=
  fun hH => (not_le_of_gt hdet) (posSemidef_det_re_nonneg hH)

/-- Explicit `2 × 2` Hermitian determinant formula `(H.det).re = (H 0 0).re * (H 1 1).re - ‖H 0 1‖²`
(and `- ‖H 1 0‖²`). -/
theorem isHermitian_fin2_det_re {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    (H.det).re = (H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2 ∧
      (H.det).re = (H 0 0).re * (H 1 1).re - ‖H 1 0‖ ^ 2 := by
  have h00 : (H 0 0).im = 0 := by
    have h := congrFun (congrFun hH 0) 0
    simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using h
  have h11 : (H 1 1).im = 0 := by
    have h := congrFun (congrFun hH 1) 1
    simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using h
  have h10 : H 1 0 = conj (H 0 1) := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hnorm : ‖H 1 0‖ = ‖H 0 1‖ := by rw [h10, Complex.norm_conj]
  have hprod : H 0 1 * H 1 0 = ((‖H 0 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [h10, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdet : (H.det).re = (H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2 := by
    rw [Matrix.det_fin_two, hprod, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      h00, h11, mul_zero, sub_zero]
  exact ⟨hdet, by rw [hdet, hnorm]⟩

/-- `2 × 2` PSD determinant inequalities `(H 0 0).re * (H 1 1).re - ‖H 0 1‖² ≥ 0` and
`(H 0 0).re * (H 1 1).re - ‖H 1 0‖² ≥ 0` (`c84:aux:W3-Re-theta` Step 1). -/
theorem posSemidef_fin2_det_ineq {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) :
    0 ≤ (H 0 0).re ∧ 0 ≤ (H 1 1).re ∧
      0 ≤ (H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2 ∧
      0 ≤ (H 0 0).re * (H 1 1).re - ‖H 1 0‖ ^ 2 := by
  obtain ⟨hd1, hd2⟩ := isHermitian_fin2_det_re hH.isHermitian
  have hdet := posSemidef_det_re_nonneg hH
  exact ⟨posSemidef_diag_re_nonneg hH 0, posSemidef_diag_re_nonneg hH 1,
    hd1 ▸ hdet, hd2 ▸ hdet⟩

end PosSemidef

/-! ## 2. One-variable `C²` subharmonicity via the Laplacian (`ℂ` and `Cn 1`) -/

section Subharmonic1D

private noncomputable def unitCircleExp (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private theorem continuous_unitCircleExp : Continuous unitCircleExp := by
  unfold unitCircleExp
  fun_prop

private theorem norm_unitCircleExp (θ : ℝ) : ‖unitCircleExp θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem unitCircleExp_zero : unitCircleExp 0 = 1 := by
  simp [unitCircleExp]

private theorem unitCircleExp_two_pi : unitCircleExp (2 * Real.pi) = 1 := by
  simp [unitCircleExp, Complex.exp_two_pi_mul_I]

private theorem circleMap_eq_add_unitCircleExp (z₀ : ℂ) (ρ θ : ℝ) :
    circleMap z₀ ρ θ = z₀ + (ρ : ℂ) * unitCircleExp θ :=
  rfl

private theorem hasDerivAt_unitCircleExp (θ : ℝ) :
    HasDerivAt unitCircleExp (Complex.I * unitCircleExp θ) θ := by
  have h := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  have hfun : (fun x : ℝ => Complex.exp (((id x : ℝ) : ℂ) * Complex.I)) = unitCircleExp := rfl
  have hval : Complex.exp (((id θ : ℝ) : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I) =
      Complex.I * unitCircleExp θ := by
    change unitCircleExp θ * ((1 : ℂ) * Complex.I) = Complex.I * unitCircleExp θ
    ring
  rw [hfun, hval] at h
  exact h

private theorem hasDerivAt_I_mul_unitCircleExp (θ : ℝ) :
    HasDerivAt (fun t => Complex.I * unitCircleExp t) (-unitCircleExp θ) θ := by
  have h := (hasDerivAt_unitCircleExp θ).const_mul Complex.I
  have hmul : Complex.I * (Complex.I * unitCircleExp θ) = -unitCircleExp θ := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rwa [hmul] at h

/-- Rotational invariance of the planar Laplacian: for any `C²` function `r : ℂ → ℝ` at `z` and
unit vector `u : ℂ` (`‖u‖ = 1`), `D²r(z)(u, u) + D²r(z)(i u, i u) = Δr(z)`. -/
theorem sndFDeriv_unit_add_I_eq_laplacian {r : ℂ → ℝ} {z u : ℂ}
    (hr : ContDiffAt ℝ 2 r z) (hu : ‖u‖ = 1) :
    fderiv ℝ (fderiv ℝ r) z u u + fderiv ℝ (fderiv ℝ r) z (Complex.I * u) (Complex.I * u) =
      Laplacian.laplacian r z := by
  have hcplx : ContDiffAt ℝ 2 (cplx r) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hr
  have hw := four_mul_dzDir_dzbarDir_eq_iteratedFDeriv hcplx u
  have hbar : dzbarDir u (cplx r) = fun y => conj u * dzbarDir (1 : ℂ) (cplx r) y := by
    funext y
    simpa only [smul_eq_mul, mul_one] using dzbarDir_smul_dir u (1 : ℂ) (cplx r) y
  have hbar_diff : DifferentiableAt ℝ (dzbarDir (1 : ℂ) (cplx r)) z := by
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (cplx r)) z :=
      hcplx.fderiv_right (m := 1) (by norm_num)
    have happ : ∀ v : ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ (cplx r) y v) z := fun v =>
      (hf1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    unfold dzbarDir
    exact ((happ _).add ((happ _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hconst_dz : ∀ c : ℂ,
      dzDir (1 : ℂ) (fun y => c * dzbarDir (1 : ℂ) (cplx r) y) z =
        c * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx r)) z := by
    intro c
    have hfd : fderiv ℝ (fun y => c * dzbarDir (1 : ℂ) (cplx r) y) z =
        c • fderiv ℝ (dzbarDir (1 : ℂ) (cplx r)) z :=
      (hbar_diff.hasFDerivAt.const_mul c).fderiv
    simp only [dzDir, hfd, smul_apply, smul_eq_mul]
    ring
  have hdz : dzDir u (dzbarDir u (cplx r)) z = dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx r)) z := by
    rw [hbar, show dzDir u = dzDir (u • (1 : ℂ)) by simp, dzDir_smul_dir, hconst_dz,
      ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one,
      one_mul]
  rw [hdz, ← laplacian_complex_real_eq_four_mul_dzDir_dzbarDir hr] at hw
  have hiter : ∀ w : ℂ,
      iteratedFDeriv ℝ 2 (cplx r) z ![w, w] = (fderiv ℝ (fderiv ℝ r) z w w : ℂ) := by
    intro w
    have hclm := Complex.ofRealCLM.iteratedFDeriv_comp_left hr (by norm_num : (2 : WithTop ℕ∞) ≤ 2)
    have happ := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℂ => M ![w, w]) hclm
    have hcplx_eq : (⇑Complex.ofRealCLM ∘ r) = cplx r := rfl
    rw [hcplx_eq] at happ
    simpa [iteratedFDeriv_two_apply] using happ
  rw [hiter u, show Complex.I • u = Complex.I * u from rfl, hiter (Complex.I * u)] at hw
  exact Complex.ofReal_injective (by simpa using hw.symm)

private theorem polar_mem_closedBall (z₀ : ℂ) {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) (θ : ℝ) :
    z₀ + (s : ℂ) * unitCircleExp θ ∈ Metric.closedBall z₀ ρ := by
  rw [Metric.mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs0, norm_unitCircleExp, mul_one]
  exact hsρ

/-- Continuity of `Laplacian.laplacian r` on an open set `U` where `r` is `C²`. -/
theorem continuousOn_laplacian_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {r : E → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    ContinuousOn (Laplacian.laplacian r) U := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis r b]
  have hfun : (fun x : E => ∑ i, iteratedFDeriv ℝ 2 r x ![b i, b i]) =
      fun x : E => ∑ i, fderiv ℝ (fderiv ℝ r) x (b i) (b i) := by
    funext x
    simp [iteratedFDeriv_two_apply]
  rw [hfun]
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ r)) U := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ r) z :=
      (hr.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)
    exact (h1.fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  exact continuousOn_finsetSum _ fun i _ =>
    (hf2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- Exact polar radial-derivative identity on a closed disc `closedBall z₀ ρ ⊆ U` (`0 ≤ t ≤ ρ`):
`t * ∫_0^{2π} Dr(z₀ + t e^{iθ})(e^{iθ}) dθ = ∫_0^t ∫_0^{2π} s * Δr(z₀ + s e^{iθ}) dθ ds`. -/
theorem radial_circle_integral_eq_double_integral_laplacian
    {U : Set ℂ} (hU : IsOpen U) {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U)
    {z₀ : ℂ} {ρ t : ℝ} (hball : Metric.closedBall z₀ ρ ⊆ U)
    (ht0 : 0 ≤ t) (htρ : t ≤ ρ) :
    t * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ)) =
      ∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ) := by
  have hz_mem : ∀ {s : ℝ}, s ∈ Set.Icc 0 t → ∀ θ : ℝ,
      z₀ + (s : ℂ) * unitCircleExp θ ∈ U := fun hs θ =>
    hball (polar_mem_closedBall z₀ hs.1 (hs.2.trans htρ) θ)
  have hr_at : ∀ {s : ℝ}, s ∈ Set.Icc 0 t → ∀ θ : ℝ,
      ContDiffAt ℝ 2 r (z₀ + (s : ℂ) * unitCircleExp θ) :=
    fun hs θ => hr.contDiffAt (hU.mem_nhds (hz_mem hs θ))
  have hfderiv_cont : ContinuousOn (fderiv ℝ r) U :=
    fun w hw =>
      ((hr.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hfderiv2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ r)) U := by
    intro w hw
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ r) w :=
      (hr.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)
    exact (h2.fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hu_snd : Continuous (fun p : ℝ × ℝ => unitCircleExp p.2) :=
    continuous_unitCircleExp.comp continuous_snd
  have hiu_snd : Continuous (fun p : ℝ × ℝ => Complex.I * unitCircleExp p.2) :=
    continuous_const.mul hu_snd
  have hz_cont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * unitCircleExp p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul hu_snd)
  have hrect_maps : Set.MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * unitCircleExp p.2)
      (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) U :=
    fun p hp => hz_mem hp.1 p.2
  let dS : ℝ → ℝ → ℝ := fun s θ =>
    fderiv ℝ r (z₀ + (s : ℂ) * unitCircleExp θ) (unitCircleExp θ) +
      s * fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ)
        (unitCircleExp θ) (unitCircleExp θ)
  let dTheta : ℝ → ℝ → ℝ := fun s θ =>
    s * fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ)
        (Complex.I * unitCircleExp θ) (Complex.I * unitCircleExp θ) -
      fderiv ℝ r (z₀ + (s : ℂ) * unitCircleExp θ) (unitCircleExp θ)
  have hdS_cont : ContinuousOn (Function.uncurry dS)
      (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hfd1 := (hfderiv_cont.comp hz_cont.continuousOn hrect_maps).clm_apply hu_snd.continuousOn
    have hfd2 := ((hfderiv2_cont.comp hz_cont.continuousOn hrect_maps).clm_apply
      hu_snd.continuousOn).clm_apply hu_snd.continuousOn
    exact hfd1.add (continuousOn_fst.mul hfd2)
  have hdTheta_cont : ContinuousOn (Function.uncurry dTheta)
      (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hfd1 := (hfderiv_cont.comp hz_cont.continuousOn hrect_maps).clm_apply hu_snd.continuousOn
    have hfd2 := ((hfderiv2_cont.comp hz_cont.continuousOn hrect_maps).clm_apply
      hiu_snd.continuousOn).clm_apply hiu_snd.continuousOn
    exact (continuousOn_fst.mul hfd2).sub hfd1
  have hpointwise : ∀ s ∈ Set.Icc 0 t, ∀ θ : ℝ,
      dS s θ + dTheta s θ = s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ) := by
    intro s hs θ
    have hlap := sndFDeriv_unit_add_I_eq_laplacian (hr_at hs θ) (norm_unitCircleExp θ)
    dsimp only [dS, dTheta]
    rw [← hlap]
    ring
  have hftc_s : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∫ s in (0 : ℝ)..t, dS s θ) =
        t * fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ) := by
    intro θ hθ
    have hderiv_s : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ => x * fderiv ℝ r (z₀ + (x : ℂ) * unitCircleExp θ) (unitCircleExp θ))
          (dS s θ) s := by
      rw [Set.uIcc_of_le ht0]
      intro s hs
      have hzs : HasDerivAt (fun x : ℝ => z₀ + (x : ℂ) * unitCircleExp θ) (unitCircleExp θ) s := by
        have h := ((hasDerivAt_id s).ofReal_comp.mul_const (unitCircleExp θ)).const_add z₀
        have hval : ((1 : ℝ) : ℂ) * unitCircleExp θ = unitCircleExp θ := by simp
        rwa [hval] at h
      have hf1 : DifferentiableAt ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ) :=
        ((hr_at hs θ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hfd_s : HasDerivAt (fun x : ℝ => fderiv ℝ r (z₀ + (x : ℂ) * unitCircleExp θ))
          (fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ) (unitCircleExp θ)) s :=
        hf1.hasFDerivAt.comp_hasDerivAt s hzs
      have hcomp : HasDerivAt
          (fun x : ℝ => fderiv ℝ r (z₀ + (x : ℂ) * unitCircleExp θ) (unitCircleExp θ))
          (fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ)
            (unitCircleExp θ) (unitCircleExp θ)) s := by
        have hc := hfd_s.clm_apply (hasDerivAt_const s (unitCircleExp θ))
        rwa [ContinuousLinearMap.map_zero, add_zero] at hc
      have hprod := (hasDerivAt_id s).mul hcomp
      dsimp only [id_eq] at hprod
      rw [one_mul] at hprod
      exact hprod
    have hint_s : IntervalIntegrable (fun s => dS s θ) volume 0 t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
      have hpair : Continuous (fun s : ℝ => (s, θ)) := continuous_id.prodMk continuous_const
      change ContinuousOn (Function.uncurry dS ∘ fun s : ℝ => (s, θ)) (Set.Icc 0 t)
      exact hdS_cont.comp hpair.continuousOn fun s hs => ⟨hs, hθ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s, zero_mul, sub_zero]
  have hftc_theta : ∀ s ∈ Set.Icc 0 t,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), dTheta s θ) = 0 := by
    intro s hs
    have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hderiv_th : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun y : ℝ =>
          fderiv ℝ r (z₀ + (s : ℂ) * unitCircleExp y) (Complex.I * unitCircleExp y))
          (dTheta s θ) θ := by
      rw [Set.uIcc_of_le hpi0]
      intro θ _
      have hz_th : HasDerivAt (fun y : ℝ => z₀ + (s : ℂ) * unitCircleExp y)
          ((s : ℂ) * (Complex.I * unitCircleExp θ)) θ :=
        ((hasDerivAt_unitCircleExp θ).const_mul (s : ℂ)).const_add z₀
      have hf1 : DifferentiableAt ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ) :=
        ((hr_at hs θ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hfd_th : HasDerivAt (fun y : ℝ => fderiv ℝ r (z₀ + (s : ℂ) * unitCircleExp y))
          (fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ)
            ((s : ℂ) * (Complex.I * unitCircleExp θ))) θ :=
        hf1.hasFDerivAt.comp_hasDerivAt θ hz_th
      have hclm := hfd_th.clm_apply (hasDerivAt_I_mul_unitCircleExp θ)
      have hval : (fderiv ℝ (fderiv ℝ r) (z₀ + (s : ℂ) * unitCircleExp θ)
            ((s : ℂ) * (Complex.I * unitCircleExp θ))) (Complex.I * unitCircleExp θ) +
          (fderiv ℝ r (z₀ + (s : ℂ) * unitCircleExp θ)) (-unitCircleExp θ) = dTheta s θ := by
        have hsmul : (s : ℂ) * (Complex.I * unitCircleExp θ) =
            s • (Complex.I * unitCircleExp θ) := by
          rw [Complex.real_smul]
        rw [hsmul, map_smul, smul_apply, smul_eq_mul, map_neg, ← sub_eq_add_neg]
      rwa [hval] at hclm
    have hint_th : IntervalIntegrable (dTheta s) volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hpi0 ?_
      have hpair : Continuous (fun θ : ℝ => (s, θ)) := continuous_const.prodMk continuous_id
      change ContinuousOn (Function.uncurry dTheta ∘ fun θ : ℝ => (s, θ))
        (Set.Icc 0 (2 * Real.pi))
      exact hdTheta_cont.comp hpair.continuousOn fun θ hθ => ⟨hs, hθ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_th hint_th,
      unitCircleExp_two_pi, unitCircleExp_zero, sub_self]
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hswap :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..t, dS s θ) =
        ∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi), dS s θ := by
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hpi0, Set.uIoc_of_le ht0]
    have hcomp : ContinuousOn (Function.uncurry dS ∘ Prod.swap)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 t) :=
      hdS_cont.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
    exact (hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hlhs :
      t * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..t, dS s θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi) ?_).symm
    rw [Set.uIcc_of_le hpi0]
    exact fun θ hθ => hftc_s θ hθ
  rw [hlhs, hswap]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le ht0]
  intro s hs
  have hpair_s : Continuous (fun θ : ℝ => (s, θ)) := continuous_const.prodMk continuous_id
  have h1 : IntervalIntegrable (dS s) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hpi0 ?_
    change ContinuousOn (Function.uncurry dS ∘ fun θ : ℝ => (s, θ)) (Set.Icc 0 (2 * Real.pi))
    exact hdS_cont.comp hpair_s.continuousOn fun θ hθ => ⟨hs, hθ⟩
  have h2 : IntervalIntegrable (dTheta s) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hpi0 ?_
    change ContinuousOn (Function.uncurry dTheta ∘ fun θ : ℝ => (s, θ)) (Set.Icc 0 (2 * Real.pi))
    exact hdTheta_cont.comp hpair_s.continuousOn fun θ hθ => ⟨hs, hθ⟩
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), dS s θ)
        = (∫ θ in (0 : ℝ)..(2 * Real.pi), dS s θ) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), dTheta s θ := by
          rw [hftc_theta s hs, add_zero]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (dS s θ + dTheta s θ) :=
          (intervalIntegral.integral_add h1 h2).symm
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ) := by
          refine intervalIntegral.integral_congr ?_
          rw [Set.uIcc_of_le hpi0]
          exact fun θ _ => hpointwise s hs θ

/-- Boundary-minus-center circle integral via the radial derivative on `closedBall z₀ ρ ⊆ U`. -/
private theorem circle_integral_sub_center_eq_radial_integral
    {U : Set ℂ} (hU : IsOpen U) {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U)
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hball : Metric.closedBall z₀ ρ ⊆ U) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (r (circleMap z₀ ρ θ) - r z₀)) =
      ∫ t in (0 : ℝ)..ρ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ) := by
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfderiv_cont : ContinuousOn (fderiv ℝ r) U :=
    fun w hw =>
      ((hr.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  let F : ℝ → ℝ → ℝ := fun t θ =>
    fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ)
  have hu_snd : Continuous (fun p : ℝ × ℝ => unitCircleExp p.2) :=
    continuous_unitCircleExp.comp continuous_snd
  have hz_cont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * unitCircleExp p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul hu_snd)
  have hF_cont : ContinuousOn (Function.uncurry F)
      (Set.Icc 0 ρ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    refine (hfderiv_cont.comp hz_cont.continuousOn ?_).clm_apply hu_snd.continuousOn
    exact fun p hp => hball (polar_mem_closedBall z₀ hp.1.1 hp.1.2 p.2)
  have hftc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      r (circleMap z₀ ρ θ) - r z₀ = ∫ t in (0 : ℝ)..ρ, F t θ := by
    intro θ hθ
    have hderiv : ∀ t ∈ Set.uIcc 0 ρ,
        HasDerivAt (fun x : ℝ => r (z₀ + (x : ℂ) * unitCircleExp θ)) (F t θ) t := by
      rw [Set.uIcc_of_le hρ]
      intro t ht
      have hzt : HasDerivAt (fun x : ℝ => z₀ + (x : ℂ) * unitCircleExp θ)
          (unitCircleExp θ) t := by
        have h := ((hasDerivAt_id t).ofReal_comp.mul_const (unitCircleExp θ)).const_add z₀
        have hval : ((1 : ℝ) : ℂ) * unitCircleExp θ = unitCircleExp θ := by simp
        rwa [hval] at h
      have hrd : DifferentiableAt ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) :=
        (hr.contDiffAt (hU.mem_nhds (hball (polar_mem_closedBall z₀ ht.1 ht.2 θ)))).differentiableAt
          (by norm_num)
      exact hrd.hasFDerivAt.comp_hasDerivAt t hzt
    have hpair : Continuous (fun t : ℝ => (t, θ)) := continuous_id.prodMk continuous_const
    have hint : IntervalIntegrable (fun t => F t θ) volume 0 ρ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hρ ?_
      change ContinuousOn (Function.uncurry F ∘ fun t : ℝ => (t, θ)) (Set.Icc 0 ρ)
      exact hF_cont.comp hpair.continuousOn fun t ht => ⟨ht, hθ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      circleMap_eq_add_unitCircleExp, Complex.ofReal_zero, zero_mul, add_zero]
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (r (circleMap z₀ ρ θ) - r z₀))
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..ρ, F t θ := by
          refine intervalIntegral.integral_congr ?_
          rw [Set.uIcc_of_le hpi0]
          exact hftc
    _ = ∫ t in (0 : ℝ)..ρ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F t θ := by
          refine intervalIntegral_intervalIntegral_swap ?_
          rw [Set.uIoc_of_le hpi0, Set.uIoc_of_le hρ]
          have hcomp : ContinuousOn (Function.uncurry F ∘ Prod.swap)
              (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 ρ) :=
            hF_cont.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
          exact (hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- If `r : ℂ → ℝ` is `C²` on open `U ⊆ ℂ` and `0 ≤ Δr` on `U`, then `r z₀ ≤ circleAverage r z₀ ρ`
on every closed disc `closedBall z₀ ρ ⊆ U` with `0 ≤ ρ`. -/
theorem circleAverage_ge_of_laplacian_nonneg {U : Set ℂ} (hU : IsOpen U)
    {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hlap : ∀ z ∈ U, 0 ≤ Laplacian.laplacian r z)
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hball : Metric.closedBall z₀ ρ ⊆ U) :
    r z₀ ≤ Real.circleAverage r z₀ ρ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrad_nonneg : ∀ t ∈ Set.Ioc 0 ρ,
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ) := by
    intro t ht
    have hident := radial_circle_integral_eq_double_integral_laplacian hU hr hball ht.1.le ht.2
    have hrhs : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ) := by
      refine intervalIntegral.integral_nonneg ht.1.le fun s hs => ?_
      refine intervalIntegral.integral_nonneg hpi_pos.le fun θ _ => ?_
      exact mul_nonneg hs.1 (hlap _ (hball (polar_mem_closedBall z₀ hs.1 (hs.2.trans ht.2) θ)))
    rw [← hident] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs ht.1
  have hdiff_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (r (circleMap z₀ ρ θ) - r z₀) := by
    rw [circle_integral_sub_center_eq_radial_integral hU hr hρ hball,
      intervalIntegral.integral_of_le hρ]
    exact setIntegral_nonneg measurableSet_Ioc hrad_nonneg
  have hr_cont : Continuous fun θ : ℝ => r (circleMap z₀ ρ θ) :=
    hr.continuousOn.comp_continuous (continuous_circleMap z₀ ρ) fun θ =>
      hball (circleMap_mem_closedBall z₀ hρ θ)
  rw [intervalIntegral.integral_sub (hr_cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hdiff_nonneg
  have hle : 2 * Real.pi * r z₀ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), r (circleMap z₀ ρ θ) := by
    linarith
  rw [Real.circleAverage_def, smul_eq_mul]
  calc
    r z₀ = (2 * Real.pi)⁻¹ * (2 * Real.pi * r z₀) := by field_simp [hpi_pos.ne']
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), r (circleMap z₀ ρ θ) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpi_pos.le)

/-- One-variable `C²` subharmonicity equivalence (Hörmander, Theorem 1.6.2):
a real `C²` function `r` on an open set `U ⊆ ℂ` satisfies `r z ≤ Real.circleAverage r z ρ` on
every closed disc `closedBall z ρ ⊆ U` (`0 < ρ`) iff `0 ≤ Laplacian.laplacian r z` for all
`z ∈ U`. -/
theorem subharmonic_iff_laplacian_nonneg {U : Set ℂ} (hU : IsOpen U)
    {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    ((∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z ρ ⊆ U →
        r z ≤ Real.circleAverage r z ρ) ↔
      ∀ z ∈ U, 0 ≤ Laplacian.laplacian r z) := by
  constructor
  · intro hsub z₀ hz₀
    by_contra hneg
    have hlt : Laplacian.laplacian r z₀ < 0 := not_le.mp hneg
    let c : ℝ := -Laplacian.laplacian r z₀ / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hlap_cont := continuousOn_laplacian_of_contDiffOn hU hr
    have hlap_at : ContinuousAt (Laplacian.laplacian r) z₀ :=
      hlap_cont.continuousAt (hU.mem_nhds hz₀)
    have hev : ∀ᶠ w in 𝓝 z₀, w ∈ U ∧ Laplacian.laplacian r w < -c :=
      Filter.Eventually.and (hU.mem_nhds hz₀)
        (hlap_at.eventually (Iio_mem_nhds (by dsimp [c]; linarith)))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
    let ρ : ℝ := δ / 2
    have hρ_pos : 0 < ρ := half_pos hδ_pos
    have hball_U : Metric.closedBall z₀ ρ ⊆ U := by
      intro w hw
      exact (hδ_ball (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hδ_pos))).1
    have hlap_le : ∀ w ∈ Metric.closedBall z₀ ρ, Laplacian.laplacian r w ≤ -c := by
      intro w hw
      exact (hδ_ball (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hδ_pos))).2.le
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let F : ℝ → ℝ := fun t =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ r (z₀ + (t : ℂ) * unitCircleExp θ) (unitCircleExp θ)
    have hF_le : ∀ t ∈ Set.Ioc 0 ρ, F t ≤ -(Real.pi * c) * t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have hident :=
        radial_circle_integral_eq_double_integral_laplacian hU hr hball_U ht_pos.le ht.2
      have hbd : (∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ)) ≤
            ∫ s in (0 : ℝ)..t, -(2 * Real.pi * c) * s := by
        have hu_snd : Continuous (fun p : ℝ × ℝ => unitCircleExp p.2) :=
          continuous_unitCircleExp.comp continuous_snd
        have hz_c : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * unitCircleExp p.2) :=
          continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul hu_snd)
        have hprod_c : ContinuousOn
            (fun p : ℝ × ℝ => p.1 * Laplacian.laplacian r (z₀ + (p.1 : ℂ) * unitCircleExp p.2))
            (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) :=
          continuousOn_fst.mul (hlap_cont.comp hz_c.continuousOn fun p hp =>
            hball_U (polar_mem_closedBall z₀ hp.1.1 (hp.1.2.trans ht.2) p.2))
        have hint_outer : IntervalIntegrable
            (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
              s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ)) volume 0 t := by
          have hswap_int : IntegrableOn
              (fun p : ℝ × ℝ => p.1 * Laplacian.laplacian r (z₀ + (p.1 : ℂ) * unitCircleExp p.2))
              (Set.Ioc 0 t ×ˢ Set.Ioc 0 (2 * Real.pi)) volume :=
            (hprod_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          rw [intervalIntegrable_iff, Set.uIoc_of_le ht_pos.le]
          simp_rw [intervalIntegral.integral_of_le hpi_pos.le]
          rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hswap_int
          exact hswap_int.integral_prod_left
        refine intervalIntegral.integral_mono_on ht_pos.le hint_outer
          ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun s hs => ?_
        have hpair_s : Continuous (fun θ : ℝ => (s, θ)) := continuous_const.prodMk continuous_id
        have hint_inner : IntervalIntegrable
            (fun θ => s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ))
            volume 0 (2 * Real.pi) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hpi_pos.le ?_
          change ContinuousOn
            ((fun p : ℝ × ℝ => p.1 * Laplacian.laplacian r (z₀ + (p.1 : ℂ) * unitCircleExp p.2)) ∘
              fun θ : ℝ => (s, θ))
            (Set.Icc 0 (2 * Real.pi))
          exact hprod_c.comp hpair_s.continuousOn fun θ hθ => ⟨hs, hθ⟩
        calc
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
              s * Laplacian.laplacian r (z₀ + (s : ℂ) * unitCircleExp θ))
              ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), s * (-c) := by
                refine intervalIntegral.integral_mono_on hpi_pos.le hint_inner
                  intervalIntegrable_const fun θ _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (hlap_le _ (polar_mem_closedBall z₀ hs.1 (hs.2.trans ht.2) θ)) hs.1
          _ = -(2 * Real.pi * c) * s := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                ring
      have heval : (∫ s in (0 : ℝ)..t, -(2 * Real.pi * c) * s) = -(Real.pi * c) * t ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [← hident, heval] at hbd
      change t * F t ≤ -(Real.pi * c) * t ^ 2 at hbd
      have hbd' : t * F t ≤ t * (-(Real.pi * c) * t) := by linarith
      exact le_of_mul_le_mul_left hbd' ht_pos
    have hF_int : IntervalIntegrable F volume 0 ρ := by
      have hfderiv_cont : ContinuousOn (fderiv ℝ r) U :=
        fun w hw =>
          ((hr.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
      have hu_c : Continuous (fun p : ℝ × ℝ => unitCircleExp p.2) :=
        continuous_unitCircleExp.comp continuous_snd
      have hz_c : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * unitCircleExp p.2) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul hu_c)
      have hprod_c : ContinuousOn
          (fun p : ℝ × ℝ => fderiv ℝ r (z₀ + (p.1 : ℂ) * unitCircleExp p.2) (unitCircleExp p.2))
          (Set.Icc 0 ρ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        (hfderiv_cont.comp hz_c.continuousOn fun p hp =>
          hball_U (polar_mem_closedBall z₀ hp.1.1 hp.1.2 p.2)).clm_apply hu_c.continuousOn
      have hprod_int : IntegrableOn
          (fun p : ℝ × ℝ => fderiv ℝ r (z₀ + (p.1 : ℂ) * unitCircleExp p.2) (unitCircleExp p.2))
          (Set.Ioc 0 ρ ×ˢ Set.Ioc 0 (2 * Real.pi)) volume :=
        (hprod_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff, Set.uIoc_of_le hρ_pos.le]
      dsimp [F]
      simp_rw [intervalIntegral.integral_of_le hpi_pos.le]
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod_int
      exact hprod_int.integral_prod_left
    have hdiff_lt : (∫ θ in (0 : ℝ)..(2 * Real.pi), (r (circleMap z₀ ρ θ) - r z₀)) < 0 := by
      rw [circle_integral_sub_center_eq_radial_integral hU hr hρ_pos.le hball_U]
      have hmono : (∫ t in (0 : ℝ)..ρ, F t) ≤ ∫ t in (0 : ℝ)..ρ, -(Real.pi * c) * t := by
        rw [intervalIntegral.integral_of_le hρ_pos.le, intervalIntegral.integral_of_le hρ_pos.le]
        exact setIntegral_mono_on hF_int.1
          ((continuous_const.mul continuous_id).integrableOn_Ioc) measurableSet_Ioc hF_le
      calc
        (∫ t in (0 : ℝ)..ρ, F t)
            ≤ ∫ t in (0 : ℝ)..ρ, -(Real.pi * c) * t := hmono
        _ = -(Real.pi * c) * (ρ ^ 2 / 2) := by
              rw [intervalIntegral.integral_const_mul, integral_id]
              ring
        _ < 0 := by
              have : 0 < Real.pi * c * (ρ ^ 2 / 2) := by positivity
              linarith
    have hr_cont : Continuous fun θ : ℝ => r (circleMap z₀ ρ θ) :=
      hr.continuousOn.comp_continuous (continuous_circleMap z₀ ρ) fun θ =>
        hball_U (circleMap_mem_closedBall z₀ hρ_pos.le θ)
    rw [intervalIntegral.integral_sub (hr_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hdiff_lt
    have hsub_ρ := hsub z₀ hz₀ ρ hρ_pos hball_U
    rw [Real.circleAverage_def, smul_eq_mul] at hsub_ρ
    have hmul := mul_le_mul_of_nonneg_left hsub_ρ hpi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul] at hmul
    linarith
  · intro hlap z _ ρ hρ hball
    exact circleAverage_ge_of_laplacian_nonneg hU hr hlap hρ.le hball

end Subharmonic1D

/-! ## 3. Multi-variable `C²` plurisubharmonicity via the complex Hessian (`Cn N`) -/

section PshMultiVar

/-- Real-linear embedding `w ↦ w • b` from `ℂ` into `Cn N`. -/
private noncomputable def complexLineCLM {N : ℕ} (b : Cn N) : ℂ →L[ℝ] Cn N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w • b
      map_add' := fun w₁ w₂ => add_smul w₁ w₂ b
      map_smul' := fun t w => by
        change ((t : ℂ) * w) • b = t • (w • b)
        rw [mul_smul, Complex.coe_smul] }

@[simp] private theorem complexLineCLM_apply {N : ℕ} (b : Cn N) (w : ℂ) :
    complexLineCLM b w = w • b :=
  rfl

/-- Laplacian of the complex-line slice `ζ ↦ r (a + ζ • b)` equals `4 Re ∂∂̄r(a + ζ • b)(b, b̄)`. -/
theorem laplacian_slice_eq_four_mul_leviForm_re {N : ℕ} {r : Cn N → ℝ}
    {a b : Cn N} {ζ : ℂ} (hr : ContDiffAt ℝ 2 r (a + ζ • b)) :
    Laplacian.laplacian (fun w : ℂ => r (a + w • b)) ζ =
      4 * (C84.LeviForm r (a + ζ • b) b b).re := by
  let L : ℂ →L[ℝ] Cn N := complexLineCLM b
  let ϕ : ℂ → Cn N := fun w => a + L w
  have hϕ_eq : (fun w : ℂ => r (a + w • b)) = r ∘ ϕ := rfl
  have hϕ_c2 : ContDiff ℝ 2 ϕ := contDiff_const.add L.contDiff
  have hfd1_ev : fderiv ℝ (r ∘ ϕ) =ᶠ[𝓝 ζ] fun y => (fderiv ℝ r (ϕ y)).comp L := by
    have h1 : ∀ᶠ y in 𝓝 ζ, DifferentiableAt ℝ r (ϕ y) :=
      (hϕ_c2.continuous.tendsto ζ).eventually
        ((hr.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num))
    filter_upwards [h1] with y hy
    have hϕy : HasFDerivAt ϕ L y := L.hasFDerivAt.const_add a
    exact (hy.hasFDerivAt.comp y hϕy).fderiv
  have hfd2 : ∀ w : ℂ,
      iteratedFDeriv ℝ 2 (r ∘ ϕ) ζ ![w, w] =
        fderiv ℝ (fderiv ℝ r) (a + ζ • b) (w • b) (w • b) := by
    intro w
    rw [iteratedFDeriv_two_apply, hfd1_ev.fderiv_eq]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ r) (ϕ ζ) :=
      (hr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hϕζ : HasFDerivAt ϕ L ζ := L.hasFDerivAt.const_add a
    have hcomp2 : HasFDerivAt (fun y => (fderiv ℝ r (ϕ y)).comp L)
        (((ContinuousLinearMap.compL ℝ ℂ (Cn N) ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ r) (ϕ ζ)).comp L)) ζ :=
      ((ContinuousLinearMap.compL ℝ ℂ (Cn N) ℝ).flip L).hasFDerivAt.comp ζ
        (hf1.hasFDerivAt.comp ζ hϕζ)
    rw [hcomp2.fderiv]
    rfl
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane (r ∘ ϕ)) ζ
  rw [hϕ_eq, hlap, hfd2 1, hfd2 Complex.I, one_smul]
  have hlevi := CConvexGromov.Standard.Mkh.leviFormVec_eq_hessian r (a + ζ • b) hr b
  rw [← leviAt_cplx_re_eq_leviFormVec] at hlevi
  change fderiv ℝ (fderiv ℝ r) (a + ζ • b) b b +
      fderiv ℝ (fderiv ℝ r) (a + ζ • b) (Complex.I • b) (Complex.I • b) =
    4 * (leviAt (cplx r) (a + ζ • b) b b).re
  linarith

/-- Hörmander Theorem 2.6.2 (closed-disc sub-mean-value form): a real `C²` function `r` on an open
set `U ⊆ ℂᴺ` satisfies `CConvexGromov.IsContinuousPSH U r` iff `0 ≤ (LeviForm r z ξ ξ).re` for all
`z ∈ U` and `ξ ∈ ℂᴺ` (equivalently `Catlin.C84.IsPshOn U r`). -/
theorem isContinuousPSH_iff_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    CConvexGromov.IsContinuousPSH U r ↔ C84.IsPshOn U r := by
  constructor
  · intro hpsh
    refine ⟨hr, fun z hz b => ?_⟩
    let ϕ : ℂ → Cn N := fun w => z + w • b
    have hϕ_cont : Continuous ϕ := continuous_const.add (complexLineCLM b).continuous
    let V : Set ℂ := ϕ ⁻¹' U
    have hV_open : IsOpen V := hU.preimage hϕ_cont
    have hzV : (0 : ℂ) ∈ V := by simpa [V, ϕ] using hz
    have hg_c2 : ContDiffOn ℝ 2 (r ∘ ϕ) V :=
      hr.comp (contDiff_const.add (complexLineCLM b).contDiff).contDiffOn fun _ hw => hw
    have hg_sub : ∀ ζ₀ ∈ V, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall ζ₀ ρ ⊆ V →
        (r ∘ ϕ) ζ₀ ≤ Real.circleAverage (r ∘ ϕ) ζ₀ ρ := by
      intro ζ₀ _ ρ hρ hball
      have hsmul_eq : ∀ w : ℂ, (z + ζ₀ • b) + w • (ρ • b) = ϕ (ζ₀ + (ρ : ℂ) * w) := by
        intro w
        dsimp only [ϕ]
        rw [← Complex.coe_smul ρ b, smul_smul, mul_comm w (ρ : ℂ), add_assoc, ← add_smul]
      have hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 → (z + ζ₀ • b) + w • (ρ • b) ∈ U := by
        intro w hw
        rw [hsmul_eq w]
        apply hball
        rw [Metric.mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.le]
        exact mul_le_of_le_one_right hρ.le hw
      have hineq := hpsh.2 (z + ζ₀ • b) (ρ • b) hdisc
      have hfun : (fun θ : ℝ =>
          r ((z + ζ₀ • b) + Complex.exp ((θ : ℂ) * Complex.I) • (ρ • b))) =
          fun θ : ℝ => (r ∘ ϕ) (circleMap ζ₀ ρ θ) := by
        funext θ
        exact congrArg r (hsmul_eq (Complex.exp ((θ : ℂ) * Complex.I)))
      rw [hfun] at hineq
      simpa [Real.circleAverage_def, smul_eq_mul] using hineq
    have hlap0 : 0 ≤ Laplacian.laplacian (r ∘ ϕ) 0 :=
      (subharmonic_iff_laplacian_nonneg hV_open hg_c2).mp hg_sub 0 hzV
    have hslice := laplacian_slice_eq_four_mul_leviForm_re (a := z) (b := b) (ζ := 0)
      (by simpa using hr.contDiffAt (hU.mem_nhds hz))
    simp only [zero_smul, add_zero] at hslice
    change 0 ≤ Laplacian.laplacian (fun w : ℂ => r (z + w • b)) 0 at hlap0
    linarith
  · rintro ⟨_, hlevi⟩
    refine ⟨hr.continuousOn, fun a b hdisc => ?_⟩
    let ϕ : ℂ → Cn N := fun w => a + w • b
    have hϕ_cont : Continuous ϕ := continuous_const.add (complexLineCLM b).continuous
    let V : Set ℂ := ϕ ⁻¹' U
    have hV_open : IsOpen V := hU.preimage hϕ_cont
    have hg_c2 : ContDiffOn ℝ 2 (r ∘ ϕ) V :=
      hr.comp (contDiff_const.add (complexLineCLM b).contDiff).contDiffOn fun _ hw => hw
    have hball_V : Metric.closedBall (0 : ℂ) 1 ⊆ V := by
      intro w hw
      exact hdisc w (by simpa using hw)
    have hlap_V : ∀ w ∈ V, 0 ≤ Laplacian.laplacian (r ∘ ϕ) w := by
      intro w hw
      have hslice := laplacian_slice_eq_four_mul_leviForm_re
        (hr.contDiffAt (hU.mem_nhds hw))
      change 0 ≤ Laplacian.laplacian (fun ζ : ℂ => r (a + ζ • b)) w
      rw [hslice]
      exact mul_nonneg (by norm_num) (hlevi (a + w • b) hw b)
    have havg := circleAverage_ge_of_laplacian_nonneg hV_open hg_c2 hlap_V zero_le_one hball_V
    simpa [Real.circleAverage_def, smul_eq_mul, circleMap, ϕ] using havg

/-- Equivalence between `CConvexGromov.IsContinuousPSH U r` and positive semidefiniteness of
`Catlin.DF78.complexHessian r z` for `r ∈ C²(U)` on open `U ⊆ ℂᴺ` (Hörmander, Theorem 2.6.2). -/
theorem isContinuousPSH_iff_complexHessian_posSemidef {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    CConvexGromov.IsContinuousPSH U r ↔
      ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef := by
  rw [isContinuousPSH_iff_isPshOn hU hr, DF78.isPshOn_iff_complexHessian_posSemidef hU]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-- Equivalence between `Catlin.C84.IsPshOn U r` and positive semidefiniteness of
`Catlin.DF78.complexHessian r z` for `r ∈ C²(U)` on open `U ⊆ ℂᴺ`. -/
theorem isPshOn_iff_complexHessian_posSemidef_of_contDiffOn {N : ℕ} {U : Set (Cn N)}
    (hU : IsOpen U) {r : Cn N → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    C84.IsPshOn U r ↔ ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef := by
  rw [DF78.isPshOn_iff_complexHessian_posSemidef hU]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-- `EReal` plurisubharmonicity bridge for smooth/`C²` functions on `ℂᴺ` (supporting
`found:W9-psh`(a) and `c83:aux:W9-log-psh` Step 2): if `u : Cn N → ℝ` is `C²` on `ℂᴺ` with
`∀ z v, 0 ≤ (leviAt (cplx u) z v v).re`, then `φ(z) = (u z : EReal)` is upper semicontinuous,
`< ⊤`, not identically `⊥`, and satisfies the `EReal` circle-integral inequality against every
continuous majorant `g` on `[0, 2π]`. -/
theorem ereal_psh_of_contDiff_hessian_nonneg {N : ℕ} {u : Cn N → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hhess : ∀ (z v : Cn N), 0 ≤ (leviAt (cplx u) z v v).re) :
    let φ : Cn N → EReal := fun z => (u z : EReal)
    UpperSemicontinuous φ ∧
      (∀ z : Cn N, φ z < ⊤) ∧
      (∃ z : Cn N, φ z ≠ ⊥) ∧
      ∀ (a b : Cn N) (g : ℝ → ℝ),
        ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
        φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) := by
  have hpsh_on : C84.IsPshOn Set.univ u := ⟨hu.contDiffOn, fun z _ v => hhess z v⟩
  have hcont_psh : CConvexGromov.IsContinuousPSH Set.univ u :=
    (isContinuousPSH_iff_isPshOn isOpen_univ hu.contDiffOn).mpr hpsh_on
  dsimp only
  refine ⟨?_, fun _ => EReal.coe_lt_top _, ⟨0, EReal.coe_ne_bot _⟩, ?_⟩
  · intro x y hlt
    induction y with
    | bot => exact absurd hlt (not_lt_bot)
    | top => exact Filter.Eventually.of_forall fun _ => EReal.coe_lt_top _
    | coe r =>
        have hux : u x < r := EReal.coe_lt_coe_iff.mp hlt
        exact ((hu.continuous.tendsto x).eventually (Iio_mem_nhds hux)).mono
          fun _ hx' => EReal.coe_lt_coe_iff.mpr hx'
  · intro a b g hg_cont hmaj
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hua := hcont_psh.2 a b fun _ _ => Set.mem_univ _
    have hu_int : IntervalIntegrable (fun θ : ℝ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b))
        volume 0 (2 * Real.pi) :=
      CConvexGromov.intervalIntegrable_comp_circleDiscMap hcont_psh.1 fun _ _ => Set.mem_univ _
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc hpi_pos.le hg_cont
    have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
      intervalIntegral.integral_mono_on hpi_pos.le hu_int hg_int fun θ hθ =>
        EReal.coe_le_coe_iff.mp (hmaj θ hθ)
    exact EReal.coe_le_coe_iff.mpr
      (hua.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi_pos.le)))

end PshMultiVar

end Catlin.Standard.Psh

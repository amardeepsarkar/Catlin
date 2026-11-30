import Mathlib
import Catlin.Core.Forms
import Catlin.Standard.Algebra.W9Hadamard
import Catlin.Standard.Calculus.SmoothStep

/-!
# Catlin.Standard.Calculus.W9Stokes

Divergence theorem and Stokes' theorem on Euclidean balls `B_τ(0) ⊂ ℝ^N` (and `ℂ^q ≃ ℝ^{2q}`),
coordinate exterior-derivative identities, outward-normal-first tangent frame evaluations,
Hadamard tangent-frame estimates, and sphere-integral bounds.

Supports `Catlin.Cited.w9Stokes` and downstream `c83:aux:W9-stokes-cauchy` / `c83:thm:3`.
-/

set_option autoImplicit false

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace Catlin.Standard.Calculus.W9Stokes

section BasisHelpers

/-- Standard `i`-th basis vector of `EuclideanSpace ℝ (Fin N)`. -/
noncomputable abbrev stdE {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single i (1 : ℝ)

theorem inner_stdE_right {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    inner ℝ x (stdE i) = x i := by
  simpa [stdE] using EuclideanSpace.inner_single_right i (1 : ℝ) x

theorem norm_coord_le_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

end BasisHelpers

section RadialCutoff

/-- Smooth radial cutoff profile on `ℝ`: `1` on `(-∞, (τ - ε)²]`, decreasing to `0` on `[τ², ∞)`. -/
noncomputable def psi (τ ε s : ℝ) : ℝ :=
  1 - SmoothStep.affineStep ((τ - ε) ^ 2) (τ ^ 2) s

/-- Smooth radial cutoff `x ↦ psi τ ε (‖x‖²)` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def radCutoff {N : ℕ} (τ ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  psi τ ε (‖x‖ ^ 2)

theorem contDiff_psi (τ ε : ℝ) : ContDiff ℝ ∞ (psi τ ε) :=
  contDiff_const.sub (SmoothStep.contDiff_affineStep _ _)

theorem differentiable_psi (τ ε : ℝ) : Differentiable ℝ (psi τ ε) :=
  (contDiff_psi τ ε).differentiable (by simp)

theorem contDiff_radCutoff {N : ℕ} (τ ε : ℝ) : ContDiff ℝ ∞ (radCutoff (N := N) τ ε) :=
  (contDiff_psi τ ε).comp (contDiff_norm_sq ℝ)

theorem antitone_psi {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) : Antitone (psi τ ε) := by
  have hlt : (τ - ε) ^ 2 < τ ^ 2 := by nlinarith
  intro s₁ s₂ hs
  exact sub_le_sub_left (SmoothStep.monotone_affineStep hlt hs) 1

theorem deriv_psi_nonpos {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) (s : ℝ) :
    deriv (psi τ ε) s ≤ 0 :=
  (antitone_psi hε hετ).deriv_nonpos

theorem psi_nonneg {τ ε : ℝ} (s : ℝ) : 0 ≤ psi τ ε s := by
  unfold psi
  linarith [SmoothStep.affineStep_le_one ((τ - ε) ^ 2) (τ ^ 2) s]

theorem psi_le_one {τ ε : ℝ} (s : ℝ) : psi τ ε s ≤ 1 := by
  unfold psi
  linarith [SmoothStep.affineStep_nonneg ((τ - ε) ^ 2) (τ ^ 2) s]

theorem psi_eq_one_of_le {τ ε s : ℝ} (hε : 0 < ε) (hετ : ε < τ) (hs : s ≤ (τ - ε) ^ 2) :
    psi τ ε s = 1 := by
  have hlt : (τ - ε) ^ 2 < τ ^ 2 := by nlinarith
  simp [psi, SmoothStep.affineStep_eq_zero_of_le hlt hs]

theorem psi_eq_zero_of_ge {τ ε s : ℝ} (hε : 0 < ε) (hετ : ε < τ) (hs : τ ^ 2 ≤ s) :
    psi τ ε s = 0 := by
  have hlt : (τ - ε) ^ 2 < τ ^ 2 := by nlinarith
  simp [psi, SmoothStep.affineStep_eq_one_of_ge hlt hs]

theorem deriv_psi_eq_zero_of_le {τ ε s : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    (hs : s ≤ (τ - ε) ^ 2) : deriv (psi τ ε) s = 0 := by
  rw [← iteratedDeriv_one]
  exact SmoothStep.iteratedDeriv_eq_zero_of_const_Iio (contDiff_psi τ ε)
    (fun t ht => psi_eq_one_of_le hε hετ ht.le) le_rfl (by simp) hs

theorem deriv_psi_eq_zero_of_ge {τ ε s : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    (hs : τ ^ 2 ≤ s) : deriv (psi τ ε) s = 0 := by
  rw [← iteratedDeriv_one]
  exact SmoothStep.iteratedDeriv_eq_zero_of_const_Ioi (contDiff_psi τ ε)
    (fun t ht => psi_eq_zero_of_ge hε hετ ht.le) le_rfl (by simp) hs

theorem radCutoff_nonneg {N : ℕ} {τ ε : ℝ} (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radCutoff τ ε x :=
  psi_nonneg _

theorem radCutoff_le_one {N : ℕ} {τ ε : ℝ} (x : EuclideanSpace ℝ (Fin N)) :
    radCutoff τ ε x ≤ 1 :=
  psi_le_one _

theorem radCutoff_eq_one_of_norm_le {N : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ τ - ε) : radCutoff τ ε x = 1 :=
  psi_eq_one_of_le hε hετ (sq_le_sq' (by linarith [norm_nonneg x]) hx)

theorem radCutoff_eq_zero_of_norm_ge {N : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : τ ≤ ‖x‖) : radCutoff τ ε x = 0 :=
  psi_eq_zero_of_ge hε hετ (sq_le_sq' (by linarith) hx)

theorem hasFDerivAt_radCutoff {N : ℕ} (τ ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (radCutoff τ ε) ((2 * deriv (psi τ ε) (‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have h1 : HasDerivAt (psi τ ε) (deriv (psi τ ε) (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (differentiable_psi τ ε (‖x‖ ^ 2)).hasDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => psi τ ε (‖y‖ ^ 2))
      (deriv (psi τ ε) (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := psi τ ε) x h1 h2
  refine hcomp.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

/-- Radial profile `r ↦ psi τ ε (r²)` on `ℝ`. -/
noncomputable def rho (τ ε r : ℝ) : ℝ := psi τ ε (r ^ 2)

/-- Negative radial derivative `r ↦ -(2 * r * deriv (psi τ ε) (r²))`. -/
noncomputable def rhoWeight (τ ε r : ℝ) : ℝ := -(2 * r * deriv (psi τ ε) (r ^ 2))

theorem hasDerivAt_rho (τ ε r : ℝ) :
    HasDerivAt (rho τ ε) (2 * r * deriv (psi τ ε) (r ^ 2)) r := by
  have h1 : HasDerivAt (psi τ ε) (deriv (psi τ ε) (r ^ 2)) (r ^ 2) :=
    (differentiable_psi τ ε (r ^ 2)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hcomp : HasDerivAt (fun t : ℝ => psi τ ε (t ^ 2)) (deriv (psi τ ε) (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h₂ := psi τ ε) r h1 h2
  exact hcomp.congr_deriv (mul_comm _ _)

theorem continuous_rhoWeight (τ ε : ℝ) : Continuous (rhoWeight τ ε) := by
  unfold rhoWeight
  have hderiv : Continuous (deriv (psi τ ε)) :=
    (contDiff_psi τ ε).continuous_deriv (by simp)
  fun_prop

theorem rhoWeight_nonneg {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ rhoWeight τ ε r := by
  unfold rhoWeight
  have hle : deriv (psi τ ε) (r ^ 2) ≤ 0 := deriv_psi_nonpos hε hετ _
  nlinarith

theorem rhoWeight_eq_zero_of_le {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ τ - ε) : rhoWeight τ ε r = 0 := by
  unfold rhoWeight
  have hsq : r ^ 2 ≤ (τ - ε) ^ 2 := sq_le_sq' (by linarith) hr
  rw [deriv_psi_eq_zero_of_le hε hετ hsq]
  ring

theorem rhoWeight_eq_zero_of_ge {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) {r : ℝ}
    (hr : τ ≤ r) : rhoWeight τ ε r = 0 := by
  unfold rhoWeight
  have hsq : τ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hr
  rw [deriv_psi_eq_zero_of_ge hε hετ hsq]
  ring

theorem setIntegral_Ioo_rhoWeight {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ) :
    ∫ r in Set.Ioo (τ - ε) τ, rhoWeight τ ε r = 1 := by
  have hle : τ - ε ≤ τ := by linarith
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ r ∈ Set.uIcc (τ - ε) τ, HasDerivAt (fun t => -rho τ ε t) (rhoWeight τ ε r) r := by
    intro r _
    exact (hasDerivAt_rho τ ε r).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_rhoWeight τ ε).intervalIntegrable _ _)
  rw [hftc]
  simp [rho, psi_eq_zero_of_ge hε hετ le_rfl, psi_eq_one_of_le hε hετ le_rfl]

end RadialCutoff

section BallDivergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
private noncomputable def cutFieldDeriv {n : ℕ} (τ ε : ℝ)
    (G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F)
    (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F :=
  if x ∈ U then
    radCutoff τ ε x • fderiv ℝ (G i) x +
      ((2 * deriv (psi τ ε) (‖x‖ ^ 2)) • innerSL ℝ x).smulRight (G i x)
  else 0

private lemma hasFDerivAt_cutField {n : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U)
    (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (fun y => radCutoff τ ε y • G i y) (cutFieldDeriv τ ε G U i x) x := by
  by_cases hxU : x ∈ U
  · have hGi : HasFDerivAt (G i) (fderiv ℝ (G i) x) x :=
      ((hG i).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hc : HasFDerivAt (radCutoff τ ε)
        ((2 * deriv (psi τ ε) (‖x‖ ^ 2)) • innerSL ℝ x) x :=
      hasFDerivAt_radCutoff τ ε x
    have hsm : HasFDerivAt (fun y => radCutoff τ ε y • G i y)
        (radCutoff τ ε x • fderiv ℝ (G i) x +
          ((2 * deriv (psi τ ε) (‖x‖ ^ 2)) • innerSL ℝ x).smulRight (G i x)) x :=
      hc.fun_smul hGi
    simpa [cutFieldDeriv, hxU] using hsm
  · have hx_out : τ < ‖x‖ := by
      by_contra hle
      exact hxU (hB (mem_closedBall_zero_iff.mpr (not_lt.mp hle)))
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | τ < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : (fun y => radCutoff τ ε y • G i y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx_out] with y hy
      simp [radCutoff_eq_zero_of_norm_ge hε hετ hy.le]
    have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (0 : F)) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (0 : F) x
    simpa [cutFieldDeriv, hxU] using h0.congr_of_eventuallyEq hev

private lemma cutFieldDeriv_apply_stdE_of_norm_ge {n : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : τ ≤ ‖x‖) (i : Fin (n + 1)) :
    cutFieldDeriv τ ε G U i x (stdE i) = 0 := by
  unfold cutFieldDeriv
  split_ifs with hxU
  · have hsq : τ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hx
    simp [radCutoff_eq_zero_of_norm_ge hε hετ hx, deriv_psi_eq_zero_of_ge hε hετ hsq]
  · rfl

private lemma cutFieldDeriv_apply_stdE_of_mem_ball {n : ℕ} {τ ε : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ) (i : Fin (n + 1)) :
    cutFieldDeriv τ ε G U i x (stdE i) =
      radCutoff τ ε x • fderiv ℝ (G i) x (stdE i) +
        (2 * deriv (psi τ ε) (‖x‖ ^ 2) * x i) • G i x := by
  have hxU : x ∈ U := hB (Metric.ball_subset_closedBall hx)
  simp [cutFieldDeriv, hxU, innerSL_apply_apply, inner_stdE_right]

private lemma continuousOn_div_G {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) U := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hf : ContinuousOn (fun x => fderiv ℝ (G i) x) U := by
    have hcont := (hG i).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
    refine hcont.congr fun x hx => ?_
    exact (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
      (((hG i).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)).symm
  exact (ContinuousLinearMap.apply ℝ F (stdE i)).continuous.comp_continuousOn hf

private lemma continuous_cutFieldDiv {n : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    Continuous (fun x => ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxU : x ∈ U
  · have hcut : ContinuousOn (radCutoff (N := n + 1) τ ε) U :=
      (contDiff_radCutoff τ ε).continuous.continuousOn
    have hdiv : ContinuousOn (fun y => ∑ i, fderiv ℝ (G i) y (stdE i)) U :=
      continuousOn_div_G hU hG
    have hpsi_deriv : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        2 * deriv (psi τ ε) (‖y‖ ^ 2)) :=
      continuous_const.mul (((contDiff_psi τ ε).continuous_deriv (by simp)).comp
        (continuous_norm.pow 2))
    have hsum_on : ContinuousOn
        (fun y => radCutoff τ ε y • (∑ i, fderiv ℝ (G i) y (stdE i)) +
          ∑ i, (2 * deriv (psi τ ε) (‖y‖ ^ 2) * y i) • G i y) U := by
      refine (hcut.smul hdiv).add (continuousOn_finsetSum _ fun i _ => ?_)
      have hyi : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i)
      exact (hpsi_deriv.mul hyi).continuousOn.smul ((hG i).continuousOn)
    refine (hsum_on.continuousAt (hU.mem_nhds hxU)).congr ?_
    filter_upwards [hU.mem_nhds hxU] with y hy
    simp [cutFieldDeriv, hy, innerSL_apply_apply, inner_stdE_right, Finset.sum_add_distrib,
      Finset.smul_sum]
  · have hx_out : τ < ‖x‖ := by
      by_contra hle
      exact hxU (hB (mem_closedBall_zero_iff.mpr (not_lt.mp hle)))
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | τ < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [hopen.mem_nhds hx_out] with y hy
    symm
    exact Finset.sum_eq_zero fun i _ => cutFieldDeriv_apply_stdE_of_norm_ge hε hετ hy.le i

private lemma integral_ball_radCutoff_eq {n : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
      radCutoff τ ε x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) =
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
      (-2 * deriv (psi τ ε) (‖x‖ ^ 2)) • ∑ i : Fin (n + 1), x i • G i x := by
  let M : ℝ := τ + 1
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [hε.trans hετ]
  let a : Fin (n + 1) → ℝ := fun _ => -M
  let b : Fin (n + 1) → ℝ := fun _ => M
  let Q : Set (Fin (n + 1) → ℝ) := Set.Icc a b
  have hle : a ≤ b := fun _ => by dsimp [a, b]; linarith
  let toE : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
  let fBox : Fin (n + 1) → (Fin (n + 1) → ℝ) → F :=
    fun i y => radCutoff τ ε (toE y) • G i (toE y)
  let fBox' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] F :=
    fun i y => (cutFieldDeriv τ ε G U i (toE y)).comp toE
  have hcont_cut : Continuous (fun x => ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i)) :=
    continuous_cutFieldDiv hε hετ hU hB hG
  have hGcut_cont : ∀ i, Continuous (fun x => radCutoff τ ε x • G i x) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro x
    exact (hasFDerivAt_cutField hε hετ hU hB hG i x).continuousAt
  have hbox_div :
      (∫ y in Q, ∑ i : Fin (n + 1), fBox' i y (Pi.single i 1)) = 0 := by
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle
      fBox fBox' ∅ countable_empty
      (fun i => (hGcut_cont i).comp toE.continuous |>.continuousOn)
      (fun y _ i => (hasFDerivAt_cutField hε hετ hU hB hG i (toE y)).comp y toE.hasFDerivAt)
      (((hcont_cut.comp toE.continuous).congr fun y => by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [fBox', toE, stdE, PiLp.toLp_single]).continuousOn.integrableOn_Icc)
    rw [hdiv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hface_zero : ∀ (c : ℝ) (hc : M ≤ |c|) (z : Fin n → ℝ),
        fBox i (i.insertNth c z) = 0 := by
      intro c hc z
      have hnorm : τ ≤ ‖toE (i.insertNth c z)‖ := by
        have hcoord := norm_coord_le_norm (toE (i.insertNth c z)) i
        have hval : (toE (i.insertNth c z)) i = c := by simp [toE]
        rw [hval] at hcoord
        linarith [show τ < M from by dsimp [M]; linarith]
      simp [fBox, radCutoff_eq_zero_of_norm_ge hε hετ hnorm]
    have hf : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        fBox i (i.insertNth (b i) x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z _ =>
        hface_zero (b i) (by simp [b, abs_of_nonneg hM0]) z
    have hb : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        fBox i (i.insertNth (a i) x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z _ =>
        hface_zero (a i) (by simp [a, abs_neg, abs_of_nonneg hM0]) z
    rw [hf, hb, sub_zero]
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
  have hQ_eq : (∫ y in Q, ∑ i : Fin (n + 1), fBox' i y (Pi.single i 1)) =
      ∫ x in WithLp.toLp 2 '' Q, ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i) := by
    rw [← hmp.setIntegral_preimage_emb hemb _ (WithLp.toLp 2 '' Q)]
    have hpre : (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) ⁻¹' (WithLp.toLp 2 '' Q) = Q :=
      Set.preimage_image_eq Q (WithLp.toLp_injective 2)
    rw [hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    change fBox' i y (Pi.single i 1) = cutFieldDeriv τ ε G U i (WithLp.toLp 2 y) (stdE i)
    simp [fBox', toE, stdE, PiLp.toLp_single]
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ WithLp.toLp 2 '' Q := by
    rintro x hx
    refine ⟨x.ofLp, ?_, by simp⟩
    have hlt : ‖x‖ < τ := mem_ball_zero_iff.mp hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hci := abs_le.mp (norm_coord_le_norm x i)
      dsimp [a, M]; linarith [hci.1]
    · have hci := abs_le.mp (norm_coord_le_norm x i)
      dsimp [b, M]; linarith [hci.2]
  have hbox_to_ball :
      (∫ x in WithLp.toLp 2 '' Q, ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i)) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (hemb.measurableSet_image.mpr measurableSet_Icc).nullMeasurableSet hball_sub
      (Eventually.of_forall fun x hx => ?_)
    refine Finset.sum_eq_zero fun i _ => cutFieldDeriv_apply_stdE_of_norm_ge hε hετ ?_ i
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have htot :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i)) = 0 := by
    rw [← hbox_to_ball, ← hQ_eq, hbox_div]
  have hsplit :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i)) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        radCutoff τ ε x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) +
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ i : Fin (n + 1), (2 * deriv (psi τ ε) (‖x‖ ^ 2) * x i) • G i x) := by
    have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ) :=
      (continuousOn_div_G hU hG).mono hB
    have hint1 : IntegrableOn
        (fun x => radCutoff τ ε x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ) :=
      (((contDiff_radCutoff τ ε).continuous.continuousOn.smul hdiv_cont).integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ)).mono_set
        Metric.ball_subset_closedBall
    have hpsi_deriv : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        2 * deriv (psi τ ε) (‖y‖ ^ 2)) :=
      continuous_const.mul (((contDiff_psi τ ε).continuous_deriv (by simp)).comp
        (continuous_norm.pow 2))
    have hint2 : IntegrableOn
        (fun x => ∑ i : Fin (n + 1), (2 * deriv (psi τ ε) (‖x‖ ^ 2) * x i) • G i x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ) := by
      refine (ContinuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ) ?_).mono_set
        Metric.ball_subset_closedBall
      refine continuousOn_finsetSum _ fun i _ => ?_
      have hyi : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i)
      exact (hpsi_deriv.mul hyi).continuousOn.smul ((hG i).continuousOn.mono hB)
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
            ∑ i : Fin (n + 1), cutFieldDeriv τ ε G U i x (stdE i))
        = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
            (radCutoff τ ε x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) +
            (∑ i : Fin (n + 1), (2 * deriv (psi τ ε) (‖x‖ ^ 2) * x i) • G i x) := by
            refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
            simp_rw [cutFieldDeriv_apply_stdE_of_mem_ball hB hx, Finset.sum_add_distrib,
              ← Finset.smul_sum]
      _ = _ := integral_add hint1 hint2
  have hneg :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        radCutoff τ ε x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) =
      -(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ i : Fin (n + 1), (2 * deriv (psi τ ε) (‖x‖ ^ 2) * x i) • G i x) := by
    rw [hsplit] at htot
    exact eq_neg_of_add_eq_zero_left htot
  rw [hneg, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_smul, smul_smul]
  congr 1
  ring

private lemma polar_cut_integrable_and_eq {n : ℕ} {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        ∫ r in Set.Ioo (τ - ε) τ,
          rhoWeight τ ε r • (r ^ n • ∑ i : Fin (n + 1), u.1 i • G i (r • u.1)))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
      (-2 * deriv (psi τ ε) (‖x‖ ^ 2)) • ∑ i : Fin (n + 1), x i • G i x) =
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∫ r in Set.Ioo (τ - ε) τ,
        rhoWeight τ ε r • (r ^ n • ∑ i : Fin (n + 1), u.1 i • G i (r • u.1)))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let g : E → F := fun x =>
    if ‖x‖ < τ then (-2 * deriv (psi τ ε) (‖x‖ ^ 2)) • ∑ i : Fin (n + 1), x i • G i x else 0
  have hg_ball :
      (∫ x in Metric.ball (0 : E) τ,
        (-2 * deriv (psi τ ε) (‖x‖ ^ 2)) • ∑ i : Fin (n + 1), x i • G i x) =
      ∫ x : E, g x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [g, Set.indicator, Metric.mem_ball, dist_zero_right]
  have hpsi_deriv : Continuous (fun y : E => -2 * deriv (psi τ ε) (‖y‖ ^ 2)) :=
    continuous_const.mul (((contDiff_psi τ ε).continuous_deriv (by simp)).comp
      (continuous_norm.pow 2))
  have hg_int_ball : IntegrableOn
      (fun x : E => (-2 * deriv (psi τ ε) (‖x‖ ^ 2)) • ∑ i : Fin (n + 1), x i • G i x)
      (Metric.ball 0 τ) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E) τ) ?_).mono_set
      Metric.ball_subset_closedBall
    refine hpsi_deriv.continuousOn.smul (continuousOn_finsetSum _ fun i _ => ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).continuousOn.smul
      ((hG i).continuousOn.mono hB)
  have hg_int : Integrable g (volume : Measure E) := by
    have := (integrable_indicator_iff (μ := (volume : Measure E)) measurableSet_ball).mpr hg_int_ball
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [g, Set.indicator, Metric.mem_ball, dist_zero_right]
  have hg_sub : (∫ x : E, g x) = ∫ x : ({(0 : E)}ᶜ : Set E), g x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl g, restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow n)) := by
    convert Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
    simp [E]
  have hcancel : (fun x : ({(0 : E)}ᶜ : Set E) => g (‖x.1‖ • ‖x.1‖⁻¹ • x.1)) =
      (fun x : ({(0 : E)}ᶜ : Set E) => g x.1) := by
    funext x
    have hnx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    rw [smul_smul, mul_inv_cancel₀ hnx, one_smul]
  have hcomp :
      (∫ x : ({(0 : E)}ᶜ : Set E), g x.1 ∂(volume.comap Subtype.val)) =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow n)) := by
    have heq := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
    simpa [Function.comp_def, hcancel] using heq
  have hg_prod_int : Integrable
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow n)) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hcomap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) => g x.1)
        ((volume : Measure E).comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
        hg_int.integrableOn
    simpa [Function.comp_def, hcancel] using hcomap
  have hinner_eq : ∀ u : Metric.sphere (0 : E) 1,
      (∫ r : Set.Ioi (0 : ℝ), g (r.1 • u.1) ∂(Measure.volumeIoiPow n)) =
      ∫ r in Set.Ioo (τ - ε) τ,
        rhoWeight τ ε r • (r ^ n • ∑ i : Fin (n + 1), u.1 i • G i (r • u.1)) := by
    intro u
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · rw [integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ n) • g (r • u.1))]
      have hIoo_sub : Set.Ioo (τ - ε) τ ⊆ Set.Ioi (0 : ℝ) := fun r hr => Set.mem_Ioi.mpr (by linarith [hr.1, hετ])
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        hIoo_sub (Eventually.of_forall fun r hr => ?_)).trans ?_
      · rcases hr with ⟨hr0, hnot⟩
        have hr0_pos : 0 < r := hr0
        have hnorm_r : ‖r • u.1‖ = r := by simp [norm_smul, hu_norm, abs_of_pos hr0_pos]
        by_cases hlt : r < τ
        · have hle : r ≤ τ - ε := by
            by_contra hgt
            exact hnot ⟨not_le.mp hgt, hlt⟩
          have hderiv : deriv (psi τ ε) (r ^ 2) = 0 :=
            deriv_psi_eq_zero_of_le hε hετ (sq_le_sq' (by linarith) hle)
          simp [g, hnorm_r, hderiv]
        · simp [g, hnorm_r, hlt]
      · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := by linarith [hr.1]
        have hnorm_r : ‖r • u.1‖ = r := by simp [norm_smul, hu_norm, abs_of_pos hr0]
        simp only [g, hnorm_r, hr.2, ↓reduceIte, NNReal.smul_def,
          Real.coe_toNNReal _ (pow_nonneg hr0.le n)]
        have hsmul : ∀ i : Fin (n + 1), (r • u.1) i • G i (r • u.1) = r • (u.1 i • G i (r • u.1)) :=
          fun i => by rw [PiLp.smul_apply, smul_eq_mul, smul_smul]
        simp_rw [hsmul, ← Finset.smul_sum, smul_smul]
        congr 1
        unfold rhoWeight
        ring
    · exact (measurable_subtype_coe.pow_const n).real_toNNReal
  refine ⟨?_, ?_⟩
  · exact hg_prod_int.integral_prod_left.congr (ae_of_all _ fun u => hinner_eq u)
  · rw [hg_ball, hg_sub, hcomp, integral_prod _ hg_prod_int]
    exact integral_congr_ae (ae_of_all _ fun u => hinner_eq u)

private lemma integral_divergence_ball_succ (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
      ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)) =
    τ ^ n • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∑ i : Fin (n + 1), u.1 i • G i (τ • u.1))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  wlog hF : CompleteSpace F generalizing
  · simp [MeasureTheory.integral, hF]
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ε : ℕ → ℝ := fun k => τ / (k + 2 : ℝ)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => div_pos hτ (by positivity)
  have hε_lt : ∀ k : ℕ, ε k < τ := fun k => by
    dsimp [ε]
    exact div_lt_self hτ (by linarith)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let lhsSeq : ℕ → F := fun k =>
    ∫ x in Metric.ball (0 : E) τ,
      radCutoff τ (ε k) x • ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)
  let rhsSeq : ℕ → F := fun k =>
    ∫ u : Metric.sphere (0 : E) 1,
      (∫ r in Set.Ioo (τ - ε k) τ,
        rhoWeight τ (ε k) r • (r ^ n • ∑ i : Fin (n + 1), u.1 i • G i (r • u.1)))
      ∂(volume : Measure E).toSphere
  have heq_seq : ∀ k : ℕ, lhsSeq k = rhsSeq k := fun k =>
    (integral_ball_radCutoff_eq (hε_pos k) (hε_lt k) hU hB hG).trans
      (polar_cut_integrable_and_eq (hε_pos k) (hε_lt k) hB hG).2
  have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))
      (Metric.closedBall (0 : E) τ) :=
    (continuousOn_div_G hU hG).mono hB
  have hdiv_int : IntegrableOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))
      (Metric.ball 0 τ) :=
    (hdiv_cont.integrableOn_compact (isCompact_closedBall (0 : E) τ)).mono_set
      Metric.ball_subset_closedBall
  have hLHS : Tendsto lhsSeq atTop
      (𝓝 (∫ x in Metric.ball (0 : E) τ, ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)‖) ?_ hdiv_int.norm ?_ ?_
    · intro k
      exact ((contDiff_radCutoff τ (ε k)).continuous.continuousOn.smul
        ((continuousOn_div_G hU hG).mono hB)).mono Metric.ball_subset_closedBall
        |>.aestronglyMeasurable measurableSet_ball
    · intro k
      filter_upwards with x
      rw [norm_smul, Real.norm_of_nonneg (radCutoff_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (radCutoff_le_one x)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx_lt : ‖x‖ < τ := mem_ball_zero_iff.mp hx
      have h_ev : ∀ᶠ k in atTop, radCutoff τ (ε k) x = 1 := by
        filter_upwards [hε_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hx_lt))] with k hk
        exact radCutoff_eq_one_of_norm_le (hε_pos k) (hε_lt k) (by linarith)
      have h1 : Tendsto (fun k => radCutoff τ (ε k) x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (h_ev.mono fun _ hk => hk.symm)
      simpa using h1.smul (tendsto_const_nhds (x := ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i)))
  let K : ℝ × Metric.sphere (0 : E) 1 → F :=
    fun p => p.1 ^ n • ∑ i : Fin (n + 1), p.2.1 i • G i (p.1 • p.2.1)
  have hK_cont : ContinuousOn K (Set.Icc (τ / 2) τ ×ˢ Set.univ) := by
    have hsub : Set.MapsTo (fun p : ℝ × Metric.sphere (0 : E) 1 => p.1 • p.2.1)
        (Set.Icc (τ / 2) τ ×ˢ Set.univ) (Metric.closedBall (0 : E) τ) := by
      rintro ⟨r, u⟩ ⟨hr, _⟩
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp only [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)]
      exact hr.2
    refine ContinuousOn.smul (continuous_fst.pow n).continuousOn
      (continuousOn_finsetSum _ fun i _ => ?_)
    have hcoord : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 => p.2.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp
        (continuous_subtype_val.comp continuous_snd)
    have hG_comp : ContinuousOn (fun p : ℝ × Metric.sphere (0 : E) 1 => G i (p.1 • p.2.1))
        (Set.Icc (τ / 2) τ ×ˢ Set.univ) :=
      ((hG i).continuousOn.mono hB).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn hsub
    exact hcoord.continuousOn.smul hG_comp
  have hK_comp : IsCompact (Set.Icc (τ / 2) τ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1))) :=
    isCompact_Icc.prod isCompact_univ
  have hK_uc : UniformContinuousOn K (Set.Icc (τ / 2) τ ×ˢ Set.univ) :=
    hK_comp.uniformContinuousOn_of_continuous hK_cont
  let rhsLim : F := τ ^ n • ∫ u : Metric.sphere (0 : E) 1,
    (∑ i : Fin (n + 1), u.1 i • G i (τ • u.1)) ∂(volume : Measure E).toSphere
  have hrhsLim_eq : rhsLim = ∫ u : Metric.sphere (0 : E) 1, K (τ, u) ∂(volume : Measure E).toSphere := by
    dsimp only [rhsLim]
    rw [← integral_smul]
  have hK_lim_int : Integrable (fun u : Metric.sphere (0 : E) 1 => K (τ, u))
      (volume : Measure E).toSphere := by
    have hc : Continuous (fun u : Metric.sphere (0 : E) 1 => K (τ, u)) := by
      have hcont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 => K (τ, u)) Set.univ :=
        hK_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun u _ => ⟨⟨by linarith, le_rfl⟩, Set.mem_univ _⟩)
      exact continuousOn_univ.mp hcont
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS : Tendsto rhsSeq atTop (𝓝 rhsLim) := by
    rw [hrhsLim_eq, Metric.tendsto_atTop]
    intro δ hδ
    let M_area : ℝ := (volume : Measure E).toSphere.real Set.univ
    have hM_pos : 0 < M_area := by
      dsimp [M_area]
      rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
      refine mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ?_
      rw [Measure.real]
      exact ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
    rcases Metric.uniformContinuousOn_iff.mp hK_uc (δ / (2 * M_area)) (by positivity) with
      ⟨η, hη, hη_bound⟩
    have hk_ev : ∀ᶠ k in atTop, ε k < min (τ / 2) η :=
      hε_tendsto.eventually (gt_mem_nhds (lt_min (by positivity) hη))
    rw [Filter.eventually_atTop] at hk_ev
    obtain ⟨N₀, hN₀⟩ := hk_ev
    refine ⟨N₀, fun k hk => ?_⟩
    have hεk_half : ε k < τ / 2 := lt_of_lt_of_le (hN₀ k hk) (min_le_left _ _)
    have hεk_η : ε k < η := lt_of_lt_of_le (hN₀ k hk) (min_le_right _ _)
    have h_inner_bound : ∀ u : Metric.sphere (0 : E) 1,
        ‖(∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (r, u)) - K (τ, u)‖ ≤
          δ / (2 * M_area) := by
      intro u
      have hw_int : IntegrableOn (rhoWeight τ (ε k)) (Set.Ioo (τ - ε k) τ) :=
        (continuous_rhoWeight τ (ε k)).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioo_subset_Icc_self
      have hK_u_int : IntegrableOn (fun r => rhoWeight τ (ε k) r • K (r, u))
          (Set.Ioo (τ - ε k) τ) := by
        refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
        refine (continuous_rhoWeight τ (ε k)).continuousOn.smul ?_
        have hcomp : ContinuousOn (fun r : ℝ => K (r, u)) (Set.Icc (τ / 2) τ) :=
          hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun r hr => ⟨hr, Set.mem_univ _⟩)
        exact hcomp.mono (Set.Icc_subset_Icc_left (by linarith))
      have hconst_eq : K (τ, u) =
          ∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (τ, u) := by
        rw [integral_smul_const, setIntegral_Ioo_rhoWeight (hε_pos k) (hε_lt k), one_smul]
      rw [hconst_eq, ← integral_sub hK_u_int (hw_int.smul_const (K (τ, u)))]
      have hsub_le : ∀ r ∈ Set.Ioo (τ - ε k) τ,
          ‖rhoWeight τ (ε k) r • K (r, u) - rhoWeight τ (ε k) r • K (τ, u)‖ ≤
            (δ / (2 * M_area)) * rhoWeight τ (ε k) r := by
        intro r hr
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg
          (rhoWeight_nonneg (hε_pos k) (hε_lt k) (by linarith [hr.1, hε_lt k]))]
        have hr_mem : (r, u) ∈ Set.Icc (τ / 2) τ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1)) :=
          ⟨⟨by linarith [hr.1], hr.2.le⟩, Set.mem_univ _⟩
        have hτ_mem : (τ, u) ∈ Set.Icc (τ / 2) τ ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1)) :=
          ⟨⟨by linarith, le_rfl⟩, Set.mem_univ _⟩
        have hdist : dist (r, u) (τ, u) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_neg (sub_neg.mpr hr.2)]
          linarith [hr.1]
        have hKd : ‖K (r, u) - K (τ, u)‖ < δ / (2 * M_area) := by
          simpa [dist_eq_norm] using hη_bound (r, u) hr_mem (τ, u) hτ_mem hdist
        have hr0 : 0 ≤ r := by linarith [hr.1, hεk_half]
        have hw_nn : 0 ≤ rhoWeight τ (ε k) r := rhoWeight_nonneg (hε_pos k) (hε_lt k) hr0
        rw [mul_comm (rhoWeight τ (ε k) r)]
        exact mul_le_mul_of_nonneg_right hKd.le hw_nn
      calc ‖∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (r, u) -
              rhoWeight τ (ε k) r • K (τ, u)‖
          ≤ ∫ r in Set.Ioo (τ - ε k) τ,
              ‖rhoWeight τ (ε k) r • K (r, u) - rhoWeight τ (ε k) r • K (τ, u)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Set.Ioo (τ - ε k) τ, (δ / (2 * M_area)) * rhoWeight τ (ε k) r := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hsub_le
            · exact (hK_u_int.sub (hw_int.smul_const _)).norm
            · exact hw_int.const_mul _
        _ = (δ / (2 * M_area)) * ∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r :=
            integral_const_mul _ _
        _ = δ / (2 * M_area) := by
            rw [setIntegral_Ioo_rhoWeight (hε_pos k) (hε_lt k), mul_one]
    have hrhs_int : Integrable
        (fun u : Metric.sphere (0 : E) 1 =>
          ∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (r, u))
        (volume : Measure E).toSphere :=
      (polar_cut_integrable_and_eq (hε_pos k) (hε_lt k) hB hG).1
    rw [dist_eq_norm, ← integral_sub hrhs_int hK_lim_int]
    calc ‖∫ u : Metric.sphere (0 : E) 1,
            ((∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (r, u)) - K (τ, u))
            ∂(volume : Measure E).toSphere‖
        ≤ ∫ u : Metric.sphere (0 : E) 1,
            ‖(∫ r in Set.Ioo (τ - ε k) τ, rhoWeight τ (ε k) r • K (r, u)) - K (τ, u)‖
            ∂(volume : Measure E).toSphere :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u : Metric.sphere (0 : E) 1, (δ / (2 * M_area)) ∂(volume : Measure E).toSphere := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ h_inner_bound)
      _ = M_area * (δ / (2 * M_area)) := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real]
      _ = δ / 2 := by
          field_simp [hM_pos.ne']
      _ < δ := half_lt_self hδ
  have hLHS' : Tendsto rhsSeq atTop
      (𝓝 (∫ x in Metric.ball (0 : E) τ, ∑ i : Fin (n + 1), fderiv ℝ (G i) x (stdE i))) :=
    hLHS.congr heq_seq
  exact tendsto_nhds_unique hLHS' hRHS

/-- Divergence theorem on the open ball `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ`
for `1 ≤ N`, `0 < τ`, and any `C¹` vector field `G : Fin N → EuclideanSpace ℝ (Fin N) → F`
on an open neighbourhood `U` of `Metric.closedBall 0 τ`. -/
theorem integral_divergence_ball {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {G : Fin N → EuclideanSpace ℝ (Fin N) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      ∑ i : Fin N, fderiv ℝ (G i) x (stdE i)) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ i : Fin N, u.1 i • G i (τ • u.1))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  cases N with
  | zero => exact absurd hN (by decide)
  | succ n => simpa using integral_divergence_ball_succ n hτ hU hB hG

end BallDivergence

section BasisHelpersExtra

theorem stdE_apply {N : ℕ} (i j : Fin N) :
    (stdE i : EuclideanSpace ℝ (Fin N)) j = if j = i then 1 else 0 := by
  simp [stdE]

theorem sum_apply_euclidean {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, ih]

theorem eq_sum_stdE {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    x = ∑ i : Fin N, x i • stdE i := by
  ext j
  rw [sum_apply_euclidean]
  simp [stdE]

end BasisHelpersExtra

section CoordinateForms

open Catlin

/-- Multi-index of size `N - 1` in `Fin N` obtained by omitting `m : Fin N`. -/
def omitIdx {N : ℕ} (m : Fin N) : MultiIdx N (N - 1) :=
  ⟨Finset.univ.erase m, by simp⟩

@[simp] theorem coe_omitIdx {N : ℕ} (m : Fin N) :
    (omitIdx m).1 = Finset.univ.erase m := rfl

theorem omitIdx_injective {N : ℕ} : Function.Injective (omitIdx (N := N)) := by
  intro m₁ m₂ h
  have h1 : Finset.univ.erase m₁ = Finset.univ.erase m₂ := congrArg Subtype.val h
  by_contra hne
  have hm₁ : m₁ ∈ Finset.univ.erase m₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩
  rw [← h1] at hm₁
  exact (Finset.notMem_erase m₁ Finset.univ) hm₁

theorem omitIdx_surjective {N : ℕ} (hN : 1 ≤ N) : Function.Surjective (omitIdx (N := N)) := by
  intro L
  have hcard : (Finset.univ \ L.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ L.1), Finset.card_univ, Fintype.card_fin, L.2]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  refine ⟨m, MultiIdx.ext ?_⟩
  ext x
  have hmem : x ∈ Finset.univ \ L.1 ↔ x = m := by
    rw [hm, Finset.mem_singleton]
  simp only [coe_omitIdx, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hx
    by_contra hnot
    exact hx (hmem.mp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩))
  · intro hx hxm
    have this_m : m ∈ Finset.univ \ L.1 := by
      rw [hm]
      exact Finset.mem_singleton_self m
    rw [Finset.mem_sdiff] at this_m
    exact this_m.2 (hxm ▸ hx)

/-- Bijection `Fin N ≃ MultiIdx N (N - 1)` sending `m` to `Finset.univ.erase m`. -/
noncomputable def omitIdxEquiv {N : ℕ} (hN : 1 ≤ N) : Fin N ≃ MultiIdx N (N - 1) :=
  Equiv.ofBijective omitIdx ⟨omitIdx_injective, omitIdx_surjective hN⟩

theorem omitIdx_toTuple_succAbove {n : ℕ} (m : Fin (n + 1)) :
    (omitIdx m).toTuple = m.succAbove := by
  have hof : MultiIdx.ofTuple (Fin.strictMono_succAbove m).injective = omitIdx m := by
    apply MultiIdx.ext
    ext x
    rw [MultiIdx.mem_ofTuple, coe_omitIdx, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, rfl⟩
      exact m.succAbove_ne r
    · intro hne
      exact Fin.exists_succAbove_eq hne
  rw [← hof]
  exact MultiIdx.toTuple_ofTuple_of_strictMono (Fin.strictMono_succAbove m)

/-- Hadamard bound for the `k × k` coordinate minor matrix `(v b (L.toTuple a))`:
`|det(v_b(L_a))| ≤ ∏ b, ‖v_b‖` (`Catlin.Standard.Algebra.abs_det_real_le_prod_row_norm`). -/
theorem abs_det_subcoord_le_prod_norm {N k : ℕ} (L : MultiIdx N k)
    (v : Fin k → EuclideanSpace ℝ (Fin N)) :
    |(Matrix.of fun a b : Fin k => v b (L.toTuple a)).det| ≤ ∏ b : Fin k, ‖v b‖ := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun b a : Fin k => v b (L.toTuple a)
  have hdet : (Matrix.of fun a b : Fin k => v b (L.toTuple a)).det = M.det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet]
  refine (Catlin.Standard.Algebra.abs_det_real_le_prod_row_norm M).trans ?_
  gcongr with b
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hsum : (∑ a : Fin k, ‖(WithLp.toLp 2 (M b) : EuclideanSpace ℝ (Fin k)) a‖ ^ 2) =
      ∑ i ∈ Finset.univ.map ⟨L.toTuple, L.injective_toTuple⟩, ‖v b i‖ ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

/-- Standard coordinate `k`-form `dx_L` on `EuclideanSpace ℝ (Fin N)` for `L : MultiIdx N k`. -/
noncomputable def dxForm {N k : ℕ} (L : MultiIdx N k) :
    (EuclideanSpace ℝ (Fin N)) [⋀^Fin k]→L[ℝ] ℝ :=
  let M_alt : AlternatingMap ℝ (EuclideanSpace ℝ (Fin N)) ℝ (Fin k) :=
    Matrix.detRowAlternating.compLinearMap
      { toFun := fun x a => x (L.toTuple a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  AlternatingMap.mkContinuous M_alt 1 fun v => by
    change |(Matrix.of fun b a : Fin k => v b (L.toTuple a)).det| ≤ 1 * ∏ b : Fin k, ‖v b‖
    rw [one_mul, ← Matrix.det_transpose]
    exact abs_det_subcoord_le_prod_norm L v

theorem dxForm_apply {N k : ℕ} (L : MultiIdx N k) (v : Fin k → EuclideanSpace ℝ (Fin N)) :
    dxForm L v = (Matrix.of fun a b : Fin k => v b (L.toTuple a)).det := by
  change (Matrix.of fun b a : Fin k => v b (L.toTuple a)).det = _
  rw [← Matrix.det_transpose]
  rfl

/-- Hadamard inequality on coordinate `k`-forms: `|dx_L(v_1, …, v_k)| ≤ ∏ b, ‖v_b‖`. -/
theorem abs_dxForm_le_prod_norm {N k : ℕ} (L : MultiIdx N k)
    (v : Fin k → EuclideanSpace ℝ (Fin N)) :
    |dxForm L v| ≤ ∏ b : Fin k, ‖v b‖ := by
  rw [dxForm_apply]
  exact abs_det_subcoord_le_prod_norm L v

/-- Unit-norm frame bound: if `∀ b, ‖v b‖ ≤ 1`, then `|dx_L(v)| ≤ 1`. -/
theorem abs_dxForm_le_one_of_norm_le_one {N k : ℕ} (L : MultiIdx N k)
    {v : Fin k → EuclideanSpace ℝ (Fin N)} (hv : ∀ b, ‖v b‖ ≤ 1) :
    |dxForm L v| ≤ 1 := by
  refine (abs_dxForm_le_prod_norm L v).trans ?_
  calc ∏ b : Fin k, ‖v b‖ ≤ ∏ _b : Fin k, (1 : ℝ) := by
        gcongr with b
        exact hv b
    _ = 1 := by simp

/-- Orthonormal frame bound: if `Orthonormal ℝ v`, then `|dx_L(v)| ≤ 1`. -/
theorem abs_dxForm_le_one_of_orthonormal {N k : ℕ} (L : MultiIdx N k)
    {v : Fin k → EuclideanSpace ℝ (Fin N)} (hv : Orthonormal ℝ v) :
    |dxForm L v| ≤ 1 :=
  abs_dxForm_le_one_of_norm_le_one L fun b => (hv.1 b).le

/-- Duality of `dxForm L` and `stdE ∘ K.toTuple`. -/
theorem dxForm_stdE {N k : ℕ} (K L : MultiIdx N k) :
    dxForm L (stdE ∘ K.toTuple) = if K = L then 1 else 0 := by
  rw [dxForm_apply]
  by_cases hKL : K = L
  · subst hKL
    simp only [↓reduceIte]
    have hmat : (Matrix.of fun a b : Fin k => (stdE (K.toTuple b)) (K.toTuple a)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, stdE_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, K.injective_toTuple.ne hab]
    change (Matrix.of fun a b : Fin k => (stdE (K.toTuple b)) (K.toTuple a)).det = 1
    rw [hmat, Matrix.det_one]
  · simp only [hKL, ↓reduceIte]
    have hsub : ¬ L.1 ⊆ K.1 := by
      intro hsub
      exact hKL (MultiIdx.ext (Finset.eq_of_subset_of_card_le hsub (by rw [K.2, L.2])).symm)
    obtain ⟨x, hxL, hxK⟩ := Finset.not_subset.mp hsub
    obtain ⟨a, rfl⟩ := (L.mem_iff_exists_toTuple x).mp hxL
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.of_apply, Function.comp_apply, stdE_apply]
    have hne : L.toTuple a ≠ K.toTuple b := fun heq => hxK (heq ▸ K.toTuple_mem b)
    simp [hne]

/-- Continuous linear evaluation map `η ↦ η v` on alternating `k`-forms. -/
noncomputable def evalAltCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (v : Fin k → E) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun η => η v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i : Fin k, ‖v i‖)
    (fun η => by simpa [mul_comm] using η.le_opNorm v)

@[simp] theorem evalAltCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (v : Fin k → E)
    (η : E [⋀^Fin k]→L[ℝ] F) :
    evalAltCLM v η = η v := rfl

/-- Scale a real-valued continuous alternating `k`-form `α` by a vector `c : F` (`v ↦ α v • c`),
bundled as a continuous linear map in `c`. -/
noncomputable def formSmulRight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    F →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun c =>
        ((ContinuousLinearMap.id ℝ ℝ).smulRight c).compContinuousAlternatingMap α
      map_add' := fun c₁ c₂ => by
        ext v
        simp [smul_add]
      map_smul' := fun r c => by
        ext v
        simp [smul_smul, mul_comm] }
    ‖α‖
    (fun c => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg α) (norm_nonneg c))
        fun v => ?_
      change ‖α v • c‖ ≤ (‖α‖ * ‖c‖) * ∏ i, ‖v i‖
      rw [norm_smul, Real.norm_eq_abs]
      calc |α v| * ‖c‖ ≤ (‖α‖ * ∏ i, ‖v i‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right (α.le_opNorm v) (norm_nonneg c)
        _ = (‖α‖ * ‖c‖) * ∏ i, ‖v i‖ := by ring)

@[simp] theorem formSmulRight_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (c : F) (v : Fin k → E) :
    formSmulRight α c v = α v • c := rfl

/-- Continuous linear map given by precomposing alternating `k`-forms with a fixed `L : E₁ →L[ℝ] E₂`. -/
noncomputable def compCLMAlt {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (L : E₁ →L[ℝ] E₂) :
    (E₂ [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E₁ [⋀^Fin k]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun α => α.compContinuousLinearMap L
      map_add' := fun α₁ α₂ => by ext v; simp
      map_smul' := fun r α => by ext v; simp }
    (‖L‖ ^ k)
    (fun α => by
      refine ContinuousAlternatingMap.opNorm_le_bound _
        (mul_nonneg (pow_nonneg (norm_nonneg L) k) (norm_nonneg α)) fun v => ?_
      change ‖α (fun i => L (v i))‖ ≤ (‖L‖ ^ k * ‖α‖) * ∏ i : Fin k, ‖v i‖
      calc ‖α (fun i => L (v i))‖
          ≤ ‖α‖ * ∏ i : Fin k, ‖L (v i)‖ := α.le_opNorm _
        _ ≤ ‖α‖ * ∏ i : Fin k, (‖L‖ * ‖v i‖) := by
            gcongr with i
            exact L.le_opNorm (v i)
        _ = (‖L‖ ^ k * ‖α‖) * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring)

@[simp] theorem compCLMAlt_apply {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (L : E₁ →L[ℝ] E₂) (α : E₂ [⋀^Fin k]→L[ℝ] F) (v : Fin k → E₁) :
    compCLMAlt L α v = α (L ∘ v) := rfl

private noncomputable def injTupleEquiv (N k : ℕ) :
    MultiIdx N k × Equiv.Perm (Fin k) ≃ {f : Fin k → Fin N // Function.Injective f} where
  toFun p := ⟨p.1.toTuple ∘ p.2, p.1.injective_toTuple.comp p.2.injective⟩
  invFun f := (MultiIdx.ofTuple f.2, sortPerm f.2)
  left_inv p := Prod.ext
    ((MultiIdx.ofTuple_comp_perm p.1.injective_toTuple p.2).trans (MultiIdx.ofTuple_toTuple p.1))
    ((sortPerm_comp_perm p.1.injective_toTuple p.2).trans (by rw [sortPerm_toTuple, one_mul]))
  right_inv f := Subtype.ext (by simp)

/-- Canonical coordinate expansion of any alternating `k`-form on `EuclideanSpace ℝ (Fin N)`. -/
theorem continuousAlternatingMap_eq_sum_dxForm {N k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : EuclideanSpace ℝ (Fin N) [⋀^Fin k]→L[ℝ] F)
    (v : Fin k → EuclideanSpace ℝ (Fin N)) :
    η v = ∑ L : MultiIdx N k, dxForm L v • η (stdE ∘ L.toTuple) := by
  have hv : v = fun b => ∑ i : Fin N, v b i • stdE i := funext fun b => eq_sum_stdE (v b)
  conv_lhs => rw [hv]
  change (η.toContinuousMultilinearMap.toMultilinearMap)
      (fun b => ∑ i : Fin N, v b i • stdE i) = _
  rw [MultilinearMap.map_sum]
  have hterm : ∀ f : Fin k → Fin N,
      (η.toContinuousMultilinearMap.toMultilinearMap) (fun b => v b (f b) • stdE (f b)) =
        (∏ b : Fin k, v b (f b)) • η (stdE ∘ f) := fun f =>
    η.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ (fun b => v b (f b)) (stdE ∘ f)
  simp_rw [hterm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : Fin k → Fin N => Function.Injective f)]
  have hnoninj : (∑ f : {f : Fin k → Fin N // ¬ Function.Injective f},
      (∏ b : Fin k, v b (f.1 b)) • η (stdE ∘ f.1)) = 0 := by
    refine Finset.sum_eq_zero fun f _ => ?_
    have hnot : ¬ Function.Injective f.1 := f.2
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
    have hη0 : η (stdE ∘ f.1) = 0 :=
      η.map_eq_zero_of_eq (stdE ∘ f.1) (by simp [hij_eq]) hij_ne
    simp [hη0]
  rw [hnoninj, add_zero]
  rw [← (injTupleEquiv N k).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun L _ => ?_
  dsimp [injTupleEquiv]
  have hperm : ∀ π : Equiv.Perm (Fin k),
      (∏ b : Fin k, v b ((L.toTuple ∘ π) b)) • η (stdE ∘ (L.toTuple ∘ π)) =
        ((Equiv.Perm.sign π : ℝ) * (∏ b : Fin k, v b (L.toTuple (π b)))) •
          η (stdE ∘ L.toTuple) := by
    intro π
    have hmap : η (stdE ∘ (L.toTuple ∘ π)) =
        Equiv.Perm.sign π • η (stdE ∘ L.toTuple) :=
      η.toAlternatingMap.map_perm (stdE ∘ L.toTuple) π
    rw [hmap, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
    rfl
  calc
    (∑ π : Equiv.Perm (Fin k),
        (∏ b : Fin k, v b ((L.toTuple ∘ π) b)) • η (stdE ∘ (L.toTuple ∘ π)))
      = ∑ π : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign π : ℝ) * (∏ b : Fin k, v b (L.toTuple (π b)))) •
            η (stdE ∘ L.toTuple) := Finset.sum_congr rfl fun π _ => hperm π
    _ = (∑ π : Equiv.Perm (Fin k),
          (Equiv.Perm.sign π : ℝ) * (∏ b : Fin k, v b (L.toTuple (π b)))) •
          η (stdE ∘ L.toTuple) := Finset.sum_smul.symm
    _ = dxForm L v • η (stdE ∘ L.toTuple) := by
          congr 1
          rw [dxForm_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ => ?_
          simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]

/-- Form-level expansion `η = ∑ L, formSmulRight (dxForm L) (η (stdE ∘ L.toTuple))`. -/
theorem continuousAlternatingMap_eq_sum_formSmulRight {N k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : EuclideanSpace ℝ (Fin N) [⋀^Fin k]→L[ℝ] F) :
    η = ∑ L : MultiIdx N k, formSmulRight (dxForm L) (η (stdE ∘ L.toTuple)) := by
  ext v
  simp [ContinuousAlternatingMap.sum_apply, continuousAlternatingMap_eq_sum_dxForm η v]

/-- A differential `k`-form `γ` is `C^r` on `U` iff each coordinate coefficient
`x ↦ γ x (stdE ∘ L.toTuple)` is `C^r` on `U`. -/
theorem contDiffOn_iff_coeff {N k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : WithTop ℕ∞} {U : Set (EuclideanSpace ℝ (Fin N))}
    (γ : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) [⋀^Fin k]→L[ℝ] F)) :
    ContDiffOn ℝ r γ U ↔
      ∀ L : MultiIdx N k, ContDiffOn ℝ r (fun x => γ x (stdE ∘ L.toTuple)) U := by
  constructor
  · intro hγ L
    simpa [Function.comp_def] using (evalAltCLM (stdE ∘ L.toTuple)).contDiff.comp_contDiffOn hγ
  · intro hcoeff
    have hsum : γ = fun x => ∑ L : MultiIdx N k, formSmulRight (dxForm L) (γ x (stdE ∘ L.toTuple)) := by
      funext x
      exact continuousAlternatingMap_eq_sum_formSmulRight (γ x)
    rw [hsum]
    refine ContDiffOn.sum fun L _ => ?_
    simpa [Function.comp_def] using (formSmulRight (dxForm L)).contDiff.comp_contDiffOn (hcoeff L)

end CoordinateForms

section SphereFormAndStokes

open Catlin

/-- Outward-normal-first oriented orthonormal tangent frame `(u, v_0, …, v_{n-1})` at a unit
vector `u ∈ S^n ⊂ ℝ^{n+1}`: `Fin.cons u v` is orthonormal and `det(u, v_0, …, v_{n-1}) = 1`. -/
def IsOutwardNormalFirstFrame {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  let frame : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons u v
  Orthonormal ℝ frame ∧
    (Matrix.of fun a b : Fin (n + 1) => frame b a).det = 1

/-- At any unit vector `u` and any outward-normal-first orthonormal tangent frame `(u, v)`,
`dx_{univ \ {m}}(v) = (-1)^m u_m`. -/
theorem dxForm_omitIdx_outwardNormalFirst {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} {v : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : IsOutwardNormalFirstFrame u v) (m : Fin (n + 1)) :
    dxForm (omitIdx m) v = (-1 : ℝ) ^ (m : ℕ) * u m := by
  let frame : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons u v
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a b : Fin (n + 1) => frame b a
  have hMTM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : (∑ a : Fin (n + 1), M.transpose i a * M a j) =
        inner ℝ (frame j) (frame i) := by
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
    rw [hinner, (orthonormal_iff_ite.mp hv.1) j i]
    simp [eq_comm]
  have hadj : M.adjugate = M.transpose := by
    calc M.adjugate = 1 * M.adjugate := (Matrix.one_mul _).symm
      _ = (M.transpose * M) * M.adjugate := by rw [hMTM]
      _ = M.transpose * (M * M.adjugate) := Matrix.mul_assoc _ _ _
      _ = M.transpose * (M.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
          rw [Matrix.mul_adjugate]
      _ = M.transpose := by rw [hv.2, one_smul, Matrix.mul_one]
  have hadj_entry : M.adjugate 0 m = u m := by
    rw [hadj]
    rfl
  have hminor : M.adjugate 0 m =
      (-1 : ℝ) ^ (m : ℕ) * (M.submatrix m.succAbove Fin.succ).det := by
    simpa [zero_add] using Catlin.Standard.Algebra.adjugate_fin_succ_eq_det_submatrix' M 0 m
  have hdx : (M.submatrix m.succAbove Fin.succ).det = dxForm (omitIdx m) v := by
    rw [dxForm_apply, omitIdx_toTuple_succAbove]
    rfl
  rw [hminor, hdx] at hadj_entry
  have hpow : (-1 : ℝ) ^ (m : ℕ) * ((-1 : ℝ) ^ (m : ℕ) * dxForm (omitIdx m) v) =
      (-1 : ℝ) ^ (m : ℕ) * u m :=
    congrArg ((-1 : ℝ) ^ (m : ℕ) * ·) hadj_entry
  simpa [← mul_assoc, ← pow_add, ← two_mul] using hpow

/-- Frame independence of boundary evaluation: for any `n`-covector `η` and any
outward-normal-first orthonormal tangent frame `(u, v)`,
`η v = ∑ m, ((-1)^m * u_m) • η (stdE ∘ (omitIdx m).toTuple)`. -/
theorem alternatingMap_outwardNormalFirst_eq {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin (n + 1))} {v : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : IsOutwardNormalFirstFrame u v)
    (η : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] F) :
    η v = ∑ m : Fin (n + 1),
      ((-1 : ℝ) ^ (m : ℕ) * u m) • η (stdE ∘ (omitIdx m).toTuple) := by
  rw [continuousAlternatingMap_eq_sum_dxForm η v]
  calc
    (∑ L : MultiIdx (n + 1) n, dxForm L v • η (stdE ∘ L.toTuple))
      = ∑ m : Fin (n + 1), dxForm (omitIdx m) v • η (stdE ∘ (omitIdx m).toTuple) :=
          ((omitIdxEquiv (Nat.succ_pos n)).sum_comp
            (fun L : MultiIdx (n + 1) n => dxForm L v • η (stdE ∘ L.toTuple))).symm
    _ = ∑ m : Fin (n + 1),
          ((-1 : ℝ) ^ (m : ℕ) * u m) • η (stdE ∘ (omitIdx m).toTuple) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [dxForm_omitIdx_outwardNormalFirst hv m]

/-- Existence of an outward-normal-first orthonormal tangent frame at every point of `S^{n+1}`
(for `N = n + 2 ≥ 2`). -/
theorem exists_outwardNormalFirstFrame {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 2))} (hu : ‖u‖ = 1) :
    ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2)), IsOutwardNormalFirstFrame u v := by
  let v₀ : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) := Fin.cons u 0
  let s : Set (Fin (n + 2)) := {0}
  have hv₀ : Orthonormal ℝ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [s, v₀, hi, inner_self_eq_norm_sq_to_K, hu]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = Fintype.card (Fin (n + 2)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv₀.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u := by simpa [v₀] using hb 0 (Set.mem_singleton 0)
  let b_tail : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2)) := fun j => b j.succ
  let frame₀ : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) := Fin.cons u b_tail
  have hcons : frame₀ = (b : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2))) := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    exact hb0.symm
  have horth_b : Orthonormal ℝ frame₀ := by
    rw [hcons]
    exact b.orthonormal
  let M₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun a c : Fin (n + 2) => frame₀ c a
  have hMTM : M₀.transpose * M₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : (∑ a : Fin (n + 2), M₀.transpose i a * M₀ a j) =
        inner ℝ (frame₀ j) (frame₀ i) := by
      simp only [M₀, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
    rw [hinner, (orthonormal_iff_ite.mp horth_b) j i]
    simp [eq_comm]
  have hdet_sq : M₀.det ^ 2 = 1 := by
    calc M₀.det ^ 2 = M₀.transpose.det * M₀.det := by rw [Matrix.det_transpose, sq]
      _ = (M₀.transpose * M₀).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hMTM, Matrix.det_one]
  rcases sq_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨b_tail, horth_b, hpos⟩
  · let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2)) := Function.update b_tail 0 (-b_tail 0)
    let frame₁ : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) := Fin.cons u v
    let d : Fin (n + 2) → ℝ := fun i => if i = (1 : Fin (n + 2)) then -1 else 1
    have hcons_v : ∀ i : Fin (n + 2), frame₁ i = d i • frame₀ i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [frame₁, frame₀, d]
      · by_cases hj : j = 0
        · subst hj
          dsimp [frame₁, frame₀, v, d]
          have h1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := Fin.succ_zero_eq_one
          simp [h1]
        · have hj' : j.succ ≠ (1 : Fin (n + 2)) := by
            rw [← Fin.succ_zero_eq_one]
            exact (Fin.succ_injective (n + 1)).ne hj
          dsimp [frame₁, frame₀, v, d]
          rw [Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hj]
          simp [hj']
    have horth_v : Orthonormal ℝ frame₁ := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [hcons_v i, hcons_v j, inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp horth_b) i j]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = (1 : Fin (n + 2)) <;> simp [d, hi]
      · simp [hij]
    have hM_eq : (Matrix.of fun a c : Fin (n + 2) => frame₁ c a) =
        M₀ * Matrix.diagonal d := by
      ext a c
      simp [M₀, Matrix.mul_diagonal, hcons_v c, smul_eq_mul, mul_comm]
    have hddet : (Matrix.diagonal d).det = -1 := by
      rw [Matrix.det_diagonal]
      have hprod : (∏ i : Fin (n + 2), d i) =
          d (1 : Fin (n + 2)) * ∏ i ∈ Finset.univ.erase (1 : Fin (n + 2)), d i :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (1 : Fin (n + 2)))).symm
      rw [hprod]
      have h1 : (∏ i ∈ Finset.univ.erase (1 : Fin (n + 2)), d i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne : i ≠ (1 : Fin (n + 2)) := (Finset.mem_erase.mp hi).1
          simp [d, hne]
      rw [h1, mul_one]
      simp [d]
    have hdet_v : (Matrix.of fun a c : Fin (n + 2) => frame₁ c a).det = 1 := by
      rw [hM_eq, Matrix.det_mul, hneg, hddet]
      norm_num
    exact ⟨v, horth_v, hdet_v⟩

/-- Stokes' theorem on `Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ` for `C^1` `n`-forms. -/
theorem ball_stokes_succ (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ, extDeriv γ x stdE) =
    τ ^ n • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∑ m : Fin (n + 1), ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let G : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → F :=
    fun m x => ((-1 : ℝ) ^ (m : ℕ)) • γ x (stdE ∘ (omitIdx m).toTuple)
  have hG : ∀ m : Fin (n + 1), ContDiffOn ℝ 1 (G m) U := fun m =>
    ((contDiffOn_iff_coeff γ).mp hγ (omitIdx m)).const_smul ((-1 : ℝ) ^ (m : ℕ))
  have hdiv := integral_divergence_ball_succ n hτ hU hB hG
  have hLHS : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ, extDeriv γ x stdE) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) τ,
        ∑ m : Fin (n + 1), fderiv ℝ (G m) x (stdE m) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hxU : x ∈ U := hB (Metric.ball_subset_closedBall hx)
    have hγx : DifferentiableAt ℝ γ x :=
      ((hγ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
    rw [extDeriv_apply hγx stdE]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcoeff_diff : DifferentiableAt ℝ (fun y => γ y (stdE ∘ (omitIdx m).toTuple)) x := by
      simpa [Function.comp_def] using (evalAltCLM (stdE ∘ (omitIdx m).toTuple)).differentiableAt.comp x hγx
    have hG_fderiv : fderiv ℝ (G m) x (stdE m) =
        ((-1 : ℝ) ^ (m : ℕ)) • fderiv ℝ (fun y => γ y (stdE ∘ (omitIdx m).toTuple)) x (stdE m) := by
      have hfd := (hcoeff_diff.hasFDerivAt.const_smul ((-1 : ℝ) ^ (m : ℕ))).fderiv
      exact congrArg (fun L => L (stdE m)) hfd
    have hm_rem : m.removeNth stdE = stdE ∘ (omitIdx m).toTuple := by
      rw [omitIdx_toTuple_succAbove]
      rfl
    rw [hG_fderiv, hm_rem, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  rw [hLHS, hdiv]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [G]
  rw [smul_smul, mul_comm (u.1 m)]

/-- Stokes' theorem on the Euclidean ball `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ`
for `1 ≤ N`, `0 < τ`, and any `(N - 1)`-form `γ` of class `C^1` on an open neighbourhood `U`
of `Metric.closedBall 0 τ`. -/
theorem ball_stokes {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  cases N with
  | zero => exact absurd hN (by decide)
  | succ n => simpa using ball_stokes_succ n hτ hU hB hγ

/-- Coordinate-expansion form of Stokes' theorem on `Metric.ball 0 τ` when
`γ x = ∑ L, formSmulRight (dxForm L) (c L x)` with `ContDiffOn ℝ 1 (c L) U`. -/
theorem ball_stokes_of_coeffs {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : MultiIdx N (N - 1) → EuclideanSpace ℝ (Fin N) → F}
    (hc : ∀ L : MultiIdx N (N - 1), ContDiffOn ℝ 1 (c L) U) :
    let γ : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F) :=
      fun x => ∑ L : MultiIdx N (N - 1), formSmulRight (dxForm L) (c L x)
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • c (omitIdx m) (τ • u.1))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  intro γ
  have hγ : ContDiffOn ℝ 1 γ U := by
    refine ContDiffOn.sum fun L _ => ?_
    simpa [Function.comp_def] using (formSmulRight (dxForm L)).contDiff.comp_contDiffOn (hc L)
  have hst := ball_stokes hN hτ hU hB hγ
  have heval : ∀ (x : EuclideanSpace ℝ (Fin N)) (m : Fin N),
      γ x (stdE ∘ (omitIdx m).toTuple) = c (omitIdx m) x := by
    intro x m
    simp [γ, ContinuousAlternatingMap.sum_apply, dxForm_stdE]
  simpa [heval] using hst

/-- Boundary integral supremum bound from coefficient norms on `Metric.sphere (0 : ℝ^N) τ`:
if `g` is continuous on `Metric.sphere 0 τ` and `∀ x ∈ sphere 0 τ, ∑ L, ‖g L x‖ ≤ M`, then
`‖τ^{N-1} ∫_{S^{N-1}} ∑_m (-1)^m u_m g(omitIdx m)(τ u)‖ ≤ Area(∂B_τ) * M`. -/
theorem sphereFormIntegral_norm_le_of_coeff_bound {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : MultiIdx N (N - 1) → EuclideanSpace ℝ (Fin N) → F}
    (hg : ∀ L : MultiIdx N (N - 1), ContinuousOn (g L) (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ))
    {M : ℝ}
    (hM : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ,
      (∑ L : MultiIdx N (N - 1), ‖g L x‖) ≤ M) :
    ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
      (τ ^ (N - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
          Set.univ) * M := by
  let E := EuclideanSpace ℝ (Fin N)
  have hpoint : ∀ u : Metric.sphere (0 : E) 1,
      ‖∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1)‖ ≤ M := by
    intro u
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hτu : τ • u.1 ∈ Metric.sphere (0 : E) τ := by
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, hu_norm, abs_of_pos hτ]
    calc ‖∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1)‖
        ≤ ∑ m : Fin N, ‖((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin N, ‖g (omitIdx m) (τ • u.1)‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hcoord : |u.1 m| ≤ 1 := (norm_coord_le_norm u.1 m).trans_eq hu_norm
          exact mul_le_of_le_one_left (norm_nonneg _) hcoord
      _ = ∑ L : MultiIdx N (N - 1), ‖g L (τ • u.1)‖ :=
          (omitIdxEquiv hN).sum_comp (fun L => ‖g L (τ • u.1)‖)
      _ ≤ M := hM (τ • u.1) hτu
  have hnorm_smul : ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : E) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
        ∂(volume : Measure E).toSphere‖ =
      τ ^ (N - 1) * ‖∫ u : Metric.sphere (0 : E) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
        ∂(volume : Measure E).toSphere‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hτ.le _)]
  rw [hnorm_smul]
  have hint_norm : ‖∫ u : Metric.sphere (0 : E) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
        ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure E).toSphere.real Set.univ * M := by
    have hcont_g : ∀ m : Fin N,
        Continuous (fun u : Metric.sphere (0 : E) 1 => g (omitIdx m) (τ • u.1)) := by
      intro m
      have hmaps : Set.MapsTo (fun u : Metric.sphere (0 : E) 1 => τ • u.1)
          Set.univ (Metric.sphere (0 : E) τ) := by
        intro u _
        simp [Metric.mem_sphere, dist_zero_right, norm_smul,
          mem_sphere_zero_iff_norm.mp u.2, abs_of_pos hτ]
      have hcont_map : Continuous (fun u : Metric.sphere (0 : E) 1 => τ • u.1) := by fun_prop
      have hcont_on : ContinuousOn (fun u : Metric.sphere (0 : E) 1 => g (omitIdx m) (τ • u.1))
          Set.univ :=
        (hg (omitIdx m)).comp hcont_map.continuousOn hmaps
      exact continuousOn_univ.mp hcont_on
    have hint_fn : Integrable
        (fun u : Metric.sphere (0 : E) 1 =>
          ∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
        (volume : Measure E).toSphere := by
      have hc : Continuous (fun u : Metric.sphere (0 : E) 1 =>
          ∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1)) := by
        refine continuous_finsetSum Finset.univ fun m _ => ?_
        have hcoord : Continuous (fun u : Metric.sphere (0 : E) 1 => (-1 : ℝ) ^ (m : ℕ) * u.1 m) :=
          continuous_const.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) m).comp continuous_subtype_val)
        exact hcoord.smul (hcont_g m)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ‖∫ u : Metric.sphere (0 : E) 1,
            (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
            ∂(volume : Measure E).toSphere‖
        ≤ ∫ u : Metric.sphere (0 : E) 1,
            ‖∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1)‖
            ∂(volume : Measure E).toSphere :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u : Metric.sphere (0 : E) 1, M ∂(volume : Measure E).toSphere :=
          integral_mono (hint_fn.norm) (integrable_const M) hpoint
      _ = (volume : Measure E).toSphere.real Set.univ * M := by
          rw [integral_const, smul_eq_mul, Measure.real]
  calc τ ^ (N - 1) * ‖∫ u : Metric.sphere (0 : E) 1,
          (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g (omitIdx m) (τ • u.1))
          ∂(volume : Measure E).toSphere‖
      ≤ τ ^ (N - 1) * ((volume : Measure E).toSphere.real Set.univ * M) :=
        mul_le_mul_of_nonneg_left hint_norm (pow_nonneg hτ.le _)
    _ = (τ ^ (N - 1) * (volume : Measure E).toSphere.real Set.univ) * M := by ring

/-- Boundary integral bound for any continuous `(N - 1)`-form `γ` on `Metric.sphere (0 : ℝ^N) τ`. -/
theorem sphereFormIntegral_norm_le {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContinuousOn γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ))
    {M : ℝ}
    (hM : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ,
      (∑ L : MultiIdx N (N - 1), ‖γ x (stdE ∘ L.toTuple)‖) ≤ M) :
    ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
          γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
      (τ ^ (N - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
          Set.univ) * M :=
  sphereFormIntegral_norm_le_of_coeff_bound hN hτ
    (fun L => by
      simpa [Function.comp_def] using (evalAltCLM (stdE ∘ L.toTuple)).continuous.comp_continuousOn hγ)
    hM

/-- `sSup` form of the boundary integral bound on `Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ`. -/
theorem sphereFormIntegral_norm_le_sSup {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContinuousOn γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ)) :
    ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
          γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
      (τ ^ (N - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
          Set.univ) *
        sSup ((fun x => ∑ L : MultiIdx N (N - 1), ‖γ x (stdE ∘ L.toTuple)‖) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) := by
  refine sphereFormIntegral_norm_le hN hτ hγ fun x hx => ?_
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) :=
    isCompact_sphere _ _
  have hcont_sum : ContinuousOn
      (fun y => ∑ L : MultiIdx N (N - 1), ‖γ y (stdE ∘ L.toTuple)‖)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) := by
    refine continuousOn_finsetSum _ fun L _ => ?_
    have hcL : ContinuousOn (fun y => γ y (stdE ∘ L.toTuple))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) := by
      simpa [Function.comp_def] using (evalAltCLM (stdE ∘ L.toTuple)).continuous.comp_continuousOn hγ
    simpa [Function.comp_def] using continuous_norm.comp_continuousOn hcL
  have hbdd : BddAbove ((fun y => ∑ L : MultiIdx N (N - 1), ‖γ y (stdE ∘ L.toTuple)‖) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) :=
    (hcomp.image_of_continuousOn hcont_sum).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- Arbitrary-center Stokes' theorem on `Metric.ball x₀ τ` in `EuclideanSpace ℝ (Fin N)`. -/
theorem ball_stokes_centered {N : ℕ} (hN : 1 ≤ N) (x₀ : EuclideanSpace ℝ (Fin N))
    {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall x₀ τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball x₀ τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (x₀ + τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  let γ₀ : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F) :=
    fun y => γ (x₀ + y)
  let U₀ : Set (EuclideanSpace ℝ (Fin N)) := (fun y => x₀ + y) ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage (continuous_const.add continuous_id)
  have hB₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U₀ := by
    intro y hy
    refine hB ?_
    simpa [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] using hy
  have hγ₀ : ContDiffOn ℝ 1 γ₀ U₀ :=
    hγ.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ (hy : _ ∈ U₀) => hy)
  have hst := ball_stokes hN hτ hU₀ hB₀ hγ₀
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) => x₀ + y) volume volume :=
    measurePreserving_add_left volume x₀
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin N) => x₀ + y) :=
    (Homeomorph.addLeft x₀).measurableEmbedding
  have himg : (fun y : EuclideanSpace ℝ (Fin N) => x₀ + y) ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ = Metric.ball x₀ τ := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      refine ⟨z - x₀, by simpa using hz, by abel⟩
  have hLHS : (∫ x in Metric.ball x₀ τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
        extDeriv γ₀ y (stdE ∘ Fin.cast (Nat.sub_add_cancel hN)) := by
    rw [← himg, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hyU : x₀ + y ∈ U := hB₀ (Metric.ball_subset_closedBall hy)
    have hγ_diff : DifferentiableAt ℝ γ (x₀ + y) :=
      ((hγ.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero)
    have hγ₀_diff : DifferentiableAt ℝ γ₀ y :=
      hγ_diff.comp y ((differentiableAt_const x₀).add differentiableAt_id)
    have hderiv_eq : ∀ v : Fin (N - 1) → EuclideanSpace ℝ (Fin N),
        fderiv ℝ (fun z => γ₀ z v) y = fderiv ℝ (fun z => γ z v) (x₀ + y) := by
      intro v
      have hd : DifferentiableAt ℝ (fun z => γ z v) (x₀ + y) := by
        simpa [Function.comp_def] using (evalAltCLM v).differentiableAt.comp (x₀ + y) hγ_diff
      have h1 : HasFDerivAt (fun z => γ z v) (fderiv ℝ (fun z => γ z v) (x₀ + y)) (x₀ + y) :=
        hd.hasFDerivAt
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) => x₀ + z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
        (hasFDerivAt_id y).const_add x₀
      have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) => γ₀ z v)
          ((fderiv ℝ (fun z => γ z v) (x₀ + y)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
        h1.comp y h2
      simpa using hcomp.fderiv
    rw [extDeriv_apply hγ_diff, extDeriv_apply hγ₀_diff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hderiv_eq]
  rw [hLHS, hst]

end SphereFormAndStokes

section ComplexSpaceStokes

open Catlin

/-- Standard real orthonormal basis `e_R(2j) = e_j`, `e_R(2j+1) = i e_j` of `Cn q ≃ ℝ^{2q}`
(matching `Catlin.C83.W9.stokesCauchy` and `Catlin.C83.W9.pullbackFormBound`). -/
noncomputable def cnRealBasis (q : ℕ) (m : Fin (2 * q)) : Cn q :=
  if m.val % 2 = 0 then
    Cn.e ⟨m.val / 2, by omega⟩
  else
    Complex.I • Cn.e ⟨m.val / 2, by omega⟩

/-- Real coordinates `x_{2j}(u) = Re(u_j)`, `x_{2j+1}(u) = Im(u_j)` on `Cn q`
(matching `Catlin.C83.W9.stokesCauchy`). -/
def cnRealCoord (q : ℕ) (m : Fin (2 * q)) (u : Cn q) : ℝ :=
  if m.val % 2 = 0 then
    (u ⟨m.val / 2, by omega⟩).re
  else
    (u ⟨m.val / 2, by omega⟩).im

private def pairFin2Equiv (q : ℕ) : Fin q × Fin 2 ≃ Fin (2 * q) where
  toFun p := if p.2 = 0 then ⟨2 * p.1.val, by omega⟩ else ⟨2 * p.1.val + 1, by omega⟩
  invFun m := (⟨m.val / 2, by omega⟩, if m.val % 2 = 0 then 0 else 1)
  left_inv p := by
    rcases p with ⟨j, k⟩
    fin_cases k
    · ext <;> simp
    · ext <;> simp; omega
  right_inv m := by
    ext
    by_cases hm : m.val % 2 = 0 <;> simp [hm] <;> omega

/-- Real linear isometry equivalence `Cn q ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * q))` induced by
`cnRealCoord q` and `cnRealBasis q`. -/
noncomputable def cnToRealEquiv (q : ℕ) : Cn q ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * q)) where
  toFun u := WithLp.toLp 2 (fun m => cnRealCoord q m u)
  map_add' u v := by
    ext m
    by_cases hm : m.val % 2 = 0 <;> simp [cnRealCoord, hm]
  map_smul' r u := by
    ext m
    by_cases hm : m.val % 2 = 0 <;> simp [cnRealCoord, hm, Complex.real_smul]
  invFun x := Cn.mk fun j => ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩
  left_inv u := by
    apply Cn.ext
    intro j
    apply Complex.ext
    · simp [cnRealCoord, Nat.mul_mod_right]
    · have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hidx : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
      simp [cnRealCoord, hmod, hidx]
  right_inv x := by
    ext m
    by_cases hm : m.val % 2 = 0
    · have hidx : (⟨2 * (m.val / 2), by omega⟩ : Fin (2 * q)) = m := Fin.ext (by dsimp; omega)
      simp [cnRealCoord, hm, hidx]
    · have hidx : (⟨2 * (m.val / 2) + 1, by omega⟩ : Fin (2 * q)) = m := Fin.ext (by dsimp; omega)
      simp [cnRealCoord, hm, hidx]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    rw [← (pairFin2Equiv q).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : cnRealCoord q ((pairFin2Equiv q) (j, 0)) u = (u j).re := by
      simp [pairFin2Equiv, cnRealCoord]
    have h1 : cnRealCoord q ((pairFin2Equiv q) (j, 1)) u = (u j).im := by
      have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hidx : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
      simp [pairFin2Equiv, cnRealCoord, hmod, hidx]
    change ‖cnRealCoord q ((pairFin2Equiv q) (j, 0)) u‖ ^ 2 +
      ‖cnRealCoord q ((pairFin2Equiv q) (j, 1)) u‖ ^ 2 = _
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

@[simp] theorem cnToRealEquiv_apply (q : ℕ) (u : Cn q) (m : Fin (2 * q)) :
    cnToRealEquiv q u m = cnRealCoord q m u := rfl

@[simp] theorem cnToRealEquiv_cnRealBasis (q : ℕ) (m : Fin (2 * q)) :
    cnToRealEquiv q (cnRealBasis q m) = stdE m := by
  ext k
  rw [cnToRealEquiv_apply, stdE_apply]
  by_cases hm : m.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0
  · simp only [cnRealBasis, cnRealCoord, hm, hk, ↓reduceIte, Cn.e_apply]
    by_cases hdiv : k.val / 2 = m.val / 2
    · have hkm : k = m := Fin.ext (by omega)
      simp [hkm]
    · have hkm : k ≠ m := fun heq => hdiv (by rw [heq])
      simp [hkm, Fin.ext_iff, hdiv]
  · simp only [cnRealBasis, cnRealCoord, hm, hk, ↓reduceIte, Cn.e_apply]
    have hkm : k ≠ m := fun heq => hk (by rw [heq]; exact hm)
    simp [hkm]; split_ifs <;> simp
  · simp only [cnRealBasis, cnRealCoord, hm, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      Cn.e_apply]
    have hkm : k ≠ m := fun heq => hm (by rw [← heq]; exact hk)
    simp [hkm]; split_ifs <;> simp
  · simp only [cnRealBasis, cnRealCoord, hm, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      Cn.e_apply]
    by_cases hdiv : k.val / 2 = m.val / 2
    · have hkm : k = m := Fin.ext (by omega)
      simp [hkm]
    · have hkm : k ≠ m := fun heq => hdiv (by rw [heq])
      simp [hkm, Fin.ext_iff, hdiv]

@[simp] theorem cnToRealEquiv_symm_stdE (q : ℕ) (m : Fin (2 * q)) :
    (cnToRealEquiv q).symm (stdE m) = cnRealBasis q m := by
  rw [← cnToRealEquiv_cnRealBasis q m, LinearIsometryEquiv.symm_apply_apply]

/-- Induced homeomorphism between unit spheres `Metric.sphere (0 : Cn q) 1` and
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) 1`. -/
noncomputable def sphereHomeomorph_cnToReal (q : ℕ) :
    Metric.sphere (0 : Cn q) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) 1 where
  toFun u := ⟨cnToRealEquiv q u.1, by
    simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun v := ⟨(cnToRealEquiv q).symm v.1, by
    simp [mem_sphere_zero_iff_norm.mp v.2]⟩
  left_inv u := Subtype.ext ((cnToRealEquiv q).left_inv u.1)
  right_inv v := Subtype.ext ((cnToRealEquiv q).right_inv v.1)
  continuous_toFun :=
    Continuous.subtype_mk ((cnToRealEquiv q).continuous.comp continuous_subtype_val) fun u => by
      simp [mem_sphere_zero_iff_norm.mp u.2]
  continuous_invFun :=
    Continuous.subtype_mk ((cnToRealEquiv q).symm.continuous.comp continuous_subtype_val) fun v => by
      simp [mem_sphere_zero_iff_norm.mp v.2]

open scoped Pointwise in
/-- `sphereHomeomorph_cnToReal q` preserves the spherical measure `.toSphere`. -/
theorem measurePreserving_sphereHomeomorph_cnToReal (q : ℕ) :
    MeasurePreserving (sphereHomeomorph_cnToReal q)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * q)))).toSphere := by
  let f := cnToRealEquiv q
  let e := sphereHomeomorph_cnToReal q
  have hf_mp : MeasurePreserving f volume volume := f.measurePreserving
  have he_meas : Measurable e := e.continuous.measurable
  refine ⟨he_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply he_meas hs]
  have hpre_meas : MeasurableSet (e ⁻¹' s) := hs.preimage he_meas
  rw [Measure.toSphere_apply' volume hs, Measure.toSphere_apply' volume hpre_meas]
  have hdim : Module.finrank ℝ (Cn q) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * q))) :=
    f.toLinearEquiv.finrank_eq
  rw [hdim]
  congr 1
  have hpre_set : f ⁻¹' (Set.Ioo (0 : ℝ) 1 •
      ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) 1 →
        EuclideanSpace ℝ (Fin (2 * q))) '' s)) =
      Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : Cn q) 1 → Cn q) '' (e ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, z, ⟨y, hy_s, rfl⟩, hrz⟩
      refine ⟨r, hr, f.symm y.1, ⟨e.symm y, by simpa using hy_s, rfl⟩, ?_⟩
      have hrz' : r • y.1 = f x := hrz
      show r • f.symm y.1 = x
      rw [← f.symm.map_smul, hrz', f.symm_apply_apply]
    · rintro ⟨r, hr, z, ⟨u, hu_s, rfl⟩, rfl⟩
      refine ⟨r, hr, f u.1, ⟨e u, hu_s, rfl⟩, (f.map_smul r u.1).symm⟩
  rw [← hpre_set]
  exact hf_mp.measure_preimage_emb f.toHomeomorph.measurableEmbedding _

/-- Spherical surface area of the unit sphere in `Cn q` equals that of `ℝ^{2q}`. -/
theorem toSphere_real_apply_univ_cn (q : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * q)))).toSphere.real
        Set.univ := by
  have h := (measurePreserving_sphereHomeomorph_cnToReal q).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  simpa [Measure.real] using congrArg ENNReal.toReal h

/-- Stokes' theorem on the complex Euclidean ball `Metric.ball (0 : Cn q) τ` (`1 ≤ q`, `0 < τ`). -/
theorem ball_stokes_cn {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (Cn q)} (hU : IsOpen U) (hB : Metric.closedBall (0 : Cn q) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : Cn q → (Cn q [⋀^Fin (2 * q - 1)]→L[ℝ] F)}
    (hη : ContDiffOn ℝ 1 η U) :
    (∫ w' in Metric.ball (0 : Cn q) τ,
      extDeriv η w' (cnRealBasis q ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q))) =
    τ ^ (2 * q - 1) • ∫ u : Metric.sphere (0 : Cn q) 1,
      (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
        η (τ • u.1) (cnRealBasis q ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere := by
  have h2q : 1 ≤ 2 * q := by omega
  let e := cnToRealEquiv q
  let L_symm : EuclideanSpace ℝ (Fin (2 * q)) →L[ℝ] Cn q :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let γ : EuclideanSpace ℝ (Fin (2 * q)) →
      (EuclideanSpace ℝ (Fin (2 * q)) [⋀^Fin (2 * q - 1)]→L[ℝ] F) :=
    fun x => compCLMAlt L_symm (η (e.symm x))
  let U' : Set (EuclideanSpace ℝ (Fin (2 * q))) := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hB' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * q))) τ ⊆ U' := by
    intro x hx
    refine hB ?_
    simpa [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hγ : ContDiffOn ℝ 1 γ U' := by
    have h1 : ContDiffOn ℝ 1 (fun x => η (L_symm x)) U' :=
      hη.comp L_symm.contDiff.contDiffOn (fun _ (hx : _ ∈ U') => hx)
    simpa [γ, Function.comp_def, L_symm] using (compCLMAlt L_symm).contDiff.comp_contDiffOn h1
  have hst := ball_stokes h2q hτ hU' hB' hγ
  have hmp_e : MeasurePreserving e volume volume := e.measurePreserving
  have hemb_e : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have himg_ball : e '' Metric.ball (0 : Cn q) τ =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * q))) τ := by
    ext x
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨w', hw', rfl⟩
      simpa [LinearIsometryEquiv.norm_map] using hw'
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simpa [LinearIsometryEquiv.norm_map] using hx
  have hL_std : ∀ m : Fin (2 * q), L_symm (stdE m) = cnRealBasis q m :=
    fun m => cnToRealEquiv_symm_stdE q m
  have hLHS : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * q))) τ,
        extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel h2q))) =
      ∫ w' in Metric.ball (0 : Cn q) τ,
        extDeriv η w' (cnRealBasis q ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q)) := by
    rw [← himg_ball, hmp_e.setIntegral_image_emb hemb_e]
    refine setIntegral_congr_fun measurableSet_ball fun w' hw' => ?_
    have hw'U : w' ∈ U := hB (Metric.ball_subset_closedBall hw')
    have hη_diff : DifferentiableAt ℝ η w' :=
      ((hη.contDiffAt (hU.mem_nhds hw'U)).differentiableAt one_ne_zero)
    have hpb := extDeriv_pullback (𝕜 := ℝ) (f := (e.symm : EuclideanSpace ℝ (Fin (2 * q)) → Cn q))
      (by simpa using hη_diff) (L_symm.contDiff.contDiffAt : ContDiffAt ℝ 2 e.symm (e w'))
      (by simp)
    have hf_at : fderiv ℝ (e.symm : EuclideanSpace ℝ (Fin (2 * q)) → Cn q) (e w') = L_symm :=
      L_symm.hasFDerivAt.fderiv
    have hγ_eq : γ = fun x => (η (e.symm x)).compContinuousLinearMap (fderiv ℝ e.symm x) := by
      funext x
      have hf : fderiv ℝ e.symm x = L_symm := L_symm.hasFDerivAt.fderiv
      rw [hf]
      rfl
    rw [hγ_eq, hpb, hf_at]
    change (extDeriv η (e.symm (e w'))) (L_symm ∘ (stdE ∘ Fin.cast (Nat.sub_add_cancel h2q))) = _
    have he_w : e.symm (e w') = w' := e.symm_apply_apply w'
    rw [he_w]
    congr 1
    funext a
    exact hL_std (Fin.cast (Nat.sub_add_cancel h2q) a)
  have hmp_sp := measurePreserving_sphereHomeomorph_cnToReal q
  have hemb_sp : MeasurableEmbedding (sphereHomeomorph_cnToReal q) :=
    (sphereHomeomorph_cnToReal q).measurableEmbedding
  have hRHS : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
          γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * q)))).toSphere) =
      ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
          η (τ • u.1) (cnRealBasis q ∘ (omitIdx m).toTuple))
        ∂(volume : Measure (Cn q)).toSphere := by
    rw [← hmp_sp.integral_comp hemb_sp]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    have hu_coord : (sphereHomeomorph_cnToReal q u).1 m = cnRealCoord q m u.1 := rfl
    have he_smul : e.symm (τ • (sphereHomeomorph_cnToReal q u).1) = τ • u.1 := by
      change e.symm (τ • e u.1) = τ • u.1
      rw [e.symm.map_smul, e.symm_apply_apply]
    simp only [Function.comp_def, hu_coord, γ, compCLMAlt_apply, he_smul]
    congr 2
    funext a
    exact hL_std ((omitIdx m).toTuple a)
  rw [← hLHS, hst, hRHS]

/-- Complex-valued Stokes' theorem on `Metric.ball (0 : Cn q) τ` with explicit `ℂ`-multiplication
matching `Catlin.C83.W9.stokesCauchy`. -/
theorem ball_stokes_cn_complex {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (Cn q)} (hU : IsOpen U) (hB : Metric.closedBall (0 : Cn q) τ ⊆ U)
    {η : Cn q → (Cn q [⋀^Fin (2 * q - 1)]→L[ℝ] ℂ)}
    (hη : ContDiffOn ℝ 1 η U) :
    (∫ w' in Metric.ball (0 : Cn q) τ,
      extDeriv η w' (cnRealBasis q ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q))) =
    ((τ ^ (2 * q - 1) : ℝ) : ℂ) * ∫ u : Metric.sphere (0 : Cn q) 1,
      (∑ m : Fin (2 * q),
        ((-1 : ℂ) ^ m.val) * ((cnRealCoord q m u.1 : ℝ) : ℂ) *
          η (τ • u.1) (cnRealBasis q ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere := by
  have hst := ball_stokes_cn hq hτ hU hB hη
  rw [hst, Complex.real_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- Sphere integral supremum bound on `Metric.sphere (0 : Cn q) τ` (`1 ≤ q`, `0 < τ`). -/
theorem norm_sphereIntegral_cn_le {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : MultiIdx (2 * q) (2 * q - 1) → Cn q → F}
    (hg : ∀ M : MultiIdx (2 * q) (2 * q - 1),
      ContinuousOn (g M) (Metric.sphere (0 : Cn q) τ))
    {B : ℝ}
    (hB : ∀ w' ∈ Metric.sphere (0 : Cn q) τ,
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g M w'‖) ≤ B) :
    ‖τ ^ (2 * q - 1) • ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
          g (omitIdx m) (τ • u.1))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere‖ ≤
      (τ ^ (2 * q - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ) * B := by
  let e := cnToRealEquiv q
  let g' : MultiIdx (2 * q) (2 * q - 1) → EuclideanSpace ℝ (Fin (2 * q)) → F :=
    fun M x => g M (e.symm x)
  have hmaps : Set.MapsTo e.symm (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) τ)
      (Metric.sphere (0 : Cn q) τ) := by
    intro x hx
    simpa [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hg' : ∀ M : MultiIdx (2 * q) (2 * q - 1),
      ContinuousOn (g' M) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) τ) :=
    fun M => (hg M).comp e.symm.continuous.continuousOn hmaps
  have hB' : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) τ,
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g' M x‖) ≤ B := fun x hx =>
    hB (e.symm x) (hmaps hx)
  have hbound := sphereFormIntegral_norm_le_of_coeff_bound (N := 2 * q) (by omega) hτ hg' hB'
  have hmp_sp := measurePreserving_sphereHomeomorph_cnToReal q
  have hemb_sp : MeasurableEmbedding (sphereHomeomorph_cnToReal q) :=
    (sphereHomeomorph_cnToReal q).measurableEmbedding
  have hint_eq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * q))) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • g' (omitIdx m) (τ • u.1))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * q)))).toSphere) =
      ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
          g (omitIdx m) (τ • u.1))
        ∂(volume : Measure (Cn q)).toSphere := by
    rw [← hmp_sp.integral_comp hemb_sp]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    have he_smul : e.symm (τ • (sphereHomeomorph_cnToReal q u).1) = τ • u.1 := by
      change e.symm (τ • e u.1) = τ • u.1
      rw [e.symm.map_smul, e.symm_apply_apply]
    change ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
        g (omitIdx m) (e.symm (τ • (sphereHomeomorph_cnToReal q u).1)) = _
    rw [he_smul]
  rw [hint_eq, ← toSphere_real_apply_univ_cn q] at hbound
  exact hbound

/-- Complex-valued sphere integral supremum bound on `Metric.sphere (0 : Cn q) τ` matching
`Catlin.C83.W9.stokesCauchy`, `Catlin.C83.W9.pullbackFormBound`, and `Catlin.C83.thm3` Step 8. -/
theorem norm_sphereIntegral_cn_complex_le {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {g : MultiIdx (2 * q) (2 * q - 1) → Cn q → ℂ}
    (hg : ∀ M : MultiIdx (2 * q) (2 * q - 1),
      ContinuousOn (g M) (Metric.sphere (0 : Cn q) τ))
    {B : ℝ}
    (hB : ∀ w' ∈ Metric.sphere (0 : Cn q) τ,
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g M w'‖) ≤ B) :
    ‖((τ ^ (2 * q - 1) : ℝ) : ℂ) * ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q),
          ((-1 : ℂ) ^ m.val) * ((cnRealCoord q m u.1 : ℝ) : ℂ) *
            g (omitIdx m) (τ • u.1))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere‖ ≤
      (τ ^ (2 * q - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ) * B := by
  have hbound := norm_sphereIntegral_cn_le hq hτ hg hB
  refine (le_of_eq ?_).trans hbound
  congr 1
  rw [Complex.real_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

end ComplexSpaceStokes

end Catlin.Standard.Calculus.W9Stokes

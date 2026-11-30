import Mathlib
import Catlin.Core.VectorField

/-!
# Catlin.Standard.Holomorphic.WirtingerChain

General Wirtinger calculus, smoothness of multivariable holomorphic maps via the Cauchy integral
formula on slices, the Wirtinger chain rule for real-differentiable and holomorphic maps, second
derivatives and the Levi form under holomorphic maps, and pull-back of `(1,0)` and complex vector
fields under biholomorphisms.

This module provides the shared foundation for the overlapping chain-rule and pull-back leaves
(`found:chain-holomorphic`, `found:wirtinger-chain`, `found:wirtinger-chain-rule`,
`found:chain-rule`, `found:pullback`, `found:psh-holomorphic-pullback`,
`found:W4-psh-restriction`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Smoothness of multivariable holomorphic maps on `ℂᵐ` -/

section MultivariableHolomorphic

private theorem clm_eq_sum_proj {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : Cn m →L[ℂ] G) :
    A = ∑ j : Fin m,
      ContinuousLinearMap.smulRightL ℂ (Cn m) G (EuclideanSpace.proj j) (A (Cn.e j)) := by
  ext v
  conv_lhs => rw [Cn.eq_sum_smul_e v]
  simp [map_sum]

private noncomputable def cauchyWeight (R θ : ℝ) : ℂ :=
  deriv (circleMap 0 R) θ * (1 / (circleMap 0 R θ - 0) ^ 2)

private theorem continuous_cauchyWeight {R : ℝ} (hR : 0 < R) : Continuous (cauchyWeight R) := by
  unfold cauchyWeight
  have h1 : Continuous fun θ : ℝ => deriv (circleMap 0 R) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 R).mul continuous_const
  have h2 : Continuous fun θ : ℝ => (circleMap 0 R θ - 0) ^ 2 :=
    ((continuous_circleMap 0 R).sub continuous_const).pow 2
  have hne : ∀ θ : ℝ, (circleMap 0 R θ - 0) ^ 2 ≠ 0 := fun θ =>
    pow_ne_zero 2 (sub_ne_zero.mpr (circleMap_ne_center hR.ne'))
  exact h1.mul (continuous_const.div h2 hne)

private theorem norm_cauchyWeight {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖cauchyWeight R θ‖ = R⁻¹ := by
  unfold cauchyWeight
  rw [deriv_circleMap, sub_zero, norm_mul, norm_mul, Complex.norm_I, mul_one,
    one_div, norm_inv, norm_pow, norm_circleMap_zero, abs_of_pos hR]
  field_simp [hR.ne']

private theorem circleIntegral_fderiv_eq {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {U : Set (Cn m)} (hU : IsOpen U) {g : Cn m → G}
    (hg : DifferentiableOn ℂ g U) {z : Cn m} (v : Cn m) {R : ℝ} (hR : 0 < R)
    (hmem : ∀ t ∈ Metric.closedBall (0 : ℂ) R, z + t • v ∈ U) :
    fderiv ℂ g z v =
      (2 * Real.pi * Complex.I)⁻¹ •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          cauchyWeight R θ • g (z + circleMap 0 R θ • v) := by
  have hd : ∀ t ∈ Metric.closedBall (0 : ℂ) R,
      HasDerivAt (fun w : ℂ => g (z + w • v)) (fderiv ℂ g (z + t • v) v) t := by
    intro t ht
    have hgt : HasFDerivAt g (fderiv ℂ g (z + t • v)) (z + t • v) :=
      (hg.differentiableAt (hU.mem_nhds (hmem t ht))).hasFDerivAt
    have hlin : HasDerivAt (fun w : ℂ => z + w • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact hgt.comp_hasDerivAt t hlin
  have hdOn : DifferentiableOn ℂ (fun w : ℂ => g (z + w • v)) (Metric.closedBall 0 R) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have h0 : deriv (fun w : ℂ => g (z + w • v)) 0 = fderiv ℂ g z v := by
    have := (hd 0 (Metric.mem_closedBall_self hR.le)).deriv
    simpa using this
  have hci := hdOn.deriv_eq_smul_circleIntegral hR
  rw [h0] at hci
  have hci' : fderiv ℂ g z v =
      (2 * Real.pi * Complex.I)⁻¹ •
        ∮ w in C(0, R), (1 / (w - 0) ^ 2) • g (z + w • v) := by
    rw [hci, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  rw [hci']
  congr 1
  unfold circleIntegral cauchyWeight
  congr 1
  ext θ
  rw [mul_smul]

private theorem add_smul_mem_closedBall {m : ℕ} {z₀ z : Cn m} {v : Cn m} {r δ R : ℝ}
    (hδr : δ + δ = r) (hRv : R * ‖v‖ ≤ δ) (hz : z ∈ Metric.ball z₀ δ)
    {t : ℂ} (ht : ‖t‖ ≤ R) :
    z + t • v ∈ Metric.closedBall z₀ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, show z + t • v - z₀ = t • v + (z - z₀) by abel]
  have hz' : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have htv : ‖t • v‖ ≤ δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg v)).trans hRv
  calc ‖t • v + (z - z₀)‖ ≤ ‖t • v‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ δ + δ := add_le_add htv hz'.le
    _ = r := hδr

private theorem continuousOn_fderiv_complex {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {U : Set (Cn m)} (hU : IsOpen U) {g : Cn m → G}
    (hg : DifferentiableOn ℂ g U) :
    ContinuousOn (fun z => fderiv ℂ g z) U := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  have hdir : ∀ v : Cn m, ContinuousAt (fun z => fderiv ℂ g z v) z₀ := by
    intro v
    rcases Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀) with ⟨r, hr, hrU⟩
    set δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    set R : ℝ := δ / (‖v‖ + 1)
    have hR : 0 < R := div_pos hδ (by positivity)
    have hRv : R * ‖v‖ ≤ δ := by
      have hv1 : 0 < ‖v‖ + 1 := by positivity
      calc R * ‖v‖ = δ * (‖v‖ / (‖v‖ + 1)) := by ring
        _ ≤ δ * 1 := by gcongr; exact (div_le_one hv1).mpr (by linarith)
        _ = δ := mul_one δ
    have hmemK : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ,
        z + circleMap 0 R θ • v ∈ Metric.closedBall z₀ r := fun z hz θ =>
      add_smul_mem_closedBall (add_halves r) hRv hz
        (by rw [norm_circleMap_zero, abs_of_pos hR])
    have hmemU : ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Metric.closedBall (0 : ℂ) R, z + t • v ∈ U :=
      fun z hz t ht => hrU <| add_smul_mem_closedBall (add_halves r) hRv hz
        (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
      (hg.continuousOn.mono hrU)
    set F : Cn m → ℝ → G := fun z θ => cauchyWeight R θ • g (z + circleMap 0 R θ • v)
    have heq : (fun z => fderiv ℂ g z v) =ᶠ[nhds z₀]
        fun z => (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      exact circleIntegral_fderiv_eq hU hg v hR (hmemU z hz)
    rw [continuousAt_congr heq]
    refine ContinuousAt.const_smul ?_ _
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => R⁻¹ * M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      have hc : Continuous (F z) :=
        (continuous_cauchyWeight hR).smul <|
          hg.continuousOn.comp_continuous
            (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
            (fun θ => hrU (hmemK z hz θ))
      exact hc.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      refine Filter.Eventually.of_forall fun θ _ => ?_
      show ‖cauchyWeight R θ • g (z + circleMap 0 R θ • v)‖ ≤ R⁻¹ * M
      rw [norm_smul, norm_cauchyWeight hR]
      exact mul_le_mul_of_nonneg_left (hM _ (hmemK z hz θ)) (inv_nonneg.mpr hR.le)
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      refine ContinuousAt.const_smul ?_ _
      have h_in_U : z₀ + circleMap 0 R θ • v ∈ U :=
        hrU (hmemK z₀ (Metric.mem_ball_self hδ) θ)
      have htr_cont : Continuous fun w : Cn m => w + circleMap 0 R θ • v :=
        continuous_id.add continuous_const
      exact ContinuousAt.comp (hg.continuousOn.continuousAt (hU.mem_nhds h_in_U))
        htr_cont.continuousAt
  have hsum : (fun z => fderiv ℂ g z) = fun z => ∑ j : Fin m,
      ContinuousLinearMap.smulRightL ℂ (Cn m) G (EuclideanSpace.proj j) (fderiv ℂ g z (Cn.e j)) := by
    funext z; exact clm_eq_sum_proj (fderiv ℂ g z)
  rw [hsum]
  exact tendsto_finsetSum _ fun j _ =>
    ((ContinuousLinearMap.smulRightL ℂ (Cn m) G (EuclideanSpace.proj j)).continuous.continuousAt.comp
      (hdir (Cn.e j)))

/-- The complex Fréchet derivative of a holomorphic map on an open subset of `ℂᵐ` is itself
holomorphic. -/
theorem differentiableOn_fderiv_complex {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {U : Set (Cn m)} (hU : IsOpen U) {g : Cn m → G}
    (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun z => fderiv ℂ g z) U := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hcont_dg : ContinuousOn (fun z => fderiv ℂ g z) U := continuousOn_fderiv_complex hU hg
  have hdir : ∀ v : Cn m, DifferentiableAt ℂ (fun z => fderiv ℂ g z v) z₀ := by
    intro v
    rcases Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀) with ⟨r, hr, hrU⟩
    set δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    set R : ℝ := δ / (‖v‖ + 1)
    have hR : 0 < R := div_pos hδ (by positivity)
    have hRv : R * ‖v‖ ≤ δ := by
      have hv1 : 0 < ‖v‖ + 1 := by positivity
      calc R * ‖v‖ = δ * (‖v‖ / (‖v‖ + 1)) := by ring
        _ ≤ δ * 1 := by gcongr; exact (div_le_one hv1).mpr (by linarith)
        _ = δ := mul_one δ
    have hmemK : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ,
        z + circleMap 0 R θ • v ∈ Metric.closedBall z₀ r := fun z hz θ =>
      add_smul_mem_closedBall (add_halves r) hRv hz
        (by rw [norm_circleMap_zero, abs_of_pos hR])
    have hmemU : ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Metric.closedBall (0 : ℂ) R, z + t • v ∈ U :=
      fun z hz t ht => hrU <| add_smul_mem_closedBall (add_halves r) hRv hz
        (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)
    obtain ⟨M', hM'⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
      (hcont_dg.mono hrU)
    set F : Cn m → ℝ → G := fun z θ => cauchyWeight R θ • g (z + circleMap 0 R θ • v)
    set F' : Cn m → ℝ → (Cn m →L[ℂ] G) := fun z θ =>
      cauchyWeight R θ • fderiv ℂ g (z + circleMap 0 R θ • v)
    have heq : (fun z => fderiv ℂ g z v) =ᶠ[nhds z₀]
        fun z => (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      exact circleIntegral_fderiv_eq hU hg v hR (hmemU z hz)
    have hz₀_ball : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ
    have hF_cont : ∀ z ∈ Metric.ball z₀ δ, Continuous (F z) := fun z hz =>
      (continuous_cauchyWeight hR).smul <|
        hg.continuousOn.comp_continuous
          (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
          (fun θ => hrU (hmemK z hz θ))
    have hF'0_cont : Continuous (F' z₀) :=
      (continuous_cauchyWeight hR).smul <|
        hcont_dg.comp_continuous
          (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
          (fun θ => hrU (hmemK z₀ hz₀_ball θ))
    have hint : HasFDerivAt (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F' z₀ θ) z₀ := by
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℂ) (s := Metric.ball z₀ δ) (bound := fun _ => R⁻¹ * M')
        (Metric.ball_mem_nhds z₀ hδ) ?_ ?_ hF'0_cont.aestronglyMeasurable ?_
        intervalIntegrable_const ?_
      · filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
        exact (hF_cont z hz).aestronglyMeasurable
      · exact (hF_cont z₀ hz₀_ball).intervalIntegrable _ _
      · refine Filter.Eventually.of_forall fun θ _ z hz => ?_
        show ‖cauchyWeight R θ • fderiv ℂ g (z + circleMap 0 R θ • v)‖ ≤ R⁻¹ * M'
        rw [norm_smul, norm_cauchyWeight hR]
        exact mul_le_mul_of_nonneg_left (hM' _ (hmemK z hz θ)) (inv_nonneg.mpr hR.le)
      · refine Filter.Eventually.of_forall fun θ _ z hz => ?_
        have h_in_U : z + circleMap 0 R θ • v ∈ U := hrU (hmemK z hz θ)
        have hgd : HasFDerivAt g (fderiv ℂ g (z + circleMap 0 R θ • v))
            (z + circleMap 0 R θ • v) :=
          (hg.differentiableAt (hU.mem_nhds h_in_U)).hasFDerivAt
        have htr : HasFDerivAt (fun w : Cn m => w + circleMap 0 R θ • v)
            (ContinuousLinearMap.id ℂ (Cn m)) z :=
          ((ContinuousLinearMap.id ℂ (Cn m)).hasFDerivAt).add_const (circleMap 0 R θ • v)
        exact (hgd.comp z htr).const_smul (cauchyWeight R θ)
    exact (hint.differentiableAt.const_smul _).congr_of_eventuallyEq heq
  have hsum : (fun z => fderiv ℂ g z) = fun z => ∑ j : Fin m,
      ContinuousLinearMap.smulRightL ℂ (Cn m) G (EuclideanSpace.proj j) (fderiv ℂ g z (Cn.e j)) := by
    funext z; exact clm_eq_sum_proj (fderiv ℂ g z)
  rw [hsum]
  exact DifferentiableAt.fun_sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℂ (Cn m) G (EuclideanSpace.proj j)).differentiableAt.comp z₀
      (hdir (Cn.e j))

private theorem contDiffOn_nat_of_differentiableOn_complex {m : ℕ} {U : Set (Cn m)} (hU : IsOpen U) :
    ∀ (k : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
      {g : Cn m → G}, DifferentiableOn ℂ g U → ContDiffOn ℂ k g U
  | 0, _, _, _, _, _, hg => contDiffOn_zero.mpr hg.continuousOn
  | k + 1, _, _, _, _, _, hg => by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      exact ⟨hg, by simp,
        contDiffOn_nat_of_differentiableOn_complex hU k (differentiableOn_fderiv_complex hU hg)⟩

/-- Any `ℂ`-differentiable map on an open subset of `ℂᵐ` into a complex Banach space is complex
`C^∞` on `U`. -/
theorem _root_.DifferentiableOn.contDiffOn_complex {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {U : Set (Cn m)} {g : Cn m → G}
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℂ k g U :=
  (contDiffOn_infty.mpr fun n => contDiffOn_nat_of_differentiableOn_complex hU n hg).of_le hk

/-- Any `ℂ`-differentiable map on an open subset of `ℂᵐ` into a complex Banach space is real
`C^∞` on `U`. -/
theorem _root_.DifferentiableOn.contDiffOn_real {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {U : Set (Cn m)} {g : Cn m → G}
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℝ k g U :=
  (hg.contDiffOn_complex hU hk).restrict_scalars ℝ

end MultivariableHolomorphic

/-! ### Wirtinger algebra, Leibniz rules, and Cauchy–Riemann equations -/

section WirtingerCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[simp] theorem dzDir_zero_dir (f : E → ℂ) (x : E) : dzDir (0 : E) f x = 0 := by
  simp [dzDir]

@[simp] theorem dzbarDir_zero_dir (f : E → ℂ) (x : E) : dzbarDir (0 : E) f x = 0 := by
  simp [dzbarDir]

@[simp] theorem dzDir_const (v : E) (c : ℂ) (x : E) : dzDir v (fun _ => c) x = 0 := by
  simp [dzDir]

@[simp] theorem dzbarDir_const (v : E) (c : ℂ) (x : E) : dzbarDir v (fun _ => c) x = 0 := by
  simp [dzbarDir]

theorem dzDir_add {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzDir v (fun y => f y + g y) x = dzDir v f x + dzDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y + g y) x u = fderiv ℝ f x u + fderiv ℝ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [dzDir, h]
  ring

theorem dzbarDir_add {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzbarDir v (fun y => f y + g y) x = dzbarDir v f x + dzbarDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y + g y) x u = fderiv ℝ f x u + fderiv ℝ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [dzbarDir, h]
  ring

theorem dzDir_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzDir v (fun y => f y - g y) x = dzDir v f x - dzDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y - g y) x u = fderiv ℝ f x u - fderiv ℝ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  simp only [dzDir, h]
  ring

theorem dzbarDir_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzbarDir v (fun y => f y - g y) x = dzbarDir v f x - dzbarDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y - g y) x u = fderiv ℝ f x u - fderiv ℝ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  simp only [dzbarDir, h]
  ring

theorem dzDir_const_mul {f : E → ℂ} {x : E} (c : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    dzDir v (fun y => c * f y) x = c * dzDir v f x := by
  have h : ∀ u : E, fderiv ℝ (fun y => c * f y) x u = c * fderiv ℝ f x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.const_mul c).fderiv
  simp only [dzDir, h]
  ring

theorem dzbarDir_const_mul {f : E → ℂ} {x : E} (c : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    dzbarDir v (fun y => c * f y) x = c * dzbarDir v f x := by
  have h : ∀ u : E, fderiv ℝ (fun y => c * f y) x u = c * fderiv ℝ f x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.const_mul c).fderiv
  simp only [dzbarDir, h]
  ring

/-- Leibniz rule for `∂_v`. -/
theorem dzDir_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzDir v (fun y => f y * g y) x = dzDir v f x * g x + f x * dzDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y * g y) x u =
      f x * fderiv ℝ g x u + g x * fderiv ℝ f x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [dzDir, h]
  ring

/-- Leibniz rule for `∂̄_v`. -/
theorem dzbarDir_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dzbarDir v (fun y => f y * g y) x = dzbarDir v f x * g x + f x * dzbarDir v g x := by
  have h : ∀ u : E, fderiv ℝ (fun y => f y * g y) x u =
      f x * fderiv ℝ g x u + g x * fderiv ℝ f x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [dzbarDir, h]
  ring

theorem dzDir_finset_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℂ} {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (v : E) :
    dzDir v (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dzDir v (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) x :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [dzDir_add ha' hs', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem dzbarDir_finset_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℂ} {x : E}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (v : E) :
    dzbarDir v (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dzbarDir v (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) x :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [dzbarDir_add ha' hs', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- For a real-valued function `r`, `∂̄_v (cplx r) = conj (∂_v (cplx r))`. -/
theorem dzbarDir_cplx (v : E) (r : E → ℝ) (x : E) :
    dzbarDir v (cplx r) x = conj (dzDir v (cplx r) x) := by
  rw [conj_dzDir]
  simp [cplx]

/-- If `g` is `ℂ`-differentiable at `x`, then `∂_v g (x) = D_ℂ g (x) v`. -/
theorem dzDir_of_differentiableAt_complex {g : E → ℂ} {x : E} (hg : DifferentiableAt ℂ g x)
    (v : E) : dzDir v g x = fderiv ℂ g x v := by
  have hR : ∀ u : E, fderiv ℝ g x u = fderiv ℂ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dzDir, hR v, hR (Complex.I • v), map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Cauchy–Riemann forward direction: if `g` is `ℂ`-differentiable at `x`, then `∂̄_v g (x) = 0`. -/
theorem dzbarDir_of_differentiableAt_complex {g : E → ℂ} {x : E} (hg : DifferentiableAt ℂ g x)
    (v : E) : dzbarDir v g x = 0 := by
  have hR : ∀ u : E, fderiv ℝ g x u = fderiv ℂ g x u :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u) (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dzbarDir, hR v, hR (Complex.I • v), map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem dz_mul {n : ℕ} {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dz j (fun y => f y * g y) x = dz j f x * g x + f x * dz j g x :=
  dzDir_mul hf hg (Cn.e j)

theorem dzbar_mul {n : ℕ} {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzbar j (fun y => f y * g y) x = dzbar j f x * g x + f x * dzbar j g x :=
  dzbarDir_mul hf hg (Cn.e j)

theorem dz_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → Cn n → ℂ} {x : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (j : Fin n) :
    dz j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dz j (F i) x :=
  dzDir_finset_sum s hF (Cn.e j)

theorem dzbar_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → Cn n → ℂ} {x : Cn n}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (j : Fin n) :
    dzbar j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dzbar j (F i) x :=
  dzbarDir_finset_sum s hF (Cn.e j)

theorem dzbar_cplx {n : ℕ} (j : Fin n) (r : Cn n → ℝ) (z : Cn n) :
    dzbar j (cplx r) z = conj (dz j (cplx r) z) :=
  dzbarDir_cplx (Cn.e j) r z

theorem dz_of_differentiableAt_complex {n : ℕ} {g : Cn n → ℂ} {x : Cn n}
    (hg : DifferentiableAt ℂ g x) (j : Fin n) :
    dz j g x = fderiv ℂ g x (Cn.e j) :=
  dzDir_of_differentiableAt_complex hg (Cn.e j)

theorem dzbar_of_differentiableAt_complex {n : ℕ} {g : Cn n → ℂ} {x : Cn n}
    (hg : DifferentiableAt ℂ g x) (j : Fin n) :
    dzbar j g x = 0 :=
  dzbarDir_of_differentiableAt_complex hg (Cn.e j)

@[simp] theorem dz_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => w k) z = if k = j then 1 else 0 := by
  have hd : HasFDerivAt (fun w : Cn n => w k) (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) z :=
    (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).hasFDerivAt
  rw [dz_of_differentiableAt_complex hd.differentiableAt, hd.fderiv]
  exact Cn.e_apply j k

@[simp] theorem dzbar_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => w k) z = 0 :=
  dzbar_of_differentiableAt_complex
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt) j

/-- Cauchy–Riemann characterization of `ℂ`-differentiability at a point on `ℂᵐ`. -/
theorem differentiableAt_complex_iff_dzbar_eq_zero {m : ℕ} {g : Cn m → ℂ} {w : Cn m} :
    DifferentiableAt ℂ g w ↔ DifferentiableAt ℝ g w ∧ ∀ j : Fin m, dzbar j g w = 0 := by
  constructor
  · intro hg
    exact ⟨(hg.hasFDerivAt.restrictScalars ℝ).differentiableAt,
      fun j => dzbar_of_differentiableAt_complex hg j⟩
  · rintro ⟨hgR, hbar⟩
    let Llin : Cn m →ₗ[ℂ] ℂ :=
      { toFun := fun v => dzDir v g w
        map_add' := fun u v => dzDir_add_dir u v g w
        map_smul' := fun c v => by simp [dzDir_smul_dir] }
    let L : Cn m →L[ℂ] ℂ := Llin.toContinuousLinearMap
    have hEq : fderiv ℝ g w = L.restrictScalars ℝ := by
      ext v
      have hb : dzbarDir v g w = 0 := by
        rw [dzbarDir_eq_sum]
        simp [hbar]
      rw [← dzDir_add_dzbarDir v g w, hb, add_zero]
      rfl
    have hfdR : HasFDerivAt g (L.restrictScalars ℝ) w := hEq ▸ hgR.hasFDerivAt
    have hfdC : HasFDerivAt g L w := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfdR ⊢
      exact hfdR
    exact hfdC.differentiableAt

/-- Coordinatewise `ℂ`-differentiability of a map into `ℂⁿ`. -/
theorem differentiableAt_complex_cn_iff {m n : ℕ} {F : Cn m → Cn n} {w : Cn m} :
    DifferentiableAt ℂ F w ↔ ∀ k : Fin n, DifferentiableAt ℂ (fun y => F y k) w := by
  constructor
  · intro hF k
    exact (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.comp w hF
  · intro hcoord
    have hsum : F = fun y => ∑ k : Fin n, (F y k) • (Cn.e k : Cn n) := by
      funext y; exact Cn.eq_sum_smul_e (F y)
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ => (hcoord k).smul_const (Cn.e k)

/-- On an open subset `V` of `ℂᵐ`, `F : ℂᵐ → ℂⁿ` is holomorphic iff it is real-differentiable on
`V` and all `∂̄_j F_k` vanish on `V`. -/
theorem differentiableOn_complex_iff_dzbar_eq_zero {m n : ℕ} {F : Cn m → Cn n} {V : Set (Cn m)}
    (hV : IsOpen V) :
    DifferentiableOn ℂ F V ↔
      DifferentiableOn ℝ F V ∧ ∀ (j : Fin m) (k : Fin n), ∀ w ∈ V, dzbar j (fun y => F y k) w = 0 := by
  constructor
  · intro hF
    refine ⟨(hF.contDiffOn_real hV le_rfl).differentiableOn (by simp), fun j k w hw => ?_⟩
    have hFw : DifferentiableAt ℂ F w := hF.differentiableAt (hV.mem_nhds hw)
    exact dzbar_of_differentiableAt_complex (differentiableAt_complex_cn_iff.mp hFw k) j
  · rintro ⟨hFR, hbar⟩ w hw
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_complex_cn_iff.mpr fun k => ?_)
    rw [differentiableAt_complex_iff_dzbar_eq_zero]
    have hFw : DifferentiableAt ℝ F w := hFR.differentiableAt (hV.mem_nhds hw)
    have hproj : DifferentiableAt ℝ (fun y => F y k) w :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp w hFw
    exact ⟨hproj, fun j => hbar j k w hw⟩

theorem fderiv_complex_coord {m n : ℕ} {F : Cn m → Cn n} {w : Cn m}
    (hF : DifferentiableAt ℂ F w) (v : Cn m) (k : Fin n) :
    (fderiv ℂ F w v) k = dzDir v (fun y => F y k) w := by
  have hk : HasFDerivAt (fun y => F y k)
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).comp (fderiv ℂ F w)) w :=
    (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).hasFDerivAt.comp w hF.hasFDerivAt
  rw [dzDir_of_differentiableAt_complex hk.differentiableAt, hk.fderiv]
  rfl

theorem fderiv_complex_apply_eq_sum_dz {m n : ℕ} {F : Cn m → Cn n} {w : Cn m}
    (hF : DifferentiableAt ℂ F w) (ξ : Cn m) (k : Fin n) :
    (fderiv ℂ F w ξ) k = ∑ j : Fin m, dz j (fun y => F y k) w * ξ j := by
  rw [fderiv_complex_coord hF, dzDir_eq_sum]

/-- If `g : ℂᵐ → ℂ` is holomorphic on an open set `V`, then `∂g/∂z_j` is holomorphic on `V`. -/
theorem _root_.DifferentiableOn.dz_holomorphic {m : ℕ} {g : Cn m → ℂ} {V : Set (Cn m)}
    (hg : DifferentiableOn ℂ g V) (hV : IsOpen V) (j : Fin m) :
    DifferentiableOn ℂ (dz j g) V := by
  have hdf : DifferentiableOn ℂ (fun w => fderiv ℂ g w (Cn.e j)) V :=
    fun w hw => ((ContinuousLinearMap.apply ℂ ℂ (Cn.e j)).differentiableAt.comp w
      ((differentiableOn_fderiv_complex hV hg).differentiableAt (hV.mem_nhds hw))).differentiableWithinAt
  exact hdf.congr fun w hw => dz_of_differentiableAt_complex (hg.differentiableAt (hV.mem_nhds hw)) j

end WirtingerCalculus

/-! ### Wirtinger chain rules (general real-differentiable and holomorphic) -/

section WirtingerChainRules

private theorem fderiv_real_coord {m n : ℕ} {F : Cn m → Cn n} {w : Cn m}
    (hF : DifferentiableAt ℝ F w) (u : Cn m) (k : Fin n) :
    (fderiv ℝ F w u) k = fderiv ℝ (fun y => F y k) w u := by
  let projR : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
  have hk : HasFDerivAt (fun y => F y k) (projR.comp (fderiv ℝ F w)) w :=
    projR.hasFDerivAt.comp w hF.hasFDerivAt
  rw [hk.fderiv]
  rfl

/-- General directional Wirtinger chain rule for `∂_v (f ∘ F)` (`F` and `f` merely
real-differentiable). -/
theorem dzDir_comp {m n : ℕ} {F : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℝ F w) (v : Cn m) :
    dzDir v (f ∘ F) w =
      ∑ k : Fin n, dz k f (F w) * dzDir v (fun y => F y k) w +
      ∑ k : Fin n, dzbar k f (F w) * dzDir v (fun y => conj (F y k)) w := by
  have hcomp : ∀ u : Cn m, fderiv ℝ (f ∘ F) w u =
      ∑ k : Fin n, dz k f (F w) * fderiv ℝ (fun y => F y k) w u +
      ∑ k : Fin n, dzbar k f (F w) * conj (fderiv ℝ (fun y => F y k) w u) := by
    intro u
    rw [fderiv_comp w hf hF, ContinuousLinearMap.comp_apply, ← dzDir_add_dzbarDir,
      dzDir_eq_sum, dzbarDir_eq_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
    · rw [fderiv_real_coord hF]
    · rw [fderiv_real_coord hF]
  have hbar : ∀ k : Fin n,
      dzDir v (fun y => conj (F y k)) w =
        (1 / 2 : ℂ) * (conj (fderiv ℝ (fun y => F y k) w v) -
          Complex.I * conj (fderiv ℝ (fun y => F y k) w (Complex.I • v))) := by
    intro k
    rw [← conj_dzbarDir]
    simp only [dzbarDir, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  calc dzDir v (f ∘ F) w
      = (1 / 2 : ℂ) * (fderiv ℝ (f ∘ F) w v - Complex.I * fderiv ℝ (f ∘ F) w (Complex.I • v)) := rfl
    _ = ∑ k : Fin n, (dz k f (F w) * dzDir v (fun y => F y k) w +
          dzbar k f (F w) * dzDir v (fun y => conj (F y k)) w) := by
        rw [hcomp v, hcomp (Complex.I • v)]
        simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hbar k, dzDir]
        ring
    _ = _ := Finset.sum_add_distrib

/-- General directional Wirtinger chain rule for `∂̄_v (f ∘ F)` (`F` and `f` merely
real-differentiable). -/
theorem dzbarDir_comp {m n : ℕ} {F : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℝ F w) (v : Cn m) :
    dzbarDir v (f ∘ F) w =
      ∑ k : Fin n, dz k f (F w) * dzbarDir v (fun y => F y k) w +
      ∑ k : Fin n, dzbar k f (F w) * dzbarDir v (fun y => conj (F y k)) w := by
  have hcomp : ∀ u : Cn m, fderiv ℝ (f ∘ F) w u =
      ∑ k : Fin n, dz k f (F w) * fderiv ℝ (fun y => F y k) w u +
      ∑ k : Fin n, dzbar k f (F w) * conj (fderiv ℝ (fun y => F y k) w u) := by
    intro u
    rw [fderiv_comp w hf hF, ContinuousLinearMap.comp_apply, ← dzDir_add_dzbarDir,
      dzDir_eq_sum, dzbarDir_eq_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
    · rw [fderiv_real_coord hF]
    · rw [fderiv_real_coord hF]
  have hbar : ∀ k : Fin n,
      dzbarDir v (fun y => conj (F y k)) w =
        (1 / 2 : ℂ) * (conj (fderiv ℝ (fun y => F y k) w v) +
          Complex.I * conj (fderiv ℝ (fun y => F y k) w (Complex.I • v))) := by
    intro k
    rw [← conj_dzDir]
    simp only [dzDir, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  calc dzbarDir v (f ∘ F) w
      = (1 / 2 : ℂ) * (fderiv ℝ (f ∘ F) w v + Complex.I * fderiv ℝ (f ∘ F) w (Complex.I • v)) := rfl
    _ = ∑ k : Fin n, (dz k f (F w) * dzbarDir v (fun y => F y k) w +
          dzbar k f (F w) * dzbarDir v (fun y => conj (F y k)) w) := by
        rw [hcomp v, hcomp (Complex.I • v)]
        simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hbar k, dzbarDir]
        ring
    _ = _ := Finset.sum_add_distrib

/-- Coordinate Wirtinger chain rule for `∂(f ∘ F)/∂w_j` (`F` and `f` real-differentiable). -/
theorem dz_comp {m n : ℕ} {F : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℝ F w) (j : Fin m) :
    dz j (f ∘ F) w =
      ∑ k : Fin n, dz k f (F w) * dz j (fun y => F y k) w +
      ∑ k : Fin n, dzbar k f (F w) * dz j (fun y => conj (F y k)) w :=
  dzDir_comp hf hF (Cn.e j)

/-- Coordinate Wirtinger chain rule for `∂(f ∘ F)/∂w̄_j` (`F` and `f` real-differentiable). -/
theorem dzbar_comp {m n : ℕ} {F : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℝ F w) (j : Fin m) :
    dzbar j (f ∘ F) w =
      ∑ k : Fin n, dz k f (F w) * dzbar j (fun y => F y k) w +
      ∑ k : Fin n, dzbar k f (F w) * dzbar j (fun y => conj (F y k)) w :=
  dzbarDir_comp hf hF (Cn.e j)

/-- Coordinate-free directional chain rule for `∂_v (f ∘ F)` when `F` is `ℂ`-differentiable at
`w`. Works between arbitrary complex normed spaces. -/
theorem dzDir_comp_holomorphic {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {F : E → E'} {f : E' → ℂ} {w : E}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℂ F w) (v : E) :
    dzDir v (f ∘ F) w = dzDir (fderiv ℂ F w v) f (F w) := by
  have hcomp : ∀ u : E, fderiv ℝ (f ∘ F) w u = fderiv ℝ f (F w) (fderiv ℂ F w u) :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u)
      (hf.hasFDerivAt.comp w (hF.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [dzDir, dzDir, hcomp v, hcomp (Complex.I • v), map_smul]

/-- Coordinate-free directional chain rule for `∂̄_v (f ∘ F)` when `F` is `ℂ`-differentiable at
`w`. Works between arbitrary complex normed spaces. -/
theorem dzbarDir_comp_holomorphic {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {F : E → E'} {f : E' → ℂ} {w : E}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℂ F w) (v : E) :
    dzbarDir v (f ∘ F) w = dzbarDir (fderiv ℂ F w v) f (F w) := by
  have hcomp : ∀ u : E, fderiv ℝ (f ∘ F) w u = fderiv ℝ f (F w) (fderiv ℂ F w u) :=
    fun u => congrArg (fun L : E →L[ℝ] ℂ => L u)
      (hf.hasFDerivAt.comp w (hF.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [dzbarDir, dzbarDir, hcomp v, hcomp (Complex.I • v), map_smul]

/-- Holomorphic coordinate chain rule: `∂_{w_j}(f ∘ Φ)(w) = ∑_k (∂_{z_k} f)(Φ w) · ∂_{w_j} Φ_k(w)`. -/
theorem dz_comp_holomorphic {m n : ℕ} {Φ : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) (j : Fin m) :
    dz j (f ∘ Φ) w = ∑ k : Fin n, dz k f (Φ w) * dz j (fun y => Φ y k) w := by
  conv_lhs => unfold dz
  rw [dzDir_comp_holomorphic hf hΦ, dzDir_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_complex_coord hΦ]; rfl

/-- Holomorphic coordinate chain rule:
`∂_{w̄_j}(f ∘ Φ)(w) = ∑_k (∂_{z̄_k} f)(Φ w) · conj (∂_{w_j} Φ_k(w))`. -/
theorem dzbar_comp_holomorphic {m n : ℕ} {Φ : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) (j : Fin m) :
    dzbar j (f ∘ Φ) w = ∑ k : Fin n, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w) := by
  conv_lhs => unfold dzbar
  rw [dzbarDir_comp_holomorphic hf hΦ, dzbarDir_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_complex_coord hΦ, dz]

end WirtingerChainRules

/-! ### Commutation of Wirtinger derivatives, Levi-form chain rule, and Lie bracket -/

section SecondOrderAndBracket

section Comm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem fderiv_fderiv_apply_eq {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y a) x ∧
      fderiv ℝ (fun y => fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y => fderiv ℝ f y a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp x hf1.hasFDerivAt
  exact ⟨hd.differentiableAt, congrArg (fun L : E →L[ℝ] ℂ => L b) hd.fderiv⟩

theorem dzDir_comm {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzDir u (dzDir v f) x = dzDir v (dzDir u f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hexp : ∀ (a b : E), fderiv ℝ (dzDir a f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b a -
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • a)) := by
    intro a b
    have h1 := (fderiv_fderiv_apply_eq hf a b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_eq hf (Complex.I • a) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.sub h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzDir a f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y a) x b -
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_eq hf a b).2, (fderiv_fderiv_apply_eq hf (Complex.I • a) b).2]
  simp only [dzDir]
  rw [hexp v u, hexp v (Complex.I • u), hexp u v, hexp u (Complex.I • v),
    hsymm.eq u v, hsymm.eq (Complex.I • u) v,
    hsymm.eq u (Complex.I • v), hsymm.eq (Complex.I • u) (Complex.I • v)]
  ring

theorem dzbarDir_comm {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzbarDir u (dzbarDir v f) x = dzbarDir v (dzbarDir u f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hexp : ∀ (a b : E), fderiv ℝ (dzbarDir a f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b a +
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • a)) := by
    intro a b
    have h1 := (fderiv_fderiv_apply_eq hf a b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_eq hf (Complex.I • a) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbarDir a f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y a) x b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_eq hf a b).2, (fderiv_fderiv_apply_eq hf (Complex.I • a) b).2]
  simp only [dzbarDir]
  rw [hexp v u, hexp v (Complex.I • u), hexp u v, hexp u (Complex.I • v),
    hsymm.eq u v, hsymm.eq (Complex.I • u) v,
    hsymm.eq u (Complex.I • v), hsymm.eq (Complex.I • u) (Complex.I • v)]
  ring

theorem dzDir_dzbarDir_comm {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dzDir u (dzbarDir v f) x = dzbarDir v (dzDir u f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hexp_bar : ∀ (a b : E), fderiv ℝ (dzbarDir a f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b a +
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • a)) := by
    intro a b
    have h1 := (fderiv_fderiv_apply_eq hf a b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_eq hf (Complex.I • a) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbarDir a f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y a) x b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_eq hf a b).2, (fderiv_fderiv_apply_eq hf (Complex.I • a) b).2]
  have hexp_hol : ∀ (a b : E), fderiv ℝ (dzDir a f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b a -
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • a)) := by
    intro a b
    have h1 := (fderiv_fderiv_apply_eq hf a b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_eq hf (Complex.I • a) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.sub h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzDir a f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y a) x b -
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_eq hf a b).2, (fderiv_fderiv_apply_eq hf (Complex.I • a) b).2]
  simp only [dzDir, dzbarDir]
  rw [hexp_bar v u, hexp_bar v (Complex.I • u), hexp_hol u v, hexp_hol u (Complex.I • v),
    hsymm.eq u v, hsymm.eq (Complex.I • u) v,
    hsymm.eq u (Complex.I • v), hsymm.eq (Complex.I • u) (Complex.I • v)]
  ring

end Comm

theorem dz_comm {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dz j (dz k f) x = dz k (dz j f) x :=
  dzDir_comm hf (Cn.e j) (Cn.e k)

theorem dzbar_comm {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dzbar j (dzbar k f) x = dzbar k (dzbar j f) x :=
  dzbarDir_comm hf (Cn.e j) (Cn.e k)

theorem dz_dzbar_comm {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dz j (dzbar k f) x = dzbar k (dz j f) x :=
  dzDir_dzbarDir_comm hf (Cn.e j) (Cn.e k)

/-- Pointwise chain rule for `∂(f ∘ F)(w)(ξ)` under any `ℂ`-differentiable map `F`. -/
theorem dAt_comp_holomorphic {m n : ℕ} {F : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (F w)) (hF : DifferentiableAt ℂ F w) (ξ : Cn m) :
    dAt (f ∘ F) w ξ = dAt f (F w) (fderiv ℂ F w ξ) := by
  rw [dAt_eq_dzDir, dAt_eq_dzDir, dzDir_comp_holomorphic hf hF]

/-- Second-order mixed Wirtinger chain rule `∂_{w_j} ∂_{w̄_l} (f ∘ F)` for a holomorphic map `F`
on an open set `V` and a `C²` function `f`. -/
theorem dz_dzbar_comp_holomorphic {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F V) {w : Cn m} (hw : w ∈ V)
    {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f (F w)) (j l : Fin m) :
    dz j (dzbar l (f ∘ F)) w =
      ∑ a : Fin n, ∑ b : Fin n,
        dz a (dzbar b f) (F w) * dz j (fun y => F y a) w * conj (dz l (fun y => F y b) w) := by
  have hFw : DifferentiableAt ℂ F w := hF.differentiableAt (hV.mem_nhds hw)
  have hf_ev : ∀ᶠ z in nhds (F w), ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  have hpull_ev : ∀ᶠ y in nhds w, y ∈ V ∧ ContDiffAt ℝ 2 f (F y) :=
    Filter.eventually_and.mpr ⟨hV.mem_nhds hw, hFw.continuousAt.eventually hf_ev⟩
  have hbar_eq : dzbar l (f ∘ F) =ᶠ[nhds w]
      fun y => ∑ b : Fin n, dzbar b f (F y) * conj (dz l (fun u => F u b) y) := by
    filter_upwards [hpull_ev] with y ⟨hyV, hfy⟩
    exact dzbar_comp_holomorphic (hfy.differentiableAt (by norm_num))
      (hF.differentiableAt (hV.mem_nhds hyV)) l
  rw [dz_congr_of_eventuallyEq hbar_eq]
  have hdf_bar : ∀ b : Fin n, DifferentiableAt ℝ (dzbar b f) (F w) := by
    intro b
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (F w) := hf.fderiv_right (by norm_num)
    have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun z => fderiv ℝ f z v) (F w) := fun v =>
      (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    unfold dzbar dzbarDir
    exact ((h2 _).add ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hF_coord : ∀ b : Fin n, DifferentiableOn ℂ (fun u => F u b) V := fun b u hu =>
    (differentiableAt_complex_cn_iff.mp (hF.differentiableAt (hV.mem_nhds hu)) b).differentiableWithinAt
  have hdzF_hol : ∀ b : Fin n, DifferentiableAt ℂ (dz l (fun u => F u b)) w := fun b =>
    ((hF_coord b).dz_holomorphic hV l).differentiableAt (hV.mem_nhds hw)
  have hconj_diff : ∀ b : Fin n,
      DifferentiableAt ℝ (fun y => conj (dz l (fun u => F u b) y)) w := fun b =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp w
      ((hdzF_hol b).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hcomp_diff : ∀ b : Fin n, DifferentiableAt ℝ (fun y => dzbar b f (F y)) w := fun b =>
    (hdf_bar b).comp w (hFw.hasFDerivAt.restrictScalars ℝ).differentiableAt
  rw [dz_finset_sum Finset.univ (F := fun b y => dzbar b f (F y) * conj (dz l (fun u => F u b) y))
    (fun b _ => (hcomp_diff b).mul (hconj_diff b))]
  have hterm : ∀ b : Fin n,
      dz j (fun y => dzbar b f (F y) * conj (dz l (fun u => F u b) y)) w =
        ∑ a : Fin n, dz a (dzbar b f) (F w) * dz j (fun y => F y a) w *
          conj (dz l (fun u => F u b) w) := by
    intro b
    rw [dz_mul (hcomp_diff b) (hconj_diff b)]
    have hvan : dz j (fun y => conj (dz l (fun u => F u b) y)) w = 0 := by
      rw [← conj_dzbar, dzbar_of_differentiableAt_complex (hdzF_hol b), map_zero]
    rw [hvan, mul_zero, add_zero]
    change dz j ((dzbar b f) ∘ F) w * conj (dz l (fun u => F u b) w) = _
    rw [dz_comp_holomorphic (hdf_bar b) hFw, Finset.sum_mul]
  simp only [hterm]
  exact Finset.sum_comm

/-- Pointwise chain rule for the complex Hessian / Levi form `∂∂̄f` under any holomorphic map `F`
on an open set `V`: `∂∂̄(f ∘ F)(w)(ξ, η̄) = ∂∂̄f(F w)(dF(w)ξ, conj(dF(w)η))`. -/
theorem leviAt_comp_holomorphic {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F V) {w : Cn m} (hw : w ∈ V)
    {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f (F w)) (ξ η : Cn m) :
    leviAt (f ∘ F) w ξ η = leviAt f (F w) (fderiv ℂ F w ξ) (fderiv ℂ F w η) := by
  have hFw : DifferentiableAt ℂ F w := hF.differentiableAt (hV.mem_nhds hw)
  simp only [leviAt_def, dz_dzbar_comp_holomorphic hV hF hw hf,
    fderiv_complex_apply_eq_sum_dz hFw, map_sum, map_mul]
  let H : Fin m → Fin m → Fin n → Fin n → ℂ := fun j l a b =>
    dz a (dzbar b f) (F w) * (dz j (fun y => F y a) w * ξ j) *
      (conj (dz l (fun y => F y b) w) * conj (η l))
  calc
    ∑ j : Fin m, ∑ l : Fin m,
        (∑ a : Fin n, ∑ b : Fin n,
          dz a (dzbar b f) (F w) * dz j (fun y => F y a) w * conj (dz l (fun y => F y b) w)) *
          ξ j * conj (η l)
      = ∑ j : Fin m, ∑ l : Fin m, ∑ a : Fin n, ∑ b : Fin n, H j l a b := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Finset.sum_mul, H]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ j : Fin m, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin m, H j l a b := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin m, ∑ l : Fin m, H j l a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin n,
          dz a (dzbar b f) (F w) * (∑ j : Fin m, dz j (fun y => F y a) w * ξ j) *
            (∑ l : Fin m, conj (dz l (fun y => F y b) w) * conj (η l)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [H, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

/-- Complex vector field conjugation exchanges action and conjugation:
`conj (Z f (z)) = Z̄ (conj f) (z)`. -/
theorem CVField.conj_apply {n : ℕ} (Z : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    conj (Z.apply f z) = Z.conjugate.apply (fun y => conj (f y)) z := by
  simp only [CVField.apply, CVField.conjugate, map_add, VField.conj_apply]
  have hb : conj (Z.bar.applyBar f z) = Z.bar.apply (fun y => conj (f y)) z := by
    have h := VField.conj_apply Z.bar (fun y => conj (f y)) z
    simp only [Complex.conj_conj] at h
    rw [← h, Complex.conj_conj]
  rw [hb, add_comm]

theorem CVField.bracket_coeffBar {n : ℕ} (X Y : CVField n) (k : Fin n) (z : Cn n) :
    (X.bracket Y).coeffBar k z = X.apply (Y.coeffBar k) z - Y.apply (X.coeffBar k) z := by
  simp only [CVField.coeffBar, CVField.bracket, VField.ofCoeff_apply, map_sub]
  have hX := CVField.conj_apply X.conjugate (Y.bar.coeff k) z
  have hY := CVField.conj_apply Y.conjugate (X.bar.coeff k) z
  rw [CVField.conjugate_conjugate] at hX hY
  exact congrArg₂ Sub.sub hX hY

@[simp] theorem CVField.conjugate_bracket {n : ℕ} (X Y : CVField n) :
    (X.bracket Y).conjugate = X.conjugate.bracket Y.conjugate := by
  ext z k <;> simp [CVField.bracket, CVField.conjugate]

theorem CVField.apply_congr_of_eventuallyEq {n : ℕ} (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) : Z.apply f z = Z.apply g z := by
  simp only [CVField.apply_def, dz_congr_of_eventuallyEq h, dzbar_congr_of_eventuallyEq h]

private theorem cvfield_apply_add {n : ℕ} (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Z.apply (fun y => f y + g y) z = Z.apply f z + Z.apply g z := by
  simp only [CVField.apply_def, dzDir_add hf hg, dzbarDir_add hf hg, dz, dzbar, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem cvfield_apply_finset_sum {n : ℕ} {ι : Type*} (Z : CVField n) (s : Finset ι)
    {F : ι → Cn n → ℂ} {z : Cn n} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    Z.apply (fun y => ∑ i ∈ s, F i y) z = ∑ i ∈ s, Z.apply (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CVField.apply_def, dz, dzbar]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun y => ∑ i ∈ s, F i y) z :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [cvfield_apply_add Z ha' hs', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private theorem cvfield_apply_mul {n : ℕ} (Z : CVField n) {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    Z.apply (fun y => f y * g y) z = Z.apply f z * g z + f z * Z.apply g z := by
  simp only [CVField.apply_def, dz_mul hf hg, dzbar_mul hf hg]
  calc
    (∑ k : Fin n, Z.coeff k z * (dz k f z * g z + f z * dz k g z)) +
        ∑ k : Fin n, Z.coeffBar k z * (dzbar k f z * g z + f z * dzbar k g z)
      = (∑ k : Fin n, Z.coeff k z * dz k f z * g z + ∑ k : Fin n, f z * (Z.coeff k z * dz k g z)) +
        (∑ k : Fin n, Z.coeffBar k z * dzbar k f z * g z +
          ∑ k : Fin n, f z * (Z.coeffBar k z * dzbar k g z)) := by
        congr 1 <;> rw [← Finset.sum_add_distrib] <;> refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin n, Z.coeff k z * dz k f z + ∑ k : Fin n, Z.coeffBar k z * dzbar k f z) * g z +
        f z * (∑ k : Fin n, Z.coeff k z * dz k g z +
          ∑ k : Fin n, Z.coeffBar k z * dzbar k g z) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring

private noncomputable def cvSecondOrder {n : ℕ} (A B : CVField n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  ∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeff b z * dz a (dz b f) z +
  ∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeffBar b z * dz a (dzbar b f) z +
  ∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeff b z * dzbar a (dz b f) z +
  ∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeffBar b z * dzbar a (dzbar b f) z

private theorem cvSecondOrder_symm {n : ℕ} (A B : CVField n) {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) :
    cvSecondOrder A B f z = cvSecondOrder B A f z := by
  unfold cvSecondOrder
  have h1 : (∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeff b z * dz a (dz b f) z) =
      ∑ a : Fin n, ∑ b : Fin n, B.coeff a z * A.coeff b z * dz a (dz b f) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [dz_comm hf b a]; ring
  have h4 : (∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeffBar b z * dzbar a (dzbar b f) z) =
      ∑ a : Fin n, ∑ b : Fin n, B.coeffBar a z * A.coeffBar b z * dzbar a (dzbar b f) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [dzbar_comm hf b a]; ring
  have h23 : (∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeffBar b z * dz a (dzbar b f) z) =
      ∑ a : Fin n, ∑ b : Fin n, B.coeffBar a z * A.coeff b z * dzbar a (dz b f) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [dz_dzbar_comm hf b a]; ring
  have h32 : (∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeff b z * dzbar a (dz b f) z) =
      ∑ a : Fin n, ∑ b : Fin n, B.coeff a z * A.coeffBar b z * dz a (dzbar b f) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← dz_dzbar_comm hf a b]; ring
  rw [h1, h4, h23, h32]
  ring

private theorem cvfield_apply_expand {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (A : CVField n) {B : CVField n} (hB : B.SmoothOn U)
    {f : Cn n → ℂ} {z : Cn n} (hz : z ∈ U) (hf : ContDiffAt ℝ 2 f z) :
    A.apply (B.apply f) z =
      (∑ b : Fin n, A.apply (B.coeff b) z * dz b f z +
        ∑ b : Fin n, A.apply (B.coeffBar b) z * dzbar b f z) +
      cvSecondOrder A B f z := by
  have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have hdfv : ∀ v : Cn n, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun v =>
    (hdf1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hdz_diff : ∀ b : Fin n, DifferentiableAt ℝ (dz b f) z := fun b => by
    unfold dz dzDir
    exact ((hdfv _).sub ((hdfv _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hdzbar_diff : ∀ b : Fin n, DifferentiableAt ℝ (dzbar b f) z := fun b => by
    unfold dzbar dzbarDir
    exact ((hdfv _).add ((hdfv _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hBcoeff_diff : ∀ b : Fin n, DifferentiableAt ℝ (B.coeff b) z := fun b =>
    (((VField.contDiffOn_iff_coeff B.hol U).mp hB.1 b).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hBcoeffBar_diff : ∀ b : Fin n, DifferentiableAt ℝ (B.coeffBar b) z := fun b => by
    have hb := (((VField.contDiffOn_iff_coeff B.bar U).mp hB.2 b).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z hb
  have hsum1 : DifferentiableAt ℝ (fun y => ∑ b : Fin n, B.coeff b y * dz b f y) z :=
    DifferentiableAt.fun_sum fun b _ => (hBcoeff_diff b).mul (hdz_diff b)
  have hsum2 : DifferentiableAt ℝ (fun y => ∑ b : Fin n, B.coeffBar b y * dzbar b f y) z :=
    DifferentiableAt.fun_sum fun b _ => (hBcoeffBar_diff b).mul (hdzbar_diff b)
  have hBf : B.apply f = fun y =>
      (∑ b : Fin n, B.coeff b y * dz b f y) + ∑ b : Fin n, B.coeffBar b y * dzbar b f y := by
    funext y; exact CVField.apply_def B f y
  rw [hBf, cvfield_apply_add A hsum1 hsum2,
    cvfield_apply_finset_sum A Finset.univ (F := fun b y => B.coeff b y * dz b f y)
      (fun b _ => (hBcoeff_diff b).mul (hdz_diff b)),
    cvfield_apply_finset_sum A Finset.univ (F := fun b y => B.coeffBar b y * dzbar b f y)
      (fun b _ => (hBcoeffBar_diff b).mul (hdzbar_diff b))]
  have hmul1 : ∀ b : Fin n, A.apply (fun y => B.coeff b y * dz b f y) z =
      A.apply (B.coeff b) z * dz b f z + B.coeff b z * A.apply (dz b f) z := fun b =>
    cvfield_apply_mul A (hBcoeff_diff b) (hdz_diff b)
  have hmul2 : ∀ b : Fin n, A.apply (fun y => B.coeffBar b y * dzbar b f y) z =
      A.apply (B.coeffBar b) z * dzbar b f z + B.coeffBar b z * A.apply (dzbar b f) z := fun b =>
    cvfield_apply_mul A (hBcoeffBar_diff b) (hdzbar_diff b)
  simp only [hmul1, hmul2, Finset.sum_add_distrib]
  have hsec : (∑ b : Fin n, B.coeff b z * A.apply (dz b f) z) +
      (∑ b : Fin n, B.coeffBar b z * A.apply (dzbar b f) z) = cvSecondOrder A B f z := by
    unfold cvSecondOrder
    simp only [CVField.apply_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have s1 : (∑ b : Fin n, ∑ a : Fin n, B.coeff b z * (A.coeff a z * dz a (dz b f) z)) =
        ∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeff b z * dz a (dz b f) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have s2 : (∑ b : Fin n, ∑ a : Fin n, B.coeff b z * (A.coeffBar a z * dzbar a (dz b f) z)) =
        ∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeff b z * dzbar a (dz b f) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have s3 : (∑ b : Fin n, ∑ a : Fin n, B.coeffBar b z * (A.coeff a z * dz a (dzbar b f) z)) =
        ∑ a : Fin n, ∑ b : Fin n, A.coeff a z * B.coeffBar b z * dz a (dzbar b f) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have s4 : (∑ b : Fin n, ∑ a : Fin n,
          B.coeffBar b z * (A.coeffBar a z * dzbar a (dzbar b f) z)) =
        ∑ a : Fin n, ∑ b : Fin n, A.coeffBar a z * B.coeffBar b z * dzbar a (dzbar b f) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [s1, s2, s3, s4]
    ring
  linear_combination hsec

/-- For smooth complex vector fields `X, Y` on an open set `U` and a `C²` function `f` at `z ∈ U`,
`[X, Y] f (z) = X (Y f) (z) - Y (X f) (z)`. -/
theorem CVField.bracket_apply_eq {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U)
    {f : Cn n → ℂ} {z : Cn n} (hz : z ∈ U) (hf : ContDiffAt ℝ 2 f z) :
    (X.bracket Y).apply f z = X.apply (Y.apply f) z - Y.apply (X.apply f) z := by
  rw [cvfield_apply_expand hU X hY hz hf, cvfield_apply_expand hU Y hX hz hf,
    cvSecondOrder_symm Y X hf, CVField.apply_def]
  simp only [CVField.bracket_coeff, CVField.bracket_coeffBar, sub_mul, Finset.sum_sub_distrib]
  ring

end SecondOrderAndBracket

/-! ### Biholomorphisms and pull-back of vector fields and forms -/

section BiholomorphismPullback

/-- Total pointwise inverse of a continuous `ℂ`-linear endomorphism of `ℂⁿ`: the inverse
continuous linear map when `A` is bijective, and `0` otherwise. -/
noncomputable def clmInv {n : ℕ} (A : Cn n →L[ℂ] Cn n) : Cn n →L[ℂ] Cn n :=
  open Classical in
  if h : Function.Bijective A then
    (LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv.symm.toContinuousLinearMap
  else 0

theorem apply_clmInv {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) (v : Cn n) :
    A (clmInv A v) = v := by
  unfold clmInv
  split_ifs
  exact (LinearEquiv.ofBijective A.toLinearMap h).apply_symm_apply v

theorem clmInv_apply {n : ℕ} {A : Cn n →L[ℂ] Cn n} (h : Function.Bijective A) (v : Cn n) :
    clmInv A (A v) = v := by
  unfold clmInv
  split_ifs
  exact (LinearEquiv.ofBijective A.toLinearMap h).symm_apply_apply v

theorem clmInv_eq_of_comp_eq_id {n : ℕ} {A B : Cn n →L[ℂ] Cn n}
    (hBA : B.comp A = ContinuousLinearMap.id ℂ (Cn n))
    (hAB : A.comp B = ContinuousLinearMap.id ℂ (Cn n)) :
    Function.Bijective A ∧ clmInv A = B := by
  have hbij : Function.Bijective A := by
    refine ⟨fun u v huv => ?_, fun y => ⟨B y, ?_⟩⟩
    · have := congrArg B huv
      simpa [← ContinuousLinearMap.comp_apply, hBA] using this
    · have := ContinuousLinearMap.ext_iff.mp hAB y
      simpa using this
  refine ⟨hbij, ContinuousLinearMap.ext fun y => ?_⟩
  have hy : (B.comp A) (clmInv A y) = B y := congrArg B (apply_clmInv hbij y)
  simpa [hBA] using hy

/-- Pull-back `(Φ^* L)(w) = (dΦ(w))⁻¹ (L(Φ w))` of a `(1,0)` vector field `L` along `Φ`.
Where `dΦ(w)` is not bijective, the value is `0`. -/
noncomputable def VField.pullback {n : ℕ} (Φ : Cn n → Cn n) (L : VField n) : VField n :=
  fun w => clmInv (fderiv ℂ Φ w) (L (Φ w))

/-- Pull-back `Φ^* X = (dΦ)⁻¹ (X ∘ Φ)` of a complex vector field `X` along `Φ`. -/
noncomputable def CVField.pullback {n : ℕ} (Φ : Cn n → Cn n) (X : CVField n) : CVField n where
  hol := VField.pullback Φ X.hol
  bar := VField.pullback Φ X.bar

/-- `Φ` is a biholomorphism from the open set `V` onto the open set `U`: `V` and `U` are open,
`Φ` is holomorphic on `V` mapping `V` into `U`, and `Φ` admits a holomorphic two-sided inverse
`Ψ` on `U` mapping `U` into `V`. -/
def IsBiholomorphOn {n : ℕ} (Φ : Cn n → Cn n) (V U : Set (Cn n)) : Prop :=
  IsOpen V ∧ IsOpen U ∧ DifferentiableOn ℂ Φ V ∧ Set.MapsTo Φ V U ∧
    ∃ Ψ : Cn n → Cn n, DifferentiableOn ℂ Ψ U ∧ Set.MapsTo Ψ U V ∧
      (∀ w ∈ V, Ψ (Φ w) = w) ∧ (∀ z ∈ U, Φ (Ψ z) = z)

theorem IsBiholomorphOn.isOpen_source {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) : IsOpen V := h.1

theorem IsBiholomorphOn.isOpen_target {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) : IsOpen U := h.2.1

theorem IsBiholomorphOn.differentiableOn {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) : DifferentiableOn ℂ Φ V := h.2.2.1

theorem IsBiholomorphOn.mapsTo {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) : Set.MapsTo Φ V U := h.2.2.2.1

theorem IsBiholomorphOn.bijOn {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) : Set.BijOn Φ V U := by
  obtain ⟨_, _, _, hMaps, Ψ, _, hMapsΨ, hL, hR⟩ := h
  exact Set.InvOn.bijOn ⟨hL, hR⟩ hMaps hMapsΨ

theorem IsBiholomorphOn.of_bijOn {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ V)
    (hBij : Set.BijOn Φ V U) (hInv : DifferentiableOn ℂ (Function.invFunOn Φ V) U) :
    IsBiholomorphOn Φ V U := by
  refine ⟨hV, hU, hΦ, hBij.mapsTo, Function.invFunOn Φ V, hInv, hBij.surjOn.mapsTo_invFunOn,
    fun w hw => hBij.invOn_invFunOn.1 hw, fun z hz => hBij.invOn_invFunOn.2 hz⟩

theorem IsBiholomorphOn.of_cle {n : ℕ} (e : Cn n ≃L[ℂ] Cn n) :
    IsBiholomorphOn e Set.univ Set.univ :=
  ⟨isOpen_univ, isOpen_univ, e.differentiable.differentiableOn, Set.mapsTo_univ _ _,
    e.symm, e.symm.differentiable.differentiableOn, Set.mapsTo_univ _ _,
    fun w _ => e.symm_apply_apply w, fun z _ => e.apply_symm_apply z⟩

theorem IsBiholomorphOn.comp {n : ℕ} {Φ₁ Φ₂ : Cn n → Cn n} {W V U : Set (Cn n)}
    (h₁ : IsBiholomorphOn Φ₁ V U) (h₂ : IsBiholomorphOn Φ₂ W V) :
    IsBiholomorphOn (Φ₁ ∘ Φ₂) W U := by
  obtain ⟨hV, hU, hΦ₁, hM₁, Ψ₁, hΨ₁, hMΨ₁, hL₁, hR₁⟩ := h₁
  obtain ⟨hW, _, hΦ₂, hM₂, Ψ₂, hΨ₂, hMΨ₂, hL₂, hR₂⟩ := h₂
  refine ⟨hW, hU, hΦ₁.comp hΦ₂ hM₂, hM₁.comp hM₂, Ψ₂ ∘ Ψ₁, hΨ₂.comp hΨ₁ hMΨ₁, hMΨ₂.comp hMΨ₁,
    fun w hw => ?_, fun z hz => ?_⟩
  · simp only [Function.comp_apply, hL₁ (Φ₂ w) (hM₂ hw), hL₂ w hw]
  · simp only [Function.comp_apply, hR₂ (Ψ₁ z) (hMΨ₁ hz), hR₁ z hz]

theorem fderiv_inv_of_holomorphic_inv {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ Ψ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMaps : Set.MapsTo Φ V U) (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    {w : Cn n} (hw : w ∈ V) :
    Function.Bijective (fderiv ℂ Φ w) ∧ clmInv (fderiv ℂ Φ w) = fderiv ℂ Ψ (Φ w) := by
  have hΦw : HasFDerivAt Φ (fderiv ℂ Φ w) w :=
    (hΦ.differentiableAt (hV.mem_nhds hw)).hasFDerivAt
  have hΨz : HasFDerivAt Ψ (fderiv ℂ Ψ (Φ w)) (Φ w) :=
    (hΨ.differentiableAt (hU.mem_nhds (hMaps hw))).hasFDerivAt
  have hevL : (Ψ ∘ Φ) =ᶠ[nhds w] id := by
    filter_upwards [hV.mem_nhds hw] with y hy
    exact hLeft y hy
  have hevR : (Φ ∘ Ψ) =ᶠ[nhds (Φ w)] id := by
    filter_upwards [hU.mem_nhds (hMaps hw)] with z hz
    exact hRight z hz
  have hBA : (fderiv ℂ Ψ (Φ w)).comp (fderiv ℂ Φ w) = ContinuousLinearMap.id ℂ (Cn n) := by
    have h1 := (hΨz.comp w hΦw).congr_of_eventuallyEq hevL.symm
    exact h1.unique ((ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt)
  have hΦ_at_Ψ : HasFDerivAt Φ (fderiv ℂ Φ w) (Ψ (Φ w)) := by
    rw [hLeft w hw]; exact hΦw
  have hAB : (fderiv ℂ Φ w).comp (fderiv ℂ Ψ (Φ w)) = ContinuousLinearMap.id ℂ (Cn n) := by
    have h2 := (hΦ_at_Ψ.comp (Φ w) hΨz).congr_of_eventuallyEq hevR.symm
    exact h2.unique ((ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt)
  exact clmInv_eq_of_comp_eq_id hBA hAB

theorem IsBiholomorphOn.bijective_fderiv {n : ℕ} {Φ : Cn n → Cn n} {V U : Set (Cn n)}
    (h : IsBiholomorphOn Φ V U) {w : Cn n} (hw : w ∈ V) :
    Function.Bijective (fderiv ℂ Φ w) := by
  obtain ⟨hV, hU, hΦ, hMaps, Ψ, hΨ, _, hL, hR⟩ := h
  exact (fderiv_inv_of_holomorphic_inv hV hU hΦ hΨ hMaps hL hR hw).1

@[simp] theorem VField.pullback_zero {n : ℕ} (Φ : Cn n → Cn n) :
    VField.pullback Φ (0 : VField n) = 0 := by
  funext w
  simp [VField.pullback]

@[simp] theorem VField.pullback_smul {n : ℕ} (Φ : Cn n → Cn n) (c : ℂ) (L : VField n) :
    VField.pullback Φ (c • L) = c • VField.pullback Φ L := by
  funext w
  simp [VField.pullback]

@[simp] theorem CVField.pullback_conjugate {n : ℕ} (Φ : Cn n → Cn n) (X : CVField n) :
    CVField.pullback Φ X.conjugate = (CVField.pullback Φ X).conjugate := rfl

@[simp] theorem CVField.pullback_ofHol {n : ℕ} (Φ : Cn n → Cn n) (L : VField n) :
    CVField.pullback Φ (CVField.ofHol L) = CVField.ofHol (VField.pullback Φ L) := by
  ext w k <;> simp [CVField.pullback, CVField.ofHol]

@[simp] theorem CVField.pullback_ofBar {n : ℕ} (Φ : Cn n → Cn n) (L : VField n) :
    CVField.pullback Φ (CVField.ofBar L) = CVField.ofBar (VField.pullback Φ L) := by
  ext w k <;> simp [CVField.pullback, CVField.ofBar]

theorem CVField.IsHol.pullback {n : ℕ} {X : CVField n} (hX : X.IsHol) (Φ : Cn n → Cn n) :
    (CVField.pullback Φ X).IsHol := by
  unfold CVField.IsHol at hX ⊢
  simp [CVField.pullback, hX]

theorem CVField.IsAntiHol.pullback {n : ℕ} {X : CVField n} (hX : X.IsAntiHol) (Φ : Cn n → Cn n) :
    (CVField.pullback Φ X).IsAntiHol := by
  unfold CVField.IsAntiHol at hX ⊢
  simp [CVField.pullback, hX]

theorem CVField.IsPure.pullback {n : ℕ} {X : CVField n} (hX : X.IsPure) (Φ : Cn n → Cn n) :
    (CVField.pullback Φ X).IsPure :=
  hX.imp (fun h => h.pullback Φ) (fun h => h.pullback Φ)

/-- Explicit expression for `Φ^* L` via a holomorphic inverse `Ψ` of `Φ`:
`(Φ^* L)(w) = dΨ(Φ w)(L(Φ w))`. -/
theorem VField.pullback_eq_of_inv {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ Ψ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMaps : Set.MapsTo Φ V U) (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    (L : VField n) {w : Cn n} (hw : w ∈ V) :
    VField.pullback Φ L w = fderiv ℂ Ψ (Φ w) (L (Φ w)) := by
  unfold VField.pullback
  rw [(fderiv_inv_of_holomorphic_inv hV hU hΦ hΨ hMaps hL hR hw).2]
where
  hL := hLeft
  hR := hRight

/-- Coordinate formula for `Φ^* L` via a holomorphic inverse `Ψ`:
`(Φ^* L)^l(w) = ∑_j (∂_{z_j} Ψ_l)(Φ w) · L^j(Φ w)`. -/
theorem VField.pullback_coeff_of_inv {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ Ψ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMaps : Set.MapsTo Φ V U) (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    (L : VField n) (l : Fin n) {w : Cn n} (hw : w ∈ V) :
    (VField.pullback Φ L).coeff l w =
      ∑ j : Fin n, dz j (fun z => Ψ z l) (Φ w) * L.coeff j (Φ w) := by
  simp only [VField.coeff_apply]
  rw [VField.pullback_eq_of_inv hV hU hΦ hΨ hMaps hLeft hRight L hw]
  exact fderiv_complex_apply_eq_sum_dz (hΨ.differentiableAt (hU.mem_nhds (hMaps hw))) (L (Φ w)) l

/-- Smoothness of `(1,0)` vector field pull-back under a biholomorphism. -/
theorem VField.pullback_contDiffOn {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) {L : VField n} (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (VField.pullback Φ L) V := by
  obtain ⟨hV, hU, hΦ, hMaps, Ψ, hΨ, _, hLeft, hRight⟩ := hBi
  rw [VField.contDiffOn_iff_coeff] at hL ⊢
  intro l
  have heq : Set.EqOn ((VField.pullback Φ L).coeff l)
      (fun w => ∑ j : Fin n, dz j (fun z => Ψ z l) (Φ w) * L.coeff j (Φ w)) V :=
    fun w hw => VField.pullback_coeff_of_inv hV hU hΦ hΨ hMaps hLeft hRight L l hw
  refine ContDiffOn.congr ?_ heq
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ V := hΦ.contDiffOn_real hV le_rfl
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ U := hΨ.contDiffOn_real hU le_rfl
  have hΨl_smooth : ContDiffOn ℝ ∞ (fun z => Ψ z l) U :=
    (VField.contDiffOn_iff_coeff Ψ U).mp hΨ_smooth l
  exact ContDiffOn.sum fun j _ =>
    ((hΨl_smooth.dz hU j).comp hΦ_smooth hMaps).mul ((hL j).comp hΦ_smooth hMaps)

/-- Smoothness of complex vector field pull-back under a biholomorphism. -/
theorem CVField.SmoothOn.pullback {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) {X : CVField n} (hX : X.SmoothOn U) :
    (CVField.pullback Φ X).SmoothOn V :=
  ⟨VField.pullback_contDiffOn hBi hX.1, VField.pullback_contDiffOn hBi hX.2⟩

/-- Pointwise naturality `(Φ^* L)(f ∘ Φ)(w) = (L f)(Φ w)` where `dΦ(w)` is bijective. -/
theorem VField.pullback_apply_of_bijective {n : ℕ} {Φ : Cn n → Cn n} {w : Cn n}
    (hΦ : DifferentiableAt ℂ Φ w) (hBij : Function.Bijective (fderiv ℂ Φ w))
    (L : VField n) {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f (Φ w)) :
    (VField.pullback Φ L).apply (f ∘ Φ) w = L.apply f (Φ w) := by
  rw [VField.apply_eq_dzDir, VField.apply_eq_dzDir, dzDir_comp_holomorphic hf hΦ]
  unfold VField.pullback
  rw [apply_clmInv hBij]

theorem VField.pullback_applyBar_of_bijective {n : ℕ} {Φ : Cn n → Cn n} {w : Cn n}
    (hΦ : DifferentiableAt ℂ Φ w) (hBij : Function.Bijective (fderiv ℂ Φ w))
    (L : VField n) {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f (Φ w)) :
    (VField.pullback Φ L).applyBar (f ∘ Φ) w = L.applyBar f (Φ w) := by
  rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir, dzbarDir_comp_holomorphic hf hΦ]
  unfold VField.pullback
  rw [apply_clmInv hBij]

/-- Naturality `(Φ^* L)(f ∘ Φ)(w) = (L f)(Φ w)` under a biholomorphism. -/
theorem VField.pullback_apply {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) (L : VField n) {f : Cn n → ℂ}
    {w : Cn n} (hw : w ∈ V) (hf : DifferentiableAt ℝ f (Φ w)) :
    (VField.pullback Φ L).apply (f ∘ Φ) w = L.apply f (Φ w) :=
  VField.pullback_apply_of_bijective
    (hBi.differentiableOn.differentiableAt (hBi.isOpen_source.mem_nhds hw))
    (hBi.bijective_fderiv hw) L hf

/-- Naturality `(Φ^* X)(f ∘ Φ)(w) = (X f)(Φ w)` for any complex vector field `X`. -/
theorem CVField.pullback_apply {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) (X : CVField n) {f : Cn n → ℂ}
    {w : Cn n} (hw : w ∈ V) (hf : DifferentiableAt ℝ f (Φ w)) :
    (CVField.pullback Φ X).apply (f ∘ Φ) w = X.apply f (Φ w) := by
  have hΦw : DifferentiableAt ℂ Φ w :=
    hBi.differentiableOn.differentiableAt (hBi.isOpen_source.mem_nhds hw)
  have hBij : Function.Bijective (fderiv ℂ Φ w) := hBi.bijective_fderiv hw
  simp only [CVField.apply, CVField.pullback,
    VField.pullback_apply_of_bijective hΦw hBij _ hf,
    VField.pullback_applyBar_of_bijective hΦw hBij _ hf]

/-- Naturality of the Lie bracket: `Φ^* [X, Y]` and `[Φ^* X, Φ^* Y]` agree on `V` (both `.hol`
and `.bar` components) for smooth complex vector fields `X, Y` on `U`. -/
theorem CVField.pullback_bracket {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) {X Y : CVField n}
    (hX : X.SmoothOn U) (hY : Y.SmoothOn U) {w : Cn n} (hw : w ∈ V) :
    (CVField.pullback Φ (X.bracket Y)).hol w =
      ((CVField.pullback Φ X).bracket (CVField.pullback Φ Y)).hol w ∧
    (CVField.pullback Φ (X.bracket Y)).bar w =
      ((CVField.pullback Φ X).bracket (CVField.pullback Φ Y)).bar w := by
  have hol_part : ∀ {A B : CVField n}, A.SmoothOn U → B.SmoothOn U →
      (CVField.pullback Φ (A.bracket B)).hol w =
        ((CVField.pullback Φ A).bracket (CVField.pullback Φ B)).hol w := by
    intro A B hA hB
    obtain ⟨hV, hU, hΦ, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩ := hBi
    have hBi' : IsBiholomorphOn Φ V U := ⟨hV, hU, hΦ, hMaps, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩
    apply Cn.ext
    intro k
    let fk : Cn n → ℂ := fun z => Ψ z k
    have hfk_hol : DifferentiableOn ℂ fk U := fun z hz =>
      (differentiableAt_complex_cn_iff.mp (hΨ.differentiableAt (hU.mem_nhds hz)) k).differentiableWithinAt
    have hfk_c2 : ∀ z ∈ U, ContDiffAt ℝ 2 fk z := fun z hz =>
      (hfk_hol.contDiffOn_real hU (by simp)).contDiffAt (hU.mem_nhds hz)
    have hZ_fk : ∀ (Z : CVField n) {y : Cn n}, y ∈ V →
        Z.apply fk (Φ y) = ((CVField.pullback Φ Z).hol.coeff k) y := by
      intro Z y hy
      have hΨ_at : DifferentiableAt ℂ fk (Φ y) :=
        hfk_hol.differentiableAt (hU.mem_nhds (hMaps hy))
      have hbar0 : Z.bar.applyBar fk (Φ y) = 0 := by
        simp only [VField.applyBar_def, dzbar_of_differentiableAt_complex hΨ_at, mul_zero,
          Finset.sum_const_zero]
      have hhol : Z.hol.apply fk (Φ y) = fderiv ℂ Ψ (Φ y) (Z.hol (Φ y)) k := by
        rw [VField.apply_eq_dzDir,
          fderiv_complex_coord (hΨ.differentiableAt (hU.mem_nhds (hMaps hy)))]
      calc Z.apply fk (Φ y) = Z.hol.apply fk (Φ y) + Z.bar.applyBar fk (Φ y) := rfl
        _ = fderiv ℂ Ψ (Φ y) (Z.hol (Φ y)) k := by rw [hbar0, add_zero, hhol]
        _ = ((CVField.pullback Φ Z).hol.coeff k) y := by
          simp only [CVField.pullback, VField.coeff_apply]
          rw [VField.pullback_eq_of_inv hV hU hΦ hΨ hMaps hLeft hRight Z.hol hy]
    have hB_fk_eq : (B.apply fk ∘ Φ) =ᶠ[nhds w] (CVField.pullback Φ B).hol.coeff k := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact hZ_fk B hy
    have hA_fk_eq : (A.apply fk ∘ Φ) =ᶠ[nhds w] (CVField.pullback Φ A).hol.coeff k := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact hZ_fk A hy
    have hBfk_smooth : ContDiffOn ℝ ∞ (B.apply fk) U := by
      have hfk_inf : ContDiffOn ℝ ∞ fk U := hfk_hol.contDiffOn_real hU le_rfl
      have hBhol : ∀ j, ContDiffOn ℝ ∞ (B.coeff j) U :=
        (VField.contDiffOn_iff_coeff B.hol U).mp hB.1
      have hBbar : ∀ j, ContDiffOn ℝ ∞ (B.coeffBar j) U := fun j =>
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((VField.contDiffOn_iff_coeff B.bar U).mp hB.2 j)
      exact (ContDiffOn.sum fun j _ => (hBhol j).mul (hfk_inf.dz hU j)).add
        (ContDiffOn.sum fun j _ => (hBbar j).mul (hfk_inf.dzbar hU j))
    have hAfk_smooth : ContDiffOn ℝ ∞ (A.apply fk) U := by
      have hfk_inf : ContDiffOn ℝ ∞ fk U := hfk_hol.contDiffOn_real hU le_rfl
      have hAhol : ∀ j, ContDiffOn ℝ ∞ (A.coeff j) U :=
        (VField.contDiffOn_iff_coeff A.hol U).mp hA.1
      have hAbar : ∀ j, ContDiffOn ℝ ∞ (A.coeffBar j) U := fun j =>
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((VField.contDiffOn_iff_coeff A.bar U).mp hA.2 j)
      exact (ContDiffOn.sum fun j _ => (hAhol j).mul (hfk_inf.dz hU j)).add
        (ContDiffOn.sum fun j _ => (hAbar j).mul (hfk_inf.dzbar hU j))
    have hAB_term : (CVField.pullback Φ A).apply ((CVField.pullback Φ B).hol.coeff k) w =
        A.apply (B.apply fk) (Φ w) := by
      rw [← CVField.apply_congr_of_eventuallyEq _ hB_fk_eq]
      exact CVField.pullback_apply hBi' A hw
        ((hBfk_smooth.contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt (by simp))
    have hBA_term : (CVField.pullback Φ B).apply ((CVField.pullback Φ A).hol.coeff k) w =
        B.apply (A.apply fk) (Φ w) := by
      rw [← CVField.apply_congr_of_eventuallyEq _ hA_fk_eq]
      exact CVField.pullback_apply hBi' B hw
        ((hAfk_smooth.contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt (by simp))
    calc (CVField.pullback Φ (A.bracket B)).hol w k
        = (A.bracket B).apply fk (Φ w) := (hZ_fk (A.bracket B) hw).symm
      _ = A.apply (B.apply fk) (Φ w) - B.apply (A.apply fk) (Φ w) :=
          CVField.bracket_apply_eq hU hA hB (hMaps hw) (hfk_c2 (Φ w) (hMaps hw))
      _ = ((CVField.pullback Φ A).bracket (CVField.pullback Φ B)).hol w k := by
          simp only [CVField.bracket, VField.ofCoeff_apply, hAB_term, hBA_term]
  refine ⟨hol_part hX hY, ?_⟩
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  have h := hol_part hXc hYc
  rw [← CVField.conjugate_bracket, CVField.pullback_conjugate, CVField.pullback_conjugate Φ X,
    CVField.pullback_conjugate Φ Y, ← CVField.conjugate_bracket] at h
  exact h

/-- Global equality `Φ^* [X, Y] = [Φ^* X, Φ^* Y]` for a global biholomorphism of `ℂⁿ`. -/
theorem CVField.pullback_bracket_univ {n : ℕ} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ Set.univ Set.univ) {X Y : CVField n}
    (hX : X.SmoothOn Set.univ) (hY : Y.SmoothOn Set.univ) :
    CVField.pullback Φ (X.bracket Y) = (CVField.pullback Φ X).bracket (CVField.pullback Φ Y) := by
  apply CVField.ext
  · funext w; exact (CVField.pullback_bracket hBi hX hY (Set.mem_univ w)).1
  · funext w; exact (CVField.pullback_bracket hBi hX hY (Set.mem_univ w)).2

/-- Naturality of `∂f`: `∂(f ∘ Φ)(Φ^* Z)(w) = ∂f(Z)(Φ w)` under a biholomorphism. -/
theorem CVField.pullback_d {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) (Z : CVField n) {f : Cn n → ℂ}
    {w : Cn n} (hw : w ∈ V) (hf : DifferentiableAt ℝ f (Φ w)) :
    CVField.d (f ∘ Φ) (CVField.pullback Φ Z) w = CVField.d f Z (Φ w) := by
  have hΦw : DifferentiableAt ℂ Φ w :=
    hBi.differentiableOn.differentiableAt (hBi.isOpen_source.mem_nhds hw)
  simp only [CVField.d, CVField.pullback, VField.pullback, dAt_comp_holomorphic hf hΦw,
    apply_clmInv (hBi.bijective_fderiv hw)]

/-- Naturality of `∂∂̄f`: `∂∂̄(f ∘ Φ)(Φ^* X, Φ^* Y)(w) = ∂∂̄f(X, Y)(Φ w)` under a biholomorphism. -/
theorem CVField.pullback_ddbar {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) (X Y : CVField n) {f : Cn n → ℂ}
    {w : Cn n} (hw : w ∈ V) (hf : ContDiffAt ℝ 2 f (Φ w)) :
    CVField.ddbar (f ∘ Φ) (CVField.pullback Φ X) (CVField.pullback Φ Y) w =
      CVField.ddbar f X Y (Φ w) := by
  simp only [CVField.ddbar, CVField.pullback, VField.pullback,
    leviAt_comp_holomorphic hBi.isOpen_source hBi.differentiableOn hw hf,
    apply_clmInv (hBi.bijective_fderiv hw)]

/-- Contravariant functoriality `(Φ₁ ∘ Φ₂)^* L = Φ₂^* (Φ₁^* L)` on `W`. -/
theorem VField.pullback_comp {n : ℕ} {W V U : Set (Cn n)} {Φ₁ Φ₂ : Cn n → Cn n}
    (h₁ : IsBiholomorphOn Φ₁ V U) (h₂ : IsBiholomorphOn Φ₂ W V)
    (L : VField n) {w : Cn n} (hw : w ∈ W) :
    VField.pullback (Φ₁ ∘ Φ₂) L w = VField.pullback Φ₂ (VField.pullback Φ₁ L) w := by
  obtain ⟨hV, hU, hΦ₁, hM₁, Ψ₁, hΨ₁, hMΨ₁, hL₁, hR₁⟩ := h₁
  obtain ⟨hW, _, hΦ₂, hM₂, Ψ₂, hΨ₂, hMΨ₂, hL₂, hR₂⟩ := h₂
  have hLcomp : ∀ y ∈ W, (Ψ₂ ∘ Ψ₁) ((Φ₁ ∘ Φ₂) y) = y := fun y hy => by
    simp only [Function.comp_apply, hL₁ (Φ₂ y) (hM₂ hy), hL₂ y hy]
  have hRcomp : ∀ z ∈ U, (Φ₁ ∘ Φ₂) ((Ψ₂ ∘ Ψ₁) z) = z := fun z hz => by
    simp only [Function.comp_apply, hR₂ (Ψ₁ z) (hMΨ₁ hz), hR₁ z hz]
  rw [VField.pullback_eq_of_inv hW hU (hΦ₁.comp hΦ₂ hM₂) (hΨ₂.comp hΨ₁ hMΨ₁)
      (hM₁.comp hM₂) hLcomp hRcomp L hw,
    VField.pullback_eq_of_inv hW hV hΦ₂ hΨ₂ hM₂ hL₂ hR₂ _ hw,
    VField.pullback_eq_of_inv hV hU hΦ₁ hΨ₁ hM₁ hL₁ hR₁ L (hM₂ hw)]
  have hΨ₁d : DifferentiableAt ℂ Ψ₁ (Φ₁ (Φ₂ w)) :=
    hΨ₁.differentiableAt (hU.mem_nhds (hM₁ (hM₂ hw)))
  have hΨ₂d : DifferentiableAt ℂ Ψ₂ (Ψ₁ (Φ₁ (Φ₂ w))) := by
    rw [hL₁ (Φ₂ w) (hM₂ hw)]
    exact hΨ₂.differentiableAt (hV.mem_nhds (hM₂ hw))
  simp only [Function.comp_apply] at *
  rw [fderiv_comp (Φ₁ (Φ₂ w)) hΨ₂d hΨ₁d, ContinuousLinearMap.comp_apply,
    hL₁ (Φ₂ w) (hM₂ hw)]

theorem CVField.pullback_comp {n : ℕ} {W V U : Set (Cn n)} {Φ₁ Φ₂ : Cn n → Cn n}
    (h₁ : IsBiholomorphOn Φ₁ V U) (h₂ : IsBiholomorphOn Φ₂ W V)
    (X : CVField n) {w : Cn n} (hw : w ∈ W) :
    (CVField.pullback (Φ₁ ∘ Φ₂) X).hol w = (CVField.pullback Φ₂ (CVField.pullback Φ₁ X)).hol w ∧
    (CVField.pullback (Φ₁ ∘ Φ₂) X).bar w = (CVField.pullback Φ₂ (CVField.pullback Φ₁ X)).bar w :=
  ⟨VField.pullback_comp h₁ h₂ X.hol hw, VField.pullback_comp h₁ h₂ X.bar hw⟩

theorem VField.pullback_inv_cancel {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ Ψ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMapsΦ : Set.MapsTo Φ V U) (hMapsΨ : Set.MapsTo Ψ U V)
    (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    (M : VField n) {w : Cn n} (hw : w ∈ V) :
    VField.pullback Φ (VField.pullback Ψ M) w = M w := by
  have hBiΦ : IsBiholomorphOn Φ V U := ⟨hV, hU, hΦ, hMapsΦ, Ψ, hΨ, hMapsΨ, hLeft, hRight⟩
  have hBiΨ : IsBiholomorphOn Ψ U V := ⟨hU, hV, hΨ, hMapsΨ, Φ, hΦ, hMapsΦ, hRight, hLeft⟩
  rw [← VField.pullback_comp hBiΨ hBiΦ M hw]
  unfold VField.pullback
  have hev : (Ψ ∘ Φ) =ᶠ[nhds w] id := by
    filter_upwards [hV.mem_nhds hw] with y hy
    exact hLeft y hy
  have hfd : fderiv ℂ (Ψ ∘ Φ) w = ContinuousLinearMap.id ℂ (Cn n) :=
    (((ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hid_inv : clmInv (ContinuousLinearMap.id ℂ (Cn n)) = ContinuousLinearMap.id ℂ (Cn n) :=
    (clmInv_eq_of_comp_eq_id rfl rfl).2
  simp only [Function.comp_apply, hLeft w hw, hfd, hid_inv, ContinuousLinearMap.id_apply]

theorem CVField.pullback_inv_cancel {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ Ψ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ U)
    (hMapsΦ : Set.MapsTo Φ V U) (hMapsΨ : Set.MapsTo Ψ U V)
    (hLeft : ∀ w ∈ V, Ψ (Φ w) = w) (hRight : ∀ z ∈ U, Φ (Ψ z) = z)
    (X : CVField n) {w : Cn n} (hw : w ∈ V) :
    (CVField.pullback Φ (CVField.pullback Ψ X)).hol w = X.hol w ∧
    (CVField.pullback Φ (CVField.pullback Ψ X)).bar w = X.bar w :=
  ⟨VField.pullback_inv_cancel hV hU hΦ hΨ hMapsΦ hMapsΨ hLeft hRight X.hol hw,
   VField.pullback_inv_cancel hV hU hΦ hΨ hMapsΦ hMapsΨ hLeft hRight X.bar hw⟩

theorem CVField.SmoothOn.apply_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {Z : CVField n} (hZ : Z.SmoothOn U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Z.apply f) U := by
  have hZhol : ∀ j, ContDiffOn ℝ ∞ (Z.coeff j) U := (VField.contDiffOn_iff_coeff Z.hol U).mp hZ.1
  have hZbar : ∀ j, ContDiffOn ℝ ∞ (Z.coeffBar j) U := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
      ((VField.contDiffOn_iff_coeff Z.bar U).mp hZ.2 j)
  exact (ContDiffOn.sum fun j _ => (hZhol j).mul (hf.dz hU j)).add
    (ContDiffOn.sum fun j _ => (hZbar j).mul (hf.dzbar hU j))

theorem CVField.applyList_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {Ls : List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (CVField.applyList Ls f) U := by
  induction Ls with
  | nil => exact hf
  | cons L Ls ih =>
    simp only [CVField.applyList_cons]
    exact (hLs L List.mem_cons_self).apply_contDiffOn hU
      (ih fun M hM => hLs M (List.mem_cons_of_mem L hM))

/-- Naturality of iterated list application under a biholomorphism:
`((Φ^* L¹) ⋯ (Φ^* Lᵐ) (f ∘ Φ))(w) = (L¹ ⋯ Lᵐ f)(Φ w)` for `w ∈ V`. -/
theorem CVField.applyList_pullback {n : ℕ} {V U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ V U) {Ls : List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) {w : Cn n} (hw : w ∈ V) :
    CVField.applyList (Ls.map (CVField.pullback Φ)) (f ∘ Φ) w =
      CVField.applyList Ls f (Φ w) := by
  induction Ls generalizing w with
  | nil => rfl
  | cons L Ls ih =>
    simp only [List.map_cons, CVField.applyList_cons]
    have hev : CVField.applyList (Ls.map (CVField.pullback Φ)) (f ∘ Φ) =ᶠ[nhds w]
        (CVField.applyList Ls f ∘ Φ) := by
      filter_upwards [hBi.isOpen_source.mem_nhds hw] with y hy
      exact ih (fun M hM => hLs M (List.mem_cons_of_mem L hM)) hy
    rw [CVField.apply_congr_of_eventuallyEq _ hev]
    have htail_smooth : ContDiffOn ℝ ∞ (CVField.applyList Ls f) U :=
      CVField.applyList_contDiffOn hBi.isOpen_target
        (fun M hM => hLs M (List.mem_cons_of_mem L hM)) hf
    exact CVField.pullback_apply hBi L hw
      ((htail_smooth.contDiffAt (hBi.isOpen_target.mem_nhds (hBi.mapsTo hw))).differentiableAt
        (by simp))

end BiholomorphismPullback

end Catlin

import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Calculus.Taylor

/-!
# Catlin.Standard.Holomorphic.CauchyEstimates

General one-variable and several-variable Cauchy estimates, operator-norm and second-derivative
Lipschitz bounds, and homogeneous Taylor series expansions for holomorphic maps on discs,
polydiscs, and Euclidean balls.

This module serves as the shared complex-analytic engine for the overlapping textbook leaves
`found:cauchy-estimates` (`Catlin/Cited/CauchyEstimates.lean`) and `found:cauchy-estimate`
(`Catlin/Cited/CauchyEstimate.lean`).

## Main declarations

* **One-variable Cauchy estimates & Taylor series (Banach-space valued):**
  - `norm_iteratedDeriv_le_of_ball_div`, `norm_iteratedDeriv_le_of_ball_zpow`,
    `norm_iteratedDeriv_le_of_ball_rpow`: `‖f^{(j)}(c)‖ ≤ j! A R^{-j}` on `Metric.ball c R`.
  - `norm_deriv_le_of_ball`, `norm_iteratedDeriv_two_le_of_ball`: `j = 1, 2` specializations.
  - `iteratedDeriv_eq_zero_of_norm_le_pow` and `norm_iteratedDeriv_le_of_norm_le_pow`: vanishing
    of `f^{(j)}(c)` for `j < e` and sharp bound `‖f^{(e)}(c)‖ ≤ e! M` under `‖f ζ‖ ≤ M ‖ζ - c‖^e`.
  - `hasSum_taylor_of_ball` and `coeff_eq_iteratedDeriv_of_hasSum_nhds`: Cauchy Taylor series
    convergence on `Metric.ball c R` and uniqueness of power-series coefficients in any complex
    Banach space.
* **Operator-norm & `fderiv` Lipschitz Cauchy estimates:**
  - `norm_fderiv_le_of_ball`: `‖fderiv ℂ g x‖ ≤ A / (R - dist x x₀)` between arbitrary complex
    normed / Banach spaces.
  - `norm_fderiv_fderiv_le_of_fderiv_le_on_ball`, `norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball`,
    `norm_fderiv_sub_fderiv_center_le_of_fderiv_le_on_ball`,
    `norm_fderiv_sub_fderiv_le_of_norm_le_on_ball`: second-derivative and `fderiv ℂ` mean-value
    Lipschitz bounds on concentric balls in `Cn q`.
* **Multivariable Wirtinger Cauchy estimates on polydiscs and balls:**
  - `openPolydisc` and `holoMultiDeriv` (`@[reducible]` vector-valued `∂^α g`).
  - `norm_wirt_le_of_openPolydisc`, `norm_holoMultiDeriv_le_of_openPolydisc`: sharp polydisc
    Cauchy bounds `‖∂^α g(x)‖ ≤ α! A / ∏_k ρ_k^{α_k}` (proved without `√n` loss via unit-vector
    Hermitian duality).
  - `norm_holoMultiDeriv_le_of_ball`, `norm_wirt_le_of_ball`: Euclidean ball Cauchy bounds
    `‖∂^α g(x)‖ ≤ α! A (√q)^{|α|} (R - dist x x₀)^{-|α|}`.
* **Homogeneous polynomial expansion & Cauchy bounds:**
  - `holoHomogPoly`, `holoHomogMap`, and bridges to `wirtTaylorPoly`
    (`isHolomorphic_wirtTaylorPoly`, `wirtTaylorPoly_eq_sum_holoHomogPoly`,
    `toFn_wirtTaylorPoly_eq_sum_holoHomogMap`).
  - `holoHomogMap_eq_iteratedDeriv`, `hasSum_holoHomogMap_of_ball`,
    `hasSum_holoHomogMap_sub_of_ball`, `hasSum_holoHomogMap_tail_of_ball`.
  - `norm_holoHomogMap_le_of_ball`, `eq_holoHomogMap_of_hasSum_homog`,
    `norm_homog_le_of_hasSum_of_ball`, and Taylor truncation remainder bound
    `norm_sub_wirtTaylorPoly_le_of_ball`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology NNReal ENNReal
open Catlin.Standard.Calculus

namespace Catlin

/-! ### 1. One-variable Cauchy estimates and Taylor series in complex Banach spaces -/

section OneVariable

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- One-variable Cauchy estimate on an open disc `Metric.ball c R ⊆ ℂ` (`0 < R`) for a map into a
complex Banach space `F`: if `f` is holomorphic on `Metric.ball c R` and `‖f ζ‖ ≤ A` there, then
`‖iteratedDeriv j f c‖ ≤ j! * A / R ^ j` for every `j : ℕ`. -/
theorem norm_iteratedDeriv_le_of_ball_div {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A / R ^ j := by
  have h_circle : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A / r ^ j := by
    intro r hr
    have hsub : closure (Metric.ball c r) ⊆ Metric.ball c R :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
    have hd : DiffContOnCl ℂ f (Metric.ball c r) := (hf.mono hsub).diffContOnCl
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr.1 hd fun z hz => ?_
    exact hA z ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)) hz)
  have hmem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hR)) self_mem_nhdsWithin
  have hcont : ContinuousAt (fun r : ℝ => (j.factorial : ℝ) * A / r ^ j) R :=
    continuousAt_const.div (continuousAt_id.pow j) (pow_ne_zero j hR.ne')
  have htend : Filter.Tendsto (fun r : ℝ => (j.factorial : ℝ) * A / r ^ j)
      (𝓝[<] R) (𝓝 ((j.factorial : ℝ) * A / R ^ j)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem hmem h_circle)

/-- `zpow` form `j! * A * R ^ (-j)` of `norm_iteratedDeriv_le_of_ball_div`. -/
theorem norm_iteratedDeriv_le_of_ball_zpow {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact norm_iteratedDeriv_le_of_ball_div hR hf hA j

/-- `rpow` form `j! * A * R ^ (-(j : ℝ))` of `norm_iteratedDeriv_le_of_ball_div`. -/
theorem norm_iteratedDeriv_le_of_ball_rpow {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℝ)) := by
  rw [Real.rpow_neg hR.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact norm_iteratedDeriv_le_of_ball_div hR hf hA j

/-- First-derivative Cauchy estimate `‖deriv f c‖ ≤ A / R` on `Metric.ball c R`. -/
theorem norm_deriv_le_of_ball {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) :
    ‖deriv f c‖ ≤ A / R := by
  simpa [iteratedDeriv_one] using norm_iteratedDeriv_le_of_ball_div hR hf hA 1

/-- Second-derivative Cauchy estimate `‖iteratedDeriv 2 f c‖ ≤ 2 * A / R ^ 2` on `Metric.ball c R`. -/
theorem norm_iteratedDeriv_two_le_of_ball {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) :
    ‖iteratedDeriv 2 f c‖ ≤ 2 * A / R ^ 2 := by
  simpa [Nat.factorial] using norm_iteratedDeriv_le_of_ball_div hR hf hA 2

/-- If `f` is holomorphic on `Metric.ball c R` (`0 < R`) and satisfies `‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e`
there, then `iteratedDeriv j f c = 0` for all `j < e` (used e.g. in `c87:aux:W6-sheets` Step 8). -/
theorem iteratedDeriv_eq_zero_of_norm_le_pow {c : ℂ} {R M : ℝ} {e : ℕ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e)
    {j : ℕ} (hj : j < e) :
    iteratedDeriv j f c = 0 := by
  have hM_nn : 0 ≤ M := by
    have hz : c + ((R / 2 : ℝ) : ℂ) ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hR).le]
      linarith
    have hb := hM (c + ((R / 2 : ℝ) : ℂ)) hz
    have hnorm : ‖(c + ((R / 2 : ℝ) : ℂ)) - c‖ = R / 2 := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le]
    rw [hnorm] at hb
    have hpos : 0 < (R / 2) ^ e := pow_pos (half_pos hR) e
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) hpos
  have h_small : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * M * r ^ (e - j) := by
    intro r hr
    have hsub : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball hr.2.le
    have hAr : ∀ ζ ∈ Metric.ball c r, ‖f ζ‖ ≤ M * r ^ e := by
      intro ζ hζ
      have hlt : ‖ζ - c‖ ≤ r := by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hζ).le
      exact (hM ζ (hsub hζ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlt e) hM_nn)
    have h1 := norm_iteratedDeriv_le_of_ball_div hr.1 (hf.mono hsub) hAr j
    have hrpow : r ^ e / r ^ j = r ^ (e - j) := by
      rw [← pow_sub_mul_pow r hj.le, mul_div_cancel_right₀ _ (pow_ne_zero j hr.1.ne')]
    calc ‖iteratedDeriv j f c‖
        ≤ (j.factorial : ℝ) * (M * r ^ e) / r ^ j := h1
      _ = (j.factorial : ℝ) * M * (r ^ e / r ^ j) := by ring
      _ = (j.factorial : ℝ) * M * r ^ (e - j) := by rw [hrpow]
  have hmem : Set.Ioo (0 : ℝ) R ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR))
  have hpos_exp : e - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
  have hcont : ContinuousAt (fun r : ℝ => (j.factorial : ℝ) * M * r ^ (e - j)) 0 :=
    continuousAt_const.mul (continuousAt_id.pow (e - j))
  have htend : Filter.Tendsto (fun r : ℝ => (j.factorial : ℝ) * M * r ^ (e - j))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow hpos_exp] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle0 : ‖iteratedDeriv j f c‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_of_mem hmem h_small)
  exact norm_le_zero_iff.mp hle0

/-- Sharp bound `‖iteratedDeriv e f c‖ ≤ e! * M` when `‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e` on
`Metric.ball c R` (`0 < R`). -/
theorem norm_iteratedDeriv_le_of_norm_le_pow {c : ℂ} {R M : ℝ} {e : ℕ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e) :
    ‖iteratedDeriv e f c‖ ≤ (e.factorial : ℝ) * M := by
  have hM_nn : 0 ≤ M := by
    have hz : c + ((R / 2 : ℝ) : ℂ) ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hR).le]
      linarith
    have hb := hM (c + ((R / 2 : ℝ) : ℂ)) hz
    have hnorm : ‖(c + ((R / 2 : ℝ) : ℂ)) - c‖ = R / 2 := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le]
    rw [hnorm] at hb
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (pow_pos (half_pos hR) e)
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hsub : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball (half_lt_self hR).le
  have hAr : ∀ ζ ∈ Metric.ball c r, ‖f ζ‖ ≤ M * r ^ e := by
    intro ζ hζ
    have hlt : ‖ζ - c‖ ≤ r := by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hζ).le
    exact (hM ζ (hsub hζ)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlt e) hM_nn)
  have h1 := norm_iteratedDeriv_le_of_ball_div hr (hf.mono hsub) hAr e
  have hcancel : (e.factorial : ℝ) * (M * r ^ e) / r ^ e = (e.factorial : ℝ) * M := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero e hr.ne')]
  exact h1.trans_eq hcancel

/-- Cauchy Taylor series expansion on an open disc `Metric.ball c R ⊆ ℂ`: for every
`w ∈ Metric.ball (0 : ℂ) R`, `∑_{j ≥ 0} w^j • (j!⁻¹ • f^{(j)}(c)) = f(c + w)`. -/
theorem hasSum_taylor_of_ball {c : ℂ} {R : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun j : ℕ => w ^ j • ((j.factorial : ℂ)⁻¹ • iteratedDeriv j f c)) (f (c + w)) := by
  have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
  set r : ℝ := (‖w‖ + R) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg w]
  have hw_r : ‖w‖ < r := by dsimp only [r]; linarith
  have hr_R : r < R := by dsimp only [r]; linarith
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hr_nn_pos : (0 : ℝ≥0) < r_nn := hr_pos
  have hsub : Metric.closedBall c r_nn ⊆ Metric.ball c R :=
    Metric.closedBall_subset_ball hr_R
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f c r_nn) c r_nn :=
    (hf.mono hsub).hasFPowerSeriesOnBall hr_nn_pos
  have hcoeff : ∀ j : ℕ,
      (cauchyPowerSeries f c r_nn).coeff j =
        (j.factorial : ℂ)⁻¹ • iteratedDeriv j f c := by
    intro j
    have hfact := hp.factorial_smul (1 : ℂ) j
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfact
    have h1 : (cauchyPowerSeries f c r_nn) j (fun _ => (1 : ℂ)) =
        (cauchyPowerSeries f c r_nn).coeff j := by
      simp
    rw [h1, ← Nat.cast_smul_eq_nsmul ℂ] at hfact
    have hne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [← hfact, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hw_eball : w ∈ Metric.eball (0 : ℂ) r_nn := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    exact hw_r
  have hsum := hp.hasSum hw_eball
  refine hsum.congr_fun fun j => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoeff j]

/-- Uniqueness of power-series coefficients in any complex Banach space: if
`∑_{j ≥ 0} w^j • a_j = f(c + w)` for `w` near `0 ∈ ℂ`, then `a_j = (j!)⁻¹ • f^{(j)}(c)`. -/
theorem coeff_eq_iteratedDeriv_of_hasSum_nhds {c : ℂ} {f : ℂ → F} {a : ℕ → F}
    (hsum : ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun j : ℕ => w ^ j • a j) (f (c + w))) (j : ℕ) :
    a j = (j.factorial : ℂ)⁻¹ • iteratedDeriv j f c := by
  let p : FormalMultilinearSeries ℂ ℂ F :=
    fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (a k)
  have hp_coeff : ∀ k : ℕ, p.coeff k = a k := by
    intro k
    simp [p, FormalMultilinearSeries.coeff]
  have hp_at : HasFPowerSeriesAt f p c := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hsum] with w hw
    simpa only [hp_coeff] using hw
  obtain ⟨r, hpr⟩ := hp_at
  have hfact := hpr.factorial_smul (1 : ℂ) j
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfact
  have h1 : p j (fun _ => (1 : ℂ)) = a j := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul, hp_coeff]
  rw [h1, ← Nat.cast_smul_eq_nsmul ℂ] at hfact
  have hne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [← hfact, smul_smul, inv_mul_cancel₀ hne, one_smul]

end OneVariable

/-! ### 2. Banach-space directional and operator-norm Cauchy estimates -/

section OperatorNorm

/-- Operator-norm Cauchy estimate between arbitrary complex normed / Banach spaces: if
`g : E → F` is holomorphic on `Metric.ball x₀ R` with `‖g y‖ ≤ A` there, then
`‖fderiv ℂ g x‖ ≤ A / (R - dist x x₀)` for every `x ∈ Metric.ball x₀ R`. -/
theorem norm_fderiv_le_of_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x₀ : E} {R A : ℝ} {g : E → F}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hA : ∀ y ∈ Metric.ball x₀ R, ‖g y‖ ≤ A)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ‖fderiv ℂ g x‖ ≤ A / (R - dist x x₀) := by
  set r : ℝ := R - dist x x₀
  have hr : 0 < r := sub_pos.mpr (Metric.mem_ball.mp hx)
  have hA_nn : 0 ≤ A := (norm_nonneg (g x)).trans (hA x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hA_nn hr.le) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = (‖v‖ : ℂ) • u := by
      have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      simp [u, smul_smul, mul_inv_cancel₀ hne]
    let ψ : ℂ → F := fun t => g (x + t • u)
    have hmaps : Set.MapsTo (fun t : ℂ => x + t • u) (Metric.ball (0 : ℂ) r) (Metric.ball x₀ R) := by
      intro t ht
      have ht_lt : ‖t‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      calc ‖(x - x₀) + t • u‖
          ≤ ‖x - x₀‖ + ‖t • u‖ := norm_add_le _ _
        _ = dist x x₀ + ‖t‖ * ‖u‖ := by rw [← dist_eq_norm, norm_smul]
        _ = dist x x₀ + ‖t‖ := by rw [hu_norm, mul_one]
        _ < dist x x₀ + r := by linarith
        _ = R := by simp [r]
    have hline_diff : Differentiable ℂ (fun t : ℂ => x + t • u) :=
      (differentiable_const x).add (differentiable_id.smul_const u)
    have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r) :=
      hg.comp hline_diff.differentiableOn hmaps
    have hψ_bound : ∀ t ∈ Metric.ball (0 : ℂ) r, ‖ψ t‖ ≤ A :=
      fun t ht => hA _ (hmaps ht)
    have hgx : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • u) := by
      simpa using (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt
    have hline0 : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
      have h1 : HasDerivAt (fun t : ℂ => t • u) ((1 : ℂ) • u) 0 :=
        (hasDerivAt_id (0 : ℂ)).smul_const u
      simpa using h1.const_add x
    have hψ_deriv : HasDerivAt ψ (fderiv ℂ g x u) 0 :=
      hgx.comp_hasDerivAt (0 : ℂ) hline0
    have hdu : ‖fderiv ℂ g x u‖ ≤ A / r := by
      rw [← hψ_deriv.deriv]
      exact norm_deriv_le_of_ball hr hψ_holo hψ_bound
    calc ‖fderiv ℂ g x v‖
        = ‖fderiv ℂ g x ((‖v‖ : ℂ) • u)‖ := by rw [← hv_eq]
      _ = ‖v‖ * ‖fderiv ℂ g x u‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      _ ≤ ‖v‖ * (A / r) := mul_le_mul_of_nonneg_left hdu hv_pos.le
      _ = A / r * ‖v‖ := mul_comm _ _

/-- Second-derivative operator-norm Cauchy estimate on `Metric.ball x₀ R ⊆ Cn q`: if `g` is
holomorphic and `‖fderiv ℂ g y‖ ≤ M` on `Metric.ball x₀ R`, then
`‖fderiv ℂ (fderiv ℂ g) x‖ ≤ M / (R - dist x x₀)` for every `x ∈ Metric.ball x₀ R`. -/
theorem norm_fderiv_fderiv_le_of_fderiv_le_on_ball {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {x₀ : Cn q} {R M : ℝ} {g : Cn q → G}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hM : ∀ y ∈ Metric.ball x₀ R, ‖fderiv ℂ g y‖ ≤ M)
    {x : Cn q} (hx : x ∈ Metric.ball x₀ R) :
    ‖fderiv ℂ (fun y => fderiv ℂ g y) x‖ ≤ M / (R - dist x x₀) :=
  norm_fderiv_le_of_ball (differentiableOn_fderiv_complex Metric.isOpen_ball hg) hM hx

/-- Lipschitz bound on `fderiv ℂ g` over any concentric sub-ball `Metric.ball x₀ r` (`r < R`) when
`‖fderiv ℂ g‖ ≤ M` on `Metric.ball x₀ R`. -/
theorem norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {x₀ : Cn q} {R r M : ℝ} {g : Cn q → G}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hM : ∀ z ∈ Metric.ball x₀ R, ‖fderiv ℂ g z‖ ≤ M)
    (hrR : r < R)
    {x y : Cn q} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    ‖fderiv ℂ g x - fderiv ℂ g y‖ ≤ (M / (R - r)) * ‖x - y‖ := by
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le
  have hdg : DifferentiableOn ℂ (fun z => fderiv ℂ g z) (Metric.ball x₀ R) :=
    differentiableOn_fderiv_complex Metric.isOpen_ball hg
  have hdiffR : DifferentiableOn ℝ (fun z => fderiv ℂ g z) (Metric.ball x₀ r) := fun z hz =>
    ((hdg.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))).restrictScalars ℝ).differentiableWithinAt
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x (hsub hx))
  have hboundR : ∀ z ∈ Metric.ball x₀ r,
      ‖fderivWithin ℝ (fun w => fderiv ℂ g w) (Metric.ball x₀ r) z‖ ≤ M / (R - r) := by
    intro z hz
    have hdz : DifferentiableAt ℂ (fun w => fderiv ℂ g w) z :=
      hdg.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    have hr_fderiv : fderiv ℝ (fun w => fderiv ℂ g w) z =
        (fderiv ℂ (fun w => fderiv ℂ g w) z).restrictScalars ℝ :=
      (hdz.hasFDerivAt.restrictScalars ℝ).fderiv
    have hle_op : ‖fderiv ℝ (fun w => fderiv ℂ g w) z‖ ≤
        ‖fderiv ℂ (fun w => fderiv ℂ g w) z‖ := by
      rw [hr_fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (fderiv ℂ (fun w => fderiv ℂ g w) z)) fun v => ?_
      exact (fderiv ℂ (fun w => fderiv ℂ g w) z).le_opNorm v
    have hdist : R - r ≤ R - dist z x₀ := sub_le_sub_left (Metric.mem_ball.mp hz).le R
    calc ‖fderiv ℝ (fun w => fderiv ℂ g w) z‖
        ≤ ‖fderiv ℂ (fun w => fderiv ℂ g w) z‖ := hle_op
      _ ≤ M / (R - dist z x₀) := norm_fderiv_fderiv_le_of_fderiv_le_on_ball hg hM (hsub hz)
      _ ≤ M / (R - r) := div_le_div_of_nonneg_left hM_nn (sub_pos.mpr hrR) hdist
  exact Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiffR hboundR
    (convex_ball x₀ r) hy hx

/-- Pointwise bound `‖fderiv ℂ g x - fderiv ℂ g x₀‖ ≤ (M / (R - dist x x₀)) * ‖x - x₀‖` for any
`x ∈ Metric.ball x₀ R` when `‖fderiv ℂ g‖ ≤ M` on `Metric.ball x₀ R`. -/
theorem norm_fderiv_sub_fderiv_center_le_of_fderiv_le_on_ball {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {x₀ : Cn q} {R M : ℝ} {g : Cn q → G}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hM : ∀ z ∈ Metric.ball x₀ R, ‖fderiv ℂ g z‖ ≤ M)
    {x : Cn q} (hx : x ∈ Metric.ball x₀ R) :
    ‖fderiv ℂ g x - fderiv ℂ g x₀‖ ≤ (M / (R - dist x x₀)) * ‖x - x₀‖ := by
  have hx_lt : dist x x₀ < R := Metric.mem_ball.mp hx
  have h_eps : ∀ r ∈ Set.Ioo (dist x x₀) R,
      ‖fderiv ℂ g x - fderiv ℂ g x₀‖ ≤ (M / (R - r)) * ‖x - x₀‖ := by
    intro r hr
    have hr_pos : 0 < r := (dist_nonneg).trans_lt hr.1
    simpa using norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball hg hM hr.2
      (Metric.mem_ball.mpr hr.1) (Metric.mem_ball_self hr_pos)
  have hmem : Set.Ioo (dist x x₀) R ∈ 𝓝[>] (dist x x₀) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt))
  have hcont : ContinuousAt (fun r : ℝ => (M / (R - r)) * ‖x - x₀‖) (dist x x₀) :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr hx_lt.ne')).mul continuousAt_const
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem hmem h_eps)

/-- Lipschitz bound on `fderiv ℂ g` over `Metric.ball x₀ (R / 2)` from a `sup` bound `‖g‖ ≤ A` on
`Metric.ball x₀ R` (`0 < R`): `‖fderiv ℂ g x - fderiv ℂ g y‖ ≤ (16 * A / R ^ 2) * ‖x - y‖`. -/
theorem norm_fderiv_sub_fderiv_le_of_norm_le_on_ball {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {x₀ : Cn q} {R A : ℝ} {g : Cn q → G}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hA : ∀ z ∈ Metric.ball x₀ R, ‖g z‖ ≤ A)
    {x y : Cn q} (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∈ Metric.ball x₀ (R / 2)) :
    ‖fderiv ℂ g x - fderiv ℂ g y‖ ≤ (16 * A / R ^ 2) * ‖x - y‖ := by
  set r₁ : ℝ := 3 * R / 4
  have hr₁_lt : r₁ < R := by dsimp only [r₁]; linarith
  have hr₂_lt : R / 2 < r₁ := by dsimp only [r₁]; linarith
  have hA_nn : 0 ≤ A := (norm_nonneg _).trans (hA x₀ (Metric.mem_ball_self hR))
  have hdg_le : ∀ z ∈ Metric.ball x₀ r₁, ‖fderiv ℂ g z‖ ≤ 4 * A / R := by
    intro z hz
    have hdist : R / 4 ≤ R - dist z x₀ := by
      have hz' : dist z x₀ < 3 * R / 4 := Metric.mem_ball.mp hz
      linarith
    calc ‖fderiv ℂ g z‖
        ≤ A / (R - dist z x₀) :=
          norm_fderiv_le_of_ball hg hA (Metric.ball_subset_ball hr₁_lt.le hz)
      _ ≤ A / (R / 4) := div_le_div_of_nonneg_left hA_nn (by linarith) hdist
      _ = 4 * A / R := by ring
  have hlip := norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball
    (hg.mono (Metric.ball_subset_ball hr₁_lt.le)) hdg_le hr₂_lt hx hy
  have hconst : (4 * A / R) / (r₁ - R / 2) = 16 * A / R ^ 2 := by
    dsimp only [r₁]
    field_simp [hR.ne']
    ring
  rwa [hconst] at hlip

end OperatorNorm

/-! ### 3. Multivariable Wirtinger Cauchy estimates on polydiscs and Euclidean balls -/

/-- Open polydisc `{y ∈ Cn q | ∀ k, ‖y k - x k‖ < ρ k}` centered at `x ∈ Cn q` with polyradius
`ρ : Fin q → ℝ`. -/
def openPolydisc {q : ℕ} (x : Cn q) (ρ : Fin q → ℝ) : Set (Cn q) :=
  {y : Cn q | ∀ k : Fin q, ‖y k - x k‖ < ρ k}

theorem isOpen_openPolydisc {q : ℕ} (x : Cn q) (ρ : Fin q → ℝ) :
    IsOpen (openPolydisc x ρ) := by
  have heq : openPolydisc x ρ = ⋂ k : Fin q, {y : Cn q | ‖y k - x k‖ < ρ k} := by
    ext y; simp [openPolydisc]
  rw [heq]
  refine isOpen_iInter_of_finite fun k => ?_
  exact isOpen_lt (((EuclideanSpace.proj k : Cn q →L[ℂ] ℂ).continuous.sub continuous_const).norm)
    continuous_const

theorem self_mem_openPolydisc {q : ℕ} (x : Cn q) {ρ : Fin q → ℝ} (hρ : ∀ k : Fin q, 0 < ρ k) :
    x ∈ openPolydisc x ρ :=
  fun k => by simp [hρ k]

/-- Vector-valued holomorphic multi-index Wirtinger derivative
`∂^α g (x) = (D^α g_i (x))_{i : Fin n} ∈ Cn n` of `g : Cn q → Cn n` at `x ∈ Cn q`.
Reducible so `holoMultiDeriv α g x` and `Cn.mk fun i => wirt α 0 (fun y => g y i) x` are
definitionally equal. -/
noncomputable abbrev holoMultiDeriv {q n : ℕ} (α : Fin q → ℕ) (g : Cn q → Cn n) (x : Cn q) :
    Cn n :=
  Cn.mk fun i => wirt α 0 (fun y => g y i) x

section PolydiscAndBall

private theorem dz_eq_dzDir_e {q : ℕ} (k : Fin q) : dz k = dzDir (Cn.e k) := rfl

private noncomputable def coordLine {q : ℕ} (x : Cn q) (j : Fin q) (t : ℂ) : Cn q :=
  x + (t - x j) • Cn.e j

private theorem coordLine_self {q : ℕ} (x : Cn q) (j : Fin q) :
    coordLine x j (x j) = x := by
  simp [coordLine]

private theorem coordLine_apply {q : ℕ} (x : Cn q) (j : Fin q) (t : ℂ) (k : Fin q) :
    (coordLine x j t) k = if k = j then t else x k := by
  simp only [coordLine, PiLp.add_apply, PiLp.smul_apply, Cn.e_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

private theorem differentiable_coordLine {q : ℕ} (x : Cn q) (j : Fin q) :
    Differentiable ℂ (coordLine x j) :=
  (differentiable_const x).add ((differentiable_id.sub_const (x j)).smul_const (Cn.e j))

private theorem hasDerivAt_coordLine {q : ℕ} (x : Cn q) (j : Fin q) (t : ℂ) :
    HasDerivAt (coordLine x j) (Cn.e j) t := by
  have h1 : HasDerivAt (fun s : ℂ => s - x j) 1 t := (hasDerivAt_id t).sub_const (x j)
  have h2 : HasDerivAt (fun s : ℂ => (s - x j) • (Cn.e j : Cn q)) ((1 : ℂ) • Cn.e j) t :=
    h1.smul_const (Cn.e j)
  have h3 := h2.const_add x
  rw [one_smul] at h3
  exact h3

private theorem differentiableOn_iterate_dz {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    (j : Fin q) :
    ∀ (m : ℕ) {h : Cn q → ℂ}, DifferentiableOn ℂ h U → DifferentiableOn ℂ ((dz j)^[m] h) U
  | 0, _, hh => hh
  | m + 1, _, hh => by
      rw [Function.iterate_succ]
      exact differentiableOn_iterate_dz hU j m (hh.dz_holomorphic hU j)

private theorem differentiableOn_foldr_dz {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    (α : Fin q → ℕ) :
    ∀ (l : List (Fin q)) {h : Cn q → ℂ}, DifferentiableOn ℂ h U →
      DifferentiableOn ℂ (l.foldr (fun k g => (dz k)^[α k] g) h) U
  | [], _, hh => hh
  | j :: l', _, hh =>
      differentiableOn_iterate_dz hU j (α j) (differentiableOn_foldr_dz hU α l' hh)

/-- If `h : Cn q → ℂ` is holomorphic on an open set `U`, so is `wirt α 0 h`. -/
theorem differentiableOn_wirt_holomorphic {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {h : Cn q → ℂ} (hh : DifferentiableOn ℂ h U) (α : Fin q → ℕ) :
    DifferentiableOn ℂ (wirt α 0 h) U := by
  have heq : wirt α 0 h = (List.finRange q).foldr (fun k g => (dz k)^[α k] g) h := by
    have hbar : ∀ l : List (Fin q),
        l.foldr (fun k g => (dzbarDir (Cn.e k))^[(0 : Fin q → ℕ) k] g) h = h := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.foldr_cons, ih]; rfl
    simp only [wirt, wirtDir, hbar, dz_eq_dzDir_e]
  rw [heq]
  exact differentiableOn_foldr_dz hU α (List.finRange q) hh

private theorem iteratedDeriv_comp_coordLine {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {D : Set ℂ} (hD : IsOpen D) (x : Cn q) (j : Fin q)
    (hmaps : Set.MapsTo (coordLine x j) D U) :
    ∀ (m : ℕ) {h : Cn q → ℂ}, DifferentiableOn ℂ h U →
      ∀ t ∈ D, iteratedDeriv m (h ∘ coordLine x j) t = ((dz j)^[m] h) (coordLine x j t)
  | 0, _, _, _, _ => rfl
  | m + 1, h, hh, t, ht => by
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hev : deriv (h ∘ coordLine x j) =ᶠ[𝓝 t] ((dz j h) ∘ coordLine x j) := by
        filter_upwards [hD.mem_nhds ht] with s hs
        have hhs : DifferentiableAt ℂ h (coordLine x j s) :=
          hh.differentiableAt (hU.mem_nhds (hmaps hs))
        have hd : HasDerivAt (h ∘ coordLine x j) (fderiv ℂ h (coordLine x j s) (Cn.e j)) s :=
          hhs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coordLine x j s)
        rw [hd.deriv, Function.comp_apply, dz_of_differentiableAt_complex hhs j]
      rw [hev.iteratedDeriv_eq]
      exact iteratedDeriv_comp_coordLine hU hD x j hmaps m (hh.dz_holomorphic hU j) t ht

private def slicePolydisc {q : ℕ} (l : List (Fin q)) (x : Cn q) (ρ : Fin q → ℝ) : Set (Cn q) :=
  {y : Cn q | (∀ k ∈ l, ‖y k - x k‖ < ρ k) ∧ (∀ k ∉ l, y k = x k)}

private theorem norm_foldr_dz_le_of_slicePolydisc {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {h : Cn q → ℂ} (hh : DifferentiableOn ℂ h U) (α : Fin q → ℕ) (ρ : Fin q → ℝ) :
    ∀ (l : List (Fin q)), l.Nodup →
      ∀ (x : Cn q) {B : ℝ},
        (∀ k ∈ l, 0 < ρ k) →
        slicePolydisc l x ρ ⊆ U →
        (∀ y ∈ slicePolydisc l x ρ, ‖h y‖ ≤ B) →
        ‖(l.foldr (fun k g => (dz k)^[α k] g) h) x‖ ≤
          (l.map fun k => ((α k).factorial : ℝ) / (ρ k) ^ (α k)).prod * B
  | [], _, x, B, _, _, hB => by
      have hx : x ∈ slicePolydisc [] x ρ := ⟨by simp, fun _ _ => rfl⟩
      simpa using hB x hx
  | j :: l', hl, x, B, hρ, hsub, hB => by
      rw [List.nodup_cons] at hl
      rcases hl with ⟨hj_not_mem, hl'_nodup⟩
      set G : Cn q → ℂ := l'.foldr (fun k g => (dz k)^[α k] g) h
      have hG_holo : DifferentiableOn ℂ G U := differentiableOn_foldr_dz hU α l' hh
      have hρj : 0 < ρ j := hρ j List.mem_cons_self
      have hρl' : ∀ k ∈ l', 0 < ρ k := fun k hk => hρ k (List.mem_cons_of_mem j hk)
      have hslice_sub : ∀ t ∈ Metric.ball (x j) (ρ j),
          slicePolydisc l' (coordLine x j t) ρ ⊆ slicePolydisc (j :: l') x ρ := by
        intro t ht y ⟨hy_in, hy_out⟩
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hk'
          · rw [hy_out k hj_not_mem]
            simp only [coordLine_apply, ↓reduceIte]
            simpa [Metric.mem_ball, dist_eq_norm] using ht
          · have hkj : k ≠ j := fun h => hj_not_mem (h ▸ hk')
            have hxk : (coordLine x j t) k = x k := by simp [coordLine_apply, hkj]
            simpa [hxk] using hy_in k hk'
        · have hkj : k ≠ j := fun h => hk (h ▸ List.mem_cons_self)
          have hk_out : k ∉ l' := fun h => hk (List.mem_cons_of_mem j h)
          rw [hy_out k hk_out]
          simp [coordLine_apply, hkj]
      have hmaps : Set.MapsTo (coordLine x j) (Metric.ball (x j) (ρ j)) U := by
        intro t ht
        have hself : coordLine x j t ∈ slicePolydisc l' (coordLine x j t) ρ :=
          ⟨fun k hk => by simp [hρl' k hk], fun _ _ => rfl⟩
        exact hsub (hslice_sub t ht hself)
      set P' : ℝ := (l'.map fun k => ((α k).factorial : ℝ) / (ρ k) ^ (α k)).prod
      have hG_bound : ∀ t ∈ Metric.ball (x j) (ρ j), ‖G (coordLine x j t)‖ ≤ P' * B := by
        intro t ht
        exact norm_foldr_dz_le_of_slicePolydisc hU hh α ρ l' hl'_nodup (coordLine x j t)
          hρl' ((hslice_sub t ht).trans hsub) (fun y hy => hB y (hslice_sub t ht hy))
      have h_comp_holo : DifferentiableOn ℂ (G ∘ coordLine x j) (Metric.ball (x j) (ρ j)) :=
        hG_holo.comp (differentiable_coordLine x j).differentiableOn hmaps
      have hxj_mem : x j ∈ Metric.ball (x j) (ρ j) := Metric.mem_ball_self hρj
      have hiter : iteratedDeriv (α j) (G ∘ coordLine x j) (x j) =
          ((dz j)^[α j] G) x := by
        rw [iteratedDeriv_comp_coordLine hU Metric.isOpen_ball x j hmaps (α j) hG_holo (x j) hxj_mem,
          coordLine_self]
      have hcauchy := norm_iteratedDeriv_le_of_ball_div hρj h_comp_holo hG_bound (α j)
      rw [hiter] at hcauchy
      simpa only [List.foldr_cons, List.map_cons, List.prod_cons, G, P',
        mul_div_right_comm, mul_assoc] using hcauchy

/-- Sharp Cauchy estimate on an open polydisc `openPolydisc x ρ` (`∀ k, 0 < ρ k`) for a scalar
holomorphic function `h : Cn q → ℂ`:
`‖wirt α 0 h x‖ ≤ α! * A / ∏ k, (ρ k) ^ (α k)`. -/
theorem norm_wirt_le_of_openPolydisc {q : ℕ} {x : Cn q} {ρ : Fin q → ℝ} {A : ℝ}
    {h : Cn q → ℂ} (hρ : ∀ k : Fin q, 0 < ρ k)
    (hh : DifferentiableOn ℂ h (openPolydisc x ρ))
    (hA : ∀ y ∈ openPolydisc x ρ, ‖h y‖ ≤ A) (α : Fin q → ℕ) :
    ‖wirt α 0 h x‖ ≤ (midxFact α : ℝ) * A / ∏ k : Fin q, (ρ k) ^ (α k) := by
  have hbar : ∀ l : List (Fin q),
      l.foldr (fun k g => (dzbarDir (Cn.e k))^[(0 : Fin q → ℕ) k] g) h = h := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, ih]; rfl
  have hwirt : wirt α 0 h x = ((List.finRange q).foldr (fun k g => (dz k)^[α k] g) h) x := by
    simp only [wirt, wirtDir, hbar, dz_eq_dzDir_e]
  have hslice : slicePolydisc (List.finRange q) x ρ = openPolydisc x ρ := by
    ext y
    simp [slicePolydisc, openPolydisc, List.mem_finRange]
  have h1 := norm_foldr_dz_le_of_slicePolydisc (isOpen_openPolydisc x ρ) hh α ρ
    (List.finRange q) (List.nodup_finRange q) x (fun k _ => hρ k)
    (by rw [hslice]) (by rw [hslice]; exact hA)
  have hprod : ((List.finRange q).map fun k => ((α k).factorial : ℝ) / (ρ k) ^ (α k)).prod =
      (midxFact α : ℝ) / ∏ k : Fin q, (ρ k) ^ (α k) := by
    have hfin : ((List.finRange q).map fun k => ((α k).factorial : ℝ) / (ρ k) ^ (α k)).prod =
        ∏ k : Fin q, (((α k).factorial : ℝ) / (ρ k) ^ (α k)) := by
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1' h2'; simp
    rw [hfin, Finset.prod_div_distrib]
    simp [midxFact]
  rw [hwirt]
  calc ‖((List.finRange q).foldr (fun k g => (dz k)^[α k] g) h) x‖
      ≤ ((List.finRange q).map fun k => ((α k).factorial : ℝ) / (ρ k) ^ (α k)).prod * A := h1
    _ = ((midxFact α : ℝ) / ∏ k : Fin q, (ρ k) ^ (α k)) * A := by rw [hprod]
    _ = (midxFact α : ℝ) * A / ∏ k : Fin q, (ρ k) ^ (α k) := by ring

private theorem iterate_dz_linear_sum {q n : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    (c : Fin n → ℂ) (j : Fin q) :
    ∀ (m : ℕ) {f : Fin n → Cn q → ℂ},
      (∀ i : Fin n, DifferentiableOn ℂ (f i) U) →
      Set.EqOn ((dz j)^[m] (fun y => ∑ i : Fin n, c i * f i y))
        (fun y => ∑ i : Fin n, c i * ((dz j)^[m] (f i)) y) U
  | 0, _, _ => fun _ _ => rfl
  | m + 1, f, hf => by
      intro y hy
      rw [Function.iterate_succ_apply']
      have ih := iterate_dz_linear_sum hU c j m hf
      have hev : (dz j)^[m] (fun z => ∑ i : Fin n, c i * f i z) =ᶠ[𝓝 y]
          (fun z => ∑ i : Fin n, c i * ((dz j)^[m] (f i)) z) :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih hz
      rw [dz_congr_of_eventuallyEq hev j]
      have hdf : ∀ i : Fin n, DifferentiableAt ℝ (fun z => c i * ((dz j)^[m] (f i)) z) y := by
        intro i
        have hholo : DifferentiableOn ℂ ((dz j)^[m] (f i)) U :=
          differentiableOn_iterate_dz hU j m (hf i)
        exact (differentiableAt_const (c i)).mul
          ((hholo.differentiableAt (hU.mem_nhds hy)).restrictScalars ℝ)
      rw [dz_finset_sum Finset.univ (fun i _ => hdf i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi : DifferentiableAt ℝ ((dz j)^[m] (f i)) y :=
        (((differentiableOn_iterate_dz hU j m (hf i)).differentiableAt
          (hU.mem_nhds hy)).restrictScalars ℝ)
      rw [dz, dzDir_const_mul (c i) hdi (Cn.e j), ← dz, Function.iterate_succ_apply']

private theorem wirt_holo_linear_sum {q n : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g U) (c : Fin n → ℂ)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ U) :
    wirt α 0 (fun y => ∑ i : Fin n, c i * g y i) x =
      ∑ i : Fin n, c i * wirt α 0 (fun y => g y i) x := by
  have hcoord : ∀ i : Fin n, DifferentiableOn ℂ (fun y => g y i) U := fun i y hy =>
    (differentiableAt_complex_cn_iff.mp (hg.differentiableAt (hU.mem_nhds hy)) i).differentiableWithinAt
  have hfold : ∀ (l : List (Fin q)),
      Set.EqOn (l.foldr (fun k h => (dz k)^[α k] h) (fun y => ∑ i : Fin n, c i * g y i))
        (fun y => ∑ i : Fin n, c i * (l.foldr (fun k h => (dz k)^[α k] h) (fun z => g z i)) y) U := by
    intro l
    induction l with
    | nil => intro y _; rfl
    | cons j l' ih =>
      intro y hy
      simp only [List.foldr_cons]
      have hiter_eq : ∀ m : ℕ, ∀ z ∈ U,
          ((dz j)^[m] (l'.foldr (fun k h => (dz k)^[α k] h) (fun w => ∑ i : Fin n, c i * g w i))) z =
          ((dz j)^[m] (fun w => ∑ i : Fin n, c i *
            (l'.foldr (fun k h => (dz k)^[α k] h) (fun u => g u i)) w)) z := by
        intro m
        induction m with
        | zero => intro z hz; exact ih hz
        | succ m ihm =>
          intro z hz
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact dz_congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => ihm w hw) j
      rw [hiter_eq (α j) y hy]
      exact iterate_dz_linear_sum hU c j (α j)
        (fun i => differentiableOn_foldr_dz hU α l' (hcoord i)) hy
  have hbar : ∀ (l : List (Fin q)) (F : Cn q → ℂ),
      l.foldr (fun k h => (dzbarDir (Cn.e k))^[(0 : Fin q → ℕ) k] h) F = F := by
    intro l F; induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, ih]; rfl
  simpa only [wirt, wirtDir, hbar, dz_eq_dzDir_e] using hfold (List.finRange q) hx

/-- Sharp vector-valued Cauchy estimate on an open polydisc `openPolydisc x ρ` (`∀ k, 0 < ρ k`)
for a holomorphic map `g : Cn q → Cn n` (with NO `√n` factor loss):
`‖holoMultiDeriv α g x‖ ≤ α! * A / ∏ k, (ρ k) ^ (α k)`. -/
theorem norm_holoMultiDeriv_le_of_openPolydisc {q n : ℕ} {x : Cn q} {ρ : Fin q → ℝ} {A : ℝ}
    {g : Cn q → Cn n} (hρ : ∀ k : Fin q, 0 < ρ k)
    (hg : DifferentiableOn ℂ g (openPolydisc x ρ))
    (hA : ∀ y ∈ openPolydisc x ρ, ‖g y‖ ≤ A) (α : Fin q → ℕ) :
    ‖holoMultiDeriv α g x‖ ≤ (midxFact α : ℝ) * A / ∏ k : Fin q, (ρ k) ^ (α k) := by
  have hx_mem : x ∈ openPolydisc x ρ := self_mem_openPolydisc x hρ
  have hA_nn : 0 ≤ A := (norm_nonneg (g x)).trans (hA x hx_mem)
  have hprod_pos : 0 < ∏ k : Fin q, (ρ k) ^ (α k) :=
    Finset.prod_pos fun k _ => pow_pos (hρ k) (α k)
  set v : Cn n := holoMultiDeriv α g x
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hA_nn) hprod_pos.le
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : Cn n := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    let φ : Cn q → ℂ := fun y => inner ℂ u (g y)
    have hφ_holo : DifferentiableOn ℂ φ (openPolydisc x ρ) :=
      (innerSL ℂ u).differentiable.comp_differentiableOn hg
    have hφ_bound : ∀ y ∈ openPolydisc x ρ, ‖φ y‖ ≤ A := by
      intro y hy
      calc ‖inner ℂ u (g y)‖
          ≤ ‖u‖ * ‖g y‖ := norm_inner_le_norm u (g y)
        _ = ‖g y‖ := by rw [hu_norm, one_mul]
        _ ≤ A := hA y hy
    have hφ_eq : φ = fun y => ∑ i : Fin n, conj (u i) * g y i := by
      funext y
      simp only [φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rfl
    have hwirt_φ : wirt α 0 φ x = (‖v‖ : ℂ) := by
      rw [hφ_eq, wirt_holo_linear_sum (isOpen_openPolydisc x ρ) hg (fun i => conj (u i)) α hx_mem]
      have hinner : (∑ i : Fin n, conj (u i) * v i) = inner ℂ u v := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rfl
      change (∑ i : Fin n, conj (u i) * v i) = (‖v‖ : ℂ)
      rw [hinner]
      simp only [u, inner_smul_left, Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      change (‖v‖ : ℂ)⁻¹ * ((‖v‖ : ℂ) ^ 2) = (‖v‖ : ℂ)
      rw [sq, inv_mul_cancel_left₀ hne]
    have hnorm_v : ‖v‖ = ‖wirt α 0 φ x‖ := by
      rw [hwirt_φ, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
    rw [hnorm_v]
    exact norm_wirt_le_of_openPolydisc hρ hφ_holo hφ_bound α

/-- Multivariable Cauchy estimate on an open Euclidean ball `Metric.ball x₀ R ⊆ Cn q`:
if `g : Cn q → Cn n` is holomorphic on `Metric.ball x₀ R` with `‖g y‖ ≤ A` there, then for every
multi-index `α : Fin q → ℕ` and every `x ∈ Metric.ball x₀ R`,
`‖holoMultiDeriv α g x‖ ≤ α! * A * (√q)^|α| * (R - dist x x₀)^(-|α|)`. -/
theorem norm_holoMultiDeriv_le_of_ball {q n : ℕ} {x₀ : Cn q} {R A : ℝ}
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hA : ∀ y ∈ Metric.ball x₀ R, ‖g y‖ ≤ A)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball x₀ R) :
    ‖holoMultiDeriv α g x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - dist x x₀) ^ (-(midxAbs α : ℤ)) := by
  by_cases hq : q = 0
  · subst hq
    have hα : α = (0 : Fin 0 → ℕ) := Subsingleton.elim α 0
    rw [hα]
    have hmk : holoMultiDeriv (0 : Fin 0 → ℕ) g x = g x := by
      apply Cn.ext
      intro i
      change wirt (0 : Fin 0 → ℕ) 0 (fun y => g y i) x = g x i
      rw [wirt_zero]
    rw [hmk, midxAbs_zero, midxFact_zero]
    simpa using hA x hx
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)
    set d : ℝ := R - dist x x₀
    have hd_pos : 0 < d := sub_pos.mpr (Metric.mem_ball.mp hx)
    set ρ₀ : ℝ := d / Real.sqrt (q : ℝ)
    have hρ₀_pos : 0 < ρ₀ := div_pos hd_pos hsqrt_pos
    have hsub : openPolydisc x (fun _ => ρ₀) ⊆ Metric.ball x₀ R := by
      intro y hy
      have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty :=
        ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
      have hsq_lt : ‖y - x‖ ^ 2 < d ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin q, ‖(y - x) k‖ ^ 2
            < ∑ _k : Fin q, ρ₀ ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty hne_univ fun k _ => ?_
              exact pow_lt_pow_left₀ (hy k) (norm_nonneg _) (by decide)
          _ = (q : ℝ) * (d / Real.sqrt (q : ℝ)) ^ 2 := by simp [ρ₀]
          _ = (q : ℝ) * (d ^ 2 / (Real.sqrt (q : ℝ)) ^ 2) := by rw [div_pow]
          _ = (q : ℝ) * (d ^ 2 / (q : ℝ)) := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
          _ = d ^ 2 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq)
      have hnorm_lt : ‖y - x‖ < d := by
        nlinarith [norm_nonneg (y - x), hd_pos]
      rw [Metric.mem_ball]
      calc dist y x₀
          ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ = ‖y - x‖ + dist x x₀ := by rw [dist_eq_norm]
        _ < d + dist x x₀ := by linarith
        _ = R := by simp [d]
    have hpoly := norm_holoMultiDeriv_le_of_openPolydisc (fun _ => hρ₀_pos)
      (hg.mono hsub) (fun y hy => hA y (hsub hy)) α
    have hprod : (∏ k : Fin q, ρ₀ ^ (α k)) = ρ₀ ^ midxAbs α := by
      have haux : ∀ s : Finset (Fin q), (∏ k ∈ s, ρ₀ ^ (α k)) = ρ₀ ^ (∑ k ∈ s, α k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
      exact haux Finset.univ
    rw [hprod] at hpoly
    have hrewrite : (midxFact α : ℝ) * A / ρ₀ ^ midxAbs α =
        (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
          d ^ (-(midxAbs α : ℤ)) := by
      simp only [ρ₀, div_pow, zpow_neg, zpow_natCast]
      have hd_ne : d ^ midxAbs α ≠ 0 := pow_ne_zero _ hd_pos.ne'
      have hs_ne : (Real.sqrt (q : ℝ)) ^ midxAbs α ≠ 0 := pow_ne_zero _ hsqrt_pos.ne'
      field_simp [hd_ne, hs_ne]
    exact hpoly.trans_eq hrewrite

/-- Scalar version of `norm_holoMultiDeriv_le_of_ball` for `f : Cn q → ℂ`. -/
theorem norm_wirt_le_of_ball {q : ℕ} {x₀ : Cn q} {R A : ℝ}
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball x₀ R))
    (hA : ∀ y ∈ Metric.ball x₀ R, ‖f y‖ ≤ A)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball x₀ R) :
    ‖wirt α 0 f x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - dist x x₀) ^ (-(midxAbs α : ℤ)) := by
  let g : Cn q → Cn 1 := fun y => Cn.mk fun _ => f y
  have hg : DifferentiableOn ℂ g (Metric.ball x₀ R) := fun y hy =>
    (differentiableAt_complex_cn_iff.mpr fun _ =>
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds hy)).differentiableWithinAt
  have hg_norm : ∀ y : Cn q, ‖g y‖ = ‖f y‖ := by
    intro y
    have hsq : ‖g y‖ ^ 2 = ‖f y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [g]
    nlinarith [norm_nonneg (g y), norm_nonneg (f y)]
  have hb := norm_holoMultiDeriv_le_of_ball hg (fun y hy => (hg_norm y).le.trans (hA y hy)) α hx
  have h0 : ‖wirt α 0 f x‖ ≤ ‖holoMultiDeriv α g x‖ :=
    PiLp.norm_apply_le (holoMultiDeriv α g x) ⟨0, Nat.one_pos⟩
  exact h0.trans hb

end PolydiscAndBall

/-! ### 4. Homogeneous polynomial expansion and Cauchy bounds (Clause (c)) -/

/-- Degree-`ℓ` homogeneous holomorphic Taylor polynomial of `f : Cn q → ℂ` at `z₀ ∈ Cn q`. -/
noncomputable def holoHomogPoly {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q := 0) : Poly (Fin q) :=
  ∑ α ∈ midxEq (Fin q) ℓ,
    MvPolynomial.C (wirt α 0 f z₀ / (midxFact α : ℂ)) * Poly.zmono α 0

/-- Degree-`ℓ` homogeneous polynomial map `P_ℓ : Cn q → Cn n` in the Taylor expansion of
`g : Cn q → Cn n` around `z₀ ∈ Cn q` (evaluated at displacement `x`). -/
noncomputable def holoHomogMap {q n : ℕ} (ℓ : ℕ) (g : Cn q → Cn n) (z₀ : Cn q := 0) :
    Cn q → Cn n :=
  fun x => Cn.mk fun i => Poly.toFn (holoHomogPoly ℓ (fun y => g y i) z₀) x

section Homogeneous

theorem toFn_holoHomogPoly {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ x : Cn q) :
    Poly.toFn (holoHomogPoly ℓ f z₀) x =
      ∑ α ∈ midxEq (Fin q) ℓ,
        (wirt α 0 f z₀ / (midxFact α : ℂ)) * ∏ k : Fin q, (x k) ^ (α k) := by
  unfold holoHomogPoly Poly.toFn
  simp only [map_sum, Poly.zeval, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  change Poly.toFn (Poly.zmono α 0) x = ∏ k : Fin q, (x k) ^ (α k)
  rw [toFn_zmono_eq_wirtMonomial]
  simp [wirtMonomial]

theorem zcoeff_holoHomogPoly {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q) (α β : Fin q → ℕ) :
    Poly.zcoeff (holoHomogPoly ℓ f z₀) α β =
      if midxAbs α = ℓ ∧ β = 0 then wirt α 0 f z₀ / (midxFact α : ℂ) else 0 := by
  classical
  unfold holoHomogPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ γ : Fin q → ℕ,
      (MvPolynomial.C (wirt γ 0 f z₀ / (midxFact γ : ℂ)) * Poly.zmono γ 0).coeff
        (Poly.biIdx α β) =
      if γ = α ∧ β = 0 then wirt α 0 f z₀ / (midxFact α : ℂ) else 0 := by
    intro γ
    rw [MvPolynomial.coeff_C_mul]
    have hm := Poly.zcoeff_zmono γ 0 α β
    unfold Poly.zcoeff at hm
    rw [hm]
    by_cases h : γ = α ∧ (0 : Fin q → ℕ) = β
    · rcases h with ⟨rfl, hβ⟩; subst hβ; simp
    · have h' : ¬(γ = α ∧ β = 0) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      simp [h, h']
  simp_rw [hterm]
  by_cases hcond : midxAbs α = ℓ ∧ β = 0
  · rcases hcond with ⟨hα, rfl⟩
    simp only [hα, and_self, ↓reduceIte, and_true]
    rw [Finset.sum_eq_single α (fun γ _ hγα => by simp [hγα])
      (fun hnot => absurd (mem_midxEq.mpr hα) hnot)]
    simp
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hnot : ¬(γ = α ∧ β = 0) := by
      rintro ⟨rfl, rfl⟩
      exact hcond ⟨mem_midxEq.mp hγ, rfl⟩
    simp [hnot]

theorem isHolomorphic_holoHomogPoly {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q) :
    Poly.IsHolomorphic (holoHomogPoly ℓ f z₀) := by
  intro α β hne
  rw [zcoeff_holoHomogPoly] at hne
  split_ifs at hne with h
  · exact h.2
  · exact absurd rfl hne

theorem isHomog_holoHomogPoly {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q) :
    Poly.IsHomog (fun _ : Fin q => (1 : ℝ)) (ℓ : ℝ) (holoHomogPoly ℓ f z₀) := by
  rw [Poly.isHomog_iff]
  intro α β hne
  rw [zcoeff_holoHomogPoly] at hne
  split_ifs at hne with h
  · rcases h with ⟨hα, rfl⟩
    simp only [wt, Pi.zero_apply, Nat.cast_zero, add_zero, mul_one, ← Nat.cast_sum]
    exact congrArg Nat.cast hα
  · exact absurd rfl hne

theorem totalDegree_holoHomogPoly_le {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q) :
    (holoHomogPoly ℓ f z₀).totalDegree ≤ ℓ := by
  unfold holoHomogPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro α hα
  rw [mem_midxEq] at hα
  unfold Poly.zmono
  rw [MvPolynomial.C_mul_monomial, mul_one]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : ((Poly.biIdx α 0).sum fun _ e => e) = midxAbs α := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
    simp [Poly.biIdx_inl, Poly.biIdx_inr, midxAbs]
  exact hsum.le.trans hα.le

theorem toFn_holoHomogPoly_smul {q : ℕ} (ℓ : ℕ) (f : Cn q → ℂ) (z₀ : Cn q) (c : ℂ) (x : Cn q) :
    Poly.toFn (holoHomogPoly ℓ f z₀) (c • x) =
      c ^ ℓ * Poly.toFn (holoHomogPoly ℓ f z₀) x := by
  rw [toFn_holoHomogPoly, toFn_holoHomogPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mem_midxEq] at hα
  have hprod : (∏ k : Fin q, ((c • x) k) ^ (α k)) = c ^ ℓ * ∏ k : Fin q, (x k) ^ (α k) := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    have hcpow : (∏ k : Fin q, c ^ (α k)) = c ^ (∑ k : Fin q, α k) := by
      have haux : ∀ s : Finset (Fin q), (∏ k ∈ s, c ^ (α k)) = c ^ (∑ k ∈ s, α k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
      exact haux Finset.univ
    rw [hcpow, ← hα]; rfl
  rw [hprod]
  ring

theorem holoHomogMap_smul {q n : ℕ} (ℓ : ℕ) (g : Cn q → Cn n) (z₀ : Cn q) (c : ℂ) (x : Cn q) :
    holoHomogMap ℓ g z₀ (c • x) = c ^ ℓ • holoHomogMap ℓ g z₀ x := by
  apply Cn.ext
  intro i
  simp [holoHomogMap, toFn_holoHomogPoly_smul]

@[simp] theorem holoHomogMap_zero_deg {q n : ℕ} (g : Cn q → Cn n) (z₀ x : Cn q) :
    holoHomogMap 0 g z₀ x = g z₀ := by
  apply Cn.ext
  intro i
  simp [holoHomogMap, toFn_holoHomogPoly]

theorem holoHomogMap_eval_zero {q n : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (g : Cn q → Cn n) (z₀ : Cn q) :
    holoHomogMap ℓ g z₀ 0 = 0 := by
  have h := holoHomogMap_smul ℓ g z₀ 0 0
  have h0pow : (0 : ℂ) ^ ℓ = 0 := zero_pow (Nat.pos_iff_ne_zero.mp hℓ)
  simpa [h0pow] using h

/-- For a holomorphic function `f` on an open set `U`, `wirt α β f z₀ = 0` whenever `β ≠ 0`. -/
theorem wirt_eq_zero_of_dzbar_ne_zero {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f U)
    {α β : Fin q → ℕ} (hβ : β ≠ 0) {z₀ : Cn q} (hz₀ : z₀ ∈ U) :
    wirt α β f z₀ = 0 := by
  have hmain : ∀ (m : ℕ) (γ : Fin q → ℕ), midxAbs γ = m → 1 ≤ m →
      ∀ w ∈ U, wirt α γ f w = 0 := by
    intro m
    induction m with
    | zero => intro _ _ hm; omega
    | succ k ih =>
      intro γ hγ _ w hw
      have hex : ∃ j : Fin q, 0 < γ j := by
        by_contra hall
        push Not at hall
        have h0 : midxAbs γ = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
        omega
      rcases hex with ⟨j, hj⟩
      let γ' : Fin q → ℕ := γ - Pi.single j (1 : ℕ)
      have hγ_eq : γ = γ' + Pi.single j (1 : ℕ) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [γ', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [γ', Pi.single_eq_of_ne hij]
      have hγ'_abs : midxAbs γ' = k := by
        have h1 := midxAbs_add_single γ' j
        rw [← hγ_eq, hγ] at h1
        omega
      have hf_cd : ContDiffOn ℝ (midxAbs α + midxAbs γ' + 1 : ℕ) f U :=
        hf.contDiffOn_real hU (by simp)
      rw [hγ_eq, ← dzbar_wirt j hf_cd hU hw]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hγ'0 : γ' = 0 := by
          funext i
          have hle : γ' i ≤ midxAbs γ' :=
            Finset.single_le_sum (fun l _ => Nat.zero_le (γ' l)) (Finset.mem_univ i)
          simp only [Pi.zero_apply]
          omega
        rw [hγ'0]
        exact dzbar_of_differentiableAt_complex
          ((differentiableOn_wirt_holomorphic hU hf α).differentiableAt (hU.mem_nhds hw)) j
      · have hev : wirt α γ' f =ᶠ[𝓝 w] 0 :=
          Filter.eventually_of_mem (hU.mem_nhds hw) fun u hu => ih γ' hγ'_abs hk_pos u hu
        rw [dzbar_congr_of_eventuallyEq hev j]
        simp [dzbar, dzbarDir]
  have hpos : 1 ≤ midxAbs β := by
    by_contra h0
    apply hβ
    funext j
    have hle : β j ≤ midxAbs β :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (β l)) (Finset.mem_univ j)
    simp only [Pi.zero_apply]
    omega
  exact hmain (midxAbs β) β rfl hpos z₀ hz₀

/-- For a holomorphic function `f` on an open set `U ∋ z₀`, `wirtTaylorPoly N f z₀` is a
holomorphic polynomial (`Poly.IsHolomorphic`). -/
theorem isHolomorphic_wirtTaylorPoly {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f U) (N : ℕ) {z₀ : Cn q} (hz₀ : z₀ ∈ U) :
    Poly.IsHolomorphic (wirtTaylorPoly N f z₀) := by
  intro α β hne
  by_contra hβ
  rw [zcoeff_wirtTaylorPoly] at hne
  split_ifs at hne with hle
  · rw [wirt_eq_zero_of_dzbar_ne_zero hU hf hβ hz₀, zero_div] at hne
    exact hne rfl
  · exact hne rfl

/-- For a holomorphic function `f` on an open set `U ∋ z₀`, its degree-`N` Wirtinger Taylor
polynomial decomposes as `∑_{ℓ ≤ N} holoHomogPoly ℓ f z₀`. -/
theorem wirtTaylorPoly_eq_sum_holoHomogPoly {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f U) (N : ℕ) {z₀ : Cn q} (hz₀ : z₀ ∈ U) :
    wirtTaylorPoly N f z₀ = ∑ ℓ ∈ Finset.range (N + 1), holoHomogPoly ℓ f z₀ := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_wirtTaylorPoly]
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hsum : (∑ ℓ ∈ Finset.range (N + 1),
      (holoHomogPoly ℓ f z₀).coeff (Poly.biIdx α β)) =
      ∑ ℓ ∈ Finset.range (N + 1), Poly.zcoeff (holoHomogPoly ℓ f z₀) α β := rfl
  rw [hsum]
  simp_rw [zcoeff_holoHomogPoly]
  by_cases hβ : β = 0
  · subst hβ
    simp only [midxAbs_zero, add_zero, midxFact_zero, Nat.cast_one, mul_one, and_true]
    by_cases hle : midxAbs α ≤ N
    · simp only [hle, ↓reduceIte]
      have hmem : midxAbs α ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (midxAbs α) (fun ℓ _ hℓ => by simp [Ne.symm hℓ])
        (fun hnot => absurd hmem hnot)]
      simp
    · simp only [hle, ↓reduceIte]
      refine (Finset.sum_eq_zero fun ℓ hℓ => ?_).symm
      have hne : midxAbs α ≠ ℓ := by
        rw [Finset.mem_range] at hℓ; omega
      simp [hne]
  · simp only [hβ, and_false, ↓reduceIte]
    have hzero : (∑ _ℓ ∈ Finset.range (N + 1), (0 : ℂ)) = 0 := Finset.sum_const_zero
    rw [hzero]
    split_ifs with hle
    · rw [wirt_eq_zero_of_dzbar_ne_zero hU hf hβ hz₀, zero_div]
    · rfl

/-- Vector-valued counterpart of `wirtTaylorPoly_eq_sum_holoHomogPoly` for `g : Cn q → Cn n`. -/
theorem toFn_wirtTaylorPoly_eq_sum_holoHomogMap {q n : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g U) (N : ℕ) {z₀ : Cn q} (hz₀ : z₀ ∈ U)
    (x : Cn q) :
    (Cn.mk fun i => Poly.toFn (wirtTaylorPoly N (fun y => g y i) z₀) x) =
      ∑ ℓ ∈ Finset.range (N + 1), holoHomogMap ℓ g z₀ x := by
  have hcoord : ∀ i : Fin n, DifferentiableOn ℂ (fun y => g y i) U := fun i y hy =>
    (differentiableAt_complex_cn_iff.mp (hg.differentiableAt (hU.mem_nhds hy)) i).differentiableWithinAt
  have hsum_apply : ∀ (i : Fin n) (s : Finset ℕ) (F : ℕ → Cn n),
      (∑ ℓ ∈ s, F ℓ) i = ∑ ℓ ∈ s, (F ℓ) i := by
    intro i s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  apply Cn.ext
  intro i
  rw [hsum_apply]
  change Poly.toFn (wirtTaylorPoly N (fun y => g y i) z₀) x =
    ∑ ℓ ∈ Finset.range (N + 1), Poly.toFn (holoHomogPoly ℓ (fun y => g y i) z₀) x
  rw [wirtTaylorPoly_eq_sum_holoHomogPoly hU (hcoord i) N hz₀]
  unfold Poly.toFn Poly.zeval
  rw [map_sum]

private theorem iteratedDeriv_comp_ray {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f U)
    (z₀ v : Cn q) {D : Set ℂ} (hD : IsOpen D)
    (hmaps : Set.MapsTo (fun t : ℂ => z₀ + t • v) D U) :
    ∀ (ℓ : ℕ), ∀ t ∈ D,
      iteratedDeriv ℓ (fun s : ℂ => f (z₀ + s • v)) t =
        ∑ α ∈ midxEq (Fin q) ℓ,
          ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) * wirt α 0 f (z₀ + t • v) *
            ∏ k : Fin q, (v k) ^ (α k)
  | 0, t, _ => by
      simp [midxEq_zero]
  | ℓ + 1, t, ht => by
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv ℓ (fun s : ℂ => f (z₀ + s • v)) =ᶠ[𝓝 t]
          (fun s : ℂ => ∑ α ∈ midxEq (Fin q) ℓ,
            ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) * wirt α 0 f (z₀ + s • v) *
              ∏ k : Fin q, (v k) ^ (α k)) :=
        Filter.eventually_of_mem (hD.mem_nhds ht) fun s hs =>
          iteratedDeriv_comp_ray hU hf z₀ v hD hmaps ℓ s hs
      rw [hev.deriv_eq]
      have hterm_deriv : ∀ α ∈ midxEq (Fin q) ℓ,
          HasDerivAt
            (fun s : ℂ => ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) * wirt α 0 f (z₀ + s • v) *
              ∏ k : Fin q, (v k) ^ (α k))
            (∑ i : Fin q, ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) *
              (wirt (α + Pi.single i (1 : ℕ)) 0 f (z₀ + t • v) *
                ∏ k : Fin q, (v k) ^ ((α + Pi.single i (1 : ℕ) : Fin q → ℕ) k))) t := by
        intro α _
        have hw_holo : DifferentiableOn ℂ (wirt α 0 f) U :=
          differentiableOn_wirt_holomorphic hU hf α
        have hw_at : DifferentiableAt ℂ (wirt α 0 f) (z₀ + t • v) :=
          hw_holo.differentiableAt (hU.mem_nhds (hmaps ht))
        have hray : HasDerivAt (fun s : ℂ => z₀ + s • v) v t := by
          have h1 : HasDerivAt (fun s : ℂ => s • v) ((1 : ℂ) • v) t :=
            (hasDerivAt_id t).smul_const v
          simpa using h1.const_add z₀
        have hcomp : HasDerivAt (fun s : ℂ => wirt α 0 f (z₀ + s • v))
            (fderiv ℂ (wirt α 0 f) (z₀ + t • v) v) t :=
          hw_at.hasFDerivAt.comp_hasDerivAt t hray
        have hf_cd : ContDiffOn ℝ (midxAbs α + midxAbs (0 : Fin q → ℕ) + 1 : ℕ) f U :=
          hf.contDiffOn_real hU (by simp)
        have hfderiv : fderiv ℂ (wirt α 0 f) (z₀ + t • v) v =
            ∑ i : Fin q, wirt (α + Pi.single i (1 : ℕ)) 0 f (z₀ + t • v) * v i := by
          have h1 : fderiv ℂ (wirt α 0 f) (z₀ + t • v) v =
              ∑ i : Fin q, dz i (wirt α 0 f) (z₀ + t • v) * v i := by
            rw [← dzDir_of_differentiableAt_complex hw_at v, dzDir_eq_sum]
          rw [h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dz_wirt i hf_cd hU (hmaps ht)]
        rw [hfderiv] at hcomp
        have hmul := (hcomp.const_mul ((ℓ.factorial : ℂ) / (midxFact α : ℂ))).mul_const
          (∏ k : Fin q, (v k) ^ (α k))
        refine hmul.congr_deriv ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hprod_single : (∏ k : Fin q, (v k) ^ (α k)) * v i =
            ∏ k : Fin q, (v k) ^ ((α + Pi.single i (1 : ℕ) : Fin q → ℕ) k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hhead : (v i) ^ ((α + Pi.single i (1 : ℕ) : Fin q → ℕ) i) =
              (v i) ^ (α i) * v i := by
            simp only [Pi.add_apply, Pi.single_eq_same, pow_succ]
          have hrest : (∏ k ∈ Finset.univ.erase i, (v k) ^ (α k)) =
              ∏ k ∈ Finset.univ.erase i, (v k) ^ ((α + Pi.single i (1 : ℕ) : Fin q → ℕ) k) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            simp only [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
          rw [hhead, hrest]
          ring
        calc ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) *
              (wirt (α + Pi.single i (1 : ℕ)) 0 f (z₀ + t • v) * v i) *
              ∏ k : Fin q, (v k) ^ (α k)
            = ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) *
                (wirt (α + Pi.single i (1 : ℕ)) 0 f (z₀ + t • v) *
                  ((∏ k : Fin q, (v k) ^ (α k)) * v i)) := by ring
          _ = ((ℓ.factorial : ℂ) / (midxFact α : ℂ)) *
                (wirt (α + Pi.single i (1 : ℕ)) 0 f (z₀ + t • v) *
                  ∏ k : Fin q, (v k) ^ ((α + Pi.single i (1 : ℕ) : Fin q → ℕ) k)) := by
                rw [hprod_single]
      rw [(HasDerivAt.fun_sum hterm_deriv).deriv]
      have hstep := multinomial_step (ι := Fin q) ℓ
        (fun β => wirt β 0 f (z₀ + t • v) * ∏ k : Fin q, (v k) ^ (β k))
      simpa only [mul_assoc] using hstep

/-- Radial-slice derivative formula for `holoHomogPoly`:
`Poly.toFn (holoHomogPoly ℓ f z₀) v = (ℓ!)⁻¹ * (d/dt)^ℓ|_{t=0} f(z₀ + t • v)`. -/
theorem toFn_holoHomogPoly_eq_iteratedDeriv {q : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {f : Cn q → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : Cn q} (hz₀ : z₀ ∈ U) (ℓ : ℕ) (v : Cn q) :
    Poly.toFn (holoHomogPoly ℓ f z₀) v =
      (ℓ.factorial : ℂ)⁻¹ * iteratedDeriv ℓ (fun s : ℂ => f (z₀ + s • v)) 0 := by
  have hcont : Continuous (fun s : ℂ => z₀ + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  let D : Set ℂ := (fun s : ℂ => z₀ + s • v) ⁻¹' U
  have hD : IsOpen D := hU.preimage hcont
  have h0D : (0 : ℂ) ∈ D := by simp [D, hz₀]
  have hmaps : Set.MapsTo (fun s : ℂ => z₀ + s • v) D U := fun _ hs => hs
  have hiter := iteratedDeriv_comp_ray hU hf z₀ v hD hmaps ℓ 0 h0D
  simp only [zero_smul, add_zero] at hiter
  rw [hiter, Finset.mul_sum, toFn_holoHomogPoly]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hne : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero
  field_simp [hne]

private theorem differentiableOn_iteratedDeriv_complex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set ℂ} (hD : IsOpen D) :
    ∀ (m : ℕ) {φ : ℂ → F}, DifferentiableOn ℂ φ D → DifferentiableOn ℂ (iteratedDeriv m φ) D
  | 0, _, hφ => hφ
  | m + 1, _, hφ => by
      rw [iteratedDeriv_succ]
      exact (differentiableOn_iteratedDeriv_complex hD m hφ).deriv hD

/-- Radial-slice derivative formula for `holoHomogMap`:
`holoHomogMap ℓ g z₀ v = (ℓ!)⁻¹ • (d/dt)^ℓ|_{t=0} g(z₀ + t • v)`. -/
theorem holoHomogMap_eq_iteratedDeriv {q n : ℕ} {U : Set (Cn q)} (hU : IsOpen U)
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g U)
    {z₀ : Cn q} (hz₀ : z₀ ∈ U) (ℓ : ℕ) (v : Cn q) :
    holoHomogMap ℓ g z₀ v =
      (ℓ.factorial : ℂ)⁻¹ • iteratedDeriv ℓ (fun s : ℂ => g (z₀ + s • v)) 0 := by
  have hcoord : ∀ i : Fin n, DifferentiableOn ℂ (fun y => g y i) U := fun i y hy =>
    (differentiableAt_complex_cn_iff.mp (hg.differentiableAt (hU.mem_nhds hy)) i).differentiableWithinAt
  have hproj_iter : ∀ (m : ℕ) (i : Fin n),
      ∀ s ∈ (fun t : ℂ => z₀ + t • v) ⁻¹' U,
        (iteratedDeriv m (fun t : ℂ => g (z₀ + t • v)) s) i =
          iteratedDeriv m (fun t : ℂ => g (z₀ + t • v) i) s := by
    intro m i
    let D : Set ℂ := (fun t : ℂ => z₀ + t • v) ⁻¹' U
    have hD : IsOpen D := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hmaps : Set.MapsTo (fun t : ℂ => z₀ + t • v) D U := fun _ hs => hs
    have hcomp_diff : DifferentiableOn ℂ (fun t : ℂ => g (z₀ + t • v)) D :=
      hg.comp ((differentiable_const z₀).add (differentiable_id.smul_const v)).differentiableOn hmaps
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : (fun t : ℂ => (iteratedDeriv m (fun u : ℂ => g (z₀ + u • v)) t) i) =ᶠ[𝓝 s]
          (fun t : ℂ => iteratedDeriv m (fun u : ℂ => g (z₀ + u • v) i) t) :=
        Filter.eventually_of_mem (hD.mem_nhds hs) fun t ht => ihm t ht
      rw [← hev.deriv_eq]
      have hiter_diff : DifferentiableAt ℂ
          (iteratedDeriv m (fun u : ℂ => g (z₀ + u • v))) s :=
        (differentiableOn_iteratedDeriv_complex hD m hcomp_diff).differentiableAt (hD.mem_nhds hs)
      have hp : HasDerivAt
          (fun t : ℂ => (iteratedDeriv m (fun u : ℂ => g (z₀ + u • v)) t) i)
          ((deriv (iteratedDeriv m (fun u : ℂ => g (z₀ + u • v))) s) i) s :=
        (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt s hiter_diff.hasDerivAt
      exact hp.deriv.symm
  apply Cn.ext
  intro i
  have h0mem : (0 : ℂ) ∈ (fun t : ℂ => z₀ + t • v) ⁻¹' U := by simp [hz₀]
  simp only [holoHomogMap, Cn.mk_apply, toFn_holoHomogPoly_eq_iteratedDeriv hU (hcoord i) hz₀ ℓ v,
    PiLp.smul_apply, smul_eq_mul, hproj_iter ℓ i 0 h0mem]

/-- Convergence of the homogeneous polynomial expansion `∑_{ℓ ≥ 0} P_ℓ(x - z₀) = g(x)` on any
open ball `Metric.ball z₀ R ⊆ Cn q`. -/
theorem hasSum_holoHomogMap_of_ball {q n : ℕ} {z₀ : Cn q} {R : ℝ}
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g (Metric.ball z₀ R))
    {x : Cn q} (hx : x ∈ Metric.ball z₀ R) :
    HasSum (fun ℓ : ℕ => holoHomogMap ℓ g z₀ (x - z₀)) (g x) := by
  have hR : 0 < R := (dist_nonneg).trans_lt (Metric.mem_ball.mp hx)
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  set v : Cn q := x - z₀
  have hv_lt : ‖v‖ < R := by simpa [v, Metric.mem_ball, dist_eq_norm] using hx
  by_cases hv : v = 0
  · have hx_eq : x = z₀ := sub_eq_zero.mp hv
    rw [hv, hx_eq, ← holoHomogMap_zero_deg g z₀ (0 : Cn q)]
    refine hasSum_single 0 fun ℓ hℓ => ?_
    exact holoHomogMap_eval_zero (Nat.pos_of_ne_zero hℓ) g z₀
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set Λ : ℝ := R / ‖v‖
    have hΛ_gt : 1 < Λ := (one_lt_div hv_pos).mpr hv_lt
    have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ_gt
    have hmaps : Set.MapsTo (fun s : ℂ => z₀ + s • v)
        (Metric.ball (0 : ℂ) Λ) (Metric.ball z₀ R) := by
      intro s hs
      have hs_lt : ‖s‖ < Λ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      rw [Metric.mem_ball, dist_self_add_left, norm_smul]
      calc ‖s‖ * ‖v‖ < Λ * ‖v‖ := mul_lt_mul_of_pos_right hs_lt hv_pos
        _ = R := div_mul_cancel₀ R hv_pos.ne'
    have hcomp : DifferentiableOn ℂ (fun s : ℂ => g (z₀ + s • v)) (Metric.ball (0 : ℂ) Λ) :=
      hg.comp ((differentiable_const z₀).add (differentiable_id.smul_const v)).differentiableOn hmaps
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) Λ := by
      simpa [Metric.mem_ball, dist_zero_right] using hΛ_gt
    have hsum := hasSum_taylor_of_ball hΛ_pos hcomp h1_mem
    have hpt : z₀ + (1 : ℂ) • v = x := by simp [v]
    rw [zero_add, hpt] at hsum
    refine hsum.congr_fun fun ℓ => ?_
    rw [one_pow, one_smul, ← holoHomogMap_eq_iteratedDeriv Metric.isOpen_ball hg hz₀_mem ℓ v]

/-- Centered-at-`0` homogeneous expansion `∑_{k ≥ 0} P_{k+1}(x) = g(x) - w` when `g 0 = w`. -/
theorem hasSum_holoHomogMap_sub_of_ball {q n : ℕ} {R : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R)) (hw : g 0 = w)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    HasSum (fun k : ℕ => holoHomogMap (k + 1) g 0 x) (g x - w) := by
  have hfull : HasSum (fun ℓ : ℕ => holoHomogMap ℓ g 0 x) (g x) := by
    simpa using hasSum_holoHomogMap_of_ball hg hx
  rw [← hasSum_nat_add_iff' 1] at hfull
  simpa [Finset.sum_range_one, holoHomogMap_zero_deg, hw] using hfull

/-- Tail series `∑_{k ≥ 0} P_{M + k}(x) = g(x) - g^\sharp(x)` for degree-`(M - 1)` Taylor
truncation (`1 ≤ M`, directly serving `c87:aux:W6-restrict-truncate` Step 3). -/
theorem hasSum_holoHomogMap_tail_of_ball {q n : ℕ} {R : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    {M : ℕ} (hM : 1 ≤ M) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    HasSum (fun k : ℕ => holoHomogMap (M + k) g 0 x)
      (g x - Cn.mk fun i => Poly.toFn (wirtTaylorPoly (M - 1) (fun y => g y i) 0) x) := by
  have hR : 0 < R := (dist_nonneg).trans_lt (Metric.mem_ball.mp hx)
  have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) R := Metric.mem_ball_self hR
  have hfull : HasSum (fun ℓ : ℕ => holoHomogMap ℓ g 0 x) (g x) := by
    simpa using hasSum_holoHomogMap_of_ball hg hx
  rw [← hasSum_nat_add_iff' M] at hfull
  have hM_eq : M - 1 + 1 = M := Nat.sub_add_cancel hM
  rw [toFn_wirtTaylorPoly_eq_sum_holoHomogMap Metric.isOpen_ball hg (M - 1) h0_mem x, hM_eq]
  simpa [add_comm] using hfull

/-- Cauchy bound on homogeneous Taylor polynomials (Clause `(c)` of `found:cauchy-estimates`):
if `g : B(0, R) ⊆ Cn q → Cn n` is holomorphic with `g 0 = w` and `‖g y - w‖ ≤ A` on `B(0, R)`,
then `‖holoHomogMap ℓ g 0 x‖ ≤ A * (‖x‖ / R) ^ ℓ` for all `ℓ ≥ 1` and `x ∈ B(0, R)`. -/
theorem norm_holoHomogMap_le_of_ball {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (_hw : g 0 = w)
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - w‖ ≤ A)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖holoHomogMap ℓ g 0 x‖ ≤ A * (‖x‖ / R) ^ ℓ := by
  have hR : 0 < R := (dist_nonneg).trans_lt (Metric.mem_ball.mp hx)
  have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) R := Metric.mem_ball_self hR
  by_cases hx0 : x = 0
  · subst hx0
    rw [holoHomogMap_eval_zero hℓ, norm_zero, norm_zero, zero_div,
      zero_pow (Nat.pos_iff_ne_zero.mp hℓ), mul_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set Λ : ℝ := R / ‖x‖
    have hΛ_pos : 0 < Λ := div_pos hR hx_pos
    have hmaps : Set.MapsTo (fun s : ℂ => s • x)
        (Metric.ball (0 : ℂ) Λ) (Metric.ball (0 : Cn q) R) := by
      intro s hs
      have hs_lt : ‖s‖ < Λ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      calc ‖s‖ * ‖x‖ < Λ * ‖x‖ := mul_lt_mul_of_pos_right hs_lt hx_pos
        _ = R := div_mul_cancel₀ R hx_pos.ne'
    let ψ : ℂ → Cn n := fun s => g (s • x) - w
    have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) Λ) :=
      (hg.comp (differentiable_id.smul_const x).differentiableOn hmaps).sub
        (differentiableOn_const w)
    have hψ_bound : ∀ s ∈ Metric.ball (0 : ℂ) Λ, ‖ψ s‖ ≤ A :=
      fun s hs => hA (s • x) (hmaps hs)
    have hiter_sub : iteratedDeriv ℓ ψ 0 = iteratedDeriv ℓ (fun s : ℂ => g (s • x)) 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hℓ)
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hderiv_eq : deriv ψ = deriv (fun s : ℂ => g (s • x)) := by
        funext s
        simp [ψ, deriv_sub_const]
      rw [hderiv_eq]
    have hcauchy := norm_iteratedDeriv_le_of_ball_div hΛ_pos hψ_holo hψ_bound ℓ
    rw [hiter_sub] at hcauchy
    have hhom := holoHomogMap_eq_iteratedDeriv Metric.isOpen_ball hg h0_mem ℓ x
    simp only [zero_add] at hhom
    rw [hhom, norm_smul, norm_inv, Complex.norm_natCast]
    have hfact_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr ℓ.factorial_pos
    calc (ℓ.factorial : ℝ)⁻¹ * ‖iteratedDeriv ℓ (fun s : ℂ => g (s • x)) 0‖
        ≤ (ℓ.factorial : ℝ)⁻¹ * ((ℓ.factorial : ℝ) * A / Λ ^ ℓ) :=
          mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfact_pos.le)
      _ = A / (R / ‖x‖) ^ ℓ := by
          dsimp only [Λ]
          field_simp [hfact_pos.ne', (pow_pos hΛ_pos ℓ).ne']
      _ = A * (‖x‖ / R) ^ ℓ := by
          rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]

/-- Uniqueness of homogeneous polynomial expansions: if `Q : ℕ → Cn q → Cn n` satisfies
`Q ℓ (c • x) = c ^ ℓ • Q ℓ x` for all `ℓ ≥ 1` and `∑_{k ≥ 0} Q (k + 1) x = g x - w` on
`Metric.ball (0 : Cn q) R` (`g 0 = w`), then `Q ℓ x = holoHomogMap ℓ g 0 x` on `Metric.ball 0 R`. -/
theorem eq_holoHomogMap_of_hasSum_homog {q n : ℕ} {R : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (_hw : g 0 = w)
    {Q : ℕ → Cn q → Cn n}
    (hhomog : ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∀ (c : ℂ) (x : Cn q), Q ℓ (c • x) = c ^ ℓ • Q ℓ x)
    (hsum : ∀ x ∈ Metric.ball (0 : Cn q) R, HasSum (fun k : ℕ => Q (k + 1) x) (g x - w))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    Q ℓ x = holoHomogMap ℓ g 0 x := by
  have hR : 0 < R := (dist_nonneg).trans_lt (Metric.mem_ball.mp hx)
  have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) R := Metric.mem_ball_self hR
  by_cases hx0 : x = 0
  · subst hx0
    have hQ0 : Q ℓ 0 = 0 := by
      have h := hhomog hℓ 0 0
      have h0pow : (0 : ℂ) ^ ℓ = 0 := zero_pow (Nat.pos_iff_ne_zero.mp hℓ)
      simpa [h0pow] using h
    rw [hQ0, holoHomogMap_eval_zero hℓ]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set Λ : ℝ := R / ‖x‖
    have hΛ_pos : 0 < Λ := div_pos hR hx_pos
    let a : ℕ → Cn n := fun m => if m = 0 then 0 else Q m x
    let ψ : ℂ → Cn n := fun s => g (s • x) - w
    have h_nhds : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun m : ℕ => s ^ m • a m) (ψ (0 + s)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hΛ_pos] with s hs
      have hs_lt : ‖s‖ < Λ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      have hsx_mem : s • x ∈ Metric.ball (0 : Cn q) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul]
        calc ‖s‖ * ‖x‖ < Λ * ‖x‖ := mul_lt_mul_of_pos_right hs_lt hx_pos
          _ = R := div_mul_cancel₀ R hx_pos.ne'
      have hs1 := hsum (s • x) hsx_mem
      have hs2 : HasSum (fun k : ℕ => s ^ (k + 1) • a (k + 1)) (ψ (0 + s)) := by
        have hsum_eq : ψ (0 + s) = g (s • x) - w := by simp [ψ]
        rw [hsum_eq]
        exact hs1.congr_fun fun k => by
          simp [a, hhomog (Nat.le_add_left 1 k) s x]
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one, a] using hs2
    have hcoeff := coeff_eq_iteratedDeriv_of_hasSum_nhds h_nhds ℓ
    have haℓ : a ℓ = Q ℓ x := by simp [a, (Nat.pos_iff_ne_zero.mp hℓ)]
    have hiter_sub : iteratedDeriv ℓ ψ 0 = iteratedDeriv ℓ (fun s : ℂ => g (s • x)) 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hℓ)
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hderiv_eq : deriv ψ = deriv (fun s : ℂ => g (s • x)) := by
        funext s; simp [ψ, deriv_sub_const]
      rw [hderiv_eq]
    have hhom := holoHomogMap_eq_iteratedDeriv Metric.isOpen_ball hg h0_mem ℓ x
    simp only [zero_add] at hhom
    rw [← haℓ, hcoeff, hiter_sub, ← hhom]

/-- Abstract form of Clause `(c)`: any convergent homogeneous expansion `g x = w + ∑_{ℓ ≥ 1} Q_ℓ(x)`
on `Metric.ball (0 : Cn q) R` satisfies `‖Q_ℓ(x)‖ ≤ A * (‖x‖ / R) ^ ℓ` for `ℓ ≥ 1` and `‖x‖ < R`. -/
theorem norm_homog_le_of_hasSum_of_ball {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hw : g 0 = w)
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - w‖ ≤ A)
    {Q : ℕ → Cn q → Cn n}
    (hhomog : ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∀ (c : ℂ) (x : Cn q), Q ℓ (c • x) = c ^ ℓ • Q ℓ x)
    (hsum : ∀ x ∈ Metric.ball (0 : Cn q) R, HasSum (fun k : ℕ => Q (k + 1) x) (g x - w))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖Q ℓ x‖ ≤ A * (‖x‖ / R) ^ ℓ := by
  rw [eq_holoHomogMap_of_hasSum_homog hg hw hhomog hsum hℓ hx]
  exact norm_holoHomogMap_le_of_ball hg hw hA hℓ hx

/-- Quantitative geometric-series remainder bound for degree-`(M - 1)` holomorphic Taylor
truncation (`1 ≤ M`): if `g` is holomorphic on `Metric.ball (0 : Cn q) R` with `‖g y - g 0‖ ≤ A`
there, then for every `x ∈ Metric.ball (0 : Cn q) R`,
`‖g x - g^\sharp x‖ ≤ A * (‖x‖ / R) ^ M / (1 - ‖x‖ / R)`. -/
theorem norm_sub_wirtTaylorPoly_le_of_ball {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - g 0‖ ≤ A)
    {M : ℕ} (hM : 1 ≤ M) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖g x - Cn.mk fun i => Poly.toFn (wirtTaylorPoly (M - 1) (fun y => g y i) 0) x‖ ≤
      A * (‖x‖ / R) ^ M / (1 - ‖x‖ / R) := by
  have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hx_lt
  set q_rat : ℝ := ‖x‖ / R
  have hq_nn : 0 ≤ q_rat := div_nonneg (norm_nonneg x) hR.le
  have hq_lt : q_rat < 1 := (div_lt_one hR).mpr hx_lt
  have htail := hasSum_holoHomogMap_tail_of_ball hg hM hx
  have hgeom : HasSum (fun k : ℕ => A * q_rat ^ M * q_rat ^ k)
      (A * q_rat ^ M * (1 - q_rat)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (A * q_rat ^ M)
  have hterm_le : ∀ k : ℕ,
      ‖holoHomogMap (M + k) g 0 x‖ ≤ A * q_rat ^ M * q_rat ^ k := by
    intro k
    have hb := norm_holoHomogMap_le_of_ball hg rfl hA (by omega : 1 ≤ M + k) hx
    simpa only [q_rat, pow_add, mul_assoc] using hb
  have hsummable_norm : Summable (fun k : ℕ => ‖holoHomogMap (M + k) g 0 x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
  rw [← htail.tsum_eq]
  calc ‖∑' k : ℕ, holoHomogMap (M + k) g 0 x‖
      ≤ ∑' k : ℕ, ‖holoHomogMap (M + k) g 0 x‖ := norm_tsum_le_tsum_norm hsummable_norm
    _ ≤ ∑' k : ℕ, (A * q_rat ^ M * q_rat ^ k) :=
        Summable.tsum_le_tsum hterm_le hsummable_norm hgeom.summable
    _ = A * q_rat ^ M * (1 - q_rat)⁻¹ := hgeom.tsum_eq
    _ = A * (‖x‖ / R) ^ M / (1 - ‖x‖ / R) := by rw [div_eq_mul_inv]

end Homogeneous

end Catlin

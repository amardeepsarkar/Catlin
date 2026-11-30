import Catlin.C83.W9b.DatumF
import Catlin.Cited.W9Cauchy

set_option autoImplicit false

open Catlin
open MeasureTheory Set Filter Topology

namespace Catlin.C83.W9

/-- Radial profile `g(s) = η₀'(s / σ) / σ`, so that `∂f̃/∂w̄ = ½ g(|w|) w / |w|`. -/
private noncomputable def cauchy1dG (r₁ σ : ℝ) (s : ℝ) : ℝ :=
  deriv (eta0 r₁) (s / σ) / σ

private theorem cauchy1dG_eq_zero_of_le {r₁ σ s : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    (hs : s ≤ r₁ * σ / 2) : cauchy1dG r₁ σ s = 0 := by
  unfold cauchy1dG
  rw [deriv_eta0_eq_zero_of_le_half hr₁ ((div_le_iff₀ hσ).mpr (by linarith)), zero_div]

private theorem cauchy1dG_eq_zero_of_ge {r₁ σ s : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    (hs : r₁ * σ ≤ s) : cauchy1dG r₁ σ s = 0 := by
  unfold cauchy1dG
  rw [deriv_eta0_eq_zero_of_ge hr₁ ((le_div_iff₀ hσ).mpr hs), zero_div]

private theorem continuous_cauchy1dG (r₁ σ : ℝ) : Continuous (cauchy1dG r₁ σ) := by
  unfold cauchy1dG
  exact (((contDiff_eta0 r₁).continuous_deriv (by simp)).comp
    (continuous_id.div_const σ)).div_const σ

/-- Step 1: `∂f̃/∂w̄ = ½ g(|w|) w / |w|` for `w ≠ 0`. -/
private theorem dzbarDir_fTilde {r₁ σ : ℝ} {w : ℂ} (hw : w ≠ 0) :
    dzbarDir (1 : ℂ) (fun w : ℂ => ((eta0 r₁ (‖w‖ / σ) : ℝ) : ℂ)) w =
      (1 / 2 : ℂ) * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set h : ℝ → ℝ := fun t => eta0 r₁ (Real.sqrt t / σ) with hh
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have hsq : Real.sqrt (‖w‖ ^ 2) = ‖w‖ := Real.sqrt_sq (norm_nonneg w)
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * ‖w‖)) (‖w‖ ^ 2) := by
    have := Real.hasDerivAt_sqrt hpos.ne'
    rwa [hsq] at this
  have hd_eta : HasDerivAt (eta0 r₁) (deriv (eta0 r₁) (‖w‖ / σ))
      (Real.sqrt (‖w‖ ^ 2) / σ) := by
    rw [hsq]
    exact ((contDiff_eta0 r₁).differentiable (by simp) _).hasDerivAt
  have hd_h : HasDerivAt h (deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) (‖w‖ ^ 2) := by
    have := HasDerivAt.comp (‖w‖ ^ 2) hd_eta (hd_sqrt.div_const σ)
    exact this
  have hF : HasFDerivAt (fun x : ℂ => h (‖x‖ ^ 2))
      ((deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) • (2 • innerSL ℝ w)) w := by
    have := hd_h.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this
  have hfun : (fun x : ℂ => ((eta0 r₁ (‖x‖ / σ) : ℝ) : ℂ)) =
      fun x => ((h (‖x‖ ^ 2) : ℝ) : ℂ) := by
    funext x
    simp only [hh, Real.sqrt_sq (norm_nonneg x)]
  have hG : HasFDerivAt (fun x : ℂ => ((h (‖x‖ ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        ((deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) • (2 • innerSL ℝ w))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hF
  rw [dzbarDir, hfun, hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Complex.inner]
  apply Complex.ext <;>
    simp [cauchy1dG] <;> field_simp

/-- The integrand of the lemma, written radially. -/
private theorem cauchy1d_integrand_eq {r₁ σ : ℝ} {H : ℂ → ℂ} (w : ℂ) :
    H w * (dzbarDir (1 : ℂ) (fun w : ℂ => ((eta0 r₁ (‖w‖ / σ) : ℝ) : ℂ)) w / w) *
        (2 * Complex.I) =
      Complex.I * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * H w := by
  by_cases hw : w = 0
  · subst hw
    simp
  · rw [dzbarDir_fTilde hw]
    field_simp

private theorem continuous_cauchy1dF {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    {U : Set ℂ} {H : ℂ → ℂ} (hU_open : IsOpen U)
    (hdisc : Metric.closedBall (0 : ℂ) (r₁ * σ) ⊆ U)
    (hH : DifferentiableOn ℂ H U) :
    Continuous (fun w : ℂ => Complex.I * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * H w) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases lt_or_ge ‖w‖ (r₁ * σ / 2) with h1 | h1
  · have hev : (fun w : ℂ => Complex.I * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * H w)
        =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
      rw [cauchy1dG_eq_zero_of_le hr₁ hσ (le_of_lt hx)]
      simp
    exact (continuousAt_congr hev).mpr continuousAt_const
  rcases le_or_gt ‖w‖ (r₁ * σ) with h2 | h2
  · have hw0 : w ≠ 0 := by
      intro h
      subst h
      have : 0 < r₁ * σ / 2 := by positivity
      simp at h1
      linarith
    have hwU : w ∈ U := hdisc (mem_closedBall_zero_iff.mpr h2)
    have hHc : ContinuousAt H w := (hH.differentiableAt (hU_open.mem_nhds hwU)).continuousAt
    have hg : ContinuousAt (fun x : ℂ => cauchy1dG r₁ σ ‖x‖ / ‖x‖) w :=
      ((continuous_cauchy1dG r₁ σ).comp continuous_norm).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw0)
    have hg' : ContinuousAt (fun x : ℂ => ((cauchy1dG r₁ σ ‖x‖ / ‖x‖ : ℝ) : ℂ)) w :=
      Complex.continuous_ofReal.continuousAt.comp hg
    exact (continuousAt_const.mul hg').mul hHc
  · have hev : (fun w : ℂ => Complex.I * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * H w)
        =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with x hx
      rw [cauchy1dG_eq_zero_of_ge hr₁ hσ (le_of_lt hx)]
      simp
    exact (continuousAt_congr hev).mpr continuousAt_const

/-- [c83:aux:W9-cauchy-1d] One-variable cutoff Cauchy integral `∫_ℂ H(w) ((∂f̃/∂w̄) / w) (2 i) = -2 π i H(0)` for `f̃(w) = η_0(‖w‖ / σ)` and `H` holomorphic near `{‖w‖ ≤ r_1 σ}`. -/
theorem cauchy1d {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    {U : Set ℂ} {H : ℂ → ℂ} (hU_open : IsOpen U)
    (hdisc : Metric.closedBall (0 : ℂ) (r₁ * σ) ⊆ U)
    (hH : DifferentiableOn ℂ H U) :
    let fTilde : ℂ → ℂ := fun w => ((eta0 r₁ (‖w‖ / σ) : ℝ) : ℂ)
    (∫ w : ℂ, H w * (dzbarDir (1 : ℂ) fTilde w / w) * (2 * Complex.I)) =
      -2 * (Real.pi : ℂ) * Complex.I * H 0 := by
  intro fTilde
  set F : ℂ → ℂ := fun w => Complex.I * ((cauchy1dG r₁ σ ‖w‖ / ‖w‖ : ℝ) : ℂ) * H w with hFdef
  set G : ℝ × ℝ → ℂ := fun p => p.1 • F (Complex.polarCoord.symm p) with hGdef
  -- Step 1: the integrand is `i g(|w|) / |w| · H(w)`.
  have step1 : ∀ w : ℂ,
      H w * (dzbarDir (1 : ℂ) fTilde w / w) * (2 * Complex.I) = F w :=
    fun w => cauchy1d_integrand_eq w
  have hFc : Continuous F := continuous_cauchy1dF hr₁ hσ hU_open hdisc hH
  have hsymm : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  have hsymm_c : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    rw [hsymm]
    fun_prop
  have hGc : Continuous G := continuous_fst.smul (hFc.comp hsymm_c)
  have hGint : IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hK : IntegrableOn G (Icc 0 (r₁ * σ) ×ˢ Icc (-Real.pi) Real.pi) :=
      hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hnot⟩
    have hs' : 0 < s := hs
    have hgt : r₁ * σ < s := by
      by_contra hle
      push Not at hle
      exact hnot ⟨⟨le_of_lt hs', hle⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
    simp only [hGdef, hFdef]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hs', cauchy1dG_eq_zero_of_ge hr₁ hσ hgt.le]
    simp
  -- Step 2: polar coordinates.
  have step2 : (∫ w : ℂ, F w) =
      ∫ s in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, G (s, θ) := by
    rw [← Complex.integral_comp_polarCoord_symm F]
    exact setIntegral_prod G hGint
  -- Step 3: the mean value property on each circle.
  have step3 : ∀ s ∈ Ioi (0 : ℝ), (∫ θ in Ioo (-Real.pi) Real.pi, G (s, θ)) =
      (2 * (Real.pi : ℂ) * Complex.I * H 0) * ((cauchy1dG r₁ σ s : ℝ) : ℂ) := by
    intro s hs
    have hs' : 0 < s := hs
    have hG_eq : ∀ θ : ℝ, G (s, θ) = Complex.I * ((cauchy1dG r₁ σ s : ℝ) : ℂ) *
        H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ
      have hpt : Complex.polarCoord.symm (s, θ) = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
      simp only [hGdef, hFdef]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hs', hpt, Complex.real_smul]
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs'.ne'
      push_cast
      field_simp
    simp_rw [hG_eq]
    rw [integral_const_mul]
    rcases le_or_gt s (r₁ * σ) with hle | hgt
    · have hmean := (Catlin.Cited.w9Cauchy (ζ₀ := 0) (mul_pos hr₁ hσ) hU_open hdisc hH).2.2.1
        s hs' hle
      have hP : Function.Periodic
          (fun θ : ℝ => H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) := by
        intro θ
        have h := Complex.exp_mul_I_periodic (θ : ℂ)
        simp only at h
        simp only
        push_cast
        rw [h]
      have hper : (∫ θ in Ioo (-Real.pi) Real.pi,
          H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), H (0 + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        simp only [zero_add]
        have := hP.intervalIntegral_add_eq (-Real.pi) 0
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
        exact this
      have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          H (0 + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 2 * (Real.pi : ℂ) * H 0 := by
        rw [hmean, ← mul_assoc, mul_inv_cancel₀ h2π, one_mul]
      rw [hper, hint]
      ring
    · rw [cauchy1dG_eq_zero_of_ge hr₁ hσ hgt.le]
      simp
  -- Step 4: `∫₀^∞ σ⁻¹ η₀'(s/σ) ds = η₀(∞) - η₀(0) = -1`.
  have step4 : (∫ s in Ioi (0 : ℝ), cauchy1dG r₁ σ s) = -1 := by
    have hcs : HasCompactSupport (cauchy1dG r₁ σ) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := r₁ * σ)) ?_
      intro x hx
      rcases lt_or_ge x 0 with hx0 | hx0
      · have : 0 < r₁ * σ / 2 := by positivity
        exact cauchy1dG_eq_zero_of_le hr₁ hσ (by linarith)
      · have hgt : r₁ * σ < x := by
          by_contra hle
          push Not at hle
          exact hx ⟨hx0, hle⟩
        exact cauchy1dG_eq_zero_of_ge hr₁ hσ hgt.le
    have hint : IntegrableOn (cauchy1dG r₁ σ) (Ioi 0) :=
      ((continuous_cauchy1dG r₁ σ).integrable_of_hasCompactSupport hcs).integrableOn
    have hcont : ContinuousWithinAt (fun s : ℝ => eta0 r₁ (s / σ)) (Ici 0) 0 :=
      ((contDiff_eta0 r₁).continuous.comp (continuous_id.div_const σ)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ => eta0 r₁ (s / σ)) (cauchy1dG r₁ σ x) x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ => s / σ) (1 / σ) x := (hasDerivAt_id x).div_const σ
      have h2 := ((contDiff_eta0 r₁).differentiable (by simp) (x / σ)).hasDerivAt.comp x h1
      have he : cauchy1dG r₁ σ x = deriv (eta0 r₁) (x / σ) * (1 / σ) := by
        unfold cauchy1dG
        ring
      rw [he]
      exact h2
    have htend : Tendsto (fun s : ℝ => eta0 r₁ (s / σ)) atTop (𝓝 0) := by
      have hev : (fun s : ℝ => eta0 r₁ (s / σ)) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [eventually_ge_atTop (r₁ * σ)] with s hs
        exact eta0_eq_zero_of_ge hr₁ ((le_div_iff₀ hσ).mpr hs)
      exact tendsto_const_nhds.congr' hev.symm
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
    simp [eta0_zero_arg hr₁.le]
  calc (∫ w : ℂ, H w * (dzbarDir (1 : ℂ) fTilde w / w) * (2 * Complex.I))
      = ∫ w : ℂ, F w := integral_congr_ae (Eventually.of_forall step1)
    _ = ∫ s in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, G (s, θ) := step2
    _ = ∫ s in Ioi (0 : ℝ),
          (2 * (Real.pi : ℂ) * Complex.I * H 0) * ((cauchy1dG r₁ σ s : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi step3
    _ = (2 * (Real.pi : ℂ) * Complex.I * H 0) *
          ((∫ s in Ioi (0 : ℝ), cauchy1dG r₁ σ s : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal]
    _ = -2 * (Real.pi : ℂ) * Complex.I * H 0 := by
        rw [step4]
        push_cast
        ring

end Catlin.C83.W9

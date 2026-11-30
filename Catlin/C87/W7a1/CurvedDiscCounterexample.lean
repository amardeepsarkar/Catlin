import Catlin.Core.Basic
import Catlin.Cited.CauchyEstimate

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-curved-disc] For `Φ(z_1, z_2) = (γ z_1, γ^(1/2) z_2)` and the curved disc
`g_η(ζ) = (ζ, ζ^2 / η)` (`|ζ| < η ≤ 1/2`), `g_η` is normalized at `0`, while any normalized
holomorphic disc `f : B(0, σ) → Φ(g_η(B(0, η)))` through `0` satisfies
`σ ≤ C' γ^(3/2) η / (2 c_0'^2)` (D06, Prop. 1.1). -/
theorem curvedDiscCounterexample {γ η : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let Φ : Cn 2 → Cn 2 := fun z => Cn.mk ![(γ : ℂ) * z 0, (Real.rpow γ (1 / 2) : ℂ) * z 1]
    let g_η : ℂ → Cn 2 := fun ζ => Cn.mk ![ζ, ζ ^ 2 / (η : ℂ)]
    (g_η 0 = 0 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) η, ‖deriv g_η ζ‖ ≤ Real.sqrt 5) ∧
      ‖deriv (fun ζ => g_η ζ 0) 0‖ = 1) ∧
    (∀ {C' c₀' σ : ℝ} {f : ℂ → Cn 2},
      0 < C' →
      0 < c₀' →
      0 < σ →
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) σ) →
      f '' Metric.ball (0 : ℂ) σ ⊆ Φ '' (g_η '' Metric.ball (0 : ℂ) η) →
      f 0 = 0 →
      (∀ u ∈ Metric.ball (0 : ℂ) σ, ‖deriv f u‖ ≤ C') →
      c₀' ≤ max ‖deriv (fun u => f u 0) 0‖ ‖deriv (fun u => f u 1) 0‖ →
      σ ≤ C' * Real.rpow γ (3 / 2) * η / (2 * c₀' ^ 2) ∧
      (γ < (c₀' ^ 2 / C') ^ 2 → ¬ (γ * η ≤ σ))) := by
  intro Φ g_η
  have hγ_pos : 0 < γ := hγ.1
  have hη_pos : 0 < η := hη.1
  have hη_ne_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  -- Step 1: direct computation for g_η(0), g_η'(ζ), and g_{η,1}'(0)
  have step1 : g_η 0 = 0 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) η, ‖deriv g_η ζ‖ ≤ Real.sqrt 5) ∧
      ‖deriv (fun ζ => g_η ζ 0) 0‖ = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · apply Cn.ext
      intro j
      fin_cases j <;> simp [g_η]
    · intro ζ hζ
      have hg_eq : g_η = fun x => x • Cn.e 0 + (x ^ 2 / (η : ℂ)) • Cn.e 1 := by
        funext x
        apply Cn.ext
        intro j
        fin_cases j <;> simp [g_η]
      have hd1 : HasDerivAt (fun x : ℂ => x • Cn.e (0 : Fin 2)) ((1 : ℂ) • Cn.e 0) ζ :=
        (hasDerivAt_id ζ).smul_const (Cn.e 0)
      have hd2_pow : HasDerivAt (fun x : ℂ => x ^ 2) (2 * ζ) ζ := by
        simpa using (hasDerivAt_pow 2 ζ)
      have hd2 : HasDerivAt (fun x : ℂ => (x ^ 2 / (η : ℂ)) • Cn.e (1 : Fin 2))
          ((2 * ζ / (η : ℂ)) • Cn.e 1) ζ :=
        (hd2_pow.div_const (η : ℂ)).smul_const (Cn.e 1)
      let v : Cn 2 := (1 : ℂ) • Cn.e 0 + (2 * ζ / (η : ℂ)) • Cn.e 1
      have hdg : HasDerivAt g_η v ζ := hg_eq ▸ hd1.add hd2
      rw [hdg.deriv, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_two]
      have h0_norm : ‖v 0‖ ^ 2 = 1 := by simp [v]
      have h1_val : v 1 = 2 * ζ / (η : ℂ) := by simp [v]
      have hζ_lt : ‖ζ‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hnorm_div : ‖2 * ζ / (η : ℂ)‖ ≤ 2 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
        rw [div_le_iff₀ hη_pos]
        linarith
      have h1_norm : ‖v 1‖ ^ 2 ≤ 4 := by
        rw [h1_val]
        nlinarith [norm_nonneg (2 * ζ / (η : ℂ))]
      linarith
    · have h0_fun : (fun ζ => g_η ζ 0) = fun ζ => ζ := by
        funext ζ
        simp [g_η]
      rw [h0_fun, deriv_id'', norm_one]
  refine ⟨step1, ?_⟩
  intro C' c₀' σ f hC' hc₀' hσ hf_diff hf_sub hf0 hf_bound hf_deriv0
  let f1 : ℂ → ℂ := fun u => f u 0
  let f2 : ℂ → ℂ := fun u => f u 1
  let c : ℂ := ((Real.rpow γ (3 / 2) * η : ℝ) : ℂ)
  have hc_pos : 0 < Real.rpow γ (3 / 2) * η := mul_pos (Real.rpow_pos_of_pos hγ_pos _) hη_pos
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hf1_diff : DifferentiableOn ℂ f1 (Metric.ball (0 : ℂ) σ) := fun u hu =>
    ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).differentiableAt.comp u
      (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu))).differentiableWithinAt
  have hf2_diff : DifferentiableOn ℂ f2 (Metric.ball (0 : ℂ) σ) := fun u hu =>
    ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).differentiableAt.comp u
      (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu))).differentiableWithinAt
  have hf1_0 : f1 0 = 0 := by simp [f1, hf0]
  -- Step 2: every point of Φ(g_η(·)) satisfies w_2 = w_1^2 / (γ^{3/2} η), so f_2 = f_1^2 / (γ^{3/2} η)
  have step2 : ∀ u ∈ Metric.ball (0 : ℂ) σ, f2 u = (f1 u) ^ 2 / c := by
    intro u hu
    obtain ⟨z, hz, hfz⟩ := hf_sub (Set.mem_image_of_mem f hu)
    obtain ⟨ζ, _, rfl⟩ := hz
    have hf1_eq : f1 u = (γ : ℂ) * ζ := by
      have := congrArg (fun w : Cn 2 => w 0) hfz
      simpa [f1, Φ, g_η] using this.symm
    have hf2_eq : f2 u = (Real.rpow γ (1 / 2) : ℂ) * (ζ ^ 2 / (η : ℂ)) := by
      have := congrArg (fun w : Cn 2 => w 1) hfz
      simpa [f2, Φ, g_η] using this.symm
    have hrpow_mul : Real.rpow γ (1 / 2) * Real.rpow γ (3 / 2) = γ ^ 2 := by
      change γ ^ (1 / 2 : ℝ) * γ ^ (3 / 2 : ℝ) = γ ^ (2 : ℕ)
      rw [← Real.rpow_add hγ_pos]
      norm_num
    have hrpow_mul_c : (Real.rpow γ (1 / 2) : ℂ) * (Real.rpow γ (3 / 2) : ℂ) = (γ : ℂ) ^ 2 := by
      exact_mod_cast hrpow_mul
    have hrpow32_ne : (Real.rpow γ (3 / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hγ_pos _).ne'
    rw [hf1_eq, hf2_eq]
    dsimp only [c]
    push_cast
    rw [mul_pow, ← hrpow_mul_c]
    field_simp [hrpow32_ne, hη_ne_c]
  -- Step 3: differentiating at 0 and using f_1(0) = 0 gives f_2'(0) = 0, f_2''(0) = 2 f_1'(0)^2 / (γ^{3/2} η),
  -- hence |f_1'(0)| ≥ c_0' and |f_2''(0)| ≥ 2 c_0'^2 / (γ^{3/2} η)
  have step3 : deriv f2 0 = 0 ∧
      deriv (deriv f2) 0 = 2 * (deriv f1 0) ^ 2 / c ∧
      c₀' ≤ ‖deriv f1 0‖ ∧
      2 * c₀' ^ 2 / (Real.rpow γ (3 / 2) * η) ≤ ‖deriv (deriv f2) 0‖ := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) σ := Metric.mem_ball_self hσ
    have hf1_at : ∀ u ∈ Metric.ball (0 : ℂ) σ, DifferentiableAt ℂ f1 u :=
      fun u hu => hf1_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    have h_eq_nhds : ∀ u ∈ Metric.ball (0 : ℂ) σ, f2 =ᶠ[nhds u] fun v => (f1 v) ^ 2 / c :=
      fun u hu => Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv => step2 v hv
    have hf2_deriv_on : ∀ u ∈ Metric.ball (0 : ℂ) σ, deriv f2 u = (2 * f1 u * deriv f1 u) / c := by
      intro u hu
      have h1 : HasDerivAt (fun v => f1 v * f1 v) (deriv f1 u * f1 u + f1 u * deriv f1 u) u :=
        (hf1_at u hu).hasDerivAt.mul (hf1_at u hu).hasDerivAt
      have h2 : HasDerivAt (fun v => (f1 v) ^ 2 / c) ((2 * f1 u * deriv f1 u) / c) u := by
        convert (h1.div_const c) using 1
        · ext v; ring
        · ring
      exact (h2.congr_of_eventuallyEq (h_eq_nhds u hu)).deriv
    have hd2_0 : deriv f2 0 = 0 := by
      rw [hf2_deriv_on 0 h0_mem, hf1_0]
      simp
    have h_deriv_eq_nhds : deriv f2 =ᶠ[nhds (0 : ℂ)] fun u => (2 * f1 u * deriv f1 u) / c :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0_mem) hf2_deriv_on
    have hf1'_at0 : DifferentiableAt ℂ (deriv f1) 0 :=
      (hf1_diff.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hprod : HasDerivAt (fun u => f1 u * deriv f1 u)
        (deriv f1 0 * deriv f1 0 + f1 0 * deriv (deriv f1) 0) 0 :=
      (hf1_at 0 h0_mem).hasDerivAt.mul hf1'_at0.hasDerivAt
    have hquot : HasDerivAt (fun u => (2 * f1 u * deriv f1 u) / c)
        (2 * (deriv f1 0) ^ 2 / c) 0 := by
      convert ((hprod.const_mul 2).div_const c) using 1
      · ext u; ring
      · rw [hf1_0]; ring
    have hdd2_0 : deriv (deriv f2) 0 = 2 * (deriv f1 0) ^ 2 / c :=
      (hquot.congr_of_eventuallyEq h_deriv_eq_nhds).deriv
    have hc0_le : c₀' ≤ ‖deriv f1 0‖ := by
      simpa [f1, f2, hd2_0] using hf_deriv0
    have hnorm_dd2 : ‖deriv (deriv f2) 0‖ = 2 * ‖deriv f1 0‖ ^ 2 / (Real.rpow γ (3 / 2) * η) := by
      rw [hdd2_0, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have h_sq_le : c₀' ^ 2 ≤ ‖deriv f1 0‖ ^ 2 := by nlinarith
    have h_lb : 2 * c₀' ^ 2 / (Real.rpow γ (3 / 2) * η) ≤ ‖deriv (deriv f2) 0‖ := by
      rw [hnorm_dd2]
      exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
    exact ⟨hd2_0, hdd2_0, hc0_le, h_lb⟩
  -- Step 4: apply Cauchy estimate to h := f_2' on {|u| < σ}
  have step4 : ‖deriv (deriv f2) 0‖ ≤ C' / σ := by
    let h : ℂ → ℂ := deriv f2
    have hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ) := hf2_diff.deriv Metric.isOpen_ball
    have hC'_bd : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C' := by
      intro u hu
      have hfu : DifferentiableAt ℂ f u := hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)
      have hderiv : HasDerivAt f2 ((deriv f u) 1) u :=
        (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt u hfu.hasDerivAt
      change ‖deriv f2 u‖ ≤ C'
      rw [hderiv.deriv]
      exact (PiLp.norm_apply_le (deriv f u) 1).trans (hf_bound u hu)
    exact (Catlin.Cited.cauchyEstimate hσ hh hC'_bd).2.1
  -- Step 5: combine Steps 3 and 4, and deduce σ < γ η when γ < (c_0'^2 / C')^2
  have step5 : σ ≤ C' * Real.rpow γ (3 / 2) * η / (2 * c₀' ^ 2) ∧
      (γ < (c₀' ^ 2 / C') ^ 2 → ¬ (γ * η ≤ σ)) := by
    have h_ineq : 2 * c₀' ^ 2 / (Real.rpow γ (3 / 2) * η) ≤ C' / σ := step3.2.2.2.trans step4
    have hσ_le : σ ≤ C' * Real.rpow γ (3 / 2) * η / (2 * c₀' ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * c₀' ^ 2 * σ ≤ C' * (Real.rpow γ (3 / 2) * η) :=
        (div_le_div_iff₀ hc_pos hσ).mp h_ineq
      linarith
    refine ⟨hσ_le, ?_⟩
    intro hγ_lt h_ge
    have hhalf_sq : Real.rpow γ (1 / 2) ^ 2 = γ := by
      change (γ ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = γ
      rw [← Real.rpow_natCast (γ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hγ_pos.le]
      norm_num
    have hhalf_lt : Real.rpow γ (1 / 2) < c₀' ^ 2 / C' := by
      by_contra hle
      have hle' : c₀' ^ 2 / C' ≤ Real.rpow γ (1 / 2) := not_lt.mp hle
      have hsq : (c₀' ^ 2 / C') ^ 2 ≤ Real.rpow γ (1 / 2) ^ 2 := by
        nlinarith [div_nonneg (sq_nonneg c₀') hC'.le]
      linarith [hhalf_sq]
    have hmul : C' * Real.rpow γ (1 / 2) < c₀' ^ 2 := by
      calc C' * Real.rpow γ (1 / 2)
          < C' * (c₀' ^ 2 / C') := mul_lt_mul_of_pos_left hhalf_lt hC'
        _ = c₀' ^ 2 := by field_simp
    have hrpow_32 : Real.rpow γ (3 / 2) = γ * Real.rpow γ (1 / 2) := by
      change γ ^ (3 / 2 : ℝ) = γ * γ ^ (1 / 2 : ℝ)
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hγ_pos, Real.rpow_one]
    have hnum : C' * Real.rpow γ (3 / 2) * η < γ * η * (2 * c₀' ^ 2) := by
      rw [hrpow_32]
      have h1 : C' * Real.rpow γ (1 / 2) < 2 * c₀' ^ 2 := by linarith [sq_pos_of_pos hc₀']
      have h2 : (C' * Real.rpow γ (1 / 2)) * (γ * η) < (2 * c₀' ^ 2) * (γ * η) :=
        mul_lt_mul_of_pos_right h1 (mul_pos hγ_pos hη_pos)
      linarith
    have h_strict : C' * Real.rpow γ (3 / 2) * η / (2 * c₀' ^ 2) < γ * η :=
      (div_lt_iff₀ (by positivity)).mpr hnum
    linarith
  exact step5

end Catlin.C87

import Mathlib
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.Calculus.QuantitativeInverse

/-!
# Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic

Holomorphic implicit function theorem with quantitative derivative-perturbation and Lipschitz bounds,
proved for complex Banach spaces `E`, `Y` and specialized to `ℂᵖ × ℂˢ → ℂᵖ`, curried maps,
product-parameter domains, and 1D scalar implicit equations.

Main ingredients:
* General complex Banach-space continuity and strict differentiability of `fderiv ℂ g` on open sets
  (`continuousOn_fderiv_of_differentiableOn`, `hasStrictFDerivAt_of_differentiableOn`), deduced
  from the 1D and Banach-space Cauchy estimates in `Catlin.Standard.Holomorphic.CauchyEstimates`.
* Fiberwise quantitative inverse function theorem (`quantitative_inverse_ball` from
  `Catlin.Standard.Calculus.QuantitativeInverse`) giving existence, uniqueness on `B(t₀, ε)`,
  invertibility and perturbation bounds for `∂_t F(t, y)`, and the uniform Lipschitz estimate
  `‖t - t'‖ ≤ 2 ‖B⁻¹‖ ‖F (t, y) - F (t', y)‖`.
* Holomorphy and explicit derivative formula for the implicit map `t_star` via Mathlib's
  `HasStrictFDerivAt.implicitFunctionOfProdDomain`.

This module backs `Catlin.Cited.implicitFunctionHolomorphic` (`found:implicit-function-holomorphic`).
-/

set_option autoImplicit false

open scoped ContDiff Topology NNReal
open Catlin Catlin.Standard.Calculus

namespace Catlin.Standard.Holomorphic

/-! ### 1. Cauchy Lipschitz continuity and strict differentiability of holomorphic maps -/

section CauchyFDeriv

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_sub_le_of_norm_fderiv_le_on_ball
    {z₀ : Z} {r M : ℝ} {g : Z → E}
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ r))
    (hM : ∀ w ∈ Metric.ball z₀ r, ‖fderiv ℂ g w‖ ≤ M)
    {a b : Z} (ha : a ∈ Metric.ball z₀ r) (hb : b ∈ Metric.ball z₀ r) :
    ‖g a - g b‖ ≤ M * ‖a - b‖ := by
  have hdiffR : DifferentiableOn ℝ g (Metric.ball z₀ r) := fun w hw =>
    ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).restrictScalars ℝ).differentiableWithinAt
  have hboundR : ∀ w ∈ Metric.ball z₀ r,
      ‖fderivWithin ℝ g (Metric.ball z₀ r) w‖ ≤ M := by
    intro w hw
    have hdw : DifferentiableAt ℂ g w := hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hdw.hasFDerivAt.restrictScalars ℝ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM w hw)) fun v => ?_
    exact ((fderiv ℂ g w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg v))
  exact Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiffR hboundR (convex_ball z₀ r) hb ha

variable [CompleteSpace E]

/-- On an open set `U ⊆ Z` where `g : Z → E` is `ℂ`-differentiable, `fderiv ℂ g` is locally
Lipschitz at every point `z₀ ∈ U`. -/
theorem exists_ball_fderiv_lipschitz_of_differentiableOn {U : Set Z} {g : Z → E} {z₀ : Z}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : DifferentiableOn ℂ g U) :
    ∃ r > 0, ∃ C ≥ 0,
      Metric.ball z₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball z₀ r, ‖fderiv ℂ g x - fderiv ℂ g z₀‖ ≤ C * ‖x - z₀‖ := by
  have hg_cont : ContinuousAt g z₀ := (hg.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨R₁, hR₁, hR₁_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨R₂, hR₂, hR₂_bnd⟩ := Metric.continuousAt_iff.mp hg_cont 1 one_pos
  set R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hR_sub : Metric.ball z₀ R ⊆ U :=
    (Metric.ball_subset_ball (min_le_left R₁ R₂)).trans hR₁_sub
  set A : ℝ := ‖g z₀‖ + 1
  have hA_pos : 0 < A := by linarith [norm_nonneg (g z₀)]
  have hA : ∀ z ∈ Metric.ball z₀ R, ‖g z‖ ≤ A := by
    intro z hz
    have hz₂ : dist z z₀ < R₂ := (Metric.mem_ball.mp hz).trans_le (min_le_right R₁ R₂)
    have hdist : dist (g z) (g z₀) < 1 := hR₂_bnd hz₂
    have hnorm : ‖g z - g z₀‖ < 1 := by simpa [dist_eq_norm] using hdist
    calc ‖g z‖ = ‖g z₀ + (g z - g z₀)‖ := by abel_nf
      _ ≤ ‖g z₀‖ + ‖g z - g z₀‖ := norm_add_le _ _
      _ ≤ ‖g z₀‖ + 1 := by linarith
  have hg_ball : DifferentiableOn ℂ g (Metric.ball z₀ R) := hg.mono hR_sub
  have hR34 : 0 < 3 * R / 4 := by linarith
  have hR14 : 0 < R / 4 := by linarith
  have hR12 : 0 < R / 2 := by linarith
  have h34_sub : Metric.ball z₀ (3 * R / 4) ⊆ Metric.ball z₀ R :=
    Metric.ball_subset_ball (by linarith)
  have hderiv_bnd : ∀ w ∈ Metric.ball z₀ (3 * R / 4), ‖fderiv ℂ g w‖ ≤ 4 * A / R := by
    intro w hw
    have hwR : w ∈ Metric.ball z₀ R := h34_sub hw
    have hden : R / 4 < R - dist w z₀ := by
      have hw_lt : dist w z₀ < 3 * R / 4 := Metric.mem_ball.mp hw
      linarith
    have hle := norm_fderiv_le_of_ball hg_ball hA hwR
    have hdiv : A / (R - dist w z₀) ≤ A / (R / 4) :=
      div_le_div_of_nonneg_left hA_pos.le hR14 hden.le
    calc ‖fderiv ℂ g w‖ ≤ A / (R - dist w z₀) := hle
      _ ≤ A / (R / 4) := hdiv
      _ = 4 * A / R := by ring
  set C : ℝ := 8 * A / R ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨R / 4, hR14, C, hC, (Metric.ball_subset_ball (by linarith)).trans hR_sub, ?_⟩
  intro x hx
  have hx_lt : dist x z₀ < R / 4 := Metric.mem_ball.mp hx
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg (x - z₀))) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : Z := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = (‖v‖ : ℂ) • u := by
      have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      simp [u, smul_smul, mul_inv_cancel₀ hne]
    let lineX : ℂ → Z := fun t => x + t • u
    let line0 : ℂ → Z := fun t => z₀ + t • u
    have hlineX_maps : Set.MapsTo lineX (Metric.ball (0 : ℂ) (R / 2)) (Metric.ball z₀ (3 * R / 4)) := by
      intro t ht
      have ht_lt : ‖t‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖x + t • u - z₀‖ = ‖(x - z₀) + t • u‖ := by abel_nf
        _ ≤ ‖x - z₀‖ + ‖t • u‖ := norm_add_le _ _
        _ = dist x z₀ + ‖t‖ * ‖u‖ := by rw [← dist_eq_norm, norm_smul]
        _ = dist x z₀ + ‖t‖ := by rw [hu_norm, mul_one]
        _ < R / 4 + R / 2 := add_lt_add hx_lt ht_lt
        _ = 3 * R / 4 := by ring
    have hline0_maps : Set.MapsTo line0 (Metric.ball (0 : ℂ) (R / 2)) (Metric.ball z₀ (3 * R / 4)) := by
      intro t ht
      have ht_lt : ‖t‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖z₀ + t • u - z₀‖ = ‖t • u‖ := by abel_nf
        _ = ‖t‖ * ‖u‖ := norm_smul _ _
        _ = ‖t‖ := by rw [hu_norm, mul_one]
        _ < R / 2 := ht_lt
        _ < 3 * R / 4 := by linarith
    let ψ : ℂ → E := fun t => g (lineX t) - g (line0 t)
    have hlineX_diff : Differentiable ℂ lineX :=
      (differentiable_const x).add (differentiable_id.smul_const u)
    have hline0_diff : Differentiable ℂ line0 :=
      (differentiable_const z₀).add (differentiable_id.smul_const u)
    have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) (R / 2)) :=
      (hg_ball.comp hlineX_diff.differentiableOn (hlineX_maps.mono_right h34_sub)).sub
        (hg_ball.comp hline0_diff.differentiableOn (hline0_maps.mono_right h34_sub))
    have hψ_bnd : ∀ t ∈ Metric.ball (0 : ℂ) (R / 2), ‖ψ t‖ ≤ (4 * A / R) * ‖x - z₀‖ := by
      intro t ht
      have hmv := norm_sub_le_of_norm_fderiv_le_on_ball (hg_ball.mono h34_sub) hderiv_bnd
        (hlineX_maps ht) (hline0_maps ht)
      have hsub : lineX t - line0 t = x - z₀ := by
        dsimp [lineX, line0]
        abel
      rw [hsub] at hmv
      exact hmv
    have hlineX_at : HasDerivAt lineX u 0 := by
      have h1 : HasDerivAt (fun t : ℂ => t • u) u 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const u
      exact h1.const_add x
    have hline0_at : HasDerivAt line0 u 0 := by
      have h1 : HasDerivAt (fun t : ℂ => t • u) u 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const u
      exact h1.const_add z₀
    have hgx : HasFDerivAt g (fderiv ℂ g x) (lineX 0) := by
      simpa only [lineX, zero_smul, add_zero] using (hg_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (h34_sub (hlineX_maps (Metric.mem_ball_self hR12))))).hasFDerivAt
    have hgz : HasFDerivAt g (fderiv ℂ g z₀) (line0 0) := by
      simpa only [line0, zero_smul, add_zero] using (hg_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (h34_sub (hline0_maps (Metric.mem_ball_self hR12))))).hasFDerivAt
    have hψ_deriv : HasDerivAt ψ ((fderiv ℂ g x - fderiv ℂ g z₀) u) 0 := by
      change HasDerivAt (g ∘ lineX - g ∘ line0) (fderiv ℂ g x u - fderiv ℂ g z₀ u) 0
      exact (hgx.comp_hasDerivAt 0 hlineX_at).sub (hgz.comp_hasDerivAt 0 hline0_at)
    have hdu : ‖(fderiv ℂ g x - fderiv ℂ g z₀) u‖ ≤ C * ‖x - z₀‖ := by
      rw [← hψ_deriv.deriv]
      calc ‖deriv ψ 0‖
          ≤ ((4 * A / R) * ‖x - z₀‖) / (R / 2) := norm_deriv_le_of_ball hR12 hψ_holo hψ_bnd
        _ = C * ‖x - z₀‖ := by dsimp [C]; field_simp [hR.ne']; ring
    calc ‖(fderiv ℂ g x - fderiv ℂ g z₀) v‖
        = ‖(fderiv ℂ g x - fderiv ℂ g z₀) ((‖v‖ : ℂ) • u)‖ := by rw [← hv_eq]
      _ = ‖v‖ * ‖(fderiv ℂ g x - fderiv ℂ g z₀) u‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      _ ≤ ‖v‖ * (C * ‖x - z₀‖) := mul_le_mul_of_nonneg_left hdu hv_pos.le
      _ = C * ‖x - z₀‖ * ‖v‖ := by ring

/-- Continuity of `fderiv ℂ g` at any point of an open set on which `g : Z → E` is holomorphic. -/
theorem continuousAt_fderiv_of_differentiableOn {U : Set Z} {g : Z → E} {z₀ : Z}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : DifferentiableOn ℂ g U) :
    ContinuousAt (fderiv ℂ g) z₀ := by
  obtain ⟨r, hr, C, hC, _, hLip⟩ := exists_ball_fderiv_lipschitz_of_differentiableOn hU hz₀ hg
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (C + 1)), lt_min hr (div_pos hε (by linarith)), fun {x} hx => ?_⟩
  have hxr : x ∈ Metric.ball z₀ r := Metric.mem_ball.mpr (hx.trans_le (min_le_left _ _))
  have hxε : dist x z₀ < ε / (C + 1) := hx.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖fderiv ℂ g x - fderiv ℂ g z₀‖
      ≤ C * ‖x - z₀‖ := hLip x hxr
    _ ≤ C * (ε / (C + 1)) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left hxε.le hC
    _ < (C + 1) * (ε / (C + 1)) := by
        have hpos : 0 < ε / (C + 1) := div_pos hε (by linarith)
        nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity of `fderiv ℂ g` on an open set `U` where `g : Z → E` is holomorphic. -/
theorem continuousOn_fderiv_of_differentiableOn {U : Set Z} {g : Z → E}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    ContinuousOn (fderiv ℂ g) U :=
  fun _z hz => (continuousAt_fderiv_of_differentiableOn hU hz hg).continuousWithinAt

/-- Every holomorphic function on an open set `U` between complex normed/Banach spaces is
strictly `ℂ`-differentiable at every point of `U`. -/
theorem hasStrictFDerivAt_of_differentiableOn {U : Set Z} {g : Z → E} {z₀ : Z}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : DifferentiableOn ℂ g U) :
    HasStrictFDerivAt g (fderiv ℂ g z₀) z₀ := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ?_
    (continuousAt_fderiv_of_differentiableOn hU hz₀ hg)
  filter_upwards [hU.mem_nhds hz₀] with _z hz
  exact (hg.differentiableAt (hU.mem_nhds hz)).hasFDerivAt

end CauchyFDeriv

/-! ### 2. Partial derivatives on product domains and Lipschitz criterion -/

section PartialAndLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Partial `t`-derivative of `F : E × Y → E` as composition with `ContinuousLinearMap.inl`. -/
theorem fderiv_curry_left {F : E × Y → E} {t : E} {y : Y}
    (hF : DifferentiableAt ℂ F (t, y)) :
    fderiv ℂ (fun s => F (s, y)) t = (fderiv ℂ F (t, y)).comp (ContinuousLinearMap.inl ℂ E Y) := by
  have h1 : HasFDerivAt (fun s : E => (s, y)) (ContinuousLinearMap.inl ℂ E Y) t :=
    hasFDerivAt_prodMk_left t y
  exact (hF.hasFDerivAt.comp t h1).fderiv

/-- Partial `y`-derivative of `F : E × Y → E` as composition with `ContinuousLinearMap.inr`. -/
theorem fderiv_curry_right {F : E × Y → E} {t : E} {y : Y}
    (hF : DifferentiableAt ℂ F (t, y)) :
    fderiv ℂ (fun y' => F (t, y')) y = (fderiv ℂ F (t, y)).comp (ContinuousLinearMap.inr ℂ E Y) := by
  have h1 : HasFDerivAt (fun y' : Y => (t, y')) (ContinuousLinearMap.inr ℂ E Y) y :=
    hasFDerivAt_prodMk_right t y
  exact (hF.hasFDerivAt.comp y h1).fderiv

/-- Continuity of the partial `t`-derivative `(t, y) ↦ ∂_t F(t, y)` on an open set `Ω ⊆ E × Y`
where `F` is holomorphic (`[CompleteSpace E]`). -/
theorem continuousOn_partialLeft_of_differentiableOn [CompleteSpace E]
    {Ω : Set (E × Y)} {F : E × Y → E} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω) :
    ContinuousOn (fun p : E × Y => fderiv ℂ (fun s => F (s, p.2)) p.1) Ω := by
  have hcont_F : ContinuousOn (fderiv ℂ F) Ω :=
    continuousOn_fderiv_of_differentiableOn hΩ hF
  have hcont_comp : ContinuousOn
      (fun p : E × Y => (fderiv ℂ F p).comp (ContinuousLinearMap.inl ℂ E Y)) Ω :=
    hcont_F.clm_comp continuousOn_const
  refine hcont_comp.congr fun p hp => ?_
  exact fderiv_curry_left (hF.differentiableAt (hΩ.mem_nhds hp))

omit [NormedSpace ℂ Y] in
/-- Standalone quantitative Lipschitz and injectivity lemma ("and then"): if `F(·, y)` is
`ℂ`-differentiable on `B(t₀, ε)` for each `y ∈ B(y₀, σ)` and
`‖∂_t F(t, y) - B‖ ≤ (2 ‖B⁻¹‖)⁻¹` on `B(t₀, ε) × B(y₀, σ)`, then `F(·, y)` is injective on
`B(t₀, ε)` and `‖t - t'‖ ≤ 2 ‖B⁻¹‖ ‖F (t, y) - F (t', y)‖` for all `t, t' ∈ B(t₀, ε)` and
`y ∈ B(y₀, σ)`. -/
theorem lipschitz_of_norm_partial_sub_le [CompleteSpace E]
    {F : E × Y → E} {t₀ : E} {y₀ : Y} {ε σ : ℝ} (B : E ≃L[ℂ] E)
    (hF_t : ∀ y ∈ Metric.ball y₀ σ, DifferentiableOn ℂ (fun t => F (t, y)) (Metric.ball t₀ ε))
    (hPert : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
      ‖fderiv ℂ (fun s => F (s, y)) t - (B : E →L[ℂ] E)‖ ≤ (2 * ‖(B.symm : E →L[ℂ] E)‖)⁻¹) :
    (∀ y ∈ Metric.ball y₀ σ, Set.InjOn (fun t => F (t, y)) (Metric.ball t₀ ε)) ∧
    (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
      ‖t - t'‖ ≤ 2 * ‖(B.symm : E →L[ℂ] E)‖ * ‖F (t, y) - F (t', y)‖) := by
  refine ⟨fun y hy => ?_, fun y hy t ht t' ht' => ?_⟩
  · exact (quantitative_inverse_ball B (hF_t y hy) (fun t ht => hPert t ht y hy)).1
  · exact (quantitative_inverse_ball B (hF_t y hy) (fun t ht => hPert t ht y hy)).2.2.2.2.2.2.2.2.2.2.1
      t ht t' ht'

end PartialAndLipschitz

/-! ### 3. General Banach-space holomorphic implicit function theorem -/

section BanachImplicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- General complex Banach-space holomorphic implicit function theorem with quantitative
derivative perturbation and uniform Lipschitz bound (`B : E ≃L[ℂ] E`). -/
theorem holomorphic_implicit_function_banach
    {Ω : Set (E × Y)} {F : E × Y → E} {t₀ : E} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (B : E ≃L[ℂ] E) (hB : (B : E →L[ℂ] E) = fderiv ℂ (fun t => F (t, y₀)) t₀) :
    ∃ ε σ : ℝ, ∃ t_star : Y → E,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s => F (s, y)) t - (B : E →L[ℂ] E)‖ ≤
          (2 * ‖(B.symm : E →L[ℂ] E)‖)⁻¹) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖(B.symm : E →L[ℂ] E)‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        (fderiv ℂ (fun s => F (s, y)) t).IsInvertible ∧
        ‖(fderiv ℂ (fun s => F (s, y)) t).inverse‖ ≤ 2 * ‖(B.symm : E →L[ℂ] E)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -((fderiv ℂ (fun s => F (s, y)) (t_star y)).inverse).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) := by
  rcases B.subsingleton_or_nnnorm_symm_pos with hSub | hN_pos_nn
  · -- Degenerate case `Subsingleton E`
    have : Subsingleton E := hSub
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ (t₀, y₀) h0_mem
    have hprod_sub : Metric.ball t₀ r ×ˢ Metric.ball y₀ r ⊆ Ω := by
      rw [ball_prod_same]
      exact hr_sub
    refine ⟨r, r, fun _ => t₀, hr, hr, hprod_sub, differentiableOn_const t₀,
      fun _ _ => Metric.mem_ball_self hr, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ t _
      have ht : t = t₀ := Subsingleton.elim t t₀
      have hFty : F (t₀, y) = 0 := Subsingleton.elim _ _
      simp [ht, hFty]
    · intro t _ y _
      have h1 : fderiv ℂ (fun s => F (s, y)) t = 0 := Subsingleton.elim _ _
      have h2 : (B : E →L[ℂ] E) = 0 := Subsingleton.elim _ _
      simp [h1, h2]
    · intro y _ t _ t' _
      have ht : t - t' = 0 := Subsingleton.elim _ _
      rw [ht]
      simp
    · intro t _ y _
      have h1 : fderiv ℂ (fun s => F (s, y)) t = B := Subsingleton.elim _ _
      rw [h1]
      refine ⟨⟨B, rfl⟩, ?_⟩
      rw [ContinuousLinearMap.inverse_equiv]
      simp [Subsingleton.elim (B.symm : E →L[ℂ] E) 0]
    · intro y _
      exact Subsingleton.elim _ _
  · -- Main case: `0 < ‖(B.symm : E →L[ℂ] E)‖`
    set N : ℝ := ‖(B.symm : E →L[ℂ] E)‖
    have hN_pos : 0 < N := NNReal.coe_pos.mpr hN_pos_nn
    set η : ℝ := (2 * N)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr (mul_pos two_pos hN_pos)
    have hcont_pt : ContinuousAt (fun p : E × Y => fderiv ℂ (fun s => F (s, p.2)) p.1) (t₀, y₀) :=
      (continuousOn_partialLeft_of_differentiableOn hΩ hF).continuousAt (hΩ.mem_nhds h0_mem)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ (t₀, y₀) h0_mem
    obtain ⟨r₂, hr₂, hr₂_bnd⟩ := Metric.continuousAt_iff.mp hcont_pt η hη_pos
    set ε : ℝ := min r₁ r₂
    have hε : 0 < ε := lt_min hr₁ hr₂
    have hε_sub : Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε ⊆ Ω := by
      rw [ball_prod_same]
      exact (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
    have hPert₀ : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ ε,
        ‖fderiv ℂ (fun s => F (s, y)) t - (B : E →L[ℂ] E)‖ ≤ η := by
      intro t ht y hy
      have hp : dist (t, y) (t₀, y₀) < r₂ := by
        have h1 : (t, y) ∈ Metric.ball (t₀, y₀) ε := by
          rw [← ball_prod_same]
          exact ⟨ht, hy⟩
        exact (Metric.mem_ball.mp h1).trans_le (min_le_right r₁ r₂)
      have hdist := hr₂_bnd hp
      rw [dist_eq_norm] at hdist
      simpa only [← hB] using hdist.le
    have hcont_y0 : ContinuousAt (fun y => F (t₀, y)) y₀ := by
      have hdiff_y : DifferentiableAt ℂ (fun y => F (t₀, y)) y₀ := by
        refine (hF.differentiableAt (hΩ.mem_nhds h0_mem)).comp y₀ ?_
        exact (hasFDerivAt_prodMk_right t₀ y₀).differentiableAt
      exact hdiff_y.continuousAt
    set δ_img : ℝ := ε / (2 * N)
    have hδ_img : 0 < δ_img := div_pos hε (mul_pos two_pos hN_pos)
    obtain ⟨σ₀, hσ₀, hσ₀_bnd⟩ := Metric.continuousAt_iff.mp hcont_y0 δ_img hδ_img
    set σ : ℝ := min ε σ₀
    have hσ : 0 < σ := lt_min hε hσ₀
    have hσ_le_ε : σ ≤ ε := min_le_left ε σ₀
    have hprod_sub : Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω :=
      (Set.prod_mono_right (Metric.ball_subset_ball hσ_le_ε)).trans hε_sub
    have hPert : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s => F (s, y)) t - (B : E →L[ℂ] E)‖ ≤ (2 * N)⁻¹ :=
      fun t ht y hy => hPert₀ t ht y (Metric.ball_subset_ball hσ_le_ε hy)
    have hF_t : ∀ y ∈ Metric.ball y₀ σ,
        DifferentiableOn ℂ (fun t => F (t, y)) (Metric.ball t₀ ε) := by
      intro y hy
      have hmaps : Set.MapsTo (fun t => (t, y)) (Metric.ball t₀ ε) Ω :=
        fun t ht => hprod_sub ⟨ht, hy⟩
      have hline : Differentiable ℂ (fun t : E => (t, y)) :=
        fun t => (hasFDerivAt_prodMk_left t y).differentiableAt
      exact hF.comp hline.differentiableOn hmaps
    have hQ := fun y (hy : y ∈ Metric.ball y₀ σ) =>
      quantitative_inverse_ball B (hF_t y hy) (fun t ht => hPert t ht y hy)
    let t_star : Y → E := fun y => Function.invFunOn (fun t => F (t, y)) (Metric.ball t₀ ε) 0
    have h0_mem_img : ∀ y ∈ Metric.ball y₀ σ,
        (0 : E) ∈ (fun t => F (t, y)) '' Metric.ball t₀ ε := by
      intro y hy
      have hy_dist : dist y y₀ < σ₀ := (Metric.mem_ball.mp hy).trans_le (min_le_right ε σ₀)
      have hFy0 : dist (F (t₀, y)) (F (t₀, y₀)) < δ_img := hσ₀_bnd hy_dist
      rw [hF0, dist_comm] at hFy0
      exact (hQ y hy).2.1 hFy0
    have ht_maps : Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) := by
      intro y hy
      rcases h0_mem_img y hy with ⟨t, ht, hFt⟩
      have heq : Function.invFunOn (fun s => F (s, y)) (Metric.ball t₀ ε) (F (t, y)) = t :=
        (hQ y hy).2.2.2.2.2.2.2.1 t ht
      have hsol : t_star y = t := by
        dsimp [t_star]
        rw [← hFt, heq]
      rwa [hsol]
    have hF_t_star : ∀ y ∈ Metric.ball y₀ σ, F (t_star y, y) = 0 := by
      intro y hy
      exact (hQ y hy).2.2.2.2.2.2.2.2.2.1 0 (h0_mem_img y hy)
    have hiff : ∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε,
        F (t, y) = 0 ↔ t = t_star y := by
      intro y hy t ht
      constructor
      · intro hFt
        have hInj := (hQ y hy).1
        exact hInj ht (ht_maps hy) (hFt.trans (hF_t_star y hy).symm)
      · rintro rfl
        exact hF_t_star y hy
    have ht_zero : t_star y₀ = t₀ :=
      ((hiff y₀ (Metric.mem_ball_self hσ) t₀ (Metric.mem_ball_self hε)).mp hF0).symm
    have hLip : ∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * N * ‖F (t, y) - F (t', y)‖ :=
      fun y hy t ht t' ht' => (hQ y hy).2.2.2.2.2.2.2.2.2.2.1 t ht t' ht'
    have hInv_all : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        (fderiv ℂ (fun s => F (s, y)) t).IsInvertible ∧
        ‖(fderiv ℂ (fun s => F (s, y)) t).inverse‖ ≤ 2 * N := by
      intro t ht y hy
      obtain ⟨e, he_coe, he_norm⟩ := cle_of_opNorm_sub_le_half_inv B (hPert t ht y hy)
      refine ⟨⟨e, he_coe⟩, ?_⟩
      rw [← he_coe, ContinuousLinearMap.inverse_equiv]
      exact he_norm
    have hLocal : ∀ y₁ ∈ Metric.ball y₀ σ,
        DifferentiableAt ℂ t_star y₁ ∧
        fderiv ℂ t_star y₁ =
          -((fderiv ℂ (fun s => F (s, y₁)) (t_star y₁)).inverse).comp
            (fderiv ℂ (fun y' => F (t_star y₁, y')) y₁) := by
      intro y₁ hy₁
      set t₁ : E := t_star y₁
      have ht₁ : t₁ ∈ Metric.ball t₀ ε := ht_maps hy₁
      have hFt₁ : F (t₁, y₁) = 0 := hF_t_star y₁ hy₁
      let f : Y × E → E := fun p => F (p.2, p.1)
      let Ω' : Set (Y × E) := Prod.swap ⁻¹' Ω
      have hΩ'_open : IsOpen Ω' := hΩ.preimage continuous_swap
      have hu_mem : (y₁, t₁) ∈ Ω' := hprod_sub ⟨ht₁, hy₁⟩
      have hswap_diff : Differentiable ℂ (Prod.swap : Y × E → E × Y) :=
        differentiable_snd.prodMk differentiable_fst
      have hf_diff : DifferentiableOn ℂ f Ω' :=
        hF.comp hswap_diff.differentiableOn (fun _ hp => hp)
      have hf_strict : HasStrictFDerivAt f (fderiv ℂ f (y₁, t₁)) (y₁, t₁) :=
        hasStrictFDerivAt_of_differentiableOn hΩ'_open hu_mem hf_diff
      have hf_at : DifferentiableAt ℂ f (y₁, t₁) :=
        hf_diff.differentiableAt (hΩ'_open.mem_nhds hu_mem)
      have hf_inr : (fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inr ℂ Y E) =
          fderiv ℂ (fun s => F (s, y₁)) t₁ := by
        have h1 : HasFDerivAt (fun s : E => (y₁, s)) (ContinuousLinearMap.inr ℂ Y E) t₁ :=
          hasFDerivAt_prodMk_right y₁ t₁
        exact (hf_at.hasFDerivAt.comp t₁ h1).fderiv.symm
      have hf_inl : (fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inl ℂ Y E) =
          fderiv ℂ (fun y' => F (t₁, y')) y₁ := by
        have h1 : HasFDerivAt (fun y' : Y => (y', t₁)) (ContinuousLinearMap.inl ℂ Y E) y₁ :=
          hasFDerivAt_prodMk_left y₁ t₁
        exact (hf_at.hasFDerivAt.comp y₁ h1).fderiv.symm
      have if₂u : ((fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inr ℂ Y E)).IsInvertible := by
        rw [hf_inr]
        exact (hInv_all t₁ ht₁ y₁ hy₁).1
      let ψ : Y → E := hf_strict.implicitFunctionOfProdDomain if₂u
      have hψ_strict : HasStrictFDerivAt ψ
          (-((fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inr ℂ Y E)).inverse.comp
            ((fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inl ℂ Y E))) y₁ :=
        hf_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u
      have hψ_iff : ∀ᶠ v : Y × E in 𝓝 (y₁, t₁), f v = f (y₁, t₁) ↔ ψ v.1 = v.2 :=
        hf_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
      have ht_tendsto : Filter.Tendsto t_star (𝓝 y₁) (𝓝 t₁) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have hcont_Fy : ContinuousAt (fun y => F (t₁, y)) y₁ := by
          have hFy_diff : DifferentiableAt ℂ (fun y => F (t₁, y)) y₁ :=
            (hF.differentiableAt (hΩ.mem_nhds (hprod_sub ⟨ht₁, hy₁⟩))).comp y₁
              (hasFDerivAt_prodMk_right t₁ y₁).differentiableAt
          exact hFy_diff.continuousAt
        have hδ' : 0 < δ / (2 * N) := div_pos hδ (mul_pos two_pos hN_pos)
        obtain ⟨ρ₁, hρ₁, hρ₁_bnd⟩ := Metric.continuousAt_iff.mp hcont_Fy (δ / (2 * N)) hδ'
        have hball_mem : Metric.ball y₁ ρ₁ ∩ Metric.ball y₀ σ ∈ 𝓝 y₁ :=
          Filter.inter_mem (Metric.ball_mem_nhds y₁ hρ₁) (Metric.isOpen_ball.mem_nhds hy₁)
        filter_upwards [hball_mem] with y ⟨hy_ρ, hy_σ⟩
        have hFt1_bnd : ‖F (t₁, y)‖ < δ / (2 * N) := by
          have h := hρ₁_bnd hy_ρ
          rw [hFt₁, dist_zero_right] at h
          exact h
        have hlip_y := hLip y hy_σ (t_star y) (ht_maps hy_σ) t₁ ht₁
        rw [hF_t_star y hy_σ, zero_sub, norm_neg, ← dist_eq_norm] at hlip_y
        calc dist (t_star y) t₁
            ≤ 2 * N * ‖F (t₁, y)‖ := hlip_y
          _ < 2 * N * (δ / (2 * N)) :=
              mul_lt_mul_of_pos_left hFt1_bnd (mul_pos two_pos hN_pos)
          _ = δ := mul_div_cancel₀ δ (mul_pos two_pos hN_pos).ne'
      have hev_eq : t_star =ᶠ[𝓝 y₁] ψ := by
        have hprod_tendsto : Filter.Tendsto (fun y => (y, t_star y)) (𝓝 y₁) (𝓝 (y₁, t₁)) :=
          Filter.tendsto_id.prodMk_nhds ht_tendsto
        filter_upwards [Metric.isOpen_ball.mem_nhds hy₁, hprod_tendsto.eventually hψ_iff] with y hy_σ h_iff
        have hfy : f (y, t_star y) = f (y₁, t₁) := by
          dsimp [f]
          rw [hF_t_star y hy_σ, hFt₁]
        exact (h_iff.mp hfy).symm
      have ht_strict : HasStrictFDerivAt t_star
          (-((fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inr ℂ Y E)).inverse.comp
            ((fderiv ℂ f (y₁, t₁)).comp (ContinuousLinearMap.inl ℂ Y E))) y₁ :=
        hψ_strict.congr_of_eventuallyEq hev_eq.symm
      refine ⟨ht_strict.differentiableAt, ?_⟩
      rw [ht_strict.hasFDerivAt.fderiv, hf_inr, hf_inl]
    refine ⟨ε, σ, t_star, hε, hσ, hprod_sub,
      fun y hy => (hLocal y hy).1.differentiableWithinAt,
      ht_maps, ht_zero, hiff, hPert, hLip, hInv_all, fun y hy => (hLocal y hy).2⟩

/-- Bijective-operator form of `holomorphic_implicit_function_banach`, taking
`Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)` directly. -/
theorem holomorphic_implicit_function_banach_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (E × Y)} {F : E × Y → E} {t₀ : E} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)) :
    let B : E →L[ℂ] E := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Y → E,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s => F (s, y)) t - B‖ ≤ (2 * ‖B.inverse‖)⁻¹) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖B.inverse‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        (fderiv ℂ (fun s => F (s, y)) t).IsInvertible ∧
        ‖(fderiv ℂ (fun s => F (s, y)) t).inverse‖ ≤ 2 * ‖B.inverse‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -((fderiv ℂ (fun s => F (s, y)) (t_star y)).inverse).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) := by
  intro B
  let eB : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2)
  have heB_coe : (eB : E →L[ℂ] E) = B := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have heB_inv : (eB.symm : E →L[ℂ] E) = B.inverse := by
    rw [← heB_coe, ContinuousLinearMap.inverse_equiv]
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, hinv, hfderiv⟩ :=
    holomorphic_implicit_function_banach hΩ h0_mem hF hF0 eB heB_coe
  rw [heB_coe] at hpert
  rw [heB_inv] at hpert hlip hinv
  exact ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, hinv, hfderiv⟩

end BanachImplicit

/-! ### 4. Specializations on `ℂᵖ` (`Cn p`) and product/curried domains -/

section CnSpecializations

/-- Holomorphic implicit function theorem on `Cn p × Y → Cn p` (`Y` any complex Banach space),
using `clmInv`. -/
theorem holomorphic_implicit_function_cn_param
    {p : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (Cn p × Y)} {F : Cn p × Y → Cn p} {t₀ : Cn p} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Y → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s => F (s, y)) t) ∧
        ‖fderiv ℂ (fun s => F (s, y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s => F (s, y)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s => F (s, y)) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) := by
  intro B
  let eB : Cn p ≃L[ℂ] Cn p := clmOfBij hBij
  have heB_coe : (eB : Cn p →L[ℂ] Cn p) = B := clmOfBij_coe hBij
  have heB_inv : (eB.symm : Cn p →L[ℂ] Cn p) = clmInv B := clmOfBij_symm_coe hBij
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, hinv, hfderiv⟩ :=
    holomorphic_implicit_function_banach hΩ h0_mem hF hF0 eB heB_coe
  rw [heB_coe] at hpert
  rw [heB_inv] at hpert hlip hinv
  have hclmInv_eq : ∀ {A : Cn p →L[ℂ] Cn p}, A.IsInvertible → A.inverse = clmInv A := by
    intro A hA
    obtain ⟨eA, heA⟩ := hA
    have hBijA : Function.Bijective A := by
      rw [← heA]
      exact eA.bijective
    conv_lhs => rw [← heA, ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.ext
    intro v
    have hcomp : A.comp (eA.symm : Cn p →L[ℂ] Cn p) = ContinuousLinearMap.id ℂ (Cn p) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
      conv_lhs => rw [← heA]
      exact eA.apply_symm_apply x
    have h1 := apply_clmInv hBijA v
    have h2 : A ((eA.symm : Cn p →L[ℂ] Cn p) v) = v := ContinuousLinearMap.ext_iff.mp hcomp v
    exact hBijA.1 (h2.trans h1.symm)
  refine ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, ?_, hlip, ?_⟩
  · intro t ht y hy
    obtain ⟨hAinv, hnorm⟩ := hinv t ht y hy
    have hBij_t : Function.Bijective (fderiv ℂ (fun s => F (s, y)) t) := by
      obtain ⟨eA, heA⟩ := hAinv
      rw [← heA]
      exact eA.bijective
    rw [hclmInv_eq hAinv] at hnorm
    exact ⟨hBij_t, hpert t ht y hy, hnorm⟩
  · intro y hy
    have hInv_y := (hinv (t_star y) (hmaps hy) y hy).1
    rw [hfderiv y hy, hclmInv_eq hInv_y]

/-- Canonical `Cn p × Cn s → Cn p` version of the holomorphic implicit function theorem, including
`ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ)`. -/
theorem holomorphic_implicit_function_cn
    {p s : ℕ} {Ω : Set (Cn p × Cn s)} {F : Cn p × Cn s → Cn p} {t₀ : Cn p} {y₀ : Cn s}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Cn s → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s' => F (s', y)) t) ∧
        ‖fderiv ℂ (fun s' => F (s', y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s' => F (s', y)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s' => F (s', y)) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) := by
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, hfderiv⟩ :=
    holomorphic_implicit_function_cn_param hΩ h0_mem hF hF0 hBij
  exact ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hdiff.contDiffOn_complex Metric.isOpen_ball le_rfl,
    hmaps, hzero, hiff, hpert, hlip, hfderiv⟩

end CnSpecializations

end Catlin.Standard.Holomorphic

import Catlin.Standard.Holomorphic.W9Cauchy

/-!
# Catlin.Standard.Holomorphic.RiemannExtension

Parametric Riemann removable singularity theorem and holomorphic parameter dependence of Cauchy
circle integrals and Taylor coefficients in complex normed / Banach spaces.

## Main results

* `continuousOn_fderiv_complex_of_isOpen`: the complex Fréchet derivative of a holomorphic map on
  an open subset of an arbitrary complex normed space is continuous in operator norm.
* `differentiableOn_cauchyCircleIntegral_param`: for `g : ℂ × E → F` holomorphic on `Uζ ×ˢ D`
  with `Metric.sphere 0 r ⊆ Uζ` (`0 < r`), the Cauchy integral
  `(ζ, t) ↦ (2 π i)⁻¹ • ∮ w in C(0, r), (w - ζ)⁻¹ • g (w, t)` is holomorphic on
  `Metric.ball 0 r ×ˢ D`.
* `differentiableOn_iteratedDeriv_zero_param`: for `G : ℂ × E → F` holomorphic on
  `Metric.ball 0 R ×ˢ D` (`0 < R`), every Taylor derivative
  `t ↦ iteratedDeriv j (fun ζ => G (ζ, t)) 0` is holomorphic on `D`.
* `riemannExt`: canonical extension of `g : ℂ × E → F` across `{0} × E` using `limUnder (𝓝[≠] 0)`.
* `differentiableOn_riemannExt_of_localBdd` and `differentiableOn_riemannExt_of_bdd`: parametric
  Riemann extension theorem on `Metric.ball 0 δ ×ˢ D` for locally bounded / bounded holomorphic
  maps on `(Metric.ball 0 δ \ {0}) ×ˢ D`.
* `eqOn_of_continuousOn_puncturedBall_prod`: uniqueness of continuous (in particular holomorphic)
  extensions from `(Metric.ball 0 δ \ {0}) ×ˢ D` to `Metric.ball 0 δ ×ˢ D`.
-/

set_option autoImplicit false

open scoped ContDiff Topology Real
open Complex Metric MeasureTheory Filter

namespace Catlin.Standard.Holomorphic

/-! ### 1. Operator-norm continuity of `fderiv ℂ` on arbitrary complex normed spaces -/

section ContinuousFDeriv

/-- If `g : H → F` is complex differentiable on an open subset `U` of an arbitrary complex normed
space `H` (with values in a complex Banach space `F`), then `x ↦ fderiv ℂ g x` is continuous on `U`
in operator norm. -/
theorem continuousOn_fderiv_complex_of_isOpen {H F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set H} (hU : IsOpen U) {g : H → F} (hg : DifferentiableOn ℂ g U) :
    ContinuousOn (fun x => fderiv ℂ g x) U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hcont : ContinuousAt g x₀ := (hg.differentiableAt (hU.mem_nhds hx₀)).continuousAt
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₁, hr₁, hr₁ball⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set R : ℝ := min r₀ r₁ / 4
  have hR : 0 < R := by positivity
  have h4R_U : Metric.ball x₀ (4 * R) ⊆ U := by
    intro x hx
    apply hr₀U
    rw [Metric.mem_ball] at hx ⊢
    exact hx.trans_le (by simp [R]; linarith [min_le_left r₀ r₁])
  have h4R_bd : ∀ x ∈ Metric.ball x₀ (4 * R), ‖g x‖ ≤ ‖g x₀‖ + 1 := by
    intro x hx
    have hx' : dist x x₀ < r₁ := by
      rw [Metric.mem_ball] at hx
      exact hx.trans_le (by simp [R]; linarith [min_le_right r₀ r₁])
    have hlt : dist (g x) (g x₀) < 1 := hr₁ball hx'
    rw [dist_eq_norm] at hlt
    calc ‖g x‖ = ‖(g x - g x₀) + g x₀‖ := by abel_nf
      _ ≤ ‖g x - g x₀‖ + ‖g x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖g x₀‖ := add_le_add hlt.le le_rfl
      _ = ‖g x₀‖ + 1 := add_comm _ _
  set A : ℝ := ‖g x₀‖ + 1
  have hA_nn : 0 ≤ A := by positivity
  have h2R_sub : Metric.ball x₀ (2 * R) ⊆ Metric.ball x₀ (4 * R) :=
    Metric.ball_subset_ball (by linarith)
  have hdg_bd : ∀ y ∈ Metric.ball x₀ (2 * R), ‖fderiv ℂ g y‖ ≤ A / (2 * R) := by
    intro y hy
    have h1 := norm_fderiv_le_of_ball (hg.mono h4R_U) h4R_bd (h2R_sub hy)
    have hy' : dist y x₀ < 2 * R := Metric.mem_ball.mp hy
    have hle : 2 * R ≤ 4 * R - dist y x₀ := by linarith
    exact h1.trans (div_le_div_of_nonneg_left hA_nn (by positivity) hle)
  have hlip : ∀ y₁ ∈ Metric.ball x₀ (2 * R), ∀ y₂ ∈ Metric.ball x₀ (2 * R),
      ‖g y₂ - g y₁‖ ≤ A / (2 * R) * ‖y₂ - y₁‖ := by
    intro y₁ hy₁ y₂ hy₂
    exact (convex_ball x₀ (2 * R)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hg.differentiableAt (hU.mem_nhds (h4R_U (h2R_sub hy))))
      hdg_bd hy₁ hy₂
  have hdiff_ball : ∀ x ∈ Metric.ball x₀ R,
      ‖fderiv ℂ g x - fderiv ℂ g x₀‖ ≤ (A / (2 * R ^ 2)) * ‖x - x₀‖ := by
    intro x hx
    have hcoeff_nn : 0 ≤ (A / (2 * R ^ 2)) * ‖x - x₀‖ := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hcoeff_nn fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : H := ((‖v‖ : ℂ)⁻¹) • v
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hv_eq : v = (‖v‖ : ℂ) • u := by
        have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        simp [u, smul_smul, mul_inv_cancel₀ hne]
      let ψ : ℂ → F := fun w => g (x + w • u) - g (x₀ + w • u)
      have hmaps_x : Set.MapsTo (fun w : ℂ => x + w • u)
          (Metric.ball (0 : ℂ) R) (Metric.ball x₀ (2 * R)) := by
        intro w hw
        have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hx' : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        rw [Metric.mem_ball, dist_eq_norm, show x + w • u - x₀ = (x - x₀) + w • u by abel]
        calc ‖(x - x₀) + w • u‖ ≤ ‖x - x₀‖ + ‖w • u‖ := norm_add_le _ _
          _ = ‖x - x₀‖ + ‖w‖ := by rw [norm_smul, hu_norm, mul_one]
          _ < R + R := add_lt_add hx' hw'
          _ = 2 * R := by ring
      have hmaps_x₀ : Set.MapsTo (fun w : ℂ => x₀ + w • u)
          (Metric.ball (0 : ℂ) R) (Metric.ball x₀ (2 * R)) := by
        intro w hw
        have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
        linarith
      have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) := by
        have h1 : DifferentiableOn ℂ (fun w : ℂ => g (x + w • u)) (Metric.ball (0 : ℂ) R) :=
          (hg.mono (h2R_sub.trans h4R_U)).comp
            ((differentiable_const x).add (differentiable_id.smul_const u)).differentiableOn
            hmaps_x
        have h2 : DifferentiableOn ℂ (fun w : ℂ => g (x₀ + w • u)) (Metric.ball (0 : ℂ) R) :=
          (hg.mono (h2R_sub.trans h4R_U)).comp
            ((differentiable_const x₀).add (differentiable_id.smul_const u)).differentiableOn
            hmaps_x₀
        exact h1.sub h2
      have hψ_bound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖ψ w‖ ≤ A / (2 * R) * ‖x - x₀‖ := by
        intro w hw
        have hdiff_eq : (x + w • u) - (x₀ + w • u) = x - x₀ := by abel
        have h := hlip (x₀ + w • u) (hmaps_x₀ hw) (x + w • u) (hmaps_x hw)
        simpa [ψ, hdiff_eq] using h
      have hψ_deriv : HasDerivAt ψ ((fderiv ℂ g x - fderiv ℂ g x₀) u) 0 := by
        have hxU : x ∈ U := h4R_U (h2R_sub (Metric.ball_subset_ball (by linarith) hx))
        have hgx : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • u) := by
          simpa using (hg.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
        have hgx₀ : HasFDerivAt g (fderiv ℂ g x₀) (x₀ + (0 : ℂ) • u) := by
          simpa using (hg.differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
        have hl1 : HasDerivAt (fun w : ℂ => x + w • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
        have hl2 : HasDerivAt (fun w : ℂ => x₀ + w • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x₀
        convert (hgx.comp_hasDerivAt 0 hl1).sub (hgx₀.comp_hasDerivAt 0 hl2) using 1
        rfl
      have hdu : ‖(fderiv ℂ g x - fderiv ℂ g x₀) u‖ ≤ (A / (2 * R) * ‖x - x₀‖) / R := by
        rw [← hψ_deriv.deriv]
        exact norm_deriv_le_of_ball_norm_le hR hψ_holo hψ_bound
      have hdu' : ‖(fderiv ℂ g x - fderiv ℂ g x₀) u‖ ≤ (A / (2 * R ^ 2)) * ‖x - x₀‖ := by
        calc ‖(fderiv ℂ g x - fderiv ℂ g x₀) u‖ ≤ (A / (2 * R) * ‖x - x₀‖) / R := hdu
          _ = (A / (2 * R ^ 2)) * ‖x - x₀‖ := by ring
      calc ‖(fderiv ℂ g x - fderiv ℂ g x₀) v‖
          = ‖(fderiv ℂ g x - fderiv ℂ g x₀) ((‖v‖ : ℂ) • u)‖ := by rw [← hv_eq]
        _ = ‖v‖ * ‖(fderiv ℂ g x - fderiv ℂ g x₀) u‖ := by
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
        _ ≤ ‖v‖ * ((A / (2 * R ^ 2)) * ‖x - x₀‖) :=
            mul_le_mul_of_nonneg_left hdu' hv_pos.le
        _ = (A / (2 * R ^ 2) * ‖x - x₀‖) * ‖v‖ := by ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C : ℝ := A / (2 * R ^ 2) + 1
  have hC : 0 < C := by positivity
  refine ⟨min R (ε / C), lt_min hR (div_pos hε hC), fun {x} hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hxR : x ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  have hxε : ‖x - x₀‖ < ε / C := hx.trans_le (min_le_right _ _)
  have hle1 : A / (2 * R ^ 2) ≤ C := by simp [C]
  calc ‖fderiv ℂ g x - fderiv ℂ g x₀‖
      ≤ A / (2 * R ^ 2) * ‖x - x₀‖ := hdiff_ball x hxR
    _ ≤ C * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hxε hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end ContinuousFDeriv

/-! ### 2. Holomorphic parameter dependence of Cauchy circle integrals -/

section ParametricCauchyIntegral

private theorem exists_ball_bound_on_sphere {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Uζ : Set ℂ} (hUζ : IsOpen Uζ) {D : Set E} (hD : IsOpen D)
    {r : ℝ} (hr : 0 < r) (hsph : Metric.sphere (0 : ℂ) r ⊆ Uζ)
    {t₀ : E} (ht₀ : t₀ ∈ D) {g : ℂ × E → F} (hg : ContinuousOn g (Uζ ×ˢ D)) :
    ∃ ρ > 0, ∃ M : ℝ, 0 ≤ M ∧ Metric.ball t₀ (2 * ρ) ⊆ D ∧
      ∀ w ∈ Metric.sphere (0 : ℂ) r, ∀ t ∈ Metric.ball t₀ (2 * ρ),
        (w, t) ∈ Uζ ×ˢ D ∧ ‖g (w, t)‖ ≤ M := by
  have hsub : ∀ w : ℂ, ∃ η : ℝ, 0 < η ∧
      (w ∈ Metric.sphere (0 : ℂ) r →
        Metric.ball w η ×ˢ Metric.ball t₀ η ⊆ Uζ ×ˢ D ∧
        ∀ p ∈ Metric.ball w η ×ˢ Metric.ball t₀ η, ‖g p‖ ≤ ‖g (w, t₀)‖ + 1) := by
    intro w
    by_cases hw : w ∈ Metric.sphere (0 : ℂ) r
    · have hmem : (w, t₀) ∈ Uζ ×ˢ D := ⟨hsph hw, ht₀⟩
      have hcont : ContinuousAt g (w, t₀) := hg.continuousAt ((hUζ.prod hD).mem_nhds hmem)
      obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.isOpen_iff.mp (hUζ.prod hD) (w, t₀) hmem
      obtain ⟨δ₂, hδ₂, hδ₂bd⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun _ => ⟨?_, ?_⟩⟩
      · intro p hp
        apply hδ₁sub
        rw [← ball_prod_same]
        exact Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
          (Metric.ball_subset_ball (min_le_left _ _)) hp
      · intro p hp
        have hp' : dist p (w, t₀) < δ₂ := by
          rw [← Metric.mem_ball, ← ball_prod_same]
          exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
            (Metric.ball_subset_ball (min_le_right _ _)) hp
        have hlt : dist (g p) (g (w, t₀)) < 1 := hδ₂bd hp'
        rw [dist_eq_norm] at hlt
        calc ‖g p‖ = ‖(g p - g (w, t₀)) + g (w, t₀)‖ := by abel_nf
          _ ≤ ‖g p - g (w, t₀)‖ + ‖g (w, t₀)‖ := norm_add_le _ _
          _ ≤ 1 + ‖g (w, t₀)‖ := add_le_add hlt.le le_rfl
          _ = ‖g (w, t₀)‖ + 1 := add_comm _ _
    · exact ⟨1, one_pos, fun h => False.elim (hw h)⟩
  choose η hη_pos hη_prop using hsub
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
  have hcover : Metric.sphere (0 : ℂ) r ⊆
      ⋃ w ∈ Metric.sphere (0 : ℂ) r, Metric.ball w (η w) := by
    intro w hw
    exact Set.mem_biUnion hw (Metric.mem_ball_self (hη_pos w))
  obtain ⟨s_set, hs_sub, hs_fin, hs_cover⟩ := hcomp.elim_finite_subcover_image
    (fun w _ => Metric.isOpen_ball) hcover
  let s : Finset ℂ := hs_fin.toFinset
  have hs_ne : s.Nonempty := by
    by_contra hempty
    have hw₀ : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [abs_of_pos hr]
    have hmem := hs_cover hw₀
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨w, hws, _⟩
    exact hempty ⟨w, hs_fin.mem_toFinset.mpr hws⟩
  set ρ : ℝ := (s.inf' hs_ne η) / 2
  have hρ : 0 < ρ := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro w _
    exact hη_pos w
  set M : ℝ := s.sup' hs_ne fun w => ‖g (w, t₀)‖ + 1
  have hM_nn : 0 ≤ M := by
    rcases hs_ne with ⟨w, hw⟩
    have h1 : 0 ≤ ‖g (w, t₀)‖ + 1 := by positivity
    exact h1.trans (Finset.le_sup' (fun w => ‖g (w, t₀)‖ + 1) hw)
  have h2ρ_le : ∀ w ∈ s, 2 * ρ ≤ η w := by
    intro w hw
    have := Finset.inf'_le η hw
    dsimp [ρ]
    linarith
  have hball_sub : Metric.ball t₀ (2 * ρ) ⊆ D := by
    rcases hs_ne with ⟨w, hw⟩
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) r := hs_sub (hs_fin.mem_toFinset.mp hw)
    intro t ht
    have ht' : t ∈ Metric.ball t₀ (η w) := Metric.ball_subset_ball (h2ρ_le w hw) ht
    have hmem : (w, t) ∈ Metric.ball w (η w) ×ˢ Metric.ball t₀ (η w) :=
      ⟨Metric.mem_ball_self (hη_pos w), ht'⟩
    exact ((hη_prop w hw_sph).1 hmem).2
  refine ⟨ρ, hρ, M, hM_nn, hball_sub, fun w hw t ht => ?_⟩
  have hmemU := hs_cover hw
  simp only [Set.mem_iUnion, exists_prop] at hmemU
  rcases hmemU with ⟨wᵢ, hwᵢs, hwwᵢ⟩
  have hwᵢ_fin : wᵢ ∈ s := hs_fin.mem_toFinset.mpr hwᵢs
  have hwᵢ_sph : wᵢ ∈ Metric.sphere (0 : ℂ) r := hs_sub hwᵢs
  have ht' : t ∈ Metric.ball t₀ (η wᵢ) := Metric.ball_subset_ball (h2ρ_le wᵢ hwᵢ_fin) ht
  have hp_mem : (w, t) ∈ Metric.ball wᵢ (η wᵢ) ×ˢ Metric.ball t₀ (η wᵢ) := ⟨hwwᵢ, ht'⟩
  refine ⟨(hη_prop wᵢ hwᵢ_sph).1 hp_mem, ?_⟩
  exact ((hη_prop wᵢ hwᵢ_sph).2 (w, t) hp_mem).trans
    (Finset.le_sup' (fun u => ‖g (u, t₀)‖ + 1) hwᵢ_fin)

private theorem hasFDerivAt_prod_left_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (w : ℂ) (t₀ : E) :
    HasFDerivAt (fun t : E => (w, t)) (ContinuousLinearMap.inr ℂ ℂ E) t₀ := by
  convert (hasFDerivAt_const w t₀).prodMk (ContinuousLinearMap.id ℂ E).hasFDerivAt using 1
  · rfl
  · ext v <;> simp

/-- For `g : ℂ × E → F` holomorphic on `Uζ ×ˢ D` (`Uζ ⊆ ℂ` open, `D ⊆ E` open) with
`Metric.sphere 0 r ⊆ Uζ` (`0 < r`), the Cauchy integral map
`(ζ, t) ↦ (2 π i)⁻¹ • ∮ w in C(0, r), (w - ζ)⁻¹ • g (w, t)` is complex differentiable on
`Metric.ball 0 r ×ˢ D`. -/
theorem differentiableOn_cauchyCircleIntegral_param {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Uζ : Set ℂ} (hUζ : IsOpen Uζ) {D : Set E} (hD : IsOpen D)
    {r : ℝ} (hr : 0 < r) (hsph : Metric.sphere (0 : ℂ) r ⊆ Uζ)
    {g : ℂ × E → F} (hg : DifferentiableOn ℂ g (Uζ ×ˢ D)) :
    DifferentiableOn ℂ
      (fun p : ℂ × E =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, r), (w - p.1)⁻¹ • g (w, p.2))
      (Metric.ball (0 : ℂ) r ×ˢ D) := by
  intro p₀ hp₀
  rcases p₀ with ⟨ζ₀, t₀⟩
  rcases hp₀ with ⟨hζ₀, ht₀⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hdistζ₀ : ‖ζ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ₀
  set δζ : ℝ := (r - ‖ζ₀‖) / 2
  have hδζ : 0 < δζ := half_pos (sub_pos.mpr hdistζ₀)
  obtain ⟨ρ, hρ, M, _hM_nn, _hball_D, hM⟩ :=
    exists_ball_bound_on_sphere hUζ hD hr hsph ht₀ hg.continuousOn
  let s : Set (ℂ × E) := Metric.ball ζ₀ δζ ×ˢ Metric.ball t₀ ρ
  have hs_nhds : s ∈ 𝓝 (ζ₀, t₀) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδζ, Metric.mem_ball_self hρ⟩
  have hc_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ => by
    simp [abs_of_pos hr]
  have hsub_dist : ∀ (θ : ℝ) {ζ : ℂ}, ζ ∈ Metric.ball ζ₀ δζ →
      δζ ≤ ‖circleMap 0 r θ - ζ‖ := by
    intro θ ζ hζ
    have hζ' : ‖ζ - ζ₀‖ < δζ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have hnormζ : ‖ζ‖ < ‖ζ₀‖ + δζ := by
      calc ‖ζ‖ = ‖(ζ - ζ₀) + ζ₀‖ := by abel_nf
        _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ < δζ + ‖ζ₀‖ := by linarith
        _ = ‖ζ₀‖ + δζ := add_comm _ _
    have hnorm_c : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr]
    calc δζ = r - (‖ζ₀‖ + δζ) := by simp [δζ]; ring
      _ ≤ ‖circleMap 0 r θ‖ - ‖ζ‖ := by linarith
      _ ≤ ‖circleMap 0 r θ - ζ‖ := norm_sub_norm_le _ _
  have hsub_ne : ∀ (θ : ℝ) {ζ : ℂ}, ζ ∈ Metric.ball ζ₀ δζ → circleMap 0 r θ - ζ ≠ 0 := by
    intro θ ζ hζ h0
    have := hsub_dist θ hζ
    rw [h0, norm_zero] at this
    linarith
  let Φ : (ℂ × E) → ℝ → F := fun p θ =>
    deriv (circleMap 0 r) θ • ((circleMap 0 r θ - p.1)⁻¹ • g (circleMap 0 r θ, p.2))
  let Φ' : (ℂ × E) → ℝ → ((ℂ × E) →L[ℂ] F) := fun p θ =>
    deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ - p.1)⁻¹ •
        ((fderiv ℂ g (circleMap 0 r θ, p.2)).comp (ContinuousLinearMap.inr ℂ ℂ E)).comp
          (ContinuousLinearMap.snd ℂ ℂ E) +
      ((((circleMap 0 r θ - p.1) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ E).smulRight
        (g (circleMap 0 r θ, p.2))))
  have hΦ_cont : ∀ p ∈ s, Continuous (Φ p) := by
    intro p hp
    have h1 : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous fun θ : ℝ => (circleMap 0 r θ - p.1)⁻¹ :=
      ((continuous_circleMap 0 r).sub continuous_const).inv₀ fun θ => hsub_ne θ hp.1
    have h3 : Continuous fun θ : ℝ => g (circleMap 0 r θ, p.2) := by
      have hp2 : p.2 ∈ Metric.ball t₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) hp.2
      exact hg.continuousOn.comp_continuous
        ((continuous_circleMap 0 r).prodMk continuous_const)
        fun θ => (hM (circleMap 0 r θ) (hc_mem θ) p.2 hp2).1
    exact h1.smul (h2.smul h3)
  have hdg_cont : ContinuousOn (fun x => fderiv ℂ g x) (Uζ ×ˢ D) :=
    continuousOn_fderiv_complex_of_isOpen (hUζ.prod hD) hg
  have hΦ'0_cont : Continuous (Φ' (ζ₀, t₀)) := by
    have h1 : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous fun θ : ℝ => (circleMap 0 r θ - ζ₀)⁻¹ :=
      ((continuous_circleMap 0 r).sub continuous_const).inv₀
        fun θ => hsub_ne θ (Metric.mem_ball_self hδζ)
    have h2sq : Continuous fun θ : ℝ => ((circleMap 0 r θ - ζ₀) ^ 2)⁻¹ :=
      (((continuous_circleMap 0 r).sub continuous_const).pow 2).inv₀
        fun θ => pow_ne_zero 2 (hsub_ne θ (Metric.mem_ball_self hδζ))
    have ht₀' : t₀ ∈ Metric.ball t₀ (2 * ρ) := Metric.mem_ball_self (by positivity)
    have h3 : Continuous fun θ : ℝ => g (circleMap 0 r θ, t₀) :=
      hg.continuousOn.comp_continuous
        ((continuous_circleMap 0 r).prodMk continuous_const)
        fun θ => (hM (circleMap 0 r θ) (hc_mem θ) t₀ ht₀').1
    have h4 : Continuous fun θ : ℝ => fderiv ℂ g (circleMap 0 r θ, t₀) :=
      hdg_cont.comp_continuous
        ((continuous_circleMap 0 r).prodMk continuous_const)
        fun θ => (hM (circleMap 0 r θ) (hc_mem θ) t₀ ht₀').1
    have hcompR : Continuous fun L : (ℂ × E) →L[ℂ] F =>
        (L.comp (ContinuousLinearMap.inr ℂ ℂ E)).comp (ContinuousLinearMap.snd ℂ ℂ E) := by
      have ha : Continuous fun L : (ℂ × E) →L[ℂ] F => L.comp (ContinuousLinearMap.inr ℂ ℂ E) :=
        ((ContinuousLinearMap.compL ℂ E (ℂ × E) F).flip (ContinuousLinearMap.inr ℂ ℂ E)).continuous
      have hb : Continuous fun M : E →L[ℂ] F => M.comp (ContinuousLinearMap.snd ℂ ℂ E) :=
        ((ContinuousLinearMap.compL ℂ (ℂ × E) E F).flip (ContinuousLinearMap.snd ℂ ℂ E)).continuous
      exact hb.comp ha
    have hterm1 : Continuous fun θ : ℝ =>
        (circleMap 0 r θ - ζ₀)⁻¹ •
          ((fderiv ℂ g (circleMap 0 r θ, t₀)).comp (ContinuousLinearMap.inr ℂ ℂ E)).comp
            (ContinuousLinearMap.snd ℂ ℂ E) :=
      h2.smul (hcompR.comp h4)
    have hsmulR : Continuous fun (c : ℂ) => c • ContinuousLinearMap.fst ℂ ℂ E :=
      continuous_id.smul continuous_const
    have hterm2 : Continuous fun θ : ℝ =>
        (((circleMap 0 r θ - ζ₀) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ E).smulRight
          (g (circleMap 0 r θ, t₀)) := by
      have hbil := (ContinuousLinearMap.smulRightL ℂ (ℂ × E) F).continuous
      exact (hbil.comp (hsmulR.comp h2sq)).clm_apply h3
    exact h1.smul (hterm1.add hterm2)
  set B : ℝ := r * (δζ⁻¹ * (M / ρ) + (δζ ^ 2)⁻¹ * M)
  have hΦ_bound : ∀ θ : ℝ, ∀ p ∈ s, ‖Φ' p θ‖ ≤ B := by
    intro θ p hp
    rcases p with ⟨ζ, t⟩
    rcases hp with ⟨hζ, ht⟩
    have hderiv_c : ‖deriv (circleMap 0 r) θ‖ = r := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hr,
        Complex.norm_I, mul_one]
    have hdist_sub : δζ ≤ ‖circleMap 0 r θ - ζ‖ := hsub_dist θ hζ
    have hinv1 : ‖(circleMap 0 r θ - ζ)⁻¹‖ ≤ δζ⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hδζ hdist_sub
    have hinv2 : ‖((circleMap 0 r θ - ζ) ^ 2)⁻¹‖ ≤ (δζ ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow]
      exact inv_anti₀ (sq_pos_of_pos hδζ) (pow_le_pow_left₀ hδζ.le hdist_sub 2)
    have ht2ρ : t ∈ Metric.ball t₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) ht
    have hg_bd : ‖g (circleMap 0 r θ, t)‖ ≤ M := (hM _ (hc_mem θ) t ht2ρ).2
    have hdt_bd : ‖fderiv ℂ (fun t' : E => g (circleMap 0 r θ, t')) t‖ ≤ M / ρ := by
      have hball_sub : Metric.ball t ρ ⊆ Metric.ball t₀ (2 * ρ) := by
        intro t' ht'
        rw [Metric.mem_ball] at ht ht' ⊢
        calc dist t' t₀ ≤ dist t' t + dist t t₀ := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add ht' ht
          _ = 2 * ρ := by ring
      have hg_slice : DifferentiableOn ℂ (fun t' : E => g (circleMap 0 r θ, t')) (Metric.ball t ρ) :=
        hg.comp ((differentiable_const (circleMap 0 r θ)).prodMk differentiable_id).differentiableOn
          fun t' ht' => (hM _ (hc_mem θ) t' (hball_sub ht')).1
      have hg_slice_bd : ∀ t' ∈ Metric.ball t ρ, ‖g (circleMap 0 r θ, t')‖ ≤ M :=
        fun t' ht' => (hM _ (hc_mem θ) t' (hball_sub ht')).2
      have hres := norm_fderiv_le_of_ball hg_slice hg_slice_bd (Metric.mem_ball_self hρ)
      simpa [dist_self, sub_zero] using hres
    have hdt_eq : (fderiv ℂ g (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E) =
        fderiv ℂ (fun t' : E => g (circleMap 0 r θ, t')) t := by
      have hmem : (circleMap 0 r θ, t) ∈ Uζ ×ˢ D := (hM _ (hc_mem θ) t ht2ρ).1
      have hcomp := (hg.differentiableAt ((hUζ.prod hD).mem_nhds hmem)).hasFDerivAt.comp t
        (hasFDerivAt_prod_left_const (circleMap 0 r θ) t)
      exact hcomp.fderiv.symm
    have hterm1_bd : ‖(circleMap 0 r θ - ζ)⁻¹ •
        ((fderiv ℂ g (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E)).comp
          (ContinuousLinearMap.snd ℂ ℂ E)‖ ≤ δζ⁻¹ * (M / ρ) := by
      rw [norm_smul, hdt_eq]
      calc ‖(circleMap 0 r θ - ζ)⁻¹‖ *
            ‖(fderiv ℂ (fun t' => g (circleMap 0 r θ, t')) t).comp
              (ContinuousLinearMap.snd ℂ ℂ E)‖
          ≤ δζ⁻¹ * (‖fderiv ℂ (fun t' => g (circleMap 0 r θ, t')) t‖ *
              ‖ContinuousLinearMap.snd ℂ ℂ E‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ δζ⁻¹ * ((M / ρ) * 1) := by
            gcongr
            exact ContinuousLinearMap.norm_snd_le ℂ ℂ E
        _ = δζ⁻¹ * (M / ρ) := by ring
    have hterm2_bd : ‖(((circleMap 0 r θ - ζ) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ E).smulRight
        (g (circleMap 0 r θ, t))‖ ≤ (δζ ^ 2)⁻¹ * M := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      calc (‖((circleMap 0 r θ - ζ) ^ 2)⁻¹‖ * ‖ContinuousLinearMap.fst ℂ ℂ E‖) *
            ‖g (circleMap 0 r θ, t)‖
          ≤ ((δζ ^ 2)⁻¹ * 1) * M := by
            gcongr
            exact ContinuousLinearMap.norm_fst_le ℂ ℂ E
        _ = (δζ ^ 2)⁻¹ * M := by ring
    calc ‖Φ' (ζ, t) θ‖
        = ‖deriv (circleMap 0 r) θ‖ *
            ‖(circleMap 0 r θ - ζ)⁻¹ •
              ((fderiv ℂ g (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E)).comp
                (ContinuousLinearMap.snd ℂ ℂ E) +
            (((circleMap 0 r θ - ζ) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ E).smulRight
              (g (circleMap 0 r θ, t))‖ := norm_smul _ _
      _ ≤ r * (δζ⁻¹ * (M / ρ) + (δζ ^ 2)⁻¹ * M) := by
          rw [hderiv_c]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hterm1_bd hterm2_bd)
  have hΦ_diff : ∀ θ : ℝ, ∀ p ∈ s, HasFDerivAt (fun q : ℂ × E => Φ q θ) (Φ' p θ) p := by
    intro θ p hp
    rcases p with ⟨ζ, t⟩
    rcases hp with ⟨hζ, ht⟩
    have ht2ρ : t ∈ Metric.ball t₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) ht
    have hmem : (circleMap 0 r θ, t) ∈ Uζ ×ˢ D := (hM _ (hc_mem θ) t ht2ρ).1
    have hne : circleMap 0 r θ - ζ ≠ 0 := hsub_ne θ hζ
    have hc1 : HasFDerivAt (fun q : ℂ × E => (circleMap 0 r θ - q.1)⁻¹)
        (((circleMap 0 r θ - ζ) ^ 2)⁻¹ • ContinuousLinearMap.fst ℂ ℂ E) (ζ, t) := by
      have hlin : HasFDerivAt (fun q : ℂ × E => circleMap 0 r θ - q.1)
          (-ContinuousLinearMap.fst ℂ ℂ E) (ζ, t) := by
        convert (hasFDerivAt_const (circleMap 0 r θ) (ζ, t)).sub
          (ContinuousLinearMap.fst ℂ ℂ E).hasFDerivAt using 1
        · rfl
        · rw [zero_sub]
      have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt (ζ, t) hlin
      convert hinv using 1
      · rfl
      · simp only [neg_smul, smul_neg, neg_neg]
    have hg_diff : HasFDerivAt (fun q : ℂ × E => g (circleMap 0 r θ, q.2))
        (((fderiv ℂ g (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E)).comp
          (ContinuousLinearMap.snd ℂ ℂ E)) (ζ, t) := by
      have hgd : HasFDerivAt g (fderiv ℂ g (circleMap 0 r θ, t)) (circleMap 0 r θ, t) :=
        (hg.differentiableAt ((hUζ.prod hD).mem_nhds hmem)).hasFDerivAt
      have hmap : HasFDerivAt (fun q : ℂ × E => (circleMap 0 r θ, q.2))
          ((ContinuousLinearMap.inr ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ E)) (ζ, t) := by
        convert (hasFDerivAt_prod_left_const (circleMap 0 r θ) t).comp (ζ, t)
          (ContinuousLinearMap.snd ℂ ℂ E).hasFDerivAt using 1
        rfl
      convert hgd.comp (ζ, t) hmap using 1
      · rfl
      · rw [ContinuousLinearMap.comp_assoc]
    convert (hc1.smul hg_diff).const_smul (deriv (circleMap 0 r) θ) using 1
  have hint := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := volume) (s := s) (bound := fun _ => B) hs_nhds
    (by
      filter_upwards [hs_nhds] with p hp
      exact (hΦ_cont p hp).aestronglyMeasurable)
    ((hΦ_cont (ζ₀, t₀) ⟨Metric.mem_ball_self hδζ, Metric.mem_ball_self hρ⟩).intervalIntegrable
      0 (2 * Real.pi))
    hΦ'0_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ p hp => hΦ_bound θ p hp)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ p hp => hΦ_diff θ p hp)
  exact hint.differentiableAt.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- For `G : ℂ × E → F` holomorphic on `Metric.ball 0 R ×ˢ D` (`0 < R`, `D ⊆ E` open), every
Taylor derivative `t ↦ iteratedDeriv j (fun ζ => G (ζ, t)) 0` is complex differentiable on `D`. -/
theorem differentiableOn_iteratedDeriv_zero_param {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (j : ℕ) :
    DifferentiableOn ℂ (fun t : E => iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0) D := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hltR : r < R := by dsimp [r]; linarith
  have hsph : Metric.sphere (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R := fun w hw => by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right, hw]
    exact hltR
  have hcball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hltR
  obtain ⟨ρ, hρ, M, _hM_nn, hball_D, hM⟩ :=
    exists_ball_bound_on_sphere Metric.isOpen_ball hD hr hsph ht₀ hG.continuousOn
  have hc_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ => by
    simp [abs_of_pos hr]
  have hdg_cont : ContinuousOn (fun x => fderiv ℂ G x) (Metric.ball (0 : ℂ) R ×ˢ D) :=
    continuousOn_fderiv_complex_of_isOpen (Metric.isOpen_ball.prod hD) hG
  let Φ : E → ℝ → F := fun t θ =>
    deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ - 0) ^ (j + 1)) • G (circleMap 0 r θ, t))
  let Φ' : E → ℝ → (E →L[ℂ] F) := fun t θ =>
    (deriv (circleMap 0 r) θ * (1 / (circleMap 0 r θ - 0) ^ (j + 1))) •
      ((fderiv ℂ G (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E))
  have hΦ_cont : ∀ t ∈ Metric.ball t₀ ρ, Continuous (Φ t) := by
    intro t ht
    have h1 : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous fun θ : ℝ => 1 / (circleMap 0 r θ - 0) ^ (j + 1) :=
      continuous_const.div (((continuous_circleMap 0 r).sub continuous_const).pow (j + 1))
        fun θ => pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne'))
    have h3 : Continuous fun θ : ℝ => G (circleMap 0 r θ, t) :=
      hG.continuousOn.comp_continuous ((continuous_circleMap 0 r).prodMk continuous_const)
        fun θ => ⟨hsph (hc_mem θ), hball_D (Metric.ball_subset_ball (by linarith) ht)⟩
    exact h1.smul (h2.smul h3)
  have hΦ'0_cont : Continuous (Φ' t₀) := by
    have h1 : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous fun θ : ℝ => 1 / (circleMap 0 r θ - 0) ^ (j + 1) :=
      continuous_const.div (((continuous_circleMap 0 r).sub continuous_const).pow (j + 1))
        fun θ => pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne'))
    have h3 : Continuous fun θ : ℝ => fderiv ℂ G (circleMap 0 r θ, t₀) :=
      hdg_cont.comp_continuous ((continuous_circleMap 0 r).prodMk continuous_const)
        fun θ => ⟨hsph (hc_mem θ), ht₀⟩
    have hcomp : Continuous fun L : (ℂ × E) →L[ℂ] F =>
        L.comp (ContinuousLinearMap.inr ℂ ℂ E) :=
      ((ContinuousLinearMap.compL ℂ E (ℂ × E) F).flip (ContinuousLinearMap.inr ℂ ℂ E)).continuous
    exact (h1.mul h2).smul (hcomp.comp h3)
  set B : ℝ := r ^ (-(j : ℤ)) * (M / ρ)
  have hΦ_bound : ∀ θ : ℝ, ∀ t ∈ Metric.ball t₀ ρ, ‖Φ' t θ‖ ≤ B := by
    intro θ t ht
    have hweight : ‖deriv (circleMap 0 r) θ * (1 / (circleMap 0 r θ - 0) ^ (j + 1))‖ =
        r ^ (-(j : ℤ)) := by
      rw [deriv_circleMap, sub_zero, one_div, norm_mul, norm_mul, norm_inv, norm_pow,
        norm_circleMap_zero, abs_of_pos hr, Complex.norm_I, mul_one, zpow_neg, zpow_natCast]
      rw [pow_succ, mul_inv]
      field_simp [hr.ne']
    have hdt_bd : ‖fderiv ℂ (fun t' : E => G (circleMap 0 r θ, t')) t‖ ≤ M / ρ := by
      have hball_sub : Metric.ball t ρ ⊆ Metric.ball t₀ (2 * ρ) := by
        intro t' ht'
        rw [Metric.mem_ball] at ht ht' ⊢
        calc dist t' t₀ ≤ dist t' t + dist t t₀ := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add ht' ht
          _ = 2 * ρ := by ring
      have hG_slice : DifferentiableOn ℂ (fun t' : E => G (circleMap 0 r θ, t')) (Metric.ball t ρ) :=
        hG.comp ((differentiable_const (circleMap 0 r θ)).prodMk differentiable_id).differentiableOn
          fun t' ht' => ⟨hsph (hc_mem θ), hball_D (hball_sub ht')⟩
      have hG_slice_bd : ∀ t' ∈ Metric.ball t ρ, ‖G (circleMap 0 r θ, t')‖ ≤ M :=
        fun t' ht' => (hM _ (hc_mem θ) t' (hball_sub ht')).2
      have hres := norm_fderiv_le_of_ball hG_slice hG_slice_bd (Metric.mem_ball_self hρ)
      simpa [dist_self, sub_zero] using hres
    have ht2ρ : t ∈ Metric.ball t₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) ht
    have hmem : (circleMap 0 r θ, t) ∈ Metric.ball (0 : ℂ) R ×ˢ D :=
      ⟨hsph (hc_mem θ), hball_D ht2ρ⟩
    have hdt_eq : (fderiv ℂ G (circleMap 0 r θ, t)).comp (ContinuousLinearMap.inr ℂ ℂ E) =
        fderiv ℂ (fun t' : E => G (circleMap 0 r θ, t')) t := by
      have hcomp := (hG.differentiableAt ((Metric.isOpen_ball.prod hD).mem_nhds hmem)).hasFDerivAt.comp t
        (hasFDerivAt_prod_left_const (circleMap 0 r θ) t)
      exact hcomp.fderiv.symm
    rw [norm_smul, hweight, hdt_eq]
    exact mul_le_mul_of_nonneg_left hdt_bd (zpow_nonneg hr.le _)
  have hΦ_diff : ∀ θ : ℝ, ∀ t ∈ Metric.ball t₀ ρ,
      HasFDerivAt (fun t' : E => Φ t' θ) (Φ' t θ) t := by
    intro θ t ht
    have ht2ρ : t ∈ Metric.ball t₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) ht
    have hmem : (circleMap 0 r θ, t) ∈ Metric.ball (0 : ℂ) R ×ˢ D :=
      ⟨hsph (hc_mem θ), hball_D ht2ρ⟩
    have hGd : HasFDerivAt G (fderiv ℂ G (circleMap 0 r θ, t)) (circleMap 0 r θ, t) :=
      (hG.differentiableAt ((Metric.isOpen_ball.prod hD).mem_nhds hmem)).hasFDerivAt
    have hcomp := hGd.comp t (hasFDerivAt_prod_left_const (circleMap 0 r θ) t)
    convert hcomp.const_smul (deriv (circleMap 0 r) θ * (1 / (circleMap 0 r θ - 0) ^ (j + 1))) using 1
    ext t'
    simp [Φ, smul_smul]
  have hint := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := volume) (s := Metric.ball t₀ ρ) (bound := fun _ => B)
    (Metric.ball_mem_nhds t₀ hρ)
    (by
      filter_upwards [Metric.ball_mem_nhds t₀ hρ] with t ht
      exact (hΦ_cont t ht).aestronglyMeasurable)
    ((hΦ_cont t₀ (Metric.mem_ball_self hρ)).intervalIntegrable 0 (2 * Real.pi))
    hΦ'0_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ t ht => hΦ_bound θ t ht)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ t ht => hΦ_diff θ t ht)
  have hdiff_int : DifferentiableAt ℂ
      (fun t : E => ((j.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ t θ) t₀ :=
    hint.differentiableAt.const_smul _
  have heq : (fun t : E => iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0) =ᶠ[nhds t₀]
      fun t : E => ((j.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ t θ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hρ] with t ht
    have htD : t ∈ D := hball_D (Metric.ball_subset_ball (by linarith) ht)
    have hslice : DifferentiableOn ℂ (fun ζ : ℂ => G (ζ, t)) (Metric.ball (0 : ℂ) R) :=
      hG.comp (differentiable_id.prodMk (differentiable_const t)).differentiableOn
        fun ζ hζ => ⟨hζ, htD⟩
    have hcl : DiffContOnCl ℂ (fun ζ : ℂ => G (ζ, t)) (Metric.ball (0 : ℂ) r) :=
      ((hslice.mono hcball).mono Metric.closure_ball_subset_closedBall).diffContOnCl
    exact iteratedDeriv_eq_smul_circleIntegral_of_diffContOnCl hr j hcl
  exact hdiff_int.congr_of_eventuallyEq heq

end ParametricCauchyIntegral

/-! ### 3. Parametric Riemann extension theorem and uniqueness -/

section RiemannExtension

/-- Canonical Riemann extension across `{0} × E`: equal to `g (ζ, t)` for `ζ ≠ 0`, and
`limUnder (𝓝[≠] 0) (fun w => g (w, t))` at `ζ = 0`. -/
noncomputable def riemannExt {E F : Type*} [TopologicalSpace F] [Nonempty F]
    (g : ℂ × E → F) (p : ℂ × E) : F :=
  if p.1 = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun ζ => g (ζ, p.2)) else g p

@[simp] theorem riemannExt_eq_of_ne {E F : Type*} [TopologicalSpace F] [Nonempty F]
    (g : ℂ × E → F) {p : ℂ × E} (hp : p.1 ≠ 0) :
    riemannExt g p = g p := by
  simp [riemannExt, hp]

theorem riemannExt_eqOn_punctured {E F : Type*} [TopologicalSpace F] [Nonempty F]
    (g : ℂ × E → F) (δ : ℝ) (D : Set E) :
    Set.EqOn (riemannExt g) g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
  fun _ hp => riemannExt_eq_of_ne g hp.1.2

theorem riemannExt_slice_eq_update {E F : Type*} [TopologicalSpace F] [Nonempty F]
    (g : ℂ × E → F) (t : E) :
    (fun ζ : ℂ => riemannExt g (ζ, t)) =
      Function.update (fun ζ : ℂ => g (ζ, t)) 0
        (limUnder (𝓝[≠] (0 : ℂ)) (fun ζ : ℂ => g (ζ, t))) := by
  ext ζ
  by_cases hζ : ζ = 0
  · subst hζ; simp [riemannExt]
  · simp [riemannExt, hζ]

/-- One-variable slice extension: if `ζ ↦ g (ζ, t)` is holomorphic on `Metric.ball 0 δ \ {0}`
(`0 < δ`) and bounded on `Metric.ball 0 r \ {0}` (`0 < r ≤ δ`), then `ζ ↦ riemannExt g (ζ, t)` is
holomorphic on `Metric.ball 0 δ`. -/
theorem differentiableOn_riemannExt_slice {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {δ r M : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) {t : E} {g : ℂ × E → F}
    (hg : DifferentiableOn ℂ (fun ζ : ℂ => g (ζ, t)) (Metric.ball (0 : ℂ) δ \ {0}))
    (hbdd : ∀ ζ ∈ Metric.ball (0 : ℂ) r \ {0}, ‖g (ζ, t)‖ ≤ M) :
    DifferentiableOn ℂ (fun ζ : ℂ => riemannExt g (ζ, t)) (Metric.ball (0 : ℂ) δ) := by
  have hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ Metric.ball (0 : ℂ) δ \ {0} :=
    Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hrδ)
  have hBdd : BddAbove (norm ∘ (fun ζ : ℂ => g (ζ, t)) '' (Metric.ball (0 : ℂ) r \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hbdd ζ hζ
  have h0 : DifferentiableOn ℂ (fun ζ : ℂ => riemannExt g (ζ, t)) (Metric.ball (0 : ℂ) r) := by
    rw [riemannExt_slice_eq_update]
    exact Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 0 hr) (hg.mono hsub) hBdd
  intro ζ hζ
  by_cases hζ0 : ζ = 0
  · subst hζ0
    exact (h0.differentiableAt (Metric.ball_mem_nhds 0 hr)).differentiableWithinAt
  · have hmem : ζ ∈ Metric.ball (0 : ℂ) δ \ {0} := ⟨hζ, hζ0⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) δ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hdg : DifferentiableAt ℂ (fun w : ℂ => g (w, t)) ζ :=
      hg.differentiableAt (hopen.mem_nhds hmem)
    have hev : (fun w : ℂ => riemannExt g (w, t)) =ᶠ[𝓝 ζ] fun w : ℂ => g (w, t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun w hw => riemannExt_eq_of_ne g hw.2
    exact (hdg.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Parametric Riemann extension theorem under local boundedness near `{0} × D`. -/
theorem differentiableOn_riemannExt_of_localBdd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {δ : ℝ} {g : ℂ × E → F}
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hloc : 0 < δ → ∀ t₀ ∈ D, ∃ r ρ M : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < ρ ∧
      Metric.ball t₀ ρ ⊆ D ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r \ {0}, ∀ t ∈ Metric.ball t₀ ρ, ‖g (ζ, t)‖ ≤ M) :
    DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) := by
  by_cases hδ : 0 < δ
  · intro p₀ hp₀
    rcases p₀ with ⟨ζ₀, t₀⟩
    rcases hp₀ with ⟨hζ₀, ht₀⟩
    by_cases hζ0 : ζ₀ = 0
    · subst hζ0
      obtain ⟨r, ρ, M, hr, hrδ, hρ, hball_D, hM⟩ := hloc hδ t₀ ht₀
      set r' : ℝ := r / 2
      have hr' : 0 < r' := half_pos hr
      have hr'lt : r' < δ := by dsimp [r']; linarith
      have hopen_Uζ : IsOpen (Metric.ball (0 : ℂ) δ \ {0}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hsph_Uζ : Metric.sphere (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) δ \ {0} := by
        intro w hw
        rw [Metric.mem_sphere, dist_zero_right] at hw
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, hw]
          exact hr'lt
        · intro h0
          rw [h0, norm_zero] at hw
          linarith
      have hci_holo := differentiableOn_cauchyCircleIntegral_param hopen_Uζ hD hr' hsph_Uζ hg
      have hci_at : DifferentiableAt ℂ
          (fun p : ℂ × E =>
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, r'), (w - p.1)⁻¹ • g (w, p.2))
          (0, t₀) :=
        hci_holo.differentiableAt
          ((Metric.isOpen_ball.prod hD).mem_nhds ⟨Metric.mem_ball_self hr', ht₀⟩)
      have hev : riemannExt g =ᶠ[𝓝 (0, t₀)]
          fun p : ℂ × E =>
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, r'), (w - p.1)⁻¹ • g (w, p.2) := by
        refine Filter.eventually_of_mem
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
            ⟨Metric.mem_ball_self hr', Metric.mem_ball_self hρ⟩) ?_
        rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
        have htD : t ∈ D := hball_D ht
        have hg_slice : DifferentiableOn ℂ (fun w : ℂ => g (w, t)) (Metric.ball (0 : ℂ) δ \ {0}) :=
          hg.comp (differentiable_id.prodMk (differentiable_const t)).differentiableOn
            fun w hw => ⟨hw, htD⟩
        have hslice_ext : DifferentiableOn ℂ (fun w : ℂ => riemannExt g (w, t))
            (Metric.ball (0 : ℂ) δ) :=
          differentiableOn_riemannExt_slice hr hrδ hg_slice fun w hw => hM w hw t ht
        have hcball : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) δ :=
          Metric.closedBall_subset_ball hr'lt
        have hcl : DiffContOnCl ℂ (fun w : ℂ => riemannExt g (w, t)) (Metric.ball (0 : ℂ) r') :=
          ((hslice_ext.mono hcball).mono Metric.closure_ball_subset_closedBall).diffContOnCl
        have hcif := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl hζ hcl
        rw [← hcif]
        congr 1
        refine circleIntegral.integral_congr hr'.le fun w hw => ?_
        have hw_ne : w ≠ 0 := (hsph_Uζ hw).2
        rw [riemannExt_eq_of_ne g hw_ne]
      exact (hci_at.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hopen_prod : IsOpen ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
        (Metric.isOpen_ball.sdiff isClosed_singleton).prod hD
      have hmem : (ζ₀, t₀) ∈ (Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D := ⟨⟨hζ₀, hζ0⟩, ht₀⟩
      have hdg : DifferentiableAt ℂ g (ζ₀, t₀) := hg.differentiableAt (hopen_prod.mem_nhds hmem)
      have hev : riemannExt g =ᶠ[𝓝 (ζ₀, t₀)] g :=
        Filter.eventually_of_mem (hopen_prod.mem_nhds hmem) fun p hp => riemannExt_eq_of_ne g hp.1.2
      exact (hdg.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro p hp
    have hempty : Metric.ball (0 : ℂ) δ = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hδ)
    simp [hempty] at hp

/-- Parametric Riemann extension theorem under a global uniform norm bound on
`(Metric.ball 0 δ \ {0}) ×ˢ D`. -/
theorem differentiableOn_riemannExt_of_bdd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {δ : ℝ} {g : ℂ × E → F}
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ p ∈ (Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D, ‖g p‖ ≤ C) :
    DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) := by
  rcases hbdd with ⟨C, hC⟩
  refine differentiableOn_riemannExt_of_localBdd hD hg fun hδ t₀ ht₀ => ?_
  obtain ⟨ρ, hρ, hball_D⟩ := Metric.isOpen_iff.mp hD t₀ ht₀
  exact ⟨δ, ρ, C, hδ, le_rfl, hρ, hball_D, fun ζ hζ t ht => hC (ζ, t) ⟨hζ, hball_D ht⟩⟩

/-- Uniqueness of continuous extensions from `(Metric.ball 0 δ \ {0}) ×ˢ D` to
`Metric.ball 0 δ ×ˢ D` (valid for any `D : Set E` and any `δ : ℝ`). -/
theorem eqOn_of_continuousOn_puncturedBall_prod {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {D : Set E} {δ : ℝ} {G₁ G₂ : ℂ × E → F}
    (hG₁ : ContinuousOn G₁ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (hG₂ : ContinuousOn G₂ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (heq : Set.EqOn G₁ G₂ ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D)) :
    Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) δ ×ˢ D) := by
  rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
  by_cases hζ0 : ζ = 0
  · subst hζ0
    have hδ : 0 < δ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hc1 : ContinuousOn (fun w : ℂ => G₁ (w, t)) (Metric.ball (0 : ℂ) δ) :=
      hG₁.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hw, ht⟩
    have hc2 : ContinuousOn (fun w : ℂ => G₂ (w, t)) (Metric.ball (0 : ℂ) δ) :=
      hG₂.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hw, ht⟩
    have ht1 : Filter.Tendsto (fun w : ℂ => G₁ (w, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (G₁ (0, t))) :=
      (hc1.continuousAt (Metric.ball_mem_nhds 0 hδ)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun w : ℂ => G₂ (w, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (G₂ (0, t))) :=
      (hc2.continuousAt (Metric.ball_mem_nhds 0 hδ)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun w : ℂ => G₁ (w, t)) =ᶠ[𝓝[≠] (0 : ℂ)] fun w : ℂ => G₂ (w, t) := by
      change ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), G₁ (w, t) = G₂ (w, t)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw hne
      exact heq ⟨⟨hw, hne⟩, ht⟩
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  · exact heq ⟨⟨hζ, hζ0⟩, ht⟩

/-- Parametric Weierstrass / Taylor factorization by `ζ ^ (e + 1)`: if `G : ℂ × E → F` is
holomorphic on `Metric.ball 0 R ×ˢ D` (`0 < R`, `D` open) and vanishes to order at least `e` at
`ζ = 0` for every `t ∈ D`, then `h t := (e!)⁻¹ • iteratedDeriv e (fun ζ => G (ζ, t)) 0` is
holomorphic on `D` and there is a holomorphic map `r : ℂ × E → F` on `Metric.ball 0 R ×ˢ D`
such that `G (ζ, t) = ζ ^ e • h t + ζ ^ (e + 1) • r (ζ, t)` for all
`(ζ, t) ∈ Metric.ball 0 R ×ˢ D`. -/
theorem exists_holomorphic_pow_succ_factor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (e : ℕ)
    (hvan : ∀ t ∈ D, ∀ j < e, iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0 = 0) :
    let h : E → F := fun t => (e.factorial : ℂ)⁻¹ • iteratedDeriv e (fun ζ : ℂ => G (ζ, t)) 0
    DifferentiableOn ℂ h D ∧
    ∃ r : ℂ × E → F,
      DifferentiableOn ℂ r (Metric.ball (0 : ℂ) R ×ˢ D) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ D,
        G (ζ, t) = (ζ ^ e) • h t + (ζ ^ (e + 1)) • r (ζ, t) := by
  intro h
  have hh : DifferentiableOn ℂ h D :=
    (differentiableOn_iteratedDeriv_zero_param hD hR hG e).const_smul ((e.factorial : ℂ)⁻¹)
  refine ⟨hh, ?_⟩
  let q : ℂ × E → F := fun p => (p.1 ^ (e + 1))⁻¹ • (G p - (p.1 ^ e) • h p.2)
  have hq_holo : DifferentiableOn ℂ q ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) := by
    intro p hp
    have hp_ne : p.1 ≠ 0 := hp.1.2
    have hpow_ne : p.1 ^ (e + 1) ≠ 0 := pow_ne_zero (e + 1) hp_ne
    have hinv : DifferentiableWithinAt ℂ (fun x : ℂ × E => (x.1 ^ (e + 1))⁻¹)
        ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) p :=
      ((differentiableAt_fst.pow (e + 1)).inv hpow_ne).differentiableWithinAt
    have hG_at : DifferentiableWithinAt ℂ G ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) p :=
      hG.mono (Set.prod_mono Set.sdiff_subset Set.Subset.rfl) p hp
    have hpow_e : DifferentiableWithinAt ℂ (fun x : ℂ × E => x.1 ^ e)
        ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) p :=
      (differentiableAt_fst.pow e).differentiableWithinAt
    have hh_at : DifferentiableWithinAt ℂ (fun x : ℂ × E => h x.2)
        ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) p :=
      hh.comp differentiable_snd.differentiableOn (fun x hx => hx.2) p hp
    exact hinv.smul (hG_at.sub (hpow_e.smul hh_at))
  have hq_ext : DifferentiableOn ℂ (riemannExt q) (Metric.ball (0 : ℂ) R ×ˢ D) := by
    refine differentiableOn_riemannExt_of_localBdd hD hq_holo fun _ t₀ ht₀ => ?_
    have hmem₀ : (0, t₀) ∈ Metric.ball (0 : ℂ) R ×ˢ D := ⟨Metric.mem_ball_self hR, ht₀⟩
    have hopen_prod : IsOpen (Metric.ball (0 : ℂ) R ×ˢ D) := Metric.isOpen_ball.prod hD
    have hcont₀ : ContinuousAt G (0, t₀) := hG.continuousOn.continuousAt (hopen_prod.mem_nhds hmem₀)
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.isOpen_iff.mp hopen_prod (0, t₀) hmem₀
    obtain ⟨δ₂, hδ₂, hδ₂bd⟩ := Metric.continuousAt_iff.mp hcont₀ 1 one_pos
    set r₁ : ℝ := min δ₁ δ₂
    have hr₁ : 0 < r₁ := lt_min hδ₁ hδ₂
    have hr₁_sub : Metric.ball (0 : ℂ) r₁ ×ˢ Metric.ball t₀ r₁ ⊆ Metric.ball (0 : ℂ) R ×ˢ D := by
      intro p hp
      apply hδ₁sub
      rw [← ball_prod_same]
      exact Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _)) hp
    have hr₁_le : r₁ ≤ R := by
      by_contra hlt
      push Not at hlt
      have hmemR : ((R : ℂ), t₀) ∈ Metric.ball (0 : ℂ) r₁ ×ˢ Metric.ball t₀ r₁ := by
        refine ⟨?_, Metric.mem_ball_self hr₁⟩
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le]
        exact hlt
      have hmem' := (hr₁_sub hmemR).1
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le] at hmem'
      exact lt_irrefl R hmem'
    have hball_D : Metric.ball t₀ r₁ ⊆ D := fun t ht => by
      have hmem : ((0 : ℂ), t) ∈ Metric.ball (0 : ℂ) r₁ ×ˢ Metric.ball t₀ r₁ :=
        ⟨Metric.mem_ball_self hr₁, ht⟩
      exact (hr₁_sub hmem).2
    set M : ℝ := ‖G (0, t₀)‖ + 1
    have hM_nn : 0 ≤ M := by positivity
    have hG_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) r₁, ∀ t ∈ Metric.ball t₀ r₁, ‖G (ζ, t)‖ ≤ M := by
      intro ζ hζ t ht
      have hp' : dist (ζ, t) (0, t₀) < δ₂ := by
        rw [← Metric.mem_ball, ← ball_prod_same]
        exact Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _))
          (Metric.ball_subset_ball (min_le_right _ _)) ⟨hζ, ht⟩
      have hlt : dist (G (ζ, t)) (G (0, t₀)) < 1 := hδ₂bd hp'
      rw [dist_eq_norm] at hlt
      calc ‖G (ζ, t)‖ = ‖(G (ζ, t) - G (0, t₀)) + G (0, t₀)‖ := by abel_nf
        _ ≤ ‖G (ζ, t) - G (0, t₀)‖ + ‖G (0, t₀)‖ := norm_add_le _ _
        _ ≤ 1 + ‖G (0, t₀)‖ := add_le_add hlt.le le_rfl
        _ = M := add_comm _ _
    set r₀ : ℝ := r₁ / 2
    have hr₀ : 0 < r₀ := half_pos hr₁
    have hr₀_le : r₀ ≤ R := by dsimp [r₀]; linarith
    refine ⟨r₀, r₁, M / r₁ ^ (e + 1) * 2, hr₀, hr₀_le, hr₁, hball_D, fun ζ hζ t ht => ?_⟩
    have htD : t ∈ D := hball_D ht
    have hζ_ne : ζ ≠ 0 := hζ.2
    have hζ_lt_r₀ : ‖ζ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hζ.1
    have hζ_lt_r₁ : ‖ζ‖ < r₁ := by dsimp [r₀] at hζ_lt_r₀; linarith
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hζ_lt_r₁
    have hG_slice : DifferentiableOn ℂ (fun w : ℂ => G (w, t)) (Metric.ball (0 : ℂ) r₁) :=
      hG.comp (differentiable_id.prodMk (differentiable_const t)).differentiableOn
        fun w hw => ⟨Metric.ball_subset_ball hr₁_le hw, htD⟩
    have hG_slice_bd : ∀ w ∈ Metric.ball (0 : ℂ) r₁, ‖G (w, t)‖ ≤ M :=
      fun w hw => hG_bd w hw t ht
    let c : ℕ → F := fun j => (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun w : ℂ => G (w, t)) 0
    have hfull : HasSum (fun j : ℕ => ζ ^ j • c j) (G (ζ, t)) := by
      simpa [c] using hasSum_taylor_of_ball hr₁ hG_slice hζ_ball
    rw [← hasSum_nat_add_iff' (e + 1)] at hfull
    have hsum_range : ∑ j ∈ Finset.range (e + 1), ζ ^ j • c j = (ζ ^ e) • h t := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
        rw [Finset.mem_range] at hj
        simp [c, hvan t htD j hj]), zero_add]
    rw [hsum_range] at hfull
    have hq_sum : HasSum (fun k : ℕ => ζ ^ k • c (e + 1 + k)) (q (ζ, t)) := by
      have hpow_ne : ζ ^ (e + 1) ≠ 0 := pow_ne_zero (e + 1) hζ_ne
      have hs := hfull.const_smul (ζ ^ (e + 1))⁻¹
      refine hs.congr_fun fun k => ?_
      have hpow_eq : (ζ ^ (e + 1))⁻¹ * ζ ^ (e + 1 + k) = ζ ^ k := by
        rw [pow_add ζ (e + 1) k, inv_mul_cancel_left₀ hpow_ne]
      simp only [c, Nat.add_comm k (e + 1), smul_smul, ← mul_assoc, hpow_eq]
    have hterm_le : ∀ k : ℕ, ‖ζ ^ k • c (e + 1 + k)‖ ≤ (M / r₁ ^ (e + 1)) * (1 / 2 : ℝ) ^ k := by
      intro k
      have hcauchy := norm_iteratedDeriv_le_of_ball_div hr₁ hG_slice hG_slice_bd (e + 1 + k)
      have hfact_pos : (0 : ℝ) < ((e + 1 + k).factorial : ℝ) :=
        Nat.cast_pos.mpr (e + 1 + k).factorial_pos
      have hc_bd : ‖c (e + 1 + k)‖ ≤ M / r₁ ^ (e + 1 + k) := by
        dsimp [c]
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc (((e + 1 + k).factorial : ℝ)⁻¹) * ‖iteratedDeriv (e + 1 + k) (fun w => G (w, t)) 0‖
            ≤ (((e + 1 + k).factorial : ℝ)⁻¹) *
                (((e + 1 + k).factorial : ℝ) * M / r₁ ^ (e + 1 + k)) :=
              mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfact_pos.le)
          _ = M / r₁ ^ (e + 1 + k) := by
              field_simp [hfact_pos.ne', (pow_pos hr₁ (e + 1 + k)).ne']
      have hratio : ‖ζ‖ / r₁ ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ hr₁ (by norm_num : (0 : ℝ) < 2)]
        dsimp [r₀] at hζ_lt_r₀
        linarith
      rw [norm_smul, norm_pow]
      calc ‖ζ‖ ^ k * ‖c (e + 1 + k)‖
          ≤ ‖ζ‖ ^ k * (M / r₁ ^ (e + 1 + k)) :=
            mul_le_mul_of_nonneg_left hc_bd (pow_nonneg (norm_nonneg _) _)
        _ = (M / r₁ ^ (e + 1)) * (‖ζ‖ / r₁) ^ k := by
            rw [pow_add, div_pow]
            field_simp [(pow_pos hr₁ (e + 1)).ne', (pow_pos hr₁ k).ne']
        _ ≤ (M / r₁ ^ (e + 1)) * (1 / 2 : ℝ) ^ k := by
            gcongr
    have hgeom : HasSum (fun k : ℕ => (M / r₁ ^ (e + 1)) * (1 / 2 : ℝ) ^ k)
        ((M / r₁ ^ (e + 1)) * 2) := by
      have h := hasSum_geometric_two.mul_left (M / r₁ ^ (e + 1))
      simpa using h
    have hsumm : Summable (fun k : ℕ => ‖ζ ^ k • c (e + 1 + k)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
    rw [← hq_sum.tsum_eq]
    calc ‖∑' k : ℕ, ζ ^ k • c (e + 1 + k)‖
        ≤ ∑' k : ℕ, ‖ζ ^ k • c (e + 1 + k)‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' k : ℕ, (M / r₁ ^ (e + 1)) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum hterm_le hsumm hgeom.summable
      _ = M / r₁ ^ (e + 1) * 2 := hgeom.tsum_eq
  refine ⟨riemannExt q, hq_ext, ?_⟩
  have hRHS_holo : DifferentiableOn ℂ
      (fun p : ℂ × E => (p.1 ^ e) • h p.2 + (p.1 ^ (e + 1)) • riemannExt q p)
      (Metric.ball (0 : ℂ) R ×ˢ D) := by
    intro p hp
    have hpow_e : DifferentiableWithinAt ℂ (fun x : ℂ × E => x.1 ^ e)
        (Metric.ball (0 : ℂ) R ×ˢ D) p :=
      (differentiableAt_fst.pow e).differentiableWithinAt
    have hpow_e1 : DifferentiableWithinAt ℂ (fun x : ℂ × E => x.1 ^ (e + 1))
        (Metric.ball (0 : ℂ) R ×ˢ D) p :=
      (differentiableAt_fst.pow (e + 1)).differentiableWithinAt
    have hh_at : DifferentiableWithinAt ℂ (fun x : ℂ × E => h x.2)
        (Metric.ball (0 : ℂ) R ×ˢ D) p :=
      hh.comp differentiable_snd.differentiableOn (fun x hx => hx.2) p hp
    exact (hpow_e.smul hh_at).add (hpow_e1.smul (hq_ext p hp))
  have heq_punct : Set.EqOn G
      (fun p : ℂ × E => (p.1 ^ e) • h p.2 + (p.1 ^ (e + 1)) • riemannExt q p)
      ((Metric.ball (0 : ℂ) R \ {0}) ×ˢ D) := by
    intro p hp
    have hp_ne : p.1 ≠ 0 := hp.1.2
    have hpow_ne : p.1 ^ (e + 1) ≠ 0 := pow_ne_zero (e + 1) hp_ne
    dsimp only
    rw [riemannExt_eq_of_ne q hp_ne]
    simp only [q]
    rw [smul_inv_smul₀ hpow_ne]
    abel
  have heq_full := eqOn_of_continuousOn_puncturedBall_prod
    hG.continuousOn hRHS_holo.continuousOn heq_punct
  intro ζ hζ t ht
  exact heq_full ⟨hζ, ht⟩

end RiemannExtension

end Catlin.Standard.Holomorphic

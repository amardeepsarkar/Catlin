import Catlin.C83.W9b.FamilyStanding
import Catlin.C83.W9a.NormalCoords
import Catlin.Cited.W9Cauchy

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate Topology

namespace Catlin.C83.W9

/-- [c83:aux:W9-tangency] Asymptotic complex tangency bound `‖dg_{σ,n}(0)‖ ≤ τ(σ)` for a normalized family at `0` in normalized coordinates, with `τ(σ) → 0` along `Σ` when `η > 1`. -/
theorem tangency {n q : ℕ} (S : Setting n) {cStar R' : ℝ}
    (hnorm : IsNormalizedCoords S cStar)
    (hR'_pos : 0 < R')
    (hR'_Vr : Metric.closedBall (0 : Cn n) R' ⊆ S.Vr)
    (hR'_Nhd : Metric.closedBall (0 : Cn n) R' ⊆ S.Nhd)
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (hfam : NormalizedFamily 0 S.Vr S.r q S_idx gFam C₀ c₀ C₁ η) :
    let Mr : ℝ := constMr S.r R'
    let R0 : ℝ := constR0 R' cStar Mr
    (∀ {σ₀ : ℝ},
      (∀ σ' ∈ S_idx, σ' ≤ σ₀ →
        C87.manifoldImage gFam σ' ⊆ S.Vr ∧
          ∀ x ∈ Metric.ball (0 : Cn q) σ', |S.r (gFam σ' x)| ≤ C₁ * σ' ^ η) →
      ∀ σ ∈ S_idx, σ ≤ σ₀ → ‖gFam σ 0‖ + C₀ * σ < R0 →
        ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0‖ ≤
          tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ) ∧
    (1 < η →
      Filter.Tendsto
        (fun σ : ℝ => tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ)
        (𝓝[S_idx] (0 : ℝ)) (𝓝 0)) := by
  dsimp only
  set Mr : ℝ := constMr S.r R'
  set R0 : ℝ := constR0 R' cStar Mr
  have hcStar_pos : 0 < cStar := hnorm.cStar_pos
  have hMr_pos : 0 < Mr := constMr_pos S.r R'
  have hC₀_pos : 0 < C₀ := hfam.C₀_pos
  have hC₁_pos : 0 < C₁ := hfam.C₁_pos
  obtain ⟨_, _, hR3, hR4_tan, hR4_norm, _⟩ :=
    normalCoords.2 S hnorm hR'_pos hR'_Vr hR'_Nhd
  refine ⟨?_, ?_⟩
  · intro σ₀ hF4 σ hσ hle hball
    have hσ_pos : 0 < σ := hfam.σ_pos hσ
    have hF4_σ := hF4 σ hσ hle
    set wσ : Cn n := gFam σ 0
    have hwσ_mem_R0 : wσ ∈ Metric.closedBall (0 : Cn n) R0 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [mul_pos hC₀_pos hσ_pos]
    have hdiff_g : ∀ x ∈ Metric.ball (0 : Cn q) σ, DifferentiableAt ℂ (gFam σ) x :=
      fun x hx => (hfam.holo σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    -- Step 1: `‖g_σ(x) - w_σ‖ ≤ C₀ ‖x‖` on `B^q_σ(0)` and `g_σ(B^q_σ(0)) ⊆ B_{R₀}(0)`.
    have step1 :
        (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖gFam σ x - wσ‖ ≤ C₀ * ‖x‖) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) σ, gFam σ x ∈ Metric.ball (0 : Cn n) R0) := by
      have h1 : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖gFam σ x - wσ‖ ≤ C₀ * ‖x‖ := by
        intro x hx
        have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
        have hmvt := (convex_ball (0 : Cn q) σ).norm_image_sub_le_of_norm_fderiv_le
          hdiff_g (hfam.fderiv_le σ hσ) h0_mem hx
        simpa [wσ] using hmvt
      refine ⟨h1, fun x hx => ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hx_lt : ‖x‖ < σ := by simpa using hx
      have htri : ‖gFam σ x‖ ≤ ‖gFam σ x - wσ‖ + ‖wσ‖ := by
        simpa [sub_add_cancel] using norm_add_le (gFam σ x - wσ) wσ
      have hC₀x : C₀ * ‖x‖ < C₀ * σ := mul_lt_mul_of_pos_left hx_lt hC₀_pos
      linarith [h1 x hx]
    -- Steps 2–8a: bound along any unit vector `v ∈ ℂ^q`.
    have hunit : ∀ v : Cn q, ‖v‖ = 1 →
        ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ ≤
          tangencyTau n cStar Mr C₀ C₁ η ‖wσ‖ σ := by
      intro v hv
      have hmem_v : ∀ ζ ∈ Metric.ball (0 : ℂ) σ, ζ • v ∈ Metric.ball (0 : Cn q) σ := by
        intro ζ hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
        rw [norm_smul, hv, mul_one]
        exact hζ
      set H : ℂ → ℂ := fun ζ =>
        ∑ j : Fin n, dz j (cplx S.r) wσ * (gFam σ (ζ • v) j - wσ j)
      -- Step 2: `H` is holomorphic on `B_σ(0)`, `H(0) = 0`, and `H'(0)` is the normal-weighted derivative.
      have step2 :
          DifferentiableOn ℂ H (Metric.ball (0 : ℂ) σ) ∧
          H 0 = 0 ∧
          deriv H 0 = ∑ j : Fin n,
            dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v := by
        have hlin : ∀ ζ : ℂ, HasDerivAt (fun ξ : ℂ => ξ • v) v ζ := fun ζ => by
          simpa using (hasDerivAt_id ζ).smul_const v
        have hH_holo : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) σ) := by
          intro ζ hζ
          refine DifferentiableAt.differentiableWithinAt ?_
          refine DifferentiableAt.fun_sum fun j _ => ?_
          have hdg : DifferentiableAt ℂ (fun x : Cn q => gFam σ x j) (ζ • v) :=
            (EuclideanSpace.proj (𝕜 := ℂ) j).differentiableAt.comp (ζ • v)
              (hdiff_g (ζ • v) (hmem_v ζ hζ))
          have hcomp := (hdg.comp ζ (hlin ζ).differentiableAt).sub_const (wσ j)
          exact hcomp.const_mul (dz j (cplx S.r) wσ)
        have hH0 : H 0 = 0 := by
          simp [H, wσ]
        have hHderiv0 :
            deriv H 0 = ∑ j : Fin n,
              dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v := by
          have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
          have hterm : ∀ j : Fin n,
              HasDerivAt (fun ξ : ℂ => dz j (cplx S.r) wσ * (gFam σ (ξ • v) j - wσ j))
                (dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v) 0 := by
            intro j
            have hdg0 : DifferentiableAt ℂ (fun x : Cn q => gFam σ x j) 0 :=
              (EuclideanSpace.proj (𝕜 := ℂ) j).differentiableAt.comp 0 (hdiff_g 0 h0_mem)
            have hcomp : HasDerivAt (fun ξ : ℂ => gFam σ (ξ • v) j)
                (fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v) (0 : ℂ) :=
              hdg0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hlin (0 : ℂ)) (zero_smul ℂ v).symm
            exact (hcomp.sub_const (wσ j)).const_mul (dz j (cplx S.r) wσ)
          have hsum : HasDerivAt H
              (∑ j : Fin n, dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v) 0 :=
            HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
          exact hsum.deriv
        exact ⟨hH_holo, hH0, hHderiv0⟩
      -- Step 3: Taylor expansion of `r(g_σ(ζ v))` via `(R3)`.
      have step3 : ∀ ζ ∈ Metric.ball (0 : ℂ) σ,
          |S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re| ≤
            (1 / 2 : ℝ) * Mr * C₀ ^ 2 * ‖ζ‖ ^ 2 := by
        intro ζ hζ
        have hζv : ζ • v ∈ Metric.ball (0 : Cn q) σ := hmem_v ζ hζ
        have hg_mem_R0 : gFam σ (ζ • v) ∈ Metric.closedBall (0 : Cn n) R0 :=
          Metric.ball_subset_closedBall (step1.2 _ hζv)
        set h : Cn n := gFam σ (ζ • v) - wσ
        have hsum_eq : wσ + h = gFam σ (ζ • v) := by simp [h]
        have hR3_ζ := hR3 wσ hwσ_mem_R0 h (by simpa [hsum_eq] using hg_mem_R0)
        have hH_eq : ∑ j : Fin n, dz j (cplx S.r) wσ * h j = H ζ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [h]
        rw [hsum_eq, hH_eq] at hR3_ζ
        have hh_norm : ‖h‖ ≤ C₀ * ‖ζ‖ := by
          calc ‖h‖ = ‖gFam σ (ζ • v) - wσ‖ := rfl
            _ ≤ C₀ * ‖ζ • v‖ := step1.1 _ hζv
            _ = C₀ * ‖ζ‖ := by rw [norm_smul, hv, mul_one]
        have hsq : ‖h‖ ^ 2 ≤ (C₀ * ‖ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg h) hh_norm 2
        calc |S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re|
            ≤ (1 / 2 : ℝ) * Mr * ‖h‖ ^ 2 := hR3_ζ
          _ ≤ (1 / 2 : ℝ) * Mr * (C₀ * ‖ζ‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / 2 : ℝ) * Mr * C₀ ^ 2 * ‖ζ‖ ^ 2 := by ring
      -- Step 4: bound on `|Re H(ζ)|` for `‖ζ‖ = σ / 2`.
      have step4 : ∀ ζ ∈ Metric.sphere (0 : ℂ) (σ / 2),
          |(H ζ).re| ≤
            (1 / 2 : ℝ) * (C₁ * σ ^ η + C₁ * σ ^ η + (1 / 8 : ℝ) * Mr * C₀ ^ 2 * σ ^ 2) := by
        intro ζ hζ
        have hζ_norm : ‖ζ‖ = σ / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
        have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) σ := by
          rw [Metric.mem_ball, dist_zero_right, hζ_norm]
          linarith
        have hζv : ζ • v ∈ Metric.ball (0 : Cn q) σ := hmem_v ζ hζ_ball
        have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
        have hr1 : |S.r (gFam σ (ζ • v))| ≤ C₁ * σ ^ η := hF4_σ.2 (ζ • v) hζv
        have hr0 : |S.r wσ| ≤ C₁ * σ ^ η := by simpa [wσ] using hF4_σ.2 0 h0_mem
        have hrem : |S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re| ≤
            (1 / 8 : ℝ) * Mr * C₀ ^ 2 * σ ^ 2 := by
          have h3 := step3 ζ hζ_ball
          rw [hζ_norm] at h3
          linarith
        have h2re : 2 * |(H ζ).re| ≤
            |S.r (gFam σ (ζ • v))| + |S.r wσ| + |S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re| := by
          have hid : 2 * (H ζ).re =
              S.r (gFam σ (ζ • v)) - S.r wσ - (S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re) := by
            ring
          have hpos : (2 : ℝ) * |(H ζ).re| = |2 * (H ζ).re| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [hpos]
          conv_lhs => rw [hid]
          have h1 := abs_sub_le (S.r (gFam σ (ζ • v)) - S.r wσ) 0
            (S.r (gFam σ (ζ • v)) - S.r wσ - 2 * (H ζ).re)
          have h2 := abs_sub_le (S.r (gFam σ (ζ • v))) 0 (S.r wσ)
          simp only [sub_zero, zero_sub, abs_neg] at h1 h2
          linarith
        linarith
      -- Step 5: Fourier identities for `H` and `conj H` on `|ζ| = σ / 2`.
      have hdisc : Metric.closedBall (0 : ℂ) (σ / 2) ⊆ Metric.ball (0 : ℂ) σ :=
        Metric.closedBall_subset_ball (by linarith)
      have hs_pos : 0 < σ / 2 := half_pos hσ_pos
      have step5 :
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              H (((σ / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((θ : ℂ) * Complex.I)) =
            ((σ / 2 : ℝ) : ℂ) * deriv H 0 ∧
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              conj (H (((σ / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                Complex.exp (-((θ : ℂ) * Complex.I)) = 0 :=
        ⟨Catlin.Cited.w9Cauchy_fourierFirst_zero Metric.isOpen_ball hdisc step2.1 hs_pos le_rfl,
         Catlin.Cited.w9Cauchy_fourierConj_eq_zero_zero Metric.isOpen_ball hdisc step2.1 hs_pos le_rfl⟩
      -- Step 6: real-part Fourier identity and bound on `‖H'(0)‖`.
      have step6 :
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((2 * (H (((σ / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                Complex.exp (-((θ : ℂ) * Complex.I)) =
            ((σ / 2 : ℝ) : ℂ) * deriv H 0) ∧
          ‖deriv H 0‖ ≤ 4 * C₁ * σ ^ (η - 1) + (1 / 4 : ℝ) * Mr * C₀ ^ 2 * σ := by
        refine ⟨Catlin.Cited.w9Cauchy_fourierTwoRe_zero Metric.isOpen_ball hdisc step2.1 hs_pos le_rfl, ?_⟩
        have hcb := Catlin.Cited.w9Cauchy_norm_deriv_le_of_re_le_on_ball
          hs_pos (by linarith : σ / 2 < σ) step2.1 step4
        have heq : 2 * ((1 / 2 : ℝ) * (C₁ * σ ^ η + C₁ * σ ^ η + (1 / 8 : ℝ) * Mr * C₀ ^ 2 * σ ^ 2)) /
            (σ / 2) = 4 * C₁ * σ ^ (η - 1) + (1 / 4 : ℝ) * Mr * C₀ ^ 2 * σ := by
          rw [Real.rpow_sub hσ_pos, Real.rpow_one]
          field_simp [hσ_pos.ne']
          ring
        linarith
      -- Step 7: isolate the `n`-th component `dz S.normalIdx (cplx S.r) wσ * dg_{σ,n}(0) v`.
      have step7 :
          ‖dz S.normalIdx (cplx S.r) wσ‖ *
              ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ ≤
            ‖deriv H 0‖ + ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun j => dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v)
          (Finset.mem_univ S.normalIdx)
        have hiso : dz S.normalIdx (cplx S.r) wσ *
            fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v =
            deriv H 0 -
              ∑ j ∈ Finset.univ.erase S.normalIdx,
                dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v := by
          rw [step2.2.2, ← hsplit]
          ring
        have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
        have hterm_le : ∀ j ∈ Finset.univ.erase S.normalIdx,
            ‖dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ ≤
              Mr * C₀ * ‖wσ‖ := by
          intro j hj
          have hj_ne : j ≠ S.normalIdx := Finset.ne_of_mem_erase hj
          have hdz_j : ‖dz j (cplx S.r) wσ‖ ≤ Mr * ‖wσ‖ :=
            hR4_tan wσ hwσ_mem_R0 j hj_ne
          have hfd_j : fderiv ℂ (fun x : Cn q => gFam σ x j) 0 =
              (EuclideanSpace.proj (𝕜 := ℂ) j).comp (fderiv ℂ (gFam σ) 0) :=
            ((EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp 0
              (hdiff_g 0 h0_mem).hasFDerivAt).fderiv
          have hdg_j : ‖fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ ≤ C₀ := by
            rw [hfd_j, ContinuousLinearMap.comp_apply]
            have hcoord : ‖(fderiv ℂ (gFam σ) 0 v) j‖ ≤ ‖fderiv ℂ (gFam σ) 0 v‖ :=
              PiLp.norm_apply_le (fderiv ℂ (gFam σ) 0 v) j
            have hop : ‖fderiv ℂ (gFam σ) 0 v‖ ≤ ‖fderiv ℂ (gFam σ) 0‖ * ‖v‖ :=
              (fderiv ℂ (gFam σ) 0).le_opNorm v
            have hF1 : ‖fderiv ℂ (gFam σ) 0‖ ≤ C₀ := hfam.fderiv_le σ hσ 0 h0_mem
            rw [hv, mul_one] at hop
            exact hcoord.trans (hop.trans hF1)
          calc ‖dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖
              = ‖dz j (cplx S.r) wσ‖ * ‖fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ :=
                  norm_mul _ _
            _ ≤ (Mr * ‖wσ‖) * C₀ :=
                  mul_le_mul hdz_j hdg_j (norm_nonneg _) (by positivity)
            _ = Mr * C₀ * ‖wσ‖ := by ring
        have hsum_le :
            ‖∑ j ∈ Finset.univ.erase S.normalIdx,
                dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ ≤
              ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ := by
          calc ‖∑ j ∈ Finset.univ.erase S.normalIdx,
                  dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖
              ≤ ∑ j ∈ Finset.univ.erase S.normalIdx,
                  ‖dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.univ.erase S.normalIdx, Mr * C₀ * ‖wσ‖ :=
                  Finset.sum_le_sum hterm_le
            _ = ((Finset.univ.erase S.normalIdx).card : ℝ) * (Mr * C₀ * ‖wσ‖) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                  ring
        calc ‖dz S.normalIdx (cplx S.r) wσ‖ *
              ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖
            = ‖dz S.normalIdx (cplx S.r) wσ *
                fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ := (norm_mul _ _).symm
          _ = ‖deriv H 0 -
                ∑ j ∈ Finset.univ.erase S.normalIdx,
                  dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ := by
                rw [hiso]
          _ ≤ ‖deriv H 0‖ +
                ‖∑ j ∈ Finset.univ.erase S.normalIdx,
                  dz j (cplx S.r) wσ * fderiv ℂ (fun x : Cn q => gFam σ x j) 0 v‖ :=
                norm_sub_le _ _
          _ ≤ ‖deriv H 0‖ + ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ :=
                add_le_add le_rfl hsum_le
      have hdz_norm : cStar / 4 ≤ ‖dz S.normalIdx (cplx S.r) wσ‖ :=
        hR4_norm wσ hwσ_mem_R0
      have hmul : (cStar / 4) * ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ ≤
          4 * C₁ * σ ^ (η - 1) + (1 / 4 : ℝ) * Mr * C₀ ^ 2 * σ +
            ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ := by
        calc (cStar / 4) * ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖
            ≤ ‖dz S.normalIdx (cplx S.r) wσ‖ *
                ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ :=
                mul_le_mul_of_nonneg_right hdz_norm (norm_nonneg _)
          _ ≤ ‖deriv H 0‖ + ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ := step7
          _ ≤ (4 * C₁ * σ ^ (η - 1) + (1 / 4 : ℝ) * Mr * C₀ ^ 2 * σ) +
                ((n - 1 : ℕ) : ℝ) * Mr * C₀ * ‖wσ‖ :=
                add_le_add step6.2 le_rfl
      have hdiv := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 / cStar by positivity)
      have hLHS : (4 / cStar) * ((cStar / 4) *
          ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖) =
          ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ := by
        field_simp [hcStar_pos.ne']
      rw [hLHS] at hdiv
      simpa only [tangencyTau] using hdiv
    -- Step 8: divide by `c_* / 4` and take the operator norm over unit `v`.
    have step8 :
        ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0‖ ≤
          tangencyTau n cStar Mr C₀ C₁ η ‖wσ‖ σ := by
      have htau_nn : 0 ≤ tangencyTau n cStar Mr C₀ C₁ η ‖wσ‖ σ := by
        unfold tangencyTau
        have hrpow_nn : 0 ≤ σ ^ (η - 1) := Real.rpow_nonneg hσ_pos.le _
        positivity
      refine ContinuousLinearMap.opNorm_le_bound _ htau_nn fun u => ?_
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set v : Cn q := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hu_eq : u = ((‖u‖ : ℝ) : ℂ) • v := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne', Complex.ofReal_one,
          one_smul]
      calc ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 u‖
          = ‖((‖u‖ : ℝ) : ℂ) • fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ := by
              conv_lhs => rw [hu_eq, map_smul]
        _ = ‖u‖ * ‖fderiv ℂ (fun x : Cn q => gFam σ x S.normalIdx) 0 v‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
        _ ≤ ‖u‖ * tangencyTau n cStar Mr C₀ C₁ η ‖wσ‖ σ :=
              mul_le_mul_of_nonneg_left (hunit v hv) hu_pos.le
        _ = tangencyTau n cStar Mr C₀ C₁ η ‖wσ‖ σ * ‖u‖ := mul_comm _ _
    exact step8
  · -- Step 9: when `η > 1`, `τ(σ) → 0` as `S_idx ∋ σ → 0`.
    intro hη
    have step9 :
        Filter.Tendsto
          (fun σ : ℝ => tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ)
          (𝓝[S_idx] (0 : ℝ)) (𝓝 0) := by
      have hη_sub : 0 < η - 1 := sub_pos.mpr hη
      have ht_id : Filter.Tendsto (fun σ : ℝ => σ) (𝓝[S_idx] 0) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have ht_rpow : Filter.Tendsto (fun σ : ℝ => σ ^ (η - 1)) (𝓝[S_idx] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun σ : ℝ => σ ^ (η - 1)) 0 :=
          Real.continuousAt_rpow_const 0 (η - 1) (Or.inr hη_sub.le)
        simpa [Real.zero_rpow hη_sub.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have ht_w : Filter.Tendsto (fun σ : ℝ => ‖gFam σ 0‖) (𝓝[S_idx] 0) (𝓝 0) := by
        simpa using hfam.approaches.norm
      unfold tangencyTau
      have hsum := ((ht_rpow.const_mul (4 * C₁)).add
        (ht_id.const_mul ((1 / 4 : ℝ) * Mr * C₀ ^ 2))).add
        (ht_w.const_mul (((n - 1 : ℕ) : ℝ) * Mr * C₀))
      simpa using hsum.const_mul (4 / cStar)
    exact step9

end Catlin.C83.W9

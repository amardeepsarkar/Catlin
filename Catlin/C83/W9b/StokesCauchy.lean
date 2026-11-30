import Catlin.C83.W9b.Small
import Catlin.C83.W9b.DatumF
import Catlin.C83.W9b.Tube
import Catlin.C83.W9b.Cauchy1d
import Catlin.C83.W9c.AmpConstants
import Catlin.Cited.W9Stokes
import Catlin.Standard.Holomorphic.ExteriorCalculus
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate BigOperators

namespace Catlin.C83.W9

private theorem dzbarDir_fTilde_div {r₁ σ : ℝ} (_hr₁ : 0 < r₁) (hσ : 0 < σ) (w : ℂ) :
    dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) w / w =
      if w = 0 then 0 else ((deriv (eta0 r₁) (‖w‖ / σ) / (2 * σ * ‖w‖) : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    simp
  · simp only [hw, ↓reduceIte]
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
    have hd_h : HasDerivAt h (deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) (‖w‖ ^ 2) :=
      HasDerivAt.comp (h₂ := eta0 r₁) (‖w‖ ^ 2) hd_eta (hd_sqrt.div_const σ)
    have hF : HasFDerivAt (fun x : ℂ => h (‖x‖ ^ 2))
        ((deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) • (2 • innerSL ℝ w)) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := h) w hd_h (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hfun : (fun x : ℂ => ((eta0 r₁ (‖x‖ / σ) : ℝ) : ℂ)) =
        fun x => ((h (‖x‖ ^ 2) : ℝ) : ℂ) := by
      funext x
      simp only [hh, Real.sqrt_sq (norm_nonneg x)]
    have hG : HasFDerivAt (fun x : ℂ => ((h (‖x‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp
          ((deriv (eta0 r₁) (‖w‖ / σ) * (1 / (2 * ‖w‖) / σ)) • (2 • innerSL ℝ w))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hF
    set g : ℝ := deriv (eta0 r₁) (‖w‖ / σ) / (2 * σ * ‖w‖) with hg
    have hdz : dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) w =
        (g : ℂ) * w := by
      rw [dzbarDir, hfun, hG.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Complex.inner]
      apply Complex.ext <;> simp <;> rw [hg] <;> field_simp
    rw [hdz, mul_div_cancel_right₀ _ hw]

private noncomputable def scAlpha1d (r₁ σ : ℝ) (w : ℂ) : ℂ :=
  dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) w / w * (2 * Complex.I)

private theorem scAlpha1d_eq_zero_of_ge {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    {w : ℂ} (hw : r₁ * σ ≤ ‖w‖) : scAlpha1d r₁ σ w = 0 := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (mul_pos hr₁ hσ) hw
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  unfold scAlpha1d
  rw [dzbarDir_fTilde_div hr₁ hσ]
  simp only [hw_ne, ↓reduceIte]
  rw [deriv_eta0_eq_zero_of_ge hr₁ ((le_div_iff₀ hσ).mpr hw)]
  simp

private theorem scAlpha1d_eq_zero_of_le_half {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ)
    {w : ℂ} (hw : ‖w‖ ≤ r₁ * σ / 2) : scAlpha1d r₁ σ w = 0 := by
  unfold scAlpha1d
  rw [dzbarDir_fTilde_div hr₁ hσ]
  by_cases h0 : w = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [deriv_eta0_eq_zero_of_le_half hr₁ ((div_le_iff₀ hσ).mpr (by linarith))]
    simp

private theorem continuous_scAlpha1d {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ) :
    Continuous (scAlpha1d r₁ σ) := by
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (r₁ * σ / 2)
  let U₂ : Set ℂ := {w : ℂ | r₁ * σ / 4 < ‖w‖}
  have h1 : ContinuousOn (scAlpha1d r₁ σ) U₁ := by
    refine (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) U₁).congr fun w hw => ?_
    exact scAlpha1d_eq_zero_of_le_half hr₁ hσ
      (le_of_lt (by simpa [U₁, Metric.mem_ball, dist_zero_right] using hw))
  have h2_eq : Set.EqOn (scAlpha1d r₁ σ)
      (fun w : ℂ => ((deriv (eta0 r₁) (‖w‖ / σ) / (2 * σ * ‖w‖) : ℝ) : ℂ) * (2 * Complex.I)) U₂ := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    unfold scAlpha1d
    rw [dzbarDir_fTilde_div hr₁ hσ]
    simp only [hw_ne, ↓reduceIte]
  have h2 : ContinuousOn (scAlpha1d r₁ σ) U₂ := by
    have hnum : Continuous fun w : ℂ => deriv (eta0 r₁) (‖w‖ / σ) :=
      ((contDiff_eta0 r₁).continuous_deriv (by simp)).comp (continuous_norm.div_const σ)
    have hden : Continuous fun w : ℂ => 2 * σ * ‖w‖ :=
      continuous_const.mul continuous_norm
    have hdiv : ContinuousOn (fun w : ℂ => deriv (eta0 r₁) (‖w‖ / σ) / (2 * σ * ‖w‖)) U₂ :=
      hnum.continuousOn.div hden.continuousOn fun w hw => by
        have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hw
        positivity
    exact ((Complex.continuous_ofReal.continuousOn.comp hdiv (Set.mapsTo_univ _ _)).mul
      continuousOn_const).congr h2_eq
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : ‖w‖ < r₁ * σ / 2
  · exact h1.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa [U₁, Metric.mem_ball, dist_zero_right] using hw))
  · exact h2.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (by simp only [Set.mem_ofPred_eq]; linarith [mul_pos hr₁ hσ]))

private theorem scCauchy1d_ball {r₁ σ R : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ) (hR : r₁ * σ < R)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R)) :
    (∫ w in Metric.ball (0 : ℂ) R, H w * scAlpha1d r₁ σ w) =
      (-2 * (Real.pi : ℂ) * Complex.I) * H 0 := by
  have hfull := Catlin.C83.W9.cauchy1d hr₁ hσ Metric.isOpen_ball (Metric.closedBall_subset_ball hR) hH
  have hcompl : ∀ w : ℂ, w ∉ Metric.ball (0 : ℂ) R → H w * scAlpha1d r₁ σ w = 0 := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hw
    rw [scAlpha1d_eq_zero_of_ge hr₁ hσ (by linarith), mul_zero]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simpa [scAlpha1d, mul_assoc] using hfull

private def scPolyBall (m : ℕ) (R : ℝ) : Set (Cn m) :=
  {w | ∀ j : Fin m, ‖w j‖ < R}

private def scClosedPoly (m : ℕ) (R : ℝ) : Set (Cn m) :=
  {w | ∀ j : Fin m, ‖w j‖ ≤ R}

private theorem isOpen_scPolyBall (m : ℕ) (R : ℝ) : IsOpen (scPolyBall m R) := by
  have heq : scPolyBall m R = ⋂ j : Fin m, {w : Cn m | ‖w j‖ < R} := by
    ext w; simp [scPolyBall]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_norm.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) j)) continuous_const

private theorem isCompact_scClosedPoly (m : ℕ) (R : ℝ) : IsCompact (scClosedPoly m R) := by
  have hclosed : IsClosed (scClosedPoly m R) := by
    have heq : scClosedPoly m R = ⋂ j : Fin m, {w : Cn m | ‖w j‖ ≤ R} := by
      ext w; simp [scClosedPoly]
    rw [heq]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) j)) continuous_const
  have hsub : scClosedPoly m R ⊆ Metric.closedBall (0 : Cn m) (Real.sqrt (m : ℝ) * max R 0) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * max R 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc (∑ j : Fin m, ‖w j‖ ^ 2)
          ≤ ∑ _j : Fin m, (max R 0) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ((hw j).trans (le_max_left R 0)) 2
        _ = (m : ℝ) * (max R 0) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Real.sqrt (m : ℝ) * max R 0) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq
  exact (isCompact_closedBall (0 : Cn m) _).of_isClosed_subset hclosed hsub

private noncomputable def scCnOneEquiv : Cn 1 ≃ₗᵢ[ℝ] ℂ where
  toFun u := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := Cn.mk fun _ => z
  left_inv u := by apply Cn.ext; intro j; fin_cases j; rfl
  right_inv _ := rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖u 0‖ ^ 2 = ‖u‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    simp

private noncomputable def scCnOneSymmCLM : ℂ →L[ℂ] Cn 1 :=
  ({ toFun := fun z => Cn.mk fun _ => z
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : ℂ →ₗ[ℂ] Cn 1).toContinuousLinearMap

private noncomputable def scSplitCn (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × Cn m) where
  toFun u := WithLp.toLp 2 (u 0, Cn.mk fun i : Fin m => u i.succ)
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply Cn.ext; intro i; rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply Cn.ext; intro i; rfl
  invFun y := Cn.mk (Fin.cons y.ofLp.1 fun i : Fin m => y.ofLp.2 i)
  left_inv u := by
    apply Cn.ext; intro j
    induction j using Fin.cases with
    | zero => simp
    | succ i => simp
  right_inv y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · apply Cn.ext; intro i; simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_succ]

private noncomputable def scSplitSymmCLM (m : ℕ) : (ℂ × Cn m) →L[ℂ] Cn (m + 1) :=
  ({ toFun := fun p => Cn.mk (Fin.cons p.1 fun i : Fin m => p.2 i)
     map_add' := fun p q => by
       apply Cn.ext; intro j
       induction j using Fin.cases <;> simp
     map_smul' := fun c p => by
       apply Cn.ext; intro j
       induction j using Fin.cases <;> simp } : (ℂ × Cn m) →ₗ[ℂ] Cn (m + 1)).toContinuousLinearMap

private theorem scCauchy_polyBall {r₁ σ R : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ) (hR : r₁ * σ < R) :
    ∀ (r : ℕ) {H : Cn (r + 1) → ℂ},
      DifferentiableOn ℂ H (scPolyBall (r + 1) R) →
        (∫ w' in scPolyBall (r + 1) R, H w' * ∏ j : Fin (r + 1), scAlpha1d r₁ σ (w' j)) =
          (-2 * (Real.pi : ℂ) * Complex.I) ^ (r + 1) * H 0
  | 0, H, hH => by
    let e := scCnOneEquiv
    have hmp : MeasureTheory.MeasurePreserving e := e.measurePreserving
    have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have hpre : e ⁻¹' Metric.ball (0 : ℂ) R = scPolyBall 1 R := by
      ext u
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, scPolyBall, Set.mem_ofPred_eq]
      exact ⟨fun h j => by fin_cases j; exact h, fun h => h 0⟩
    have hcongr : (fun u : Cn 1 => H u * ∏ j : Fin 1, scAlpha1d r₁ σ (u j)) =
        fun u => (fun z : ℂ => H (scCnOneSymmCLM z) * scAlpha1d r₁ σ z) (e u) := by
      funext u
      rw [Fin.prod_univ_one]
      have hu : scCnOneSymmCLM (e u) = u := e.left_inv u
      conv_lhs => rw [← hu]
      rfl
    rw [hcongr, ← hpre, hmp.setIntegral_preimage_emb hemb
      (fun z : ℂ => H (scCnOneSymmCLM z) * scAlpha1d r₁ σ z) (Metric.ball (0 : ℂ) R)]
    have hH1 : DifferentiableOn ℂ (fun z : ℂ => H (scCnOneSymmCLM z)) (Metric.ball (0 : ℂ) R) := by
      refine hH.comp scCnOneSymmCLM.differentiable.differentiableOn fun z hz => ?_
      intro j
      change ‖z‖ < R
      rw [← dist_zero_right]
      exact Metric.mem_ball.mp hz
    rw [scCauchy1d_ball hr₁ hσ hR hH1]
    simp [scCnOneSymmCLM]
  | r + 1, H, hH => by
    have ih := fun {H' : Cn (r + 1) → ℂ} (hH' : DifferentiableOn ℂ H' (scPolyBall (r + 1) R)) =>
      scCauchy_polyBall hr₁ hσ hR r hH'
    let e1 := scSplitCn (r + 1)
    let e2 := (MeasurableEquiv.toLp 2 (ℂ × Cn (r + 1))).symm
    let e : Cn (r + 2) ≃ᵐ ℂ × Cn (r + 1) := e1.toHomeomorph.toMeasurableEquiv.trans e2
    have hmp : MeasureTheory.MeasurePreserving e :=
      (WithLp.volume_preserving_ofLp ℂ (Cn (r + 1))).comp e1.measurePreserving
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    let S : Set (ℂ × Cn (r + 1)) := Metric.ball (0 : ℂ) R ×ˢ scPolyBall (r + 1) R
    have hpre : e ⁻¹' S = scPolyBall (r + 2) R := by
      ext u
      simp only [Set.mem_preimage, S, Set.mem_prod, Metric.mem_ball, dist_zero_right, scPolyBall,
        Set.mem_ofPred_eq, Fin.forall_fin_succ]
      rfl
    have he_symm_eq : ∀ p : ℂ × Cn (r + 1), e.symm p = scSplitSymmCLM (r + 1) p := fun _ => rfl
    let g : ℂ × Cn (r + 1) → ℂ := fun p =>
      H (scSplitSymmCLM (r + 1) p) * scAlpha1d r₁ σ p.1 * ∏ i : Fin (r + 1), scAlpha1d r₁ σ (p.2 i)
    have hcongr : (fun u : Cn (r + 2) => H u * ∏ j : Fin (r + 2), scAlpha1d r₁ σ (u j)) =
        fun u => g (e u) := by
      funext u
      have hu : scSplitSymmCLM (r + 1) (e u) = u := by
        rw [← he_symm_eq]; exact e.symm_apply_apply u
      dsimp only [g]
      rw [hu, Fin.prod_univ_succ]
      have h0 : (e u).1 = u 0 := rfl
      have htail : ∀ i : Fin (r + 1), (e u).2 i = u i.succ := fun _ => rfl
      rw [h0]
      simp_rw [htail]
      ring
    rw [hcongr, ← hpre, hmp.setIntegral_preimage_emb hemb]
    let K : Set (ℂ × Cn (r + 1)) := Metric.closedBall (0 : ℂ) (r₁ * σ) ×ˢ scClosedPoly (r + 1) (r₁ * σ)
    have hK_comp : IsCompact K := (isCompact_closedBall 0 _).prod (isCompact_scClosedPoly (r + 1) _)
    have hK_sub : K ⊆ S := by
      rintro ⟨ζ, w''⟩ ⟨hζ, hw''⟩
      exact ⟨Metric.closedBall_subset_ball hR hζ, fun i => lt_of_le_of_lt (hw'' i) hR⟩
    have hmaps_S : Set.MapsTo (scSplitSymmCLM (r + 1)) S (scPolyBall (r + 2) R) := by
      rintro ⟨ζ, w''⟩ ⟨hζ, hw''⟩ j
      induction j using Fin.cases with
      | zero => simpa [scSplitSymmCLM] using hζ
      | succ i => simpa [scSplitSymmCLM] using hw'' i
    have hg_cont : ContinuousOn g K := by
      have hgS : ContinuousOn g S := by
        have hH_cont : ContinuousOn (fun p => H (scSplitSymmCLM (r + 1) p)) S :=
          hH.continuousOn.comp (scSplitSymmCLM (r + 1)).continuous.continuousOn hmaps_S
        have ha1 : Continuous fun p : ℂ × Cn (r + 1) => scAlpha1d r₁ σ p.1 :=
          (continuous_scAlpha1d hr₁ hσ).comp continuous_fst
        have ha2 : Continuous fun p : ℂ × Cn (r + 1) => ∏ i : Fin (r + 1), scAlpha1d r₁ σ (p.2 i) :=
          continuous_finsetProd Finset.univ fun i _ =>
            (continuous_scAlpha1d hr₁ hσ).comp
              ((PiLp.continuous_apply 2 (fun _ : Fin (r + 1) => ℂ) i).comp continuous_snd)
        exact (hH_cont.mul ha1.continuousOn).mul ha2.continuousOn
      exact hgS.mono hK_sub
    have hg_zero : ∀ p : ℂ × Cn (r + 1), p ∉ K → g p = 0 := by
      rintro ⟨ζ, w''⟩ hp
      simp only [K, Set.mem_prod, Metric.mem_closedBall, dist_zero_right, scClosedPoly,
        Set.mem_ofPred_eq, not_and, not_forall, not_le] at hp
      by_cases hζ : r₁ * σ < ‖ζ‖
      · dsimp only [g]
        rw [scAlpha1d_eq_zero_of_ge hr₁ hσ hζ.le, mul_zero, zero_mul]
      · push Not at hζ
        obtain ⟨i, hi⟩ := hp hζ
        dsimp only [g]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (scAlpha1d_eq_zero_of_ge hr₁ hσ hi.le), mul_zero]
    have hg_int_glob : MeasureTheory.Integrable g :=
      (hg_cont.integrableOn_compact hK_comp).integrable_of_forall_notMem_eq_zero hg_zero
    have hg_int : MeasureTheory.IntegrableOn g S := hg_int_glob.integrableOn
    change ∫ p in Metric.ball (0 : ℂ) R ×ˢ scPolyBall (r + 1) R, g p ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
    rw [MeasureTheory.setIntegral_prod g hg_int]
    have hinner : ∀ ζ ∈ Metric.ball (0 : ℂ) R,
        (∫ w'' in scPolyBall (r + 1) R, g (ζ, w'')) =
          (-2 * (Real.pi : ℂ) * Complex.I) ^ (r + 1) *
            (H (scSplitSymmCLM (r + 1) (ζ, 0)) * scAlpha1d r₁ σ ζ) := by
      intro ζ hζ
      have hfactor : (∫ w'' in scPolyBall (r + 1) R, g (ζ, w'')) =
          ∫ w'' in scPolyBall (r + 1) R,
            (H (scSplitSymmCLM (r + 1) (ζ, w'')) * ∏ i : Fin (r + 1), scAlpha1d r₁ σ (w'' i)) *
              scAlpha1d r₁ σ ζ := by
        refine MeasureTheory.setIntegral_congr_fun (isOpen_scPolyBall (r + 1) R).measurableSet fun w'' _ => ?_
        dsimp only [g]
        ring
      rw [hfactor, MeasureTheory.integral_mul_const]
      have hH_slice : DifferentiableOn ℂ (fun w'' : Cn (r + 1) => H (scSplitSymmCLM (r + 1) (ζ, w'')))
          (scPolyBall (r + 1) R) := by
        have hlin : Differentiable ℂ fun w'' : Cn (r + 1) => scSplitSymmCLM (r + 1) (ζ, w'') :=
          (scSplitSymmCLM (r + 1)).differentiable.comp
            ((differentiable_const ζ).prodMk differentiable_id)
        refine hH.comp hlin.differentiableOn fun w'' hw'' => hmaps_S ⟨hζ, hw''⟩
      rw [ih hH_slice]
      ring
    rw [MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet hinner,
      MeasureTheory.integral_const_mul]
    have hH_base : DifferentiableOn ℂ (fun ζ : ℂ => H (scSplitSymmCLM (r + 1) (ζ, 0)))
        (Metric.ball (0 : ℂ) R) := by
      have hlin : Differentiable ℂ fun ζ : ℂ => scSplitSymmCLM (r + 1) (ζ, 0) :=
        (scSplitSymmCLM (r + 1)).differentiable.comp
          (differentiable_id.prodMk (differentiable_const (0 : Cn (r + 1))))
      refine hH.comp hlin.differentiableOn fun ζ hζ => hmaps_S ⟨hζ, fun _ => by simp; linarith [mul_pos hr₁ hσ]⟩
    rw [scCauchy1d_ball hr₁ hσ hR hH_base]
    have h0_eq : scSplitSymmCLM (r + 1) (0, 0) = 0 := map_zero _
    rw [h0_eq, pow_succ]
    ring

private theorem scCauchy_polyBall_pos {q : ℕ} (hq : 1 ≤ q) {r₁ σ R : ℝ}
    (hr₁ : 0 < r₁) (hσ : 0 < σ) (hR : r₁ * σ < R)
    {H : Cn q → ℂ} (hH : DifferentiableOn ℂ H (scPolyBall q R)) :
    (∫ w' in scPolyBall q R, H w' * ∏ j : Fin q, scAlpha1d r₁ σ (w' j)) =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ q * H 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact scCauchy_polyBall hr₁ hσ hR r hH

private noncomputable def dzDzbarRowFn (m : ℕ) (a : Fin (2 * m)) : Cn m →L[ℝ] ℂ :=
  if ha : a.val < m then
    Catlin.Standard.Holomorphic.dzAltForm ⟨a.val, ha⟩
  else
    Catlin.Standard.Holomorphic.dzbarAltForm ⟨a.val - m, by omega⟩

private noncomputable def realBasisVec (m : ℕ) (b : Fin (2 * m)) : Cn m :=
  if b.val % 2 = 0 then Cn.e ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
  else Complex.I • Cn.e ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩

private theorem dzDzbarRowFn_realBasisVec (m : ℕ) (a b : Fin (2 * m)) :
    dzDzbarRowFn m a (realBasisVec m b) =
      if a.val < m then
        if b.val = 2 * a.val then (1 : ℂ)
        else if b.val = 2 * a.val + 1 then Complex.I else 0
      else
        if b.val = 2 * (a.val - m) then (1 : ℂ)
        else if b.val = 2 * (a.val - m) + 1 then -Complex.I else 0 := by
  by_cases ha : a.val < m <;> by_cases hb : b.val % 2 = 0
  · simp only [dzDzbarRowFn, realBasisVec, ha, hb, ↓reduceDIte, ↓reduceIte,
      Catlin.Standard.Holomorphic.dzAltForm_apply, Cn.e_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [dzDzbarRowFn, realBasisVec, ha, hb, ↓reduceDIte, ↓reduceIte,
      Catlin.Standard.Holomorphic.dzAltForm_apply, PiLp.smul_apply, smul_eq_mul,
      Cn.e_apply, Fin.ext_iff]
    split_ifs <;> first | (simp; done) | (exfalso; omega)
  · simp only [dzDzbarRowFn, realBasisVec, ha, hb, ↓reduceDIte, ↓reduceIte,
      Catlin.Standard.Holomorphic.dzbarAltForm_apply, Cn.e_apply, Fin.ext_iff]
    split_ifs <;> first | (simp; done) | (exfalso; omega)
  · simp only [dzDzbarRowFn, realBasisVec, ha, hb, ↓reduceDIte, ↓reduceIte,
      Catlin.Standard.Holomorphic.dzbarAltForm_apply, PiLp.smul_apply, smul_eq_mul,
      Cn.e_apply, Fin.ext_iff]
    split_ifs <;> first | (simp [Complex.conj_I]; done) | (exfalso; omega)

private theorem det_dzDzbarRowFn_realBasisVec : ∀ m : ℕ,
    (-1 : ℂ) ^ m *
      (Matrix.of fun a b : Fin (2 * m) => dzDzbarRowFn m a (realBasisVec m b)).det =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * (2 * Complex.I) ^ m
  | 0 => by
    simp [Matrix.det_isEmpty]
  | m + 1 => by
    have ih := det_dzDzbarRowFn_realBasisVec m
    let M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ :=
      Matrix.of fun a b => dzDzbarRowFn (m + 1) a (realBasisVec (m + 1) b)
    let M0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
      Matrix.of fun a b => dzDzbarRowFn m a (realBasisVec m b)
    have hcol0 : ∀ a : Fin (2 * (m + 1)),
        M a 0 = if a.val = 0 ∨ a.val = m + 1 then (1 : ℂ) else 0 := by
      intro a
      change dzDzbarRowFn (m + 1) a (realBasisVec (m + 1) 0) = _
      rw [dzDzbarRowFn_realBasisVec]
      simp only [Fin.val_zero]
      by_cases ha0 : a.val = 0
      · simp [ha0]
      · by_cases ham : a.val = m + 1
        · simp [ham]
        · split_ifs <;> first | rfl | (exfalso; omega)
    have hcol1 : ∀ a : Fin (2 * (m + 1)),
        M a 1 = if a.val = 0 then Complex.I else if a.val = m + 1 then -Complex.I else 0 := by
      intro a
      change dzDzbarRowFn (m + 1) a (realBasisVec (m + 1) 1) = _
      rw [dzDzbarRowFn_realBasisVec]
      have h1 : (1 : Fin (2 * (m + 1))).val = 1 := by
        simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
      rw [h1]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hrest : ∀ (a : Fin (2 * (m + 1))) (b a' : Fin (2 * m)),
        ((a.val < m + 1 ∧ a.val = a'.val + 1 ∧ a'.val < m) ∨
         (m + 2 ≤ a.val ∧ a.val = a'.val + 2 ∧ m ≤ a'.val)) →
          M a b.succ.succ = M0 a' b := by
      intro a b a' ha'
      change dzDzbarRowFn (m + 1) a (realBasisVec (m + 1) b.succ.succ) =
        dzDzbarRowFn m a' (realBasisVec m b)
      rw [dzDzbarRowFn_realBasisVec, dzDzbarRowFn_realBasisVec]
      have hb2 : b.succ.succ.val = b.val + 2 := by simp [Fin.val_succ]
      rw [hb2]
      rcases ha' with ⟨ha_lt, ha_eq, ha'_lt⟩ | ⟨ha_ge, ha_eq, ha'_ge⟩
      · have h1 : b.val + 2 = 2 * a.val ↔ b.val = 2 * a'.val := by omega
        have h2 : b.val + 2 = 2 * a.val + 1 ↔ b.val = 2 * a'.val + 1 := by omega
        simp only [ha_lt, ↓reduceIte, ha'_lt, h1, h2]
      · have ha_not : ¬ a.val < m + 1 := by omega
        have ha'_not : ¬ a'.val < m := by omega
        have h1 : b.val + 2 = 2 * (a.val - (m + 1)) ↔ b.val = 2 * (a'.val - m) := by omega
        have h2 : b.val + 2 = 2 * (a.val - (m + 1)) + 1 ↔ b.val = 2 * (a'.val - m) + 1 := by omega
        simp only [ha_not, ↓reduceIte, ha'_not, h1, h2]
    let iM : Fin (2 * (m + 1)) := ⟨m + 1, by omega⟩
    have h0ne : (0 : Fin (2 * (m + 1))) ≠ iM := by
      intro h; have := congrArg Fin.val h; simp [iM] at this
    have hM_exp : M.det =
        (M.submatrix (0 : Fin (2 * (m + 1))).succAbove Fin.succ).det +
          (-1 : ℂ) ^ (m + 1) * (M.submatrix iM.succAbove Fin.succ).det := by
      rw [Matrix.det_succ_column_zero]
      change (∑ i : Fin (2 * (m + 1)),
            (-1 : ℂ) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * (m + 1))))]
      have h0val : M 0 0 = 1 := by rw [hcol0 0]; simp
      rw [h0val, Fin.val_zero, pow_zero, one_mul, one_mul]
      congr 1
      rw [Finset.sum_eq_single iM]
      · have hMval : M iM 0 = 1 := by rw [hcol0 iM]; simp [iM]
        rw [hMval]; simp [iM]
      · intro i hi hne
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hval0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hvalM : i.val ≠ m + 1 := fun h => hne (Fin.ext h)
        have hival : M i 0 = 0 := by rw [hcol0 i]; simp [hval0, hvalM]
        rw [hival, mul_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ _⟩))
    let S1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
      M.submatrix (0 : Fin (2 * (m + 1))).succAbove Fin.succ
    let S2 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
      M.submatrix iM.succAbove Fin.succ
    let jM : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hS1_col0 : ∀ a : Fin (2 * m + 1),
        S1 a 0 = if a = jM then -Complex.I else 0 := by
      intro a
      dsimp only [S1, Matrix.submatrix_apply]
      rw [show (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * (m + 1))) from rfl, hcol1]
      have hsuc : ((0 : Fin (2 * (m + 1))).succAbove a).val = a.val + 1 := by
        simp [Fin.succAbove]
      rw [hsuc]
      have hne0 : a.val + 1 ≠ 0 := by omega
      have heqM : a.val + 1 = m + 1 ↔ a = jM := by
        rw [Fin.ext_iff]; dsimp [jM]; omega
      simp only [hne0, ↓reduceIte, heqM]
    have hS2_col0 : ∀ a : Fin (2 * m + 1),
        S2 a 0 = if a = 0 then Complex.I else 0 := by
      intro a
      dsimp only [S2, Matrix.submatrix_apply]
      rw [show (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * (m + 1))) from rfl, hcol1]
      by_cases ha0 : a = 0
      · subst ha0
        have hs0 : iM.succAbove 0 = 0 := by
          rw [Fin.succAbove_of_castSucc_lt]
          · ext; simp
          · simp [Fin.lt_def, iM]
        rw [hs0]
        simp
      · have hne0 : (iM.succAbove a).val ≠ 0 := by
          have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 (Fin.ext h)
          by_cases hlt : a.castSucc < iM
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt), Fin.val_succ]; omega
        have hneM : (iM.succAbove a).val ≠ m + 1 := by
          intro h
          exact Fin.succAbove_ne iM a (Fin.ext (by dsimp [iM]; exact h))
        simp only [ha0, ↓reduceIte, hne0, hneM]
    have hS1_det : S1.det = (-1 : ℂ) ^ m * (-Complex.I) * M0.det := by
      rw [Matrix.det_succ_column_zero]
      change (∑ i : Fin (2 * m + 1),
          (-1 : ℂ) ^ (i : ℕ) * S1 i 0 * (S1.submatrix i.succAbove Fin.succ).det) = _
      rw [Finset.sum_eq_single jM]
      · have hsub1 : S1.submatrix jM.succAbove Fin.succ = M0 := by
          ext a b
          dsimp only [S1, Matrix.submatrix_apply]
          rw [show (Fin.succ b).succ = b.succ.succ from rfl]
          have hpair :
              (((0 : Fin (2 * (m + 1))).succAbove (jM.succAbove a)).val < m + 1 ∧
                ((0 : Fin (2 * (m + 1))).succAbove (jM.succAbove a)).val = a.val + 1 ∧ a.val < m) ∨
              (m + 2 ≤ ((0 : Fin (2 * (m + 1))).succAbove (jM.succAbove a)).val ∧
                ((0 : Fin (2 * (m + 1))).succAbove (jM.succAbove a)).val = a.val + 2 ∧ m ≤ a.val) := by
            by_cases ha : a.val < m
            · left
              have hlt : a.castSucc < jM := by simp [Fin.lt_def, jM, ha]
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_zero,
                Fin.val_succ, Fin.val_castSucc]
              omega
            · right
              have hle : jM ≤ a.castSucc := by simp [Fin.le_def, jM]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_zero,
                Fin.val_succ, Fin.val_succ]
              omega
          exact hrest _ b a hpair
        rw [hsub1, hS1_col0 jM]
        simp [jM]
      · intro a _ hne
        rw [hS1_col0 a]
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ jM))
    have hS2_det : S2.det = Complex.I * M0.det := by
      rw [Matrix.det_succ_column_zero]
      change (∑ i : Fin (2 * m + 1),
          (-1 : ℂ) ^ (i : ℕ) * S2 i 0 * (S2.submatrix i.succAbove Fin.succ).det) = _
      rw [Finset.sum_eq_single 0]
      · have hsub2 : S2.submatrix (0 : Fin (2 * m + 1)).succAbove Fin.succ = M0 := by
          ext a b
          dsimp only [S2, Matrix.submatrix_apply]
          rw [show (Fin.succ b).succ = b.succ.succ from rfl]
          have hpair :
              ((iM.succAbove ((0 : Fin (2 * m + 1)).succAbove a)).val < m + 1 ∧
                (iM.succAbove ((0 : Fin (2 * m + 1)).succAbove a)).val = a.val + 1 ∧ a.val < m) ∨
              (m + 2 ≤ (iM.succAbove ((0 : Fin (2 * m + 1)).succAbove a)).val ∧
                (iM.succAbove ((0 : Fin (2 * m + 1)).succAbove a)).val = a.val + 2 ∧ m ≤ a.val) := by
            by_cases ha : a.val < m
            · left
              have hlt : ((0 : Fin (2 * m + 1)).succAbove a).castSucc < iM := by
                simp [Fin.lt_def, iM, ha]
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc,
                Fin.succAbove_zero, Fin.val_succ]
              omega
            · right
              have hle : iM ≤ ((0 : Fin (2 * m + 1)).succAbove a).castSucc := by
                simp [Fin.le_def, iM]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ,
                Fin.succAbove_zero, Fin.val_succ]
              omega
          exact hrest _ b a hpair
        rw [hsub2, hS2_col0 0]
        simp
      · intro a _ hne
        rw [hS2_col0 a]
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))
    have hrec : M.det = (-1 : ℂ) ^ m * (-2 * Complex.I) * M0.det := by
      rw [hM_exp]
      change S1.det + (-1 : ℂ) ^ (m + 1) * S2.det = _
      rw [hS1_det, hS2_det, pow_succ]
      ring
    have hexp : (m + 1) * (m + 1 - 1) / 2 = m + m * (m - 1) / 2 := by
      rcases m with _ | k
      · simp
      · have hk : (k + 1 + 1) * (k + 1 + 1 - 1) = 2 * (k + 1) + (k + 1) * (k + 1 - 1) := by
          simp only [Nat.add_sub_cancel]; ring
        rw [hk, Nat.mul_add_div zero_lt_two]
    change (-1 : ℂ) ^ (m + 1) * M.det = _
    rw [hrec]
    have hlhs : (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (-2 * Complex.I) * M0.det) =
        (-1 : ℂ) ^ m * (2 * Complex.I) * ((-1 : ℂ) ^ m * M0.det) := by
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (-2 * Complex.I) * M0.det)
          = (-1 : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (-2 * Complex.I) * M0.det := by
              rw [pow_succ]; ring
        _ = (2 * Complex.I) * M0.det := by rw [hsq]; ring
        _ = (-1 : ℂ) ^ m * (2 * Complex.I) * ((-1 : ℂ) ^ m * M0.det) := by
              calc (2 * Complex.I) * M0.det
                  = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (2 * Complex.I) * M0.det := by
                      rw [hsq, one_mul]
                _ = (-1 : ℂ) ^ m * (2 * Complex.I) * ((-1 : ℂ) ^ m * M0.det) := by ring
    rw [hlhs, ih, hexp, pow_add, pow_succ]
    ring

private theorem finRotate_val {N : ℕ} (hN : 0 < N) (x : Fin N) :
    (finRotate N x).val = (x.val + 1) % N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have hne : x.val ≠ m := fun hv => h (Fin.ext hv)
    have hlt := x.isLt
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem finRotate_pow_val : ∀ (k N : ℕ), 0 < N → ∀ a : Fin N,
    (((finRotate N) ^ k) a).val = (a.val + k) % N
  | 0, _N, _hN, a => by simp [Nat.mod_eq_of_lt a.isLt]
  | k + 1, N, hN, a => by
    rw [pow_succ, Equiv.Perm.mul_apply, finRotate_pow_val k N hN (finRotate N a), finRotate_val hN a]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private noncomputable def scJoinSplitLeftCLM (n q : ℕ) : Cn q →L[ℂ] Cn n :=
  ({ toFun := fun w' => joinSplit w' 0
     map_add' := fun x y => by
       apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [joinSplit, hj]
     map_smul' := fun c x => by
       apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [joinSplit, hj] } :
    Cn q →ₗ[ℂ] Cn n).toContinuousLinearMap

private noncomputable def scJoinSplitRightCLM (n q : ℕ) : Cn (n - q) →L[ℂ] Cn n :=
  ({ toFun := fun w'' => joinSplit 0 w''
     map_add' := fun x y => by
       apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [joinSplit, hj]
     map_smul' := fun c x => by
       apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [joinSplit, hj] } :
    Cn (n - q) →ₗ[ℂ] Cn n).toContinuousLinearMap

private theorem differentiableOn_scIota {n q : ℕ} (_hq_le : q ≤ n)
    {wPrime : Cn q} {r : ℝ} {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball wPrime r))
    (a : Cn (n - q)) :
    DifferentiableOn ℂ
      (fun w' : Cn q => joinSplit (w' + wPrime) (a + γ (w' + wPrime)))
      (Metric.ball (0 : Cn q) r) := by
  have heq : (fun w' : Cn q => joinSplit (w' + wPrime) (a + γ (w' + wPrime))) =
      fun w' : Cn q => scJoinSplitLeftCLM n q (w' + wPrime) +
        scJoinSplitRightCLM n q (a + γ (w' + wPrime)) := by
    funext w'
    apply Cn.ext
    intro j
    change joinSplit (w' + wPrime) (a + γ (w' + wPrime)) j =
      joinSplit (w' + wPrime) 0 j + joinSplit 0 (a + γ (w' + wPrime)) j
    by_cases hj : j.val < q <;> simp [joinSplit, hj]
  rw [heq]
  have hshift : DifferentiableOn ℂ (fun x : Cn q => x + wPrime) (Metric.ball (0 : Cn q) r) :=
    (differentiable_id.add_const wPrime).differentiableOn
  have hmaps : Set.MapsTo (fun x : Cn q => x + wPrime) (Metric.ball (0 : Cn q) r)
      (Metric.ball wPrime r) := fun x hx => by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h1 : DifferentiableOn ℂ (fun x : Cn q => scJoinSplitLeftCLM n q (x + wPrime))
      (Metric.ball (0 : Cn q) r) :=
    (scJoinSplitLeftCLM n q).differentiable.comp_differentiableOn hshift
  have h2 : DifferentiableOn ℂ
      (fun x : Cn q => scJoinSplitRightCLM n q (a + γ (x + wPrime)))
      (Metric.ball (0 : Cn q) r) :=
    (scJoinSplitRightCLM n q).differentiable.comp_differentiableOn
      ((hγ_holo.comp hshift hmaps).const_add a)
  exact h1.add h2

private noncomputable def scCoeffZ {n q : ℕ} (iota0 : Cn q → Cn n)
    (w' : Cn q) (k : Fin n) (j : Fin q) : ℂ :=
  conj ((fderiv ℂ iota0 w' (Cn.e j)) k)

private noncomputable def scMinorK {n q : ℕ} (iota0 : Cn q → Cn n)
    (K : MultiIdx n (q - 1)) (L : MultiIdx q (q - 1)) (w' : Cn q) : ℂ :=
  (Matrix.of fun a b : Fin (q - 1) => scCoeffZ iota0 w' (K.toTuple a) (L.toTuple b)).det

private theorem contDiffOn_scCoeffZ {n q : ℕ} {iota0 : Cn q → Cn n}
    {U : Set (Cn q)} (hU : IsOpen U) (hiota0 : DifferentiableOn ℂ iota0 U)
    (k : Fin n) (j : Fin q) :
    ContDiffOn ℝ ∞ (fun w' => scCoeffZ iota0 w' k j) U := by
  have hdf := Catlin.differentiableOn_fderiv_complex hU hiota0
  have h1_diff : DifferentiableOn ℂ (fun w' : Cn q => (fderiv ℂ iota0 w' (Cn.e j)) k) U :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k).comp
      (ContinuousLinearMap.apply ℂ (Cn n) (Cn.e j))).differentiable.comp_differentiableOn hdf
  have h1 : ContDiffOn ℝ ∞ (fun w' : Cn q => (fderiv ℂ iota0 w' (Cn.e j)) k) U :=
    h1_diff.contDiffOn_real hU le_rfl
  exact Complex.conjCLE.contDiff.comp_contDiffOn h1

private theorem contDiffOn_scMinorK {n q : ℕ} {iota0 : Cn q → Cn n}
    {U : Set (Cn q)} (hU : IsOpen U) (hiota0 : DifferentiableOn ℂ iota0 U)
    (K : MultiIdx n (q - 1)) (L : MultiIdx q (q - 1)) :
    ContDiffOn ℝ ∞ (scMinorK iota0 K L) U := by
  have hdet : scMinorK iota0 K L = fun w' =>
      ∑ σp : Equiv.Perm (Fin (q - 1)),
        ((Equiv.Perm.sign σp : ℤ) : ℂ) *
          ∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple (σp a)) (L.toTuple a) := by
    funext w'
    dsimp only [scMinorK]
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σp _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffOn.sum fun σp _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_prod fun a _ => contDiffOn_scCoeffZ hU hiota0 (K.toTuple (σp a)) (L.toTuple a)

private noncomputable def scRowCLM {n q : ℕ} (hq : 1 ≤ q) (iota0 : Cn q → Cn n)
    (K : MultiIdx n (q - 1)) (w' : Cn q) (a : Fin (2 * q - 1)) : Cn q →L[ℝ] ℂ :=
  if ha : a.val < q - 1 then
    (Catlin.Standard.Holomorphic.dzbarAltForm (K.toTuple ⟨a.val, ha⟩)).comp
      (fderiv ℝ iota0 w')
  else
    Catlin.Standard.Holomorphic.dzAltForm ⟨a.val - (q - 1), by omega⟩

private theorem wedge1Forms_scRowCLM_eq_sum {n q : ℕ} (hq : 1 ≤ q)
    {iota0 : Cn q → Cn n} {w' : Cn q} (hiota0 : DifferentiableAt ℂ iota0 w')
    (K : MultiIdx n (q - 1)) :
    let I_univ : MultiIdx q q := ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin q)⟩
    Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K w') =
      ∑ L : MultiIdx q (q - 1),
        scMinorK iota0 K L w' •
          Catlin.Standard.Holomorphic.wedge1Forms
            (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
              (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                Fin.cast (by omega : q + (q - 1) = 2 * q - 1).symm) := by
  dsimp only
  let I_univ : MultiIdx q q := ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin q)⟩
  have hfderiv_R : fderiv ℝ iota0 w' = (fderiv ℂ iota0 w').restrictScalars ℝ :=
    (hiota0.hasFDerivAt.restrictScalars ℝ).fderiv
  have hsum_apply : ∀ (k : Fin n) (s : Finset (Fin q)) (g : Fin q → Cn n),
      (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
    intro k s g
    induction s using Finset.induction_on with
    | empty => simp [PiLp.zero_apply]
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  have hrow_expand : ∀ (k : Fin n) (u : Cn q),
      conj ((fderiv ℝ iota0 w' u) k) =
        ∑ j : Fin q, scCoeffZ iota0 w' k j * Catlin.Standard.Holomorphic.dzbarAltForm j u := by
    intro k u
    have hreal : fderiv ℝ iota0 w' u = fderiv ℂ iota0 w' u := by rw [hfderiv_R]; rfl
    rw [hreal]
    have hu : u = ∑ j : Fin q, u j • (Cn.e j : Cn q) := Cn.eq_sum_smul_e u
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [map_smul]
    have heval : (∑ j : Fin q, u j • (fderiv ℂ iota0 w' (Cn.e j))) k =
        ∑ j : Fin q, u j * (fderiv ℂ iota0 w' (Cn.e j)) k := by
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm]
    rfl
  apply ContinuousAlternatingMap.ext
  intro u
  rw [Catlin.Standard.Holomorphic.wedge1Forms_apply]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Catlin.Standard.Holomorphic.wedge1Forms_apply]
  let j0 : Fin q := ⟨0, hq⟩
  let A : Fin (2 * q - 1) → Finset (Fin q) := fun a =>
    if a.val < q - 1 then Finset.univ else {j0}
  let cRow (a : Fin (2 * q - 1)) (j : Fin q) : ℂ :=
    if ha : a.val < q - 1 then scCoeffZ iota0 w' (K.toTuple ⟨a.val, ha⟩) j else 1
  let baseRow (a : Fin (2 * q - 1)) (j : Fin q) (b : Fin (2 * q - 1)) : ℂ :=
    if a.val < q - 1 then
      Catlin.Standard.Holomorphic.dzbarAltForm j (u b)
    else
      Catlin.Standard.Holomorphic.dzAltForm ⟨a.val - (q - 1), by omega⟩ (u b)
  let termRow (a : Fin (2 * q - 1)) (j : Fin q) : Fin (2 * q - 1) → ℂ :=
    cRow a j • baseRow a j
  have hmat_eq : (Matrix.of fun a b : Fin (2 * q - 1) => scRowCLM hq iota0 K w' a (u b)) =
      fun a => ∑ j ∈ A a, termRow a j := by
    funext a b
    simp only [Matrix.of_apply, Finset.sum_apply]
    by_cases ha : a.val < q - 1
    · simp only [A, ↓reduceIte, scRowCLM, ha, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      change conj ((fderiv ℝ iota0 w' (u b)) (K.toTuple ⟨a.val, ha⟩)) = _
      rw [hrow_expand]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [termRow, cRow, baseRow, ha]
    · simp only [A, ↓reduceIte, Finset.sum_singleton, scRowCLM, ha, ↓reduceDIte]
      simp [termRow, cRow, baseRow, ha]
  have hdet_sum :
      (Matrix.of fun a b : Fin (2 * q - 1) => scRowCLM hq iota0 K w' a (u b)).det =
        ∑ r ∈ Fintype.piFinset A,
          (∏ a : Fin (2 * q - 1), cRow a (r a)) *
            (Matrix.of fun a b => baseRow a (r a) b).det := by
    change Matrix.detRowAlternating.toMultilinearMap
        (Matrix.of fun a b : Fin (2 * q - 1) => scRowCLM hq iota0 K w' a (u b)) = _
    rw [hmat_eq, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun r _ => ?_
    change Matrix.detRowAlternating (fun a => cRow a (r a) • baseRow a (r a)) = _
    rw [Matrix.detRowAlternating.map_smul_univ, smul_eq_mul]
    rfl
  let ofTop (j : Fin (q - 1) → Fin q) : Fin (2 * q - 1) → Fin q :=
    fun a => if ha : a.val < q - 1 then j ⟨a.val, ha⟩ else j0
  have hsum_top :
      (∑ r ∈ Fintype.piFinset A,
          (∏ a : Fin (2 * q - 1), cRow a (r a)) *
            (Matrix.of fun a b => baseRow a (r a) b).det) =
        ∑ j : Fin (q - 1) → Fin q,
          (∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (j a)) *
            (Matrix.of fun a b => baseRow a (ofTop j a) b).det := by
    symm
    refine Finset.sum_bij (fun j _ => ofTop j) ?_ ?_ ?_ ?_
    · intro j _
      rw [Fintype.mem_piFinset]
      intro a
      by_cases ha : a.val < q - 1 <;> simp [A, ofTop, ha]
    · intro j₁ _ j₂ _ heq
      funext a
      have ha : (⟨a.val, by have := a.isLt; omega⟩ : Fin (2 * q - 1)).val < q - 1 := a.isLt
      have h1 := congrFun heq ⟨a.val, by have := a.isLt; omega⟩
      simpa [ofTop, ha] using h1
    · intro r hr
      rw [Fintype.mem_piFinset] at hr
      refine ⟨fun a => r ⟨a.val, by have := a.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      funext a
      by_cases ha : a.val < q - 1
      · simp [ofTop, ha]
      · have hra := hr a
        simp only [A, ha, ↓reduceIte, Finset.mem_singleton] at hra
        simp [ofTop, ha, hra]
    · intro j _
      congr 1
      have hprod : (∏ a : Fin (2 * q - 1), cRow a (ofTop j a)) =
          ∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (j a) := by
        let eFin : Fin (q - 1) ⊕ Fin q ≃ Fin (2 * q - 1) :=
          { toFun := Sum.elim
              (fun a => ⟨a.val, by have := a.isLt; omega⟩)
              (fun b => ⟨(q - 1) + b.val, by have := b.isLt; omega⟩)
            invFun := fun a =>
              if ha : a.val < q - 1 then Sum.inl ⟨a.val, ha⟩
              else Sum.inr ⟨a.val - (q - 1), by have := a.isLt; omega⟩
            left_inv := by
              rintro (a | b)
              · simp [a.isLt]
              · have hnot : ¬ ((q - 1) + b.val < q - 1) := by omega
                simp [hnot]
            right_inv := by
              intro a
              by_cases ha : a.val < q - 1
              · simp [ha]
              · simp only [ha, ↓reduceDIte, Sum.elim_inr]
                ext; dsimp; omega }
        rw [← eFin.prod_comp, Fintype.prod_sum_type]
        have hleft : (∏ a : Fin (q - 1), cRow (eFin (Sum.inl a)) (ofTop j (eFin (Sum.inl a)))) =
            ∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (j a) := by
          refine Finset.prod_congr rfl fun a _ => ?_
          simp [eFin, cRow, ofTop, a.isLt]
        have hright : (∏ b : Fin q, cRow (eFin (Sum.inr b)) (ofTop j (eFin (Sum.inr b)))) = 1 :=
          Finset.prod_eq_one fun b _ => by
            have hnot : ¬ ((q - 1) + b.val < q - 1) := by omega
            simp [eFin, cRow, hnot]
        rw [hleft, hright, mul_one]
      exact hprod.symm
  rw [hdet_sum, hsum_top]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun j : Fin (q - 1) → Fin q => Function.Injective j)]
  have hnoninj :
      (∑ j : {j : Fin (q - 1) → Fin q // ¬ Function.Injective j},
        (∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (j.1 a)) *
          (Matrix.of fun a b => baseRow a (ofTop j.1 a) b).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ Function.Injective j.1 := j.2
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨a₁, a₂, heq, hne⟩ := hnot
    let i₁ : Fin (2 * q - 1) := ⟨a₁.val, by have := a₁.isLt; omega⟩
    let i₂ : Fin (2 * q - 1) := ⟨a₂.val, by have := a₂.isLt; omega⟩
    have hine : i₁ ≠ i₂ := fun h => hne (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h))
    have hrow : (Matrix.of fun a b => baseRow a (ofTop j.1 a) b) i₁ =
        (Matrix.of fun a b => baseRow a (ofTop j.1 a) b) i₂ := by
      funext b
      simp only [Matrix.of_apply, baseRow, ofTop, i₁, i₂, a₁.isLt, a₂.isLt, ↓reduceDIte, ↓reduceIte]
      rw [heq]
    rw [Matrix.det_zero_of_row_eq hine hrow, mul_zero]
  rw [hnoninj, add_zero]
  let eInj : MultiIdx q (q - 1) × Equiv.Perm (Fin (q - 1)) ≃
      {j : Fin (q - 1) → Fin q // Function.Injective j} :=
    { toFun := fun p => ⟨p.1.toTuple ∘ p.2, p.1.injective_toTuple.comp p.2.injective⟩
      invFun := fun f => (MultiIdx.ofTuple f.2, sortPerm f.2)
      left_inv := fun p => Prod.ext
        ((MultiIdx.ofTuple_comp_perm p.1.injective_toTuple p.2).trans (MultiIdx.ofTuple_toTuple p.1))
        ((sortPerm_comp_perm p.1.injective_toTuple p.2).trans (by rw [sortPerm_toTuple, one_mul]))
      right_inv := fun f => Subtype.ext (toTuple_comp_sortPerm f.2) }
  rw [← eInj.sum_comp, Fintype.sum_prod_type]
  dsimp only [eInj, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hI_tup : I_univ.toTuple = id := by
    have hsub : I_univ = firstMultiIdx (le_refl q) := by
      apply MultiIdx.ext; ext j; simp [I_univ, firstMultiIdx, MultiIdx.mem_ofTuple]
    rw [hsub, toTuple_firstMultiIdx]; rfl
  let targetMat : Matrix (Fin (2 * q - 1)) (Fin (2 * q - 1)) ℂ :=
    Matrix.of fun a b =>
      (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
        (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple)
          (Fin.cast (by omega : q + (q - 1) = 2 * q - 1).symm a)) (u b)
  have hperm_det : ∀ ρ : Equiv.Perm (Fin (q - 1)),
      (Matrix.of fun a b => baseRow a (ofTop (L.toTuple ∘ ρ) a) b).det =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) * targetMat.det := by
    intro ρ
    let eTop : Fin (q - 1) ⊕ Fin q ≃ Fin (2 * q - 1) :=
      { toFun := Sum.elim
          (fun a => ⟨a.val, by have := a.isLt; omega⟩)
          (fun b => ⟨(q - 1) + b.val, by have := b.isLt; omega⟩)
        invFun := fun a =>
          if ha : a.val < q - 1 then Sum.inl ⟨a.val, ha⟩
          else Sum.inr ⟨a.val - (q - 1), by have := a.isLt; omega⟩
        left_inv := by
          rintro (a | b)
          · simp [a.isLt]
          · have hnot : ¬ ((q - 1) + b.val < q - 1) := by omega
            simp [hnot]
        right_inv := by
          intro a
          by_cases ha : a.val < q - 1
          · simp [ha]
          · simp only [ha, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    let π₁ : Equiv.Perm (Fin (2 * q - 1)) := eTop.permCongr (Equiv.Perm.sumCongr ρ 1)
    let π₂ : Equiv.Perm (Fin (2 * q - 1)) := (finRotate (2 * q - 1)) ^ (q - 1)
    let π : Equiv.Perm (Fin (2 * q - 1)) := π₂.symm * π₁
    have hsub : (Matrix.of fun a b => baseRow a (ofTop (L.toTuple ∘ ρ) a) b) =
        targetMat.submatrix π id := by
      ext a b
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, targetMat]
      have hN_pos : 0 < 2 * q - 1 := by omega
      have hπ2_symm : ∀ x : Fin (2 * q - 1),
          (π₂.symm x).val =
            if x.val < q - 1 then q + x.val else x.val - (q - 1) := by
        intro x
        have hinv : π₂ (⟨if x.val < q - 1 then q + x.val else x.val - (q - 1), by
            have := x.isLt; split_ifs <;> omega⟩ : Fin (2 * q - 1)) = x := by
          apply Fin.ext
          rw [finRotate_pow_val (q - 1) (2 * q - 1) hN_pos]
          split_ifs with hx
          · rw [show (q + x.val + (q - 1)) = (2 * q - 1) + x.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
          · rw [show (x.val - (q - 1) + (q - 1)) = x.val by omega,
              Nat.mod_eq_of_lt x.isLt]
        exact congrArg Fin.val (π₂.symm_apply_eq.mpr hinv.symm)
      have hπ_val : ∀ x : Fin (2 * q - 1),
          (π x).val =
            if hx : x.val < q - 1 then q + (ρ ⟨x.val, hx⟩).val else x.val - (q - 1) := by
        intro x
        change (π₂.symm (π₁ x)).val = _
        rw [hπ2_symm]
        by_cases hx : x.val < q - 1
        · have hπ1 : (π₁ x).val = (ρ ⟨x.val, hx⟩).val := by
            have hx_inv : eTop.symm x = Sum.inl ⟨x.val, hx⟩ := by simp [eTop, hx]
            simp only [π₁, Equiv.permCongr_apply, hx_inv, Equiv.Perm.sumCongr_apply,
              Sum.map_inl, eTop]
            rfl
          have hlt : (π₁ x).val < q - 1 := by rw [hπ1]; exact (ρ ⟨x.val, hx⟩).isLt
          simp [hx, hπ1]
        · have hπ1 : (π₁ x).val = x.val := by
            have hx_inv : eTop.symm x = Sum.inr ⟨x.val - (q - 1), by have := x.isLt; omega⟩ := by
              simp [eTop, hx]
            simp only [π₁, Equiv.permCongr_apply, hx_inv, Equiv.Perm.sumCongr_apply,
              Sum.map_inr, Equiv.Perm.one_apply, eTop]
            dsimp; omega
          have hnot : ¬ (π₁ x).val < q - 1 := by rw [hπ1]; exact hx
          simp [hx, hπ1]
      by_cases ha : a.val < q - 1
      · have hπa : (π a).val = q + (ρ ⟨a.val, ha⟩).val := by simp [hπ_val, ha]
        have hcast : Fin.cast (by omega : q + (q - 1) = 2 * q - 1).symm (π a) =
            Fin.natAdd q (ρ ⟨a.val, ha⟩) := by
          ext; simp [hπa]
        rw [hcast, Fin.append_right]
        simp [baseRow, ofTop, ha]
      · have hπa : (π a).val = a.val - (q - 1) := by simp [hπ_val, ha]
        have hltq : a.val - (q - 1) < q := by have := a.isLt; omega
        have hcast : Fin.cast (by omega : q + (q - 1) = 2 * q - 1).symm (π a) =
            Fin.castAdd (q - 1) ⟨a.val - (q - 1), hltq⟩ := by
          ext; simp [hπa]
        rw [hcast, Fin.append_left, Function.comp_apply, hI_tup]
        simp [baseRow, ha]
    rw [hsub, Matrix.det_permute π targetMat]
    have hsign_pi : Equiv.Perm.sign π = Equiv.Perm.sign ρ := by
      have h1 : Equiv.Perm.sign π₁ = Equiv.Perm.sign ρ := by
        rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]
      have h2 : Equiv.Perm.sign π₂ = 1 := by
        dsimp only [π₂]
        rw [map_pow, sign_finRotate]
        have heven : 2 * q - 1 - 1 = 2 * (q - 1) := by omega
        rw [heven, pow_mul]
        norm_num
      dsimp only [π]
      rw [map_mul, show Equiv.symm π₂ = π₂⁻¹ from rfl, Equiv.Perm.sign_inv, h1, h2, one_mul]
    rw [hsign_pi]
  simp_rw [hperm_det]
  dsimp only [Function.comp_apply]
  have hsum_left : (∑ ρ : Equiv.Perm (Fin (q - 1)),
        (∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (L.toTuple (ρ a))) *
          (((Equiv.Perm.sign ρ : ℤ) : ℂ) * targetMat.det)) =
      (∑ ρ : Equiv.Perm (Fin (q - 1)),
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ∏ a : Fin (q - 1), scCoeffZ iota0 w' (K.toTuple a) (L.toTuple (ρ a))) * targetMat.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsum_left]
  congr 1
  dsimp only [scMinorK]
  rw [Matrix.det_apply, ← (Equiv.inv (Equiv.Perm (Fin (q - 1)))).sum_comp]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul,
    Matrix.of_apply]
  congr 1
  refine (Fintype.prod_equiv ρ _ _ fun a => ?_).symm
  change scCoeffZ iota0 w' (K.toTuple (ρ a)) (L.toTuple a) =
    scCoeffZ iota0 w' (K.toTuple (ρ a)) (L.toTuple (ρ.symm (ρ a)))
  rw [Equiv.symm_apply_apply]
  · simp

private theorem dzbar_finset_prod {m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {F : ι → Cn m → ℂ} {x : Cn m} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x)
    (j : Fin m) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, F i y) x ∧
    Catlin.dzbar j (fun y => ∏ i ∈ s, F i y) x =
      ∑ i ∈ s, Catlin.dzbar j (F i) x * ∏ i' ∈ s.erase i, F i' x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨differentiableAt_const _, ?_⟩
    simp [Catlin.dzbar, dzbarDir]
  | @insert a s ha ih =>
    have ha_d : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_d : ∀ i ∈ s, DifferentiableAt ℝ (F i) x := fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨hp_d, hp_eq⟩ := ih hs_d
    have hmul_eq : (fun y => ∏ i ∈ insert a s, F i y) = fun y => F a y * ∏ i ∈ s, F i y := by
      funext y; exact Finset.prod_insert ha
    rw [hmul_eq]
    refine ⟨ha_d.mul hp_d, ?_⟩
    rw [Catlin.dzbar_mul ha_d hp_d j, hp_eq, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hine : a ≠ i := fun h => ha (h ▸ hi)
    have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    have her : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hxi, h⟩ => h.elim Or.inl fun hx => Or.inr ⟨hxi, hx⟩,
        by rintro (rfl | ⟨hxi, hx⟩); exact ⟨hine, Or.inl rfl⟩; exact ⟨hxi, Or.inr hx⟩⟩
    rw [her, Finset.prod_insert ha_not]
    ring

private theorem scDzbar_scCoeffZ_symm {n m : ℕ} {iota0 : Cn m → Cn n}
    {U : Set (Cn m)} (hU : IsOpen U) (hiota0 : DifferentiableOn ℂ iota0 U)
    {w' : Cn m} (hw' : w' ∈ U) (k : Fin n) (j l : Fin m) :
    Catlin.dzbar j (fun z => scCoeffZ iota0 z k l) w' =
      Catlin.dzbar l (fun z => scCoeffZ iota0 z k j) w' := by
  let pk : Cn n →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) k
  let g : Cn m → ℂ := fun y => iota0 y k
  have hg_holo : DifferentiableOn ℂ g U :=
    pk.differentiable.comp_differentiableOn hiota0
  have hsc_eq : ∀ (b : Fin m) (z : Cn m), z ∈ U →
      scCoeffZ iota0 z k b = conj (Catlin.dz b g z) := by
    intro b z hz
    have hzg : DifferentiableAt ℂ g z := hg_holo.differentiableAt (hU.mem_nhds hz)
    have hzi : DifferentiableAt ℂ iota0 z := hiota0.differentiableAt (hU.mem_nhds hz)
    have hfd : fderiv ℂ g z = pk.comp (fderiv ℂ iota0 z) :=
      (pk.hasFDerivAt.comp z hzi.hasFDerivAt).fderiv
    have hev : (fderiv ℂ iota0 z (Cn.e b)) k = Catlin.dz b g z := by
      rw [Catlin.dz_of_differentiableAt_complex hzg b, hfd]
      rfl
    dsimp only [scCoeffZ]
    rw [hev]
  have h_reduce : ∀ (a b : Fin m),
      Catlin.dzbar a (fun z => scCoeffZ iota0 z k b) w' =
        conj (Catlin.dz a (Catlin.dz b g) w') := by
    intro a b
    have hev_eq : (fun z => scCoeffZ iota0 z k b) =ᶠ[nhds w']
        (fun z => conj (Catlin.dz b g z)) := by
      filter_upwards [hU.mem_nhds hw'] with z hz
      exact hsc_eq b z hz
    rw [Catlin.dzbar_congr_of_eventuallyEq hev_eq a, ← Catlin.conj_dz]
  rw [h_reduce j l, h_reduce l j]
  have hg_smooth : ContDiffOn ℝ ∞ g U := hg_holo.contDiffOn_real hU le_rfl
  have hg_c2 : ContDiffAt ℝ 2 g w' :=
    (hg_smooth.contDiffAt (hU.mem_nhds hw')).of_le (by simp)
  rw [Catlin.dz_comm hg_c2 j l]

private theorem fin_succAbove_val {N : ℕ} (i : Fin (N + 1)) (x : Fin N) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < i
  · have hlt : x.val < i.val := Fin.lt_def.mp h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
    simp only [hlt, ↓reduceIte]
  · have hle : i ≤ x.castSucc := le_of_not_gt h
    have hnot : ¬ x.val < i.val := by
      have h1 : i.val ≤ x.val := Fin.le_def.mp hle
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    simp only [hnot, ↓reduceIte]

private def finSuccAboveInv {N : ℕ} (j : Fin (N + 1)) (c : Fin N) : Fin N :=
  let l := j.succAbove c
  if h : j < l then
    ⟨j.val, by have := l.isLt; exact lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.lt_succ_iff.mp l.isLt)⟩
  else
    ⟨j.val - 1, by
      have hne : j ≠ l := (Fin.succAbove_ne j c).symm
      have hlt : l < j := lt_of_le_of_ne (le_of_not_gt h) hne.symm
      have := j.isLt
      omega⟩

private theorem succAbove_finSuccAboveInv {N : ℕ} (j : Fin (N + 1)) (c : Fin N) :
    (j.succAbove c).succAbove (finSuccAboveInv j c) = j := by
  dsimp only [finSuccAboveInv]
  set l := j.succAbove c
  split_ifs with h
  · have hj_lt : j.val < N :=
      lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.lt_succ_iff.mp l.isLt)
    have hlt : (⟨j.val, hj_lt⟩ : Fin N).castSucc < l := Fin.lt_def.mpr h
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    ext; rfl
  · have hne : j ≠ l := (Fin.succAbove_ne j c).symm
    have hlt : l < j := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    have hj_lt2 : j.val - 1 < N := by
      have := j.isLt; have := Fin.lt_def.mp hlt; omega
    have hle : l ≤ (⟨j.val - 1, hj_lt2⟩ : Fin N).castSucc := by
      rw [Fin.le_def]; dsimp; have := Fin.lt_def.mp hlt; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext; dsimp; have := Fin.lt_def.mp hlt; omega

private theorem finSuccAboveInv_invol {N : ℕ} (j : Fin (N + 1)) (c : Fin N) :
    finSuccAboveInv (j.succAbove c) (finSuccAboveInv j c) = c := by
  apply (Fin.strictMono_succAbove j).injective
  have h1 := succAbove_finSuccAboveInv (j.succAbove c) (finSuccAboveInv j c)
  rw [succAbove_finSuccAboveInv j c] at h1
  exact h1

private theorem fin_succAbove_pair_eq_of_lt {r' : ℕ}
    {j l : Fin (r' + 2)} {c c' : Fin (r' + 1)}
    (hjl : j < l) (hl : j.succAbove c = l) (hj : l.succAbove c' = j)
    (k : Fin r') :
    j.succAbove (c.succAbove k) = l.succAbove (c'.succAbove k) := by
  have hjl_v : j.val < l.val := Fin.lt_def.mp hjl
  have hl_v : l.val = if c.val < j.val then c.val else c.val + 1 := by
    simpa [fin_succAbove_val] using (congrArg Fin.val hl).symm
  have hj_v : j.val = if c'.val < l.val then c'.val else c'.val + 1 := by
    simpa [fin_succAbove_val] using (congrArg Fin.val hj).symm
  have hc_v : c.val + 1 = l.val ∧ ¬ c.val < j.val := by
    split_ifs at hl_v with h <;> exact ⟨by omega, by omega⟩
  have hc'_v : c'.val = j.val := by
    split_ifs at hj_v with h <;> omega
  apply Fin.ext
  simp only [fin_succAbove_val]
  split_ifs <;> omega

private theorem fin_succAbove_pair_eq {r' : ℕ}
    (j : Fin (r' + 2)) (c : Fin (r' + 1)) (k : Fin r') :
    j.succAbove (c.succAbove k) =
      (j.succAbove c).succAbove ((finSuccAboveInv j c).succAbove k) := by
  by_cases h : j < j.succAbove c
  · exact fin_succAbove_pair_eq_of_lt h rfl (succAbove_finSuccAboveInv j c) k
  · have hne : j ≠ j.succAbove c := (Fin.succAbove_ne j c).symm
    have hlt : j.succAbove c < j := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    exact (fin_succAbove_pair_eq_of_lt hlt (succAbove_finSuccAboveInv j c) rfl k).symm

private theorem fin_succAbove_sign_pair {N : ℕ} (j : Fin (N + 1)) (c : Fin N) (a : ℕ) :
    (-1 : ℂ) ^ (j.val + a + c.val) +
      (-1 : ℂ) ^ ((j.succAbove c).val + a + (finSuccAboveInv j c).val) = 0 := by
  set l := j.succAbove c
  set c' := finSuccAboveInv j c
  have hl_v : l.val = if c.val < j.val then c.val else c.val + 1 := fin_succAbove_val j c
  have hj_v : j.val = if c'.val < l.val then c'.val else c'.val + 1 := by
    rw [← fin_succAbove_val l c', succAbove_finSuccAboveInv]
  have hpar : j.val + a + c.val + 1 = l.val + a + c'.val ∨
      l.val + a + c'.val + 1 = j.val + a + c.val := by
    by_cases hlt : j < l
    · have hjl : j.val < l.val := Fin.lt_def.mp hlt
      left
      split_ifs at hl_v <;> split_ifs at hj_v <;> omega
    · have hne : j ≠ l := (Fin.succAbove_ne j c).symm
      have hlt' : l.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      right
      split_ifs at hl_v <;> split_ifs at hj_v <;> omega
  rcases hpar with h1 | h2
  · rw [← h1, pow_succ]
    ring
  · rw [← h2, pow_succ]
    ring

private theorem scDzbar_scMinorK_term {n r' : ℕ} {iota0 : Cn (r' + 2) → Cn n}
    {U : Set (Cn (r' + 2))} (hU : IsOpen U) (hiota0 : DifferentiableOn ℂ iota0 U)
    {w' : Cn (r' + 2)} (hw' : w' ∈ U) (K : MultiIdx n (r' + 1)) (j : Fin (r' + 2)) :
    ((-1 : ℂ) ^ j.val) *
      Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' =
    ∑ c : Fin (r' + 1), ∑ a : Fin (r' + 1),
      ((-1 : ℂ) ^ (j.val + a.val + c.val)) *
        Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple a) (j.succAbove c)) w' *
        (Matrix.of fun i k : Fin r' =>
          scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (j.succAbove (c.succAbove k))).det := by
  have hdiff_coeff : ∀ (k : Fin n) (b : Fin (r' + 2)),
      DifferentiableAt ℝ (fun z => scCoeffZ iota0 z k b) w' := fun k b =>
    ((contDiffOn_scCoeffZ hU hiota0 k b).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw')
  have hterm_j :
      Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' =
        ∑ c : Fin (r' + 1),
          (Matrix.of fun a b : Fin (r' + 1) =>
            if b = c then Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple a) (j.succAbove c)) w'
            else scCoeffZ iota0 w' (K.toTuple a) (j.succAbove b)).det := by
    have hM : (⟨Finset.univ.erase j, by simp⟩ : MultiIdx (r' + 2) (r' + 1)) =
        Catlin.Standard.Calculus.W9Stokes.omitIdx j := MultiIdx.ext rfl
    have hdet_fun : (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) =
        fun z => ∑ σp : Equiv.Perm (Fin (r' + 1)),
          ((Equiv.Perm.sign σp : ℤ) : ℂ) *
            ∏ b : Fin (r' + 1), scCoeffZ iota0 z (K.toTuple (σp b)) (j.succAbove b) := by
      funext z
      dsimp only [scMinorK]
      rw [hM, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σp _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply,
        Catlin.Standard.Calculus.W9Stokes.omitIdx_toTuple_succAbove]
      rfl
    rw [hdet_fun, Catlin.dzbar_finset_sum]
    · have hterm_perm : ∀ σp : Equiv.Perm (Fin (r' + 1)),
          Catlin.dzbar j (fun z => ((Equiv.Perm.sign σp : ℤ) : ℂ) *
            ∏ b : Fin (r' + 1), scCoeffZ iota0 z (K.toTuple (σp b)) (j.succAbove b)) w' =
            ∑ c : Fin (r' + 1), ((Equiv.Perm.sign σp : ℤ) : ℂ) *
              (Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple (σp c)) (j.succAbove c)) w' *
                ∏ b ∈ Finset.univ.erase c, scCoeffZ iota0 w' (K.toTuple (σp b)) (j.succAbove b)) := by
        intro σp
        have hprod := dzbar_finset_prod (Finset.univ : Finset (Fin (r' + 1)))
          (fun b _ => hdiff_coeff (K.toTuple (σp b)) (j.succAbove b)) j
        have hcm : Catlin.dzbar j (fun z => ((Equiv.Perm.sign σp : ℤ) : ℂ) *
            ∏ b : Fin (r' + 1), scCoeffZ iota0 z (K.toTuple (σp b)) (j.succAbove b)) w' =
            ((Equiv.Perm.sign σp : ℤ) : ℂ) *
              Catlin.dzbar j (fun z => ∏ b : Fin (r' + 1), scCoeffZ iota0 z (K.toTuple (σp b)) (j.succAbove b)) w' :=
          Catlin.dzbarDir_const_mul ((Equiv.Perm.sign σp : ℤ) : ℂ) hprod.1 (Cn.e j)
        rw [hcm, hprod.2, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun σp _ => hterm_perm σp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σp _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun b =>
        if b = c then Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple (σp b)) (j.succAbove c)) w'
        else scCoeffZ iota0 w' (K.toTuple (σp b)) (j.succAbove b)) (Finset.mem_univ c)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne : b ≠ c := (Finset.mem_erase.mp hb).1
      simp only [hne, ↓reduceIte]
    · intro σp _
      have hprod := (dzbar_finset_prod (Finset.univ : Finset (Fin (r' + 1)))
        (fun b _ => hdiff_coeff (K.toTuple (σp b)) (j.succAbove b)) j).1
      exact (differentiableAt_const _).mul hprod
  have hdet_col : ∀ c : Fin (r' + 1),
      (Matrix.of fun a b : Fin (r' + 1) =>
        if b = c then Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple a) (j.succAbove c)) w'
        else scCoeffZ iota0 w' (K.toTuple a) (j.succAbove b)).det =
      ∑ a : Fin (r' + 1), ((-1 : ℂ) ^ (a.val + c.val)) *
        Catlin.dzbar j (fun z => scCoeffZ iota0 z (K.toTuple a) (j.succAbove c)) w' *
        (Matrix.of fun i k : Fin r' =>
          scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (j.succAbove (c.succAbove k))).det := by
    intro c
    rw [Matrix.det_succ_column _ c]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.of_apply, ↓reduceIte]
    congr 2
    ext i k
    dsimp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hne : c.succAbove k ≠ c := Fin.succAbove_ne c k
    simp only [hne, ↓reduceIte]
  rw [hterm_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hdet_col c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_add, pow_add]
  ring

private theorem scDzbar_scMinorK_sum_eq_zero {n : ℕ} :
    ∀ {r : ℕ} {iota0 : Cn (r + 1) → Cn n} {U : Set (Cn (r + 1))} (_hU : IsOpen U)
      (_hiota0 : DifferentiableOn ℂ iota0 U) {w' : Cn (r + 1)} (_hw' : w' ∈ U)
      (K : MultiIdx n r),
      (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
        Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w') = 0
  | 0, iota0, _U, _hU, _hiota0, w', _hw', K => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hconst : (fun z : Cn 1 =>
        scMinorK iota0 K ⟨Finset.univ.erase j, by rw [Fin.eq_zero j]; simp⟩ z) = fun _ => 1 := by
      funext z
      dsimp only [scMinorK]
      change (Matrix.of (_ : Fin 0 → Fin 0 → ℂ)).det = 1
      exact Matrix.det_isEmpty
    rw [hconst, Catlin.dzbar_const, mul_zero]
  | r' + 1, iota0, U, hU, hiota0, w', hw', K => by
    rw [Finset.sum_congr rfl fun j _ => scDzbar_scMinorK_term hU hiota0 hw' K j]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hprod_sum :
        (∑ x : Fin (r' + 2), ∑ c : Fin (r' + 1),
          ((-1 : ℂ) ^ (x.val + a.val + c.val)) *
            Catlin.dzbar x (fun z => scCoeffZ iota0 z (K.toTuple a) (x.succAbove c)) w' *
            (Matrix.of fun i k : Fin r' =>
              scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (x.succAbove (c.succAbove k))).det) =
        ∑ p : Fin (r' + 2) × Fin (r' + 1),
          ((-1 : ℂ) ^ (p.1.val + a.val + p.2.val)) *
            Catlin.dzbar p.1 (fun z => scCoeffZ iota0 z (K.toTuple a) (p.1.succAbove p.2)) w' *
            (Matrix.of fun i k : Fin r' =>
              scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (p.1.succAbove (p.2.succAbove k))).det :=
      (Fintype.sum_prod_type fun p : Fin (r' + 2) × Fin (r' + 1) =>
        ((-1 : ℂ) ^ (p.1.val + a.val + p.2.val)) *
          Catlin.dzbar p.1 (fun z => scCoeffZ iota0 z (K.toTuple a) (p.1.succAbove p.2)) w' *
          (Matrix.of fun i k : Fin r' =>
            scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (p.1.succAbove (p.2.succAbove k))).det).symm
    rw [hprod_sum]
    refine Finset.sum_ninvolution
      (fun p : Fin (r' + 2) × Fin (r' + 1) => (p.1.succAbove p.2, finSuccAboveInv p.1 p.2))
      ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · rintro ⟨j, c⟩
      dsimp only
      have hsymm := scDzbar_scCoeffZ_symm hU hiota0 hw' (K.toTuple a) j (j.succAbove c)
      rw [succAbove_finSuccAboveInv, ← hsymm]
      have hmat : (Matrix.of fun i k : Fin r' =>
            scCoeffZ iota0 w' (K.toTuple (a.succAbove i))
              ((j.succAbove c).succAbove ((finSuccAboveInv j c).succAbove k))) =
          Matrix.of fun i k : Fin r' =>
            scCoeffZ iota0 w' (K.toTuple (a.succAbove i)) (j.succAbove (c.succAbove k)) := by
        ext i k
        dsimp only [Matrix.of_apply]
        rw [← fin_succAbove_pair_eq]
      rw [hmat, ← add_mul, ← add_mul, fin_succAbove_sign_pair, zero_mul, zero_mul]
    · rintro ⟨j, c⟩ _ heq
      have hfst := congrArg Prod.fst heq
      exact Fin.succAbove_ne j c hfst
    · rintro ⟨j, c⟩
      exact Prod.ext (succAbove_finSuccAboveInv j c) (finSuccAboveInv_invol j c)

private theorem scCofactor_scMinorK {n r : ℕ} (iota0 : Cn (r + 1) → Cn n) (w' : Cn (r + 1))
    (m : Fin n) (K : MultiIdx n r) :
    (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) * scCoeffZ iota0 w' m j *
      scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') =
      if hm : m ∈ K.1 then 0 else
        Catlin.wedgeSign K.1 m *
          (Matrix.of fun a b : Fin (r + 1) =>
            scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).det := by
  let tup : Fin (r + 1) → Fin n := Fin.cons m K.toTuple
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.of fun i j => scCoeffZ iota0 w' (tup i) j
  have hN_det : N.det = ∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) * scCoeffZ iota0 w' m j *
      scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w' := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hM : (⟨Finset.univ.erase j, by simp⟩ : MultiIdx (r + 1) r) =
        Catlin.Standard.Calculus.W9Stokes.omitIdx j := MultiIdx.ext rfl
    dsimp only [N, tup, scMinorK]
    rw [hM]
    simp only [Matrix.of_apply, Fin.cons_zero]
    congr 2
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ,
      Catlin.Standard.Calculus.W9Stokes.omitIdx_toTuple_succAbove]
  rw [← hN_det]
  by_cases hm : m ∈ K.1
  · simp only [hm, ↓reduceDIte]
    obtain ⟨a, ha⟩ := (K.mem_iff_exists_toTuple m).mp hm
    have hrow : N 0 = N a.succ := by
      funext j
      simp [N, tup, ha]
    exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero a).symm hrow
  · simp only [hm, ↓reduceDIte]
    have htup_inj : Function.Injective tup := by
      intro i₁ i₂ heq
      induction i₁ using Fin.cases with
      | zero =>
        induction i₂ using Fin.cases with
        | zero => rfl
        | succ a =>
          simp only [tup, Fin.cons_zero, Fin.cons_succ] at heq
          exact False.elim (hm ((K.mem_iff_exists_toTuple m).mpr ⟨a, heq.symm⟩))
      | succ a =>
        induction i₂ using Fin.cases with
        | zero =>
          simp only [tup, Fin.cons_succ, Fin.cons_zero] at heq
          exact False.elim (hm ((K.mem_iff_exists_toTuple m).mpr ⟨a, heq⟩))
        | succ b =>
          simp only [tup, Fin.cons_succ] at heq
          rw [K.injective_toTuple heq]
    have hof : MultiIdx.ofTuple htup_inj = MultiIdx.insert m K hm := by
      apply MultiIdx.ext
      ext x
      simp only [MultiIdx.mem_ofTuple, MultiIdx.coe_insert, Finset.mem_insert,
        Fin.exists_fin_succ, tup, Fin.cons_zero, Fin.cons_succ, K.mem_iff_exists_toTuple]
      exact ⟨by rintro (h | ⟨a, h⟩); exact Or.inl h.symm; exact Or.inr ⟨a, h⟩,
        by rintro (h | ⟨a, h⟩); exact Or.inl h.symm; exact Or.inr ⟨a, h⟩⟩
    let π := sortPerm htup_inj
    have hsort : (MultiIdx.insert m K hm).toTuple ∘ π = tup := by
      rw [← hof]
      exact toTuple_comp_sortPerm htup_inj
    have hsub : N = (Matrix.of fun a b : Fin (r + 1) =>
        scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).submatrix π id := by
      ext i j
      simp only [N, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      rw [← congrFun hsort i, Function.comp_apply]
    have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) = Catlin.wedgeSign K.1 m := by
      rw [← tupleSign_of_injective htup_inj]
      change tupleSign (Fin.cons m K.toTuple) = _
      rw [tupleSign_cons m K]
      simp [hm]
    rw [hsub, Matrix.det_permute, hsign]

private theorem extDeriv_bidegreeInject {m p q' k : ℕ} (hpq : p + q' = k)
    {u : PQForm m p q'} {w : Cn m} (hu : DifferentiableAt ℝ u w) (v : Fin (k + 1) → Cn m) :
    extDeriv (fun z => Catlin.Standard.Holomorphic.bidegreeInject hpq (u z)) w v =
      (Catlin.Standard.Holomorphic.bidegreeInject (by omega : (p + 1) + q' = k + 1)
         (Catlin.Standard.Holomorphic.dHolCoord u w) +
       Catlin.Standard.Holomorphic.bidegreeInject (by omega : p + (q' + 1) = k + 1)
         (Catlin.Standard.Holomorphic.dbarCoord u w)) v := by
  subst hpq
  exact congrFun (congrArg DFunLike.coe (Catlin.Standard.Holomorphic.extDeriv_formFiberToAlt hu)) v

private theorem scStep3_core {n p r : ℕ} (hq : 1 ≤ r + 1) (hq_le : r + 1 ≤ n)
    {B_0 : Set (Cn (r + 1))} (hB0 : IsOpen B_0)
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {iota0 iota_t : Cn (r + 1) → Cn n}
    (hiota0 : DifferentiableOn ℂ iota0 B_0)
    (hiota_t : DifferentiableOn ℂ iota_t B_0)
    (hfderiv_eq : ∀ z ∈ B_0, fderiv ℂ iota_t z = fderiv ℂ iota0 z)
    (hmaps : Set.MapsTo iota_t B_0 Ω)
    {w' : Cn (r + 1)} (hw' : w' ∈ B_0)
    (hJ0_det : (Matrix.of fun a b : Fin (r + 1) =>
      scCoeffZ iota0 w' ((firstMultiIdx hq_le).toTuple a) b).det = 1)
    (v_coeff : MultiIdx n r → Cn n → ℂ)
    (hv_smooth : ∀ K : MultiIdx n r, ContDiffOn ℝ ∞ (v_coeff K) Ω)
    (F0_val : ℂ)
    (hdbar_v : ∀ J : MultiIdx n (r + 1),
      (-1 : ℂ) ^ p * ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
        Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w') =
        if J = firstMultiIdx hq_le then F0_val else 0)
    (v_vecs : Fin (2 * (r + 1)) → Cn (r + 1)) :
    let I_univ : MultiIdx (r + 1) (r + 1) :=
      ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin (r + 1))⟩
    extDeriv (fun z => ∑ K : MultiIdx n r,
        v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z))
      w' (v_vecs ∘ Fin.cast (by omega : 2 * (r + 1) - 1 + 1 = 2 * (r + 1))) =
      (-1 : ℂ) ^ p * F0_val *
        ((-1 : ℂ) ^ (r + 1) *
          Catlin.Standard.Holomorphic.dzDzbarAlt (n := r + 1) I_univ I_univ
            (v_vecs ∘ Fin.cast (by omega : (r + 1) + (r + 1) = 2 * (r + 1)))) := by
  dsimp only
  let I_univ : MultiIdx (r + 1) (r + 1) :=
    ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin (r + 1))⟩
  have hI_uniq : ∀ I : MultiIdx (r + 1) (r + 1), I = I_univ := fun I =>
    MultiIdx.ext (Finset.eq_univ_of_card I.1 (I.2.trans (Fintype.card_fin (r + 1)).symm))
  let hpq : (r + 1) + r = 2 * (r + 1) - 1 := by omega
  let uForm : PQForm (r + 1) (r + 1) r := PQForm.ofCoeff fun _ L z =>
    ∑ K : MultiIdx n r, v_coeff K (iota_t z) * scMinorK iota0 K L z
  have hu_eq : ∀ z ∈ B_0,
      (∑ K : MultiIdx n r, v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z)) =
        Catlin.Standard.Holomorphic.bidegreeInject hpq (uForm z) := by
    intro z hz
    have hz_i0 : DifferentiableAt ℂ iota0 z := hiota0.differentiableAt (hB0.mem_nhds hz)
    have h1 : (∑ K : MultiIdx n r, v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z)) =
        ∑ K : MultiIdx n r, ∑ L : MultiIdx (r + 1) r,
          (v_coeff K (iota_t z) * scMinorK iota0 K L z) •
            Catlin.Standard.Holomorphic.wedge1Forms
              (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
                (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                  Fin.cast (by omega : (r + 1) + r = 2 * (r + 1) - 1).symm) := by
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [wedge1Forms_scRowCLM_eq_sum hq hz_i0 K, Finset.smul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [smul_smul]
    rw [h1, Finset.sum_comm]
    symm
    change (∑ I : MultiIdx (r + 1) (r + 1), ∑ L : MultiIdx (r + 1) r,
        FormFiber.coeff (uForm z) I L • _) = _
    rw [Finset.sum_eq_single I_univ]
    · simp only [uForm, PQForm.ofCoeff, FormFiber.coeff]
      refine Finset.sum_congr rfl fun L _ => ?_
      ext u_vec
      simp [Finset.sum_mul]
    · intro I _ hne; exact False.elim (hne (hI_uniq I))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hev_form :
      (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z)) =ᶠ[nhds w']
        fun z => Catlin.Standard.Holomorphic.bidegreeInject hpq (uForm z) := by
    filter_upwards [hB0.mem_nhds hw'] with z hz
    exact hu_eq z hz
  have hext_congr :
      extDeriv (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z)) w' =
        extDeriv (fun z => Catlin.Standard.Holomorphic.bidegreeInject hpq (uForm z)) w' := by
    simp only [extDeriv, hev_form.fderiv_eq]
  rw [hext_congr]
  have hiota_t_smooth : ContDiffOn ℝ ∞ iota_t B_0 :=
    hiota_t.contDiffOn_real hB0 le_rfl
  have hv_comp_smooth : ∀ K : MultiIdx n r, ContDiffOn ℝ ∞ (fun z => v_coeff K (iota_t z)) B_0 :=
    fun K => (hv_smooth K).comp hiota_t_smooth hmaps
  have hu_smooth : ContDiffOn ℝ ∞ uForm B_0 := by
    rw [PQForm.contDiffOn_iff_coeff uForm B_0]
    intro _ L
    change ContDiffOn ℝ ∞ (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) * scMinorK iota0 K L z) B_0
    exact ContDiffOn.sum fun K _ =>
      (hv_comp_smooth K).mul (contDiffOn_scMinorK hB0 hiota0 K L)
  have hu_diff : DifferentiableAt ℝ uForm w' :=
    (hu_smooth.differentiableOn (by simp)).differentiableAt (hB0.mem_nhds hw')
  rw [extDeriv_bidegreeInject hpq hu_diff]
  have hhol_zero : Catlin.Standard.Holomorphic.dHolCoord uForm w' = 0 :=
    FormFiber.eq_zero_of_lt_left (Nat.lt_succ_self (r + 1)) _
  rw [hhol_zero, map_zero, zero_add]
  have hbar_eval :
      Catlin.Standard.Holomorphic.bidegreeInject (by omega : (r + 1) + (r + 1) = 2 * (r + 1) - 1 + 1)
          (Catlin.Standard.Holomorphic.dbarCoord uForm w')
          (v_vecs ∘ Fin.cast (by omega : 2 * (r + 1) - 1 + 1 = 2 * (r + 1))) =
        PQForm.coeff (Catlin.Standard.Holomorphic.dbarCoord uForm) I_univ I_univ w' *
          Catlin.Standard.Holomorphic.dzDzbarAlt (n := r + 1) I_univ I_univ
            (v_vecs ∘ Fin.cast (by omega : (r + 1) + (r + 1) = 2 * (r + 1))) := by
    rw [Catlin.Standard.Holomorphic.bidegreeInject_cast_eq rfl
      (by omega : (r + 1) + (r + 1) = 2 * (r + 1) - 1 + 1)
      (by omega : (r + 1) + (r + 1) = 2 * (r + 1) - 1 + 1)]
    rw [Catlin.Standard.Holomorphic.bidegreeInject_apply]
    rw [Finset.sum_eq_single I_univ, Finset.sum_eq_single I_univ]
    · rfl
    · intro J _ hne; exact False.elim (hne (hI_uniq J))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro I _ hne; exact False.elim (hne (hI_uniq I))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hbar_eval]
  have hattach : (∑ j ∈ I_univ.1.attach, Catlin.wedgeSign I_univ.1 j.1 *
        Catlin.dzbar j.1 (PQForm.coeff uForm I_univ (MultiIdx.erase I_univ j.1 j.2)) w') =
      ∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
        Catlin.dzbar j (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) *
          scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' := by
    have heq1 : (∑ j ∈ I_univ.1.attach, Catlin.wedgeSign I_univ.1 j.1 *
          Catlin.dzbar j.1 (PQForm.coeff uForm I_univ (MultiIdx.erase I_univ j.1 j.2)) w') =
        ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), Catlin.wedgeSign Finset.univ j *
          Catlin.dzbar j (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) *
            scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' := by
      rw [← Finset.sum_attach (I_univ.1) (fun j => Catlin.wedgeSign Finset.univ j *
          Catlin.dzbar j (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) *
            scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w')]
      refine Finset.sum_congr rfl fun j _ => ?_
      have her : MultiIdx.erase I_univ j.1 j.2 = ⟨Finset.univ.erase j.1, by simp⟩ :=
        MultiIdx.ext rfl
      congr 1
    rw [heq1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Catlin.wedgeSign_def]
    have hcard : (Finset.univ.filter (fun i : Fin (r + 1) => i < j)).card = j.val := by
      have hsub : Finset.univ.filter (fun i : Fin (r + 1) => i < j) = Finset.Iio j := by
        ext i; simp
      rw [hsub, Fin.card_Iio]
    rw [hcard]
  have hv_comp_diff : ∀ K : MultiIdx n r, DifferentiableAt ℝ (fun z => v_coeff K (iota_t z)) w' :=
    fun K => ((hv_comp_smooth K).differentiableOn (by simp)).differentiableAt (hB0.mem_nhds hw')
  have hminor_diff : ∀ (K : MultiIdx n r) (j : Fin (r + 1)),
      DifferentiableAt ℝ (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' :=
    fun K j => ((contDiffOn_scMinorK hB0 hiota0 K _).differentiableOn (by simp)).differentiableAt
      (hB0.mem_nhds hw')
  have hleib : (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
        Catlin.dzbar j (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) *
          scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w') =
      (∑ K : MultiIdx n r, v_coeff K (iota_t w') *
        (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
          Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w')) +
      (∑ K : MultiIdx n r, ∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
        Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' *
        scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') := by
    have hstep_j : ∀ j : Fin (r + 1),
        ((-1 : ℂ) ^ j.val) *
          Catlin.dzbar j (fun z => ∑ K : MultiIdx n r, v_coeff K (iota_t z) *
            scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w' =
        (∑ K : MultiIdx n r, v_coeff K (iota_t w') *
          (((-1 : ℂ) ^ j.val) *
            Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w')) +
        (∑ K : MultiIdx n r, ((-1 : ℂ) ^ j.val) *
          Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' *
          scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') := by
      intro j
      have hsum_rule := Catlin.dzbar_finset_sum (Finset.univ : Finset (MultiIdx n r))
        (F := fun K z => v_coeff K (iota_t z) * scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z)
        (fun K _ => (hv_comp_diff K).mul (hminor_diff K j)) j
      rw [hsum_rule, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Catlin.dzbar_mul (hv_comp_diff K) (hminor_diff K j)]
      ring
    simp_rw [hstep_j, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.mul_sum]
    · exact Finset.sum_comm
  have htermA : (∑ K : MultiIdx n r, v_coeff K (iota_t w') *
        (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
          Catlin.dzbar j (fun z => scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ z) w')) = 0 :=
    Finset.sum_eq_zero fun K _ => by
      rw [scDzbar_scMinorK_sum_eq_zero hB0 hiota0 hw' K, mul_zero]
  have hchain : ∀ (K : MultiIdx n r) (j : Fin (r + 1)),
      Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' =
        ∑ m : Fin n, Catlin.dzbar m (v_coeff K) (iota_t w') * scCoeffZ iota0 w' m j := by
    intro K j
    have hv_at : DifferentiableAt ℝ (v_coeff K) (iota_t w') :=
      ((hv_smooth K).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hmaps hw'))
    have hi_at : DifferentiableAt ℂ iota_t w' := hiota_t.differentiableAt (hB0.mem_nhds hw')
    change Catlin.dzbar j (v_coeff K ∘ iota_t) w' = _
    rw [Catlin.dzbar_comp_holomorphic hv_at hi_at j]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have pm_diff : DifferentiableAt ℂ (fun y : Cn (r + 1) => iota_t y m) w' :=
      (EuclideanSpace.proj (𝕜 := ℂ) m).differentiableAt.comp w' hi_at
    rw [Catlin.dz_of_differentiableAt_complex pm_diff j]
    have hfd : fderiv ℂ (fun y : Cn (r + 1) => iota_t y m) w' =
        (EuclideanSpace.proj (𝕜 := ℂ) m).comp (fderiv ℂ iota_t w') :=
      ((EuclideanSpace.proj (𝕜 := ℂ) m).hasFDerivAt.comp w' hi_at.hasFDerivAt).fderiv
    rw [hfd]
    change conj ((fderiv ℂ iota_t w' (Cn.e j)) m) = scCoeffZ iota0 w' m j
    rw [hfderiv_eq w' hw']
    rfl
  have htermB : (∑ K : MultiIdx n r, ∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
        Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' *
        scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') =
      (-1 : ℂ) ^ p * F0_val := by
    have hinner_K : ∀ K : MultiIdx n r,
        (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
          Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' *
          scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') =
        ∑ m : Fin n, if hm : m ∈ K.1 then 0 else
          Catlin.wedgeSign K.1 m * Catlin.dzbar m (v_coeff K) (iota_t w') *
            (Matrix.of fun a b : Fin (r + 1) =>
              scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).det := by
      intro K
      have hre : (∑ j : Fin (r + 1), ((-1 : ℂ) ^ j.val) *
            Catlin.dzbar j (fun z => v_coeff K (iota_t z)) w' *
            scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') =
          ∑ j : Fin (r + 1), ∑ m : Fin n,
            Catlin.dzbar m (v_coeff K) (iota_t w') *
              (((-1 : ℂ) ^ j.val) * scCoeffZ iota0 w' m j *
                scMinorK iota0 K ⟨Finset.univ.erase j, by simp⟩ w') := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hchain K j, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, scCofactor_scMinorK]
      split_ifs with hm
      · rw [mul_zero]
      · ring
    simp_rw [hinner_K]
    have heq_insert : (∑ K : MultiIdx n r, ∑ m : Fin n,
          if hm : m ∉ K.1 then
            Catlin.wedgeSign ((MultiIdx.insert m K hm).erase m
                (MultiIdx.mem_insert_self m K hm)).1 m *
              Catlin.dzbar m (v_coeff (MultiIdx.erase (MultiIdx.insert m K hm) m
                (MultiIdx.mem_insert_self m K hm))) (iota_t w') *
              (Matrix.of fun a b : Fin (r + 1) =>
                scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).det
          else 0) =
        ∑ K : MultiIdx n r, ∑ m : Fin n,
          if hm : m ∈ K.1 then 0 else
            Catlin.wedgeSign K.1 m * Catlin.dzbar m (v_coeff K) (iota_t w') *
              (Matrix.of fun a b : Fin (r + 1) =>
                scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).det := by
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ K.1
      · simp [hm]
      · simp only [hm, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert]
    rw [← heq_insert]
    rw [show (∑ K : MultiIdx n r, ∑ m : Fin n,
          if hm : m ∉ K.1 then
            Catlin.wedgeSign ((MultiIdx.insert m K hm).erase m
                (MultiIdx.mem_insert_self m K hm)).1 m *
              Catlin.dzbar m (v_coeff (MultiIdx.erase (MultiIdx.insert m K hm) m
                (MultiIdx.mem_insert_self m K hm))) (iota_t w') *
              (Matrix.of fun a b : Fin (r + 1) =>
                scCoeffZ iota0 w' ((MultiIdx.insert m K hm).toTuple a) b).det
          else 0) =
        ∑ J : MultiIdx n (r + 1), ∑ j ∈ J.1.attach,
          Catlin.wedgeSign (J.erase j.1 j.2).1 j.1 *
            Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w') *
            (Matrix.of fun a b : Fin (r + 1) => scCoeffZ iota0 w' (J.toTuple a) b).det
      from (MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
        (fun m J hm => Catlin.wedgeSign (J.erase m hm).1 m *
          Catlin.dzbar m (v_coeff (MultiIdx.erase J m hm)) (iota_t w') *
          (Matrix.of fun a b : Fin (r + 1) => scCoeffZ iota0 w' (J.toTuple a) b).det)).symm]
    have hcollapse : (∑ J : MultiIdx n (r + 1), ∑ j ∈ J.1.attach,
          Catlin.wedgeSign (J.erase j.1 j.2).1 j.1 *
            Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w') *
            (Matrix.of fun a b : Fin (r + 1) => scCoeffZ iota0 w' (J.toTuple a) b).det) =
        ∑ J : MultiIdx n (r + 1),
          (Matrix.of fun a b : Fin (r + 1) => scCoeffZ iota0 w' (J.toTuple a) b).det *
            (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
              Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w')) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MultiIdx.coe_erase, Catlin.wedgeSign_erase_self]
      ring
    rw [hcollapse]
    have hsign_mul : ∀ J : MultiIdx n (r + 1),
        (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
          Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w')) =
        (-1 : ℂ) ^ p * (if J = firstMultiIdx hq_le then F0_val else 0) := by
      intro J
      have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
            Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w'))
          = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) *
              (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
                Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w')) := by
              rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p *
              ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
                Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w')) := by ring
        _ = (-1 : ℂ) ^ p * (if J = firstMultiIdx hq_le then F0_val else 0) := by
              rw [hdbar_v J]
    simp_rw [hsign_mul]
    rw [Finset.sum_eq_single (firstMultiIdx hq_le)]
    · simp only [↓reduceIte, hJ0_det, one_mul]
    · intro J _ hne
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [Catlin.Standard.Holomorphic.dbarCoord_coeff, koszulSign, hattach, hleib, htermA, zero_add, htermB]
  dsimp only [I_univ]
  ring

private theorem scStep3_pos {n p q : ℕ} (hq : 1 ≤ q) (hq_le : q ≤ n)
    {B_0 : Set (Cn q)} (hB0 : IsOpen B_0)
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {iota0 iota_t : Cn q → Cn n}
    (hiota0 : DifferentiableOn ℂ iota0 B_0)
    (hiota_t : DifferentiableOn ℂ iota_t B_0)
    (hfderiv_eq : ∀ z ∈ B_0, fderiv ℂ iota_t z = fderiv ℂ iota0 z)
    (hmaps : Set.MapsTo iota_t B_0 Ω)
    {w' : Cn q} (hw' : w' ∈ B_0)
    (hJ0_det : (Matrix.of fun a b : Fin q =>
      scCoeffZ iota0 w' ((firstMultiIdx hq_le).toTuple a) b).det = 1)
    (v_coeff : MultiIdx n (q - 1) → Cn n → ℂ)
    (hv_smooth : ∀ K : MultiIdx n (q - 1), ContDiffOn ℝ ∞ (v_coeff K) Ω)
    (F0_val : ℂ)
    (hdbar_v : ∀ J : MultiIdx n q,
      (-1 : ℂ) ^ p * ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
        Catlin.dzbar j.1 (v_coeff (MultiIdx.erasePred J j.1 j.2)) (iota_t w') =
        if J = firstMultiIdx hq_le then F0_val else 0)
    (v_vecs : Fin (2 * q) → Cn q) :
    let I_univ : MultiIdx q q :=
      ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin q)⟩
    extDeriv (fun z => ∑ K : MultiIdx n (q - 1),
        v_coeff K (iota_t z) •
          Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM hq iota0 K z))
      w' (v_vecs ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q)) =
      (-1 : ℂ) ^ p * F0_val *
        ((-1 : ℂ) ^ q *
          Catlin.Standard.Holomorphic.dzDzbarAlt (n := q) I_univ I_univ
            (v_vecs ∘ Fin.cast (by omega : q + q = 2 * q))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hdbar' : ∀ J : MultiIdx n (r + 1),
      (-1 : ℂ) ^ p * ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
        Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w') =
        if J = firstMultiIdx hq_le then F0_val else 0 := by
    intro J
    have hsum : (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
          Catlin.dzbar j.1 (v_coeff (MultiIdx.erase J j.1 j.2)) (iota_t w')) =
        ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
          Catlin.dzbar j.1 (v_coeff (MultiIdx.erasePred J j.1 j.2)) (iota_t w') := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (MultiIdx.erase J j.1 j.2 : MultiIdx n (Nat.succ r - 1)) =
          MultiIdx.erasePred J j.1 j.2 from MultiIdx.ext rfl]
    rw [hsum]
    exact hdbar_v J
  exact scStep3_core hq hq_le hB0 hΩ hiota0 hiota_t hfderiv_eq hmaps hw' hJ0_det v_coeff hv_smooth
    F0_val hdbar' v_vecs

private theorem scJ0_det {n q : ℕ} (hq_le : q ≤ n)
    (iota0 : Cn q → Cn n) (wPrime0 : Cn q)
    (hiota0_proj : ∀ z : Cn q, projPrime q (iota0 z) = z + wPrime0)
    {B_0 : Set (Cn q)} (hB_0 : IsOpen B_0) (hiota0_holo : DifferentiableOn ℂ iota0 B_0)
    {w' : Cn q} (hw' : w' ∈ B_0) :
    (Matrix.of fun a b : Fin q =>
      scCoeffZ iota0 w' ((firstMultiIdx hq_le).toTuple a) b).det = 1 := by
  have hmat1 : (Matrix.of fun a b : Fin q =>
      scCoeffZ iota0 w' ((firstMultiIdx hq_le).toTuple a) b) = 1 := by
    ext a b
    rw [toTuple_firstMultiIdx hq_le]
    have heq_coord : (fun z : Cn q => iota0 z (Fin.castLE hq_le a)) =
        fun z : Cn q => z a + wPrime0 a := by
      funext z
      rw [← projPrime_apply_of_le hq_le (iota0 z) a, hiota0_proj z]
      rfl
    have hi0_at : DifferentiableAt ℂ iota0 w' :=
      hiota0_holo.differentiableAt (hB_0.mem_nhds hw')
    have hcomp : fderiv ℂ (fun z : Cn q => iota0 z (Fin.castLE hq_le a)) w' =
        (EuclideanSpace.proj (𝕜 := ℂ) (Fin.castLE hq_le a)).comp (fderiv ℂ iota0 w') :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (Fin.castLE hq_le a)).hasFDerivAt.comp w'
        hi0_at.hasFDerivAt).fderiv
    have hlin : fderiv ℂ (fun z : Cn q => z a + wPrime0 a) w' =
        (EuclideanSpace.proj (𝕜 := ℂ) a) := by
      have hd : HasFDerivAt (fun z : Cn q => z a + wPrime0 a)
          (EuclideanSpace.proj (𝕜 := ℂ) a) w' :=
        (EuclideanSpace.proj (𝕜 := ℂ) a).hasFDerivAt.add_const (wPrime0 a)
      exact hd.fderiv
    have hfd_val : (fderiv ℂ iota0 w' (Cn.e b)) (Fin.castLE hq_le a) =
        Cn.e b a := by
      have h1 := congrArg (fun L : Cn q →L[ℂ] ℂ => L (Cn.e b)) hcomp
      have h2 : fderiv ℂ (fun z : Cn q => iota0 z (Fin.castLE hq_le a)) w' (Cn.e b) =
          fderiv ℂ (fun z : Cn q => z a + wPrime0 a) w' (Cn.e b) := by
        rw [heq_coord]
      rw [h2, hlin] at h1
      exact h1.symm
    dsimp only [Matrix.of_apply, scCoeffZ]
    rw [hfd_val, Cn.e_apply, Matrix.one_apply]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  rw [hmat1, Matrix.det_one]

private theorem scStep7 (q : ℕ) :
    let I_univ : MultiIdx q q := ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin q)⟩
    (-1 : ℂ) ^ q *
      Catlin.Standard.Holomorphic.dzDzbarAlt (n := q) I_univ I_univ
        (realBasisVec q ∘ Fin.cast (by omega : q + q = 2 * q)) =
      (-1 : ℂ) ^ (q * (q - 1) / 2) * (2 * Complex.I) ^ q := by
  intro I_univ
  have hI_tup : I_univ.toTuple = id := by
    have hsub : I_univ = firstMultiIdx (le_refl q) := by
      apply MultiIdx.ext
      ext j
      simp [I_univ, firstMultiIdx, MultiIdx.mem_ofTuple]
    rw [hsub, toTuple_firstMultiIdx]
    rfl
  let eFin : Fin (q + q) ≃ Fin (2 * q) := finCongr (by omega : q + q = 2 * q)
  have hmat_eq : (Matrix.of fun a b : Fin (q + q) =>
        Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
          (Catlin.Standard.Holomorphic.dzbarAltForm ∘ I_univ.toTuple) a
          (realBasisVec q (Fin.cast (by omega : q + q = 2 * q) b))) =
      (Matrix.of fun a b : Fin (2 * q) =>
        dzDzbarRowFn q a (realBasisVec q b)).submatrix eFin eFin := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, eFin, finCongr_apply, hI_tup]
    induction a using Fin.addCases with
    | left i =>
      have hi : (Fin.cast (by omega : q + q = 2 * q) (Fin.castAdd q i)).val < q := i.isLt
      simp [dzDzbarRowFn]
    | right i =>
      have hi : ¬ (Fin.cast (by omega : q + q = 2 * q) (Fin.natAdd q i)).val < q := by
        simp
      simp only [Fin.append_right, dzDzbarRowFn, hi, ↓reduceDIte]
      congr 2
      ext
      simp
  change (-1 : ℂ) ^ q *
    (Matrix.of fun a b : Fin (q + q) =>
      Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
        (Catlin.Standard.Holomorphic.dzbarAltForm ∘ I_univ.toTuple) a
        (realBasisVec q (Fin.cast (by omega : q + q = 2 * q) b))).det = _
  rw [hmat_eq, Matrix.det_submatrix_equiv_self]
  exact det_dzDzbarRowFn_realBasisVec q

private theorem contDiffOn_partialRe_iterate {n : ℕ} (j : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ ((partialRe j)^[k] f) U
  | 0 => hf
  | k + 1 => by
    have ih := contDiffOn_partialRe_iterate j hU hf k
    intro z hz
    have hcd : ContDiffAt ℝ ∞ ((partialRe j)^[k] f) z := ih.contDiffAt (hU.mem_nhds hz)
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ ((partialRe j)^[k] f)) z := hcd.fderiv_right (by simp)
    have happ : ContDiffAt ℝ ∞
        (fun x => (ContinuousLinearMap.apply ℝ ℂ (Cn.e j)) (fderiv ℝ ((partialRe j)^[k] f) x)) z :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e j)).contDiff.contDiffAt.comp z hfd
    have h_eq : ((partialRe j)^[k + 1] f) = fun x =>
        (ContinuousLinearMap.apply ℝ ℂ (Cn.e j)) (fderiv ℝ ((partialRe j)^[k] f) x) := by
      funext x
      rw [Function.iterate_succ_apply']
      rfl
    rw [h_eq]
    exact happ.contDiffWithinAt

private theorem hasDerivAt_partialRe_line {n : ℕ} (j : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (z₀ : Cn n) {t : ℝ}
    (ht : z₀ + t • Cn.e j ∈ U) :
    HasDerivAt (fun s : ℝ => g (z₀ + s • Cn.e j))
      (partialRe j g (z₀ + t • Cn.e j)) t := by
  have hg_at : DifferentiableAt ℝ g (z₀ + t • Cn.e j) :=
    (hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => z₀ + s • Cn.e j) (Cn.e j) t := by
    convert ((hasDerivAt_id' t).smul_const (Cn.e j)).const_add z₀
    simp
  convert hg_at.hasFDerivAt.comp_hasDerivAt t hline <;> rfl

private theorem iteratedDeriv_partialRe_line {n : ℕ} (j : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    (z₀ : Cn n) {r : ℝ} (hmem : ∀ t ∈ Metric.ball (0 : ℝ) r, z₀ + t • Cn.e j ∈ U) :
    ∀ (k : ℕ) {g : Cn n → ℂ}, ContDiffOn ℝ ∞ g U →
      ∀ t ∈ Metric.ball (0 : ℝ) r,
        iteratedDeriv k (fun s : ℝ => g (z₀ + s • Cn.e j)) t =
          ((partialRe j)^[k] g) (z₀ + t • Cn.e j)
  | 0, g, _hg, t, _ht => by
    simp [iteratedDeriv_zero]
  | k + 1, g, hg, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s : ℝ => g (z₀ + s • Cn.e j)) =ᶠ[nhds t]
        fun s : ℝ => ((partialRe j)^[k] g) (z₀ + s • Cn.e j) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs =>
        iteratedDeriv_partialRe_line j hU z₀ hmem k hg s hs
    rw [hev.deriv_eq]
    have hgk : ContDiffOn ℝ ∞ ((partialRe j)^[k] g) U := contDiffOn_partialRe_iterate j hU hg k
    have hd := hasDerivAt_partialRe_line j hU hgk z₀ (hmem t ht)
    rw [hd.deriv, Function.iterate_succ_apply']

private theorem iterate_partialRe_eq_iterate_dz {n : ℕ} (j : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    {h : Cn n → ℂ} (hh : DifferentiableOn ℂ h U) :
    ∀ k : ℕ, DifferentiableOn ℂ ((dz j)^[k] h) U ∧
      ∀ z ∈ U, ((partialRe j)^[k] h) z = ((dz j)^[k] h) z
  | 0 => ⟨hh, fun _ _ => rfl⟩
  | k + 1 => by
    obtain ⟨hhk, heqk⟩ := iterate_partialRe_eq_iterate_dz j hU hh k
    have hhol : DifferentiableOn ℂ ((dz j)^[k + 1] h) U := by
      have h_eq : ((dz j)^[k + 1] h) = dz j ((dz j)^[k] h) := by
        funext z
        rw [Function.iterate_succ_apply']
      rw [h_eq]
      exact hhk.dz_holomorphic hU j
    refine ⟨hhol, fun z hz => ?_⟩
    have hev : ((partialRe j)^[k] h) =ᶠ[nhds z] ((dz j)^[k] h) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) heqk
    have hfd : fderiv ℝ ((partialRe j)^[k] h) z = fderiv ℝ ((dz j)^[k] h) z := hev.fderiv_eq
    have hd_at : DifferentiableAt ℂ ((dz j)^[k] h) z := hhk.differentiableAt (hU.mem_nhds hz)
    have hsum := Catlin.dzDir_add_dzbarDir (Cn.e j) ((dz j)^[k] h) z
    have hbar : Catlin.dzbar j ((dz j)^[k] h) z = 0 :=
      Catlin.dzbar_of_differentiableAt_complex hd_at j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change fderiv ℝ ((partialRe j)^[k] h) z (Cn.e j) = dz j ((dz j)^[k] h) z
    rw [hfd, ← hsum]
    change dz j ((dz j)^[k] h) z + Catlin.dzbar j ((dz j)^[k] h) z = dz j ((dz j)^[k] h) z
    rw [hbar, add_zero]

private theorem scSphereInt_hasDerivAt {n q : ℕ}
    (j : Fin n) {U : Set (Cn n)} (hU : IsOpen U)
    (v_K : Cn n → ℂ) (hv : ContDiffOn ℝ ∞ v_K U)
    (iota0 : Cn q → Cn n) (τ r_t : ℝ)
    (hiota0_sphere_cont : Continuous fun u : Metric.sphere (0 : Cn q) 1 => iota0 (τ • u.1))
    (hmaps : ∀ t ∈ Metric.ball (0 : ℝ) r_t, ∀ u : Metric.sphere (0 : Cn q) 1,
      iota0 (τ • u.1) + t • Cn.e j ∈ U)
    (phi : Fin (2 * q) → Metric.sphere (0 : Cn q) 1 → ℂ)
    (hphi_cont : ∀ m : Fin (2 * q), Continuous (phi m))
    (iter : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ Metric.ball (0 : ℝ) r_t) :
    HasDerivAt
      (fun t : ℝ =>
        ∫ u : Metric.sphere (0 : Cn q) 1,
          (∑ m : Fin (2 * q),
            ((partialRe j)^[iter] v_K) (iota0 (τ • u.1) + t • Cn.e j) * phi m u)
          ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere)
      (∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q),
          ((partialRe j)^[iter + 1] v_K) (iota0 (τ • u.1) + t₀ • Cn.e j) * phi m u)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere)
      t₀ := by
  let μ_S : MeasureTheory.Measure (Metric.sphere (0 : Cn q) 1) :=
    (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere
  let F : ℝ → Metric.sphere (0 : Cn q) 1 → ℂ := fun t u =>
    ∑ m : Fin (2 * q), ((partialRe j)^[iter] v_K) (iota0 (τ • u.1) + t • Cn.e j) * phi m u
  let F' : ℝ → Metric.sphere (0 : Cn q) 1 → ℂ := fun t u =>
    ∑ m : Fin (2 * q), ((partialRe j)^[iter + 1] v_K) (iota0 (τ • u.1) + t • Cn.e j) * phi m u
  have hg_cd : ContDiffOn ℝ ∞ ((partialRe j)^[iter] v_K) U :=
    contDiffOn_partialRe_iterate j hU hv iter
  have hg1_cd : ContDiffOn ℝ ∞ ((partialRe j)^[iter + 1] v_K) U :=
    contDiffOn_partialRe_iterate j hU hv (iter + 1)
  have ht₀_abs : |t₀| < r_t := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using ht₀
  let δ_t : ℝ := (r_t - |t₀|) / 2
  have hδ_pos : 0 < δ_t := by dsimp [δ_t]; linarith
  have hcb_sub : Metric.closedBall t₀ δ_t ⊆ Metric.ball (0 : ℝ) r_t := by
    intro t ht
    simp only [Metric.mem_closedBall, Real.dist_eq] at ht
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    have htri : |t| ≤ |t - t₀| + |t₀| := by
      have := abs_add_le (t - t₀) t₀
      simpa [sub_add_cancel] using this
    dsimp [δ_t] at ht
    linarith
  have hball_sub : Metric.ball t₀ δ_t ⊆ Metric.ball (0 : ℝ) r_t :=
    Metric.ball_subset_closedBall.trans hcb_sub
  have hF_cont : ∀ t ∈ Metric.ball (0 : ℝ) r_t, Continuous (F t) := by
    intro t ht
    refine continuous_finsetSum Finset.univ fun m _ => ?_
    have hcomp_t : Continuous fun u : Metric.sphere (0 : Cn q) 1 => iota0 (τ • u.1) + t • Cn.e j :=
      hiota0_sphere_cont.add continuous_const
    have hvg : Continuous fun u : Metric.sphere (0 : Cn q) 1 =>
        ((partialRe j)^[iter] v_K) (iota0 (τ • u.1) + t • Cn.e j) :=
      continuousOn_univ.mp (hg_cd.continuousOn.comp hcomp_t.continuousOn fun u _ => hmaps t ht u)
    exact hvg.mul (hphi_cont m)
  have hF'_cont_t₀ : Continuous (F' t₀) := by
    refine continuous_finsetSum Finset.univ fun m _ => ?_
    have hcomp_t : Continuous fun u : Metric.sphere (0 : Cn q) 1 => iota0 (τ • u.1) + t₀ • Cn.e j :=
      hiota0_sphere_cont.add continuous_const
    have hvg : Continuous fun u : Metric.sphere (0 : Cn q) 1 =>
        ((partialRe j)^[iter + 1] v_K) (iota0 (τ • u.1) + t₀ • Cn.e j) :=
      continuousOn_univ.mp (hg1_cd.continuousOn.comp hcomp_t.continuousOn fun u _ => hmaps t₀ ht₀ u)
    exact hvg.mul (hphi_cont m)
  have hcomp_P : IsCompact (Metric.closedBall t₀ δ_t ×ˢ (Set.univ : Set (Metric.sphere (0 : Cn q) 1))) :=
    (isCompact_closedBall t₀ δ_t).prod isCompact_univ
  have hcont_P : ContinuousOn (fun p : ℝ × Metric.sphere (0 : Cn q) 1 => F' p.1 p.2)
      (Metric.closedBall t₀ δ_t ×ˢ (Set.univ : Set (Metric.sphere (0 : Cn q) 1))) := by
    refine continuousOn_finsetSum Finset.univ fun m _ => ?_
    have hmap_cont : Continuous fun p : ℝ × Metric.sphere (0 : Cn q) 1 =>
        iota0 (τ • p.2.1) + p.1 • Cn.e j :=
      (hiota0_sphere_cont.comp continuous_snd).add (continuous_fst.smul continuous_const)
    have hg1_P : ContinuousOn
        (fun p : ℝ × Metric.sphere (0 : Cn q) 1 =>
          ((partialRe j)^[iter + 1] v_K) (iota0 (τ • p.2.1) + p.1 • Cn.e j))
        (Metric.closedBall t₀ δ_t ×ˢ (Set.univ : Set (Metric.sphere (0 : Cn q) 1))) :=
      hg1_cd.continuousOn.comp hmap_cont.continuousOn fun p hp =>
        hmaps p.1 (hcb_sub hp.1) p.2
    exact hg1_P.mul ((hphi_cont m).comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := hcomp_P.exists_bound_of_continuousOn hcont_P
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_S) (F := F) (F' := F')
    (bound := fun _ => M) (Metric.ball_mem_nhds t₀ hδ_pos) ?_ ?_ ?_ ?_
    (MeasureTheory.integrable_const M) ?_).2
  · exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht₀) fun t ht =>
      (hF_cont t ht).aestronglyMeasurable
  · exact (hF_cont t₀ ht₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hF'_cont_t₀.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u t ht => ?_
    exact hM (t, u) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ u⟩
  · refine Filter.Eventually.of_forall fun u t ht => ?_
    have hd_line : HasDerivAt
        (fun s : ℝ => ((partialRe j)^[iter] v_K) (iota0 (τ • u.1) + s • Cn.e j))
        (((partialRe j)^[iter + 1] v_K) (iota0 (τ • u.1) + t • Cn.e j)) t := by
      have hd0 := hasDerivAt_partialRe_line j hU hg_cd (iota0 (τ • u.1)) (hmaps t (hball_sub ht) u)
      simpa only [Function.iterate_succ_apply'] using hd0
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (2 * q)))) fun m _ =>
      hd_line.mul_const (phi m u)
    have hfn_eq : (fun s : ℝ => F s u) =
        ∑ m ∈ (Finset.univ : Finset (Fin (2 * q))),
          fun s : ℝ => ((partialRe j)^[iter] v_K) (iota0 (τ • u.1) + s • Cn.e j) * phi m u := by
      funext s
      simp only [F, Finset.sum_apply]
    rw [hfn_eq]
    exact hsum

private theorem scStep8_ball {q : ℕ} (hq : 0 < q) {r₁ c₁ cPrime σ : ℝ}
    (hr₁ : 0 < r₁) (hc₁ : 0 < c₁) (hσ : 0 < σ)
    (h2c : 2 * cPrime = c₁) (hsqrt : Real.sqrt (q : ℝ) * r₁ = cPrime)
    {H : Cn q → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball (0 : Cn q) (3 * c₁ * σ))) :
    (∫ w' in Metric.ball (0 : Cn q) (c₁ * σ),
      H w' * ∏ j : Fin q,
        (dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) (w' j) / (w' j) * (2 * Complex.I))) =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ q * H 0 := by
  let τ : ℝ := c₁ * σ
  let R : ℝ := 2 * r₁ * σ
  have hR : r₁ * σ < R := by dsimp [R]; linarith [mul_pos hr₁ hσ]
  have hpoly_sub : scPolyBall q R ⊆ Metric.ball (0 : Cn q) τ := by
    intro w' hw'
    rw [Metric.mem_ball, dist_zero_right]
    have hsq_lt : ‖w'‖ ^ 2 < τ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hlt_sum : (∑ j : Fin q, ‖w' j‖ ^ 2) < ∑ _j : Fin q, R ^ 2 := by
        refine Finset.sum_lt_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw' j).le 2) ?_
        refine ⟨⟨0, hq⟩, Finset.mem_univ _, ?_⟩
        exact pow_lt_pow_left₀ (hw' ⟨0, hq⟩) (norm_nonneg _) two_ne_zero
      calc (∑ j : Fin q, ‖w' j‖ ^ 2)
          < ∑ _j : Fin q, R ^ 2 := hlt_sum
        _ = (q : ℝ) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 * (Real.sqrt (q : ℝ) * r₁) * σ) ^ 2 := by
            dsimp only [R]
            simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
            ring
        _ = τ ^ 2 := by
            congr 1
            rw [hsqrt, show 2 * cPrime * σ = (2 * cPrime) * σ by ring, h2c]
    have hτ_pos : 0 < τ := mul_pos hc₁ hσ
    exact (sq_lt_sq₀ (norm_nonneg w') hτ_pos.le).mp hsq_lt
  have hzero_outside : ∀ w' : Cn q, (∃ j : Fin q, r₁ * σ ≤ ‖w' j‖) →
      (∏ j : Fin q,
        (dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) (w' j) / (w' j) * (2 * Complex.I))) = 0 := by
    rintro w' ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hne : w' j ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hj
      have : 0 < r₁ * σ := mul_pos hr₁ hσ
      linarith
    rw [dzbarDir_fTilde_div hr₁ hσ (w' j)]
    simp only [hne, ↓reduceIte]
    have hdiv : r₁ ≤ ‖w' j‖ / σ := (le_div_iff₀ hσ).mpr hj
    rw [deriv_eta0_eq_zero_of_ge hr₁ hdiv]
    simp
  have hsdiff_zero : ∀ w' ∈ Metric.ball (0 : Cn q) τ \ scPolyBall q R,
      H w' * ∏ j : Fin q,
        (dzbarDir (1 : ℂ) (fun z : ℂ => ((eta0 r₁ (‖z‖ / σ) : ℝ) : ℂ)) (w' j) / (w' j) * (2 * Complex.I)) = 0 := by
    rintro w' ⟨_, hw'_not⟩
    have hex : ∃ j : Fin q, r₁ * σ ≤ ‖w' j‖ := by
      by_contra hnot
      push Not at hnot
      apply hw'_not
      intro j
      exact lt_of_lt_of_le (hnot j) hR.le
    rw [hzero_outside w' hex, mul_zero]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    Metric.isOpen_ball.measurableSet hpoly_sub hsdiff_zero]
  have hB : Metric.ball (0 : Cn q) τ ⊆ Metric.ball (0 : Cn q) (3 * c₁ * σ) :=
    Metric.ball_subset_ball (by dsimp [τ]; linarith [mul_pos hc₁ hσ])
  exact scCauchy_polyBall_pos hq hr₁ hσ hR (hH.mono (hpoly_sub.trans hB))

private theorem scStep11_core {n p q : ℕ} (j : Fin n) {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (vK : MultiIdx n (q - 1) → Cn n → ℂ) (hvK : ∀ K, ContDiffOn ℝ ∞ (vK K) Ω)
    {h : Cn n → ℂ} (hh : DifferentiableOn ℂ h Ω)
    (iota0 : Cn q → Cn n) (τ r_t : ℝ) (hr_t : 0 < r_t)
    (hiota0_sphere_cont : Continuous fun u : Metric.sphere (0 : Cn q) 1 => iota0 (τ • u.1))
    (zSigma : Cn n)
    (hz_line : ∀ t ∈ Metric.ball (0 : ℝ) r_t, zSigma + t • Cn.e j ∈ Ω)
    (hsphere_line : ∀ t ∈ Metric.ball (0 : ℝ) r_t, ∀ u : Metric.sphere (0 : Cn q) 1,
      iota0 (τ • u.1) + t • Cn.e j ∈ Ω)
    (psi1 : Fin (2 * q) → Metric.sphere (0 : Cn q) 1 → ℂ)
    (psi2 : MultiIdx n (q - 1) → Fin (2 * q) → Metric.sphere (0 : Cn q) 1 → ℂ)
    (hpsi1_cont : ∀ m, Continuous (psi1 m))
    (hpsi2_cont : ∀ K m, Continuous (psi2 K m))
    (hG0_eq : ∀ t ∈ Metric.ball (0 : ℝ) r_t,
      (∑ K : MultiIdx n (q - 1),
        ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Cn q) 1,
            (∑ m : Fin (2 * q), psi1 m u * (vK K (iota0 (τ • u.1) + t • Cn.e j) * psi2 K m u))
            ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere) =
        (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
          h (zSigma + t • Cn.e j))
    (k : ℕ) :
    (∑ K : MultiIdx n (q - 1),
      ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Cn q) 1,
          (∑ m : Fin (2 * q),
            psi1 m u * (((partialRe j)^[k] (vK K)) (iota0 (τ • u.1)) * psi2 K m u))
          ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere) =
      (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
        ((dz j)^[k] h) zSigma := by
  let phi (K : MultiIdx n (q - 1)) (m : Fin (2 * q)) (u : Metric.sphere (0 : Cn q) 1) : ℂ :=
    psi1 m u * psi2 K m u
  have hphi_cont : ∀ K m, Continuous (phi K m) := fun K m => (hpsi1_cont m).mul (hpsi2_cont K m)
  let G (iter : ℕ) (t : ℝ) : ℂ :=
    ∑ K : MultiIdx n (q - 1),
      ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Cn q) 1,
          (∑ m : Fin (2 * q),
            ((partialRe j)^[iter] (vK K)) (iota0 (τ • u.1) + t • Cn.e j) * phi K m u)
          ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r_t := Metric.mem_ball_self hr_t
  have hzSigma_mem : zSigma ∈ Ω := by simpa using hz_line 0 h0_mem
  have hG_deriv : ∀ iter : ℕ, ∀ t₀ ∈ Metric.ball (0 : ℝ) r_t,
      HasDerivAt (G iter) (G (iter + 1) t₀) t₀ := by
    intro iter t₀ ht₀
    have hterm : ∀ K : MultiIdx n (q - 1),
        HasDerivAt
          (fun t : ℝ =>
            ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
              ∫ u : Metric.sphere (0 : Cn q) 1,
                (∑ m : Fin (2 * q),
                  ((partialRe j)^[iter] (vK K)) (iota0 (τ • u.1) + t • Cn.e j) * phi K m u)
                ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere)
          (((τ ^ (2 * q - 1) : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : Cn q) 1,
              (∑ m : Fin (2 * q),
                ((partialRe j)^[iter + 1] (vK K)) (iota0 (τ • u.1) + t₀ • Cn.e j) * phi K m u)
              ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere)
          t₀ := fun K =>
      (scSphereInt_hasDerivAt j hΩ (vK K) (hvK K) iota0 τ r_t hiota0_sphere_cont hsphere_line
        (phi K) (hphi_cont K) iter ht₀).const_mul _
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (MultiIdx n (q - 1)))) fun K _ => hterm K
    have hG_eq : G iter = ∑ K ∈ (Finset.univ : Finset (MultiIdx n (q - 1))), fun t : ℝ =>
        ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Cn q) 1,
            (∑ m : Fin (2 * q),
              ((partialRe j)^[iter] (vK K)) (iota0 (τ • u.1) + t • Cn.e j) * phi K m u)
            ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere := by
      funext t
      simp only [G, Finset.sum_apply]
    rw [hG_eq]
    exact hsum
  have hG_iter : ∀ (m iter : ℕ), ∀ t₀ ∈ Metric.ball (0 : ℝ) r_t,
      iteratedDeriv m (G iter) t₀ = G (iter + m) t₀ := by
    intro m
    induction m with
    | zero =>
      intro iter t₀ _
      simp [iteratedDeriv_zero]
    | succ m ih =>
      intro iter t₀ ht₀
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m (G iter) =ᶠ[nhds t₀] G (iter + m) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht₀) fun s hs => ih iter s hs
      rw [hev.deriv_eq, (hG_deriv (iter + m) t₀ ht₀).deriv, add_assoc]
  have h_lhs : iteratedDeriv k (G 0) 0 = G k 0 := by
    simpa using hG_iter k 0 0 h0_mem
  have hG0_eq' : ∀ t ∈ Metric.ball (0 : ℝ) r_t,
      G 0 t = (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
        h (zSigma + t • Cn.e j) := by
    intro t ht
    rw [← hG0_eq t ht]
    dsimp only [G]
    refine Finset.sum_congr rfl fun K _ => ?_
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [phi, Function.iterate_zero_apply]
    ring
  have h_rhs : iteratedDeriv k (G 0) 0 =
      (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
        ((dz j)^[k] h) zSigma := by
    have hev0 : G 0 =ᶠ[nhds (0 : ℝ)] fun t : ℝ =>
        (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
          h (zSigma + t • Cn.e j) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_t) hG0_eq'
    rw [hev0.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
    have hh_cd : ContDiffOn ℝ ∞ h Ω := hh.contDiffOn_real hΩ le_rfl
    have hid := iteratedDeriv_partialRe_line j hΩ zSigma hz_line k hh_cd 0 h0_mem
    rw [hid, zero_smul, add_zero,
      (iterate_partialRe_eq_iterate_dz j hΩ hh k).2 zSigma hzSigma_mem]
  have hG0_k :
      (∑ K : MultiIdx n (q - 1),
        ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Cn q) 1,
            (∑ m : Fin (2 * q),
              psi1 m u * (((partialRe j)^[k] (vK K)) (iota0 (τ • u.1)) * psi2 K m u))
            ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere) = G k 0 := by
    dsimp only [G]
    refine Finset.sum_congr rfl fun K _ => ?_
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [phi]
    rw [zero_smul, add_zero]
    ring
  rw [hG0_k, ← h_lhs, h_rhs]

/-- [c83:aux:W9-stokes-cauchy] Stokes–Cauchy sphere integral identity `|∑_K ∫_{∂B^q_{c_1 σ}(0)} (∂^k_{x_n} v^E_{I_0 K})(ι_0(w')) ι_0^*(d z̄_K) ∧ dw'| = (2π)^q k! ((A + 1) δ)^{-(k + 1)}` for every `k ≥ 0`. -/
theorem stokesCauchy {n p q : ℕ} (fs : familyStanding n p q) {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_zero : γ (fs.wPrime σ) = fs.wDoublePrime σ)
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    (hγ_r : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
      |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ)
    {tSigma : ℝ}
    (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar)
    (hpSigma : fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx ∈ frontier fs.st.S.Ω)
    {h : Cn n → ℂ}
    (hh_holo : DifferentiableOn ℂ h fs.st.S.Ω)
    (hh_line : ∀ ζ : ℂ,
      joinTan (projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx)) ζ ∈ fs.st.S.Ω →
        h (joinTan (projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx)) ζ) =
          (ζ - (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx) fs.st.S.normalIdx -
            ((fs.delta σ : ℝ) : ℂ))⁻¹)
    (hh_deriv : ∀ k : ℕ,
      ‖((dz fs.st.S.normalIdx)^[k] h)
          (joinTan (projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx))
            ((fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx) fs.st.S.normalIdx -
              ((fs.A * fs.delta σ : ℝ) : ℂ)))‖ =
        (k.factorial : ℝ) * ((fs.A + 1) * fs.delta σ) ^ (-((k : ℝ) + 1)))
    {v : PQForm n p (q - 1)}
    (hv_smooth : ContDiffOn ℝ ∞ v fs.st.S.Ω)
    (hv_dbar : ∀ z ∈ fs.st.S.Ω, fs.st.S.dbarPred v z = datumF fs σ h z) :
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    let iota0 : Cn q → Cn n := fun w' => Φ (joinSplit w' aSigma)
    let τ : ℝ := fs.c1 * σ
    let eR (m : Fin (2 * q)) : Cn q :=
      if m.val % 2 = 0 then
        Cn.e ⟨m.val / 2, by omega⟩
      else
        Complex.I • Cn.e ⟨m.val / 2, by omega⟩
    let xCoord (m : Fin (2 * q)) (u : Cn q) : ℝ :=
      if m.val % 2 = 0 then
        (u ⟨m.val / 2, by omega⟩).re
      else
        (u ⟨m.val / 2, by omega⟩).im
    let rowForm (K : MultiIdx n (q - 1)) (w' : Cn q) (a : Fin (2 * q - 1)) (u : Cn q) : ℂ :=
      if ha : a.val < q - 1 then
        conj ((fderiv ℝ iota0 w' u) (K.toTuple ⟨a.val, ha⟩))
      else
        u ⟨a.val - (q - 1), by have := fs.st.hq_pos; omega⟩
    let cCoeff (K : MultiIdx n (q - 1)) (w' : Cn q)
        (M : MultiIdx (2 * q) (2 * q - 1)) : ℂ :=
      (Matrix.of fun a b : Fin (2 * q - 1) => rowForm K w' a (eR (M.toTuple b))).det
    ∀ k : ℕ,
      ‖∑ K : MultiIdx n (q - 1),
        ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Cn q) 1,
            (∑ m : Fin (2 * q),
              ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
                (((partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff v fs.I0 K)) (iota0 (τ • u.1)) *
                  cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩))
            ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere‖ =
        (2 * Real.pi) ^ q * (k.factorial : ℝ) * ((fs.A + 1) * fs.delta σ) ^ (-((k : ℝ) + 1)) := by
  intro e_last aSigma Φ iota0 τ eR xCoord rowForm cCoeff
  let _ := hh_line
  let e_n : Cn n := Cn.e fs.st.S.normalIdx
  let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
  let iota : ℝ → Cn q → Cn n := fun t w' => Φ (joinSplit w' (aSigma + t • e_last))
  let zSigma : Cn n :=
    joinTan (projTan (fs.wSigma σ + tSigma • e_n))
      ((fs.wSigma σ + tSigma • e_n) fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ))
  let r_t : ℝ := fs.b * fs.delta σ / 2
  let I_univ : MultiIdx q q :=
    ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin q)⟩
  let rowCLM (K : MultiIdx n (q - 1)) (w' : Cn q) : Fin (2 * q - 1) → (Cn q →L[ℝ] ℂ) :=
    scRowCLM fs.st.hq_pos iota0 K w'
  let betaWedge (t : ℝ) (w' : Cn q) : Cn q [⋀^Fin (2 * q - 1)]→L[ℝ] ℂ :=
    ∑ K : MultiIdx n (q - 1),
      PQForm.coeff v fs.I0 K (iota t w') • Catlin.Standard.Holomorphic.wedge1Forms (rowCLM K w')
  let sphereInt (t : ℝ) : ℂ :=
    ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
      ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q),
          ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
            betaWedge t (τ • u.1)
              (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere
  let fTilde : ℂ → ℂ := fun w => ((eta0 fs.r1 (‖w‖ / σ) : ℝ) : ℂ)
  let alpha1d : ℂ → ℂ := fun w => dzbarDir (1 : ℂ) fTilde w / w * (2 * Complex.I)
  -- Tube geometry facts from `tube`
  have hnorm_idx : fs.st.S.normalIdx = ⟨n - 1, Nat.sub_lt fs.st.S.hn Nat.one_pos⟩ :=
    Fin.ext (by simp [Setting.val_normalIdx])
  have hjoin_eLast : ∀ t : ℝ, joinSplit (0 : Cn q) (t • e_last) = t • e_n := by
    intro t
    apply Cn.ext
    intro j
    by_cases hj : j.val < q
    · have hj_ne : j ≠ fs.st.S.normalIdx := by
        intro h
        have hv : j.val = n - 1 := by rw [h, hnorm_idx]
        have := fs.hq_le_pred
        omega
      simp [joinSplit, hj, e_n, hj_ne]
    · have hiff : j.val - q = n - q - 1 ↔ j = fs.st.S.normalIdx := by
        rw [hnorm_idx, Fin.ext_iff]
        dsimp
        have := fs.hq_le_pred
        omega
      simp [joinSplit, hj, e_last, e_n, hiff]
  have hproj_iota : ∀ t : ℝ, ∀ w' : Cn q, projPrime q (iota t w') = w' + fs.wPrime σ := by
    intro t w'
    dsimp only [iota, Φ]
    rw [projPrime_joinSplit fs.st.hq_le, projPrime_joinSplit fs.st.hq_le]
  have hiota_shift : ∀ t : ℝ, ∀ w' : Cn q, iota t w' = iota0 w' + t • e_n := by
    intro t w'
    dsimp only [iota, iota0, Φ]
    rw [projPrime_joinSplit fs.st.hq_le, projDoublePrime_joinSplit,
      projPrime_joinSplit fs.st.hq_le, projDoublePrime_joinSplit]
    have hsum : aSigma + t • e_last + γ (w' + fs.wPrime σ) =
        (aSigma + γ (w' + fs.wPrime σ)) + t • e_last := by abel
    rw [hsum, ← hjoin_eLast t]
    apply Cn.ext
    intro j
    by_cases hj : j.val < q <;> simp [joinSplit, hj]
  have hiota_eq : ∀ t : ℝ,
      iota t = fun w' => joinSplit (w' + fs.wPrime σ) ((aSigma + t • e_last) + γ (w' + fs.wPrime σ)) := by
    intro t
    funext w'
    dsimp only [iota, Φ]
    rw [projPrime_joinSplit fs.st.hq_le, projDoublePrime_joinSplit]
  have hiota0_eq_iota : iota0 = iota 0 := by
    funext w'
    dsimp only [iota0, iota]
    rw [zero_smul, add_zero]
  have hiota_holo : ∀ t : ℝ, DifferentiableOn ℂ (iota t) B_0 := by
    intro t
    rw [hiota_eq t]
    exact differentiableOn_scIota fs.st.hq_le hγ_holo (aSigma + t • e_last)
  have hiota0_holo : DifferentiableOn ℂ iota0 B_0 := by
    rw [hiota0_eq_iota]
    exact hiota_holo 0
  have hstep0_tube :
      (∀ t : ℝ, ∀ w' : Cn q, iota t w' = iota0 w' + t • e_n) ∧
      iota0 0 = zSigma ∧
      (∀ t : ℝ, |t| < r_t → ∀ w' ∈ B_0,
        iota t w' ∈ fs.st.S.Ω ∧
        iota t 0 = zSigma + t • e_n ∧
        projPrime q (iota t w') = w' + fs.wPrime σ) := by
    obtain ⟨_, htube, _⟩ := tube fs hσ hγ_holo hγ_zero hγ_lip hγ_r
    obtain ⟨_, ⟨hPS_sub, _⟩, ⟨hzSig_eq, hiota⟩, _⟩ := htube tSigma htSigma hpSigma
    have hiota0_zSig : iota0 0 = zSigma := hzSig_eq
    refine ⟨hiota_shift, hiota0_zSig, fun t ht w' hw' => ?_⟩
    obtain ⟨_, h_mem, h_z0, h_proj⟩ := hiota t ht w' hw'
    refine ⟨(hPS_sub h_mem).1, ?_, h_proj⟩
    change iota t 0 = iota0 0 + t • e_n at h_z0
    rw [h_z0, hiota0_zSig]
  -- Step 1: `(-1)^p ∂̄ v_{I_0} = F_{σ,0}` on `Ω`
  have step1 : ∀ z ∈ fs.st.S.Ω, ∀ J : MultiIdx n q,
      ((-1 : ℂ) ^ p) *
        (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
          Catlin.dzbar j.1 (PQForm.coeff v fs.I0 (MultiIdx.erasePred J j.1 j.2)) z) =
        PQForm.coeff (datumF0 fs σ h) default J z := by
    intro z hz J
    have hd := congrArg (fun f : FormFiber n p q => FormFiber.coeff f fs.I0 J) (hv_dbar z hz)
    change PQForm.coeff (fs.st.S.dbarPred v) fs.I0 J z = PQForm.coeff (datumF fs σ h) fs.I0 J z at hd
    have hlhs : PQForm.coeff (fs.st.S.dbarPred v) fs.I0 J z =
        ((-1 : ℂ) ^ p) *
          (∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
            Catlin.dzbar j.1 (PQForm.coeff v fs.I0 (MultiIdx.erasePred J j.1 j.2)) z) := by
      simp only [Setting.dbarPred, PQForm.coeff_ofCoeff, koszulSign]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dzbarLim_eq_of_mem_open fs.st.S.isOpen_Ω _ _ hz]
    have hrhs : PQForm.coeff (datumF fs σ h) fs.I0 J z = PQForm.coeff (datumF0 fs σ h) default J z := by
      change (if fs.I0 = fs.I0 then PQForm.coeff (datumF0 fs σ h) default J z else 0) = _
      simp
    rw [← hlhs, ← hrhs, hd]
  -- Step 2: `ι_t` is holomorphic on `B_0` into `Ω`, and `β_t ∧ dw'` is smooth (`C¹`) on `B_0`
  have step2 : ∀ t : ℝ, |t| < r_t →
      DifferentiableOn ℂ (iota t) B_0 ∧
      Set.MapsTo (iota t) B_0 fs.st.S.Ω ∧
      ContDiffOn ℝ 1 (betaWedge t) B_0 := by
    intro t ht
    have hmaps : Set.MapsTo (iota t) B_0 fs.st.S.Ω := fun w' hw' => (hstep0_tube.2.2 t ht w' hw').1
    refine ⟨hiota_holo t, hmaps, ?_⟩
    have hbeta_eq : Set.EqOn (betaWedge t)
        (fun w' => ∑ K : MultiIdx n (q - 1), ∑ L : MultiIdx q (q - 1),
          (PQForm.coeff v fs.I0 K (iota t w') * scMinorK iota0 K L w') •
            Catlin.Standard.Holomorphic.wedge1Forms
              (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
                (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                  Fin.cast (by have := fs.st.hq_pos; omega : q + (q - 1) = 2 * q - 1).symm)) B_0 := by
      intro w' hw'
      dsimp only [betaWedge]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hiota0_at : DifferentiableAt ℂ iota0 w' :=
        hiota0_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hw')
      rw [wedge1Forms_scRowCLM_eq_sum fs.st.hq_pos hiota0_at K, Finset.smul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [smul_smul]
    have hiota_smooth : ContDiffOn ℝ ∞ (iota t) B_0 :=
      (hiota_holo t).contDiffOn_real Metric.isOpen_ball le_rfl
    have hv_coeff_smooth : ∀ K : MultiIdx n (q - 1),
        ContDiffOn ℝ ∞ (PQForm.coeff v fs.I0 K) fs.st.S.Ω :=
      ((PQForm.contDiffOn_iff_coeff v fs.st.S.Ω).mp hv_smooth) fs.I0
    have hcd_sum : ContDiffOn ℝ ∞
        (fun w' => ∑ K : MultiIdx n (q - 1), ∑ L : MultiIdx q (q - 1),
          (PQForm.coeff v fs.I0 K (iota t w') * scMinorK iota0 K L w') •
            Catlin.Standard.Holomorphic.wedge1Forms
              (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
                (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                  Fin.cast (by have := fs.st.hq_pos; omega : q + (q - 1) = 2 * q - 1).symm)) B_0 := by
      refine ContDiffOn.sum fun K _ => ContDiffOn.sum fun L _ => ?_
      have h1 : ContDiffOn ℝ ∞ (fun w' => PQForm.coeff v fs.I0 K (iota t w')) B_0 :=
        (hv_coeff_smooth K).comp hiota_smooth hmaps
      have h2 := contDiffOn_scMinorK Metric.isOpen_ball hiota0_holo K L
      exact (h1.mul h2).smul contDiffOn_const
    exact (hcd_sum.congr hbeta_eq).of_le (by simp)
  -- Step 3: `d(β_t ∧ dw') = (-1)^p ι_t^* F_{σ,0} ∧ dw'` on `B_0`
  have step3 : ∀ t : ℝ, |t| < r_t → ∀ w' ∈ B_0,
      extDeriv (betaWedge t) w'
          (eR ∘ Fin.cast (by have := fs.st.hq_pos; omega : 2 * q - 1 + 1 = 2 * q)) =
        (-1 : ℂ) ^ p *
          (h (iota t w') * ∏ j : Fin q,
            datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j) (iota t w')) *
          ((-1 : ℂ) ^ q *
            Catlin.Standard.Holomorphic.dzDzbarAlt (n := q) I_univ I_univ
              (eR ∘ Fin.cast (by omega : q + q = 2 * q))) := by
    intro t ht w' hw'
    have hfderiv_eq : ∀ z ∈ B_0, fderiv ℂ (iota t) z = fderiv ℂ iota0 z := by
      intro z _
      have hiota_s : iota t = fun x => iota0 x + t • e_n := funext (hiota_shift t)
      rw [hiota_s]
      exact fderiv_add_const (t • e_n)
    have hJ0_det : (Matrix.of fun a b : Fin q =>
        scCoeffZ iota0 w' ((firstMultiIdx fs.st.hq_le).toTuple a) b).det = 1 :=
      scJ0_det fs.st.hq_le iota0 (fs.wPrime σ)
        (fun z => by rw [hiota0_eq_iota]; exact hproj_iota 0 z)
        Metric.isOpen_ball hiota0_holo hw'
    have hv_smooth_K : ∀ K : MultiIdx n (q - 1), ContDiffOn ℝ ∞ (PQForm.coeff v fs.I0 K) fs.st.S.Ω :=
      ((PQForm.contDiffOn_iff_coeff v fs.st.S.Ω).mp hv_smooth) fs.I0
    have hdbar_v : ∀ J : MultiIdx n q,
        (-1 : ℂ) ^ p * ∑ j ∈ J.1.attach, Catlin.wedgeSign J.1 j.1 *
          Catlin.dzbar j.1 (PQForm.coeff v fs.I0 (MultiIdx.erasePred J j.1 j.2)) (iota t w') =
          if J = firstMultiIdx fs.st.hq_le then
            h (iota t w') * ∏ j : Fin q,
              datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j) (iota t w')
          else 0 := by
      intro J
      rw [step1 (iota t w') (hstep0_tube.2.2 t ht w' hw').1 J, datumF0_coeff]
      rfl
    exact scStep3_pos fs.st.hq_pos fs.st.hq_le Metric.isOpen_ball fs.st.S.isOpen_Ω
      hiota0_holo (hiota_holo t) hfderiv_eq (fun z hz => (hstep0_tube.2.2 t ht z hz).1)
      hw' hJ0_det (fun K => PQForm.coeff v fs.I0 K) hv_smooth_K
      (h (iota t w') * ∏ j : Fin q,
        datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j) (iota t w'))
      hdbar_v eR
  -- Step 4: Stokes' theorem on `B^q_{c_1 σ}(0)`
  have step4 : ∀ t : ℝ, |t| < r_t →
      sphereInt t =
        ∫ w' in Metric.ball (0 : Cn q) τ,
          extDeriv (betaWedge t) w'
            (eR ∘ Fin.cast (by have := fs.st.hq_pos; omega : 2 * q - 1 + 1 = 2 * q)) := by
    intro t ht
    have hτ_pos : 0 < τ := mul_pos fs.c1_pos hσ.σ_pos
    have hclosed_sub : Metric.closedBall (0 : Cn q) τ ⊆ B_0 :=
      Metric.closedBall_subset_ball (by dsimp [τ]; linarith)
    have hst := Catlin.Cited.w9Stokes_cn_complex fs.st.hq_pos hτ_pos Metric.isOpen_ball
      hclosed_sub (step2 t ht).2.2
    exact hst.symm
  -- Step 5: Pullback of `α_j` along `ι_t` equals `alpha1d (w'_j)` (modulo `(2i)^q`)
  have step5 : ∀ t : ℝ, |t| < r_t → ∀ w' : Cn q,
      (∏ j : Fin q,
        datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j) (iota t w')) *
        (2 * Complex.I) ^ q =
        ∏ j : Fin q, alpha1d (w' j) := by
    intro t _ w'
    have hcoord : ∀ j : Fin q,
        datumAlphaCoeff fs.r1 (fs.wSigma σ) σ (Fin.castLE fs.st.hq_le j) (iota t w') *
          (2 * Complex.I) = alpha1d (w' j) := by
      intro j
      have hdiff_eq : (iota t w') (Fin.castLE fs.st.hq_le j) -
          (fs.wSigma σ) (Fin.castLE fs.st.hq_le j) = w' j := by
        rw [← projPrime_apply_of_le fs.st.hq_le (iota t w') j, hproj_iota t w']
        simp [familyStanding.wPrime, projPrime_apply_of_le fs.st.hq_le]
      dsimp only [alpha1d, fTilde]
      rw [dzbarDir_fTilde_div fs.r1_pos hσ.σ_pos (w' j)]
      by_cases hwj : w' j = 0
      · simp only [hwj, ↓reduceIte, zero_mul]
        have hle : ‖(iota t w') (Fin.castLE fs.st.hq_le j) -
            (fs.wSigma σ) (Fin.castLE fs.st.hq_le j)‖ ≤ fs.r1 * σ / 2 := by
          rw [hdiff_eq, hwj, norm_zero]
          have := fs.r1_pos
          have := hσ.σ_pos
          positivity
        rw [datumAlphaCoeff_eq_zero_of_le_half fs.r1_pos hσ.σ_pos _ _ hle, zero_mul]
      · simp only [hwj, ↓reduceIte]
        rw [datumAlphaCoeff_eq_radial fs.r1_pos.ne' hσ.σ_pos, hdiff_eq]
    have h2i : (2 * Complex.I) ^ q = ∏ _j : Fin q, (2 * Complex.I) := by simp
    rw [h2i, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hcoord j
  -- Step 6: Polydisc support `{|w_j| ≤ r_1 σ} ⊆ B^q_{c_1 σ}(0) ⊆ B_0` and holomorphy of `h ∘ ι_t`
  have step6 :
      (∀ w' : Cn q, (∃ j : Fin q, fs.r1 * σ ≤ ‖w' j‖) → (∏ j : Fin q, alpha1d (w' j)) = 0) ∧
      (∀ w' : Cn q, (∀ j : Fin q, ‖w' j‖ ≤ fs.r1 * σ) → w' ∈ Metric.ball (0 : Cn q) τ) ∧
      (Metric.ball (0 : Cn q) τ ⊆ B_0) ∧
      (∀ t : ℝ, |t| < r_t → DifferentiableOn ℂ (fun w' => h (iota t w')) B_0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro w' ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hne : w' j ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hj
        have : 0 < fs.r1 * σ := mul_pos fs.r1_pos hσ.σ_pos
        linarith
      dsimp only [alpha1d, fTilde]
      rw [dzbarDir_fTilde_div fs.r1_pos hσ.σ_pos (w' j)]
      simp only [hne, ↓reduceIte]
      have hdiv : fs.r1 ≤ ‖w' j‖ / σ := (le_div_iff₀ hσ.σ_pos).mpr hj
      rw [deriv_eta0_eq_zero_of_ge fs.r1_pos hdiv]
      simp
    · intro w' hw'
      rw [Metric.mem_ball, dist_zero_right]
      have hsq_le : ‖w'‖ ^ 2 ≤ (fs.cPrime * σ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc (∑ j : Fin q, ‖w' j‖ ^ 2)
            ≤ ∑ _j : Fin q, (fs.r1 * σ) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw' j) 2
          _ = (q : ℝ) * (fs.r1 * σ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (Real.sqrt (q : ℝ) * fs.r1 * σ) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
              ring
          _ = (fs.cPrime * σ) ^ 2 := by
              congr 1
              rw [show Real.sqrt (q : ℝ) * fs.r1 * σ = (Real.sqrt (q : ℝ) * fs.r1) * σ by ring]
              congr 1
              exact sqrt_mul_constR1 fs.st.hq_pos fs.cPrime
      have hτ_pos : 0 < τ := mul_pos fs.c1_pos hσ.σ_pos
      have hc' : fs.cPrime * σ = τ / 2 := by
        have h2 : 2 * fs.cPrime = fs.c1 := two_mul_constCPrime fs.c1
        dsimp [τ]
        rw [← h2]
        ring
      rw [hc'] at hsq_le
      have hτ2 : (τ / 2) ^ 2 < τ ^ 2 := by nlinarith [hτ_pos]
      rw [← sq_lt_sq₀ (norm_nonneg _) hτ_pos.le]
      linarith
    · exact Metric.ball_subset_ball (by dsimp [τ]; linarith [mul_pos fs.c1_pos hσ.σ_pos])
    · intro t ht
      exact hh_holo.comp (step2 t ht).1 (step2 t ht).2.1
  -- Step 7: Wedge reordering sign `(-1)^q * (dw' ∧ d w̄')(eR) = (-1)^{q(q-1)/2} (2i)^q`
  have step7 :
      (-1 : ℂ) ^ q *
        Catlin.Standard.Holomorphic.dzDzbarAlt (n := q) I_univ I_univ
          (eR ∘ Fin.cast (by omega : q + q = 2 * q)) =
        (-1 : ℂ) ^ (q * (q - 1) / 2) * (2 * Complex.I) ^ q :=
    scStep7 q
  -- Step 8: Fubini + iterated `cauchy1d`
  have step8 : ∀ {H : Cn q → ℂ}, DifferentiableOn ℂ H B_0 →
      (∫ w' in Metric.ball (0 : Cn q) τ, H w' * ∏ j : Fin q, alpha1d (w' j)) =
        (-2 * (Real.pi : ℂ) * Complex.I) ^ q * H 0 := fun hH =>
    scStep8_ball fs.st.hq_pos fs.r1_pos fs.c1_pos hσ.σ_pos
      (two_mul_constCPrime fs.c1) (sqrt_mul_constR1 fs.st.hq_pos fs.cPrime) hH
  -- Step 9: Evaluate `sphereInt t = (-1)^{p + q(q-1)/2} (-2π i)^q h(z_σ + t e_n)`
  have step9 : ∀ t : ℝ, |t| < r_t →
      sphereInt t =
        (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
          h (zSigma + t • e_n) := by
    intro t ht
    rw [step4 t ht]
    have hcongr : (∫ w' in Metric.ball (0 : Cn q) τ,
          extDeriv (betaWedge t) w'
            (eR ∘ Fin.cast (by have := fs.st.hq_pos; omega : 2 * q - 1 + 1 = 2 * q))) =
        ∫ w' in Metric.ball (0 : Cn q) τ,
          ((-1 : ℂ) ^ (p + q * (q - 1) / 2)) *
            (h (iota t w') * ∏ j : Fin q, alpha1d (w' j)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun w' hw' => ?_
      have hw'B : w' ∈ B_0 := step6.2.2.1 hw'
      rw [step3 t ht w' hw'B, step7, ← step5 t ht w', pow_add]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, step8 (step6.2.2.2 t ht)]
    have h0B : (0 : Cn q) ∈ B_0 := Metric.mem_ball_self (by have := fs.c1_pos; have := hσ.σ_pos; positivity)
    rw [(hstep0_tube.2.2 t ht 0 h0B).2.1]
    ring
  -- Step 10: Rewrite `sphereInt t` as `∑_K τ^{2q-1} ∫_{S} ∑_m (-1)^m x_m v^E_{I_0 K}(ι_0 + t e_n) c_M`
  have hsphere_sub_B0 : ∀ u : Metric.sphere (0 : Cn q) 1, τ • u.1 ∈ B_0 := by
    intro u
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hτ_pos : 0 < τ := mul_pos fs.c1_pos hσ.σ_pos
    simp only [B_0, Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_pos hτ_pos]
    dsimp [τ]
    linarith
  have hcCoeff_eq_wedge : ∀ (K : MultiIdx n (q - 1)) (w' : Cn q) (m : Fin (2 * q))
      (M : MultiIdx (2 * q) (2 * q - 1)), M.1 = Finset.univ.erase m →
      cCoeff K w' M =
        (Catlin.Standard.Holomorphic.wedge1Forms (rowCLM K w'))
          (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple) := by
    intro K w' m M hM_coe
    rw [Catlin.Standard.Holomorphic.wedge1Forms_apply]
    dsimp only [cCoeff]
    have hM : M = Catlin.Standard.Calculus.W9Stokes.omitIdx m :=
      MultiIdx.ext hM_coe
    rw [hM]
    congr 1
    ext a b
    dsimp only [Matrix.of_apply, Function.comp_apply]
    by_cases ha : a.val < q - 1
    · simp [rowForm, rowCLM, scRowCLM, ha]
    · simp [rowForm, rowCLM, scRowCLM, ha]
  have hcCoeff_cont : ∀ (K : MultiIdx n (q - 1)) (m : Fin (2 * q)),
      Continuous (fun u : Metric.sphere (0 : Cn q) 1 =>
        cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩) := by
    intro K m
    have hcd_w : ContDiffOn ℝ ∞ (fun w' =>
        cCoeff K w' ⟨Finset.univ.erase m, by simp⟩) B_0 := by
      have heq : Set.EqOn
          (fun w' => cCoeff K w' ⟨Finset.univ.erase m, by simp⟩)
          (fun w' => ∑ L : MultiIdx q (q - 1), scMinorK iota0 K L w' *
            (Catlin.Standard.Holomorphic.wedge1Forms
              (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
                (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                  Fin.cast (by have := fs.st.hq_pos; omega : q + (q - 1) = 2 * q - 1).symm))
              (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple)) B_0 := by
        intro w' hw'
        have hiota0_at : DifferentiableAt ℂ iota0 w' :=
          hiota0_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hw')
        dsimp only
        rw [hcCoeff_eq_wedge K w' m _ rfl]
        change (Catlin.Standard.Holomorphic.wedge1Forms (scRowCLM fs.st.hq_pos iota0 K w'))
          (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple) = _
        rw [wedge1Forms_scRowCLM_eq_sum fs.st.hq_pos hiota0_at K]
        dsimp only [I_univ]
        simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
      have hsum : ContDiffOn ℝ ∞ (fun w' => ∑ L : MultiIdx q (q - 1), scMinorK iota0 K L w' *
          (Catlin.Standard.Holomorphic.wedge1Forms
            (Fin.append (Catlin.Standard.Holomorphic.dzAltForm ∘ I_univ.toTuple)
              (Catlin.Standard.Holomorphic.dzbarAltForm ∘ L.toTuple) ∘
                Fin.cast (by have := fs.st.hq_pos; omega : q + (q - 1) = 2 * q - 1).symm))
            (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple)) B_0 :=
        ContDiffOn.sum fun L _ => (contDiffOn_scMinorK Metric.isOpen_ball hiota0_holo K L).mul contDiffOn_const
      exact hsum.congr heq
    have hmap_cont : Continuous (fun u : Metric.sphere (0 : Cn q) 1 => τ • u.1) :=
      (continuous_const : Continuous fun _ : Metric.sphere (0 : Cn q) 1 => τ).smul continuous_subtype_val
    exact continuousOn_univ.mp (hcd_w.continuousOn.comp hmap_cont.continuousOn fun u _ =>
      hsphere_sub_B0 u)
  have step10 : ∀ t : ℝ, |t| < r_t →
      sphereInt t =
        ∑ K : MultiIdx n (q - 1),
          ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : Cn q) 1,
              (∑ m : Fin (2 * q),
                ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
                  (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n) *
                    cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩))
              ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere := by
    intro t ht
    dsimp only [sphereInt]
    have hintegrand : ∀ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q),
          ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
            betaWedge t (τ • u.1)
              (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple)) =
        ∑ K : MultiIdx n (q - 1),
          (∑ m : Fin (2 * q),
            ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
              (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n) *
                cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩)) := by
      intro u
      have hterm : ∀ m : Fin (2 * q),
          ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
            betaWedge t (τ • u.1)
              (eR ∘ (Catlin.Standard.Calculus.W9Stokes.omitIdx m).toTuple) =
          ∑ K : MultiIdx n (q - 1),
            ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
              (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n) *
                cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩) := by
        intro m
        dsimp only [betaWedge]
        simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [hstep0_tube.1 t (τ • u.1), hcCoeff_eq_wedge K (τ • u.1) m _ rfl]
      simp_rw [hterm]
      exact Finset.sum_comm
    have hint_K : ∀ K : MultiIdx n (q - 1),
        MeasureTheory.Integrable
          (fun u : Metric.sphere (0 : Cn q) 1 =>
            ∑ m : Fin (2 * q),
              ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
                (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n) *
                  cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩))
          (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere := by
      intro K
      have hcont_v : Continuous (fun u : Metric.sphere (0 : Cn q) 1 =>
          PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n)) := by
        have hcomp_eq : (fun u : Metric.sphere (0 : Cn q) 1 =>
              PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n)) =
            fun u => PQForm.coeff v fs.I0 K (iota t (τ • u.1)) := by
          funext u; rw [hstep0_tube.1]
        rw [hcomp_eq]
        have hcd_v : ContDiffOn ℝ ∞ (PQForm.coeff v fs.I0 K) fs.st.S.Ω :=
          ((PQForm.contDiffOn_iff_coeff v fs.st.S.Ω).mp hv_smooth) fs.I0 K
        have hcont_on := hcd_v.continuousOn.comp (step2 t ht).1.continuousOn (step2 t ht).2.1
        have hmap_cont : Continuous (fun u : Metric.sphere (0 : Cn q) 1 => τ • u.1) :=
          (continuous_const : Continuous fun _ : Metric.sphere (0 : Cn q) 1 => τ).smul continuous_subtype_val
        exact continuousOn_univ.mp (hcont_on.comp hmap_cont.continuousOn fun u _ => hsphere_sub_B0 u)
      have hcont_m : ∀ m : Fin (2 * q), Continuous (fun u : Metric.sphere (0 : Cn q) 1 =>
          ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
            (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • e_n) *
              cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩)) := by
        intro m
        have hx_cont : Continuous (fun u : Metric.sphere (0 : Cn q) 1 => ((xCoord m u.1 : ℝ) : ℂ)) := by
          have hc : Continuous (fun w' : Cn q => xCoord m w') := by
            dsimp only [xCoord]
            by_cases hm : m.val % 2 = 0
            · simp only [hm, ↓reduceIte]
              exact Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) _)
            · simp only [hm, ↓reduceIte]
              exact Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) _)
          exact Complex.continuous_ofReal.comp (hc.comp continuous_subtype_val)
        exact (continuous_const.mul hx_cont).mul (hcont_v.mul (hcCoeff_cont K m))
      exact (continuous_finsetSum Finset.univ fun m _ => hcont_m m).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcongr := MeasureTheory.integral_congr_ae
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere)
      (Filter.Eventually.of_forall hintegrand)
    rw [hcongr, MeasureTheory.integral_finsetSum _ fun K _ => hint_K K, Finset.mul_sum]
  -- Step 11: Differentiate Step 9 `k` times in `t` at `t = 0`
  have step11 : ∀ k : ℕ,
      (∑ K : MultiIdx n (q - 1),
        ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Cn q) 1,
            (∑ m : Fin (2 * q),
              ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ) *
                (((partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff v fs.I0 K)) (iota0 (τ • u.1)) *
                  cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩))
            ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere) =
        (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
          ((dz fs.st.S.normalIdx)^[k] h) zSigma := by
    intro k
    have hr_t_pos : 0 < r_t := div_pos (mul_pos fs.b_pos hσ.delta_pos) zero_lt_two
    have h0B : (0 : Cn q) ∈ B_0 :=
      Metric.mem_ball_self (by have := fs.c1_pos; have := hσ.σ_pos; positivity)
    have hz_line : ∀ t ∈ Metric.ball (0 : ℝ) r_t, zSigma + t • Cn.e fs.st.S.normalIdx ∈ fs.st.S.Ω := by
      intro t ht
      have ht_abs : |t| < r_t := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using ht
      have htube_t := hstep0_tube.2.2 t ht_abs 0 h0B
      rw [← htube_t.2.1]
      exact htube_t.1
    have hsphere_line : ∀ t ∈ Metric.ball (0 : ℝ) r_t, ∀ u : Metric.sphere (0 : Cn q) 1,
        iota0 (τ • u.1) + t • Cn.e fs.st.S.normalIdx ∈ fs.st.S.Ω := by
      intro t ht u
      have ht_abs : |t| < r_t := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using ht
      have hshift : iota0 (τ • u.1) + t • Cn.e fs.st.S.normalIdx = iota t (τ • u.1) :=
        (hiota_shift t (τ • u.1)).symm
      rw [hshift]
      exact (hstep0_tube.2.2 t ht_abs (τ • u.1) (hsphere_sub_B0 u)).1
    have hiota0_sphere_cont : Continuous fun u : Metric.sphere (0 : Cn q) 1 => iota0 (τ • u.1) :=
      continuousOn_univ.mp (hiota0_holo.continuousOn.comp
        ((continuous_const : Continuous fun _ : Metric.sphere (0 : Cn q) 1 => τ).smul
          continuous_subtype_val).continuousOn fun u _ => hsphere_sub_B0 u)
    have hx_cont : ∀ m : Fin (2 * q),
        Continuous (fun u : Metric.sphere (0 : Cn q) 1 => ((xCoord m u.1 : ℝ) : ℂ)) := by
      intro m
      have hc : Continuous (fun w' : Cn q => xCoord m w') := by
        dsimp only [xCoord]
        by_cases hm : m.val % 2 = 0
        · simp only [hm, ↓reduceIte]
          exact Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) _)
        · simp only [hm, ↓reduceIte]
          exact Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) _)
      exact Complex.continuous_ofReal.comp (hc.comp continuous_subtype_val)
    let psi1 (m : Fin (2 * q)) (u : Metric.sphere (0 : Cn q) 1) : ℂ :=
      ((-1 : ℂ) ^ m.val) * ((xCoord m u.1 : ℝ) : ℂ)
    let psi2 (K : MultiIdx n (q - 1)) (m : Fin (2 * q)) (u : Metric.sphere (0 : Cn q) 1) : ℂ :=
      cCoeff K (τ • u.1) ⟨Finset.univ.erase m, by simp⟩
    have hv_smooth_K : ∀ K : MultiIdx n (q - 1), ContDiffOn ℝ ∞ (PQForm.coeff v fs.I0 K) fs.st.S.Ω :=
      ((PQForm.contDiffOn_iff_coeff v fs.st.S.Ω).mp hv_smooth) fs.I0
    have hG0_eq : ∀ t ∈ Metric.ball (0 : ℝ) r_t,
        (∑ K : MultiIdx n (q - 1),
          ((τ ^ (2 * q - 1) : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : Cn q) 1,
              (∑ m : Fin (2 * q),
                psi1 m u * (PQForm.coeff v fs.I0 K (iota0 (τ • u.1) + t • Cn.e fs.st.S.normalIdx) * psi2 K m u))
              ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere) =
          (-1 : ℂ) ^ (p + q * (q - 1) / 2) * (-2 * (Real.pi : ℂ) * Complex.I) ^ q *
            h (zSigma + t • Cn.e fs.st.S.normalIdx) := by
      intro t ht
      have ht_abs : |t| < r_t := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using ht
      dsimp only [psi1, psi2]
      rw [← step10 t ht_abs, step9 t ht_abs]
    exact scStep11_core fs.st.S.normalIdx fs.st.S.isOpen_Ω (fun K => PQForm.coeff v fs.I0 K)
      hv_smooth_K hh_holo iota0 τ r_t hr_t_pos hiota0_sphere_cont zSigma hz_line hsphere_line
      psi1 psi2 (fun m => continuous_const.mul (hx_cont m)) hcCoeff_cont hG0_eq k
  -- Step 12: Take moduli and use `hh_deriv`
  intro k
  rw [step11 k, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have h2 : ‖(-2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [h1, one_pow, one_mul, h2, hh_deriv k]
  ring

end Catlin.C83.W9

import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Standard.Calculus.QuantitativeInverse

General Banach-space quantitative inverse function theorems (over any `RCLike` field `𝕂`, i.e.,
`ℝ` or `ℂ`) and holomorphic specializations on `ℂᵖ = Cn p`.

Given a differentiable map `φ : E → F` on `B(x₀, ρ)` (`E` complete) whose Fréchet derivative stays
within `θ · ‖B⁻¹‖⁻¹` (`0 ≤ θ < 1`, in particular `θ = 1/2`, i.e., `(2 ‖B⁻¹‖)⁻¹`) of a continuous
linear equivalence `B : E ≃L[𝕂] F`:
* `φ` is injective and `((1 - θ)⁻¹ ‖B⁻¹‖)⁻¹`-antilipschitz on `B(x₀, ρ)`,
* `φ '' B(x₀, ρ)` is open and contains the open ball `B(φ(x₀), (1 - θ) ρ / ‖B⁻¹‖)`
  (for `θ = 1/2`, `B(φ(x₀), ρ / (2 ‖B⁻¹‖))`),
* the inverse `ψ := Function.invFunOn φ (B(x₀, ρ))` is `𝕂`-differentiable (and `C^r` whenever `φ`
  is `C^r`, `r ≠ 0`; in particular holomorphic and `IsBiholomorphOn` when `𝕂 = ℂ` on `Cn p`) on
  all of `φ '' B(x₀, ρ)` and hence on `B(φ(x₀), (1 - θ) ρ / ‖B⁻¹‖)`,
* `‖fderiv 𝕂 ψ y‖ ≤ (1 - θ)⁻¹ ‖B⁻¹‖` (for `θ = 1/2`, `≤ 2 ‖B⁻¹‖`) and `ψ` is
  `(1 - θ)⁻¹ ‖B⁻¹‖`-Lipschitz on `φ '' B(x₀, ρ)`.

Used by `Catlin.Cited.quantitativeInverse` (blueprint `found:quantitative-inverse`) and its
downstream callers `c87:aux:W6-normal-correction` and `c87:aux:W6-slice-curve`.
-/

set_option autoImplicit false

open scoped ContDiff Topology NNReal
open Catlin

namespace Catlin.Standard.Calculus

/-! ### 1. Neumann-series operator perturbation on Banach spaces -/

section OperatorPerturbation

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- Neumann-series perturbation of a continuous linear equivalence `B : E ≃L[𝕂] F` (`E` complete):
if `‖id - B.symm.comp A‖ ≤ θ` with `θ < 1`, then `A` upgrades to a continuous linear equivalence
`e : E ≃L[𝕂] F` with `(e : E →L[𝕂] F) = A` and
`‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖`. -/
theorem cle_of_opNorm_id_sub_comp_le (B : E ≃L[𝕂] F) {A : E →L[𝕂] F} {θ : ℝ}
    (hθ_lt : θ < 1)
    (hA : ‖ContinuousLinearMap.id 𝕂 E - (B.symm : F →L[𝕂] E).comp A‖ ≤ θ) :
    ∃ e : E ≃L[𝕂] F,
      (e : E →L[𝕂] F) = A ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖ := by
  let T : E →L[𝕂] E := ContinuousLinearMap.id 𝕂 E - (B.symm : F →L[𝕂] E).comp A
  have hT_lt : ‖T‖ < 1 := hA.trans_lt hθ_lt
  let u : (E →L[𝕂] E)ˣ := Units.oneSub T hT_lt
  have hu_val : (u : E →L[𝕂] E) = (B.symm : F →L[𝕂] E).comp A := by
    change (1 : E →L[𝕂] E) - T = (B.symm : F →L[𝕂] E).comp A
    change ContinuousLinearMap.id 𝕂 E -
      (ContinuousLinearMap.id 𝕂 E - (B.symm : F →L[𝕂] E).comp A) = _
    exact sub_sub_cancel _ _
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hu_inv_norm : ‖(↑u⁻¹ : E →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1θ_pos.le) fun v => ?_
    let w : E := (↑u⁻¹ : E →L[𝕂] E) v
    have hw_eq : w - T w = v := by
      have hmul : ((u : E →L[𝕂] E).comp (↑u⁻¹ : E →L[𝕂] E)) v = v := by
        have h1 : (u : E →L[𝕂] E) * (↑u⁻¹ : E →L[𝕂] E) = 1 := u.mul_inv
        exact ContinuousLinearMap.ext_iff.mp h1 v
      change ((1 : E →L[𝕂] E) - T) w = v
      exact hmul
    have hv_add : w = v + T w := eq_add_of_sub_eq hw_eq
    have hTw : ‖T w‖ ≤ θ * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm T w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w))
    have htri : ‖w‖ ≤ ‖v‖ + θ * ‖w‖ := by
      calc ‖w‖ = ‖v + T w‖ := congrArg norm hv_add
        _ ≤ ‖v‖ + ‖T w‖ := norm_add_le v (T w)
        _ ≤ ‖v‖ + θ * ‖w‖ := add_le_add_right hTw ‖v‖
    have hsub : (1 - θ) * ‖w‖ ≤ ‖v‖ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀' h1θ_pos]
    exact hsub
  let eu : E ≃L[𝕂] E := ContinuousLinearEquiv.equivOfInverse'
    (u : E →L[𝕂] E) (↑u⁻¹ : E →L[𝕂] E) u.mul_inv u.inv_mul
  let e : E ≃L[𝕂] F := eu.trans B
  have he_coe : (e : E →L[𝕂] F) = A := by
    ext x
    change B ((u : E →L[𝕂] E) x) = A x
    rw [hu_val]
    exact B.apply_symm_apply (A x)
  have he_symm_coe : (e.symm : F →L[𝕂] E) =
      (↑u⁻¹ : E →L[𝕂] E).comp (B.symm : F →L[𝕂] E) := by
    ext y
    rfl
  refine ⟨e, he_coe, ?_⟩
  rw [he_symm_coe]
  calc ‖(↑u⁻¹ : E →L[𝕂] E).comp (B.symm : F →L[𝕂] E)‖
      ≤ ‖(↑u⁻¹ : E →L[𝕂] E)‖ * ‖(B.symm : F →L[𝕂] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖ :=
        mul_le_mul_of_nonneg_right hu_inv_norm (norm_nonneg _)

/-- Operator-norm perturbation criterion with general factor `θ ∈ [0, 1)`:
if `‖A - B‖ ≤ θ * ‖B.symm‖⁻¹`, then `A` upgrades to `e : E ≃L[𝕂] F` with
`‖e.symm‖ ≤ (1 - θ)⁻¹ * ‖B.symm‖`. -/
theorem cle_of_opNorm_sub_le_mul_inv (B : E ≃L[𝕂] F) {A : E →L[𝕂] F} {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hA : ‖A - (B : E →L[𝕂] F)‖ ≤ θ * ‖(B.symm : F →L[𝕂] E)‖⁻¹) :
    ∃ e : E ≃L[𝕂] F,
      (e : E →L[𝕂] F) = A ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖ := by
  have hid_sub : ContinuousLinearMap.id 𝕂 E - (B.symm : F →L[𝕂] E).comp A =
      -(B.symm : F →L[𝕂] E).comp (A - (B : E →L[𝕂] F)) := by
    ext v
    simp [sub_eq_add_neg]
  have hnorm_le : ‖ContinuousLinearMap.id 𝕂 E - (B.symm : F →L[𝕂] E).comp A‖ ≤ θ := by
    rw [hid_sub, norm_neg]
    calc ‖(B.symm : F →L[𝕂] E).comp (A - (B : E →L[𝕂] F))‖
        ≤ ‖(B.symm : F →L[𝕂] E)‖ * ‖A - (B : E →L[𝕂] F)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ θ := by
          rcases eq_or_lt_of_le (norm_nonneg (B.symm : F →L[𝕂] E)) with h0 | hpos
          · rw [← h0, zero_mul]
            exact hθ₀
          · calc ‖(B.symm : F →L[𝕂] E)‖ * ‖A - (B : E →L[𝕂] F)‖
                ≤ ‖(B.symm : F →L[𝕂] E)‖ * (θ * ‖(B.symm : F →L[𝕂] E)‖⁻¹) :=
                  mul_le_mul_of_nonneg_left hA hpos.le
              _ = θ := by
                  have hne : ‖(B.symm : F →L[𝕂] E)‖ ≠ 0 := hpos.ne'
                  field_simp [hne]
  exact cle_of_opNorm_id_sub_comp_le B hθ₁ hnorm_le

/-- Half-inverse-norm perturbation criterion (`θ = 1 / 2`):
if `‖A - B‖ ≤ (2 * ‖B.symm‖)⁻¹`, then `A` upgrades to `e : E ≃L[𝕂] F` with
`‖e.symm‖ ≤ 2 * ‖B.symm‖`. -/
theorem cle_of_opNorm_sub_le_half_inv (B : E ≃L[𝕂] F) {A : E →L[𝕂] F}
    (hA : ‖A - (B : E →L[𝕂] F)‖ ≤ (2 * ‖(B.symm : F →L[𝕂] E)‖)⁻¹) :
    ∃ e : E ≃L[𝕂] F,
      (e : E →L[𝕂] F) = A ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖ := by
  have hA' : ‖A - (B : E →L[𝕂] F)‖ ≤ (1 / 2 : ℝ) * ‖(B.symm : F →L[𝕂] E)‖⁻¹ := by
    convert hA using 1
    rw [mul_inv, one_div]
  obtain ⟨e, he, hnorm⟩ :=
    cle_of_opNorm_sub_le_mul_inv B (by norm_num) (by norm_num) hA'
  refine ⟨e, he, ?_⟩
  simpa only [show ((1 : ℝ) - 1 / 2)⁻¹ = (2 : ℝ) by norm_num] using hnorm

end OperatorPerturbation

/-! ### 2. General Banach-space quantitative inverse function theorems -/

section BanachQuantitativeIFT

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- Mean-value bridge on open balls: if `φ` is `𝕂`-differentiable on `B(x₀, ρ)` with
`‖fderiv 𝕂 φ x - A‖ ≤ c` on `B(x₀, ρ)`, then `ApproximatesLinearOn φ A (B(x₀, ρ)) c`. -/
theorem approximatesLinearOn_ball_of_norm_fderiv_sub_le
    {φ : E → F} {A : E →L[𝕂] F} {x₀ : E} {ρ : ℝ} {c : ℝ≥0}
    (hφ : DifferentiableOn 𝕂 φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ, ‖fderiv 𝕂 φ x - A‖ ≤ c) :
    ApproximatesLinearOn φ A (Metric.ball x₀ ρ) c := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕂 E
  intro x hx y hy
  have hdiff : ∀ z ∈ Metric.ball x₀ ρ, DifferentiableAt 𝕂 φ z :=
    fun z hz => hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  exact (convex_ball x₀ ρ).norm_image_sub_le_of_norm_fderiv_le' hdiff hPert hy hx

variable [CompleteSpace E]

/-- General Banach-space quantitative inverse function theorem with perturbation factor
`θ ∈ [0, 1)` on an open ball `B(x₀, ρ)`. Holds unconditionally for all `ρ : ℝ` (including `ρ ≤ 0`)
and all Banach spaces `E` (including `Subsingleton E` where `‖B.symm‖ = 0`). -/
theorem quantitative_inverse_ball_theta
    {φ : E → F} {x₀ : E} {ρ θ : ℝ} (B : E ≃L[𝕂] F)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : DifferentiableOn 𝕂 φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv 𝕂 φ x - (B : E →L[𝕂] F)‖ ≤ θ * ‖(B.symm : F →L[𝕂] E)‖⁻¹) :
    let U : Set E := Metric.ball x₀ ρ
    let V : Set F := Metric.ball (φ x₀) ((1 - θ) * ρ / ‖(B.symm : F →L[𝕂] E)‖)
    let ψ : F → E := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    DifferentiableOn 𝕂 ψ V ∧
    DifferentiableOn 𝕂 ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ x₁ ∈ U, ∀ x₂ ∈ U,
      ‖x₁ - x₂‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖ * ‖φ x₁ - φ x₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖ * ‖y₁ - y₂‖) ∧
    (∀ y ∈ φ '' U, ∃ e : E ≃L[𝕂] F,
      HasFDerivAt φ (e : E →L[𝕂] F) (ψ y) ∧
      HasFDerivAt ψ (e.symm : F →L[𝕂] E) y ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv 𝕂 ψ y‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ V, ‖fderiv 𝕂 ψ y‖ ≤ (1 - θ)⁻¹ * ‖(B.symm : F →L[𝕂] E)‖) := by
  intro U V ψ
  let N : ℝ := ‖(B.symm : F →L[𝕂] E)‖
  have hN_nonneg : 0 ≤ N := norm_nonneg _
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  let c_real : ℝ := θ * N⁻¹
  have hc_nonneg : 0 ≤ c_real := mul_nonneg hθ₀ (inv_nonneg.mpr hN_nonneg)
  let c : ℝ≥0 := ⟨c_real, hc_nonneg⟩
  have hApprox : ApproximatesLinearOn φ (B : E →L[𝕂] F) U c :=
    approximatesLinearOn_ball_of_norm_fderiv_sub_le hφ hPert
  have hc_lt : Subsingleton E ∨ c < ‖(B.symm : F →L[𝕂] E)‖₊⁻¹ := by
    rcases B.subsingleton_or_nnnorm_symm_pos with hSub | hPos
    · exact Or.inl hSub
    · right
      rw [← NNReal.coe_lt_coe]
      change θ * N⁻¹ < N⁻¹
      have hN_pos : 0 < N := NNReal.coe_pos.mpr hPos
      have hNinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
      calc θ * N⁻¹ < 1 * N⁻¹ := mul_lt_mul_of_pos_right hθ₁ hNinv_pos
        _ = N⁻¹ := one_mul _
  have hInj : Set.InjOn φ U := hApprox.injOn hc_lt
  let oph : OpenPartialHomeomorph E F :=
    hApprox.toOpenPartialHomeomorph φ U hc_lt Metric.isOpen_ball
  have hOpenImg : IsOpen (φ '' U) := oph.open_target
  have hBij : Set.BijOn φ U (φ '' U) := hInj.bijOn_image
  have hLeft : ∀ x ∈ U, ψ (φ x) = x := fun x hx => hBij.invOn_invFunOn.1 hx
  have hRightImg : ∀ y ∈ φ '' U, φ (ψ y) = y := fun y hy => hBij.invOn_invFunOn.2 hy
  have hMapsImg : Set.MapsTo ψ (φ '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft x hx]
    exact hx
  have hψ_eq_oph : ∀ y ∈ φ '' U, ψ y = oph.symm y := by
    intro y hy
    have hy_tgt : y ∈ oph.target := hy
    have h1 : oph.symm y ∈ U := oph.map_target hy_tgt
    have h2 : φ (oph.symm y) = y := oph.right_inv hy_tgt
    exact hInj (hMapsImg hy) h1 ((hRightImg y hy).trans h2.symm)
  have hBallSub : V ⊆ φ '' U := by
    rcases eq_or_lt_of_le hN_nonneg with hN0 | hN_pos
    · intro y hy
      change y ∈ Metric.ball (φ x₀) ((1 - θ) * ρ / N) at hy
      have hV0 : (1 - θ) * ρ / N = 0 := by rw [← hN0, div_zero]
      rw [hV0] at hy
      exact False.elim (by simp at hy)
    · intro y hy
      change y ∈ Metric.ball (φ x₀) ((1 - θ) * ρ / N) at hy
      let δ : ℝ := (1 - θ) / N
      have hδ_pos : 0 < δ := div_pos h1θ_pos hN_pos
      have hy_dist : dist y (φ x₀) < δ * ρ := by
        have hrew : (1 - θ) * ρ / N = δ * ρ := by ring
        rwa [Metric.mem_ball, hrew] at hy
      let ε : ℝ := dist y (φ x₀) / δ
      have hε_nonneg : 0 ≤ ε := div_nonneg dist_nonneg hδ_pos.le
      have hε_lt : ε < ρ := (div_lt_iff₀ hδ_pos).mpr (by simpa only [mul_comm δ ρ] using hy_dist)
      have hcb_sub : Metric.closedBall x₀ ε ⊆ U := Metric.closedBall_subset_ball hε_lt
      have hcoef : ((B.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - (c : ℝ)) = δ := by
        change N⁻¹ - θ * N⁻¹ = (1 - θ) / N
        have hN_ne : N ≠ 0 := hN_pos.ne'
        field_simp [hN_ne]
      have hy_cb : y ∈ Metric.closedBall (φ x₀)
          (((B.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - (c : ℝ)) * ε) := by
        rw [Metric.mem_closedBall, hcoef]
        exact le_of_eq (mul_div_cancel₀ _ hδ_pos.ne').symm
      obtain ⟨x, hx_cb, hfx⟩ :=
        hApprox.surjOn_closedBall_of_nonlinearRightInverse
          B.toNonlinearRightInverse hε_nonneg hcb_sub hy_cb
      exact ⟨x, hcb_sub hx_cb, hfx⟩
  have hMapsV : Set.MapsTo ψ V U := hMapsImg.mono_left hBallSub
  have hRightV : ∀ y ∈ V, φ (ψ y) = y := fun y hy => hRightImg y (hBallSub hy)
  have hAntiLip : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      ‖x₁ - x₂‖ ≤ (1 - θ)⁻¹ * N * ‖φ x₁ - φ x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have hrem : ‖φ x₁ - φ x₂ - B (x₁ - x₂)‖ ≤ c_real * ‖x₁ - x₂‖ := hApprox x₁ hx₁ x₂ hx₂
    have hBdiff : ‖B (x₁ - x₂)‖ ≤ ‖φ x₁ - φ x₂‖ + c_real * ‖x₁ - x₂‖ := by
      have heq : B (x₁ - x₂) = (φ x₁ - φ x₂) - (φ x₁ - φ x₂ - B (x₁ - x₂)) := by abel
      have hsub_le := norm_sub_le (φ x₁ - φ x₂) (φ x₁ - φ x₂ - B (x₁ - x₂))
      rw [← heq] at hsub_le
      linarith
    have hNc_le : N * (c_real * ‖x₁ - x₂‖) ≤ θ * ‖x₁ - x₂‖ := by
      rcases eq_or_lt_of_le hN_nonneg with hN0 | hN_pos
      · rw [← hN0, zero_mul]
        exact mul_nonneg hθ₀ (norm_nonneg _)
      · have hN_ne : N ≠ 0 := hN_pos.ne'
        have heq : N * (θ * N⁻¹ * ‖x₁ - x₂‖) = θ * ‖x₁ - x₂‖ := by
          field_simp [hN_ne]
        exact le_of_eq heq
    have hstep : ‖x₁ - x₂‖ ≤ N * ‖φ x₁ - φ x₂‖ + θ * ‖x₁ - x₂‖ := by
      have h1 : ‖x₁ - x₂‖ ≤ N * ‖B (x₁ - x₂)‖ := by
        calc ‖x₁ - x₂‖
            = ‖B.symm (B (x₁ - x₂))‖ := by rw [B.symm_apply_apply]
          _ ≤ N * ‖B (x₁ - x₂)‖ := ContinuousLinearMap.le_opNorm (B.symm : F →L[𝕂] E) _
      have h2 : N * ‖B (x₁ - x₂)‖ ≤ N * (‖φ x₁ - φ x₂‖ + c_real * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left hBdiff hN_nonneg
      linarith
    have hsub : (1 - θ) * ‖x₁ - x₂‖ ≤ N * ‖φ x₁ - φ x₂‖ := by linarith
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' h1θ_pos]
    exact hsub
  have hLipImg : ∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ (1 - θ)⁻¹ * N * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    have h := hAntiLip (ψ y₁) (hMapsImg hy₁) (ψ y₂) (hMapsImg hy₂)
    rwa [hRightImg y₁ hy₁, hRightImg y₂ hy₂] at h
  have hInvDeriv : ∀ y ∈ φ '' U, ∃ e : E ≃L[𝕂] F,
      HasFDerivAt φ (e : E →L[𝕂] F) (ψ y) ∧
      HasFDerivAt ψ (e.symm : F →L[𝕂] E) y ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ (1 - θ)⁻¹ * N := by
    intro y hy
    have hxU : ψ y ∈ U := hMapsImg hy
    have hφx : DifferentiableAt 𝕂 φ (ψ y) := hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hxU)
    obtain ⟨e, he_coe, he_norm⟩ := cle_of_opNorm_sub_le_mul_inv B hθ₀ hθ₁ (hPert (ψ y) hxU)
    have hHasφ : HasFDerivAt φ (e : E →L[𝕂] F) (ψ y) := by
      rw [he_coe]
      exact hφx.hasFDerivAt
    have hy_tgt : y ∈ oph.target := hy
    have hHasφ_oph : HasFDerivAt oph (e : E →L[𝕂] F) (oph.symm y) := by
      rw [ApproximatesLinearOn.toOpenPartialHomeomorph_coe, ← hψ_eq_oph y hy]
      exact hHasφ
    have hHas_oph_symm : HasFDerivAt oph.symm (e.symm : F →L[𝕂] E) y :=
      oph.hasFDerivAt_symm hy_tgt hHasφ_oph
    have hev : oph.symm =ᶠ[𝓝 y] ψ := by
      filter_upwards [hOpenImg.mem_nhds hy] with z hz
      exact (hψ_eq_oph z hz).symm
    exact ⟨e, hHasφ, hHas_oph_symm.congr_of_eventuallyEq hev, he_norm⟩
  have hDiffImg : DifferentiableOn 𝕂 ψ (φ '' U) :=
    fun y hy => (hInvDeriv y hy).choose_spec.2.1.differentiableAt.differentiableWithinAt
  have hDiffV : DifferentiableOn 𝕂 ψ V := hDiffImg.mono hBallSub
  have hNormImg : ∀ y ∈ φ '' U, ‖fderiv 𝕂 ψ y‖ ≤ (1 - θ)⁻¹ * N := by
    intro y hy
    obtain ⟨e, _, hHasψ, he_norm⟩ := hInvDeriv y hy
    rw [hHasψ.fderiv]
    exact he_norm
  have hNormV : ∀ y ∈ V, ‖fderiv 𝕂 ψ y‖ ≤ (1 - θ)⁻¹ * N :=
    fun y hy => hNormImg y (hBallSub hy)
  exact ⟨hInj, hBallSub, hOpenImg, hDiffV, hDiffImg, hMapsV, hMapsImg, hLeft, hRightV, hRightImg,
    hAntiLip, hLipImg, hInvDeriv, hNormImg, hNormV⟩

/-- Banach-space quantitative inverse function theorem (`θ = 1 / 2` form): if `φ` is
`𝕂`-differentiable on `B(x₀, ρ)` with `‖fderiv 𝕂 φ x - B‖ ≤ (2 * ‖B.symm‖)⁻¹` on `B(x₀, ρ)`,
then `φ` is injective on `B(x₀, ρ)`, `B(φ(x₀), ρ / (2 * ‖B.symm‖)) ⊆ φ '' B(x₀, ρ)`, and
`ψ := Function.invFunOn φ (B(x₀, ρ))` is `𝕂`-differentiable on `φ '' B(x₀, ρ)` (and on that ball)
with `‖fderiv 𝕂 ψ y‖ ≤ 2 * ‖B.symm‖` and Lipschitz constant `2 * ‖B.symm‖`. -/
theorem quantitative_inverse_ball
    {φ : E → F} {x₀ : E} {ρ : ℝ} (B : E ≃L[𝕂] F)
    (hφ : DifferentiableOn 𝕂 φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv 𝕂 φ x - (B : E →L[𝕂] F)‖ ≤ (2 * ‖(B.symm : F →L[𝕂] E)‖)⁻¹) :
    let U : Set E := Metric.ball x₀ ρ
    let V : Set F := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : F →L[𝕂] E)‖))
    let ψ : F → E := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    DifferentiableOn 𝕂 ψ V ∧
    DifferentiableOn 𝕂 ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ x₁ ∈ U, ∀ x₂ ∈ U,
      ‖x₁ - x₂‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖ * ‖φ x₁ - φ x₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖ * ‖y₁ - y₂‖) ∧
    (∀ y ∈ φ '' U, ∃ e : E ≃L[𝕂] F,
      HasFDerivAt φ (e : E →L[𝕂] F) (ψ y) ∧
      HasFDerivAt ψ (e.symm : F →L[𝕂] E) y ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv 𝕂 ψ y‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ V, ‖fderiv 𝕂 ψ y‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) := by
  have hPert' : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv 𝕂 φ x - (B : E →L[𝕂] F)‖ ≤ (1 / 2 : ℝ) * ‖(B.symm : F →L[𝕂] E)‖⁻¹ := by
    intro x hx
    convert hPert x hx using 1
    rw [mul_inv, one_div]
  have hrad : (1 - (1 / 2 : ℝ)) * ρ / ‖(B.symm : F →L[𝕂] E)‖ =
      ρ / (2 * ‖(B.symm : F →L[𝕂] E)‖) := by
    ring
  have htwo : ((1 : ℝ) - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
  have hmain := quantitative_inverse_ball_theta B (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hφ hPert'
  simpa only [hrad, htwo] using hmain

/-- `C^r` (`r ≠ 0`, including `r = ∞`) upgrade of `quantitative_inverse_ball`: if `φ` is
`ContDiffOn 𝕂 r` on `B(x₀, ρ)` with `r ≠ 0`, then `Function.invFunOn φ (B(x₀, ρ))` is also
`ContDiffOn 𝕂 r` on `φ '' B(x₀, ρ)` and on `B(φ(x₀), ρ / (2 * ‖B.symm‖))`. -/
theorem quantitative_inverse_ball_contDiffOn
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {φ : E → F} {x₀ : E} {ρ : ℝ} (B : E ≃L[𝕂] F)
    (hφ : ContDiffOn 𝕂 r φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv 𝕂 φ x - (B : E →L[𝕂] F)‖ ≤ (2 * ‖(B.symm : F →L[𝕂] E)‖)⁻¹) :
    let U : Set E := Metric.ball x₀ ρ
    let V : Set F := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : F →L[𝕂] E)‖))
    let ψ : F → E := Function.invFunOn φ U
    ContDiffOn 𝕂 r ψ (φ '' U) ∧ ContDiffOn 𝕂 r ψ V := by
  intro U V ψ
  have hφ_diff : DifferentiableOn 𝕂 φ U := hφ.differentiableOn (by simp [hr])
  obtain ⟨hInj, hBallSub, _, _, _, _, _, _, _, _, _, _, hInvDeriv, _, _⟩ :=
    quantitative_inverse_ball B hφ_diff hPert
  have hInv : ∀ x ∈ U, ∃ e : E ≃L[𝕂] F, HasFDerivAt φ (e : E →L[𝕂] F) x := by
    intro x hx
    have hφx : DifferentiableAt 𝕂 φ x := hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    obtain ⟨e, he_coe, _⟩ := cle_of_opNorm_sub_le_half_inv B (hPert x hx)
    refine ⟨e, ?_⟩
    rw [he_coe]
    exact hφx.hasFDerivAt
  obtain ⟨_, _, hCD, _, _, _, _⟩ :=
    contDiffOn_injOn_inverse_function Metric.isOpen_ball hφ hInj hInv hr
  exact ⟨hCD, hCD.mono hBallSub⟩

end BanachQuantitativeIFT

/-! ### 3. Holomorphic specializations and matrix/CLM bridges on `ℂᵖ = Cn p` -/

section HolomorphicQuantitativeIFT

/-- If `M : Matrix (Fin p) (Fin p) ℂ` is invertible (`IsUnit M`), then `matrixToCLM M` is
bijective and `clmInv (matrixToCLM M) = matrixToCLM M⁻¹`. -/
theorem bijective_and_clmInv_matrixToCLM {p : ℕ} {M : Matrix (Fin p) (Fin p) ℂ} (hM : IsUnit M) :
    Function.Bijective (matrixToCLM M) ∧ clmInv (matrixToCLM M) = matrixToCLM M⁻¹ := by
  have hBij : Function.Bijective (matrixToCLM M) := by
    rw [bijective_iff_isUnit_clmMatrix, clmMatrix_matrixToCLM]
    exact hM
  have hInv : clmInv (matrixToCLM M) = matrixToCLM M⁻¹ := by
    rw [← matrixToCLM_clmMatrix (clmInv (matrixToCLM M)), clmMatrix_clmInv hBij,
      clmMatrix_matrixToCLM]
  exact ⟨hBij, hInv⟩

/-- Holomorphic quantitative inverse function theorem on `ℂᵖ = Cn p` for a continuous linear
equivalence `B : Cn p ≃L[ℂ] Cn p` (shared core for `found:quantitative-inverse`). -/
theorem holomorphic_quantitative_inverse {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    (B : Cn p ≃L[ℂ] Cn p)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - (B : Cn p →L[ℂ] Cn p)‖ ≤ (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖) := by
  intro U V ψ
  obtain ⟨hInj, hBallSub, hOpenImg, hDiffV, hDiffImg, hMapsV, hMapsImg, hLeft, hRightV, hRightImg,
    _, hLipImg, _, hNormImg, hNormV⟩ := quantitative_inverse_ball B hφ hPert
  have hBi : IsBiholomorphOn φ U (φ '' U) :=
    ⟨Metric.isOpen_ball, hOpenImg, hφ, Set.mapsTo_image φ U,
      ψ, hDiffImg, hMapsImg, hLeft, hRightImg⟩
  have hDetNe : ∀ w ∈ U, (holJacMatrix φ w).det ≠ 0 := by
    intro w hw
    have hφw : DifferentiableAt ℂ φ w := hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    obtain ⟨e, he_coe, _⟩ := cle_of_opNorm_sub_le_half_inv B (hPert w hw)
    have hBijw : Function.Bijective (fderiv ℂ φ w) := by
      rw [← he_coe]
      exact e.bijective
    exact (bijective_fderiv_complex_iff_det_ne_zero hφw).mp hBijw
  obtain ⟨_, _, _, _, _, _, hInvFormula⟩ :=
    holomorphic_injOn_inverse_function Metric.isOpen_ball hφ hInj hDetNe
  have hInvOnImg : ∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹ := by
    intro y hy
    have h := hInvFormula (ψ y) (hMapsImg hy)
    rwa [hRightImg y hy] at h
  have hInvOnV : ∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹ :=
    fun y hy => hInvOnImg y (hBallSub hy)
  have hLipV : ∀ y₁ ∈ V, ∀ y₂ ∈ V,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ => hLipImg y₁ (hBallSub hy₁) y₂ (hBallSub hy₂)
  exact ⟨hInj, hBallSub, hOpenImg, hBi, hDiffV, hDiffImg, hMapsV, hMapsImg, hLeft, hRightV,
    hRightImg, hInvOnImg, hInvOnV, hNormV, hNormImg, hLipV, hLipImg⟩

/-- Holomorphic quantitative inverse function theorem on `ℂᵖ = Cn p` phrased directly in terms of a
bijective continuous `ℂ`-linear map `B : Cn p →L[ℂ] Cn p` and its inverse `clmInv B` (matching
`NormalCorrection` where `B = fderiv ℂ (Φ 0) 0` and `SliceCurve` where
`B = projCLM.comp (matrixToCLM A_inf)`). -/
theorem holomorphic_quantitative_inverse_bijective {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    {B : Cn p →L[ℂ] Cn p} (hB : Function.Bijective B)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ, ‖fderiv ℂ φ x - B‖ ≤ (2 * ‖clmInv B‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖clmInv B‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖clmInv B‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖clmInv B‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖clmInv B‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖clmInv B‖ * ‖y₁ - y₂‖) := by
  let eB : Cn p ≃L[ℂ] Cn p := clmOfBij hB
  have hcoe : (eB : Cn p →L[ℂ] Cn p) = B := clmOfBij_coe hB
  have hsymm : (eB.symm : Cn p →L[ℂ] Cn p) = clmInv B := clmOfBij_symm_coe hB
  have hPert' : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - (eB : Cn p →L[ℂ] Cn p)‖ ≤ (2 * ‖(eB.symm : Cn p →L[ℂ] Cn p)‖)⁻¹ := by
    simpa only [hcoe, hsymm] using hPert
  simpa only [hsymm] using holomorphic_quantitative_inverse eB hφ hPert'

/-- Holomorphic quantitative inverse function theorem on `ℂᵖ = Cn p` phrased in terms of an
invertible complex matrix `B : Matrix (Fin p) (Fin p) ℂ` (`IsUnit B`) via `matrixToCLM B` and
`matrixToCLM B⁻¹`. -/
theorem holomorphic_quantitative_inverse_matrix {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    {B : Matrix (Fin p) (Fin p) ℂ} (hB : IsUnit B)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - matrixToCLM B‖ ≤ (2 * ‖matrixToCLM B⁻¹‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖matrixToCLM B⁻¹‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖matrixToCLM B⁻¹‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖matrixToCLM B⁻¹‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖matrixToCLM B⁻¹‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖matrixToCLM B⁻¹‖ * ‖y₁ - y₂‖) := by
  obtain ⟨hBij, hInv⟩ := bijective_and_clmInv_matrixToCLM hB
  have hPert' : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - matrixToCLM B‖ ≤ (2 * ‖clmInv (matrixToCLM B)‖)⁻¹ := by
    simpa only [hInv] using hPert
  simpa only [hInv] using holomorphic_quantitative_inverse_bijective hBij hφ hPert'

end HolomorphicQuantitativeIFT

end Catlin.Standard.Calculus

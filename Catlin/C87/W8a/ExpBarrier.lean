import Catlin.C87.W8a.LWData
import Catlin.C87.W8a.Hr1Lower
import Catlin.C87.W8a.RealChain

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87.W8

/-- [c87:aux:W8-exp] Lower bounds on the complex Hessian of the exponential barrier `exp(r₁ / δ⁴)` where `r₁(w) ≤ 0`. -/
theorem expBarrier {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
    let C₅ : ℝ := 7 * C_H ^ 2
    let expFn : Cn n → ℝ := fun x => Real.exp (D.r₁ x / δ ^ 4)
    ∀ w ∈ unitPolydisc n, D.r₁ w ≤ 0 → ∀ t : Cn n,
      let α : ℝ := ‖dReal D.r₁ w t‖
      (Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2) -
          (C₅ ^ 2 / 2) * ‖t‖ ^ 2 - C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag expFn w t) ∧
      (-(C₅ ^ 2 / 2) * ‖t‖ ^ 2 - C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag expFn w t) := by
  intro C_H C₅ expFn w hw hr₁_le t α
  have hδ_pos : 0 < δ := D.δ_pos
  have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
  have hδ4_ne : δ ^ 4 ≠ 0 := hδ4_pos.ne'
  let χ : ℝ → ℝ := fun s => Real.exp (s / δ ^ 4)
  have hstep1 :
      hessianDiag expFn w t =
        Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * α ^ 2) := by
    have hr₁_smooth : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 D.r₁ U :=
      ⟨unitPolydisc n, isOpen_unitPolydisc, hw, D.smooth_r₁.of_le (by simp)⟩
    have hχ_smooth : ContDiff ℝ 2 χ :=
      Real.contDiff_exp.comp (contDiff_id.div_const (δ ^ 4))
    have hrc := (realChain hr₁_smooth hr₁_smooth hr₁_smooth hχ_smooth t).1
    have hderiv_χ : ∀ s : ℝ, deriv χ s = (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4) := by
      intro s
      have hd :=
        (Real.hasDerivAt_exp (s / δ ^ 4)).comp s ((hasDerivAt_id s).div_const (δ ^ 4))
      have hd_chi : HasDerivAt χ (Real.exp (s / δ ^ 4) * (1 / δ ^ 4)) s := hd
      rw [hd_chi.deriv]
      ring
    have hderiv_χ_fn : deriv χ = fun s => (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4) :=
      funext hderiv_χ
    have hderiv2_χ :
        deriv (deriv χ) (D.r₁ w) = (δ ^ 8)⁻¹ * Real.exp (D.r₁ w / δ ^ 4) := by
      rw [hderiv_χ_fn]
      have hd2 :
          HasDerivAt (fun s => (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4))
            ((δ ^ 4)⁻¹ * (Real.exp (D.r₁ w / δ ^ 4) * (1 / δ ^ 4))) (D.r₁ w) :=
        ((Real.hasDerivAt_exp (D.r₁ w / δ ^ 4)).comp (D.r₁ w)
          ((hasDerivAt_id (D.r₁ w)).div_const (δ ^ 4))).const_mul (δ ^ 4)⁻¹
      rw [hd2.deriv]
      field_simp
    have hexpFn_eq : expFn = χ ∘ D.r₁ := rfl
    rw [hexpFn_eq, hrc, hderiv_χ (D.r₁ w), hderiv2_χ]
    change ((δ ^ 4)⁻¹ * Real.exp (D.r₁ w / δ ^ 4)) * hessianDiag D.r₁ w t +
        ((δ ^ 8)⁻¹ * Real.exp (D.r₁ w / δ ^ 4)) * α ^ 2 =
      Real.exp (D.r₁ w / δ ^ 4) * ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * α ^ 2)
    ring
  have hHr1 :
      (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) -
          C₅ * α * ‖t‖ - C₅ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag D.r₁ w t :=
    Hr1Lower D w hw t
  have hyoung :
      C₅ * (δ ^ 4)⁻¹ * α * ‖t‖ ≤
        (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2 + (C₅ ^ 2 / 2) * ‖t‖ ^ 2 := by
    have hδ8 : ((δ ^ 4)⁻¹) ^ 2 = (δ ^ 8)⁻¹ := by
      field_simp
    have hsq : 0 ≤ ((δ ^ 4)⁻¹ * α - C₅ * ‖t‖) ^ 2 := sq_nonneg _
    have hexp : ((δ ^ 4)⁻¹ * α - C₅ * ‖t‖) ^ 2 =
        (δ ^ 8)⁻¹ * α ^ 2 - 2 * (C₅ * (δ ^ 4)⁻¹ * α * ‖t‖) + C₅ ^ 2 * ‖t‖ ^ 2 := by
      calc ((δ ^ 4)⁻¹ * α - C₅ * ‖t‖) ^ 2
          = ((δ ^ 4)⁻¹) ^ 2 * α ^ 2 - 2 * (C₅ * (δ ^ 4)⁻¹ * α * ‖t‖) + C₅ ^ 2 * ‖t‖ ^ 2 := by
              ring
        _ = (δ ^ 8)⁻¹ * α ^ 2 - 2 * (C₅ * (δ ^ 4)⁻¹ * α * ‖t‖) + C₅ ^ 2 * ‖t‖ ^ 2 := by
              rw [hδ8]
    linarith
  have hstep2 :
      Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2 -
            (C₅ ^ 2 / 2) * ‖t‖ ^ 2 - C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2) ≤
        hessianDiag expFn w t := by
    have hexp_pos : 0 < Real.exp (D.r₁ w / δ ^ 4) := Real.exp_pos _
    have hmul :
        (δ ^ 4)⁻¹ *
            ((∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) -
              C₅ * α * ‖t‖ - C₅ * ‖w‖ * ‖t‖ ^ 2) ≤
          (δ ^ 4)⁻¹ * hessianDiag D.r₁ w t :=
      mul_le_mul_of_nonneg_left hHr1 (inv_nonneg.mpr hδ4_pos.le)
    have hinner :
        (δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2 -
            (C₅ ^ 2 / 2) * ‖t‖ ^ 2 - C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤
          (δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * α ^ 2 := by
      linarith
    rw [hstep1]
    exact mul_le_mul_of_nonneg_left hinner hexp_pos.le
  have hexp_le_one : Real.exp (D.r₁ w / δ ^ 4) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg hr₁_le hδ4_pos.le)
  have hC5_nonneg : 0 ≤ C₅ := by
    dsimp [C₅]
    positivity
  have hneg_coeff_nonneg :
      0 ≤ (C₅ ^ 2 / 2) * ‖t‖ ^ 2 + C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 := by
    positivity
  have hstep3 :
      Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2) -
          (C₅ ^ 2 / 2) * ‖t‖ ^ 2 - C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤
        hessianDiag expFn w t := by
    have hmul_le :
        Real.exp (D.r₁ w / δ ^ 4) *
            ((C₅ ^ 2 / 2) * ‖t‖ ^ 2 + C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2) ≤
          (C₅ ^ 2 / 2) * ‖t‖ ^ 2 + C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hexp_le_one hneg_coeff_nonneg
    linarith
  have hpos_part_nonneg :
      0 ≤ Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * α ^ 2) := by
    have hsum_nonneg :
        0 ≤ ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    positivity
  exact ⟨hstep3, by linarith⟩

end Catlin.C87.W8

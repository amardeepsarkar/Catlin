import Mathlib
import Catlin.Core.Poly
import Catlin.Core.Wirtinger
import Catlin.Cited.PolyCoeff

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84.W4

private noncomputable def lineCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight b + Complex.imCLM.smulRight (Complex.I • b)

private theorem lineCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) (z : ℂ) : lineCLM b z = z • b := by
  have hz : z • b = (z.re : ℝ) • b + (z.im : ℝ) • (Complex.I • b) := by
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  simpa [lineCLM] using hz.symm

private theorem fderiv_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) {H : E → ℂ} {z : ℂ} (hH : DifferentiableAt ℝ H (z • b)) (u : ℂ) :
    fderiv ℝ (fun w : ℂ => H (w • b)) z u = fderiv ℝ H (z • b) (u • b) := by
  have hfun : (fun w : ℂ => w • b) = ⇑(lineCLM b) := funext fun w => (lineCLM_apply b w).symm
  have hL : HasFDerivAt (fun w : ℂ => w • b) (lineCLM b) z := by
    rw [hfun]
    exact (lineCLM b).hasFDerivAt
  have hcomp : HasFDerivAt (fun w : ℂ => H (w • b)) ((fderiv ℝ H (z • b)).comp (lineCLM b)) z :=
    hH.hasFDerivAt.comp z hL
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, lineCLM_apply]

private theorem dzDir_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) {H : E → ℂ} (hH : Differentiable ℝ H) (z : ℂ) :
    dzDir (1 : ℂ) (fun w : ℂ => H (w • b)) z = dzDir b H (z • b) := by
  simp only [dzDir, fderiv_comp_line b (hH (z • b)), one_smul, smul_eq_mul, mul_one]

private theorem dzbarDir_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) {H : E → ℂ} (hH : Differentiable ℝ H) (z : ℂ) :
    dzbarDir (1 : ℂ) (fun w : ℂ => H (w • b)) z = dzbarDir b H (z • b) := by
  simp only [dzbarDir, fderiv_comp_line b (hH (z • b)), one_smul, smul_eq_mul, mul_one]

private theorem contDiff_dzDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dzDir v f) :=
  contDiffOn_univ.mp ((contDiffOn_univ.mpr hf).dzDir isOpen_univ v)

private theorem contDiff_dzbarDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dzbarDir v f) :=
  contDiffOn_univ.mp ((contDiffOn_univ.mpr hf).dzbarDir isOpen_univ v)

private theorem contDiff_iterate_dzDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ∀ s : ℕ, ContDiff ℝ ∞ ((dzDir v)^[s] f)
  | 0 => hf
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiff_dzDir (contDiff_iterate_dzDir hf v s) v

private theorem contDiff_iterate_dzbarDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ∀ t : ℕ, ContDiff ℝ ∞ ((dzbarDir v)^[t] f)
  | 0 => hf
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiff_dzbarDir (contDiff_iterate_dzbarDir hf v t) v

private theorem iterate_dzDir_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) :
    ∀ (s : ℕ) {H : E → ℂ}, ContDiff ℝ ∞ H →
      ((dzDir (1 : ℂ))^[s] (fun z : ℂ => H (z • b))) =
        fun z : ℂ => ((dzDir b)^[s] H) (z • b)
  | 0, _, _ => rfl
  | s + 1, _, hH => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_dzDir_comp_line b s hH]
    funext z
    exact dzDir_comp_line b ((contDiff_iterate_dzDir hH b s).differentiable (by simp)) z

private theorem iterate_dzbarDir_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E) :
    ∀ (t : ℕ) {H : E → ℂ}, ContDiff ℝ ∞ H →
      ((dzbarDir (1 : ℂ))^[t] (fun z : ℂ => H (z • b))) =
        fun z : ℂ => ((dzbarDir b)^[t] H) (z • b)
  | 0, _, _ => rfl
  | t + 1, _, hH => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_dzbarDir_comp_line b t hH]
    funext z
    exact dzbarDir_comp_line b ((contDiff_iterate_dzbarDir hH b t).differentiable (by simp)) z

/-- [c84:aux:W4-poly-line] Vanishing of a polynomial in `(ζ, ζ̄)` from all Wirtinger derivatives at
`0`, and iterated `(∂_τ, ∂_{τ̄})` differentiation along complex lines `τ ↦ τ • b`. -/
theorem polyLine {q : ℕ} (G : Poly (Fin q)) :
    ((∀ a b : Fin q → ℕ, wirt a b (Poly.toFn G) 0 = 0) →
      G = 0 ∧ Poly.toFn G = 0) ∧
    (∀ (b : Cn q) (s t : ℕ) (τ : ℂ),
      ((dzDir (1 : ℂ))^[s] ((dzbarDir (1 : ℂ))^[t] (fun z : ℂ => Poly.toFn G (z • b)))) τ =
        ((dzDir b)^[s] ((dzbarDir b)^[t] (Poly.toFn G))) (τ • b)) := by
  have step1 : (∀ a b : Fin q → ℕ, wirt a b (Poly.toFn G) 0 = 0) →
      G = 0 ∧ Poly.toFn G = 0 := by
    intro h
    exact ⟨(Catlin.Cited.polyCoeff_eq_zero_iff G).mpr h,
      (Catlin.Cited.polyCoeff_toFn_eq_zero_iff G).mpr h⟩
  have step2 : ∀ (b : Cn q) (s t : ℕ) (τ : ℂ),
      ((dzDir (1 : ℂ))^[s] ((dzbarDir (1 : ℂ))^[t] (fun z : ℂ => Poly.toFn G (z • b)))) τ =
        ((dzDir b)^[s] ((dzbarDir b)^[t] (Poly.toFn G))) (τ • b) := by
    intro b s t τ
    have hG : ContDiff ℝ ∞ (Poly.toFn G) := Poly.contDiff_toFn_real G
    rw [iterate_dzbarDir_comp_line b t hG]
    exact congrFun (iterate_dzDir_comp_line b s (contDiff_iterate_dzbarDir hG b t)) τ
  exact ⟨step1, step2⟩

end Catlin.C84.W4

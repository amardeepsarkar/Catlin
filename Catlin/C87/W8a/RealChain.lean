import Catlin.C87.W8a.Setting
import Catlin.Cited.WirtingerChainRule

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87.W8

/-- [c87:aux:W8-real-chain] Real composition chain rule, product rule, and square rule for the complex Hessian and `∂`. -/
theorem realChain {n : ℕ} {w : Cn n} {F u v : Cn n → ℝ}
    (hF : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 F U)
    (hu : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 u U)
    (hv : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 v U)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (t : Cn n) :
    (hessianDiag (χ ∘ F) w t =
        deriv χ (F w) * hessianDiag F w t +
          deriv (deriv χ) (F w) * ‖dReal F w t‖ ^ 2) ∧
    (hessianDiag (u * v) w t =
        u w * hessianDiag v w t + v w * hessianDiag u w t +
          2 * (dReal u w t * conj (dReal v w t)).re) ∧
    (hessianDiag (u ^ 2) w t =
        2 * u w * hessianDiag u w t + 2 * ‖dReal u w t‖ ^ 2 ∧
      dReal (u ^ 2) w t = 2 * (u w : ℂ) * dReal u w t) := by
  rcases hF with ⟨UF, hUF, hwUF, hFU⟩
  rcases hu with ⟨Uu, hUu, hwUu, huU⟩
  rcases hv with ⟨Uv, hUv, hwUv, hvU⟩
  have hFAt : ContDiffAt ℝ 2 F w := hFU.contDiffAt (hUF.mem_nhds hwUF)
  have huAt : ContDiffAt ℝ 2 u w := huU.contDiffAt (hUu.mem_nhds hwUu)
  have hvAt : ContDiffAt ℝ 2 v w := hvU.contDiffAt (hUv.mem_nhds hwUv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact leviAt_cplx_comp_real_re hχ.contDiffAt hFAt t
  · exact leviAt_cplx_mul_re huAt hvAt t
  · exact leviAt_cplx_sq_re huAt t
  · exact dAt_cplx_sq (huAt.differentiableAt (by norm_num)) t

end Catlin.C87.W8

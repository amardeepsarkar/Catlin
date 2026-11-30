import Catlin.C87.W8a.LWData

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87.W8

/-- [c87:aux:W8-hol-chain] Complex differential `∂(f ∘ Φ)` and complex Hessian `H(f ∘ Φ)` of a real `C^2` function composed with a holomorphic map. -/
theorem holChain {n : ℕ} {G G' : Set (Cn n)} (hG : IsOpen G) (hG' : IsOpen G')
    {Φ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ G) (hMaps : Set.MapsTo Φ G G')
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ 2 f G')
    {w : Cn n} (hw : w ∈ G) (s t : Cn n) :
    dReal (f ∘ Φ) w t = dReal f (Φ w) (matrixToCLM (holJacMatrix Φ w) t) ∧
      hessian (f ∘ Φ) w s t =
        hessian f (Φ w) (matrixToCLM (holJacMatrix Φ w) s) (matrixToCLM (holJacMatrix Φ w) t) := by
  have hΦw : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hG.mem_nhds hw)
  have hf_c2 : ContDiffAt ℝ 2 (cplx f) (Φ w) :=
    hf.cplx.contDiffAt (hG'.mem_nhds (hMaps hw))
  have hf_diff : DifferentiableAt ℝ (cplx f) (Φ w) :=
    hf_c2.differentiableAt (by norm_num)
  have hJac : matrixToCLM (holJacMatrix Φ w) = fderiv ℂ Φ w := by
    rw [← clmMatrix_fderiv_eq_holJacMatrix hΦw, matrixToCLM_clmMatrix]
  refine ⟨?_, ?_⟩
  · change dAt (cplx f ∘ Φ) w t = dAt (cplx f) (Φ w) (matrixToCLM (holJacMatrix Φ w) t)
    rw [hJac, dAt_comp_holomorphic hf_diff hΦw t]
  · change leviAt (cplx f ∘ Φ) w s t =
      leviAt (cplx f) (Φ w) (matrixToCLM (holJacMatrix Φ w) s) (matrixToCLM (holJacMatrix Φ w) t)
    rw [hJac, leviAt_comp_holomorphic hG hΦ hw hf_c2 s t]

end Catlin.C87.W8

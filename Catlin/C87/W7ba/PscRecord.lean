import Catlin.C87.W7ba.Tracked
import Catlin.Cited.Pullback

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-psc-record] For any tracked approximate boundary system `ℬ_v` on `P_R`, holomorphic map `G : P_{R'} → P_R`, and scalar `c > 0`, the rescaled pullback `s = c⁻¹ r₁ ∘ G` satisfies the Levi pseudoconvexity condition at every zero in `P_{R'}`. -/
theorem pscRecord {n : ℕ} {R R' : ℝ} {S : StandingData n} {P : ConstPackage} {p v : ℕ}
    (sys : Tracked R S P p v) {G : Cn n → Cn n}
    (hG_holo : DifferentiableOn ℂ G (polydiscR n R'))
    (hG_maps : Set.MapsTo G (polydiscR n R') (polydiscR n R))
    {c : ℝ} (hc : 0 < c) :
    let s : Cn n → ℝ := fun w => c⁻¹ * sys.r1 (G w)
    ∀ w ∈ polydiscR n R', s w = 0 →
      ∀ V : Cn n, dAt (cplx s) w V = 0 → 0 ≤ (leviAt (cplx s) w V V).re := by
  intro s w hw hsw V hV
  let F : Cn n → Cn n := sys.ψ ∘ G
  have hstep1 : DifferentiableOn ℂ F (polydiscR n R') ∧
      Set.MapsTo F (polydiscR n R') S.U₀ ∧
      ∀ y ∈ polydiscR n R', s y = (c * sys.Pi)⁻¹ * S.r (F y) := by
    refine ⟨sys.cl_ii_hol_ψ.comp_differentiableOn hG_holo, sys.cl_ii_mapsTo.comp hG_maps, ?_⟩
    intro y hy
    change c⁻¹ * sys.r1 (G y) = (c * sys.Pi)⁻¹ * S.r (sys.ψ (G y))
    rw [sys.r1_eq_Pi_inv (hG_maps hy), mul_inv_rev]
    ring
  let W : Cn n := fderiv ℂ F w V
  let z : Cn n := F w
  have hcPi_pos : 0 < c * sys.Pi := mul_pos hc sys.Pi_pos
  have hstep2 : dAt (cplx s) w V = (((c * sys.Pi)⁻¹ : ℝ) : ℂ) * dAt (cplx S.r) z W ∧
      leviAt (cplx s) w V V = (((c * sys.Pi)⁻¹ : ℝ) : ℂ) * leviAt (cplx S.r) z W W := by
    have hU : IsOpen (polydiscR n R') := isOpen_polydiscR R'
    have hU' : IsOpen S.U₀ := S.isOpen_U₀
    have hr2 : ContDiffOn ℝ 2 (cplx S.r) S.U₀ := S.isDefiningOn.smooth.cplx.of_le (by simp)
    have hpb := Catlin.Cited.pullback.2.2 hU hU' hstep1.1 hstep1.2.1 hr2 hw
    have hs_ev : cplx s =ᶠ[nhds w] cplx (fun y => (c * sys.Pi)⁻¹ * (S.r ∘ F) y) := by
      refine Filter.eventuallyEq_of_mem (hU.mem_nhds hw) fun y hy => ?_
      exact congrArg ((↑) : ℝ → ℂ) (hstep1.2.2 y hy)
    refine ⟨?_, ?_⟩
    · rw [Catlin.Standard.Holomorphic.dAt_congr_of_eventuallyEq hs_ev V,
        Catlin.Standard.Holomorphic.dAt_cplx_const_mul]
      exact congrArg ((((c * sys.Pi)⁻¹ : ℝ) : ℂ) * ·) (hpb.1 V)
    · rw [Catlin.Standard.Holomorphic.leviAt_congr_of_eventuallyEq hs_ev V V,
        Catlin.Standard.Holomorphic.leviAt_cplx_const_mul]
      exact congrArg ((((c * sys.Pi)⁻¹ : ℝ) : ℂ) * ·) (hpb.2.1 V V)
  have hstep3 : S.r z = 0 ∧ z ∈ S.U₀ ∧ z ∈ frontier S.Ω := by
    have hzU : z ∈ S.U₀ := hstep1.2.1 hw
    have hprod : (c * sys.Pi)⁻¹ * S.r z = 0 := (hstep1.2.2 w hw).symm.trans hsw
    have hrz : S.r z = 0 := (mul_eq_zero.mp hprod).resolve_left (inv_ne_zero hcPi_pos.ne')
    exact ⟨hrz, hzU, (S.isDefiningOn.mem_frontier_iff_eq_zero hzU).mpr hrz⟩
  have hstep4 : dAt (cplx S.r) z W = 0 := by
    have hprod : (((c * sys.Pi)⁻¹ : ℝ) : ℂ) * dAt (cplx S.r) z W = 0 := hstep2.1.symm.trans hV
    exact (mul_eq_zero.mp hprod).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hcPi_pos.ne'))
  have hstep5 : 0 ≤ (leviAt (cplx S.r) z W W).re :=
    S.leviPscOn z hstep3.2.1 hstep3.1 W ((mem_holTangent S.r z W).mpr hstep4)
  have hstep6 : 0 ≤ (leviAt (cplx s) w V V).re := by
    rw [hstep2.2, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hcPi_pos.le) hstep5
  exact hstep6

end Catlin.C87.W7b

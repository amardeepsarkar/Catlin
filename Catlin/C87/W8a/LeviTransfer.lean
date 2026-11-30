import Catlin.C87.W8a.Setting
import Catlin.C87.W8a.HolChain
import Catlin.C87.W8a.RealChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87.W8

/-- [c87:aux:W8-levi-transfer] Preservation of boundary Levi pseudoconvexity and domain/boundary sign sets for `r₁ = h · (r ∘ ψ)` under a holomorphic map `ψ`. -/
theorem leviTransfer {n : ℕ} (S : Setting n) {U_ψ : Set (Cn n)} (hU_ψ : IsOpen U_ψ)
    {ψ : Cn n → Cn n} (hψ_hol : DifferentiableOn ℂ ψ U_ψ) (hψ_maps : Set.MapsTo ψ U_ψ S.U₀)
    {h : Cn n → ℝ} (hh_c2 : ContDiffOn ℝ 2 h U_ψ) (hh_pos : ∀ w ∈ U_ψ, 0 < h w) :
    let r₁ : Cn n → ℝ := fun w => h w * S.r (ψ w)
    (∀ w₀ ∈ U_ψ, ∀ t : Cn n,
      r₁ w₀ = 0 → dReal r₁ w₀ t = 0 → 0 ≤ hessianDiag r₁ w₀ t) ∧
    U_ψ ∩ ψ ⁻¹' S.Ω = {w ∈ U_ψ | r₁ w < 0} ∧
    U_ψ ∩ ψ ⁻¹' frontier S.Ω = {w ∈ U_ψ | r₁ w = 0} := by
  intro r₁
  have hstep1_omega : U_ψ ∩ ψ ⁻¹' S.Ω = {w ∈ U_ψ | r₁ w < 0} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, r₁]
    constructor
    · rintro ⟨hw, hwΩ⟩
      have hr_neg : S.r (ψ w) < 0 := (S.mem_Ω_iff (hψ_maps hw)).mp hwΩ
      exact ⟨hw, mul_neg_of_pos_of_neg (hh_pos w hw) hr_neg⟩
    · rintro ⟨hw, hr1_neg⟩
      have hr_neg : S.r (ψ w) < 0 := neg_of_mul_neg_right hr1_neg (hh_pos w hw).le
      exact ⟨hw, (S.mem_Ω_iff (hψ_maps hw)).mpr hr_neg⟩
  have hstep1_frontier : U_ψ ∩ ψ ⁻¹' frontier S.Ω = {w ∈ U_ψ | r₁ w = 0} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, r₁]
    constructor
    · rintro ⟨hw, hwf⟩
      have hr_zero : S.r (ψ w) = 0 := (S.mem_frontier_iff (hψ_maps hw)).mp hwf
      exact ⟨hw, by simp [hr_zero]⟩
    · rintro ⟨hw, hr1_zero⟩
      have hr_zero : S.r (ψ w) = 0 := by
        rcases mul_eq_zero.mp hr1_zero with hh0 | hr0
        · exact absurd hh0 (hh_pos w hw).ne'
        · exact hr0
      exact ⟨hw, (S.mem_frontier_iff (hψ_maps hw)).mpr hr_zero⟩
  refine ⟨?_, hstep1_omega, hstep1_frontier⟩
  intro w₀ hw₀ t hr1_zero hdr1_zero
  have hstep1_p : ψ w₀ ∈ frontier S.Ω ∩ S.U₀ := by
    have hmem : w₀ ∈ U_ψ ∩ ψ ⁻¹' frontier S.Ω := by
      rw [hstep1_frontier]
      exact ⟨hw₀, hr1_zero⟩
    exact ⟨hmem.2, hψ_maps hw₀⟩
  have hrp : S.r (ψ w₀) = 0 := (S.mem_frontier_iff (hψ_maps hw₀)).mp hstep1_p.1
  have hr_c2 : ContDiffOn ℝ 2 S.r S.U₀ := S.smooth_r.of_le (by norm_num)
  have hψ_c2 : ContDiffOn ℝ 2 ψ U_ψ := hψ_hol.contDiffOn_real hU_ψ (by norm_num)
  have hrψ_c2 : ContDiffOn ℝ 2 (S.r ∘ ψ) U_ψ := hr_c2.comp hψ_c2 hψ_maps
  have hhol := holChain hU_ψ S.isOpen_U₀ hψ_hol hψ_maps hr_c2 hw₀ t t
  set v : Cn n := matrixToCLM (holJacMatrix ψ w₀) t
  have hstep2_leibniz :
      dReal r₁ w₀ t =
        (h w₀ : ℂ) * dReal (S.r ∘ ψ) w₀ t + (S.r (ψ w₀) : ℂ) * dReal h w₀ t := by
    have hh_diff : DifferentiableAt ℝ (cplx h) w₀ :=
      Complex.ofRealCLM.differentiableAt.comp w₀
        ((hh_c2.contDiffAt (hU_ψ.mem_nhds hw₀)).differentiableAt (by norm_num))
    have hrψ_diff : DifferentiableAt ℝ (cplx (S.r ∘ ψ)) w₀ :=
      Complex.ofRealCLM.differentiableAt.comp w₀
        ((hrψ_c2.contDiffAt (hU_ψ.mem_nhds hw₀)).differentiableAt (by norm_num))
    have hcplx : cplx r₁ = cplx h * cplx (S.r ∘ ψ) := by
      funext w
      simp [r₁, cplx]
    change dAt (cplx r₁) w₀ t = _
    rw [hcplx, dAt_mul hh_diff hrψ_diff t, cplx_apply, cplx_apply]
    dsimp only [Function.comp_apply]
    ring
  have hstep2 : dReal r₁ w₀ t = (h w₀ : ℂ) * dReal S.r (ψ w₀) v := by
    rw [hstep2_leibniz, hrp, hhol.1]
    simp
  have hstep3 : dReal S.r (ψ w₀) v = 0 := by
    have hh_ne : (h w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hh_pos w₀ hw₀).ne'
    have hmul : (h w₀ : ℂ) * dReal S.r (ψ w₀) v = 0 := hstep2.symm.trans hdr1_zero
    exact (mul_eq_zero.mp hmul).resolve_left hh_ne
  have hstep4 : hessianDiag r₁ w₀ t = h w₀ * hessianDiag S.r (ψ w₀) v := by
    have hrc := (realChain
      ⟨U_ψ, hU_ψ, hw₀, hh_c2⟩
      ⟨U_ψ, hU_ψ, hw₀, hh_c2⟩
      ⟨U_ψ, hU_ψ, hw₀, hrψ_c2⟩
      (contDiff_id : ContDiff ℝ 2 id) t).2.1
    have hr1_eq : r₁ = h * (S.r ∘ ψ) := rfl
    have hdrψ_zero : dReal (S.r ∘ ψ) w₀ t = 0 := by
      rw [hhol.1, hstep3]
    have hhess_eq : hessianDiag (S.r ∘ ψ) w₀ t = hessianDiag S.r (ψ w₀) v :=
      congrArg Complex.re hhol.2
    rw [hr1_eq, hrc, Function.comp_apply, hrp, hdrψ_zero, hhess_eq]
    simp
  have hstep5 : 0 ≤ hessianDiag S.r (ψ w₀) v :=
    S.levi_on_frontier hstep1_p hstep3
  rw [hstep4]
  exact mul_nonneg (hh_pos w₀ hw₀).le hstep5

end Catlin.C87.W8

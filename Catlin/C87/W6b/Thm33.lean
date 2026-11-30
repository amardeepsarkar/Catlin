import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C87.W6a.Dq
import Catlin.C83.W9a.DefEquiv
import Catlin.C83.W9c.CorDq
import Catlin.C87.W6a.DqBounds
import Catlin.C87.W6b.FamilyF1F4

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:thm:3.3] If `Ω` is a smoothly bounded Levi-pseudoconvex domain in `ℂⁿ` and a local subelliptic estimate of order `ε > 0` for `(p,q)`-forms holds near `z₀ ∈ bΩ`, then `D_q(z₀) ≤ ε⁻¹` (so `D_q(z₀) < ∞`, equivalently `ε ≤ 1 / D_q(z₀)`). -/
theorem thm33 {n p q : ℕ} (S : Setting n) (hpsc : IsLeviPseudoconvex S.Ω)
    {z₀ : Cn n} {ε : ℝ}
    (hsub : SubellipticEstimate S z₀ p q ε) :
    Dq S.r z₀ q ≤ ENNReal.ofReal ε⁻¹ ∧
      Dq S.r z₀ q < ⊤ ∧
      ENNReal.ofReal ε ≤ 1 / Dq S.r z₀ q := by
  rcases hsub with ⟨hz₀, hp, hq1, hqn, hε, chart, C, hC, hest⟩
  obtain ⟨D, hD, hΩ_sub⟩ := S.isBounded_Ω.subset_ball_lt 0 0
  -- Step 1: Put `V_r := chart.W`; `S.r` is a smooth local defining function on `chart.W` and
  -- `defEquiv` (a) transfers the W5 estimate to a W9 estimate on `Setting.ofC87`.
  have hdef := (Catlin.C83.W9.defEquiv S z₀ hz₀ ⟨hp, hq1, hqn⟩ hε).1 chart hC hest
  have step1 : IsDefiningOn S.Ω chart.W S.r := hdef.choose
  -- Step 2: Construct the W9 `Setting` with `V_r := chart.W` and local defining function `S.r`.
  let SW9 : Catlin.C83.W9.Setting n :=
    Catlin.C83.W9.Setting.ofC87 S D hD hΩ_sub z₀ hz₀ chart.W chart.z₀_mem_W S.r step1 hpsc
  have step2 : SW9.Vr = chart.W ∧ SW9.r = S.r ∧ SW9.z₀ = z₀ := ⟨rfl, rfl, rfl⟩
  -- Step 3: A subelliptic estimate of order `ε` for `(p,q)`-forms holds near `z₀` in W9's sense.
  have step3 : Catlin.C83.W9.subelliptic SW9 p q ε :=
    (hdef.choose_spec D hD hΩ_sub hpsc).subelliptic
  -- Step 4: `D_q(z₀) ≥ 1 > 0` by `W6.DqBounds` applied to `r₀(z) = S.r (z₀ + z)`.
  have step4 : (1 : ℝ≥0∞) ≤ Dq S.r z₀ q ∧ 0 < Dq S.r z₀ q := by
    let U₀ : Set (Cn n) := (fun z : Cn n => z₀ + z) ⁻¹' chart.W
    let r₀ : Cn n → ℝ := W6.shiftedDefining S.r z₀
    have hr₀ : IsLocalDefining U₀ r₀ :=
      { isOpen := (continuous_const.add continuous_id).isOpen_preimage chart.W chart.isOpen_W
        smooth := step1.smooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
        dr_ne := by
          intro z hz
          have hdiff : DifferentiableAt ℝ S.r (z₀ + z) :=
            (step1.smooth.contDiffAt (step1.isOpen.mem_nhds hz)).differentiableAt (by simp)
          have hshift : HasFDerivAt (fun w : Cn n => z₀ + w) (ContinuousLinearMap.id ℝ (Cn n)) z := by
            simpa using (hasFDerivAt_id z).const_add z₀
          have hcomp : HasFDerivAt r₀
              ((fderiv ℝ S.r (z₀ + z)).comp (ContinuousLinearMap.id ℝ (Cn n))) z :=
            hdiff.hasFDerivAt.comp z hshift
          rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
          exact step1.dr_ne (z₀ + z) hz }
    have h0U : (0 : Cn n) ∈ U₀ := by simpa [U₀] using chart.z₀_mem_W
    have hr₀0 : r₀ 0 = 0 := by simp [r₀, (S.isDef.frontier_iff z₀).mp hz₀]
    have hge1 : (1 : ℝ≥0∞) ≤ Dq S.r z₀ q := by
      rw [Dq_eq_Dq_shiftedDefining S.r z₀ q]
      exact (W6.DqBounds S.hn hr₀ h0U hr₀0).1 hq1 hqn |>.2
    exact ⟨hge1, lt_of_lt_of_le zero_lt_one hge1⟩
  -- Step 5: Every `η ∈ (0, D_q(z₀))` admits a normalized family approaching `z₀` with contact `≥ η`.
  have step5 : ∀ η : ℝ, 0 < η → ENNReal.ofReal η < Dq S.r z₀ q →
      Catlin.C83.W9.ExistsNormalizedFamily SW9.z₀ SW9.Vr SW9.r q η := by
    intro η hη_pos hη_lt
    exact W6.familyF1F4 hz₀ chart.z₀_mem_W step1 hq1 hqn hη_pos hη_lt
  -- Step 6: Apply `Catlin.C83.corDq` with `D = D_q(z₀)` and convert `D_q(z₀) ≤ ε⁻¹` to `ε ≤ 1 / D_q(z₀)`.
  have step6 : Dq S.r z₀ q ≤ ENNReal.ofReal ε⁻¹ ∧
      Dq S.r z₀ q < ⊤ ∧
      ENNReal.ofReal ε ≤ 1 / Dq S.r z₀ q := by
    have hcor := Catlin.C83.corDq SW9 step3 step4.2 step5
    have hD_le : Dq S.r z₀ q ≤ ENNReal.ofReal ε⁻¹ := by
      simpa [one_div] using hcor.1
    have hε_le : ENNReal.ofReal ε ≤ 1 / Dq S.r z₀ q := by
      rw [one_div, ← ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_inv_of_pos hε]
      exact hD_le
    exact ⟨hD_le, hcor.2, hε_le⟩
  exact step6

end Catlin.C87

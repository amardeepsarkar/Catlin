import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.Strip
import Catlin.C87.W8a.Thm91
import Catlin.C87.W8b.SystemSupply

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87

/-- [c87:aux:W8-thm9.1-catlin] Catlin's multitype-drop formulation of Theorem 9.1 for a system supply of class `K`. -/
theorem thm91Catlin {n : ℕ} (S : W8.Setting n) (M : W8.MetricData S)
    {T : ℕ} {K : W8.LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}
    (sup : W8.SystemSupply S T K V_s s₀)
    {ρ_π C_π : ℝ} (hρ_pos : 0 < ρ_π) (hρ_le : ρ_π ≤ 1) (hC_π : 1 ≤ C_π)
    (hball : Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀)
    (hpi : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
      S.pi z ∈ frontier S.Ω ∩ Metric.ball S.z₀ (3 * ρ_π) ∧
      ‖z - S.pi z‖ ≤ C_π * |S.r z|) :
    ∃ C_b C_v C_star c_star δ_K : ℝ,
      1 ≤ C_b ∧ 1 ≤ C_v ∧ 1 ≤ C_star ∧
      0 < c_star ∧ c_star ≤ 1 ∧
      0 < δ_K ∧ δ_K ≤ 1 ∧
      ∀ {s : ℝ}, s ∈ Set.Ioc 0 s₀ →
      ∀ {γ : ℕ}, γ < sup.G →
      ∀ {a : Cn n} {Θ : _root_.List ℝ},
      sup.Sys s γ a Θ →
      a ∈ frontier S.Ω ∩ Metric.ball S.z₀ (ρ_π / 2) →
      let δ : ℝ := W8.scales n S.q T s (W8.listPlus T Θ)
      δ ≤ δ_K →
        ∃ (O : Set (Cn n)) (lam : Cn n → ℝ),
          IsOpen O ∧
          closure S.Ω ∩ S.U₀ ⊆ O ∧
          ContDiffOn ℝ ∞ lam O ∧
          (∃ (Z_lam O₀ : Set (Cn n)),
            IsCompact Z_lam ∧
            Z_lam ⊆ Metric.ball a (C_star * δ) ∧
            IsOpen O₀ ∧
            O₀ ⊆ O ∧
            (closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀ ∧
            ∀ z ∈ O₀, lam z = 0) ∧
          (∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ lam z ∧ lam z ≤ C_b) ∧
          (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
            -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → S.pi z ∈ V_s → ¬ M.HqGe lam z 0 →
              ∃ Θ' ∈ W8.gammaPrimeTop n S.q T, Θ' < Θ ∧ sup.Sys s (γ + 1) (S.pi z) Θ') ∧
          (∀ z ∈ closure S.Ω ∩ Metric.ball a (c_star * δ),
            -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → S.pi z ∈ V_s →
              ¬ M.HqGe lam z (c_star * (δ ^ 4)⁻¹) →
              ∃ Θ' ∈ W8.gammaPrimeTop n S.q T, Θ' < Θ ∧ sup.Sys s (γ + 1) (S.pi z) Θ') ∧
          ((∀ z ∈ closure S.Ω ∩ S.U₀, ∀ v : Cn n,
              -C_v * (δ ^ 5)⁻¹ * M.normSq z v ≤ W8.hessianDiag lam z v) ∧
            (∀ z ∈ closure S.Ω ∩ S.U₀,
              M.HqGe lam z (-(S.q : ℝ) * C_v * (δ ^ 5)⁻¹))) := by
  obtain ⟨C_b, C_v, C_star, c_star, δ_K,
      hCb, hCv, hCstar, hcstar_pos, hcstar_le, hδK_pos, hδK_le, hthm91⟩ :=
    thm91 S.hq_pos S.hq_le K M.c_g_pos M.c_g_le_one M.one_le_C_g hC_π hρ_pos hρ_le
  refine ⟨C_b, C_v, C_star, c_star, δ_K,
    hCb, hCv, hCstar, hcstar_pos, hcstar_le, hδK_pos, hδK_le, ?_⟩
  intro s hs γ hγ a Θ haΘ ha δ hδ_le
  -- Step 1: Apply Theorem 9.1 (`c87:thm:9.1`) to the datum of `(SYS2)` with drop set `P = sup.dropSet s γ Θ`.
  have step1 :
      ∃ (O : Set (Cn n)) (lam : Cn n → ℝ),
        IsOpen O ∧
        closure S.Ω ∩ S.U₀ ⊆ O ∧
        ContDiffOn ℝ ∞ lam O ∧
        (∃ (Z_lam O₀ : Set (Cn n)),
          IsCompact Z_lam ∧
          Z_lam ⊆ Metric.ball a (C_star * δ) ∧
          IsOpen O₀ ∧
          O₀ ⊆ O ∧
          (closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀ ∧
          ∀ z ∈ O₀, lam z = 0) ∧
        (∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ lam z ∧ lam z ≤ C_b) ∧
        (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
          -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → ¬ M.HqGe lam z 0 → S.pi z ∈ sup.dropSet s γ Θ) ∧
        (∀ z ∈ closure S.Ω ∩ Metric.ball a (c_star * δ),
          -δ ^ 5 ≤ S.r z → S.r z ≤ 0 →
            ¬ M.HqGe lam z (c_star * (δ ^ 4)⁻¹) → S.pi z ∈ sup.dropSet s γ Θ) ∧
        ((∀ z ∈ closure S.Ω ∩ S.U₀, ∀ v : Cn n,
            -C_v * (δ ^ 5)⁻¹ * M.normSq z v ≤ W8.hessianDiag lam z v) ∧
          (∀ z ∈ closure S.Ω ∩ S.U₀,
            M.HqGe lam z (-(S.q : ℝ) * C_v * (δ ^ 5)⁻¹))) := by
    exact hthm91 S rfl M rfl rfl hball hpi ha
      ⟨sup.scale_pos hs (W8.listPlus T Θ), hδ_le⟩
      (sup.dropSet_sub_frontier s γ Θ) (sup.datum hs hγ haΘ)
  -- Step 2: Membership of `S.pi z` in `sup.dropSet s γ Θ ∩ V_s` yields a strict drop `< Θ` at generation `γ + 1`.
  have step2 :
      ∀ {z : Cn n}, S.pi z ∈ sup.dropSet s γ Θ → S.pi z ∈ V_s →
        ∃ Θ' ∈ W8.gammaPrimeTop n S.q T, Θ' < Θ ∧ sup.Sys s (γ + 1) (S.pi z) Θ' := by
    intro z hzP hzV
    exact (sup.drop_in_V_s hzP hzV).2
  obtain ⟨O, lam, hO_open, hclO, hlam_smooth, hZ, hbd, hiii, hiv, hv⟩ := step1
  refine ⟨O, lam, hO_open, hclO, hlam_smooth, hZ, hbd, ?_, ?_, hv⟩
  · intro z hz hr_ge hr_le hzV hnot
    exact step2 (hiii z hz hr_ge hr_le hnot) hzV
  · intro z hz hr_ge hr_le hzV hnot
    exact step2 (hiv z hz hr_ge hr_le hnot) hzV

end Catlin.C87

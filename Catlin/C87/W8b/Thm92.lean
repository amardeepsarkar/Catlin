import Catlin.C87.W6a.Dq
import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.Strip
import Catlin.C87.W8b.AssemblyConstants
import Catlin.C87.W8a.CollarDist
import Catlin.C87.W8a.Thm91
import Catlin.C87.W8b.Supply
import Catlin.C87.W8b.Thm92Abstract

set_option autoImplicit false

open scoped ContDiff ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:thm:9.2] Repaired Catlin 1987 Theorem 9.2: finite `q`-type `D_q(z₀) < ∞` yields smooth bounded weights `λ_δ` near `z₀` with `H_q(λ_δ) ≥ 0` on `U ∩ closure Ω` and `H_q(λ_δ) ≥ c_fin δ^{-2 ε_w}` on `U ∩ S(δ)`. -/
theorem thm92 {n : ℕ} (S : W8.Setting n) (M : W8.MetricData S)
    (hDq : Dq S.r S.z₀ S.q < ⊤) :
    let T : ℕ := S.T
    let d : ℕ := S.d
    let ε_w : ℝ := (3 * ((T : ℝ) ^ (2 * n * ((W8.gammaT n S.q T).ncard - d - 1))))⁻¹
    0 < ε_w ∧
    ε_w = W8.assemblyEpsW n S.q T ∧
    ∃ (η c_fin δ_star : ℝ),
      0 < η ∧ 0 < c_fin ∧ 0 < δ_star ∧
      let U : Set (Cn n) := Metric.ball S.z₀ η
      U ⊆ S.U₀ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
        ∃ (O_δ : Set (Cn n)) (lam_δ : Cn n → ℝ),
          IsOpen O_δ ∧
          U ∩ closure S.Ω ⊆ O_δ ∧
          ContDiffOn ℝ ∞ lam_δ O_δ ∧
          (∀ z ∈ U ∩ closure S.Ω, 0 ≤ lam_δ z ∧ lam_δ z ≤ 7 / 8) ∧
          (∀ z ∈ U ∩ closure S.Ω, M.HqGe lam_δ z 0) ∧
          (∀ z ∈ U ∩ S.strip δ, M.HqGe lam_δ z (c_fin * δ ^ (-(2 * ε_w)))) := by
  intro T d ε_w
  -- Step 1: A system supply of some class `K` on some `V_s` exists (`c87:aux:W8-supply`).
  have step1 :
      ∃ (K : W8.LWClass) (V_s : Set (Cn n)) (s₀ : ℝ),
        IsOpen V_s ∧ S.z₀ ∈ V_s ∧ V_s ⊆ S.U₀ ∧
        s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ K.c_D = 1 ∧
        Nonempty (W8.SystemSupply S T K V_s s₀) :=
    (W8.supply S hDq).1
  -- Step 2: Choose `η` as in Convention `c87:aux:W8-assembly-constants` and apply `c87:aux:W8-thm9.2-abstract`.
  have step2 :
      0 < ε_w ∧
      ε_w = W8.assemblyEpsW n S.q T ∧
      ∃ (η c_fin δ_star : ℝ),
        0 < η ∧ 0 < c_fin ∧ 0 < δ_star ∧
        let U : Set (Cn n) := Metric.ball S.z₀ η
        U ⊆ S.U₀ ∧
        ∀ δ ∈ Set.Ioc (0 : ℝ) δ_star,
          ∃ (O_δ : Set (Cn n)) (lam_δ : Cn n → ℝ),
            IsOpen O_δ ∧
            U ∩ closure S.Ω ⊆ O_δ ∧
            ContDiffOn ℝ ∞ lam_δ O_δ ∧
            (∀ z ∈ U ∩ closure S.Ω, 0 ≤ lam_δ z ∧ lam_δ z ≤ 7 / 8) ∧
            (∀ z ∈ U ∩ closure S.Ω, M.HqGe lam_δ z 0) ∧
            (∀ z ∈ U ∩ S.strip δ, M.HqGe lam_δ z (c_fin * δ ^ (-(2 * ε_w)))) := by
    obtain ⟨K, V_s, s₀, _, _, _, _, _, ⟨sup⟩⟩ := step1
    obtain ⟨ρ_π, C_π, hρ_pos, hρ_le, hC_π, hball_U₀, hpi⟩ := W8.collarDist S
    have hcol : W8.IsCollarConsts S ρ_π C_π :=
      { ρ_π_pos := hρ_pos
        ρ_π_le_one := hρ_le
        one_le_C_π := hC_π
        closedBall_four_sub_U₀ := hball_U₀
        pi_mem_frontier_inter_ball := fun z hz => (hpi z hz).1
        norm_sub_pi_le := fun z hz => (hpi z hz).2 }
    obtain ⟨C_b, C_v, C_star, c_star, δ_K,
        hCb, hCv, hCstar, hcstar_pos, hcstar_le, hδK_pos, hδK_le, hthm91⟩ :=
      thm91 S.hq_pos S.hq_le K M.c_g_pos M.c_g_le_one M.one_le_C_g hC_π hρ_pos hρ_le
    have h91Consts : W8.IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K :=
      { one_le_C_b := hCb
        one_le_C_v := hCv
        one_le_C_star := hCstar
        c_star_pos := hcstar_pos
        c_star_le_one := hcstar_le
        δ_K_pos := hδK_pos
        δ_K_le_one := hδK_le
        exists_weight := fun {a} ha {δ} hδ {P} hP hD => by
          obtain ⟨O, lam, hO, hcl, hsm, hZ, hbd, hiii, hiv, hv⟩ :=
            hthm91 S rfl M rfl rfl hball_U₀ hpi ha hδ hP hD
          exact ⟨O, lam,
            { isOpen_O := hO
              closure_inter_sub_O := hcl
              smooth_lam := hsm
              cl_i := hZ
              cl_ii := hbd
              cl_iii := hiii
              cl_iv := hiv
              cl_v := hv.1 }⟩ }
    let ac : W8.assemblyConstants S M T K V_s s₀ :=
      W8.assemblyConstants.ofSpecs sup hcol h91Consts
    obtain ⟨heps_eq, δ_star, hδ_star_pos, hweights⟩ := W8.thm92Abstract ac
    have heps_symm : ε_w = W8.assemblyEpsW n S.q T := heps_eq.symm
    have heps_pos : 0 < ε_w := by
      rw [heps_symm]
      exact W8.assemblyEpsW_pos sup.one_le_T
    have hc_fin_pos : 0 < ac.c_fin :=
      W8.assemblyCFin_pos ac.thm91Consts.c_star_pos ac.M_L
    refine ⟨heps_pos, heps_symm, ac.η, ac.c_fin, δ_star,
      ac.η_pos, hc_fin_pos, hδ_star_pos, ac.U_sub_U₀, ?_⟩
    intro δ hδ
    obtain ⟨O_δ, lam_δ, hO, hUcl, hsm, hbd, hHq0, hHqStrip⟩ := hweights δ hδ
    refine ⟨O_δ, lam_δ, hO, hUcl, hsm, hbd, hHq0, ?_⟩
    intro z hz
    rw [heps_symm]
    exact hHqStrip z hz
  exact step2

end Catlin.C87

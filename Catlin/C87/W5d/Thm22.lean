import Catlin.C87.W5a.ExistsBoundaryChart
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C87.W5b.BasicEstimate
import Catlin.C87.W5c.LemmaE
import Catlin.C87.W5d.OneSidedC2
import Catlin.C87.W5d.EpsLeOne
import Catlin.C87.W5d.Thm22Setup
import Catlin.C87.W5d.BoundaryEstimate

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

/-- [c87:thm:2.2] Bounded one-sided `C^2` plurisubharmonic strip weight families near `z₀ ∈ bΩ` with `H_q(λ_δ) ≥ c δ^{-2ε} |·|_g^2` on `V ∩ S_δ` force `ε ≤ 1` and yield a local subelliptic estimate of order `ε` for `(p,q)`-forms near `z₀`. -/
theorem thm22 {n : ℕ} (S : Setting n) {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω)
    {V : Set (Cn n)} (hV_open : IsOpen V) (hz₀_V : z₀ ∈ V) (hV_Nhd : V ⊆ S.Nhd)
    (hpsc : LeviPseudoconvexOn S V)
    {p q : ℕ} (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {c ε δ₁ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ₁ : 0 < δ₁)
    (hlam : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∃ lam ∈ oneSidedC2 S.Ω V,
      (∀ z ∈ V ∩ closure S.Ω, |lam z| ≤ 1) ∧
      (∀ z ∈ V ∩ S.strip δ, ∀ f : FormFiber n p q,
        c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.oneSidedHq lam z f) ∧
      (∀ z ∈ V ∩ closure S.Ω, ∀ f : FormFiber n p q,
        0 ≤ S.oneSidedHq lam z f)) :
    ε ≤ 1 ∧
      (∃ (chart' : BoundaryChart S z₀) (C : ℝ),
        chart'.W ⊆ V ∧ 0 < C ∧
          ∀ u ∈ Dpq S chart'.V p q,
            tangentialSobolev chart' ε u ≤ ENNReal.ofReal (C * energyE S u)) ∧
      SubellipticEstimate S z₀ p q ε := by
  -- Step 1: `ε ≤ 1` from `epsLeOne` (`pde:prop:W5-eps-le-1`).
  have step1 : ε ≤ 1 := by
    refine epsLeOne S hz₀ hV_open hz₀_V hp hq_pos hq_le hc hε hδ₁ fun δ hδ => ?_
    obtain ⟨lam, hlam_os, hlam_abs, hlam_strip, _⟩ := hlam δ hδ
    refine ⟨lam, oneSidedC2.contDiffOn hlam_os, fun z hz => hlam_abs z ⟨hz.1, subset_closure hz.2⟩,
      fun z hz f => ?_⟩
    have hzΩ : z ∈ S.Ω := S.strip_subset_Ω δ hz.2
    rw [← S.oneSidedHq_eq_Hq_of_mem_open lam hzΩ f]
    exact hlam_strip z hz f
  -- Step 2: Construct an admissible chart inside `V` and build `thm22Setup` (`pde:conv:W5-thm22-setup`).
  have step2 : ∃ chart₀ : BoundaryChart S z₀, chart₀.W ⊆ V :=
    existsBoundaryChart S hz₀ hV_open hz₀_V
  let chart₀ : BoundaryChart S z₀ := Classical.choose step2
  have hW₀_sub_V : chart₀.W ⊆ V := Classical.choose_spec step2
  let setup : thm22Setup S z₀ V p q δ₁ :=
    thm22Setup.ofBoundaryChart S V p q δ₁ hV_open hV_Nhd hpsc hp hq_pos hq_le hδ₁
      chart₀ hW₀_sub_V
  -- Step 3: Apply `lemmaE` on `V₀` with `s = ε ∈ (0, 1]` (`pde:thm:lemma-E`).
  have step3 : ∃ C_E : ℝ, 0 < C_E ∧
      ∀ u ∈ Dpq S setup.V₀ p q,
        tangentialSobolev setup.chartPrime ε u ≤
          ENNReal.ofReal C_E *
            (boundarySobolevSq setup.chartPrime (ε - 1 / 2) u +
              ENNReal.ofReal (BChart S setup.chartStar u + S.l2NormSq u)) := by
    obtain ⟨C_E, hC_E_pos, hE⟩ :=
      lemmaE S setup.chartStar setup.isOpen_V₀ setup.clV₀_sub_VStar setup.compact_clV₀
        ⟨hε, step1⟩
    exact ⟨C_E, hC_E_pos, fun u hu => hE u (Dpq.smoothOnClosure hu) (Dpq.supportedInClosure hu)⟩
  -- Step 4: Bound the boundary Sobolev norm (`boundaryEstimate`) and `B(u)` (`basicEstimate`).
  have step4_bdry : ∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ u ∈ Dpq S setup.V₀ p q,
        boundarySobolevSq setup.chartPrime (ε - 1 / 2) u ≤
          ENNReal.ofReal (C_bdry * energyE S u) :=
    boundaryEstimate setup hc hε hlam
  have step4_basic : ∃ C_B : ℝ, 0 < C_B ∧
      ∀ u ∈ Dpq S setup.V₀ p q,
        BChart S setup.chartStar u ≤ C_B * energyE S u := by
    obtain ⟨C₀, _, h_basic⟩ :=
      basicEstimate S setup.chartStar setup.standingStar setup.psc_W
    refine ⟨max 8 (2 * C₀), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun u hu => ?_⟩
    have hu_star : u ∈ Dpq S setup.VStar p q :=
      Dpq.mono (subset_closure.trans setup.clV₀_sub_VStar) hu
    exact (h_basic u hu_star).1.trans (h_basic u hu_star).2
  -- Step 5: Combine Steps 3–4 into the subelliptic estimate on `chart' = setup.chartPrime`.
  have step5 : ∃ (chart' : BoundaryChart S z₀) (C : ℝ),
      chart'.W ⊆ V ∧ 0 < C ∧
        ∀ u ∈ Dpq S chart'.V p q,
          tangentialSobolev chart' ε u ≤ ENNReal.ofReal (C * energyE S u) := by
    obtain ⟨C_E, hC_E_pos, hE⟩ := step3
    obtain ⟨C_bdry, hC_bdry_pos, hbdry⟩ := step4_bdry
    obtain ⟨C_B, hC_B_pos, hB⟩ := step4_basic
    refine ⟨setup.chartPrime, C_E * (C_bdry + C_B + 1), setup.chartPrime_W_sub_V, ?_, fun u hu => ?_⟩
    · positivity
    · have hu0 : u ∈ Dpq S setup.V₀ p q := hu
      have hE_u := hE u hu0
      have hbdry_u := hbdry u hu0
      have hB_u := hB u hu0
      have hl2_u : S.l2NormSq u ≤ energyE S u := l2NormSq_le_energyE S u
      have h_sum_real : BChart S setup.chartStar u + S.l2NormSq u ≤ (C_B + 1) * energyE S u := by
        linarith
      have h_sum_enn :
          ENNReal.ofReal (BChart S setup.chartStar u + S.l2NormSq u) ≤
            ENNReal.ofReal ((C_B + 1) * energyE S u) :=
        ENNReal.ofReal_le_ofReal h_sum_real
      have hE_nonneg : 0 ≤ energyE S u := energyE_nonneg S u
      have h1 : 0 ≤ C_bdry * energyE S u := mul_nonneg hC_bdry_pos.le hE_nonneg
      have h2 : 0 ≤ (C_B + 1) * energyE S u := mul_nonneg (by linarith) hE_nonneg
      calc
        tangentialSobolev setup.chartPrime ε u
            ≤ ENNReal.ofReal C_E *
                (boundarySobolevSq setup.chartPrime (ε - 1 / 2) u +
                  ENNReal.ofReal (BChart S setup.chartStar u + S.l2NormSq u)) := hE_u
        _ ≤ ENNReal.ofReal C_E *
              (ENNReal.ofReal (C_bdry * energyE S u) +
                ENNReal.ofReal ((C_B + 1) * energyE S u)) := by
            gcongr
        _ = ENNReal.ofReal (C_E * (C_bdry * energyE S u + (C_B + 1) * energyE S u)) := by
            rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_mul hC_E_pos.le]
        _ = ENNReal.ofReal (C_E * (C_bdry + C_B + 1) * energyE S u) := by ring_nf
  exact ⟨step1, step5, hz₀, hp, hq_pos, hq_le, hε,
    let ⟨chart', C, _, hC, hest⟩ := step5
    ⟨chart', C, hC, hest⟩⟩

end Catlin.C87

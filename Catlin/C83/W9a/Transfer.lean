import Catlin.C83.W9a.Standing
import Catlin.C83.W9a.UnitaryPullback
import Catlin.C83.W9a.SameRInvariance
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin

namespace Catlin.C83.W9

/-- [c83:aux:W9-transfer] Transfer of a subelliptic estimate of order `ε ∈ (0, 1)` for `(p,q)`-forms near `z_0` along a coordinate-normalizing unitary affine map `T(z) = z_0 + U z` to a subelliptic estimate near `0` in the standard admissible system of `(Ω_T, r_T, g_T)`. -/
theorem transfer {n p q : ℕ} (S : Setting n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsub : subelliptic S p q ε)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (ST : Setting n)
    (hΩ : ST.Ω = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Ω)
    (hz₀ : ST.z₀ = 0)
    (hVr : ST.Vr = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Vr)
    (hr : ST.r = S.r ∘ (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)))
    (hNhd : ST.Nhd = (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) ⁻¹' S.Nhd)
    (hG : ST.G = fun z => U.transpose *
      S.G (S.z₀ + Cn.mk (U.mulVec z.ofLp)) * U.map conj)
    {cStar : ℝ} (hnorm : IsNormalizedCoords ST cStar)
    {R' : ℝ} (hR' : 0 < R')
    (hVr_R' : Metric.closedBall (0 : Cn n) R' ⊆ ST.Vr)
    (hNhd_R' : Metric.closedBall (0 : Cn n) R' ⊆ ST.Nhd)
    (stdSys : AdmissibleSystem ST)
    (hUc : stdSys.Uc = Metric.ball (0 : Cn n) (constR0 R' cStar (constMr ST.r R')))
    (hΨ : ∀ z ∈ stdSys.Uc, stdSys.Ψ z = stdPsi ST.r z)
    (hcoframe : ∀ a : Fin n, ∀ z ∈ stdSys.Uc, stdSys.coframe a z = stdCoframe ST a z) :
    ∃ (V : Set (Cn n)) (Csub : ℝ), SubellipticOn ST stdSys V p q ε Csub := by
  let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
  rcases hsub with ⟨hp, hq1, hqn, _, sys_old, V_old, Csub_old, hSubOn_old⟩
  -- Step 1: Transfer the subelliptic estimate on `S` to the pulled-back admissible system `sysT` on `ST`.
  have step1 :
      ∃ sysT : AdmissibleSystem ST, SubellipticOn ST sysT (T ⁻¹' V_old) p q ε Csub_old := by
    have hpull := (unitaryPullback S U hU).2 ST hΩ hz₀ hVr hr hNhd hG
    obtain ⟨sysT, _, _, _, hSubOn_T⟩ := hpull.2.2.1 sys_old V_old hSubOn_old
    exact ⟨sysT, hSubOn_T⟩
  rcases step1 with ⟨sysT, hSubOn_T⟩
  -- Step 2: Compare the tangential Sobolev norm of `stdSys` with that of `sysT` via `sameRInvariance`.
  have step2 :
      ∃ (U'' : Set (Cn n)) (Cinv : ℝ),
        IsOpen U'' ∧ ST.z₀ ∈ U'' ∧ U'' ⊆ sysT.Uc ∩ stdSys.Uc ∧ 1 ≤ Cinv ∧
        ∀ u : PQForm n p q,
          MemL2Form ST u →
          VanishesOutsideCompactInClosure ST.Ω U'' u →
          tangentialNorm stdSys ε u ≤ ENNReal.ofReal Cinv * tangentialNorm sysT ε u := by
    obtain ⟨U'', Cinv, hU'', hz₀'', hsub'', hCinv, hbd⟩ :=
      sameRInvariance ST sysT stdSys ⟨hp, hqn⟩ hε0 hε1
    exact ⟨U'', Cinv, hU'', hz₀'', hsub'', hCinv, fun u hu hsupp => (hbd u hu hsupp).1⟩
  rcases step2 with ⟨U'', Cinv, hU''_open, hSTz₀_U'', hU''_sub, hCinv_ge_1, hnorm_bd⟩
  -- Step 3: Conclude `SubellipticOn ST stdSys (U'' ∩ T ⁻¹' V_old) p q ε (Cinv ^ 2 * Csub_old)`.
  have step3 : SubellipticOn ST stdSys (U'' ∩ T ⁻¹' V_old) p q ε (Cinv ^ 2 * Csub_old) := by
    obtain ⟨hSTz₀_Vold, _, _, _, _, hCsub_old_pos, hT_Vold_open, _, hest_T⟩ := hSubOn_T
    have hCinv_pos : 0 < Cinv := lt_of_lt_of_le zero_lt_one hCinv_ge_1
    refine ⟨⟨hSTz₀_U'', hSTz₀_Vold⟩, hp, hq1, hqn, hε0,
      mul_pos (sq_pos_of_pos hCinv_pos) hCsub_old_pos,
      hU''_open.inter hT_Vold_open,
      Set.inter_subset_left.trans (hU''_sub.trans Set.inter_subset_right), fun ϕ hϕ => ?_⟩
    have hϕ_old : ϕ ∈ DpqW9 ST (T ⁻¹' V_old) p q := DpqW9.mono Set.inter_subset_right hϕ
    have hest_ϕ : tangentialNormSq sysT ε ϕ ≤ ENNReal.ofReal (Csub_old * ST.classicalEnergy ϕ) :=
      hest_T ϕ hϕ_old
    have hsupp_U'' : VanishesOutsideCompactInClosure ST.Ω U'' ϕ :=
      hϕ.2.2.2.1.mono Set.inter_subset_left
    have hcont : ContinuousOn ϕ (closure ST.Ω) := hϕ.2.2.1.continuousOn
    have hmem_euclid :
        Catlin.Standard.DbarTheory.W9Friedrichs.MemEuclidL2Form ST.Ω ϕ := by
      refine ⟨(hcont.mono subset_closure).aestronglyMeasurable ST.isOpen_Ω.measurableSet, ?_⟩
      have hnorm_cont : ContinuousOn (fun z => ‖ϕ z‖ ^ 2) (closure ST.Ω) :=
        (continuous_norm.pow 2).comp_continuousOn hcont
      exact (hnorm_cont.integrableOn_compact ST.isCompact_closure).mono_set subset_closure
    have hmemL2 : MemL2Form ST ϕ :=
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form
        ST ϕ).mpr hmem_euclid
    have hnorm_le : tangentialNorm stdSys ε ϕ ≤ ENNReal.ofReal Cinv * tangentialNorm sysT ε ϕ :=
      hnorm_bd ϕ hmemL2 hsupp_U''
    have hsq_le : tangentialNormSq stdSys ε ϕ ≤
        ENNReal.ofReal (Cinv ^ 2) * tangentialNormSq sysT ε ϕ := by
      calc tangentialNormSq stdSys ε ϕ
          = (tangentialNorm stdSys ε ϕ) ^ 2 := (sq_tangentialNorm stdSys ε ϕ).symm
        _ ≤ (ENNReal.ofReal Cinv * tangentialNorm sysT ε ϕ) ^ 2 := pow_le_pow_left' hnorm_le 2
        _ = (ENNReal.ofReal Cinv) ^ 2 * (tangentialNorm sysT ε ϕ) ^ 2 := mul_pow _ _ 2
        _ = ENNReal.ofReal (Cinv ^ 2) * tangentialNormSq sysT ε ϕ := by
            rw [sq_tangentialNorm, ← ENNReal.ofReal_pow hCinv_pos.le]
    calc tangentialNormSq stdSys ε ϕ
        ≤ ENNReal.ofReal (Cinv ^ 2) * tangentialNormSq sysT ε ϕ := hsq_le
      _ ≤ ENNReal.ofReal (Cinv ^ 2) * ENNReal.ofReal (Csub_old * ST.classicalEnergy ϕ) :=
          mul_le_mul_of_nonneg_left hest_ϕ zero_le
      _ = ENNReal.ofReal ((Cinv ^ 2 * Csub_old) * ST.classicalEnergy ϕ) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg Cinv), mul_assoc]
  exact ⟨U'' ∩ T ⁻¹' V_old, Cinv ^ 2 * Csub_old, step3⟩

end Catlin.C83.W9

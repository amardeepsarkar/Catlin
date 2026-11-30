import Catlin.Sanity.W7a2
import Catlin.C87.W7a3.DeltaSix

/-!
# Catlin.Sanity.W7a3

End-to-end non-vacuity and concrete evaluation sanity checks for all 4 definition/convention files
of chapter `W7a3` (Catlin 1987, §6):

1. **`ScaledJet` (`ScaledJet.lean`)**:
   * Verifies `IsScaleVec ![1 / 4, 1 / 2]`, `scaleProd`, and `scaleInvProd` on `ℂ²`.
   * Proves sharp all-order membership `cplx siegelR ∈ ScaledJet ![1 / 4, 1 / 2] N (1 / 4) 1`
     (`∀ N : ℕ`) on the Siegel defining function `siegelR(z) = 2 Re z_1 + ‖z_2‖²`, together with
     non-membership at `K = 1 / 2` (`1 ≤ N`, certifying non-triviality), and exercises `dz`,
     `dzbar`, `conjFn`, `re`, and `mul`.
2. **`ScaleData` (`ScaleData.lean`)**:
   * **Two-scale `v < n` regime (`Prop64`)**: instantiates `siegelScaleDataTwoScale` on
     `siegelSysRank0` (`p = 0, v = 1 < n = 2`) with `ε = 1 / 16`, `τ = 1 / 4 = D^{(5)}(1 / 16)`,
     `c_tau = 1 / 6 = m_5`, verifying `d = ![1 / 16, 1 / 4]` and `d^{-(1,2)} = 256`.
   * **Levi `p = 1, v = n = 2` regime (`Prop63` + vacuous `tau_ge`)**: instantiates
     `ScaleData.ofSystem` with `τ = 1` (exercising vacuity of `tau_ge` at `v = n`) on
     `siegelSysRank1` (`Λ = [1, 2]`), verifying `d_zero`, `d_levi`, and `coeff_mem_ScaledJet`.
   * **Non-Levi `p = 0, v = 2` regime (`v ≥ p + 2`)**: instantiates `quarticScaleData` on
     `quarticSys` (`Λ = [1, 4]`, `ε = 1 / 16`), verifying `d = ![1 / 16, 1 / 2]` and
     `scaleInvProd_ofEqualTail`.
3. **`epsSixTwo` (`EpsSixTwo.lean`)**:
   * Computes exact values `epsSixTwoR0 2 2 6 = 24`, `epsSixTwoBase 2 1 1 6 2 6 = 1 / 4608`, and
     `epsSixTwo 2 5 1 1 6 2 6 = (1 / 4608) ^ 25`, and checks `epsSixTwo_rpow_neg_nat` and
     `epsSixTwo_pivot_bound`.
4. **`deltaSix` (`DeltaSix.lean`)**:
   * Verifies `0 < siegelSec5.deltaSix ≤ 1 / 2 < 1`, all three consequences (`δ₀ ≤ δ_{5.1}`,
     `δ₀^{1/2} ≤ ε_{6.2}(…, 1, …)`, `δ₀ ≤ ε_{6.2}(…, m_T, …)`), order-`> T` independence via
     `deltaSix_congr`, and `BoundDatum.Dominates.deltaSix_ge`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.Sanity.W7a3

/-! ## 1. `ScaledJet`: sharp all-order membership, non-triviality, and calculus rules on `siegelR` -/

/-- Concrete anisotropic scale vector `d = (1/4, 1/2)` on `ℂ²`. -/
noncomputable def siegelScaleVec : Fin 2 → ℝ := ![1 / 4, 1 / 2]

theorem isScaleVec_siegelScaleVec : IsScaleVec siegelScaleVec := by
  intro j
  fin_cases j <;> norm_num [siegelScaleVec]

theorem scaleProd_and_inv_siegelScaleVec :
    scaleProd siegelScaleVec ![1, 2] = 1 / 16 ∧
    scaleInvProd siegelScaleVec ![1, 2] = 16 := by
  simp [scaleProd, scaleInvProd, siegelScaleVec, Fin.prod_univ_two]
  norm_num

/-- Sharp all-order `ScaledJet` bound `cplx siegelR ∈ 𝓙^N_{(1/4, 1/2)}(1/4; 1)` at `0 ∈ ℂ²`. -/
theorem siegelR_mem_ScaledJet (N : ℕ) :
    cplx W7a1.siegelR ∈ ScaledJet siegelScaleVec N (1 / 4) 1 := by
  refine ScaledJet.cplx_of_contDiffOn W7a1.contDiff_siegelR.contDiffOn isOpen_univ trivial ?_
  intro α β _
  have hsm : SmoothNear (cplx W7a1.siegelR) 0 :=
    (SmoothNear.of_contDiff W7a1.contDiff_siegelR 0).cplx
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  by_cases h0 : α 0 = 0 ∧ β 0 = 0
  · rcases h0 with ⟨hα0, hβ0⟩
    by_cases h11 : α 1 = 1 ∧ β 1 = 1
    · rcases h11 with ⟨hα1, hβ1⟩
      have hα_eq : α = ![0, 1] := by ext j; fin_cases j <;> simp [hα0, hα1]
      have hβ_eq : β = ![0, 1] := by ext j; fin_cases j <;> simp [hβ0, hβ1]
      subst hα_eq hβ_eq
      have hjet : wirt ![0, 1] ![0, 1] (cplx W7a1.siegelR) 0 = 1 :=
        W7a2.jetCoeff_siegelR_01_01
      rw [hjet, norm_one]
      simp [scaleInvProd, siegelScaleVec, Fin.prod_univ_two]
      norm_num
    · have hw0 : wirt α β (cplx W7a1.siegelR) 0 = 0 := by
        have hcplx : cplx W7a1.siegelR = fun z : Cn 2 => (z 0 + conj (z 0)) + W7a1.cm1 1 1 1 z :=
          funext W7a1.cplx_siegelR
        have hdz1 : dzDir (Cn.e (1 : Fin 2)) (cplx W7a1.siegelR) =
            dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 1 1 1) := by
          funext z
          have h1 : dz 1 (cplx W7a1.siegelR) z = conj (z 1) := by simp [W7a1.dz_siegelR]
          have h2 : dz 1 (W7a1.cm1 1 1 1) z = conj (z 1) := by
            rw [W7a1.dz_cm1_one]; simp [W7a1.cm1]
          exact h1.trans h2.symm
        have hdzb1 : dzbarDir (Cn.e (1 : Fin 2)) (cplx W7a1.siegelR) =
            dzbarDir (Cn.e (1 : Fin 2)) (W7a1.cm1 1 1 1) := by
          funext z
          have h1 : dzbar 1 (cplx W7a1.siegelR) z = z 1 := by simp [W7a1.dzbar_siegelR]
          have h2 : dzbar 1 (W7a1.cm1 1 1 1) z = z 1 := by
            rw [W7a1.dzbar_cm1_one]; simp [W7a1.cm1]
          exact h1.trans h2.symm
        have hred : wirt α β (cplx W7a1.siegelR) 0 = wirt α β (W7a1.cm1 1 1 1) 0 := by
          simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
            hα0, hβ0, Function.iterate_zero, id_eq]
          cases β 1 with
          | succ m =>
            rw [Function.iterate_succ_apply,
              Function.iterate_succ_apply (f := dzbarDir (Cn.e (1 : Fin 2))) m (W7a1.cm1 1 1 1),
              hdzb1]
          | zero =>
            simp only [Function.iterate_zero, id_eq]
            cases α 1 with
            | succ m =>
              rw [Function.iterate_succ_apply,
                Function.iterate_succ_apply (f := dzDir (Cn.e (1 : Fin 2))) m (W7a1.cm1 1 1 1),
                hdz1]
            | zero =>
              rw [hcplx]; simp [W7a1.cm1]
        rw [hred]
        apply (W7a1.wirt_cm1_props α β 1 1 1).2
        by_cases ha1 : α 1 = 1
        · exact Or.inr (Or.inr (Or.inr fun hb1 => h11 ⟨ha1, hb1⟩))
        · exact Or.inr (Or.inr (Or.inl ha1))
      rw [hw0, norm_zero]
      exact mul_nonneg (by norm_num)
        (scaleInvProd_nonneg isScaleVec_siegelScaleVec.nonneg (α + β))
  · by_cases hβ0_pos : 1 ≤ β 0
    · have hβ_eq : β = (β - Pi.single 0 1) + Pi.single 0 1 := by
        funext j
        (fin_cases j <;> simp); omega
      have hdzb0 : dzbar 0 (cplx W7a1.siegelR) = fun _ : Cn 2 => (1 : ℂ) := by
        funext z; simp [W7a1.dzbar_siegelR]
      rw [hβ_eq, ← wirt_dzbar 0 α (β - Pi.single 0 1) hsm, hdzb0, wirt_const_apply]
      by_cases hab : α = 0 ∧ β - Pi.single 0 1 = 0
      · rcases hab with ⟨rfl, hβsub⟩
        simp only [hβsub, and_self, ↓reduceIte, norm_one, zero_add]
        norm_num [scaleInvProd, siegelScaleVec, unitMidx, Fin.prod_univ_two]
      · simp only [hab, ↓reduceIte, norm_zero]
        exact mul_nonneg (by norm_num)
          (scaleInvProd_nonneg isScaleVec_siegelScaleVec.nonneg _)
    · have hβ0 : β 0 = 0 := by omega
      have hα0_pos : 1 ≤ α 0 := by
        by_contra hc; apply h0; exact ⟨by omega, hβ0⟩
      have hα_eq : α = (α - Pi.single 0 1) + Pi.single 0 1 := by
        funext j
        (fin_cases j <;> simp); omega
      have hdz0 : dz 0 (cplx W7a1.siegelR) = fun _ : Cn 2 => (1 : ℂ) := by
        funext z; simp [W7a1.dz_siegelR]
      rw [hα_eq, ← wirt_dz 0 (α - Pi.single 0 1) β hsm, hdz0, wirt_const_apply]
      by_cases hab : α - Pi.single 0 1 = 0 ∧ β = 0
      · rcases hab with ⟨hαsub, rfl⟩
        simp only [hαsub, and_self, ↓reduceIte, norm_one, add_zero]
        norm_num [scaleInvProd, siegelScaleVec, unitMidx, Fin.prod_univ_two]
      · simp only [hab, ↓reduceIte, norm_zero]
        exact mul_nonneg (by norm_num)
          (scaleInvProd_nonneg isScaleVec_siegelScaleVec.nonneg _)

/-- Non-triviality check: `cplx siegelR ∉ 𝓙^2_{(1/4, 1/2)}(1/4; 1/2)` since `|∂_{z_1} r(0)| = 1`. -/
theorem siegelR_not_mem_ScaledJet_half :
    cplx W7a1.siegelR ∉ ScaledJet siegelScaleVec 2 (1 / 4) (1 / 2) := by
  intro hmem
  have h10 := hmem.2 (unitMidx 0) 0 (by simp)
  rw [wirt_unitMidx_left, W7a1.dz_siegelR] at h10
  simp [scaleInvProd, siegelScaleVec, unitMidx, Fin.prod_univ_two] at h10
  norm_num at h10

/-- Exercise `ScaledJet` calculus rules (`dz`, `dzbar`, `conjFn`, `re`, `mul`) on `siegelR`. -/
theorem siegelR_scaledJet_calculus_sanity :
    dz 0 (cplx W7a1.siegelR) ∈ ScaledJet siegelScaleVec 1 1 1 ∧
    dzbar 1 (cplx W7a1.siegelR) ∈ ScaledJet siegelScaleVec 1 (1 / 2) 1 ∧
    (fun z => conj (cplx W7a1.siegelR z)) ∈ ScaledJet siegelScaleVec 2 (1 / 4) 1 ∧
    cplx (fun z => (cplx W7a1.siegelR z).re) ∈ ScaledJet siegelScaleVec 2 (1 / 4) 1 ∧
    (cplx W7a1.siegelR * cplx W7a1.siegelR) ∈ ScaledJet siegelScaleVec 2 (1 / 16) 4 := by
  refine ⟨?_, ?_, ScaledJet.conjFn (siegelR_mem_ScaledJet 2),
    ScaledJet.re (siegelR_mem_ScaledJet 2), ?_⟩
  · have h := ScaledJet.dz 0 (siegelR_mem_ScaledJet 2)
    have heq : (1 / 4 : ℝ) / siegelScaleVec 0 = 1 := by simp [siegelScaleVec]
    rwa [heq] at h
  · have h := ScaledJet.dzbar 1 (siegelR_mem_ScaledJet 2)
    have heq : (1 / 4 : ℝ) / siegelScaleVec 1 = 1 / 2 := by simp [siegelScaleVec]; norm_num
    rwa [heq] at h
  · have h := ScaledJet.mul isScaleVec_siegelScaleVec.nonneg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (siegelR_mem_ScaledJet 2) (siegelR_mem_ScaledJet 2)
    have ha : (1 / 4 : ℝ) * (1 / 4) = 1 / 16 := by norm_num
    have hk : (2 : ℝ) ^ 2 * 1 * 1 = 4 := by norm_num
    rwa [ha, hk] at h

/-! ## 2. `ScaleData` across two-scale (`v < n`), Levi (`v = n`), and non-Levi (`v ≥ p + 2`) regimes -/

/-- Two-scale `Prop64` regime on `siegelSysRank0` (`p = 0, v = 1 < n = 2`):
`ε = 1/16`, `τ = 1/4 = D^{(5)}(1/16)`, `c_tau = 1/6 = m_5`. -/
noncomputable def siegelScaleDataTwoScale :
    ScaleData W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 0 1 :=
  ScaleData.ofSystem W7a1.siegelSysRank0 (1 / 16) (1 / 4) (1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by
      have hlam : W7a1.siegelSysRank0.lamV = 1 := by
        rw [ApproxBoundarySystem.lamV_eq_getElem]
        exact W7a1.siegelSysRank0.lam_first_eq_one
      rw [hlam]
      change (1 / 6 : ℝ) * (1 / 16 : ℝ) ^ ((1 : ℝ) / 1) ≤ 1 / 4
      norm_num)

theorem siegelScaleDataTwoScale_checks :
    siegelScaleDataTwoScale.d 0 = 1 / 16 ∧
    siegelScaleDataTwoScale.d 1 = 1 / 4 ∧
    scaleInvProd siegelScaleDataTwoScale.d ![1, 2] = 256 ∧
    siegelScaleDataTwoScale.Cstar 5 = 2 := by
  have hd0 : siegelScaleDataTwoScale.d 0 = 1 / 16 := siegelScaleDataTwoScale.d_zero
  have hd1 : siegelScaleDataTwoScale.d 1 = 1 / 4 :=
    siegelScaleDataTwoScale.d_of_ge (j := 1) le_rfl
  refine ⟨hd0, hd1, ?_, ?_⟩
  · simp [scaleInvProd, Fin.prod_univ_two, hd0, hd1]
    norm_num
  · apply le_antisymm
    · rw [ScaleData.Cstar, BoundDatum.Cstar_le_iff]
      intro k _; simp
    · exact (BoundDatum.constUnit 2 (by norm_num)).le_Cstar (Nat.zero_le 5)

/-- Full-dimension (`v = n = 2`) vacuous `tau_ge` check on `siegelSysRank1` (`p = 1, v = 2`,
`Λ = [1, 2]`): `τ = 1, c_tau = 1, ε = 1/4`. -/
noncomputable def siegelScaleDataRank1 :
    ScaleData W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 1 2 :=
  ScaleData.ofSystem W7a1.siegelSysRank1 (1 / 4) 1 1
    (by norm_num) (by norm_num) zero_lt_one le_rfl zero_lt_one le_rfl
    (fun hlt => absurd hlt (Nat.lt_irrefl 2))

theorem siegelScaleDataRank1_checks :
    siegelScaleDataRank1.d 0 = 1 / 4 ∧
    siegelScaleDataRank1.d 1 = 1 / 2 ∧
    (siegelScaleDataRank1.L 1).coeff 0 ∈ ScaledJet siegelScaleDataRank1.d 3 1 2 := by
  have hhalf : Real.rpow (1 / 4 : ℝ) (1 / 2) = 1 / 2 := by
    change (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2
    rw [← Real.sqrt_eq_rpow]
    norm_num
  refine ⟨siegelScaleDataRank1.d_zero, ?_, ?_⟩
  · rw [siegelScaleDataRank1.d_levi (j := 1) le_rfl le_rfl]
    exact hhalf
  · have hmem := siegelScaleDataRank1.coeff_mem_ScaledJet 1 0 le_rfl (by decide) 3
    have hcstar : (BoundDatum.constUnit 2 (by norm_num)).Cstar 3 = 2 := by
      apply le_antisymm
      · rw [BoundDatum.Cstar_le_iff]; intro k _; simp
      · exact (BoundDatum.constUnit 2 (by norm_num)).le_Cstar (Nat.zero_le 3)
    rwa [hcstar] at hmem

/-- Non-Levi (`p = 0, v = 2 ≥ p + 2`, `Λ = [1, 4]`) `ofEqualTail` check on `quarticSys`. -/
noncomputable def quarticScaleData :
    ScaleData W7a1.quarticStanding W7a1.quarticBounds 0 2 :=
  ScaleData.ofEqualTail W7a1.quarticSys (1 / 16) (by norm_num) (by norm_num)

theorem quarticScaleData_checks (ν : Fin 2 → ℕ) :
    quarticScaleData.d 0 = 1 / 16 ∧
    scaleInvProd quarticScaleData.d ν =
      Real.rpow (1 / 16) (-listWt W7a1.quarticSys.Λ ν) := by
  exact ⟨quarticScaleData.d_zero,
    ScaleData.scaleInvProd_ofEqualTail W7a1.quarticSys (by norm_num) (by norm_num) ν⟩

/-! ## 3. `epsSixTwo`: exact rational value, defining equation, and pivot bound -/

theorem epsSixTwo_concrete_eval :
    epsSixTwoR0 2 2 6 = 24 ∧
    epsSixTwoBase 2 1 1 6 2 6 = 1 / 4608 ∧
    epsSixTwo 2 5 1 1 6 2 6 = (1 / 4608 : ℝ) ^ 25 ∧
    Real.rpow (epsSixTwo 2 5 1 1 6 2 6) (Real.rpow 5 (-2 : ℝ)) = 1 / 4608 := by
  have hR0 : epsSixTwoR0 2 2 6 = 24 := by
    unfold epsSixTwoR0
    norm_num
  have hbase : epsSixTwoBase 2 1 1 6 2 6 = 1 / 4608 := by
    unfold epsSixTwoBase
    rw [hR0]
    norm_num [Nat.factorial]
  have heps : epsSixTwo 2 5 1 1 6 2 6 = (1 / 4608 : ℝ) ^ 25 := by
    unfold epsSixTwo
    rw [hbase]
    norm_num
  have hrpow :
      Real.rpow (epsSixTwo 2 5 1 1 6 2 6) (Real.rpow 5 (-2 : ℝ)) = 1 / 4608 := by
    have h := epsSixTwo_rpow_neg_nat 2 (by decide : 1 ≤ 5) 1 6
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 2)
    simpa [hbase] using h
  exact ⟨hR0, hbase, heps, hrpow⟩

theorem epsSixTwo_pivot_sanity :
    let e := epsSixTwo 2 5 1 1 6 2 6
    0 < e ∧ e < 1 ∧
      (2 : ℝ) * (Nat.factorial 2 : ℝ) * epsSixTwoR0 2 2 6 ^ (2 - 1) *
        ((2 : ℝ) * 6 * ((1 : ℝ) ^ 2)⁻¹ * 2 *
          Real.rpow (e / 2) (Real.rpow 5 (-(2 : ℝ)))) ≤ 1 / 2 := by
  intro e
  have hpos : 0 < e := epsSixTwo_pos (by decide) 5 6 zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  have hlt1 : e < 1 := epsSixTwo_lt_one 2 (by decide) 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hpiv := epsSixTwo_pivot_bound (n := 2) (T := 5) (by decide) (by decide)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 2)
    (by linarith : 0 ≤ e / 2) (by linarith : e / 2 ≤ e)
  exact ⟨hpos, hlt1, hpiv⟩

/-! ## 4. `deltaSix`: positivity, §5–§6 threshold consequences, and order->T independence -/

theorem deltaSix_siegel_sanity :
    let B₀ := BoundDatum.constUnit 2 (by norm_num)
    let δ₆ := W7a2.siegelSec5.deltaSix
    0 < δ₆ ∧ δ₆ ≤ 1 / 2 ∧
      (δ₆ / 2 ≤ B₀.deltaFiveOne 2 W7a1.siegelStanding.q W7a1.siegelStanding.T ∧
       Real.rpow (δ₆ / 2) (1 / 2) ≤
         epsSixTwo 2 W7a1.siegelStanding.T 1 B₀.c_viii
           (max B₀.C_x (B₀.derivBoundMax 2 2)) (B₀.C 0) (B₀.derivBoundMax 2 2) ∧
       δ₆ / 2 ≤
         epsSixTwo 2 W7a1.siegelStanding.T (B₀.mScale 2 W7a1.siegelStanding.T) B₀.c_viii
           (max B₀.C_x (B₀.derivBoundMax 2 2)) (B₀.C 0) (B₀.derivBoundMax 2 2)) := by
  intro B₀ δ₆
  have hpos : 0 < δ₆ := W7a2.siegelSec5.deltaSix_pos
  have hhalf : δ₆ ≤ 1 / 2 :=
    deltaSix_le_half 2 W7a1.siegelStanding.q W7a1.siegelStanding.one_le_T B₀
  have hnn : 0 ≤ δ₆ / 2 := by linarith
  have hle : δ₆ / 2 ≤ δ₆ := by linarith
  refine ⟨hpos, hhalf, ?_, ?_, ?_⟩
  · exact hle.trans (deltaSix_le_deltaFiveOne 2 W7a1.siegelStanding.q W7a1.siegelStanding.T B₀)
  · exact deltaSix_rpow_half_le_epsSixTwo_one 2 W7a1.siegelStanding.q W7a1.siegelStanding.T
      B₀ hnn hle
  · exact hle.trans (deltaSix_le_epsSixTwo_mScale 2 W7a1.siegelStanding.q W7a1.siegelStanding.T B₀)

/-- Reference bound datum `constUnit 2` for `deltaSix` sanity checks. -/
noncomputable def sanityB1 : BoundDatum :=
  BoundDatum.constUnit 2 (by norm_num)

/-- Perturbed bound datum agreeing with `sanityB1` for `k ≤ 5` and equal to `100` for `k > 5`. -/
noncomputable def sanityB2 : BoundDatum :=
  { sanityB1 with
    C := fun k => if k ≤ 5 then 2 else 100
    C_pos := fun k => by by_cases hk : k ≤ 5 <;> norm_num [hk] }

/-- Larger bound datum `constUnit 4` dominating `sanityB1`. -/
noncomputable def sanityB3 : BoundDatum :=
  BoundDatum.constUnit 4 (by norm_num)

/-- Modifying `C_k` at orders `k > 5` leaves `deltaSix 2 1 5` unchanged (`deltaSix_congr`), while
increasing all bounds decreases `deltaSix` (`Dominates.deltaSix_ge`). -/
theorem deltaSix_congr_and_dominates_sanity :
    sanityB2.C 6 = 100 ∧
    deltaSix 2 1 5 sanityB1 = deltaSix 2 1 5 sanityB2 ∧
    deltaSix 2 1 5 sanityB3 ≤ deltaSix 2 1 5 sanityB1 := by
  refine ⟨by norm_num [sanityB2], ?_, ?_⟩
  · refine deltaSix_congr 2 1 5 (B₁ := sanityB1) (B₂ := sanityB2) rfl rfl ?_
    intro k hk
    have hk5 : k ≤ 5 := hk
    simp only [sanityB1, sanityB2, BoundDatum.constUnit_C, hk5, ↓reduceIte]
  · have hdom : sanityB1.Dominates sanityB3 :=
      ⟨fun _ => by norm_num [sanityB1, sanityB3],
       le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    exact hdom.deltaSix_ge 2 1 5

end Catlin.Sanity.W7a3

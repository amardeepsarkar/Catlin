import Catlin.C87.W5a.Q
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.BasicWeighted
import Catlin.C87.W5b.DpqChar

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [pde:cor:W5-basic] Unweighted basic estimate `B_𝒱(u) ≤ 8 Q(u, u) + 2 C_0 ‖u‖^2 ≤ C_B E(u)` with `C_B = max(8, 2 C_0)` for `u ∈ 𝒟^{p,q}(V)` when `bΩ` is pseudoconvex in `W`. -/
theorem basicEstimate {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    (hpsc : LeviPseudoconvexOn S chart.W) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      let C_B : ℝ := max 8 (2 * C₀)
      ∀ u ∈ Dpq S chart.V p q,
        BChart S chart u ≤ 8 * Q S u + 2 * C₀ * S.l2NormSq u ∧
        8 * Q S u + 2 * C₀ * S.l2NormSq u ≤ C_B * energyE S u := by
  obtain ⟨C₀, hC₀_nonneg, hbw⟩ := (basicWeighted S chart hst hpsc).2
  refine ⟨C₀, hC₀_nonneg, ?_⟩
  intro C_B u hu
  -- Step 1: `u ∈ 𝒟^{p,q}(V)` satisfies the boundary condition of `basicWeighted` (`pde:lem:Dpq-char`).
  have step1 :
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L u I J z = 0 :=
    ((DpqChar S chart hst (Dpq.smoothOnClosure hu) (Dpq.supportedInClosure hu)).1).mp hu
  -- Step 2: With `φ = 0`, `H_q(0) = 0`, `G_0 = 0`, `B_{𝒱,0} = B_𝒱`, so
  -- `(1 / 2) * B_𝒱(u) ≤ 2 ‖∂̄u‖² + 4 ‖ϑu‖² + C₀ ‖u‖²`.
  have step2 :
      (1 / 2 : ℝ) * BChart S chart u ≤
        2 * S.l2NormSq (dbar S u) + 4 * S.l2NormSq (formalAdjoint S u) + C₀ * S.l2NormSq u := by
    have hbw0 := hbw 0 (CkUpToBoundary.zero 2 S.Ω chart.W) u
      (Dpq.smoothOnClosure hu) (Dpq.supportedInClosure hu) step1
    have hcplx0 : cplx (0 : Cn n → ℝ) = (0 : Cn n → ℂ) := by
      ext z
      simp [cplx]
    have hdzbar0 : ∀ k : Fin n, dzbar k (0 : Cn n → ℂ) = fun _ => 0 :=
      fun k => funext fun y => dzbar_const k 0 y
    have hHq0 : ∀ z : Cn n,
        HqForm (0 : Cn n → ℝ) chart.L u z * Real.exp (-(0 : Cn n → ℝ) z) = 0 := by
      intro z
      have hlevi : ∀ j k : Fin n,
          leviMatrixAt (0 : Cn n → ℝ) (fun m => chart.L m z) z j k = 0 := by
        intro j k
        simp [leviMatrixAt, leviAt, hcplx0, hdzbar0]
      have hHq : HqForm (0 : Cn n → ℝ) chart.L u z = 0 := by
        simp [HqForm, HqInFrame, Hq, HqOfMatrix, hlevi]
      simp [hHq]
    have hG0 : ∀ z : Cn n,
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n,
            vfieldApplyClosure S.Ω (chart.L j) (cplx (0 : Cn n → ℝ)) z *
              formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) *
          Real.exp (-(0 : Cn n → ℝ) z) = 0 := by
      intro z
      have hv0 : ∀ j : Fin n,
          vfieldApplyClosure S.Ω (chart.L j) (cplx (0 : Cn n → ℝ)) z = 0 := by
        intro j
        simp [vfieldApplyClosure, hcplx0, dzClosure_zero S.isOpen_Ω]
      simp [hv0]
    simp only [hHq0, hG0, MeasureTheory.integral_zero, zero_add, mul_zero, add_zero,
      BChartWeighted_zero_weight, Setting.weightedNormSq_zero_weight] at hbw0
    exact hbw0
  have hdbar_nonneg : 0 ≤ S.l2NormSq (dbar S u) := S.l2NormSq_nonneg _
  have h1 : BChart S chart u ≤ 8 * Q S u + 2 * C₀ * S.l2NormSq u := by
    unfold Q
    linarith
  have hQ_nonneg : 0 ≤ Q S u := Q_nonneg S u
  have hu_nonneg : 0 ≤ S.l2NormSq u := S.l2NormSq_nonneg u
  have h8_le : (8 : ℝ) ≤ C_B := le_max_left 8 (2 * C₀)
  have h2C₀_le : 2 * C₀ ≤ C_B := le_max_right 8 (2 * C₀)
  have h2 : 8 * Q S u + 2 * C₀ * S.l2NormSq u ≤ C_B * energyE S u := by
    unfold energyE
    calc
      8 * Q S u + 2 * C₀ * S.l2NormSq u
          ≤ C_B * Q S u + C_B * S.l2NormSq u :=
            add_le_add (mul_le_mul_of_nonneg_right h8_le hQ_nonneg)
              (mul_le_mul_of_nonneg_right h2C₀_le hu_nonneg)
      _ = C_B * (Q S u + S.l2NormSq u) := by ring
  exact ⟨h1, h2⟩

end Catlin.C87

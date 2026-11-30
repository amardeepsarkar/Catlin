import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.FourierSobolev.KN.BoundaryCoords
import Catlin.Standard.FourierSobolev.KN.TangentialBesselOp
import Catlin.Standard.FourierSobolev.KN.CommutatorQ1
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.Standard.Calculus.W9Hilbert
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.FourierSobolev.KN.CommutatorSymbol
import CConvexGromov.Standard.KohnNirenberg.K13H1
import CConvexGromov.Standard.KohnNirenberg.Cover
import Catlin.Standard.Algebra.GramSchmidt
import Catlin.Standard.Calculus.RegularValue
import Catlin.Standard.FourierSobolev.KN.RegEll.Defs
import Catlin.Standard.FourierSobolev.KN.RegEll.Infra
import Catlin.Standard.FourierSobolev.KN.RegEll.Density
import Catlin.Standard.FourierSobolev.KN.RegEll.H1Mem
import Catlin.Standard.FourierSobolev.KN.RegEll.Solution
import Catlin.Standard.FourierSobolev.KN.RegEll.CommSubelliptic
import Catlin.Standard.FourierSobolev.KN.RegEll.CommQ1

/-!
# Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

Global smooth boundary-admissible domain `SmoothDomQ S p q`, Hörmander–Friedrichs density of
`SmoothDomQ S p q` in `DomQ S p q`, `H¹` elliptic regularization `Q₁(W_η, Φ) + η⟨∇W_η, ∇Φ⟩ = ⟨α, Φ⟩`
via Riesz representation on the `H¹` closure of `SmoothDomQ`, strong convergence `W_η → W` in `DomQ`,
and the `H¹`-extended uniform commutator and subelliptic bounds (`pf-p10-kn-regularizeElliptic`).

The proof is split into sub-files under `KN/RegEll/` (`st-p10-kn-regEllSplit`): `Defs`, `Infra`,
`Density` (`smoothDomQ_dense_core`), `H1Mem` (A2), `Solution` (A1), `CommSubelliptic` and `CommQ1`
(the two halves of B). This file only assembles them.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section EllipticRegularization

theorem smoothDomQ_dense_in_domQ {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q) :
    ∀ {ε₀ : ℝ}, 0 < ε₀ → ∃ φ ∈ SmoothDomQ S p q, S.Q1Diag (φ - W) < ε₀ :=
  smoothDomQ_dense_core S hp hq1 hqn hW

/-! ### Elliptic regularization: assembly of `elliptic_reg_approx` -/

/-- Energy bound obtained by testing the regularized equation against the solution itself. -/
private lemma reg_energy_le {n p q : ℕ} {S : C83.W9.Setting n} {α a : PQForm n p q} {η : ℝ}
    (hα : C83.W9.MemL2Form S α) (ha : a ∈ C83.W9.DomQ S p q) (hη : 0 ≤ η)
    (hid : S.Q1 a a + (η : ℂ) * gradL2Inner S a a = S.l2Inner α a) :
    S.Q1Diag a + η * gradL2NormSq S a ≤ S.l2NormSq α := by
  have hre := congrArg Complex.re hid
  rw [Complex.add_re, Complex.re_ofReal_mul, Q1_self_re ha, gradL2Inner_self_re] at hre
  have ha_l2 : C83.W9.MemL2Form S a := (memL2Form_weakDbar_of_domQ ha).1
  have hcs := l2Inner_cauchySchwarz_re hα ha_l2
  have hX_ge : S.l2NormSq a ≤ S.Q1Diag a + η * gradL2NormSq S a := by
    have h1 := l2NormSq_le_Q1Diag S a
    have h2 := gradL2NormSq_nonneg S a
    nlinarith
  set X := S.Q1Diag a + η * gradL2NormSq S a with hX
  have hA0 : 0 ≤ S.l2Norm α := Real.sqrt_nonneg _
  have hA2 : S.l2Norm α ^ 2 = S.l2NormSq α := Real.sq_sqrt (S.l2NormSq_nonneg α)
  have ha_le : S.l2Norm a ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_ge
  have hX0 : 0 ≤ X := le_trans (S.l2NormSq_nonneg a) hX_ge
  have hs2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hXle : X ≤ S.l2Norm α * Real.sqrt X := by
    calc X = (S.l2Inner α a).re := hre
      _ ≤ |(S.l2Inner α a).re| := le_abs_self _
      _ ≤ S.l2Norm α * S.l2Norm a := hcs
      _ ≤ S.l2Norm α * Real.sqrt X := mul_le_mul_of_nonneg_left ha_le hA0
  rcases le_or_gt (Real.sqrt X) (S.l2Norm α) with h | h
  · have := mul_le_mul h h hs0 hA0
    nlinarith
  · nlinarith

/-- Key Céa-type inequality `Q₁(W_η - W) ≤ η ‖∇φ‖² / 2 + Q₁(φ - W)` for any admissible test `φ`. -/
private lemma reg_Q1Diag_sub_le {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {a W φ : PQForm n p q} {η : ℝ} (hη : 0 ≤ η)
    (ha : a ∈ C83.W9.DomQ S p q) (hW : W ∈ C83.W9.DomQ S p q) (hφ : φ ∈ C83.W9.DomQ S p q)
    (hida : S.Q1 a a + (η : ℂ) * gradL2Inner S a a = S.Q1 W a)
    (hidφ : S.Q1 a φ + (η : ℂ) * gradL2Inner S a φ = S.Q1 W φ) :
    S.Q1Diag (a - W) ≤ η * gradL2NormSq S φ / 2 + S.Q1Diag (φ - W) := by
  have he : a - W ∈ C83.W9.DomQ S p q := mem_domQ_sub hq ha hW
  have hφW : φ - W ∈ C83.W9.DomQ S p q := mem_domQ_sub hq hφ hW
  have h1 : S.Q1 (a - W) a = -((η : ℂ) * gradL2Inner S a a) := by
    rw [Q1_sub_left hq ha hW ha, ← hida]; ring
  have h2 : S.Q1 (a - W) φ = -((η : ℂ) * gradL2Inner S a φ) := by
    rw [Q1_sub_left hq ha hW hφ, ← hidφ]; ring
  have h3 : S.Q1 (a - W) (a - W) =
      S.Q1 (a - W) a - S.Q1 (a - W) φ + S.Q1 (a - W) (φ - W) := by
    rw [Q1_sub_right hq he ha hW, Q1_sub_right hq he hφ hW]; ring
  have hdiag : S.Q1Diag (a - W) = -(η * gradL2NormSq S a) + η * (gradL2Inner S a φ).re +
      (S.Q1 (a - W) (φ - W)).re := by
    rw [← Q1_self_re he, h3, h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul,
      gradL2Inner_self_re]
    ring
  have hg := gradL2Inner_re_le S a φ
  have hcs := Q1_cauchySchwarz_re he hφW
  have hE0 := Q1Diag_nonneg S (a - W)
  have hF0 := Q1Diag_nonneg S (φ - W)
  have hsE := Real.sq_sqrt hE0
  have hsF := Real.sq_sqrt hF0
  have hab : (S.Q1 (a - W) (φ - W)).re ≤ S.Q1Diag (a - W) / 2 + S.Q1Diag (φ - W) / 2 := by
    nlinarith [le_abs_self (S.Q1 (a - W) (φ - W)).re,
      sq_nonneg (Real.sqrt (S.Q1Diag (a - W)) - Real.sqrt (S.Q1Diag (φ - W)))]
  have hηg : η * (gradL2Inner S a φ).re ≤
      η * gradL2NormSq S a + η * gradL2NormSq S φ / 4 := by
    have h := mul_le_mul_of_nonneg_left hg hη
    have h' : η * (gradL2NormSq S a + gradL2NormSq S φ / 4) =
        η * gradL2NormSq S a + η * gradL2NormSq S φ / 4 := by ring
    linarith
  linarith

/-- [sub-goal B] `H¹`-extended subelliptic estimate and `Q₁^η` tangential commutator inequality
for the elliptic-regularized solutions, uniformly in `δ > 0` and `η ∈ (0, 1]`; assembled from
`elliptic_reg_subelliptic` (`RegEll/CommSubelliptic.lean`) and `elliptic_reg_q1_commutator`
(`RegEll/CommQ1.lean`). -/
private theorem elliptic_reg_commutator {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub) (hε1 : ε ≤ 1)
    {α : PQForm n p q} (hα : C83.W9.MemL2Form S α) (W_reg : ℝ → PQForm n p q)
    (hW_reg : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      InSmoothH1Closure S p q (W_reg η) ∧
      ∀ φ, InSmoothH1Closure S p q φ →
        S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.l2Inner α φ) :
      (∀ (χ χ₁ : Cn n → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → tsupport χ₁ ⊆ U →
        (∀ z ∈ tsupport χ, χ₁ z = 1) →
        ∀ {r_prev r : ℝ} (m : ℕ), 0 ≤ r_prev → r_prev ≤ r → r ≤ r_prev + ε / 2 →
          r + 2 ≤ (2 * m : ℝ) →
          ∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
            let T := TangentialBesselOp.locFormTanBessel S sys r δ m χ
            C83.W9.tangentialNormSq sys ε (T (W_reg η)) ≤
              ENNReal.ofReal (Csub * S.Q1Diag (T (W_reg η))) ∧
            S.Q1Diag (T (W_reg η)) + η * gradL2NormSq S (T (W_reg η)) ≤
              2 * (S.l2Inner (T α) (T (W_reg η))).re +
                C_comm * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ (W_reg η) +
                  tanRegDbarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  tanRegDbarStarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  η * tanRegGradEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η))) := by
  intro χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ r_prev r m h0 h1 h2 h3
  obtain ⟨C_comm, hC, hCb⟩ := elliptic_reg_q1_commutator S sys hsub hε1 hα W_reg hW_reg
    χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ m h0 h1 h2 h3
  refine ⟨C_comm, hC, fun {η δ} hη0 hη1 hδ => ?_⟩
  exact ⟨elliptic_reg_subelliptic S sys hsub hε1 hα W_reg hW_reg
    χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ m h0 h1 h2 h3 hη0 hη1 hδ, hCb hη0 hη1 hδ⟩

/-- Strong convergence `Q₁(W_η - W) → 0` from the Céa inequality and Friedrichs density. -/
private lemma tendsto_reg_Q1Diag_sub {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {α W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    (W_reg : ℝ → PQForm n p q)
    (hsol : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      InSmoothH1Closure S p q (W_reg η) ∧
      ∀ φ, InSmoothH1Closure S p q φ →
        S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.l2Inner α φ) :
    Filter.Tendsto (fun η => S.Q1Diag (W_reg η - W)) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨φ, hφ, hφW⟩ := smoothDomQ_dense_in_domQ S hp hq1 hqn hW (half_pos hε)
  have hφd : φ ∈ C83.W9.DomQ S p q := smoothDomQ_subset_domQ hp hqn hφ
  have hg0 : 0 ≤ gradL2NormSq S φ := gradL2NormSq_nonneg S φ
  refine ⟨ε / (gradL2NormSq S φ + 1), div_pos hε (by linarith), fun {η} hη hdist => ?_⟩
  obtain ⟨hη0, hη1⟩ := hη
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Q1Diag_nonneg S _)]
  obtain ⟨hcl, hid⟩ := hsol hη0 hη1
  have ha := hcl.1
  have hida : S.Q1 (W_reg η) (W_reg η) + (η : ℂ) * gradL2Inner S (W_reg η) (W_reg η) =
      S.Q1 W (W_reg η) := by
    rw [hid _ hcl, hQ1 _ ha]
  have hidφ : S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.Q1 W φ := by
    rw [hid _ (inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn hφ), hQ1 _ hφd]
  have key := reg_Q1Diag_sub_le hq1 hη0.le ha hW hφd hida hidφ
  have hη_lt : η < ε / (gradL2NormSq S φ + 1) := by rwa [abs_of_pos hη0] at hdist
  have hηg : η * gradL2NormSq S φ < ε := by
    have h1 : η * (gradL2NormSq S φ + 1) < ε := by
      rwa [lt_div_iff₀ (by linarith)] at hη_lt
    nlinarith
  linarith

/-- **Exit theorem (`pf-p10-kn-regularizeElliptic`)**: existence of `H¹` elliptic-regularized
solutions `W_reg η ∈ DomQ S p q` (`0 < η ≤ 1`) solving `Q₁(W_η, Φ) + η⟨∇W_η, ∇Φ⟩ = ⟨α, Φ⟩_g`,
converging strongly to `W` in `DomQ` (`Q₁(W_η - W) → 0` as `η → 0+`), and satisfying the
`H¹`-extended `SubellipticOnOpen` + `Q₁^η` tangential commutator inequality uniformly in
`δ > 0, η ∈ (0, 1]`. -/
theorem elliptic_reg_approx {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ) :
    ∃ W_reg : ℝ → PQForm n p q,
      (∀ {η : ℝ}, 0 < η → η ≤ 1 →
        W_reg η ∈ C83.W9.DomQ S p q ∧
        (∀ I J, W9KohnNirenberg.MemHsOn S.Ω 1 (PQForm.coeff (W_reg η) I J)) ∧
        S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η) ≤ S.l2NormSq α) ∧
      Filter.Tendsto (fun η => S.Q1Diag (W_reg η - W))
        (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0) ∧
      (∀ (χ χ₁ : Cn n → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → tsupport χ₁ ⊆ U →
        (∀ z ∈ tsupport χ, χ₁ z = 1) →
        ∀ {r_prev r : ℝ} (m : ℕ), 0 ≤ r_prev → r_prev ≤ r → r ≤ r_prev + ε / 2 →
          r + 2 ≤ (2 * m : ℝ) →
          ∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
            let T := TangentialBesselOp.locFormTanBessel S sys r δ m χ
            C83.W9.tangentialNormSq sys ε (T (W_reg η)) ≤
              ENNReal.ofReal (Csub * S.Q1Diag (T (W_reg η))) ∧
            S.Q1Diag (T (W_reg η)) + η * gradL2NormSq S (T (W_reg η)) ≤
              2 * (S.l2Inner (T α) (T (W_reg η))).re +
                C_comm * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ (W_reg η) +
                  tanRegDbarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  tanRegDbarStarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  η * tanRegGradEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η))) := by
  have hp : p ≤ n := hsub.1
  have hq1 : 1 ≤ q := hsub.2.1
  have hqn : q ≤ n := hsub.2.2.1
  obtain ⟨W_reg, hW_reg⟩ := exists_elliptic_reg_solution S hp hq1 hqn hα
  have hsol : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      InSmoothH1Closure S p q (W_reg η) ∧
      ∀ φ, InSmoothH1Closure S p q φ →
        S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.l2Inner α φ :=
    hW_reg
  refine ⟨W_reg, fun {η} hη0 hη1 => ?_, tendsto_reg_Q1Diag_sub S hp hq1 hqn hW hQ1 W_reg hsol,
    elliptic_reg_commutator S sys hsub hε1 hα W_reg hsol⟩
  obtain ⟨hcl, hid⟩ := hW_reg hη0 hη1
  exact ⟨hcl.1, memHsOn_one_of_inSmoothH1Closure S hcl, reg_energy_le hα hcl.1 hη0.le (hid _ hcl)⟩

end EllipticRegularization

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Q1Closure
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.GradClosure
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.DbarCommutator
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.DbarStarCommutator

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.CommQ1

Sub-goal B(ii) of `pf-p10-kn-regularizeElliptic` (`pf-p10-kn-re-commQ1`): the `Q₁^η` tangential
commutator inequality for the elliptic-regularized solutions.

## Shared public commutator lemmas

All are stated for a general form `u` in the smooth-`H¹` closure (`InSmoothH1Closure`), with
constants uniform in `δ > 0`; `T = locFormTanBessel S sys r δ m χ`, `T* = tanBesselMetricAdjoint`,
and `commLowerEnergy` is the lower-order energy on the outer cutoff `χ₁` (`χ₁ ≡ 1` on `tsupport χ`).

* (K1)  `locFormTanBessel_inSmoothH1Closure`, `tanBesselMetricAdjoint_inSmoothH1Closure`:
  `T` and `T*` preserve the smooth-`H¹` closure (hence `DomQ`) at fixed `δ > 0`.
* (K2)  `dbar_locFormTanBessel_commutator`: `‖∂̄(T u) - T(∂̄ u)‖² ≤ C · commLowerEnergy u`
  (`[∂̄, T]`, with non-characteristic recovery of the normal derivative).
* (K3)  `dbarStar_locFormTanBessel_commutator`: `‖∂̄*(T u) - T(∂̄* u)‖² ≤ C · commLowerEnergy u`.
* (K4)  `partialDirWeak_locFormTanBessel_commutator`:
  `‖∂_k(T u) - T(∂_k u)‖² ≤ C · (tanRegGradEnergy r_prev χ₁ u + commLowerEnergy u + ‖∇u‖²)`.
* (K5)  `q1_tanBessel_commutator_bound_closure`: `Q₁(T u) ≤ 2 Re Q₁(u, T* T u) + C · lower`
  (extension of `CommutatorQ1.q1_tanBessel_commutator_bound` by density at fixed `δ`).
* (K6)  `grad_tanBessel_commutator_bound_closure`:
  `‖∇ T u‖² ≤ 2 Re ⟨∇u, ∇ T* T u⟩ + C · lower`.

The directional forms `‖∂̄(T u)‖² ≤ (1 + κ) ‖T(∂̄ u)‖² + C_κ · lower` and its converse follow from
(K2)–(K4) by `‖a‖² ≤ (1 + κ) ‖b‖² + (1 + κ⁻¹) ‖a - b‖²`.

## File map

The shared lemmas live in `RegEll/Comm/`, one `sorry`-carrying lemma per file:
`Base` (`commLowerEnergy`, helpers, (K1a); no `sorry`), `K1`, `K1Adjoint` (K1'), `DbarCommutator`
(K2), `DbarStarCommutator` (K3), `GradCommutator` (K4), `Q1Closure` (K5), `GradClosure` (K6).
This file imports all of them and proves the headline `elliptic_reg_q1_commutator` from
(K1), (K1'), (K5), (K6).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section CommQ1

/-- [sub-goal B(ii)] `Q₁^η` tangential commutator inequality for the elliptic-regularized
solutions, uniformly in `δ > 0` and `η ∈ (0, 1]` (second conjunct of the commutator clause of
`elliptic_reg_approx`). Route: `CommutatorQ1.q1_tanBessel_commutator_bound` extended from smooth
forms to the `H¹`-graph closure at fixed `δ`, an analogous gradient commutator bound
`‖∇TW‖² ≤ 2 Re ⟨∇W, ∇T*TW⟩ + C (tanRegGradEnergy + …)`, and the identity
`Q₁(W_η, T*TW_η) + η ⟨∇W_η, ∇T*TW_η⟩ = ⟨Tα, TW_η⟩` from `hW_reg`. -/
theorem elliptic_reg_q1_commutator {n p q : ℕ} (S : C83.W9.Setting n)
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
            S.Q1Diag (T (W_reg η)) + η * gradL2NormSq S (T (W_reg η)) ≤
              2 * (S.l2Inner (T α) (T (W_reg η))).re +
                C_comm * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ (W_reg η) +
                  tanRegDbarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  tanRegDbarStarEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  η * tanRegGradEnergy S sys r_prev δ m χ₁ (W_reg η) +
                  S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η))) := by
  intro χ χ₁ hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq r_prev r m hrp0 hr_lo hr_hi hm
  obtain ⟨hp, hq1, hqn, hε0, -, hU, hU_sub, -⟩ := hsub
  obtain ⟨C5, hC5, h5⟩ := q1_tanBessel_commutator_bound_closure S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  obtain ⟨C6, hC6, h6⟩ := grad_tanBessel_commutator_bound_closure S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C5 + C6, add_pos hC5 hC6, fun {η δ} hη hη1 hδ => ?_⟩
  dsimp only
  obtain ⟨hWcl, hWeq⟩ := hW_reg hη hη1
  set W := W_reg η with hW
  set T := TangentialBesselOp.locFormTanBessel S sys r δ m χ with hT
  set φ := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (T W) with hφ
  have hTW : InSmoothH1Closure S p q (T W) :=
    locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      hWcl
  have hφcl : InSmoothH1Closure S p q φ :=
    tanBesselMetricAdjoint_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ
      m hm hTW
  have hadj : S.l2Inner (T α) (T W) = S.l2Inner α φ :=
    CommutatorQ1.l2Inner_locFormTanBessel_eq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m (by linarith) hα
      (memL2Form_of_inSmoothH1Closure hTW)
  have hre : (S.Q1 W φ).re + η * (gradL2Inner S W φ).re = (S.l2Inner (T α) (T W)).re := by
    rw [hadj, ← hWeq φ hφcl, Complex.add_re, Complex.re_ofReal_mul]
  have e5 := h5 hδ W hWcl
  have e6 := h6 hδ W hWcl
  have e6' := mul_le_mul_of_nonneg_left e6 hη.le
  have hL := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ W
  have hG := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ W
  have hgW := gradL2NormSq_nonneg S W
  have p1 : 0 ≤ C6 * ((1 - η) * commLowerEnergy S sys ε r_prev δ m χ₁ W) :=
    mul_nonneg hC6.le (mul_nonneg (by linarith) hL)
  have p2 : 0 ≤ C5 * (η * tanRegGradEnergy S sys r_prev δ m χ₁ W) :=
    mul_nonneg hC5.le (mul_nonneg hη.le hG)
  have p3 : 0 ≤ C5 * (η * gradL2NormSq S W) :=
    mul_nonneg hC5.le (mul_nonneg hη.le hgW)
  unfold commLowerEnergy at e5 e6' p1
  rw [← hT] at e5 e6'
  rw [← hφ] at e5 e6'
  nlinarith [e5, e6', p1, p2, p3, hre]

end CommQ1

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

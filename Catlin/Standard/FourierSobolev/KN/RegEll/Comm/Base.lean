import Catlin.Standard.FourierSobolev.KN.RegEll.Infra

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base

Shared definitions for the `Q₁^η` commutator inequality (sub-goal B(ii), `pf-p10-kn-re-commQ1`):
the lower-order energy `commLowerEnergy`, its nonnegativity helpers, `memL2Form_of_inSmoothH1Closure`
and (K1a) `locFormTanBessel_mem_smoothDomQ`. No `sorry`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

/-- Lower-order energy on the outer cutoff `χ₁` controlling the tangential commutators of
`T = locFormTanBessel S sys r δ m χ` for `r_prev ≤ r ≤ r_prev + ε / 2`:
`‖Λ^{r_prev + ε}_δ (χ₁ u)‖² + ‖Λ^{r_prev}_δ (χ₁ ∂̄u)‖² + ‖Λ^{r_prev}_δ (χ₁ ∂̄*u)‖² + Q₁(u, u)`. -/
noncomputable def commLowerEnergy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (ε r_prev δ : ℝ) (m : ℕ) (χ₁ : Cn n → ℝ)
    (u : PQForm n p q) : ℝ :=
  tanRegEnergy S sys (r_prev + ε) δ m χ₁ u + tanRegDbarEnergy S sys r_prev δ m χ₁ u +
    tanRegDbarStarEnergy S sys r_prev δ m χ₁ u + S.Q1Diag u

lemma tanRegEnergy_nonneg {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ) (u : PQForm n p q) :
    0 ≤ tanRegEnergy S sys t δ m χ u :=
  ENNReal.toReal_nonneg

lemma tanRegGradEnergy_nonneg {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ) (u : PQForm n p q) :
    0 ≤ tanRegGradEnergy S sys t δ m χ u :=
  Finset.sum_nonneg fun _ _ => tanRegEnergy_nonneg S sys t δ m χ _

lemma commLowerEnergy_nonneg {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (ε r_prev δ : ℝ) (m : ℕ) (χ₁ : Cn n → ℝ)
    (u : PQForm n p q) :
    0 ≤ commLowerEnergy S sys ε r_prev δ m χ₁ u := by
  unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
  have := tanRegEnergy_nonneg S sys (r_prev + ε) δ m χ₁ u
  have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.weakDbar u)
  have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.dbarStar u)
  have := Q1Diag_nonneg S u
  linarith

lemma memL2Form_of_inSmoothH1Closure {n p q : ℕ} {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : InSmoothH1Closure S p q u) : C83.W9.MemL2Form S u := by
  obtain ⟨g, hg⟩ := hu.1.1
  exact hg.1

/-- (K1a) Smooth level of (K1): `T = locFormTanBessel S sys r δ m χ` maps the smooth
boundary-admissible forms `SmoothDomQ` into themselves at fixed `δ > 0`. -/
theorem locFormTanBessel_mem_smoothDomQ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    TangentialBesselOp.locFormTanBessel S sys r δ m χ u ∈ SmoothDomQ S p q := by
  obtain ⟨hsm, hbc⟩ := hu
  have hbcU : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (u z) := fun z hz =>
    (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
      (sys.Uc_sub_Nhd (hU_sub hz.2)) (sys.Uc_sub_Vr (hU_sub hz.2)) _).1 (hbc z hz.1)
  obtain ⟨-, -, hTsm, ⟨K, -, hKsub, hK0⟩, hTbc⟩ :=
    (TangentialBesselOp.tanBesselReg_bounds S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm).2.2
      hδ hsm hq1 hqn hbcU
  refine ⟨hTsm, fun z hz => ?_⟩
  by_cases hzU : z ∈ U
  · exact (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz
      (sys.Uc_sub_Nhd (hU_sub hzU)) (sys.Uc_sub_Vr (hU_sub hzU)) _).2 (hTbc z ⟨hz, hzU⟩)
  · have hzK : z ∉ K := fun h => hzU (hKsub h).1
    rw [hK0 z (frontier_subset_closure hz) hzK]
    exact vanishesNormalIntrinsic_zero S z

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

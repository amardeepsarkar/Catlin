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

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Defs

Public definitions of `KN/RegularizeElliptic.lean` (`SmoothDomQ`, `IsWeakCoordDeriv`,
`partialDirWeak`, `gradL2NormSq`, `tanRegEnergy`, `tanRegDbarEnergy`, `tanRegDbarStarEnergy`,
`tanRegGradEnergy`; bodies byte-identical to main), plus the definitions `gradL2Inner` and
`InSmoothH1Closure` shared by the `RegEll/*` sub-files (`st-p10-kn-regEllSplit`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section WeakGradAndEnergies

/-- Global smooth boundary-admissible domain `{u ∈ C^∞(Ω̄) | VanishesNormalIntrinsic S z (u z) on bΩ}`. -/
def SmoothDomQ {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  {u | C83.W9.SmoothOnClosureW9 S.Ω u ∧
    ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (u z)}

/-- Componentwise distributional coordinate derivative `∂_{x_k} u = g` on `S.Ω` against
`C_c^∞(S.Ω)` test functions along `(cnRealEquiv n).symm (EuclideanSpace.single k 1)`. -/
def IsWeakCoordDeriv {n p q : ℕ} (S : C83.W9.Setting n) (k : Fin (2 * n))
    (u g : PQForm n p q) : Prop :=
  C83.W9.MemL2Form S u ∧ C83.W9.MemL2Form S g ∧
    ∀ (I : MultiIdx n p) (J : MultiIdx n q) (ψ : Cn n → ℂ),
      C87.IsTestFnOn S.Ω ψ →
      ∫ z in S.Ω, PQForm.coeff u I J z *
          fderiv ℝ ψ z ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)) =
        -∫ z in S.Ω, PQForm.coeff g I J z * ψ z

/-- Weak real coordinate derivative `∂_{x_k} u` on `S.Ω` (`0` outside `H¹(S.Ω)`). -/
noncomputable def partialDirWeak {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) (k : Fin (2 * n)) : PQForm n p q :=
  open Classical in
  if h : ∃ g : PQForm n p q, IsWeakCoordDeriv S k u g then h.choose else 0

/-- Squared `L²(Ω, dV_g)` full gradient energy `∑_{k < 2n} ‖∂_{x_k} u‖_g²`. -/
noncomputable def gradL2NormSq {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) : ℝ :=
  ∑ k : Fin (2 * n), S.l2NormSq (partialDirWeak S u k)

/-- Squared tangential regularized Bessel energy `‖Λ_tan^{t, δ, m} (χ ũ)‖_{L²(H_-)}²`. -/
noncomputable def tanRegEnergy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : ℝ :=
  (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
    ‖TangentialBesselOp.tanBesselL2 t δ m
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2).toReal

/-- Squared tangential regularized Bessel energy applied to `S.weakDbar u`. -/
noncomputable def tanRegDbarEnergy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : ℝ :=
  tanRegEnergy S sys t δ m χ (S.weakDbar u)

/-- Squared tangential regularized Bessel energy applied to `S.dbarStar u`. -/
noncomputable def tanRegDbarStarEnergy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : ℝ :=
  tanRegEnergy S sys t δ m χ (S.dbarStar u)

/-- Sum of tangential regularized Bessel energies of weak coordinate derivatives `∂_{x_k} u`. -/
noncomputable def tanRegGradEnergy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : ℝ :=
  ∑ k : Fin (2 * n), tanRegEnergy S sys t δ m χ (partialDirWeak S u k)

end WeakGradAndEnergies

section SharedDefs

/-- Complex `L²(Ω, dV_g)` gradient pairing `∑_{k < 2n} ⟨∂_{x_k} u, ∂_{x_k} v⟩_g`. -/
noncomputable def gradL2Inner {n p q : ℕ} (S : C83.W9.Setting n)
    (u v : PQForm n p q) : ℂ :=
  ∑ k : Fin (2 * n), S.l2Inner (partialDirWeak S u k) (partialDirWeak S v k)

/-- `a` lies in the `H¹`-graph closure of `SmoothDomQ S p q`: `a ∈ DomQ S p q`, every weak
coordinate derivative `∂_{x_k} a` exists in `L²`, and some `φ_k ∈ SmoothDomQ S p q` satisfy
`Q₁(φ_k - a) + ‖∇(φ_k - a)‖² → 0`. -/
def InSmoothH1Closure {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) (a : PQForm n p q) :
    Prop :=
  a ∈ C83.W9.DomQ S p q ∧ (∀ k : Fin (2 * n), ∃ g : PQForm n p q, IsWeakCoordDeriv S k a g) ∧
    ∃ φ : ℕ → PQForm n p q, (∀ k, φ k ∈ SmoothDomQ S p q) ∧
    Filter.Tendsto (fun k => S.Q1Diag (φ k - a) + gradL2NormSq S (φ k - a)) Filter.atTop (𝓝 0)

end SharedDefs

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

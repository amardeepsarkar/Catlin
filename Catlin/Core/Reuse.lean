import Mathlib
-- Foundations
import CConvexGromov.Foundations.Basic
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev
-- Cited (former axioms, now theorems)
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Cited.HormanderExhaustion
import CConvexGromov.Cited.Mkh
import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Cited.Restriction
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.KohnNirenberg
-- Standard
import CConvexGromov.Standard.Gagliardo
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.Taylor2
import CConvexGromov.Standard.Mkh.Flat
import CConvexGromov.Standard.Mkh.PartAMollify
import CConvexGromov.Standard.Mkh.WeakLeibniz
import CConvexGromov.Standard.Mkh.Wirtinger
import CConvexGromov.Standard.Mkh.PartLHessian
import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.Cover
import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Standard.KohnNirenberg.WeakDeriv
import CConvexGromov.Standard.KohnNirenberg.K3Fourier
import CConvexGromov.Standard.KohnNirenberg.K4Fourier
import CConvexGromov.Standard.HormanderExhaustion.RegularLevel
import CConvexGromov.Standard.HormanderExhaustion.Mollify
import CConvexGromov.Standard.HormanderExhaustion.Sublevel
-- Paper: section 8, 9, 17, 18
import CConvexGromov.Paper.S08.Lem_8_1
import CConvexGromov.Paper.S08.Lem_8_2
import CConvexGromov.Paper.S08.Lem_8_3
import CConvexGromov.Paper.S09.Thm_9_1
import CConvexGromov.Paper.S09.Cor_9_2
import CConvexGromov.Paper.S17.Lem_17_2
import CConvexGromov.Paper.S17.Lem_17_5
import CConvexGromov.Paper.S18.Lem_18_8
import CConvexGromov.Paper.S18.Lem_18_9
import CConvexGromov.Paper.S18.Lem_18_10_1
import CConvexGromov.Paper.S18.Thm_18_18
import CConvexGromov.Paper.S18.Thm_18_23
import CConvexGromov.Paper.S18.Lem_18_23_5
import CConvexGromov.Paper.S18.Prop_18_23_6
import CConvexGromov.Paper.S18.Prop_18_23_7
import CConvexGromov.Paper.S18.Lem_18_23_8
import CConvexGromov.Paper.S18.Lem_18_23_9
import CConvexGromov.Paper.S18.Lem_18_23_11
import CConvexGromov.Paper.S18.Lem_18_23_12
import CConvexGromov.Paper.S18.Prop_18_23_13
import CConvexGromov.Paper.S18.Lem_18_23_14
import CConvexGromov.Paper.S18.Lem_18_23_16
import CConvexGromov.Paper.S18.Lem_18_23_19
import CConvexGromov.Paper.S18.Lem_18_23_20
import CConvexGromov.Paper.S18.Prop_18_23_21
import CConvexGromov.Paper.S18.Prop_18_23_22
import CConvexGromov.Paper.S18.Lem_18_23_23
import CConvexGromov.Paper.S18.Lem_18_23_24
import CConvexGromov.Paper.S18.Lem_18_23_25
import CConvexGromov.Paper.S18.Lem_18_23_26
import CConvexGromov.Paper.S18.Lem_18_23_28
import CConvexGromov.Paper.S18.Lem_18_23_32
import CConvexGromov.Paper.S18.Thm_18_23_30
import CConvexGromov.Paper.S18.Prop_18_23_36
import CConvexGromov.Paper.S18.Thm_18_27
import CConvexGromov.Paper.S18.Lem_18_27_6
import CConvexGromov.Paper.S18.Lem_18_27_10
import CConvexGromov.Paper.S18.Lem_18_27_11
import CConvexGromov.Paper.S18.Lem_18_27_12
import CConvexGromov.Paper.S18.Lem_18_27_13
import CConvexGromov.Paper.S18.Lem_18_27_14
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_16
import CConvexGromov.Paper.S18.Lem_18_27_25
import CConvexGromov.Paper.S18.Lem_18_27_28
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_62
import CConvexGromov.Paper.S18.Thm_18_29
import CConvexGromov.Paper.S18.Lem_18_29_5

/-!
# Catlin.Core.Reuse — tripwire for what this project takes from CConvexGromov

Compile-time `#check`s of the `CConvexGromov` base-layer declarations reused by `Catlin`,
grouped by topic. The imports are the individual modules, not the whole library, so that a moved
file breaks this file as well as a renamed declaration. If this file stops compiling, the reuse
report is out of date: fix the report, then this file.

The `example`s apply a key theorem of each topic to variables, to show that the statement can be
instantiated as the report describes (a `#check` alone does not show that).

This file declares nothing. Do not import it from proofs; import the CConvexGromov module named in
the report instead (or go through `Catlin/Core`).
-/

open CConvexGromov
open scoped ContDiff

/-! ## 1. Ambient space, domains, boundaries, defining functions, cut-offs -/

#check @CConvexGromov.Cn
#check @CConvexGromov.IsDomain
#check @CConvexGromov.bdist
#check @CConvexGromov.IsLocalDefiningFunction
#check @CConvexGromov.HasCkBoundary
#check @CConvexGromov.HasSmoothBoundary
#check @CConvexGromov.HasLipschitzBoundary
#check @CConvexGromov.signedDist
#check @CConvexGromov.tubularNbhd
#check @CConvexGromov.realGrad
#check @CConvexGromov.outwardUnitNormal
#check @CConvexGromov.IsLocalDefiningFunction.mem_frontier_iff
#check @CConvexGromov.HasSmoothBoundary.hasCkBoundary
#check @CConvexGromov.Cited.signedDist_contDiff
#check @CConvexGromov.Paper.thm_18_18
#check @CConvexGromov.Paper.prop_18_23_13
#check @CConvexGromov.Standard.Mkh.IsDefiningFunction
#check @CConvexGromov.Standard.Mkh.collar
#check @CConvexGromov.Paper.lem_18_23_12
#check @CConvexGromov.Paper.lem_18_23_14
#check @CConvexGromov.Standard.KohnNirenberg.GraphChart
#check @CConvexGromov.Paper.lem_18_27_10
#check @CConvexGromov.Paper.lem_18_27_6
#check @CConvexGromov.Standard.KohnNirenberg.exists_bump_family
#check @CConvexGromov.Standard.KohnNirenberg.exists_isTestFn_eq_one
#check @CConvexGromov.Paper.k35_urysohn

/-- A bounded open set with smooth boundary has a global smooth defining function. -/
example {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : HasSmoothBoundary U) :
    ∃ ρ : Cn n → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, x ∈ U ↔ ρ x < 0) ∧
      ∀ x ∈ frontier U, fderiv ℝ ρ x ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := Paper.prop_18_23_13 U hU hb hs
  exact ⟨ρ, hρ.smooth, hρ.mem_iff, hρ.fderiv_ne⟩

/-- A real smooth cut-off: `0 ≤ θ ≤ 1`, support in `U`, `θ = 1` on a neighbourhood of `K`. -/
example {n : ℕ} (K U : Set (Cn n)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : Cn n → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      ∀ y ∈ K, θ y = 1 := by
  obtain ⟨θ, hθ, hc, hsU, -, V, -, hKV, h1⟩ := Paper.k35_urysohn hK hU hKU
  exact ⟨θ, hθ, hc, hsU, fun y hy => h1 y (hKV hy)⟩

/-! ## 2. Plurisubharmonic functions, pseudoconvexity, the Levi form -/

#check @CConvexGromov.IsContinuousPSH
#check @CConvexGromov.IsPseudoconvex
#check @CConvexGromov.ddbarTest
#check @CConvexGromov.dFormReal
#check @CConvexGromov.leviFormVec
#check @CConvexGromov.leviFormForm
#check @CConvexGromov.dPhiContract
#check @CConvexGromov.HessGeOn
#check @CConvexGromov.hessGeOn_of_leviFormVec_ge
#check @CConvexGromov.IsContinuousPSH.add
#check @CConvexGromov.IsContinuousPSH.const_mul_of_nonneg
#check @CConvexGromov.IsContinuousPSH.max
#check @CConvexGromov.IsContinuousPSH.convex_mono_comp
#check @CConvexGromov.isContinuousPSH_norm_sq
#check @CConvexGromov.IsPseudoconvex.inter
#check @CConvexGromov.ball_isPseudoconvex
#check @CConvexGromov.Standard.Mkh.leviFormVec_eq_hessian
#check @CConvexGromov.Paper.lem_18_23_19
#check @CConvexGromov.Paper.lem_18_23_20
#check @CConvexGromov.Paper.prop_18_23_21
#check @CConvexGromov.Paper.prop_18_23_22
#check @CConvexGromov.Paper.lem_18_23_16
#check @CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion
#check @CConvexGromov.Paper.thm_18_29
#check @CConvexGromov.Paper.lem_18_29_5
#check @CConvexGromov.Standard.HormanderExhaustion.exists_smooth_pseudoconvex_sublevel

/-- Pseudoconvex (exhaustion sense) + bounded + smooth boundary ⇒ the Levi form of a global
defining function is `≥ 0` on complex tangent vectors (one direction of
`found:levi-pseudoconvex-domain`(b), for a *global* defining function). -/
example {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : HasSmoothBoundary U) (hpc : IsPseudoconvex U) :
    ∃ ρ : Cn n → ℝ, Standard.Mkh.IsDefiningFunction U ρ ∧
      ∀ p ∈ frontier U, ∀ t : Cn n, dFormReal ρ p t = 0 → 0 ≤ leviFormVec ρ p t := by
  obtain ⟨ρ, hρ⟩ := Paper.prop_18_23_13 U hU hb hs
  exact ⟨ρ, hρ, fun p hp t ht => Paper.prop_18_23_21 U hpc ρ hρ p hp t ht⟩

/-! ## 3. The L² ∂̄-complex for (0,q)-forms -/

#check @CConvexGromov.L2Fn
#check @CConvexGromov.MultiIdx
#check @CConvexGromov.L2Form
#check @CConvexGromov.SupportedIn
#check @CConvexGromov.IsTestFn
#check @CConvexGromov.IsDbar
#check @CConvexGromov.IsDbarStar
#check @CConvexGromov.InV
#check @CConvexGromov.Qform
#check @CConvexGromov.IsDbarClosed
#check @CConvexGromov.classicalDbarCoeff
#check @CConvexGromov.isDbar_of_contDiffOn
#check @CConvexGromov.isDbar_testForm
#check @CConvexGromov.IsDbar.unique
#check @CConvexGromov.IsDbarStar.unique
#check @CConvexGromov.IsDbar.comp_zero
#check @CConvexGromov.IsDbar.restrict
#check @CConvexGromov.IsDbarStar.zeroExt
#check @CConvexGromov.eq_zero_of_inner_testFormToL2_eq_zero
#check @CConvexGromov.Qform_eq
#check @CConvexGromov.ClosedDenseOp
#check @CConvexGromov.HilbertComplex
#check @CConvexGromov.dbarHilbertComplex
#check @CConvexGromov.mem_dbar_adjoint_iff
#check @CConvexGromov.HilbertComplex.exists_preimage_of_coercive
#check @CConvexGromov.dbarNeumannOp
#check @CConvexGromov.canonicalSolOp
#check @CConvexGromov.IsDbarNeumannSol
#check @CConvexGromov.dbarPartial
#check @CConvexGromov.dPartial
#check @CConvexGromov.integral_dbarPartial_mul_eq_neg
#check @CConvexGromov.integral_dPartial_mul_eq_neg
#check @CConvexGromov.dbarPartial_comm
#check @CConvexGromov.dPartial_dbarPartial_comm
#check @CConvexGromov.Standard.Mkh.dbarPartial_mul
#check @CConvexGromov.Standard.Mkh.integral_dPartial_eq_zero
#check @CConvexGromov.Standard.Mkh.weak_leibniz
#check @CConvexGromov.Standard.Mkh.IsWeakTheta
-- Hörmander's L² theorem (bounded pseudoconvex, no weight)
#check @CConvexGromov.Paper.lem_8_1
#check @CConvexGromov.Paper.lem_8_1_sol
#check @CConvexGromov.Paper.lem_8_1_coercive
#check @CConvexGromov.Paper.lem_8_1_operators
#check @CConvexGromov.Paper.lem_8_2
#check @CConvexGromov.Paper.lem_8_3
-- Morrey–Kohn–Hörmander and its ingredients
#check @CConvexGromov.Cited.morreyKohnHormander
#check @CConvexGromov.Paper.thm_18_23
#check @CConvexGromov.Paper.prop_18_23_6
#check @CConvexGromov.Paper.prop_18_23_7
#check @CConvexGromov.Paper.lem_18_23_5
#check @CConvexGromov.Paper.lem_18_23_9
#check @CConvexGromov.Paper.lem_18_23_11
#check @CConvexGromov.Paper.prop_18_23_36
-- weighted estimates
#check @CConvexGromov.Paper.thm_9_1
#check @CConvexGromov.Paper.cor_9_2

/-- Hörmander's L² theorem as CConvexGromov states it: on a pseudoconvex `D ⊆ B(0,R)`, every
∂̄-closed `(0,q+1)`-form `g` (`q < n`) is `∂̄a` with `‖a‖ ≤ C_R ‖g‖`. -/
example {n q : ℕ} (R : ℝ) (D : Set (Cn n)) (hR : D ⊆ Metric.ball 0 R)
    (hpc : IsPseudoconvex D) (hq : q < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : L2Form n (q + 1), IsDbarClosed D g →
      ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g ∧ ‖a‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, h⟩ := Paper.lem_8_1 n R
  exact ⟨C, hC, (h D hR hpc q hq).1⟩

/-- The basic estimate `‖u‖² ≤ C_R Q_D(u)` on `Dom ∂̄ ∩ Dom ∂̄*`. -/
example {n q : ℕ} (R : ℝ) (D : Set (Cn n)) (hR : D ⊆ Metric.ball 0 R)
    (hpc : IsPseudoconvex D) (hq : q < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ C * Qform D u := by
  obtain ⟨C, hC, h⟩ := Paper.lem_8_1_coercive n R
  exact ⟨C, hC, h D hR hpc q hq⟩

/-- Morrey–Kohn–Hörmander with an arbitrary global `C²` weight, instantiated on variables. -/
example {n q : ℕ} (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hpc : IsPseudoconvex U)
    (hs : HasSmoothBoundary U) (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (u : L2Form n (q + 1))
    (du : L2Form n (q + 1 + 1)) (dsu : L2Form n q) (hu : InV U u) (hdu : IsDbar U u du)
    (hdsu : IsDbarStar U u dsu) :
    (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) :=
  Cited.morreyKohnHormander U hb hpc hs φ hφ u du dsu hu hdu hdsu

/-- `Q_D(u) = ‖∂̄u‖² + ‖∂̄*u‖²` once both are known. -/
example {n q : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (u : L2Form n (q + 1))
    (f : L2Form n (q + 1 + 1)) (g : L2Form n q) (hf : IsDbar D u f) (hg : IsDbarStar D u g) :
    Qform D u = ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
  Qform_eq hD hf hg

/-! ## 4. Sobolev norms, Gagliardo, restriction, Fourier -/

#check @CConvexGromov.sobolevNormSqFn
#check @CConvexGromov.sobolevNormSq
#check @CConvexGromov.restrSobolevNormSq
#check @CConvexGromov.gagliardoSeminormSqFn
#check @CConvexGromov.restrSobolevNormSq_le_sobolevNormSq
#check @CConvexGromov.norm_sq_le_sobolevNormSq
#check @CConvexGromov.Cited.gagliardo_equiv_core
#check @CConvexGromov.Standard.gagliardo_equiv_core
#check @CConvexGromov.gagliardo_equiv_of_core
#check @CConvexGromov.Cited.restriction_zeroExtension
#check @CConvexGromov.Paper.lem_17_2
#check @CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv
#check @CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv.fourier_ae_eq
#check @CConvexGromov.Standard.KohnNirenberg.fourier_ae_eq_of_dbar
#check @CConvexGromov.Standard.KohnNirenberg.k3_fourier_testFnToL2_ae
#check @CConvexGromov.Standard.KohnNirenberg.mulFn

/-- Gagliardo: for `0 < s < 1` the norm `‖f‖² + [f]_s²` is equivalent to the Fourier `H^s` norm
on `L²(ℂⁿ) = L²(ℝ²ⁿ)`. -/
example {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : L2Fn n,
      ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f ≤
          ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ∧
        ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ≤
          ENNReal.ofReal c₂ * sobolevNormSqFn s 0 f := by
  obtain ⟨-, c₁, c₂, -, h1, h2, -, h⟩ :=
    gagliardo_equiv_of_core s hs (Cited.gagliardo_equiv_core hn s hs)
  exact ⟨c₁, c₂, h1, h2, h⟩

/-! ## 5. Tangential (flat, fixed normal `e`) Sobolev machinery, `0 ≤ s ≤ 1` -/

#check @CConvexGromov.Standard.KohnNirenberg.tanPart
#check @CConvexGromov.Standard.KohnNirenberg.tanWeight
#check @CConvexGromov.Standard.KohnNirenberg.tanNormSq
#check @CConvexGromov.Standard.KohnNirenberg.fourierMult
#check @CConvexGromov.Standard.KohnNirenberg.tanSymbol
#check @CConvexGromov.Standard.KohnNirenberg.tanBessel
#check @CConvexGromov.Standard.KohnNirenberg.tanBesselSchwartz
#check @CConvexGromov.Standard.KohnNirenberg.tanCommutator
#check @CConvexGromov.Standard.KohnNirenberg.ShearData
#check @CConvexGromov.Paper.lem_18_27_11
#check @CConvexGromov.Paper.lem_18_27_12
#check @CConvexGromov.Paper.lem_18_27_13
#check @CConvexGromov.Paper.lem_18_27_14
#check @CConvexGromov.Paper.lem_18_27_15
#check @CConvexGromov.Paper.lem_18_27_16
#check @CConvexGromov.Paper.lem_18_27_25
#check @CConvexGromov.Paper.lem_18_27_28

/-- The tangential norm is dominated by the full `H^s` norm, for every `s ≥ 0`. -/
example {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (s : ℝ) (hs : 0 ≤ s) (w : L2Fn n) :
    Standard.KohnNirenberg.tanNormSq e s w ≤ sobolevNormSqFn s 0 w :=
  (Paper.lem_18_27_14 he).1 s hs w

/-! ## 6. Real-variable analysis in a finite-dimensional inner product space:
weak derivatives, mollifiers, tangential mollifier, half-space results -/

#check @CConvexGromov.Standard.Mkh.HasWeakDeriv
#check @CConvexGromov.Standard.Mkh.mollify
#check @CConvexGromov.Paper.lem_18_23_8
#check @CConvexGromov.Paper.lem_18_23_23
#check @CConvexGromov.Paper.lem_18_23_24
#check @CConvexGromov.Paper.lem_18_23_25
#check @CConvexGromov.Paper.lem_18_23_26
#check @CConvexGromov.Paper.lem_18_23_28
#check @CConvexGromov.Paper.thm_18_23_30
#check @CConvexGromov.Standard.Mkh.mollify_form_dbar
#check @CConvexGromov.Standard.Mkh.tendsto_mollify
#check @CConvexGromov.Standard.HormanderExhaustion.mollify
#check @CConvexGromov.Standard.HormanderExhaustion.contDiff_mollify

/-- Mollification of an `L²` function converges in `L²` as the bump shrinks. -/
example {n : ℕ} (h : Cn n → ℂ) (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume)
    (φs : ℕ → ContDiffBump (0 : Cn n)) (hφ : Filter.Tendsto (fun m => (φs m).rOut)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => MeasureTheory.eLpNorm
      (fun x => Standard.Mkh.mollify (φs m) h x - h x) 2 MeasureTheory.volume)
      Filter.atTop (nhds 0) :=
  Standard.Mkh.tendsto_mollify hh φs hφ

/-! ## 7. Finite type (1-type only), vanishing orders -/

#check @CConvexGromov.realVanishingOrder
#check @CConvexGromov.IsHolCurveGerm
#check @CConvexGromov.oneType
#check @CConvexGromov.planeTypeWith
#check @CConvexGromov.maxLineType
#check @CConvexGromov.Cited.definingFunction_order_independent
#check @CConvexGromov.Paper.lem_18_9
#check @CConvexGromov.Paper.lem_18_8

/-! ## 8. Small tools: Taylor, parameter integrals, regular values -/

#check @CConvexGromov.Standard.Mkh.taylor2_peano
#check @CConvexGromov.Paper.lem_18_10_1
#check @CConvexGromov.Standard.HormanderExhaustion.exists_small_regular_value
#check @CConvexGromov.Standard.HormanderExhaustion.exists_regular_level

/-! ## 9. Too special for direct use (section 2 of the report), checked for reference -/

#check @CConvexGromov.SubellipticEstimate
#check @CConvexGromov.Cited.kohnNirenberg
#check @CConvexGromov.Paper.thm_18_27
#check @CConvexGromov.Paper.lem_18_27_62
#check @CConvexGromov.Paper.lem_17_5

/-! ## 10. Further reused `CConvexGromov` declarations -/

#check @CConvexGromov.circleAverage_norm_sq
#check @CConvexGromov.isHarmonicOn_of_contDiff
#check @CConvexGromov.integral_fderiv_eq_zero
#check @CConvexGromov.Paper.lem_18_23_32
#check @CConvexGromov.Standard.Mkh.WeakDbar

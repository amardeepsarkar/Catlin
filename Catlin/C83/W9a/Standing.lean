import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.NormalizedFamily
import Catlin.C83.W9a.BidegreeParameter

/-!
# Catlin.C83.W9a.Standing

Standing coordinate normalization at `z₀ = 0`, explicit defining-function and chart constants
`(c_*, M_r, C_r, R_0, L_Ψ, c_Ψ)`, standard boundary-flattening chart `stdPsi` and Gram–Schmidt
coframe `stdCoframe`, compact chart-data suprema over `Ψ(closedBall 0 (R_0 / 2))`, volume-density
bounds `κ_±`, and bundled standing hypothesis `Catlin.C83.W9.standing` (Convention 19.23, blueprint
`c83:aux:W9-standing`, building on Lemma 19.22 `c83:aux:W9-normal-coords`).

## Main declarations

* `partialRe j f z` (`∂f/∂x_j(z)`), `partialIm j f z` (`∂f/∂y_j(z)`), and
  `IsNormalizedCoords S cStar` (`\eqref{c83:eq:W9-normalization}` at `z₀ = 0`).
* Total defining-function and chart constants `constMr`, `constCr`, `constR0`, `constLPsi`,
  `constCPsi` (`c83:aux:W9-normal-coords` (b), (d)), with unconditional positivity and size bounds.
* Standard chart map `stdTangentialCLM` / `stdPsi` (`Ψ(z) = (x'(z), r(z))` with
  `x' = (x_1, y_1, …, x_{n-1}, y_{n-1}, y_n)`) and structural Gram–Schmidt coframe `stdCoframe`
  on `(∂r, dz_1, …, dz_{n-1})` (`c83:aux:W9-normal-coords` (c)), with proved `∂_{x_n} Ψ = (0, ∂_{x_n} r)`
  and `stdCoframe S S.normalIdx z = |∂r(z)|_g⁻¹ • ∂r(z)`.
* Compact chart-data domain `chartCompactBall`, supremum helper `chartSupNorm`, canonical density
  extrema `defaultKappaMinus` / `defaultKappaPlus` (`0 < defaultKappaMinus ≤ tildeKappa ≤ defaultKappaPlus`
  proved by compactness), and `L²` norm equivalence predicate `HasChartL2Bounds`
  (`\eqref{c83:eq:W9-L2-equiv}`).
* Primary blueprint node `Catlin.C83.W9.standing n p q` (`[c83:aux:W9-standing]`, with alias
  `Standing`), bundling all standing assumptions and constants of Convention 19.23 without calling
  `c83:aux:W9-normal-coords` inside any definition body.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Real coordinate partials and normalization at `z₀ = 0` (`\eqref{c83:eq:W9-normalization}`) -/

section Normalization

variable {n : ℕ}

/-- Real partial derivative `(∂f/∂x_j)(z) = Df(z)(e_j)` along `Re z_j`. -/
noncomputable def partialRe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) (f : Cn n → F) (z : Cn n) : F :=
  fderiv ℝ f z (Cn.e j)

/-- Real partial derivative `(∂f/∂y_j)(z) = Df(z)(i e_j)` along `Im z_j`. -/
noncomputable def partialIm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) (f : Cn n → F) (z : Cn n) : F :=
  fderiv ℝ f z (Complex.I • Cn.e j)

/-- Relation `∂r/∂z_j(z) = (1/2)((∂r/∂x_j)(z) - i (∂r/∂y_j)(z))` for real differentiable `r`. -/
theorem dz_cplx_eq_partialRe_partialIm {r : Cn n → ℝ} {z : Cn n}
    (hr : DifferentiableAt ℝ r z) (j : Fin n) :
    dz j (cplx r) z =
      (1 / 2 : ℂ) * (((partialRe j r z : ℝ) : ℂ) - Complex.I * ((partialIm j r z : ℝ) : ℂ)) := by
  have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hr
  rw [Complex.ofRealCLM.fderiv] at hcomp
  have hev : ∀ v : Cn n, fderiv ℝ (cplx r) z v = (fderiv ℝ r z v : ℂ) :=
    fun v => congrArg (fun T : Cn n →L[ℝ] ℂ => T v) hcomp
  simp only [dz, dzDir, partialRe, partialIm, hev]

/-- Coordinate normalization `\eqref{c83:eq:W9-normalization}` at `z₀ = 0`
(`c83:aux:W9-normal-coords` (a), `c83:aux:W9-standing`):
`S.z₀ = 0`, `∂r/∂z_j(0) = 0` for `j ≠ S.normalIdx`, `∂r/∂y_n(0) = 0`, and
`cStar = ∂r/∂x_n(0) > 0`. -/
structure IsNormalizedCoords (S : Setting n) (cStar : ℝ) : Prop where
  z₀_eq_zero : S.z₀ = 0
  cStar_pos : 0 < cStar
  dz_tangential_zero : ∀ j : Fin n, j ≠ S.normalIdx → dz j (cplx S.r) 0 = 0
  partialIm_normal_zero : partialIm S.normalIdx S.r 0 = 0
  partialRe_normal_eq : partialRe S.normalIdx S.r 0 = cStar

namespace IsNormalizedCoords

variable {S : Setting n} {cStar : ℝ}

theorem zero_mem_frontier (h : IsNormalizedCoords S cStar) : (0 : Cn n) ∈ frontier S.Ω :=
  h.z₀_eq_zero ▸ S.hz₀

theorem zero_mem_Vr (h : IsNormalizedCoords S cStar) : (0 : Cn n) ∈ S.Vr :=
  h.z₀_eq_zero ▸ S.z₀_mem_Vr

theorem r_zero (h : IsNormalizedCoords S cStar) : S.r 0 = 0 :=
  h.z₀_eq_zero ▸ S.r_z₀

theorem differentiableAt_r_zero (h : IsNormalizedCoords S cStar) :
    DifferentiableAt ℝ S.r 0 :=
  (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
    (S.isDefining_r.isOpen.mem_nhds h.zero_mem_Vr)

theorem dz_normal_zero (h : IsNormalizedCoords S cStar) :
    dz S.normalIdx (cplx S.r) 0 = ((cStar / 2 : ℝ) : ℂ) := by
  rw [dz_cplx_eq_partialRe_partialIm h.differentiableAt_r_zero, h.partialRe_normal_eq,
    h.partialIm_normal_zero]
  push_cast
  ring

theorem norm_dz_normal_zero (h : IsNormalizedCoords S cStar) :
    ‖dz S.normalIdx (cplx S.r) 0‖ = cStar / 2 := by
  rw [h.dz_normal_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h.cStar_pos)]

end IsNormalizedCoords

end Normalization

/-! ## 2. Explicit defining-function and chart constants (`c83:aux:W9-normal-coords` (b), (d)) -/

section Constants

variable {n : ℕ}

/-- `M_r = 1 + sup_{closedBall 0 R'} ‖D²r‖` (`c83:aux:W9-normal-coords` (b)). -/
noncomputable def constMr (r : Cn n → ℝ) (R' : ℝ) : ℝ :=
  1 + sSup ((fun z => ‖iteratedFDeriv ℝ 2 r z‖) '' Metric.closedBall (0 : Cn n) R')

/-- `C_r = 1 + sup_{closedBall 0 R'} ‖Dr‖` (`c83:aux:W9-normal-coords` (b)). -/
noncomputable def constCr (r : Cn n → ℝ) (R' : ℝ) : ℝ :=
  1 + sSup ((fun z => ‖fderiv ℝ r z‖) '' Metric.closedBall (0 : Cn n) R')

/-- `R_0 = min(R', c_* / (4 M_r))` (`c83:aux:W9-normal-coords` (b)). -/
noncomputable def constR0 (R' cStar Mr : ℝ) : ℝ :=
  min R' (cStar / (4 * Mr))

/-- `L_Ψ = 1 + C_r` (`c83:aux:W9-normal-coords` (d), `c83:aux:W9-standing`). -/
def constLPsi (Cr : ℝ) : ℝ :=
  1 + Cr

/-- `c_Ψ = c_* / (8 C_r)` (`c83:aux:W9-normal-coords` (d), `c83:aux:W9-standing`). -/
noncomputable def constCPsi (cStar Cr : ℝ) : ℝ :=
  cStar / (8 * Cr)

theorem one_le_constMr (r : Cn n → ℝ) (R' : ℝ) : 1 ≤ constMr r R' := by
  unfold constMr
  have hnn : 0 ≤ sSup ((fun z => ‖iteratedFDeriv ℝ 2 r z‖) '' Metric.closedBall (0 : Cn n) R') := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg _
  linarith

theorem constMr_pos (r : Cn n → ℝ) (R' : ℝ) : 0 < constMr r R' :=
  lt_of_lt_of_le zero_lt_one (one_le_constMr r R')

theorem one_le_constCr (r : Cn n → ℝ) (R' : ℝ) : 1 ≤ constCr r R' := by
  unfold constCr
  have hnn : 0 ≤ sSup ((fun z => ‖fderiv ℝ r z‖) '' Metric.closedBall (0 : Cn n) R') := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg _
  linarith

theorem constCr_pos (r : Cn n → ℝ) (R' : ℝ) : 0 < constCr r R' :=
  lt_of_lt_of_le zero_lt_one (one_le_constCr r R')

theorem constR0_pos {R' cStar Mr : ℝ} (hR' : 0 < R') (hc : 0 < cStar) (hM : 0 < Mr) :
    0 < constR0 R' cStar Mr :=
  lt_min hR' (by positivity)

theorem constR0_le_left (R' cStar Mr : ℝ) : constR0 R' cStar Mr ≤ R' :=
  min_le_left _ _

theorem constR0_le_right (R' cStar Mr : ℝ) : constR0 R' cStar Mr ≤ cStar / (4 * Mr) :=
  min_le_right _ _

theorem mul_constR0_le_quarter {R' cStar Mr : ℝ} (hMr : 0 < Mr) :
    Mr * constR0 R' cStar Mr ≤ cStar / 4 := by
  calc Mr * constR0 R' cStar Mr
      ≤ Mr * (cStar / (4 * Mr)) := mul_le_mul_of_nonneg_left (constR0_le_right R' cStar Mr) hMr.le
    _ = cStar / 4 := by field_simp [hMr.ne']

theorem constLPsi_pos {Cr : ℝ} (hCr : 0 ≤ Cr) : 0 < constLPsi Cr := by
  unfold constLPsi
  linarith

theorem constCPsi_pos {cStar Cr : ℝ} (hc : 0 < cStar) (hCr : 0 < Cr) :
    0 < constCPsi cStar Cr := by
  unfold constCPsi
  positivity

end Constants

/-! ## 3. Standard map `stdPsi` and Gram–Schmidt coframe `stdCoframe` (`c83:aux:W9-normal-coords` (c)) -/

section StandardChartAndCoframe

variable {n : ℕ}

/-- `k`-th tangential coordinate functional of `x'(z) = (x_1, y_1, …, x_{n-1}, y_{n-1}, y_n)`
(`c83:aux:W9-normal-coords` (c)). -/
noncomputable def stdTangentialCoordCLM (n : ℕ) (k : Fin (2 * n - 1)) : Cn n →L[ℝ] ℝ :=
  if h : k.val < 2 * (n - 1) then
    let j : Fin n := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then
      Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)
    else
      Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)
  else
    let jn : Fin n := ⟨n - 1, by have := k.isLt; omega⟩
    Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) jn).restrictScalars ℝ)

/-- Underlying `ℝ`-linear map of `stdTangentialCLM`. -/
noncomputable def stdTangentialLM (n : ℕ) : Cn n →ₗ[ℝ] C87.TangentialSpace (2 * n - 1) where
  toFun z := WithLp.toLp 2 fun k : Fin (2 * n - 1) => stdTangentialCoordCLM n k z
  map_add' z₁ z₂ := by
    apply PiLp.ext
    intro k
    exact (stdTangentialCoordCLM n k).map_add z₁ z₂
  map_smul' c z := by
    apply PiLp.ext
    intro k
    exact (stdTangentialCoordCLM n k).map_smul c z

/-- Continuous `ℝ`-linear map `z ↦ x'(z) = (x_1, y_1, …, x_{n-1}, y_{n-1}, y_n) ∈ ℝ^{2n-1}`
(`c83:aux:W9-normal-coords` (c)). -/
noncomputable def stdTangentialCLM (n : ℕ) : Cn n →L[ℝ] C87.TangentialSpace (2 * n - 1) :=
  (stdTangentialLM n).toContinuousLinearMap

/-- Standard boundary-flattening map `Ψ(z) = (x'(z), r(z)) : ℂⁿ → ℝ^{2n-1} × ℝ`
(`c83:aux:W9-normal-coords` (c)). -/
noncomputable def stdPsi (r : Cn n → ℝ) (z : Cn n) : C87.ChartSpace n :=
  (stdTangentialCLM n z, r z)

@[simp] theorem fst_stdPsi (r : Cn n → ℝ) (z : Cn n) :
    (stdPsi r z).1 = stdTangentialCLM n z := rfl

@[simp] theorem snd_stdPsi (r : Cn n → ℝ) (z : Cn n) :
    (stdPsi r z).2 = r z := rfl

theorem contDiffOn_stdPsi {r : Cn n → ℝ} {U : Set (Cn n)} (hr : ContDiffOn ℝ ∞ r U) :
    ContDiffOn ℝ ∞ (stdPsi r) U :=
  (stdTangentialCLM n).contDiff.contDiffOn.prodMk hr

/-- `x'(z)` is independent of `x_n = Re z_n` (`c83:aux:W9-normal-coords` (d)). -/
theorem stdTangentialCLM_normal_real (hn : 1 ≤ n) :
    stdTangentialCLM n (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = 0 := by
  apply PiLp.ext
  intro k
  change stdTangentialCoordCLM n k (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = 0
  unfold stdTangentialCoordCLM
  split_ifs with hk
  · have hne : (⟨k.val / 2, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    simp [Cn.e, hne]
  · have hne : (⟨k.val / 2, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    simp [Cn.e, hne]
  · simp [Cn.e]

/-- `∂_{x_n} Ψ(z) = (0, ∂_{x_n} r(z))` (`∂_{x_n} = (∂_{x_n} r) ∂_t`, `c83:aux:W9-normal-coords` (d)). -/
theorem fderiv_stdPsi_normal_real (hn : 1 ≤ n) {r : Cn n → ℝ} {z : Cn n}
    (hr : DifferentiableAt ℝ r z) :
    fderiv ℝ (stdPsi r) z (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
      (0, partialRe ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ r z) := by
  have hd : HasFDerivAt (stdPsi r) ((stdTangentialCLM n).prod (fderiv ℝ r z)) z :=
    ((stdTangentialCLM n).hasFDerivAt (x := z)).prodMk hr.hasFDerivAt
  rw [hd.fderiv]
  simp [ContinuousLinearMap.prod_apply, stdTangentialCLM_normal_real hn, partialRe]

/-- Total structural Gram–Schmidt recursion on `(1,0)`-covectors with respect to `covectorInnerAt G`. -/
noncomputable def gramSchmidtAux (G : Matrix (Fin n) (Fin n) ℂ) (v : ℕ → Cn n) :
    (k : ℕ) → Fin k → Cn n
  | 0 => Fin.elim0
  | k + 1 =>
    let prev := gramSchmidtAux G v k
    let u : Cn n := v k - ∑ j : Fin k, covectorInnerAt G (v k) (prev j) • prev j
    let w : Cn n := ((covectorNormAt G u)⁻¹ : ℂ) • u
    Fin.snoc prev w

theorem gramSchmidtAux_zero (G : Matrix (Fin n) (Fin n) ℂ) (v : ℕ → Cn n) :
    ∀ {k : ℕ} (hk : 1 ≤ k),
      gramSchmidtAux G v k ⟨0, hk⟩ = ((covectorNormAt G (v 0))⁻¹ : ℂ) • v 0
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simp [gramSchmidtAux, Fin.snoc]
  | k + 2, _ => by
    have hk' : 1 ≤ k + 1 := Nat.succ_pos k
    have hcast : (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)) = Fin.castSucc ⟨0, hk'⟩ := rfl
    rw [gramSchmidtAux, hcast, Fin.snoc_castSucc]
    exact gramSchmidtAux_zero G v hk'

/-- Raw covector list `(∂r(z), dz_1, …, dz_{n-1})` (`c83:aux:W9-normal-coords` (c)). -/
noncomputable def stdRawCovectors (S : Setting n) (z : Cn n) : ℕ → Cn n
  | 0 => delR S z
  | m + 1 => if hm : m < n then Cn.e ⟨m, hm⟩ else 0

/-- Standard Gram–Schmidt `(1,0)`-coframe `(ω_1, …, ω_{n-1}, ω_n)` obtained by applying
Gram–Schmidt (for `g`) to `(∂r, dz_1, …, dz_{n-1})` in that order and placing `ω_n = ∂r / |∂r|_g`
in slot `S.normalIdx` (`c83:aux:W9-normal-coords` (c)). -/
noncomputable def stdCoframe (S : Setting n) (a : Fin n) (z : Cn n) : Cn n :=
  let gs := gramSchmidtAux (S.G z) (stdRawCovectors S z) n
  if h : a.val < n - 1 then
    gs ⟨a.val + 1, by omega⟩
  else
    gs ⟨0, S.hn⟩

@[simp] theorem stdCoframe_normalIdx (S : Setting n) (z : Cn n) :
    stdCoframe S S.normalIdx z = ((delRNorm S z)⁻¹ : ℂ) • delR S z := by
  simp [stdCoframe, gramSchmidtAux_zero (S.G z) (stdRawCovectors S z) S.hn, stdRawCovectors,
    delRNorm]

end StandardChartAndCoframe

/-! ## 4. Compact chart-data bounds, `L²` equivalence, and `standing` (`c83:aux:W9-standing`) -/

section StandingBundle

variable {n : ℕ}

/-- Compact chart-data ball `Ψ(closedBall 0 (R0 / 2))` (`c83:aux:W9-standing`). -/
def chartCompactBall {S : Setting n} (sys : AdmissibleSystem S) (R0 : ℝ) :
    Set (C87.ChartSpace n) :=
  sys.Ψ '' Metric.closedBall (0 : Cn n) (R0 / 2)

/-- Supremum `sup_{y ∈ Ψ(closedBall 0 (R0 / 2))} ‖f y‖` for chart data (`c83:aux:W9-standing`). -/
noncomputable def chartSupNorm {F : Type*} [SeminormedAddCommGroup F] {S : Setting n}
    (sys : AdmissibleSystem S) (R0 : ℝ) (f : C87.ChartSpace n → F) : ℝ :=
  sSup ((fun y => ‖f y‖) '' chartCompactBall sys R0)

theorem chartSupNorm_nonneg {F : Type*} [SeminormedAddCommGroup F] {S : Setting n}
    (sys : AdmissibleSystem S) (R0 : ℝ) (f : C87.ChartSpace n → F) :
    0 ≤ chartSupNorm sys R0 f := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y, _, rfl⟩
  exact norm_nonneg (f y)

theorem isCompact_chartCompactBall {S : Setting n} (sys : AdmissibleSystem S) {R0 : ℝ}
    (hsub : Metric.closedBall (0 : Cn n) (R0 / 2) ⊆ sys.Uc) :
    IsCompact (chartCompactBall sys R0) :=
  (isCompact_closedBall (0 : Cn n) (R0 / 2)).image_of_continuousOn
    (sys.smooth_Ψ.continuousOn.mono hsub)

theorem norm_le_chartSupNorm {F : Type*} [SeminormedAddCommGroup F] {S : Setting n}
    (sys : AdmissibleSystem S) {R0 : ℝ}
    (hsub : Metric.closedBall (0 : Cn n) (R0 / 2) ⊆ sys.Uc)
    {f : C87.ChartSpace n → F} (hf : ContinuousOn f (chartCompactBall sys R0))
    {y : C87.ChartSpace n} (hy : y ∈ chartCompactBall sys R0) :
    ‖f y‖ ≤ chartSupNorm sys R0 f := by
  have hcomp : IsCompact ((fun w => ‖f w‖) '' chartCompactBall sys R0) :=
    (isCompact_chartCompactBall sys hsub).image_of_continuousOn hf.norm
  exact le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hy)

/-- Canonical lower bound `inf_{Ψ(K)} κ̃` on a subset `K ⊆ Uc` (`c83:aux:W9-standing`). -/
noncomputable def defaultKappaMinus {S : Setting n} (sys : AdmissibleSystem S)
    (K : Set (Cn n)) : ℝ :=
  sInf (sys.tildeKappa '' (sys.Ψ '' K))

/-- Canonical upper bound `sup_{Ψ(K)} κ̃` on a subset `K ⊆ Uc` (`c83:aux:W9-standing`). -/
noncomputable def defaultKappaPlus {S : Setting n} (sys : AdmissibleSystem S)
    (K : Set (Cn n)) : ℝ :=
  sSup (sys.tildeKappa '' (sys.Ψ '' K))

theorem defaultKappaMinus_pos {S : Setting n} (sys : AdmissibleSystem S) {K : Set (Cn n)}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ sys.Uc) :
    0 < defaultKappaMinus sys K := by
  let Y := sys.Ψ '' K
  have hY_sub : Y ⊆ sys.Ψ '' sys.Uc := Set.image_mono hsub
  have hY_comp : IsCompact (sys.tildeKappa '' Y) :=
    (hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hsub)).image_of_continuousOn
      (sys.contDiffOn_tildeKappa.continuousOn.mono hY_sub)
  obtain ⟨z, hz⟩ := hne
  have hY_ne : (sys.tildeKappa '' Y).Nonempty :=
    ⟨sys.tildeKappa (sys.Ψ z), Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hz)⟩
  obtain ⟨y, hyY, hy_eq⟩ := hY_comp.sInf_mem hY_ne
  change 0 < sInf (sys.tildeKappa '' Y)
  rw [← hy_eq]
  exact sys.tildeKappa_pos (hY_sub hyY)

theorem defaultKappaMinus_le {S : Setting n} (sys : AdmissibleSystem S) {K : Set (Cn n)}
    (hK : IsCompact K) (hsub : K ⊆ sys.Uc) {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' K) :
    defaultKappaMinus sys K ≤ sys.tildeKappa y := by
  let Y := sys.Ψ '' K
  have hY_comp : IsCompact (sys.tildeKappa '' Y) :=
    (hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hsub)).image_of_continuousOn
      (sys.contDiffOn_tildeKappa.continuousOn.mono (Set.image_mono hsub))
  exact csInf_le hY_comp.bddBelow (Set.mem_image_of_mem _ hy)

theorem le_defaultKappaPlus {S : Setting n} (sys : AdmissibleSystem S) {K : Set (Cn n)}
    (hK : IsCompact K) (hsub : K ⊆ sys.Uc) {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' K) :
    sys.tildeKappa y ≤ defaultKappaPlus sys K := by
  let Y := sys.Ψ '' K
  have hY_comp : IsCompact (sys.tildeKappa '' Y) :=
    (hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hsub)).image_of_continuousOn
      (sys.contDiffOn_tildeKappa.continuousOn.mono (Set.image_mono hsub))
  exact le_csSup hY_comp.bddAbove (Set.mem_image_of_mem _ hy)

/-- Chart `L²` norm equivalence `\eqref{c83:eq:W9-L2-equiv}` (`κ_- |||u|||_0² ≤ ‖u‖_g² ≤ κ_+ |||u|||_0²`)
for forms of arbitrary bidegree vanishing on `closure Ω` outside `K` (`c83:aux:W9-standing`). -/
def HasChartL2Bounds (S : Setting n) (sys : AdmissibleSystem S) (K : Set (Cn n))
    (kappaMinus kappaPlus : ℝ) : Prop :=
  ∀ (p' q' : ℕ) (u : PQForm n p' q'),
    MemL2Form S u →
    (∀ z ∈ closure S.Ω, z ∉ K → u z = 0) →
    ENNReal.ofReal kappaMinus * tangentialNormSq sys 0 u ≤ ENNReal.ofReal (S.l2NormSq u) ∧
      ENNReal.ofReal (S.l2NormSq u) ≤ ENNReal.ofReal kappaPlus * tangentialNormSq sys 0 u

/-- [c83:aux:W9-standing] Standing coordinate normalization at `z₀ = 0`, explicit defining-function
and chart constants `(c_*, M_r, C_r, R_0, L_Ψ, c_Ψ)`, standard admissible system `(B_{R_0}, Ψ, ω)`,
subelliptic estimate on `V ∋ 0`, nested ball radius `R_1 > 0` (`closedBall 0 (2 R_1) ⊆ V ∩ B_{R_0 / 2}`),
and density bounds `0 < κ_- ≤ κ̃ ≤ κ_+` with `L²` equivalence `\eqref{c83:eq:W9-L2-equiv}`
(Convention 19.23). -/
structure standing (n p q : ℕ) where
  /-- Standing domain, defining function, and metric (`c83:aux:W9-setting`). -/
  S : Setting n
  /-- Holomorphic degree bound `0 ≤ p ≤ n`. -/
  hp : p ≤ n
  /-- Lower antiholomorphic degree bound `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Upper antiholomorphic degree bound `q ≤ n`. -/
  hq_le : q ≤ n
  /-- Normal derivative `c_* = ∂r/∂x_n(0) > 0` (`\eqref{c83:eq:W9-normalization}`). -/
  cStar : ℝ
  /-- Coordinate normalization `\eqref{c83:eq:W9-normalization}` at `z₀ = 0`. -/
  normalized : IsNormalizedCoords S cStar
  /-- Radius `R' > 0` with `closedBall 0 R' ⊆ S.Vr ∩ S.Nhd` (`c83:aux:W9-normal-coords` (b)). -/
  R' : ℝ
  R'_pos : 0 < R'
  closedBall_R'_sub_Vr : Metric.closedBall (0 : Cn n) R' ⊆ S.Vr
  closedBall_R'_sub_Nhd : Metric.closedBall (0 : Cn n) R' ⊆ S.Nhd
  /-- `(R1)` on `closedBall 0 R_0`: `∂r/∂x_n(z) ≥ c_* / 2`. -/
  R1_bound :
    ∀ z ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
      cStar / 2 ≤ partialRe S.normalIdx S.r z
  /-- `(R2)` on `closedBall 0 R_0`: `|r(z) - r(z')| ≤ C_r ‖z - z'‖`. -/
  R2_bound :
    ∀ z ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
      ∀ z' ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
        |S.r z - S.r z'| ≤ constCr S.r R' * ‖z - z'‖
  /-- `(R3)` on `closedBall 0 R_0`: second-order Taylor remainder bound `(1/2) M_r ‖h‖²`. -/
  R3_bound :
    ∀ z ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
      ∀ h : Cn n,
        z + h ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')) →
          |S.r (z + h) - S.r z - 2 * (∑ j : Fin n, dz j (cplx S.r) z * h j).re| ≤
            (1 / 2 : ℝ) * constMr S.r R' * ‖h‖ ^ 2
  /-- `(R4)` tangential bound on `closedBall 0 R_0`: `|∂r/∂z_j(z)| ≤ M_r ‖z‖` for `j ≠ S.normalIdx`. -/
  R4_tangential :
    ∀ z ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
      ∀ j : Fin n, j ≠ S.normalIdx → ‖dz j (cplx S.r) z‖ ≤ constMr S.r R' * ‖z‖
  /-- `(R4)` normal bound on `closedBall 0 R_0`: `|∂r/∂z_n(z)| ≥ c_* / 4`. -/
  R4_normal :
    ∀ z ∈ Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R')),
      cStar / 4 ≤ ‖dz S.normalIdx (cplx S.r) z‖
  /-- Standard admissible system `(B_{R_0}(0), Ψ, ω)` (`c83:aux:W9-normal-coords` (c)). -/
  stdSys : AdmissibleSystem S
  stdSys_Uc : stdSys.Uc = Metric.ball (0 : Cn n) (constR0 R' cStar (constMr S.r R'))
  stdSys_Ψ : ∀ z ∈ stdSys.Uc, stdSys.Ψ z = stdPsi S.r z
  stdSys_coframe : ∀ a : Fin n, ∀ z ∈ stdSys.Uc, stdSys.coframe a z = stdCoframe S a z
  /-- Upper ball-distortion inclusion `Ψ(B_τ(z)) ⊆ B_{L_Ψ τ}(Ψ(z))` (`c83:aux:W9-normal-coords` (d)). -/
  ball_image_sub :
    ∀ (z : Cn n) (τ : ℝ), 0 < τ → Metric.closedBall z τ ⊆ stdSys.Uc →
      stdSys.Ψ '' Metric.ball z τ ⊆
        Metric.ball (stdSys.Ψ z) (constLPsi (constCr S.r R') * τ)
  /-- Lower ball-distortion inclusion `B_{c_Ψ τ}(Ψ(z)) ⊆ Ψ(B_τ(z))` (`c83:aux:W9-normal-coords` (d)). -/
  ball_sub_image :
    ∀ (z : Cn n) (τ : ℝ), 0 < τ → Metric.closedBall z τ ⊆ stdSys.Uc →
      Metric.ball (stdSys.Ψ z) (constCPsi cStar (constCr S.r R') * τ) ⊆
        stdSys.Ψ '' Metric.ball z τ
  /-- Open neighbourhood `V ∋ 0`, subelliptic order `ε > 0`, and constant `Csub > 0`. -/
  V : Set (Cn n)
  ε : ℝ
  Csub : ℝ
  subelliptic_V : SubellipticOn S stdSys V p q ε Csub
  /-- Nested ball radius `R_1 > 0` with `closedBall 0 (2 R_1) ⊆ V ∩ B_{R_0 / 2}(0)`. -/
  R1 : ℝ
  R1_pos : 0 < R1
  closedBall_two_R1_sub :
    Metric.closedBall (0 : Cn n) (2 * R1) ⊆
      V ∩ Metric.ball (0 : Cn n) (constR0 R' cStar (constMr S.r R') / 2)
  /-- Positive volume-density bounds `0 < κ_- ≤ κ̃ ≤ κ_+` on `Ψ(closedBall 0 (R_0 / 2))`. -/
  kappaMinus : ℝ
  kappaPlus : ℝ
  kappaMinus_pos : 0 < kappaMinus
  kappa_bounds :
    ∀ y ∈ chartCompactBall stdSys (constR0 R' cStar (constMr S.r R')),
      kappaMinus ≤ stdSys.tildeKappa y ∧ stdSys.tildeKappa y ≤ kappaPlus
  /-- `L²` norm equivalence `\eqref{c83:eq:W9-L2-equiv}` for forms supported in
  `closedBall 0 (R_0 / 2) ∩ closure Ω`. -/
  l2_equiv :
    HasChartL2Bounds S stdSys
      (Metric.closedBall (0 : Cn n) (constR0 R' cStar (constMr S.r R') / 2))
      kappaMinus kappaPlus

/-- UpperCamelCase alias for `Catlin.C83.W9.standing`. -/
abbrev Standing := standing

namespace standing

variable {n p q : ℕ} (st : standing n p q)

/-- `M_r = 1 + sup_{closedBall 0 R'} ‖D²r‖`. -/
noncomputable abbrev Mr : ℝ := constMr st.S.r st.R'

/-- `C_r = 1 + sup_{closedBall 0 R'} ‖Dr‖`. -/
noncomputable abbrev Cr : ℝ := constCr st.S.r st.R'

/-- `R_0 = min(R', c_* / (4 M_r))`. -/
noncomputable abbrev R0 : ℝ := constR0 st.R' st.cStar st.Mr

/-- `L_Ψ = 1 + C_r`. -/
noncomputable abbrev LPsi : ℝ := constLPsi st.Cr

/-- `c_Ψ = c_* / (8 C_r)`. -/
noncomputable abbrev cPsi : ℝ := constCPsi st.cStar st.Cr

theorem validBidegree (st : standing n p q) : ValidBidegree n p q :=
  ⟨st.hp, st.hq_pos, st.hq_le⟩

theorem cStar_pos : 0 < st.cStar :=
  st.normalized.cStar_pos

theorem Mr_pos : 0 < st.Mr :=
  constMr_pos st.S.r st.R'

theorem Cr_pos : 0 < st.Cr :=
  constCr_pos st.S.r st.R'

theorem R0_pos : 0 < st.R0 :=
  constR0_pos st.R'_pos st.cStar_pos st.Mr_pos

theorem LPsi_pos : 0 < st.LPsi :=
  constLPsi_pos st.Cr_pos.le

theorem cPsi_pos : 0 < st.cPsi :=
  constCPsi_pos st.cStar_pos st.Cr_pos

theorem ε_pos : 0 < st.ε :=
  st.subelliptic_V.2.2.2.2.1

theorem Csub_pos : 0 < st.Csub :=
  st.subelliptic_V.2.2.2.2.2.1

theorem subelliptic : W9.subelliptic st.S p q st.ε :=
  st.subelliptic_V.subelliptic

theorem closedBall_half_R0_sub_Uc :
    Metric.closedBall (0 : Cn n) (st.R0 / 2) ⊆ st.stdSys.Uc := by
  rw [st.stdSys_Uc]
  exact Metric.closedBall_subset_ball (half_lt_self st.R0_pos)

theorem kappaPlus_pos : 0 < st.kappaPlus := by
  have hmem : st.stdSys.Ψ 0 ∈ chartCompactBall st.stdSys st.R0 :=
    Set.mem_image_of_mem _ (Metric.mem_closedBall_self (half_pos st.R0_pos).le)
  exact st.kappaMinus_pos.trans_le ((st.kappa_bounds _ hmem).1.trans (st.kappa_bounds _ hmem).2)

/-- Lowering `ε` to `ε' ∈ (0, ε]` preserves `standing` (`c83:thm:3` Step 2). -/
def mono_eps {ε' : ℝ} (hε'0 : 0 < ε') (hε' : ε' ≤ st.ε) : standing n p q :=
  { st with
    ε := ε'
    subelliptic_V := st.subelliptic_V.mono_eps hε'0 hε' }

end standing

/-! ## 5. Out-of-range falsity checks -/

theorem isEmpty_standing_zero_q (n p : ℕ) : IsEmpty (standing n p 0) :=
  ⟨fun st => Nat.not_succ_le_zero 0 st.hq_pos⟩

theorem isEmpty_standing_q_gt {n p q : ℕ} (hq : n < q) : IsEmpty (standing n p q) :=
  ⟨fun st => Nat.not_le_of_gt hq st.hq_le⟩

theorem isEmpty_standing_p_gt {n p q : ℕ} (hp : n < p) : IsEmpty (standing n p q) :=
  ⟨fun st => Nat.not_le_of_gt hp st.hp⟩

theorem isEmpty_standing_dim_zero (p q : ℕ) : IsEmpty (standing 0 p q) :=
  ⟨fun st => Nat.not_succ_le_zero 0 st.S.hn⟩

end StandingBundle

end Catlin.C83.W9

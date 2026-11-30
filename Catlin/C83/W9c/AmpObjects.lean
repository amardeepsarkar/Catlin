import Catlin.C83.W9b.DatumF
import Catlin.C83.W9c.AdmissibleConstants

/-!
# Catlin.C83.W9c.AmpObjects

Half-space boundary-limit derivatives `fderivHalfSpace`, `partialTangentialH`, `partialNormalH`,
`partialChartH`, component-vector identification `ChartVec`, `tildeVec`, `untildifyForm`, chart
differential operators `chartD1`, `chartD2`, first-order commutator symbols `commSymbol1`,
`commSymbol2`, amplification operators `chartOpP`, `chartOpPStar`, `formOpP`, `formOpPStar`,
explicit shell cutoff chain `shellCutoffZeta`, and the primary convention bundle
`Catlin.C83.W9.ampObjects` (Convention 21.9, blueprint `c83:aux:W9-amp`).

## Main declarations

* Half-space boundary-limit Fréchet derivative `fderivHalfSpace` and partials `partialTangentialH`,
  `partialNormalH`, `partialChartH` on `ℍ = ℝ^{2n-1} × (-∞, 0]`, agreeing with `fderiv ℝ` on
  `{t < 0}` (`fderivHalfSpace_eq_of_mem_open`) and on open `C^1` sets (`fderivHalfSpace_eq_of_contDiffOn`),
  and taking continuous interior limits at `{t = 0}` (`fderivHalfSpace_eq_of_ext`).
* `ChartVec n p' q'`, `vecTangentialNormSq`, `vecTangentialNorm`, `tildeVec`, `untildifyForm`,
  `tildeZeta`, `zetaForm`, with proved norm bridge `vecTangentialNorm_tildeVec` and cutoff-form
  pullback identity `tildeVec_zetaForm`.
* Chart `∂̄` and `ϑ_g` operators `chartD1`, `chartD2`, scalar-cutoff commutator symbol matrices
  `commSymbol1`, `commSymbol2` (`N^{(l)}_φ = a S_l ∂_t φ + ∑_{i < 2n} D^{(l)}_i ∂_{y_i} φ`),
  and amplification operators `chartOpP`, `chartOpPStar`, `formOpP`, `formOpPStar`.
* Normal-algebra specification `IsNormalAlgebraOps` (`c83:aux:W9-normal-algebra` (1)–(2)) and
  explicit Step 1–2 shell cutoffs `shellCutoffStep`, `shellCutoffA`, `shellCutoffB`, `shellCutoffZ`,
  `shellCutoffZeta` (`c83:aux:W9-cutoff-chain`), with proved `[0, 1]` bounds, `= 1` on `S^{in}_σ`,
  and `tsupport ⊆ S_σ`.
* Primary blueprint node `Catlin.C83.W9.ampObjects ac σ` (`[c83:aux:W9-amp]`), bundling Lemma 21.8's
  bare and chart-coefficient-multiplied `sigmaClass` / `sigmaClassMatrix` bounds (`A`, `AFlat`,
  `commSymbol1`, `commSymbol2`, `kappaAdj_commSymbol2_kappaInv`), with projections `F`, `nuW`,
  `tildeW`, `tildev`, `tildeZetaFn`, `zetaForm`, `PW`, `Pv`, `PStar`, and proved shell consequences
  `theta_eq_one_on_tsupport_tildeZeta` and `zeta_le_zeta_zero`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83.W9

/-! ## 1. Half-space boundary-limit Fréchet derivative and partial derivatives on `ℍ` -/

section HalfSpaceDerivatives

variable {d n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem closure_halfSpaceOpen_eq_closed (d : ℕ) :
    closure (C87.halfSpaceOpen d) = C87.halfSpaceClosed d := by
  apply Set.Subset.antisymm
  · exact closure_minimal (C87.halfSpaceOpen_subset_closed d) (C87.isClosed_halfSpaceClosed d)
  · rintro ⟨x', t⟩ (ht : t ≤ 0)
    rw [Metric.mem_closure_iff]
    intro r hr
    refine ⟨(x', t - r / 2), show t - r / 2 < 0 by linarith, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have hdiff : |(x', t).2 - (x', t - r / 2).2| = r / 2 := by
      change |t - (t - r / 2)| = r / 2
      rw [show t - (t - r / 2) = r / 2 by ring, abs_of_pos (half_pos hr)]
    rw [hdiff, max_eq_right (half_pos hr).le]
    linarith

/-- Existence of a continuous limit of `fderiv ℝ f` at `y ∈ ℍ` from the open half-space `{t < 0}`. -/
def HasHalfSpaceFDerivLimit (f : C87.TangentialSpace d × ℝ → F)
    (y : C87.TangentialSpace d × ℝ) : Prop :=
  y ∈ C87.halfSpaceClosed d ∧
    ∃ L : (C87.TangentialSpace d × ℝ) →L[ℝ] F,
      Filter.Tendsto (fderiv ℝ f) (𝓝[C87.halfSpaceOpen d] y) (𝓝 L)

/-- Boundary-limit Fréchet derivative on `ℍ = ℝ^d × (-∞, 0]`: takes the interior limit from
`{t < 0}` when `HasHalfSpaceFDerivLimit f y` holds, and falls back to `fderiv ℝ f y` otherwise. -/
noncomputable def fderivHalfSpace (f : C87.TangentialSpace d × ℝ → F)
    (y : C87.TangentialSpace d × ℝ) : (C87.TangentialSpace d × ℝ) →L[ℝ] F :=
  open Classical in
  if h : HasHalfSpaceFDerivLimit f y then h.2.choose else fderiv ℝ f y

/-- Tangential partial derivative `∂_{x'_i} f` evaluated via `fderivHalfSpace`. -/
noncomputable def partialTangentialH (i : Fin d)
    (f : C87.TangentialSpace d × ℝ → F) (y : C87.TangentialSpace d × ℝ) : F :=
  fderivHalfSpace f y (C87.tangentialUnit i)

/-- Normal partial derivative `∂_t f` evaluated via `fderivHalfSpace`. -/
noncomputable def partialNormalH
    (f : C87.TangentialSpace d × ℝ → F) (y : C87.TangentialSpace d × ℝ) : F :=
  fderivHalfSpace f y (0, 1)

/-- Full-chart partial derivative `∂_{y_μ} f` evaluated via `fderivHalfSpace`. -/
noncomputable def partialChartH (μ : Fin (2 * n))
    (f : C87.ChartSpace n → F) (y : C87.ChartSpace n) : F :=
  fderivHalfSpace f y (C87.chartBasisVec n μ)

theorem fderivHalfSpace_eq_of_tendsto {f : C87.TangentialSpace d × ℝ → F}
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ C87.halfSpaceClosed d)
    {L : (C87.TangentialSpace d × ℝ) →L[ℝ] F}
    (ht : Filter.Tendsto (fderiv ℝ f) (𝓝[C87.halfSpaceOpen d] y) (𝓝 L)) :
    fderivHalfSpace f y = L := by
  classical
  have h : HasHalfSpaceFDerivLimit f y := ⟨hy, L, ht⟩
  simp only [fderivHalfSpace, h, ↓reduceDIte]
  have hycl : y ∈ closure (C87.halfSpaceOpen d) := by
    rwa [closure_halfSpaceOpen_eq_closed]
  have : (𝓝[C87.halfSpaceOpen d] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
  exact tendsto_nhds_unique h.2.choose_spec ht

theorem fderivHalfSpace_eq_of_mem_open (f : C87.TangentialSpace d × ℝ → F)
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ C87.halfSpaceOpen d) :
    fderivHalfSpace f y = fderiv ℝ f y := by
  classical
  by_cases h : HasHalfSpaceFDerivLimit f y
  · let L := h.2.choose
    have ht : Filter.Tendsto (fderiv ℝ f) (𝓝[C87.halfSpaceOpen d] y) (𝓝 L) := h.2.choose_spec
    simp only [fderivHalfSpace, h, ↓reduceDIte]
    change L = fderiv ℝ f y
    have hnhds : 𝓝[C87.halfSpaceOpen d] y = 𝓝 y :=
      nhdsWithin_eq_nhds.mpr ((C87.isOpen_halfSpaceOpen d).mem_nhds hy)
    rw [hnhds] at ht
    exact tendsto_nhds_unique (ht.mono_left (pure_le_nhds y)) (tendsto_pure_nhds (fderiv ℝ f) y)
  · simp [fderivHalfSpace, h]

theorem fderivHalfSpace_eq_of_ext {U' : Set (C87.TangentialSpace d × ℝ)} (hU' : IsOpen U')
    {f g : C87.TangentialSpace d × ℝ → F} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g f (U' ∩ C87.halfSpaceClosed d))
    {y : C87.TangentialSpace d × ℝ} (hyU' : y ∈ U') (hycl : y ∈ C87.halfSpaceClosed d) :
    fderivHalfSpace f y = fderiv ℝ g y := by
  have hc : ContinuousAt (fderiv ℝ g) y :=
    (hg.continuousOn_fderiv_of_isOpen hU' le_rfl).continuousAt (hU'.mem_nhds hyU')
  have hev : fderiv ℝ g =ᶠ[𝓝[C87.halfSpaceOpen d] y] fderiv ℝ f := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨C87.halfSpaceOpen d ∩ U',
      inter_mem_nhdsWithin (C87.halfSpaceOpen d) (hU'.mem_nhds hyU'), fun w hw => ?_⟩
    have hloc : g =ᶠ[𝓝 w] f := by
      filter_upwards [((C87.isOpen_halfSpaceOpen d).inter hU').mem_nhds hw] with z hz
      exact heq ⟨hz.2, C87.halfSpaceOpen_subset_closed d hz.1⟩
    exact hloc.fderiv_eq
  exact fderivHalfSpace_eq_of_tendsto hycl ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

theorem fderivHalfSpace_eq_of_contDiffOn {U' : Set (C87.TangentialSpace d × ℝ)} (hU' : IsOpen U')
    {f : C87.TangentialSpace d × ℝ → F} (hf : ContDiffOn ℝ 1 f U')
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U') :
    fderivHalfSpace f y = fderiv ℝ f y := by
  classical
  by_cases hycl : y ∈ C87.halfSpaceClosed d
  · exact fderivHalfSpace_eq_of_ext hU' hf (fun _ _ => rfl) hy hycl
  · have hnot : ¬ HasHalfSpaceFDerivLimit f y := fun h => hycl h.1
    simp [fderivHalfSpace, hnot]

theorem partialTangentialH_eq_of_contDiffOn {U' : Set (C87.TangentialSpace d × ℝ)}
    (hU' : IsOpen U') {f : C87.TangentialSpace d × ℝ → F} (hf : ContDiffOn ℝ 1 f U')
    (i : Fin d) {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U') :
    partialTangentialH i f y = C87.partialTangential i f y := by
  simp only [partialTangentialH, C87.partialTangential, fderivHalfSpace_eq_of_contDiffOn hU' hf hy]

theorem partialNormalH_eq_of_contDiffOn {U' : Set (C87.TangentialSpace d × ℝ)}
    (hU' : IsOpen U') {f : C87.TangentialSpace d × ℝ → F} (hf : ContDiffOn ℝ 1 f U')
    {y : C87.TangentialSpace d × ℝ} (hy : y ∈ U') :
    partialNormalH f y = C87.partialNormal f y := by
  simp only [partialNormalH, C87.partialNormal, fderivHalfSpace_eq_of_contDiffOn hU' hf hy]

@[simp] theorem partialTangentialH_zero (i : Fin d) (y : C87.TangentialSpace d × ℝ) :
    partialTangentialH i (0 : C87.TangentialSpace d × ℝ → F) y = 0 := by
  have h0 : (0 : C87.TangentialSpace d × ℝ → F) = fun _ => 0 := rfl
  rw [h0, partialTangentialH_eq_of_contDiffOn isOpen_univ contDiffOn_const i (Set.mem_univ y)]
  simp [C87.partialTangential]

@[simp] theorem partialNormalH_zero (y : C87.TangentialSpace d × ℝ) :
    partialNormalH (0 : C87.TangentialSpace d × ℝ → F) y = 0 := by
  have h0 : (0 : C87.TangentialSpace d × ℝ → F) = fun _ => 0 := rfl
  rw [h0, partialNormalH_eq_of_contDiffOn isOpen_univ contDiffOn_const (Set.mem_univ y)]
  simp [C87.partialNormal]

end HalfSpaceDerivatives

/-! ## 2. Component vectors, form identification, `𝒟₁, 𝒟₂`, and `P, P*` (`c83:aux:W9-amp`) -/

section ComponentVectorsAndOperators

/-- Chart component vector `(f_{IJ}) : FormIdx n p' q' → ChartSpace n → ℂ` of length
`d_{p'q'} = \binom{n}{p'} \binom{n}{q'}` (`c83:aux:W9-normal-algebra`, `c83:aux:W9-amp`). -/
abbrev ChartVec (n p' q' : ℕ) : Type :=
  FormIdx n p' q' → C87.ChartSpace n → ℂ

/-- Squared tangential Sobolev norm `|||f|||_s² = ∑_{I, J} |||f_{IJ}|||_s² ∈ [0, ∞]` on component
vectors (`c83:aux:W9-tangential-norm`, `c83:aux:W9-amp`). -/
noncomputable def vecTangentialNormSq {n p' q' : ℕ} (s : ℝ) (f : ChartVec n p' q') : ENNReal :=
  ∑ a : FormIdx n p' q', scalarTangentialNormSq s (f a)

/-- Tangential Sobolev norm `|||f|||_s ∈ [0, ∞]` on component vectors. -/
noncomputable def vecTangentialNorm {n p' q' : ℕ} (s : ℝ) (f : ChartVec n p' q') : ENNReal :=
  (vecTangentialNormSq s f) ^ (1 / 2 : ℝ)

@[simp] theorem vecTangentialNormSq_zero {n p' q' : ℕ} (s : ℝ) :
    vecTangentialNormSq s (0 : ChartVec n p' q') = 0 := by
  simp [vecTangentialNormSq]

@[simp] theorem vecTangentialNorm_zero {n p' q' : ℕ} (s : ℝ) :
    vecTangentialNorm s (0 : ChartVec n p' q') = 0 := by
  simp [vecTangentialNorm]

/-- Component vector `ũ = (ũ_{IJ})` of a `(p', q')`-form `u` in an admissible system `sys`
(`c83:aux:W9-amp`). -/
noncomputable def tildeVec {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (u : PQForm n p' q') : ChartVec n p' q' :=
  fun a => tildeCoeff sys u a.1 a.2

@[simp] theorem tildeVec_zero {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S) :
    tildeVec sys (0 : PQForm n p' q') = 0 := by
  funext a
  exact tildeCoeff_zero sys a.1 a.2

theorem vecTangentialNormSq_tildeVec {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (s : ℝ) (u : PQForm n p' q') :
    vecTangentialNormSq s (tildeVec sys u) = tangentialNormSq sys s u := by
  unfold vecTangentialNormSq tildeVec tangentialNormSq
  exact Fintype.sum_prod_type _

theorem vecTangentialNorm_tildeVec {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (s : ℝ) (u : PQForm n p' q') :
    vecTangentialNorm s (tildeVec sys u) = tangentialNorm sys s u := by
  simp only [vecTangentialNorm, tangentialNorm, vecTangentialNormSq_tildeVec]

/-- Reconstruct a `(p', q')`-form on `ℂⁿ` from a component vector `f : ChartVec n p' q'` in `sys`
(`0` outside `sys.Uc`; `c83:aux:W9-amp`). -/
noncomputable def untildifyForm {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (f : ChartVec n p' q') : PQForm n p' q' :=
  open Classical in
  fun z =>
    if z ∈ sys.Uc then
      sys.ofCoeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z
    else
      0

/-- Pulled-back real cutoff `ζ̃ = ζ ∘ Ψ⁻¹` on `ChartSpace n`, extended by `0` outside `Ψ(U_c)`
(`c83:aux:W9-cutoff-chain`, `c83:aux:W9-amp`). -/
noncomputable def tildeZeta {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ζ : Cn n → ℝ) : C87.ChartSpace n → ℝ :=
  open Classical in
  fun y => if y ∈ sys.Ψ '' sys.Uc then ζ (sys.Ψinv y) else 0

/-- Scalar multiplication `(ζ · u)(z) = (ζ z : ℂ) • u z` of a `(p', q')`-form `u` by a real
function `ζ : ℂⁿ → ℝ`. -/
def zetaForm {n p' q' : ℕ} (ζ : Cn n → ℝ) (u : PQForm n p' q') : PQForm n p' q' :=
  fun z => (ζ z : ℂ) • u z

@[simp] theorem tildeZeta_zero {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S) :
    tildeZeta sys 0 = 0 := by
  classical
  funext y
  simp [tildeZeta]

@[simp] theorem zetaForm_zero_left {n p' q' : ℕ} (u : PQForm n p' q') :
    zetaForm (0 : Cn n → ℝ) u = 0 := by
  funext z
  simp [zetaForm]

@[simp] theorem zetaForm_zero_right {n p' q' : ℕ} (ζ : Cn n → ℝ) :
    zetaForm ζ (0 : PQForm n p' q') = 0 := by
  funext z
  simp [zetaForm]

/-- Exact componentwise pullback identity `widetilde{ζ u} = ζ̃ · ũ` at every `y ∈ ℝ^{2n}`
(`c83:aux:W9-amp`). -/
theorem tildeVec_zetaForm {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ζ : Cn n → ℝ) (u : PQForm n p' q') (a : FormIdx n p' q') (y : C87.ChartSpace n) :
    tildeVec sys (zetaForm ζ u) a y = (tildeZeta sys ζ y : ℂ) * tildeVec sys u a y := by
  classical
  rcases a with ⟨I, J⟩
  unfold tildeVec tildeCoeff
  by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
  · simp only [hy, and_self, ↓reduceIte, tildeZeta]
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        ((ζ (sys.Ψinv y) : ℂ) • u (sys.Ψinv y))) I J =
      (ζ (sys.Ψinv y) : ℂ) *
        FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y)) (u (sys.Ψinv y))) I J
    rw [C87.frameCoeff_smul]
    rfl
  · simp only [hy, ↓reduceIte, mul_zero]

/-- Chart `∂̄` operator `𝒟₁ = a S₁ ∂_t + ∑_{i < 2n} D^{(1)}_i ∂_{y_i} + D^{(1)}_0` on `(p,q)`
component vectors (`c83:aux:W9-normal-algebra` (1), `c83:aux:W9-amp`). -/
noncomputable def chartD1 {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) (f : ChartVec n p q) : ChartVec n p (q + 1) :=
  fun a y =>
    (sys.aFn y : ℂ) * (normalMatrixS1 n p q).mulVec (fun b => partialNormalH (f b) y) a +
      (∑ i : Fin (2 * n - 1), (ops.D1 i y).mulVec (fun b => partialTangentialH i (f b) y) a) +
      (ops.D1_0 y).mulVec (fun b => f b y) a

/-- Chart `ϑ_g` operator `𝒟₂ = a S₂ ∂_t + ∑_{i < 2n} D^{(2)}_i ∂_{y_i} + D^{(2)}_0` on `(p,q)`
component vectors (`c83:aux:W9-normal-algebra` (1), `c83:aux:W9-amp`). -/
noncomputable def chartD2 {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) (f : ChartVec n p q) : ChartVec n p (q - 1) :=
  fun a y =>
    (sys.aFn y : ℂ) * (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (f b) y) a +
      (∑ i : Fin (2 * n - 1), (ops.D2 i y).mulVec (fun b => partialTangentialH i (f b) y) a) +
      (ops.D2_0 y).mulVec (fun b => f b y) a

@[simp] theorem chartD1_zero {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) :
    chartD1 sys ops 0 = 0 := by
  funext a y
  have h0 : (fun _ : FormIdx n p q => (0 : ℂ)) = 0 := rfl
  simp [chartD1, h0]

@[simp] theorem chartD2_zero {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) :
    chartD2 sys ops 0 = 0 := by
  funext a y
  have h0 : (fun _ : FormIdx n p q => (0 : ℂ)) = 0 := rfl
  simp [chartD2, h0]

/-- Principal commutator symbol `[𝒟₁, φ] = a S₁ ∂_t φ + ∑_{i < 2n} D^{(1)}_i ∂_{y_i} φ` for a
scalar multiplier `φ : ChartSpace n → ℝ` (`c83:aux:W9-amp-constants` (3)–(4),
`c83:aux:W9-amp-commutators` Step 2). -/
noncomputable def commSymbol1 {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) (φ : C87.ChartSpace n → ℝ) :
    C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  fun y =>
    ((sys.aFn y * C87.partialNormal φ y : ℝ) : ℂ) • normalMatrixS1 n p q +
      ∑ i : Fin (2 * n - 1), ((C87.partialTangential i φ y : ℝ) : ℂ) • ops.D1 i y

/-- Principal commutator symbol `[𝒟₂, φ] = a S₂ ∂_t φ + ∑_{i < 2n} D^{(2)}_i ∂_{y_i} φ` for a
scalar multiplier `φ : ChartSpace n → ℝ` (`c83:aux:W9-amp-constants` (3)–(4),
`c83:aux:W9-amp-commutators` Step 2, `c83:aux:W9-amp-pairing` Steps 4–5). -/
noncomputable def commSymbol2 {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (ops : NormalAlgebraMatrixData n p q) (φ : C87.ChartSpace n → ℝ) :
    C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  fun y =>
    ((sys.aFn y * C87.partialNormal φ y : ℝ) : ℂ) • normalMatrixS2 n p q +
      ∑ i : Fin (2 * n - 1), ((C87.partialTangential i φ y : ℝ) : ℂ) • ops.D2 i y

/-- Amplification operator `P f = χ Λ^s(ζ̃_k f)` on component vectors (`c83:aux:W9-amp`). -/
noncomputable def chartOpP {n p' q' : ℕ} (chi tildeZetaK : C87.ChartSpace n → ℝ) (s : ℝ)
    (f : ChartVec n p' q') : ChartVec n p' q' :=
  fun a y => (chi y : ℂ) * tangentialBessel s (fun w => (tildeZetaK w : ℂ) * f a w) y

/-- Formal `L²_g`-adjoint operator `P^* f = κ̃⁻¹ ζ̃_k Λ^s(χ κ̃ f)` on component vectors
(`c83:aux:W9-amp`). -/
noncomputable def chartOpPStar {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (chi tildeZetaK : C87.ChartSpace n → ℝ) (s : ℝ) (f : ChartVec n p' q') : ChartVec n p' q' :=
  fun a y =>
    (((sys.tildeKappa y)⁻¹ * tildeZetaK y : ℝ) : ℂ) *
      tangentialBessel s (fun w => ((chi w * sys.tildeKappa w : ℝ) : ℂ) * f a w) y

/-- Form-level amplification operator `P u` via component-vector identification (`c83:aux:W9-amp`). -/
noncomputable def formOpP {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (chi tildeZetaK : C87.ChartSpace n → ℝ) (s : ℝ) (u : PQForm n p' q') : PQForm n p' q' :=
  untildifyForm sys (chartOpP chi tildeZetaK s (tildeVec sys u))

/-- Form-level formal adjoint `P^* u` via component-vector identification (`c83:aux:W9-amp`). -/
noncomputable def formOpPStar {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (chi tildeZetaK : C87.ChartSpace n → ℝ) (s : ℝ) (u : PQForm n p' q') : PQForm n p' q' :=
  untildifyForm sys (chartOpPStar sys chi tildeZetaK s (tildeVec sys u))

/-- Specification of Lemma 19.16 (`c83:aux:W9-normal-algebra` (1)–(2)) for `ops` in `sys`:
for every open `O ⊆ sys.Uc` and every form `u` smooth up to the boundary on `O ∩ closure S.Ω`,
`𝒟₁ ũ = widetilde{∂̄ u}`, `𝒟₂ ũ = widetilde{ϑ_g u}`, and `∂_t ũ = ∑_{i<2n} A_i ∂_{y_i} ũ +
A_0 ũ + B_1 widetilde{∂̄ u} + B_2 widetilde{ϑ_g u}` on `Ψ(O ∩ closure S.Ω)` (and similarly with
`A^♭` on `(p, q - 1)`-forms when `∂̄ v = 0` and `ϑ_g v = 0`). -/
structure IsNormalAlgebraOps {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (p q : ℕ) (ops : NormalAlgebraMatrixData n p q) : Prop where
  smooth_ops : ops.SmoothOn (sys.Ψ '' sys.Uc)
  dbar_eq_chartD1 :
    ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
        ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω), ∀ a : FormIdx n p (q + 1),
          tildeVec sys (S.dbar u) a y = chartD1 sys ops (tildeVec sys u) a y
  vartheta_eq_chartD2 :
    ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
        ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω), ∀ a : FormIdx n p (q - 1),
          tildeVec sys (S.vartheta u) a y = chartD2 sys ops (tildeVec sys u) a y
  normal_deriv_pq :
    ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
      ∀ u : PQForm n p q, SmoothUpToBoundaryW9 S.Ω O u →
        ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω), ∀ a : FormIdx n p q,
          partialNormalH (tildeVec sys u a) y =
            (∑ i : Fin (2 * n - 1),
              (ops.A i y).mulVec (fun b => partialTangentialH i (tildeVec sys u b) y) a) +
            (ops.A0 y).mulVec (fun b => tildeVec sys u b y) a +
            (ops.B1 y).mulVec (fun b => tildeVec sys (S.dbar u) b y) a +
            (ops.B2 y).mulVec (fun b => tildeVec sys (S.vartheta u) b y) a
  normal_deriv_pred_harmonic :
    ∀ (O : Set (Cn n)), IsOpen O → O ⊆ sys.Uc →
      ∀ v : PQForm n p (q - 1), SmoothUpToBoundaryW9 S.Ω O v →
        (∀ z ∈ O ∩ closure S.Ω, S.dbarPred v z = 0) →
        (∀ z ∈ O ∩ closure S.Ω, S.vartheta v z = 0) →
        ∀ y ∈ sys.Ψ '' (O ∩ closure S.Ω), ∀ a : FormIdx n p (q - 1),
          partialNormalH (tildeVec sys v a) y =
            (∑ i : Fin (2 * n - 1),
              (ops.AFlat i y).mulVec (fun b => partialTangentialH i (tildeVec sys v b) y) a) +
            (ops.AFlat0 y).mulVec (fun b => tildeVec sys v b y) a

end ComponentVectorsAndOperators

/-! ## 3. Explicit shell cutoff chain (`c83:aux:W9-cutoff-chain` Steps 1–2) -/

section ShellCutoffs

/-- Gap step `d = 1 / (8 (m + 1))` of the shell cutoff chain (`c83:aux:W9-cutoff-chain` Step 1). -/
noncomputable def shellCutoffStep (m : ℕ) : ℝ :=
  1 / (8 * ((m : ℝ) + 1))

theorem shellCutoffStep_pos (m : ℕ) : 0 < shellCutoffStep m := by
  unfold shellCutoffStep
  positivity

theorem shellCutoffStep_band_lt_quarter (m k : ℕ) :
    (2 * ((m - k : ℕ) : ℝ) + 1) * shellCutoffStep m < 1 / 4 := by
  unfold shellCutoffStep
  have hsub : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
  have hden : (0 : ℝ) < 8 * ((m : ℝ) + 1) := by positivity
  rw [mul_one_div, div_lt_iff₀ hden]
  linarith

/-- Annular radial cutoff `A_k(ρ)` on `(3/2, 5/2)` (`c83:aux:W9-cutoff-chain` Step 1). -/
noncomputable def shellCutoffA (m k : ℕ) (ρ : ℝ) : ℝ :=
  let d := shellCutoffStep m
  chi0 (((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d - ρ) / d) *
    chi0 ((ρ - (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d) / d)

/-- Transverse radial cutoff `B_k(ρ)` on `[0, K_S)` (`c83:aux:W9-cutoff-chain` Step 1). -/
noncomputable def shellCutoffB (KS : ℝ) (m k : ℕ) (ρ : ℝ) : ℝ :=
  let d := shellCutoffStep m
  chi0 ((ρ - (KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * d) / d)

/-- Model unscaled shell cutoff `Z_k(u) = A_k(‖u'‖ / c') B_k(‖u''‖)` on `ℂⁿ`
(`c83:aux:W9-cutoff-chain` Step 2). -/
noncomputable def shellCutoffZ {n : ℕ} (q : ℕ) (cPrime KS : ℝ) (m k : ℕ) (u : Cn n) : ℝ :=
  shellCutoffA m k (‖projPrime q u‖ / cPrime) * shellCutoffB KS m k ‖projDoublePrime q u‖

/-- Scaled shell cutoff `ζ_k(z) = Z_k((z - w) / σ)` (`0 ≤ k ≤ m`, `0` for `k > m`;
`c83:aux:W9-cutoff-chain` Step 2). -/
noncomputable def shellCutoffZeta {n : ℕ} (q : ℕ) (w : Cn n) (cPrime KS : ℝ) (m : ℕ)
    (σ : ℝ) (k : ℕ) (z : Cn n) : ℝ :=
  if k ≤ m then shellCutoffZ q cPrime KS m k ((σ⁻¹ : ℝ) • (z - w)) else 0

theorem shellCutoffZeta_nonneg {n : ℕ} (q : ℕ) (w : Cn n) (cPrime KS : ℝ) (m : ℕ)
    (σ : ℝ) (k : ℕ) (z : Cn n) :
    0 ≤ shellCutoffZeta q w cPrime KS m σ k z := by
  unfold shellCutoffZeta shellCutoffZ shellCutoffA shellCutoffB
  split_ifs
  · exact mul_nonneg (mul_nonneg (chi0_nonneg _) (chi0_nonneg _)) (chi0_nonneg _)
  · exact le_rfl

theorem shellCutoffZeta_le_one {n : ℕ} (q : ℕ) (w : Cn n) (cPrime KS : ℝ) (m : ℕ)
    (σ : ℝ) (k : ℕ) (z : Cn n) :
    shellCutoffZeta q w cPrime KS m σ k z ≤ 1 := by
  unfold shellCutoffZeta shellCutoffZ shellCutoffA shellCutoffB
  split_ifs
  · dsimp only
    have hA : chi0 (((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m -
        ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime) / shellCutoffStep m) *
      chi0 ((‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime - (9 / 4 : ℝ) -
        2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m) ≤ 1 :=
      (mul_le_of_le_one_right (chi0_nonneg _) (chi0_le_one _)).trans (chi0_le_one _)
    have hA_nn : 0 ≤ chi0 (((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m -
        ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime) / shellCutoffStep m) *
      chi0 ((‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime - (9 / 4 : ℝ) -
        2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m) :=
      mul_nonneg (chi0_nonneg _) (chi0_nonneg _)
    exact (mul_le_of_le_one_right hA_nn (chi0_le_one _)).trans hA
  · exact zero_le_one

private theorem norm_projPrime_smul_sub {n : ℕ} (q : ℕ) (w z : Cn n) {σ : ℝ} (hσ : 0 < σ) :
    ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ = σ⁻¹ * ‖projPrime q z - projPrime q w‖ := by
  have hlin : projPrime q ((σ⁻¹ : ℝ) • (z - w)) =
      (σ⁻¹ : ℝ) • (projPrime q z - projPrime q w) := by
    apply Cn.ext
    intro j
    by_cases hjn : j.1 < n
    · simp [projPrime, hjn, mul_sub]
    · simp [projPrime, hjn]
  rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]

private theorem norm_projDoublePrime_smul_sub {n : ℕ} (q : ℕ) (w z : Cn n) {σ : ℝ}
    (hσ : 0 < σ) :
    ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - w))‖ =
      σ⁻¹ * ‖projDoublePrime q z - projDoublePrime q w‖ := by
  have hlin : projDoublePrime q ((σ⁻¹ : ℝ) • (z - w)) =
      (σ⁻¹ : ℝ) • (projDoublePrime q z - projDoublePrime q w) := by
    apply Cn.ext
    intro j
    simp [projDoublePrime, mul_sub]
  rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]

/-- `ζ_m = 1` on `S^{in}_σ` (`c83:aux:W9-cutoff-chain` Step 3). -/
theorem shellCutoffZeta_m_eq_one_on_shellInner {n : ℕ} (q : ℕ) (w : Cn n)
    {cPrime KS : ℝ} (hc' : 0 < cPrime) (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {z : Cn n} (hz : z ∈ shellInner q w cPrime KS σ) :
    shellCutoffZeta q w cPrime KS m σ m z = 1 := by
  rcases hz with ⟨h1, h2, h3⟩
  have hd : 0 < shellCutoffStep m := shellCutoffStep_pos m
  have hc'σ : 0 < cPrime * σ := mul_pos hc' hσ
  have hρ1 : ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime =
      ‖projPrime q z - projPrime q w‖ / (cPrime * σ) := by
    rw [norm_projPrime_smul_sub q w z hσ]
    field_simp [hc'.ne', hσ.ne']
  have hρ2 : ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - w))‖ =
      ‖projDoublePrime q z - projDoublePrime q w‖ / σ := by
    rw [norm_projDoublePrime_smul_sub q w z hσ, div_eq_inv_mul]
  have hb1 : (7 / 4 : ℝ) < ‖projPrime q z - projPrime q w‖ / (cPrime * σ) :=
    (lt_div_iff₀ hc'σ).mpr (by linarith)
  have hb2 : ‖projPrime q z - projPrime q w‖ / (cPrime * σ) < 9 / 4 :=
    (div_lt_iff₀ hc'σ).mpr (by linarith)
  have hb3 : ‖projDoublePrime q z - projDoublePrime q w‖ / σ < KS - 1 / 2 :=
    (div_lt_iff₀ hσ).mpr h3
  unfold shellCutoffZeta shellCutoffZ shellCutoffA shellCutoffB
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero, hρ1, hρ2]
  rw [chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    chi0_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
  ring

/-- `tsupport (shellCutoffZeta ... k) ⊆ S_σ` (`c83:aux:W9-cutoff-chain` Step 3). -/
theorem tsupport_shellCutoffZeta_subset_shellOuter {n : ℕ} (q : ℕ) (w : Cn n)
    {cPrime KS : ℝ} (hc' : 0 < cPrime) (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    tsupport (shellCutoffZeta q w cPrime KS m σ k) ⊆ shellOuter q w cPrime KS σ := by
  by_cases hk : k ≤ m
  · let d := shellCutoffStep m
    have hd : 0 < d := shellCutoffStep_pos m
    have hband : (2 * ((m - k : ℕ) : ℝ) + 1) * d < 1 / 4 := shellCutoffStep_band_lt_quarter m k
    let rL : ℝ := ((7 / 4 : ℝ) - (2 * ((m - k : ℕ) : ℝ) + 1) * d) * cPrime * σ
    let rU : ℝ := ((9 / 4 : ℝ) + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * cPrime * σ
    let rT : ℝ := (KS - 1 / 2 + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * σ
    let Kband : Set (Cn n) :=
      {z | rL ≤ ‖projPrime q z - projPrime q w‖ ∧
        ‖projPrime q z - projPrime q w‖ ≤ rU ∧
        ‖projDoublePrime q z - projDoublePrime q w‖ ≤ rT}
    have hc1 : Continuous fun z : Cn n => ‖projPrime q z - projPrime q w‖ :=
      ((contDiff_projPrime q n).continuous.sub continuous_const).norm
    have hc2 : Continuous fun z : Cn n => ‖projDoublePrime q z - projDoublePrime q w‖ :=
      ((contDiff_projDoublePrime q n).continuous.sub continuous_const).norm
    have hclosed : IsClosed Kband :=
      (isClosed_le continuous_const hc1).inter
        ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const))
    have hsupp_sub : Function.support (shellCutoffZeta q w cPrime KS m σ k) ⊆ Kband := by
      intro z hz
      rw [Function.mem_support] at hz
      have hρ1 : ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime =
          ‖projPrime q z - projPrime q w‖ / (cPrime * σ) := by
        rw [norm_projPrime_smul_sub q w z hσ]
        field_simp [hc'.ne', hσ.ne']
      have hρ2 : ‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - w))‖ =
          ‖projDoublePrime q z - projDoublePrime q w‖ / σ := by
        rw [norm_projDoublePrime_smul_sub q w z hσ, div_eq_inv_mul]
      have hc'σ : 0 < cPrime * σ := mul_pos hc' hσ
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        have hle : ‖projPrime q z - projPrime q w‖ / (cPrime * σ) ≤
            (7 / 4 : ℝ) - (2 * ((m - k : ℕ) : ℝ) + 1) * d :=
          (div_le_iff₀ hc'σ).mpr (by dsimp [rL] at hlt; linarith)
        have hge1 : 1 ≤ ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m -
            ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime) / shellCutoffStep m := by
          change 1 ≤ ((7 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d -
            ‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime) / d
          rw [hρ1, le_div_iff₀ hd]
          linarith
        have hc0 := chi0_eq_zero_of_one_le hge1
        apply hz
        unfold shellCutoffZeta shellCutoffZ shellCutoffA
        simp only [hk, ↓reduceIte]
        rw [hc0]
        ring
      · by_contra hgt
        rw [not_le] at hgt
        have hge : (9 / 4 : ℝ) + (2 * ((m - k : ℕ) : ℝ) + 1) * d ≤
            ‖projPrime q z - projPrime q w‖ / (cPrime * σ) :=
          (le_div_iff₀ hc'σ).mpr (by dsimp [rU] at hgt; linarith)
        have hge1 : 1 ≤ (‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime -
            (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m := by
          change 1 ≤ (‖projPrime q ((σ⁻¹ : ℝ) • (z - w))‖ / cPrime -
            (9 / 4 : ℝ) - 2 * ((m - k : ℕ) : ℝ) * d) / d
          rw [hρ1, le_div_iff₀ hd]
          linarith
        have hc0 := chi0_eq_zero_of_one_le hge1
        apply hz
        unfold shellCutoffZeta shellCutoffZ shellCutoffA
        simp only [hk, ↓reduceIte]
        rw [hc0]
        ring
      · by_contra hgt
        rw [not_le] at hgt
        have hge : KS - 1 / 2 + (2 * ((m - k : ℕ) : ℝ) + 1) * d ≤
            ‖projDoublePrime q z - projDoublePrime q w‖ / σ :=
          (le_div_iff₀ hσ).mpr (by dsimp [rT] at hgt; linarith)
        have hge1 : 1 ≤ (‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - w))‖ -
            (KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * shellCutoffStep m) / shellCutoffStep m := by
          change 1 ≤ (‖projDoublePrime q ((σ⁻¹ : ℝ) • (z - w))‖ -
            (KS - 1 / 2) - 2 * ((m - k : ℕ) : ℝ) * d) / d
          rw [hρ2, le_div_iff₀ hd]
          linarith
        have hc0 := chi0_eq_zero_of_one_le hge1
        apply hz
        unfold shellCutoffZeta shellCutoffZ shellCutoffB
        simp only [hk, ↓reduceIte]
        rw [hc0]
        ring
    have hK_sub : Kband ⊆ shellOuter q w cPrime KS σ := by
      rintro z ⟨hb1, hb2, hb3⟩
      have hc'σ : 0 < cPrime * σ := mul_pos hc' hσ
      refine ⟨?_, ?_, ?_⟩
      · have : (3 / 2 : ℝ) * (cPrime * σ) <
            ((7 / 4 : ℝ) - (2 * ((m - k : ℕ) : ℝ) + 1) * d) * (cPrime * σ) :=
          mul_lt_mul_of_pos_right (by linarith) hc'σ
        dsimp [rL] at hb1
        linarith
      · have : ((9 / 4 : ℝ) + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * (cPrime * σ) <
            (5 / 2 : ℝ) * (cPrime * σ) :=
          mul_lt_mul_of_pos_right (by linarith) hc'σ
        dsimp [rU] at hb2
        linarith
      · have : (KS - 1 / 2 + (2 * ((m - k : ℕ) : ℝ) + 1) * d) * σ < KS * σ :=
          mul_lt_mul_of_pos_right (by linarith) hσ
        dsimp [rT] at hb3
        linarith
    exact (closure_minimal hsupp_sub hclosed).trans hK_sub
  · have h0 : shellCutoffZeta q w cPrime KS m σ k = 0 := by
      funext z
      simp [shellCutoffZeta, hk]
    rw [h0]
    simp

end ShellCutoffs

/-! ## 4. Primary node `ampObjects` (`c83:aux:W9-amp`) and API -/

/-- [c83:aux:W9-amp] Objects of the subelliptic amplification on the shell `S_σ` for small `σ ∈ Σ'`
under `ac : admissibleConstants fs m`: bundles `hσ : small fs σ`, `normal_algebra`
(`c83:aux:W9-normal-algebra`), holomorphic `h ∈ 𝒪(Ω)` defining `F = F_σ = datumF fs σ h`
(`c83:aux:W9-F-def`, `c83:aux:W9-F-lem`), the `∂̄`-Neumann solution `W` and `v = ∂̄*_g W`
(`c83:aux:W9-W`) together with qualitative boundary regularity on `S_σ` (`c83:aux:W9-qualitative`)
and normal-derivative equations `\eqref{c83:eq:W9-normal-W}`, and the shell cutoff chain
`ζ_0, …, ζ_m` (`c83:aux:W9-cutoff-chain`) (Convention 21.9). -/
structure ampObjects {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) (σ : ℝ) where
  /-- Smallness hypothesis `σ ∈ Σ'` (`c83:aux:W9-small`). -/
  hσ : small fs σ
  /-- Normal-derivative algebra specification for `ac.ops` (`c83:aux:W9-normal-algebra`). -/
  normal_algebra : IsNormalAlgebraOps fs.st.S fs.st.stdSys p q ac.ops
  /-- Holomorphic function `h ∈ 𝒪(Ω)` defining the Cauchy datum `F = F_σ` (`c83:aux:W9-F-def`). -/
  h : Cn n → ℂ
  hHolo : DifferentiableOn ℂ h fs.st.S.Ω
  memL2_F : MemL2Form fs.st.S (datumF fs σ h)
  /-- `∂̄`-Neumann solution `W ∈ ker ∂̄ ∩ Dom(∂̄*_g)` and `v = ∂̄*_g W` (`c83:aux:W9-W`). -/
  W : PQForm n p q
  v : PQForm n p (q - 1)
  W_ker_dbar : IsWeakDbar fs.st.S W 0
  W_dbarStar_v : IsDbarStar fs.st.S W v
  variational_W :
    ∀ ϕ : PQForm n p q, IsWeakDbar fs.st.S ϕ 0 → ϕ ∈ DomDbarStar fs.st.S p q →
      fs.st.S.l2Inner v (fs.st.S.dbarStar ϕ) = fs.st.S.l2Inner (datumF fs σ h) ϕ
  /-- Qualitative boundary regularity on `U = S_σ` (`c83:aux:W9-qualitative` (1)–(4)). -/
  smooth_W_shell : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) W
  smooth_v_shell : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) v
  dbar_W_shell : ∀ z ∈ fs.shellS σ ∩ closure fs.st.S.Ω, fs.st.S.dbar W z = 0
  vartheta_W_shell : ∀ z ∈ fs.shellS σ ∩ closure fs.st.S.Ω, fs.st.S.vartheta W z = v z
  dbar_v_shell : ∀ z ∈ fs.shellS σ ∩ closure fs.st.S.Ω, fs.st.S.dbarPred v z = 0
  vartheta_v_shell : ∀ z ∈ fs.shellS σ ∩ closure fs.st.S.Ω, fs.st.S.vartheta v z = 0
  normal_vanish_W_shell :
    ∀ z ∈ frontier fs.st.S.Ω ∩ fs.shellS σ, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      fs.st.S.normalIdx ∈ J.1 → fs.st.stdSys.coeffIJ W I J z = 0
  pairing_v_vartheta_shell :
    ∀ ϕ ∈ DpqW9 fs.st.S (fs.shellS σ) p q, fs.st.S.l2Inner v (fs.st.S.vartheta ϕ) = 0
  /-- Shell cutoff chain `ζ_0, …, ζ_m ∈ C_c^∞(S_σ)` (`ζ_k = 0` for `k > m`;
  `c83:aux:W9-cutoff-chain`). -/
  zeta : ℕ → Cn n → ℝ
  smooth_zeta : ∀ k ≤ m, ContDiff ℝ ∞ (zeta k)
  compactSupport_zeta : ∀ k ≤ m, HasCompactSupport (zeta k)
  tsupport_zeta_sub : ∀ k ≤ m, tsupport (zeta k) ⊆ fs.shellS σ
  zeta_nonneg : ∀ k z, 0 ≤ zeta k z
  zeta_le_one : ∀ k z, zeta k z ≤ 1
  zeta_gt_m : ∀ k, m < k → zeta k = 0
  zeta_m_eq_one : ∀ z ∈ fs.shellSIn σ, zeta m z = 1
  zeta_nested :
    ∀ k, 1 ≤ k → k ≤ m →
      ∃ U : Set (Cn n), IsOpen U ∧ tsupport (zeta k) ⊆ U ∧ ∀ z ∈ U, zeta (k - 1) z = 1
  tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      tildeZeta fs.st.stdSys (zeta k) ∈ sigmaClassReal σ ac.Lambda0 (ac.M N) N
  scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (μ : Fin (2 * n)) (N : ℕ),
      (fun y => σ * C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ∈
        sigmaClassReal σ ac.Lambda0 (ac.M N) N
  grad_tildeZeta_le :
    ∀ k ≤ m, ∀ y : C87.ChartSpace n,
      Real.sqrt (∑ μ : Fin (2 * n), (C87.partialChart μ (tildeZeta fs.st.stdSys (zeta k)) y) ^ 2) ≤
        ac.M 1 * σ⁻¹
  /-- Chart-coefficient-multiplied `sigmaClassMatrix` bounds of Lemma 21.8 (`c83:aux:W9-cutoff-chain`,
  used in `c83:aux:W9-amp-consequences` Steps 9 & 13, `c83:aux:W9-amp-commutators` Steps 2 & 4,
  and `c83:aux:W9-amp-pairing` Step 4). -/
  A_scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
      (fun y => ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
        ac.ops.A i y) ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  AFlat_scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
      (fun y => ((σ * C87.partialTangential i (tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
        ac.ops.AFlat i y) ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  commSymbol1_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y => (σ : ℂ) • commSymbol1 fs.st.stdSys ac.ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
        sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  commSymbol2_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y => (σ : ℂ) • commSymbol2 fs.st.stdSys ac.ops (tildeZeta fs.st.stdSys (zeta k)) y) ∈
        sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
        (commSymbol2 fs.st.stdSys ac.ops
          (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * tildeZeta fs.st.stdSys (zeta k) w) y).conjTranspose) ∈
        sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N

/-- UpperCamelCase alias for `Catlin.C83.W9.ampObjects`. -/
abbrev AmpObjects {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) (σ : ℝ) :=
  ampObjects ac σ

namespace ampObjects

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
  {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)

/-- Cauchy datum `F = F_σ = datumF fs σ ao.h` (`c83:aux:W9-F-def`, `c83:aux:W9-amp`). -/
noncomputable def F : PQForm n p q :=
  datumF fs σ ao.h

/-- `L²_g` norm `ν_W = ‖W‖_g ≥ 0` (`c83:aux:W9-admissible-const`, `c83:aux:W9-amp`). -/
noncomputable def nuW : ℝ :=
  ac.nuW ao.W

theorem nuW_nonneg : 0 ≤ ao.nuW :=
  ac.nuW_nonneg ao.W

/-- Standard-system component vector `W̃` (`c83:aux:W9-amp`). -/
noncomputable def tildeW : ChartVec n p q :=
  tildeVec fs.st.stdSys ao.W

/-- Standard-system component vector `ṽ` (`c83:aux:W9-amp`). -/
noncomputable def tildev : ChartVec n p (q - 1) :=
  tildeVec fs.st.stdSys ao.v

/-- Chart cutoff `ζ̃_k = ζ_k ∘ Ψ⁻¹` extended by `0` (`c83:aux:W9-cutoff-chain`, `c83:aux:W9-amp`). -/
noncomputable def tildeZetaFn (k : ℕ) : C87.ChartSpace n → ℝ :=
  tildeZeta fs.st.stdSys (ao.zeta k)

/-- Ambient cutoff form `ζ_k u` (`c83:aux:W9-amp`, `c83:aux:W9-IH`). -/
def zetaForm (k : ℕ) {p' q' : ℕ} (u : PQForm n p' q') : PQForm n p' q' :=
  W9.zetaForm (ao.zeta k) u

/-- Component-vector operator `P f = χ Λ^s(ζ̃_k f)` (`c83:aux:W9-amp`). -/
noncomputable def opP {p' q' : ℕ} (s : ℝ) (k : ℕ) (f : ChartVec n p' q') : ChartVec n p' q' :=
  chartOpP ac.chi (ao.tildeZetaFn k) s f

/-- Component-vector formal adjoint `P^* f = κ̃⁻¹ ζ̃_k Λ^s(χ κ̃ f)` (`c83:aux:W9-amp`). -/
noncomputable def opPStar {p' q' : ℕ} (s : ℝ) (k : ℕ) (f : ChartVec n p' q') : ChartVec n p' q' :=
  chartOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) s f

/-- Form-level `P W` (`c83:aux:W9-amp`, `c83:aux:W9-P-testforms`). -/
noncomputable def PW (s : ℝ) (k : ℕ) : PQForm n p q :=
  formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) s ao.W

/-- Form-level `P v` (`c83:aux:W9-amp`, `c83:aux:W9-amp-commutators`). -/
noncomputable def Pv (s : ℝ) (k : ℕ) : PQForm n p (q - 1) :=
  formOpP fs.st.stdSys ac.chi (ao.tildeZetaFn k) s ao.v

/-- Form-level `P^* w` (`c83:aux:W9-amp`, `c83:aux:W9-P-testforms`). -/
noncomputable def PStar {p' q' : ℕ} (s : ℝ) (k : ℕ) (w : PQForm n p' q') : PQForm n p' q' :=
  formOpPStar fs.st.stdSys ac.chi (ao.tildeZetaFn k) s w

/-- `F_σ = 0` on `S_σ` (`c83:aux:W9-F-lem`, `c83:aux:W9-amp`). -/
theorem F_eq_zero_on_shellS {z : Cn n} (hz : z ∈ fs.shellS σ) :
    ao.F z = 0 :=
  datumF_eq_zero_on_shellS fs ao.hσ.σ_pos ao.h hz

/-- Equation `\eqref{c83:eq:W9-normal-W}` for `W̃` on `Ψ(S_σ ∩ Ω̄)`, derived directly from
`ao.normal_algebra` and `∂̄ W = 0`, `ϑ_g W = v` on `S_σ ∩ Ω̄` (`c83:aux:W9-amp`). -/
theorem normal_W {y : C87.ChartSpace n}
    (hy : y ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω)) (a : FormIdx n p q) :
    partialNormalH (ao.tildeW a) y =
      (∑ i : Fin (2 * n - 1),
        (ac.ops.A i y).mulVec (fun b => partialTangentialH i (ao.tildeW b) y) a) +
      (ac.ops.A0 y).mulVec (fun b => ao.tildeW b y) a +
      (ac.ops.B2 y).mulVec (fun b => ao.tildev b y) a := by
  have hopen : IsOpen (fs.shellS σ) := isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ
  have hsub : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  have hpde := ao.normal_algebra.normal_deriv_pq (fs.shellS σ) hopen hsub ao.W
    ao.smooth_W_shell y hy a
  rcases hy with ⟨z, hz, rfl⟩
  have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hsub hz.1, rfl⟩
  have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
    rw [fs.st.stdSys.last_eq_r z (hsub hz.1)]
    exact (isDefiningOn_mem_closure_iff fs.st.S.isOpen_Ω fs.st.S.isDefining_r
      (fs.st.stdSys.Uc_sub_Vr (hsub hz.1))).mp hz.2
  have hz_inv : fs.st.stdSys.Ψinv (fs.st.stdSys.Ψ z) = z :=
    fs.st.stdSys.left_inv z (hsub hz.1)
  have hdbar0 : (fun b : FormIdx n p (q + 1) =>
      tildeVec fs.st.stdSys (fs.st.S.dbar ao.W) b (fs.st.stdSys.Ψ z)) = 0 := by
    funext ⟨I, L⟩
    simp only [tildeVec, tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte, hz_inv]
    change FormFiber.coeff (C87.frameCoeff _ (fs.st.S.dbar ao.W z)) I L = 0
    rw [ao.dbar_W_shell z hz, C87.frameCoeff_zero]
    rfl
  have hvar : (fun b : FormIdx n p (q - 1) =>
      tildeVec fs.st.stdSys (fs.st.S.vartheta ao.W) b (fs.st.stdSys.Ψ z)) =
      fun b => ao.tildev b (fs.st.stdSys.Ψ z) := by
    funext ⟨I, K⟩
    simp only [tildeVec, tildev, tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte, hz_inv]
    change FormFiber.coeff (C87.frameCoeff _ (fs.st.S.vartheta ao.W z)) I K =
      FormFiber.coeff (C87.frameCoeff _ (ao.v z)) I K
    rw [ao.vartheta_W_shell z hz]
  change partialNormalH (tildeVec fs.st.stdSys ao.W a) (fs.st.stdSys.Ψ z) = _
  rw [hpde, hdbar0, hvar, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  rfl

/-- Equation `\eqref{c83:eq:W9-normal-W}` for `ṽ` on `Ψ(S_σ ∩ Ω̄)`, derived directly from
`ao.normal_algebra` and `∂̄ v = 0`, `ϑ_g v = 0` on `S_σ ∩ Ω̄` (`c83:aux:W9-amp`). -/
theorem normal_v {y : C87.ChartSpace n}
    (hy : y ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω))
    (a : FormIdx n p (q - 1)) :
    partialNormalH (ao.tildev a) y =
      (∑ i : Fin (2 * n - 1),
        (ac.ops.AFlat i y).mulVec (fun b => partialTangentialH i (ao.tildev b) y) a) +
      (ac.ops.AFlat0 y).mulVec (fun b => ao.tildev b y) a :=
  ao.normal_algebra.normal_deriv_pred_harmonic (fs.shellS σ)
    (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
    ao.hσ.shellS_subset_Uc ao.v ao.smooth_v_shell ao.dbar_v_shell ao.vartheta_v_shell y hy a

/-- `𝒟₁ W̃ = 0` on `Ψ(S_σ ∩ Ω̄)` (`c83:aux:W9-amp`, `c83:aux:W9-amp-commutators` Step 8). -/
theorem chartD1_tildeW {y : C87.ChartSpace n}
    (hy : y ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω))
    (a : FormIdx n p (q + 1)) :
    chartD1 fs.st.stdSys ac.ops ao.tildeW a y = 0 := by
  have h1 := ao.normal_algebra.dbar_eq_chartD1 (fs.shellS σ)
    (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
    ao.hσ.shellS_subset_Uc ao.W ao.smooth_W_shell y hy a
  unfold tildeW
  rw [← h1]
  rcases hy with ⟨z, hz, rfl⟩
  have hsub : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hsub hz.1, rfl⟩
  have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
    rw [fs.st.stdSys.last_eq_r z (hsub hz.1)]
    exact (isDefiningOn_mem_closure_iff fs.st.S.isOpen_Ω fs.st.S.isDefining_r
      (fs.st.stdSys.Uc_sub_Vr (hsub hz.1))).mp hz.2
  have hz_inv : fs.st.stdSys.Ψinv (fs.st.stdSys.Ψ z) = z :=
    fs.st.stdSys.left_inv z (hsub hz.1)
  rcases a with ⟨I, L⟩
  simp only [tildeVec, tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte, hz_inv]
  change FormFiber.coeff (C87.frameCoeff _ (fs.st.S.dbar ao.W z)) I L = 0
  rw [ao.dbar_W_shell z hz, C87.frameCoeff_zero]
  rfl

/-- `𝒟₂ W̃ = ṽ` on `Ψ(S_σ ∩ Ω̄)` (`c83:aux:W9-amp`, `c83:aux:W9-amp-commutators` Step 10). -/
theorem chartD2_tildeW {y : C87.ChartSpace n}
    (hy : y ∈ fs.st.stdSys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω))
    (a : FormIdx n p (q - 1)) :
    chartD2 fs.st.stdSys ac.ops ao.tildeW a y = ao.tildev a y := by
  have h2 := ao.normal_algebra.vartheta_eq_chartD2 (fs.shellS σ)
    (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
    ao.hσ.shellS_subset_Uc ao.W ao.smooth_W_shell y hy a
  unfold tildeW
  rw [← h2]
  rcases hy with ⟨z, hz, rfl⟩
  have hsub : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hsub hz.1, rfl⟩
  have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
    rw [fs.st.stdSys.last_eq_r z (hsub hz.1)]
    exact (isDefiningOn_mem_closure_iff fs.st.S.isOpen_Ω fs.st.S.isDefining_r
      (fs.st.stdSys.Uc_sub_Vr (hsub hz.1))).mp hz.2
  have hz_inv : fs.st.stdSys.Ψinv (fs.st.stdSys.Ψ z) = z :=
    fs.st.stdSys.left_inv z (hsub hz.1)
  rcases a with ⟨I, K⟩
  simp only [tildeVec, tildev, tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte, hz_inv]
  change FormFiber.coeff (C87.frameCoeff _ (fs.st.S.vartheta ao.W z)) I K =
    FormFiber.coeff (C87.frameCoeff _ (ao.v z)) I K
  rw [ao.vartheta_W_shell z hz]

/-- `tsupport (ζ̃_k) ⊆ Ψ(S_σ) ⊆ Ψ(B_{R₁ / 4}(0))` (`c83:aux:W9-cutoff-chain` Step 6). -/
theorem tsupport_tildeZeta_sub_shellS {k : ℕ} (hk : k ≤ m) :
    tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' fs.shellS σ := by
  let K : Set (Cn n) := tsupport (ao.zeta k)
  have hK_comp : IsCompact K := ao.compactSupport_zeta k hk
  have hK_sub_shell : K ⊆ fs.shellS σ := ao.tsupport_zeta_sub k hk
  have hK_sub_Uc : K ⊆ fs.st.stdSys.Uc := hK_sub_shell.trans ao.hσ.shellS_subset_Uc
  have himg_comp : IsCompact (fs.st.stdSys.Ψ '' K) :=
    hK_comp.image_of_continuousOn (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_sub_Uc)
  have hsupp_sub : Function.support (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' K := by
    classical
    intro y hy
    rw [Function.mem_support] at hy
    by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    · have hne : ao.zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by
        simpa [tildeZetaFn, tildeZeta, hyUc] using hy
      exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport (ao.zeta k) (Function.mem_support.mpr hne),
        fs.st.stdSys.right_inv hyUc⟩
    · exact absurd (by simp [tildeZetaFn, tildeZeta, hyUc]) hy
  exact (closure_minimal hsupp_sub himg_comp.isClosed).trans (Set.image_mono hK_sub_shell)

theorem tsupport_tildeZeta_sub_quarter_R1 {k : ℕ} (hk : k ≤ m) :
    tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4) :=
  (ao.tsupport_tildeZeta_sub_shellS hk).trans (Set.image_mono ao.hσ.shellS_subset_quarter_R1)

theorem theta_eq_one_on_tsupport_tildeZeta {k : ℕ} (hk : k ≤ m) {y : C87.ChartSpace n}
    (hy : y ∈ tsupport (ao.tildeZetaFn k)) :
    ac.theta y = 1 :=
  ac.theta_eq_one_on_quarter_R1 (ao.tsupport_tildeZeta_sub_quarter_R1 hk hy)

/-- Pointwise cutoff dominance `ζ_k ≤ ζ_0` (`0 ≤ k ≤ m`, `c83:aux:W9-amp-consequences` Step 2). -/
theorem zeta_le_zeta_zero {k : ℕ} (hk : k ≤ m) (z : Cn n) :
    ao.zeta k z ≤ ao.zeta 0 z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      by_cases h0 : ao.zeta (k + 1) z = 0
      · rw [h0]
        exact ao.zeta_nonneg 0 z
      · obtain ⟨U, _, hU_sub, hU_one⟩ := ao.zeta_nested (k + 1) (Nat.succ_pos k) hk
        have hzK : z ∈ tsupport (ao.zeta (k + 1)) :=
          subset_tsupport _ (Function.mem_support.mpr h0)
        have h1 : ao.zeta k z = 1 := hU_one z (hU_sub hzK)
        exact (ao.zeta_le_one (k + 1) z).trans (h1.symm ▸ ih')

end ampObjects

/-! ## 5. Degenerate-case emptiness lemmas -/

theorem isEmpty_ampObjects_of_not_small {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) {σ : ℝ} (hnot : ¬ small fs σ) :
    IsEmpty (ampObjects ac σ) :=
  ⟨fun ao => hnot ao.hσ⟩

theorem isEmpty_ampObjects_of_nonpos_σ {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) {σ : ℝ} (hσ : σ ≤ 0) :
    IsEmpty (ampObjects ac σ) :=
  isEmpty_ampObjects_of_not_small ac (not_small_of_nonpos hσ)

theorem isEmpty_ampObjects_of_one_lt_σ {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) {σ : ℝ} (hσ : 1 < σ) :
    IsEmpty (ampObjects ac σ) :=
  isEmpty_ampObjects_of_not_small ac (not_small_of_gt_one hσ)

end Catlin.C83.W9

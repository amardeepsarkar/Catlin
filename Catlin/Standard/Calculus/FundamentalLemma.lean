import Mathlib
import Catlin.Core.Basic
import CConvexGromov.Foundations.RealStructure

/-!
# Catlin.Standard.Calculus.FundamentalLemma

General fundamental lemma of the calculus of variations on arbitrary finite-dimensional real
normed spaces `E` (covering `EuclideanSpace ℝ (Fin N)`, `Cn n = EuclideanSpace ℂ (Fin n)`, and
product spaces `EuclideanSpace ℝ (Fin d) × ℝ`), supporting `Catlin.Cited.fundamentalLemma`.

* Real smooth test-function vanishing (`g : E → ℝ`) for `V`-valued continuous functions `F : E → V`
  on an open set `U ⊆ E` (both set-integral `∫ x in U, ...` and full-space integral `∫ x, ...`)
  under any locally finite Borel measure `μ` positive on nonempty open sets (`μ.IsOpenPosMeasure`).
* Real scalar multiplication and multiplication forms (`F x * g x`, `g x * F x`), global `U = univ`,
  and `EqOn F₁ F₂ U` equality versions.
* Complex smooth test-function vanishing (`φ : E → ℂ`) with `conj (φ x)`, `star (φ x)`, and
  unconjugated `φ x`, for both complex normed spaces `V` and scalar `F : E → ℂ`.
* Positive continuous weight and `withDensity` variants (`κ dμ`) for weighted Lebesgue measures.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate ENNReal

namespace Catlin.Standard.Calculus.FundamentalLemma

section Helpers

private theorem contDiff_cplx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Catlin.cplx g) :=
  Complex.ofRealCLM.contDiff.comp hg

private theorem hasCompactSupport_cplx {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : HasCompactSupport g) : HasCompactSupport (Catlin.cplx g) :=
  hg.comp_left Complex.ofReal_zero

private theorem tsupport_cplx {E : Type*} [TopologicalSpace E] (g : E → ℝ) :
    tsupport (Catlin.cplx g) = tsupport g := by
  simp only [tsupport]
  congr 1
  ext x
  simp [Catlin.cplx]

private theorem integrableOn_contDiff_smul {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} {F : E → V} (hF : ContinuousOn F U)
    {g : E → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_ts : tsupport g ⊆ U) :
    IntegrableOn (fun x => g x • F x) U μ := by
  have hcont : ContinuousOn (fun x => g x • F x) (tsupport g) :=
    hg_cd.continuous.continuousOn.smul (hF.mono hg_ts)
  have hmeas_ts : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  have hint_ts : IntegrableOn (fun x => g x • F x) (tsupport g) μ :=
    hcont.integrableOn_compact' hg_cs hmeas_ts
  have hind : (tsupport g).indicator (fun x => g x • F x) = fun x => g x • F x := by
    ext x
    by_cases hx : x ∈ tsupport g
    · simp [hx]
    · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hx, hgx]
  have hint : Integrable (fun x => g x • F x) μ := by
    rw [← hind]
    exact (integrable_indicator_iff hmeas_ts).mpr hint_ts
  exact hint.integrableOn

end Helpers

section RealTestVector

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Fundamental lemma for full-space integrals against real `C_c^∞(U; ℝ)` test functions on a
finite-dimensional real normed space `E` with values in a complete real normed space `V`. -/
theorem eqOn_zero_of_integral_contDiff_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x • F x ∂μ = 0) :
    Set.EqOn F 0 U := by
  have hloc : LocallyIntegrableOn F U μ := hF.locallyIntegrableOn hU.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ U → F x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc h
  have hrestrict : F =ᵐ[μ.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr hae
  exact Measure.eqOn_open_of_ae_eq hrestrict hU hF continuousOn_const

/-- Fundamental lemma for set integrals `∫ x in U, g x • F x ∂μ = 0` against real
`C_c^∞(U; ℝ)` test functions. -/
theorem eqOn_zero_of_setIntegral_contDiff_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x • F x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => ?_
  have hcompl : ∀ x ∉ U, g x • F x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support g := fun hs => hx (hg_ts (subset_tsupport g hs))
    simp [Function.notMem_support.mp hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact h g hg_cd hg_cs hg_ts

/-- Global (`U = Set.univ`) fundamental lemma against all real `C_c^∞(E; ℝ)` test functions. -/
theorem eq_zero_of_integral_contDiff_smul_eq_zero
    {F : E → V} (hF : Continuous F)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • F x ∂μ = 0) :
    F = 0 := by
  have heq : Set.EqOn F 0 Set.univ :=
    eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) isOpen_univ hF.continuousOn
      fun g hg_cd hg_cs _ => h g hg_cd hg_cs
  ext x
  exact heq (Set.mem_univ x)

/-- Equality form: two `V`-valued continuous functions on an open set `U` whose set integrals
against every `g ∈ C_c^∞(U; ℝ)` agree are equal on `U`. -/
theorem eqOn_of_setIntegral_contDiff_smul_eq {U : Set E} (hU : IsOpen U)
    {F₁ F₂ : E → V} (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x • F₁ x ∂μ = ∫ x in U, g x • F₂ x ∂μ) :
    Set.EqOn F₁ F₂ U := by
  have hsub : Set.EqOn (F₁ - F₂) 0 U := by
    refine eqOn_zero_of_setIntegral_contDiff_smul_eq_zero (μ := μ) hU (hF₁.sub hF₂)
      fun g hg_cd hg_cs hg_ts => ?_
    have hint₁ := integrableOn_contDiff_smul (μ := μ) hF₁ hg_cd hg_cs hg_ts
    have hint₂ := integrableOn_contDiff_smul (μ := μ) hF₂ hg_cd hg_cs hg_ts
    have hcongr : (fun x => g x • (F₁ - F₂) x) = fun x => g x • F₁ x - g x • F₂ x := by
      ext x
      simp [Pi.sub_apply, smul_sub]
    rw [hcongr, integral_sub hint₁ hint₂, sub_eq_zero]
    exact h g hg_cd hg_cs hg_ts
  intro x hx
  exact sub_eq_zero.mp (hsub hx)

/-- Positive continuous density / `withDensity` version for real `C_c^∞(U; ℝ)` test functions:
if `κ` is continuous and strictly positive on `U` and `∫ x in U, g x • F x ∂(μ.withDensity ...) = 0`
for all `g ∈ C_c^∞(U; ℝ)`, then `F = 0` on `U`. -/
theorem eqOn_zero_of_setIntegral_withDensity_contDiff_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {κ : E → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_pos : ∀ x ∈ U, 0 < κ x)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x • F x ∂(μ.withDensity (fun x => ENNReal.ofReal (κ x))) = 0) :
    Set.EqOn F 0 U := by
  have hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μ.restrict U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hκ_cont.aestronglyMeasurable hU.measurableSet).aemeasurable
  have hκ_top : ∀ᵐ x ∂(μ.restrict U), ENNReal.ofReal (κ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hweighted : Set.EqOn (fun x => κ x • F x) 0 U := by
    refine eqOn_zero_of_setIntegral_contDiff_smul_eq_zero (μ := μ) hU (hκ_cont.smul hF)
      fun g hg_cd hg_cs hg_ts => ?_
    have h0 := h g hg_cd hg_cs hg_ts
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_meas hκ_top
      (fun x => g x • F x) hU.measurableSet] at h0
    have hcongr : ∫ x in U, (ENNReal.ofReal (κ x)).toReal • (g x • F x) ∂μ =
        ∫ x in U, g x • (κ x • F x) ∂μ := by
      refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      rw [ENNReal.toReal_ofReal (hκ_pos x hx).le, smul_comm]
    rwa [hcongr] at h0
  intro x hx
  have hx0 : κ x • F x = 0 := hweighted hx
  exact (smul_eq_zero.mp hx0).resolve_left (hκ_pos x hx).ne'

end RealTestVector

section RealTestScalar

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Real scalar set-integral fundamental lemma: `∫ x in U, F x * g x ∂μ = 0` for all
`g ∈ C_c^∞(U; ℝ)` implies `F = 0` on `U`. -/
theorem eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_real {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, F x * g x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_smul_eq_zero (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => ?_
  simpa [smul_eq_mul, mul_comm] using h g hg_cd hg_cs hg_ts

/-- Real scalar set-integral fundamental lemma with test function on the left:
`∫ x in U, g x * F x ∂μ = 0`. -/
theorem eqOn_zero_of_setIntegral_contDiff_smul_mul_eq_zero_real {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x * F x ∂μ = 0) :
    Set.EqOn F 0 U :=
  eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_real (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => by
      simpa [mul_comm] using h g hg_cd hg_cs hg_ts

/-- Real scalar full-space integral fundamental lemma: `∫ x, F x * g x ∂μ = 0` for all
`g ∈ C_c^∞(U; ℝ)`. -/
theorem eqOn_zero_of_integral_contDiff_mul_eq_zero_real {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, F x * g x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => ?_
  simpa [smul_eq_mul, mul_comm] using h g hg_cd hg_cs hg_ts

end RealTestScalar

section ComplexTestVector

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Complex test-function fundamental lemma for `V`-valued functions with `conj (φ x) • F x`. -/
theorem eqOn_zero_of_setIntegral_contDiff_conj_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) • F x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_smul_eq_zero (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => ?_
  have h0 := h (Catlin.cplx g) (contDiff_cplx hg_cd) (hasCompactSupport_cplx hg_cs)
    (tsupport_cplx g ▸ hg_ts)
  have hcongr : (fun x => conj (Catlin.cplx g x) • F x) = fun x => g x • F x := by
    ext x
    rw [Catlin.cplx_apply, Complex.conj_ofReal, Complex.coe_smul]
  rwa [hcongr] at h0

/-- Complex test-function fundamental lemma for `V`-valued functions with `star (φ x) • F x`. -/
theorem eqOn_zero_of_setIntegral_contDiff_star_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, star (φ x) • F x ∂μ = 0) :
    Set.EqOn F 0 U :=
  eqOn_zero_of_setIntegral_contDiff_conj_smul_eq_zero (μ := μ) hU hF h

/-- Complex test-function fundamental lemma for `V`-valued functions without conjugation:
`∫ x in U, φ x • F x ∂μ = 0`. -/
theorem eqOn_zero_of_setIntegral_contDiff_cplx_smul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, φ x • F x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_smul_eq_zero (μ := μ) hU hF
    fun g hg_cd hg_cs hg_ts => ?_
  have h0 := h (Catlin.cplx g) (contDiff_cplx hg_cd) (hasCompactSupport_cplx hg_cs)
    (tsupport_cplx g ▸ hg_ts)
  have hcongr : (fun x => Catlin.cplx g x • F x) = fun x => g x • F x := by
    ext x
    rw [Catlin.cplx_apply, Complex.coe_smul]
  rwa [hcongr] at h0

/-- Positive continuous density / `withDensity` version for complex `C_c^∞(U; ℂ)` test
functions (`conj (φ x) • F x`). -/
theorem eqOn_zero_of_setIntegral_withDensity_contDiff_conj_smul_eq_zero {U : Set E}
    (hU : IsOpen U) {κ : E → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_pos : ∀ x ∈ U, 0 < κ x)
    {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) • F x ∂(μ.withDensity (fun x => ENNReal.ofReal (κ x))) = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_withDensity_contDiff_smul_eq_zero (μ := μ) hU hκ_cont hκ_pos hF
    fun g hg_cd hg_cs hg_ts => ?_
  have h0 := h (Catlin.cplx g) (contDiff_cplx hg_cd) (hasCompactSupport_cplx hg_cs)
    (tsupport_cplx g ▸ hg_ts)
  have hcongr : (fun x => conj (Catlin.cplx g x) • F x) = fun x => g x • F x := by
    ext x
    rw [Catlin.cplx_apply, Complex.conj_ofReal, Complex.coe_smul]
  rwa [hcongr] at h0

end ComplexTestVector

section ComplexTestScalar

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Complex scalar fundamental lemma on open `U ⊆ E`: `∫ x in U, F x * conj (φ x) ∂μ = 0` for
all `φ ∈ C_c^∞(U; ℂ)` implies `F = 0` on `U`. -/
theorem eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * conj (φ x) ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_conj_smul_eq_zero (μ := μ) hU hF
    fun φ hφ_cd hφ_cs hφ_ts => ?_
  simpa [smul_eq_mul, mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-- Complex scalar fundamental lemma with `star`: `∫ x in U, F x * star (φ x) ∂μ = 0`. -/
theorem eqOn_zero_of_setIntegral_contDiff_mul_star_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * star (φ x) ∂μ = 0) :
    Set.EqOn F 0 U :=
  eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero (μ := μ) hU hF h

/-- Complex scalar fundamental lemma with conjugate on the left:
`∫ x in U, conj (φ x) * F x ∂μ = 0`. -/
theorem eqOn_zero_of_setIntegral_contDiff_conj_mul_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) * F x ∂μ = 0) :
    Set.EqOn F 0 U :=
  eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero (μ := μ) hU hF
    fun φ hφ_cd hφ_cs hφ_ts => by
      simpa [mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-- Complex scalar fundamental lemma without conjugation: `∫ x in U, F x * φ x ∂μ = 0`. -/
theorem eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_cplx {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * φ x ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_cplx_smul_eq_zero (μ := μ) hU hF
    fun φ hφ_cd hφ_cs hφ_ts => ?_
  simpa [smul_eq_mul, mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-- Complex scalar full-space integral fundamental lemma: `∫ x, F x * conj (φ x) ∂μ = 0`. -/
theorem eqOn_zero_of_integral_contDiff_mul_conj_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, F x * conj (φ x) ∂μ = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero (μ := μ) hU hF
    fun φ hφ_cd hφ_cs hφ_ts => ?_
  have hcompl : ∀ x ∉ U, F x * conj (φ x) = 0 := by
    intro x hx
    have hnot : x ∉ Function.support φ := fun hs => hx (hφ_ts (subset_tsupport φ hs))
    simp [Function.notMem_support.mp hnot]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact h φ hφ_cd hφ_cs hφ_ts

/-- Complex scalar equality form: `∫ x in U, F₁ x * conj (φ x) ∂μ = ∫ x in U, F₂ x * conj (φ x) ∂μ`
implies `Set.EqOn F₁ F₂ U`. -/
theorem eqOn_of_setIntegral_contDiff_mul_conj_eq {U : Set E} (hU : IsOpen U)
    {F₁ F₂ : E → ℂ} (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F₁ x * conj (φ x) ∂μ = ∫ x in U, F₂ x * conj (φ x) ∂μ) :
    Set.EqOn F₁ F₂ U := by
  refine eqOn_of_setIntegral_contDiff_smul_eq (μ := μ) hU hF₁ hF₂
    fun g hg_cd hg_cs hg_ts => ?_
  have h0 := h (Catlin.cplx g) (contDiff_cplx hg_cd) (hasCompactSupport_cplx hg_cs)
    (tsupport_cplx g ▸ hg_ts)
  have hc₁ : (fun x => F₁ x * conj (Catlin.cplx g x)) = fun x => g x • F₁ x := by
    ext x
    rw [Catlin.cplx_apply, Complex.conj_ofReal, mul_comm, Complex.real_smul]
  have hc₂ : (fun x => F₂ x * conj (Catlin.cplx g x)) = fun x => g x • F₂ x := by
    ext x
    rw [Catlin.cplx_apply, Complex.conj_ofReal, mul_comm, Complex.real_smul]
  rwa [hc₁, hc₂] at h0

/-- Real-valued function tested against complex `C_c^∞(U; ℂ)` test functions. -/
theorem eqOn_zero_of_setIntegral_contDiff_real_mul_conj_eq_zero {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, (F x : ℂ) * conj (φ x) ∂μ = 0) :
    Set.EqOn F 0 U := by
  have hFc : Set.EqOn (Catlin.cplx F) 0 U :=
    eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero (μ := μ) hU
      (Complex.continuous_ofReal.comp_continuousOn hF) h
  intro x hx
  exact Complex.ofReal_eq_zero.mp (hFc hx)

/-- Positive continuous density / `withDensity` version for complex scalar `F : E → ℂ` and
`φ ∈ C_c^∞(U; ℂ)`: `∫ x in U, F x * conj (φ x) ∂(μ.withDensity (fun x => ENNReal.ofReal (κ x))) = 0`
implies `Set.EqOn F 0 U`. -/
theorem eqOn_zero_of_setIntegral_withDensity_contDiff_mul_conj_eq_zero {U : Set E}
    (hU : IsOpen U) {κ : E → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_pos : ∀ x ∈ U, 0 < κ x)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * conj (φ x) ∂(μ.withDensity (fun x => ENNReal.ofReal (κ x))) = 0) :
    Set.EqOn F 0 U := by
  refine eqOn_zero_of_setIntegral_withDensity_contDiff_conj_smul_eq_zero (μ := μ) hU hκ_cont
    hκ_pos hF fun φ hφ_cd hφ_cs hφ_ts => ?_
  simpa [smul_eq_mul, mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-- Nonvanishing continuous weight inside a Lebesgue integral:
`∫ x in U, (κ x : ℂ) * F x * conj (φ x) ∂μ = 0` implies `Set.EqOn F 0 U`. -/
theorem eqOn_zero_of_setIntegral_contDiff_weight_mul_conj_eq_zero {U : Set E}
    (hU : IsOpen U) {κ : E → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_ne : ∀ x ∈ U, κ x ≠ 0)
    {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, (κ x : ℂ) * F x * conj (φ x) ∂μ = 0) :
    Set.EqOn F 0 U := by
  have hprod : Set.EqOn (fun x => (κ x : ℂ) * F x) 0 U :=
    eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero (μ := μ) hU
      ((Complex.continuous_ofReal.comp_continuousOn hκ_cont).mul hF) h
  intro x hx
  have hx0 : (κ x : ℂ) * F x = 0 := hprod hx
  exact (mul_eq_zero.mp hx0).resolve_left (Complex.ofReal_ne_zero.mpr (hκ_ne x hx))

end ComplexTestScalar

end Catlin.Standard.Calculus.FundamentalLemma

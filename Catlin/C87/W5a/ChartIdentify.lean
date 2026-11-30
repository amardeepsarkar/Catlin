import Mathlib
import Catlin.C87.W5a.BoundaryChart

/-!
# Catlin.C87.W5a.ChartIdentify

Identification of functions, vector fields, and volume densities through an admissible boundary
chart `𝒱 = (W, V, Φ, L)` (Convention 15.19, Catlin 1987, §2):
* Half-spaces `halfSpaceClosed d = ℝ^d × (-∞, 0]` (`H_-`) and
  `halfSpaceOpen d = ℝ^d × (-∞, 0)` (`H_-^∘`).
* `chartIdentify chart F` (`[pde:conv:W5-chart-identification]`): pullback `F ∘ chart.Φinv` from
  `W` to `Φ(W)` (with inverse `chartUnidentify chart g = g ∘ chart.Φ`).
* Tangential and normal partial derivatives `partialTangential α`, `partialNormal`, `partialChart μ`,
  and pushforward vector-field coefficients `ellCoeff chart j μ` (`L_j = ∑_μ ℓ_{jμ}(y) ∂_{y_μ}`),
  with proved boundary relations `ℓ_{j, 2n} = 0` (`j ≠ S.normalIdx`) and `ℓ_{n, 2n} = ν_r > 0`.
* Explicit real coordinate isomorphism `cnToChartCLE`, Jacobian `chartJacobianDet`, density
  `kappaChart` (`κ_𝒱 = (κ_g ∘ Φ⁻¹) |det DΦ⁻¹| > 0`), and compact bounds `0 < kappaMin ≤ κ_𝒱 ≤ kappaMax`
  on `Φ(closure V)`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-- Closed lower half-space `H_- = ℝ^d × (-∞, 0]`. -/
def halfSpaceClosed (d : ℕ) : Set (TangentialSpace d × ℝ) :=
  {y | y.2 ≤ 0}

/-- Open lower half-space `H_-^∘ = ℝ^d × (-∞, 0)`. -/
def halfSpaceOpen (d : ℕ) : Set (TangentialSpace d × ℝ) :=
  {y | y.2 < 0}

@[simp] theorem mem_halfSpaceClosed_iff {d : ℕ} (y : TangentialSpace d × ℝ) :
    y ∈ halfSpaceClosed d ↔ y.2 ≤ 0 := Iff.rfl

@[simp] theorem mem_halfSpaceOpen_iff {d : ℕ} (y : TangentialSpace d × ℝ) :
    y ∈ halfSpaceOpen d ↔ y.2 < 0 := Iff.rfl

theorem isClosed_halfSpaceClosed (d : ℕ) : IsClosed (halfSpaceClosed d) :=
  isClosed_le continuous_snd continuous_const

theorem isOpen_halfSpaceOpen (d : ℕ) : IsOpen (halfSpaceOpen d) :=
  isOpen_lt continuous_snd continuous_const

theorem halfSpaceOpen_subset_closed (d : ℕ) : halfSpaceOpen d ⊆ halfSpaceClosed d :=
  fun _ hy => show _ ≤ (0 : ℝ) from le_of_lt hy

/-! ## Chart function identification -/

section ChartPullback

variable {n : ℕ} {α : Type*} {S : Setting n} {z₀ : Cn n}

/-- [pde:conv:W5-chart-identification] Pullback `F ∘ chart.Φinv` identifying a function `F` on `W`
(or `W ∩ Ω̄`) with a function on `Φ(W)` (or `Φ(W) ∩ {r ≤ 0}`). -/
def chartIdentify (chart : BoundaryChart S z₀) (F : Cn n → α) : ChartSpace n → α :=
  fun y => F (chart.Φinv y)

/-- Inverse identification `g ∘ chart.Φ` pulling a chart function `g` back to `W`. -/
def chartUnidentify (chart : BoundaryChart S z₀) (g : ChartSpace n → α) : Cn n → α :=
  fun z => g (chart.Φ z)

@[simp] theorem chartIdentify_apply (chart : BoundaryChart S z₀) (F : Cn n → α)
    (y : ChartSpace n) : chartIdentify chart F y = F (chart.Φinv y) := rfl

@[simp] theorem chartUnidentify_apply (chart : BoundaryChart S z₀) (g : ChartSpace n → α)
    (z : Cn n) : chartUnidentify chart g z = g (chart.Φ z) := rfl

theorem chartUnidentify_chartIdentify (chart : BoundaryChart S z₀) (F : Cn n → α)
    {z : Cn n} (hz : z ∈ chart.W) :
    chartUnidentify chart (chartIdentify chart F) z = F z := by
  simp [chartUnidentify, chartIdentify, chart.left_inv z hz]

theorem chartIdentify_chartUnidentify (chart : BoundaryChart S z₀) (g : ChartSpace n → α)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    chartIdentify chart (chartUnidentify chart g) y = g y := by
  simp [chartUnidentify, chartIdentify, chart.right_inv hy]

end ChartPullback

/-! ## Real coordinates on `ChartSpace n`, partial derivatives, and `ellCoeff` -/

section ChartDerivatives

variable {n : ℕ}

/-- Standard unit vector `(e_α, 0)` along tangential coordinate `x_α` (`α : Fin d`). -/
noncomputable def tangentialUnit {d : ℕ} (α : Fin d) : TangentialSpace d × ℝ :=
  (EuclideanSpace.single α 1, 0)

/-- Tangential partial derivative `∂_{x_α} g` on `ℝ^d × ℝ`. -/
noncomputable def partialTangential {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin d) (g : TangentialSpace d × ℝ → F) (y : TangentialSpace d × ℝ) : F :=
  fderiv ℝ g y (tangentialUnit α)

/-- Normal partial derivative `∂_r g` on `ℝ^d × ℝ`. -/
noncomputable def partialNormal {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : TangentialSpace d × ℝ → F) (y : TangentialSpace d × ℝ) : F :=
  fderiv ℝ g y (0, 1)

/-- The `μ`-th standard basis vector of `ChartSpace n` (`μ < 2n - 1` tangential, `μ = 2n - 1` normal). -/
noncomputable def chartBasisVec (n : ℕ) (μ : Fin (2 * n)) : ChartSpace n :=
  if h : μ.val < 2 * n - 1 then
    (EuclideanSpace.single ⟨μ.val, h⟩ 1, 0)
  else
    (0, 1)

/-- Continuous `ℝ`-linear `μ`-th coordinate functional on `ChartSpace n`. -/
noncomputable def chartCoordCLM (n : ℕ) (μ : Fin (2 * n)) : ChartSpace n →L[ℝ] ℝ :=
  if h : μ.val < 2 * n - 1 then
    (EuclideanSpace.proj ⟨μ.val, h⟩ : TangentialSpace (2 * n - 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (TangentialSpace (2 * n - 1)) ℝ)
  else
    ContinuousLinearMap.snd ℝ (TangentialSpace (2 * n - 1)) ℝ

/-- Partial derivative `∂_{y_μ} g` along `chartBasisVec n μ` on `ChartSpace n`. -/
noncomputable def partialChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin (2 * n)) (g : ChartSpace n → F) (y : ChartSpace n) : F :=
  fderiv ℝ g y (chartBasisVec n μ)

/-- Pushforward coefficient `ℓ_{jμ}(y) ∈ ℂ` of `L_j` in chart `𝒱` (`L_j = ∑_μ ℓ_{jμ}(y) ∂_{y_μ}`). -/
noncomputable def ellCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (μ : Fin (2 * n)) (y : ChartSpace n) : ℂ :=
  let z := chart.Φinv y
  let v₁ := fderiv ℝ chart.Φ z (chart.L j z)
  let v₂ := fderiv ℝ chart.Φ z (Complex.I • chart.L j z)
  (1 / 2 : ℂ) * ((chartCoordCLM n μ v₁ : ℂ) - Complex.I * (chartCoordCLM n μ v₂ : ℂ))

/-- The normal coordinate index `⟨2 * n - 1, _⟩ : Fin (2 * n)` (`y_{2n} = r`). -/
def chartNormalIdx {n : ℕ} (hn : 1 ≤ n) : Fin (2 * n) :=
  ⟨2 * n - 1, by omega⟩

theorem chartCoordCLM_normal {n : ℕ} (hn : 1 ≤ n) (v : ChartSpace n) :
    chartCoordCLM n (chartNormalIdx hn) v = v.2 := by
  simp [chartCoordCLM, chartNormalIdx]

/-- Normal component `ℓ_{j, 2n}(y)` equals `(L_j r)(Φ⁻¹(y))` for every `y ∈ Φ(W)` and `j : Fin n`. -/
theorem ellCoeff_normal_eq_apply_r {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    ellCoeff chart j (chartNormalIdx S.hn) y =
      (chart.L j).apply (cplx S.r) (chart.Φinv y) := by
  dsimp only [ellCoeff]
  set z := chart.Φinv y
  have hz : z ∈ chart.W := chart.mapsTo_Φinv hy
  have hdiffΦ : DifferentiableAt ℝ chart.Φ z :=
    (chart.smooth_Φ.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hz)
  have hev : (Prod.snd ∘ chart.Φ) =ᶠ[nhds z] S.r := by
    filter_upwards [chart.isOpen_W.mem_nhds hz] with w hw
    exact chart.last_eq_r w hw
  have hsnd : ∀ u : Cn n, (fderiv ℝ chart.Φ z u).2 = fderiv ℝ S.r z u := by
    intro u
    have hcomp : fderiv ℝ (Prod.snd ∘ chart.Φ) z =
        (ContinuousLinearMap.snd ℝ (TangentialSpace (2 * n - 1)) ℝ).comp (fderiv ℝ chart.Φ z) :=
      hdiffΦ.hasFDerivAt.snd.fderiv
    rw [hev.fderiv_eq] at hcomp
    exact (congrArg (fun T : Cn n →L[ℝ] ℝ => T u) hcomp).symm
  have hfcplx : ∀ u : Cn n, fderiv ℝ (cplx S.r) z u = (fderiv ℝ S.r z u : ℂ) := by
    intro u
    have hdiffr : DifferentiableAt ℝ S.r z := S.isDef.smooth.differentiable (by simp) z
    have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffr
    rw [Complex.ofRealCLM.fderiv] at hcomp
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
  simp only [chartCoordCLM_normal, hsnd, VField.apply_eq_dzDir, dzDir, hfcplx]

/-- `pde:conv:W5-chart-identification`: for `j ≠ S.normalIdx`, `ℓ_{j, 2n} = 0` on `Φ(W)`. -/
theorem ellCoeff_normal_eq_zero {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {j : Fin n} (hj : j ≠ S.normalIdx) {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    ellCoeff chart j (chartNormalIdx S.hn) y = 0 := by
  rw [ellCoeff_normal_eq_apply_r chart j hy]
  exact chart.adapted.tangential j hj (chart.Φinv y) (chart.mapsTo_Φinv hy)

/-- `pde:conv:W5-chart-identification`: `ℓ_{n, 2n}(y) = ν_r(Φ⁻¹(y)) > 0` on `Φ(W)`. -/
theorem ellCoeff_normal_eq_nu_r {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    ellCoeff chart S.normalIdx (chartNormalIdx S.hn) y = (nu_r S chart.L (chart.Φinv y) : ℂ) := by
  rw [ellCoeff_normal_eq_apply_r chart S.normalIdx hy]
  exact chart.adapted.apply_normal_eq_nu_r (chart.mapsTo_Φinv hy)

/-- Smoothness of `ℓ_{jμ}` on `Φ(W)` (`pde:conv:W5-chart-identification`). -/
theorem contDiffOn_ellCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (ellCoeff chart j μ) (chart.Φ '' chart.W) := by
  have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ chart.Φ) chart.W :=
    chart.smooth_Φ.fderiv_of_isOpen chart.isOpen_W le_rfl
  have hΦ'_comp : ContDiffOn ℝ ∞ (fun y => fderiv ℝ chart.Φ (chart.Φinv y))
      (chart.Φ '' chart.W) :=
    hΦ'.comp chart.smooth_Φinv chart.mapsTo_Φinv
  have hLj : ContDiffOn ℝ ∞ (fun y => chart.L j (chart.Φinv y)) (chart.Φ '' chart.W) :=
    (chart.adapted.smooth_L j).comp chart.smooth_Φinv chart.mapsTo_Φinv
  have hv1 : ContDiffOn ℝ ∞
      (fun y => chartCoordCLM n μ (fderiv ℝ chart.Φ (chart.Φinv y) (chart.L j (chart.Φinv y))))
      (chart.Φ '' chart.W) :=
    (chartCoordCLM n μ).contDiff.comp_contDiffOn (hΦ'_comp.clm_apply hLj)
  have hv2 : ContDiffOn ℝ ∞
      (fun y => chartCoordCLM n μ
        (fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • chart.L j (chart.Φinv y))))
      (chart.Φ '' chart.W) :=
    (chartCoordCLM n μ).contDiff.comp_contDiffOn
      (hΦ'_comp.clm_apply (hLj.const_smul Complex.I))
  have hv1c : ContDiffOn ℝ ∞
      (fun y => (chartCoordCLM n μ
        (fderiv ℝ chart.Φ (chart.Φinv y) (chart.L j (chart.Φinv y))) : ℂ))
      (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hv1
  have hv2c : ContDiffOn ℝ ∞
      (fun y => (chartCoordCLM n μ
        (fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • chart.L j (chart.Φinv y))) : ℂ))
      (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hv2
  exact contDiffOn_const.mul (hv1c.sub (contDiffOn_const.mul hv2c))

end ChartDerivatives

/-! ## Real linear equivalence `Cn n ≃L[ℝ] ChartSpace n` and volume density `κ_𝒱` -/

section ChartDensity

/-- Explicit real linear equivalence `ℂⁿ ≃ₗ[ℝ] ℝ^{2n-1} × ℝ` (`n ≥ 1`) listing real and imaginary
parts of the `n` complex coordinates. -/
noncomputable def cnToChartLinearEquiv {n : ℕ} (hn : 1 ≤ n) : Cn n ≃ₗ[ℝ] ChartSpace n where
  toFun z :=
    (WithLp.toLp 2 (fun α : Fin (2 * n - 1) =>
      let k : Fin n := ⟨α.val / 2, by omega⟩
      if α.val % 2 = 0 then (z k).re else (z k).im),
      (z ⟨n - 1, by omega⟩).im)
  map_add' z₁ z₂ := by
    apply Prod.ext
    · apply PiLp.ext
      intro α
      by_cases hm : α.val % 2 = 0 <;> simp [hm]
    · simp
  map_smul' c z := by
    apply Prod.ext
    · apply PiLp.ext
      intro α
      by_cases hm : α.val % 2 = 0 <;> simp [hm, Complex.real_smul]
    · simp [Complex.real_smul]
  invFun y :=
    Cn.mk fun k : Fin n =>
      if h : k.val < n - 1 then
        ⟨y.1 ⟨2 * k.val, by omega⟩, y.1 ⟨2 * k.val + 1, by omega⟩⟩
      else
        ⟨y.1 ⟨2 * (n - 1), by omega⟩, y.2⟩
  left_inv z := by
    apply Cn.ext
    intro k
    have hk := k.isLt
    dsimp only [Cn.mk, WithLp.ofLp_toLp]
    by_cases hlt : k.val < n - 1
    · simp only [hlt, ↓reduceDIte]
      have hm0 : (2 * k.val) % 2 = 0 := by omega
      have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
      apply Complex.ext
      · simp [hm0]
      · simp [hd1]
    · simp only [hlt, ↓reduceDIte]
      have heq : (⟨n - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
      have hm0 : (2 * (n - 1)) % 2 = 0 := by omega
      apply Complex.ext
      · simp [hm0, heq]
      · simp [heq]
  right_inv y := by
    rcases y with ⟨x, r⟩
    apply Prod.ext
    · apply PiLp.ext
      intro α
      have hα := α.isLt
      dsimp only [Cn.mk, WithLp.ofLp_toLp]
      by_cases hlt : α.val / 2 < n - 1
      · simp only [hlt, ↓reduceDIte]
        by_cases hm : α.val % 2 = 0
        · have heq : (⟨2 * (α.val / 2), by omega⟩ : Fin (2 * n - 1)) = α :=
            Fin.ext (by dsimp only; omega)
          simp [hm, heq]
        · have heq : (⟨2 * (α.val / 2) + 1, by omega⟩ : Fin (2 * n - 1)) = α :=
            Fin.ext (by dsimp only; omega)
          simp [hm, heq]
      · have hm : α.val % 2 = 0 := by omega
        have heq : (⟨2 * (n - 1), by omega⟩ : Fin (2 * n - 1)) = α :=
          Fin.ext (by dsimp only; omega)
        simp [hlt, hm, heq]
    · simp

/-- Continuous `ℝ`-linear equivalence `ℂⁿ ≃L[ℝ] ChartSpace n` (`n ≥ 1`). -/
noncomputable def cnToChartCLE {n : ℕ} (hn : 1 ≤ n) : Cn n ≃L[ℝ] ChartSpace n :=
  (cnToChartLinearEquiv hn).toContinuousLinearEquiv

/-- Standard `2n`-element `ℝ`-basis of `ChartSpace n` (`n ≥ 1`). -/
noncomputable def chartSpaceBasis {n : ℕ} (hn : 1 ≤ n) :
    Module.Basis (Fin (2 * n)) ℝ (ChartSpace n) :=
  Module.Basis.ofEquivFun
    { toFun := fun v μ => chartCoordCLM n μ v
      map_add' := fun v₁ v₂ => funext fun μ => (chartCoordCLM n μ).map_add v₁ v₂
      map_smul' := fun c v => funext fun μ => (chartCoordCLM n μ).map_smul c v
      invFun := fun f =>
        (WithLp.toLp 2 (fun α : Fin (2 * n - 1) => f ⟨α.val, by omega⟩),
          f ⟨2 * n - 1, by omega⟩)
      left_inv := fun ⟨x, r⟩ => by
        apply Prod.ext
        · apply PiLp.ext
          intro α
          have hα : α.val < 2 * n - 1 := α.isLt
          simp [chartCoordCLM, hα]
        · simp [chartCoordCLM]
      right_inv := fun f => by
        funext μ
        by_cases hμ : μ.val < 2 * n - 1
        · simp [chartCoordCLM, hμ]
        · have hμlt := μ.isLt
          have heq : μ = ⟨2 * n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]
          simp [chartCoordCLM] }

/-- Endomorphism `D(cnToChartCLE ∘ Φ⁻¹)(y) : ChartSpace n →L[ℝ] ChartSpace n`. -/
noncomputable def chartEndo {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (y : ChartSpace n) : ChartSpace n →L[ℝ] ChartSpace n :=
  ((cnToChartCLE S.hn : Cn n →L[ℝ] ChartSpace n)).comp (fderiv ℝ chart.Φinv y)

/-- Signed Jacobian determinant `det DΦ⁻¹(y)` (in standard real coordinates). -/
noncomputable def chartSignedDet {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (y : ChartSpace n) : ℝ :=
  LinearMap.det (chartEndo S chart y).toLinearMap

/-- Absolute Jacobian determinant `|det DΦ⁻¹(y)|`. -/
noncomputable def chartJacobianDet {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (y : ChartSpace n) : ℝ :=
  |chartSignedDet S chart y|

/-- Chart volume density `κ_𝒱(y) = κ_g(Φ⁻¹(y)) |det DΦ⁻¹(y)|` (`pde:conv:W5-chart-identification`). -/
noncomputable def kappaChart {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (y : ChartSpace n) : ℝ :=
  S.kappa (chart.Φinv y) * chartJacobianDet S chart y

/-- Minimum `κ_min = min_{Φ(closure V)} κ_𝒱` (`pde:conv:W5-chart-identification`). -/
noncomputable def kappaMin {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) : ℝ :=
  sInf (kappaChart S chart '' (chart.Φ '' closure chart.V))

/-- Maximum `κ_max = max_{Φ(closure V)} κ_𝒱` (`pde:conv:W5-chart-identification`). -/
noncomputable def kappaMax {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) : ℝ :=
  sSup (kappaChart S chart '' (chart.Φ '' closure chart.V))

theorem chartSignedDet_ne_zero {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    chartSignedDet S chart y ≠ 0 := by
  set z := chart.Φinv y
  have hz : z ∈ chart.W := chart.mapsTo_Φinv hy
  have hdiffΦ : DifferentiableAt ℝ chart.Φ z :=
    (chart.smooth_Φ.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hz)
  have hdiffΦinv : DifferentiableAt ℝ chart.Φinv y :=
    (chart.smooth_Φinv.differentiableOn (by simp)).differentiableAt (chart.isOpen_image.mem_nhds hy)
  have hev : (chart.Φ ∘ chart.Φinv) =ᶠ[nhds y] (fun x => x) := by
    filter_upwards [chart.isOpen_image.mem_nhds hy] with y' hy'
    exact chart.right_inv hy'
  have hcomp : (fderiv ℝ chart.Φ z).comp (fderiv ℝ chart.Φinv y) =
      ContinuousLinearMap.id ℝ (ChartSpace n) := by
    rw [← fderiv_comp y hdiffΦ hdiffΦinv, hev.fderiv_eq, fderiv_fun_id]
  let e := cnToChartCLE S.hn
  let A : ChartSpace n →L[ℝ] ChartSpace n :=
    (fderiv ℝ chart.Φ z).comp (e.symm : ChartSpace n →L[ℝ] Cn n)
  have hAB : A.toLinearMap.comp (chartEndo S chart y).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun T : ChartSpace n →L[ℝ] ChartSpace n => T v) hcomp
    simpa [A, chartEndo, e, ContinuousLinearMap.comp_apply] using hv
  have hdet := congrArg LinearMap.det hAB
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro h0
  rw [chartSignedDet] at h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem chartJacobianDet_pos {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    0 < chartJacobianDet S chart y :=
  abs_pos.mpr (chartSignedDet_ne_zero S chart hy)

theorem kappaChart_pos {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    0 < kappaChart S chart y :=
  mul_pos (S.kappa_pos (chart.W_sub (chart.mapsTo_Φinv hy))) (chartJacobianDet_pos S chart hy)

theorem contDiffOn_chartSignedDet {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ContDiffOn ℝ ∞ (chartSignedDet S chart) (chart.Φ '' chart.W) := by
  let b := chartSpaceBasis S.hn
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ chart.Φinv) (chart.Φ '' chart.W) :=
    chart.smooth_Φinv.fderiv_of_isOpen chart.isOpen_image le_rfl
  have hentry : ∀ i j : Fin (2 * n),
      ContDiffOn ℝ ∞ (fun y => LinearMap.toMatrix b b (chartEndo S chart y).toLinearMap i j)
        (chart.Φ '' chart.W) := by
    intro i j
    have heq : (fun y => LinearMap.toMatrix b b (chartEndo S chart y).toLinearMap i j) =
        fun y => ((chartCoordCLM n i).comp (cnToChartCLE S.hn : Cn n →L[ℝ] ChartSpace n))
          (fderiv ℝ chart.Φinv y (b j)) := by
      funext y
      simp [LinearMap.toMatrix_apply, b, chartSpaceBasis, chartEndo]
    rw [heq]
    exact ((chartCoordCLM n i).comp (cnToChartCLE S.hn : Cn n →L[ℝ] ChartSpace n)).contDiff.comp_contDiffOn
      (hfderiv.clm_apply contDiffOn_const)
  have hdet : (chartSignedDet S chart) =
      fun y => ∑ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin (2 * n), LinearMap.toMatrix b b (chartEndo S chart y).toLinearMap (σ j) j := by
    funext y
    rw [chartSignedDet, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hentry (σ j) j)

/-- Smoothness of `κ_𝒱` on `Φ(W)` (`pde:conv:W5-chart-identification`). -/
theorem contDiffOn_kappaChart {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ContDiffOn ℝ ∞ (kappaChart S chart) (chart.Φ '' chart.W) := by
  have hk : ContDiffOn ℝ ∞ (fun y => S.kappa (chart.Φinv y)) (chart.Φ '' chart.W) :=
    S.contDiffOn_kappa.comp chart.smooth_Φinv (chart.mapsTo_Φinv.mono_right chart.W_sub)
  have hsq : ContDiffOn ℝ ∞ (fun y => (chartSignedDet S chart y) ^ 2) (chart.Φ '' chart.W) := by
    simpa [sq] using (contDiffOn_chartSignedDet S chart).mul (contDiffOn_chartSignedDet S chart)
  have hj : ContDiffOn ℝ ∞ (chartJacobianDet S chart) (chart.Φ '' chart.W) := by
    have heq : chartJacobianDet S chart = fun y => Real.sqrt ((chartSignedDet S chart y) ^ 2) := by
      funext y
      exact (Real.sqrt_sq_eq_abs _).symm
    rw [heq]
    intro y hy
    exact (Real.contDiffAt_sqrt (sq_pos_of_ne_zero (chartSignedDet_ne_zero S chart hy)).ne').comp_contDiffWithinAt
      y (hsq y hy)
  exact hk.mul hj

/-- Bounds `0 < κ_min ≤ κ_𝒱(y) ≤ κ_max` on `Φ(closure V)` (`pde:conv:W5-chart-identification`). -/
theorem kappaMin_pos {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    0 < kappaMin S chart := by
  let K := chart.Φ '' closure chart.V
  have hK_sub : K ⊆ chart.Φ '' chart.W := Set.image_mono chart.clV_sub_W
  have hK_comp : IsCompact (kappaChart S chart '' K) :=
    chart.isCompact_image_clV.image_of_continuousOn
      ((contDiffOn_kappaChart S chart).continuousOn.mono hK_sub)
  have hK_ne : (kappaChart S chart '' K).Nonempty :=
    ⟨kappaChart S chart (chart.Φ z₀),
      Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (subset_closure chart.z₀_mem_V))⟩
  obtain ⟨y, hyK, hy_eq⟩ := hK_comp.sInf_mem hK_ne
  change 0 < sInf (kappaChart S chart '' K)
  rw [← hy_eq]
  exact kappaChart_pos S chart (hK_sub hyK)

theorem kappaMin_le_kappaChart {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' closure chart.V) :
    kappaMin S chart ≤ kappaChart S chart y := by
  let K := chart.Φ '' closure chart.V
  have hK_sub : K ⊆ chart.Φ '' chart.W := Set.image_mono chart.clV_sub_W
  have hK_comp : IsCompact (kappaChart S chart '' K) :=
    chart.isCompact_image_clV.image_of_continuousOn
      ((contDiffOn_kappaChart S chart).continuousOn.mono hK_sub)
  exact csInf_le hK_comp.bddBelow (Set.mem_image_of_mem _ hy)

theorem kappaChart_le_kappaMax {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' closure chart.V) :
    kappaChart S chart y ≤ kappaMax S chart := by
  let K := chart.Φ '' closure chart.V
  have hK_sub : K ⊆ chart.Φ '' chart.W := Set.image_mono chart.clV_sub_W
  have hK_comp : IsCompact (kappaChart S chart '' K) :=
    chart.isCompact_image_clV.image_of_continuousOn
      ((contDiffOn_kappaChart S chart).continuousOn.mono hK_sub)
  exact le_csSup hK_comp.bddAbove (Set.mem_image_of_mem _ hy)

end ChartDensity

end Catlin.C87

import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Calculus.ChangeOfVariables

/-!
# Catlin.Cited.ChangeOfVariables

Blueprint leaf `found:change-of-variables`: Change of variables for $C^1$ diffeomorphisms
(Rudin, *Real and Complex Analysis*, Theorem 7.26), backed by
`Catlin.Standard.Calculus.ChangeOfVariables` and Mathlib's Jacobian integration library
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` et al.).

Provides `Catlin.Cited.changeOfVariables` (blueprint `found:change-of-variables`) together with
ergonomic companion projections (`changeOfVariables_*`) tailored for the downstream callers:
- `pde:conv:W5-chart-identification` (cross-space equivalences `Cn n ≃L[ℝ] ChartSpace n`),
- `pde:lem:W5-coeff-class` and `pde:lem:ibp` (weighted `withDensity` and product-norm equivalences),
- `c83:aux:W9-slice-diffeo` (global-on-injective `invFunOn`, $L^2$ pushforward, product maps),
- `c87:aux:W8-permute` (linear isometries and continuous linear equivalences).
-/

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open MeasureTheory

namespace Catlin.Cited

/-! ### Main Cited Theorem (`found:change-of-variables`) -/

/--
[found:change-of-variables]
**Change of variables for $C^1$ diffeomorphisms** (Rudin, *Real and Complex Analysis*, Theorem 7.26).

Let $W, W' \subseteq \mathbb{R}^N$ be open sets and let $\Phi : W \to W'$ be a $C^1$
diffeomorphism with $C^1$ inverse $\Psi : W' \to W$. Then $\Phi(W) = W'$, and for Lebesgue
measure $\lambda = \mathrm{volume}$ on $\mathbb{R}^N$:
1. For every $F : \mathbb{R}^N \to \mathbb{R}_{\ge 0}^\infty$ (no measurability required),
   $$\int_W F(x)\,d\lambda(x) = \int_{W'} F(\Psi(y))\,|\det D\Psi(y)|\,d\lambda(y).$$
2. For every $F : \mathbb{R}^N \to \mathbb{R}$, $F$ is integrable on $W$ iff
   $y \mapsto F(\Psi(y))\,|\det D\Psi(y)|$ is integrable on $W'$, and
   $$\int_W F(x)\,d\lambda(x) = \int_{W'} F(\Psi(y))\,|\det D\Psi(y)|\,d\lambda(y).$$
3. For every $F : \mathbb{R}^N \to \mathbb{C}$, $F$ is integrable on $W$ iff
   $y \mapsto F(\Psi(y))\,|\det D\Psi(y)|$ is integrable on $W'$, and
   $$\int_W F(x)\,d\lambda(x) = \int_{W'} F(\Psi(y))\,|\det D\Psi(y)|\,d\lambda(y).$$
-/
theorem changeOfVariables
    {N : ℕ} {W W' : Set (EuclideanSpace ℝ (Fin N))}
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : ContDiffOn ℝ 1 Φ W) (hΨ : ContDiffOn ℝ 1 Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y) :
    (Φ '' W = W') ∧
    (∀ F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞,
      ∫⁻ x in W, F x =
        ∫⁻ y in W', ENNReal.ofReal |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| * F (Ψ y)) ∧
    (∀ F : EuclideanSpace ℝ (Fin N) → ℝ,
      (IntegrableOn F W ↔
        IntegrableOn (fun y => F (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) W') ∧
      ∫ x in W, F x =
        ∫ y in W', F (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) ∧
    (∀ F : EuclideanSpace ℝ (Fin N) → ℂ,
      (IntegrableOn F W ↔
        IntegrableOn
          (fun y => F (Ψ y) * ((|LinearMap.det (fderiv ℝ Ψ y).toLinearMap| : ℝ) : ℂ)) W') ∧
      ∫ x in W, F x =
        ∫ y in W', F (Ψ y) * ((|LinearMap.det (fderiv ℝ Ψ y).toLinearMap| : ℝ) : ℂ)) := by
  have _ := hΦ
  have hΨ_diff : DifferentiableOn ℝ Ψ W' := hΨ.differentiableOn one_ne_zero
  have hImg : Φ '' W = W' :=
    (Catlin.Standard.Calculus.ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).1
  refine ⟨hImg, ?_, ?_, ?_⟩
  · intro F
    simpa [hImg] using
      Catlin.Standard.Calculus.ChangeOfVariables.lintegral_eq_lintegral_inv
        (volume : Measure (EuclideanSpace ℝ (Fin N)))
        hW' hΨ_diff hMapsΦ hMapsΨ hLeft hRight hW.measurableSet Set.Subset.rfl F
  · intro F
    constructor
    · have hiff :=
        Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_iff_integrableOn_inv
          (volume : Measure (EuclideanSpace ℝ (Fin N)))
          hW' hΨ_diff hMapsΦ hMapsΨ hLeft hRight hW.measurableSet Set.Subset.rfl F
      rw [hImg] at hiff
      simpa [smul_eq_mul, mul_comm] using hiff
    · simpa [hImg] using
        Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_inv_real
          (volume : Measure (EuclideanSpace ℝ (Fin N)))
          hW' hΨ_diff hMapsΦ hMapsΨ hLeft hRight hW.measurableSet Set.Subset.rfl F
  · intro F
    constructor
    · have hiff :=
        Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_iff_integrableOn_inv
          (volume : Measure (EuclideanSpace ℝ (Fin N)))
          hW' hΨ_diff hMapsΦ hMapsΨ hLeft hRight hW.measurableSet Set.Subset.rfl F
      rw [hImg] at hiff
      simpa [Complex.real_smul, mul_comm] using hiff
    · simpa [hImg] using
        Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_inv_complex
          (volume : Measure (EuclideanSpace ℝ (Fin N)))
          hW' hΨ_diff hMapsΦ hMapsΨ hLeft hRight hW.measurableSet Set.Subset.rfl F

/-! ### Companion Projections on Arbitrary Finite-Dimensional Haar Spaces -/

section SameSpaceCompanions

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem changeOfVariables_lintegral
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μ =
      ∫⁻ y in Φ '' S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| * Ffn (Ψ y) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_eq_lintegral_inv
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_lintegral_ofReal
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (Ffn x) ∂μ =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal (Ffn (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_ofReal_eq_lintegral_inv
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_integrableOn_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μ ↔
      IntegrableOn (fun y => |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| • Ffn (Ψ y)) (Φ '' S) μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_iff_integrableOn_inv
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_bochner
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| • Ffn (Ψ y) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_inv
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_real
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, Ffn (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_inv_real
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_complex
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, Ffn (Ψ y) * ((|LinearMap.det (fderiv ℝ Ψ y).toLinearMap| : ℝ) : ℂ) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_inv_complex
    μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_image_lintegral
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (G : E → ℝ≥0∞) :
    ∫⁻ y in Φ '' S, G y ∂μ =
      ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * G (Φ x) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_image_eq_lintegral_of_open
    μ hW hΦ hSW hS hInj G

theorem changeOfVariables_image_lintegral_ofReal
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (G : E → ℝ) :
    ∫⁻ y in Φ '' S, ENNReal.ofReal (G y) ∂μ =
      ∫⁻ x in S, ENNReal.ofReal (G (Φ x) * |LinearMap.det (fderiv ℝ Φ x).toLinearMap|) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_ofReal_image_eq_lintegral_of_open
    μ hW hΦ hSW hS hInj G

theorem changeOfVariables_image_integrableOn_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (Ffn : E → G) :
    IntegrableOn Ffn (Φ '' S) μ ↔
      IntegrableOn (fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap| • Ffn (Φ x)) S μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_image_iff_of_open
    μ hW hΦ hSW hS hInj Ffn

theorem changeOfVariables_image_bochner
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (Ffn : E → G) :
    ∫ y in Φ '' S, Ffn y ∂μ =
      ∫ x in S, |LinearMap.det (fderiv ℝ Φ x).toLinearMap| • Ffn (Φ x) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_image_eq_integral_of_open
    μ hW hΦ hSW hS hInj Ffn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem changeOfVariables_abs_det_fderiv_inv
    {W W' : Set E} {Φ Ψ : E → E}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : DifferentiableOn ℝ Φ W) (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {x : E} (hx : x ∈ W) :
    |LinearMap.det (fderiv ℝ Ψ (Φ x)).toLinearMap| =
      |LinearMap.det (fderiv ℝ Φ x).toLinearMap|⁻¹ :=
  Catlin.Standard.Calculus.ChangeOfVariables.abs_det_fderiv_inv_of_diffeo
    hW hW' hΦ hΨ hMapsΦ hLeft hRight hx

/-! ### Global-on-Injective Maps via `Function.invFunOn` (`c83:aux:W9-slice-diffeo`) -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem changeOfVariables_invFunOn_diffeo {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x)) :
    IsOpen (Φ '' W) ∧
      ContDiffOn ℝ r (Function.invFunOn Φ W) (Φ '' W) ∧
      Set.MapsTo (Function.invFunOn Φ W) (Φ '' W) W ∧
      (∀ x ∈ W, Function.invFunOn Φ W (Φ x) = x) ∧
      (∀ y ∈ Φ '' W, Φ (Function.invFunOn Φ W y) = y) :=
  Catlin.Standard.Calculus.ChangeOfVariables.diffeo_of_contDiffOn_injOn hr hW hΦ hInj hBij

theorem changeOfVariables_invFunOn_lintegral
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μ =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| *
          Ffn (Function.invFunOn Φ W y) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_eq_lintegral_invFunOn
    μ hr hW hΦ hInj hBij hS hSW Ffn

theorem changeOfVariables_invFunOn_integrableOn_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μ ↔
      IntegrableOn
        (fun y => |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| •
          Ffn (Function.invFunOn Φ W y))
        (Φ '' S) μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_iff_integrableOn_invFunOn
    μ hr hW hΦ hInj hBij hS hSW Ffn

theorem changeOfVariables_invFunOn_bochner
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S,
        |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| •
          Ffn (Function.invFunOn Φ W y) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_eq_integral_invFunOn
    μ hr hW hΦ hInj hBij hS hSW Ffn

theorem changeOfVariables_piecewise_invFunOn_lintegral
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hInjΦ : Set.InjOn Φ W)
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {G : Type*} (Ffn : E → G) (H : G → ℝ≥0∞) :
    (∫⁻ y : E,
        (open Classical in if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ) =
      ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * H (Ffn x) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_piecewise_invFunOn_eq
    μ hW hΦ hInjΦ hS hSW Ffn H

theorem changeOfVariables_memLp_two_piecewise_invFunOn_of_abs_det_le
    {G : Type*} [NormedAddCommGroup G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {Λ : ℝ} (hDet : ∀ x ∈ S, |LinearMap.det (fderiv ℝ Φ x).toLinearMap| ≤ Λ)
    {Ffn : E → G} (hF_L2 : MemLp Ffn 2 μ) :
    let g : E → G :=
      open Classical in fun y => if y ∈ Φ '' S then Ffn (Function.invFunOn Φ S y) else 0
    MemLp g 2 μ ∧
      (∫⁻ y : E, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal Λ * ∫⁻ x in S, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.memLp_two_piecewise_invFunOn_of_abs_det_le
    μ hr hW hΦ hInj hBij hS hSW hDet hF_L2

end SameSpaceCompanions

/-! ### Cross-Space Equivalences & `withDensity` (`pde:conv:W5-chart-identification`, `pde:lem:W5-coeff-class`, `pde:lem:ibp`) -/

section CrossSpaceCompanions

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem changeOfVariables_equiv_lintegral
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μE =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| *
          Ffn (Ψ y) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_equiv_eq_lintegral_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_equiv_integrableOn_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μE ↔
      IntegrableOn
        (fun y =>
          |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| • Ffn (Ψ y))
        (Φ '' S) μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_equiv_iff_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_equiv_bochner
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| • Ffn (Ψ y) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_equiv_eq_integral_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_equiv_real
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        Ffn (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_equiv_eq_integral_inv_real
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_equiv_complex
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        Ffn (Ψ y) * ((|LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| : ℝ) : ℂ) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_equiv_eq_integral_inv_complex
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW Ffn

theorem changeOfVariables_withDensity_equiv_lintegral
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal
            (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) *
          Ffn (Ψ y) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_withDensity_equiv_eq_lintegral_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas Ffn

theorem changeOfVariables_withDensity_equiv_integrableOn_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → G) :
    IntegrableOn Ffn S (μE.withDensity fun z => ENNReal.ofReal (κ z)) ↔
      IntegrableOn
        (fun y =>
          (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) •
            Ffn (Ψ y))
        (Φ '' S) μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas hκ_nonneg Ffn

theorem changeOfVariables_withDensity_equiv_bochner
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) •
          Ffn (Ψ y) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas hκ_nonneg Ffn

theorem changeOfVariables_withDensity_equiv_real
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        Ffn (Ψ y) *
          (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_real
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas hκ_nonneg Ffn

theorem changeOfVariables_withDensity_equiv_complex
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        Ffn (Ψ y) *
          ((κ (Ψ y) *
            |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| : ℝ) : ℂ) ∂μF :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
    e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas hκ_nonneg Ffn

end CrossSpaceCompanions

/-! ### Measure-Preserving Helpers for Real Inner-Product Spaces & Chart Products -/

theorem changeOfVariables_measurePreserving_prod_of_norm_sq
    {E U V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (e : E ≃L[ℝ] (U × V)) (he : ∀ v : E, ‖(e v).1‖ ^ 2 + ‖(e v).2‖ ^ 2 = ‖v‖ ^ 2) :
    MeasurePreserving e (volume : Measure E) (volume : Measure (U × V)) :=
  Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq e he

theorem changeOfVariables_measurePreserving_of_norm_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (he : ∀ v : E, ‖e v‖ = ‖v‖) :
    MeasurePreserving e (volume : Measure E) (volume : Measure F) :=
  Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_of_norm_eq e he

/-! ### Product Maps & Linear / Isometric Equivalences (`c83:aux:W9-slice-diffeo`, `c87:aux:W8-permute`) -/

section ProductAndLinearCompanions

theorem changeOfVariables_prod_lintegral
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂)
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : ContDiffOn ℝ 1 Φ₁ W₁) (hΦ₂ : ContDiffOn ℝ 1 Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ W₁) (hInj₂ : Set.InjOn Φ₂ W₂)
    (hBij₁ : ∀ x ∈ W₁, Function.Bijective (fderiv ℝ Φ₁ x))
    (hBij₂ : ∀ y ∈ W₂, Function.Bijective (fderiv ℝ Φ₂ y))
    {G : E₁ → E₂ → ℝ≥0∞}
    (hG : AEMeasurable (fun p : E₁ × E₂ => G p.1 p.2)
      ((μ₁.prod μ₂).restrict ((Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂)))) :
    ∫⁻ a in Φ₁ '' S₁, ∫⁻ b in Φ₂ '' S₂, G a b ∂μ₂ ∂μ₁ =
      ∫⁻ x in S₁, ∫⁻ y in S₂,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ x).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ y).toLinearMap| *
          G (Φ₁ x) (Φ₂ y) ∂μ₂ ∂μ₁ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_prod_image_eq_lintegral_abs_det_fderiv_mul
    μ₁ μ₂ hW₁ hW₂ hΦ₁ hΦ₂ hS₁_meas hS₂_meas hS₁_sub hS₂_sub hInj₁ hInj₂ hBij₁ hBij₂ hG

theorem changeOfVariables_prod_bochner
    {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂)
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ S₁) (hInj₂ : Set.InjOn Φ₂ S₂)
    (Ffn : E₁ × E₂ → G) :
    ∫ q in (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂), Ffn q ∂(μ₁.prod μ₂) =
      ∫ p in S₁ ×ˢ S₂,
        (|LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
          |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap|) • Ffn (Φ₁ p.1, Φ₂ p.2) ∂(μ₁.prod μ₂) :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_image_prodMap_eq_integral_of_open
    μ₁ μ₂ hW₁ hW₂ hΦ₁ hΦ₂ hS₁_meas hS₂_meas hS₁_sub hS₂_sub hInj₁ hInj₂ Ffn

theorem changeOfVariables_continuousLinearEquiv_lintegral
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (G : E → ℝ≥0∞) :
    ∫⁻ y in e '' S, G y ∂μ =
      ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| * ∫⁻ x in S, G (e x) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_image_continuousLinearEquiv μ e hS G

theorem changeOfVariables_continuousLinearEquiv_integrableOn_iff
    {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (Ffn : E → G) :
    IntegrableOn Ffn (e '' S) μ ↔
      IntegrableOn (fun x => |LinearMap.det (e : E →ₗ[ℝ] E)| • Ffn (e x)) S μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_image_continuousLinearEquiv_iff μ e hS Ffn

theorem changeOfVariables_continuousLinearEquiv_bochner
    {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (Ffn : E → G) :
    ∫ y in e '' S, Ffn y ∂μ =
      |LinearMap.det (e : E →ₗ[ℝ] E)| • ∫ x in S, Ffn (e x) ∂μ :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_image_continuousLinearEquiv μ e hS Ffn

theorem changeOfVariables_linearIsometryEquiv_lintegral
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (G : F → ℝ≥0∞) :
    ∫⁻ y in e '' S, G y = ∫⁻ x in S, G (e x) :=
  Catlin.Standard.Calculus.ChangeOfVariables.lintegral_image_linearIsometryEquiv e S G

theorem changeOfVariables_linearIsometryEquiv_integrableOn_iff
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (Ffn : F → G) :
    IntegrableOn Ffn (e '' S) ↔ IntegrableOn (fun x => Ffn (e x)) S :=
  Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_image_linearIsometryEquiv_iff e S Ffn

theorem changeOfVariables_linearIsometryEquiv_bochner
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (Ffn : F → G) :
    ∫ y in e '' S, Ffn y = ∫ x in S, Ffn (e x) :=
  Catlin.Standard.Calculus.ChangeOfVariables.integral_image_linearIsometryEquiv e S Ffn

theorem changeOfVariables_abs_det_linearIsometryEquiv
    {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (e : E →ₗ[ℝ] E)| = 1 :=
  Catlin.Standard.Calculus.ChangeOfVariables.abs_det_linearIsometryEquiv e

end ProductAndLinearCompanions

end Catlin.Cited

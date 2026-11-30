import Catlin.Standard.Calculus.MeanValue

/-!
# Mean value inequality on convex sets (`found:mean-value`)

Canonical formalization of textbook leaf `found:mean-value` (Dieudonné, *Foundations of Modern
Analysis*, (8.5.1), Chapter W8 Foundations) in `Catlin.Cited.meanValue`, backed by
`Catlin.Standard.Calculus.MeanValue`.

* `Catlin.Cited.meanValue` (`[found:mean-value]`): combines the convex Lipschitz bound
  `‖f x - f y‖ ≤ K * ‖x - y‖` for `f ∈ C¹(G; F)` on an open convex set `G` with the `C¹`-curve
  bound `‖f (γ 1) - f (γ 0)‖ ≤ (sup_t ‖Df(γ t)‖) * ∫_0^1 ‖γ'(t)‖ dt` on any open set `G`.
* Ergonomic specializations for downstream Chapter W8 users (`c87:aux:W8-taylor`,
  `c87:aux:W8-collar-levi`, `c87:aux:W8-ball`, `c87:aux:W8-collar-dist`):
  - Convex `DifferentiableAt` / `DifferentiableOn` / `ball` / `closedBall` / real / holomorphic
    variants without requiring `IsOpen` or `C¹`;
  - Segment and ray directional bounds (`meanValue_fderiv_ray`, `meanValue_fderiv_complex_ray`,
    `meanValue_segment`, `meanValue_curve_hasDerivWithin_integral`) for `BallLemma`;
  - 1D fencing bounds (`meanValue_1d_lower`, `meanValue_1d_lower_hasDerivAt`,
    `meanValue_1d_upper`) for `CollarDist`;
  - `Cn n` Wirtinger convex Lipschitz and `dAt` / `leviAt` Cauchy-Schwarz bounds
    (`meanValue_wirtinger`, `meanValue_wirtinger_real`, `meanValue_dAt_sub_le`,
    `meanValue_leviAt_sub_le`) for `TaylorBounds` and `CollarLevi`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin
open Catlin.Standard.Calculus.MeanValue

namespace Catlin.Cited

/-- [found:mean-value] Mean value inequality on convex sets and along `C¹` curves.
Let `G ⊆ E` be open and `f ∈ C¹(G; F)` (`ContDiffOn ℝ 1 f G`):
1. If `G` is convex and `‖fderiv ℝ f x‖ ≤ K` for all `x ∈ G`, then
   `‖f x - f y‖ ≤ K * ‖x - y‖` for all `x, y ∈ G`.
2. More generally (without convexity of `G`), if `γ : [0, 1] → G` is `C¹`
   (`ContDiffOn ℝ 1 γ (Set.Icc 0 1)` with `Set.MapsTo γ (Set.Icc 0 1) G`), then
   `‖f (γ 1) - f (γ 0)‖ ≤ (sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc 0 1)) * ∫ t in 0..1, ‖deriv γ t‖`.
Reference: Dieudonné, *Foundations of Modern Analysis*, (8.5.1). -/
theorem meanValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : ContDiffOn ℝ 1 f G) :
    (Convex ℝ G → ∀ {K : ℝ}, (∀ x ∈ G, ‖fderiv ℝ f x‖ ≤ K) →
      ∀ x ∈ G, ∀ y ∈ G, ‖f x - f y‖ ≤ K * ‖x - y‖) ∧
    (∀ {γ : ℝ → E}, ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1) → Set.MapsTo γ (Set.Icc (0 : ℝ) 1) G →
      ‖f (γ 1) - f (γ 0)‖ ≤
        sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc (0 : ℝ) 1) *
          ∫ t in (0 : ℝ)..1, ‖deriv γ t‖) := by
  refine ⟨?_, ?_⟩
  · intro hconv K hK x hx y hy
    exact norm_sub_le_of_norm_fderiv_le_of_isOpen hG hconv (hf.differentiableOn one_ne_zero)
      hK hx hy
  · intro γ hγ hγ_maps
    exact norm_sub_le_sSup_mul_integral_deriv_of_contDiffOn hG hf hγ hγ_maps

/-- Part 1 of `Catlin.Cited.meanValue`: Lipschitz bound on an open convex set. -/
theorem meanValue_convex_part
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) (hconv : Convex ℝ G) {f : E → F} (hf : ContDiffOn ℝ 1 f G)
    {K : ℝ} (hK : ∀ x ∈ G, ‖fderiv ℝ f x‖ ≤ K) {x y : E} (hx : x ∈ G) (hy : y ∈ G) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  (meanValue hG hf).1 hconv hK x hx y hy

/-- Part 2 of `Catlin.Cited.meanValue`: `C¹`-curve bound with `sSup` along `[0, 1]`. -/
theorem meanValue_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : ContDiffOn ℝ 1 f G)
    {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) G) :
    ‖f (γ 1) - f (γ 0)‖ ≤
      sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc (0 : ℝ) 1) *
        ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
  (meanValue hG hf).2 hγ hγ_maps

/-- Explicit-constant curve bound on `[a, b]` (`a ≤ b`) for a differentiable map on an open set. -/
theorem meanValue_curve_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : DifferentiableOn ℝ f G)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hγ_maps : Set.MapsTo γ (Set.Icc a b) G)
    {K : ℝ} (hK : ∀ t ∈ Set.Icc a b, ‖fderiv ℝ f (γ t)‖ ≤ K) :
    ‖f (γ b) - f (γ a)‖ ≤ K * ∫ t in a..b, ‖deriv γ t‖ :=
  norm_sub_le_mul_integral_deriv_of_contDiffOn hG hf hab hγ hγ_maps hK

/-- Specialization of `Catlin.Cited.meanValue` to `ℝ^N → ℝ^k` (`EuclideanSpace ℝ`). -/
theorem meanValue_euclidean {N k : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin N))} (hG : IsOpen G)
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)} (hf : ContDiffOn ℝ 1 f G) :
    (Convex ℝ G → ∀ {K : ℝ}, (∀ x ∈ G, ‖fderiv ℝ f x‖ ≤ K) →
      ∀ x ∈ G, ∀ y ∈ G, ‖f x - f y‖ ≤ K * ‖x - y‖) ∧
    (∀ {γ : ℝ → EuclideanSpace ℝ (Fin N)},
      ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1) → Set.MapsTo γ (Set.Icc (0 : ℝ) 1) G →
      ‖f (γ 1) - f (γ 0)‖ ≤
        sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc (0 : ℝ) 1) *
          ∫ t in (0 : ℝ)..1, ‖deriv γ t‖) :=
  meanValue hG hf

/-! ### Convex differentiable, ball, and linear-perturbation companions -/

/-- Convex mean value inequality using `fderivWithin` over `𝕜` (`ℝ` or `ℂ`), not requiring `IsOpen`. -/
theorem meanValue_convex
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : DifferentiableOn 𝕜 f s)
    {K : ℝ} (hK : ∀ x ∈ s, ‖fderivWithin 𝕜 f s x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderivWithin_le hs hf hK hx hy

/-- Convex mean value inequality using `fderiv` at every point of `s` (over `𝕜 = ℝ` or `ℂ`). -/
theorem meanValue_convex_fderiv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x)
    {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le hs hf hK hx hy

/-- Open-convex mean value inequality using `DifferentiableOn` and `fderiv` (over `𝕜 = ℝ` or `ℂ`). -/
theorem meanValue_convex_open
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {f : E → F}
    (hf : DifferentiableOn 𝕜 f s) {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le_of_isOpen hs_open hs_conv hf hK hx hy

/-- Real-valued convex mean value inequality (`|f x - f y| ≤ K * ‖x - y‖`). -/
theorem meanValue_convex_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_le hs hf hK hx hy

/-- Open-convex real-valued mean value inequality (`|f x - f y| ≤ K * ‖x - y‖`). -/
theorem meanValue_convex_open_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {f : E → ℝ}
    (hf : DifferentiableOn ℝ f s) {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_le_of_isOpen hs_open hs_conv hf hK hx hy

/-- Linear-perturbation mean value inequality on a convex set:
`‖f x - f y - φ (x - y)‖ ≤ K * ‖x - y‖`. -/
theorem meanValue_convex_sub_clm
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x)
    (φ : E →L[𝕜] F) {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x - φ‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y - φ (x - y)‖ ≤ K * ‖x - y‖ :=
  norm_sub_sub_clm_le_of_norm_fderiv_le hs hf φ hK hx hy

/-- Mean value inequality on an open ball `Metric.ball x₀ R` (over `𝕜 = ℝ` or `ℂ`). -/
theorem meanValue_ball
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {x₀ : E} {R : ℝ} {f : E → F} (hf : DifferentiableOn 𝕜 f (Metric.ball x₀ R))
    {K : ℝ} (hK : ∀ x ∈ Metric.ball x₀ R, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_ball hf hK hx hy

/-- Real-valued mean value inequality on `Metric.ball x₀ R`. -/
theorem meanValue_ball_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {R : ℝ} {f : E → ℝ} (hf : DifferentiableOn ℝ f (Metric.ball x₀ R))
    {K : ℝ} (hK : ∀ x ∈ Metric.ball x₀ R, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_ball hf hK hx hy

/-- Mean value inequality on `Metric.closedBall x₀ R` (over `𝕜 = ℝ` or `ℂ`). -/
theorem meanValue_closedBall
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {x₀ : E} {R : ℝ} {f : E → F} (hf : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt 𝕜 f x)
    {K : ℝ} (hK : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_closedBall hf hK hx hy

/-- Real-valued mean value inequality on `Metric.closedBall x₀ R`. -/
theorem meanValue_closedBall_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {R : ℝ} {f : E → ℝ} (hf : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ f x)
    {K : ℝ} (hK : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_closedBall hf hK hx hy

/-! ### Segment, ray, integral, and 1D fencing companions -/

/-- Segment mean value bound on `[a, b]` using `HasDerivWithinAt`. -/
theorem meanValue_segment
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ C) :
    ∀ t ∈ Set.Icc a b, ‖g t - g a‖ ≤ C * (t - a) :=
  norm_sub_le_of_hasDerivWithinAt_Icc_le hg hC

/-- Segment endpoint bound on `[a, b]` (`a ≤ b`). -/
theorem meanValue_segment_endpoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} (hab : a ≤ b) {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ C) :
    ‖g b - g a‖ ≤ C * (b - a) :=
  norm_sub_endpoint_le_of_hasDerivWithinAt_Icc_le hab hg hC

/-- Segment mean value bound on `[0, 1]`: `‖g 1 - g 0‖ ≤ C`. -/
theorem meanValue_segment_01
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t)
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C :=
  norm_sub_le_of_hasDerivWithinAt_Icc_01_le hg hC

/-- General curve fencing inequality: `‖g t - g a‖ ≤ ∫ s in a..t, B' s`. -/
theorem meanValue_curve_hasDerivWithin_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → F} {B' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt g (g' t) (Set.Ici t) t)
    (hB' : ContinuousOn B' (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ B' t) :
    ∀ t ∈ Set.Icc a b, ‖g t - g a‖ ≤ ∫ s in a..t, B' s :=
  norm_sub_le_integral_of_hasDerivWithinAt_right hab hg hg' hB' hbound

/-- Directional segment bound (`fderiv ℝ`) along `[x, y]`. -/
theorem meanValue_fderiv_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (x + t • (y - x)) (y - x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C :=
  norm_sub_le_of_fderiv_segment_le hf hC

/-- Directional segment bound (`fderiv ℂ`) along `[x, y]`. -/
theorem meanValue_fderiv_complex_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℂ f (x + t • (y - x)) (y - x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C :=
  norm_sub_le_of_fderiv_complex_segment_le hf hC

/-- Directional ray bound (`fderiv ℝ`) from `0` to `w`. -/
theorem meanValue_fderiv_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {w : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (t • w))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (t • w) w‖ ≤ C) :
    ‖f w - f 0‖ ≤ C :=
  norm_sub_zero_le_of_fderiv_ray_le hf hC

/-- Directional ray bound (`fderiv ℂ`) from `0` to `w` (tailored for `BallLemma` part (c)). -/
theorem meanValue_fderiv_complex_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {w : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f (t • w))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℂ f (t • w) w‖ ≤ C) :
    ‖f w - f 0‖ ≤ C :=
  norm_sub_zero_le_of_fderiv_complex_ray_le hf hC

/-- 1D lower fencing bound (`HasDerivWithinAt` on `[a, b]`). -/
theorem meanValue_1d_lower
    {a b c : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ (φ' t) (Set.Icc a b) t)
    (hc : ∀ t ∈ Set.Ico a b, c ≤ φ' t) :
    ∀ t ∈ Set.Icc a b, c * (t - a) ≤ φ t - φ a :=
  mul_sub_le_sub_of_le_hasDerivWithinAt_Icc hφ hc

/-- 1D lower fencing bound (`HasDerivAt` on `[a, b]`, tailored for `CollarDist`). -/
theorem meanValue_1d_lower_hasDerivAt
    {a b c : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hc : ∀ t ∈ Set.Ico a b, c ≤ φ' t) :
    ∀ t ∈ Set.Icc a b, c * (t - a) ≤ φ t - φ a :=
  mul_sub_le_sub_of_le_hasDerivAt_Icc hφ hc

/-- 1D lower fencing bound at the right endpoint (`a ≤ b`, `HasDerivAt` on `[a, b]`). -/
theorem meanValue_1d_lower_endpoint
    {a b c : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hc : ∀ t ∈ Set.Ico a b, c ≤ φ' t) :
    c * (b - a) ≤ φ b - φ a :=
  meanValue_1d_lower_hasDerivAt hφ hc b (Set.right_mem_Icc.mpr hab)

/-- 1D upper fencing bound (`HasDerivWithinAt` on `[a, b]`). -/
theorem meanValue_1d_upper
    {a b C : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ (φ' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, φ' t ≤ C) :
    ∀ t ∈ Set.Icc a b, φ t - φ a ≤ C * (t - a) :=
  sub_le_mul_sub_of_hasDerivWithinAt_Icc_le hφ hC

/-! ### `Cn n` Wirtinger and `dAt` / `leviAt` companions (for `TaylorBounds` and `CollarLevi`) -/

/-- Convex Wirtinger mean value inequality on `Cn n` for complex-valued functions. -/
theorem meanValue_wirtinger
    {n : ℕ} {s : Set (Cn n)} (hs : Convex ℝ s)
    {φ : Cn n → ℂ} (hφ : ∀ u ∈ s, DifferentiableAt ℝ φ u) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j φ u‖ ≤ K)
    (hdzbar : ∀ j : Fin n, ∀ u ∈ s, ‖dzbar j φ u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    ‖φ w - φ w'‖ ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  norm_sub_le_of_wirtinger_le hs hφ hdz hdzbar hw hw'

/-- Open-convex Wirtinger mean value inequality on `Cn n` for complex-valued functions. -/
theorem meanValue_wirtinger_open
    {n : ℕ} {s : Set (Cn n)} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    {φ : Cn n → ℂ} (hφ : DifferentiableOn ℝ φ s) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j φ u‖ ≤ K)
    (hdzbar : ∀ j : Fin n, ∀ u ∈ s, ‖dzbar j φ u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    ‖φ w - φ w'‖ ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  meanValue_wirtinger hs_conv (fun _ hu => hφ.differentiableAt (hs_open.mem_nhds hu))
    hdz hdzbar hw hw'

/-- Convex Wirtinger mean value inequality on `Cn n` for real-valued functions. -/
theorem meanValue_wirtinger_real
    {n : ℕ} {s : Set (Cn n)} (hs : Convex ℝ s)
    {f : Cn n → ℝ} (hf : ∀ u ∈ s, DifferentiableAt ℝ f u) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j (cplx f) u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    |f w - f w'| ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  abs_sub_le_of_dz_le hs hf hdz hw hw'

/-- Open-convex Wirtinger mean value inequality on `Cn n` for real-valued functions. -/
theorem meanValue_wirtinger_real_open
    {n : ℕ} {s : Set (Cn n)} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    {f : Cn n → ℝ} (hf : DifferentiableOn ℝ f s) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j (cplx f) u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    |f w - f w'| ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  meanValue_wirtinger_real hs_conv (fun _ hu => hf.differentiableAt (hs_open.mem_nhds hu))
    hdz hw hw'

/-- Pointwise bound on `dAt φ w t` from coordinate bounds `‖dz a φ w‖ ≤ M`. -/
theorem meanValue_dAt_le {n : ℕ} {φ : Cn n → ℂ} {w : Cn n} {M : ℝ}
    (hM : ∀ a : Fin n, ‖dz a φ w‖ ≤ M) (t : Cn n) :
    ‖dAt φ w t‖ ≤ Real.sqrt n * M * ‖t‖ :=
  norm_dAt_le_of_dz_le hM t

/-- Difference bound on `dAt φ w t - dAt φ w' t` from `‖dz a φ w - dz a φ w'‖ ≤ M`. -/
theorem meanValue_dAt_sub_le {n : ℕ} {φ : Cn n → ℂ} {w w' : Cn n} {M : ℝ}
    (hM : ∀ a : Fin n, ‖dz a φ w - dz a φ w'‖ ≤ M) (t : Cn n) :
    ‖dAt φ w t - dAt φ w' t‖ ≤ Real.sqrt n * M * ‖t‖ :=
  norm_dAt_sub_le_of_dz_sub_le hM t

/-- Pointwise bound on `leviAt φ w s t` from `‖dz a (dzbar b φ) w‖ ≤ M`. -/
theorem meanValue_leviAt_le {n : ℕ} {φ : Cn n → ℂ} {w : Cn n} {M : ℝ}
    (hM : ∀ a b : Fin n, ‖dz a (dzbar b φ) w‖ ≤ M) (s t : Cn n) :
    ‖leviAt φ w s t‖ ≤ (n : ℝ) * M * ‖s‖ * ‖t‖ :=
  norm_leviAt_le_of_dz_dzbar_le hM s t

/-- Difference bound on `leviAt φ w s t - leviAt φ w' s t` from
`‖dz a (dzbar b φ) w - dz a (dzbar b φ) w'‖ ≤ M`. -/
theorem meanValue_leviAt_sub_le {n : ℕ} {φ : Cn n → ℂ} {w w' : Cn n} {M : ℝ}
    (hM : ∀ a b : Fin n, ‖dz a (dzbar b φ) w - dz a (dzbar b φ) w'‖ ≤ M) (s t : Cn n) :
    ‖leviAt φ w s t - leviAt φ w' s t‖ ≤ (n : ℝ) * M * ‖s‖ * ‖t‖ :=
  norm_leviAt_sub_le_of_dz_dzbar_sub_le hM s t

end Catlin.Cited

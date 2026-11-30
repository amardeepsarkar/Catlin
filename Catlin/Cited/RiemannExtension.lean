import Catlin.Standard.Holomorphic.RiemannExtension

/-!
# Catlin.Cited.RiemannExtension

Foundational result `found:riemann-extension` (Chapter W6 Foundations): Riemann removable
singularity theorem with holomorphic parameters.

Proved in full (strictly standard Lean kernel axioms, zero `sorry`, zero custom `axiom`) via the
shared complex-analytic engine in `Catlin.Standard.Holomorphic.RiemannExtension`, combining
Mathlib's one-variable removable singularity theorem (`Complex.differentiableOn_update_limUnder_of_bddAbove`),
the Cauchy integral representation on concentric circles, operator-norm Cauchy estimates, and
differentiation under the parametric interval integral.

## Main declarations

* `Catlin.Cited.riemannExtension`: primary `[found:riemann-extension]` theorem for a bounded
  holomorphic map `g : ℂ × Cn p → F` on `(Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D` (`D ⊆ Cn p` open).
* `Catlin.Cited.riemannExtensionFun`: canonical extension across `{0} × D` via `limUnder (𝓝[≠] 0)`.
* Specializations & variants: `riemannExtension_eqOn`, `riemannExtension_cn`,
  `riemannExtension_scalar`, `riemannExtension_banach`, `riemannExtension_bddAbove`,
  `riemannExtension_local`, `riemannExtension_local_banach`, `riemannExtension_swap`,
  `riemannExtension_unique`, and `riemannExtension_eqOn_of_differentiableOn`.
* Downstream `c87:aux:W6-sheets` (`Catlin/C87/W6a/Sheets.lean`) helpers:
  `riemannExtension_iteratedDeriv_differentiableOn`,
  `riemannExtension_taylorCoeff_differentiableOn`, `riemannExtension_pow_succ_factor`, and
  `riemannExtension_pow_succ_factor_of_norm_le_pow`.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Holomorphic

namespace Catlin.Cited

/-- [found:riemann-extension] Riemann extension theorem with parameters.
Let `D ⊆ ℂ^p` (`Cn p`) be open and let `g : ℂ × Cn p → F` (with `F` a complex Banach space,
e.g. `Cn m` or `ℂ`) be holomorphic (`DifferentiableOn ℂ`) and bounded on
`(Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D` (`Δ_δ^* × D`).
Then `g` extends uniquely to a holomorphic function `G` on `Metric.ball (0 : ℂ) δ ×ˢ D`
(`Δ_δ × D`).
Reference: Grauert–Remmert, *Coherent Analytic Sheaves*; Range, *Holomorphic Functions and
Integral Representations in Several Complex Variables*, Ch. I (Riemann removable singularity
theorem with holomorphic parameter dependence). -/
theorem riemannExtension {p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set (Cn p)} {δ : ℝ} {g : ℂ × Cn p → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, ‖g (ζ, t)‖ ≤ C) :
    ∃ G : ℂ × Cn p → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × Cn p → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) := by
  have hbdd' : ∃ C : ℝ, ∀ x ∈ (Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D, ‖g x‖ ≤ C := by
    rcases hbdd with ⟨C, hC⟩
    exact ⟨C, fun x hx => hC x.1 hx.1 x.2 hx.2⟩
  have hG : DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) :=
    differentiableOn_riemannExt_of_bdd hD hg hbdd'
  have hEq : Set.EqOn (riemannExt g) g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
    riemannExt_eqOn_punctured g δ D
  refine ⟨riemannExt g, hG, fun ζ hζ t ht => hEq ⟨hζ, ht⟩, fun G' hG' hG'_eq ζ hζ t ht => ?_⟩
  have huniq := eqOn_of_continuousOn_puncturedBall_prod hG'.continuousOn hG.continuousOn
    (fun x hx => (hG'_eq x.1 hx.1 x.2 hx.2).trans (hEq hx).symm)
  exact huniq ⟨hζ, ht⟩

/-! ### 1. Canonical extension function and uniqueness -/

/-- Canonical Riemann extension of `g : ℂ × E → F` across `{0} × E`: agrees with `g` when
`p.1 ≠ 0` and takes the punctured limit `limUnder (𝓝[≠] 0) (fun ζ => g (ζ, p.2))` at `p.1 = 0`. -/
noncomputable abbrev riemannExtensionFun {E F : Type*} [TopologicalSpace F] [Nonempty F]
    (g : ℂ × E → F) : ℂ × E → F :=
  riemannExt g

/-- Uniqueness of continuous (in particular holomorphic) extensions from
`(Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D` to `Metric.ball (0 : ℂ) δ ×ˢ D`. -/
theorem riemannExtension_unique {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {D : Set E} {δ : ℝ} {G₁ G₂ : ℂ × E → F}
    (hG₁ : ContinuousOn G₁ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (hG₂ : ContinuousOn G₂ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (heq : Set.EqOn G₁ G₂ ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D)) :
    Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) δ ×ˢ D) :=
  eqOn_of_continuousOn_puncturedBall_prod hG₁ hG₂ heq

/-- Uniqueness of holomorphic extensions from `(Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D` to
`Metric.ball (0 : ℂ) δ ×ˢ D`. -/
theorem riemannExtension_eqOn_of_differentiableOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Set E} {δ : ℝ} {G₁ G₂ : ℂ × E → F}
    (hG₁ : DifferentiableOn ℂ G₁ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (hG₂ : DifferentiableOn ℂ G₂ (Metric.ball (0 : ℂ) δ ×ˢ D))
    (heq : Set.EqOn G₁ G₂ ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D)) :
    Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) δ ×ˢ D) :=
  eqOn_of_continuousOn_puncturedBall_prod hG₁.continuousOn hG₂.continuousOn heq

/-! ### 2. `Set.EqOn`, `Cn m`, scalar, Banach-space, `BddAbove`, local, and swapped variants -/

/-- `Set.EqOn` form of `Catlin.Cited.riemannExtension`. -/
theorem riemannExtension_eqOn {p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set (Cn p)} {δ : ℝ} {g : ℂ × Cn p → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ x ∈ (Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D, ‖g x‖ ≤ C) :
    ∃ G : ℂ × Cn p → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      Set.EqOn G g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) ∧
      ∀ G' : ℂ × Cn p → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        Set.EqOn G' g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) →
        Set.EqOn G' G (Metric.ball (0 : ℂ) δ ×ˢ D) := by
  have hG : DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) :=
    differentiableOn_riemannExt_of_bdd hD hg hbdd
  have hEq : Set.EqOn (riemannExt g) g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
    riemannExt_eqOn_punctured g δ D
  refine ⟨riemannExt g, hG, hEq, fun G' hG' hG'_eq => ?_⟩
  exact eqOn_of_continuousOn_puncturedBall_prod hG'.continuousOn hG.continuousOn
    fun x hx => (hG'_eq hx).trans (hEq hx).symm

/-- `Cn m`-valued specialization of `Catlin.Cited.riemannExtension`. -/
theorem riemannExtension_cn {p m : ℕ} {D : Set (Cn p)} {δ : ℝ} {g : ℂ × Cn p → Cn m}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, ‖g (ζ, t)‖ ≤ C) :
    ∃ G : ℂ × Cn p → Cn m,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × Cn p → Cn m,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) :=
  riemannExtension hD hg hbdd

/-- Scalar `ℂ`-valued specialization of `Catlin.Cited.riemannExtension`. -/
theorem riemannExtension_scalar {p : ℕ} {D : Set (Cn p)} {δ : ℝ} {g : ℂ × Cn p → ℂ}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, ‖g (ζ, t)‖ ≤ C) :
    ∃ G : ℂ × Cn p → ℂ,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × Cn p → ℂ,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) :=
  riemannExtension hD hg hbdd

/-- General complex normed-domain / Banach-codomain parametric Riemann extension theorem. -/
theorem riemannExtension_banach {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} {δ : ℝ} {g : ℂ × E → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, ‖g (ζ, t)‖ ≤ C) :
    ∃ G : ℂ × E → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × E → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) := by
  have hbdd' : ∃ C : ℝ, ∀ x ∈ (Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D, ‖g x‖ ≤ C := by
    rcases hbdd with ⟨C, hC⟩
    exact ⟨C, fun x hx => hC x.1 hx.1 x.2 hx.2⟩
  have hG : DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) :=
    differentiableOn_riemannExt_of_bdd hD hg hbdd'
  have hEq : Set.EqOn (riemannExt g) g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
    riemannExt_eqOn_punctured g δ D
  refine ⟨riemannExt g, hG, fun ζ hζ t ht => hEq ⟨hζ, ht⟩, fun G' hG' hG'_eq ζ hζ t ht => ?_⟩
  have huniq := eqOn_of_continuousOn_puncturedBall_prod hG'.continuousOn hG.continuousOn
    (fun x hx => (hG'_eq x.1 hx.1 x.2 hx.2).trans (hEq hx).symm)
  exact huniq ⟨hζ, ht⟩

/-- `BddAbove` variant matching Mathlib's `Complex.differentiableOn_update_limUnder_of_bddAbove`
hypothesis convention. -/
theorem riemannExtension_bddAbove {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} {δ : ℝ} {g : ℂ × E → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hbdd : BddAbove (norm ∘ g '' ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))) :
    ∃ G : ℂ × E → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × E → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) := by
  obtain ⟨C, hC⟩ := hbdd
  refine riemannExtension_banach hD hg ⟨C, fun ζ hζ t ht => ?_⟩
  exact hC ⟨(ζ, t), ⟨hζ, ht⟩, rfl⟩

/-- Locally bounded parametric Riemann extension theorem (in general complex normed/Banach spaces):
boundedness is only needed on a product neighbourhood `Δ_r^* × B(t₀, ρ)` near each `(0, t₀)`. -/
theorem riemannExtension_local_banach {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} {δ : ℝ} {g : ℂ × E → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hloc : 0 < δ → ∀ t₀ ∈ D, ∃ r ρ M : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < ρ ∧
      Metric.ball t₀ ρ ⊆ D ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r \ {0}, ∀ t ∈ Metric.ball t₀ ρ, ‖g (ζ, t)‖ ≤ M) :
    ∃ G : ℂ × E → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × E → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) := by
  have hG : DifferentiableOn ℂ (riemannExt g) (Metric.ball (0 : ℂ) δ ×ˢ D) :=
    differentiableOn_riemannExt_of_localBdd hD hg hloc
  have hEq : Set.EqOn (riemannExt g) g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
    riemannExt_eqOn_punctured g δ D
  refine ⟨riemannExt g, hG, fun ζ hζ t ht => hEq ⟨hζ, ht⟩, fun G' hG' hG'_eq ζ hζ t ht => ?_⟩
  have huniq := eqOn_of_continuousOn_puncturedBall_prod hG'.continuousOn hG.continuousOn
    (fun x hx => (hG'_eq x.1 hx.1 x.2 hx.2).trans (hEq hx).symm)
  exact huniq ⟨hζ, ht⟩

/-- Locally bounded parametric Riemann extension theorem on `ℂ × Cn p`. -/
theorem riemannExtension_local {p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set (Cn p)} {δ : ℝ} {g : ℂ × Cn p → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D))
    (hloc : 0 < δ → ∀ t₀ ∈ D, ∃ r ρ M : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < ρ ∧
      Metric.ball t₀ ρ ⊆ D ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r \ {0}, ∀ t ∈ Metric.ball t₀ ρ, ‖g (ζ, t)‖ ≤ M) :
    ∃ G : ℂ × Cn p → F,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ ×ˢ D) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G (ζ, t) = g (ζ, t)) ∧
      ∀ G' : ℂ × Cn p → F,
        DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) δ ×ˢ D) →
        (∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D, G' (ζ, t) = g (ζ, t)) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ∀ t ∈ D, G' (ζ, t) = G (ζ, t) :=
  riemannExtension_local_banach hD hg hloc

/-- Swapped-factor variant for maps on `D ×ˢ (Metric.ball (0 : ℂ) δ \ {0}) ⊆ Cn p × ℂ`. -/
theorem riemannExtension_swap {p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set (Cn p)} {δ : ℝ} {g : Cn p × ℂ → F}
    (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g (D ×ˢ (Metric.ball (0 : ℂ) δ \ {0})))
    (hbdd : ∃ C : ℝ, ∀ t ∈ D, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ‖g (t, ζ)‖ ≤ C) :
    ∃ G : Cn p × ℂ → F,
      DifferentiableOn ℂ G (D ×ˢ Metric.ball (0 : ℂ) δ) ∧
      (∀ t ∈ D, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, G (t, ζ) = g (t, ζ)) ∧
      ∀ G' : Cn p × ℂ → F,
        DifferentiableOn ℂ G' (D ×ˢ Metric.ball (0 : ℂ) δ) →
        (∀ t ∈ D, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, G' (t, ζ) = g (t, ζ)) →
        ∀ t ∈ D, ∀ ζ ∈ Metric.ball (0 : ℂ) δ, G' (t, ζ) = G (t, ζ) := by
  have hswap1 : Differentiable ℂ (Prod.swap : ℂ × Cn p → Cn p × ℂ) :=
    differentiable_snd.prodMk differentiable_fst
  have hswap2 : Differentiable ℂ (Prod.swap : Cn p × ℂ → ℂ × Cn p) :=
    differentiable_snd.prodMk differentiable_fst
  have hg_sw : DifferentiableOn ℂ (g ∘ Prod.swap) ((Metric.ball (0 : ℂ) δ \ {0}) ×ˢ D) :=
    hg.comp hswap1.differentiableOn fun x hx => ⟨hx.2, hx.1⟩
  have hbdd_sw : ∃ C : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t ∈ D,
      ‖(g ∘ Prod.swap) (ζ, t)‖ ≤ C := by
    rcases hbdd with ⟨C, hC⟩
    exact ⟨C, fun ζ hζ t ht => hC t ht ζ hζ⟩
  obtain ⟨Gsw, hGsw_diff, hGsw_eq, hGsw_uniq⟩ := riemannExtension hD hg_sw hbdd_sw
  refine ⟨Gsw ∘ Prod.swap, ?_, ?_, ?_⟩
  · exact hGsw_diff.comp hswap2.differentiableOn fun x hx => ⟨hx.2, hx.1⟩
  · intro t ht ζ hζ
    exact hGsw_eq ζ hζ t ht
  · intro G' hG' hG'_eq t ht ζ hζ
    have hG'_sw : DifferentiableOn ℂ (G' ∘ Prod.swap) (Metric.ball (0 : ℂ) δ ×ˢ D) :=
      hG'.comp hswap1.differentiableOn fun y hy => ⟨hy.2, hy.1⟩
    have hG'_sw_eq : ∀ ζ' ∈ Metric.ball (0 : ℂ) δ \ {0}, ∀ t' ∈ D,
        (G' ∘ Prod.swap) (ζ', t') = (g ∘ Prod.swap) (ζ', t') :=
      fun ζ' hζ' t' ht' => hG'_eq t' ht' ζ' hζ'
    exact hGsw_uniq (G' ∘ Prod.swap) hG'_sw hG'_sw_eq ζ hζ t ht

/-! ### 3. Downstream `c87:aux:W6-sheets` parameter-holomorphy and Puiseux-factor helpers -/

/-- Holomorphic parameter dependence of `ζ`-derivatives at `0` (`c87:aux:W6-sheets` Step 8):
if `G : ℂ × E → F` is holomorphic on `Metric.ball 0 R ×ˢ D` (`0 < R`, `D` open), then
`t ↦ iteratedDeriv j (fun ζ => G (ζ, t)) 0` is holomorphic on `D` for every `j : ℕ`. -/
theorem riemannExtension_iteratedDeriv_differentiableOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (j : ℕ) :
    DifferentiableOn ℂ (fun t : E => iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0) D :=
  differentiableOn_iteratedDeriv_zero_param hD hR hG j

/-- Holomorphic parameter dependence of the `j`-th `ζ`-Taylor coefficient
`c_j(t) = (j!)⁻¹ • iteratedDeriv j (fun ζ => G (ζ, t)) 0` (`c87:aux:W6-sheets` Step 8). -/
theorem riemannExtension_taylorCoeff_differentiableOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (j : ℕ) :
    DifferentiableOn ℂ
      (fun t : E => (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0) D :=
  (differentiableOn_iteratedDeriv_zero_param hD hR hG j).const_smul ((j.factorial : ℂ)⁻¹)

/-- Parametric Taylor factorization (`c87:aux:W6-sheets` Steps 8 & 9): if `G : ℂ × E → F` is
holomorphic on `Metric.ball 0 R ×ˢ D` (`0 < R`, `D` open) and
`iteratedDeriv j (fun ζ => G (ζ, t)) 0 = 0` for all `t ∈ D` and `j < e`, then
`h t := (e!)⁻¹ • iteratedDeriv e (fun ζ => G (ζ, t)) 0` is holomorphic on `D` and there exists
`r : ℂ × E → F` holomorphic on `Metric.ball 0 R ×ˢ D` with
`G (ζ, t) = (ζ ^ e) • h t + (ζ ^ (e + 1)) • r (ζ, t)` on `Metric.ball 0 R ×ˢ D`. -/
theorem riemannExtension_pow_succ_factor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (e : ℕ)
    (hvan : ∀ t ∈ D, ∀ j < e, iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0 = 0) :
    let h : E → F := fun t => (e.factorial : ℂ)⁻¹ • iteratedDeriv e (fun ζ : ℂ => G (ζ, t)) 0
    DifferentiableOn ℂ h D ∧
    ∃ r : ℂ × E → F,
      DifferentiableOn ℂ r (Metric.ball (0 : ℂ) R ×ˢ D) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ D,
        G (ζ, t) = (ζ ^ e) • h t + (ζ ^ (e + 1)) • r (ζ, t) :=
  exists_holomorphic_pow_succ_factor hD hR hG e hvan

/-- Ready-made `c87:aux:W6-sheets` Steps 7–9 factorization under the cone estimate bound
`‖G (ζ, t)‖ ≤ M * ‖ζ‖ ^ e` on `(Metric.ball 0 R \ {0}) ×ˢ D`. -/
theorem riemannExtension_pow_succ_factor_of_norm_le_pow {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {D : Set E} (hD : IsOpen D) {R M : ℝ} (hR : 0 < R) {G : ℂ × E → F}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) R ×ˢ D)) (e : ℕ)
    (hle : ∀ ζ ∈ Metric.ball (0 : ℂ) R \ {0}, ∀ t ∈ D, ‖G (ζ, t)‖ ≤ M * ‖ζ‖ ^ e) :
    let h : E → F := fun t => (e.factorial : ℂ)⁻¹ • iteratedDeriv e (fun ζ : ℂ => G (ζ, t)) 0
    DifferentiableOn ℂ h D ∧
    ∃ r : ℂ × E → F,
      DifferentiableOn ℂ r (Metric.ball (0 : ℂ) R ×ˢ D) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) R, ∀ t ∈ D,
        G (ζ, t) = (ζ ^ e) • h t + (ζ ^ (e + 1)) • r (ζ, t) := by
  have hvan : ∀ t ∈ D, ∀ j < e, iteratedDeriv j (fun ζ : ℂ => G (ζ, t)) 0 = 0 := by
    intro t ht j hj
    have hslice : DifferentiableOn ℂ (fun ζ : ℂ => G (ζ, t)) (Metric.ball (0 : ℂ) R) :=
      hG.comp (differentiable_id.prodMk (differentiable_const t)).differentiableOn
        fun ζ hζ => ⟨hζ, ht⟩
    have hbd : ∀ ζ ∈ Metric.ball (0 : ℂ) R, ‖G (ζ, t)‖ ≤ max M 0 * ‖ζ - 0‖ ^ e := by
      intro ζ hζ
      by_cases hζ0 : ζ = 0
      · subst hζ0
        by_cases he0 : e = 0
        · subst he0
          have hc : ContinuousOn (fun w : ℂ => G (w, t)) (Metric.ball (0 : ℂ) R) :=
            hslice.continuousOn
          have ht1 : Filter.Tendsto (fun w : ℂ => ‖G (w, t)‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖G (0, t)‖) :=
            (hc.continuousAt (Metric.ball_mem_nhds 0 hR)).norm.tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ‖G (w, t)‖ ≤ max M 0 := by
            rw [eventually_nhdsWithin_iff]
            filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with w hw hne
            have h1 := hle w ⟨hw, hne⟩ t ht
            simp only [pow_zero, mul_one] at h1
            exact h1.trans (le_max_left M 0)
          have h0le : ‖G (0, t)‖ ≤ max M 0 := le_of_tendsto ht1 hev
          simpa using h0le
        · have hc : ContinuousOn (fun w : ℂ => G (w, t)) (Metric.ball (0 : ℂ) R) :=
            hslice.continuousOn
          have ht1 : Filter.Tendsto (fun w : ℂ => ‖G (w, t)‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖G (0, t)‖) :=
            (hc.continuousAt (Metric.ball_mem_nhds 0 hR)).norm.tendsto.mono_left
              nhdsWithin_le_nhds
          have hlim0 : Filter.Tendsto (fun w : ℂ => M * ‖w‖ ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            have ht0 : Filter.Tendsto (fun w : ℂ => M * ‖w‖ ^ e) (𝓝 (0 : ℂ))
                (𝓝 (M * ‖(0 : ℂ)‖ ^ e)) :=
              tendsto_const_nhds.mul ((continuous_norm.tendsto (0 : ℂ)).pow e)
            simpa [norm_zero, zero_pow he0] using ht0.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ‖G (w, t)‖ ≤ M * ‖w‖ ^ e := by
            rw [eventually_nhdsWithin_iff]
            filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with w hw hne
            exact hle w ⟨hw, hne⟩ t ht
          have h0le : ‖G (0, t)‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 hlim0 hev
          have h0eq : ‖G (0, t)‖ = 0 := le_antisymm h0le (norm_nonneg _)
          simp [h0eq, zero_pow he0]
      · have h1 := hle ζ ⟨hζ, hζ0⟩ t ht
        simpa only [sub_zero] using
          h1.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (pow_nonneg (norm_nonneg _) e))
    exact iteratedDeriv_eq_zero_of_norm_le_pow hR hslice hbd hj
  exact exists_holomorphic_pow_succ_factor hD hR hG e hvan

end Catlin.Cited

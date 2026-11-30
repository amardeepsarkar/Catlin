import Catlin.Standard.Holomorphic.CauchyEstimates

/-!
# Catlin.Cited.CauchyEstimates

Foundational result `found:cauchy-estimates` (Chapter W6 Foundations): one-variable and
several-variable Cauchy derivative estimates and homogeneous polynomial Cauchy bounds on open
discs and Euclidean balls.

Derived from the shared complex-analytic engine in `Catlin.Standard.Holomorphic.CauchyEstimates`.

## Main declarations

* `Catlin.Cited.cauchyEstimates`: primary `[found:cauchy-estimates]` theorem covering clauses
  `(a)`, `(b)`, and `(c)` of the blueprint specification.
* Direct clause projections (`cauchyEstimates_disc`, `cauchyEstimates_ball`,
  `cauchyEstimates_homog`, `cauchyEstimates_homog_hasSum`, `cauchyEstimates_homog_of_hasSum`) and
  polydisc refinements (`cauchyEstimates_polydisc`, `cauchyEstimates_polydisc_scalar`).
* Downstream Milestone E adapters tailored to all 5 `W6` callers:
  - `c87:aux:W6-sheets` (`W6a/Sheets.lean`): Banach/`Cn`-valued disc bounds and order-of-vanishing
    corollaries (`cauchyEstimates_disc_banach`, `cauchyEstimates_disc_cn`,
    `cauchyEstimates_iteratedDeriv_eq_zero_of_pow`, `cauchyEstimates_iteratedDeriv_le_of_pow`).
  - `c87:aux:W6-restrict-truncate` (`W6c/RestrictTruncate.lean`): holomorphic Taylor polynomial
    properties, geometric tail bounds, and `fderiv ℂ` difference bounds
    (`cauchyEstimates_wirtTaylorPoly_holomorphic`, `cauchyEstimates_sub_wirtTaylorPoly_le`,
    `cauchyEstimates_sub_wirtTaylorPoly_half_le`, `cauchyEstimates_fderiv_le_of_ball`,
    `cauchyEstimates_fderiv_sub_zero_le`).
  - `c87:aux:W6-normal-correction` (`W6c/NormalCorrection.lean`): arbitrary-center ball estimates
    and `fderiv ℂ` Lipschitz bounds on concentric half-balls (`cauchyEstimates_ball_center`,
    `cauchyEstimates_fderiv_lip_of_fderiv_le`, `cauchyEstimates_fderiv_lip_of_norm_le`).
  - `c87:aux:W6-slice-curve` (`W6c/SliceCurve.lean`): rescaled disc jet bounds in `zpow` form
    (`cauchyEstimates_slice_scale`, `cauchyEstimates_slice_mapsTo`).
  - `c87:aux:W6-curve-jets` (`W6c/CurveJets.lean`): rescaled disc jet bounds in `rpow` form
    (`cauchyEstimates_disc_rpow`, `cauchyEstimates_curve_scale_rpow`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:cauchy-estimates] Cauchy estimates on discs and Euclidean balls.
(a) If `f : ℂ → ℂ` is holomorphic on `Δ_R = Metric.ball 0 R` (`0 < R`) with `‖f ζ‖ ≤ A` there,
then `‖iteratedDeriv j f 0‖ ≤ j! * A * R ^ (-j)` for all `j ≥ 0`.
(b) If `g : B(0, R) ⊆ ℂ^q → ℂ^n` (`0 < R`) is holomorphic with `‖g y‖ ≤ A` on `B(0, R)`, then for
every multi-index `α : Fin q → ℕ` and every `x ∈ B(0, R)`,
`‖∂^α g(x)‖ ≤ α! * A * (√q)^|α| * (R - ‖x‖)^(-|α|)` (where
`∂^α g(x) = holoMultiDeriv α g x = Cn.mk fun i => wirt α 0 (fun y => g y i) x`).
(c) If `g : B(0, R) ⊆ ℂ^q → ℂ^n` (`0 < R`) is holomorphic with `g 0 = w` and `‖g y - w‖ ≤ A` on
`B(0, R)`, and `P_ℓ = holoHomogMap ℓ g 0` is its degree-`ℓ` homogeneous Taylor polynomial map at
`0`, then `g x = w + ∑_{ℓ ≥ 1} P_ℓ x` (`HasSum (fun k => P (k + 1) x) (g x - w)`) and
`‖P_ℓ x‖ ≤ A * (‖x‖ / R) ^ ℓ` for all `ℓ ≥ 1` and `x ∈ B(0, R)`.
Reference: Range, *Holomorphic Functions and Integral Representations in Several Complex
Variables*, Ch. I, §1.3; Krantz, *Function Theory of Several Complex Variables*, §1.2–1.3. -/
theorem cauchyEstimates :
    (∀ ⦃R A : ℝ⦄ ⦃f : ℂ → ℂ⦄,
      0 < R →
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) →
      (∀ ζ ∈ Metric.ball (0 : ℂ) R, ‖f ζ‖ ≤ A) →
      ∀ j : ℕ, ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℤ))) ∧
    (∀ ⦃q n : ℕ⦄ ⦃R A : ℝ⦄ ⦃g : Cn q → Cn n⦄,
      0 < R →
      DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R) →
      (∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y‖ ≤ A) →
      ∀ (α : Fin q → ℕ) ⦃x : Cn q⦄, x ∈ Metric.ball (0 : Cn q) R →
        ‖holoMultiDeriv α g x‖ ≤
          (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
            (R - ‖x‖) ^ (-(midxAbs α : ℤ))) ∧
    (∀ ⦃q n : ℕ⦄ ⦃R A : ℝ⦄ ⦃g : Cn q → Cn n⦄ ⦃w : Cn n⦄,
      0 < R →
      DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R) →
      g 0 = w →
      (∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - w‖ ≤ A) →
      let P : ℕ → Cn q → Cn n := fun ℓ => holoHomogMap ℓ g 0
      (∀ x ∈ Metric.ball (0 : Cn q) R, HasSum (fun k : ℕ => P (k + 1) x) (g x - w)) ∧
      (∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∀ ⦃x : Cn q⦄, x ∈ Metric.ball (0 : Cn q) R →
        ‖P ℓ x‖ ≤ A * (‖x‖ / R) ^ ℓ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A f hR hf hA j
    exact norm_iteratedDeriv_le_of_ball_zpow hR hf hA j
  · intro q n R A g _ hg hA α x hx
    simpa [dist_zero_right] using norm_holoMultiDeriv_le_of_ball hg hA α hx
  · intro q n R A g w _ hg hw hA
    exact ⟨fun x hx => hasSum_holoHomogMap_sub_of_ball hg hw hx,
      fun ℓ hℓ x hx => norm_holoHomogMap_le_of_ball hg hw hA hℓ hx⟩

/-! ### 1. Direct clause projections and Banach / polydisc generalizations -/

/-- Clause `(a)` of `cauchyEstimates`: 1D Cauchy estimate on `Metric.ball (0 : ℂ) R`. -/
theorem cauchyEstimates_disc {R A : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hA : ∀ ζ ∈ Metric.ball (0 : ℂ) R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℤ)) :=
  cauchyEstimates.1 hR hf hA j

/-- General Banach-space 1D Cauchy estimate on `Metric.ball c R` (`div` form). -/
theorem cauchyEstimates_disc_banach_div {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A / R ^ j :=
  norm_iteratedDeriv_le_of_ball_div hR hf hA j

/-- General Banach-space 1D Cauchy estimate on `Metric.ball c R` (`zpow` form). -/
theorem cauchyEstimates_disc_banach {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℤ)) :=
  norm_iteratedDeriv_le_of_ball_zpow hR hf hA j

/-- `Cn m`-valued 1D Cauchy estimate on `Metric.ball (0 : ℂ) R` (used in `Sheets` and
`SliceCurve`, where `disc R` is definitionally `Metric.ball (0 : ℂ) R`). -/
theorem cauchyEstimates_disc_cn {m : ℕ} {R A : ℝ} {f : ℂ → Cn m}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hA : ∀ ζ ∈ Metric.ball (0 : ℂ) R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℤ)) :=
  norm_iteratedDeriv_le_of_ball_zpow hR hf hA j

/-- `rpow` form of the 1D Cauchy estimate on `Metric.ball c R`. -/
theorem cauchyEstimates_disc_rpow {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R A : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hA : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ A) (j : ℕ) :
    ‖iteratedDeriv j f c‖ ≤ (j.factorial : ℝ) * A * R ^ (-(j : ℝ)) :=
  norm_iteratedDeriv_le_of_ball_rpow hR hf hA j

/-- Clause `(b)` of `cauchyEstimates` (without needing to supply `0 < R` separately, since
`x ∈ Metric.ball 0 R` already entails `0 < R`). -/
theorem cauchyEstimates_ball {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y‖ ≤ A)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖holoMultiDeriv α g x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - ‖x‖) ^ (-(midxAbs α : ℤ)) := by
  simpa [dist_zero_right] using norm_holoMultiDeriv_le_of_ball hg hA α hx

/-- Coordinatewise scalar projection of `cauchyEstimates_ball`. -/
theorem cauchyEstimates_ball_coord {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y‖ ≤ A)
    (i : Fin n) (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖wirt α 0 (fun y => g y i) x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - ‖x‖) ^ (-(midxAbs α : ℤ)) :=
  (PiLp.norm_apply_le (holoMultiDeriv α g x) i).trans (cauchyEstimates_ball hg hA α hx)

/-- Scalar version of `cauchyEstimates_ball` for `f : Cn q → ℂ`. -/
theorem cauchyEstimates_ball_scalar {q : ℕ} {R A : ℝ} {f : Cn q → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖f y‖ ≤ A)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖wirt α 0 f x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - ‖x‖) ^ (-(midxAbs α : ℤ)) := by
  simpa [dist_zero_right] using norm_wirt_le_of_ball hf hA α hx

/-- Arbitrary-center multivariable Cauchy estimate on `Metric.ball x₀ R ⊆ Cn q`. -/
theorem cauchyEstimates_ball_center {q n : ℕ} {x₀ : Cn q} {R A : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hA : ∀ y ∈ Metric.ball x₀ R, ‖g y‖ ≤ A)
    (α : Fin q → ℕ) {x : Cn q} (hx : x ∈ Metric.ball x₀ R) :
    ‖holoMultiDeriv α g x‖ ≤
      (midxFact α : ℝ) * A * (Real.sqrt (q : ℝ)) ^ midxAbs α *
        (R - dist x x₀) ^ (-(midxAbs α : ℤ)) :=
  norm_holoMultiDeriv_le_of_ball hg hA α hx

/-- Polydisc Cauchy estimate for `g : Cn q → Cn n`. -/
theorem cauchyEstimates_polydisc {q n : ℕ} {x : Cn q} {ρ : Fin q → ℝ} {A : ℝ}
    {g : Cn q → Cn n} (hρ : ∀ k : Fin q, 0 < ρ k)
    (hg : DifferentiableOn ℂ g (openPolydisc x ρ))
    (hA : ∀ y ∈ openPolydisc x ρ, ‖g y‖ ≤ A) (α : Fin q → ℕ) :
    ‖holoMultiDeriv α g x‖ ≤ (midxFact α : ℝ) * A / ∏ k : Fin q, (ρ k) ^ (α k) :=
  norm_holoMultiDeriv_le_of_openPolydisc hρ hg hA α

/-- Polydisc Cauchy estimate for scalar `h : Cn q → ℂ`. -/
theorem cauchyEstimates_polydisc_scalar {q : ℕ} {x : Cn q} {ρ : Fin q → ℝ} {A : ℝ}
    {h : Cn q → ℂ} (hρ : ∀ k : Fin q, 0 < ρ k)
    (hh : DifferentiableOn ℂ h (openPolydisc x ρ))
    (hA : ∀ y ∈ openPolydisc x ρ, ‖h y‖ ≤ A) (α : Fin q → ℕ) :
    ‖wirt α 0 h x‖ ≤ (midxFact α : ℝ) * A / ∏ k : Fin q, (ρ k) ^ (α k) :=
  norm_wirt_le_of_openPolydisc hρ hh hA α

/-- Clause `(c)` series convergence: `∑_{k ≥ 0} holoHomogMap (k + 1) g 0 x = g x - w` on
`Metric.ball (0 : Cn q) R`. -/
theorem cauchyEstimates_homog_hasSum {q n : ℕ} {R : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R)) (hw : g 0 = w)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    HasSum (fun k : ℕ => holoHomogMap (k + 1) g 0 x) (g x - w) :=
  hasSum_holoHomogMap_sub_of_ball hg hw hx

/-- Clause `(c)` homogeneous Cauchy bound: `‖holoHomogMap ℓ g 0 x‖ ≤ A * (‖x‖ / R) ^ ℓ` for
`1 ≤ ℓ` and `x ∈ Metric.ball (0 : Cn q) R`. -/
theorem cauchyEstimates_homog {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hw : g 0 = w)
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - w‖ ≤ A)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖holoHomogMap ℓ g 0 x‖ ≤ A * (‖x‖ / R) ^ ℓ :=
  norm_holoHomogMap_le_of_ball hg hw hA hℓ hx

/-- Clause `(c)` for any convergent expansion `g x = w + ∑_{ℓ ≥ 1} Q_ℓ x` in homogeneous maps
`Q_ℓ (c • x) = c ^ ℓ • Q_ℓ x`: every `Q_ℓ` agrees with `holoHomogMap ℓ g 0` on `B(0, R)` and
satisfies `‖Q_ℓ x‖ ≤ A * (‖x‖ / R) ^ ℓ`. -/
theorem cauchyEstimates_homog_of_hasSum {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n} {w : Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hw : g 0 = w)
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - w‖ ≤ A)
    {Q : ℕ → Cn q → Cn n}
    (hhomog : ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∀ (c : ℂ) (x : Cn q), Q ℓ (c • x) = c ^ ℓ • Q ℓ x)
    (hsum : ∀ x ∈ Metric.ball (0 : Cn q) R, HasSum (fun k : ℕ => Q (k + 1) x) (g x - w))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    Q ℓ x = holoHomogMap ℓ g 0 x ∧ ‖Q ℓ x‖ ≤ A * (‖x‖ / R) ^ ℓ :=
  ⟨eq_holoHomogMap_of_hasSum_homog hg hw hhomog hsum hℓ hx,
    norm_homog_le_of_hasSum_of_ball hg hw hA hhomog hsum hℓ hx⟩

/-! ### 2. Milestone E caller corollaries (`W6a` and `W6c`) -/

/-- Order-of-vanishing corollary for `c87:aux:W6-sheets` (Step 8): if `f : ℂ → F` is holomorphic on
`Metric.ball c R` (`0 < R`) with `‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e`, then `iteratedDeriv j f c = 0` for all
`j < e`. -/
theorem cauchyEstimates_iteratedDeriv_eq_zero_of_pow {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R M : ℝ} {e : ℕ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e)
    {j : ℕ} (hj : j < e) :
    iteratedDeriv j f c = 0 :=
  iteratedDeriv_eq_zero_of_norm_le_pow hR hf hM hj

/-- Leading-order derivative bound `‖iteratedDeriv e f c‖ ≤ e! * M` under `‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e`
on `Metric.ball c R` (`0 < R`). -/
theorem cauchyEstimates_iteratedDeriv_le_of_pow {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R M : ℝ} {e : ℕ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ ζ ∈ Metric.ball c R, ‖f ζ‖ ≤ M * ‖ζ - c‖ ^ e) :
    ‖iteratedDeriv e f c‖ ≤ (e.factorial : ℝ) * M :=
  norm_iteratedDeriv_le_of_norm_le_pow hR hf hM

/-- Holomorphy and degree bound for coordinate Wirtinger Taylor polynomials of a holomorphic map
`g : Cn q → Cn n` at `0 ∈ Metric.ball 0 R` (serving `c87:aux:W6-restrict-truncate`). -/
theorem cauchyEstimates_wirtTaylorPoly_holomorphic {q n : ℕ} {R : ℝ} {g : Cn q → Cn n}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (N : ℕ) (i : Fin n) :
    Poly.IsHolomorphic (wirtTaylorPoly N (fun y => g y i) 0) ∧
      (wirtTaylorPoly N (fun y => g y i) 0).totalDegree ≤ N := by
  have hgi : DifferentiableOn ℂ (fun y => g y i) (Metric.ball (0 : Cn q) R) := fun y hy =>
    (differentiableAt_complex_cn_iff.mp
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hy)) i).differentiableWithinAt
  exact ⟨isHolomorphic_wirtTaylorPoly Metric.isOpen_ball hgi N (Metric.mem_ball_self hR),
    totalDegree_wirtTaylorPoly_le N (fun y => g y i) 0⟩

/-- Geometric-series remainder bound for degree-`(M - 1)` Taylor truncation (`1 ≤ M`) on
`Metric.ball (0 : Cn q) R` (serving `c87:aux:W6-restrict-truncate` Step 3). -/
theorem cauchyEstimates_sub_wirtTaylorPoly_le {q n : ℕ} {R A : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - g 0‖ ≤ A)
    {M : ℕ} (hM : 1 ≤ M) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖(Cn.mk fun i => Poly.toFn (wirtTaylorPoly (M - 1) (fun y => g y i) 0) x) - g x‖ ≤
      A * (‖x‖ / R) ^ M / (1 - ‖x‖ / R) := by
  rw [norm_sub_rev]
  exact norm_sub_wirtTaylorPoly_le_of_ball hg hA hM hx

/-- Sub-ball geometric-series bound with ratio `≤ 1 / 2`: if `0 ≤ r ≤ R / 2` (`0 < R`) and
`‖g y - g 0‖ ≤ A` on `Metric.ball 0 R`, then on `Metric.ball 0 r` (`1 ≤ M`),
`‖g^\sharp x - g x‖ ≤ 2 * A * (r / R) ^ M` (directly matching `c87:aux:W6-restrict-truncate`
Step 3 on `B_{2s}` when `2s ≤ σ / 2`). -/
theorem cauchyEstimates_sub_wirtTaylorPoly_half_le {q n : ℕ} {R r A : ℝ} {g : Cn q → Cn n}
    (hR : 0 < R) (hrR : r ≤ R / 2)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hA : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - g 0‖ ≤ A)
    {M : ℕ} (hM : 1 ≤ M) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) r) :
    ‖(Cn.mk fun i => Poly.toFn (wirtTaylorPoly (M - 1) (fun y => g y i) 0) x) - g x‖ ≤
      2 * A * (r / R) ^ M := by
  have hx_r : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx_R : x ∈ Metric.ball (0 : Cn q) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hA_nn : 0 ≤ A := by
    simpa using hA 0 (Metric.mem_ball_self hR)
  have h1 := cauchyEstimates_sub_wirtTaylorPoly_le hg hA hM hx_R
  have hdenom : 1 / 2 ≤ 1 - ‖x‖ / R := by
    have hdiv : ‖x‖ / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR two_pos]
      linarith
    linarith
  have hpow : (‖x‖ / R) ^ M ≤ (r / R) ^ M :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg x) hR.le)
      (div_le_div_of_nonneg_right hx_r.le hR.le) M
  calc ‖(Cn.mk fun i => Poly.toFn (wirtTaylorPoly (M - 1) (fun y => g y i) 0) x) - g x‖
      ≤ A * (‖x‖ / R) ^ M / (1 - ‖x‖ / R) := h1
    _ ≤ A * (‖x‖ / R) ^ M / (1 / 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hA_nn (pow_nonneg (div_nonneg (norm_nonneg x) hR.le) M))
          (by positivity) hdenom
    _ = 2 * A * (‖x‖ / R) ^ M := by ring
    _ ≤ 2 * A * (r / R) ^ M := mul_le_mul_of_nonneg_left hpow (by linarith)

/-- Operator-norm Cauchy estimate `‖fderiv ℂ h x‖ ≤ A / (R - dist x x₀)` between arbitrary complex
normed / Banach spaces (serving `c87:aux:W6-restrict-truncate` Step 6a). -/
theorem cauchyEstimates_fderiv_le_of_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x₀ : E} {R A : ℝ} {h : E → F}
    (hh : DifferentiableOn ℂ h (Metric.ball x₀ R))
    (hA : ∀ y ∈ Metric.ball x₀ R, ‖h y‖ ≤ A)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ‖fderiv ℂ h x‖ ≤ A / (R - dist x x₀) :=
  norm_fderiv_le_of_ball hh hA hx

/-- Derivative oscillation bound `‖fderiv ℂ g x - fderiv ℂ g 0‖ ≤ (M / (R - ‖x‖)) * ‖x‖` for
`x ∈ Metric.ball (0 : Cn q) R` when `‖fderiv ℂ g‖ ≤ M` on `Metric.ball 0 R`
(serving `c87:aux:W6-restrict-truncate` Step 6b). -/
theorem cauchyEstimates_fderiv_sub_zero_le {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {R M : ℝ} {g : Cn q → G}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R))
    (hM : ∀ z ∈ Metric.ball (0 : Cn q) R, ‖fderiv ℂ g z‖ ≤ M)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) R) :
    ‖fderiv ℂ g x - fderiv ℂ g 0‖ ≤ (M / (R - ‖x‖)) * ‖x‖ := by
  simpa [dist_zero_right] using norm_fderiv_sub_fderiv_center_le_of_fderiv_le_on_ball hg hM hx

/-- Lipschitz bound on `fderiv ℂ Ψ` over `Metric.ball z₀ (R / 2)` from `‖fderiv ℂ Ψ‖ ≤ M` on
`Metric.ball z₀ R` (`0 < R`, serving `c87:aux:W6-normal-correction` Steps 3 & 7). -/
theorem cauchyEstimates_fderiv_lip_of_fderiv_le {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {z₀ : Cn q} {R M : ℝ} {Ψ : Cn q → G}
    (hR : 0 < R) (hΨ : DifferentiableOn ℂ Ψ (Metric.ball z₀ R))
    (hM : ∀ z ∈ Metric.ball z₀ R, ‖fderiv ℂ Ψ z‖ ≤ M)
    {u₁ u₂ : Cn q} (hu₁ : u₁ ∈ Metric.ball z₀ (R / 2)) (hu₂ : u₂ ∈ Metric.ball z₀ (R / 2)) :
    ‖fderiv ℂ Ψ u₁ - fderiv ℂ Ψ u₂‖ ≤ (2 * M / R) * ‖u₁ - u₂‖ := by
  have hlip := norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball hΨ hM (half_lt_self hR) hu₁ hu₂
  have hconst : M / (R - R / 2) = 2 * M / R := by
    field_simp [hR.ne']; ring
  rwa [hconst] at hlip

/-- Lipschitz bound on `fderiv ℂ Ψ` over `Metric.ball z₀ (R / 2)` from `‖Ψ‖ ≤ A` on
`Metric.ball z₀ R` (`0 < R`, serving `c87:aux:W6-normal-correction` Steps 3 & 7). -/
theorem cauchyEstimates_fderiv_lip_of_norm_le {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {z₀ : Cn q} {R A : ℝ} {Ψ : Cn q → G}
    (hR : 0 < R) (hΨ : DifferentiableOn ℂ Ψ (Metric.ball z₀ R))
    (hA : ∀ z ∈ Metric.ball z₀ R, ‖Ψ z‖ ≤ A)
    {u₁ u₂ : Cn q} (hu₁ : u₁ ∈ Metric.ball z₀ (R / 2)) (hu₂ : u₂ ∈ Metric.ball z₀ (R / 2)) :
    ‖fderiv ℂ Ψ u₁ - fderiv ℂ Ψ u₂‖ ≤ (16 * A / R ^ 2) * ‖u₁ - u₂‖ :=
  norm_fderiv_sub_fderiv_le_of_norm_le_on_ball hR hΨ hA hu₁ hu₂

/-- Rescaled 1D Cauchy bound for slice curves `γ : Δ_{c_S ρ} → Cn q` with `‖γ t‖ ≤ K * ρ`
(serving `c87:aux:W6-slice-curve` Step 4). -/
theorem cauchyEstimates_slice_scale {q : ℕ} {c_S ρ K : ℝ} {γ : ℂ → Cn q}
    (hc_S : 0 < c_S) (hρ : 0 < ρ)
    (hγ : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) (c_S * ρ)))
    (hK : ∀ t ∈ Metric.ball (0 : ℂ) (c_S * ρ), ‖γ t‖ ≤ K * ρ) (j : ℕ) :
    ‖iteratedDeriv j γ 0‖ ≤ ((j.factorial : ℝ) * K * c_S ^ (-(j : ℤ))) * ρ ^ (1 - (j : ℤ)) := by
  have hcρ : 0 < c_S * ρ := mul_pos hc_S hρ
  have h1 := norm_iteratedDeriv_le_of_ball_zpow hcρ hγ hK j
  have hrew : (j.factorial : ℝ) * (K * ρ) * (c_S * ρ) ^ (-(j : ℤ)) =
      ((j.factorial : ℝ) * K * c_S ^ (-(j : ℤ))) * ρ ^ (1 - (j : ℤ)) := by
    rw [mul_zpow, sub_eq_add_neg, zpow_add₀ hρ.ne', zpow_one]
    ring
  exact h1.trans_eq hrew

/-- Specialization of `cauchyEstimates_slice_scale` when `Set.MapsTo γ (Metric.ball 0 (c_S * ρ))
(Metric.ball (0 : Cn q) ρ)` (matching `SliceCurve.lean` directly). -/
theorem cauchyEstimates_slice_mapsTo {q : ℕ} {c_S ρ : ℝ} {γ : ℂ → Cn q}
    (hc_S : 0 < c_S) (hρ : 0 < ρ)
    (hγ : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) (c_S * ρ)))
    (hmaps : Set.MapsTo γ (Metric.ball (0 : ℂ) (c_S * ρ)) (Metric.ball (0 : Cn q) ρ)) (j : ℕ) :
    ‖iteratedDeriv j γ 0‖ ≤ ((j.factorial : ℝ) * c_S ^ (-(j : ℤ))) * ρ ^ (1 - (j : ℤ)) := by
  have hK : ∀ t ∈ Metric.ball (0 : ℂ) (c_S * ρ), ‖γ t‖ ≤ 1 * ρ := by
    intro t ht
    rw [one_mul]
    exact (Metric.mem_ball.mp (hmaps ht)).le.trans_eq' (by simp [dist_zero_right])
  simpa [mul_one] using cauchyEstimates_slice_scale hc_S hρ hγ hK j

/-- Rescaled `rpow` 1D Cauchy bound on `Δ_{c_S ρ}` for bounded holomorphic functions `‖f t‖ ≤ C_a`
(serving `c87:aux:W6-curve-jets` Step 4). -/
theorem cauchyEstimates_curve_scale_rpow {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c_S ρ C_a : ℝ} {f : ℂ → F}
    (hc_S : 0 < c_S) (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (c_S * ρ)))
    (hC : ∀ t ∈ Metric.ball (0 : ℂ) (c_S * ρ), ‖f t‖ ≤ C_a) (i : ℕ) :
    ‖iteratedDeriv i f 0‖ ≤ ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * ρ ^ (-(i : ℝ)) := by
  have hcρ : 0 < c_S * ρ := mul_pos hc_S hρ
  have h1 := norm_iteratedDeriv_le_of_ball_rpow hcρ hf hC i
  have hrew : (i.factorial : ℝ) * C_a * (c_S * ρ) ^ (-(i : ℝ)) =
      ((i.factorial : ℝ) * C_a * c_S ^ (-(i : ℝ))) * ρ ^ (-(i : ℝ)) := by
    rw [Real.mul_rpow hc_S.le hρ.le]
    ring
  exact h1.trans_eq hrew

end Catlin.Cited

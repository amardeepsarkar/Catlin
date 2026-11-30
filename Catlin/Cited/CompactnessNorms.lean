import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Poly
import Catlin.Core.Wirtinger
import Catlin.Standard.Algebra.CompactnessNorms

/-!
# Compactness of the unitary group; norms on polynomial spaces (`found:compactness-norms`)

Foundational result `found:compactness-norms` (Chapter W6 Foundations):
(a) the unitary group `U(d)` is compact (both as `Matrix.unitaryGroup (Fin d) ℂ` and as complex
linear isometry equivalences `Cn d ≃ₗᵢ[ℂ] Cn d` inside `Cn d →L[ℂ] Cn d`, with sequential
compactness);
(b) for every `d, q : ℕ`, the space `𝒫_d` (`MvPolynomial.restrictTotalDegree (Fin q ⊕ Fin q) ℂ d`)
of complex polynomials of total degree `≤ d` in `(x, x̄)` (`x ∈ ℂ^q`) is finite-dimensional, and
every Wirtinger / Fréchet / coefficient functional at `0` is bounded by a constant multiple of
`sup_{B(0, 1)} |p|`.

Proved from Mathlib (`isClosed_unitary`, `entrywise_sup_norm_bound_of_unitary`,
`Metric.isCompact_of_isClosed_isBounded`, `LinearMap.continuous_of_finiteDimensional`) and
`Catlin.Standard.Polynomials.PolyIdentity` via `Catlin.Standard.Algebra.CompactnessNorms`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.Cited

/-- [found:compactness-norms] Compactness of the unitary group; norms on polynomial spaces:
(a) for every `d : ℕ`, the unitary group `U(d)` is compact, both as
`Matrix.unitaryGroup (Fin d) ℂ ⊆ Matrix (Fin d) (Fin d) ℂ` and as the image of
`Cn d ≃ₗᵢ[ℂ] Cn d` inside `Cn d →L[ℂ] Cn d` (so every sequence `U_seq : ℕ → (Cn d ≃ₗᵢ[ℂ] Cn d)`
admits a strictly increasing subsequence converging in `Cn d →L[ℂ] Cn d` to some
`U₀ : Cn d ≃ₗᵢ[ℂ] Cn d`);
(b) for every `d, q : ℕ`, the space `𝒫_d = MvPolynomial.restrictTotalDegree (Fin q ⊕ Fin q) ℂ d`
of complex polynomials of total degree `≤ d` in `(x, x̄)`, `x ∈ ℂ^q`, is finite-dimensional over
`ℂ`, and for every multi-index `(α, β)` (`α, β : Fin q → ℕ`) there is `C > 0` such that
`‖wirt α β (Poly.toFn p) 0‖ ≤ C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)`
for all `p : Poly (Fin q)` with `p.totalDegree ≤ d`. -/
theorem compactnessNorms :
    (∀ d : ℕ,
      IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) ∧
      IsCompact (Set.range fun U : Cn d ≃ₗᵢ[ℂ] Cn d =>
        U.toLinearIsometry.toContinuousLinearMap) ∧
      ∀ U_seq : ℕ → (Cn d ≃ₗᵢ[ℂ] Cn d),
        ∃ (U₀ : Cn d ≃ₗᵢ[ℂ] Cn d) (φ : ℕ → ℕ),
          StrictMono φ ∧
          Filter.Tendsto (fun k => (U_seq (φ k)).toLinearIsometry.toContinuousLinearMap)
            Filter.atTop (𝓝 U₀.toLinearIsometry.toContinuousLinearMap)) ∧
    (∀ d q : ℕ,
      FiniteDimensional ℂ (MvPolynomial.restrictTotalDegree (Fin q ⊕ Fin q) ℂ d) ∧
      ∀ α β : Fin q → ℕ,
        ∃ C : ℝ, 0 < C ∧
          ∀ p : Poly (Fin q), p.totalDegree ≤ d →
            ‖wirt α β (Poly.toFn p) 0‖ ≤
              C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1)) :=
  ⟨fun d => ⟨Standard.Algebra.isCompact_unitaryGroup,
             Standard.Algebra.isCompact_range_unitaryLinearIsometryEquiv d,
             Standard.Algebra.tendsto_subseq_unitaryLinearIsometryEquiv⟩,
   fun d q => ⟨Standard.Algebra.finiteDimensional_polyDegLe q d,
               Standard.Algebra.exists_wirt_le_sSup_ball_one q d⟩⟩

/-! ### Companion projections and corollaries for `W6c` (`FiniteJet`, `Reduction`, `Colength331`) -/

/-- Part (a), matrix form: `Matrix.unitaryGroup ι ℂ` is compact for any finite index type `ι`. -/
theorem compactnessNorms_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
  Standard.Algebra.isCompact_unitaryGroup

/-- Part (a), matrix subsequence form: every sequence in `Matrix.unitaryGroup ι ℂ` has a
convergent subsequence with limit in `Matrix.unitaryGroup ι ℂ`. -/
theorem compactnessNorms_unitaryGroup_subseq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Matrix ι ι ℂ} (hU : ∀ k : ℕ, U k ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (U ∘ φ) Filter.atTop (𝓝 U₀) :=
  Standard.Algebra.tendsto_subseq_unitaryGroup hU

/-- Part (a), unitary equivalence subsequence form on `Cn d` (used directly in
`Catlin.C87.W6.colength331`). -/
theorem compactnessNorms_unitaryEquiv_subseq {d : ℕ}
    (U_seq : ℕ → (Cn d ≃ₗᵢ[ℂ] Cn d)) :
    ∃ (U₀ : Cn d ≃ₗᵢ[ℂ] Cn d) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k => (U_seq (φ k)).toLinearIsometry.toContinuousLinearMap)
        Filter.atTop (𝓝 U₀.toLinearIsometry.toContinuousLinearMap) :=
  (compactnessNorms.1 d).2.2 U_seq

/-- Matrix entry convergence from operator convergence on `Cn` (for coefficient convergence of
`F_{w_k} - U_k G_{w_k}` in `Catlin.C87.W6.colength331` Step 4). -/
theorem compactnessNorms_clmMatrix_tendsto {m n : ℕ}
    {A_seq : ℕ → Cn m →L[ℂ] Cn n} {A₀ : Cn m →L[ℂ] Cn n}
    (h : Filter.Tendsto A_seq Filter.atTop (𝓝 A₀)) :
    Filter.Tendsto (fun k => clmMatrix (A_seq k)) Filter.atTop (𝓝 (clmMatrix A₀)) :=
  Standard.Algebra.tendsto_clmMatrix_of_tendsto h

/-- Sequential compactness of operator-norm bounded `n × m` complex matrices (for Jacobian limit
extraction in `Catlin.C87.W6.reduction` Step 4). -/
theorem compactnessNorms_matrix_subseq {m n : ℕ}
    {M : ℕ → Matrix (Fin n) (Fin m) ℂ} {C : ℝ}
    (hM : ∀ k : ℕ, ‖matrixToCLM (M k)‖ ≤ C) :
    ∃ (A : Matrix (Fin n) (Fin m) ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto (fun k => M (φ k)) Filter.atTop (𝓝 A) ∧
      ‖matrixToCLM A‖ ≤ C :=
  Standard.Algebra.tendsto_subseq_matrix_of_norm_clm_le hM

/-- Constant subsequence in any finite type (for minor-index stabilization in
`Catlin.C87.W6.reduction` Step 4). -/
theorem compactnessNorms_finite_subseq {α : Type*} [Finite α] (x : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  Standard.Algebra.exists_const_subseq_finite x

/-- Part (b), finite-dimensionality of `𝒫_{q, d}` over `ℂ`. -/
theorem compactnessNorms_finiteDimensional (d q : ℕ) :
    FiniteDimensional ℂ (MvPolynomial.restrictTotalDegree (Fin q ⊕ Fin q) ℂ d) :=
  (compactnessNorms.2 d q).1

/-- Part (b), two-sided equivalence of `L^∞(B(0, 1))` and the `ℓ^1` coefficient norm on
polynomials of total degree `≤ d`. -/
theorem compactnessNorms_norm_equiv (d q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        c₁ * (∑ ab ∈ Catlin.Standard.Calculus.biMidxLe q d, ‖Poly.zcoeff p ab.1 ab.2‖) ≤
          sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) ∧
        sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) ≤
          c₂ * (∑ ab ∈ Catlin.Standard.Calculus.biMidxLe q d, ‖Poly.zcoeff p ab.1 ab.2‖) :=
  Standard.Algebra.norm_equiv_polyDegLe q d

/-- Part (b), Wirtinger derivative bound at `0` by `sSup_{B(0, 1)} |p|` for fixed `(d, q, α, β)`. -/
theorem compactnessNorms_wirt_ball_one (d q : ℕ) (α β : Fin q → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ‖wirt α β (Poly.toFn p) 0‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) :=
  (compactnessNorms.2 d q).2 α β

/-- Part (b), pointwise `B(0, 1)` bound form (avoiding `sSup` at call sites) with uniform constant
over all `α, β : Fin q → ℕ`. -/
theorem compactnessNorms_wirt_ball_one_of_forall (d q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Poly (Fin q)) {B : ℝ},
        p.totalDegree ≤ d →
        (∀ x ∈ Metric.ball (0 : Cn q) 1, ‖Poly.toFn p x‖ ≤ B) →
        ∀ α β : Fin q → ℕ, ‖wirt α β (Poly.toFn p) 0‖ ≤ C * B := by
  obtain ⟨C, hC, hw⟩ := Standard.Algebra.exists_uniform_wirt_le_sSup_ball_one q d
  refine ⟨C, hC, fun p {B} hp hB α β => ?_⟩
  exact (hw p hp α β).trans
    (mul_le_mul_of_nonneg_left
      (Standard.Algebra.sSup_norm_toFn_ball_le_of_forall p zero_lt_one hB) hC.le)

/-- Part (b), rescaled `B^q(0, ρ)` finite-jet bound (used directly in Step 4 of
`Catlin.C87.W6.finiteJet`). -/
theorem compactnessNorms_wirt_ball_radius (d q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ρ B : ℝ}, 0 < ρ →
        ∀ (p : Poly (Fin q)), p.totalDegree ≤ d →
          ∀ (f : Cn q → ℂ),
            (∀ x ∈ Metric.ball (0 : Cn q) ρ, f x = Poly.toFn p x) →
            (∀ x ∈ Metric.ball (0 : Cn q) ρ, ‖f x‖ ≤ B) →
            ∀ α β : Fin q → ℕ,
              ρ ^ (midxAbs α + midxAbs β) * ‖wirt α β f 0‖ ≤ C * B ∧
              ‖wirt α β f 0‖ ≤ C * B * ρ ^ (-(midxAbs α : ℝ) - (midxAbs β : ℝ)) :=
  Standard.Algebra.exists_wirt_le_on_ball_radius q d

/-- Part (b), real `k`-th iterated Fréchet derivative bound at `0` by `sSup_{B(0, 1)} |p|`. -/
theorem compactnessNorms_iteratedFDeriv_ball_one (d q k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : Poly (Fin q), p.totalDegree ≤ d →
        ‖iteratedFDeriv ℝ k (Poly.toFn p) 0‖ ≤
          C * sSup ((fun x => ‖Poly.toFn p x‖) '' Metric.ball (0 : Cn q) 1) :=
  Standard.Algebra.exists_iteratedFDeriv_le_sSup_ball_one q d k

end Catlin.Cited

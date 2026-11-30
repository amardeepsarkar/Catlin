import Catlin.Standard.Psh.PshHolomorphicPullback

/-!
# Catlin.Cited.PshHolomorphicPullback

Foundational result `found:psh-holomorphic-pullback` (Chapter W3 Foundations):
holomorphic pull-back, complex Hessian chain rule `∂∂̄(r ∘ F) = F^* ∂∂̄r`, positive multiples, and
sums of `C²` plurisubharmonic functions (Hörmander, *An Introduction to Complex Analysis in
Several Variables*, Thm. 2.6.3 and Cor. 2.6.5).

Proved from Mathlib via `Catlin.Standard.Psh.PshHolomorphicPullback` (shared with the overlapping
leaf `found:W4-psh-restriction`
§1.3 item 5).

## Main declarations

* `Catlin.Cited.pshHolomorphicPullback`: primary `[found:psh-holomorphic-pullback]` theorem.
* Ergonomic projections and caller adapters (`pshHolomorphicPullback_comp`,
  `pshHolomorphicPullback_leviForm`, `pshHolomorphicPullback_univ`,
  `pshHolomorphicPullback_smul_pos`, `pshHolomorphicPullback_smul_nonneg`,
  `pshHolomorphicPullback_add`, `pshHolomorphicPullback_finset_sum`,
  `pshHolomorphicPullback_poly`, `pshHolomorphicPullback_kmaps`,
  `pshHolomorphicPullback_param`, `pshHolomorphicPullback_param_of_cn`,
  `pshHolomorphicPullback_param_fiber`, `pshHolomorphicPullback_param_fiber_poly`,
  `pshHolomorphicPullback_param_smul_pos`, `pshHolomorphicPullback_curve_variation`,
  `pshHolomorphicPullback_curve_variation_leviForm_e0`) for downstream callers in `W3` and `W4`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.Standard.Psh

namespace Catlin.Cited

/-- [found:psh-holomorphic-pullback] Holomorphic pull-back, positive multiples, and sums of `C²`
plurisubharmonic functions:
1. **(Holomorphic pull-back & chain rule)** If `U' ⊆ ℂᵐ` and `U ⊆ ℂⁿ` are open, `F : U' → U` is
   holomorphic (`DifferentiableOn ℂ F U'`, `Set.MapsTo F U' U`), and `r : ℂⁿ → ℝ` is `C²`
   plurisubharmonic on `U` (`IsPshOn U r`), then `r ∘ F` is `C²` plurisubharmonic on `U'`
   (`IsPshOn U' (r ∘ F)`), with complex Hessian given for all `w ∈ U'` and `ξ, η ∈ ℂᵐ` by the
   pull-back identity `∂∂̄(r ∘ F)(w)(ξ, η̄) = ∂∂̄r(F w)(dF(w)ξ, conj(dF(w)η))`.
2. **(Positive multiples)** If `c > 0` and `r` is `C²` plurisubharmonic on `U ⊆ ℂⁿ`, then `c · r`
   is `C²` plurisubharmonic on `U`.
3. **(Sums)** If `U ⊆ ℂⁿ` is open and `r₁, r₂` are `C²` plurisubharmonic on `U`, then `r₁ + r₂`
   is `C²` plurisubharmonic on `U`.

Reference: L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Thm. 2.6.3 and
Cor. 2.6.5. -/
theorem pshHolomorphicPullback :
    (∀ ⦃m n : ℕ⦄ ⦃U' : Set (Cn m)⦄ ⦃U : Set (Cn n)⦄ ⦃F : Cn m → Cn n⦄ ⦃r : Cn n → ℝ⦄,
      IsOpen U' → IsOpen U →
      DifferentiableOn ℂ F U' → Set.MapsTo F U' U →
      IsPshOn U r →
      IsPshOn U' (r ∘ F) ∧
        ∀ w ∈ U', ∀ ξ η : Cn m,
          LeviForm (r ∘ F) w ξ η =
            LeviForm r (F w) (fderiv ℂ F w ξ) (fderiv ℂ F w η)) ∧
    (∀ ⦃n : ℕ⦄ ⦃U : Set (Cn n)⦄ ⦃r : Cn n → ℝ⦄ ⦃c : ℝ⦄,
      0 < c → IsPshOn U r → IsPshOn U (fun z => c * r z)) ∧
    (∀ ⦃n : ℕ⦄ ⦃U : Set (Cn n)⦄ ⦃r₁ r₂ : Cn n → ℝ⦄,
      IsOpen U → IsPshOn U r₁ → IsPshOn U r₂ →
      IsPshOn U (fun z => r₁ z + r₂ z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n U' U F r hU' hU hF hMaps hr
    refine ⟨isPshOn_comp_holomorphic hU' hU hF hMaps hr, fun w hw ξ η => ?_⟩
    exact LeviForm_comp_holomorphic hU' hF hw (hr.1.contDiffAt (hU.mem_nhds (hMaps hw))) ξ η
  · intro n U r c hc hr
    exact isPshOn_const_mul_of_pos hc hr
  · intro n U r₁ r₂ hU hr₁ hr₂
    exact isPshOn_add hU hr₁ hr₂

/-! ## Ergonomic Projections & Downstream Caller Adapters -/

/-- Holomorphic pull-back projection of `pshHolomorphicPullback`. -/
theorem pshHolomorphicPullback_comp {m n : ℕ} {U' : Set (Cn m)} {U : Set (Cn n)}
    (hU' : IsOpen U') (hU : IsOpen U)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U') (hMaps : Set.MapsTo F U' U)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U' (r ∘ F) :=
  (pshHolomorphicPullback.1 hU' hU hF hMaps hr).1

/-- Complex Hessian chain-rule projection `∂∂̄(r ∘ F) = F^* ∂∂̄r` for any `C²` real function `r` on
an open set `U`. -/
theorem pshHolomorphicPullback_leviForm {m n : ℕ} {U' : Set (Cn m)} {U : Set (Cn n)}
    (hU' : IsOpen U') (hU : IsOpen U)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U') (hMaps : Set.MapsTo F U' U)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ 2 r U)
    {w : Cn m} (hw : w ∈ U') (ξ η : Cn m) :
    LeviForm (r ∘ F) w ξ η = LeviForm r (F w) (fderiv ℂ F w ξ) (fderiv ℂ F w η) :=
  LeviForm_comp_holomorphic hU' hF hw (hr.contDiffAt (hU.mem_nhds (hMaps hw))) ξ η

/-- Global holomorphic pull-back on `ℂᵐ` and `ℂⁿ`: `IsPshOn Set.univ r → IsPshOn Set.univ (r ∘ F)`. -/
theorem pshHolomorphicPullback_univ {m n : ℕ} {F : Cn m → Cn n} (hF : Differentiable ℂ F)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ F) :=
  isPshOn_univ_comp_differentiable hF hr

/-- Positive scalar multiple projection of `pshHolomorphicPullback`. -/
theorem pshHolomorphicPullback_smul_pos {n : ℕ} {U : Set (Cn n)} {c : ℝ} (hc : 0 < c)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U (fun z => c * r z) :=
  pshHolomorphicPullback.2.1 hc hr

/-- Nonnegative scalar multiple (`0 ≤ c`) extension of `pshHolomorphicPullback`. -/
theorem pshHolomorphicPullback_smul_nonneg {n : ℕ} {U : Set (Cn n)} {c : ℝ} (hc : 0 ≤ c)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U (fun z => c * r z) :=
  isPshOn_const_mul_of_nonneg hc hr

/-- Binary sum projection of `pshHolomorphicPullback` on an open set `U`. -/
theorem pshHolomorphicPullback_add {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r₁ r₂ : Cn n → ℝ} (hr₁ : IsPshOn U r₁) (hr₂ : IsPshOn U r₂) :
    IsPshOn U (fun z => r₁ z + r₂ z) :=
  pshHolomorphicPullback.2.2 hU hr₁ hr₂

/-- Finite sum of `C²` plurisubharmonic functions on an open set `U`. -/
theorem pshHolomorphicPullback_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Cn n)} (hU : IsOpen U)
    {r : ι → Cn n → ℝ} (hr : ∀ i ∈ s, IsPshOn U (r i)) :
    IsPshOn U (fun z => ∑ i ∈ s, r i z) :=
  isPshOn_finset_sum s hU hr

/-- Pull-back of `IsPshOn Set.univ r` along a holomorphic polynomial map `F : ℂᵐ → ℂⁿ`. -/
theorem pshHolomorphicPullback_poly {m n : ℕ} {F : Cn m → Cn n}
    (hF : ∀ k : Fin n, ∃ p : Poly (Fin m), p.IsHolomorphic ∧ (fun w => F w k) = Poly.toFn p)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ F) :=
  isPshOn_comp_poly hF hr

/-- Pull-back of `IsPshOn Set.univ r` along a weighted coordinate map `Ψ ∈ Kmaps μ`
(`c84:aux:W4-63-level` Step C8(c), `c84:aux:W3-linear-pullback`). -/
theorem pshHolomorphicPullback_kmaps {n : ℕ} {μ : Fin n → ℝ} {Ψ : Cn n → Cn n}
    (hΨ : Ψ ∈ Kmaps μ) {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ Ψ) :=
  isPshOn_comp_of_mem_Kmaps hΨ hr

/-- Joint plurisubharmonicity (`IsPshParam`) pull-back under a holomorphic map
`G : ℂᵐ × ℂᴹ → ℂⁿ × ℂᴺ`. -/
theorem pshHolomorphicPullback_param {m M n N : ℕ}
    {G : Cn m × Cn M → Cn n × Cn N} (hG : Differentiable ℂ G)
    {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (r ∘ G) :=
  isPshParam_comp_differentiable hG hr

/-- Joint plurisubharmonicity (`IsPshParam`) of `r ∘ G` for `IsPshOn Set.univ r` and holomorphic
`G : ℂᵐ × ℂᴹ → ℂⁿ` (`c84:aux:W3-family` Step 3(b)). -/
theorem pshHolomorphicPullback_param_of_cn {m M n : ℕ}
    {G : Cn m × Cn M → Cn n} (hG : Differentiable ℂ G)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshParam (r ∘ G) :=
  isPshParam_of_comp_differentiable hG hr

/-- Fiberwise holomorphic pull-back `(w, θ) ↦ r(Φ(w, θ), θ)` for `IsPshParam r`. -/
theorem pshHolomorphicPullback_param_fiber {n m N : ℕ}
    {Φ : Cn n × Cn N → Cn m} (hΦ : Differentiable ℂ Φ)
    {r : Cn m × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x : Cn n × Cn N => r (Φ x, x.2)) :=
  isPshParam_comp_fiber hΦ hr

/-- Fiberwise holomorphic polynomial pull-back `(w, θ) ↦ r(Φ(w, θ), θ)` for `IsPshParam r`
(`c84:aux:W3-hol-normalization` Step 13(e), `c84:aux:W3-R1` Step 6(i)). -/
theorem pshHolomorphicPullback_param_fiber_poly {n m N : ℕ}
    {Φ : Cn n × Cn N → Cn m}
    (hΦ : ∀ k : Fin m,
      ∃ q : Poly (Fin n ⊕ Fin N), q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q)
    {r : Cn m × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x : Cn n × Cn N => r (Φ x, x.2)) :=
  isPshParam_comp_fiber_poly hΦ hr

/-- Positive scalar multiple of `IsPshParam` (`c84:aux:W3-scaling` Step 4). -/
theorem pshHolomorphicPullback_param_smul_pos {n N : ℕ} {c : ℝ} (hc : 0 < c)
    {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x => c * r x) :=
  isPshParam_const_mul_of_pos hc hr

/-- Curve-variation pull-back `G(u, θ) = r(γ(θ) + u • Y(θ))` on `ℂ²`
(`c84:aux:W3-lin-coeff-hol` Step 1, `c84:aux:W3-rank-R` Step 4). -/
theorem pshHolomorphicPullback_curve_variation {N : ℕ} {r : Cn N → ℝ} (hr : IsPshOn Set.univ r)
    {γ Y : ℂ → Cn N} (hγ : Differentiable ℂ γ) (hY : Differentiable ℂ Y) :
    IsPshOn Set.univ (fun w : Cn 2 => r (γ (w 1) + (w 0) • Y (w 1))) :=
  isPshOn_curve_variation hr hγ hY

/-- Explicit `∂_u ∂_{ū}` Levi entry of `G(u, θ) = r(γ(θ) + u • Y(θ))` along `Cn.e 0`
(`c84:aux:W3-rank-R` Step 4). -/
theorem pshHolomorphicPullback_curve_variation_leviForm_e0 {N : ℕ} {r : Cn N → ℝ}
    {γ Y : ℂ → Cn N} (hγ : Differentiable ℂ γ) (hY : Differentiable ℂ Y)
    (w : Cn 2) (hr : ContDiffAt ℝ 2 r (γ (w 1) + (w 0) • Y (w 1))) :
    LeviForm (fun z : Cn 2 => r (γ (z 1) + (z 0) • Y (z 1))) w (Cn.e 0) (Cn.e 0) =
      LeviForm r (γ (w 1) + (w 0) • Y (w 1)) (Y (w 1)) (Y (w 1)) :=
  LeviForm_curve_variation_e0 hγ hY w hr

end Catlin.Cited

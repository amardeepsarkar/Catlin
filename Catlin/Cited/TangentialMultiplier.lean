import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5a.ChartIdentify
import Catlin.C87.W5c.Dyadic

/-!
# Catlin.Cited.TangentialMultiplier

Foundational result `found:tangential-multiplier` (Chapter W5 Foundations, Axiom 35.92,
`blueprint/src/chapters/W5_foundations.tex:107`; Hörmander, *ALPDO I*, Thms. 7.1.5, 7.1.10):

Let `m ∈ C^∞(ℝ^d)` have polynomially bounded derivatives (`‖∂^β m(ξ)‖ ≤ C_β ⟨ξ⟩^{N_β}`,
equivalently `Function.HasTemperateGrowth m`). For `g ∈ 𝒮(ℝ^{d+1})`, define the slicewise
tangential Fourier multiplier `(m(D_x) g)(x, r) := ℱ⁻¹(m · ℱ(g(·, r)))(x)`
(`Catlin.C87.tangentialMultiplierFn`). Then:
1. `m(D_x) g ∈ 𝒮(ℝ^{d+1})`;
2. `∂_r (m(D_x) g) = m(D_x) (∂_r g)`;
3. `∂_{x_α} (m(D_x) g) = m(D_x) (∂_{x_α} g)`;
4. `m₁(D_x) (m₂(D_x) g) = (m₁ * m₂)(D_x) g`;
5. `C_c^∞(ℝ^{d+1}) ⊂ 𝒮(ℝ^{d+1})` is stable under multiplication by `C_c^∞`, and `𝒮(ℝ^{d+1})` is
   stable under multiplication by `C_c^∞(ℝ^{d+1})`.

Proved completely (`0 sorry`, `0` custom axioms) from Mathlib via
`Catlin.Standard.FourierSobolev.TangentialMultiplier`, together with direct clause projections
and downstream adapters for:
* `c87:lem:2.5` (`Catlin.C87.lem25`),
* `pde:thm:lemma-E` (`Catlin.C87.lemmaE`),
* `pde:lem:W5-localize` (`Catlin.C87.localizeDomain`), and
* `W5d` half-space / `ClassC` commutator and trace arguments.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate FourierTransform LineDeriv Topology SchwartzMap ENNReal
open Catlin Catlin.Standard.FourierSobolev Catlin.Standard.FourierSobolev.TangentialMultiplier

namespace Catlin.Cited

section StandardBridges

/-- Definitional agreement between `japaneseBracket'` and `Catlin.C87.japaneseBracket`. -/
theorem japaneseBracket_eq {E : Type*} [NormedAddCommGroup E] (ξ : E) :
    japaneseBracket' ξ = C87.japaneseBracket ξ := rfl

/-- Normalization agreement `unitaryScale (finrank ℝ (TangentialSpace d)) = C87.fourierScale d`. -/
theorem fourierScale_eq (d : ℕ) :
    unitaryScale (Module.finrank ℝ (C87.TangentialSpace d)) = C87.fourierScale d := by
  unfold unitaryScale C87.fourierScale
  rw [finrank_euclideanSpace_fin]

/-- Agreement of the `(2π)^{-d/2}`-normalized Fourier integral on `TangentialSpace d`. -/
theorem fourierIntegralRd_eq {d : ℕ} (f : C87.TangentialSpace d → ℂ)
    (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd f ξ = unitaryFourierIntegral f ξ := by
  unfold C87.fourierIntegralRd unitaryFourierIntegral
  rw [fourierScale_eq]

/-- Agreement of the `(2π)^{-d/2}`-normalized inverse Fourier integral on `TangentialSpace d`. -/
theorem fourierInvIntegralRd_eq {d : ℕ} (g : C87.TangentialSpace d → ℂ)
    (x : C87.TangentialSpace d) :
    C87.fourierInvIntegralRd g x = unitaryFourierInvIntegral g x := by
  unfold C87.fourierInvIntegralRd unitaryFourierInvIntegral
  rw [fourierScale_eq]

/-- Agreement of `C87.fourierMultiplierFn` with `unitaryFourierMultFn`. -/
theorem fourierMultiplierFn_eq {d : ℕ} (m : C87.TangentialSpace d → ℂ)
    (f : C87.TangentialSpace d → ℂ) :
    C87.fourierMultiplierFn m f = unitaryFourierMultFn m f := by
  funext x
  unfold C87.fourierMultiplierFn unitaryFourierMultFn
  rw [fourierInvIntegralRd_eq]
  congr 1
  funext ξ
  rw [fourierIntegralRd_eq]

/-- Agreement of `C87.tangentialMultiplierFn` with `tangentialMultFn`. -/
theorem tangentialMultiplierFn_eq {d : ℕ} (m : C87.TangentialSpace d → ℂ)
    (g : C87.TangentialSpace d × ℝ → ℂ) :
    C87.tangentialMultiplierFn m g = tangentialMultFn m g := by
  funext y
  unfold C87.tangentialMultiplierFn tangentialMultFn
  rw [fourierInvIntegralRd_eq]
  congr 1
  funext ξ
  rw [fourierIntegralRd_eq]

/-- Coordinate multi-index derivative `∂^β m` on `TangentialSpace d = ℝ^d`. -/
noncomputable def tangentialCoordDeriv {d : ℕ} (β : Fin d → ℕ)
    (m : C87.TangentialSpace d → ℂ) : C87.TangentialSpace d → ℂ :=
  coordMultiDeriv (EuclideanSpace.basisFun (Fin d) ℝ) β m

/-- Sufficiency of coordinate multi-index polynomial bounds `‖∂^β m(ξ)‖ ≤ C_β ⟨ξ⟩^{N_β}`
for `Function.HasTemperateGrowth m`. -/
theorem hasTemperateGrowth_of_coordDeriv {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    (hm_smooth : ContDiff ℝ ∞ m)
    (hm_bound : ∀ β : Fin d → ℕ, ∃ (N C : ℝ), 0 ≤ C ∧
      ∀ ξ : C87.TangentialSpace d,
        ‖tangentialCoordDeriv β m ξ‖ ≤ C * C87.japaneseBracket ξ ^ N) :
    m.HasTemperateGrowth :=
  hasTemperateGrowth_of_coordMultiDeriv_japaneseBracket
    (EuclideanSpace.basisFun (Fin d) ℝ) hm_smooth hm_bound

/-- Continuous `ℂ`-linear tangential multiplier `m(D_x)` on `𝓢(TangentialSpace d × ℝ, ℂ)`. -/
noncomputable def tangentialMultiplierSchwartz {d : ℕ} (m : C87.TangentialSpace d → ℂ) :
    𝓢(C87.TangentialSpace d × ℝ, ℂ) →L[ℂ] 𝓢(C87.TangentialSpace d × ℝ, ℂ) :=
  tangentialMultCLM m

@[simp] theorem tangentialMultiplierSchwartz_apply {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) (y : C87.TangentialSpace d × ℝ) :
    tangentialMultiplierSchwartz m g y = C87.tangentialMultiplierFn m g y := by
  rw [tangentialMultiplierFn_eq]
  exact tangentialMultCLM_apply_eq_tangentialMultFn hm g y

/-- Continuous `ℂ`-linear Fourier multiplier `m(D)` on `𝓢(TangentialSpace d, ℂ)`. -/
noncomputable def fourierMultiplierSchwartz {d : ℕ} (m : C87.TangentialSpace d → ℂ) :
    𝓢(C87.TangentialSpace d, ℂ) →L[ℂ] 𝓢(C87.TangentialSpace d, ℂ) :=
  unitaryFourierMultCLM m

@[simp] theorem fourierMultiplierSchwartz_apply {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (x : C87.TangentialSpace d) :
    fourierMultiplierSchwartz m f x = C87.fourierMultiplierFn m f x := by
  rw [fourierMultiplierFn_eq]
  exact (unitaryFourierMultFn_schwartz hm f x).symm

end StandardBridges

section MainTheorem

/-- [found:tangential-multiplier] Tangential Fourier multipliers on `ℝ^d × ℝ`
(`Catlin.C87.TangentialSpace d × ℝ`):
Let `m : ℝ^d → ℂ` be smooth (`C^∞`) with polynomially bounded derivatives
(`Function.HasTemperateGrowth m`, equivalently `‖iteratedFDeriv ℝ n m ξ‖ ≤ C_n ⟨ξ⟩^{N_n}`, and
implied by coordinate multi-index bounds `‖∂^β m(ξ)‖ ≤ C_β ⟨ξ⟩^{N_β}`). Then for every
`g ∈ 𝒮(ℝ^d × ℝ, ℂ)`:
1. **(Schwartz preservation)** `m(D_x) g ∈ 𝒮(ℝ^d × ℝ, ℂ)` (`tangentialMultiplierFn m g` agrees
   everywhere with a Schwartz function);
2. **(Normal derivative commutation)** `∂_r (m(D_x) g) = m(D_x) (∂_r g)` everywhere;
3. **(Tangential derivative commutation)** `∂_{x_α} (m(D_x) g) = m(D_x) (∂_{x_α} g)` for every
   `α : Fin d` (and indeed for every directional derivative `fderiv ℝ · · v`);
4. **(Composition)** `m₁(D_x) (m₂(D_x) g) = (m₁ * m₂)(D_x) g` for temperate-growth `m₁, m₂`;
5. **(`C_c^∞` and `𝒮` stability)** `C_c^∞(ℝ^{d+1}) ⊂ 𝒮(ℝ^{d+1})` is stable under multiplication,
   and `𝒮(ℝ^{d+1})` is stable under multiplication by `C_c^∞(ℝ^{d+1})`.
Reference: Hörmander, *ALPDO I*, Thms. 7.1.5, 7.1.10. -/
theorem tangentialMultiplier : ∀ (d : ℕ),
    (∀ (m : C87.TangentialSpace d → ℂ),
      (m.HasTemperateGrowth ↔
        ContDiff ℝ ∞ m ∧
          ∀ n : ℕ, ∃ (N C : ℝ), 0 ≤ C ∧
            ∀ ξ : C87.TangentialSpace d,
              ‖iteratedFDeriv ℝ n m ξ‖ ≤ C * C87.japaneseBracket ξ ^ N) ∧
      ((ContDiff ℝ ∞ m ∧
          ∀ β : Fin d → ℕ, ∃ (N C : ℝ), 0 ≤ C ∧
            ∀ ξ : C87.TangentialSpace d,
              ‖tangentialCoordDeriv β m ξ‖ ≤ C * C87.japaneseBracket ξ ^ N) →
        m.HasTemperateGrowth)) ∧
    (∀ {m : C87.TangentialSpace d → ℂ}, m.HasTemperateGrowth →
      ∀ (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)),
        (∃ mg : 𝓢(C87.TangentialSpace d × ℝ, ℂ),
          ∀ y : C87.TangentialSpace d × ℝ,
            mg y = C87.tangentialMultiplierFn m g y) ∧
        (∀ y : C87.TangentialSpace d × ℝ,
          C87.partialNormal (C87.tangentialMultiplierFn m g) y =
            C87.tangentialMultiplierFn m (C87.partialNormal g) y) ∧
        (∀ (α : Fin d) (y : C87.TangentialSpace d × ℝ),
          C87.partialTangential α (C87.tangentialMultiplierFn m g) y =
            C87.tangentialMultiplierFn m (C87.partialTangential α g) y) ∧
        (∀ (v : C87.TangentialSpace d × ℝ) (y : C87.TangentialSpace d × ℝ),
          fderiv ℝ (C87.tangentialMultiplierFn m g) y v =
            C87.tangentialMultiplierFn m (fun z => fderiv ℝ g z v) y)) ∧
    (∀ {m₁ m₂ : C87.TangentialSpace d → ℂ},
      m₁.HasTemperateGrowth → m₂.HasTemperateGrowth →
      ∀ (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) (y : C87.TangentialSpace d × ℝ),
        C87.tangentialMultiplierFn m₁ (C87.tangentialMultiplierFn m₂ g) y =
          C87.tangentialMultiplierFn (m₁ * m₂) g y) ∧
    ((∀ {f : C87.TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∃ F : 𝓢(C87.TangentialSpace d × ℝ, ℂ), ∀ y, F y = f y) ∧
      (∀ {f₁ f₂ : C87.TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ f₁ → HasCompactSupport f₁ →
        ContDiff ℝ ∞ f₂ → HasCompactSupport f₂ →
        ContDiff ℝ ∞ (f₁ * f₂) ∧ HasCompactSupport (f₁ * f₂) ∧
        ∃ F : 𝓢(C87.TangentialSpace d × ℝ, ℂ), ∀ y, F y = (f₁ * f₂) y) ∧
      (∀ {f : C87.TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)),
          ContDiff ℝ ∞ (fun y => f y * g y) ∧ HasCompactSupport (fun y => f y * g y) ∧
          ∃ F : 𝓢(C87.TangentialSpace d × ℝ, ℂ), ∀ y, F y = f y * g y)) := by
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨hasTemperateGrowth_iff_japaneseBracket, fun ⟨hs, hb⟩ => ?_⟩
    exact hasTemperateGrowth_of_coordDeriv hs hb
  · intro m hm g
    refine ⟨⟨tangentialMultiplierSchwartz m g, fun y => tangentialMultiplierSchwartz_apply hm g y⟩,
      ?_, ?_, ?_⟩
    · intro y
      rw [tangentialMultiplierFn_eq, tangentialMultiplierFn_eq]
      exact fderiv_tangentialMultFn_apply hm g y (0, 1)
    · intro α y
      rw [tangentialMultiplierFn_eq, tangentialMultiplierFn_eq]
      exact fderiv_tangentialMultFn_apply hm g y (C87.tangentialUnit α)
    · intro v y
      rw [tangentialMultiplierFn_eq, tangentialMultiplierFn_eq]
      exact fderiv_tangentialMultFn_apply hm g y v
  · intro m₁ m₂ hm₁ hm₂ g y
    rw [tangentialMultiplierFn_eq, tangentialMultiplierFn_eq, tangentialMultiplierFn_eq]
    exact tangentialMultFn_comp hm₁ hm₂ g y
  · refine ⟨?_, ?_, ?_⟩
    · intro f hf_s hf_c
      exact ⟨ccInfToSchwartz hf_s hf_c, fun _ => rfl⟩
    · intro f₁ f₂ hf₁_s hf₁_c hf₂_s hf₂_c
      obtain ⟨hs, hc⟩ := ccInf_mul_ccInf hf₁_s hf₁_c hf₂_s hf₂_c
      exact ⟨hs, hc, ⟨ccInfToSchwartz hs hc, fun _ => rfl⟩⟩
    · intro f hf_s hf_c g
      obtain ⟨hs, hc⟩ := ccInf_mul_schwartz_smooth hf_s hf_c g
      exact ⟨hs, hc, ⟨ccInfMulSchwartz hf_s hf_c g, fun y => ccInfMulSchwartz_apply hf_s hf_c g y⟩⟩

end MainTheorem

section ClauseProjections

variable {d : ℕ}

/-- Clause 1 of `tangentialMultiplier`: `m(D_x) g ∈ 𝒮(ℝ^d × ℝ, ℂ)`. -/
theorem tangentialMultiplier_mem_schwartz {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) :
    ∃ mg : 𝓢(C87.TangentialSpace d × ℝ, ℂ),
      ∀ y : C87.TangentialSpace d × ℝ, mg y = C87.tangentialMultiplierFn m g y :=
  ((tangentialMultiplier d).2.1 hm g).1

/-- Clause 2 of `tangentialMultiplier`: `∂_r (m(D_x) g) = m(D_x) (∂_r g)` on `𝒮(ℝ^d × ℝ, ℂ)`. -/
theorem partialNormal_tangentialMultiplierFn {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ))
    (y : C87.TangentialSpace d × ℝ) :
    C87.partialNormal (C87.tangentialMultiplierFn m g) y =
      C87.tangentialMultiplierFn m (C87.partialNormal g) y :=
  ((tangentialMultiplier d).2.1 hm g).2.1 y

/-- Clause 3 of `tangentialMultiplier`: `∂_{x_α} (m(D_x) g) = m(D_x) (∂_{x_α} g)` on `𝒮(ℝ^d × ℝ, ℂ)`. -/
theorem partialTangential_tangentialMultiplierFn {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ))
    (α : Fin d) (y : C87.TangentialSpace d × ℝ) :
    C87.partialTangential α (C87.tangentialMultiplierFn m g) y =
      C87.tangentialMultiplierFn m (C87.partialTangential α g) y :=
  ((tangentialMultiplier d).2.1 hm g).2.2.1 α y

/-- Arbitrary directional derivative commutation for `tangentialMultiplierFn` on `𝒮(ℝ^d × ℝ, ℂ)`. -/
theorem fderiv_tangentialMultiplierFn_apply {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ))
    (v y : C87.TangentialSpace d × ℝ) :
    fderiv ℝ (C87.tangentialMultiplierFn m g) y v =
      C87.tangentialMultiplierFn m (fun z => fderiv ℝ g z v) y :=
  ((tangentialMultiplier d).2.1 hm g).2.2.2 v y

/-- Chart partial derivative commutation for `tangentialMultiplierFn` on `𝒮(ChartSpace n, ℂ)`. -/
theorem partialChart_tangentialMultiplierFn {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(C87.ChartSpace n, ℂ)) (μ : Fin (2 * n)) (y : C87.ChartSpace n) :
    C87.partialChart μ (C87.tangentialMultiplierFn m g) y =
      C87.tangentialMultiplierFn m (C87.partialChart μ g) y :=
  fderiv_tangentialMultiplierFn_apply hm g (C87.chartBasisVec n μ) y

/-- Clause 4 of `tangentialMultiplier`: `m₁(D_x) (m₂(D_x) g) = (m₁ * m₂)(D_x) g` on `𝒮(ℝ^d × ℝ, ℂ)`. -/
theorem tangentialMultiplierFn_comp {m₁ m₂ : C87.TangentialSpace d → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth)
    (g : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) (y : C87.TangentialSpace d × ℝ) :
    C87.tangentialMultiplierFn m₁ (C87.tangentialMultiplierFn m₂ g) y =
      C87.tangentialMultiplierFn (m₁ * m₂) g y :=
  (tangentialMultiplier d).2.2.1 hm₁ hm₂ g y

end ClauseProjections

section DownstreamAdapters

/-! ### 1. `ℝ^d` multiplier and dyadic adapters (for `c87:lem:2.5`) -/

/-- Every dyadic symbol `D.symbol d k` has temperate growth. -/
theorem dyadic_symbol_hasTemperateGrowth (D : C87.DyadicCutoff) (d k : ℕ) :
    (D.symbol d k).HasTemperateGrowth :=
  hasTemperateGrowth_of_compactSupport (D.contDiff_symbol d k) (D.hasCompactSupport_symbol d k)

/-- `C87.fourierMultiplierFn m` preserves `𝓢(ℝ^d, ℂ)`. -/
theorem fourierMultiplierFn_mem_schwartz {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (f : 𝓢(C87.TangentialSpace d, ℂ)) :
    ∃ mf : 𝓢(C87.TangentialSpace d, ℂ),
      ∀ x : C87.TangentialSpace d, mf x = C87.fourierMultiplierFn m f x :=
  ⟨fourierMultiplierSchwartz m f, fun x => fourierMultiplierSchwartz_apply hm f x⟩

/-- `C87.fourierMultiplierFn m` commutes with directional derivatives on `𝓢(ℝ^d, ℂ)`. -/
theorem fderiv_fourierMultiplierFn_apply {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (f : 𝓢(C87.TangentialSpace d, ℂ))
    (x v : C87.TangentialSpace d) :
    fderiv ℝ (C87.fourierMultiplierFn m f) x v =
      C87.fourierMultiplierFn m (fun y => fderiv ℝ f y v) x := by
  rw [fourierMultiplierFn_eq, fourierMultiplierFn_eq]
  exact fderiv_unitaryFourierMultFn_apply hm f x v

/-- `C87.fourierMultiplierFn m` commutes with coordinate derivatives `∂_{x_α}` on `𝓢(ℝ^d, ℂ)`
(`c87:lem:2.5` Step 1). -/
theorem fourierMultiplierFn_comm_fderiv_single {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) (f : 𝓢(C87.TangentialSpace d, ℂ))
    (α : Fin d) (x : C87.TangentialSpace d) :
    fderiv ℝ (C87.fourierMultiplierFn m f) x (EuclideanSpace.single α 1) =
      C87.fourierMultiplierFn m
        (fun y => fderiv ℝ f y (EuclideanSpace.single α 1)) x :=
  fderiv_fourierMultiplierFn_apply hm f x (EuclideanSpace.single α 1)

/-- Dyadic operator `D.P_fn k` preserves `𝓢(ℝ^d, ℂ)`. -/
theorem dyadic_P_fn_mem_schwartz (D : C87.DyadicCutoff) {d : ℕ} (k : ℕ)
    (f : 𝓢(C87.TangentialSpace d, ℂ)) :
    ∃ pf : 𝓢(C87.TangentialSpace d, ℂ),
      ∀ x : C87.TangentialSpace d, pf x = D.P_fn k f x :=
  fourierMultiplierFn_mem_schwartz (dyadic_symbol_hasTemperateGrowth D d k) f

/-- Dyadic operator `D.P_fn k` commutes with `∂_{x_α}` on `𝓢(ℝ^d, ℂ)` (`c87:lem:2.5` Step 1). -/
theorem dyadic_P_fn_comm_fderiv_single (D : C87.DyadicCutoff) {d : ℕ} (k : ℕ)
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (α : Fin d) (x : C87.TangentialSpace d) :
    fderiv ℝ (D.P_fn k f) x (EuclideanSpace.single α 1) =
      D.P_fn k (fun y => fderiv ℝ f y (EuclideanSpace.single α 1)) x :=
  fourierMultiplierFn_comm_fderiv_single (dyadic_symbol_hasTemperateGrowth D d k) f α x

/-- Composition law for `C87.fourierMultiplierFn` on `𝓢(ℝ^d, ℂ)`. -/
theorem fourierMultiplierFn_comp {d : ℕ} {m₁ m₂ : C87.TangentialSpace d → ℂ}
    (hm₁ : m₁.HasTemperateGrowth) (hm₂ : m₂.HasTemperateGrowth)
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (x : C87.TangentialSpace d) :
    C87.fourierMultiplierFn m₁ (C87.fourierMultiplierFn m₂ f) x =
      C87.fourierMultiplierFn (m₁ * m₂) f x := by
  rw [fourierMultiplierFn_eq, fourierMultiplierFn_eq, fourierMultiplierFn_eq]
  exact unitaryFourierMultFn_comp hm₁ hm₂ f x

/-! ### 2. Bessel symbols, `ClassC`, and half-space adapters (for `LemmaE`, `LocalizeDomain`, `Lem25`, `W5d`) -/

/-- Every Bessel potential symbol `ξ ↦ ⟨ξ⟩^t` (`t : ℝ`) has temperate growth (`pde:thm:lemma-E`). -/
theorem besselSymbol_hasTemperateGrowth {d : ℕ} (t : ℝ) :
    (fun ξ : C87.TangentialSpace d => ((C87.japaneseBracket ξ ^ t : ℝ) : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_japaneseBracket'_rpow t

/-- Tangential multipliers of temperate growth preserve `ClassC d`. -/
theorem tangentialMultiplier_mem_classC {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    (hm : m.HasTemperateGrowth) {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    C87.tangentialMultiplierFn m a ∈ C87.ClassC d := by
  rcases ha with ⟨aTilde, haTilde⟩
  refine ⟨tangentialMultiplierSchwartz m aTilde, fun y hy => ?_⟩
  dsimp only
  rw [tangentialMultiplierSchwartz_apply hm aTilde y]
  exact C87.eqOn_tangentialMultiplierFn_halfSpaceClosed m haTilde hy

/-- Multiplication by real-valued `η ∈ C_c^∞(ℝ^d × ℝ, ℝ)` on `ClassC d` yields a compactly
supported smooth extension with topological support inside `tsupport η` (`pde:thm:lemma-E` Step 2,
`pde:lem:W5-localize` Step 1). -/
theorem real_ccInf_mul_classC_ext {d : ℕ} {η : C87.TangentialSpace d × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    ∃ wTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ),
      HasCompactSupport (wTilde : C87.TangentialSpace d × ℝ → ℂ) ∧
      tsupport (wTilde : C87.TangentialSpace d × ℝ → ℂ) ⊆ tsupport η ∧
      C87.IsSchwartzExtOnHalfSpace (fun y => (η y : ℂ) * a y) wTilde := by
  rcases ha with ⟨aTilde, haTilde⟩
  let wTilde := realCcInfMulSchwartz hη_smooth hη_supp aTilde
  refine ⟨wTilde, ?_, ?_, fun y hy => ?_⟩
  · have hfn : (wTilde : C87.TangentialSpace d × ℝ → ℂ) = fun y => (η y : ℂ) * aTilde y :=
      funext fun y => realCcInfMulSchwartz_apply hη_smooth hη_supp aTilde y
    rw [hfn]
    exact (hη_supp.comp_left Complex.ofReal_zero).mul_right
  · refine closure_minimal (fun y hy => ?_) isClosed_closure
    rw [Function.mem_support] at hy
    rw [realCcInfMulSchwartz_apply hη_smooth hη_supp aTilde y] at hy
    have hη0 : η y ≠ 0 := fun h0 => hy (by simp [h0])
    exact subset_closure hη0
  · dsimp only
    rw [realCcInfMulSchwartz_apply hη_smooth hη_supp aTilde y]
    exact congrArg ((η y : ℂ) * ·) (haTilde hy)

/-- `ClassC d` is closed under multiplication by real-valued `η ∈ C_c^∞(ℝ^d × ℝ, ℝ)`. -/
theorem real_ccInf_mul_classC_mem_classC {d : ℕ} {η : C87.TangentialSpace d × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    (fun y => (η y : ℂ) * a y) ∈ C87.ClassC d :=
  let ⟨wTilde, _, _, hw⟩ := real_ccInf_mul_classC_ext hη_smooth hη_supp ha
  ⟨wTilde, hw⟩

/-- `ClassC d` is closed under multiplication by complex-valued `ψ ∈ C_c^∞(ℝ^d × ℝ, ℂ)`. -/
theorem ccInf_mul_classC_mem_classC {d : ℕ} {ψ : C87.TangentialSpace d × ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    (fun y => ψ y * a y) ∈ C87.ClassC d := by
  rcases ha with ⟨aTilde, haTilde⟩
  refine ⟨ccInfMulSchwartz hψ_smooth hψ_supp aTilde, fun y hy => ?_⟩
  dsimp only
  rw [ccInfMulSchwartz_apply hψ_smooth hψ_supp aTilde y]
  exact congrArg (ψ y * ·) (haTilde hy)

/-- Dyadic tangential operators `D.P_tan k` preserve `ClassC d` (`pde:lem:W5-localize`). -/
theorem dyadic_P_tan_mem_classC (D : C87.DyadicCutoff) {d : ℕ} (k : ℕ)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    D.P_tan k a ∈ C87.ClassC d :=
  tangentialMultiplier_mem_classC (dyadic_symbol_hasTemperateGrowth D d k) ha

/-- Localized dyadic pieces `(η · D.P_tan k a)` lie in `ClassC d` (`pde:lem:W5-localize` Step 1). -/
theorem localized_dyadic_mem_classC (D : C87.DyadicCutoff) {d : ℕ} (k : ℕ)
    {η : C87.TangentialSpace d × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    (fun y => (η y : ℂ) * D.P_tan k a y) ∈ C87.ClassC d :=
  real_ccInf_mul_classC_mem_classC hη_smooth hη_supp (dyadic_P_tan_mem_classC D k ha)

/-- Boundary-trace vanishing preservation: if `a (·, 0) = 0`, then `m(D_x) a (·, 0) = 0`
(`pde:lem:W5-localize` Step 2). -/
theorem boundaryTrace_tangentialMultiplierFn_eq_zero {d : ℕ}
    (m : C87.TangentialSpace d → ℂ) {a : C87.TangentialSpace d × ℝ → ℂ}
    (ha0 : ∀ x : C87.TangentialSpace d, a (x, 0) = 0) (x : C87.TangentialSpace d) :
    C87.tangentialMultiplierFn m a (x, 0) = 0 := by
  simp [C87.tangentialMultiplierFn, C87.fourierIntegralRd, C87.fourierInvIntegralRd, ha0]

/-- Slice-locality on `halfSpaceOpen d` (`r < 0`): if `g₁ = g₂` on `halfSpaceOpen d`, then
`m(D_x) g₁ = m(D_x) g₂` on `halfSpaceOpen d`. -/
theorem eqOn_tangentialMultiplierFn_halfSpaceOpen {d : ℕ} (m : C87.TangentialSpace d → ℂ)
    {g₁ g₂ : C87.TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn g₁ g₂ (C87.halfSpaceOpen d)) :
    Set.EqOn (C87.tangentialMultiplierFn m g₁) (C87.tangentialMultiplierFn m g₂)
      (C87.halfSpaceOpen d) := by
  intro y hy
  have hslice : (fun x' => g₁ (x', y.2)) = fun x' => g₂ (x', y.2) :=
    funext fun x' => heq hy
  simp only [C87.tangentialMultiplierFn, hslice]

/-- If `a` agrees with `aTilde ∈ 𝒮` on `halfSpaceClosed d`, then on the open half-space
`halfSpaceOpen d` (`r < 0`), every directional derivative `fderiv ℝ a y v` equals
`fderiv ℝ aTilde y v` (`= (∂_{v} aTilde) y`). -/
theorem fderiv_schwartzExt_eqOn_halfSpaceOpen {d : ℕ}
    {a : C87.TangentialSpace d × ℝ → ℂ} {aTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ)}
    (ha : C87.IsSchwartzExtOnHalfSpace a aTilde) (v y : C87.TangentialSpace d × ℝ)
    (hy : y ∈ C87.halfSpaceOpen d) :
    fderiv ℝ a y v = fderiv ℝ aTilde y v := by
  have hev : a =ᶠ[𝓝 y] aTilde := by
    filter_upwards [(C87.isOpen_halfSpaceOpen d).mem_nhds hy] with z hz
    exact (ha (C87.halfSpaceOpen_subset_closed d hz)).symm
  rw [hev.fderiv_eq]

theorem partialNormal_schwartzExt_eqOn_halfSpaceOpen {d : ℕ}
    {a : C87.TangentialSpace d × ℝ → ℂ} {aTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ)}
    (ha : C87.IsSchwartzExtOnHalfSpace a aTilde) :
    Set.EqOn (C87.partialNormal a) (C87.partialNormal aTilde) (C87.halfSpaceOpen d) :=
  fun y hy => fderiv_schwartzExt_eqOn_halfSpaceOpen ha (0, 1) y hy

theorem partialTangential_schwartzExt_eqOn_halfSpaceOpen {d : ℕ}
    {a : C87.TangentialSpace d × ℝ → ℂ} {aTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ)}
    (ha : C87.IsSchwartzExtOnHalfSpace a aTilde) (α : Fin d) :
    Set.EqOn (C87.partialTangential α a) (C87.partialTangential α aTilde)
      (C87.halfSpaceOpen d) :=
  fun y hy => fderiv_schwartzExt_eqOn_halfSpaceOpen ha (C87.tangentialUnit α) y hy

theorem partialChart_schwartzExt_eqOn_halfSpaceOpen {n : ℕ}
    {a : C87.ChartSpace n → ℂ} {aTilde : 𝓢(C87.ChartSpace n, ℂ)}
    (ha : C87.IsSchwartzExtOnHalfSpace a aTilde) (μ : Fin (2 * n)) :
    Set.EqOn (C87.partialChart μ a) (C87.partialChart μ aTilde)
      (C87.halfSpaceOpen (2 * n - 1)) :=
  fun y hy => fderiv_schwartzExt_eqOn_halfSpaceOpen ha (C87.chartBasisVec n μ) y hy

/-- For `a ∈ ClassC d` and a Schwartz extension `aTilde`, `C87.partialNormal aTilde ∈ ClassC d`. -/
theorem partialNormal_schwartz_mem_classC {d : ℕ} (aTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) :
    C87.partialNormal (aTilde : C87.TangentialSpace d × ℝ → ℂ) ∈ C87.ClassC d :=
  ⟨∂_{(0, 1)} aTilde, fun _ _ => SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _⟩

/-- For `a ∈ ClassC d` and a Schwartz extension `aTilde`, `C87.partialTangential α aTilde ∈ ClassC d`. -/
theorem partialTangential_schwartz_mem_classC {d : ℕ} (α : Fin d)
    (aTilde : 𝓢(C87.TangentialSpace d × ℝ, ℂ)) :
    C87.partialTangential α (aTilde : C87.TangentialSpace d × ℝ → ℂ) ∈ C87.ClassC d :=
  ⟨∂_{(C87.tangentialUnit α)} aTilde,
    fun _ _ => SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _⟩

/-- Half-space commutation of `tangentialMultiplierFn m` with `partialNormal` on `halfSpaceOpen d`
for every `a ∈ ClassC d`. -/
theorem partialNormal_tangentialMultiplierFn_eqOn_halfSpaceOpen {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    Set.EqOn (C87.partialNormal (C87.tangentialMultiplierFn m a))
      (C87.tangentialMultiplierFn m (C87.partialNormal a)) (C87.halfSpaceOpen d) := by
  rcases ha with ⟨aTilde, haTilde⟩
  intro y hy
  have h1 : C87.IsSchwartzExtOnHalfSpace (C87.tangentialMultiplierFn m a)
      (tangentialMultiplierSchwartz m aTilde) := fun z hz => by
    dsimp only
    rw [tangentialMultiplierSchwartz_apply hm aTilde z]
    exact C87.eqOn_tangentialMultiplierFn_halfSpaceClosed m haTilde hz
  rw [partialNormal_schwartzExt_eqOn_halfSpaceOpen h1 hy,
    tangentialMultiplierFn_eq]
  have hL : C87.partialNormal (tangentialMultiplierSchwartz m aTilde :
      C87.TangentialSpace d × ℝ → ℂ) y =
      C87.partialNormal (C87.tangentialMultiplierFn m aTilde) y := by
    have heq : (tangentialMultiplierSchwartz m aTilde : C87.TangentialSpace d × ℝ → ℂ) =
        C87.tangentialMultiplierFn m aTilde :=
      funext fun z => tangentialMultiplierSchwartz_apply hm aTilde z
    rw [heq]
  rw [hL, partialNormal_tangentialMultiplierFn hm aTilde y, tangentialMultiplierFn_eq]
  rw [← tangentialMultiplierFn_eq, ← tangentialMultiplierFn_eq]
  exact (eqOn_tangentialMultiplierFn_halfSpaceOpen m
    (partialNormal_schwartzExt_eqOn_halfSpaceOpen haTilde) hy).symm

/-- Half-space commutation of `tangentialMultiplierFn m` with `partialTangential α` on
`halfSpaceOpen d` for every `a ∈ ClassC d`. -/
theorem partialTangential_tangentialMultiplierFn_eqOn_halfSpaceOpen {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth) (α : Fin d)
    {a : C87.TangentialSpace d × ℝ → ℂ} (ha : a ∈ C87.ClassC d) :
    Set.EqOn (C87.partialTangential α (C87.tangentialMultiplierFn m a))
      (C87.tangentialMultiplierFn m (C87.partialTangential α a)) (C87.halfSpaceOpen d) := by
  rcases ha with ⟨aTilde, haTilde⟩
  intro y hy
  have h1 : C87.IsSchwartzExtOnHalfSpace (C87.tangentialMultiplierFn m a)
      (tangentialMultiplierSchwartz m aTilde) := fun z hz => by
    dsimp only
    rw [tangentialMultiplierSchwartz_apply hm aTilde z]
    exact C87.eqOn_tangentialMultiplierFn_halfSpaceClosed m haTilde hz
  rw [partialTangential_schwartzExt_eqOn_halfSpaceOpen h1 α hy]
  have hL : C87.partialTangential α (tangentialMultiplierSchwartz m aTilde :
      C87.TangentialSpace d × ℝ → ℂ) y =
      C87.partialTangential α (C87.tangentialMultiplierFn m aTilde) y := by
    have heq : (tangentialMultiplierSchwartz m aTilde : C87.TangentialSpace d × ℝ → ℂ) =
        C87.tangentialMultiplierFn m aTilde :=
      funext fun z => tangentialMultiplierSchwartz_apply hm aTilde z
    rw [heq]
  rw [hL, partialTangential_tangentialMultiplierFn hm aTilde α y]
  exact (eqOn_tangentialMultiplierFn_halfSpaceOpen m
    (partialTangential_schwartzExt_eqOn_halfSpaceOpen haTilde α) hy).symm

/-- Half-space commutation of `tangentialMultiplierFn m` with `partialChart μ` on
`halfSpaceOpen (2 * n - 1)` for every `a ∈ ClassC (2 * n - 1)`. -/
theorem partialChart_tangentialMultiplierFn_eqOn_halfSpaceOpen {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : m.HasTemperateGrowth) (μ : Fin (2 * n))
    {a : C87.ChartSpace n → ℂ} (ha : a ∈ C87.ClassC (2 * n - 1)) :
    Set.EqOn (C87.partialChart μ (C87.tangentialMultiplierFn m a))
      (C87.tangentialMultiplierFn m (C87.partialChart μ a)) (C87.halfSpaceOpen (2 * n - 1)) := by
  rcases ha with ⟨aTilde, haTilde⟩
  intro y hy
  have h1 : C87.IsSchwartzExtOnHalfSpace (C87.tangentialMultiplierFn m a)
      (tangentialMultiplierSchwartz m aTilde) := fun z hz => by
    dsimp only
    rw [tangentialMultiplierSchwartz_apply hm aTilde z]
    exact C87.eqOn_tangentialMultiplierFn_halfSpaceClosed m haTilde hz
  rw [partialChart_schwartzExt_eqOn_halfSpaceOpen h1 μ hy]
  have hL : C87.partialChart μ (tangentialMultiplierSchwartz m aTilde : C87.ChartSpace n → ℂ) y =
      C87.partialChart μ (C87.tangentialMultiplierFn m aTilde) y := by
    have heq : (tangentialMultiplierSchwartz m aTilde : C87.ChartSpace n → ℂ) =
        C87.tangentialMultiplierFn m aTilde :=
      funext fun z => tangentialMultiplierSchwartz_apply hm aTilde z
    rw [heq]
  rw [hL, partialChart_tangentialMultiplierFn hm aTilde μ y]
  exact (eqOn_tangentialMultiplierFn_halfSpaceOpen m
    (partialChart_schwartzExt_eqOn_halfSpaceOpen haTilde μ) hy).symm

/-- `tanNormSqENN t` depends only on `halfSpaceOpen d` (`r < 0`), since `{0}` has measure zero. -/
theorem tanNormSqENN_congr_halfSpaceOpen {d : ℕ} (t : ℝ)
    {a₁ a₂ : C87.TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn a₁ a₂ (C87.halfSpaceOpen d)) :
    C87.tanNormSqENN t a₁ = C87.tanNormSqENN t a₂ := by
  unfold C87.tanNormSqENN
  rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Iio_ae_eq_Iic.symm]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iio fun r hr => ?_
  have hslice : (fun x => a₁ (x, r)) = fun x => a₂ (x, r) :=
    funext fun x => heq hr
  rw [hslice]

/-- `flatNormSqENN` depends only on `halfSpaceOpen d` (`r < 0`), since `ℝ^d × {0}` has measure zero. -/
theorem flatNormSqENN_congr_halfSpaceOpen {d : ℕ}
    {a₁ a₂ : C87.TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn a₁ a₂ (C87.halfSpaceOpen d)) :
    C87.flatNormSqENN a₁ = C87.flatNormSqENN a₂ := by
  unfold C87.flatNormSqENN
  have hdiff_zero : MeasureTheory.volume (C87.halfSpaceClosed d \ C87.halfSpaceOpen d) = 0 := by
    have hsub : C87.halfSpaceClosed d \ C87.halfSpaceOpen d =
        (Set.univ : Set (C87.TangentialSpace d)) ×ˢ ({0} : Set ℝ) := by
      ext y
      simp only [Set.mem_sdiff, C87.mem_halfSpaceClosed_iff, C87.mem_halfSpaceOpen_iff,
        not_lt, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
    rw [hsub, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.measure_singleton, mul_zero]
  have hae : C87.halfSpaceOpen d =ᵐ[MeasureTheory.volume] C87.halfSpaceClosed d := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, hdiff_zero⟩
    rw [Set.sdiff_eq_empty.mpr (C87.halfSpaceOpen_subset_closed d)]
    exact MeasureTheory.measure_empty
  rw [MeasureTheory.Measure.restrict_congr_set hae.symm]
  refine MeasureTheory.setLIntegral_congr_fun (C87.isOpen_halfSpaceOpen d).measurableSet
    fun y hy => ?_
  rw [heq hy]

end DownstreamAdapters

end Catlin.Cited

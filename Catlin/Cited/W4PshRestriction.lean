import Catlin.Standard.Psh.PshHolomorphicPullback

/-!
# Catlin.Cited.W4PshRestriction

Foundational result `found:W4-psh-restriction` (Chapter W4 Foundations):
restriction of a `C²` plurisubharmonic function on an open set `V ⊆ ℂⁿ` to a complex affine map
`ι(u) = a + A u` (`a ∈ ℂⁿ`, `A ∈ M_{n × m}(ℂ)`), explicit complex Hessian pullback formula
`∂∂̄(f ∘ ι)(u)(ξ, η̄) = ∂∂̄f(ι u)(A ξ, conj(A η))`, and invariance of `C²` plurisubharmonicity under
biholomorphisms (Hörmander, *An Introduction to Complex Analysis in Several Variables*, Thm. 2.6.2).

Proved completely without `sorry` or custom axioms from Mathlib via the shared engine
`Catlin.Standard.Psh.PshHolomorphicPullback` (shared with `found:psh-holomorphic-pullback`).

## Main declarations

* `Catlin.Cited.w4PshRestriction`: primary `[found:W4-psh-restriction]` theorem covering complex
  affine restriction with explicit Hessian pullback and biholomorphic pullback.
* Matrix-affine & biholomorphic projections (`w4PshRestriction_affine_isOpen`,
  `w4PshRestriction_affine`, `w4PshRestriction_affine_leviForm`,
  `w4PshRestriction_affine_leviForm_diag_nonneg`, `w4PshRestriction_affine_univ`,
  `w4PshRestriction_biholomorphOn`, `w4PshRestriction_biholomorphOn_iff`).
* Coordinate-free linear/affine, `Kmaps`, and `BoundarySystem.pullback` helpers
  (`w4PshRestriction_linearMap`, `w4PshRestriction_univ_comp_linearMap`,
  `w4PshRestriction_univ_comp_affine_linearMap`, `w4PshRestriction_univ_comp_linearEquiv`,
  `w4PshRestriction_univ_comp_linearEquiv_iff`, `w4PshRestriction_kmaps`,
  `w4PshRestriction_preimage_of_differentiable`, `w4PshRestriction_univ_of_differentiable`,
  `w4PshRestriction_of_coord_differentiable`, `w4PshRestriction_boundarySystem_pullback`,
  `w4PshRestriction_boundarySystem_pullback_linearMap`,
  `w4PshRestriction_boundarySystem_pullback_linearEquiv`,
  `w4PshRestriction_boundarySystem_pullback_kmaps`) for `c84:aux:W4-normalized-linear`,
  `c84:aux:W4-top-linear`, `c84:aux:W4-61-level`, and `c84:aux:W4-renormalize`.
* Levi pseudoconvexity bridges (`w4PshRestriction_leviPscAt_of_isPshOn`,
  `w4PshRestriction_leviPscOn_of_isPshOn`, `w4PshRestriction_leviPscNear_of_isPshOn`,
  `w4PshRestriction_leviPscNear_univ_of_isPshOn`,
  `w4PshRestriction_leviPscNear_univ_of_differentiable`) for `Thm63Hyp.r1_psc` in
  `c84:aux:W4-61-level`, `c84:aux:W4-63-slice-verify`, and `c84:aux:W3-slices`.
* Coordinate slice & joint parameter (`IsPshParam`) restriction helpers
  (`w4PshRestriction_param_of_differentiable`, `w4PshRestriction_param_of_coord_differentiable`,
  `w4PshRestriction_paramEquiv`, `w4PshRestriction_paramEquiv_slice`,
  `w4PshRestriction_paramEquiv_leviPscNear`, `w4PshRestriction_param_slice`,
  `w4PshRestriction_param_slice_comp_differentiable`, `w4PshRestriction_param_slice_kmaps`,
  `w4PshRestriction_partitionSlice`, `w4PshRestriction_partitionSlice_univ`,
  `w4PshRestriction_partitionSlice_leviPscNear`, `w4PshRestriction_partitionSlice_param`,
  `w4PshRestriction_headTail_univ`, `w4PshRestriction_headTail_leviPscNear`,
  `w4PshRestriction_headTail_param`) for `W4b`, `W4c`, `W4d`, `W3c`, and `W2b`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.Standard.Psh

namespace Catlin.Cited

/-- [found:W4-psh-restriction] Restriction of a `C²` plurisubharmonic function to a complex affine
subspace and pullback under a biholomorphism:
1. **(Complex affine restriction & explicit Hessian)** Let `V ⊆ ℂⁿ` be open and `f : ℂⁿ → ℝ` be
   `C²` plurisubharmonic on `V` (`IsPshOn V f`, i.e., `f ∈ C²(V; ℝ)` with positive semidefinite
   complex Hessian `0 ≤ (LeviForm f z ξ ξ).re` for all `z ∈ V`, `ξ ∈ ℂⁿ`). For any `a ∈ ℂⁿ` and
   complex `n × m` matrix `A : Matrix (Fin n) (Fin m) ℂ`, let `ι : ℂᵐ → ℂⁿ` be the complex affine
   map `ι(u) = a + A u` (`affineMatrixMap a A`). Then `ι ⁻¹' V` is open, `f ∘ ι` is `C²`
   plurisubharmonic on `ι ⁻¹' V` (`IsPshOn (ι ⁻¹' V) (f ∘ ι)`), and for all `u ∈ ι ⁻¹' V` and
   `ξ, η ∈ ℂᵐ`,
   `∂∂̄(f ∘ ι)(u)(ξ, η̄) = ∂∂̄f(ι u)(A ξ, conj(A η))`
   (in particular `0 ≤ (LeviForm (f ∘ ι) u ξ ξ).re = (LeviForm f (ι u) (A ξ) (A ξ)).re`).
2. **(Biholomorphic pullback)** If `Φ` is a biholomorphism from `U` onto `V`
   (`IsBiholomorphOn Φ U V`) and `f` is `C²` plurisubharmonic on `V` (`IsPshOn V f`), then `f ∘ Φ`
   is `C²` plurisubharmonic on `U` (`IsPshOn U (f ∘ Φ)`).

Reference: L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Thm. 2.6.2
(for `C²` functions, direct from the holomorphic Wirtinger chain rule). -/
theorem w4PshRestriction :
    (∀ ⦃m n : ℕ⦄ ⦃V : Set (Cn n)⦄ ⦃f : Cn n → ℝ⦄,
      IsOpen V → IsPshOn V f →
      ∀ (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ),
        IsOpen (affineMatrixMap a A ⁻¹' V) ∧
        IsPshOn (affineMatrixMap a A ⁻¹' V) (f ∘ affineMatrixMap a A) ∧
        ∀ u ∈ affineMatrixMap a A ⁻¹' V, ∀ ξ η : Cn m,
          LeviForm (f ∘ affineMatrixMap a A) u ξ η =
            LeviForm f (affineMatrixMap a A u) (affineMatrixCLM A ξ) (affineMatrixCLM A η)) ∧
    (∀ ⦃n : ℕ⦄ ⦃U V : Set (Cn n)⦄ ⦃Φ : Cn n → Cn n⦄ ⦃f : Cn n → ℝ⦄,
      IsBiholomorphOn Φ U V → IsPshOn V f → IsPshOn U (f ∘ Φ)) := by
  refine ⟨?_, ?_⟩
  · intro m n V f hV hf a A
    exact isPshOn_comp_affineMatrix hV hf a A
  · intro n U V Φ f hBi hf
    exact isPshOn_comp_biholomorphOn hBi hf

/-! ## 1. Matrix-Affine & Biholomorphic Projections -/

/-- Preimage openness under a complex affine map `ι(u) = a + A u`. -/
theorem w4PshRestriction_affine_isOpen {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsOpen (affineMatrixMap a A ⁻¹' V) :=
  hV.preimage (differentiable_affineMatrixMap a A).continuous

/-- `IsPshOn` projection of `w4PshRestriction` along `ι(u) = a + A u`. -/
theorem w4PshRestriction_affine {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : IsPshOn V f) (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsPshOn (affineMatrixMap a A ⁻¹' V) (f ∘ affineMatrixMap a A) :=
  (w4PshRestriction.1 hV hf a A).2.1

/-- Explicit complex Hessian pullback `∂∂̄(f ∘ ι)(u)(ξ, η̄) = ∂∂̄f(ι u)(A ξ, conj(A η))` for any `C²`
real function `f` on an open set `V ⊆ ℂⁿ`. -/
theorem w4PshRestriction_affine_leviForm {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ 2 f V)
    (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    {u : Cn m} (hu : u ∈ affineMatrixMap a A ⁻¹' V) (ξ η : Cn m) :
    LeviForm (f ∘ affineMatrixMap a A) u ξ η =
      LeviForm f (affineMatrixMap a A u) (affineMatrixCLM A ξ) (affineMatrixCLM A η) :=
  LeviForm_comp_affineMatrix a A (hf.contDiffAt (hV.mem_nhds hu)) ξ η

/-- Diagonal real-part Hessian identity and nonnegativity along `ι(u) = a + A u`:
`0 ≤ ∂∂̄(f ∘ ι)(u)(ξ, ξ̄) = ∂∂̄f(ι u)(A ξ, conj(A ξ))`. -/
theorem w4PshRestriction_affine_leviForm_diag_nonneg {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : IsPshOn V f)
    (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    {u : Cn m} (hu : u ∈ affineMatrixMap a A ⁻¹' V) (ξ : Cn m) :
    (LeviForm (f ∘ affineMatrixMap a A) u ξ ξ).re =
        (LeviForm f (affineMatrixMap a A u) (affineMatrixCLM A ξ) (affineMatrixCLM A ξ)).re ∧
      0 ≤ (LeviForm (f ∘ affineMatrixMap a A) u ξ ξ).re := by
  have h := w4PshRestriction.1 hV hf a A
  exact ⟨congrArg Complex.re (h.2.2 u hu ξ ξ), h.2.1.2 u hu ξ⟩

/-- Global specialization (`V = Set.univ`) of `w4PshRestriction_affine`. -/
theorem w4PshRestriction_affine_univ {m n : ℕ} {f : Cn n → ℝ} (hf : IsPshOn Set.univ f)
    (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ) :
    IsPshOn Set.univ (f ∘ affineMatrixMap a A) :=
  w4PshRestriction_affine isOpen_univ hf a A

/-- Biholomorphic pullback projection of `w4PshRestriction`. -/
theorem w4PshRestriction_biholomorphOn {n : ℕ} {U V : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ U V) {f : Cn n → ℝ} (hf : IsPshOn V f) :
    IsPshOn U (f ∘ Φ) :=
  w4PshRestriction.2 hBi hf

/-- Two-sided biholomorphic equivalence `IsPshOn U (f ∘ Φ) ↔ IsPshOn V f`. -/
theorem w4PshRestriction_biholomorphOn_iff {n : ℕ} {U V : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ U V) {f : Cn n → ℝ} :
    IsPshOn U (f ∘ Φ) ↔ IsPshOn V f :=
  isPshOn_comp_biholomorphOn_iff hBi

/-! ## 2. Coordinate-Free Linear/Affine Maps, `Kmaps`, & `BoundarySystem.pullback` -/

/-- Restriction of `IsPshOn V f` along a coordinate-free complex affine map `u ↦ a + L u`
(`L : ℂᵐ →ₗ[ℂ] ℂⁿ`), with explicit Hessian formula. -/
theorem w4PshRestriction_linearMap {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : IsPshOn V f) (a : Cn n) (L : Cn m →ₗ[ℂ] Cn n) :
    IsOpen ((fun u => a + L u) ⁻¹' V) ∧
    IsPshOn ((fun u => a + L u) ⁻¹' V) (f ∘ fun u => a + L u) ∧
    ∀ u ∈ (fun u => a + L u) ⁻¹' V, ∀ ξ η : Cn m,
      LeviForm (f ∘ fun w => a + L w) u ξ η = LeviForm f (a + L u) (L ξ) (L η) :=
  isPshOn_comp_linearMap hV hf a L

/-- Global `ℂ`-linear pullback `IsPshOn Set.univ f → IsPshOn Set.univ (f ∘ L)`
(`c84:aux:W4-normalized-linear` (a)). -/
theorem w4PshRestriction_univ_comp_linearMap {m n : ℕ} {f : Cn n → ℝ} (hf : IsPshOn Set.univ f)
    (L : Cn m →ₗ[ℂ] Cn n) :
    IsPshOn Set.univ (f ∘ ⇑L) :=
  isPshOn_univ_comp_linearMap hf L

/-- Global complex affine pullback `IsPshOn Set.univ f → IsPshOn Set.univ (fun u => f (a + L u))`. -/
theorem w4PshRestriction_univ_comp_affine_linearMap {m n : ℕ} {f : Cn n → ℝ}
    (hf : IsPshOn Set.univ f) (a : Cn n) (L : Cn m →ₗ[ℂ] Cn n) :
    IsPshOn Set.univ (fun u => f (a + L u)) :=
  (isPshOn_comp_linearMap isOpen_univ hf a L).2.1

/-- Global pullback of `IsPshOn Set.univ f` along a continuous `ℂ`-linear equivalence
`Ψ : ℂⁿ ≃L[ℂ] ℂⁿ` (`c84:aux:W4-top-linear`, `c84:aux:W4-61-level` Step B2). -/
theorem w4PshRestriction_univ_comp_linearEquiv {n : ℕ} {f : Cn n → ℝ} (hf : IsPshOn Set.univ f)
    (Ψ : Cn n ≃L[ℂ] Cn n) :
    IsPshOn Set.univ (f ∘ ⇑Ψ) :=
  isPshOn_univ_comp_differentiable Ψ.differentiable hf

/-- Two-sided equivalence `IsPshOn Set.univ (f ∘ Ψ) ↔ IsPshOn Set.univ f` for `Ψ : ℂⁿ ≃L[ℂ] ℂⁿ`. -/
theorem w4PshRestriction_univ_comp_linearEquiv_iff {n : ℕ} {f : Cn n → ℝ}
    (Ψ : Cn n ≃L[ℂ] Cn n) :
    IsPshOn Set.univ (f ∘ ⇑Ψ) ↔ IsPshOn Set.univ f := by
  have hBi : IsBiholomorphOn (⇑Ψ) Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, Ψ.differentiable.differentiableOn, Set.mapsTo_univ _ _,
     ⇑Ψ.symm, Ψ.symm.differentiable.differentiableOn, Set.mapsTo_univ _ _,
     fun w _ => Ψ.symm_apply_apply w, fun z _ => Ψ.apply_symm_apply z⟩
  exact isPshOn_comp_biholomorphOn_iff hBi

/-- Global pullback of `IsPshOn Set.univ f` along a weighted polynomial coordinate map
`Φ ∈ Kmaps μ` (`c84:aux:W4-renormalize` Step 7, `c84:aux:W4-63-level` Step C8(c)). -/
theorem w4PshRestriction_kmaps {n : ℕ} {μ : Fin n → ℝ} {Φ : Cn n → Cn n}
    (hΦ : Φ ∈ Kmaps μ) {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshOn Set.univ (f ∘ Φ) :=
  isPshOn_comp_of_mem_Kmaps hΦ hf

/-- Preimage restriction of `IsPshOn V f` along any globally holomorphic map `ι : ℂᵐ → ℂⁿ`. -/
theorem w4PshRestriction_preimage_of_differentiable {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {ι : Cn m → Cn n} (hι : Differentiable ℂ ι) {f : Cn n → ℝ} (hf : IsPshOn V f) :
    IsOpen (ι ⁻¹' V) ∧ IsPshOn (ι ⁻¹' V) (f ∘ ι) :=
  isPshOn_preimage_of_differentiable hV hι hf

/-- Global pullback `IsPshOn Set.univ f → IsPshOn Set.univ (f ∘ ι)` along any holomorphic map
`ι : ℂᵐ → ℂⁿ` (e.g., `Model10.sliceEmbed` via `Model10.differentiable_sliceEmbed`). -/
theorem w4PshRestriction_univ_of_differentiable {m n : ℕ} {ι : Cn m → Cn n}
    (hι : Differentiable ℂ ι) {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshOn Set.univ (f ∘ ι) :=
  isPshOn_univ_comp_differentiable hι hf

/-- Coordinatewise holomorphy criterion for restricting `IsPshOn V f` along `ι : ℂᵐ → ℂⁿ`. -/
theorem w4PshRestriction_of_coord_differentiable {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {ι : Cn m → Cn n} (hcoord : ∀ k : Fin n, Differentiable ℂ (fun u => ι u k))
    {f : Cn n → ℝ} (hf : IsPshOn V f) :
    IsOpen (ι ⁻¹' V) ∧ IsPshOn (ι ⁻¹' V) (f ∘ ι) := by
  have hι : Differentiable ℂ ι := fun u =>
    differentiableAt_complex_cn_iff.mpr fun k => hcoord k u
  exact isPshOn_preimage_of_differentiable hV hι hf

/-- Preservation of `IsPshOn Set.univ B.r1` under `BoundaryData.pullback Φ` for any holomorphic map
`Φ : ℂⁿ → ℂⁿ`. -/
theorem w4PshRestriction_boundarySystem_pullback {n p v : ℕ} {z₀ z₀' : Cn n}
    {B : BoundarySystem n Set.univ z₀ p v} {B' : BoundarySystem n Set.univ z₀' p v}
    {Φ : Cn n → Cn n} (hΦ : Differentiable ℂ Φ)
    (hdata : B'.toBoundaryData = B.toBoundaryData.pullback Φ)
    (hpsh : IsPshOn Set.univ B.r1) :
    IsPshOn Set.univ B'.r1 := by
  have hr1 : B'.r1 = B.r1 ∘ Φ := by
    unfold BoundarySystem.r1
    rw [congrArg BoundaryData.r hdata]
    rfl
  rw [hr1]
  exact isPshOn_univ_comp_differentiable hΦ hpsh

/-- Preservation of `IsPshOn Set.univ B.r1` under `BoundaryData.pullback ⇑Ψ` for a `ℂ`-linear map
`Ψ : ℂⁿ →ₗ[ℂ] ℂⁿ` (`c84:aux:W4-normalized-linear` (a)). -/
theorem w4PshRestriction_boundarySystem_pullback_linearMap {n p v : ℕ} {z₀ z₀' : Cn n}
    {B : BoundarySystem n Set.univ z₀ p v} {B' : BoundarySystem n Set.univ z₀' p v}
    (Ψ : Cn n →ₗ[ℂ] Cn n)
    (hdata : B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ)
    (hpsh : IsPshOn Set.univ B.r1) :
    IsPshOn Set.univ B'.r1 :=
  w4PshRestriction_boundarySystem_pullback Ψ.toContinuousLinearMap.differentiable hdata hpsh

/-- Preservation of `IsPshOn Set.univ B.r1` under `BoundaryData.pullback ⇑Ψ` for `Ψ : ℂⁿ ≃L[ℂ] ℂⁿ`
(`c84:aux:W4-top-linear`, `c84:aux:W4-61-level` Step B2). -/
theorem w4PshRestriction_boundarySystem_pullback_linearEquiv {n p v : ℕ} {z₀ z₀' : Cn n}
    {B : BoundarySystem n Set.univ z₀ p v} {B' : BoundarySystem n Set.univ z₀' p v}
    (Ψ : Cn n ≃L[ℂ] Cn n)
    (hdata : B'.toBoundaryData = B.toBoundaryData.pullback ⇑Ψ)
    (hpsh : IsPshOn Set.univ B.r1) :
    IsPshOn Set.univ B'.r1 :=
  w4PshRestriction_boundarySystem_pullback Ψ.differentiable hdata hpsh

/-- Preservation of `IsPshOn Set.univ B.r1` under `BoundaryData.pullback Φ` for `Φ ∈ Kmaps μ`
(`c84:aux:W4-renormalize` Step 7). -/
theorem w4PshRestriction_boundarySystem_pullback_kmaps {n p v : ℕ} {z₀ z₀' : Cn n}
    {B : BoundarySystem n Set.univ z₀ p v} {B' : BoundarySystem n Set.univ z₀' p v}
    {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ)
    (hdata : B'.toBoundaryData = B.toBoundaryData.pullback Φ)
    (hpsh : IsPshOn Set.univ B.r1) :
    IsPshOn Set.univ B'.r1 :=
  w4PshRestriction_boundarySystem_pullback (differentiable_of_mem_Kmaps hΦ) hdata hpsh

/-! ## 3. Plurisubharmonicity Implies Levi Pseudoconvexity (`LeviPscAt` / `LeviPscOn` / `LeviPscNear`) -/

/-- Every `C²` plurisubharmonic function on `V` satisfies the pointwise Levi condition `LeviPscAt`
at every `z ∈ V`. -/
theorem w4PshRestriction_leviPscAt_of_isPshOn {n : ℕ} {V : Set (Cn n)} {f : Cn n → ℝ}
    (hf : IsPshOn V f) {z : Cn n} (hz : z ∈ V) :
    LeviPscAt f z :=
  fun ξ _ => hf.2 z hz ξ

/-- Every `C²` plurisubharmonic function on `V` satisfies `LeviPscOn f V`. -/
theorem w4PshRestriction_leviPscOn_of_isPshOn {n : ℕ} {V : Set (Cn n)} {f : Cn n → ℝ}
    (hf : IsPshOn V f) :
    LeviPscOn f V :=
  fun z hz _ ξ _ => hf.2 z hz ξ

/-- Every `C²` plurisubharmonic function on an open set `V` is Levi pseudoconvex near every `z₀ ∈ V`
(`LeviPscNear V f z₀`). -/
theorem w4PshRestriction_leviPscNear_of_isPshOn {n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {z₀ : Cn n} (hz₀ : z₀ ∈ V) {f : Cn n → ℝ} (hf : IsPshOn V f) :
    LeviPscNear V f z₀ :=
  LeviPscOn.leviPscNear hV hz₀ (w4PshRestriction_leviPscOn_of_isPshOn hf)

/-- Global specialization (`V = Set.univ`): `IsPshOn Set.univ f → LeviPscNear Set.univ f z₀`
(`Thm63Hyp.r1_psc`). -/
theorem w4PshRestriction_leviPscNear_univ_of_isPshOn {n : ℕ} {f : Cn n → ℝ}
    (hf : IsPshOn Set.univ f) (z₀ : Cn n) :
    LeviPscNear Set.univ f z₀ :=
  w4PshRestriction_leviPscNear_of_isPshOn isOpen_univ (Set.mem_univ z₀) hf

/-- One-step slice `LeviPscNear` bridge: if `f` is `C²` plurisubharmonic on `ℂⁿ` and `ι : ℂᵐ → ℂⁿ`
is holomorphic (e.g., an affine slice embedding `Model10.sliceEmbed` or `W3.sliceEmbed`), then
`f ∘ ι` satisfies `LeviPscNear Set.univ (f ∘ ι) z₀` (`c84:aux:W4-63-slice-verify` Step 4,
`c84:aux:W4-61-level` Step B8(c), `c84:aux:W3-slices` Step 2(a)). -/
theorem w4PshRestriction_leviPscNear_univ_of_differentiable {m n : ℕ} {ι : Cn m → Cn n}
    (hι : Differentiable ℂ ι) {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) (z₀ : Cn m) :
    LeviPscNear Set.univ (f ∘ ι) z₀ :=
  w4PshRestriction_leviPscNear_univ_of_isPshOn (isPshOn_univ_comp_differentiable hι hf) z₀

/-! ## 4. Coordinate Slices & Joint Parameter-Family (`IsPshParam`) Restrictions -/

/-- Joint plurisubharmonicity (`IsPshParam`) on `ℂᵐ × ℂᴺ` of `f ∘ G` for `IsPshOn Set.univ f` and
holomorphic `G : ℂᵐ × ℂᴺ → ℂⁿ` (`c84:aux:W4-61-level` Step B13(e), `c84:aux:W4-63-level` Step
C11(e)). -/
theorem w4PshRestriction_param_of_differentiable {m N n : ℕ}
    {G : Cn m × Cn N → Cn n} (hG : Differentiable ℂ G)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshParam (f ∘ G) :=
  isPshParam_of_comp_differentiable hG hf

/-- Coordinatewise holomorphy criterion for `IsPshParam (f ∘ G)` on `ℂᵐ × ℂᴺ`. -/
theorem w4PshRestriction_param_of_coord_differentiable {m N n : ℕ}
    {G : Cn m × Cn N → Cn n} (hcoord : ∀ k : Fin n, Differentiable ℂ (fun x => G x k))
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshParam (f ∘ G) := by
  have hG : Differentiable ℂ G := fun x =>
    differentiableAt_complex_param_cn_iff.mpr fun k => hcoord k x
  exact isPshParam_of_comp_differentiable hG hf

/-- Re-indexing `f : ℂ^{m+N} → ℝ` as a parameter-space function on `ℂᵐ × ℂᴺ` via `paramEquiv`
preserves plurisubharmonicity (`IsPshOn Set.univ f → IsPshParam (fun x => f (paramEquiv x))`). -/
theorem w4PshRestriction_paramEquiv {m N : ℕ} {f : Cn (m + N) → ℝ}
    (hf : IsPshOn Set.univ f) :
    IsPshParam (fun x : Cn m × Cn N => f (paramEquiv x)) :=
  isPshParam_of_comp_differentiable paramEquiv.differentiable hf

/-- Slice restriction of `f : ℂ^{m+N} → ℝ` to `ℂᵐ × {θ}` via `paramEquiv`. -/
theorem w4PshRestriction_paramEquiv_slice {m N : ℕ} {f : Cn (m + N) → ℝ}
    (hf : IsPshOn Set.univ f) (θ : Cn N) :
    IsPshOn Set.univ (fun u : Cn m => f (paramEquiv (u, θ))) :=
  (w4PshRestriction_paramEquiv hf).slice θ

/-- `LeviPscNear` on `ℂᵐ` for the slice `u ↦ f (paramEquiv (u, θ))` of `IsPshOn Set.univ f`. -/
theorem w4PshRestriction_paramEquiv_leviPscNear {m N : ℕ} {f : Cn (m + N) → ℝ}
    (hf : IsPshOn Set.univ f) (θ : Cn N) (z₀ : Cn m) :
    LeviPscNear Set.univ (fun u : Cn m => f (paramEquiv (u, θ))) z₀ :=
  w4PshRestriction_leviPscNear_univ_of_isPshOn (w4PshRestriction_paramEquiv_slice hf θ) z₀

/-- Slice restriction `(z, θ) ↦ r(z, θ)` of a jointly plurisubharmonic function `IsPshParam r` at a
fixed parameter `θ ∈ ℂᴺ`. -/
theorem w4PshRestriction_param_slice {n N : ℕ} {r : Cn n × Cn N → ℝ}
    (hr : IsPshParam r) (θ : Cn N) :
    IsPshOn Set.univ (fun z : Cn n => r (z, θ)) :=
  hr.slice θ

/-- Slice-plus-holomorphic-pullback `w ↦ r(Φ w, θ)` for `IsPshParam r` at fixed `θ ∈ ℂᴺ`. -/
theorem w4PshRestriction_param_slice_comp_differentiable {m n N : ℕ} {r : Cn n × Cn N → ℝ}
    (hr : IsPshParam r) (θ : Cn N) {Φ : Cn m → Cn n} (hΦ : Differentiable ℂ Φ) :
    IsPshOn Set.univ (fun w : Cn m => r (Φ w, θ)) :=
  isPshOn_univ_comp_differentiable hΦ (hr.slice θ)

/-- Slice-plus-`Kmaps` pullback `w ↦ r(Φ w, θ)` for `IsPshParam r` at fixed `θ ∈ ℂᴺ` and
`Φ ∈ Kmaps μ` (`W2b` Theorem 6.4 Step `(G7)`). -/
theorem w4PshRestriction_param_slice_kmaps {n N : ℕ} {r : Cn n × Cn N → ℝ}
    (hr : IsPshParam r) (θ : Cn N) {μ : Fin n → ℝ} {Φ : Cn n → Cn n} (hΦ : Φ ∈ Kmaps μ) :
    IsPshOn Set.univ (fun w : Cn n => r (Φ w, θ)) :=
  isPshOn_comp_of_mem_Kmaps hΦ (hr.slice θ)

/-- Joint holomorphy of the coordinate-partition map `(u, θ) ↦ ι_θ(u)` of `c84:aux:W4-slice`
(`e : Fin m ⊕ Fin l ≃ Fin n`). -/
theorem w4PshRestriction_differentiable_partitionSlice_uncurry {m l n : ℕ}
    (e : Fin m ⊕ Fin l ≃ Fin n) :
    Differentiable ℂ (fun x : Cn m × Cn l =>
      Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => x.1 i
        | Sum.inr j => x.2 j) := by
  intro x
  rw [differentiableAt_complex_param_cn_iff]
  intro k
  change DifferentiableAt ℂ
    (fun y : Cn m × Cn l =>
      match e.symm k with
      | Sum.inl i => y.1 i
      | Sum.inr j => y.2 j) x
  cases he : e.symm k with
  | inl i =>
    exact ((EuclideanSpace.proj i : Cn m →L[ℂ] ℂ).differentiable.comp differentiable_fst) x
  | inr j =>
    exact ((EuclideanSpace.proj j : Cn l →L[ℂ] ℂ).differentiable.comp differentiable_snd) x

/-- Holomorphy of the coordinate-partition slice `u ↦ ι_θ(u)` of `c84:aux:W4-slice`. -/
theorem w4PshRestriction_differentiable_partitionSlice {m l n : ℕ}
    (e : Fin m ⊕ Fin l ≃ Fin n) (θ : Cn l) :
    Differentiable ℂ (fun u : Cn m =>
      Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => θ j) :=
  (w4PshRestriction_differentiable_partitionSlice_uncurry e).comp
    (differentiable_id.prodMk (differentiable_const θ))

/-- Open-set restriction of `IsPshOn V f` along the coordinate-partition slice `ι_θ` of
`c84:aux:W4-slice`. -/
theorem w4PshRestriction_partitionSlice {m l n : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {V : Set (Cn n)} (hV : IsOpen V) {f : Cn n → ℝ} (hf : IsPshOn V f) (θ : Cn l) :
    let ι : Cn m → Cn n := fun u =>
      Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => θ j
    IsOpen (ι ⁻¹' V) ∧ IsPshOn (ι ⁻¹' V) (f ∘ ι) :=
  isPshOn_preimage_of_differentiable hV (w4PshRestriction_differentiable_partitionSlice e θ) hf

/-- Global restriction of `IsPshOn Set.univ f` along the coordinate-partition slice `ι_θ` of
`c84:aux:W4-slice` (`c84:aux:W4-61-level` Step B8(c)). -/
theorem w4PshRestriction_partitionSlice_univ {m l n : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) (θ : Cn l) :
    IsPshOn Set.univ (fun u : Cn m =>
      f (Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => θ j)) :=
  isPshOn_univ_comp_differentiable (w4PshRestriction_differentiable_partitionSlice e θ) hf

/-- `LeviPscNear Set.univ` for the coordinate-partition slice `f ∘ ι_θ` (`c84:aux:W4-61-level`
Step B8(c)). -/
theorem w4PshRestriction_partitionSlice_leviPscNear {m l n : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) (θ : Cn l) (z₀ : Cn m) :
    LeviPscNear Set.univ (fun u : Cn m =>
      f (Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => u i
        | Sum.inr j => θ j)) z₀ :=
  w4PshRestriction_leviPscNear_univ_of_isPshOn (w4PshRestriction_partitionSlice_univ e hf θ) z₀

/-- Joint `IsPshParam` on `ℂᵐ × ℂˡ` for `(u, θ) ↦ f(ι_θ u)` (`c84:aux:W4-61-level` Step B13(e)). -/
theorem w4PshRestriction_partitionSlice_param {m l n : ℕ} (e : Fin m ⊕ Fin l ≃ Fin n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshParam (fun x : Cn m × Cn l =>
      f (Cn.mk fun k : Fin n =>
        match e.symm k with
        | Sum.inl i => x.1 i
        | Sum.inr j => x.2 j)) :=
  isPshParam_of_comp_differentiable (w4PshRestriction_differentiable_partitionSlice_uncurry e) hf

/-- Joint holomorphy of the head/tail concatenation `ℂ^η × ℂ^{n-η} → ℂⁿ` (`η ≤ n`). -/
theorem w4PshRestriction_differentiable_headTail_uncurry {n η : ℕ} (hη : η ≤ n) :
    Differentiable ℂ (fun x : Cn η × Cn (n - η) =>
      Cn.mk fun k : Fin n =>
        if hk : k.val < η then x.1 ⟨k.val, hk⟩
        else x.2 ⟨k.val - η, by have := k.isLt; omega⟩) := by
  have _ := hη
  intro x
  rw [differentiableAt_complex_param_cn_iff]
  intro k
  by_cases hk : k.val < η
  · have heq : (fun y : Cn η × Cn (n - η) =>
        (Cn.mk fun l : Fin n =>
          if hl : l.val < η then y.1 ⟨l.val, hl⟩
          else y.2 ⟨l.val - η, by have := l.isLt; omega⟩) k) =
        fun y => (EuclideanSpace.proj ⟨k.val, hk⟩ : Cn η →L[ℂ] ℂ) y.1 := by
      funext y; simp [hk]
    rw [heq]
    exact ((EuclideanSpace.proj ⟨k.val, hk⟩ : Cn η →L[ℂ] ℂ).differentiable.comp
      differentiable_fst) x
  · have heq : (fun y : Cn η × Cn (n - η) =>
        (Cn.mk fun l : Fin n =>
          if hl : l.val < η then y.1 ⟨l.val, hl⟩
          else y.2 ⟨l.val - η, by have := l.isLt; omega⟩) k) =
        fun y => (EuclideanSpace.proj ⟨k.val - η, by have := k.isLt; omega⟩ :
          Cn (n - η) →L[ℂ] ℂ) y.2 := by
      funext y; simp [hk]
    rw [heq]
    exact ((EuclideanSpace.proj ⟨k.val - η, by have := k.isLt; omega⟩ :
      Cn (n - η) →L[ℂ] ℂ).differentiable.comp differentiable_snd) x

/-- Slice `IsPshOn Set.univ` on `ℂ^η` for the head/tail embedding `u ↦ (u, θ) ∈ ℂⁿ` (`η ≤ n`,
`c84:aux:W4-61-level` Step B8(c)). -/
theorem w4PshRestriction_headTail_univ {n η : ℕ} (hη : η ≤ n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) (θ : Cn (n - η)) :
    IsPshOn Set.univ (fun u : Cn η =>
      f (Cn.mk fun k : Fin n =>
        if hk : k.val < η then u ⟨k.val, hk⟩
        else θ ⟨k.val - η, by have := k.isLt; omega⟩)) := by
  have hι : Differentiable ℂ (fun u : Cn η =>
      Cn.mk fun k : Fin n =>
        if hk : k.val < η then u ⟨k.val, hk⟩
        else θ ⟨k.val - η, by have := k.isLt; omega⟩) :=
    (w4PshRestriction_differentiable_headTail_uncurry hη).comp
      (differentiable_id.prodMk (differentiable_const θ))
  exact isPshOn_univ_comp_differentiable hι hf

/-- Slice `LeviPscNear Set.univ` on `ℂ^η` for the head/tail embedding `u ↦ (u, θ) ∈ ℂⁿ` (`η ≤ n`,
`c84:aux:W4-61-level` Step B8(c)). -/
theorem w4PshRestriction_headTail_leviPscNear {n η : ℕ} (hη : η ≤ n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) (θ : Cn (n - η)) (z₀ : Cn η) :
    LeviPscNear Set.univ (fun u : Cn η =>
      f (Cn.mk fun k : Fin n =>
        if hk : k.val < η then u ⟨k.val, hk⟩
        else θ ⟨k.val - η, by have := k.isLt; omega⟩)) z₀ :=
  w4PshRestriction_leviPscNear_univ_of_isPshOn (w4PshRestriction_headTail_univ hη hf θ) z₀

/-- Joint `IsPshParam` on `ℂ^η × ℂ^{n-η}` for `(u, θ) ↦ f(u, θ)` (`η ≤ n`, `c84:aux:W4-61-level`
Step B13(e)). -/
theorem w4PshRestriction_headTail_param {n η : ℕ} (hη : η ≤ n)
    {f : Cn n → ℝ} (hf : IsPshOn Set.univ f) :
    IsPshParam (fun x : Cn η × Cn (n - η) =>
      f (Cn.mk fun k : Fin n =>
        if hk : k.val < η then x.1 ⟨k.val, hk⟩
        else x.2 ⟨k.val - η, by have := k.isLt; omega⟩)) :=
  isPshParam_of_comp_differentiable (w4PshRestriction_differentiable_headTail_uncurry hη) hf

end Catlin.Cited

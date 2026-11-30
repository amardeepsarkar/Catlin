import Catlin.Standard.FourierSobolev.W9SobolevEmbedding

/-!
# Catlin.Cited.W9SobolevEmbedding

Foundational result `found:W9-sobolev-embedding` (Chapter W9 Foundations): Sobolev embedding up to
the boundary `H^s(Ω) ↪ C^k(Ω̄)` for `s > k + N / 2`.

Proved completely without `sorry` or custom axioms from
`Catlin.Standard.FourierSobolev.W9SobolevEmbedding` (Fourier inversion in `L²`, Cauchy–Schwarz
against `(1 + ‖ξ‖²)^{-(s - m)} ∈ L¹(E)`, and `Real.contDiff_fourier`), together with:
* exact equivalence between Mathlib-normalized `H^s(ℝ^N)` and `Catlin.C87.sobolevNormSqFn`
  (`(2π)^{-N/2}` Fourier normalization),
* `ℂⁿ` (`Cn n`, `N = 2n`) adapters from `CConvexGromov.restrSobolevNormSq`, and
* `C83.W9.SmoothUpToBoundaryW9` patching adapters for the sole blueprint user
  `c83:aux:W9-qualitative` (`Catlin/C83/W9b/QualitativeRegularity.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open MeasureTheory Catlin

namespace Catlin.Cited

private theorem finrank_tangentialSpace (N : ℕ) :
    Module.finrank ℝ (C87.TangentialSpace N) = N := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
  exact finrank_euclideanSpace_fin

/-- [found:W9-sobolev-embedding] Sobolev embedding up to the boundary on `ℝ^N`:
if `s > k + N / 2` and `f ∈ H^s(Ω)` in the restriction norm (`InHsOn Ω s f`, i.e., `f` agrees
a.e. on `Ω` with a global `H^s(ℝ^N)` function), then `f` is a.e. equal on `Ω` to a function `g`
in `C^k(Ω̄)` (witnessed both by `C83.W9.CkInterClosureW9 k Ω Set.univ g` and by an open
neighbourhood extension `ContDiffOn ℝ (k : WithTop ℕ∞) h U'`).

Under the restriction norm `f = F|_Ω` for `F ∈ H^s(ℝ^N)`, the embedding requires neither boundedness
nor boundary smoothness of `Ω`; those geometric hypotheses on `Ω` in the blueprint prose are needed
when working with intrinsic Sobolev spaces on `Ω` (via an extension operator), which is already
encoded in `InHsOn Ω s f`.

Reference: Adams–Fournier, *Sobolev Spaces* (2nd ed.), Theorem 4.12 (Part I, Case A); Hörmander,
*Linear Partial Differential Operators*, §2.2; Catlin (1987). -/
theorem w9SobolevEmbedding {N : ℕ} (Ω : Set (C87.TangentialSpace N)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (N : ℝ) / 2 < s) {f : C87.TangentialSpace N → ℂ}
    (hf : Standard.FourierSobolev.InHsOn Ω s f) :
    ∃ g : C87.TangentialSpace N → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set (C87.TangentialSpace N)) (h : C87.TangentialSpace N → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) := by
  have hs' : (k : ℝ) + (Module.finrank ℝ (C87.TangentialSpace N) : ℝ) / 2 < s := by
    simpa [finrank_tangentialSpace N] using hs
  obtain ⟨g, hgae, _, hck, hnhd⟩ := Standard.FourierSobolev.sobolevEmbedding_restriction Ω hs' hf
  exact ⟨g, hgae, hck, hnhd⟩

/-! ### 1. Stronger global `C^k` and inner-product-space variants -/

/-- Stronger global `ContDiff ℝ (k : WithTop ℕ∞)` conclusion for `found:W9-sobolev-embedding`. -/
theorem w9SobolevEmbedding_contDiff {N : ℕ} (Ω : Set (C87.TangentialSpace N)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (N : ℝ) / 2 < s) {f : C87.TangentialSpace N → ℂ}
    (hf : Standard.FourierSobolev.InHsOn Ω s f) :
    ∃ g : C87.TangentialSpace N → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set (C87.TangentialSpace N)) (h : C87.TangentialSpace N → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) := by
  have hs' : (k : ℝ) + (Module.finrank ℝ (C87.TangentialSpace N) : ℝ) / 2 < s := by
    simpa [finrank_tangentialSpace N] using hs
  exact Standard.FourierSobolev.sobolevEmbedding_restriction Ω hs' hf

/-- Global Sobolev embedding `H^s(ℝ^N) ↪ C^k(ℝ^N)` with uniform derivative bounds. -/
theorem w9SobolevEmbedding_global {N : ℕ} {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (N : ℝ) / 2 < s) {F : C87.TangentialSpace N → ℂ}
    (hF : Standard.FourierSobolev.InHs s F) :
    ∃ g : C87.TangentialSpace N → ℂ,
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      g =ᵐ[MeasureTheory.volume] F ∧
      (∀ m : ℕ, m ≤ k → ∃ B : ℝ, ∀ x : C87.TangentialSpace N, ‖iteratedFDeriv ℝ m g x‖ ≤ B) := by
  have hs' : (k : ℝ) + (Module.finrank ℝ (C87.TangentialSpace N) : ℝ) / 2 < s := by
    simpa [finrank_tangentialSpace N] using hs
  exact Standard.FourierSobolev.sobolevEmbedding_global hs' hF

/-- Restriction-norm Sobolev embedding on an arbitrary finite-dimensional real inner product
space `E`. -/
theorem w9SobolevEmbedding_of_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) {k : ℕ} {s : ℝ} (hs : (k : ℝ) + (Module.finrank ℝ E : ℝ) / 2 < s)
    {f : E → ℂ} (hf : Standard.FourierSobolev.InHsOn Ω s f) :
    ∃ g : E → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set E) (h : E → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) :=
  Standard.FourierSobolev.sobolevEmbedding_restriction Ω hs hf

/-! ### 2. Equivalent `C87` and restriction-norm formulations -/

/-- `found:W9-sobolev-embedding` stated using the `restrSobolevNormSq Ω s f < ⊤` finiteness
predicate. -/
theorem w9SobolevEmbedding_restrNormSq {N : ℕ} (Ω : Set (C87.TangentialSpace N)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (N : ℝ) / 2 < s) {f : C87.TangentialSpace N → ℂ}
    (hf : Standard.FourierSobolev.restrSobolevNormSq Ω s f < ⊤) :
    ∃ g : C87.TangentialSpace N → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set (C87.TangentialSpace N)) (h : C87.TangentialSpace N → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) :=
  w9SobolevEmbedding Ω hs
    ((Standard.FourierSobolev.restrSobolevNormSq_lt_top_iff_inHsOn Ω s f).mp hf)

/-- `found:W9-sobolev-embedding` stated using `Catlin.C87.sobolevNormSqFn` (`(2π)^{-N/2}` Fourier
normalization). -/
theorem w9SobolevEmbedding_c87 {N : ℕ} (Ω : Set (C87.TangentialSpace N)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (N : ℝ) / 2 < s) {f : C87.TangentialSpace N → ℂ}
    (hf : Standard.FourierSobolev.InC87HsOn Ω s f) :
    ∃ g : C87.TangentialSpace N → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set (C87.TangentialSpace N)) (h : C87.TangentialSpace N → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) :=
  w9SobolevEmbedding Ω hs ((Standard.FourierSobolev.inC87HsOn_iff_inHsOn Ω s f).mp hf)

/-- `found:W9-sobolev-embedding` stated via `restrC87SobolevNormSq Ω s f < ⊤`. -/
theorem w9SobolevEmbedding_c87_restrNormSq {N : ℕ} (Ω : Set (C87.TangentialSpace N)) {k : ℕ}
    {s : ℝ} (hs : (k : ℝ) + (N : ℝ) / 2 < s) {f : C87.TangentialSpace N → ℂ}
    (hf : Standard.FourierSobolev.restrC87SobolevNormSq Ω s f < ⊤) :
    ∃ g : C87.TangentialSpace N → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set (C87.TangentialSpace N)) (h : C87.TangentialSpace N → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) :=
  w9SobolevEmbedding_c87 Ω hs
    ((Standard.FourierSobolev.restrC87SobolevNormSq_lt_top_iff_inC87HsOn Ω s f).mp hf)

/-! ### 3. `ℂⁿ` (`Cn n`, `N = 2n`) and `W9` adapters for `c83:aux:W9-qualitative` -/

/-- `ℂⁿ` (`Cn n`, real dimension `N = 2n`) Sobolev embedding up to the boundary producing W9's
`CkOnClosureW9 k Ω g`. -/
theorem w9SobolevEmbedding_cn {n : ℕ} (Ω : Set (Cn n)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (n : ℝ) < s) {f : Cn n → ℂ}
    (hf : Standard.FourierSobolev.InHsOn Ω s f) :
    ∃ g : Cn n → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      C83.W9.CkOnClosureW9 k Ω g ∧
      (∃ (U' : Set (Cn n)) (h : Cn n → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) := by
  have hs' : (k : ℝ) + (Module.finrank ℝ (Cn n) : ℝ) / 2 < s := by
    rw [CConvexGromov.finrank_real_cn n]
    push_cast
    linarith
  obtain ⟨g, hgae, hgcd, hck, hnhd⟩ :=
    Standard.FourierSobolev.sobolevEmbedding_restriction Ω hs' hf
  exact ⟨g, hgae, hgcd, hck, hnhd⟩

/-- `ℂⁿ` Sobolev embedding fed directly from `CConvexGromov.restrSobolevNormSq`. -/
theorem w9SobolevEmbedding_cn_of_cConvexGromov {n : ℕ} (Ω : Set (Cn n)) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (n : ℝ) < s) {u : CConvexGromov.L2Fn n}
    (hu :
      CConvexGromov.restrSobolevNormSq Ω s
          ((WithLp.equiv 2 (CConvexGromov.MultiIdx n 0 → CConvexGromov.L2Fn n)).symm
            fun _ => u) < ⊤) :
    ∃ g : Cn n → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] (u : Cn n → ℂ)) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      C83.W9.CkOnClosureW9 k Ω g := by
  obtain ⟨g, hgae, hgcd, hck, _⟩ :=
    w9SobolevEmbedding_cn Ω hs (Standard.FourierSobolev.inHsOn_cn_of_cConvexGromov_restr hu)
  exact ⟨g, hgae, hgcd, hck⟩

/-- Direct `SmoothUpToBoundaryW9` patching adapter for `c83:aux:W9-qualitative` (Step 4):
if `Ω, O ⊆ ℂⁿ` are open and `f ∈ H^s(O ∩ Ω)` for arbitrarily large `s`, then `f` agrees a.e.
on `O ∩ Ω` with a function `g` satisfying `C83.W9.SmoothUpToBoundaryW9 Ω O g`. -/
theorem w9SobolevEmbedding_cn_smoothUpToBoundary {n : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) {f : Cn n → ℂ}
    (hf : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) + (n : ℝ) < s ∧ Standard.FourierSobolev.InHsOn (O ∩ Ω) s f) :
    ∃ g : Cn n → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] f) ∧
      C83.W9.SmoothUpToBoundaryW9 Ω O g :=
  Standard.FourierSobolev.smoothUpToBoundaryW9_of_forall_local_inHsOn hΩ hO hf

/-- `(p, q)`-form `SmoothUpToBoundaryW9` patching adapter for `c83:aux:W9-qualitative` (Step 4). -/
theorem w9SobolevEmbedding_pqForm_smoothUpToBoundary {n p q : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) {W : PQForm n p q}
    (hW : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
      ∃ s : ℝ, (k : ℝ) + (n : ℝ) < s ∧
        Standard.FourierSobolev.InHsOn (O ∩ Ω) s (PQForm.coeff W I J)) :
    ∃ W' : PQForm n p q,
      (W' =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] W) ∧
      C83.W9.SmoothUpToBoundaryW9 Ω O W' :=
  Standard.FourierSobolev.smoothUpToBoundaryW9_pqForm_of_forall_local_inHsOn hΩ hO hW

end Catlin.Cited

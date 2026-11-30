import Catlin.Standard.Algebra.GramSchmidt

/-!
# Gram–Schmidt with smooth dependence (`found:gram-schmidt`)

Foundational result `found:gram-schmidt` (Chapter W5): if `X₀, …, X_{m-1}` are `C^∞` sections of
`T^{1,0}` (`VField n`) over an open set `U ⊆ ℂⁿ`, pointwise `ℂ`-linearly independent on `U`, and
`G` is a smooth positive definite Hermitian metric on `U`, then the Gram–Schmidt `(1,0)` vector
fields `Y_k := |Ỹ_k|_g⁻¹ • Ỹ_k` (`Ỹ_k := X_k - ∑_{i < k} g(X_k, Y_i) • Y_i`) have strictly
positive denominators `|Ỹ_k|_g > 0`, are `C^∞` on `U`, are pointwise `g`-orthonormal on `U`, and
span the same subspaces at every point of `U`.

Proved in full (`0 sorry`, `0` custom axioms) from `Catlin.Standard.Algebra.GramSchmidt`, together
with `C^r` parametric, arbitrary well-founded index, covector-metric `(G⁻¹)ᵀ`, `Fin.snoc`
recursion, Mathlib `InnerProductSpace.gramSchmidt`/`gramSchmidtNormed` (`G = 1`), `holTangent`
hyperplane-span, strongly adapted boundary-frame (`pde:lem:chart-exists` Steps 1–4), and unitary
column-completion (`c83:aux:W9-normal-coords` Step 1) companion lemmas.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped ContDiff ComplexConjugate ComplexOrder BigOperators

namespace Catlin.Cited

export Catlin.Standard.Algebra
  (hermInner hermNormSq hermNorm
   gramSchmidtTildeAt gramSchmidtNormedAt
   gramSchmidtTildeField gramSchmidtField)

/-- [found:gram-schmidt] Gram–Schmidt with smooth dependence: if `X₀, …, X_{m-1}` are `C^∞`
sections of `T^{1,0}` (`VField n`) over an open set `U ⊆ ℂⁿ`, pointwise `ℂ`-linearly independent
on `U`, and `G : Cn n → Matrix (Fin n) (Fin n) ℂ` is a smooth positive definite Hermitian metric
on `U`, then the Gram–Schmidt `(1,0)` vector fields `Y = gramSchmidtField G X` and unnormalized
intermediates `Ỹ = gramSchmidtTildeField G X`, given by
`Ỹ k z = X k z - ∑ i ∈ Finset.Iio k, hermInner (G z) (X k z) (Y i z) • Y i z` and
`Y k z = ((hermNorm (G z) (Ỹ k z) : ℂ)⁻¹) • Ỹ k z`,
have strictly positive norms `0 < hermNorm (G z) (Ỹ k z)` on `U`, are `C^∞` on `U`, are pointwise
`G`-orthonormal on `U` (`hermInner (G z) (Y j z) (Y k z) = if j = k then 1 else 0`), and span the
same subspaces at every `z ∈ U` (both the full span and each prefix span over `Set.Iic k`).
Reference: S. Lang, *Linear Algebra*, Ch. V §2. -/
theorem gramSchmidt {n m : ℕ} {U : Set (Cn n)} (_hU : IsOpen U)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : Fin m → VField n}
    (hX_smooth : ∀ k : Fin m, ContDiffOn ℝ ∞ (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z)) :
    let Y : Fin m → VField n := gramSchmidtField G X
    let Ytilde : Fin m → VField n := gramSchmidtTildeField G X
    (∀ k : Fin m, ∀ z : Cn n,
      Ytilde k z =
        X k z - ∑ i ∈ Finset.Iio k, hermInner (G z) (X k z) (Y i z) • Y i z ∧
      Y k z = ((hermNorm (G z) (Ytilde k z) : ℂ)⁻¹) • Ytilde k z) ∧
    (∀ k : Fin m, ∀ z ∈ U, 0 < hermNorm (G z) (Ytilde k z)) ∧
    (∀ k : Fin m, ContDiffOn ℝ ∞ (Y k) U ∧ ContDiffOn ℝ ∞ (Ytilde k) U) ∧
    (∀ z ∈ U, ∀ j k : Fin m,
      hermInner (G z) (Y j z) (Y k z) = if j = k then 1 else 0) ∧
    (∀ z ∈ U,
      Submodule.span ℂ (Set.range fun k => Y k z) =
        Submodule.span ℂ (Set.range fun k => X k z) ∧
      ∀ k : Fin m,
        Submodule.span ℂ ((fun i => Y i z) '' Set.Iic k) =
          Submodule.span ℂ ((fun i => X i z) '' Set.Iic k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k z
    exact ⟨rfl, gramSchmidtNormedAt_def (G z) (fun i => X i z) k⟩
  · intro k z hz
    exact hermNorm_gramSchmidtTildeAt_pos (hG_pos z hz) (hX_lin z hz) k
  · intro k
    have hboth := contDiffOn_gramSchmidtTildeAt_and_normedAt hG_smooth hG_pos hX_smooth hX_lin k
    exact ⟨hboth.2, hboth.1⟩
  · intro z hz j k
    exact hermInner_gramSchmidtNormedAt (hG_pos z hz) (hX_lin z hz) j k
  · intro z hz
    exact ⟨span_gramSchmidtNormedAt_range (hG_pos z hz) (hX_lin z hz),
      fun k => span_gramSchmidtNormedAt_Iic (hG_pos z hz) (hX_lin z hz) k⟩

/-! ### Companion projections, general `C^r` / index interfaces, and downstream helpers -/

/-- General `C^r` (`r : WithTop ℕ∞`) parametric Gram–Schmidt over any real normed space `E`,
any set `U : Set E`, and any well-founded locally finite bounded-below linear order `ι`. -/
theorem gramSchmidt_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] [DecidableEq ι]
    {r : WithTop ℕ∞} {U : Set E}
    {G : E → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ r (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : ι → E → Cn n}
    (hX_smooth : ∀ k : ι, ContDiffOn ℝ r (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z)) :
    let Y : ι → E → Cn n := fun k z => gramSchmidtNormedAt (G z) (fun i => X i z) k
    let Ytilde : ι → E → Cn n := fun k z => gramSchmidtTildeAt (G z) (fun i => X i z) k
    (∀ k : ι, ContDiffOn ℝ r (Y k) U ∧ ContDiffOn ℝ r (Ytilde k) U) ∧
    (∀ z ∈ U, ∀ j k : ι, hermInner (G z) (Y j z) (Y k z) = if j = k then 1 else 0) ∧
    (∀ z ∈ U, LinearIndependent ℂ (fun k => Y k z)) ∧
    (∀ z ∈ U,
      Submodule.span ℂ (Set.range fun k => Y k z) =
        Submodule.span ℂ (Set.range fun k => X k z) ∧
      ∀ k : ι,
        Submodule.span ℂ ((fun i => Y i z) '' Set.Iic k) =
          Submodule.span ℂ ((fun i => X i z) '' Set.Iic k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hboth := contDiffOn_gramSchmidtTildeAt_and_normedAt hG_smooth hG_pos hX_smooth hX_lin k
    exact ⟨hboth.2, hboth.1⟩
  · intro z hz j k
    exact hermInner_gramSchmidtNormedAt (hG_pos z hz) (hX_lin z hz) j k
  · intro z hz
    exact linearIndependent_gramSchmidtNormedAt (hG_pos z hz) (hX_lin z hz)
  · intro z hz
    exact ⟨span_gramSchmidtNormedAt_range (hG_pos z hz) (hX_lin z hz),
      fun k => span_gramSchmidtNormedAt_Iic (hG_pos z hz) (hX_lin z hz) k⟩

/-- Direct `C^∞` smoothness projection for `gramSchmidtField G X k`. -/
theorem gramSchmidt_smooth {n m : ℕ} {U : Set (Cn n)}
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : Fin m → VField n}
    (hX_smooth : ∀ k : Fin m, ContDiffOn ℝ ∞ (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z))
    (k : Fin m) :
    ContDiffOn ℝ ∞ (gramSchmidtField G X k) U :=
  contDiffOn_gramSchmidtNormedAt hG_smooth hG_pos hX_smooth hX_lin k

/-- Pointwise `G`-orthonormality of `gramSchmidtNormedAt G X` at a single point. -/
theorem gramSchmidt_orthonormal {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : Fin m → Cn n} (hX : LinearIndependent ℂ X) (j k : Fin m) :
    hermInner G (gramSchmidtNormedAt G X j) (gramSchmidtNormedAt G X k) =
      if j = k then 1 else 0 :=
  hermInner_gramSchmidtNormedAt hG hX j k

/-- Pointwise full-span equality `span ℂ (range (gramSchmidtNormedAt G X)) = span ℂ (range X)`. -/
theorem gramSchmidt_span {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {X : Fin m → Cn n} (hX : LinearIndependent ℂ X) :
    Submodule.span ℂ (Set.range (gramSchmidtNormedAt G X)) = Submodule.span ℂ (Set.range X) :=
  span_gramSchmidtNormedAt_range hG hX

/-- Exact unconditional agreement at `G = 1` with Mathlib's `InnerProductSpace.gramSchmidt` and
`InnerProductSpace.gramSchmidtNormed` on `Cn n = EuclideanSpace ℂ (Fin n)`. -/
theorem gramSchmidt_one_eq_mathlib {n : ℕ}
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (X : ι → Cn n) (k : ι) :
    gramSchmidtTildeAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
        InnerProductSpace.gramSchmidt ℂ X k ∧
      gramSchmidtNormedAt (1 : Matrix (Fin n) (Fin n) ℂ) X k =
        InnerProductSpace.gramSchmidtNormed ℂ X k :=
  gramSchmidtAt_one_eq_mathlib X k

/-- Covector-metric Gram–Schmidt with smooth dependence (`(G(z)⁻¹)ᵀ`, matching
`Catlin.C83.W9.covectorInnerAt` and `stdCoframe` in `c83:aux:W9-normal-coords`). -/
theorem gramSchmidt_covector {n m : ℕ} {U : Set (Cn n)}
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) U)
    (hG_pos : ∀ z ∈ U, (G z).PosDef)
    {X : Fin m → Cn n → Cn n}
    (hX_smooth : ∀ k : Fin m, ContDiffOn ℝ ∞ (X k) U)
    (hX_lin : ∀ z ∈ U, LinearIndependent ℂ (fun k => X k z)) :
    let Y : Fin m → Cn n → Cn n :=
      fun k z => gramSchmidtNormedAt ((G z)⁻¹).transpose (fun i => X i z) k
    (∀ k : Fin m, ContDiffOn ℝ ∞ (Y k) U) ∧
    (∀ z ∈ U, ∀ j k : Fin m,
      hermInner ((G z)⁻¹).transpose (Y j z) (Y k z) = if j = k then 1 else 0) ∧
    (∀ z ∈ U,
      Submodule.span ℂ (Set.range fun k => Y k z) =
        Submodule.span ℂ (Set.range fun k => X k z)) :=
  ⟨fun k => contDiffOn_gramSchmidtNormedAt_inv_transpose hG_smooth hG_pos hX_smooth hX_lin k,
   fun z hz j k =>
     hermInner_gramSchmidtNormedAt (posDef_inv_transpose (hG_pos z hz)) (hX_lin z hz) j k,
   fun z hz =>
     span_gramSchmidtNormedAt_range (posDef_inv_transpose (hG_pos z hz)) (hX_lin z hz)⟩

/-- Structural `Fin.snoc` recursion identification (bridging `Catlin.C83.W9.gramSchmidtAux` to
`gramSchmidtNormedAt`). -/
theorem gramSchmidt_snoc {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : ℕ → Cn n)
    (gs : (m : ℕ) → Fin m → Cn n)
    (hstep : ∀ k : ℕ,
      let prev := gs k
      let u : Cn n := v k - ∑ j : Fin k, hermInner H (v k) (prev j) • prev j
      gs (k + 1) = Fin.snoc prev (((hermNorm H u : ℂ)⁻¹) • u))
    (m : ℕ) (i : Fin m) :
    gs m i = gramSchmidtNormedAt H (fun j : Fin m => v j.val) i :=
  gramSchmidt_snoc_eq H v gs hstep m i

/-- Tangential annihilation preservation: if every `X_i` annihilates `f` at `z`, so does every
Gram–Schmidt vector field `gramSchmidtField G X k` (`pde:lem:chart-exists` Step 3). -/
theorem gramSchmidt_apply_eq_zero {n m : ℕ}
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (X : Fin m → VField n)
    (f : Cn n → ℂ) {z : Cn n}
    (hXf : ∀ i : Fin m, (X i).apply f z = 0) (k : Fin m) :
    (gramSchmidtField G X k).apply f z = 0 :=
  gramSchmidtField_apply_eq_zero G X f hXf k

/-- Complex-tangent hyperplane span equality (`pde:lem:chart-exists` Step 3): when `m + 1 = n`,
`∃ p, dz p (cplx r) z ≠ 0`, `X · z` is linearly independent, and `(X i).apply (cplx r) z = 0`,
`gramSchmidtField G X · z` spans `holTangent r z` (`ker ∂r(z) ∩ T^{1,0}_z`). -/
theorem gramSchmidt_span_holTangent {n m : ℕ}
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    {X : Fin m → VField n} {r : Cn n → ℝ} {z : Cn n}
    (hm : m + 1 = n) (hG : (G z).PosDef)
    (hdr : ∃ p : Fin n, dz p (cplx r) z ≠ 0)
    (hX_lin : LinearIndependent ℂ (fun i => X i z))
    (hX_tan : ∀ i : Fin m, (X i).apply (cplx r) z = 0) :
    Submodule.span ℂ (Set.range fun i => gramSchmidtField G X i z) = holTangent r z :=
  span_gramSchmidtField_eq_holTangent hm hG hdr hX_lin hX_tan

/-- Strongly adapted `(1,0)` boundary frame on a ball around `z₀` (`pde:lem:chart-exists`
Steps 1–4). -/
theorem gramSchmidt_exists_adapted_frame_ball {n : ℕ} (hn : 1 ≤ n)
    {O : Set (Cn n)} (hO : IsOpen O) {z₀ : Cn n} (hz₀ : z₀ ∈ O)
    {r : Cn n → ℝ} (hr : ContDiffOn ℝ ∞ r O) (hdr : fderiv ℝ r z₀ ≠ 0)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z => G z a b) O)
    (hG_pos : ∀ z ∈ O, (G z).PosDef) :
    let normalIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    ∃ (ρ : ℝ) (L : Fin n → VField n),
      0 < ρ ∧
      Metric.ball z₀ ρ ⊆ O ∧
      (∀ j : Fin n, ContDiffOn ℝ ∞ (L j) (Metric.ball z₀ ρ)) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ∀ a b : Fin n,
        hermInner (G z) (L a z) (L b z) = if a = b then 1 else 0) ∧
      (∀ j : Fin n, j ≠ normalIdx → ∀ z ∈ Metric.ball z₀ ρ,
        (L j).apply (cplx r) z = 0) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ((L normalIdx).apply (cplx r) z).im = 0) ∧
      (∀ z ∈ Metric.ball z₀ ρ, 0 < ((L normalIdx).apply (cplx r) z).re) ∧
      (∀ z ∈ Metric.ball z₀ ρ,
        Submodule.span ℂ (Set.range fun i : Fin (n - 1) => L ⟨i.val, by omega⟩ z) =
          holTangent r z) :=
  exists_strongly_adapted_frame_ball hn hO hz₀ hr hdr hG_smooth hG_pos

/-- Unitary column completion via Euclidean Gram–Schmidt (`c83:aux:W9-normal-coords` Step 1):
any unit vector `u ∈ Cn n` (`‖u‖ = 1`) occurs as column `idx` of a unitary matrix
`U ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem gramSchmidt_exists_unitary_col_eq {n : ℕ} {u : Cn n} (hu : ‖u‖ = 1) (idx : Fin n) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      (∀ i : Fin n, U i idx = u i) ∧ Cn.mk (U.mulVec (Cn.e idx).ofLp) = u :=
  exists_unitary_col_eq hu idx

end Catlin.Cited

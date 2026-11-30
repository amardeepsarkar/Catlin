import Catlin.Standard.Algebra.ExteriorAlgebraContraction

/-!
# Exterior algebra: contraction in a basis (`found:exterior-algebra-contraction`)

Foundational result `found:exterior-algebra-contraction` (Chapter W8,
`blueprint/src/chapters/W8_foundations.tex:81`; Greub, *Multilinear Algebra*, Ch. V; Federer,
*Geometric Measure Theory*, 1.4–1.5):

Let `w_1, …, w_n` (`w : Fin n → Cn n`) be an orthonormal basis of `ℂⁿ` (`Orthonormal ℂ w`,
equivalently `IsOrthonormalAt 1 w`, for the standard Hermitian product), `φ_1, …, φ_n` the dual
basis of `(ℂⁿ)^* = Module.Dual ℂ (Cn n)`, and `w_J = w_{j_1} ∧ ⋯ ∧ w_{j_q}` (`wedgePow ℂ w J`) in
`Λ^q ℂⁿ = ⋀[ℂ]^q (Cn n)` for strictly increasing `J : MultiIdx n q`.
* **(a)** `{w_J}_{|J| = q}` is an orthonormal `ℂ`-basis of `⋀[ℂ]^q (Cn n)` for the induced
  Hermitian product `exteriorPowerHermInner` (uniquely characterized on decomposable wedges by
  `⟨u_1 ∧ ⋯ ∧ u_q, v_1 ∧ ⋯ ∧ v_q⟩ = det(⟨u_a, v_b⟩)` and bridged isometrically to
  `Catlin.Standard.Algebra.HermitianExterior`).
* **(b)** For `φ ∈ (ℂⁿ)^*`, `fun q => contractDeg ℂ q φ` (`ι_φ : ⋀[ℂ]^q (Cn n) →ₗ[ℂ] ⋀[ℂ]^(q-1) (Cn n)`)
  is the unique graded `ℂ`-linear antiderivation with `ι_φ v = φ(v)` on `Λ^1` (and `interiorMul φ`
  is the unique `ℂ`-linear antiderivation on `ExteriorAlgebra ℂ (Cn n)` with `D(ι v) = φ(v)`), and
  `contractDeg ℂ q` is `ℂ`-linear in `φ`.
* **(c)** If `F = ∑'_J g_J w_J` (`g : MultiIdx n q → ℂ`, with unique antisymmetric extension
  `tupleExt1 g` to all ordered `q`-tuples `Fin q → Fin n` satisfying `g_{mK} = prependCoeff g m K`),
  then `ι_{φ_m} F = ∑'_{|K| = q - 1} g_{mK} w_K` (for every `q : ℕ`, including `q = 0` and `q > n`).

Proved in full (`0 sorry`, strictly standard Lean axioms) from
`Catlin.Standard.Algebra.ExteriorAlgebraContraction`.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped BigOperators ComplexConjugate

namespace Catlin.Cited

export Catlin.Standard.Algebra
  (multiIdxEquivPowersetCard wedgeAlg wedgePow algebraMapPow0 ιPow1 wedgeMul
   exteriorPowerBasis prependTuple interiorMul contractDeg
   IsExteriorAntiderivation IsGradedAntiderivation
   coordBasisCn exteriorPowerEquivFormFiber
   exteriorPowerHermInner exteriorPowerNormSq exteriorPowerNorm
   IsExteriorPowerSesquilinear IsExteriorPowerHermitianInner
   basisOfOrthonormalCn)

/-- [found:exterior-algebra-contraction] Exterior algebra: contraction in a basis.
Let `w : Fin n → Cn n` be an orthonormal basis of `ℂⁿ` (`Orthonormal ℂ w` for the standard
Hermitian product), `φ_1, …, φ_n` the dual basis of `(ℂⁿ)^* = Module.Dual ℂ (Cn n)`, and
`w_J = wedgePow ℂ w J = w_{j_1} ∧ ⋯ ∧ w_{j_q} ∈ ⋀[ℂ]^q (Cn n)` for strictly increasing
`J : MultiIdx n q`:
* `w` forms a `ℂ`-basis `bw` of `Cn n` whose dual basis `bw.dualBasis` satisfies
  `bw.dualBasis i (w j) = δ_{ij}`, and for every `q : ℕ`, `exteriorPowerHermInner` is the unique
  sesquilinear form (and a positive definite Hermitian inner product) on `⋀[ℂ]^q (Cn n)` satisfying
  `⟨u_1 ∧ ⋯ ∧ u_q, v_1 ∧ ⋯ ∧ v_q⟩ = det(⟨u_a, v_b⟩)` on decomposable `q`-vectors;
* **(a)** For every `q : ℕ`, `{w_J}_{|J| = q}` is an orthonormal `ℂ`-basis of `⋀[ℂ]^q (Cn n)` for
  `exteriorPowerHermInner`, with orthonormal expansion and Parseval identity;
* **(b)** For every `q : ℕ`, `contractDeg ℂ q : Module.Dual ℂ (Cn n) →ₗ[ℂ] (⋀[ℂ]^q (Cn n) →ₗ[ℂ] ⋀[ℂ]^(q-1) (Cn n))`
  is `ℂ`-linear in `φ`, and for every `φ : Module.Dual ℂ (Cn n)`, `fun q => contractDeg ℂ q φ` is
  the unique graded `ℂ`-linear antiderivation `d` with `d 1 (ιPow1 ℂ v) = algebraMapPow0 ℂ (Cn n) (φ v)`
  on `Λ^1` (and `interiorMul φ` is the unique `ℂ`-linear antiderivation on `ExteriorAlgebra ℂ (Cn n)`
  with `D (ι v) = algebraMap ℂ _ (φ v)`);
* **(c)** For every dual basis `φ : Fin n → Module.Dual ℂ (Cn n)` satisfying
  `∀ i j, φ i (w j) = if i = j then 1 else 0` (in particular `φ = (basisOfOrthonormalCn hw).dualBasis`),
  every `q : ℕ`, every `g : MultiIdx n q → ℂ`, and every `m : Fin n`, `tupleExt1 g` is the unique
  antisymmetric extension of `g` to ordered `q`-tuples `Fin q → Fin n`, agrees with
  `prependCoeff g m K` on `prependTuple hq m K = (m, k_1, …, k_{q-1})` when `1 ≤ q`, and
  `contractDeg ℂ q (φ m) (∑ J : MultiIdx n q, g J • wedgePow ℂ w J) = ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ w K`.
Reference: Greub, *Multilinear Algebra*, Ch. V; Federer, *Geometric Measure Theory*, 1.4–1.5. -/
theorem exteriorAlgebraContraction {n : ℕ} {w : Fin n → Cn n} (hw : Orthonormal ℂ w) :
    ((∃ bw : Module.Basis (Fin n) ℂ (Cn n),
        (∀ i : Fin n, bw i = w i) ∧
        ∀ i j : Fin n, bw.dualBasis i (w j) = if i = j then 1 else 0) ∧
      ∀ q : ℕ,
        IsExteriorPowerHermitianInner (exteriorPowerHermInner (n := n) (q := q)) ∧
        (∀ u v : Fin q → Cn n,
          exteriorPowerHermInner (exteriorPower.ιMulti ℂ q u) (exteriorPower.ιMulti ℂ q v) =
            (Matrix.of fun a b => hermInner (1 : Matrix (Fin n) (Fin n) ℂ) (u a) (v b)).det) ∧
        (∀ ip : ⋀[ℂ]^q (Cn n) → ⋀[ℂ]^q (Cn n) → ℂ, IsExteriorPowerSesquilinear ip →
          (∀ u v : Fin q → Cn n,
            ip (exteriorPower.ιMulti ℂ q u) (exteriorPower.ιMulti ℂ q v) =
              (Matrix.of fun a b => hermInner (1 : Matrix (Fin n) (Fin n) ℂ) (u a) (v b)).det) →
          ∀ F H : ⋀[ℂ]^q (Cn n), ip F H = exteriorPowerHermInner F H)) ∧
    -- (a) {w_J}_{|J|=q} is an orthonormal basis of Λ^q ℂⁿ for the induced Hermitian product
    (∀ q : ℕ,
      (∃ bq : Module.Basis (MultiIdx n q) ℂ (⋀[ℂ]^q (Cn n)),
        ∀ J : MultiIdx n q, bq J = wedgePow ℂ w J) ∧
      (∀ J J' : MultiIdx n q,
        exteriorPowerHermInner (wedgePow ℂ w J) (wedgePow ℂ w J') =
          if J = J' then 1 else 0) ∧
      (∀ F H : ⋀[ℂ]^q (Cn n),
        F = ∑ J : MultiIdx n q, exteriorPowerHermInner F (wedgePow ℂ w J) • wedgePow ℂ w J ∧
        exteriorPowerHermInner F H =
          ∑ J : MultiIdx n q,
            exteriorPowerHermInner F (wedgePow ℂ w J) *
              conj (exteriorPowerHermInner H (wedgePow ℂ w J)))) ∧
    -- (b) Unique linear antiderivation ι_φ : Λ^q → Λ^{q-1} with ι_φ v = φ(v) on Λ^1, linear in φ
    ((∀ (q : ℕ) (φ ψ : Module.Dual ℂ (Cn n)) (c : ℂ),
        contractDeg ℂ q (φ + ψ) = contractDeg ℂ q φ + contractDeg ℂ q ψ ∧
        contractDeg ℂ q (c • φ) = c • contractDeg ℂ q φ) ∧
      ∀ φ : Module.Dual ℂ (Cn n),
        (∃! d : (∀ q : ℕ, ⋀[ℂ]^q (Cn n) →ₗ[ℂ] ⋀[ℂ]^(q - 1) (Cn n)),
          IsGradedAntiderivation d ∧
            ∀ v : Cn n, d 1 (ιPow1 ℂ v) = algebraMapPow0 ℂ (Cn n) (φ v)) ∧
        IsGradedAntiderivation (fun q => contractDeg ℂ q φ) ∧
        (∀ v : Cn n, contractDeg ℂ 1 φ (ιPow1 ℂ v) = algebraMapPow0 ℂ (Cn n) (φ v)) ∧
        (∃! D : ExteriorAlgebra ℂ (Cn n) →ₗ[ℂ] ExteriorAlgebra ℂ (Cn n),
          IsExteriorAntiderivation D ∧
            ∀ v : Cn n, D (ExteriorAlgebra.ι ℂ v) = algebraMap ℂ _ (φ v))) ∧
    -- (c) Contraction in the basis: ι_{φ_m}(∑'_J g_J w_J) = ∑'_{|K|=q-1} g_{mK} w_K
    (∀ {φ : Fin n → Module.Dual ℂ (Cn n)},
      (∀ i j : Fin n, φ i (w j) = if i = j then 1 else 0) →
      ∀ (q : ℕ) (g : MultiIdx n q → ℂ) (m : Fin n),
        (∃! extG : (Fin q → Fin n) → ℂ,
          (∀ J : MultiIdx n q, extG J.toTuple = g J) ∧
          (∀ (t : Fin q → Fin n) (π : Equiv.Perm (Fin q)),
            extG (t ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * extG t) ∧
          (∀ t : Fin q → Fin n, ¬ Function.Injective t → extG t = 0)) ∧
        (∀ (hq : 1 ≤ q) (K : MultiIdx n (q - 1)),
          tupleExt1 g (prependTuple hq m K) = prependCoeff g m K) ∧
        contractDeg ℂ q (φ m) (∑ J : MultiIdx n q, g J • wedgePow ℂ w J) =
          ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ w K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨basisOfOrthonormalCn hw, basisOfOrthonormalCn_apply hw,
      dualBasis_basisOfOrthonormalCn_apply_basis hw⟩, fun q =>
      ⟨isExteriorPowerHermitianInner_exteriorPowerHermInner,
       exteriorPowerHermInner_ιMulti,
       fun _ hip hdet => eq_exteriorPowerHermInner_of_ιMulti hip hdet⟩⟩
  · intro q
    refine ⟨⟨exteriorPowerBasis (basisOfOrthonormalCn hw) q, fun J => by simp⟩,
      isOrthonormalWedgePow_of_orthonormal hw,
      fun F H => ⟨eq_sum_exteriorPowerHermInner_wedgePow hw F,
        parseval_exteriorPowerHermInner hw F H⟩⟩
  · refine ⟨fun q φ ψ c => ⟨map_add (contractDeg ℂ q) φ ψ, map_smul (contractDeg ℂ q) c φ⟩,
      fun φ => ⟨existsUnique_contractDeg φ, isGradedAntiderivation_contractDeg φ,
        contractDeg_one_ιPow1 φ, existsUnique_interiorMul φ⟩⟩
  · intro φ hφ q g m
    refine ⟨⟨tupleExt1 g,
      ⟨tupleExt1_toTuple g, tupleExt1_comp_perm g, fun _ h => tupleExt1_of_not_injective g h⟩,
      fun extG ⟨hinc, hperm, hrep⟩ => eq_tupleExt1_of_antisymm g extG hinc hperm hrep⟩,
      fun hq K => tupleExt1_prependTuple hq g m K,
      contractDeg_sum_wedgePow_dual w (fun j => hφ m j) g⟩

/-! ### Companion projections and downstream-caller wrappers -/

/-- Part (a) projection: `{wedgePow ℂ w J}_{|J| = q}` is an orthonormal `ℂ`-basis of `⋀[ℂ]^q (Cn n)`
for `exteriorPowerHermInner`. -/
theorem exteriorAlgebraContraction_part_a {n q : ℕ} {w : Fin n → Cn n} (hw : Orthonormal ℂ w) :
    (∀ J : MultiIdx n q,
      exteriorPowerBasis (basisOfOrthonormalCn hw) q J = wedgePow ℂ w J) ∧
    (∀ J J' : MultiIdx n q,
      exteriorPowerHermInner (wedgePow ℂ w J) (wedgePow ℂ w J') = if J = J' then 1 else 0) ∧
    (∀ g h : MultiIdx n q → ℂ,
      exteriorPowerHermInner
          (∑ J : MultiIdx n q, g J • wedgePow ℂ w J)
          (∑ J' : MultiIdx n q, h J' • wedgePow ℂ w J') =
        ∑ J : MultiIdx n q, g J * conj (h J)) :=
  ⟨fun J => by simp,
   isOrthonormalWedgePow_of_orthonormal hw,
   exteriorPowerHermInner_sum_wedgePow hw⟩

/-- Part (b) projection: existence, uniqueness, and `φ`-linearity of the graded contraction
antiderivation `contractDeg R q φ : ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M` over any commutative ring `R`
and module `M`. -/
theorem exteriorAlgebraContraction_part_b {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (φ : Module.Dual R M) :
    (∃! d : (∀ q : ℕ, ⋀[R]^q M →ₗ[R] ⋀[R]^(q - 1) M),
      IsGradedAntiderivation d ∧
        ∀ v : M, d 1 (ιPow1 R v) = algebraMapPow0 R M (φ v)) ∧
    (∃! D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M,
      IsExteriorAntiderivation D ∧
        ∀ v : M, D (ExteriorAlgebra.ι R v) = algebraMap R (ExteriorAlgebra R M) (φ v)) :=
  ⟨existsUnique_contractDeg φ, existsUnique_interiorMul φ⟩

/-- Part (c) projection specialized directly to `(basisOfOrthonormalCn hw).dualBasis`. -/
theorem exteriorAlgebraContraction_part_c {n q : ℕ} {w : Fin n → Cn n} (hw : Orthonormal ℂ w)
    (g : MultiIdx n q → ℂ) (m : Fin n) :
    contractDeg ℂ q ((basisOfOrthonormalCn hw).dualBasis m)
        (∑ J : MultiIdx n q, g J • wedgePow ℂ w J) =
      ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ w K :=
  contractDeg_sum_wedgePow_dual w
    (fun j => dualBasis_basisOfOrthonormalCn_apply_basis hw m j) g

/-- General `ℂ`-basis contraction formula (without requiring `w` to be orthonormal): for any
`ℂ`-basis `b : Module.Basis (Fin n) ℂ V`, contracting `∑_J g_J • b_J` by `b.dualBasis m` yields
`∑_K prependCoeff g m K • b_K`. -/
theorem exteriorAlgebraContraction_general_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n q : ℕ} (b : Module.Basis (Fin n) ℂ V) (g : MultiIdx n q → ℂ) (m : Fin n) :
    contractDeg ℂ q (b.dualBasis m) (∑ J : MultiIdx n q, g J • wedgePow ℂ b J) =
      ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ b K := by
  refine contractDeg_sum_wedgePow_dual b (fun j => ?_) g
  rw [Module.Basis.dualBasis_apply_self]
  by_cases hmj : m = j <;> simp [hmj, eq_comm]

/-- Wrapper accepting `Catlin.Standard.Algebra.IsOrthonormalAt 1 w` (`= Catlin.C87.IsOrthonormalAt 1 w`)
in place of Mathlib's `Orthonormal ℂ w`. -/
theorem exteriorAlgebraContraction_of_isOrthonormalAt {n : ℕ} {w : Fin n → Cn n}
    (hw : IsOrthonormalAt (1 : Matrix (Fin n) (Fin n) ℂ) w) :
    Orthonormal ℂ w ∧
    ∀ (q : ℕ) {φ : Fin n → Module.Dual ℂ (Cn n)},
      (∀ i j : Fin n, φ i (w j) = if i = j then 1 else 0) →
      ∀ (g : MultiIdx n q → ℂ) (m : Fin n),
        contractDeg ℂ q (φ m) (∑ J : MultiIdx n q, g J • wedgePow ℂ w J) =
          ∑ K : MultiIdx n (q - 1), prependCoeff g m K • wedgePow ℂ w K := by
  have horth : Orthonormal ℂ w := isOrthonormalAt_one_iff_orthonormal.mp hw
  exact ⟨horth, fun q _ hφ g m => contractDeg_sum_wedgePow_dual w (fun j => hφ m j) g⟩

/-- Anticommutativity and nilpotency of degree-indexed contractions:
`ι_φ (ι_ψ F) = -ι_ψ (ι_φ F)` and `ι_φ (ι_φ F) = 0`. -/
theorem exteriorAlgebraContraction_anticomm {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {q : ℕ} (φ ψ : Module.Dual R M) (F : ⋀[R]^q M) :
    contractDeg R (q - 1) φ (contractDeg R q ψ F) =
      -contractDeg R (q - 1) ψ (contractDeg R q φ F) ∧
    contractDeg R (q - 1) φ (contractDeg R q φ F) = 0 := by
  refine ⟨Subtype.ext (interiorMul_anticomm φ ψ F.1),
    Subtype.ext (interiorMul_self_apply φ F.1)⟩

/-- Direct bridge to `Catlin.FormFiber.prependHol` (`Catlin/Core/Forms.lean`): contracting
`∑_J f_{J, ∅} • w_J` by `φ_m` produces coefficients `FormFiber.prependHol f m K default`. -/
theorem exteriorAlgebraContraction_formFiber {n q : ℕ} {w : Fin n → Cn n}
    {φ : Module.Dual ℂ (Cn n)} {m : Fin n}
    (hφ : ∀ j : Fin n, φ (w j) = if m = j then 1 else 0) (f : FormFiber n q 0) :
    contractDeg ℂ q φ (∑ J : MultiIdx n q, FormFiber.coeff f J default • wedgePow ℂ w J) =
      ∑ K : MultiIdx n (q - 1), FormFiber.prependHol f m K default • wedgePow ℂ w K :=
  contractDeg_sum_formFiber_prependHol hφ f

end Catlin.Cited

import Catlin.Standard.Algebra.DetMultilinear

/-!
# Catlin.Cited.DetMultilinear

Foundational result `found:det-multilinear` (Chapter W3 Foundations): multilinearity of the
determinant in each row (and column), expansion of finite linear combinations in a row or column,
and the `Finset` / `Submodule.span` / coordinate-restriction / `Fin.cons` nonvanishing corollaries
used in `c84:lem:7.1` (Lemma 7.18, Step 8) and downstream determinant arguments.

Proved in full from Mathlib via `Catlin.Standard.Algebra.DetMultilinear`.
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:det-multilinear] Multilinearity of the determinant in each row: for any square matrix
`B : Matrix ι ι R` over a commutative ring `R` and any row index `j : ι`, `Matrix.det` is additive
and scalar-homogeneous in row `j`, hence commutes with finite linear combinations
`∑ k ∈ s, c k • v k` in row `j`; consequently, if `(B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0`,
then `(B.updateRow j (v k)).det ≠ 0` for some `k ∈ s`.
Reference: Lang, *Algebra* (rev. 3rd ed.), Ch. XIII, §4, Prop. 4.1 (Mathlib:
`Matrix.det_updateRow_add`, `Matrix.det_updateRow_smul`). -/
theorem detMultilinear {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) :
    (∀ u v : ι → R,
      (B.updateRow j (u + v)).det = (B.updateRow j u).det + (B.updateRow j v).det) ∧
    (∀ (c : R) (u : ι → R),
      (B.updateRow j (c • u)).det = c * (B.updateRow j u).det) ∧
    (∀ {κ : Type} (s : Finset κ) (c : κ → R) (v : κ → ι → R),
      (B.updateRow j (∑ k ∈ s, c k • v k)).det =
        ∑ k ∈ s, c k * (B.updateRow j (v k)).det) ∧
    (∀ {κ : Type} {s : Finset κ} {c : κ → R} {v : κ → ι → R},
      (B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0 →
        ∃ k ∈ s, (B.updateRow j (v k)).det ≠ 0) :=
  ⟨Standard.Algebra.det_updateRow_add B j,
   Standard.Algebra.det_updateRow_smul B j,
   fun s c v => Standard.Algebra.det_updateRow_finset_sum B j s c v,
   fun hne => Standard.Algebra.exists_det_updateRow_ne_zero_of_sum hne⟩

/-! ### Row multilinearity companions -/

/-- `Matrix.det` as an `R`-linear map in row `j` (`u ↦ (B.updateRow j u).det`). -/
def detMultilinear_rowLinearMap {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) : (ι → R) →ₗ[R] R :=
  Standard.Algebra.detUpdateRowLinearMap B j

/-- Replacing row `j` by `0` yields determinant `0`. -/
theorem detMultilinear_updateRow_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) :
    (B.updateRow j 0).det = 0 :=
  Standard.Algebra.det_updateRow_zero B j

/-- Additivity of `Matrix.det` in row `j`, companion to `Catlin.Cited.detMultilinear`. -/
theorem detMultilinear_updateRow_add {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateRow j (u + v)).det = (B.updateRow j u).det + (B.updateRow j v).det :=
  Standard.Algebra.det_updateRow_add B j u v

/-- Scalar homogeneity of `Matrix.det` in row `j`, companion to `Catlin.Cited.detMultilinear`. -/
theorem detMultilinear_updateRow_smul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : R) (u : ι → R) :
    (B.updateRow j (c • u)).det = c * (B.updateRow j u).det :=
  Standard.Algebra.det_updateRow_smul B j c u

/-- Negation in row `j` negates `Matrix.det`. -/
theorem detMultilinear_updateRow_neg {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    (B.updateRow j (-u)).det = -(B.updateRow j u).det :=
  Standard.Algebra.det_updateRow_neg B j u

/-- Subtraction linearity of `Matrix.det` in row `j`. -/
theorem detMultilinear_updateRow_sub {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateRow j (u - v)).det = (B.updateRow j u).det - (B.updateRow j v).det :=
  Standard.Algebra.det_updateRow_sub B j u v

/-- Unweighted `Finset` sum linearity of `Matrix.det` in row `j`. -/
theorem detMultilinear_updateRow_sum_unweighted {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι) (s : Finset κ) (v : κ → ι → R) :
    (B.updateRow j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (B.updateRow j (v k)).det :=
  Standard.Algebra.det_updateRow_sum_unweighted B j s v

/-- Universe-polymorphic `Finset` linear-combination linearity of `Matrix.det` in row `j`,
companion to `Catlin.Cited.detMultilinear`. -/
theorem detMultilinear_updateRow_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (∑ k ∈ s, c k • v k)).det =
      ∑ k ∈ s, c k * (B.updateRow j (v k)).det :=
  Standard.Algebra.det_updateRow_finset_sum B j s c v

/-- Pointwise-entry `Finset` linear-combination linearity of `Matrix.det` in row `j`. -/
theorem detMultilinear_updateRow_sum_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (fun i => ∑ k ∈ s, c k * v k i)).det =
      ∑ k ∈ s, c k * (B.updateRow j (v k)).det :=
  Standard.Algebra.det_updateRow_finset_sum_fun B j s c v

/-- `Fintype` linear-combination linearity of `Matrix.det` in row `j`. -/
theorem detMultilinear_updateRow_fintype_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (B : Matrix ι ι R) (j : ι)
    (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (∑ k : κ, c k • v k)).det =
      ∑ k : κ, c k * (B.updateRow j (v k)).det :=
  Standard.Algebra.det_updateRow_fintype_sum B j c v

/-- Replacing row `j` of `B` by a linear combination `∑ k, c k • B k` of `B`'s own rows multiplies
`B.det` by `c j` (`Matrix.det_updateRow_sum`). -/
theorem detMultilinear_updateRow_self_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : ι → R) :
    (B.updateRow j (∑ k : ι, c k • B k)).det = c j * B.det :=
  Standard.Algebra.det_updateRow_self_sum B j c

/-- Adding to row `j` any `Finset` linear combination of other rows (`j ∉ s`) leaves `det`
unchanged. -/
theorem detMultilinear_updateRow_add_sum_self {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) {j : ι} (u : ι → R) (s : Finset ι) (hj : j ∉ s) (c : ι → R) :
    (B.updateRow j (u + ∑ i ∈ s, c i • B i)).det = (B.updateRow j u).det :=
  Standard.Algebra.det_updateRow_add_sum_self B u s hj c

/-! ### Column multilinearity companions -/

/-- `Matrix.det` as an `R`-linear map in column `j` (`u ↦ (B.updateCol j u).det`). -/
def detMultilinear_colLinearMap {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) : (ι → R) →ₗ[R] R :=
  Standard.Algebra.detUpdateColLinearMap B j

/-- Replacing column `j` by `0` yields determinant `0`. -/
theorem detMultilinear_updateCol_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) :
    (B.updateCol j 0).det = 0 :=
  Standard.Algebra.det_updateCol_zero B j

/-- Additivity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_add {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateCol j (u + v)).det = (B.updateCol j u).det + (B.updateCol j v).det :=
  Standard.Algebra.det_updateCol_add B j u v

/-- Scalar homogeneity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_smul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : R) (u : ι → R) :
    (B.updateCol j (c • u)).det = c * (B.updateCol j u).det :=
  Standard.Algebra.det_updateCol_smul B j c u

/-- Negation in column `j` negates `Matrix.det`. -/
theorem detMultilinear_updateCol_neg {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    (B.updateCol j (-u)).det = -(B.updateCol j u).det :=
  Standard.Algebra.det_updateCol_neg B j u

/-- Subtraction linearity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_sub {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateCol j (u - v)).det = (B.updateCol j u).det - (B.updateCol j v).det :=
  Standard.Algebra.det_updateCol_sub B j u v

/-- Unweighted `Finset` sum linearity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_sum_unweighted {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι) (s : Finset κ) (v : κ → ι → R) :
    (B.updateCol j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (B.updateCol j (v k)).det :=
  Standard.Algebra.det_updateCol_sum_unweighted B j s v

/-- `Finset` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (∑ k ∈ s, c k • v k)).det =
      ∑ k ∈ s, c k * (B.updateCol j (v k)).det :=
  Standard.Algebra.det_updateCol_finset_sum B j s c v

/-- Pointwise-entry `Finset` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_sum_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (fun i => ∑ k ∈ s, c k * v k i)).det =
      ∑ k ∈ s, c k * (B.updateCol j (v k)).det :=
  Standard.Algebra.det_updateCol_finset_sum_fun B j s c v

/-- `Fintype` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem detMultilinear_updateCol_fintype_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (B : Matrix ι ι R) (j : ι)
    (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (∑ k : κ, c k • v k)).det =
      ∑ k : κ, c k * (B.updateCol j (v k)).det :=
  Standard.Algebra.det_updateCol_fintype_sum B j c v

/-- Replacing column `j` of `B` by a linear combination `fun i => ∑ k, c k * B i k` of `B`'s own
columns multiplies `B.det` by `c j` (`Matrix.det_updateCol_sum`). -/
theorem detMultilinear_updateCol_self_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : ι → R) :
    (B.updateCol j (fun i => ∑ k : ι, c k * B i k)).det = c j * B.det :=
  Standard.Algebra.det_updateCol_self_sum B j c

/-- Adding to column `j` any `Finset` linear combination of other columns (`j ∉ s`) leaves `det`
unchanged. -/
theorem detMultilinear_updateCol_add_sum_self {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) {j : ι} (u : ι → R) (s : Finset ι) (hj : j ∉ s) (c : ι → R) :
    (B.updateCol j (u + ∑ i ∈ s, c i • fun r => B r i)).det = (B.updateCol j u).det :=
  Standard.Algebra.det_updateCol_add_sum_self B u s hj c

/-! ### Row and column nonvanishing corollaries (for `c84:lem:7.1` Step 8) -/

/-- Universe-polymorphic `Finset` row nonvanishing corollary of `Catlin.Cited.detMultilinear`:
if `(B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0`, then `(B.updateRow j (v k)).det ≠ 0` for some
`k ∈ s`. -/
theorem detMultilinear_exists_ne_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, (B.updateRow j (v k)).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_sum hne

/-- Strengthened `Finset` row nonvanishing corollary: returns `k ∈ s` with both `c k ≠ 0` and
`(B.updateRow j (v k)).det ≠ 0`. -/
theorem detMultilinear_exists_coeff_and_det_ne_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (v k)).det ≠ 0 :=
  Standard.Algebra.exists_ne_zero_and_det_updateRow_ne_zero_of_sum hne

/-- Pointwise-entry `Finset` row nonvanishing corollary. -/
theorem detMultilinear_exists_ne_zero_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (fun i => ∑ k ∈ s, c k * v k i)).det ≠ 0) :
    ∃ k ∈ s, (B.updateRow j (v k)).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_sum_fun hne

/-- `Fintype` row nonvanishing corollary. -/
theorem detMultilinear_exists_ne_zero_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] {B : Matrix ι ι R} {j : ι}
    {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k : κ, c k • v k)).det ≠ 0) :
    ∃ k : κ, (B.updateRow j (v k)).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_fintype_sum hne

/-- `Finset` column nonvanishing corollary: if `(B.updateCol j (∑ k ∈ s, c k • v k)).det ≠ 0`, then
`(B.updateCol j (v k)).det ≠ 0` for some `k ∈ s`. -/
theorem detMultilinear_exists_col_ne_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateCol j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, (B.updateCol j (v k)).det ≠ 0 :=
  Standard.Algebra.exists_det_updateCol_ne_zero_of_sum hne

/-- Linear-map row nonvanishing corollary: if `w = ∑ k ∈ s, c k • X k` in an `R`-module `V` and
`(B.updateRow j (π w)).det ≠ 0` for `π : V →ₗ[R] (ι → R)`, then `(B.updateRow j (π (X k))).det ≠ 0`
(with `c k ≠ 0`) for some `k ∈ s`. -/
theorem detMultilinear_exists_ne_zero_of_linearMap_sum {R : Type*} [CommRing R]
    {V : Type*} [AddCommMonoid V] [Module R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (π : V →ₗ[R] (ι → R)) {B : Matrix ι ι R} {j : ι}
    {w : V} {s : Finset κ} {c : κ → R} {X : κ → V}
    (hw : w = ∑ k ∈ s, c k • X k)
    (hne : (B.updateRow j (π w)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (π (X k))).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_linearMap_sum π hw hne

/-- Coordinate-restriction row nonvanishing corollary for `c84:lem:7.1` Step 8: if ambient vectors
`w : Q → R` and `X : κ → Q → R` satisfy `w (emb i) = ∑ k ∈ s, c k * X k (emb i)` on a coordinate
subset `emb : ι → Q` (e.g. `{q : Q // p ≤ q}`) and `(B.updateRow j (fun i => w (emb i))).det ≠ 0`,
then some `k ∈ s` has `c k ≠ 0` and `(B.updateRow j (fun i => X k (emb i))).det ≠ 0`. -/
theorem detMultilinear_exists_ne_zero_of_coord_sum {R : Type*} [CommRing R]
    {Q ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (emb : ι → Q) {B : Matrix ι ι R} {j : ι}
    {w : Q → R} {s : Finset κ} {c : κ → R} {X : κ → Q → R}
    (hw : ∀ i : ι, w (emb i) = ∑ k ∈ s, c k * X k (emb i))
    (hne : (B.updateRow j (fun i => w (emb i))).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (fun i => X k (emb i))).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_coord_sum emb hw hne

/-- `Submodule.span` row nonvanishing corollary: if `u ∈ Submodule.span R S` and
`(B.updateRow j u).det ≠ 0`, then `(B.updateRow j v).det ≠ 0` for some generator `v ∈ S`. -/
theorem detMultilinear_exists_ne_zero_of_mem_span {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {j : ι}
    {S : Set (ι → R)} {u : ι → R} (hu : u ∈ Submodule.span R S)
    (hne : (B.updateRow j u).det ≠ 0) :
    ∃ v ∈ S, (B.updateRow j v).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_mem_span hu hne

/-- `Submodule.span` row nonvanishing corollary through an `R`-linear map `π : V →ₗ[R] (ι → R)`. -/
theorem detMultilinear_exists_ne_zero_of_linearMap_mem_span {R : Type*} [CommRing R]
    {V : Type*} [AddCommMonoid V] [Module R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : V →ₗ[R] (ι → R)) {B : Matrix ι ι R} {j : ι}
    {S : Set V} {w : V} (hw : w ∈ Submodule.span R S)
    (hne : (B.updateRow j (π w)).det ≠ 0) :
    ∃ x ∈ S, (B.updateRow j (π x)).det ≠ 0 :=
  Standard.Algebra.exists_det_updateRow_ne_zero_of_linearMap_mem_span π hw hne

/-! ### Stacked first-row `(u ; B)` and single-entry cofactor companions -/

/-- `Finset` linear-combination linearity in the first row of `Matrix.of (Fin.cons u B)`. -/
theorem detMultilinear_finCons_sum {R : Type*} [CommRing R] {d : ℕ} {κ : Type*}
    (s : Finset κ) (c : κ → R) (v : κ → Fin (d + 1) → R)
    (B : Fin d → Fin (d + 1) → R) :
    (Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det =
      ∑ k ∈ s, c k * (Matrix.of (Fin.cons (v k) B)).det :=
  Standard.Algebra.det_finCons_sum s c v B

/-- `Finset` nonvanishing corollary for a stacked matrix `Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)`. -/
theorem detMultilinear_exists_finCons_ne_zero {R : Type*} [CommRing R] {d : ℕ}
    {κ : Type*} {s : Finset κ} {c : κ → R} {v : κ → Fin (d + 1) → R}
    {B : Fin d → Fin (d + 1) → R}
    (hne : (Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det ≠ 0) :
    ∃ k ∈ s, (Matrix.of (Fin.cons (v k) B)).det ≠ 0 :=
  Standard.Algebra.exists_det_finCons_ne_zero_of_sum hne

/-- `Submodule.span` nonvanishing corollary for a stacked matrix `Matrix.of (Fin.cons u B)`. -/
theorem detMultilinear_exists_finCons_ne_zero_of_mem_span {R : Type*} [CommRing R] {d : ℕ}
    {S : Set (Fin (d + 1) → R)} {u : Fin (d + 1) → R} {B : Fin d → Fin (d + 1) → R}
    (hu : u ∈ Submodule.span R S)
    (hne : (Matrix.of (Fin.cons u B)).det ≠ 0) :
    ∃ v ∈ S, (Matrix.of (Fin.cons v B)).det ≠ 0 :=
  Standard.Algebra.exists_det_finCons_ne_zero_of_mem_span hu hne

/-- First-row cofactor reduction when `u = (u 0, 0, …, 0)` (`∀ j : Fin d, u j.succ = 0`, as in
`c84:lem:7.1` Step 8): `(Matrix.of (Fin.cons u B)).det = u 0 * det (B · ·.succ)`. -/
theorem detMultilinear_finCons_eq_mul_det_tail {R : Type*} [CommRing R] {d : ℕ}
    {u : Fin (d + 1) → R} (B : Fin d → Fin (d + 1) → R)
    (hu : ∀ j : Fin d, u j.succ = 0) :
    (Matrix.of (Fin.cons u B)).det =
      u 0 * (Matrix.of fun i j : Fin d => B i j.succ).det :=
  Standard.Algebra.det_finCons_eq_mul_det_tail B hu

/-- General diagonal-entry row cofactor reduction when `∀ j ≠ j₀, M j₀ j = 0`:
`M.det = M j₀ j₀ * (M.submatrix Subtype.val Subtype.val).det`. -/
theorem detMultilinear_row_single_eq_mul_submatrix {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (j₀ : ι)
    (hrow : ∀ j : ι, j ≠ j₀ → M j₀ j = 0) :
    M.det =
      M j₀ j₀ * (M.submatrix (Subtype.val : {i : ι // i ≠ j₀} → ι) Subtype.val).det :=
  Standard.Algebra.det_eq_mul_submatrix_of_row_eq_zero_of_ne M j₀ hrow

/-! ### Multi-row / multi-column sum expansion and row-by-row telescoping -/

/-- Simultaneous multilinearity of `Matrix.det` across all rows (`Fintype.piFinset`). -/
theorem detMultilinear_rows_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (s : ∀ i : ι, Finset (κ i)) (f : ∀ i : ι, κ i → ι → R) :
    (Matrix.of fun i j => ∑ k ∈ s i, f i k j).det =
      ∑ g ∈ Fintype.piFinset s, (Matrix.of fun i j => f i (g i) j).det :=
  Standard.Algebra.det_rows_finset_sum s f

/-- Simultaneous multilinearity of `Matrix.det` across all columns (`Fintype.piFinset`). -/
theorem detMultilinear_cols_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (s : ∀ j : ι, Finset (κ j)) (f : ∀ j : ι, κ j → ι → R) :
    (Matrix.of fun i j => ∑ k ∈ s j, f j k i).det =
      ∑ g ∈ Fintype.piFinset s, (Matrix.of fun i j => f j (g j) i).det :=
  Standard.Algebra.det_cols_finset_sum s f

/-- Row-by-row telescoping identity for `A.det - B.det` on `Fin m`. -/
theorem detMultilinear_sub_eq_sum_updateRow {R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    A.det - B.det =
      ∑ r : Fin m,
        ((Matrix.of fun i j => if i < r then B i j else A i j).updateRow r (A r - B r)).det :=
  Standard.Algebra.det_sub_det_eq_sum_updateRow A B

end Catlin.Cited

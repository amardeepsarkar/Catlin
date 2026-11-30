import Catlin.Standard.Calculus.CompactnessSphere

/-!
# Sequential compactness of finite-dimensional spheres and finite sets (`found:compactness-sphere`)

Formalizes the foundational leaf `Catlin.Cited.compactnessSphere` (blueprint
`found:compactness-sphere`, Rudin *Principles of Mathematical Analysis*, Thm. 2.41 and Thm. 3.6)
from Mathlib (`isCompact_sphere`, `IsCompact.tendsto_subseq`, `Finite.exists_infinite_fiber`) via
`Catlin.Standard.Calculus.CompactnessSphere`, with zero `sorry` and zero custom axioms:
* **(a)** Every sequence in the unit sphere `Metric.sphere (0 : Cn m) 1` in `ℂ^m` (`Cn m`) has a
  convergent subsequence with limit in `Metric.sphere (0 : Cn m) 1`.
* **(b)** Every sequence in a finite set `S : Set α` (`S.Finite`) has a constant strictly
  increasing subsequence with value in `S`.

Also exports projection corollaries (`compactnessSphere_a`, `compactnessSphere_b`) and adapters
for general finite-dimensional real and complex normed spaces, spheres of arbitrary center/radius,
closed-subset and subspace intersections (including tail spheres in `Cn n` for
`Catlin.C87.W7b.prop72Class`), closed balls, bounded sequences, `EuclideanSpace ℝ (Fin m)`,
`Fin m → ℂ`, `Fin m → ℝ`, finite types `[Finite α]`, `Finset`s, and simultaneous subsequence
extraction.
-/

set_option autoImplicit false

open scoped Topology
open Catlin Catlin.Standard.Calculus.CompactnessSphere

namespace Catlin.Cited

/-- [found:compactness-sphere] Sequential compactness of finite-dimensional spheres and finite
sets (Rudin, *Principles of Mathematical Analysis*, Thm. 2.41 and Thm. 3.6):
(a) Every sequence in the unit sphere `S = Metric.sphere (0 : Cn m) 1 ⊂ ℂ^m` has a convergent
    subsequence with limit in `S`.
(b) Every sequence in a finite set `S : Set α` (`S.Finite`) has a constant strictly increasing
    subsequence with value in `S`. -/
theorem compactnessSphere :
    (∀ {m : ℕ} {θ : ℕ → Cn m},
      (∀ k : ℕ, θ k ∈ Metric.sphere (0 : Cn m) 1) →
      ∃ θ₀ ∈ Metric.sphere (0 : Cn m) 1, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀)) ∧
    (∀ {α : Type} {S : Set α}, S.Finite →
      ∀ {x : ℕ → α}, (∀ k : ℕ, x k ∈ S) →
        ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a) :=
  ⟨fun {_ _} hθ => tendsto_subseq_cn_unitSphere hθ,
   fun {_ _} hS {_} hx => exists_const_subseq_finiteSet hS hx⟩

/-! ### Direct projections and `Cn m` adapters -/

/-- Part (a) of `Catlin.Cited.compactnessSphere`: sequential compactness of the unit sphere
`Metric.sphere (0 : Cn m) 1` in `Cn m = ℂ^m`. -/
theorem compactnessSphere_a {m : ℕ} {θ : ℕ → Cn m}
    (hθ : ∀ k : ℕ, θ k ∈ Metric.sphere (0 : Cn m) 1) :
    ∃ θ₀ ∈ Metric.sphere (0 : Cn m) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  compactnessSphere.1 hθ

/-- Part (b) of `Catlin.Cited.compactnessSphere`: every sequence in a finite set `S : Set α`
(`α : Type`) has a constant strictly increasing subsequence. -/
theorem compactnessSphere_b {α : Type} {S : Set α} (hS : S.Finite)
    {x : ℕ → α} (hx : ∀ k : ℕ, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  compactnessSphere.2 hS hx

/-- Norm form of `compactnessSphere_a` on `Cn m = ℂ^m`: `∀ k, ‖θ k‖ = 1` yields a subsequence
converging to `θ₀` with `‖θ₀‖ = 1`. -/
theorem compactnessSphere_cn_norm {m : ℕ} {θ : ℕ → Cn m} (hθ : ∀ k : ℕ, ‖θ k‖ = 1) :
    ∃ (θ₀ : Cn m) (φ : ℕ → ℕ),
      ‖θ₀‖ = 1 ∧ StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  tendsto_subseq_cn_unitSphere_norm hθ

/-- Arbitrary-center, arbitrary-radius sphere sequential compactness on `Cn m = ℂ^m`. -/
theorem compactnessSphere_cn_sphere {m : ℕ} {x₀ : Cn m} {r : ℝ} {θ : ℕ → Cn m}
    (hθ : ∀ k : ℕ, θ k ∈ Metric.sphere x₀ r) :
    ∃ θ₀ ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  tendsto_subseq_sphere_complex hθ

/-- Tail unit sphere form on `Cn n` (matching `θ ∈ S^{2(n - v) - 1}` in `c87:aux:W7b-72-class`):
every sequence with `θ k j = 0` for `j < v` and `‖θ k‖ = 1` has a convergent subsequence with limit
`θ₀` satisfying the same vanishing and unit-norm conditions. -/
theorem compactnessSphere_cn_tail {n : ℕ} (v : ℕ) {θ : ℕ → Cn n}
    (hvan : ∀ k : ℕ, ∀ j : Fin n, j.val < v → θ k j = 0)
    (hnorm : ∀ k : ℕ, ‖θ k‖ = 1) :
    ∃ (θ₀ : Cn n) (φ : ℕ → ℕ),
      (∀ j : Fin n, j.val < v → θ₀ j = 0) ∧
      ‖θ₀‖ = 1 ∧
      StrictMono φ ∧
      Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  tendsto_subseq_cn_tailSphere v hvan hnorm

/-! ### General finite-dimensional normed-space adapters -/

/-- Compactness of any sphere `Metric.sphere x₀ r` in a finite-dimensional real normed space `E`. -/
theorem compactnessSphere_isCompact_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) (r : ℝ) : IsCompact (Metric.sphere x₀ r) :=
  isCompact_sphere_finDim x₀ r

/-- Compactness of any closed ball `Metric.closedBall x₀ r` in a finite-dimensional real normed
space `E`. -/
theorem compactnessSphere_isCompact_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) (r : ℝ) : IsCompact (Metric.closedBall x₀ r) :=
  isCompact_closedBall_finDim x₀ r

/-- Sequential compactness of any sphere `Metric.sphere x₀ r` in a finite-dimensional real normed
space `E`. -/
theorem compactnessSphere_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere hx

/-- Sequential compactness for a sequence frequently in `Metric.sphere x₀ r` in a
finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finDim_frequently {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∃ᶠ k in Filter.atTop, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_frequently hx

/-- Sequential compactness of the unit sphere `Metric.sphere (0 : E) 1` in a finite-dimensional
real normed space `E`. -/
theorem compactnessSphere_finDim_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ℕ → E} (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) 1) :
    ∃ a ∈ Metric.sphere (0 : E) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_unitSphere hx

/-- Norm-one sequential compactness (`‖x k‖ = 1`) in a finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finDim_unit_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_unitSphere_norm hx

/-- Radius-`r` norm sequential compactness (`‖x k‖ = r`) in a finite-dimensional real normed space
`E`. -/
theorem compactnessSphere_finDim_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = r) :
    ∃ a : E, ‖a‖ = r ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_norm hx

/-- Sequential compactness of `K ∩ Metric.sphere x₀ r` for a closed set `K` in a
finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finDim_sphere_inter_isClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsClosed K)
    {x₀ : E} {r : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, x k ∈ K ∩ Metric.sphere x₀ r) :
    ∃ a ∈ K ∩ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_inter_isClosed hK hx

/-- Sequential compactness of `S ∩ Metric.sphere x₀ r` for a linear subspace `S : Submodule ℝ E`
in a finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finDim_submodule_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hxS : ∀ k : ℕ, x k ∈ S) (hxsph : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a : E, a ∈ S ∧ a ∈ Metric.sphere x₀ r ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_submodule_sphere S hxS hxsph

/-- Sequential compactness of a closed ball `Metric.closedBall x₀ r` in a finite-dimensional real
normed space `E`. -/
theorem compactnessSphere_finDim_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.closedBall x₀ r) :
    ∃ a ∈ Metric.closedBall x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_closedBall hx

/-- Sequential compactness of bounded sets (`Bornology.IsBounded s`) in a finite-dimensional real
normed space `E`. -/
theorem compactnessSphere_finDim_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : Bornology.IsBounded s) {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ s) :
    ∃ a ∈ closure s, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_bounded hs hx

/-- Norm-bounded Bolzano–Weierstrass (`‖x k‖ ≤ R`) in a finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finDim_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ ≤ R) :
    ∃ a : E, ‖a‖ ≤ R ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_bounded_norm hx

/-- Sequential compactness of any sphere `Metric.sphere x₀ r` in a finite-dimensional complex
normed space `E`. -/
theorem compactnessSphere_complex_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_complex hx

/-- Sequential compactness of the unit sphere `Metric.sphere (0 : E) 1` in a finite-dimensional
complex normed space `E`. -/
theorem compactnessSphere_complex_finDim_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {x : ℕ → E} (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) 1) :
    ∃ a ∈ Metric.sphere (0 : E) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_unitSphere_complex hx

/-- Norm-one sequential compactness (`‖x k‖ = 1`) in a finite-dimensional complex normed space `E`. -/
theorem compactnessSphere_complex_finDim_unit_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_unitSphere_complex_norm hx

/-- Unit sphere sequential compactness on `EuclideanSpace ℝ (Fin m)`. -/
theorem compactnessSphere_euclideanReal {m : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_euclideanReal_unitSphere hx

/-- Unit sphere sequential compactness on `Fin m → ℂ` (`ℂ^m` with sup norm). -/
theorem compactnessSphere_piComplex {m : ℕ} {x : ℕ → (Fin m → ℂ)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : Fin m → ℂ) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : Fin m → ℂ) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_piComplex_unitSphere hx

/-- Unit sphere sequential compactness on `Fin m → ℝ` (`ℝ^m` with sup norm). -/
theorem compactnessSphere_piReal {m : ℕ} {x : ℕ → (Fin m → ℝ)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : Fin m → ℝ) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : Fin m → ℝ) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_piReal_unitSphere hx

/-! ### Finite-set and finite-type adapters (universe-polymorphic) -/

/-- Universe-polymorphic finite-set constant-subsequence theorem (`Set.Finite`). -/
theorem compactnessSphere_finiteSet {α : Type*} {S : Set α} (hS : S.Finite)
    {x : ℕ → α} (hx : ∀ k : ℕ, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_finiteSet hS hx

/-- Frequent membership in a finite set `S : Set α` yields a constant subsequence in `S`. -/
theorem compactnessSphere_finiteSet_frequently {α : Type*} {S : Set α} (hS : S.Finite)
    {x : ℕ → α} (hx : ∃ᶠ k in Filter.atTop, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_finiteSet_frequently hS hx

/-- `Finset` version of part (b): every sequence in `S : Finset α` has a constant subsequence. -/
theorem compactnessSphere_finset {α : Type*} (S : Finset α) {x : ℕ → α}
    (hx : ∀ k : ℕ, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_finset S hx

/-- Finite-type version of part (b): every sequence in `[Finite α]` has a constant subsequence. -/
theorem compactnessSphere_finite {α : Type*} [Finite α] (x : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_finite x

/-- Finite-range version of part (b): every sequence with `(Set.range x).Finite` has a constant
subsequence. -/
theorem compactnessSphere_finite_range {α : Type*} {x : ℕ → α} (hR : (Set.range x).Finite) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_of_finite_range hR

/-- Simultaneous extraction on a finite type `α` and the unit sphere in `Cn m`. -/
theorem compactnessSphere_finite_and_cn_unitSphere {α : Type*} [Finite α] {m : ℕ}
    (x : ℕ → α) {θ : ℕ → Cn m} (hθ : ∀ k : ℕ, θ k ∈ Metric.sphere (0 : Cn m) 1) :
    ∃ (a : α), ∃ θ₀ ∈ Metric.sphere (0 : Cn m) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k : ℕ, x (φ k) = a) ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  exists_subseq_finite_and_isCompact (isCompact_sphere (0 : Cn m) 1) x hθ

/-- Simultaneous extraction on a finite set `S : Set α` and a sphere `Metric.sphere x₀ r` in a
finite-dimensional real normed space `E`. -/
theorem compactnessSphere_finiteSet_and_sphere {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set α} (hS : S.Finite) {x₀ : E} {r : ℝ}
    {x : ℕ → α} (hx : ∀ k : ℕ, x k ∈ S) {y : ℕ → E} (hy : ∀ k : ℕ, y k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ S, ∃ b ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k : ℕ, x (φ k) = a) ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (𝓝 b) :=
  exists_subseq_finiteSet_and_isCompact hS (isCompact_sphere x₀ r) hx hy

end Catlin.Cited

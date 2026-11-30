import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.CompactnessSphere

Sequential compactness of spheres, closed balls, bounded sets, and closed subsets of spheres in
finite-dimensional real and complex normed spaces (including `Cn m = EuclideanSpace ℂ (Fin m)`,
`EuclideanSpace ℝ (Fin m)`, `Fin m → ℂ`, and `Fin m → ℝ`), together with constant-subsequence
extraction for sequences into finite types, finite sets (`Set.Finite`), and `Finset`s.

Supports the textbook leaf `found:compactness-sphere` (`Catlin.Cited.compactnessSphere` in
`Catlin/Cited/CompactnessSphere.lean`; Rudin, *Principles of Mathematical Analysis*, Thm. 2.41
and Thm. 3.6).
-/

set_option autoImplicit false

open scoped Topology

namespace Catlin.Standard.Calculus.CompactnessSphere

/-! ### 1. General compact-set and finite-dimensional real normed-space compactness -/

section GeneralCompact

/-- Sequential compactness of an arbitrary compact set `s` in a first-countable topological space. -/
theorem tendsto_subseq_of_isCompact {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) {x : ℕ → X} (hx : ∀ k : ℕ, x k ∈ s) :
    ∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  hs.tendsto_subseq hx

/-- Sequential compactness for a sequence frequently in a compact set `s`. -/
theorem tendsto_subseq_of_isCompact_frequently {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} (hs : IsCompact s) {x : ℕ → X}
    (hx : ∃ᶠ k in Filter.atTop, x k ∈ s) :
    ∃ a ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  hs.tendsto_subseq' hx

end GeneralCompact

section FiniteDimReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any sphere `Metric.sphere x₀ r` in a finite-dimensional real normed space is compact. -/
theorem isCompact_sphere_finDim (x₀ : E) (r : ℝ) : IsCompact (Metric.sphere x₀ r) :=
  isCompact_sphere x₀ r

/-- Any closed ball `Metric.closedBall x₀ r` in a finite-dimensional real normed space is compact. -/
theorem isCompact_closedBall_finDim (x₀ : E) (r : ℝ) : IsCompact (Metric.closedBall x₀ r) :=
  isCompact_closedBall x₀ r

/-- The intersection of a closed set `K` with a sphere `Metric.sphere x₀ r` in a
finite-dimensional real normed space is compact. -/
theorem isCompact_sphere_inter_isClosed {K : Set E} (hK : IsClosed K) (x₀ : E) (r : ℝ) :
    IsCompact (K ∩ Metric.sphere x₀ r) :=
  (isCompact_sphere x₀ r).inter_left hK

/-- Every sequence in a sphere `Metric.sphere x₀ r` of a finite-dimensional real normed space has a
convergent subsequence with limit in `Metric.sphere x₀ r`. -/
theorem tendsto_subseq_sphere {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  (isCompact_sphere x₀ r).tendsto_subseq hx

/-- Every sequence frequently in a sphere `Metric.sphere x₀ r` of a finite-dimensional real normed
space has a convergent subsequence with limit in `Metric.sphere x₀ r`. -/
theorem tendsto_subseq_sphere_frequently {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∃ᶠ k in Filter.atTop, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  (isCompact_sphere x₀ r).tendsto_subseq' hx

/-- Norm form for a sphere of radius `r`: every sequence in `E` with `‖x k‖ = r` has a convergent
subsequence with limit `a` satisfying `‖a‖ = r`. -/
theorem tendsto_subseq_sphere_norm {r : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = r) :
    ∃ a : E, ‖a‖ = r ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) := by
  have hx' : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) r := fun k => by
    simpa [mem_sphere_zero_iff_norm] using hx k
  obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_sphere hx'
  exact ⟨a, by simpa [mem_sphere_zero_iff_norm] using ha, φ, hφ, hlim⟩

/-- Unit sphere `Metric.sphere (0 : E) 1` sequential compactness in a finite-dimensional real normed
space `E`. -/
theorem tendsto_subseq_unitSphere {x : ℕ → E} (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) 1) :
    ∃ a ∈ Metric.sphere (0 : E) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere hx

/-- Unit sphere norm form (`‖x k‖ = 1`) in a finite-dimensional real normed space `E`. -/
theorem tendsto_subseq_unitSphere_norm {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_norm hx

/-- Sequential compactness of `K ∩ Metric.sphere x₀ r` for a closed set `K` in a
finite-dimensional real normed space `E`. -/
theorem tendsto_subseq_sphere_inter_isClosed {K : Set E} (hK : IsClosed K)
    {x₀ : E} {r : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, x k ∈ K ∩ Metric.sphere x₀ r) :
    ∃ a ∈ K ∩ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  (isCompact_sphere_inter_isClosed hK x₀ r).tendsto_subseq hx

/-- Sequential compactness of the intersection of a real linear subspace `S : Submodule ℝ E` with
a sphere `Metric.sphere x₀ r` (automatically closed since `E` is finite-dimensional). -/
theorem tendsto_subseq_submodule_sphere (S : Submodule ℝ E) {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hxS : ∀ k : ℕ, x k ∈ S) (hxsph : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a : E, a ∈ S ∧ a ∈ Metric.sphere x₀ r ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) := by
  obtain ⟨a, ⟨haS, hasph⟩, φ, hφ, hlim⟩ :=
    tendsto_subseq_sphere_inter_isClosed S.closed_of_finiteDimensional (fun k => ⟨hxS k, hxsph k⟩)
  exact ⟨a, haS, hasph, φ, hφ, hlim⟩

/-- Every sequence in a closed ball `Metric.closedBall x₀ r` of a finite-dimensional real normed
space has a convergent subsequence with limit in `Metric.closedBall x₀ r`. -/
theorem tendsto_subseq_closedBall {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.closedBall x₀ r) :
    ∃ a ∈ Metric.closedBall x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  (isCompact_closedBall x₀ r).tendsto_subseq hx

/-- Every bounded sequence (`Bornology.IsBounded s`, `∀ k, x k ∈ s`) in a finite-dimensional real
normed space has a convergent subsequence with limit in `closure s`. -/
theorem tendsto_subseq_bounded {s : Set E} (hs : Bornology.IsBounded s) {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ s) :
    ∃ a ∈ closure s, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_of_bounded hs hx

/-- Norm-bounded Bolzano–Weierstrass in a finite-dimensional real normed space: every sequence with
`‖x k‖ ≤ R` has a convergent subsequence with limit `a` satisfying `‖a‖ ≤ R`. -/
theorem tendsto_subseq_bounded_norm {R : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ ≤ R) :
    ∃ a : E, ‖a‖ ≤ R ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) := by
  have hx' : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : E) R := fun k => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx k
  obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_closedBall hx'
  exact ⟨a, by simpa [Metric.mem_closedBall, dist_zero_right] using ha, φ, hφ, hlim⟩

end FiniteDimReal

/-! ### 2. Complex finite-dimensional normed spaces and concrete Euclidean spaces -/

section FiniteDimComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Every sphere `Metric.sphere x₀ r` in a finite-dimensional complex normed space is compact. -/
theorem isCompact_sphere_complex_finDim (x₀ : E) (r : ℝ) : IsCompact (Metric.sphere x₀ r) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  exact isCompact_sphere x₀ r

/-- Every closed ball `Metric.closedBall x₀ r` in a finite-dimensional complex normed space is
compact. -/
theorem isCompact_closedBall_complex_finDim (x₀ : E) (r : ℝ) :
    IsCompact (Metric.closedBall x₀ r) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  exact isCompact_closedBall x₀ r

/-- Sequential compactness of `Metric.sphere x₀ r` in any finite-dimensional complex normed space. -/
theorem tendsto_subseq_sphere_complex {x₀ : E} {r : ℝ} {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere x₀ r) :
    ∃ a ∈ Metric.sphere x₀ r, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  (isCompact_sphere_complex_finDim x₀ r).tendsto_subseq hx

/-- Sequential compactness of the unit sphere `Metric.sphere (0 : E) 1` in any finite-dimensional
complex normed space. -/
theorem tendsto_subseq_unitSphere_complex {x : ℕ → E}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) 1) :
    ∃ a ∈ Metric.sphere (0 : E) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) :=
  tendsto_subseq_sphere_complex hx

/-- Sequential compactness of the unit sphere in norm form (`‖x k‖ = 1`) in any finite-dimensional
complex normed space. -/
theorem tendsto_subseq_unitSphere_complex_norm {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) := by
  have hx' : ∀ k : ℕ, x k ∈ Metric.sphere (0 : E) 1 := fun k => by
    simpa [mem_sphere_zero_iff_norm] using hx k
  obtain ⟨a, ha, φ, hφ, hlim⟩ := tendsto_subseq_unitSphere_complex hx'
  exact ⟨a, by simpa [mem_sphere_zero_iff_norm] using ha, φ, hφ, hlim⟩

/-- Norm-bounded Bolzano–Weierstrass in any finite-dimensional complex normed space. -/
theorem tendsto_subseq_bounded_norm_complex {R : ℝ} {x : ℕ → E} (hx : ∀ k : ℕ, ‖x k‖ ≤ R) :
    ∃ a : E, ‖a‖ ≤ R ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 a) := by
  have hx' : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : E) R := fun k => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx k
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_closedBall_complex_finDim (0 : E) R).tendsto_subseq hx'
  exact ⟨a, by simpa [Metric.mem_closedBall, dist_zero_right] using ha, φ, hφ, hlim⟩

end FiniteDimComplex

section ConcreteSpaces

/-- Sequential compactness of the unit sphere `Metric.sphere (0 : Cn m) 1` in `Cn m = ℂ^m`
(`EuclideanSpace ℂ (Fin m)`). -/
theorem tendsto_subseq_cn_unitSphere {m : ℕ} {θ : ℕ → Cn m}
    (hθ : ∀ k : ℕ, θ k ∈ Metric.sphere (0 : Cn m) 1) :
    ∃ θ₀ ∈ Metric.sphere (0 : Cn m) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) :=
  tendsto_subseq_unitSphere_complex hθ

/-- Sequential compactness of the unit sphere `{θ : Cn m | ‖θ‖ = 1}` in `Cn m = ℂ^m`. -/
theorem tendsto_subseq_cn_unitSphere_norm {m : ℕ} {θ : ℕ → Cn m}
    (hθ : ∀ k : ℕ, ‖θ k‖ = 1) :
    ∃ (θ₀ : Cn m) (φ : ℕ → ℕ),
      ‖θ₀‖ = 1 ∧ StrictMono φ ∧ Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) := by
  obtain ⟨θ₀, hθ₀, φ, hφ, hlim⟩ := tendsto_subseq_unitSphere_complex_norm hθ
  exact ⟨θ₀, φ, hθ₀, hφ, hlim⟩

/-- Sequential compactness of the tail unit sphere
`{θ : Cn n | (∀ j : Fin n, j.val < v → θ j = 0) ∧ ‖θ‖ = 1}` in `Cn n`
(tail directions `θ ∈ S^{2(n - v) - 1}` in `c87:aux:W7b-72-class`). -/
theorem tendsto_subseq_cn_tailSphere {n : ℕ} (v : ℕ) {θ : ℕ → Cn n}
    (hvan : ∀ k : ℕ, ∀ j : Fin n, j.val < v → θ k j = 0)
    (hnorm : ∀ k : ℕ, ‖θ k‖ = 1) :
    ∃ (θ₀ : Cn n) (φ : ℕ → ℕ),
      (∀ j : Fin n, j.val < v → θ₀ j = 0) ∧
      ‖θ₀‖ = 1 ∧
      StrictMono φ ∧
      Filter.Tendsto (θ ∘ φ) Filter.atTop (𝓝 θ₀) := by
  let K : Set (Cn n) := {z : Cn n | ∀ j : Fin n, j.val < v → z j = 0}
  have hK_eq : K = ⋂ j : {j : Fin n // j.val < v}, {z : Cn n | z j.1 = 0} := by
    ext z
    simp [K]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    refine isClosed_iInter fun j => ?_
    exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j.1) continuous_const
  have hx_mem : ∀ k : ℕ, θ k ∈ K ∩ Metric.sphere (0 : Cn n) 1 := fun k =>
    ⟨hvan k, by simpa [mem_sphere_zero_iff_norm] using hnorm k⟩
  obtain ⟨θ₀, ⟨hθ₀_K, hθ₀_sph⟩, φ, hφ, hlim⟩ :=
    tendsto_subseq_sphere_inter_isClosed hK_closed hx_mem
  exact ⟨θ₀, φ, hθ₀_K, by simpa [mem_sphere_zero_iff_norm] using hθ₀_sph, hφ, hlim⟩

/-- Sequential compactness of the unit sphere in `EuclideanSpace ℝ (Fin m)`. -/
theorem tendsto_subseq_euclideanReal_unitSphere {m : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_unitSphere hx

/-- Sequential compactness of the unit sphere in `Fin m → ℂ` (supremum norm). -/
theorem tendsto_subseq_piComplex_unitSphere {m : ℕ} {x : ℕ → (Fin m → ℂ)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : Fin m → ℂ) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : Fin m → ℂ) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_unitSphere_complex hx

/-- Sequential compactness of the unit sphere in `Fin m → ℝ` (supremum norm). -/
theorem tendsto_subseq_piReal_unitSphere {m : ℕ} {x : ℕ → (Fin m → ℝ)}
    (hx : ∀ k : ℕ, x k ∈ Metric.sphere (0 : Fin m → ℝ) 1) :
    ∃ x₀ ∈ Metric.sphere (0 : Fin m → ℝ) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 x₀) :=
  tendsto_subseq_unitSphere hx

end ConcreteSpaces

/-! ### 3. Constant subsequences in finite types and finite sets (pigeonhole) -/

section FiniteSubseq

/-- Every sequence in a finite type `α` (`Finite α`) admits a constant strictly increasing
subsequence, via `Finite.exists_infinite_fiber`. -/
theorem exists_const_subseq_finite {α : Type*} [Finite α] (x : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber x
  have hinf : (x ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  refine ⟨y, Nat.nth (fun n => x n = y), Nat.nth_strictMono hinf, fun k => ?_⟩
  exact Nat.nth_mem_of_infinite hinf k

/-- Every sequence taking values in a finite set `S : Set α` (`S.Finite`) admits a constant
strictly increasing subsequence with value in `S`. -/
theorem exists_const_subseq_finiteSet {α : Type*} {S : Set α} (hS : S.Finite)
    {x : ℕ → α} (hx : ∀ k : ℕ, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  have : Finite S := hS.to_subtype
  let y : ℕ → S := fun k => ⟨x k, hx k⟩
  obtain ⟨a, φ, hφ, hconst⟩ := exists_const_subseq_finite y
  refine ⟨a.1, a.2, φ, hφ, fun k => ?_⟩
  exact congrArg Subtype.val (hconst k)

/-- Every sequence frequently taking values in a finite set `S : Set α` (`S.Finite`) admits a
constant strictly increasing subsequence with value in `S`. -/
theorem exists_const_subseq_finiteSet_frequently {α : Type*} {S : Set α} (hS : S.Finite)
    {x : ℕ → α} (hx : ∃ᶠ k in Filter.atTop, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  obtain ⟨ψ, hψ, hmem⟩ := Filter.extraction_of_frequently_atTop hx
  obtain ⟨a, haS, φ, hφ, hconst⟩ := exists_const_subseq_finiteSet hS hmem
  exact ⟨a, haS, ψ ∘ φ, hψ.comp hφ, fun k => hconst k⟩

/-- Every sequence taking values in a `Finset α` admits a constant strictly increasing subsequence
with value in `S`. -/
theorem exists_const_subseq_finset {α : Type*} (S : Finset α) {x : ℕ → α}
    (hx : ∀ k : ℕ, x k ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a :=
  exists_const_subseq_finiteSet S.finite_toSet hx

/-- Every sequence with finite range (`(Set.range x).Finite`) admits a constant strictly
increasing subsequence. -/
theorem exists_const_subseq_of_finite_range {α : Type*} {x : ℕ → α}
    (hR : (Set.range x).Finite) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, x (φ k) = a := by
  obtain ⟨a, _, φ, hφ, hconst⟩ := exists_const_subseq_finiteSet hR (fun k => Set.mem_range_self k)
  exact ⟨a, φ, hφ, hconst⟩

/-- Simultaneous subsequence extraction: given a sequence `x` in a finite set `S` and a sequence
`y` in a compact set `K` of a first-countable space `X`, there is a common strictly increasing
subsequence on which `x` is constant (in `S`) and `y` converges (in `K`). -/
theorem exists_subseq_finiteSet_and_isCompact {α X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : Set α} (hS : S.Finite) {K : Set X} (hK : IsCompact K)
    {x : ℕ → α} (hx : ∀ k : ℕ, x k ∈ S) {y : ℕ → X} (hy : ∀ k : ℕ, y k ∈ K) :
    ∃ a ∈ S, ∃ b ∈ K, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k : ℕ, x (φ k) = a) ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (𝓝 b) := by
  obtain ⟨a, haS, φ₁, hφ₁, hxconst⟩ := exists_const_subseq_finiteSet hS hx
  obtain ⟨b, hbK, φ₂, hφ₂, hylim⟩ := hK.tendsto_subseq (fun k => hy (φ₁ k))
  refine ⟨a, haS, b, hbK, φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun k => hxconst (φ₂ k), hylim⟩

/-- Simultaneous subsequence extraction for a finite type `α` and a compact set `K` in a
first-countable space `X`. -/
theorem exists_subseq_finite_and_isCompact {α X : Type*} [Finite α] [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K)
    (x : ℕ → α) {y : ℕ → X} (hy : ∀ k : ℕ, y k ∈ K) :
    ∃ a : α, ∃ b ∈ K, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k : ℕ, x (φ k) = a) ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (𝓝 b) := by
  obtain ⟨a, _, b, hbK, φ, hφ, hxconst, hylim⟩ :=
    exists_subseq_finiteSet_and_isCompact Set.finite_univ hK (fun k => Set.mem_univ (x k)) hy
  exact ⟨a, b, hbK, φ, hφ, hxconst, hylim⟩

end FiniteSubseq

end Catlin.Standard.Calculus.CompactnessSphere

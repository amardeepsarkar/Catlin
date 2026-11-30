import Mathlib
import CConvexGromov.Foundations.Basic

/-!
# Catlin.Core.Basic

The ambient space, points and coordinates, smoothness on explicit open sets, multi-indices and the
weight of a pair of multi-indices.

* `Cn n` is `ℂⁿ = EuclideanSpace ℂ (Fin n)`, the space of the CConvexGromov project. Its real structure
  (for `fderiv ℝ`, `ContDiffOn ℝ`, `volume`) is the one Mathlib derives from the complex one.
* The `j`-th coordinate of `z : Cn n` is `z j`; the point with coordinates `c : Fin n → ℂ` is `Cn.mk c`;
  the `j`-th basis vector is `Cn.e j`.
* "`f` is smooth on the open set `U`" is `ContDiffOn ℝ ∞ f U` together with `IsOpen U`. Functions are
  total (`Cn n → ℂ`); their values outside `U` are junk that no statement reads.
* "`f` is smooth near `x`" is `SmoothNear f x`. It is *not* `ContDiffAt ℝ ∞ f x`, which is weaker.
* A real function used where a complex one is expected is `cplx r = fun z => (r z : ℂ)`.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Catlin

/-- The ambient space of the project: complex Euclidean space, as in CConvexGromov. -/
abbrev Cn (n : ℕ) := CConvexGromov.Cn n

variable {n : ℕ}

/-- The point of `ℂⁿ` with coordinates `c`. -/
abbrev Cn.mk (c : Fin n → ℂ) : Cn n := WithLp.toLp 2 c

/-- The `j`-th vector of the standard basis of `ℂⁿ`. -/
noncomputable abbrev Cn.e (j : Fin n) : Cn n := EuclideanSpace.single j (1 : ℂ)

@[simp] theorem Cn.mk_apply (c : Fin n → ℂ) (j : Fin n) : (Cn.mk c) j = c j := rfl

theorem Cn.ext {z w : Cn n} (h : ∀ j, z j = w j) : z = w := by
  apply (WithLp.equiv 2 (Fin n → ℂ)).injective
  funext j
  exact h j

theorem Cn.e_apply (j k : Fin n) : (Cn.e j : Cn n) k = if k = j then 1 else 0 := by
  simp [Cn.e]

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is smooth (real `C^∞`) on some open neighbourhood of `x`: the blueprint's "a smooth function
defined near `x`". This is stronger than `ContDiffAt ℝ ∞ f x`, which only gives, for every finite `m`,
a neighbourhood (depending on `m`) on which `f` is `C^m`. -/
def SmoothNear (f : E → F) (x : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U

theorem SmoothNear.of_contDiffOn {f : E → F} {U : Set E} {x : E} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (hx : x ∈ U) : SmoothNear f x :=
  ⟨U, hU, hx, hf⟩

theorem SmoothNear.of_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) : SmoothNear f x :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, hf.contDiffOn⟩

theorem SmoothNear.contDiffAt {f : E → F} {x : E} (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hx, hf⟩ := h
  exact hf.contDiffAt (hU.mem_nhds hx)

/-- Shrinking: smoothness near `x` is witnessed inside any given neighbourhood of `x`. -/
theorem SmoothNear.exists_subset {f : E → F} {x : E} (h : SmoothNear f x) {V : Set E}
    (hV : IsOpen V) (hx : x ∈ V) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContDiffOn ℝ ∞ f U := by
  obtain ⟨U, hU, hxU, hf⟩ := h
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hx⟩, Set.inter_subset_right, hf.mono Set.inter_subset_left⟩

end Smooth

/-- A real function regarded as a complex-valued one. Every operator of Core (`dz`, `dzbar`, `wirt`,
`dAt`, `leviAt`, the action of a vector field) takes complex-valued functions; a real `r` is passed as
`cplx r`. This is reducible: `cplx r` and `fun z => (r z : ℂ)` are interchangeable. -/
abbrev cplx {α : Type*} (r : α → ℝ) : α → ℂ := fun x => (r x : ℂ)

theorem cplx_apply {α : Type*} (r : α → ℝ) (x : α) : cplx r x = (r x : ℂ) := rfl

theorem _root_.ContDiffOn.cplx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    {U : Set E} {k : WithTop ℕ∞} (h : ContDiffOn ℝ k r U) : ContDiffOn ℝ k (cplx r) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn h

/-! ### Multi-indices

A multi-index on the index set `ι` is a function `ι → ℕ` (for `ℂⁿ`: `Fin n → ℕ`). -/

section MultiIndex

variable {ι : Type*} [Fintype ι]

/-- `|α| = ∑ᵢ αᵢ`. -/
def midxAbs (α : ι → ℕ) : ℕ := ∑ i, α i

/-- `α! = ∏ᵢ αᵢ!`. -/
def midxFact (α : ι → ℕ) : ℕ := ∏ i, (α i).factorial

/-- The weight `∑ᵢ (αᵢ + βᵢ) μᵢ` of the pair `(α, β)`, i.e. of the monomial `z^α z̄^β`, for the tuple
`μ` of *reciprocal* weights: `μᵢ = 1/λᵢ` (and `μᵢ = 0` when `λᵢ = ∞`). Catlin 1984 (1.2), blueprint
`c84:def:weight` (3). -/
def wt (μ : ι → ℝ) (α β : ι → ℕ) : ℝ := ∑ i, ((α i : ℝ) + (β i : ℝ)) * μ i

@[simp] theorem midxAbs_zero : midxAbs (0 : ι → ℕ) = 0 := by simp [midxAbs]

@[simp] theorem midxFact_zero : midxFact (0 : ι → ℕ) = 1 := by simp [midxFact]

theorem midxFact_pos (α : ι → ℕ) : 0 < midxFact α :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (α i)

@[simp] theorem wt_zero (μ : ι → ℝ) : wt μ 0 0 = 0 := by simp [wt]

theorem wt_comm (μ : ι → ℝ) (α β : ι → ℕ) : wt μ α β = wt μ β α := by
  simp [wt, add_comm]

theorem wt_add (μ : ι → ℝ) (α β α' β' : ι → ℕ) :
    wt μ (α + α') (β + β') = wt μ α β + wt μ α' β' := by
  simp only [wt, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wt_nonneg {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (α β : ι → ℕ) : 0 ≤ wt μ α β :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hμ i)

end MultiIndex

end Catlin

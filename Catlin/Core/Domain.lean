import Mathlib
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Standard.Mkh.Twist
import Catlin.Core.VectorField

/-!
# Catlin.Core.Domain

Defining functions, the complex tangent space and the Levi condition (blueprint
`c84:aux:W1-def-levi`, `c87:conv:W5-setting` (2), `c87:def:W5-pseudoconvex`, `c87:conv:W6-setting`,
`found:levi-pseudoconvex-domain`).

* `IsLocalDefining U r`: `U` is open, `r` is real, smooth on `U`, and `dr ≠ 0` on `U` (the standing
  hypothesis of Catlin 1984; no domain is mentioned).
* `IsDefiningOn Ω U r`: moreover `Ω ∩ U = {z ∈ U : r z < 0}` (a local defining function of `Ω` on `U`).
* `IsDefiningFunction Ω r`: CConvexGromov's global defining function (`r` smooth on `ℂⁿ`,
  `Ω = {r < 0}`, `bΩ = {r = 0}`, `dr ≠ 0` on `bΩ`), the setting of Catlin 1987.
* `holTangent r z = T^{1,0}_z = {ξ : ∂r(z)(ξ) = 0}`, a complex subspace of `ℂⁿ`.
* `LeviPscAt r z`: the Levi condition `∂∂̄r(z)(ξ, ξ̄) ≥ 0` for all `ξ ∈ T^{1,0}_z`.
  `LeviPscOn r U`: the Levi condition at every `z ∈ U` with `r z = 0` ("`bΩ` is pseudoconvex in `U`").
* `IsLeviPseudoconvex Ω`: the Levi condition at every boundary point for every `C²` local defining
  function; `IsPseudoconvex Ω` is CConvexGromov's exhaustion notion. The leaf
  `found:levi-pseudoconvex-domain` relates the two for domains with `C²` boundary.

Junk values: `holTangent r z` and `LeviPscAt r z` are defined for every `r` and `z`; where `r` is not
differentiable `∂r(z) = 0` and `T^{1,0}_z` is all of `ℂⁿ`. For `n = 0` every condition is vacuous or
trivially true.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Catlin

variable {n : ℕ}

/-- `U` is open, `r` is smooth on `U` and `dr ≠ 0` at every point of `U`. -/
structure IsLocalDefining (U : Set (Cn n)) (r : Cn n → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ r U
  dr_ne : ∀ z ∈ U, fderiv ℝ r z ≠ 0

/-- `r` is a local defining function of `Ω` on the open set `U`: smooth on `U`, `dr ≠ 0` on `U`, and
`Ω ∩ U = {z ∈ U : r z < 0}`. -/
structure IsDefiningOn (Ω U : Set (Cn n)) (r : Cn n → ℝ) : Prop extends IsLocalDefining U r where
  mem_iff : ∀ z ∈ U, z ∈ Ω ↔ r z < 0

/-- A global defining function of `Ω` (Catlin 1987, the setting `c87:conv:W5-setting` (2)): `r` is
smooth on `ℂⁿ`, `Ω = {r < 0}`, `bΩ = {r = 0}` and `dr ≠ 0` on `bΩ`. This is CConvexGromov's notion. -/
abbrev IsDefiningFunction (Ω : Set (Cn n)) (r : Cn n → ℝ) : Prop :=
  CConvexGromov.Standard.Mkh.IsDefiningFunction Ω r

/-- Pseudoconvexity in the exhaustion sense (a continuous plurisubharmonic exhaustion function
exists): CConvexGromov's notion. -/
abbrev IsPseudoconvex (Ω : Set (Cn n)) : Prop := CConvexGromov.IsPseudoconvex Ω

/-- The complex tangent space `T^{1,0}_z = {ξ ∈ ℂⁿ : ∑_j (∂r/∂z_j)(z) ξ_j = 0}` of the level set of `r`
through `z`. -/
noncomputable def holTangent (r : Cn n → ℝ) (z : Cn n) : Submodule ℂ (Cn n) where
  carrier := {ξ | dAt (cplx r) z ξ = 0}
  add_mem' := by
    intro ξ η hξ hη
    simp only [Set.mem_ofPred_eq, dAt_def] at hξ hη ⊢
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hξ, hη, add_zero]
  zero_mem' := by simp [dAt_def]
  smul_mem' := by
    intro c ξ hξ
    simp only [Set.mem_ofPred_eq, dAt_def] at hξ ⊢
    have : ∀ k, dz k (cplx r) z * (c • ξ) k = c * (dz k (cplx r) z * ξ k) := by
      intro k
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [this, ← Finset.mul_sum, hξ, mul_zero]

theorem mem_holTangent (r : Cn n → ℝ) (z ξ : Cn n) :
    ξ ∈ holTangent r z ↔ dAt (cplx r) z ξ = 0 := Iff.rfl

/-- The Levi condition for `r` at `z`: `∑ r_{jk̄}(z) ξ_j conj(ξ_k) ≥ 0` for all `ξ ∈ T^{1,0}_z`. -/
def LeviPscAt (r : Cn n → ℝ) (z : Cn n) : Prop :=
  ∀ ξ ∈ holTangent r z, 0 ≤ (leviAt (cplx r) z ξ ξ).re

/-- The Levi condition at every point of `U` on the zero set of `r`: "`bΩ` is pseudoconvex in `U`"
(`c87:def:W5-pseudoconvex`, `c87:conv:W6-setting`, `c84:aux:W1-def-levi` (2)). -/
def LeviPscOn (r : Cn n → ℝ) (U : Set (Cn n)) : Prop :=
  ∀ z ∈ U, r z = 0 → LeviPscAt r z

/-- Levi pseudoconvexity of a domain: at every boundary point `p`, every `C²` local defining function
at `p` satisfies the Levi condition at `p` (`found:levi-pseudoconvex-domain`). -/
def IsLeviPseudoconvex (Ω : Set (Cn n)) : Prop :=
  ∀ p ∈ frontier Ω, ∀ ρ : Cn n → ℝ, CConvexGromov.IsLocalDefiningFunction 2 Ω p ρ → LeviPscAt ρ p

theorem LeviPscOn.mono {r : Cn n → ℝ} {U V : Set (Cn n)} (h : LeviPscOn r U) (hVU : V ⊆ U) :
    LeviPscOn r V := fun z hz hr => h z (hVU hz) hr

theorem leviPscAt_iff_leviFormVec (r : Cn n → ℝ) (z : Cn n) :
    LeviPscAt r z ↔
      ∀ ξ : Cn n, CConvexGromov.dFormReal r z ξ = 0 → 0 ≤ CConvexGromov.leviFormVec r z ξ := by
  simp only [LeviPscAt, mem_holTangent, dAt_cplx_eq_dFormReal, leviAt_cplx_re_eq_leviFormVec]

theorem IsLocalDefining.mono {U V : Set (Cn n)} {r : Cn n → ℝ} (h : IsLocalDefining U r)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsLocalDefining V r :=
  ⟨hV, h.smooth.mono hVU, fun z hz => h.dr_ne z (hVU hz)⟩

theorem IsDefiningOn.mono {Ω U V : Set (Cn n)} {r : Cn n → ℝ} (h : IsDefiningOn Ω U r)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsDefiningOn Ω V r :=
  { h.toIsLocalDefining.mono hV hVU with mem_iff := fun z hz => h.mem_iff z (hVU hz) }

/-- A global defining function is a local defining function on a neighbourhood of the boundary. -/
theorem IsDefiningFunction.exists_isDefiningOn {Ω : Set (Cn n)} {r : Cn n → ℝ}
    (h : IsDefiningFunction Ω r) : ∃ U : Set (Cn n), frontier Ω ⊆ U ∧ IsDefiningOn Ω U r := by
  refine ⟨{z | fderiv ℝ r z ≠ 0}, fun z hz => h.fderiv_ne z hz, ?_⟩
  have hc : Continuous fun z => fderiv ℝ r z := h.smooth.continuous_fderiv (by simp)
  exact
    { isOpen := isOpen_ne_fun hc continuous_const
      smooth := h.smooth.contDiffOn
      dr_ne := fun z hz => hz
      mem_iff := fun z _ => h.mem_iff z }

end Catlin

import Catlin.Standard.Psh.LeviPseudoconvexDomain

/-!
# Catlin.Cited.LeviPseudoconvexDomain

Foundational result `found:levi-pseudoconvex-domain` (Chapter W6 Foundations):
* **(a) Independence of defining function:** For any two `C²` local defining functions `ρ₁, ρ₂` of
  an open set `Ω ⊆ ℂⁿ` at `p ∈ frontier Ω`, `dρ₂(p) = c · dρ₁(p)` for some `c > 0`, their
  holomorphic tangent spaces coincide (`holTangent ρ₂ p = holTangent ρ₁ p`), their Levi forms
  satisfy `leviFormVec ρ₂ p v = c · leviFormVec ρ₁ p v` on `holTangent ρ₁ p`, and Levi
  pseudoconvexity at `p` (`LeviPscAt`) is invariant.
* **(b) Equivalence of pseudoconvexity notions:** For a bounded open set `Ω ⊆ ℂⁿ` with `C²`
  boundary (`HasCkBoundary 2 Ω`), pseudoconvexity via continuous plurisubharmonic exhaustions
  (`IsPseudoconvex Ω`) holds iff `Ω` is Levi pseudoconvex (`IsLeviPseudoconvex Ω`), and for any
  bounded open set `Ω ⊆ ℂⁿ`, `IsPseudoconvex Ω` holds iff `z ↦ -log (bdist Ω z)` is continuous
  plurisubharmonic on `Ω`.

Proved completely without `sorry` or custom axioms via `Catlin.Standard.Psh.LeviPseudoconvexDomain`,
together with companion projections and adapters for `c83:aux:W9-setting`, `c87:thm:3.3`,
`c87:aux:W8-permute`, and `c87:thm:1.1`.
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.Standard.Psh CConvexGromov

namespace Catlin.Cited

/-- [found:levi-pseudoconvex-domain] Equivalence of pseudoconvexity and Levi pseudoconvexity for
bounded open sets with `C²` boundary (Hörmander, *An Introduction to Complex Analysis in Several
Variables*, 3rd ed., Theorems 2.6.7 and 2.6.12; Krantz, *Function Theory of Several Complex
Variables*, 2nd ed., §3.3):
1. **(Defining-function invariance)** If `Ω ⊆ ℂⁿ` is open, `p ∈ frontier Ω`, and `ρ₁, ρ₂` are
   `C²` local defining functions of `Ω` at `p`, then there exists `c > 0` with
   `fderiv ℝ ρ₂ p = c • fderiv ℝ ρ₁ p`, `holTangent ρ₂ p = holTangent ρ₁ p`,
   `leviFormVec ρ₂ p v = c * leviFormVec ρ₁ p v` on `holTangent ρ₁ p`, and hence
   `LeviPscAt ρ₁ p ↔ LeviPscAt ρ₂ p`.
2. **(Pseudoconvexity ↔ Levi pseudoconvexity)** If `Ω ⊆ ℂⁿ` is open, bounded, and has `C²`
   boundary (`HasCkBoundary 2 Ω`), then `IsPseudoconvex Ω ↔ IsLeviPseudoconvex Ω`.
3. **(`-log ∘ bdist` characterization)** If `Ω ⊆ ℂⁿ` is open and bounded, then
   `IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsPseudoconvex Ω`. -/
theorem leviPseudoconvexDomain :
    (∀ ⦃n : ℕ⦄ ⦃Ω : Set (Cn n)⦄, IsOpen Ω → ∀ ⦃p : Cn n⦄, p ∈ frontier Ω →
      ∀ ⦃ρ₁ ρ₂ : Cn n → ℝ⦄,
        IsLocalDefiningFunction 2 Ω p ρ₁ → IsLocalDefiningFunction 2 Ω p ρ₂ →
        (∃ c : ℝ, 0 < c ∧
          fderiv ℝ ρ₂ p = c • fderiv ℝ ρ₁ p ∧
          holTangent ρ₂ p = holTangent ρ₁ p ∧
          ∀ v ∈ holTangent ρ₁ p, leviFormVec ρ₂ p v = c * leviFormVec ρ₁ p v) ∧
        (LeviPscAt ρ₁ p ↔ LeviPscAt ρ₂ p)) ∧
    (∀ ⦃n : ℕ⦄ ⦃Ω : Set (Cn n)⦄, IsOpen Ω → Bornology.IsBounded Ω → HasCkBoundary 2 Ω →
      (IsPseudoconvex Ω ↔ IsLeviPseudoconvex Ω)) ∧
    (∀ ⦃n : ℕ⦄ ⦃Ω : Set (Cn n)⦄, IsOpen Ω → Bornology.IsBounded Ω →
      (IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsPseudoconvex Ω)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ hΩ _ hp _ _ h₁ h₂
    exact ⟨leviFormVec_eq_pos_smul_of_localDefining hΩ hp h₁ h₂,
      localDefining_leviPscAt_iff_of_isLocalDefining hΩ hp h₁ h₂⟩
  · intro _ _ hΩ hb hCk
    exact isPseudoconvex_iff_isLeviPseudoconvex hΩ hb hCk
  · intro _ _ hΩ hb
    exact negLogBdist_isContinuousPSH_iff_isPseudoconvex hΩ hb

/-! ## Ergonomic Projections & Downstream Caller Adapters -/

/-- Second-order positive proportionality of two `C²` local defining functions at `p ∈ frontier Ω`. -/
theorem leviPseudoconvexDomain_leviFormVec_eq_pos_smul {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) {ρ₁ ρ₂ : Cn n → ℝ}
    (h₁ : IsLocalDefiningFunction 2 Ω p ρ₁) (h₂ : IsLocalDefiningFunction 2 Ω p ρ₂) :
    ∃ c : ℝ, 0 < c ∧
      fderiv ℝ ρ₂ p = c • fderiv ℝ ρ₁ p ∧
      holTangent ρ₂ p = holTangent ρ₁ p ∧
      ∀ v ∈ holTangent ρ₁ p, leviFormVec ρ₂ p v = c * leviFormVec ρ₁ p v :=
  (leviPseudoconvexDomain.1 hΩ hp h₁ h₂).1

/-- Pointwise invariance of `LeviPscAt` across `C²` local defining functions at `p ∈ frontier Ω`. -/
theorem leviPseudoconvexDomain_localDefining_iff {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) {ρ₁ ρ₂ : Cn n → ℝ}
    (h₁ : IsLocalDefiningFunction 2 Ω p ρ₁) (h₂ : IsLocalDefiningFunction 2 Ω p ρ₂) :
    LeviPscAt ρ₁ p ↔ LeviPscAt ρ₂ p :=
  (leviPseudoconvexDomain.1 hΩ hp h₁ h₂).2

/-- Existential vs. universal local-defining-function Levi pseudoconvexity at `p ∈ frontier Ω`
under `HasCkBoundary 2 Ω`. -/
theorem leviPseudoconvexDomain_localDefining_exists_iff_forall {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hCk : HasCkBoundary 2 Ω) {p : Cn n} (hp : p ∈ frontier Ω) :
    (∃ ρ : Cn n → ℝ, IsLocalDefiningFunction 2 Ω p ρ ∧ LeviPscAt ρ p) ↔
      (∀ ρ : Cn n → ℝ, IsLocalDefiningFunction 2 Ω p ρ → LeviPscAt ρ p) :=
  localDefining_exists_iff_forall hΩ hCk hp

/-- Equivalence `IsPseudoconvex Ω ↔ IsLeviPseudoconvex Ω` for a bounded open set with `C²`
boundary. -/
theorem leviPseudoconvexDomain_isPseudoconvex_iff_isLeviPseudoconvex {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω) :
    IsPseudoconvex Ω ↔ IsLeviPseudoconvex Ω :=
  leviPseudoconvexDomain.2.1 hΩ hb hCk

/-- Continuous PSH exhaustion pseudoconvexity implies Levi pseudoconvexity (`C²` local defining
functions) on any open set `Ω ⊆ ℂⁿ`. -/
theorem leviPseudoconvexDomain_isLeviPseudoconvex_of_isPseudoconvex {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hpc : IsPseudoconvex Ω) :
    IsLeviPseudoconvex Ω :=
  isLeviPseudoconvex_of_isPseudoconvex hΩ hpc

/-- Levi pseudoconvexity implies continuous PSH exhaustion pseudoconvexity for a bounded open
set with `C²` boundary. -/
theorem leviPseudoconvexDomain_isPseudoconvex_of_isLeviPseudoconvex {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω)
    (hlevi : IsLeviPseudoconvex Ω) :
    IsPseudoconvex Ω :=
  (leviPseudoconvexDomain_isPseudoconvex_iff_isLeviPseudoconvex hΩ hb hCk).mpr hlevi

/-- `-log (bdist Ω ·)` is continuous plurisubharmonic on bounded open `Ω` iff `IsPseudoconvex Ω`. -/
theorem leviPseudoconvexDomain_negLogBdist_isContinuousPSH_iff {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsPseudoconvex Ω :=
  leviPseudoconvexDomain.2.2 hΩ hb

/-- `-log (bdist Ω ·)` is continuous plurisubharmonic on bounded open `Ω` with `C²` boundary iff
`IsLeviPseudoconvex Ω`. -/
theorem leviPseudoconvexDomain_negLogBdist_isContinuousPSH_iff_isLeviPseudoconvex {n : ℕ}
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω) :
    IsContinuousPSH Ω (fun z => -Real.log (bdist Ω z)) ↔ IsLeviPseudoconvex Ω :=
  negLogBdist_isContinuousPSH_iff_isLeviPseudoconvex hΩ hb hCk

/-- A local defining chart `IsDefiningOn Ω U r` gives `IsLocalDefiningFunction 2 Ω p r` at every
`p ∈ U`. -/
theorem leviPseudoconvexDomain_isLocalDefining_of_isDefiningOn {n : ℕ} {Ω U : Set (Cn n)}
    {r : Cn n → ℝ} (hr : IsDefiningOn Ω U r) {p : Cn n} (hpU : p ∈ U) :
    IsLocalDefiningFunction 2 Ω p r :=
  ⟨U, hr.isOpen.mem_nhds hpU, hr.smooth.of_le (WithTop.coe_le_coe.mpr le_top), hr.mem_iff,
    hr.dr_ne p hpU⟩

/-- A global smooth defining function `IsDefiningFunction Ω r` gives
`IsLocalDefiningFunction 2 Ω p r` at every `p ∈ frontier Ω`. -/
theorem leviPseudoconvexDomain_isLocalDefining_of_isDefiningFunction {n : ℕ} {Ω : Set (Cn n)}
    {r : Cn n → ℝ} (hr : IsDefiningFunction Ω r) {p : Cn n} (hp : p ∈ frontier Ω) :
    IsLocalDefiningFunction 2 Ω p r :=
  ⟨Set.univ, Filter.univ_mem, hr.smooth.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top),
    fun x _ => hr.mem_iff x, hr.fderiv_ne p hp⟩

/-- Under `IsLeviPseudoconvex Ω`, any `IsDefiningOn Ω U r` has `LeviPscAt r p` at every
`p ∈ frontier Ω ∩ U`. -/
theorem leviPseudoconvexDomain_leviPscAt_of_isDefiningOn {n : ℕ} {Ω U : Set (Cn n)}
    {r : Cn n → ℝ} (hlevi : IsLeviPseudoconvex Ω) (hr : IsDefiningOn Ω U r)
    {p : Cn n} (hp : p ∈ frontier Ω) (hpU : p ∈ U) :
    LeviPscAt r p :=
  hlevi p hp r (leviPseudoconvexDomain_isLocalDefining_of_isDefiningOn hr hpU)

/-- Under `IsLeviPseudoconvex Ω`, a global defining function `IsDefiningFunction Ω r` has
`LeviPscAt r p` at every `p ∈ frontier Ω`. -/
theorem leviPseudoconvexDomain_leviPscAt_of_isDefiningFunction {n : ℕ} {Ω : Set (Cn n)}
    {r : Cn n → ℝ} (hlevi : IsLeviPseudoconvex Ω) (hr : IsDefiningFunction Ω r)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    LeviPscAt r p :=
  hlevi p hp r (leviPseudoconvexDomain_isLocalDefining_of_isDefiningFunction hr hp)

/-- Checking `LeviPscAt r p` for a single global defining function `IsDefiningFunction Ω r` at all
`p ∈ frontier Ω` implies `IsLeviPseudoconvex Ω` (for open `Ω`). -/
theorem leviPseudoconvexDomain_isLeviPseudoconvex_of_definingFunction_leviPscAt {n : ℕ}
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {r : Cn n → ℝ} (hr : IsDefiningFunction Ω r)
    (hpsc : ∀ p ∈ frontier Ω, LeviPscAt r p) :
    IsLeviPseudoconvex Ω := by
  intro p hp ρ hρ
  have hrp := leviPseudoconvexDomain_isLocalDefining_of_isDefiningFunction hr hp
  exact (leviPseudoconvexDomain_localDefining_iff hΩ hp hrp hρ).mp (hpsc p hp)

/-- Checking `LeviPscAt r p` for a single global defining function `IsDefiningFunction Ω r` at all
`p ∈ frontier Ω` implies `IsPseudoconvex Ω` (for bounded open `Ω` with `C²` boundary). -/
theorem leviPseudoconvexDomain_isPseudoconvex_of_definingFunction_leviPscAt {n : ℕ}
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hCk : HasCkBoundary 2 Ω)
    {r : Cn n → ℝ} (hr : IsDefiningFunction Ω r)
    (hpsc : ∀ p ∈ frontier Ω, LeviPscAt r p) :
    IsPseudoconvex Ω :=
  leviPseudoconvexDomain_isPseudoconvex_of_isLeviPseudoconvex hΩ hb hCk
    (leviPseudoconvexDomain_isLeviPseudoconvex_of_definingFunction_leviPscAt hΩ hr hpsc)

/-- Invariance of `IsLeviPseudoconvex` under continuous `ℂ`-linear equivalences
(`c87:aux:W8-permute`). -/
theorem leviPseudoconvexDomain_isLeviPseudoconvex_preimage_linearEquiv {n : ℕ}
    {Ω : Set (Cn n)} (e : Cn n ≃L[ℂ] Cn n) (hlevi : IsLeviPseudoconvex Ω) :
    IsLeviPseudoconvex (e ⁻¹' Ω) :=
  isLeviPseudoconvex_preimage_linearEquiv e hlevi

end Catlin.Cited

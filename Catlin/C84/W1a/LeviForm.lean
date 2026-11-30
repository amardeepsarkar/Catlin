import Mathlib
import Catlin.Core.Domain
import Catlin.C84.W1a.Conventions

/-!
# Catlin.C84.W1a.LeviForm

Levi form, Levi null space, Levi rank, local Levi pseudoconvexity, `C²` plurisubharmonicity,
embedded smooth real submanifolds, CR tangent space, CR dimension, and holomorphic dimension
(blueprint `c84:aux:W1-def-levi`).

Reuses `Catlin.IsLocalDefining`, `Catlin.holTangent`, `Catlin.leviAt`, `Catlin.LeviPscAt`, and
`Catlin.LeviPscOn` from `Catlin.Core.Domain`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:aux:W1-def-levi] The Levi form `ℒ_z(ξ, η) = ∂∂̄r₁(z)(ξ, η̄) = ∑_{j,k} r_{1,jk̄}(z) ξ_j η̄_k`
of `r₁` at `z` (`c84:aux:W1-def-levi` (1)). Evaluated on `ξ, η ∈ holTangent r₁ z` (`T^{1,0}_z`),
it is the restriction of the complex Hessian `Catlin.leviAt (cplx r₁) z`. -/
noncomputable def LeviForm (r₁ : Cn n → ℝ) (z ξ η : Cn n) : ℂ :=
  leviAt (cplx r₁) z ξ η

theorem LeviForm_def (r₁ : Cn n → ℝ) (z ξ η : Cn n) :
    LeviForm r₁ z ξ η = ∑ j, ∑ k, dz j (dzbar k (cplx r₁)) z * ξ j * conj (η k) := rfl

@[simp] theorem LeviForm_zero_left (r₁ : Cn n → ℝ) (z η : Cn n) :
    LeviForm r₁ z 0 η = 0 := by
  simp [LeviForm_def]

@[simp] theorem LeviForm_zero_right (r₁ : Cn n → ℝ) (z ξ : Cn n) :
    LeviForm r₁ z ξ 0 = 0 := by
  simp [LeviForm_def]

theorem LeviForm_add_left (r₁ : Cn n → ℝ) (z ξ₁ ξ₂ η : Cn n) :
    LeviForm r₁ z (ξ₁ + ξ₂) η = LeviForm r₁ z ξ₁ η + LeviForm r₁ z ξ₂ η := by
  simp only [LeviForm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem LeviForm_smul_left (r₁ : Cn n → ℝ) (z : Cn n) (c : ℂ) (ξ η : Cn n) :
    LeviForm r₁ z (c • ξ) η = c * LeviForm r₁ z ξ η := by
  simp only [LeviForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The Levi null space `𝒩_z = {ξ ∈ T^{1,0}_z : ℒ_z(ξ, η) = 0 ∀ η ∈ T^{1,0}_z}`
(`c84:aux:W1-def-levi` (1)). -/
noncomputable def leviNull (r₁ : Cn n → ℝ) (z : Cn n) : Submodule ℂ (Cn n) where
  carrier := {ξ | ξ ∈ holTangent r₁ z ∧ ∀ η ∈ holTangent r₁ z, LeviForm r₁ z ξ η = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => LeviForm_zero_left r₁ z _⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨h₁, hn₁⟩ ⟨h₂, hn₂⟩
    refine ⟨Submodule.add_mem _ h₁ h₂, fun η hη => ?_⟩
    rw [LeviForm_add_left, hn₁ η hη, hn₂ η hη, add_zero]
  smul_mem' := by
    rintro c ξ ⟨hξ, hnξ⟩
    refine ⟨Submodule.smul_mem _ c hξ, fun η hη => ?_⟩
    rw [LeviForm_smul_left, hnξ η hη, mul_zero]

theorem mem_leviNull_iff (r₁ : Cn n → ℝ) (z ξ : Cn n) :
    ξ ∈ leviNull r₁ z ↔ ξ ∈ holTangent r₁ z ∧ ∀ η ∈ holTangent r₁ z, LeviForm r₁ z ξ η = 0 :=
  Iff.rfl

theorem leviNull_le_holTangent (r₁ : Cn n → ℝ) (z : Cn n) :
    leviNull r₁ z ≤ holTangent r₁ z :=
  fun _ h => h.1

/-- The Levi rank `dim_ℂ T^{1,0}_z − dim_ℂ 𝒩_z` of `r₁` at `z` (`c84:aux:W1-def-levi` (1)). -/
noncomputable def leviRank (r₁ : Cn n → ℝ) (z : Cn n) : ℕ :=
  Module.finrank ℂ (holTangent r₁ z) - Module.finrank ℂ (leviNull r₁ z)

theorem finrank_leviNull_le_holTangent (r₁ : Cn n → ℝ) (z : Cn n) :
    Module.finrank ℂ (leviNull r₁ z) ≤ Module.finrank ℂ (holTangent r₁ z) :=
  Submodule.finrank_mono (leviNull_le_holTangent r₁ z)

theorem finrank_leviNull_add_leviRank (r₁ : Cn n → ℝ) (z : Cn n) :
    Module.finrank ℂ (leviNull r₁ z) + leviRank r₁ z = Module.finrank ℂ (holTangent r₁ z) :=
  Nat.add_sub_of_le (finrank_leviNull_le_holTangent r₁ z)

/-- `r₁` is Levi pseudoconvex near `z₀ ∈ U` (`c84:aux:W1-def-levi` (2)): there is an open
neighbourhood `U' ⊆ U` of `z₀` on which `Catlin.LeviPscOn r₁ U'` holds. -/
def LeviPscNear (U : Set (Cn n)) (r₁ : Cn n → ℝ) (z₀ : Cn n) : Prop :=
  ∃ U' : Set (Cn n), IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧ LeviPscOn r₁ U'

theorem LeviPscOn.leviPscNear {U : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (h : LeviPscOn r₁ U) : LeviPscNear U r₁ z₀ :=
  ⟨U, hU, hz₀, Set.Subset.rfl, h⟩

/-- `C²` plurisubharmonicity on a set `V ⊆ ℂⁿ` (`c84:aux:W1-def-levi` (2)): `r` is `C²` on `V`
and `∂∂̄r(z)(ξ, ξ̄) ≥ 0` for all `z ∈ V` and `ξ ∈ ℂⁿ`. -/
def IsPshOn (V : Set (Cn n)) (r : Cn n → ℝ) : Prop :=
  ContDiffOn ℝ 2 r V ∧ ∀ z ∈ V, ∀ ξ : Cn n, 0 ≤ (LeviForm r z ξ ξ).re

theorem IsPshOn.mono {V W : Set (Cn n)} {r : Cn n → ℝ} (h : IsPshOn V r) (hWV : W ⊆ V) :
    IsPshOn W r :=
  ⟨h.1.mono hWV, fun z hz ξ => h.2 z (hWV hz) ξ⟩

/-! ### Embedded smooth real submanifolds, CR dimension, and holomorphic dimension -/

/-- `M ⊆ ℂⁿ` is an embedded smooth (`C^∞`) real submanifold of real codimension `k`: locally around
each `z ∈ M`, `M` is the regular zero set of `k` smooth real functions with `ℝ`-linearly
independent differentials. -/
def IsEmbeddedSubmanifoldCodim (k : ℕ) (M : Set (Cn n)) : Prop :=
  ∀ z ∈ M, ∃ (W : Set (Cn n)) (ρ : Fin k → Cn n → ℝ),
    IsOpen W ∧ z ∈ W ∧
    (∀ i : Fin k, ContDiffOn ℝ ∞ (ρ i) W) ∧
    (∀ w ∈ W, LinearIndependent ℝ (fun i : Fin k => fderiv ℝ (ρ i) w)) ∧
    M ∩ W = {w ∈ W | ∀ i : Fin k, ρ i w = 0}

/-- `M ⊆ ℂⁿ` is an embedded smooth real submanifold (of some constant real codimension `k`). -/
def IsEmbeddedSubmanifold (M : Set (Cn n)) : Prop :=
  ∃ k : ℕ, IsEmbeddedSubmanifoldCodim k M

/-- Smooth real functions vanishing on `M` in an open neighbourhood of `z`. -/
def localVanishingFns (M : Set (Cn n)) (z : Cn n) : Set (Cn n → ℝ) :=
  {φ | ∃ W : Set (Cn n), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧ ∀ w ∈ M ∩ W, φ w = 0}

/-- Real tangent space `T_z M ⊆ ℂⁿ` (as a real subspace), defined intrinsically as the common
kernel of `fderiv ℝ φ z` over all smooth real functions `φ` vanishing on `M` near `z`. -/
noncomputable def realTangent (M : Set (Cn n)) (z : Cn n) : Submodule ℝ (Cn n) where
  carrier := {ξ | ∀ φ ∈ localVanishingFns M z, fderiv ℝ φ z ξ = 0}
  zero_mem' := fun _ _ => ContinuousLinearMap.map_zero _
  add_mem' := fun h₁ h₂ φ hφ => by simp [map_add, h₁ φ hφ, h₂ φ hφ]
  smul_mem' := fun c _ h φ hφ => by simp [map_smul, h φ hφ]

/-- Complex tangent space `T^{1,0}_z M = {ξ ∈ ℂⁿ : ξ ∈ T_z M ∧ i ξ ∈ T_z M}`
(`c84:aux:W1-def-levi` (3)). -/
noncomputable def crTangent (M : Set (Cn n)) (z : Cn n) : Submodule ℂ (Cn n) where
  carrier := {ξ | ξ ∈ realTangent M z ∧ Complex.I • ξ ∈ realTangent M z}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨h₁, hi₁⟩ ⟨h₂, hi₂⟩
    refine ⟨Submodule.add_mem _ h₁ h₂, ?_⟩
    rw [smul_add]
    exact Submodule.add_mem _ hi₁ hi₂
  smul_mem' := by
    rintro c ξ ⟨hξ, hiξ⟩
    have hc : c • ξ = (c.re : ℝ) • ξ + (c.im : ℝ) • (Complex.I • ξ) := by
      conv_lhs => rw [← Complex.re_add_im c]
      simp only [add_smul, mul_smul, Complex.coe_smul]
    have hci : Complex.I • (c • ξ) = (c.re : ℝ) • (Complex.I • ξ) - (c.im : ℝ) • ξ := by
      rw [hc, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ),
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hc]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hξ) (Submodule.smul_mem _ _ hiξ)
    · rw [hci]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hiξ) (Submodule.smul_mem _ _ hξ)

/-- Pointwise CR dimension `dim_ℂ T^{1,0}_z M` at `z`. -/
noncomputable def crDim (M : Set (Cn n)) (z : Cn n) : ℕ :=
  Module.finrank ℂ (crTangent M z)

/-- `M` has constant CR dimension if `dim_ℂ T^{1,0}_z M` is constant on `M`
(`c84:aux:W1-def-levi` (3)). -/
def HasConstCRDim (M : Set (Cn n)) : Prop :=
  ∀ z₁ ∈ M, ∀ z₂ ∈ M, crDim M z₁ = crDim M z₂

/-- `M` has constant CR dimension equal to `d` on `M`. -/
def HasCRDim (M : Set (Cn n)) (d : ℕ) : Prop :=
  ∀ z ∈ M, crDim M z = d

theorem HasCRDim.hasConstCRDim {M : Set (Cn n)} {d : ℕ} (h : HasCRDim M d) :
    HasConstCRDim M :=
  fun z₁ hz₁ z₂ hz₂ => (h z₁ hz₁).trans (h z₂ hz₂).symm

/-- Null CR tangent space `T^N_z M := T^{1,0}_z M ∩ 𝒩_z` (`c84:aux:W1-def-levi` (3)). -/
noncomputable def nullTangent (r₁ : Cn n → ℝ) (M : Set (Cn n)) (z : Cn n) : Submodule ℂ (Cn n) :=
  crTangent M z ⊓ leviNull r₁ z

/-- Holomorphic dimension `max_{z ∈ M} dim_ℂ T^N_z M` of `M` (`c84:aux:W1-def-levi` (3)),
taking value `0` when `M = ∅`. -/
noncomputable def holomorphicDim (r₁ : Cn n → ℝ) (M : Set (Cn n)) : ℕ :=
  sSup ((fun z => Module.finrank ℂ (nullTangent r₁ M z)) '' M)

theorem finrank_Cn : Module.finrank ℂ (Cn n) = n := by
  simp [Cn, CConvexGromov.Cn]

theorem finrank_nullTangent_le_n (r₁ : Cn n → ℝ) (M : Set (Cn n)) (z : Cn n) :
    Module.finrank ℂ (nullTangent r₁ M z) ≤ n := by
  calc Module.finrank ℂ (nullTangent r₁ M z)
      ≤ Module.finrank ℂ (Cn n) := Submodule.finrank_le _
    _ = n := finrank_Cn

theorem bddAbove_nullTangent_image (r₁ : Cn n → ℝ) (M : Set (Cn n)) :
    BddAbove ((fun z => Module.finrank ℂ (nullTangent r₁ M z)) '' M) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact finrank_nullTangent_le_n r₁ M z

theorem finrank_nullTangent_le_holomorphicDim (r₁ : Cn n → ℝ) {M : Set (Cn n)} {z : Cn n}
    (hz : z ∈ M) : Module.finrank ℂ (nullTangent r₁ M z) ≤ holomorphicDim r₁ M :=
  le_csSup (bddAbove_nullTangent_image r₁ M) ⟨z, hz, rfl⟩

theorem holomorphicDim_le (r₁ : Cn n → ℝ) {M : Set (Cn n)} {q : ℕ}
    (h : ∀ z ∈ M, Module.finrank ℂ (nullTangent r₁ M z) ≤ q) :
    holomorphicDim r₁ M ≤ q := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp [holomorphicDim]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

theorem holomorphicDim_le_n (r₁ : Cn n → ℝ) (M : Set (Cn n)) :
    holomorphicDim r₁ M ≤ n :=
  holomorphicDim_le r₁ fun z _ => finrank_nullTangent_le_n r₁ M z

/-- If `M ⊆ {w ∈ U | r₁ w = 0}` with `U` open and `r₁` smooth on `U`, then `T^{1,0}_z M ⊆ T^{1,0}_z`
at every `z ∈ U`. -/
theorem crTangent_le_holTangent {U M : Set (Cn n)} {r₁ : Cn n → ℝ} {z : Cn n}
    (hU : IsOpen U) (hz : z ∈ U) (hr₁ : ContDiffOn ℝ ∞ r₁ U)
    (hM : ∀ w ∈ M ∩ U, r₁ w = 0) :
    crTangent M z ≤ holTangent r₁ z := by
  intro ξ hξ
  have hvan : r₁ ∈ localVanishingFns M z := ⟨U, hU, hz, hr₁, hM⟩
  rw [mem_holTangent, dAt_cplx_eq_zero_iff_fderiv]
  exact ⟨hξ.1 r₁ hvan, hξ.2 r₁ hvan⟩

end Catlin.C84

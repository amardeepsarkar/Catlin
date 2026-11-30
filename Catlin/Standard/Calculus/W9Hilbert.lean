import Mathlib

/-!
# Catlin.Standard.Calculus.W9Hilbert

Self-contained Hilbert-space theory from Mathlib supporting `Catlin.Cited.w9Hilbert`
and `Catlin.C83.W9.dbarNeumannSolution`:

1. **Part (a) — Fréchet–Riesz representation** (`InnerProductSpace.toDual` over `ℂ`):
   existence, uniqueness, and norm equality `‖y‖ = ‖ℓ‖` for bounded `ℂ`-linear functionals
   `ℓ : K →L[ℂ] ℂ`, for bounded conjugate-linear functionals `ℓ : K →L⋆[ℂ] ℂ`, and for
   `ℂ`-first-slot-linear Hermitian sesquilinear forms (`firstSlotInner`, `firstSlotCore`,
   `riesz_of_firstSlotSesquilinear`) matching the `Catlin.C83.W9.Setting.l2Inner` convention.
2. **Part (b) — Closed densely defined operators** (`T : H₁ →ₗ.[ℂ] H₂`):
   closedness of `T.ker`, closedness of the Hilbert adjoint `T†`, density of `T†.domain`
   (proved from completeness of `WithLp 2 (H₁ × H₂)` via the orthogonal complement of `T.graph`),
   and equivalence `y ∈ T†.domain ↔ BoundedOnDomain T y` (boundedness of `x ↦ ⟪T x, y⟫_ℂ`
   on `T.domain`), together with formal-adjoint and `firstSlotInner` compatibility lemmas.
3. **Part (c) — Orthogonal decomposition** (`Submodule.starProjection`):
   existence, orthogonality `x - P x ∈ Eᗮ`, uniqueness of `x = p + q` with `p ∈ E` and
   `q ∈ Eᗮ`, Pythagoras identity, and contraction `‖P x‖ ≤ ‖x‖` for closed subspaces `E`.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace Topology
open LinearPMap Submodule Filter

namespace Catlin.Standard.Calculus.W9Hilbert

/-! ## 1. Part (a): Riesz representation and first-slot-linear inner-product adapters -/

section Riesz

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Swapped complex inner product `firstSlotInner x y = ⟪y, x⟫_ℂ`, which is `ℂ`-linear in the
first slot `x` and conjugate-linear in the second slot `y`, matching the `Catlin.C83.W9`
sesquilinear convention (`Setting.l2Inner`). -/
noncomputable def firstSlotInner (x y : K) : ℂ :=
  ⟪y, x⟫_ℂ

@[simp] theorem firstSlotInner_eq_inner_swap (x y : K) :
    firstSlotInner x y = ⟪y, x⟫_ℂ := rfl

theorem firstSlotInner_eq_conj_inner (x y : K) :
    firstSlotInner x y = conj ⟪x, y⟫_ℂ := by
  simp [firstSlotInner]

@[simp] theorem firstSlotInner_zero_left (y : K) :
    firstSlotInner (0 : K) y = 0 := by
  simp [firstSlotInner]

@[simp] theorem firstSlotInner_zero_right (x : K) :
    firstSlotInner x (0 : K) = 0 := by
  simp [firstSlotInner]

theorem firstSlotInner_add_left (x₁ x₂ y : K) :
    firstSlotInner (x₁ + x₂) y = firstSlotInner x₁ y + firstSlotInner x₂ y := by
  simp [firstSlotInner]

theorem firstSlotInner_add_right (x y₁ y₂ : K) :
    firstSlotInner x (y₁ + y₂) = firstSlotInner x y₁ + firstSlotInner x y₂ := by
  simp [firstSlotInner]

theorem firstSlotInner_smul_left (c : ℂ) (x y : K) :
    firstSlotInner (c • x) y = c * firstSlotInner x y := by
  simp [firstSlotInner]

theorem firstSlotInner_smul_right (c : ℂ) (x y : K) :
    firstSlotInner x (c • y) = conj c * firstSlotInner x y := by
  simp [firstSlotInner, mul_comm]

theorem firstSlotInner_symm (x y : K) :
    firstSlotInner y x = conj (firstSlotInner x y) := by
  simp [firstSlotInner]

@[simp] theorem firstSlotInner_self_re (x : K) :
    (firstSlotInner x x).re = ‖x‖ ^ 2 := by
  simpa [firstSlotInner] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

@[simp] theorem firstSlotInner_self_im (x : K) :
    (firstSlotInner x x).im = 0 := by
  simpa [firstSlotInner] using inner_self_im (𝕜 := ℂ) x

theorem norm_firstSlotInner_le (x y : K) :
    ‖firstSlotInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [firstSlotInner, mul_comm] using norm_inner_le_norm y x

/-- Convert a continuous conjugate-linear functional `ℓ : K →L⋆[ℂ] ℂ` into a continuous
`ℂ`-linear functional `x ↦ conj (ℓ x)`. -/
noncomputable def conjOfConjLinear (ℓ : K →L⋆[ℂ] ℂ) : K →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun x => conj (ℓ x)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  cont := Complex.continuous_conj.comp ℓ.continuous

@[simp] theorem conjOfConjLinear_apply (ℓ : K →L⋆[ℂ] ℂ) (x : K) :
    conjOfConjLinear ℓ x = conj (ℓ x) := rfl

@[simp] theorem norm_conjOfConjLinear (ℓ : K →L⋆[ℂ] ℂ) :
    ‖conjOfConjLinear ℓ‖ = ‖ℓ‖ := by
  apply ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg ℓ)
  · intro x
    simpa [conjOfConjLinear_apply, Complex.norm_conj] using ℓ.le_opNorm x
  · intro N hN hbound
    refine ContinuousLinearMap.opNorm_le_bound ℓ hN fun x => ?_
    simpa [conjOfConjLinear_apply, Complex.norm_conj] using hbound x

variable [CompleteSpace K]

/-- Canonical Fréchet–Riesz representing vector `y ∈ K` for `ℓ : K →L[ℂ] ℂ`, satisfying
`ℓ x = ⟪y, x⟫_ℂ` (`= firstSlotInner x y`) and `‖y‖ = ‖ℓ‖`. -/
noncomputable def rieszVector (ℓ : K →L[ℂ] ℂ) : K :=
  (InnerProductSpace.toDual ℂ K).symm ℓ

@[simp] theorem rieszVector_apply (ℓ : K →L[ℂ] ℂ) (x : K) :
    ⟪rieszVector ℓ, x⟫_ℂ = ℓ x :=
  InnerProductSpace.toDual_symm_apply

theorem firstSlotInner_rieszVector (ℓ : K →L[ℂ] ℂ) (x : K) :
    firstSlotInner x (rieszVector ℓ) = ℓ x :=
  rieszVector_apply ℓ x

@[simp] theorem norm_rieszVector (ℓ : K →L[ℂ] ℂ) :
    ‖rieszVector ℓ‖ = ‖ℓ‖ :=
  (InnerProductSpace.toDual ℂ K).symm.norm_map ℓ

theorem rieszVector_unique {ℓ : K →L[ℂ] ℂ} {y : K} (hy : ∀ x : K, ℓ x = ⟪y, x⟫_ℂ) :
    y = rieszVector ℓ := by
  refine ext_inner_right ℂ fun x => ?_
  rw [rieszVector_apply, hy x]

/-- Fréchet–Riesz representation theorem over `ℂ` (Mathlib `⟪y, ·⟫_ℂ` convention):
every bounded `ℂ`-linear functional `ℓ : K →L[ℂ] ℂ` on a complex Hilbert space `K` is
`ℓ x = ⟪y, x⟫_ℂ` for a unique `y ∈ K`, and `‖y‖ = ‖ℓ‖`. -/
theorem riesz_representation (ℓ : K →L[ℂ] ℂ) :
    ∃! y : K, (∀ x : K, ℓ x = ⟪y, x⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖ := by
  refine ⟨rieszVector ℓ, ⟨fun x => (rieszVector_apply ℓ x).symm, norm_rieszVector ℓ⟩, ?_⟩
  rintro y ⟨hy, _⟩
  exact rieszVector_unique hy

/-- Fréchet–Riesz representation theorem in the `Catlin.C83.W9` first-slot-linear convention:
`ℓ x = firstSlotInner x y` and `conj (ℓ x) = firstSlotInner y x`, with `‖y‖ = ‖ℓ‖`. -/
theorem riesz_representation_firstSlot (ℓ : K →L[ℂ] ℂ) :
    ∃! y : K,
      (∀ x : K, ℓ x = firstSlotInner x y) ∧
      (∀ x : K, conj (ℓ x) = firstSlotInner y x) ∧
      ‖y‖ = ‖ℓ‖ := by
  refine ⟨rieszVector ℓ, ⟨fun x => (firstSlotInner_rieszVector ℓ x).symm, fun x => ?_,
    norm_rieszVector ℓ⟩, ?_⟩
  · rw [firstSlotInner_symm, firstSlotInner_rieszVector]
  · rintro y ⟨hy, _, _⟩
    exact rieszVector_unique hy

/-- Fréchet–Riesz representation for continuous conjugate-linear functionals `ℓ : K →L⋆[ℂ] ℂ`:
there exists a unique `y ∈ K` with `ℓ x = ⟪x, y⟫_ℂ` (`= firstSlotInner y x`) for all `x ∈ K`,
and `‖y‖ = ‖ℓ‖`. -/
theorem riesz_representation_conj (ℓ : K →L⋆[ℂ] ℂ) :
    ∃! y : K, (∀ x : K, ℓ x = ⟪x, y⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖ := by
  let y := rieszVector (conjOfConjLinear ℓ)
  refine ⟨y, ⟨fun x => ?_, ?_⟩, ?_⟩
  · have h := rieszVector_apply (conjOfConjLinear ℓ) x
    rw [conjOfConjLinear_apply] at h
    calc ℓ x = conj (conj (ℓ x)) := (Complex.conj_conj _).symm
      _ = conj ⟪y, x⟫_ℂ := congrArg conj h.symm
      _ = ⟪x, y⟫_ℂ := inner_conj_symm x y
  · simp [y]
  · rintro z ⟨hz, _⟩
    refine rieszVector_unique fun x => ?_
    rw [conjOfConjLinear_apply, hz x, inner_conj_symm]

end Riesz

section FirstSlotSesquilinear

/-- Build a Mathlib `PreInnerProductSpace.Core ℂ V` from a Hermitian positive-semidefinite
sesquilinear form `B : V → V → ℂ` that is `ℂ`-linear in the first slot (such as
`Catlin.C83.W9.Setting.l2Inner` on `L²` forms). -/
@[instance_reducible]
def firstSlotPreCore {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hadd : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) (x y : V), B (c • x) y = c * B x y)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (hnonneg : ∀ x : V, 0 ≤ (B x x).re) :
    PreInnerProductSpace.Core ℂ V where
  inner x y := B y x
  conj_inner_symm x y := (hsymm x y).symm
  re_inner_nonneg x := hnonneg x
  add_left x y z := by
    calc B z (x + y) = conj (B (x + y) z) := hsymm (x + y) z
      _ = conj (B x z + B y z) := congrArg conj (hadd x y z)
      _ = conj (B x z) + conj (B y z) := map_add _ _ _
      _ = B z x + B z y := by rw [← hsymm, ← hsymm]
  smul_left x y c := by
    calc B y (c • x) = conj (B (c • x) y) := hsymm (c • x) y
      _ = conj (c * B x y) := congrArg conj (hsmul c x y)
      _ = conj c * conj (B x y) := map_mul _ _ _
      _ = starRingEnd ℂ c * B y x := by rw [← hsymm]

/-- Build a Mathlib `InnerProductSpace.Core ℂ V` from a Hermitian positive-definite
sesquilinear form `B : V → V → ℂ` that is `ℂ`-linear in the first slot. -/
@[instance_reducible]
def firstSlotCore {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hadd : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) (x y : V), B (c • x) y = c * B x y)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (hnonneg : ∀ x : V, 0 ≤ (B x x).re)
    (hdef : ∀ x : V, B x x = 0 → x = 0) :
    InnerProductSpace.Core ℂ V :=
  { firstSlotPreCore B hadd hsmul hsymm hnonneg with
    definite := fun _ hx => hdef _ hx }

@[instance_reducible]
private noncomputable def firstSlotNormedAddCommGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hadd : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) (x y : V), B (c • x) y = c * B x y)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (hnonneg : ∀ x : V, 0 ≤ (B x x).re)
    (hdef : ∀ x : V, B x x = 0 → x = 0) :
    NormedAddCommGroup V :=
  letI : InnerProductSpace.Core ℂ V := firstSlotCore B hadd hsmul hsymm hnonneg hdef
  letI : Norm V := InnerProductSpace.Core.toNorm
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (E := V) (InnerProductSpace.Core.toNormedSpaceCore ‹_›)

@[instance_reducible]
private noncomputable def firstSlotInnerProductSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hadd : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) (x y : V), B (c • x) y = c * B x y)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (hnonneg : ∀ x : V, 0 ≤ (B x x).re)
    (hdef : ∀ x : V, B x x = 0 → x = 0) :
    letI := firstSlotNormedAddCommGroup B hadd hsmul hsymm hnonneg hdef
    InnerProductSpace ℂ V :=
  letI : InnerProductSpace.Core ℂ V := firstSlotCore B hadd hsmul hsymm hnonneg hdef
  letI : Norm V := InnerProductSpace.Core.toNorm
  let nscore := InnerProductSpace.Core.toNormedSpaceCore ‹_›
  letI : NormedAddCommGroup V := firstSlotNormedAddCommGroup B hadd hsmul hsymm hnonneg hdef
  { toModule := ‹Module ℂ V›
    norm_smul_le := fun r x => by
      change √(B (r • x) (r • x)).re ≤ ‖r‖ * √(B x x).re
      exact (nscore.norm_smul r x).le
    inner := fun x y => B y x
    norm_sq_eq_re_inner := fun x => by
      change (√(B x x).re) ^ 2 = (B x x).re
      exact Real.sq_sqrt (hnonneg x)
    conj_inner_symm := (firstSlotCore B hadd hsmul hsymm hnonneg hdef).conj_inner_symm
    add_left := (firstSlotCore B hadd hsmul hsymm hnonneg hdef).add_left
    smul_left := (firstSlotCore B hadd hsmul hsymm hnonneg hdef).smul_left }

private theorem completeSpace_of_cauchy {V : Type*} [NormedAddCommGroup V]
    (hcomplete : ∀ u : ℕ → V,
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖u m - u n‖ < ε) →
      ∃ w : V, ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → ‖u n - w‖ < ε) :
    CompleteSpace V :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hu' : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖u m - u n‖ < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m n hm hn => by simpa [dist_eq_norm] using hN m hm n hn⟩
    obtain ⟨w, hw⟩ := hcomplete u hu'
    refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hw ε hε
    exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩

private theorem riesz_of_firstSlot_hilbert {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (B : V → V → ℂ) (hinner : ∀ x y : V, ⟪x, y⟫_ℂ = B y x)
    (hnorm : ∀ x : V, ‖x‖ = √(B x x).re)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (ℓ : V →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x : V, ‖ℓ x‖ ≤ C * √(B x x).re) :
    ∃! W : V,
      (∀ x : V, B x W = ℓ x) ∧
      (∀ x : V, B W x = conj (ℓ x)) ∧
      √(B W W).re ≤ C := by
  let ℓC : V →L[ℂ] ℂ :=
    ⟨ℓ, AddMonoidHomClass.continuous_of_bound ℓ C fun x => by
      simpa [hnorm x] using hbdd x⟩
  obtain ⟨W, ⟨hW_eq, hW_conj, hW_norm⟩, hW_uniq⟩ := riesz_representation_firstSlot ℓC
  have hW_eq' : ∀ x : V, B x W = ℓ x := fun x => by
    calc B x W = ⟪W, x⟫_ℂ := (hinner W x).symm
      _ = ℓC x := (hW_eq x).symm
  have hW_conj' : ∀ x : V, B W x = conj (ℓ x) := fun x => by
    rw [hsymm x W, hW_eq' x]
  have hnorm_le : √(B W W).re ≤ C := by
    rw [← hnorm W, hW_norm]
    refine ContinuousLinearMap.opNorm_le_bound ℓC hC fun x => ?_
    change ‖ℓ x‖ ≤ C * ‖x‖
    simpa [hnorm x] using hbdd x
  refine ⟨W, ⟨hW_eq', hW_conj', hnorm_le⟩, ?_⟩
  rintro W' ⟨hW'_eq, _, _⟩
  refine hW_uniq W' ⟨fun x => ?_, fun x => ?_, ?_⟩
  · change ℓ x = ⟪W', x⟫_ℂ
    rw [hinner W' x]
    exact (hW'_eq x).symm
  · change conj (ℓ x) = ⟪x, W'⟫_ℂ
    rw [hinner x W', hsymm x W']
    exact congrArg conj (hW'_eq x).symm
  · have hW'_eq' : ∀ x : V, ℓC x = ⟪W', x⟫_ℂ := fun x => by
      change ℓ x = ⟪W', x⟫_ℂ
      rw [hinner W' x]
      exact (hW'_eq x).symm
    rw [rieszVector_unique hW'_eq']
    exact norm_rieszVector ℓC

/-- Direct Fréchet–Riesz representation for a `ℂ`-vector space `V` equipped with a complete,
positive-definite, Hermitian sesquilinear form `B : V → V → ℂ` that is `ℂ`-linear in the
first slot (matching `c83:aux:W9-W` Steps 2–3 & 6). -/
theorem riesz_of_firstSlotSesquilinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (hadd : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) (x y : V), B (c • x) y = c * B x y)
    (hsymm : ∀ x y : V, B y x = conj (B x y))
    (hnonneg : ∀ x : V, 0 ≤ (B x x).re)
    (hdef : ∀ x : V, B x x = 0 → x = 0)
    (hcomplete : ∀ u : ℕ → V,
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → √(B (u m - u n) (u m - u n)).re < ε) →
      ∃ w : V, ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → √(B (u n - w) (u n - w)).re < ε)
    (ℓ : V →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x : V, ‖ℓ x‖ ≤ C * √(B x x).re) :
    ∃! W : V,
      (∀ x : V, B x W = ℓ x) ∧
      (∀ x : V, B W x = conj (ℓ x)) ∧
      √(B W W).re ≤ C := by
  let ng := firstSlotNormedAddCommGroup B hadd hsmul hsymm hnonneg hdef
  let ips := firstSlotInnerProductSpace B hadd hsmul hsymm hnonneg hdef
  have hc : @CompleteSpace V ng.toUniformSpace :=
    @completeSpace_of_cauchy V ng hcomplete
  exact @riesz_of_firstSlot_hilbert V ng ips hc B (fun _ _ => rfl) (fun _ => rfl) hsymm ℓ C hC hbdd

end FirstSlotSesquilinear

/-! ## 2. Part (b): Closed densely defined linear operators and Hilbert adjoints -/

section ClosedOperators

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Boundedness of the functional `x ↦ ⟪T x, y⟫_ℂ` on `T.domain` (with `0 ≤ C`). -/
def BoundedOnDomain (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖⟪T x, y⟫_ℂ‖ ≤ C * ‖(x : H₁)‖

/-- Closedness of the kernel `T.ker : Submodule ℂ H₁` for any closed operator
`T : H₁ →ₗ.[ℂ] H₂` (`T.IsClosed`). -/
theorem isClosed_ker_of_isClosed {T : H₁ →ₗ.[ℂ] H₂} (hT : T.IsClosed) :
    IsClosed (T.ker : Set H₁) := by
  have hker_eq : (T.ker : Set H₁) = (fun x : H₁ => (x, (0 : H₂))) ⁻¹' (T.graph : Set (H₁ × H₂)) := by
    ext x
    simp only [SetLike.mem_coe, LinearPMap.mem_ker_iff, Set.mem_preimage,
      LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1.symm, h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1.symm, h2⟩⟩
  rw [hker_eq]
  exact hT.preimage (continuous_id.prodMk continuous_const)

variable [CompleteSpace H₁]

/-- Characterization of the adjoint domain `T.adjoint.domain` by boundedness of
`x ↦ ⟪T x, y⟫_ℂ` on `T.domain`. -/
theorem mem_adjoint_domain_iff_bounded (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) :
    y ∈ T.adjoint.domain ↔ BoundedOnDomain T y := by
  rw [T.mem_adjoint_domain_iff]
  constructor
  · intro hcont
    let φ : T.domain →L[ℂ] ℂ := ⟨(innerₛₗ ℂ y).comp T.toFun, hcont⟩
    refine ⟨‖φ‖, norm_nonneg φ, fun x => ?_⟩
    calc ‖⟪T x, y⟫_ℂ‖ = ‖⟪y, T x⟫_ℂ‖ := norm_inner_symm (T x) y
      _ = ‖φ x‖ := rfl
      _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ = ‖φ‖ * ‖(x : H₁)‖ := rfl
  · rintro ⟨C, _, hC⟩
    refine AddMonoidHomClass.continuous_of_bound ((innerₛₗ ℂ y).comp T.toFun) C fun x => ?_
    change ‖⟪y, T x⟫_ℂ‖ ≤ C * ‖(x : H₁)‖
    rw [norm_inner_symm]
    exact hC x

/-- Equivalent adjoint-domain characterization with `⟪y, T x⟫_ℂ` (or `firstSlotInner (T x) y`). -/
theorem mem_adjoint_domain_iff_bounded_firstSlot (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) :
    y ∈ T.adjoint.domain ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖firstSlotInner (T x) y‖ ≤ C * ‖(x : H₁)‖ := by
  rw [mem_adjoint_domain_iff_bounded]
  constructor <;> rintro ⟨C, hC0, hC⟩ <;> refine ⟨C, hC0, fun x => ?_⟩
  · simpa [firstSlotInner, norm_inner_symm] using hC x
  · simpa [firstSlotInner, norm_inner_symm] using hC x

/-- Equivalent adjoint-domain characterization without an explicit `0 ≤ C` assumption. -/
theorem mem_adjoint_domain_iff_bounded_unrestricted (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) :
    y ∈ T.adjoint.domain ↔ ∃ C : ℝ, ∀ x : T.domain, ‖⟪T x, y⟫_ℂ‖ ≤ C * ‖(x : H₁)‖ := by
  rw [mem_adjoint_domain_iff_bounded]
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (x : H₁)))

/-- For a densely defined operator `T : H₁ →ₗ.[ℂ] H₂` into a Hilbert space `H₂` from a Hilbert
space `H₁`, the Hilbert adjoint `T.adjoint` is closed. -/
theorem adjoint_isClosed_of_dense {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁)) :
    T.adjoint.IsClosed :=
  LinearPMap.adjoint_isClosed hdense

/-- Formal-adjoint identity for `T.adjoint` in Mathlib's inner product (`⟪T x, y⟫_ℂ = ⟪x, T† y⟫_ℂ`). -/
theorem adjoint_inner_eq {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁))
    (x : T.domain) (y : T.adjoint.domain) :
    ⟪T x, (y : H₂)⟫_ℂ = ⟪(x : H₁), T.adjoint y⟫_ℂ :=
  (LinearPMap.adjoint_isFormalAdjoint hdense).symm x y

/-- Formal-adjoint identity for `T.adjoint` in the `Catlin.C83.W9` first-slot-linear inner
product (`firstSlotInner (T x) y = firstSlotInner x (T.adjoint y)`). -/
theorem adjoint_firstSlotInner_eq {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁))
    (x : T.domain) (y : T.adjoint.domain) :
    firstSlotInner (T x) (y : H₂) = firstSlotInner (x : H₁) (T.adjoint y) := by
  simp only [firstSlotInner_eq_conj_inner]
  exact congrArg conj (adjoint_inner_eq hdense x y)

/-- Explicit value of `T.adjoint y` from the first-slot-linear adjoint identity. -/
theorem adjoint_apply_eq_of_firstSlotInner {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁))
    {y : H₂} {w : H₁} (hw : ∀ x : T.domain, firstSlotInner (T x) y = firstSlotInner (x : H₁) w) :
    ∃ hy : y ∈ T.adjoint.domain, T.adjoint ⟨y, hy⟩ = w := by
  have hy : y ∈ T.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y ⟨w, fun x => (hw x).symm⟩
  exact ⟨hy, LinearPMap.adjoint_apply_eq hdense ⟨y, hy⟩ fun x => (hw x).symm⟩

variable [CompleteSpace H₂]

/-- For a closed operator `T : H₁ →ₗ.[ℂ] H₂` between complex Hilbert spaces, the Hilbert adjoint
`T.adjoint` is densely defined (`Dense (T.adjoint.domain : Set H₂)`). -/
theorem dense_adjoint_domain_of_isClosed {T : H₁ →ₗ.[ℂ] H₂} (hclosed : T.IsClosed) :
    Dense (T.adjoint.domain : Set H₂) := by
  let e : WithLp 2 (H₁ × H₂) ≃L[ℂ] H₁ × H₂ := WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂
  let W : Submodule ℂ (WithLp 2 (H₁ × H₂)) := T.graph.comap e.toLinearMap
  have hW_closed : IsClosed (W : Set (WithLp 2 (H₁ × H₂))) := hclosed.preimage e.continuous
  have h_orth : (T.adjoint.domain)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_double : WithLp.toLp 2 ((0 : H₁), v) ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have hu_mem : ∀ a : T.domain, ⟪u, WithLp.toLp 2 ((a : H₁), T a)⟫_ℂ = 0 := by
        intro a
        refine (Submodule.mem_orthogonal' W u).mp hu _ ?_
        change (WithLp.ofLp (WithLp.toLp 2 ((a : H₁), T a))) ∈ T.graph
        exact T.mem_graph a
      have hu2_dom : u.snd ∈ T.adjoint.domain := by
        refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨-u.fst, fun a => ?_⟩
        have ha := hu_mem a
        rw [WithLp.prod_inner_apply] at ha
        change ⟪u.fst, (a : H₁)⟫_ℂ + ⟪u.snd, T a⟫_ℂ = 0 at ha
        rw [inner_neg_left]
        exact neg_eq_iff_add_eq_zero.mpr ha
      have hv_inner : ⟪v, u.snd⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' T†.domain v).mp hv u.snd hu2_dom
      rw [WithLp.prod_inner_apply]
      simp [hv_inner]
    have hv_in_W : WithLp.toLp 2 ((0 : H₁), v) ∈ W := by
      have hWW : Wᗮᗮ = W := by
        rw [Submodule.orthogonal_orthogonal_eq_closure, hW_closed.submodule_topologicalClosure_eq]
      rwa [← hWW]
    have hv_graph : ((0 : H₁), v) ∈ T.graph := hv_in_W
    exact T.graph_fst_eq_zero_snd hv_graph rfl
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    h_orth, Submodule.bot_orthogonal_eq_top]

/-- Complete Part (b) package for a closed densely defined linear operator `T : H₁ →ₗ.[ℂ] H₂`. -/
theorem closed_densely_defined_adjoint_facts {T : H₁ →ₗ.[ℂ] H₂}
    (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H₁)) :
    IsClosed (T.ker : Set H₁) ∧
    T.adjoint.IsClosed ∧
    Dense (T.adjoint.domain : Set H₂) ∧
    (∀ y : H₂, y ∈ T.adjoint.domain ↔ BoundedOnDomain T y) :=
  ⟨isClosed_ker_of_isClosed hclosed,
    adjoint_isClosed_of_dense hdense,
    dense_adjoint_domain_of_isClosed hclosed,
    mem_adjoint_domain_iff_bounded T⟩

end ClosedOperators

/-! ## 3. Part (c): Orthogonal projection and unique orthogonal decomposition -/

section OrthogonalDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded orthogonal projection `P : H →L[ℂ] H` onto a closed subspace `E : Submodule ℂ H`. -/
noncomputable def proj (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) : H →L[ℂ] H :=
  letI : CompleteSpace E := hE.completeSpace_coe
  E.starProjection

theorem proj_mem (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    proj E hE x ∈ E := by
  have : CompleteSpace E := hE.completeSpace_coe
  exact Submodule.starProjection_apply_mem E x

theorem sub_proj_mem_orthogonal (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    x - proj E hE x ∈ Eᗮ := by
  have : CompleteSpace E := hE.completeSpace_coe
  exact Submodule.sub_starProjection_mem_orthogonal x

theorem inner_sub_proj_eq_zero (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H)
    {e : H} (he : e ∈ E) :
    ⟪e, x - proj E hE x⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal E (x - proj E hE x)).mp (sub_proj_mem_orthogonal E hE x) e he

theorem inner_sub_proj_eq_zero_left (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H)
    {e : H} (he : e ∈ E) :
    ⟪x - proj E hE x, e⟫_ℂ = 0 := by
  have : CompleteSpace E := hE.completeSpace_coe
  exact Submodule.starProjection_inner_eq_zero x e he

theorem firstSlotInner_sub_proj_eq_zero (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H)
    {e : H} (he : e ∈ E) :
    firstSlotInner (x - proj E hE x) e = 0 :=
  inner_sub_proj_eq_zero E hE x he

theorem proj_add_sub_proj (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    x = proj E hE x + (x - proj E hE x) :=
  (add_sub_cancel _ _).symm

theorem proj_unique {E : Submodule ℂ H} (hE : IsClosed (E : Set H)) {x p q : H}
    (hp : p ∈ E) (hq : q ∈ Eᗮ) (hx : x = p + q) :
    p = proj E hE x ∧ q = x - proj E hE x := by
  have : CompleteSpace E := hE.completeSpace_coe
  have hp_eq : proj E hE x = p := Submodule.eq_starProjection_of_mem_orthogonal' hp hq hx
  refine ⟨hp_eq.symm, ?_⟩
  rw [hp_eq, hx, add_sub_cancel_left]

theorem proj_eq_starProjection (E : Submodule ℂ H) (hE : IsClosed (E : Set H))
    [E.HasOrthogonalProjection] :
    proj E hE = E.starProjection := by
  ext x
  exact (Submodule.eq_starProjection_of_mem_orthogonal (proj_mem E hE x)
    (sub_proj_mem_orthogonal E hE x)).symm

theorem proj_eq_self_iff (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    proj E hE x = x ↔ x ∈ E := by
  have : CompleteSpace E := hE.completeSpace_coe
  exact Submodule.starProjection_eq_self_iff

theorem proj_idempotent (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    proj E hE (proj E hE x) = proj E hE x :=
  (proj_eq_self_iff E hE _).mpr (proj_mem E hE x)

theorem norm_proj_le (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    ‖proj E hE x‖ ≤ ‖x‖ := by
  have : CompleteSpace E := hE.completeSpace_coe
  simpa [proj] using Submodule.norm_starProjection_apply_le E x

theorem norm_sq_eq_norm_sq_proj_add (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    ‖x‖ ^ 2 = ‖proj E hE x‖ ^ 2 + ‖x - proj E hE x‖ ^ 2 := by
  have hinner : ⟪proj E hE x, x - proj E hE x⟫_ℂ = 0 :=
    inner_sub_proj_eq_zero E hE x (proj_mem E hE x)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (proj E hE x) (x - proj E hE x) hinner
  simpa [sq, add_sub_cancel] using hpyth

/-- Orthogonal decomposition theorem for a closed subspace `E` of a complex Hilbert space `H`:
there exists a bounded `ℂ`-linear projection `P : H →L[ℂ] H` such that every `x : H` decomposes
uniquely as `x = P x + (x - P x)` with `P x ∈ E` and `x - P x ∈ Eᗮ`. -/
theorem orthogonal_decomposition (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) :
    ∃ P : H →L[ℂ] H,
      ∀ x : H,
        P x ∈ E ∧
        x - P x ∈ Eᗮ ∧
        x = P x + (x - P x) ∧
        ∀ p q : H, p ∈ E → q ∈ Eᗮ → x = p + q → p = P x ∧ q = x - P x :=
  ⟨proj E hE, fun x =>
    ⟨proj_mem E hE x, sub_proj_mem_orthogonal E hE x, proj_add_sub_proj E hE x,
      fun _ _ hp hq hx => proj_unique hE hp hq hx⟩⟩

end OrthogonalDecomposition

end Catlin.Standard.Calculus.W9Hilbert

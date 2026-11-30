import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.Calculus.Grassmannian

Shared library infrastructure for the foundational leaf `found:grassmannian`
(`Catlin.Cited.grassmannian` in `Catlin/Cited/Grassmannian.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Manifold Topology InnerProductSpace
open Catlin Catlin.C87.W6

namespace Catlin.Standard.Calculus.Grassmannian

/-! ### 1. Orthogonal projection formula, operator inversion, and `Gr` transport -/

section LinearProjection

/-- `Gr.toProj` induces the topology on `Gr m n`. -/
theorem continuous_toProj {m n : ℕ} : Continuous (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n) :=
  continuous_iff_le_induced.mpr le_rfl

/-- A map `f : X → Gr m n` is continuous on `s` iff `x ↦ (f x).toProj` is continuous on `s`. -/
theorem continuousOn_gr_iff {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → Gr m n} {s : Set X} :
    ContinuousOn f s ↔ ContinuousOn (fun x => (f x).toProj) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  exact ⟨fun h => continuous_toProj.comp h, fun h => continuous_induced_rng.mpr h⟩

/-- A map `f : X → Gr m n` is continuous iff `x ↦ (f x).toProj` is continuous. -/
theorem continuous_gr_iff {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → Gr m n} :
    Continuous f ↔ Continuous (fun x => (f x).toProj) := by
  simp only [← continuousOn_univ, continuousOn_gr_iff]

/-- In finite-dimensional complex inner product spaces, `B : E →L[ℂ] F` is injective iff
`B† ∘L B` is invertible (`IsInvertible`). -/
theorem isInvertible_adjoint_comp_iff_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (B : E →L[ℂ] F) :
    (B.adjoint ∘L B).IsInvertible ↔ Function.Injective B := by
  constructor
  · intro ⟨e, he⟩ x₁ x₂ hx
    have hcomp : (B.adjoint ∘L B) (x₁ - x₂) = 0 := by
      simp [map_sub, hx]
    rw [← he] at hcomp
    have hx0 : x₁ - x₂ = 0 := e.injective (by simpa using hcomp)
    exact sub_eq_zero.mp hx0
  · intro hB
    have hinj : Function.Injective (B.adjoint ∘L B).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have h0 : ⟪(B.adjoint ∘L B) x, x⟫_ℂ = 0 := by
        have hx' : (B.adjoint ∘L B) x = 0 := hx
        simp [hx']
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_zero] at h0
      exact hB (by simpa using h0)
    have hbij : Function.Bijective (B.adjoint ∘L B).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : E ≃L[ℂ] E :=
      (LinearEquiv.ofBijective (B.adjoint ∘L B).toLinearMap hbij).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun _ => rfl⟩

/-- In finite-dimensional complex inner product spaces, `T : E →L[ℂ] F` is surjective iff
`T ∘L T†` is invertible (`IsInvertible`). -/
theorem isInvertible_comp_adjoint_iff_surjective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →L[ℂ] F) :
    (T ∘L T.adjoint).IsInvertible ↔ Function.Surjective T := by
  constructor
  · rintro ⟨e, he⟩ y
    refine ⟨T.adjoint (e.symm y), ?_⟩
    have h1 : (T ∘L T.adjoint) (e.symm y) = y := by
      rw [← he]
      simp
    simpa [ContinuousLinearMap.comp_apply] using h1
  · intro hT
    have hinj_adj : Function.Injective T.adjoint := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      obtain ⟨x, rfl⟩ := hT y
      rw [← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left]
    have hcomp_inj : Function.Injective (T ∘L T.adjoint) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have h0 : ⟪(T ∘L T.adjoint) y, y⟫_ℂ = 0 := by simp [hy]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_zero] at h0
      exact hinj_adj (by simpa using h0)
    have hbij : Function.Bijective (T ∘L T.adjoint).toLinearMap :=
      ⟨hcomp_inj, LinearMap.injective_iff_surjective.mp hcomp_inj⟩
    let e : F ≃L[ℂ] F :=
      (LinearEquiv.ofBijective (T ∘L T.adjoint).toLinearMap hbij).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun _ => rfl⟩

/-- The set of injective continuous linear maps between finite-dimensional complex inner product
spaces is open. -/
theorem isOpen_setOf_injective_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    IsOpen {B : E →L[ℂ] F | Function.Injective B} := by
  have heq : {B : E →L[ℂ] F | Function.Injective B} =
      (fun B : E →L[ℂ] F => B.adjoint ∘L B) ⁻¹' {T : E →L[ℂ] E | T.IsInvertible} := by
    ext B
    exact (isInvertible_adjoint_comp_iff_injective B).symm
  rw [heq]
  have hcont : Continuous (fun B : E →L[ℂ] F => B.adjoint ∘L B) :=
    ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hcont

/-- The set of surjective continuous linear maps between finite-dimensional complex inner product
spaces is open. -/
theorem isOpen_setOf_surjective_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    IsOpen {T : E →L[ℂ] F | Function.Surjective T} := by
  have heq : {T : E →L[ℂ] F | Function.Surjective T} =
      (fun T : E →L[ℂ] F => T ∘L T.adjoint) ⁻¹' {A : F →L[ℂ] F | A.IsInvertible} := by
    ext T
    exact (isInvertible_comp_adjoint_iff_surjective T).symm
  rw [heq]
  have hcont : Continuous (fun T : E →L[ℂ] F => T ∘L T.adjoint) :=
    continuous_id.clm_comp ContinuousLinearMap.adjoint.continuous
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hcont

/-- Explicit orthogonal projection formula onto the range of an injective `B : E →L[ℂ] F`:
`(range B).starProjection = B ∘L (B† ∘L B).inverse ∘L B†`. -/
theorem starProjection_range_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {B : E →L[ℂ] F} (hB : Function.Injective B) :
    (LinearMap.range B.toLinearMap).starProjection =
      B ∘L (B.adjoint ∘L B).inverse ∘L B.adjoint := by
  have hinv : (B.adjoint ∘L B).IsInvertible :=
    (isInvertible_adjoint_comp_iff_injective B).mpr hB
  obtain ⟨e, he⟩ := hinv
  have hinv_eq : (B.adjoint ∘L B).inverse = e.symm := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.ext fun u => ?_
  have hmem : B ((B.adjoint ∘L B).inverse (B.adjoint u)) ∈ LinearMap.range B.toLinearMap :=
    ⟨(B.adjoint ∘L B).inverse (B.adjoint u), rfl⟩
  have horth : ∀ w ∈ LinearMap.range B.toLinearMap,
      ⟪u - B ((B.adjoint ∘L B).inverse (B.adjoint u)), w⟫_ℂ = 0 := by
    rintro w ⟨x, rfl⟩
    change ⟪u - B ((B.adjoint ∘L B).inverse (B.adjoint u)), B x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, hinv_eq]
    have hx : B.adjoint (B ((e.symm : E →L[ℂ] E) (B.adjoint u))) =
        (e : E →L[ℂ] E) (e.symm (B.adjoint u)) := by
      have hcomp := congrArg (fun T : E →L[ℂ] E => T (e.symm (B.adjoint u))) he
      simpa [ContinuousLinearMap.comp_apply] using hcomp.symm
    rw [hx]
    simp
  have hproj := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  simpa [ContinuousLinearMap.comp_apply] using hproj

/-- Continuity of `B ↦ (range B).starProjection` on the open set of injective maps `E →L[ℂ] F`. -/
theorem continuousOn_starProjection_range {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    ContinuousOn
      (fun B : E →L[ℂ] F => (LinearMap.range B.toLinearMap).starProjection)
      {B : E →L[ℂ] F | Function.Injective B} := by
  have heq : Set.EqOn
      (fun B : E →L[ℂ] F => (LinearMap.range B.toLinearMap).starProjection)
      (fun B : E →L[ℂ] F => B ∘L (B.adjoint ∘L B).inverse ∘L B.adjoint)
      {B : E →L[ℂ] F | Function.Injective B} := fun _ hB => starProjection_range_eq hB
  refine ContinuousOn.congr ?_ heq
  intro B hB
  have hinv : (B.adjoint ∘L B).IsInvertible :=
    (isInvertible_adjoint_comp_iff_injective B).mpr hB
  have h1 : ContinuousAt (fun T : E →L[ℂ] E => T.inverse) (B.adjoint ∘L B) :=
    (hinv.contDiffAt_map_inverse (𝕜 := ℂ) (n := ω)).continuousAt
  have h2 : ContinuousAt (fun X : E →L[ℂ] F => X.adjoint ∘L X) B :=
    (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id).continuousAt
  have h3 : ContinuousAt (fun X : E →L[ℂ] F => (X.adjoint ∘L X).inverse) B :=
    ContinuousAt.comp (g := fun T : E →L[ℂ] E => T.inverse) (f := fun X : E →L[ℂ] F => X.adjoint ∘L X) h1 h2
  have h4 : ContinuousAt (fun X : E →L[ℂ] F => (X.adjoint ∘L X).inverse ∘L X.adjoint) B :=
    h3.clm_comp ContinuousLinearMap.adjoint.continuous.continuousAt
  exact (continuousAt_id.clm_comp h4).continuousWithinAt

/-- Continuity of `f : X → Gr m n` on `s` when `(f x).subspace = range (B x)` for a continuous
family `B` of injective linear maps `E →L[ℂ] Cn n`. -/
theorem continuousOn_gr_of_range {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m n : ℕ} {f : X → Gr m n} {B : X → E →L[ℂ] Cn n} {s : Set X}
    (hB_cont : ContinuousOn B s)
    (hB_inj : ∀ x ∈ s, Function.Injective (B x))
    (h_range : ∀ x ∈ s, (f x).subspace = LinearMap.range (B x).toLinearMap) :
    ContinuousOn f s := by
  rw [continuousOn_gr_iff]
  have heq : Set.EqOn (fun x => (f x).toProj)
      (fun x => (LinearMap.range (B x).toLinearMap).starProjection) s := by
    intro x hx
    change subspaceProj (f x).subspace = _
    rw [h_range x hx]
    rfl
  refine ContinuousOn.congr ?_ heq
  exact continuousOn_starProjection_range.comp hB_cont fun x hx => hB_inj x hx

/-- Core analyticity lemma for chart transitions and biholomorphisms:
if `B : X → E →L[ℂ] F` is `ContDiffOn ℂ k` on `s` and `π₁ ∘L B x` is invertible on `s`, then
`x ↦ (π₂ ∘L B x) ∘L (π₁ ∘L B x).inverse` is `ContDiffOn ℂ k` on `s`. -/
theorem contDiffOn_clm_comp_inverse {X E F G₁ G₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    {k : ℕ∞ω} {B : X → E →L[ℂ] F} {s : Set X}
    (hB : ContDiffOn ℂ k B s) (π₁ : F →L[ℂ] G₁) (π₂ : F →L[ℂ] G₂)
    (hinv : ∀ x ∈ s, (π₁ ∘L B x).IsInvertible) :
    ContDiffOn ℂ k (fun x => (π₂ ∘L B x) ∘L (π₁ ∘L B x).inverse) s := by
  have hB₁ : ContDiffOn ℂ k (fun x => π₁ ∘L B x) s :=
    contDiffOn_const.clm_comp hB
  have hB₂ : ContDiffOn ℂ k (fun x => π₂ ∘L B x) s :=
    contDiffOn_const.clm_comp hB
  have hinv_cd : ContDiffOn ℂ k (fun x => (π₁ ∘L B x).inverse) s := by
    intro x hx
    exact ((hinv x hx).contDiffAt_map_inverse (𝕜 := ℂ) (n := k)).comp_contDiffWithinAt x (hB₁ x hx)
  exact hB₂.clm_comp hinv_cd

/-- Subspace inclusion in terms of orthogonal projections:
`S₁ ≤ S₂ ↔ S₂.starProjection ∘L S₁.starProjection = S₁.starProjection`. -/
theorem subspace_le_iff_starProjection_comp {n : ℕ} (S₁ S₂ : Submodule ℂ (Cn n)) :
    S₁ ≤ S₂ ↔ S₂.starProjection ∘L S₁.starProjection = S₁.starProjection := by
  constructor
  · intro hle
    refine ContinuousLinearMap.ext fun x => ?_
    have hmem : S₁.starProjection x ∈ S₂ := hle (Submodule.starProjection_apply_mem S₁ x)
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  · intro hcomp x hx
    have h1 : S₁.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
    have h2 : S₂.starProjection (S₁.starProjection x) = S₁.starProjection x :=
      congrArg (fun T : Cn n →L[ℂ] Cn n => T x) hcomp
    rw [h1] at h2
    exact Submodule.starProjection_eq_self_iff.mp h2

/-- A continuous injective frame `ℂ^j → ℂⁿ` with range a given plane `W : Gr j n`. -/
theorem exists_frame {j n : ℕ} (W : Gr j n) :
    ∃ B : Cn j →L[ℂ] Cn n, Function.Injective B ∧
      LinearMap.range B.toLinearMap = W.subspace := by
  let e : Cn j ≃L[ℂ] W.subspace :=
    (LinearEquiv.ofFinrankEq (Cn j) W.subspace (by simp [Cn, W.finrank_eq])).toContinuousLinearEquiv
  refine ⟨W.subspace.subtypeL.comp e.toContinuousLinearMap,
    Subtype.val_injective.comp e.injective, ?_⟩
  ext z
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  constructor
  · rintro ⟨u, rfl⟩; exact (e u).2
  · intro hz; exact ⟨e.symm ⟨z, hz⟩, by simp⟩

/-- `Gr.toProj` is an isometry (the metric on `Gr m n` is induced by it). -/
theorem isometry_toProj {m n : ℕ} : Isometry (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem toProj_eq {m n : ℕ} (S : Gr m n) : S.toProj = S.subspace.starProjection := rfl

end LinearProjection

/-! ### 2. Transport of planes by linear automorphisms -/

section Transport

/-- Image `Λ S` of a plane under a linear automorphism `Λ` of `ℂⁿ`. -/
noncomputable def grMap {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (S : Gr m n) : Gr m n where
  subspace := S.subspace.map (Λ.toLinearEquiv : Cn n →ₗ[ℂ] Cn n)
  finrank_eq := by
    rw [LinearEquiv.finrank_map_eq Λ.toLinearEquiv S.subspace, S.finrank_eq]

theorem grMap_subspace {m n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (S : Gr m n) :
    (grMap Λ S).subspace = S.subspace.map (Λ.toLinearEquiv : Cn n →ₗ[ℂ] Cn n) := rfl

theorem grMap_of_forall_eq {m n : ℕ} {Λ : Cn n ≃L[ℂ] Cn n} (hΛ : ∀ x, Λ x = x) (S : Gr m n) :
    grMap Λ S = S := by
  have hlin : (Λ.toLinearEquiv : Cn n →ₗ[ℂ] Cn n) = LinearMap.id :=
    LinearMap.ext fun x => hΛ x
  apply Gr.ext
  rw [grMap_subspace, hlin, Submodule.map_id]

/-- If `Λ` depends continuously on a parameter, so does the image plane `Λ W`. -/
theorem continuousOn_grMap {X : Type*} [TopologicalSpace X] {j n : ℕ}
    {Λ : X → Cn n ≃L[ℂ] Cn n} {T : X → Cn n →L[ℂ] Cn n} {s : Set X}
    (hT : ContinuousOn T s) (hΛT : ∀ x ∈ s, ∀ v, Λ x v = T x v) (W : Gr j n) :
    ContinuousOn (fun x => grMap (Λ x) W) s := by
  obtain ⟨B, hB_inj, hB_range⟩ := exists_frame W
  refine continuousOn_gr_of_range (B := fun x => T x ∘L B) ?_ ?_ ?_
  · exact hT.clm_comp continuousOn_const
  · intro x hx u₁ u₂ hu
    apply hB_inj
    apply (Λ x).injective
    simpa [hΛT x hx] using hu
  · intro x hx
    rw [grMap_subspace, ← hB_range]
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hΛT x hx _).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨B u, ⟨u, rfl⟩, hΛT x hx _⟩

/-- The operator `P ∘ P₀ + (1 - P) ∘ (1 - P₀)`; for orthogonal projections `P₀, P` it maps
`range P₀` into `range P`, and it equals `1` when `P = P₀`. -/
noncomputable def transportOp {n : ℕ} (P₀ P : Cn n →L[ℂ] Cn n) : Cn n →L[ℂ] Cn n :=
  P * P₀ + (1 - P) * (1 - P₀)

theorem transportOp_self {n : ℕ} {P : Cn n →L[ℂ] Cn n} (h : IsIdempotentElem P) :
    transportOp P P = 1 := by
  have h' : P * P = P := h.eq
  simp only [transportOp, sub_mul, mul_sub, one_mul, mul_one, h']
  abel

theorem transportOp_apply_of_fixed {n : ℕ} {P₀ P : Cn n →L[ℂ] Cn n} {x : Cn n}
    (hx : P₀ x = x) : transportOp P₀ P x = P x := by
  simp [transportOp, ContinuousLinearMap.mul_apply, hx]

theorem continuous_transportOp {n : ℕ} (P₀ : Cn n →L[ℂ] Cn n) :
    Continuous (fun P : Cn n →L[ℂ] Cn n => transportOp P₀ P) := by
  unfold transportOp
  fun_prop

/-- The automorphism induced by `transportOp` when it is invertible (the identity otherwise). -/
noncomputable def transportEquiv {n : ℕ} (P₀ P : Cn n →L[ℂ] Cn n) : Cn n ≃L[ℂ] Cn n := by
  classical
  exact if h : (transportOp P₀ P).IsInvertible then h.choose
    else ContinuousLinearEquiv.refl ℂ (Cn n)

theorem transportEquiv_apply {n : ℕ} {P₀ P : Cn n →L[ℂ] Cn n}
    (h : (transportOp P₀ P).IsInvertible) (x : Cn n) :
    transportEquiv P₀ P x = transportOp P₀ P x := by
  classical
  have h1 : transportEquiv P₀ P = h.choose := by
    unfold transportEquiv
    simp only [dif_pos h]
  rw [h1]
  exact congrArg (fun T : Cn n →L[ℂ] Cn n => T x) h.choose_spec

/-- Local transport: near `S₀ : Gr m n` there are automorphisms `Λ S` with `Λ S₀ = id`,
`Λ S (S₀) = S`, and `S ↦ Λ S (W)` continuous at `S₀` for every plane `W`. -/
theorem exists_local_transport {m n : ℕ} (S₀ : Gr m n) :
    ∃ Λ : Gr m n → (Cn n ≃L[ℂ] Cn n),
      (∀ x, Λ S₀ x = x) ∧
      (∀ᶠ S in 𝓝 S₀, grMap (Λ S) S₀ = S) ∧
      ∀ {j : ℕ} (W : Gr j n), ContinuousAt (fun S => grMap (Λ S) W) S₀ := by
  let T : Gr m n → Cn n →L[ℂ] Cn n := fun S => transportOp S₀.toProj S.toProj
  have hT : Continuous T := (continuous_transportOp _).comp continuous_toProj
  have hidem : IsIdempotentElem S₀.toProj := S₀.subspace.isIdempotentElem_starProjection
  have hT₀ : T S₀ = 1 := transportOp_self hidem
  let V : Set (Gr m n) := T ⁻¹' {x | x.IsInvertible}
  have hVo : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hT
  have hS₀V : S₀ ∈ V := by
    change (T S₀).IsInvertible; rw [hT₀]; exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
  refine ⟨fun S => transportEquiv S₀.toProj S.toProj, ?_, ?_, ?_⟩
  · intro x
    have hu : (T S₀).IsInvertible := hS₀V
    rw [transportEquiv_apply hu]
    change T S₀ x = x
    rw [hT₀]; rfl
  · filter_upwards [hVo.mem_nhds hS₀V] with S hS
    apply Gr.ext
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      change transportEquiv S₀.toProj S.toProj x ∈ S.subspace
      rw [transportEquiv_apply hS]
      have hfix : S₀.toProj x = x := Submodule.starProjection_eq_self_iff.mpr hx
      rw [transportOp_apply_of_fixed hfix]
      exact Submodule.starProjection_apply_mem S.subspace x
    · rw [(grMap _ S₀).finrank_eq, S.finrank_eq]
  · intro j W
    have hon : ContinuousOn (fun S => grMap (transportEquiv S₀.toProj S.toProj) W) V :=
      continuousOn_grMap hT.continuousOn (fun S hS v => transportEquiv_apply hS v) W
    exact hon.continuousAt (hVo.mem_nhds hS₀V)

/-- Local sections give open maps. -/
theorem isOpenMap_of_local_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y}
    (h : ∀ x, ∃ g : Y → X, ContinuousAt g (f x) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y) :
    IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x => ?_
  obtain ⟨g, hgc, hgx, hfg⟩ := h x
  intro s hs
  have hs' : f ⁻¹' s ∈ 𝓝 (g (f x)) := by rw [hgx]; exact hs
  have h1 : g ⁻¹' (f ⁻¹' s) ∈ 𝓝 (f x) := hgc hs'
  filter_upwards [h1, hfg] with y hy hy'
  rw [← hy']
  exact hy

/-- Every plane is the image of the standard plane under a linear automorphism. -/
theorem exists_grMap_stdPlane {m n : ℕ} (hm : m ≤ n) (S : Gr m n) :
    ∃ Λ : Cn n ≃L[ℂ] Cn n, grMap Λ (Gr.stdPlane hm) = S := by
  set P := (Gr.stdPlane hm).subspace with hPdef
  have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  have hP1 := Submodule.finrank_add_finrank_orthogonal P
  have hS1 := Submodule.finrank_add_finrank_orthogonal S.subspace
  have hPm : Module.finrank ℂ P = m := (Gr.stdPlane hm).finrank_eq
  have hSm := S.finrank_eq
  let e1 : P ≃ₗ[ℂ] S.subspace := LinearEquiv.ofFinrankEq _ _ (by rw [hPm, hSm])
  let e2 : (Pᗮ : Submodule ℂ (Cn n)) ≃ₗ[ℂ] (S.subspaceᗮ : Submodule ℂ (Cn n)) :=
    LinearEquiv.ofFinrankEq _ _ (by omega)
  have hPc : IsCompl P Pᗮ := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  have hSc : IsCompl S.subspace S.subspaceᗮ :=
    Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  let Λ₀ : Cn n ≃ₗ[ℂ] Cn n :=
    (Submodule.prodEquivOfIsCompl P Pᗮ hPc).symm.trans
      ((e1.prodCongr e2).trans (Submodule.prodEquivOfIsCompl S.subspace S.subspaceᗮ hSc))
  refine ⟨Λ₀.toContinuousLinearEquiv, ?_⟩
  apply Gr.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (Submodule.prodEquivOfIsCompl P Pᗮ hPc).symm x = (⟨x, hx⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left P Pᗮ hPc ⟨x, hx⟩
    change Λ₀ x ∈ S.subspace
    simp only [Λ₀, LinearEquiv.trans_apply, hx', LinearEquiv.prodCongr_apply, map_zero,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact (e1 ⟨x, hx⟩).2
  · rw [(grMap _ _).finrank_eq, S.finrank_eq]

/-- `{(S₁, S₂) | S₁ ≤ S₂}` is closed in `Gr a n × Gr b n`. -/
theorem isClosed_setOf_le {a b n : ℕ} :
    IsClosed {p : Gr a n × Gr b n | p.1.subspace ≤ p.2.subspace} := by
  have heq : {p : Gr a n × Gr b n | p.1.subspace ≤ p.2.subspace} =
      {p | p.2.toProj ∘L p.1.toProj = p.1.toProj} := by
    ext p
    exact subspace_le_iff_starProjection_comp p.1.subspace p.2.subspace
  rw [heq]
  exact isClosed_eq ((continuous_toProj.comp continuous_snd).clm_comp
    (continuous_toProj.comp continuous_fst)) (continuous_toProj.comp continuous_fst)

end Transport

/-! ### 3. Compactness of `Gr m n` -/

section Compact

theorem trace_starProjection {n : ℕ} (K : Submodule ℂ (Cn n)) :
    LinearMap.trace ℂ (Cn n) (K.starProjection : Cn n →ₗ[ℂ] Cn n) = (Module.finrank ℂ K : ℂ) :=
  LinearMap.IsProj.trace
    ⟨fun x => K.starProjection_apply_mem x, fun x hx => K.starProjection_eq_self_iff.mpr hx⟩

theorem range_toProj {m n : ℕ} :
    Set.range (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n) =
      {p : Cn n →L[ℂ] Cn n | p * p = p ∧ star p = p ∧
        LinearMap.trace ℂ (Cn n) (p : Cn n →ₗ[ℂ] Cn n) = (m : ℂ)} := by
  ext p
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.subspace.isIdempotentElem_starProjection.eq,
      (isSelfAdjoint_starProjection S.subspace).star_eq, ?_⟩
    rw [toProj_eq, trace_starProjection, S.finrank_eq]
  · rintro ⟨h1, h2, h3⟩
    have hsp : IsStarProjection p := ⟨h1, h2⟩
    obtain ⟨_, hp⟩ := isStarProjection_iff_eq_starProjection_range.mp hsp
    have hfin : Module.finrank ℂ (LinearMap.range (p : Cn n →ₗ[ℂ] Cn n)) = m := by
      have h4 := trace_starProjection (LinearMap.range (p : Cn n →ₗ[ℂ] Cn n))
      have h5 : (LinearMap.range (p : Cn n →ₗ[ℂ] Cn n)).starProjection = p := hp.symm
      rw [h5, h3] at h4
      exact_mod_cast h4.symm
    exact ⟨⟨LinearMap.range (p : Cn n →ₗ[ℂ] Cn n), hfin⟩, hp.symm⟩

instance compactSpace_gr (m n : ℕ) : CompactSpace (Gr m n) := by
  have hcl : IsClosed (Set.range (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n)) := by
    rw [range_toProj]
    simp only [Set.setOf_and]
    have htr : Continuous (fun p : Cn n →L[ℂ] Cn n =>
        LinearMap.trace ℂ (Cn n) (p : Cn n →ₗ[ℂ] Cn n)) :=
      ((LinearMap.trace ℂ (Cn n)).comp
        (ContinuousLinearMap.coeLM ℂ :
          (Cn n →L[ℂ] Cn n) →ₗ[ℂ] (Cn n →ₗ[ℂ] Cn n))).continuous_of_finiteDimensional
    exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      ((isClosed_eq (ContinuousLinearMap.adjoint.continuous.congr fun p => (ContinuousLinearMap.star_eq_adjoint p).symm) continuous_id).inter (isClosed_eq htr continuous_const))
  have hbd : Bornology.IsBounded (Set.range (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n)) := by
    refine (Metric.isBounded_closedBall (x := (0 : Cn n →L[ℂ] Cn n)) (r := 1)).subset ?_
    rintro _ ⟨S, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Submodule.starProjection_norm_le S.subspace
  have hK : IsCompact (Set.range (Gr.toProj : Gr m n → Cn n →L[ℂ] Cn n)) :=
    Metric.isCompact_of_isClosed_isBounded hcl hbd
  refine ⟨?_⟩
  rw [isometry_toProj.isEmbedding.isInducing.isCompact_iff, Set.image_univ]
  exact hK

end Compact


/-! ### 4. Flag spaces -/

section Flags

/-- Flag space `Fl = {(S_1, …, S_d) : S_k ∈ Gr(k, n), S_1 ⊂ ⋯ ⊂ S_d}`, indexed by `k : Fin d`
(`S_{k+1} ∈ Gr(k + 1, n)`), with the subspace topology of the product. -/
def FlagSpace (d n : ℕ) : Type :=
  {S : (k : Fin d) → Gr (k.val + 1) n //
    ∀ (k : Fin d) (hk : k.val + 1 < d), (S k).subspace ≤ (S ⟨k.val + 1, hk⟩).subspace}

noncomputable instance instTopologicalSpaceFlagSpace (d n : ℕ) :
    TopologicalSpace (FlagSpace d n) :=
  instTopologicalSpaceSubtype

/-- The projection `p_{k+1} : Fl → Gr(k + 1, n)`. -/
def flagProj {d n : ℕ} (k : Fin d) (F : FlagSpace d n) : Gr (k.val + 1) n := F.1 k

/-- Image of a flag under a linear automorphism. -/
noncomputable def flagMap {d n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (F : FlagSpace d n) : FlagSpace d n :=
  ⟨fun k => grMap Λ (F.1 k), fun k hk => Submodule.map_mono (F.2 k hk)⟩

/-- The standard flag `span(e_0) ⊂ span(e_0, e_1) ⊂ ⋯`. -/
noncomputable def stdFlag {d n : ℕ} (hd : d ≤ n) : FlagSpace d n :=
  ⟨fun k => Gr.stdPlane (by have := k.isLt; omega), fun k hk => by
    change Submodule.span ℂ (Set.range fun i : Fin (k.val + 1) =>
        (Cn.e ⟨i.val, by omega⟩ : Cn n)) ≤
      Submodule.span ℂ (Set.range fun i : Fin (k.val + 1 + 1) =>
        (Cn.e ⟨i.val, by omega⟩ : Cn n))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩⟩

instance compactSpace_flagSpace (d n : ℕ) : CompactSpace (FlagSpace d n) := by
  have hcl : IsClosed {S : (k : Fin d) → Gr (k.val + 1) n |
      ∀ (k : Fin d) (hk : k.val + 1 < d), (S k).subspace ≤ (S ⟨k.val + 1, hk⟩).subspace} := by
    have heq : {S : (k : Fin d) → Gr (k.val + 1) n |
        ∀ (k : Fin d) (hk : k.val + 1 < d), (S k).subspace ≤ (S ⟨k.val + 1, hk⟩).subspace} =
        ⋂ (k : Fin d), ⋂ (hk : k.val + 1 < d),
          (fun S : (j : Fin d) → Gr (j.val + 1) n =>
            ((S k, S ⟨k.val + 1, hk⟩) : Gr (k.val + 1) n × Gr (k.val + 1 + 1) n)) ⁻¹'
            {p : Gr (k.val + 1) n × Gr (k.val + 1 + 1) n | p.1.subspace ≤ p.2.subspace} := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact isClosed_iInter fun k => isClosed_iInter fun hk =>
      isClosed_setOf_le.preimage ((continuous_apply k).prodMk (continuous_apply _))
  exact isCompact_iff_compactSpace.mp hcl.isCompact

theorem continuous_flagProj {d n : ℕ} (k : Fin d) :
    Continuous (flagProj k : FlagSpace d n → Gr (k.val + 1) n) :=
  (continuous_apply k).comp continuous_subtype_val

theorem isOpenMap_flagProj {d n : ℕ} (k : Fin d) :
    IsOpenMap (flagProj k : FlagSpace d n → Gr (k.val + 1) n) := by
  refine isOpenMap_of_local_sections fun F => ?_
  obtain ⟨Λ, hΛ0, hΛV, hΛc⟩ := exists_local_transport (F.1 k)
  refine ⟨fun S => flagMap (Λ S) F, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun S => (flagMap (Λ S) F).1) (F.1 k) :=
      continuousAt_pi.mpr fun j => hΛc (F.1 j)
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr hc
  · exact Subtype.ext (funext fun j => grMap_of_forall_eq hΛ0 _)
  · filter_upwards [hΛV] with S hS using hS

theorem surjective_flagProj {d n : ℕ} (hd : d ≤ n) (k : Fin d) :
    Function.Surjective (flagProj k : FlagSpace d n → Gr (k.val + 1) n) := by
  intro S
  obtain ⟨Λ, hΛ⟩ := exists_grMap_stdPlane (by have := k.isLt; omega) S
  exact ⟨flagMap Λ (stdFlag hd), hΛ⟩

end Flags

/-! ### 5. Incidence spaces -/

section Incidence

/-- Incidence space `{(R, L) ∈ Gr(d, n) × Gr(l, n) : R ⊂ L}`. -/
def IncidenceSpace (d l n : ℕ) : Type :=
  {p : Gr d n × Gr l n // p.1.subspace ≤ p.2.subspace}

noncomputable instance instTopologicalSpaceIncidenceSpace (d l n : ℕ) :
    TopologicalSpace (IncidenceSpace d l n) :=
  instTopologicalSpaceSubtype

instance compactSpace_incidenceSpace (d l n : ℕ) : CompactSpace (IncidenceSpace d l n) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_le (a := d) (b := l) (n := n)).isCompact

/-- First projection `(R, L) ↦ R`. -/
def incidenceFst {d l n : ℕ} (p : IncidenceSpace d l n) : Gr d n := p.1.1

/-- Second projection `(R, L) ↦ L`. -/
def incidenceSnd {d l n : ℕ} (p : IncidenceSpace d l n) : Gr l n := p.1.2

noncomputable def incidenceMap {d l n : ℕ} (Λ : Cn n ≃L[ℂ] Cn n) (p : IncidenceSpace d l n) :
    IncidenceSpace d l n :=
  ⟨(grMap Λ p.1.1, grMap Λ p.1.2), Submodule.map_mono p.2⟩

/-- Standard incidence pair `(stdPlane d, stdPlane l)`. -/
noncomputable def stdIncidence {d l n : ℕ} (hdl : d ≤ l) (hln : l ≤ n) :
    IncidenceSpace d l n :=
  ⟨(Gr.stdPlane (hdl.trans hln), Gr.stdPlane hln), by
    change Submodule.span ℂ (Set.range fun i : Fin d => (Cn.e ⟨i.val, by omega⟩ : Cn n)) ≤
      Submodule.span ℂ (Set.range fun i : Fin l => (Cn.e ⟨i.val, by omega⟩ : Cn n))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩⟩

theorem continuous_incidenceFst {d l n : ℕ} :
    Continuous (incidenceFst : IncidenceSpace d l n → Gr d n) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_incidenceSnd {d l n : ℕ} :
    Continuous (incidenceSnd : IncidenceSpace d l n → Gr l n) :=
  continuous_snd.comp continuous_subtype_val

theorem isOpenMap_incidenceFst {d l n : ℕ} :
    IsOpenMap (incidenceFst : IncidenceSpace d l n → Gr d n) := by
  refine isOpenMap_of_local_sections fun p => ?_
  obtain ⟨Λ, hΛ0, hΛV, hΛc⟩ := exists_local_transport p.1.1
  refine ⟨fun S => incidenceMap (Λ S) p, ?_, ?_, ?_⟩
  · exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
      ((hΛc p.1.1).prodMk (hΛc p.1.2))
  · exact Subtype.ext (Prod.ext (grMap_of_forall_eq hΛ0 _) (grMap_of_forall_eq hΛ0 _))
  · filter_upwards [hΛV] with S hS using hS

theorem isOpenMap_incidenceSnd {d l n : ℕ} :
    IsOpenMap (incidenceSnd : IncidenceSpace d l n → Gr l n) := by
  refine isOpenMap_of_local_sections fun p => ?_
  obtain ⟨Λ, hΛ0, hΛV, hΛc⟩ := exists_local_transport p.1.2
  refine ⟨fun S => incidenceMap (Λ S) p, ?_, ?_, ?_⟩
  · exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
      ((hΛc p.1.1).prodMk (hΛc p.1.2))
  · exact Subtype.ext (Prod.ext (grMap_of_forall_eq hΛ0 _) (grMap_of_forall_eq hΛ0 _))
  · filter_upwards [hΛV] with S hS using hS

theorem surjective_incidenceFst {d l n : ℕ} (hdl : d ≤ l) (hln : l ≤ n) :
    Function.Surjective (incidenceFst : IncidenceSpace d l n → Gr d n) := by
  intro R
  obtain ⟨Λ, hΛ⟩ := exists_grMap_stdPlane (hdl.trans hln) R
  exact ⟨incidenceMap Λ (stdIncidence hdl hln), hΛ⟩

theorem surjective_incidenceSnd {d l n : ℕ} (hdl : d ≤ l) (hln : l ≤ n) :
    Function.Surjective (incidenceSnd : IncidenceSpace d l n → Gr l n) := by
  intro L
  obtain ⟨Λ, hΛ⟩ := exists_grMap_stdPlane hln L
  exact ⟨incidenceMap Λ (stdIncidence hdl hln), hΛ⟩

end Incidence

/-! ### 6. Generic intersections `S ↦ S ∩ L` -/

section Intersection

theorem finrank_inf_eq_iff_sup_eq_top {s l n : ℕ} (S : Gr s n) (L : Gr l n) (h : n ≤ s + l) :
    Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n ↔
      S.subspace ⊔ L.subspace = ⊤ := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S.subspace L.subspace
  rw [S.finrank_eq, L.finrank_eq] at h1
  have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  have h2 := Submodule.finrank_le (S.subspace ⊔ L.subspace)
  rw [hn] at h2
  constructor
  · intro h3
    apply Submodule.eq_top_of_finrank_eq
    rw [hn]; omega
  · intro h3
    rw [h3, finrank_top, hn] at h1
    omega

theorem sup_eq_top_iff_injective {n : ℕ} (S L : Submodule ℂ (Cn n)) :
    S ⊔ L = ⊤ ↔ Function.Injective (S.starProjection + L.starProjection) := by
  rw [← Submodule.orthogonal_eq_bot_iff, ← Submodule.inf_orthogonal, injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    have hx' : x ∈ Sᗮ ⊓ Lᗮ := by
      have hre : RCLike.re ⟪(S.starProjection + L.starProjection) x, x⟫_ℂ = 0 := by
        rw [hx]; simp
      rw [ContinuousLinearMap.add_apply, inner_add_left, map_add,
        Submodule.re_inner_starProjection_eq_normSq,
        Submodule.re_inner_starProjection_eq_normSq] at hre
      have hp1 := sq_nonneg ‖S.orthogonalProjectionOnto x‖
      have hp2 := sq_nonneg ‖L.orthogonalProjectionOnto x‖
      have e1 : ‖S.orthogonalProjectionOnto x‖ ^ 2 = 0 := by linarith
      have e2 : ‖L.orthogonalProjectionOnto x‖ ^ 2 = 0 := by linarith
      refine ⟨(Submodule.starProjection_apply_eq_zero_iff S).mp ?_,
        (Submodule.starProjection_apply_eq_zero_iff L).mp ?_⟩
      · rw [Submodule.starProjection_apply]; simpa using e1
      · rw [Submodule.starProjection_apply]; simpa using e2
    rw [h] at hx'
    exact (Submodule.mem_bot ℂ).mp hx'
  · intro h
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxL⟩
    rw [Submodule.mem_bot]
    apply h
    simp [(Submodule.starProjection_apply_eq_zero_iff S).mpr hxS,
      (Submodule.starProjection_apply_eq_zero_iff L).mpr hxL]

theorem isOpen_setOf_finrank_inf {s l n : ℕ} (L : Gr l n) (h : n ≤ s + l) :
    IsOpen {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} := by
  have heq : {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} =
      (fun S : Gr s n => S.toProj + L.toProj) ⁻¹' {T | Function.Injective T} := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [finrank_inf_eq_iff_sup_eq_top S L h, sup_eq_top_iff_injective]
    rfl
  rw [heq]
  exact isOpen_setOf_injective_clm.preimage (continuous_toProj.add continuous_const)

/-- A map into a compact space with closed graph is continuous. -/
theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : IsClosed {p : X × Y | p.2 = f p.1}) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : f ⁻¹' C = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx; exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨h1, h2⟩, rfl⟩
      simp only [Set.mem_setOf_eq] at h1
      simp only [Set.mem_preimage] at h2 ⊢
      rw [← h1]; exact h2
  rw [hpre]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (hC.preimage continuous_snd))

theorem continuous_inf {s l n : ℕ} (L : Gr l n) :
    Continuous (fun S : {S : Gr s n // Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} =>
      (⟨S.1.subspace ⊓ L.subspace, S.2⟩ : Gr (s + l - n) n)) := by
  apply continuous_of_isClosed_graph
  have heq : {p : {S : Gr s n // Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} ×
        Gr (s + l - n) n | p.2 = ⟨p.1.1.subspace ⊓ L.subspace, p.1.2⟩} =
      {p | p.2.subspace ≤ p.1.1.subspace ∧ p.2.subspace ≤ L.subspace} := by
    ext ⟨S, R⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hR; rw [hR]; exact ⟨inf_le_left, inf_le_right⟩
    · rintro ⟨h1, h2⟩
      apply Gr.ext
      exact Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2) (by rw [R.finrank_eq, S.2])
  rw [heq, Set.setOf_and]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_setOf_le.preimage
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  · exact isClosed_setOf_le.preimage (continuous_snd.prodMk continuous_const)

/-- A surjective linear map onto a space of smaller dimension exists. -/
theorem exists_surjective_of_finrank_le {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (h : Module.finrank ℂ W ≤ Module.finrank ℂ V) :
    ∃ φ : V →ₗ[ℂ] W, Function.Surjective φ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : W →ₗ[ℂ] V, Function.Injective ψ := by
    refine Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le
      (Module.Basis.ofVectorSpace ℂ V).linearIndependent ?_
    rw [(Module.Basis.ofVectorSpace ℂ V).mk_eq_rank'', ← Module.finrank_eq_rank,
      ← Module.finrank_eq_rank]
    exact_mod_cast h
  obtain ⟨φ, hφ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hψ)
  exact ⟨φ, fun w => ⟨ψ w, by simpa using LinearMap.congr_fun hφ w⟩⟩

theorem dense_setOf_finrank_inf {s l n : ℕ} (L : Gr l n) (h : n ≤ s + l) :
    Dense {S : Gr s n | Module.finrank ℂ ↥(S.subspace ⊓ L.subspace) = s + l - n} := by
  intro S₀
  set K : Submodule ℂ (Cn n) := S₀.subspace ⊓ L.subspace with hK
  set C : Submodule ℂ (Cn n) := (S₀.subspace ⊔ L.subspace)ᗮ with hC
  have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S₀.subspace L.subspace
  have h2 := Submodule.finrank_add_finrank_orthogonal (S₀.subspace ⊔ L.subspace)
  rw [S₀.finrank_eq, L.finrank_eq] at h1
  have hCK : Module.finrank ℂ C ≤ Module.finrank ℂ K := by
    change Module.finrank ℂ ↥(S₀.subspace ⊔ L.subspace)ᗮ ≤
      Module.finrank ℂ ↥(S₀.subspace ⊓ L.subspace)
    omega
  obtain ⟨φ, hφ⟩ := exists_surjective_of_finrank_le hCK
  let M : Cn n →L[ℂ] Cn n :=
    C.subtypeL ∘L (LinearMap.toContinuousLinearMap φ) ∘L K.orthogonalProjectionOnto
  have hMC : ∀ x, M x ∈ C := fun x => (φ (K.orthogonalProjectionOnto x)).2
  have hKC : ∀ c ∈ C, K.orthogonalProjectionOnto c = 0 := by
    intro c hc
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.orthogonal_le (inf_le_left.trans le_sup_left) hc
  have hMM : ∀ x, M (M x) = 0 := by
    intro x
    change (C.subtype (φ (K.orthogonalProjectionOnto (M x)))) = 0
    rw [hKC _ (hMC x), map_zero, map_zero]
  have hMK : ∀ k : K, M k = φ k := by
    intro k
    change (C.subtype (φ (K.orthogonalProjectionOnto k))) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  let Λ : ℂ → Cn n ≃L[ℂ] Cn n := fun t =>
    ContinuousLinearEquiv.equivOfInverse (1 + t • M) (1 - t • M)
      (fun x => by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, hMM,
          smul_zero, add_zero]
        abel)
      (fun x => by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul, hMM,
          smul_zero, sub_zero]
        abel)
  have hΛ : ∀ t x, Λ t x = x + t • M x := fun t x => rfl
  have hcont : Continuous (fun t : ℂ => grMap (Λ t) S₀) := by
    have hT : Continuous (fun t : ℂ => (1 : Cn n →L[ℂ] Cn n) + t • M) := by fun_prop
    exact continuousOn_univ.mp
      (continuousOn_grMap (T := fun t : ℂ => (1 : Cn n →L[ℂ] Cn n) + t • M) hT.continuousOn
        (fun t _ v => rfl) S₀)
  have hS0 : grMap (Λ 0) S₀ = S₀ := grMap_of_forall_eq (fun x => by simp [hΛ]) S₀
  have htend : Filter.Tendsto (fun t : ℂ => grMap (Λ t) S₀) (𝓝[≠] 0) (𝓝 S₀) := by
    have h0 := hcont.tendsto 0
    rw [hS0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  show Module.finrank ℂ ↥((grMap (Λ t) S₀).subspace ⊓ L.subspace) = s + l - n
  rw [finrank_inf_eq_iff_sup_eq_top _ L h]
  set St := (grMap (Λ t) S₀).subspace with hSt
  have hmemSt : ∀ x ∈ S₀.subspace, x + t • M x ∈ St := by
    intro x hx
    rw [hSt, grMap_subspace]
    exact ⟨x, hx, (hΛ t x)⟩
  have hCle : C ≤ St ⊔ L.subspace := by
    intro c hc
    obtain ⟨k, hk⟩ := hφ ⟨c, hc⟩
    have hkS : (k : Cn n) ∈ S₀.subspace := (k.2 : (k : Cn n) ∈ K).1
    have hkL : (k : Cn n) ∈ L.subspace := (k.2 : (k : Cn n) ∈ K).2
    have hMk : M k = c := by rw [hMK, hk]
    have hc' : c = t⁻¹ • ((k + t • M k) - k) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul, hMk]
    rw [hc']
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_left (hmemSt _ hkS)) (Submodule.mem_sup_right hkL))
  have hSle : S₀.subspace ≤ St ⊔ L.subspace := by
    intro x hx
    have hx' : x = (x + t • M x) - t • M x := by abel
    rw [hx']
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (hmemSt x hx))
      (Submodule.smul_mem _ _ (hCle (hMC x)))
  have htop : (S₀.subspace ⊔ L.subspace) ⊔ C = ⊤ :=
    (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection).sup_eq_top
  rw [eq_top_iff, ← htop]
  exact sup_le (sup_le hSle le_sup_right) hCle

end Intersection


/-! ### 7. Graph charts and Zariski-closed sets -/

section Charts

/-- The graph map `P → ℂⁿ`, `p ↦ p + A p`, of `A : Hom(P, Q)`. -/
noncomputable def graphMap {n : ℕ} (P Q : Submodule ℂ (Cn n)) (A : P →L[ℂ] Q) : P →L[ℂ] Cn n :=
  P.subtypeL + Q.subtypeL ∘L A

theorem graphMap_apply {n : ℕ} (P Q : Submodule ℂ (Cn n)) (A : P →L[ℂ] Q) (p : P) :
    graphMap P Q A p = (p : Cn n) + (A p : Cn n) := rfl

theorem graphMap_injective {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : Disjoint P Q)
    (A : P →L[ℂ] Q) : Function.Injective (graphMap P Q A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [graphMap_apply] at hp
  have hpQ : (p : Cn n) ∈ Q := by
    have hneg : (p : Cn n) = -(A p : Cn n) := eq_neg_of_add_eq_zero_left hp
    rw [hneg]; exact Q.neg_mem (A p).2
  have h0 : (p : Cn n) = 0 := (Submodule.disjoint_def.mp hPQ) _ p.2 hpQ
  exact Subtype.ext (by simpa using h0)

/-- A complement `P` of `Q ∈ Gr(n - m, n)` has dimension `m`. -/
theorem finrank_of_isCompl {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) {P : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q.subspace) : Module.finrank ℂ P = m := by
  have h := Submodule.finrank_add_eq_of_isCompl hPQ
  rw [Q.finrank_eq] at h
  have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  omega

/-- The graph chart `Hom(P, Q) → Gr(m, n)`, `A ↦ {p + A p : p ∈ P}`, for `Q ∈ Gr(n - m, n)` and a
complement `P` of `Q`. -/
noncomputable def graphChart {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n))
    (hPQ : IsCompl P Q.subspace) (A : P →L[ℂ] Q.subspace) : Gr m n where
  subspace := LinearMap.range (graphMap P Q.subspace A).toLinearMap
  finrank_eq := by
    rw [LinearMap.finrank_range_of_inj (graphMap_injective hPQ.disjoint A),
      finrank_of_isCompl hm Q hPQ]

theorem mem_graphChart_iff {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n))
    (hPQ : IsCompl P Q.subspace) (A : P →L[ℂ] Q.subspace) (z : Cn n) :
    z ∈ (graphChart hm Q P hPQ A).subspace ↔ ∃ p : P, z = (p : Cn n) + (A p : Cn n) := by
  change z ∈ LinearMap.range (graphMap P Q.subspace A).toLinearMap ↔ _
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

theorem continuous_graphChart {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) :
    Continuous (graphChart hm Q P hPQ) := by
  rw [← continuousOn_univ]
  refine continuousOn_gr_of_range (E := P) (B := fun A => graphMap P Q.subspace A) ?_ ?_ ?_
  · exact (continuous_const.add (continuous_const.clm_comp continuous_id)).continuousOn
  · exact fun A _ => graphMap_injective hPQ.disjoint A
  · exact fun A _ => rfl

theorem graphChart_inf_eq_bot {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) (A : P →L[ℂ] Q.subspace) :
    (graphChart hm Q P hPQ A).subspace ⊓ Q.subspace = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz, hzQ⟩
  obtain ⟨p, rfl⟩ := (mem_graphChart_iff hm Q P hPQ A z).mp hz
  have hpQ : (p : Cn n) ∈ Q.subspace := by
    have h := Q.subspace.sub_mem hzQ (A p).2
    simpa using h
  have h0 : (p : Cn n) = 0 := (Submodule.disjoint_def.mp hPQ.disjoint) _ p.2 hpQ
  have hp0 : p = 0 := Subtype.ext (by simpa using h0)
  rw [Submodule.mem_bot, hp0]
  simp

/-- Polynomial functions on a finite-dimensional complex vector space `V`: polynomials in the
coordinates of some basis. -/
def IsPolynomialFn {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → ℂ) : Prop :=
  ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ V) (p : MvPolynomial (Fin N) ℂ),
    ∀ v, f v = MvPolynomial.eval (fun i => b.repr v i) p

/-- A subset of `Gr(m, n)` is Zariski closed if in every graph chart it is the common zero set
of a family of polynomial functions on `Hom(P, Q)`. -/
def IsZariskiClosed {m n : ℕ} (hm : m ≤ n) (Z : Set (Gr m n)) : Prop :=
  ∀ (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace),
    ∃ F : Set ((P →L[ℂ] Q.subspace) → ℂ), (∀ f ∈ F, IsPolynomialFn f) ∧
      graphChart hm Q P hPQ ⁻¹' Z = {A | ∀ f ∈ F, f A = 0}

/-- `G_Q = {S : S ∩ Q = 0}` is the generic-intersection set of `(d)` for `L = Q`. -/
theorem setOf_inf_eq_bot_eq {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) :
    {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} =
      {S : Gr m n | Module.finrank ℂ ↥(S.subspace ⊓ Q.subspace) = m + (n - m) - n} := by
  ext S
  simp only [Set.mem_setOf_eq]
  rw [show m + (n - m) - n = 0 by omega, Submodule.finrank_eq_zero]

theorem isOpen_setOf_inf_eq_bot {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) :
    IsOpen {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} := by
  rw [setOf_inf_eq_bot_eq hm Q]
  exact isOpen_setOf_finrank_inf Q (by omega)

theorem dense_setOf_inf_eq_bot {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) :
    Dense {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} := by
  rw [setOf_inf_eq_bot_eq hm Q]
  exact dense_setOf_finrank_inf Q (by omega)

/-- `dim_ℂ Hom(P, Q) = m (n - m)`. -/
theorem finrank_hom {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n) {P : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q.subspace) :
    Module.finrank ℂ (P →L[ℂ] Q.subspace) = m * (n - m) := by
  rw [← LinearEquiv.finrank_eq
      (LinearMap.toContinuousLinearMap : (P →ₗ[ℂ] Q.subspace) ≃ₗ[ℂ] (P →L[ℂ] Q.subspace)),
    Module.finrank_linearMap, finrank_of_isCompl hm Q hPQ, Q.finrank_eq]

/-- Continuous linear equivalence `Cn n ≃L[ℂ] P × Q` induced by `IsCompl P Q`. -/
private noncomputable def complProdEquiv {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) : Cn n ≃L[ℂ] P × Q :=
  (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toContinuousLinearEquiv

private noncomputable def complProjFst {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) : Cn n →L[ℂ] P :=
  ContinuousLinearMap.fst ℂ P Q ∘L (complProdEquiv hPQ).toContinuousLinearMap

private noncomputable def complProjSnd {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) : Cn n →L[ℂ] Q :=
  ContinuousLinearMap.snd ℂ P Q ∘L (complProdEquiv hPQ).toContinuousLinearMap

private theorem complProj_add {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) (z : Cn n) :
    (complProjFst hPQ z : Cn n) + (complProjSnd hPQ z : Cn n) = z := by
  have h := (Submodule.prodEquivOfIsCompl P Q hPQ).apply_symm_apply z
  have hcoe := Submodule.coe_prodEquivOfIsCompl' P Q hPQ ((complProdEquiv hPQ) z)
  exact hcoe.symm.trans h

private theorem complProj_fst_add {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) (p : P) (q : Q) :
    complProjFst hPQ ((p : Cn n) + (q : Cn n)) = p := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change (complProdEquiv hPQ ((p : Cn n) + (q : Cn n))).1 = p
  rw [hcoe]
  exact congrArg Prod.fst ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

private theorem complProj_snd_add {n : ℕ} {P Q : Submodule ℂ (Cn n)}
    (hPQ : IsCompl P Q) (p : P) (q : Q) :
    complProjSnd hPQ ((p : Cn n) + (q : Cn n)) = q := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change (complProdEquiv hPQ ((p : Cn n) + (q : Cn n))).2 = q
  rw [hcoe]
  exact congrArg Prod.snd ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

/-- Injectivity of the graph chart `graphChart hm Q P hPQ`. -/
theorem graphChart_injective {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) :
    Function.Injective (graphChart hm Q P hPQ) := by
  intro A₁ A₂ hA
  refine ContinuousLinearMap.ext fun p => Subtype.ext ?_
  have hmem : (p : Cn n) + (A₁ p : Cn n) ∈ (graphChart hm Q P hPQ A₂).subspace := by
    rw [← hA]
    exact (mem_graphChart_iff hm Q P hPQ A₁ _).mpr ⟨p, rfl⟩
  obtain ⟨p₂, hp₂⟩ := (mem_graphChart_iff hm Q P hPQ A₂ _).mp hmem
  have hsub : (p : Cn n) - (p₂ : Cn n) = (A₂ p₂ : Cn n) - (A₁ p : Cn n) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (A₂ p₂ : Cn n), hp₂])
  have hp_mem : (p : Cn n) - (p₂ : Cn n) ∈ P := P.sub_mem p.2 p₂.2
  have hq_mem : (p : Cn n) - (p₂ : Cn n) ∈ Q.subspace := by
    rw [hsub]
    exact Q.subspace.sub_mem (A₂ p₂).2 (A₁ p).2
  have h0 : (p : Cn n) - (p₂ : Cn n) = 0 :=
    (Submodule.disjoint_def.mp hPQ.disjoint) _ hp_mem hq_mem
  have hp_eq : p = p₂ := Subtype.ext (sub_eq_zero.mp h0)
  rw [← hp_eq] at hp₂
  exact add_left_cancel hp₂

/-- The range of the graph chart `graphChart hm Q P hPQ` is `G_Q = {S | S ∩ Q = ⊥}`. -/
theorem range_graphChart {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) :
    Set.range (graphChart hm Q P hPQ) = {S : Gr m n | S.subspace ⊓ Q.subspace = ⊥} := by
  ext S
  constructor
  · rintro ⟨A, rfl⟩
    exact graphChart_inf_eq_bot hm Q P hPQ A
  · intro hSQ
    let πP : Cn n →L[ℂ] P := complProjFst hPQ
    let πQ : Cn n →L[ℂ] Q.subspace := complProjSnd hPQ
    let πPS : S.subspace →ₗ[ℂ] P := πP.toLinearMap.comp S.subspace.subtype
    have hinj : Function.Injective πPS := by
      rw [injective_iff_map_eq_zero]
      intro s hs
      have hsQ : (s : Cn n) ∈ Q.subspace := by
        have hd := complProj_add hPQ (s : Cn n)
        have hps : (πP (s : Cn n) : Cn n) = 0 := congrArg Subtype.val hs
        rw [hps, zero_add] at hd
        rw [← hd]
        exact (πQ (s : Cn n)).2
      have h0 : (s : Cn n) = 0 :=
        (Submodule.disjoint_def.mp (disjoint_iff.mpr hSQ)) _ s.2 hsQ
      exact Subtype.ext h0
    have hfin : Module.finrank ℂ S.subspace = Module.finrank ℂ P := by
      rw [S.finrank_eq, finrank_of_isCompl hm Q hPQ]
    have hbij : Function.Bijective πPS :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    let eS : S.subspace ≃ₗ[ℂ] P := LinearEquiv.ofBijective πPS hbij
    let A : P →L[ℂ] Q.subspace :=
      (πQ.toLinearMap.comp (S.subspace.subtype.comp eS.symm.toLinearMap)).toContinuousLinearMap
    refine ⟨A, Gr.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
    · rintro _ ⟨p, rfl⟩
      have hp_eq : πP ((eS.symm p : S.subspace) : Cn n) = p := eS.apply_symm_apply p
      have hA_eq : A p = πQ ((eS.symm p : S.subspace) : Cn n) := rfl
      have hsum : (p : Cn n) + (A p : Cn n) = ((eS.symm p : S.subspace) : Cn n) := by
        calc (p : Cn n) + (A p : Cn n)
            = (πP ((eS.symm p : S.subspace) : Cn n) : Cn n) +
                (πQ ((eS.symm p : S.subspace) : Cn n) : Cn n) := by rw [hp_eq, hA_eq]
          _ = ((eS.symm p : S.subspace) : Cn n) := complProj_add hPQ _
      change (p : Cn n) + (A p : Cn n) ∈ S.subspace
      rw [hsum]
      exact (eS.symm p).2
    · rw [(graphChart hm Q P hPQ A).finrank_eq, S.finrank_eq]

/-- The graph chart `graphChart hm Q P hPQ` is an open map. -/
theorem isOpenMap_graphChart {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) :
    IsOpenMap (graphChart hm Q P hPQ) := by
  refine isOpenMap_of_local_sections fun A₀ => ?_
  let πP : Cn n →L[ℂ] P := complProjFst hPQ
  let πQ : Cn n →L[ℂ] Q.subspace := complProjSnd hPQ
  set S₀ := graphChart hm Q P hPQ A₀
  let B : Gr m n → P →L[ℂ] Cn n :=
    fun S => transportOp S₀.toProj S.toProj ∘L graphMap P Q.subspace A₀
  let C : Gr m n → P →L[ℂ] P := fun S => πP ∘L B S
  let g : Gr m n → P →L[ℂ] Q.subspace := fun S => (πQ ∘L B S) ∘L (C S).inverse
  have hB_cont : Continuous B :=
    ((continuous_transportOp S₀.toProj).comp continuous_toProj).clm_comp continuous_const
  have hC_cont : Continuous C := continuous_const.clm_comp hB_cont
  have hB0 : B S₀ = graphMap P Q.subspace A₀ := by
    refine ContinuousLinearMap.ext fun p => ?_
    have hidem : IsIdempotentElem S₀.toProj := S₀.subspace.isIdempotentElem_starProjection
    change transportOp S₀.toProj S₀.toProj (graphMap P Q.subspace A₀ p) = _
    rw [transportOp_self hidem]
    rfl
  have hC0 : C S₀ = ContinuousLinearMap.id ℂ P := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [C, ContinuousLinearMap.comp_apply, hB0, graphMap_apply,
      ContinuousLinearMap.id_apply]
    exact complProj_fst_add hPQ p (A₀ p)
  have hC0_inv : (C S₀).IsInvertible := by
    rw [hC0]
    exact ⟨ContinuousLinearEquiv.refl ℂ P, rfl⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · have hinv_at : ContinuousAt (fun T : P →L[ℂ] P => T.inverse) (C S₀) :=
      (hC0_inv.contDiffAt_map_inverse (𝕜 := ℂ) (n := ω)).continuousAt
    have hCinv_at : ContinuousAt (fun S => (C S).inverse) S₀ :=
      hinv_at.comp hC_cont.continuousAt
    exact (continuous_const.clm_comp hB_cont).continuousAt.clm_comp hCinv_at
  · refine ContinuousLinearMap.ext fun p => ?_
    simp only [g, ContinuousLinearMap.comp_apply, hC0, ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_apply, hB0, graphMap_apply]
    exact complProj_snd_add hPQ p (A₀ p)
  · have hV_open : IsOpen {S : Gr m n | (C S).IsInvertible} :=
      ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hC_cont
    filter_upwards [hV_open.mem_nhds hC0_inv] with S hCS
    obtain ⟨e, he⟩ := hCS
    have hC_inv : ∀ p : P, C S ((C S).inverse p) = p := by
      intro p
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply p
    apply Gr.ext
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨p, rfl⟩
      set u := (C S).inverse p
      have hmem0 : graphMap P Q.subspace A₀ u ∈ S₀.subspace :=
        (mem_graphChart_iff hm Q P hPQ A₀ _).mpr ⟨u, rfl⟩
      have hfix : S₀.toProj (graphMap P Q.subspace A₀ u) = graphMap P Q.subspace A₀ u :=
        Submodule.starProjection_eq_self_iff.mpr hmem0
      have hB_mem : B S u ∈ S.subspace := by
        change transportOp S₀.toProj S.toProj (graphMap P Q.subspace A₀ u) ∈ S.subspace
        rw [transportOp_apply_of_fixed hfix]
        exact Submodule.starProjection_apply_mem S.subspace _
      have h_eq : (p : Cn n) + (g S p : Cn n) = B S u := by
        have h1 : πP (B S u) = p := hC_inv p
        have h2 : πQ (B S u) = g S p := rfl
        rw [← h2, ← h1, complProj_add hPQ]
      change (p : Cn n) + (g S p : Cn n) ∈ S.subspace
      rw [h_eq]
      exact hB_mem
    · rw [(graphChart hm Q P hPQ (g S)).finrank_eq, S.finrank_eq]

/-- The graph chart `graphChart hm Q P hPQ` is an open embedding. -/
theorem isOpenEmbedding_graphChart {m n : ℕ} (hm : m ≤ n) (Q : Gr (n - m) n)
    (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace) :
    Topology.IsOpenEmbedding (graphChart hm Q P hPQ) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_graphChart hm Q P hPQ)
    (graphChart_injective hm Q P hPQ)
    (isOpenMap_graphChart hm Q P hPQ)

/-- Any finite-dimensional complex topological vector space is connected. -/
private theorem isConnected_univ_of_finiteDimensional {V : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] :
    IsConnected (Set.univ : Set V) := by
  let b := Module.finBasis ℂ V
  let e : Cn (Module.finrank ℂ V) ≃L[ℂ] V :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (Module.finrank ℂ V) => ℂ)).toLinearEquiv.trans
      b.equivFun.symm).toContinuousLinearEquiv
  have hc : IsConnected (Set.univ : Set (Cn (Module.finrank ℂ V))) :=
    (convex_univ.isPathConnected Set.univ_nonempty).isConnected
  simpa [Set.image_univ, e.surjective.range_eq] using hc.image e e.continuous.continuousOn

/-- `Gr m n` is connected whenever `m ≤ n`. -/
theorem connectedSpace_gr {m n : ℕ} (hm : m ≤ n) : ConnectedSpace (Gr m n) := by
  let Q : Gr (n - m) n := Gr.stdPlane (Nat.sub_le n m)
  let P : Submodule ℂ (Cn n) := Q.subspaceᗮ
  have hPQ : IsCompl P Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
  have hhom_conn : IsConnected (Set.univ : Set (P →L[ℂ] Q.subspace)) :=
    isConnected_univ_of_finiteDimensional
  have hrange_conn : IsConnected (Set.range (graphChart hm Q P hPQ)) := by
    rw [← Set.image_univ]
    exact hhom_conn.image (graphChart hm Q P hPQ)
      (continuous_graphChart hm Q P hPQ).continuousOn
  have hcl : closure (Set.range (graphChart hm Q P hPQ)) = Set.univ := by
    rw [range_graphChart hm Q P hPQ]
    exact (dense_setOf_inf_eq_bot hm Q).closure_eq
  have huniv : IsConnected (Set.univ : Set (Gr m n)) := by
    rw [← hcl]
    exact hrange_conn.closure
  exact connectedSpace_iff_univ.mpr huniv

/-- A polynomial function on a finite-dimensional complex topological vector space is continuous. -/
theorem IsPolynomialFn.continuous {V : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    {f : V → ℂ} (hf : IsPolynomialFn f) : Continuous f := by
  obtain ⟨N, b, p, hfp⟩ := hf
  let e : Cn N ≃L[ℂ] V :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).toLinearEquiv.trans
      b.equivFun.symm).toContinuousLinearEquiv
  have hfeq : f = fun v => MvPolynomial.eval (fun k => e.symm v k) p := by
    ext v
    exact hfp v
  rw [hfeq]
  exact (Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn p).continuous.comp
    e.symm.continuous

/-- The nonvanishing set of a nonzero polynomial function on a finite-dimensional complex
topological vector space is open, dense, and connected. -/
theorem IsPolynomialFn.compl_open_dense_connected {V : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    {f : V → ℂ} (hf : IsPolynomialFn f) (hfne : f ≠ 0) :
    IsOpen {v : V | f v ≠ 0} ∧ Dense {v : V | f v ≠ 0} ∧ IsConnected {v : V | f v ≠ 0} := by
  obtain ⟨N, b, p, hfp⟩ := hf
  let e : Cn N ≃L[ℂ] V :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).toLinearEquiv.trans
      b.equivFun.symm).toContinuousLinearEquiv
  have hfeq : ∀ v : V, f v = MvPolynomial.eval (fun k => e.symm v k) p := fun v => hfp v
  have hpne : p ≠ 0 := by
    intro hp0
    apply hfne
    ext v
    rw [hfeq v, hp0, map_zero]
    rfl
  obtain ⟨hAo, hAd, hAc⟩ :=
    Catlin.Standard.Holomorphic.mvPolynomial_compl_univ_open_dense_connected hpne
  set A : Set (Cn N) := {a | MvPolynomial.eval (fun k => a k) p ≠ 0}
  have himg : e '' A = {v : V | f v ≠ 0} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [hfeq (e a)] using ha
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa [hfeq v] using hv
  rw [← himg]
  refine ⟨e.toHomeomorph.isOpenMap _ hAo, ?_, hAc.image e e.continuous.continuousOn⟩
  have hsurj : (Set.univ : Set V) ⊆ e '' closure A := by
    rw [hAd.closure_eq, Set.image_univ, e.surjective.range_eq]
  exact dense_iff_closure_eq.mpr
    (Set.eq_univ_of_univ_subset (hsurj.trans (image_closure_subset_closure_image e.continuous)))

/-- Any chart-Zariski-closed subset of `Gr m n` is closed in the manifold/metric topology. -/
theorem IsZariskiClosed.isClosed {m n : ℕ} {hm : m ≤ n} {Z : Set (Gr m n)}
    (hZ : IsZariskiClosed hm Z) : IsClosed Z := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro S hS
  have hQ_fin : Module.finrank ℂ S.subspaceᗮ = n - m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S.subspace
    have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    rw [S.finrank_eq, hn] at h1
    omega
  let Q : Gr (n - m) n := ⟨S.subspaceᗮ, hQ_fin⟩
  have hPQ : IsCompl S.subspace Q.subspace := Submodule.isCompl_orthogonal S.subspace
  obtain ⟨F, hFpoly, hFpre⟩ := hZ Q S.subspace hPQ
  have hpre_closed : IsClosed (graphChart hm Q S.subspace hPQ ⁻¹' Z) := by
    have heq : graphChart hm Q S.subspace hPQ ⁻¹' Z = ⋂ f ∈ F, f ⁻¹' {0} := by
      ext A
      simp [hFpre]
    rw [heq]
    exact isClosed_biInter fun f hf => isClosed_singleton.preimage (hFpoly f hf).continuous
  have hpre_open : IsOpen (graphChart hm Q S.subspace hPQ ⁻¹' Zᶜ) := by
    rw [Set.preimage_compl]
    exact hpre_closed.isOpen_compl
  let U : Set (Gr m n) :=
    graphChart hm Q S.subspace hPQ '' (graphChart hm Q S.subspace hPQ ⁻¹' Zᶜ)
  refine ⟨U, Set.image_preimage_subset _ _,
    (isOpenEmbedding_graphChart hm Q S.subspace hPQ).isOpenMap _ hpre_open, ?_⟩
  have hS_in_range : S ∈ Set.range (graphChart hm Q S.subspace hPQ) := by
    rw [range_graphChart hm Q S.subspace hPQ]
    exact hPQ.disjoint.eq_bot
  obtain ⟨A, hA⟩ := hS_in_range
  exact ⟨A, by simpa [hA] using hS, hA⟩

/-- Part (e) of `found:grassmannian`: a proper Zariski-closed subset `Z ⊆ Gr m n` is nowhere
dense, has connected complement, and lies in the zero set of a nonzero polynomial function in every
graph chart. -/
theorem zariskiClosed_ne_univ_prop {m n : ℕ} (hm : m ≤ n) {Z : Set (Gr m n)}
    (hZ : IsZariskiClosed hm Z) (hZne : Z ≠ Set.univ) :
    IsNowhereDense Z ∧ IsConnected Zᶜ ∧
      ∀ (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace),
        ∃ f : (P →L[ℂ] Q.subspace) → ℂ, IsPolynomialFn f ∧ f ≠ 0 ∧
          graphChart hm Q P hPQ ⁻¹' Z ⊆ {A | f A = 0} := by
  have hZ_closed : IsClosed Z := hZ.isClosed
  have hchart : ∀ (Q : Gr (n - m) n) (P : Submodule ℂ (Cn n)) (hPQ : IsCompl P Q.subspace),
      ∃ f : (P →L[ℂ] Q.subspace) → ℂ, IsPolynomialFn f ∧ f ≠ 0 ∧
        graphChart hm Q P hPQ ⁻¹' Z ⊆ {A | f A = 0} := by
    intro Q P hPQ
    obtain ⟨F, hFpoly, hFpre⟩ := hZ Q P hPQ
    by_contra hnone
    push Not at hnone
    have hpre_univ : graphChart hm Q P hPQ ⁻¹' Z = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro A
      rw [hFpre]
      intro f hfF
      by_contra hfa
      have hfne : f ≠ 0 := fun h0 => hfa (by simp [h0])
      obtain ⟨A', hA'Z, hA'ne⟩ := Set.not_subset.mp (hnone f (hFpoly f hfF) hfne)
      rw [hFpre] at hA'Z
      exact hA'ne (hA'Z f hfF)
    have hrange_sub : Set.range (graphChart hm Q P hPQ) ⊆ Z := by
      rintro _ ⟨A, rfl⟩
      have : A ∈ graphChart hm Q P hPQ ⁻¹' Z := by rw [hpre_univ]; exact Set.mem_univ A
      exact this
    have huniv_sub : (Set.univ : Set (Gr m n)) ⊆ Z := by
      have hcl : closure (Set.range (graphChart hm Q P hPQ)) = Set.univ := by
        rw [range_graphChart hm Q P hPQ]
        exact (dense_setOf_inf_eq_bot hm Q).closure_eq
      rw [← hcl, ← hZ_closed.closure_eq]
      exact closure_mono hrange_sub
    exact hZne (Set.eq_univ_of_univ_subset huniv_sub)
  let Q : Gr (n - m) n := Gr.stdPlane (Nat.sub_le n m)
  let P : Submodule ℂ (Cn n) := Q.subspaceᗮ
  have hPQ : IsCompl P Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
  obtain ⟨f, hfpoly, hfne, hfsub⟩ := hchart Q P hPQ
  obtain ⟨_, hfd, hfc⟩ := hfpoly.compl_open_dense_connected hfne
  let U : Set (P →L[ℂ] Q.subspace) := {A | f A ≠ 0}
  let W : Set (Gr m n) := graphChart hm Q P hPQ '' U
  have hWZ : W ⊆ Zᶜ := by
    rintro _ ⟨A, hA, rfl⟩ hmem
    exact hA (hfsub hmem)
  have hW_conn : IsConnected W :=
    hfc.image (graphChart hm Q P hPQ) (continuous_graphChart hm Q P hPQ).continuousOn
  have hW_dense : Dense W := by
    have hrange_sub : Set.range (graphChart hm Q P hPQ) ⊆ closure W := by
      rw [← Set.image_univ, ← hfd.closure_eq]
      exact image_closure_subset_closure_image (continuous_graphChart hm Q P hPQ)
    have hcl_range : closure (Set.range (graphChart hm Q P hPQ)) = Set.univ := by
      rw [range_graphChart hm Q P hPQ]
      exact (dense_setOf_inf_eq_bot hm Q).closure_eq
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)
    rw [← hcl_range, ← closure_closure (s := W)]
    exact closure_mono hrange_sub
  have hZc_dense : Dense Zᶜ := hW_dense.mono hWZ
  have hinter : interior Z = ∅ := interior_eq_empty_iff_dense_compl.mpr hZc_dense
  refine ⟨hZ_closed.isNowhereDense_iff.mpr hinter, ?_, hchart⟩
  exact hW_conn.subset_closure hWZ (by rw [hW_dense.closure_eq]; exact Set.subset_univ _)

end Charts

end Catlin.Standard.Calculus.Grassmannian

import Catlin.Standard.Calculus.W9Hilbert

/-!
# Catlin.Cited.W9Hilbert

Foundational Hilbert-space facts (Chapter W9 Foundations):
* **(a) Fréchet–Riesz representation:** every bounded `ℂ`-linear functional `ℓ : K →L[ℂ] ℂ`
  on a complex Hilbert space `K` is `ℓ x = ⟪y, x⟫_ℂ` (`= firstSlotInner x y`) for a unique
  `y ∈ K` with `‖y‖ = ‖ℓ‖`; likewise every bounded conjugate-linear functional
  `ℓ : K →L⋆[ℂ] ℂ` is `ℓ x = ⟪x, y⟫_ℂ` for a unique `y ∈ K` with `‖y‖ = ‖ℓ‖`.
* **(b) Closed densely defined operators and Hilbert adjoints:** for any closed densely
  defined `T : H₁ →ₗ.[ℂ] H₂` between complex Hilbert spaces, `T.ker` is closed, `T.adjoint`
  is closed and densely defined (`Dense (T.adjoint.domain : Set H₂)`), and
  `y ∈ T.adjoint.domain ↔ BoundedOnDomain T y` (boundedness of `x ↦ ⟪T x, y⟫_ℂ` on `T.domain`).
* **(c) Orthogonal decomposition:** for any closed subspace `E : Submodule ℂ H` of a complex
  Hilbert space `H`, there is a bounded `ℂ`-linear projection `P : H →L[ℂ] H` decomposing every
  `x : H` uniquely as `x = P x + (x - P x)` with `P x ∈ E` and `x - P x ∈ Eᗮ`.

Proved completely without `sorry` or custom axioms from `Catlin.Standard.Calculus.W9Hilbert`
and Mathlib (`InnerProductSpace.toDual`, `Submodule.starProjection`, `LinearPMap.adjoint`,
`LinearPMap.IsClosed`), together with first-slot-linear sesquilinear adapters matching the
`Catlin.C83.W9` convention (`Setting.l2Inner`) for `c83:aux:W9-W` (`Catlin.C83.W9.dbarNeumannSolution`).
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace Topology
open LinearPMap Submodule Catlin.Standard.Calculus.W9Hilbert

namespace Catlin.Cited

/-- [found:W9-hilbert] Hilbert-space facts:
Let `H₁, H₂, K, H` be complex Hilbert spaces (`[NormedAddCommGroup _] [InnerProductSpace ℂ _] [CompleteSpace _]`).
(a) (Riesz) Every bounded `ℂ`-linear functional `ℓ : K →L[ℂ] ℂ` is `ℓ x = ⟪y, x⟫_ℂ` (in the
    first-slot-linear convention `firstSlotInner x y = ⟪y, x⟫_ℂ`) for a unique `y ∈ K` with
    `‖y‖ = ‖ℓ‖`, and every bounded conjugate-linear functional `ℓ' : K →L⋆[ℂ] ℂ` is
    `ℓ' x = ⟪x, y⟫_ℂ` for a unique `y ∈ K` with `‖y‖ = ‖ℓ'‖`.
(b) If `T : H₁ →ₗ.[ℂ] H₂` is closed (`T.IsClosed`) and densely defined
    (`Dense (T.domain : Set H₁)`), then `T.ker` is closed (`IsClosed (T.ker : Set H₁)`), the
    Hilbert adjoint `T.adjoint` is closed (`T.adjoint.IsClosed`) and densely defined
    (`Dense (T.adjoint.domain : Set H₂)`), and `y ∈ T.adjoint.domain` iff `x ↦ ⟪T x, y⟫_ℂ`
    is bounded on `T.domain` (`BoundedOnDomain T y`).
(c) For a closed subspace `E : Submodule ℂ H` (`IsClosed (E : Set H)`), there exists a
    bounded `ℂ`-linear projection `P : H →L[ℂ] H` such that every `x : H` decomposes uniquely
    as `x = P x + (x - P x)` with `P x ∈ E` and `x - P x ∈ Eᗮ`.
Reference: Rudin, *Functional Analysis* (2nd ed.), Ch. 12–13; Reed–Simon, *Methods of Modern
Mathematical Physics*, Vol. I, Ch. II & VIII. -/
theorem w9Hilbert :
    (∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      (∀ ℓ : K →L[ℂ] ℂ, ∃! y : K, (∀ x : K, ℓ x = ⟪y, x⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖) ∧
      (∀ ℓ : K →L⋆[ℂ] ℂ, ∃! y : K, (∀ x : K, ℓ x = ⟪x, y⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖)) ∧
    (∀ {H₁ H₂ : Type*}
      [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (T : H₁ →ₗ.[ℂ] H₂), T.IsClosed → Dense (T.domain : Set H₁) →
        IsClosed (T.ker : Set H₁) ∧
        T.adjoint.IsClosed ∧
        Dense (T.adjoint.domain : Set H₂) ∧
        (∀ y : H₂, y ∈ T.adjoint.domain ↔ BoundedOnDomain T y)) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (E : Submodule ℂ H), IsClosed (E : Set H) →
        ∃ P : H →L[ℂ] H,
          ∀ x : H,
            P x ∈ E ∧
            x - P x ∈ Eᗮ ∧
            x = P x + (x - P x) ∧
            ∀ p q : H, p ∈ E → q ∈ Eᗮ → x = p + q → p = P x ∧ q = x - P x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨riesz_representation, riesz_representation_conj⟩
  · intro H₁ H₂ _ _ _ _ _ _ T hclosed hdense
    exact closed_densely_defined_adjoint_facts hclosed hdense
  · intro H _ _ _ E hE
    exact orthogonal_decomposition E hE

/-! ### Part (a) projections and `Catlin.C83.W9` first-slot-linear adapters -/

/-- Part (a) projection: Fréchet–Riesz representation for `ℓ : K →L[ℂ] ℂ` (`ℓ x = ⟪y, x⟫_ℂ`). -/
theorem w9Hilbert_riesz {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ℓ : K →L[ℂ] ℂ) :
    ∃! y : K, (∀ x : K, ℓ x = ⟪y, x⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖ :=
  riesz_representation ℓ

/-- Part (a) projection in the `Catlin.C83.W9` first-slot-linear inner-product convention
(`firstSlotInner x y = ⟪y, x⟫_ℂ`): `ℓ x = firstSlotInner x y`, `conj (ℓ x) = firstSlotInner y x`,
and `‖y‖ = ‖ℓ‖`. -/
theorem w9Hilbert_riesz_firstSlot {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ℓ : K →L[ℂ] ℂ) :
    ∃! y : K,
      (∀ x : K, ℓ x = firstSlotInner x y) ∧
      (∀ x : K, conj (ℓ x) = firstSlotInner y x) ∧
      ‖y‖ = ‖ℓ‖ :=
  riesz_representation_firstSlot ℓ

/-- Part (a) projection for bounded conjugate-linear functionals `ℓ : K →L⋆[ℂ] ℂ`. -/
theorem w9Hilbert_riesz_conj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ℓ : K →L⋆[ℂ] ℂ) :
    ∃! y : K, (∀ x : K, ℓ x = ⟪x, y⟫_ℂ) ∧ ‖y‖ = ‖ℓ‖ :=
  riesz_representation_conj ℓ

/-- Direct Fréchet–Riesz adapter for `ℂ`-vector spaces equipped with a complete positive-definite
Hermitian sesquilinear form `B : V → V → ℂ` that is `ℂ`-linear in the first slot (matching
`Catlin.C83.W9.Setting.l2Inner` in `Catlin.C83.W9.dbarNeumannSolution` Steps 2–3 & 6). -/
theorem w9Hilbert_riesz_of_firstSlotSesquilinear {V : Type*} [AddCommGroup V] [Module ℂ V]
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
      √(B W W).re ≤ C :=
  riesz_of_firstSlotSesquilinear B hadd hsmul hsymm hnonneg hdef hcomplete ℓ hC hbdd

/-! ### Part (b) projections: closed densely defined operators and adjoints -/

/-- Part (b) projection: the kernel of a closed operator `T : H₁ →ₗ.[ℂ] H₂` is closed. -/
theorem w9Hilbert_isClosed_ker {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hclosed : T.IsClosed) :
    IsClosed (T.ker : Set H₁) :=
  isClosed_ker_of_isClosed hclosed

/-- Part (b) projection: the adjoint `T.adjoint` of a densely defined operator is closed. -/
theorem w9Hilbert_adjoint_isClosed {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁)) :
    T.adjoint.IsClosed :=
  adjoint_isClosed_of_dense hdense

/-- Part (b) projection: the adjoint `T.adjoint` of a closed operator between Hilbert spaces is
densely defined. -/
theorem w9Hilbert_adjoint_dense {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hclosed : T.IsClosed) :
    Dense (T.adjoint.domain : Set H₂) :=
  dense_adjoint_domain_of_isClosed hclosed

/-- Part (b) projection: `y ∈ T.adjoint.domain` iff `x ↦ ⟪T x, y⟫_ℂ` is bounded on `T.domain`. -/
theorem w9Hilbert_mem_adjoint_domain_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) :
    y ∈ T.adjoint.domain ↔ BoundedOnDomain T y :=
  mem_adjoint_domain_iff_bounded T y

/-- Part (b) first-slot-linear variant: `y ∈ T.adjoint.domain` iff `x ↦ firstSlotInner (T x) y`
is bounded on `T.domain`. -/
theorem w9Hilbert_mem_adjoint_domain_iff_firstSlot {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →ₗ.[ℂ] H₂) (y : H₂) :
    y ∈ T.adjoint.domain ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖firstSlotInner (T x) y‖ ≤ C * ‖(x : H₁)‖ :=
  mem_adjoint_domain_iff_bounded_firstSlot T y

/-- Formal-adjoint identity `⟪T x, y⟫_ℂ = ⟪x, T.adjoint y⟫_ℂ`. -/
theorem w9Hilbert_adjoint_inner_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁))
    (x : T.domain) (y : T.adjoint.domain) :
    ⟪T x, (y : H₂)⟫_ℂ = ⟪(x : H₁), T.adjoint y⟫_ℂ :=
  adjoint_inner_eq hdense x y

/-- Formal-adjoint identity in the `Catlin.C83.W9` first-slot-linear inner product:
`firstSlotInner (T x) y = firstSlotInner x (T.adjoint y)`. -/
theorem w9Hilbert_adjoint_firstSlotInner_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁))
    (x : T.domain) (y : T.adjoint.domain) :
    firstSlotInner (T x) (y : H₂) = firstSlotInner (x : H₁) (T.adjoint y) :=
  adjoint_firstSlotInner_eq hdense x y

/-- Explicit membership and evaluation of `T.adjoint y` from the first-slot-linear adjoint
identity. -/
theorem w9Hilbert_adjoint_apply_eq_of_firstSlot {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →ₗ.[ℂ] H₂} (hdense : Dense (T.domain : Set H₁)) {y : H₂} {w : H₁}
    (hw : ∀ x : T.domain, firstSlotInner (T x) y = firstSlotInner (x : H₁) w) :
    ∃ hy : y ∈ T.adjoint.domain, T.adjoint ⟨y, hy⟩ = w :=
  adjoint_apply_eq_of_firstSlotInner hdense hw

/-! ### Part (c) projections: orthogonal decomposition onto a closed subspace -/

/-- Part (c) projection: unique orthogonal decomposition onto a closed subspace `E`. -/
theorem w9Hilbert_orthogonal_decomp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) :
    ∃ P : H →L[ℂ] H,
      ∀ x : H,
        P x ∈ E ∧
        x - P x ∈ Eᗮ ∧
        x = P x + (x - P x) ∧
        ∀ p q : H, p ∈ E → q ∈ Eᗮ → x = p + q → p = P x ∧ q = x - P x :=
  orthogonal_decomposition E hE

/-- Canonical bounded orthogonal projection `P : H →L[ℂ] H` onto a closed subspace `E`. -/
noncomputable abbrev w9Hilbert_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) : H →L[ℂ] H :=
  proj E hE

theorem w9Hilbert_proj_mem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    w9Hilbert_proj E hE x ∈ E :=
  proj_mem E hE x

theorem w9Hilbert_sub_proj_mem_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    x - w9Hilbert_proj E hE x ∈ Eᗮ :=
  sub_proj_mem_orthogonal E hE x

theorem w9Hilbert_inner_sub_proj_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) {e : H} (he : e ∈ E) :
    ⟪e, x - w9Hilbert_proj E hE x⟫_ℂ = 0 :=
  inner_sub_proj_eq_zero E hE x he

theorem w9Hilbert_firstSlotInner_sub_proj_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) {e : H} (he : e ∈ E) :
    firstSlotInner (x - w9Hilbert_proj E hE x) e = 0 :=
  firstSlotInner_sub_proj_eq_zero E hE x he

theorem w9Hilbert_proj_unique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Submodule ℂ H} (hE : IsClosed (E : Set H)) {x p q : H}
    (hp : p ∈ E) (hq : q ∈ Eᗮ) (hx : x = p + q) :
    p = w9Hilbert_proj E hE x ∧ q = x - w9Hilbert_proj E hE x :=
  proj_unique hE hp hq hx

theorem w9Hilbert_proj_idempotent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    w9Hilbert_proj E hE (w9Hilbert_proj E hE x) = w9Hilbert_proj E hE x :=
  proj_idempotent E hE x

theorem w9Hilbert_norm_proj_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    ‖w9Hilbert_proj E hE x‖ ≤ ‖x‖ :=
  norm_proj_le E hE x

theorem w9Hilbert_norm_sq_eq_proj_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ H) (hE : IsClosed (E : Set H)) (x : H) :
    ‖x‖ ^ 2 = ‖w9Hilbert_proj E hE x‖ ^ 2 + ‖x - w9Hilbert_proj E hE x‖ ^ 2 :=
  norm_sq_eq_norm_sq_proj_add E hE x

end Catlin.Cited

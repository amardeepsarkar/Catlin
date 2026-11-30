import Catlin.Standard.AnalyticGeometry.FiniteMapImage
import Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres
import Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage
import Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity

/-!
# Catlin.Cited.FiniteMapImage

Foundational result `found:finite-map-image` (Chapter W6 Foundations,
`blueprint/src/chapters/W6_foundations.tex:255`): images of analytic sets under projections that
are proper with finite fibres (the finite case of Remmert's proper mapping theorem), and the
homogeneous algebraic version.

Coordinates: `ℂⁿ = ℂ^q × ℂ^{n-q}` through `z ↦ (projFirst q z, projRest q z)`, `π = projFirst q`,
and `{0} × ℂ^{n-q} = L_q = coordKernelLq n q`. The open set `U = U' × U''` is written
`{z | projFirst q z ∈ U' ∧ projRest q z ∈ U''}` (definitionally `Catlin.C87.W6.cylinderSet U' U''`).
"`π : X → U'` proper" is stated as: `X ∩ π⁻¹(K)` is compact for every compact `K ⊆ U'`.
Dimensions are `Catlin.Standard.AnalyticGeometry.FiniteMapImage.setDimWithBot` (supremum of the
germ dimensions `dim_z`) and pure dimension is `IsPureDimSet` (`dim_z = p` at every point).

Status: the analytic part (Remmert's finite mapping theorem), finiteness of the fibres and
algebraicity of the image in the homogeneous algebraic part are `sorry`. Proved here: properness
of `π` on a homogeneous algebraic `X` with `X ∩ L_q ⊆ {0}` (cone estimate
`‖z‖ ≤ C ‖π z‖`), and the dimension statements of the algebraic part from the analytic part.
-/

set_option autoImplicit false

open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.FiniteMapImage

namespace Catlin.Cited

/-- Remmert's finite mapping theorem for proper finite analytic projections (proved in
`Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity`). -/
theorem finiteMapImage_core_remmert :
    ∀ {n q : ℕ}, q ≤ n → ∀ {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
      {X : Set (Cn n)}, IsOpen U' → IsOpen U'' →
      IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X →
      (∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) →
      (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) →
      IsAnalyticSet U' (projFirst q '' X) ∧
      (∀ A : Set (Cn n), IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A →
        A ⊆ X → setDimWithBot (projFirst q '' A) = setDimWithBot A) ∧
      (∀ p : ℕ, IsPureDimSet p X → IsPureDimSet p (projFirst q '' X)) :=
  Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity.finiteMapImage_core_remmert_std

/-- Finiteness of the projection fibres for a homogeneous algebraic cone `X`
meeting `{0} × ℂ^{n-q}` only at `{0}` (proved in
`Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres`). -/
theorem finiteMapImage_core_homogFiniteFibres :
    ∀ {n q : ℕ}, q ≤ n → ∀ {X : Set (Cn n)}, IsHomogAlgebraicSet X →
      X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0} →
      ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite :=
  Catlin.Standard.AnalyticGeometry.Remmert.HomogFiniteFibres.finiteMapImage_core_homogFiniteFibres_std

/-- Homogeneous algebraicity of the projected image of a homogeneous algebraic
cone `X` meeting `{0} × ℂ^{n-q}` only at `{0}` (proved in
`Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage`). -/
theorem finiteMapImage_core_homogImage :
    ∀ {n q : ℕ}, q ≤ n → ∀ {X : Set (Cn n)}, IsHomogAlgebraicSet X →
      X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0} →
      IsHomogAlgebraicSet (projFirst q '' X) :=
  Catlin.Standard.AnalyticGeometry.Remmert.HomogEliminationImage.finiteMapImage_core_homogImage_std

/-- [found:finite-map-image] Images under finite projections.
Let `q ≤ n`, `U' ⊆ ℂ^q`, `U'' ⊆ ℂ^{n-q}` open, `U = U' × U''`, and `X ⊆ U` analytic (closed in
`U`) such that `π = projFirst q : X → U'` is proper (`X ∩ π⁻¹(K)` compact for compact `K ⊆ U'`)
with finite fibres. Then `π(X)` is an analytic subset of `U'`, `dim π(A) = dim A` for every
analytic `A ⊆ X`, and if `X` is pure `p`-dimensional so is `π(X)`.
The same holds for homogeneous algebraic `X ⊆ ℂⁿ` with `X ∩ ({0} × ℂ^{n-q}) ⊆ {0}`: then `π|_X`
is proper with finite fibres and `π(X)` is a homogeneous algebraic subset of `ℂ^q`.

Reference: E. M. Chirka, *Complex Analytic Sets*, §3.7 and §5; Grauert–Remmert, *Coherent
Analytic Sheaves*, Ch. 2 and Ch. 5. -/
theorem finiteMapImage :
    (∀ {n q : ℕ}, q ≤ n → ∀ {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)},
      IsOpen U' → IsOpen U'' →
      IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X →
      (∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) →
      (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) →
      IsAnalyticSet U' (projFirst q '' X) ∧
      (∀ A : Set (Cn n), IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A →
        A ⊆ X → setDimWithBot (projFirst q '' A) = setDimWithBot A) ∧
      (∀ p : ℕ, IsPureDimSet p X → IsPureDimSet p (projFirst q '' X))) ∧
    (∀ {n q : ℕ}, q ≤ n → ∀ {X : Set (Cn n)}, IsHomogAlgebraicSet X →
      X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0} →
      (∀ K : Set (Cn q), IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) ∧
      (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) ∧
      IsHomogAlgebraicSet (projFirst q '' X) ∧
      (∀ A : Set (Cn n), IsAnalyticSet Set.univ A → A ⊆ X →
        setDimWithBot (projFirst q '' A) = setDimWithBot A) ∧
      (∀ p : ℕ, IsPureDimSet p X → IsPureDimSet p (projFirst q '' X))) := by
  -- Analytic part: Remmert's finite mapping theorem (Chirka §3.7, Grauert–Remmert Ch. 2).
  have hcore : ∀ {n q : ℕ}, q ≤ n → ∀ {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
      {X : Set (Cn n)}, IsOpen U' → IsOpen U'' →
      IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X →
      (∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) →
      (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) →
      IsAnalyticSet U' (projFirst q '' X) ∧
      (∀ A : Set (Cn n), IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A →
        A ⊆ X → setDimWithBot (projFirst q '' A) = setDimWithBot A) ∧
      (∀ p : ℕ, IsPureDimSet p X → IsPureDimSet p (projFirst q '' X)) :=
    finiteMapImage_core_remmert
  refine ⟨hcore, ?_⟩
  intro n q hqn X hX hL
  -- properness from the cone estimate (proved)
  have hprop : ∀ K : Set (Cn q), IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K) :=
    fun K hK => hX.isCompact_inter_preimage_projFirst hL hK
  -- finiteness of the fibres (graded Nullstellensatz + Nakayama: `ℂ[X]` is finite over `ℂ[z']`)
  have hfin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite :=
    finiteMapImage_core_homogFiniteFibres hqn hX hL
  -- algebraicity of the image (elimination theory for a finite graded extension)
  have himg : IsHomogAlgebraicSet (projFirst q '' X) :=
    finiteMapImage_core_homogImage hqn hX hL
  -- dimension statements from the analytic part with `U' = ℂ^q`, `U'' = ℂ^{n-q}`
  have hXan : IsAnalyticSet {z : Cn n | projFirst q z ∈ (Set.univ : Set (Cn q)) ∧
      projRest q z ∈ (Set.univ : Set (Cn (n - q)))} X := by
    rw [cylinder_univ_univ]
    exact hX.isAnalyticSet
  have h := hcore hqn isOpen_univ isOpen_univ hXan (fun K _ hK => hprop K hK) hfin
  refine ⟨hprop, hfin, himg, fun A hA hAX => h.2.1 A ?_ hAX, h.2.2⟩
  rw [cylinder_univ_univ]
  exact hA

/-! ### Projections -/

/-- Analytic part of `Catlin.Cited.finiteMapImage`: the image `π(X)` of an analytic set under a
projection that is proper with finite fibres is analytic. -/
theorem finiteMapImage_isAnalyticSet {n q : ℕ} (hqn : q ≤ n) {U' : Set (Cn q)}
    {U'' : Set (Cn (n - q))} {X : Set (Cn n)} (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hprop : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hfin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) :
    IsAnalyticSet U' (projFirst q '' X) :=
  (finiteMapImage.1 hqn hU' hU'' hX hprop hfin).1

/-- Analytic part of `Catlin.Cited.finiteMapImage`: `dim π(A) = dim A` for analytic `A ⊆ X`. -/
theorem finiteMapImage_setDim {n q : ℕ} (hqn : q ≤ n) {U' : Set (Cn q)}
    {U'' : Set (Cn (n - q))} {X A : Set (Cn n)} (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hprop : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hfin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    (hA : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A) (hAX : A ⊆ X) :
    setDimWithBot (projFirst q '' A) = setDimWithBot A :=
  (finiteMapImage.1 hqn hU' hU'' hX hprop hfin).2.1 A hA hAX

/-- Analytic part of `Catlin.Cited.finiteMapImage`: the image of a pure `p`-dimensional `X` is
pure `p`-dimensional. -/
theorem finiteMapImage_isPureDimSet {n q p : ℕ} (hqn : q ≤ n) {U' : Set (Cn q)}
    {U'' : Set (Cn (n - q))} {X : Set (Cn n)} (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hprop : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hfin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) (hpure : IsPureDimSet p X) :
    IsPureDimSet p (projFirst q '' X) :=
  (finiteMapImage.1 hqn hU' hU'' hX hprop hfin).2.2 p hpure

/-- The analytic part applied to an analytic subset `A ⊆ X`: `π(A)` is analytic in `U'`
(properness and finite fibres pass from `X` to `A`). -/
theorem finiteMapImage_isAnalyticSet_of_subset {n q : ℕ} (hqn : q ≤ n) {U' : Set (Cn q)}
    {U'' : Set (Cn (n - q))} {X A : Set (Cn n)} (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hprop : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hfin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    (hA : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A) (hAX : A ⊆ X) :
    IsAnalyticSet U' (projFirst q '' A) :=
  finiteMapImage_isAnalyticSet hqn hU' hU'' hA
    (isCompact_inter_preimage_of_subset hA hAX hX.2.1 hprop) (finite_fibre_of_subset hAX hfin)

/-- Algebraic part of `Catlin.Cited.finiteMapImage` (homogeneous `X` with `X ∩ L_q ⊆ {0}`):
`π` is proper and has finite fibres on `X`, and `π(X)` is a homogeneous algebraic set. -/
theorem finiteMapImage_homog {n q : ℕ} (hqn : q ≤ n) {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0}) :
    (∀ K : Set (Cn q), IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) ∧
    (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) ∧
    IsHomogAlgebraicSet (projFirst q '' X) :=
  let h := finiteMapImage.2 hqn hX hL
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Algebraic part of `Catlin.Cited.finiteMapImage`: `dim π(A) = dim A` for every analytic
`A ⊆ X` (in particular for algebraic subcones of `X`). -/
theorem finiteMapImage_homog_setDim {n q : ℕ} (hqn : q ≤ n) {X A : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0})
    (hA : IsAnalyticSet Set.univ A) (hAX : A ⊆ X) :
    setDimWithBot (projFirst q '' A) = setDimWithBot A :=
  (finiteMapImage.2 hqn hX hL).2.2.2.1 A hA hAX

/-- Algebraic part of `Catlin.Cited.finiteMapImage`: the image of a pure `p`-dimensional
homogeneous algebraic `X` with `X ∩ L_q ⊆ {0}` is pure `p`-dimensional. -/
theorem finiteMapImage_homog_isPureDimSet {n q p : ℕ} (hqn : q ≤ n) {X : Set (Cn n)}
    (hX : IsHomogAlgebraicSet X) (hL : X ∩ (coordKernelLq n q : Set (Cn n)) ⊆ {0})
    (hpure : IsPureDimSet p X) : IsPureDimSet p (projFirst q '' X) :=
  (finiteMapImage.2 hqn hX hL).2.2.2.2 p hpure

end Catlin.Cited

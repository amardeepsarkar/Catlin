import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Calculus.TangentDerivativeAux

/-!
# Catlin.Standard.Calculus.BracketTangent

Lie brackets of tangent vector fields on embedded `C^r` (`2 ≤ r ≤ ∞`) submanifolds in real normed
and finite-dimensional spaces, together with smoothness preservation, right-normed iterated brackets,
and polynomial vector field bridges on `EuclideanSpace ℝ Q`.

Used by `Catlin.Cited.bracketTangent` (blueprint `found:bracket-tangent`, Lee Cor. 8.32) and
downstream users (`c84:lem:7.1`, `found:bracket-restriction`, `df78:prop:2`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.BracketTangent

open Catlin.Standard.Calculus

/-! ### 1. Lie brackets and Schwarz symmetry cancellation on real normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lie bracket of vector fields `X, Y : E → E` on a real normed space `E`,
`[X, Y](z) = DY(z)(X(z)) - DX(z)(Y(z))`, matching `[X, Y]φ = X(Yφ) - Y(Xφ)`. -/
noncomputable def lieBracket (X Y : E → E) (z : E) : E :=
  fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

@[simp] theorem lieBracket_apply (X Y : E → E) (z : E) :
    lieBracket X Y z = fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) := rfl

theorem lieBracket_antisymm (X Y : E → E) (z : E) :
    lieBracket X Y z = -lieBracket Y X z := by
  simp [lieBracket, neg_sub]

/-- Right-normed iterated Lie bracket `[X₁, [X₂, …, [X_k, Y]…]] = Xs.foldr lieBracket Y`. -/
noncomputable def rightBracket : List (E → E) → (E → E) → (E → E)
  | [], Y => Y
  | X :: Xs, Y => lieBracket X (rightBracket Xs Y)

@[simp] theorem rightBracket_nil (Y : E → E) :
    rightBracket ([] : List (E → E)) Y = Y := rfl

@[simp] theorem rightBracket_cons (X : E → E) (Xs : List (E → E)) (Y : E → E) :
    rightBracket (X :: Xs) Y = lieBracket X (rightBracket Xs Y) := rfl

theorem rightBracket_eq_foldr (Xs : List (E → E)) (Y : E → E) :
    rightBracket Xs Y = Xs.foldr lieBracket Y := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih => simp [rightBracket, ih]

/-- For `φ : E → F` of class `C^2` at `z` and vector fields `X, Y : E → E` differentiable at `z`,
`dφ_z([X, Y](z)) = d(dφ(·)(Y(·)))_z(X(z)) - d(dφ(·)(X(·)))_z(Y(z))` by symmetry of `d²φ(z)`. -/
theorem fderiv_lieBracket_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {X Y : E → E} {z : E}
    (hφ : ContDiffAt ℝ 2 φ z) (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    fderiv ℝ φ z (lieBracket X Y z) =
      fderiv ℝ (fun w => fderiv ℝ φ w (Y w)) z (X z) -
        fderiv ℝ (fun w => fderiv ℝ φ w (X w)) z (Y z) := by
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ φ z := hφ.isSymmSndFDerivAt (by simp)
  have h1 := fderiv_clm_apply hφ' hY
  have h2 := fderiv_clm_apply hφ' hX
  have h1z : fderiv ℝ (fun w => fderiv ℝ φ w (Y w)) z (X z) =
      fderiv ℝ φ z (fderiv ℝ Y z (X z)) + fderiv ℝ (fderiv ℝ φ) z (X z) (Y z) := by
    rw [h1]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have h2z : fderiv ℝ (fun w => fderiv ℝ φ w (X w)) z (Y z) =
      fderiv ℝ φ z (fderiv ℝ X z (Y z)) + fderiv ℝ (fderiv ℝ φ) z (Y z) (X z) := by
    rw [h2]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [h1z, h2z, lieBracket_apply, map_sub, hsymm (X z) (Y z)]
  abel

/-- Smoothness (`C^s`) of `lieBracket X Y` on an open set `U` when `X, Y` are `C^{s+1}` on `U`. -/
theorem contDiffOn_lieBracket {s : ℕ∞ω} {U : Set E} (hU : IsOpen U)
    {X Y : E → E} (hX : ContDiffOn ℝ (s + 1) X U) (hY : ContDiffOn ℝ (s + 1) Y U) :
    ContDiffOn ℝ s (lieBracket X Y) U := by
  have hle : s ≤ s + 1 := le_self_add
  have hXs : ContDiffOn ℝ s X U := hX.of_le hle
  have hYs : ContDiffOn ℝ s Y U := hY.of_le hle
  have hDX : ContDiffOn ℝ s (fderiv ℝ X) U := hX.fderiv_of_isOpen hU le_rfl
  have hDY : ContDiffOn ℝ s (fderiv ℝ Y) U := hY.fderiv_of_isOpen hU le_rfl
  exact (hDY.clm_apply hXs).sub (hDX.clm_apply hYs)

/-- `C^∞` regularity of `lieBracket X Y` on an open set `U`. -/
theorem contDiffOn_lieBracket_top {U : Set E} (hU : IsOpen U)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (lieBracket X Y) U :=
  contDiffOn_lieBracket hU (s := ∞) (by simpa using hX) (by simpa using hY)

/-- Global `C^∞` regularity of `lieBracket X Y`. -/
theorem contDiff_lieBracket_top {X Y : E → E}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (lieBracket X Y) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_lieBracket_top isOpen_univ hX.contDiffOn hY.contDiffOn

/-- `C^∞` regularity of `rightBracket Xs Y` on an open set `U`. -/
theorem contDiffOn_rightBracket_top {U : Set E} (hU : IsOpen U)
    {Xs : List (E → E)} {Y : E → E}
    (hXs : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (rightBracket Xs Y) U := by
  induction Xs with
  | nil => exact hY
  | cons X Xs ih =>
      exact contDiffOn_lieBracket_top hU (hXs X List.mem_cons_self)
        (ih fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ))

/-- Global `C^∞` regularity of `rightBracket Xs Y`. -/
theorem contDiff_rightBracket_top {Xs : List (E → E)} {Y : E → E}
    (hXs : ∀ X ∈ Xs, ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (rightBracket Xs Y) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_rightBracket_top isOpen_univ
    (fun X hX => (hXs X hX).contDiffOn) hY.contDiffOn

/-- Pointwise bracket tangency into `vanishingTangentCr 2 M z` on any real normed space `E`,
requiring only differentiability of `X, Y` at `z` and `tangentSpaceCr 1` tangency along `M` near
`z`. -/
theorem lieBracket_mem_vanishingTangentCr_two_of_nhdsWithin
    {M : Set E} {z : E} (hz : z ∈ M)
    {X Y : E → E} (hX_diff : DifferentiableAt ℝ X z) (hY_diff : DifferentiableAt ℝ Y z)
    (hX_tan : ∀ᶠ w in nhdsWithin z M, X w ∈ tangentSpaceCr 1 M w)
    (hY_tan : ∀ᶠ w in nhdsWithin z M, Y w ∈ tangentSpaceCr 1 M w) :
    lieBracket X Y z ∈ vanishingTangentCr 2 M z := by
  intro φ ⟨W, hW_open, hzW, hφ_sm, hφ_van⟩
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ_sm.contDiffAt (hW_open.mem_nhds hzW)
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hXz : X z ∈ tangentSpaceCr 1 M z := pure_le_nhdsWithin hz hX_tan
  have hYz : Y z ∈ tangentSpaceCr 1 M z := pure_le_nhdsWithin hz hY_tan
  have hvan_field : ∀ {Z : E → E},
      (∀ᶠ w in nhdsWithin z M, Z w ∈ tangentSpaceCr 1 M w) →
      ∀ᶠ w in nhdsWithin z M, fderiv ℝ φ w (Z w) = 0 := by
    intro Z hZ_tan
    filter_upwards [hZ_tan, nhdsWithin_le_nhds (hW_open.mem_nhds hzW), self_mem_nhdsWithin] with
      w hwZ hwW hwM
    have hφw_diff : DifferentiableAt ℝ φ w :=
      (hφ_sm.contDiffAt (hW_open.mem_nhds hwW)).differentiableAt two_ne_zero
    have hφw_van : ∀ᶠ u in nhdsWithin w M, φ u = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hW_open.mem_nhds hwW] with u huW huM
      exact hφ_van u ⟨huM, huW⟩
    exact embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin hwM hwZ hφw_diff hφw_van
  have hdiff_Y : DifferentiableAt ℝ (fun w => fderiv ℝ φ w (Y w)) z :=
    hφ'.clm_apply hY_diff
  have hdiff_X : DifferentiableAt ℝ (fun w => fderiv ℝ φ w (X w)) z :=
    hφ'.clm_apply hX_diff
  have hXY : fderiv ℝ (fun w => fderiv ℝ φ w (Y w)) z (X z) = 0 :=
    embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin hz hXz hdiff_Y (hvan_field hY_tan)
  have hYX : fderiv ℝ (fun w => fderiv ℝ φ w (X w)) z (Y z) = 0 :=
    embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin hz hYz hdiff_X (hvan_field hX_tan)
  rw [fderiv_lieBracket_eq hφ2 hX_diff hY_diff, hXY, hYX, sub_zero]

end NormedSpace

/-! ### 2. Tangency of brackets and iterated brackets on finite-dimensional `C^r` (`2 ≤ r`) submanifolds -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise bracket tangency on an embedded `C^r` (`2 ≤ r`) submanifold `M ⊆ E` from
differentiability at `z` and local tangency along `M` near `z`. -/
theorem lieBracket_mem_tangentSpaceCr_of_nhdsWithin {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M)
    {z : E} (hz : z ∈ M) {X Y : E → E}
    (hX_diff : DifferentiableAt ℝ X z) (hY_diff : DifferentiableAt ℝ Y z)
    (hX_tan : ∀ᶠ w in nhdsWithin z M, X w ∈ tangentSpaceCr r M w)
    (hY_tan : ∀ᶠ w in nhdsWithin z M, Y w ∈ tangentSpaceCr r M w) :
    lieBracket X Y z ∈ tangentSpaceCr r M z := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := le_trans (by simp) hr
  have hM2 : IsEmbeddedSubmanifoldCr 2 M := hM.of_le hr
  have hconv : ∀ {Z : E → E},
      (∀ᶠ w in nhdsWithin z M, Z w ∈ tangentSpaceCr r M w) →
      ∀ᶠ w in nhdsWithin z M, Z w ∈ tangentSpaceCr 1 M w := by
    intro Z hZ
    filter_upwards [hZ, self_mem_nhdsWithin] with w hwZ hwM
    change Z w ∈ tangentSpaceC1 M w
    rw [← tangentSpaceCr_eq_tangentSpaceC1 hr1 hM hwM]
    exact hwZ
  have hmem2 : lieBracket X Y z ∈ vanishingTangentCr 2 M z :=
    lieBracket_mem_vanishingTangentCr_two_of_nhdsWithin hz hX_diff hY_diff
      (hconv hX_tan) (hconv hY_tan)
  rw [tangentSpaceCr_eq_tangentSpaceC1 hr1 hM hz,
    ← tangentSpaceCr_eq_tangentSpaceC1 (by simp : (1 : WithTop ℕ∞) ≤ 2) hM2 hz,
    tangentSpaceCr_eq_vanishingTangentCr (by simp : (1 : WithTop ℕ∞) ≤ 2) hM2 hz]
  exact hmem2

/-- Pointwise bracket tangency into `vanishingTangentCr r M z` (`2 ≤ r`). -/
theorem lieBracket_mem_vanishingTangentCr_of_nhdsWithin {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M)
    {z : E} (hz : z ∈ M) {X Y : E → E}
    (hX_diff : DifferentiableAt ℝ X z) (hY_diff : DifferentiableAt ℝ Y z)
    (hX_tan : ∀ᶠ w in nhdsWithin z M, X w ∈ vanishingTangentCr r M w)
    (hY_tan : ∀ᶠ w in nhdsWithin z M, Y w ∈ vanishingTangentCr r M w) :
    lieBracket X Y z ∈ vanishingTangentCr r M z := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := le_trans (by simp) hr
  have hconv : ∀ {Z : E → E},
      (∀ᶠ w in nhdsWithin z M, Z w ∈ vanishingTangentCr r M w) →
      ∀ᶠ w in nhdsWithin z M, Z w ∈ tangentSpaceCr r M w := by
    intro Z hZ
    filter_upwards [hZ, self_mem_nhdsWithin] with w hwZ hwM
    rwa [tangentSpaceCr_eq_vanishingTangentCr hr1 hM hwM]
  rw [← tangentSpaceCr_eq_vanishingTangentCr hr1 hM hz]
  exact lieBracket_mem_tangentSpaceCr_of_nhdsWithin hr hM hz hX_diff hY_diff
    (hconv hX_tan) (hconv hY_tan)

/-- Bracket tangency on `M ∩ U` for `C^1` vector fields on an open set `U` tangent along `M ∩ U`
(`2 ≤ r`). -/
theorem lieBracket_mem_tangentSpaceCr_on {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) {X Y : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hX_tan : ∀ w ∈ M ∩ U, X w ∈ tangentSpaceCr r M w)
    (hY_tan : ∀ w ∈ M ∩ U, Y w ∈ tangentSpaceCr r M w) :
    ∀ z ∈ M ∩ U, lieBracket X Y z ∈ tangentSpaceCr r M z := by
  rintro z ⟨hzM, hzU⟩
  have hX_diff : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hY_diff : DifferentiableAt ℝ Y z :=
    (hY.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hnhds : ∀ {Z : E → E},
      (∀ w ∈ M ∩ U, Z w ∈ tangentSpaceCr r M w) →
      ∀ᶠ w in nhdsWithin z M, Z w ∈ tangentSpaceCr r M w := by
    intro Z hZ
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU] with w hwU hwM
    exact hZ w ⟨hwM, hwU⟩
  exact lieBracket_mem_tangentSpaceCr_of_nhdsWithin hr hM hzM hX_diff hY_diff
    (hnhds hX_tan) (hnhds hY_tan)

/-- Bracket tangency on `M ∩ U` into `vanishingTangentCr r M` (`2 ≤ r`). -/
theorem lieBracket_mem_vanishingTangentCr_on {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) {X Y : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hX_tan : ∀ w ∈ M ∩ U, X w ∈ vanishingTangentCr r M w)
    (hY_tan : ∀ w ∈ M ∩ U, Y w ∈ vanishingTangentCr r M w) :
    ∀ z ∈ M ∩ U, lieBracket X Y z ∈ vanishingTangentCr r M z := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := le_trans (by simp) hr
  intro z hz
  rw [← tangentSpaceCr_eq_vanishingTangentCr hr1 hM hz.1]
  exact lieBracket_mem_tangentSpaceCr_on hr hU hM hX hY
    (fun w hw => (tangentSpaceCr_eq_vanishingTangentCr hr1 hM hw.1).symm ▸ hX_tan w hw)
    (fun w hw => (tangentSpaceCr_eq_vanishingTangentCr hr1 hM hw.1).symm ▸ hY_tan w hw) z hz

/-- Bracket tangency on `M` for `C^1` vector fields on an open set `U ⊇ M` (`2 ≤ r`). -/
theorem lieBracket_mem_tangentSpaceCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) (hMU : M ⊆ U) {X Y : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hX_tan : ∀ z ∈ M, X z ∈ tangentSpaceCr r M z)
    (hY_tan : ∀ z ∈ M, Y z ∈ tangentSpaceCr r M z) :
    ∀ z ∈ M, lieBracket X Y z ∈ tangentSpaceCr r M z :=
  fun z hz =>
    lieBracket_mem_tangentSpaceCr_on hr hU hM hX hY
      (fun w hw => hX_tan w hw.1) (fun w hw => hY_tan w hw.1) z ⟨hz, hMU hz⟩

/-- Bracket tangency on `M` into `vanishingTangentCr r M` for `C^1` vector fields on `U ⊇ M`
(`2 ≤ r`). -/
theorem lieBracket_mem_vanishingTangentCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) (hMU : M ⊆ U) {X Y : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hX_tan : ∀ z ∈ M, X z ∈ vanishingTangentCr r M z)
    (hY_tan : ∀ z ∈ M, Y z ∈ vanishingTangentCr r M z) :
    ∀ z ∈ M, lieBracket X Y z ∈ vanishingTangentCr r M z :=
  fun z hz =>
    lieBracket_mem_vanishingTangentCr_on hr hU hM hX hY
      (fun w hw => hX_tan w hw.1) (fun w hw => hY_tan w hw.1) z ⟨hz, hMU hz⟩

/-- Iterated right-normed bracket smoothness and tangency on `M ∩ U` (`2 ≤ r`). -/
theorem rightBracket_mem_tangentSpaceCr_on {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) {Xs : List (E → E)} {Y : E → E}
    (hXs_sm : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U)
    (hXs_tan : ∀ X ∈ Xs, ∀ w ∈ M ∩ U, X w ∈ tangentSpaceCr r M w)
    (hY_sm : ContDiffOn ℝ ∞ Y U)
    (hY_tan : ∀ w ∈ M ∩ U, Y w ∈ tangentSpaceCr r M w) :
    ContDiffOn ℝ ∞ (rightBracket Xs Y) U ∧
      ∀ z ∈ M ∩ U, rightBracket Xs Y z ∈ tangentSpaceCr r M z := by
  induction Xs with
  | nil => exact ⟨hY_sm, hY_tan⟩
  | cons X Xs ih =>
      have hX_mem : X ∈ X :: Xs := List.mem_cons_self
      have hXs_sub : ∀ Z ∈ Xs, Z ∈ X :: Xs := fun Z hZ => List.mem_cons_of_mem X hZ
      obtain ⟨hB_sm, hB_tan⟩ :=
        ih (fun Z hZ => hXs_sm Z (hXs_sub Z hZ)) (fun Z hZ => hXs_tan Z (hXs_sub Z hZ))
      refine ⟨contDiffOn_lieBracket_top hU (hXs_sm X hX_mem) hB_sm, ?_⟩
      exact lieBracket_mem_tangentSpaceCr_on hr hU hM
        ((hXs_sm X hX_mem).of_le (by simp)) (hB_sm.of_le (by simp))
        (hXs_tan X hX_mem) hB_tan

/-- Iterated right-normed bracket smoothness and tangency on `M ⊆ U` (`2 ≤ r`). -/
theorem rightBracket_mem_tangentSpaceCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) (hMU : M ⊆ U)
    {Xs : List (E → E)} {Y : E → E}
    (hXs_sm : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U)
    (hXs_tan : ∀ X ∈ Xs, ∀ z ∈ M, X z ∈ tangentSpaceCr r M z)
    (hY_sm : ContDiffOn ℝ ∞ Y U)
    (hY_tan : ∀ z ∈ M, Y z ∈ tangentSpaceCr r M z) :
    ContDiffOn ℝ ∞ (rightBracket Xs Y) U ∧
      ∀ z ∈ M, rightBracket Xs Y z ∈ tangentSpaceCr r M z := by
  obtain ⟨hsm, htan⟩ :=
    rightBracket_mem_tangentSpaceCr_on hr hU hM hXs_sm
      (fun X hX w hw => hXs_tan X hX w hw.1) hY_sm (fun w hw => hY_tan w hw.1)
  exact ⟨hsm, fun z hz => htan z ⟨hz, hMU hz⟩⟩

/-- Iterated right-normed bracket smoothness and tangency into `vanishingTangentCr r M` (`2 ≤ r`). -/
theorem rightBracket_mem_vanishingTangentCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr r M) (hMU : M ⊆ U)
    {Xs : List (E → E)} {Y : E → E}
    (hXs_sm : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U)
    (hXs_tan : ∀ X ∈ Xs, ∀ z ∈ M, X z ∈ vanishingTangentCr r M z)
    (hY_sm : ContDiffOn ℝ ∞ Y U)
    (hY_tan : ∀ z ∈ M, Y z ∈ vanishingTangentCr r M z) :
    ContDiffOn ℝ ∞ (rightBracket Xs Y) U ∧
      ∀ z ∈ M, rightBracket Xs Y z ∈ vanishingTangentCr r M z := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := le_trans (by simp) hr
  obtain ⟨hsm, htan⟩ :=
    rightBracket_mem_tangentSpaceCr hr hU hM hMU hXs_sm
      (fun X hX z hz => (tangentSpaceCr_eq_vanishingTangentCr hr1 hM hz).symm ▸ hXs_tan X hX z hz)
      hY_sm (fun z hz => (tangentSpaceCr_eq_vanishingTangentCr hr1 hM hz).symm ▸ hY_tan z hz)
  exact ⟨hsm, fun z hz => (tangentSpaceCr_eq_vanishingTangentCr hr1 hM hz) ▸ htan z hz⟩

end FiniteDimensional

/-! ### 3. Polynomial vector fields and `polyBracket` on `EuclideanSpace ℝ Q` -/

section PolyVectorField

variable {Q : Type*} [Fintype Q]

/-- Evaluate a polynomial vector field `X : Q → MvPolynomial Q ℝ` on `EuclideanSpace ℝ Q`. -/
noncomputable def evalPolyVF (X : Q → MvPolynomial Q ℝ) (x : EuclideanSpace ℝ Q) :
    EuclideanSpace ℝ Q :=
  (WithLp.equiv 2 (Q → ℝ)).symm (fun q => MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (X q))

/-- Coordinate Lie bracket of polynomial vector fields `X, Y : Q → MvPolynomial Q ℝ`. -/
noncomputable def polyBracket (X Y : Q → MvPolynomial Q ℝ) (q : Q) : MvPolynomial Q ℝ :=
  ∑ r : Q, (X r * MvPolynomial.pderiv r (Y q) - Y r * MvPolynomial.pderiv r (X q))

private theorem contDiff_mvPolyEval (P : MvPolynomial Q ℝ) :
    ContDiff ℝ ∞ (fun x : Q → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq =>
      have heq : (fun x : Q → ℝ => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q :=
        funext fun x => map_add _ _ _
      rw [heq]
      exact hp.add hq
  | mul_X p i hp =>
      have heq : (fun x : Q → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x p * x i :=
        funext fun x => by simp
      rw [heq]
      exact hp.mul (contDiff_apply ℝ ℝ i)

private theorem fderiv_mvPolyEval (P : MvPolynomial Q ℝ) (x v : Q → ℝ) :
    fderiv ℝ (fun y : Q → ℝ => MvPolynomial.eval y P) x v =
      ∑ r : Q, v r * MvPolynomial.eval x (MvPolynomial.pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have heq : (fun y : Q → ℝ => MvPolynomial.eval y (MvPolynomial.C c)) = fun _ => c := by
        funext y; simp
      rw [heq, fderiv_const_apply]
      simp
  | add p q hp hq =>
      have heq : (fun y : Q → ℝ => MvPolynomial.eval y (p + q)) =
          (fun y => MvPolynomial.eval y p) + (fun y => MvPolynomial.eval y q) := by
        funext y; simp
      have hp_diff : DifferentiableAt ℝ (fun y : Q → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPolyEval p).contDiffAt.differentiableAt (by simp)
      have hq_diff : DifferentiableAt ℝ (fun y : Q → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPolyEval q).contDiffAt.differentiableAt (by simp)
      rw [heq, fderiv_add hp_diff hq_diff, add_apply, hp, hq]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
      have heq : (fun y : Q → ℝ => MvPolynomial.eval y (p * MvPolynomial.X i)) =
          (fun y => MvPolynomial.eval y p) * (fun y => y i) := by
        funext y; simp
      have hp_diff : DifferentiableAt ℝ (fun y : Q → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPolyEval p).contDiffAt.differentiableAt (by simp)
      have hi_diff : DifferentiableAt ℝ (fun y : Q → ℝ => y i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) i).differentiableAt
      have hfi : fderiv ℝ (fun y : Q → ℝ => y i) x v = v i := by
        have hproj : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) i) x :=
          ContinuousLinearMap.hasFDerivAt _
        exact congrArg (fun L : (Q → ℝ) →L[ℝ] ℝ => L v) hproj.fderiv
      rw [heq, fderiv_mul hp_diff hi_diff, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hp, hfi]
      classical
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.eval_add,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
      have hdelta : (∑ r : Q, v r * (MvPolynomial.eval x p *
          MvPolynomial.eval x ((Pi.single r (1 : MvPolynomial Q ℝ) : Q → MvPolynomial Q ℝ) i))) =
          v i * MvPolynomial.eval x p := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hi'
          exact False.elim (hi' (Finset.mem_univ i))
      have hleft : (∑ r : Q, v r * (MvPolynomial.eval x (MvPolynomial.pderiv r p) * x i)) =
          (∑ r : Q, v r * MvPolynomial.eval x (MvPolynomial.pderiv r p)) * x i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hleft, hdelta]
      ring

theorem contDiff_evalPolyVF (X : Q → MvPolynomial Q ℝ) :
    ContDiff ℝ ∞ (evalPolyVF X) :=
  (EuclideanSpace.equiv Q ℝ).symm.contDiff.comp
    ((contDiff_pi.mpr fun q => contDiff_mvPolyEval (X q)).comp (EuclideanSpace.equiv Q ℝ).contDiff)

theorem evalPolyVF_polyBracket (X Y : Q → MvPolynomial Q ℝ) :
    evalPolyVF (polyBracket X Y) = lieBracket (evalPolyVF X) (evalPolyVF Y) := by
  funext x
  apply (WithLp.equiv 2 (Q → ℝ)).injective
  ext q
  have hcoord_deriv : ∀ (Z : Q → MvPolynomial Q ℝ) (v : EuclideanSpace ℝ Q),
      (fderiv ℝ (evalPolyVF Z) x v) q =
        ∑ r : Q, (WithLp.equiv 2 (Q → ℝ) v) r *
          MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (MvPolynomial.pderiv r (Z q)) := by
    intro Z v
    have hZ_diff : DifferentiableAt ℝ (evalPolyVF Z) x :=
      (contDiff_evalPolyVF Z).contDiffAt.differentiableAt (by simp)
    have hproj : HasFDerivAt
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) q).comp
          (EuclideanSpace.equiv Q ℝ).toContinuousLinearMap)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) q).comp
          (EuclideanSpace.equiv Q ℝ).toContinuousLinearMap) (evalPolyVF Z x) :=
      ContinuousLinearMap.hasFDerivAt _
    have hcomp := hproj.comp x hZ_diff.hasFDerivAt
    have hlhs : (fun y => (evalPolyVF Z y) q) =
        fun y => MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) y) (Z q) := by
      funext y; rfl
    have hrhs : (fun y => MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) y) (Z q)) =
        (fun u : Q → ℝ => MvPolynomial.eval u (Z q)) ∘ (EuclideanSpace.equiv Q ℝ) := rfl
    have hpoly_diff : DifferentiableAt ℝ (fun u : Q → ℝ => MvPolynomial.eval u (Z q))
        (WithLp.equiv 2 (Q → ℝ) x) :=
      (contDiff_mvPolyEval (Z q)).contDiffAt.differentiableAt (by simp)
    have hcomp2 := hpoly_diff.hasFDerivAt.comp x
      (EuclideanSpace.equiv Q ℝ).toContinuousLinearMap.hasFDerivAt
    have heq_fderiv :
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) q).comp
          (EuclideanSpace.equiv Q ℝ).toContinuousLinearMap).comp (fderiv ℝ (evalPolyVF Z) x) =
        (fderiv ℝ (fun u : Q → ℝ => MvPolynomial.eval u (Z q))
          (WithLp.equiv 2 (Q → ℝ) x)).comp (EuclideanSpace.equiv Q ℝ).toContinuousLinearMap := by
      have h1 := hcomp.fderiv
      have h2 := hcomp2.fderiv
      change fderiv ℝ (fun y => (evalPolyVF Z y) q) x = _ at h1
      rw [hlhs, hrhs] at h1
      exact h1.symm.trans h2
    have hv := congrArg (fun L : EuclideanSpace ℝ Q →L[ℝ] ℝ => L v) heq_fderiv
    simpa [ContinuousLinearMap.comp_apply, fderiv_mvPolyEval] using hv
  change MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (polyBracket X Y q) =
    (fderiv ℝ (evalPolyVF Y) x (evalPolyVF X x) -
      fderiv ℝ (evalPolyVF X) x (evalPolyVF Y x)) q
  have hR1 : (fderiv ℝ (evalPolyVF Y) x (evalPolyVF X x)) q =
      ∑ r : Q, (WithLp.equiv 2 (Q → ℝ) (evalPolyVF X x)) r *
        MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (MvPolynomial.pderiv r (Y q)) :=
    hcoord_deriv Y (evalPolyVF X x)
  have hR2 : (fderiv ℝ (evalPolyVF X) x (evalPolyVF Y x)) q =
      ∑ r : Q, (WithLp.equiv 2 (Q → ℝ) (evalPolyVF Y x)) r *
        MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (MvPolynomial.pderiv r (X q)) :=
    hcoord_deriv X (evalPolyVF Y x)
  rw [PiLp.sub_apply, hR1, hR2, polyBracket, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hXr : (WithLp.equiv 2 (Q → ℝ) (evalPolyVF X x)) r =
      MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (X r) := rfl
  have hYr : (WithLp.equiv 2 (Q → ℝ) (evalPolyVF Y x)) r =
      MvPolynomial.eval (WithLp.equiv 2 (Q → ℝ) x) (Y r) := rfl
  rw [hXr, hYr]
  simp only [map_sub, map_mul]

theorem evalPolyVF_foldr_polyBracket (Xs : List (Q → MvPolynomial Q ℝ))
    (Y : Q → MvPolynomial Q ℝ) :
    evalPolyVF (Xs.foldr polyBracket Y) =
      rightBracket (Xs.map evalPolyVF) (evalPolyVF Y) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
      simp only [List.foldr_cons, List.map_cons, rightBracket_cons]
      rw [evalPolyVF_polyBracket, ih]

/-- If polynomial vector fields `X, Y : Q → MvPolynomial Q ℝ` are tangent to an embedded `C^r`
(`2 ≤ r`) submanifold `M ⊆ EuclideanSpace ℝ Q`, then `polyBracket X Y` is tangent to `M`. -/
theorem polyBracket_mem_vanishingTangentCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {M : Set (EuclideanSpace ℝ Q)}
    (hM : IsEmbeddedSubmanifoldCr r M) {X Y : Q → MvPolynomial Q ℝ}
    (hX_tan : ∀ x ∈ M, evalPolyVF X x ∈ vanishingTangentCr r M x)
    (hY_tan : ∀ x ∈ M, evalPolyVF Y x ∈ vanishingTangentCr r M x) :
    ∀ x ∈ M, evalPolyVF (polyBracket X Y) x ∈ vanishingTangentCr r M x := by
  rw [evalPolyVF_polyBracket]
  exact lieBracket_mem_vanishingTangentCr hr isOpen_univ hM (Set.subset_univ M)
    ((contDiff_evalPolyVF X).contDiffOn.of_le (by simp))
    ((contDiff_evalPolyVF Y).contDiffOn.of_le (by simp))
    hX_tan hY_tan

/-- Iterated right-normed polynomial Lie brackets of fields tangent to `M ⊆ EuclideanSpace ℝ Q`
(`2 ≤ r`) are tangent to `M` at all points of `M`. -/
theorem foldr_polyBracket_mem_vanishingTangentCr {r : WithTop ℕ∞}
    (hr : (2 : WithTop ℕ∞) ≤ r) {M : Set (EuclideanSpace ℝ Q)}
    (hM : IsEmbeddedSubmanifoldCr r M)
    {Xs : List (Q → MvPolynomial Q ℝ)} {Y : Q → MvPolynomial Q ℝ}
    (hXs_tan : ∀ X ∈ Xs, ∀ x ∈ M, evalPolyVF X x ∈ vanishingTangentCr r M x)
    (hY_tan : ∀ x ∈ M, evalPolyVF Y x ∈ vanishingTangentCr r M x) :
    ∀ x ∈ M, evalPolyVF (Xs.foldr polyBracket Y) x ∈ vanishingTangentCr r M x := by
  rw [evalPolyVF_foldr_polyBracket]
  refine (rightBracket_mem_vanishingTangentCr hr isOpen_univ hM (Set.subset_univ M)
    (Xs := Xs.map evalPolyVF) ?_ ?_ (contDiff_evalPolyVF Y).contDiffOn hY_tan).2
  · intro Z hZ
    rcases List.mem_map.mp hZ with ⟨X, _, rfl⟩
    exact (contDiff_evalPolyVF X).contDiffOn
  · intro Z hZ
    rcases List.mem_map.mp hZ with ⟨X, hX, rfl⟩
    exact hXs_tan X hX

end PolyVectorField

end Catlin.Standard.Calculus.BracketTangent

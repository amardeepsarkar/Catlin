import Catlin.Standard.Calculus.BracketTangent
import Catlin.Cited.TangentDerivative
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.NullTangentFields

/-!
# Brackets of tangent fields (`found:bracket-tangent`)

Formalizes `Catlin.Cited.bracketTangent` (blueprint `found:bracket-tangent`, Lee Cor. 8.32) from
`Catlin.Standard.Calculus.BracketTangent`, together with `vanishingTangentCr` / `tangentSpaceC1`
and local (`M ∩ U`) projections, iterated right-normed bracket closure, polynomial vector field
corollaries on `EuclideanSpace ℝ Q` (for `c84:lem:7.1`), and real `CVField n` bridges on `ℂ^n`
(for `found:bracket-restriction` and `df78:prop:2`).
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-! ### Main leaf statement on finite-dimensional real normed spaces -/

/-- [found:bracket-tangent] Brackets of tangent fields.
If `X, Y : E → E` are `C^∞` vector fields on an open set `U` containing an embedded `C^∞`
submanifold `M ⊆ E` (in a finite-dimensional real normed space `E`), and both `X z` and `Y z`
are tangent to `M` (`X z, Y z ∈ tangentSpaceCr ∞ M z`) at all points `z ∈ M`, then their Lie
bracket `[X, Y](z) = DY(z)(X(z)) - DX(z)(Y(z))` is tangent to `M` at all points `z ∈ M`.
Reference: John M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Cor. 8.32. -/
theorem bracketTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M) (hMU : M ⊆ U)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hX_tan : ∀ z ∈ M, X z ∈ tangentSpaceCr ∞ M z)
    (hY_tan : ∀ z ∈ M, Y z ∈ tangentSpaceCr ∞ M z) :
    ∀ z ∈ M, fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) ∈ tangentSpaceCr ∞ M z :=
  BracketTangent.lieBracket_mem_tangentSpaceCr (by simp) hU hM hMU
    (hX.of_le (by simp)) (hY.of_le (by simp)) hX_tan hY_tan

/-! ### Local, `vanishingTangentCr`, `C^1`-tangent, and iterated-bracket projections -/

/-- Local (`M ∩ U`) version of `Catlin.Cited.bracketTangent` without requiring `M ⊆ U`. -/
theorem bracketTangent_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hX_tan : ∀ w ∈ M ∩ U, X w ∈ tangentSpaceCr ∞ M w)
    (hY_tan : ∀ w ∈ M ∩ U, Y w ∈ tangentSpaceCr ∞ M w) :
    ∀ z ∈ M ∩ U, fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) ∈ tangentSpaceCr ∞ M z :=
  BracketTangent.lieBracket_mem_tangentSpaceCr_on (by simp) hU hM
    (hX.of_le (by simp)) (hY.of_le (by simp)) hX_tan hY_tan

/-- Variant of `Catlin.Cited.bracketTangent` phrased via `vanishingTangentCr ∞ M`. -/
theorem bracketTangent_vanishing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M) (hMU : M ⊆ U)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hX_tan : ∀ z ∈ M, X z ∈ vanishingTangentCr ∞ M z)
    (hY_tan : ∀ z ∈ M, Y z ∈ vanishingTangentCr ∞ M z) :
    ∀ z ∈ M, fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) ∈ vanishingTangentCr ∞ M z :=
  BracketTangent.lieBracket_mem_vanishingTangentCr (by simp) hU hM hMU
    (hX.of_le (by simp)) (hY.of_le (by simp)) hX_tan hY_tan

/-- Variant of `Catlin.Cited.bracketTangent` phrased via `tangentSpaceC1 M`. -/
theorem bracketTangent_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M) (hMU : M ⊆ U)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hX_tan : ∀ z ∈ M, X z ∈ tangentSpaceC1 M z)
    (hY_tan : ∀ z ∈ M, Y z ∈ tangentSpaceC1 M z) :
    ∀ z ∈ M, fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) ∈ tangentSpaceC1 M z := by
  have hr : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  intro z hz
  rw [← tangentSpaceCr_eq_tangentSpaceC1 hr hM hz]
  exact bracketTangent hU hM hMU hX hY
    (fun w hw => (tangentSpaceCr_eq_tangentSpaceC1 hr hM hw).symm ▸ hX_tan w hw)
    (fun w hw => (tangentSpaceCr_eq_tangentSpaceC1 hr hM hw).symm ▸ hY_tan w hw) z hz

/-- Iterated right-normed brackets of smooth tangent fields remain smooth on `U` and tangent to `M`. -/
theorem bracketTangent_rightBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M) (hMU : M ⊆ U)
    {Xs : _root_.List (E → E)} {Y : E → E}
    (hXs_sm : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U)
    (hXs_tan : ∀ X ∈ Xs, ∀ z ∈ M, X z ∈ tangentSpaceCr ∞ M z)
    (hY_sm : ContDiffOn ℝ ∞ Y U)
    (hY_tan : ∀ z ∈ M, Y z ∈ tangentSpaceCr ∞ M z) :
    ContDiffOn ℝ ∞ (BracketTangent.rightBracket Xs Y) U ∧
      ∀ z ∈ M, BracketTangent.rightBracket Xs Y z ∈ tangentSpaceCr ∞ M z :=
  BracketTangent.rightBracket_mem_tangentSpaceCr (by simp) hU hM hMU hXs_sm hXs_tan hY_sm hY_tan

/-- Iterated right-normed brackets in `vanishingTangentCr ∞ M` (matching `c84:lem:7.1`). -/
theorem bracketTangent_vanishing_rightBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U M : Set E} (hU : IsOpen U)
    (hM : IsEmbeddedSubmanifoldCr ∞ M) (hMU : M ⊆ U)
    {Xs : _root_.List (E → E)} {Y : E → E}
    (hXs_sm : ∀ X ∈ Xs, ContDiffOn ℝ ∞ X U)
    (hXs_tan : ∀ X ∈ Xs, ∀ z ∈ M, X z ∈ vanishingTangentCr ∞ M z)
    (hY_sm : ContDiffOn ℝ ∞ Y U)
    (hY_tan : ∀ z ∈ M, Y z ∈ vanishingTangentCr ∞ M z) :
    ContDiffOn ℝ ∞ (BracketTangent.rightBracket Xs Y) U ∧
      ∀ z ∈ M, BracketTangent.rightBracket Xs Y z ∈ vanishingTangentCr ∞ M z :=
  BracketTangent.rightBracket_mem_vanishingTangentCr (by simp) hU hM hMU
    hXs_sm hXs_tan hY_sm hY_tan

/-! ### Polynomial vector fields on `EuclideanSpace ℝ Q` (`c84:lem:7.1`) -/

/-- Single polynomial Lie bracket of fields tangent to an embedded `C^∞` submanifold
`M ⊆ EuclideanSpace ℝ Q` is tangent to `M`. -/
theorem bracketTangent_poly {Q : Type*} [Fintype Q] {M : Set (EuclideanSpace ℝ Q)}
    (hM : IsEmbeddedSubmanifoldCr ∞ M) {X Y : Q → MvPolynomial Q ℝ}
    (hX_tan : ∀ x ∈ M, BracketTangent.evalPolyVF X x ∈ vanishingTangentCr ∞ M x)
    (hY_tan : ∀ x ∈ M, BracketTangent.evalPolyVF Y x ∈ vanishingTangentCr ∞ M x) :
    ∀ x ∈ M, BracketTangent.evalPolyVF (BracketTangent.polyBracket X Y) x ∈
      vanishingTangentCr ∞ M x :=
  BracketTangent.polyBracket_mem_vanishingTangentCr (by simp) hM hX_tan hY_tan

/-- Iterated right-normed polynomial Lie brackets (`Xs.foldr polyBracket Y`) of fields tangent
to an embedded `C^∞` submanifold `M ⊆ EuclideanSpace ℝ Q` are tangent to `M` (`c84:lem:7.1`
Step 12). -/
theorem bracketTangent_poly_foldr {Q : Type*} [Fintype Q] {M : Set (EuclideanSpace ℝ Q)}
    (hM : IsEmbeddedSubmanifoldCr ∞ M)
    {Xs : _root_.List (Q → MvPolynomial Q ℝ)} {Y : Q → MvPolynomial Q ℝ}
    (hXs_tan : ∀ X ∈ Xs, ∀ x ∈ M, BracketTangent.evalPolyVF X x ∈ vanishingTangentCr ∞ M x)
    (hY_tan : ∀ x ∈ M, BracketTangent.evalPolyVF Y x ∈ vanishingTangentCr ∞ M x) :
    ∀ x ∈ M, BracketTangent.evalPolyVF (Xs.foldr BracketTangent.polyBracket Y) x ∈
      vanishingTangentCr ∞ M x :=
  BracketTangent.foldr_polyBracket_mem_vanishingTangentCr (by simp) hM hXs_tan hY_tan

/-! ### Bridges to real `CVField n` on `ℂ^n` (`found:bracket-restriction`, `df78:prop:2`) -/

private theorem cvfield_bracket_hol_eq_lieBracket {n : ℕ} {U : Set (Cn n)}
    {X Y : CVField n} (hX_real : Catlin.DF78.IsRealOn U X)
    (hY_real : Catlin.DF78.IsRealOn U Y)
    {z : Cn n} (hz : z ∈ U)
    (hX_diff : DifferentiableAt ℝ X.hol z) (hY_diff : DifferentiableAt ℝ Y.hol z) :
    (X.bracket Y).hol z = BracketTangent.lieBracket X.hol Y.hol z := by
  have hcoord : ∀ {Z : CVField n}, DifferentiableAt ℝ Z.hol z → ∀ (k : Fin n) (v : Cn n),
      fderiv ℝ (Z.hol.coeff k) z v = (fderiv ℝ Z.hol z v) k := by
    intro Z hZ k v
    let projk : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
    have hcomp : HasFDerivAt (fun w => projk (Z.hol w)) (projk.comp (fderiv ℝ Z.hol z)) z :=
      projk.hasFDerivAt.comp z hZ.hasFDerivAt
    have hfn : (fun w => projk (Z.hol w)) = Z.hol.coeff k := rfl
    rw [hfn] at hcomp
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hcomp.fderiv
  apply Cn.ext
  intro k
  change X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z =
    (fderiv ℝ Y.hol z (X.hol z) - fderiv ℝ X.hol z (Y.hol z)) k
  rw [hX_real.apply_eq_fderiv hz, hY_real.apply_eq_fderiv hz,
    hcoord hY_diff k (X.hol z), hcoord hX_diff k (Y.hol z), PiLp.sub_apply]

/-- Local (`M ∩ U`) Lie bracket tangency for smooth real `CVField n` fields on `Cn n`. -/
theorem bracketTangent_realCVField_on {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M)
    {X Y : CVField n} (hX_sm : X.SmoothOn U) (hY_sm : Y.SmoothOn U)
    (hX_real : Catlin.DF78.IsRealOn U X) (hY_real : Catlin.DF78.IsRealOn U Y)
    (hX_tan : ∀ w ∈ M ∩ U, X.hol w ∈ Catlin.C84.realTangent M w)
    (hY_tan : ∀ w ∈ M ∩ U, Y.hol w ∈ Catlin.C84.realTangent M w) :
    ∀ z ∈ M ∩ U, (X.bracket Y).hol z ∈ Catlin.C84.realTangent M z := by
  rintro z ⟨hzM, hzU⟩
  have hX_diff : DifferentiableAt ℝ X.hol z :=
    (hX_sm.1.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hY_diff : DifferentiableAt ℝ Y.hol z :=
    (hY_sm.1.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  rw [cvfield_bracket_hol_eq_lieBracket hX_real hY_real hzU hX_diff hY_diff]
  exact BracketTangent.lieBracket_mem_vanishingTangentCr_on (by simp) hU
    (isEmbeddedSubmanifoldCr_top_of_c84 hM) (hX_sm.1.of_le (by simp))
    (hY_sm.1.of_le (by simp)) hX_tan hY_tan z ⟨hzM, hzU⟩

/-- Lie bracket tangency for smooth real `CVField n` fields on `U ⊇ M`
(`found:bracket-restriction`, `df78:prop:2`). -/
theorem bracketTangent_realCVField {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {X Y : CVField n} (hX_sm : X.SmoothOn U) (hY_sm : Y.SmoothOn U)
    (hX_real : Catlin.DF78.IsRealOn U X) (hY_real : Catlin.DF78.IsRealOn U Y)
    (hX_tan : ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    (hY_tan : ∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) :
    ∀ z ∈ M, (X.bracket Y).hol z ∈ Catlin.C84.realTangent M z :=
  fun z hz =>
    bracketTangent_realCVField_on hU hM hX_sm hY_sm hX_real hY_real
      (fun w hw => hX_tan w hw.1) (fun w hw => hY_tan w hw.1) z ⟨hz, hMU hz⟩

private theorem cvfield_bracket_smoothOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  refine ⟨(VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_,
    (VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_⟩
  · exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

/-- Iterated right-normed `Catlin.DF78.rightBracket` smoothness, reality, and tangency on `M ⊆ U`. -/
theorem bracketTangent_realCVField_rightBracket {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {Xs : _root_.List (CVField n)} {Y : CVField n}
    (hXs : ∀ X ∈ Xs, X.SmoothOn U ∧ Catlin.DF78.IsRealOn U X ∧
      ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    (hY_sm : Y.SmoothOn U) (hY_real : Catlin.DF78.IsRealOn U Y)
    (hY_tan : ∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) :
    (Catlin.DF78.rightBracket Xs Y).SmoothOn U ∧
      Catlin.DF78.IsRealOn U (Catlin.DF78.rightBracket Xs Y) ∧
      ∀ z ∈ M, (Catlin.DF78.rightBracket Xs Y).hol z ∈ Catlin.C84.realTangent M z := by
  induction Xs with
  | nil => exact ⟨hY_sm, hY_real, hY_tan⟩
  | cons X Xs ih =>
      obtain ⟨hX_sm, hX_real, hX_tan⟩ := hXs X _root_.List.mem_cons_self
      obtain ⟨hB_sm, hB_real, hB_tan⟩ :=
        ih fun Z hZ => hXs Z (_root_.List.mem_cons_of_mem X hZ)
      exact ⟨cvfield_bracket_smoothOn hU hX_sm hB_sm,
        Catlin.DF78.IsRealOn.bracket hU hX_real hB_real,
        bracketTangent_realCVField hU hM hMU hX_sm hB_sm hX_real hB_real hX_tan hB_tan⟩

/-- Every bracket in `Catlin.DF78.iteratedBrackets G` of smooth real tangent fields on `U ⊇ M`
is smooth on `U`, real on `U`, and tangent to `M` along `M`. -/
theorem bracketTangent_realCVField_iteratedBrackets {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {G : Set (CVField n)}
    (hG : ∀ X ∈ G, X.SmoothOn U ∧ Catlin.DF78.IsRealOn U X ∧
      ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    {B : CVField n} (hB : B ∈ Catlin.DF78.iteratedBrackets G) :
    B.SmoothOn U ∧ Catlin.DF78.IsRealOn U B ∧
      ∀ z ∈ M, B.hol z ∈ Catlin.C84.realTangent M z := by
  rcases hB with ⟨Xs, Y, hXs, hY, rfl⟩
  obtain ⟨hY_sm, hY_real, hY_tan⟩ := hG Y hY
  exact bracketTangent_realCVField_rightBracket hU hM hMU
    (fun X hX => hG X (hXs X hX)) hY_sm hY_real hY_tan

end Catlin.Cited

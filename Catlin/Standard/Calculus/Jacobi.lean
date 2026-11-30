import Mathlib
import Catlin.Core.VectorField
import Catlin.Core.Param
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Standard.Calculus.Jacobi

Jacobi identity for smooth (`C^∞`) and finite-regularity (`C^2` / `C^r` with `2 ≤ r`) vector
fields, supporting `Catlin.Cited.jacobi` (blueprint `found:jacobi`, Lee Prop. 8.28):

* Complex vector fields `CVField n` on open subsets `U ⊆ ℂⁿ` (and pointwise at `z` via
  `ContDiffAt ℝ 2` or `CVField.SmoothNear`, and globally via `ContDiff ℝ ∞`), in component form
  (`.hol`, `.bar`), coordinate form (`.coeff`, `.coeffBar`), cyclic sum form, and derivation
  action form `(X.bracket Y).apply f`.
* Smooth real vector fields `X, Y, Z : E → E` on real normed spaces (including `ℝ^N`) via
  Mathlib's `VectorField.lieBracket ℝ` (`VectorField.leibniz_identity_lieBracket`).
* Abstract Lie rings and `Derivation R A A` via Mathlib's `lie_lie`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.Standard.Calculus.Jacobi

/-! ### Finite-regularity smoothness and bracket expansion for `CVField` -/

section CVFieldHelpers

variable {n : ℕ}

/-- A `(1,0)` field `L` is `C^r` on `U` iff each coefficient function `L.coeff k` is `C^r` on `U`. -/
theorem vfield_contDiffOn_iff_coeff {r : ℕ∞ω} (L : VField n) (U : Set (Cn n)) :
    ContDiffOn ℝ r L U ↔ ∀ k : Fin n, ContDiffOn ℝ r (L.coeff k) U := by
  show ContDiffOn ℝ r L U ↔ ∀ k : Fin n, ContDiffOn ℝ r (fun z => (L z).ofLp k) U
  exact contDiffOn_piLp (𝕜 := ℝ) 2

/-- A `(1,0)` field `L` is `C^r` at `z` iff each coefficient function `L.coeff k` is `C^r` at `z`. -/
theorem vfield_contDiffAt_iff_coeff {r : ℕ∞ω} (L : VField n) (z : Cn n) :
    ContDiffAt ℝ r L z ↔ ∀ k : Fin n, ContDiffAt ℝ r (L.coeff k) z := by
  show ContDiffAt ℝ r L z ↔ ∀ k : Fin n, ContDiffAt ℝ r (fun w => (L w).ofLp k) z
  exact contDiffAt_piLp (𝕜 := ℝ) 2

/-- Coefficient functions `Z.coeff k` and `Z.coeffBar k` inherit `ContDiffOn ℝ r` on `U` from
`Z.hol` and `Z.bar`. -/
theorem cvfield_contDiffOn_coeff {r : ℕ∞ω} {U : Set (Cn n)} {Z : CVField n}
    (hZ : ContDiffOn ℝ r Z.hol U ∧ ContDiffOn ℝ r Z.bar U) (k : Fin n) :
    ContDiffOn ℝ r (Z.coeff k) U ∧ ContDiffOn ℝ r (Z.coeffBar k) U := by
  refine ⟨(vfield_contDiffOn_iff_coeff Z.hol U).mp hZ.1 k, ?_⟩
  have hbar : ContDiffOn ℝ r (Z.bar.coeff k) U :=
    (vfield_contDiffOn_iff_coeff Z.bar U).mp hZ.2 k
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hbar

/-- At `z ∈ U` in an open set `U`, `C^r` (`1 ≤ r`) coefficients of `Z` are `DifferentiableAt ℝ`. -/
theorem cvfield_differentiableAt_of_contDiffOn {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set (Cn n)}
    (hU : IsOpen U) {Z : CVField n}
    (hZ : ContDiffOn ℝ r Z.hol U ∧ ContDiffOn ℝ r Z.bar U) {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    DifferentiableAt ℝ (Z.coeff k) z ∧ DifferentiableAt ℝ (Z.coeffBar k) z := by
  obtain ⟨hhol, hbar⟩ := cvfield_contDiffOn_coeff hZ k
  exact ⟨((hhol.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero,
    ((hbar.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero⟩

/-- If `Z` is `C^k` on open `U` and `f` is `C^(k+1)` on `U`, then `Z.apply f` is `C^k` on `U`. -/
theorem cvfield_apply_contDiffOn_of_add {k : ℕ∞ω} {U : Set (Cn n)} (hU : IsOpen U)
    {Z : CVField n} (hZ : ContDiffOn ℝ k Z.hol U ∧ ContDiffOn ℝ k Z.bar U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ (k + 1) f U) :
    ContDiffOn ℝ k (Z.apply f) U := by
  have hc : ∀ j : Fin n, ContDiffOn ℝ k (Z.coeff j) U ∧ ContDiffOn ℝ k (Z.coeffBar j) U :=
    cvfield_contDiffOn_coeff hZ
  have heq : Z.apply f =
      fun z => ∑ j : Fin n, Z.coeff j z * dz j f z +
        ∑ j : Fin n, Z.coeffBar j z * dzbar j f z := by
    funext z
    exact Z.apply_def f z
  rw [heq]
  exact (ContDiffOn.sum fun j _ => (hc j).1.mul (hf.dzDir_of_add hU (Cn.e j))).add
    (ContDiffOn.sum fun j _ => (hc j).2.mul (hf.dzbarDir_of_add hU (Cn.e j)))

/-- If `X, Y` are `C^(k+1)` on open `U`, then `X.bracket Y` is `C^k` on `U`. -/
theorem cvfield_bracket_contDiffOn_of_add {k : ℕ∞ω} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n}
    (hX : ContDiffOn ℝ (k + 1) X.hol U ∧ ContDiffOn ℝ (k + 1) X.bar U)
    (hY : ContDiffOn ℝ (k + 1) Y.hol U ∧ ContDiffOn ℝ (k + 1) Y.bar U) :
    ContDiffOn ℝ k (X.bracket Y).hol U ∧ ContDiffOn ℝ k (X.bracket Y).bar U := by
  have hk_le : k ≤ k + 1 := le_self_add
  have hX_le : ContDiffOn ℝ k X.hol U ∧ ContDiffOn ℝ k X.bar U :=
    ⟨hX.1.of_le hk_le, hX.2.of_le hk_le⟩
  have hY_le : ContDiffOn ℝ k Y.hol U ∧ ContDiffOn ℝ k Y.bar U :=
    ⟨hY.1.of_le hk_le, hY.2.of_le hk_le⟩
  have hXc_le : ContDiffOn ℝ k X.conjugate.hol U ∧ ContDiffOn ℝ k X.conjugate.bar U :=
    ⟨hX_le.2, hX_le.1⟩
  have hYc_le : ContDiffOn ℝ k Y.conjugate.hol U ∧ ContDiffOn ℝ k Y.conjugate.bar U :=
    ⟨hY_le.2, hY_le.1⟩
  refine ⟨(vfield_contDiffOn_iff_coeff _ U).mpr fun m => ?_,
    (vfield_contDiffOn_iff_coeff _ U).mpr fun m => ?_⟩
  · have hYm : ContDiffOn ℝ (k + 1) (Y.hol.coeff m) U :=
      (vfield_contDiffOn_iff_coeff Y.hol U).mp hY.1 m
    have hXm : ContDiffOn ℝ (k + 1) (X.hol.coeff m) U :=
      (vfield_contDiffOn_iff_coeff X.hol U).mp hX.1 m
    exact (cvfield_apply_contDiffOn_of_add hU hX_le hYm).sub
      (cvfield_apply_contDiffOn_of_add hU hY_le hXm)
  · have hYm : ContDiffOn ℝ (k + 1) (Y.bar.coeff m) U :=
      (vfield_contDiffOn_iff_coeff Y.bar U).mp hY.2 m
    have hXm : ContDiffOn ℝ (k + 1) (X.bar.coeff m) U :=
      (vfield_contDiffOn_iff_coeff X.bar U).mp hX.2 m
    exact (cvfield_apply_contDiffOn_of_add hU hXc_le hYm).sub
      (cvfield_apply_contDiffOn_of_add hU hYc_le hXm)

/-- Coordinate recovery `Z (w ↦ w k) z = Z.hol z k`. -/
theorem cvfield_apply_coord_eq_hol (Z : CVField n) (k : Fin n) (z : Cn n) :
    Z.apply (fun w : Cn n => w k) z = Z.hol z k := by
  have hdiff : ∀ v : Cn n, fderiv ℝ (fun w : Cn n => w k) z v = v k := by
    intro v
    have hclm : HasFDerivAt (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ)
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hclm.fderiv
  have hdz : ∀ j : Fin n, dz j (fun w : Cn n => w k) z = if k = j then 1 else 0 := by
    intro j
    simp only [dz, dzDir, hdiff, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
    split_ifs
    · simp [Complex.I_mul_I]; norm_num
    · simp
  have hdzbar : ∀ j : Fin n, dzbar j (fun w : Cn n => w k) z = 0 := by
    intro j
    simp only [dzbar, dzbarDir, hdiff, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
    split_ifs <;> simp [Complex.I_mul_I]
  simp [CVField.apply_def, CVField.coeff, hdz, hdzbar]

/-- Antisymmetry of `(X.bracket Y).hol`. -/
theorem cvfield_bracket_hol_antisymm (X Y : CVField n) (z : Cn n) :
    (X.bracket Y).hol z = -(Y.bracket X).hol z := by
  apply Cn.ext
  intro k
  simp [CVField.bracket, neg_sub]

/-- Antisymmetry of `(X.bracket Y).bar`. -/
theorem cvfield_bracket_bar_antisymm (X Y : CVField n) (z : Cn n) :
    (X.bracket Y).bar z = -(Y.bracket X).bar z := by
  apply Cn.ext
  intro k
  simp [CVField.bracket, neg_sub]

/-- Conjugation commutes with the Lie bracket of `CVField`s. -/
theorem cvfield_conjugate_bracket (X Y : CVField n) :
    (X.bracket Y).conjugate = X.conjugate.bracket Y.conjugate := rfl

/-- Antisymmetry of `(X.bracket Y).apply g z` unconditionally in `X, Y, g, z`. -/
theorem cvfield_bracket_apply_antisymm (X Y : CVField n) (g : Cn n → ℂ) (z : Cn n) :
    (X.bracket Y).apply g z = -((Y.bracket X).apply g z) := by
  simp only [CVField.apply_def, CVField.coeff, CVField.coeffBar, VField.coeff,
    cvfield_bracket_hol_antisymm X Y z, cvfield_bracket_bar_antisymm X Y z,
    PiLp.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Antisymmetry in the right bracket argument for `((B.bracket (A.bracket C)).hol z)`. -/
private theorem cvfield_bracket_hol_neg_right (A B C : CVField n) (z : Cn n) :
    (B.bracket (A.bracket C)).hol z = -(B.bracket (C.bracket A)).hol z := by
  apply Cn.ext
  intro k
  have hAC_coeff : (A.bracket C).hol.coeff k = fun w => (-1 : ℂ) * (C.bracket A).hol.coeff k w := by
    funext w
    have h := congrArg (fun v : Cn n => v k) (cvfield_bracket_hol_antisymm A C w)
    simpa [VField.coeff] using h
  have hAC_app : (A.bracket C).apply (B.hol.coeff k) z =
      -((C.bracket A).apply (B.hol.coeff k) z) :=
    cvfield_bracket_apply_antisymm A C (B.hol.coeff k) z
  change B.apply ((A.bracket C).hol.coeff k) z - (A.bracket C).apply (B.hol.coeff k) z =
    -(B.apply ((C.bracket A).hol.coeff k) z - (C.bracket A).apply (B.hol.coeff k) z)
  rw [hAC_coeff, B.apply_const_mul (-1), hAC_app]
  ring

/-- Expansion of `(A.bracket (B.bracket C)).apply f z` for `C^2` fields `A, B, C` on an open
set `U` and a `C^3` function `f` on `U`. -/
theorem cvfield_bracket_right_apply_expand {U : Set (Cn n)} (hU : IsOpen U)
    {A B C : CVField n}
    (hA : ContDiffOn ℝ 2 A.hol U ∧ ContDiffOn ℝ 2 A.bar U)
    (hB : ContDiffOn ℝ 2 B.hol U ∧ ContDiffOn ℝ 2 B.bar U)
    (hC : ContDiffOn ℝ 2 C.hol U ∧ ContDiffOn ℝ 2 C.bar U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 3 f U) {z : Cn n} (hz : z ∈ U) :
    (A.bracket (B.bracket C)).apply f z =
      A.apply (B.apply (C.apply f)) z - A.apply (C.apply (B.apply f)) z -
        (B.apply (C.apply (A.apply f)) z - C.apply (B.apply (A.apply f)) z) := by
  have hBC : ContDiffOn ℝ 1 (B.bracket C).hol U ∧ ContDiffOn ℝ 1 (B.bracket C).bar U :=
    cvfield_bracket_contDiffOn_of_add hU hB hC
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hA1 : ContDiffOn ℝ 1 A.hol U ∧ ContDiffOn ℝ 1 A.bar U :=
    ⟨hA.1.of_le h12, hA.2.of_le h12⟩
  have hB1 : ContDiffOn ℝ 1 B.hol U ∧ ContDiffOn ℝ 1 B.bar U :=
    ⟨hB.1.of_le h12, hB.2.of_le h12⟩
  have hC1 : ContDiffOn ℝ 1 C.hol U ∧ ContDiffOn ℝ 1 C.bar U :=
    ⟨hC.1.of_le h12, hC.2.of_le h12⟩
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le h23
  have hCf : ContDiffOn ℝ 2 (C.apply f) U :=
    cvfield_apply_contDiffOn_of_add hU hC hf
  have hBf : ContDiffOn ℝ 2 (B.apply f) U :=
    cvfield_apply_contDiffOn_of_add hU hB hf
  have hAf : ContDiffOn ℝ 2 (A.apply f) U :=
    cvfield_apply_contDiffOn_of_add hU hA hf
  have hBCf : ContDiffOn ℝ 1 (B.apply (C.apply f)) U :=
    cvfield_apply_contDiffOn_of_add hU hB1 hCf
  have hCBf : ContDiffOn ℝ 1 (C.apply (B.apply f)) U :=
    cvfield_apply_contDiffOn_of_add hU hC1 hBf
  have hBCf_diff : DifferentiableAt ℝ (B.apply (C.apply f)) z :=
    (hBCf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hCBf_diff : DifferentiableAt ℝ (C.apply (B.apply f)) z :=
    (hCBf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hev : (B.bracket C).apply f =ᶠ[nhds z]
      (B.apply (C.apply f) - C.apply (B.apply f)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact CVField.bracket_apply
      (cvfield_differentiableAt_of_contDiffOn h12 hU hB hw)
      (cvfield_differentiableAt_of_contDiffOn h12 hU hC hw)
      (hf2.contDiffAt (hU.mem_nhds hw))
  rw [CVField.bracket_apply
      (cvfield_differentiableAt_of_contDiffOn h12 hU hA hz)
      (cvfield_differentiableAt_of_contDiffOn le_rfl hU hBC hz)
      (hf2.contDiffAt (hU.mem_nhds hz)),
    CVField.apply_congr_of_eventuallyEq A hev,
    A.apply_sub hBCf_diff hCBf_diff,
    CVField.bracket_apply
      (cvfield_differentiableAt_of_contDiffOn h12 hU hB hz)
      (cvfield_differentiableAt_of_contDiffOn h12 hU hC hz)
      (hAf.contDiffAt (hU.mem_nhds hz))]

end CVFieldHelpers

/-! ### Jacobi identity for `CVField n` -/

section CVFieldJacobi

variable {n : ℕ}

/-- Pointwise `(1,0)`-component Jacobi identity on an open set `U` under sharp `C^2` regularity. -/
theorem cvfield_jacobi_hol_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U)
    {z : Cn n} (hz : z ∈ U) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z := by
  apply Cn.ext
  intro k
  let coordk : Cn n → ℂ := fun w => w k
  have hcoordk : ContDiffOn ℝ 3 coordk U :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have h1 := cvfield_bracket_right_apply_expand hU hX hY hZ hcoordk hz
  have h2 := cvfield_bracket_right_apply_expand hU hY hZ hX hcoordk hz
  have h3 := cvfield_bracket_right_apply_expand hU hZ hX hY hcoordk hz
  have hsum :
      (X.bracket (Y.bracket Z)).apply coordk z +
        (Y.bracket (Z.bracket X)).apply coordk z +
        (Z.bracket (X.bracket Y)).apply coordk z = 0 := by
    rw [h1, h2, h3]
    ring
  have heq1 : ((X.bracket Y).bracket Z).hol z k =
      -((Z.bracket (X.bracket Y)).apply coordk z) := by
    rw [cvfield_bracket_hol_antisymm (X.bracket Y) Z z, PiLp.neg_apply,
      ← cvfield_apply_coord_eq_hol (Z.bracket (X.bracket Y)) k z]
  have heq2 : (X.bracket (Y.bracket Z)).hol z k =
      (X.bracket (Y.bracket Z)).apply coordk z :=
    (cvfield_apply_coord_eq_hol _ k z).symm
  have heq3 : (Y.bracket (X.bracket Z)).hol z k =
      -((Y.bracket (Z.bracket X)).apply coordk z) := by
    have hneg := congrArg (fun v : Cn n => v k)
      (cvfield_bracket_hol_neg_right X Y Z z)
    simp only [PiLp.neg_apply] at hneg
    rw [hneg, cvfield_apply_coord_eq_hol (Y.bracket (Z.bracket X)) k z]
  simp only [PiLp.sub_apply]
  rw [heq1, heq2, heq3]
  linear_combination -hsum

/-- Sharp `C^2` Jacobi identity on an open set `U ⊆ ℂⁿ` in both `.hol` and `.bar` components. -/
theorem cvfield_jacobi_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U) :
    ∀ z ∈ U,
      ((X.bracket Y).bracket Z).hol z =
        (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
      ((X.bracket Y).bracket Z).bar z =
        (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z := by
  intro z hz
  refine ⟨cvfield_jacobi_hol_of_contDiffOn hU hX hY hZ hz, ?_⟩
  have hXc : ContDiffOn ℝ 2 X.conjugate.hol U ∧ ContDiffOn ℝ 2 X.conjugate.bar U := ⟨hX.2, hX.1⟩
  have hYc : ContDiffOn ℝ 2 Y.conjugate.hol U ∧ ContDiffOn ℝ 2 Y.conjugate.bar U := ⟨hY.2, hY.1⟩
  have hZc : ContDiffOn ℝ 2 Z.conjugate.hol U ∧ ContDiffOn ℝ 2 Z.conjugate.bar U := ⟨hZ.2, hZ.1⟩
  exact cvfield_jacobi_hol_of_contDiffOn hU hXc hYc hZc hz

/-- General `C^r` (`2 ≤ r`) Jacobi identity for complex vector fields on an open set `U ⊆ ℂⁿ`. -/
theorem cvfield_jacobi_of_contDiffOn_le {r : ℕ∞ω} (hr : 2 ≤ r) {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U)
    (hZ : ContDiffOn ℝ r Z.hol U ∧ ContDiffOn ℝ r Z.bar U) :
    ∀ z ∈ U,
      ((X.bracket Y).bracket Z).hol z =
        (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
      ((X.bracket Y).bracket Z).bar z =
        (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_of_contDiffOn hU
    ⟨hX.1.of_le hr, hX.2.of_le hr⟩ ⟨hY.1.of_le hr, hY.2.of_le hr⟩ ⟨hZ.1.of_le hr, hZ.2.of_le hr⟩

/-- Pointwise `C^2` Jacobi identity at `z ∈ ℂⁿ` via `ContDiffAt ℝ 2` (without an ambient open set). -/
theorem cvfield_jacobi_of_contDiffAt {X Y Z : CVField n} {z : Cn n}
    (hX : ContDiffAt ℝ 2 X.hol z ∧ ContDiffAt ℝ 2 X.bar z)
    (hY : ContDiffAt ℝ 2 Y.hol z ∧ ContDiffAt ℝ 2 Y.bar z)
    (hZ : ContDiffAt ℝ 2 Z.hol z ∧ ContDiffAt ℝ 2 Z.bar z) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z := by
  have h2_ne : (2 : ℕ∞ω) ≠ ∞ := by simp
  have hev : ∀ᶠ w in 𝓝 z,
      ContDiffAt ℝ 2 X.hol w ∧ ContDiffAt ℝ 2 X.bar w ∧
      ContDiffAt ℝ 2 Y.hol w ∧ ContDiffAt ℝ 2 Y.bar w ∧
      ContDiffAt ℝ 2 Z.hol w ∧ ContDiffAt ℝ 2 Z.bar w :=
    (hX.1.eventually h2_ne).and
      ((hX.2.eventually h2_ne).and
        ((hY.1.eventually h2_ne).and
          ((hY.2.eventually h2_ne).and
            ((hZ.1.eventually h2_ne).and (hZ.2.eventually h2_ne)))))
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hev
  exact cvfield_jacobi_of_contDiffOn hU_open
    ⟨fun w hw => (hU_sub w hw).1.contDiffWithinAt,
     fun w hw => (hU_sub w hw).2.1.contDiffWithinAt⟩
    ⟨fun w hw => (hU_sub w hw).2.2.1.contDiffWithinAt,
     fun w hw => (hU_sub w hw).2.2.2.1.contDiffWithinAt⟩
    ⟨fun w hw => (hU_sub w hw).2.2.2.2.1.contDiffWithinAt,
     fun w hw => (hU_sub w hw).2.2.2.2.2.contDiffWithinAt⟩
    z hzU

/-- `C^∞` Jacobi identity for `CVField n` on an open set `U ⊆ ℂⁿ`. -/
theorem cvfield_jacobi_smoothOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) (hZ : Z.SmoothOn U) :
    ∀ z ∈ U,
      ((X.bracket Y).bracket Z).hol z =
        (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
      ((X.bracket Y).bracket Z).bar z =
        (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z :=
  cvfield_jacobi_of_contDiffOn_le (by simp) hU hX hY hZ

/-- Germ (`CVField.SmoothNear`) Jacobi identity for `CVField n` at `z ∈ ℂⁿ`. -/
theorem cvfield_jacobi_smoothNear {X Y Z : CVField n} {z : Cn n}
    (hX : X.SmoothNear z) (hY : Y.SmoothNear z) (hZ : Z.SmoothNear z) :
    ((X.bracket Y).bracket Z).hol z =
      (X.bracket (Y.bracket Z)).hol z - (Y.bracket (X.bracket Z)).hol z ∧
    ((X.bracket Y).bracket Z).bar z =
      (X.bracket (Y.bracket Z)).bar z - (Y.bracket (X.bracket Z)).bar z := by
  obtain ⟨U₁, hU₁, hz₁, hX₁⟩ := hX
  obtain ⟨U₂, hU₂, hz₂, hY₂⟩ := hY
  obtain ⟨U₃, hU₃, hz₃, hZ₃⟩ := hZ
  exact cvfield_jacobi_smoothOn ((hU₁.inter hU₂).inter hU₃)
    ⟨hX₁.1.mono (Set.inter_subset_left.trans Set.inter_subset_left),
     hX₁.2.mono (Set.inter_subset_left.trans Set.inter_subset_left)⟩
    ⟨hY₂.1.mono (Set.inter_subset_left.trans Set.inter_subset_right),
     hY₂.2.mono (Set.inter_subset_left.trans Set.inter_subset_right)⟩
    ⟨hZ₃.1.mono Set.inter_subset_right, hZ₃.2.mono Set.inter_subset_right⟩
    z ⟨⟨hz₁, hz₂⟩, hz₃⟩

/-- Global `C^∞` Jacobi identity for `CVField n` on `ℂⁿ`. -/
theorem cvfield_jacobi_global {X Y Z : CVField n}
    (hX : ContDiff ℝ ∞ X.hol ∧ ContDiff ℝ ∞ X.bar)
    (hY : ContDiff ℝ ∞ Y.hol ∧ ContDiff ℝ ∞ Y.bar)
    (hZ : ContDiff ℝ ∞ Z.hol ∧ ContDiff ℝ ∞ Z.bar) :
    ((X.bracket Y).bracket Z).hol =
      (X.bracket (Y.bracket Z)).hol - (Y.bracket (X.bracket Z)).hol ∧
    ((X.bracket Y).bracket Z).bar =
      (X.bracket (Y.bracket Z)).bar - (Y.bracket (X.bracket Z)).bar := by
  have h := cvfield_jacobi_smoothOn isOpen_univ
    ⟨hX.1.contDiffOn, hX.2.contDiffOn⟩
    ⟨hY.1.contDiffOn, hY.2.contDiffOn⟩
    ⟨hZ.1.contDiffOn, hZ.2.contDiffOn⟩
  exact ⟨funext fun z => (h z (Set.mem_univ z)).1,
    funext fun z => (h z (Set.mem_univ z)).2⟩

/-- Cyclic-sum Jacobi identity `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` on open `U` for
`C^2` `CVField n`. -/
theorem cvfield_jacobi_cyclic_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U)
    {z : Cn n} (hz : z ∈ U) :
    (X.bracket (Y.bracket Z)).hol z + (Y.bracket (Z.bracket X)).hol z +
      (Z.bracket (X.bracket Y)).hol z = 0 ∧
    (X.bracket (Y.bracket Z)).bar z + (Y.bracket (Z.bracket X)).bar z +
      (Z.bracket (X.bracket Y)).bar z = 0 := by
  obtain ⟨hhol, hbar⟩ := cvfield_jacobi_of_contDiffOn hU hX hY hZ z hz
  have hc_hol : ((X.bracket Y).bracket Z).hol z = -((Z.bracket (X.bracket Y)).hol z) :=
    cvfield_bracket_hol_antisymm (X.bracket Y) Z z
  have hc_bar : ((X.bracket Y).bracket Z).bar z = -((Z.bracket (X.bracket Y)).bar z) :=
    cvfield_bracket_bar_antisymm (X.bracket Y) Z z
  have hr_hol : (Y.bracket (X.bracket Z)).hol z = -((Y.bracket (Z.bracket X)).hol z) :=
    cvfield_bracket_hol_neg_right X Y Z z
  have hr_bar : (Y.bracket (X.bracket Z)).bar z = -((Y.bracket (Z.bracket X)).bar z) :=
    cvfield_bracket_hol_neg_right X.conjugate Y.conjugate Z.conjugate z
  refine ⟨?_, ?_⟩
  · rw [hc_hol, hr_hol] at hhol
    apply Cn.ext; intro k
    have hk := congrArg (fun v : Cn n => v k) hhol
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hk ⊢
    linear_combination -hk
  · rw [hc_bar, hr_bar] at hbar
    apply Cn.ext; intro k
    have hk := congrArg (fun v : Cn n => v k) hbar
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hk ⊢
    linear_combination -hk

/-- Coordinatewise (`coeff` / `coeffBar`) Jacobi identity on open `U` for `C^2` `CVField n`. -/
theorem cvfield_jacobi_coeff_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U)
    {z : Cn n} (hz : z ∈ U) (k : Fin n) :
    ((X.bracket Y).bracket Z).coeff k z =
      (X.bracket (Y.bracket Z)).coeff k z - (Y.bracket (X.bracket Z)).coeff k z ∧
    ((X.bracket Y).bracket Z).coeffBar k z =
      (X.bracket (Y.bracket Z)).coeffBar k z - (Y.bracket (X.bracket Z)).coeffBar k z := by
  obtain ⟨hhol, hbar⟩ := cvfield_jacobi_of_contDiffOn hU hX hY hZ z hz
  refine ⟨?_, ?_⟩
  · simpa [CVField.coeff, VField.coeff] using congrArg (fun v : Cn n => v k) hhol
  · have hk := congrArg (fun v : Cn n => starRingEnd ℂ (v k)) hbar
    simpa [CVField.coeffBar, map_sub] using hk

/-- Derivation-action Jacobi identity `[[X, Y], Z] f = [X, [Y, Z]] f - [Y, [X, Z]] f` on open `U`
for `C^2` `CVField`s and any function `f`. -/
theorem cvfield_jacobi_apply_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ U) :
    ((X.bracket Y).bracket Z).apply f z =
      (X.bracket (Y.bracket Z)).apply f z - (Y.bracket (X.bracket Z)).apply f z := by
  obtain ⟨hhol, hbar⟩ := cvfield_jacobi_of_contDiffOn hU hX hY hZ z hz
  simp only [CVField.apply_def, CVField.coeff, CVField.coeffBar, VField.coeff,
    hhol, hbar, PiLp.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Cyclic derivation-action Jacobi identity
`[X, [Y, Z]] f + [Y, [Z, X]] f + [Z, [X, Y]] f = 0` on open `U` for `C^2` `CVField`s. -/
theorem cvfield_jacobi_apply_cyclic_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U)
    {X Y Z : CVField n}
    (hX : ContDiffOn ℝ 2 X.hol U ∧ ContDiffOn ℝ 2 X.bar U)
    (hY : ContDiffOn ℝ 2 Y.hol U ∧ ContDiffOn ℝ 2 Y.bar U)
    (hZ : ContDiffOn ℝ 2 Z.hol U ∧ ContDiffOn ℝ 2 Z.bar U)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ U) :
    (X.bracket (Y.bracket Z)).apply f z + (Y.bracket (Z.bracket X)).apply f z +
      (Z.bracket (X.bracket Y)).apply f z = 0 := by
  obtain ⟨hhol, hbar⟩ := cvfield_jacobi_cyclic_of_contDiffOn hU hX hY hZ hz
  have h1 : ∑ k : Fin n, ((X.bracket (Y.bracket Z)).coeff k z +
      (Y.bracket (Z.bracket X)).coeff k z +
      (Z.bracket (X.bracket Y)).coeff k z) * dz k f z = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrArg (fun v : Cn n => v k) hhol
    simp only [PiLp.add_apply, PiLp.zero_apply] at hk
    change ((X.bracket (Y.bracket Z)).hol z k + (Y.bracket (Z.bracket X)).hol z k +
      (Z.bracket (X.bracket Y)).hol z k) * dz k f z = 0
    rw [hk, zero_mul]
  have h2 : ∑ k : Fin n, ((X.bracket (Y.bracket Z)).coeffBar k z +
      (Y.bracket (Z.bracket X)).coeffBar k z +
      (Z.bracket (X.bracket Y)).coeffBar k z) * dzbar k f z = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrArg (fun v : Cn n => starRingEnd ℂ (v k)) hbar
    simp only [PiLp.add_apply, PiLp.zero_apply, map_add, map_zero] at hk
    change (starRingEnd ℂ ((X.bracket (Y.bracket Z)).bar z k) +
      starRingEnd ℂ ((Y.bracket (Z.bracket X)).bar z k) +
      starRingEnd ℂ ((Z.bracket (X.bracket Y)).bar z k)) * dzbar k f z = 0
    rw [hk, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib] at h1 h2
  simp only [CVField.apply_def]
  linear_combination h1 + h2

end CVFieldJacobi

/-! ### Real vector fields (`VectorField.lieBracket ℝ`) and abstract Lie algebras / derivations -/

section RealAndAbstractJacobi

/-- Jacobi identity for `C^r` (`2 ≤ r`) vector fields on any real normed space `E` at a point
(in terms of Mathlib's `VectorField.lieBracket ℝ`). -/
theorem real_jacobi_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 2 ≤ r) {X Y Z : E → E} {z : E}
    (hX : ContDiffAt ℝ r X z) (hY : ContDiffAt ℝ r Y z) (hZ : ContDiffAt ℝ r Z z) :
    VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z z =
      VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) z -
        VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) z := by
  have hleib := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (E := E) (n := r)
    (by simpa using hr) hX hY hZ
  exact (eq_sub_iff_add_eq.mpr hleib.symm)

/-- Jacobi identity for `C^r` (`2 ≤ r`) real vector fields on an open subset `U ⊆ E`. -/
theorem real_jacobi_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 2 ≤ r) {U : Set E} (hU : IsOpen U) {X Y Z : E → E}
    (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) (hZ : ContDiffOn ℝ r Z U) :
    ∀ z ∈ U,
      VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z z =
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) z -
          VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) z :=
  fun _ hz => real_jacobi_of_contDiffAt hr
    (hX.contDiffAt (hU.mem_nhds hz)) (hY.contDiffAt (hU.mem_nhds hz))
    (hZ.contDiffAt (hU.mem_nhds hz))

/-- Global Jacobi identity for `C^r` (`2 ≤ r`) real vector fields on `E`. -/
theorem real_jacobi_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 2 ≤ r) {X Y Z : E → E}
    (hX : ContDiff ℝ r X) (hY : ContDiff ℝ r Y) (hZ : ContDiff ℝ r Z) :
    VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) Z =
      VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y Z) -
        VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Z) :=
  funext fun _ => real_jacobi_of_contDiffAt hr hX.contDiffAt hY.contDiffAt hZ.contDiffAt

/-- Jacobi identity in any Mathlib `LieRing` (`⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆`). -/
theorem lieRing_jacobi {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  lie_lie x y z

/-- Jacobi identity for Mathlib `R`-derivations `Derivation R A A` (`⁅⁅D₁, D₂⁆, D₃⁆ =
⁅D₁, ⁅D₂, D₃⁆⁆ - ⁅D₂, ⁅D₁, D₃⁆⁆`). -/
theorem derivation_jacobi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ D₃ : Derivation R A A) :
    ⁅⁅D₁, D₂⁆, D₃⁆ = ⁅D₁, ⁅D₂, D₃⁆⁆ - ⁅D₂, ⁅D₁, D₃⁆⁆ :=
  lie_lie D₁ D₂ D₃

end RealAndAbstractJacobi

end Catlin.Standard.Calculus.Jacobi

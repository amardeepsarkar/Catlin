import Mathlib
import Catlin.DF78.W3b.NullSpace

/-!
# Catlin.DF78.W3b.NullTangentFields

Null-tangent real vector fields `𝔛_M(r)` on an open subset `U ⊆ ℂᴺ` along a submanifold `M`
(Diederich–Fornæss 1978, blueprint Definition 9.5), together with the chapter notation helpers
for real vector fields `X = X^{1,0} + X^{1,0}̄`, `Re L`, `Im L`, real function multiplication,
and right-normed iterated brackets.

Real vector fields on `U ⊆ ℂᴺ` are represented in `Catlin.CVField N` with the reality condition
`IsRealOn U X` (`∀ z ∈ U, X.bar z = X.hol z`), so `X^{1,0} = X.hol` and at every `z ∈ U` both
the real tangent vector `X(z) ∈ ℝ²ᴺ ≅ ℂᴺ` (`fderiv ℝ φ z (X.hol z) = Re (X (cplx φ) z)`) and the
`(1,0)` coefficient vector `X^{1,0}(z) ∈ ℂᴺ` equal `X.hol z`.

Junk values: `nullTangentFields U r M` is total for every `U`, `r`, `M`. For `M = ∅` it consists
of all smooth real vector fields on `U`; for `U = ∅` and `M = ∅` it is `Set.univ`; for `N = 0` it
contains the unique field `0` (`Set.univ`). In all cases `0 ∈ nullTangentFields U r M`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.DF78

variable {N : ℕ}

/-! ### Real vector fields, `Re L`, `Im L`, and algebraic structure on `CVField N` -/

/-- `X : CVField N` is real on `U` (`X = X^{1,0} + X^{1,0}̄` at every point of `U`):
`∀ z ∈ U, X.bar z = X.hol z`. -/
def IsRealOn (U : Set (Cn N)) (X : CVField N) : Prop :=
  ∀ z ∈ U, X.bar z = X.hol z

/-- `X : CVField N` is globally real on `ℂᴺ` (`X.bar = X.hol`, equivalently `X.conjugate = X`). -/
def IsRealField (X : CVField N) : Prop :=
  X.bar = X.hol

theorem IsRealField.isRealOn {X : CVField N} (h : IsRealField X) (U : Set (Cn N)) :
    IsRealOn U X :=
  fun z _ => congrFun h z

theorem isRealField_iff_conjugate (X : CVField N) :
    IsRealField X ↔ X.conjugate = X := by
  cases X with
  | mk hol bar =>
    simp [IsRealField, CVField.conjugate, eq_comm]

theorem IsRealOn.mono {U V : Set (Cn N)} {X : CVField N} (h : IsRealOn U X) (hVU : V ⊆ U) :
    IsRealOn V X :=
  fun z hz => h z (hVU hz)

/-- The real vector field `X = v + v̄` on `ℂᴺ` with `(1,0)` part `X^{1,0} = v`. -/
def realField (v : VField N) : CVField N :=
  ⟨v, v⟩

@[simp] theorem realField_hol (v : VField N) : (realField v).hol = v := rfl
@[simp] theorem realField_bar (v : VField N) : (realField v).bar = v := rfl

theorem isRealField_realField (v : VField N) : IsRealField (realField v) := rfl

theorem isRealOn_realField (v : VField N) (U : Set (Cn N)) : IsRealOn U (realField v) :=
  (isRealField_realField v).isRealOn U

/-- Action of `realField v` on any function `f` at `z` equals the real directional derivative
`fderiv ℝ f z (v z)`. -/
theorem realField_apply_eq_fderiv (v : VField N) (f : Cn N → ℂ) (z : Cn N) :
    (realField v).apply f z = fderiv ℝ f z (v z) := by
  simp only [CVField.apply, realField_hol, realField_bar, VField.apply_eq_dzDir,
    VField.applyBar_eq_dzbarDir, dzDir_add_dzbarDir]

/-- Action of a real vector field `X` (`IsRealOn U X`) on any function `f` at `z ∈ U` equals
`fderiv ℝ f z (X.hol z)`. -/
theorem IsRealOn.apply_eq_fderiv {U : Set (Cn N)} {X : CVField N} (hX : IsRealOn U X)
    {z : Cn N} (hz : z ∈ U) (f : Cn N → ℂ) :
    X.apply f z = fderiv ℝ f z (X.hol z) := by
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, hX z hz,
    dzDir_add_dzbarDir]

/-- Action of `X` (`IsRealOn U X`) on a real function `φ` at `z ∈ U` equals `(fderiv ℝ φ z (X.hol z) : ℂ)`. -/
theorem IsRealOn.apply_cplx {U : Set (Cn N)} {X : CVField N} (hX : IsRealOn U X)
    {z : Cn N} (hz : z ∈ U) (φ : Cn N → ℝ) :
    X.apply (cplx φ) z = (fderiv ℝ φ z (X.hol z) : ℂ) := by
  rw [hX.apply_eq_fderiv hz, Catlin.C84.fderiv_cplx]

/-- Coordinate recovery `X(w_a)(z) = X.hol z a` for any `X : CVField N`. -/
theorem apply_coord_eq_hol (X : CVField N) (a : Fin N) (z : Cn N) :
    X.apply (fun w : Cn N => w a) z = X.hol z a := by
  have hdiff : ∀ v : Cn N, fderiv ℝ (fun w : Cn N => w a) z v = v a := by
    intro v
    have hclm : HasFDerivAt (EuclideanSpace.proj a : Cn N →L[ℂ] ℂ)
        ((EuclideanSpace.proj a : Cn N →L[ℂ] ℂ).restrictScalars ℝ) z :=
      ((EuclideanSpace.proj a : Cn N →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
    exact congrArg (fun L : Cn N →L[ℝ] ℂ => L v) hclm.fderiv
  have hdz : ∀ k : Fin N, dz k (fun w : Cn N => w a) z = if a = k then 1 else 0 := by
    intro k
    simp only [dz, dzDir, hdiff, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
    split_ifs
    · simp [Complex.I_mul_I]; norm_num
    · simp
  have hdzbar : ∀ k : Fin N, dzbar k (fun w : Cn N => w a) z = 0 := by
    intro k
    simp only [dzbar, dzbarDir, hdiff, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
    split_ifs <;> simp [Complex.I_mul_I]
  simp [CVField.apply_def, CVField.coeff, hdz, hdzbar]

/-- Real part `Re L = ½ (L + L̄)` of a `(1,0)` vector field `L`, with `(Re L)^{1,0} = ½ L`. -/
noncomputable def reField (L : VField N) : CVField N :=
  realField ((1 / 2 : ℝ) • L)

/-- Imaginary part `Im L = (1 / 2i) (L - L̄)` of a `(1,0)` vector field `L`, with
`(Im L)^{1,0} = (1 / 2i) L`. -/
noncomputable def imField (L : VField N) : CVField N :=
  realField (((1 : ℂ) / (2 * Complex.I)) • L)

@[simp] theorem reField_hol (L : VField N) : (reField L).hol = (1 / 2 : ℝ) • L := rfl
@[simp] theorem reField_bar (L : VField N) : (reField L).bar = (1 / 2 : ℝ) • L := rfl
@[simp] theorem imField_hol (L : VField N) :
    (imField L).hol = ((1 : ℂ) / (2 * Complex.I)) • L := rfl
@[simp] theorem imField_bar (L : VField N) :
    (imField L).bar = ((1 : ℂ) / (2 * Complex.I)) • L := rfl

theorem isRealField_reField (L : VField N) : IsRealField (reField L) := rfl
theorem isRealField_imField (L : VField N) : IsRealField (imField L) := rfl

theorem reField_apply (L : VField N) (f : Cn N → ℂ) (z : Cn N) :
    (reField L).apply f z = (1 / 2 : ℂ) * (L.apply f z + L.applyBar f z) := by
  simp only [reField, CVField.apply, realField_hol, realField_bar, VField.apply_def,
    VField.applyBar_def, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  push_cast
  simp only [Finset.mul_sum, mul_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem imField_apply (L : VField N) (f : Cn N → ℂ) (z : Cn N) :
    (imField L).apply f z =
      ((1 : ℂ) / (2 * Complex.I)) * (L.apply f z - L.applyBar f z) := by
  have hconj : conj ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) := by
    have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [map_div₀, map_one, map_mul, h2, Complex.conj_I, mul_neg, div_neg]
  simp only [imField, CVField.apply, realField_hol, realField_bar, VField.apply_def,
    VField.applyBar_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, map_mul, hconj]
  simp only [Finset.mul_sum, mul_sub]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun k _ => by ring

theorem smoothOn_reField {U : Set (Cn N)} {L : VField N} (hL : ContDiffOn ℝ ∞ L U) :
    (reField L).SmoothOn U :=
  ⟨contDiffOn_const.smul hL, contDiffOn_const.smul hL⟩

theorem smoothOn_imField {U : Set (Cn N)} {L : VField N} (hL : ContDiffOn ℝ ∞ L U) :
    (imField L).SmoothOn U := by
  let c : ℂ := (1 : ℂ) / (2 * Complex.I)
  have hsmul : ∀ k : Fin N, ContDiffOn ℝ ∞ ((c • L).coeff k) U := by
    intro k
    have hk : ContDiffOn ℝ ∞ (L.coeff k) U := (VField.contDiffOn_iff_coeff L U).mp hL k
    exact contDiffOn_const.mul hk
  have hc : ContDiffOn ℝ ∞ (c • L) U :=
    (VField.contDiffOn_iff_coeff _ U).mpr hsmul
  exact ⟨hc, hc⟩

/-- Pointwise multiplication `f X` of a complex vector field `X` by a real-valued function `f`. -/
noncomputable def smulRealFn (f : Cn N → ℝ) (X : CVField N) : CVField N where
  hol := fun z => f z • X.hol z
  bar := fun z => f z • X.bar z

@[simp] theorem smulRealFn_hol (f : Cn N → ℝ) (X : CVField N) (z : Cn N) :
    (smulRealFn f X).hol z = f z • X.hol z := rfl

@[simp] theorem smulRealFn_bar (f : Cn N → ℝ) (X : CVField N) (z : Cn N) :
    (smulRealFn f X).bar z = f z • X.bar z := rfl

theorem smulRealFn_apply (f : Cn N → ℝ) (X : CVField N) (g : Cn N → ℂ) (z : Cn N) :
    (smulRealFn f X).apply g z = (f z : ℂ) * X.apply g z := by
  simp only [CVField.apply, smulRealFn_hol, smulRealFn_bar, VField.apply_def, VField.applyBar_def,
    PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

scoped instance instZeroCVField : Zero (CVField N) where
  zero := ⟨0, 0⟩

scoped instance instAddCVField : Add (CVField N) where
  add X Y := ⟨X.hol + Y.hol, X.bar + Y.bar⟩

scoped instance instNegCVField : Neg (CVField N) where
  neg X := ⟨-X.hol, -X.bar⟩

scoped instance instSubCVField : Sub (CVField N) where
  sub X Y := ⟨X.hol - Y.hol, X.bar - Y.bar⟩

noncomputable scoped instance instSMulNatCVField : SMul ℕ (CVField N) where
  smul n X := ⟨n • X.hol, n • X.bar⟩

noncomputable scoped instance instSMulIntCVField : SMul ℤ (CVField N) where
  smul n X := ⟨n • X.hol, n • X.bar⟩

noncomputable scoped instance instSMulRealCVField : SMul ℝ (CVField N) where
  smul c X := ⟨c • X.hol, c • X.bar⟩

private theorem toProd_injective :
    Function.Injective (fun X : CVField N => (X.hol, X.bar)) := by
  intro X Y h
  cases X; cases Y
  simpa using h

noncomputable scoped instance instAddCommGroupCVField : AddCommGroup (CVField N) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable scoped instance instModuleRealCVField : Module ℝ (CVField N) :=
  Function.Injective.module ℝ
    { toFun := fun X : CVField N => (X.hol, X.bar)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    toProd_injective (fun _ _ => rfl)

@[simp] theorem zero_hol : (0 : CVField N).hol = 0 := rfl
@[simp] theorem zero_bar : (0 : CVField N).bar = 0 := rfl
@[simp] theorem add_hol (X Y : CVField N) : (X + Y).hol = X.hol + Y.hol := rfl
@[simp] theorem add_bar (X Y : CVField N) : (X + Y).bar = X.bar + Y.bar := rfl
@[simp] theorem neg_hol (X : CVField N) : (-X).hol = -X.hol := rfl
@[simp] theorem neg_bar (X : CVField N) : (-X).bar = -X.bar := rfl
@[simp] theorem sub_hol (X Y : CVField N) : (X - Y).hol = X.hol - Y.hol := rfl
@[simp] theorem sub_bar (X Y : CVField N) : (X - Y).bar = X.bar - Y.bar := rfl
@[simp] theorem smul_hol (c : ℝ) (X : CVField N) : (c • X).hol = c • X.hol := rfl
@[simp] theorem smul_bar (c : ℝ) (X : CVField N) : (c • X).bar = c • X.bar := rfl

/-- Reality is preserved by the Lie bracket globally. -/
theorem IsRealField.bracket {X Y : CVField N} (hX : IsRealField X) (hY : IsRealField Y) :
    IsRealField (X.bracket Y) := by
  rw [isRealField_iff_conjugate] at hX hY ⊢
  rw [CVField.conjugate_bracket, hX, hY]

/-- Reality on an open set `U` is preserved by the Lie bracket. -/
theorem IsRealOn.bracket {U : Set (Cn N)} (hU : IsOpen U) {X Y : CVField N}
    (hX : IsRealOn U X) (hY : IsRealOn U Y) :
    IsRealOn U (X.bracket Y) := by
  intro z hz
  apply Cn.ext
  intro k
  simp only [CVField.bracket, VField.ofCoeff_apply]
  have hXconj : ∀ g : Cn N → ℂ, X.conjugate.apply g z = X.apply g z := by
    intro g
    simp only [CVField.apply, CVField.conjugate, VField.apply_eq_dzDir,
      VField.applyBar_eq_dzbarDir, hX z hz]
  have hYconj : ∀ g : Cn N → ℂ, Y.conjugate.apply g z = Y.apply g z := by
    intro g
    simp only [CVField.apply, CVField.conjugate, VField.apply_eq_dzDir,
      VField.applyBar_eq_dzbarDir, hY z hz]
  have hevY : Y.bar.coeff k =ᶠ[nhds z] Y.hol.coeff k := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hY w hw)
  have hevX : X.bar.coeff k =ᶠ[nhds z] X.hol.coeff k := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (fun v : Cn N => v k) (hX w hw)
  rw [hXconj, hYconj, CVField.apply_congr_of_eventuallyEq X hevY,
    CVField.apply_congr_of_eventuallyEq Y hevX]

/-! ### Right-normed iterated brackets -/

/-- Right-normed iterated bracket `[X₁, [X₂, [⋯, [Xₖ, Y]⋯]]]` with prefix `Xs = [X₁, …, Xₖ]`
and innermost field `Y` (`Xs = []` gives `Y`). -/
noncomputable def rightBracket : List (CVField N) → CVField N → CVField N
  | [], Y => Y
  | X :: Xs, Y => X.bracket (rightBracket Xs Y)

@[simp] theorem rightBracket_nil (Y : CVField N) : rightBracket [] Y = Y := rfl

@[simp] theorem rightBracket_cons (X : CVField N) (Xs : List (CVField N)) (Y : CVField N) :
    rightBracket (X :: Xs) Y = X.bracket (rightBracket Xs Y) := rfl

/-- The set of right-normed iterated brackets `[X₁, [X₂, [⋯[X_{k-1}, X_k]⋯]]]` (`k ≥ 1`)
with all `X_i ∈ G`. -/
def iteratedBrackets (G : Set (CVField N)) : Set (CVField N) :=
  {B | ∃ (Xs : List (CVField N)) (Y : CVField N),
    (∀ X ∈ Xs, X ∈ G) ∧ Y ∈ G ∧ B = rightBracket Xs Y}

theorem mem_iteratedBrackets_of_mem {G : Set (CVField N)} {Y : CVField N} (hY : Y ∈ G) :
    Y ∈ iteratedBrackets G :=
  ⟨[], Y, by simp, hY, rfl⟩

theorem bracket_mem_iteratedBrackets {G : Set (CVField N)} {X B : CVField N}
    (hX : X ∈ G) (hB : B ∈ iteratedBrackets G) :
    X.bracket B ∈ iteratedBrackets G := by
  rcases hB with ⟨Xs, Y, hXs, hY, rfl⟩
  refine ⟨X :: Xs, Y, ?_, hY, rfl⟩
  intro Z hZ
  rcases List.mem_cons.mp hZ with rfl | hZ'
  · exact hX
  · exact hXs Z hZ'

/-- Structural induction on right-normed iterated brackets of `G`. -/
theorem iteratedBrackets_ind {G : Set (CVField N)} {P : CVField N → Prop}
    (hbase : ∀ Y ∈ G, P Y)
    (hstep : ∀ X ∈ G, ∀ B ∈ iteratedBrackets G, P B → P (X.bracket B)) :
    ∀ B ∈ iteratedBrackets G, P B := by
  rintro B ⟨Xs, Y, hXs, hY, rfl⟩
  induction Xs with
  | nil => exact hbase Y hY
  | cons X Xs ih =>
    have hX : X ∈ G := hXs X List.mem_cons_self
    have hXs' : ∀ Z ∈ Xs, Z ∈ G := fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ)
    exact hstep X hX (rightBracket Xs Y) ⟨Xs, Y, hXs', hY, rfl⟩ (ih hXs')

/-! ### Main definition: Null-tangent fields `𝔛_M(r)` -/

/-- [df78:def:Xclass] The set `𝔛_M(r)` of real `C^∞` vector fields `X` on `U` such that for
every `z ∈ M`: (a) `X(z) ∈ T_z M`, and (b) `X^{1,0}(z) ∈ 𝒩_z(r)`. -/
def nullTangentFields (U : Set (Cn N)) (r : Cn N → ℝ) (M : Set (Cn N)) : Set (CVField N) :=
  {X | X.SmoothOn U ∧ IsRealOn U X ∧
    ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z ∧ X.hol z ∈ nullSpace r z}

theorem mem_nullTangentFields_iff (U : Set (Cn N)) (r : Cn N → ℝ) (M : Set (Cn N))
    (X : CVField N) :
    X ∈ nullTangentFields U r M ↔
      X.SmoothOn U ∧ IsRealOn U X ∧
        ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z ∧ X.hol z ∈ nullSpace r z :=
  Iff.rfl

theorem zero_mem_nullTangentFields (U : Set (Cn N)) (r : Cn N → ℝ) (M : Set (Cn N)) :
    (0 : CVField N) ∈ nullTangentFields U r M :=
  ⟨⟨contDiffOn_const, contDiffOn_const⟩, fun _ _ => rfl,
    fun _ _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩

theorem add_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    {X Y : CVField N} (hX : X ∈ nullTangentFields U r M) (hY : Y ∈ nullTangentFields U r M) :
    X + Y ∈ nullTangentFields U r M := by
  refine ⟨⟨hX.1.1.add hY.1.1, hX.1.2.add hY.1.2⟩, fun z hz => ?_, fun z hz => ?_⟩
  · simp [hX.2.1 z hz, hY.2.1 z hz]
  · exact ⟨Submodule.add_mem _ (hX.2.2 z hz).1 (hY.2.2 z hz).1,
      Submodule.add_mem _ (hX.2.2 z hz).2 (hY.2.2 z hz).2⟩

theorem neg_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    {X : CVField N} (hX : X ∈ nullTangentFields U r M) :
    -X ∈ nullTangentFields U r M := by
  refine ⟨⟨hX.1.1.neg, hX.1.2.neg⟩, fun z hz => ?_, fun z hz => ?_⟩
  · simp [hX.2.1 z hz]
  · exact ⟨Submodule.neg_mem _ (hX.2.2 z hz).1, Submodule.neg_mem _ (hX.2.2 z hz).2⟩

theorem smul_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    (c : ℝ) {X : CVField N} (hX : X ∈ nullTangentFields U r M) :
    c • X ∈ nullTangentFields U r M := by
  refine ⟨⟨contDiffOn_const.smul hX.1.1, contDiffOn_const.smul hX.1.2⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · simp [hX.2.1 z hz]
  · refine ⟨Submodule.smul_mem _ c (hX.2.2 z hz).1, ?_⟩
    have hc : c • X.hol z = (c : ℂ) • X.hol z := by
      ext k
      simp [Complex.real_smul]
    change c • X.hol z ∈ nullSpace r z
    rw [hc]
    exact Submodule.smul_mem _ (c : ℂ) (hX.2.2 z hz).2

theorem smulRealFn_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    {f : Cn N → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {X : CVField N} (hX : X ∈ nullTangentFields U r M) :
    smulRealFn f X ∈ nullTangentFields U r M := by
  refine ⟨⟨hf.smul hX.1.1, hf.smul hX.1.2⟩, fun z hz => ?_, fun z hz => ?_⟩
  · simp [smulRealFn, hX.2.1 z hz]
  · refine ⟨Submodule.smul_mem _ (f z) (hX.2.2 z hz).1, ?_⟩
    have hf' : f z • X.hol z = (f z : ℂ) • X.hol z := by
      ext k
      simp [Complex.real_smul]
    change f z • X.hol z ∈ nullSpace r z
    rw [hf']
    exact Submodule.smul_mem _ (f z : ℂ) (hX.2.2 z hz).2

/-- Monotonicity under shrinking the ambient set `U` to `U' ⊆ U`. -/
theorem nullTangentFields_anti_ambient {U U' : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    (hsub : U' ⊆ U) :
    nullTangentFields U r M ⊆ nullTangentFields U' r M :=
  fun _ ⟨hs, hr, hm⟩ => ⟨⟨hs.1.mono hsub, hs.2.mono hsub⟩, hr.mono hsub, hm⟩

@[simp] theorem nullTangentFields_empty_manifold (U : Set (Cn N)) (r : Cn N → ℝ) :
    nullTangentFields U r ∅ = {X | X.SmoothOn U ∧ IsRealOn U X} := by
  ext X
  simp [nullTangentFields]

theorem reField_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    {L : VField N} (hL : ContDiffOn ℝ ∞ L U)
    (htan : ∀ z ∈ M, (reField L).hol z ∈ Catlin.C84.realTangent M z)
    (hnull : ∀ z ∈ M, L z ∈ nullSpace r z) :
    reField L ∈ nullTangentFields U r M := by
  refine ⟨smoothOn_reField hL, isRealOn_realField _ U, fun z hz => ⟨htan z hz, ?_⟩⟩
  have hsmul : ((1 / 2 : ℝ) • L) z = ((1 / 2 : ℝ) : ℂ) • L z := by
    ext k
    simp [Complex.real_smul]
  rw [reField_hol, hsmul]
  exact Submodule.smul_mem _ _ (hnull z hz)

theorem imField_mem_nullTangentFields {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    {L : VField N} (hL : ContDiffOn ℝ ∞ L U)
    (htan : ∀ z ∈ M, (imField L).hol z ∈ Catlin.C84.realTangent M z)
    (hnull : ∀ z ∈ M, L z ∈ nullSpace r z) :
    imField L ∈ nullTangentFields U r M :=
  ⟨smoothOn_imField hL, isRealOn_realField _ U, fun z hz =>
    ⟨htan z hz, Submodule.smul_mem _ ((1 : ℂ) / (2 * Complex.I)) (hnull z hz)⟩⟩

end Catlin.DF78

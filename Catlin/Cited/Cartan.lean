import Catlin.Standard.Calculus.Cartan
import Catlin.C84.W1a.List

/-!
# Cartan formula for `1`-forms

Formalizes `Catlin.Cited.cartan` (blueprint `found:cartan`, Lee Prop. 14.29, Spivak Vol. I Ch. 7
Prop. 13) from `Catlin.Standard.Calculus.Cartan` with zero `sorry` and zero custom axioms, together
with:
* direct `ℝ^m` (`EuclideanSpace ℝ (Fin m)`), finite-regularity (`C^1`), global, and wedge-product
  (`d(f • dg) = df ∧ dg`) projections;
* general real normed-space complex and real `1`-form / real vector field versions;
* `ℂ^n` (`Catlin.Cn n`) and `CVField n` Cartan identities (`d(∂f) = -∂∂̄f`), pure-type tangent
  specialization, and the `C84.evalListD = C84.evalListDdbar` adapter for
  `c87:aux:W7b-commutator-form` (`Catlin.C87.W7b.commutatorForm`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus.Cartan

namespace Catlin.Cited

export Catlin.Standard.Calculus.Cartan
  (oneFormToCLM evalOneFormCLM wedgeOneForm complexEval1 complexEval2 complexApply
   complexLieBracket rmComplexVecOfCoeff cvfieldToComplexVec)

/-! ### Main leaf statement on `ℝ^m` (`EuclideanSpace ℝ (Fin m)`) -/

/-- [found:cartan] Cartan formula for `1`-forms on open sets of `ℝ^m` (`EuclideanSpace ℝ (Fin m)`).
1. For every `m : ℕ`, open set `U ⊆ ℝ^m`, smooth complex `1`-form
   `η : ℝ^m → (ℝ^m [⋀^Fin 1]→L[ℝ] ℂ)` on `U`, and smooth complex vector fields
   `X, Y : ℝ^m → ℝ^m × ℝ^m` on `U`:
   `dη(X, Y)(x) = X(η(Y))(x) - Y(η(X))(x) - η([X, Y])(x)` at every `x ∈ U`, where `dω` is
   Mathlib's `extDeriv η`, `complexEval1`/`complexEval2` are complexified evaluations,
   `complexApply` is complex directional derivation, and `complexLieBracket` is the complexified
   Lie bracket.
2. Under the determinant wedge convention `wedgeOneForm`,
   `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)` for all `1`-forms `α, β` and complex tangent
   vectors `u, v : ℝ^m × ℝ^m`.
Reference: J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Prop. 14.29;
M. Spivak, *A Comprehensive Introduction to Differential Geometry*, Vol. I, Ch. 7, Prop. 13. -/
theorem cartan :
    (∀ {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}, IsOpen U →
      ∀ {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)},
        ContDiffOn ℝ ∞ η U →
        ∀ {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)},
          ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U →
          ∀ x ∈ U,
            complexEval2 (extDeriv η x) (X x) (Y x) =
              complexApply X (fun y => complexEval1 (η y) (Y y)) x -
              complexApply Y (fun y => complexEval1 (η y) (X y)) x -
              complexEval1 (η x) (complexLieBracket X Y x)) ∧
    (∀ {m : ℕ} (α β : EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)
        (u v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)),
      complexEval2 (wedgeOneForm α β) u v =
        complexEval1 α u * complexEval1 β v - complexEval1 α v * complexEval1 β u) :=
  ⟨fun {_ _} hU {_} hη {_ _} hX hY => complex_cartan_on (by simp) hU hη hX hY,
   fun {_} α β u v => complexEval2_wedgeOneForm α β u v⟩

/-! ### Direct `ℝ^m` projections, regularity variants, and wedge identities -/

/-- Direct `ℝ^m` open-set Cartan formula projection from `Catlin.Cited.cartan`. -/
theorem cartan_on {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)}
    (hη : ContDiffOn ℝ ∞ η U)
    {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ∀ x ∈ U,
      complexEval2 (extDeriv η x) (X x) (Y x) =
        complexApply X (fun y => complexEval1 (η y) (Y y)) x -
        complexApply Y (fun y => complexEval1 (η y) (X y)) x -
        complexEval1 (η x) (complexLieBracket X Y x) :=
  cartan.1 hU hη hX hY

/-- Wedge convention projection `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)` on `ℝ^m`. -/
theorem cartan_wedge {m : ℕ} (α β : EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)
    (u v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    complexEval2 (wedgeOneForm α β) u v =
      complexEval1 α u * complexEval1 β v - complexEval1 α v * complexEval1 β u :=
  cartan.2 α β u v

/-- Sharp `C^r` (`1 ≤ r`) Cartan formula on open sets `U ⊆ ℝ^m` valued in any complex normed
space `F`. -/
theorem cartan_contDiffOn {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    (hη : ContDiffOn ℝ r η U)
    {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ∀ x ∈ U,
      complexEval2 (extDeriv η x) (X x) (Y x) =
        complexApply X (fun y => complexEval1 (η y) (Y y)) x -
        complexApply Y (fun y => complexEval1 (η y) (X y)) x -
        complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_on hr hU hη hX hY

/-- Pointwise `DifferentiableAt` Cartan formula for complex `1`-forms on `ℝ^m`. -/
theorem cartan_at {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)}
    (hη : DifferentiableAt ℝ η x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_at hη hX hY

/-- Global `C^∞` Cartan formula for complex `1`-forms on `ℝ^m`. -/
theorem cartan_global {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    (hη : ContDiff ℝ ∞ η)
    {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x : EuclideanSpace ℝ (Fin m)) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_global (by simp) hη hX hY x

/-- Determinant wedge convention consistency with `extDeriv`: `d(f • dg) = df ∧ dg` for `C^1`
`f` and `C^2` `g` valued in a normed `ℝ`-algebra field `𝕜` (e.g. `ℝ` or `ℂ`). -/
theorem cartan_extDeriv_smul_df {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : E → 𝕜} {x : E} (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 2 g x) :
    extDeriv (fun y => f y •
        extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) y) x =
      wedgeOneForm
        (extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z)) x)
        (extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) x) :=
  extDeriv_smul_extDeriv_constOfIsEmpty hf hg

/-- Coordinate exterior-derivative formula on `ℝ^m = EuclideanSpace ℝ (Fin m)`:
`dη(x)(u, v) = ∑ j, ∑ k, (u j * v k) • (∂_j η_k(x) - ∂_k η_j(x))`. -/
theorem cartan_coord_euclidean {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    {x : EuclideanSpace ℝ (Fin m)} (hη : DifferentiableAt ℝ η x)
    (u v : EuclideanSpace ℝ (Fin m)) :
    extDeriv η x ![u, v] =
      ∑ j : Fin m, ∑ k : Fin m, (u j * v k) •
        (fderiv ℝ (fun y => η y ![EuclideanSpace.single k (1 : ℝ)]) x
            (EuclideanSpace.single j (1 : ℝ)) -
          fderiv ℝ (fun y => η y ![EuclideanSpace.single j (1 : ℝ)]) x
            (EuclideanSpace.single k (1 : ℝ))) :=
  euclidean_extDeriv_oneForm_coord hη u v

/-- Exact `1`-forms are closed (`d(df) = 0`) for `C^2` maps `f : E → F`. -/
theorem cartan_exact_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (fun y => extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z)) y) x =
      0 :=
  extDeriv_extDeriv_constOfIsEmpty_eq_zero hf

/-! ### General normed-space complex and real `1`-form variants -/

/-- General real normed-space `C^r` (`1 ≤ r`) Cartan formula for complex `1`-forms and complex
vector fields. -/
theorem cartan_normed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiffOn ℝ r η U)
    {X Y : E → E × E} (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ∀ x ∈ U,
      complexEval2 (extDeriv η x) (X x) (Y x) =
        complexApply X (fun y => complexEval1 (η y) (Y y)) x -
        complexApply Y (fun y => complexEval1 (η y) (X y)) x -
        complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_on hr hU hη hX hY

/-- Pointwise `DifferentiableAt` Cartan formula on an arbitrary real normed space `E`. -/
theorem cartan_normed_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {X Y : E → E × E} {x : E}
    (hη : DifferentiableAt ℝ η x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_at hη hX hY

/-- Global `C^r` (`1 ≤ r`) Cartan formula on an arbitrary real normed space `E`. -/
theorem cartan_normed_global {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ∞ω} (hr : 1 ≤ r)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiff ℝ r η)
    {X Y : E → E × E} (hX : ContDiff ℝ r X) (hY : ContDiff ℝ r Y) (x : E) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_global hr hη hX hY x

/-- Cartan formula for real-linear `1`-forms `η : E → (E [⋀^Fin 1]→L[ℝ] F)` and real vector fields
`X, Y : E → E` on an open set `U ⊆ E` (`C^r`, `1 ≤ r`). -/
theorem cartan_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiffOn ℝ r η U)
    {X Y : E → E} (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ∀ x ∈ U,
      extDeriv η x ![X x, Y x] =
        fderiv ℝ (fun y => η y ![Y y]) x (X x) -
        fderiv ℝ (fun y => η y ![X y]) x (Y x) -
        η x ![VectorField.lieBracket ℝ X Y x] :=
  real_cartan_on hr hU hη hX hY

/-- Pointwise Cartan formula for real-linear `1`-forms and real vector fields on `E`. -/
theorem cartan_real_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {X Y : E → E} {x : E}
    (hη : DifferentiableAt ℝ η x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    extDeriv η x ![X x, Y x] =
      fderiv ℝ (fun y => η y ![Y y]) x (X x) -
      fderiv ℝ (fun y => η y ![X y]) x (Y x) -
      η x ![VectorField.lieBracket ℝ X Y x] :=
  real_cartan_at hη hX hY

/-- `ℝ^m` (`EuclideanSpace ℝ (Fin m)`) specialization of `cartan_real` for `C^∞` `1`-forms and
real vector fields. -/
theorem cartan_real_euclidean {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    (hη : ContDiffOn ℝ ∞ η U)
    {X Y : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ∀ x ∈ U,
      extDeriv η x ![X x, Y x] =
        fderiv ℝ (fun y => η y ![Y y]) x (X x) -
        fderiv ℝ (fun y => η y ![X y]) x (Y x) -
        η x ![VectorField.lieBracket ℝ X Y x] :=
  real_cartan_on (by simp) hU hη hX hY

/-- Global `C^r` (`1 ≤ r`) Cartan formula for real `1`-forms and real vector fields on `E`. -/
theorem cartan_real_global {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} (hr : 1 ≤ r)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiff ℝ r η)
    {X Y : E → E} (hX : ContDiff ℝ r X) (hY : ContDiff ℝ r Y) (x : E) :
    extDeriv η x ![X x, Y x] =
      fderiv ℝ (fun y => η y ![Y y]) x (X x) -
      fderiv ℝ (fun y => η y ![X y]) x (Y x) -
      η x ![VectorField.lieBracket ℝ X Y x] :=
  real_cartan_global hr hη hX hY x

/-- Real determinant wedge convention `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)`. -/
theorem cartan_real_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (α β : E [⋀^Fin 1]→L[ℝ] 𝕜) (u v : E) :
    wedgeOneForm α β ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] :=
  wedgeOneForm_pair α β u v

/-- Lie bracket commutator derivation identity `[X, Y](g)(x) = X(Y(g))(x) - Y(X(g))(x)` for
`C^2` maps `g : E → F`. -/
theorem cartan_lieBracket_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : E → E} {g : E → F} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ g x (VectorField.lieBracket ℝ X Y x) =
      fderiv ℝ (fun y => fderiv ℝ g y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ g y (X y)) x (Y x) :=
  lieBracket_apply_eq_sub hX hY hg

/-- Complexified Lie bracket commutator derivation identity
`[X, Y](g)(x) = X(Y(g))(x) - Y(X(g))(x)` for `C^2` maps `g : E → F`. -/
theorem cartan_complexLieBracket_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X Y : E → E × E} {g : E → F} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hg : ContDiffAt ℝ 2 g x) :
    complexApply (complexLieBracket X Y) g x =
      complexApply X (complexApply Y g) x - complexApply Y (complexApply X g) x :=
  complexLieBracket_apply_eq_sub hX hY hg

/-! ### `ℂ^n` (`Cn n`), `CVField n`, and `c87:aux:W7b-commutator-form` adapters -/

/-- Open-set Cartan formula on `ℂ^n` (`Cn n`) for `C^r` (`1 ≤ r`) complex `1`-forms and
`CVField n` vector fields. -/
theorem cartan_cvfield {n : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set (Cn n)} (hU : IsOpen U)
    {η : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ)} (hη : ContDiffOn ℝ r η U)
    {X Y : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U) :
    ∀ z ∈ U,
      complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
        X.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec Y w)) z -
        Y.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec X w)) z -
        complexEval1 (η z) (cvfieldToComplexVec (X.bracket Y) z) :=
  cvfield_cartan_on hr hU hη hX hY

/-- Pointwise `DifferentiableAt` Cartan formula on `ℂ^n` for `CVField n`. -/
theorem cartan_cvfield_at {n : ℕ} {η : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ)}
    {X Y : CVField n} {z : Cn n} (hη : DifferentiableAt ℝ η z)
    (hX_hol : DifferentiableAt ℝ X.hol z) (hX_bar : DifferentiableAt ℝ X.bar z)
    (hY_hol : DifferentiableAt ℝ Y.hol z) (hY_bar : DifferentiableAt ℝ Y.bar z) :
    complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
      X.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec Y w)) z -
      Y.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec X w)) z -
      complexEval1 (η z) (cvfieldToComplexVec (X.bracket Y) z) :=
  cvfield_cartan_at hη hX_hol hX_bar hY_hol hY_bar

/-- Cartan commutator identity for `∂f` on `ℂ^n`:
`∂f([X, Y])(z) = X(∂f(Y))(z) - Y(∂f(X))(z) + ∂∂̄f(X, Y)(z)` for `C^2` `f : Cn n → ℂ` and
differentiable `X, Y : CVField n`. -/
theorem cartan_cvfield_d_bracket {n : ℕ} {f : Cn n → ℂ} {X Y : CVField n} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z)
    (hX_hol : DifferentiableAt ℝ X.hol z) (hX_bar : DifferentiableAt ℝ X.bar z)
    (hY_hol : DifferentiableAt ℝ Y.hol z) (hY_bar : DifferentiableAt ℝ Y.bar z) :
    CVField.d f (X.bracket Y) z =
      X.apply (CVField.d f Y) z - Y.apply (CVField.d f X) z + CVField.ddbar f X Y z :=
  cvfield_d_bracket_eq_cartan hf hX_hol hX_bar hY_hol hY_bar

/-- Pure-type tangent commutator identity for `C^2` functions `f : Cn n → ℂ` and `C^r` (`1 ≤ r`)
pure-type fields `X, Y : CVField n`: if `(1,0)` fields among `X, Y` annihilate `f` on open
`U ⊆ ℂ^n`, then `∂f([X, Y]) = ∂∂̄f(X, Y)` on `U`, and both vanish when `X, Y` share the same
pure type. -/
theorem cartan_cvfield_d_bracket_pure_tangent {n : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U)
    {X Y : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U)
    (hX_pure : X.IsPure) (hY_pure : Y.IsPure)
    (hXf : X.IsHol → ∀ z ∈ U, X.apply f z = 0)
    (hYf : Y.IsHol → ∀ z ∈ U, Y.apply f z = 0) :
    ∀ z ∈ U,
      CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z ∧
      (((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
        CVField.d f (X.bracket Y) z = 0 ∧ CVField.ddbar f X Y z = 0) :=
  cvfield_d_bracket_eq_ddbar_of_pure_tangent hr hU hf hX hY hX_pure hY_pure hXf hYf

private theorem cvfield_apply_congr_of_eqOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (Z : CVField n) {g₁ g₂ : Cn n → ℂ} (h : ∀ w ∈ U, g₁ w = g₂ w) {z : Cn n} (hz : z ∈ U) :
    Z.apply g₁ z = Z.apply g₂ z := by
  have hev : g₁ =ᶠ[nhds z] g₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h
  have hdf : fderiv ℝ g₁ z = fderiv ℝ g₂ z := hev.fderiv_eq
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
    hdf]

/-- List equivalence `C84.evalListD f Ls = C84.evalListDdbar f Ls` on open `U ⊆ ℂ^n` for `C^2`
`f : Cn n → ℂ` and pure-type `C^1` lists `Ls` whose `(1,0)` members annihilate `f` on `U`. -/
theorem cartan_evalListD_eq_evalListDdbar {n : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U) :
    ∀ (Ls : _root_.List (CVField n)),
      2 ≤ Ls.length →
      (∀ L ∈ Ls, ContDiffOn ℝ r L.hol U ∧ ContDiffOn ℝ r L.bar U) →
      (∀ L ∈ Ls, L.IsPure) →
      (∀ L ∈ Ls, L.IsHol → ∀ z ∈ U, L.apply f z = 0) →
      ∀ z ∈ U, C84.evalListD f Ls z = C84.evalListDdbar f Ls z
  | [], hlen, _, _, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _, _, _ => by simp at hlen
  | [X, Y], _, hsm, hpur, htan, z, hz => by
      simp only [C84.evalListD_pair, C84.evalListDdbar_pair]
      exact (cvfield_d_bracket_eq_ddbar_of_pure_tangent hr hU hf
        (hsm X (by simp)) (hsm Y (by simp))
        (hpur X (by simp)) (hpur Y (by simp))
        (htan X (by simp)) (htan Y (by simp)) z hz).1
  | L :: M :: N :: rest, _, hsm, hpur, htan, z, hz => by
      have hlen_tail : 2 ≤ (M :: N :: rest).length := by simp
      have ih : ∀ w ∈ U,
          C84.evalListD f (M :: N :: rest) w = C84.evalListDdbar f (M :: N :: rest) w :=
        cartan_evalListD_eq_evalListDdbar hr hU hf (M :: N :: rest) hlen_tail
          (fun Z hZ => hsm Z (_root_.List.mem_cons_of_mem L hZ))
          (fun Z hZ => hpur Z (_root_.List.mem_cons_of_mem L hZ))
          (fun Z hZ => htan Z (_root_.List.mem_cons_of_mem L hZ))
      rw [C84.evalListD_cons_of_two_le f L hlen_tail,
        C84.evalListDdbar_cons_of_two_le f L hlen_tail]
      exact cvfield_apply_congr_of_eqOn hU L ih hz

/-- Direct adapter matching `Catlin.C87.W7b.commutatorForm` (`c87:aux:W7b-commutator-form`). -/
theorem cartan_w7b_commutatorForm {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    (∀ X Y : CVField n,
      X.SmoothOn U → Y.SmoothOn U → X.IsPure → Y.IsPure →
      (X.IsHol → ∀ z ∈ U, X.apply (cplx f) z = 0) →
      (X.IsAntiHol → ∀ z ∈ U, X.conjugate.apply (cplx f) z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply (cplx f) z = 0) →
      (Y.IsAntiHol → ∀ z ∈ U, Y.conjugate.apply (cplx f) z = 0) →
      ∀ z ∈ U,
        CVField.d (cplx f) (X.bracket Y) z = CVField.ddbar (cplx f) X Y z ∧
        (((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
          CVField.d (cplx f) (X.bracket Y) z = 0 ∧ CVField.ddbar (cplx f) X Y z = 0)) ∧
    (∀ Ls : _root_.List (CVField n),
      C84.IsPureFieldList U Ls →
      (∀ L ∈ Ls,
        (L.IsHol → ∀ z ∈ U, L.apply (cplx f) z = 0) ∧
        (L.IsAntiHol → ∀ z ∈ U, L.conjugate.apply (cplx f) z = 0)) →
      ∀ z ∈ U, C84.evalListD (cplx f) Ls z = C84.evalListDdbar (cplx f) Ls z) := by
  have hfc2 : ContDiffOn ℝ 2 (cplx f) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hf).of_le (by simp)
  refine ⟨?_, ?_⟩
  · intro X Y hX hY hXp hYp hXf _ hYf _
    exact cvfield_d_bracket_eq_ddbar_of_pure_tangent (r := ∞) (by simp) hU hfc2
      hX hY hXp hYp hXf hYf
  · intro Ls hLs htan
    exact cartan_evalListD_eq_evalListDdbar (r := ∞) (by simp) hU hfc2 Ls
      hLs.1 (fun L hL => (hLs.2 L hL).1) (fun L hL => (hLs.2 L hL).2)
      (fun L hL => (htan L hL).1)

end Catlin.Cited

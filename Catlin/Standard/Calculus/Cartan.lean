import Mathlib
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.ExteriorCalculus

/-!
# Catlin.Standard.Calculus.Cartan

Cartan's exterior derivative formula for `1`-forms on real normed spaces, `ℝ^m`, and `ℂ^n`
(`Catlin.Cn n` with `CVField n`):

1. **Real `1`-forms and real vector fields on normed spaces `E`:**
   `extDeriv η x ![X x, Y x] = fderiv ℝ (fun y => η y ![Y y]) x (X x) -`
   `fderiv ℝ (fun y => η y ![X y]) x (Y x) - η x ![VectorField.lieBracket ℝ X Y x]`,
   proved via the Leibniz product rule (`fderiv_clm_apply`) and Mathlib's `extDeriv_apply`,
   together with Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`) consequences:
   * Lie bracket derivation identity `[X, Y](g)(x) = X(Y(g))(x) - Y(X(g))(x)` for `C^2` maps `g`;
   * `d(f • dg) = df ∧ dg` under `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)`;
   * coordinate Cartan identity on `ℝ^m = EuclideanSpace ℝ (Fin m)`.
2. **Complex `1`-forms and complex vector fields on real normed spaces `E` and `ℝ^m`:**
   complexified evaluation `complexEval1` / `complexEval2`, action `complexApply`, bracket
   `complexLieBracket`, wedge identity, `complex_cartan_at` / `complex_cartan_on`, and
   `ℝ^m` complex-coefficient vector fields `rmComplexVecOfCoeff`.
3. **Complex vector fields `CVField n` on `ℂ^n` and `(1,0)`-forms:**
   embedding `cvfieldToComplexVec`, bracket agreement `complexLieBracket_cvfieldToComplexVec`,
   Cartan's formula `cvfield_cartan_on`, and `d(∂f) = -∂∂̄f` yielding
   `∂f([X, Y]) = X(∂f(Y)) - Y(∂f(X)) + ∂∂̄f(X, Y)` for `C^2` functions and pure-type
   tangent-field specializations.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology BigOperators
open Catlin Catlin.Standard.Holomorphic

namespace Catlin.Standard.Calculus.Cartan

/-! ## 1. `1`-form evaluation, wedge convention, and real Cartan formula -/

section RealCartan

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem clm_comp_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => L (f y)) x = L.comp (fderiv ℝ f x) :=
  (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem clm_differentiableAt_fun_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => L (f y)) x :=
  L.differentiableAt.comp x hf

@[simp] theorem ofSubsingleton_apply_fin1 (A : E →L[ℝ] F) (v : Fin 1 → E) :
    ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) A v = A (v 0) := rfl

/-- Canonical `ℝ`-linear homeomorphism sending a `1`-form `E [⋀^Fin 1]→L[ℝ] F` to the
corresponding continuous linear map `E →L[ℝ] F`. -/
noncomputable def oneFormToCLM : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (0 : Fin 1)).symm.toContinuousLinearEquiv : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] F))

@[simp] theorem oneFormToCLM_apply (η : E [⋀^Fin 1]→L[ℝ] F) (u : E) :
    oneFormToCLM η u = η ![u] := by
  have heq : (![u] : Fin 1 → E) = fun _ => u := by
    ext i; fin_cases i; rfl
  rw [heq]
  rfl

/-- Evaluation of a `1`-form at a fixed tangent vector `u : E`, as a continuous linear map
`(E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] F`. -/
noncomputable def evalOneFormCLM (u : E) : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F u).comp oneFormToCLM

@[simp] theorem evalOneFormCLM_apply (u : E) (η : E [⋀^Fin 1]→L[ℝ] F) :
    evalOneFormCLM u η = η ![u] := by
  simp [evalOneFormCLM]

private theorem removeNth_one_pair {α : Type*} (u v : α) :
    (1 : Fin 2).removeNth ![u, v] = ![u] := by
  ext i; fin_cases i; rfl

/-- Exterior wedge product of two `𝕜`-valued `1`-forms `α, β : E [⋀^Fin 1]→L[ℝ] 𝕜` under the
determinant convention `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)`. -/
noncomputable def wedgeOneForm {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (α β : E [⋀^Fin 1]→L[ℝ] 𝕜) : E [⋀^Fin 2]→L[ℝ] 𝕜 :=
  let M : AlternatingMap ℝ E 𝕜 (Fin 2) :=
    { toFun := fun v => oneFormToCLM α (v 0) * oneFormToCLM β (v 1) -
        oneFormToCLM α (v 1) * oneFormToCLM β (v 0)
      map_update_add' := fun v i x y => by
        fin_cases i <;> simp [Function.update, map_add] <;> ring
      map_update_smul' := fun v i c x => by
        fin_cases i <;> simp [Function.update, map_smul, Algebra.smul_def] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change oneFormToCLM α (v 0) * oneFormToCLM β (v 1) -
              oneFormToCLM α (v 1) * oneFormToCLM β (v 0) = 0
          have hv' : v 0 = v 1 := hv
          rw [hv', sub_self]
        · change oneFormToCLM α (v 0) * oneFormToCLM β (v 1) -
              oneFormToCLM α (v 1) * oneFormToCLM β (v 0) = 0
          have hv' : v 1 = v 0 := hv
          rw [hv', sub_self]
        · exact absurd rfl hij }
  AlternatingMap.mkContinuous M (2 * ‖α‖ * ‖β‖) fun v => by
    change ‖oneFormToCLM α (v 0) * oneFormToCLM β (v 1) -
        oneFormToCLM α (v 1) * oneFormToCLM β (v 0)‖ ≤
      2 * ‖α‖ * ‖β‖ * ∏ i : Fin 2, ‖v i‖
    have hnorm : ∀ (η : E [⋀^Fin 1]→L[ℝ] 𝕜) (u : E), ‖oneFormToCLM η u‖ ≤ ‖η‖ * ‖u‖ := by
      intro η u
      rw [oneFormToCLM_apply]
      simpa [Fin.prod_univ_succ] using η.le_opNorm ![u]
    have h1 := norm_mul_le (oneFormToCLM α (v 0)) (oneFormToCLM β (v 1))
    have h2 := norm_mul_le (oneFormToCLM α (v 1)) (oneFormToCLM β (v 0))
    have h1' : ‖oneFormToCLM α (v 0)‖ * ‖oneFormToCLM β (v 1)‖ ≤
        (‖α‖ * ‖v 0‖) * (‖β‖ * ‖v 1‖) :=
      mul_le_mul (hnorm α (v 0)) (hnorm β (v 1)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2' : ‖oneFormToCLM α (v 1)‖ * ‖oneFormToCLM β (v 0)‖ ≤
        (‖α‖ * ‖v 1‖) * (‖β‖ * ‖v 0‖) :=
      mul_le_mul (hnorm α (v 1)) (hnorm β (v 0)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖oneFormToCLM α (v 0) * oneFormToCLM β (v 1) -
            oneFormToCLM α (v 1) * oneFormToCLM β (v 0)‖
        ≤ ‖oneFormToCLM α (v 0) * oneFormToCLM β (v 1)‖ +
            ‖oneFormToCLM α (v 1) * oneFormToCLM β (v 0)‖ := norm_sub_le _ _
      _ ≤ (‖α‖ * ‖v 0‖) * (‖β‖ * ‖v 1‖) + (‖α‖ * ‖v 1‖) * (‖β‖ * ‖v 0‖) :=
          add_le_add (h1.trans h1') (h2.trans h2')
      _ = 2 * ‖α‖ * ‖β‖ * ∏ i : Fin 2, ‖v i‖ := by
          rw [Fin.prod_univ_two]
          ring

@[simp] theorem wedgeOneForm_apply {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (α β : E [⋀^Fin 1]→L[ℝ] 𝕜) (v : Fin 2 → E) :
    wedgeOneForm α β v = α ![v 0] * β ![v 1] - α ![v 1] * β ![v 0] := by
  simp [wedgeOneForm]

theorem wedgeOneForm_pair {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (α β : E [⋀^Fin 1]→L[ℝ] 𝕜) (u v : E) :
    wedgeOneForm α β ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  simp

/-- Leibniz product rule for the evaluation of a `1`-form `η` on a vector field `Y`:
`D_x(η(Y))(v) = D_x(η(·)(Y x))(v) + η(x)(D_x Y(x)(v))`. -/
theorem fderiv_evalOneForm_comp
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {Y : E → E} {x : E}
    (hη : DifferentiableAt ℝ η x) (hY : DifferentiableAt ℝ Y x) (v : E) :
    fderiv ℝ (fun y => η y ![Y y]) x v =
      fderiv ℝ (fun y => η y ![Y x]) x v + η x ![fderiv ℝ Y x v] := by
  have heq : (fun y => η y ![Y y]) = fun y => (oneFormToCLM (η y)) (Y y) := by
    funext y; simp
  have h1 : DifferentiableAt ℝ (fun y => oneFormToCLM (η y)) x :=
    clm_differentiableAt_fun_comp (oneFormToCLM (E := E) (F := F)) hη
  rw [heq, fderiv_clm_apply h1 hY]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, oneFormToCLM_apply]
  have heq2 : (fun y => η y ![Y x]) = fun y => evalOneFormCLM (Y x) (η y) := by
    funext y; simp
  have h2 : fderiv ℝ (fun y => oneFormToCLM (η y)) x v (Y x) =
      fderiv ℝ (fun y => η y ![Y x]) x v := by
    rw [heq2, clm_comp_fderiv (evalOneFormCLM (Y x)) hη,
      clm_comp_fderiv (oneFormToCLM (E := E) (F := F)) hη]
    rfl
  rw [h2, add_comm]

/-- Evaluation of `extDeriv η x` on a pair `![u, v]`:
`dη(x)(u, v) = D_x(η(·)(v))(u) - D_x(η(·)(u))(v)`. -/
theorem extDeriv_oneForm_pair
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {x : E}
    (hη : DifferentiableAt ℝ η x) (u v : E) :
    extDeriv η x ![u, v] =
      fderiv ℝ (fun y => η y ![v]) x u - fderiv ℝ (fun y => η y ![u]) x v := by
  rw [extDeriv_apply hη ![u, v], Fin.sum_univ_two]
  simp [removeNth_one_pair, sub_eq_add_neg]

/-- **Pointwise Cartan formula for real `1`-forms and real vector fields**:
if `η`, `X`, `Y` are differentiable at `x`, then
`dη(X, Y)(x) = X(η(Y))(x) - Y(η(X))(x) - η([X, Y])(x)`. -/
theorem real_cartan_at
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {X Y : E → E} {x : E}
    (hη : DifferentiableAt ℝ η x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    extDeriv η x ![X x, Y x] =
      fderiv ℝ (fun y => η y ![Y y]) x (X x) -
      fderiv ℝ (fun y => η y ![X y]) x (Y x) -
      η x ![VectorField.lieBracket ℝ X Y x] := by
  rw [extDeriv_oneForm_pair hη (X x) (Y x),
    fderiv_evalOneForm_comp hη hY (X x), fderiv_evalOneForm_comp hη hX (Y x)]
  have hbr : η x ![VectorField.lieBracket ℝ X Y x] =
      η x ![fderiv ℝ Y x (X x)] - η x ![fderiv ℝ X x (Y x)] := by
    have heq : η x ![VectorField.lieBracket ℝ X Y x] =
        oneFormToCLM (η x) (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
      simp [VectorField.lieBracket]
    rw [heq, map_sub, oneFormToCLM_apply, oneFormToCLM_apply]
  rw [hbr]
  abel

/-- **Open-set Cartan formula for `C^r` (`1 ≤ r`) real `1`-forms and real vector fields**. -/
theorem real_cartan_on {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiffOn ℝ r η U)
    {X Y : E → E} (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ∀ x ∈ U,
      extDeriv η x ![X x, Y x] =
        fderiv ℝ (fun y => η y ![Y y]) x (X x) -
        fderiv ℝ (fun y => η y ![X y]) x (Y x) -
        η x ![VectorField.lieBracket ℝ X Y x] := by
  intro x hx
  exact real_cartan_at
    (((hη.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    (((hX.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    (((hY.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)

/-- Global Cartan formula for real `1`-forms and real vector fields on `E`. -/
theorem real_cartan_global {r : ℕ∞ω} (hr : 1 ≤ r)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiff ℝ r η)
    {X Y : E → E} (hX : ContDiff ℝ r X) (hY : ContDiff ℝ r Y) (x : E) :
    extDeriv η x ![X x, Y x] =
      fderiv ℝ (fun y => η y ![Y y]) x (X x) -
      fderiv ℝ (fun y => η y ![X y]) x (Y x) -
      η x ![VectorField.lieBracket ℝ X Y x] :=
  real_cartan_on hr isOpen_univ hη.contDiffOn hX.contDiffOn hY.contDiffOn x (Set.mem_univ x)

/-- Pointwise Cartan formula for a `1`-form presented as a continuous linear map field
`α : E → (E →L[ℝ] F)`. -/
theorem real_cartan_ofCLM_at
    {α : E → (E →L[ℝ] F)} {X Y : E → E} {x : E}
    (hα : DifferentiableAt ℝ α x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α y)) x
        ![X x, Y x] =
      fderiv ℝ (fun y => α y (Y y)) x (X x) -
      fderiv ℝ (fun y => α y (X y)) x (Y x) -
      α x (VectorField.lieBracket ℝ X Y x) := by
  let L : (E →L[ℝ] F) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv
  have hη : DifferentiableAt ℝ
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (α y)) x :=
    (L.hasFDerivAt.comp x hα.hasFDerivAt).differentiableAt
  simpa [ofSubsingleton_apply_fin1] using real_cartan_at hη hX hY

/-! ### Schwarz symmetry & Leibniz consequences -/

/-- **Lie bracket derivation identity** `[X, Y](g)(x) = X(Y(g))(x) - Y(X(g))(x)` for `C^2` maps
`g : E → F`, proved directly from Leibniz (`fderiv_clm_apply`) and Schwarz's mixed second
derivative symmetry (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem lieBracket_apply_eq_sub
    {X Y : E → E} {g : E → F} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ g x (VectorField.lieBracket ℝ X Y x) =
      fderiv ℝ (fun y => fderiv ℝ g y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ g y (X y)) x (Y x) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ g) x (X x) (Y x) = fderiv ℝ (fderiv ℝ g) x (Y x) (X x) :=
    (hg.isSymmSndFDerivAt (by simp)).eq (X x) (Y x)
  have h1 : fderiv ℝ (fun y => fderiv ℝ g y (Y y)) x (X x) =
      fderiv ℝ g x (fderiv ℝ Y x (X x)) + fderiv ℝ (fderiv ℝ g) x (X x) (Y x) := by
    rw [fderiv_clm_apply hdf hY]
    rfl
  have h2 : fderiv ℝ (fun y => fderiv ℝ g y (X y)) x (Y x) =
      fderiv ℝ g x (fderiv ℝ X x (Y x)) + fderiv ℝ (fderiv ℝ g) x (Y x) (X x) := by
    rw [fderiv_clm_apply hdf hX]
    rfl
  rw [h1, h2, hsymm, VectorField.lieBracket, map_sub]
  abel

/-- **Leibniz + Schwarz identity** `d(f • dg) = df ∧ dg` for `f ∈ C^1`, `g ∈ C^2` valued in a
normed `ℝ`-algebra field `𝕜` (such as `ℝ` or `ℂ`). -/
theorem extDeriv_smul_extDeriv_constOfIsEmpty
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : E → 𝕜} {x : E} (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 2 g x) :
    extDeriv (fun y => f y •
        extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) y) x =
      wedgeOneForm
        (extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z)) x)
        (extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) x) := by
  ext v
  let u : E := v 0
  let w : E := v 1
  have hv : v = ![u, w] := by
    ext i; fin_cases i <;> rfl
  let dg : E → (E [⋀^Fin 1]→L[ℝ] 𝕜) := fun y =>
    extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) y
  have hdg_eq : ∀ y, dg y = ContinuousAlternatingMap.ofSubsingleton ℝ E 𝕜 (0 : Fin 1)
      (fderiv ℝ g y) := fun y => extDeriv_constOfIsEmpty g y
  have hdfg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let L : (E →L[ℝ] 𝕜) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] 𝕜) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝕜)
      (0 : Fin 1)).toContinuousLinearEquiv
  have hdg_diff : DifferentiableAt ℝ dg x := by
    have heq : dg = fun y => L (fderiv ℝ g y) := funext hdg_eq
    rw [heq]
    exact (L.hasFDerivAt.comp x hdfg.hasFDerivAt).differentiableAt
  have hprod_diff : DifferentiableAt ℝ (fun y => f y • dg y) x := hf.smul hdg_diff
  have hleib : ∀ a b : E,
      fderiv ℝ (fun y => (f y • dg y) ![b]) x a =
        fderiv ℝ f x a * fderiv ℝ g x b + f x * fderiv ℝ (fderiv ℝ g) x a b := by
    intro a b
    have hev : (fun y => (f y • dg y) ![b]) = fun y => f y * fderiv ℝ g y b := by
      funext y
      simp [hdg_eq y]
    have hgb : DifferentiableAt ℝ (fun y => fderiv ℝ g y b) x :=
      hdfg.clm_apply (differentiableAt_const b)
    have hmul : fderiv ℝ (fun y => f y * fderiv ℝ g y b) x a =
        fderiv ℝ f x a * fderiv ℝ g x b + f x * fderiv ℝ (fun y => fderiv ℝ g y b) x a := by
      rw [fderiv_fun_mul hf hgb]
      simp [mul_comm, add_comm]
    have hgb2 : fderiv ℝ (fun y => fderiv ℝ g y b) x a = fderiv ℝ (fderiv ℝ g) x a b := by
      change fderiv ℝ (fun y => ContinuousLinearMap.apply ℝ 𝕜 b (fderiv ℝ g y)) x a = _
      rw [clm_comp_fderiv (ContinuousLinearMap.apply ℝ 𝕜 b) hdfg]
      rfl
    rw [hev, hmul, hgb2]
  have hsymm : fderiv ℝ (fderiv ℝ g) x u w = fderiv ℝ (fderiv ℝ g) x w u :=
    (hg.isSymmSndFDerivAt (by simp)).eq u w
  rw [hv, extDeriv_oneForm_pair hprod_diff u w, hleib u w, hleib w u, hsymm,
    wedgeOneForm_pair]
  simp only [extDeriv_constOfIsEmpty, ofSubsingleton_apply_fin1, Matrix.cons_val_zero]
  ring

/-- For an exact `1`-form `η = df` (`f ∈ C^2`), `extDeriv (df) = 0` by Schwarz symmetry. -/
theorem extDeriv_extDeriv_constOfIsEmpty_eq_zero
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (fun y => extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z)) y) x =
      0 := by
  ext v
  let u : E := v 0
  let w : E := v 1
  have hv : v = ![u, w] := by
    ext i; fin_cases i <;> rfl
  let df : E → (E [⋀^Fin 1]→L[ℝ] F) := fun y =>
    extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z)) y
  have hdf_eq : ∀ y, df y = ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
      (fderiv ℝ f y) := fun y => extDeriv_constOfIsEmpty f y
  have hff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let L : (E →L[ℝ] F) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv
  have hdf_diff : DifferentiableAt ℝ df x := by
    have heq : df = fun y => L (fderiv ℝ f y) := funext hdf_eq
    rw [heq]
    exact (L.hasFDerivAt.comp x hff.hasFDerivAt).differentiableAt
  have hpart : ∀ a b : E,
      fderiv ℝ (fun y => df y ![b]) x a = fderiv ℝ (fderiv ℝ f) x a b := by
    intro a b
    have hev : (fun y => df y ![b]) =
        fun y => (ContinuousLinearMap.apply ℝ F b) (fderiv ℝ f y) := by
      funext y
      simp [hdf_eq y]
    rw [hev, clm_comp_fderiv (ContinuousLinearMap.apply ℝ F b) hff]
    rfl
  rw [hv, extDeriv_oneForm_pair hdf_diff u w, hpart u w, hpart w u,
    (hf.isSymmSndFDerivAt (by simp)).eq u w, sub_self]
  rfl

/-! ### Coordinate Cartan formula on `ℝ^m = EuclideanSpace ℝ (Fin m)` -/

section EuclideanCoord

private theorem euclidean_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ j : Fin m, v j • EuclideanSpace.single j (1 : ℝ) := by
  apply (WithLp.equiv 2 (Fin m → ℝ)).injective
  funext i
  let pi : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpi : ∀ w : EuclideanSpace ℝ (Fin m), pi w = w.ofLp i := fun _ => rfl
  change pi v = pi (∑ j : Fin m, v j • EuclideanSpace.single j (1 : ℝ))
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, hpi]
  simp [PiLp.single_apply]

/-- Coordinate formula for `extDeriv η x ![u, v]` on `ℝ^m = EuclideanSpace ℝ (Fin m)`:
`dη(x)(u, v) = ∑ j, ∑ k, (u j * v k) • (∂_j η_k(x) - ∂_k η_j(x))`. -/
theorem euclidean_extDeriv_oneForm_coord {m : ℕ}
    {η : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] F)}
    {x : EuclideanSpace ℝ (Fin m)} (hη : DifferentiableAt ℝ η x)
    (u v : EuclideanSpace ℝ (Fin m)) :
    extDeriv η x ![u, v] =
      ∑ j : Fin m, ∑ k : Fin m, (u j * v k) •
        (fderiv ℝ (fun y => η y ![EuclideanSpace.single k (1 : ℝ)]) x
            (EuclideanSpace.single j (1 : ℝ)) -
          fderiv ℝ (fun y => η y ![EuclideanSpace.single j (1 : ℝ)]) x
            (EuclideanSpace.single k (1 : ℝ))) := by
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun j => EuclideanSpace.single j (1 : ℝ)
  have hu : u = ∑ j : Fin m, u j • e j := euclidean_eq_sum_single u
  have hv : v = ∑ k : Fin m, v k • e k := euclidean_eq_sum_single v
  have hd_bilin : extDeriv η x ![u, v] =
      ∑ j : Fin m, ∑ k : Fin m, (u j * v k) • extDeriv η x ![e j, e k] := by
    have hexp_left : ∀ (c : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin m)),
        extDeriv η x ![∑ j : Fin m, c j • e j, w] =
          ∑ j : Fin m, c j • extDeriv η x ![e j, w] := by
      intro c w
      let L1 : EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
        LinearMap.toContinuousLinearMap
          { toFun := fun a => extDeriv η x ![a, w]
            map_add' := fun a₁ a₂ => by
              have h := (extDeriv η x).map_update_add ![a₁, w] 0 a₁ a₂
              have ha : Function.update ![a₁, w] 0 (a₁ + a₂) = ![a₁ + a₂, w] := by
                ext i; fin_cases i <;> rfl
              have ha1 : Function.update ![a₁, w] 0 a₁ = ![a₁, w] := by
                ext i; fin_cases i <;> rfl
              have ha2 : Function.update ![a₁, w] 0 a₂ = ![a₂, w] := by
                ext i; fin_cases i <;> rfl
              simpa [ha, ha1, ha2] using h
            map_smul' := fun r a => by
              have h := (extDeriv η x).map_update_smul ![a, w] 0 r a
              have ha : Function.update ![a, w] 0 (r • a) = ![r • a, w] := by
                ext i; fin_cases i <;> rfl
              have ha1 : Function.update ![a, w] 0 a = ![a, w] := by
                ext i; fin_cases i <;> rfl
              simpa [ha, ha1] using h }
      change L1 (∑ j : Fin m, c j • e j) = ∑ j : Fin m, c j • L1 (e j)
      simp [map_sum, map_smul]
    have hexp_right : ∀ (a : EuclideanSpace ℝ (Fin m)) (c : Fin m → ℝ),
        extDeriv η x ![a, ∑ k : Fin m, c k • e k] =
          ∑ k : Fin m, c k • extDeriv η x ![a, e k] := by
      intro a c
      let L2 : EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
        LinearMap.toContinuousLinearMap
          { toFun := fun b => extDeriv η x ![a, b]
            map_add' := fun b₁ b₂ => by
              have h := (extDeriv η x).map_update_add ![a, b₁] 1 b₁ b₂
              have hb : Function.update ![a, b₁] 1 (b₁ + b₂) = ![a, b₁ + b₂] := by
                ext i; fin_cases i <;> rfl
              have hb1 : Function.update ![a, b₁] 1 b₁ = ![a, b₁] := by
                ext i; fin_cases i <;> rfl
              have hb2 : Function.update ![a, b₁] 1 b₂ = ![a, b₂] := by
                ext i; fin_cases i <;> rfl
              simpa [hb, hb1, hb2] using h
            map_smul' := fun r b => by
              have h := (extDeriv η x).map_update_smul ![a, b] 1 r b
              have hb : Function.update ![a, b] 1 (r • b) = ![a, r • b] := by
                ext i; fin_cases i <;> rfl
              have hb1 : Function.update ![a, b] 1 b = ![a, b] := by
                ext i; fin_cases i <;> rfl
              simpa [hb, hb1] using h }
      change L2 (∑ k : Fin m, c k • e k) = ∑ k : Fin m, c k • L2 (e k)
      simp [map_sum, map_smul]
    conv_lhs => rw [hu, hv]
    rw [hexp_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexp_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
  rw [hd_bilin]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [extDeriv_oneForm_pair hη (e j) (e k)]

end EuclideanCoord

end RealCartan

/-! ## 2. Complex `1`-forms and complex vector fields on real normed spaces -/

section ComplexCartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complexified evaluation of a `1`-form `η : E [⋀^Fin 1]→L[ℝ] F` on `u = (u₁, u₂) ∈ E × E`
(representing `u₁ ⊗ 1 + u₂ ⊗ i`). -/
noncomputable def complexEval1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (η : E [⋀^Fin 1]→L[ℝ] F) (u : E × E) : F :=
  η ![u.1] + Complex.I • η ![u.2]

/-- Complexified evaluation of a `2`-form `η : E [⋀^Fin 2]→L[ℝ] F` on `u, v ∈ E × E`. -/
noncomputable def complexEval2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (η : E [⋀^Fin 2]→L[ℝ] F) (u v : E × E) : F :=
  η ![u.1, v.1] + Complex.I • η ![u.1, v.2] + Complex.I • η ![u.2, v.1] - η ![u.2, v.2]

theorem complexEval2_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] F) (u v : E × E) :
    complexEval2 (η₁ + η₂) u v = complexEval2 η₁ u v + complexEval2 η₂ u v := by
  simp only [complexEval2, ContinuousAlternatingMap.add_apply, smul_add]
  abel

theorem complexEval2_sum {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) (G : ι → E [⋀^Fin 2]→L[ℝ] F) (u v : E × E) :
    complexEval2 (∑ i ∈ s, G i) u v = ∑ i ∈ s, complexEval2 (G i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexEval2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, complexEval2_add, ih]

theorem complexEval2_smul_complex (c : ℂ) (η : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E × E) :
    complexEval2 (c • η) u v = c * complexEval2 η u v := by
  simp only [complexEval2, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Action of a complex vector field `X : E → E × E` (`X₁ + i X₂`) on a function `g : E → F`. -/
noncomputable def complexApply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (X : E → E × E) (g : E → F) (x : E) : F :=
  fderiv ℝ g x (X x).1 + Complex.I • fderiv ℝ g x (X x).2

/-- Complexified Lie bracket of two complex vector fields `X, Y : E → E × E`:
`[X₁ + i X₂, Y₁ + i Y₂] = ([X₁, Y₁] - [X₂, Y₂]) + i ([X₁, Y₂] + [X₂, Y₁])`. -/
noncomputable def complexLieBracket (X Y : E → E × E) (x : E) : E × E :=
  (VectorField.lieBracket ℝ (fun y => (X y).1) (fun y => (Y y).1) x -
      VectorField.lieBracket ℝ (fun y => (X y).2) (fun y => (Y y).2) x,
    VectorField.lieBracket ℝ (fun y => (X y).1) (fun y => (Y y).2) x +
      VectorField.lieBracket ℝ (fun y => (X y).2) (fun y => (Y y).1) x)

theorem complexEval2_wedgeOneForm (α β : E [⋀^Fin 1]→L[ℝ] ℂ) (u v : E × E) :
    complexEval2 (wedgeOneForm α β) u v =
      complexEval1 α u * complexEval1 β v - complexEval1 α v * complexEval1 β u := by
  simp only [complexEval2, complexEval1, wedgeOneForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem complexEval1_smul_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (η : E [⋀^Fin 1]→L[ℝ] F) (u : E × E) :
    complexEval1 η (-u.2, u.1) = Complex.I • complexEval1 η u := by
  have hneg : η ![-u.2] = -η ![u.2] := by
    have h := (oneFormToCLM η).map_neg u.2
    simpa [oneFormToCLM_apply] using h
  simp only [complexEval1, hneg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Complexified Lie bracket acts as the commutator `[X, Y](g) = X(Y(g)) - Y(X(g))` on `C^2`
functions `g : E → F`, proved via Schwarz symmetry and Leibniz. -/
theorem complexLieBracket_apply_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X Y : E → E × E} {g : E → F} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hg : ContDiffAt ℝ 2 g x) :
    complexApply (complexLieBracket X Y) g x =
      complexApply X (complexApply Y g) x - complexApply Y (complexApply X g) x := by
  have hX1 : DifferentiableAt ℝ (fun y => (X y).1) x := differentiableAt_fst.comp x hX
  have hX2 : DifferentiableAt ℝ (fun y => (X y).2) x := differentiableAt_snd.comp x hX
  have hY1 : DifferentiableAt ℝ (fun y => (Y y).1) x := differentiableAt_fst.comp x hY
  have hY2 : DifferentiableAt ℝ (fun y => (Y y).2) x := differentiableAt_snd.comp x hY
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdg1 : ∀ Z : E → E, DifferentiableAt ℝ Z x →
      DifferentiableAt ℝ (fun y => fderiv ℝ g y (Z y)) x :=
    fun Z hZ => hdf.clm_apply hZ
  let LI : F →L[ℝ] F :=
    { toFun := fun z => Complex.I • z
      map_add' := fun z₁ z₂ => smul_add _ _ _
      map_smul' := fun r z => by
        simp only [RingHom.id_apply, smul_comm Complex.I r z]
      cont := by fun_prop }
  have hI_lin : ∀ h : E → F, DifferentiableAt ℝ h x →
      ∀ v : E, fderiv ℝ (fun y => LI (h y)) x v = Complex.I • fderiv ℝ h x v := by
    intro h hh v
    rw [clm_comp_fderiv LI hh]
    rfl
  have hexp : ∀ (A B : E → E × E),
      DifferentiableAt ℝ A x → DifferentiableAt ℝ B x →
      complexApply A (complexApply B g) x =
        (fderiv ℝ (fun y => fderiv ℝ g y (B y).1) x (A x).1 -
          fderiv ℝ (fun y => fderiv ℝ g y (B y).2) x (A x).2) +
        Complex.I • (fderiv ℝ (fun y => fderiv ℝ g y (B y).1) x (A x).2 +
          fderiv ℝ (fun y => fderiv ℝ g y (B y).2) x (A x).1) := by
    intro A B _ hB
    have hB1 : DifferentiableAt ℝ (fun y => (B y).1) x := differentiableAt_fst.comp x hB
    have hB2 : DifferentiableAt ℝ (fun y => (B y).2) x := differentiableAt_snd.comp x hB
    have hdB1 := hdg1 _ hB1
    have hdB2 := hdg1 _ hB2
    have hadd1 := fderiv_fun_add hdB1 (clm_differentiableAt_fun_comp LI hdB2)
    have hadd1_app : ∀ v : E, fderiv ℝ (complexApply B g) x v =
        fderiv ℝ (fun y => fderiv ℝ g y (B y).1) x v +
          Complex.I • fderiv ℝ (fun y => fderiv ℝ g y (B y).2) x v := by
      intro v
      change fderiv ℝ (fun y => fderiv ℝ g y (B y).1 + LI (fderiv ℝ g y (B y).2)) x v = _
      rw [hadd1, add_apply, hI_lin _ hdB2 v]
    simp only [complexApply, hadd1_app, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [hexp X Y hX hY, hexp Y X hY hX]
  have h11 := lieBracket_apply_eq_sub hX1 hY1 hg
  have h22 := lieBracket_apply_eq_sub hX2 hY2 hg
  have h12 := lieBracket_apply_eq_sub hX1 hY2 hg
  have h21 := lieBracket_apply_eq_sub hX2 hY1 hg
  simp only [complexApply, complexLieBracket, map_sub, map_add]
  rw [h11, h22, h12, h21, smul_add]
  module

/-- **Pointwise Cartan formula for complex `1`-forms and complex vector fields** on a real normed
space `E` (with values in any complex normed space `F`, in particular `F = ℂ`). -/
theorem complex_cartan_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} {X Y : E → E × E} {x : E}
    (hη : DifferentiableAt ℝ η x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) := by
  have hX1 : DifferentiableAt ℝ (fun y => (X y).1) x := differentiableAt_fst.comp x hX
  have hX2 : DifferentiableAt ℝ (fun y => (X y).2) x := differentiableAt_snd.comp x hX
  have hY1 : DifferentiableAt ℝ (fun y => (Y y).1) x := differentiableAt_fst.comp x hY
  have hY2 : DifferentiableAt ℝ (fun y => (Y y).2) x := differentiableAt_snd.comp x hY
  have h11 := real_cartan_at hη hX1 hY1
  have h12 := real_cartan_at hη hX1 hY2
  have h21 := real_cartan_at hη hX2 hY1
  have h22 := real_cartan_at hη hX2 hY2
  have hCLM : DifferentiableAt ℝ (fun y => oneFormToCLM (η y)) x :=
    clm_differentiableAt_fun_comp (oneFormToCLM (E := E) (F := F)) hη
  have hev_diff : ∀ (Z : E → E), DifferentiableAt ℝ Z x →
      DifferentiableAt ℝ (fun y => η y ![Z y]) x := fun Z hZ => by
    have heq : (fun y => η y ![Z y]) = fun y => (oneFormToCLM (η y)) (Z y) := by
      funext y; simp
    rw [heq]
    exact hCLM.clm_apply hZ
  let LI : F →L[ℝ] F :=
    { toFun := fun z => Complex.I • z
      map_add' := fun z₁ z₂ => smul_add _ _ _
      map_smul' := fun r z => by
        simp only [RingHom.id_apply, smul_comm Complex.I r z]
      cont := by fun_prop }
  have hI_lin : ∀ h : E → F, DifferentiableAt ℝ h x →
      ∀ v : E, fderiv ℝ (fun y => LI (h y)) x v = Complex.I • fderiv ℝ h x v := by
    intro h hh v
    rw [clm_comp_fderiv LI hh]
    rfl
  have happ_eval : ∀ (A B : E → E × E),
      DifferentiableAt ℝ A x → DifferentiableAt ℝ B x →
      complexApply A (fun y => complexEval1 (η y) (B y)) x =
        (fderiv ℝ (fun y => η y ![(B y).1]) x (A x).1 -
          fderiv ℝ (fun y => η y ![(B y).2]) x (A x).2) +
        Complex.I • (fderiv ℝ (fun y => η y ![(B y).1]) x (A x).2 +
          fderiv ℝ (fun y => η y ![(B y).2]) x (A x).1) := by
    intro A B _ hB
    have hB1 : DifferentiableAt ℝ (fun y => (B y).1) x := differentiableAt_fst.comp x hB
    have hB2 : DifferentiableAt ℝ (fun y => (B y).2) x := differentiableAt_snd.comp x hB
    have hdB1 := hev_diff _ hB1
    have hdB2 := hev_diff _ hB2
    have hadd_app : ∀ v : E, fderiv ℝ (fun y => complexEval1 (η y) (B y)) x v =
        fderiv ℝ (fun y => η y ![(B y).1]) x v +
          Complex.I • fderiv ℝ (fun y => η y ![(B y).2]) x v := by
      intro v
      change fderiv ℝ (fun y => η y ![(B y).1] + LI (η y ![(B y).2])) x v = _
      rw [fderiv_fun_add hdB1 (clm_differentiableAt_fun_comp LI hdB2), add_apply, hI_lin _ hdB2 v]
    simp only [complexApply, hadd_app, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  have hbr_eval :
      complexEval1 (η x) (complexLieBracket X Y x) =
        (η x ![VectorField.lieBracket ℝ (fun y => (X y).1) (fun y => (Y y).1) x] -
          η x ![VectorField.lieBracket ℝ (fun y => (X y).2) (fun y => (Y y).2) x]) +
        Complex.I • (η x ![VectorField.lieBracket ℝ (fun y => (X y).1) (fun y => (Y y).2) x] +
          η x ![VectorField.lieBracket ℝ (fun y => (X y).2) (fun y => (Y y).1) x]) := by
    have hmap : ∀ a b : E, η x ![a - b] = η x ![a] - η x ![b] := fun a b => by
      simp only [← oneFormToCLM_apply, map_sub]
    have hmap2 : ∀ a b : E, η x ![a + b] = η x ![a] + η x ![b] := fun a b => by
      simp only [← oneFormToCLM_apply, map_add]
    simp only [complexEval1, complexLieBracket, hmap, hmap2]
  rw [happ_eval X Y hX hY, happ_eval Y X hY hX, hbr_eval]
  simp only [complexEval2, h11, h12, h21, h22, smul_add, smul_sub]
  module

/-- **Open-set Cartan formula for `C^r` (`1 ≤ r`) complex `1`-forms and complex vector fields**
on a real normed space `E`. -/
theorem complex_cartan_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiffOn ℝ r η U)
    {X Y : E → E × E} (hX : ContDiffOn ℝ r X U) (hY : ContDiffOn ℝ r Y U) :
    ∀ x ∈ U,
      complexEval2 (extDeriv η x) (X x) (Y x) =
        complexApply X (fun y => complexEval1 (η y) (Y y)) x -
        complexApply Y (fun y => complexEval1 (η y) (X y)) x -
        complexEval1 (η x) (complexLieBracket X Y x) := by
  intro x hx
  exact complex_cartan_at
    (((hη.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    (((hX.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    (((hY.of_le hr).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)

/-- Global Cartan formula for complex `1`-forms and complex vector fields on `E`. -/
theorem complex_cartan_global {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℕ∞ω} (hr : 1 ≤ r)
    {η : E → (E [⋀^Fin 1]→L[ℝ] F)} (hη : ContDiff ℝ r η)
    {X Y : E → E × E} (hX : ContDiff ℝ r X) (hY : ContDiff ℝ r Y) (x : E) :
    complexEval2 (extDeriv η x) (X x) (Y x) =
      complexApply X (fun y => complexEval1 (η y) (Y y)) x -
      complexApply Y (fun y => complexEval1 (η y) (X y)) x -
      complexEval1 (η x) (complexLieBracket X Y x) :=
  complex_cartan_on hr isOpen_univ hη.contDiffOn hX.contDiffOn hY.contDiffOn x (Set.mem_univ x)

/-- Build a complex vector field on `ℝ^m = EuclideanSpace ℝ (Fin m)` from complex coordinate
coefficients `c : ℝ^m → Fin m → ℂ` (`∑ j, c_j ∂/∂x_j`). -/
noncomputable def rmComplexVecOfCoeff {m : ℕ} (c : EuclideanSpace ℝ (Fin m) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  (WithLp.toLp 2 (fun j => (c x j).re), WithLp.toLp 2 (fun j => (c x j).im))

@[simp] theorem complexApply_rmComplexVecOfCoeff {m : ℕ}
    (c : EuclideanSpace ℝ (Fin m) → Fin m → ℂ) (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    complexApply (rmComplexVecOfCoeff c) g x =
      ∑ j : Fin m, c x j * fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) := by
  have hfst : (rmComplexVecOfCoeff c x).1 =
      ∑ j : Fin m, (c x j).re • EuclideanSpace.single j (1 : ℝ) :=
    euclidean_eq_sum_single (rmComplexVecOfCoeff c x).1
  have hsnd : (rmComplexVecOfCoeff c x).2 =
      ∑ j : Fin m, (c x j).im • EuclideanSpace.single j (1 : ℝ) :=
    euclidean_eq_sum_single (rmComplexVecOfCoeff c x).2
  simp only [complexApply, smul_eq_mul]
  rw [hfst, hsnd, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [(fderiv ℝ g x).map_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (c x j)]
  ring

@[simp] theorem complexEval1_rmComplexVecOfCoeff {m : ℕ}
    (η : EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)
    (c : EuclideanSpace ℝ (Fin m) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    complexEval1 η (rmComplexVecOfCoeff c x) =
      ∑ j : Fin m, c x j * η ![EuclideanSpace.single j (1 : ℝ)] := by
  have hfst := euclidean_eq_sum_single (rmComplexVecOfCoeff c x).1
  have hsnd := euclidean_eq_sum_single (rmComplexVecOfCoeff c x).2
  have h1 : η ![(rmComplexVecOfCoeff c x).1] =
      ∑ j : Fin m, (c x j).re • η ![EuclideanSpace.single j (1 : ℝ)] := by
    rw [← oneFormToCLM_apply, hfst, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, oneFormToCLM_apply]
    rfl
  have h2 : η ![(rmComplexVecOfCoeff c x).2] =
      ∑ j : Fin m, (c x j).im • η ![EuclideanSpace.single j (1 : ℝ)] := by
    rw [← oneFormToCLM_apply, hsnd, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, oneFormToCLM_apply]
    rfl
  simp only [complexEval1, h1, h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (c x j)]
  ring

theorem rmComplexVecOfCoeff_contDiffOn {m : ℕ} {r : ℕ∞ω}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {c : EuclideanSpace ℝ (Fin m) → Fin m → ℂ}
    (hc : ∀ j : Fin m, ContDiffOn ℝ r (fun x => c x j) U) :
    ContDiffOn ℝ r (rmComplexVecOfCoeff c) U := by
  have h1 : ContDiffOn ℝ r
      (fun x => (WithLp.toLp 2 (fun j => (c x j).re) : EuclideanSpace ℝ (Fin m))) U := by
    rw [contDiffOn_piLp (𝕜 := ℝ) 2]
    intro j
    exact Complex.reCLM.contDiff.comp_contDiffOn (hc j)
  have h2 : ContDiffOn ℝ r
      (fun x => (WithLp.toLp 2 (fun j => (c x j).im) : EuclideanSpace ℝ (Fin m))) U := by
    rw [contDiffOn_piLp (𝕜 := ℝ) 2]
    intro j
    exact Complex.imCLM.contDiff.comp_contDiffOn (hc j)
  exact h1.prodMk h2

end ComplexCartan

/-! ## 3. `ℂ^n` (`Cn n`), `CVField n`, `∂f`, `∂∂̄f`, and commutator bridge -/

section CVFieldCartan

variable {n : ℕ}

/-- Embed a complex vector field `Z : CVField n` into the complexified tangent bundle
`Cn n → Cn n × Cn n` (`u ⊗ 1 + w ⊗ i`) via `∂/∂z_j = ½ (e_j ⊗ 1 - (i e_j) ⊗ i)` and
`∂/∂z̄_j = ½ (e_j ⊗ 1 + (i e_j) ⊗ i)`. -/
noncomputable def cvfieldToComplexVec (Z : CVField n) (z : Cn n) : Cn n × Cn n :=
  ((1 / 2 : ℝ) • (Z.hol z + Z.bar z),
   (1 / 2 : ℝ) • (-(Complex.I • Z.hol z) + Complex.I • Z.bar z))

@[simp] theorem cvfieldToComplexVec_fst_add_I_snd (Z : CVField n) (z : Cn n) :
    (cvfieldToComplexVec Z z).1 + Complex.I • (cvfieldToComplexVec Z z).2 = Z.hol z := by
  apply Cn.ext
  intro k
  simp only [cvfieldToComplexVec, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp] theorem cvfieldToComplexVec_fst_sub_I_snd (Z : CVField n) (z : Cn n) :
    (cvfieldToComplexVec Z z).1 - Complex.I • (cvfieldToComplexVec Z z).2 = Z.bar z := by
  apply Cn.ext
  intro k
  simp only [cvfieldToComplexVec, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp] theorem cvfieldToComplexVec_conjugate (Z : CVField n) (z : Cn n) :
    cvfieldToComplexVec Z.conjugate z =
      ((cvfieldToComplexVec Z z).1, -(cvfieldToComplexVec Z z).2) := by
  simp only [cvfieldToComplexVec, CVField.conjugate]
  ext k
  · simp [add_comm]
  · simp [neg_add_rev, add_comm]

private theorem cn_pair_eq_of_add_sub {u₁ u₂ a b : Cn n}
    (h1 : u₁ + Complex.I • u₂ = a) (h2 : u₁ - Complex.I • u₂ = b) :
    (u₁, u₂) = ((1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (-(Complex.I • a) + Complex.I • b)) := by
  ext k
  · have hk1 := congrArg (fun v : Cn n => v k) h1
    have hk2 := congrArg (fun v : Cn n => v k) h2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.real_smul] at hk1 hk2 ⊢
    push_cast
    linear_combination (hk1 + hk2) / 2
  · have hk1 := congrArg (fun v : Cn n => v k) h1
    have hk2 := congrArg (fun v : Cn n => v k) h2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.real_smul] at hk1 hk2 ⊢
    push_cast
    have hI : Complex.I * (u₂ k) = (a k - b k) / 2 := by
      linear_combination (hk1 - hk2) / 2
    have hmul := congrArg (fun z : ℂ => -Complex.I * z) hI
    calc u₂ k = (-Complex.I * Complex.I) * u₂ k := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * (Complex.I * u₂ k) := by ring
      _ = -Complex.I * ((a k - b k) / 2) := hmul
      _ = (1 / 2 : ℂ) * (-(Complex.I * a k) + Complex.I * b k) := by ring

theorem cvfieldToComplexVec_contDiffOn {r : ℕ∞ω} {U : Set (Cn n)} {Z : CVField n}
    (hZ : ContDiffOn ℝ r Z.hol U ∧ ContDiffOn ℝ r Z.bar U) :
    ContDiffOn ℝ r (cvfieldToComplexVec Z) U := by
  let LI : Cn n →L[ℝ] Cn n :=
    { toFun := fun v => Complex.I • v
      map_add' := fun u v => smul_add _ _ _
      map_smul' := fun c v => smul_comm Complex.I c v
      cont := by fun_prop }
  have hfst : ContDiffOn ℝ r (fun z => (1 / 2 : ℝ) • (Z.hol z + Z.bar z)) U :=
    (hZ.1.add hZ.2).const_smul (1 / 2 : ℝ)
  have hsnd : ContDiffOn ℝ r (fun z => (1 / 2 : ℝ) • (-(LI (Z.hol z)) + LI (Z.bar z))) U :=
    ((LI.contDiff.comp_contDiffOn hZ.1).neg.add (LI.contDiff.comp_contDiffOn hZ.2)).const_smul
      (1 / 2 : ℝ)
  exact hfst.prodMk hsnd

theorem cvfieldToComplexVec_differentiableAt {Z : CVField n} {z : Cn n}
    (hhol : DifferentiableAt ℝ Z.hol z) (hbar : DifferentiableAt ℝ Z.bar z) :
    DifferentiableAt ℝ (cvfieldToComplexVec Z) z := by
  let LI : Cn n →L[ℝ] Cn n :=
    { toFun := fun v => Complex.I • v
      map_add' := fun u v => smul_add _ _ _
      map_smul' := fun c v => smul_comm Complex.I c v
      cont := by fun_prop }
  have hfst : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) • (Z.hol w + Z.bar w)) z :=
    (hhol.add hbar).const_smul (1 / 2 : ℝ)
  have hsnd : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) • (-(LI (Z.hol w)) + LI (Z.bar w))) z :=
    ((LI.differentiableAt.comp z hhol).neg.add (LI.differentiableAt.comp z hbar)).const_smul
      (1 / 2 : ℝ)
  exact hfst.prodMk hsnd

/-- `complexApply (cvfieldToComplexVec Z) g z = Z.apply g z` unconditionally (no smoothness
needed). -/
@[simp] theorem complexApply_cvfieldToComplexVec (Z : CVField n) (g : Cn n → ℂ) (z : Cn n) :
    complexApply (cvfieldToComplexVec Z) g z = Z.apply g z := by
  let D := fderiv ℝ g z
  have h1 : D (cvfieldToComplexVec Z z).1 =
      (1 / 2 : ℂ) * (D (Z.hol z) + D (Z.bar z)) := by
    simp only [cvfieldToComplexVec, D.map_smul, D.map_add, Complex.real_smul]
    push_cast; ring
  have h2 : D (cvfieldToComplexVec Z z).2 =
      (1 / 2 : ℂ) * (-D (Complex.I • Z.hol z) + D (Complex.I • Z.bar z)) := by
    simp only [cvfieldToComplexVec, D.map_smul, D.map_add, D.map_neg, Complex.real_smul]
    push_cast; ring
  simp only [complexApply, smul_eq_mul]
  change D (cvfieldToComplexVec Z z).1 + Complex.I * D (cvfieldToComplexVec Z z).2 = Z.apply g z
  rw [h1, h2]
  rw [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir]
  change _ = (1 / 2 : ℂ) * (D (Z.hol z) - Complex.I * D (Complex.I • Z.hol z)) +
    (1 / 2 : ℂ) * (D (Z.bar z) + Complex.I * D (Complex.I • Z.bar z))
  ring

/-- Complexified Lie bracket of `cvfieldToComplexVec X` and `cvfieldToComplexVec Y` equals
`cvfieldToComplexVec (X.bracket Y)` whenever `X` and `Y` are differentiable at `z`. -/
theorem complexLieBracket_cvfieldToComplexVec {X Y : CVField n} {z : Cn n}
    (hX_hol : DifferentiableAt ℝ X.hol z) (hX_bar : DifferentiableAt ℝ X.bar z)
    (hY_hol : DifferentiableAt ℝ Y.hol z) (hY_bar : DifferentiableAt ℝ Y.bar z) :
    complexLieBracket (cvfieldToComplexVec X) (cvfieldToComplexVec Y) z =
      cvfieldToComplexVec (X.bracket Y) z := by
  have hX_diff : DifferentiableAt ℝ (cvfieldToComplexVec X) z :=
    cvfieldToComplexVec_differentiableAt hX_hol hX_bar
  have hY_diff : DifferentiableAt ℝ (cvfieldToComplexVec Y) z :=
    cvfieldToComplexVec_differentiableAt hY_hol hY_bar
  have hX1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).1) z :=
    differentiableAt_fst.comp z hX_diff
  have hX2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).2) z :=
    differentiableAt_snd.comp z hX_diff
  have hY1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).1) z :=
    differentiableAt_fst.comp z hY_diff
  have hY2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).2) z :=
    differentiableAt_snd.comp z hY_diff
  let P := complexLieBracket (cvfieldToComplexVec X) (cvfieldToComplexVec Y) z
  let mI : ℂ →L[ℝ] ℂ :=
    { toFun := fun c => Complex.I * c
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Complex.real_smul]; ring
      cont := by fun_prop }
  have hproj : ∀ (k : Fin n) (A : Cn n → Cn n) (u : Cn n), DifferentiableAt ℝ A z →
      fderiv ℝ (fun w => (A w).ofLp k) z u = ((fderiv ℝ A z u).ofLp k) := by
    intro k A u hA
    let pk : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
    change fderiv ℝ (fun w => pk (A w)) z u = pk (fderiv ℝ A z u)
    rw [clm_comp_fderiv pk hA]
    rfl
  have hmI_diff : ∀ (h : Cn n → ℂ), DifferentiableAt ℝ h z →
      DifferentiableAt ℝ (fun w => Complex.I * h w) z :=
    fun h hh => (differentiableAt_const Complex.I).mul hh
  have hmI_fderiv : ∀ (h : Cn n → ℂ) (u : Cn n), DifferentiableAt ℝ h z →
      fderiv ℝ (fun w => Complex.I * h w) z u = Complex.I * fderiv ℝ h z u := by
    intro h u hh
    change fderiv ℝ (fun w => mI (h w)) z u = mI (fderiv ℝ h z u)
    rw [clm_comp_fderiv mI hh]
    rfl
  have hhol_eq : P.1 + Complex.I • P.2 = (X.bracket Y).hol z := by
    apply Cn.ext
    intro k
    have hcoeff : (X.bracket Y).hol z k =
        X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z := rfl
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoeff,
      ← complexApply_cvfieldToComplexVec X (Y.hol.coeff k) z,
      ← complexApply_cvfieldToComplexVec Y (X.hol.coeff k) z]
    have hYk : Y.hol.coeff k = fun w =>
        (cvfieldToComplexVec Y w).1.ofLp k + Complex.I * (cvfieldToComplexVec Y w).2.ofLp k := by
      funext w
      exact (congrArg (fun v : Cn n => v k) (cvfieldToComplexVec_fst_add_I_snd Y w)).symm
    have hXk : X.hol.coeff k = fun w =>
        (cvfieldToComplexVec X w).1.ofLp k + Complex.I * (cvfieldToComplexVec X w).2.ofLp k := by
      funext w
      exact (congrArg (fun v : Cn n => v k) (cvfieldToComplexVec_fst_add_I_snd X w)).symm
    have hdfY1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).1.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hY1
    have hdfY2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).2.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hY2
    have hdfX1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).1.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hX1
    have hdfX2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).2.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hX2
    simp only [complexApply, smul_eq_mul]
    rw [hYk, hXk, fderiv_fun_add hdfY1 (hmI_diff _ hdfY2),
      fderiv_fun_add hdfX1 (hmI_diff _ hdfX2)]
    simp only [add_apply]
    simp_rw [hmI_fderiv _ _ hdfY2, hmI_fderiv _ _ hdfX2,
      hproj k _ _ hY1, hproj k _ _ hY2, hproj k _ _ hX1, hproj k _ _ hX2]
    simp only [P, complexLieBracket, VectorField.lieBracket, PiLp.add_apply, PiLp.sub_apply]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hbar_eq : P.1 - Complex.I • P.2 = (X.bracket Y).bar z := by
    apply Cn.ext
    intro k
    have hcoeff : (X.bracket Y).bar z k =
        X.conjugate.apply (Y.bar.coeff k) z - Y.conjugate.apply (X.bar.coeff k) z := rfl
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcoeff,
      ← complexApply_cvfieldToComplexVec X.conjugate (Y.bar.coeff k) z,
      ← complexApply_cvfieldToComplexVec Y.conjugate (X.bar.coeff k) z]
    have hYk : Y.bar.coeff k = fun w =>
        (cvfieldToComplexVec Y w).1.ofLp k - Complex.I * (cvfieldToComplexVec Y w).2.ofLp k := by
      funext w
      exact (congrArg (fun v : Cn n => v k) (cvfieldToComplexVec_fst_sub_I_snd Y w)).symm
    have hXk : X.bar.coeff k = fun w =>
        (cvfieldToComplexVec X w).1.ofLp k - Complex.I * (cvfieldToComplexVec X w).2.ofLp k := by
      funext w
      exact (congrArg (fun v : Cn n => v k) (cvfieldToComplexVec_fst_sub_I_snd X w)).symm
    have hdfY1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).1.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hY1
    have hdfY2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec Y w).2.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hY2
    have hdfX1 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).1.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hX1
    have hdfX2 : DifferentiableAt ℝ (fun w => (cvfieldToComplexVec X w).2.ofLp k) z :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hX2
    simp only [complexApply, cvfieldToComplexVec_conjugate, smul_eq_mul]
    rw [hYk, hXk, fderiv_fun_sub hdfY1 (hmI_diff _ hdfY2),
      fderiv_fun_sub hdfX1 (hmI_diff _ hdfX2)]
    simp only [sub_apply]
    simp_rw [hmI_fderiv _ _ hdfY2, hmI_fderiv _ _ hdfX2,
      hproj k _ _ hY1, hproj k _ _ hY2, hproj k _ _ hX1, hproj k _ _ hX2]
    simp only [P, complexLieBracket, VectorField.lieBracket, map_neg,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact cn_pair_eq_of_add_sub hhol_eq hbar_eq

theorem complexEval1_eq_complexifyAlt (η : Cn n [⋀^Fin 1]→L[ℝ] ℂ) (u : Cn n × Cn n) :
    complexEval1 η u = complexifyAlt η ![u] := by
  simp only [complexEval1, complexifyAlt, smul_eq_mul]
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun s => s 0
      left_inv := fun _ => rfl
      right_inv := fun s => funext (Fin.forall_fin_one.mpr rfl) }
  rw [← e.sum_comp, Fintype.sum_bool]
  have hf : η (fun _ : Fin 1 => u.1) = η ![u.1] := by
    congr 1; ext i; fin_cases i; rfl
  have ht : η (fun _ : Fin 1 => u.2) = η ![u.2] := by
    congr 1; ext i; fin_cases i; rfl
  simp [e, hf, ht, add_comm]

theorem complexEval2_eq_complexifyAlt (η : Cn n [⋀^Fin 2]→L[ℝ] ℂ) (u v : Cn n × Cn n) :
    complexEval2 η u v = complexifyAlt η ![u, v] := by
  simp only [complexEval2, complexifyAlt, smul_eq_mul]
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun s => (s 0, s 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have he : ∀ p : Bool × Bool, e p = ![p.1, p.2] := fun _ => rfl
  simp_rw [he]
  simp only [Fin.prod_univ_two]
  have h00 : (fun a : Fin 2 => if (![false, false] : Fin 2 → Bool) a = true then (![u, v] a).2 else
      (![u, v] a).1) = ![u.1, v.1] := by
    ext i; fin_cases i <;> rfl
  have h01 : (fun a : Fin 2 => if (![false, true] : Fin 2 → Bool) a = true then (![u, v] a).2 else
      (![u, v] a).1) = ![u.1, v.2] := by
    ext i; fin_cases i <;> rfl
  have h10 : (fun a : Fin 2 => if (![true, false] : Fin 2 → Bool) a = true then (![u, v] a).2 else
      (![u, v] a).1) = ![u.2, v.1] := by
    ext i; fin_cases i <;> rfl
  have h11 : (fun a : Fin 2 => if (![true, true] : Fin 2 → Bool) a = true then (![u, v] a).2 else
      (![u, v] a).1) = ![u.2, v.2] := by
    ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Pointwise Cartan formula for `1`-forms evaluated on `CVField n`**:
`dη(X, Y)(z) = X(η(Y))(z) - Y(η(X))(z) - η([X, Y])(z)`. -/
theorem cvfield_cartan_at {η : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ)} {X Y : CVField n} {z : Cn n}
    (hη : DifferentiableAt ℝ η z)
    (hX_hol : DifferentiableAt ℝ X.hol z) (hX_bar : DifferentiableAt ℝ X.bar z)
    (hY_hol : DifferentiableAt ℝ Y.hol z) (hY_bar : DifferentiableAt ℝ Y.bar z) :
    complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
      X.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec Y w)) z -
      Y.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec X w)) z -
      complexEval1 (η z) (cvfieldToComplexVec (X.bracket Y) z) := by
  have hX := cvfieldToComplexVec_differentiableAt hX_hol hX_bar
  have hY := cvfieldToComplexVec_differentiableAt hY_hol hY_bar
  have hc := complex_cartan_at hη hX hY
  rw [complexApply_cvfieldToComplexVec, complexApply_cvfieldToComplexVec,
    complexLieBracket_cvfieldToComplexVec hX_hol hX_bar hY_hol hY_bar] at hc
  exact hc

/-- **Open-set Cartan formula for `C^r` (`1 ≤ r`) `1`-forms and `CVField n`**. -/
theorem cvfield_cartan_on {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set (Cn n)} (hU : IsOpen U)
    {η : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ)} (hη : ContDiffOn ℝ r η U)
    {X Y : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U) :
    ∀ z ∈ U,
      complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
        X.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec Y w)) z -
        Y.apply (fun w => complexEval1 (η w) (cvfieldToComplexVec X w)) z -
        complexEval1 (η z) (cvfieldToComplexVec (X.bracket Y) z) := by
  intro z hz
  exact cvfield_cartan_at
    (((hη.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hX.1.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hX.2.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hY.1.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hY.2.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)

private noncomputable def finEquivMultiIdx1 (n : ℕ) : Fin n ≃ MultiIdx n 1 :=
  Equiv.ofBijective multiIdxSingleton
    ⟨multiIdxSingleton_injective, fun J => (exists_multiIdxSingleton J).imp fun _ h => h.symm⟩

/-- Evaluation of `formFiberToAlt 1 0 (dHolCoord (scalarForm f) z)` on `v` is `dAt f z v`. -/
theorem formFiberToAlt_dHol_scalarForm_apply (f : Cn n → ℂ) (z v : Cn n) :
    formFiberToAlt 1 0 (dHolCoord (scalarForm f) z) ![v] = dAt f z v := by
  change bidegreeInject (rfl : 1 + 0 = 1) (dHolCoord (scalarForm f) z) ![v] = dAt f z v
  rw [bidegreeInject_apply]
  rw [← (finEquivMultiIdx1 n).sum_comp]
  rw [dAt_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique]
  have heq_I : finEquivMultiIdx1 n j = multiIdxSingleton j := rfl
  rw [heq_I, dHolCoord_scalarForm_coeff]
  let : Unique (Fin (1 + 0)) := ⟨⟨(0 : Fin 1)⟩, fun x => Fin.ext (by omega)⟩
  have hw : wedge1Forms (Fin.append (dzAltForm ∘ (multiIdxSingleton j).toTuple)
      (dzbarAltForm ∘ (default : MultiIdx n 0).toTuple) ∘ Fin.cast (rfl : 1 + 0 = 1).symm) ![v] =
      v j := by
    rw [wedge1Forms_apply, Matrix.det_unique]
    change (Fin.append (dzAltForm ∘ (multiIdxSingleton j).toTuple)
      (dzbarAltForm ∘ (default : MultiIdx n 0).toTuple) (Fin.castAdd 0 (0 : Fin 1))) v = v j
    rw [Fin.append_left]
    simp [multiIdxSingleton_toTuple]
  rw [hw]

/-- Evaluating the `(1,0)`-form `∂f` on `cvfieldToComplexVec Z z` gives `CVField.d f Z z`. -/
@[simp] theorem complexEval1_formFiberToAlt_dHol (f : Cn n → ℂ) (Z : CVField n) (z : Cn n) :
    complexEval1 (formFiberToAlt 1 0 (dHolCoord (scalarForm f) z)) (cvfieldToComplexVec Z z) =
      CVField.d f Z z := by
  simp only [complexEval1, formFiberToAlt_dHol_scalarForm_apply, smul_eq_mul, dAt_def]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  change (∑ k : Fin n, (dz k f z * (cvfieldToComplexVec Z z).1 k +
      Complex.I * (dz k f z * (cvfieldToComplexVec Z z).2 k))) =
    ∑ k : Fin n, dz k f z * Z.hol z k
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := congrArg (fun v : Cn n => v k) (cvfieldToComplexVec_fst_add_I_snd Z z)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
  linear_combination dz k f z * hk

/-- `∂(∂f) = 0` for `C^2` functions `f : Cn n → ℂ`, by Schwarz symmetry `dz_comm`. -/
theorem dHolCoord_dHolCoord_scalarForm_eq_zero {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) :
    dHolCoord (dHolCoord (scalarForm f)) z = 0 := by
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dHolCoord (dHolCoord (scalarForm f))) I J z = 0
  rw [dHolCoord_coeff]
  have hJ : J = default := Subsingleton.elim J default
  subst hJ
  let a : Fin n := I.toTuple 0
  let b : Fin n := I.toTuple 1
  have hab : a < b := I.strictMono_toTuple (by decide : (0 : Fin 2) < 1)
  have hne : a ≠ b := ne_of_lt hab
  have ha_mem : a ∈ I.1 := I.toTuple_mem 0
  have hb_mem : b ∈ I.1 := I.toTuple_mem 1
  have hI_eq : I.1 = {a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hx
      fin_cases i <;> simp [a, b]
    · rw [I.2, Finset.card_pair hne]
  have her_a : MultiIdx.erase I a ha_mem = multiIdxSingleton b := by
    apply MultiIdx.ext
    rw [MultiIdx.coe_erase, hI_eq, coe_multiIdxSingleton]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne1, h⟩ => h.resolve_left hne1, fun h => ⟨h ▸ hne.symm, Or.inr h⟩⟩
  have her_b : MultiIdx.erase I b hb_mem = multiIdxSingleton a := by
    apply MultiIdx.ext
    rw [MultiIdx.coe_erase, hI_eq, coe_multiIdxSingleton]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne1, h⟩ => h.resolve_right hne1, fun h => ⟨h ▸ hne, Or.inl h⟩⟩
  have hws_a : wedgeSign I.1 a = 1 := by
    rw [wedgeSign_def, hI_eq]
    have hf0 : ({a, b} : Finset (Fin n)).filter (· < a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) h
      · exact lt_irrefl _ h
      · exact not_lt_of_gt hab h
    simp [hf0]
  have hws_b : wedgeSign I.1 b = -1 := by
    rw [wedgeSign_def, hI_eq]
    have hf1 : ({a, b} : Finset (Fin n)).filter (· < b) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hlt⟩
        · rfl
        · exact absurd hlt (lt_irrefl b)
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [hf1, Finset.card_singleton]
    norm_num
  have h_att : I.1.attach = {⟨a, ha_mem⟩, ⟨b, hb_mem⟩} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    rw [hI_eq] at hm
    exact (Finset.mem_insert.mp hm).imp id Finset.mem_singleton.mp
  have hne_sub : (⟨a, ha_mem⟩ : {m // m ∈ I.1}) ≠ ⟨b, hb_mem⟩ :=
    fun h => hne (congrArg Subtype.val h)
  rw [h_att, Finset.sum_insert (by simp [hne_sub]), Finset.sum_singleton]
  rw [hws_a, hws_b, her_a, her_b]
  have hc_eq : ∀ k : Fin n,
      PQForm.coeff (dHolCoord (scalarForm f)) (multiIdxSingleton k) default = dz k f :=
    fun k => funext fun w => dHolCoord_scalarForm_coeff f k w
  rw [hc_eq b, hc_eq a, dz_comm hf a b]
  ring

/-- `d̄(∂f)` has coefficient `-∂_{z_j} ∂_{z̄_k} f` at `({j}, {k})` for `C^2` functions. -/
theorem dbarCoord_dHolCoord_scalarForm_coeff {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    FormFiber.coeff (dbarCoord (dHolCoord (scalarForm f)) z)
        (multiIdxSingleton j) (multiIdxSingleton k) =
      -dz j (dzbar k f) z := by
  change PQForm.coeff (dbarCoord (dHolCoord (scalarForm f)))
      (multiIdxSingleton j) (multiIdxSingleton k) z = -dz j (dzbar k f) z
  rw [dbarCoord_coeff]
  have hk_mem : k ∈ (multiIdxSingleton k).1 := by simp [coe_multiIdxSingleton]
  have h_att : (multiIdxSingleton k).1.attach = {⟨k, hk_mem⟩} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [coe_multiIdxSingleton] at hm
    exact Finset.mem_singleton.mp hm
  have her : MultiIdx.erase (multiIdxSingleton k) k hk_mem = default :=
    Subsingleton.elim _ _
  have hws : wedgeSign (multiIdxSingleton k).1 k = 1 := by
    rw [wedgeSign_def, coe_multiIdxSingleton]
    have hf0 : ({k} : Finset (Fin n)).filter (· < k) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; exact lt_irrefl _
    simp [hf0]
  have hc_eq : PQForm.coeff (dHolCoord (scalarForm f)) (multiIdxSingleton j) default = dz j f :=
    funext fun w => dHolCoord_scalarForm_coeff f j w
  rw [h_att, Finset.sum_singleton, hws, her, hc_eq, koszulSign]
  simp only [one_mul]
  rw [dz_dzbar_comm hf j k]
  ring

theorem differentiableAt_dHolCoord_scalarForm {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (dHolCoord (scalarForm f)) z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdz_diff : ∀ j : Fin n, DifferentiableAt ℝ (dz j f) z := by
    intro j
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Cn.e j)) z :=
      hdf.clm_apply (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Complex.I • (Cn.e j : Cn n))) z :=
      hdf.clm_apply (differentiableAt_const _)
    unfold dz dzDir
    exact (hd1.sub (hd2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have heq : dHolCoord (scalarForm f) = fun w =>
      ∑ j : Fin n, dz j f w •
        (EuclideanSpace.single (multiIdxSingleton j, (default : MultiIdx n 0)) (1 : ℂ) :
          FormFiber n 1 0) := by
    funext w
    apply FormFiber.ext
    intro I J
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    obtain ⟨j₀, rfl⟩ := exists_multiIdxSingleton I
    have hc : FormFiber.coeff (dHolCoord (scalarForm f) w) (multiIdxSingleton j₀) default =
        dz j₀ f w := dHolCoord_scalarForm_coeff f j₀ w
    rw [hc]
    have hsum_coeff : FormFiber.coeff (∑ j : Fin n, dz j f w •
        (EuclideanSpace.single (multiIdxSingleton j, (default : MultiIdx n 0)) (1 : ℂ) :
          FormFiber n 1 0)) (multiIdxSingleton j₀) default =
        ∑ j : Fin n, dz j f w *
          if (multiIdxSingleton j, (default : MultiIdx n 0)) =
              (multiIdxSingleton j₀, (default : MultiIdx n 0)) then (1 : ℂ) else 0 := by
      let p : FormFiber n 1 0 →L[ℂ] ℂ :=
        EuclideanSpace.proj (multiIdxSingleton j₀, (default : MultiIdx n 0))
      change p (∑ j : Fin n, dz j f w •
          (EuclideanSpace.single (multiIdxSingleton j, (default : MultiIdx n 0)) (1 : ℂ) :
            FormFiber n 1 0)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      change (EuclideanSpace.single (multiIdxSingleton j, (default : MultiIdx n 0)) (1 : ℂ) :
          FormFiber n 1 0) (multiIdxSingleton j₀, default) = _
      simp [PiLp.single_apply, eq_comm]
    rw [hsum_coeff, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne
      have hne' : ¬ (multiIdxSingleton j, (default : MultiIdx n 0)) =
          (multiIdxSingleton j₀, (default : MultiIdx n 0)) := by
        intro h
        exact hne (multiIdxSingleton_injective (Prod.ext_iff.mp h).1)
      simp [hne']
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ => (hdz_diff j).smul_const _

private noncomputable def formFiberToAltCLM (p q : ℕ) :
    FormFiber n p q →L[ℝ] (Cn n [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  ((bidegreeInject (n := n) (k := p + q) (p := p) (q := q) rfl).restrictScalars
    ℝ).toContinuousLinearMap

/-- `d(∂f)(X, Y) = -∂∂̄f(X, Y)` for `C^2` functions `f : Cn n → ℂ` and arbitrary `X, Y : CVField n`. -/
theorem complexEval2_extDeriv_formFiberToAlt_dHol {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (X Y : CVField n) :
    complexEval2
        (extDeriv (fun w => formFiberToAlt 1 0 (dHolCoord (scalarForm f) w)) z)
        (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
      -CVField.ddbar f X Y z := by
  have hu : DifferentiableAt ℝ (dHolCoord (scalarForm f)) z :=
    differentiableAt_dHolCoord_scalarForm hf
  have hext := extDeriv_formFiberToAlt hu
  rw [hext, dHolCoord_dHolCoord_scalarForm_eq_zero hf, map_zero, zero_add]
  change complexEval2 (bidegreeInject (rfl : 1 + 1 = 2)
      (dbarCoord (dHolCoord (scalarForm f)) z))
    (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) = -CVField.ddbar f X Y z
  have hsum : bidegreeInject (rfl : 1 + 1 = 2) (dbarCoord (dHolCoord (scalarForm f)) z) =
      ∑ j : Fin n, ∑ k : Fin n,
        (-dz j (dzbar k f) z) •
          wedge1Forms ![dzAltForm j, dzbarAltForm k] := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [bidegreeInject_apply]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    rw [← (finEquivMultiIdx1 n).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (finEquivMultiIdx1 n).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq_j : finEquivMultiIdx1 n j = multiIdxSingleton j := rfl
    have heq_k : finEquivMultiIdx1 n k = multiIdxSingleton k := rfl
    rw [heq_j, heq_k, dbarCoord_dHolCoord_scalarForm_coeff hf j k]
    congr 1
    rw [wedge1Forms_apply, wedge1Forms_apply]
    congr 1
    ext a b
    fin_cases a
    · simp only [Matrix.of_apply, Function.comp_apply, Fin.cast_refl, id_eq]
      change Fin.append (dzAltForm ∘ (multiIdxSingleton j).toTuple)
        (dzbarAltForm ∘ (multiIdxSingleton k).toTuple) (Fin.castAdd 1 (0 : Fin 1)) (v b) = _
      rw [Fin.append_left]
      simp [multiIdxSingleton_toTuple]
    · simp only [Matrix.of_apply, Function.comp_apply, Fin.cast_refl, id_eq]
      change Fin.append (dzAltForm ∘ (multiIdxSingleton j).toTuple)
        (dzbarAltForm ∘ (multiIdxSingleton k).toTuple) (Fin.natAdd 1 (0 : Fin 1)) (v b) = _
      rw [Fin.append_right]
      simp [multiIdxSingleton_toTuple]
  have hce2_w : ∀ j k : Fin n,
      complexEval2 (wedge1Forms ![dzAltForm j, dzbarAltForm k])
        (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
      X.coeff j z * Y.coeffBar k z - Y.coeff j z * X.coeffBar k z := by
    intro j k
    let α : Cn n [⋀^Fin 1]→L[ℝ] ℂ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (Cn n) ℂ (0 : Fin 1) (dzAltForm j)
    let β : Cn n [⋀^Fin 1]→L[ℝ] ℂ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (Cn n) ℂ (0 : Fin 1) (dzbarAltForm k)
    have hw_eq : wedge1Forms ![dzAltForm j, dzbarAltForm k] = wedgeOneForm α β := by
      apply ContinuousAlternatingMap.ext
      intro v
      rw [wedge1Forms_apply, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        wedgeOneForm_apply, α, β, ofSubsingleton_apply_fin1]
    rw [hw_eq, complexEval2_wedgeOneForm]
    have hα : ∀ Z : CVField n,
        complexEval1 α (cvfieldToComplexVec Z z) = Z.coeff j z := by
      intro Z
      simp only [complexEval1, α, ofSubsingleton_apply_fin1, smul_eq_mul, Matrix.cons_val_zero,
        dzAltForm_apply]
      have hk := congrArg (fun v : Cn n => v j) (cvfieldToComplexVec_fst_add_I_snd Z z)
      exact hk
    have hβ : ∀ Z : CVField n,
        complexEval1 β (cvfieldToComplexVec Z z) = Z.coeffBar k z := by
      intro Z
      simp only [complexEval1, β, ofSubsingleton_apply_fin1, smul_eq_mul,
        Matrix.cons_val_zero, dzbarAltForm_apply]
      have hk := congrArg (fun v : Cn n => starRingEnd ℂ (v k))
        (cvfieldToComplexVec_fst_sub_I_snd Z z)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul,
        Complex.conj_I] at hk
      change starRingEnd ℂ ((cvfieldToComplexVec Z z).1 k) +
          Complex.I * starRingEnd ℂ ((cvfieldToComplexVec Z z).2 k) =
        starRingEnd ℂ (Z.bar z k)
      rw [← hk]
      ring
    rw [hα X, hα Y, hβ X, hβ Y]
  rw [hsum, complexEval2_sum]
  have hinner : ∀ j : Fin n,
      complexEval2 (∑ k : Fin n, (-dz j (dzbar k f) z) •
          wedge1Forms ![dzAltForm j, dzbarAltForm k])
        (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
      ∑ k : Fin n, (-dz j (dzbar k f) z) *
        (X.coeff j z * Y.coeffBar k z - Y.coeff j z * X.coeffBar k z) := by
    intro j
    rw [complexEval2_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [complexEval2_smul_complex, hce2_w j k]
  simp_rw [hinner]
  have hdd : CVField.ddbar f X Y z =
      ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z *
        (X.coeff j z * Y.coeffBar k z - Y.coeff j z * X.coeffBar k z) := by
    simp only [CVField.ddbar, leviAt_def, CVField.coeff, VField.coeff_apply, CVField.coeffBar]
    simp_rw [mul_sub, mul_assoc, Finset.sum_sub_distrib]
  rw [hdd, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Cartan commutator identity for `(1,0)`-form `∂f` on `ℂ^n`**:
for `C^2` `f : Cn n → ℂ` and differentiable `X, Y : CVField n`,
`∂f([X, Y])(z) = X(∂f(Y))(z) - Y(∂f(X))(z) + ∂∂̄f(X, Y)(z)`. -/
theorem cvfield_d_bracket_eq_cartan {f : Cn n → ℂ} {X Y : CVField n} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z)
    (hX_hol : DifferentiableAt ℝ X.hol z) (hX_bar : DifferentiableAt ℝ X.bar z)
    (hY_hol : DifferentiableAt ℝ Y.hol z) (hY_bar : DifferentiableAt ℝ Y.bar z) :
    CVField.d f (X.bracket Y) z =
      X.apply (CVField.d f Y) z - Y.apply (CVField.d f X) z + CVField.ddbar f X Y z := by
  let om : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ) := fun w =>
    formFiberToAlt 1 0 (dHolCoord (scalarForm f) w)
  have hη_diff : DifferentiableAt ℝ om z :=
    ((formFiberToAltCLM (n := n) 1 0).hasFDerivAt.comp z
      (differentiableAt_dHolCoord_scalarForm hf).hasFDerivAt).differentiableAt
  have hc := cvfield_cartan_at hη_diff hX_hol hX_bar hY_hol hY_bar
  have hev_eq : ∀ Z : CVField n,
      (fun w => complexEval1 (om w) (cvfieldToComplexVec Z w)) = CVField.d f Z := by
    intro Z
    funext w
    exact complexEval1_formFiberToAlt_dHol f Z w
  rw [hev_eq Y, hev_eq X, complexEval1_formFiberToAlt_dHol f (X.bracket Y) z,
    complexEval2_extDeriv_formFiberToAlt_dHol hf X Y] at hc
  linear_combination hc

private theorem cvfield_apply_eq_zero_of_eqOn_zero {U : Set (Cn n)} (hU : IsOpen U)
    (Z : CVField n) {g : Cn n → ℂ} (hg : ∀ w ∈ U, g w = 0) {z : Cn n} (hz : z ∈ U) :
    Z.apply g z = 0 := by
  have heq : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hg w hw
  have hdf : fderiv ℝ g z = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 0
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
    hdf, zero_apply]
  ring

/-- **Pure-type tangent commutator identity (`c87:aux:W7b-commutator-form` core)**:
for `C^2` `f : Cn n → ℂ` on open `U ⊆ ℂⁿ` and `C^1` pure-type fields `X, Y : CVField n` whose
`(1,0)` members annihilate `f` on `U`, `∂f([X, Y]) = ∂∂̄f(X, Y)` on `U`, and both sides vanish
whenever `X` and `Y` have the same pure type. -/
theorem cvfield_d_bracket_eq_ddbar_of_pure_tangent {r : ℕ∞ω} (hr : 1 ≤ r)
    {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f U)
    {X Y : CVField n}
    (hX : ContDiffOn ℝ r X.hol U ∧ ContDiffOn ℝ r X.bar U)
    (hY : ContDiffOn ℝ r Y.hol U ∧ ContDiffOn ℝ r Y.bar U)
    (hX_pure : X.IsPure) (hY_pure : Y.IsPure)
    (hXf : X.IsHol → ∀ z ∈ U, X.apply f z = 0)
    (hYf : Y.IsHol → ∀ z ∈ U, Y.apply f z = 0) :
    ∀ z ∈ U,
      CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z ∧
      (((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
        CVField.d f (X.bracket Y) z = 0 ∧ CVField.ddbar f X Y z = 0) := by
  have hd_eq_zero : ∀ Z : CVField n, Z.IsPure → (Z.IsHol → ∀ w ∈ U, Z.apply f w = 0) →
      ∀ w ∈ U, CVField.d f Z w = 0 := by
    intro Z hZp hZf w hw
    rcases hZp with hZh | hZa
    · have hZ' : Z = CVField.ofHol Z.hol := by
        cases Z; simp only [CVField.IsHol] at hZh; subst hZh; rfl
      rw [hZ', CVField.d_ofHol]
      have hZf' := hZf hZh w hw
      rwa [hZ', CVField.apply_ofHol] at hZf'
    · rw [CVField.IsAntiHol] at hZa
      simp [CVField.d, dAt_def, hZa]
  have hddbar_same : ((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
      ∀ z : Cn n, CVField.ddbar f X Y z = 0 := by
    rintro (⟨hXh, hYh⟩ | ⟨hXa, hYa⟩) z
    · rw [CVField.IsHol] at hXh hYh
      simp [CVField.ddbar, leviAt_def, hXh, hYh]
    · rw [CVField.IsAntiHol] at hXa hYa
      simp [CVField.ddbar, leviAt_def, hXa, hYa]
  intro z hz
  have hcartan := cvfield_d_bracket_eq_cartan (hf.contDiffAt (hU.mem_nhds hz))
    (((hX.1.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hX.2.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hY.1.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (((hY.2.of_le hr).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
  have hdY0 : ∀ w ∈ U, CVField.d f Y w = 0 := hd_eq_zero Y hY_pure hYf
  have hdX0 : ∀ w ∈ U, CVField.d f X w = 0 := hd_eq_zero X hX_pure hXf
  have hXY0 : X.apply (CVField.d f Y) z = 0 :=
    cvfield_apply_eq_zero_of_eqOn_zero hU X hdY0 hz
  have hYX0 : Y.apply (CVField.d f X) z = 0 :=
    cvfield_apply_eq_zero_of_eqOn_zero hU Y hdX0 hz
  have heq : CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    rw [hXY0, hYX0, sub_self, zero_add] at hcartan
    exact hcartan
  refine ⟨heq, fun hsame => ?_⟩
  have hdd := hddbar_same hsame z
  exact ⟨heq.trans hdd, hdd⟩

end CVFieldCartan

end Catlin.Standard.Calculus.Cartan

import Mathlib
import Catlin.C87.W5a.ChartIdentify
import Catlin.C87.W5a.Fourier

/-!
# Catlin.C87.W5a.TangentialSobolev

The function class `𝒞` on `H_-` and tangential Sobolev norms `|||u|||_{s, 𝒱}²`
(Definition 15.24, Catlin 1987, p. 131):
* `IsSchwartzExtOnHalfSpace a aTilde`, `ClassC d`: functions on `H_- = ℝ^d × (-∞, 0]` admitting a
  Schwartz extension `aTilde ∈ 𝒮(ℝ^d × ℝ)`, with slice-locality (`eqOn_tangentialMultiplierFn_halfSpaceClosed`).
* `tanNormSqENN t a = ∫_{-∞}^0 ‖a(·, r)‖_{H^t}² dr ∈ [0, ∞]`,
  `flatNormSqENN a = ∫_{H_-} ‖a‖² dy ∈ [0, ∞]`, and `boundaryTrace a = a(·, 0)`.
* `chartCoeff chart u I J`: frame coefficients `u_{I,J} ∘ Φ⁻¹` on `Φ(W) ∩ {r ≤ 0}` extended by `0`.
* `tangentialSobolev chart s u` (`[pde:def:tangential-sobolev]`): `|||u|||_{s, 𝒱}² ∈ [0, ∞]`,
  `boundarySobolevSq chart t u = ‖u_b‖_{H^t}² ∈ [0, ∞]`, real-valued `.toReal` companions,
  invariance under `BoundaryChart.shrink_V`, and monotonicity in `s`.
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C87

/-! ## Class `𝒞` on `H_-` and scalar tangential Sobolev norms -/

section HalfSpaceNorms

variable {d : ℕ}

/-- `aTilde ∈ 𝒮(ℝ^d × ℝ)` is a Schwartz extension of `a` from `H_- = ℝ^d × (-∞, 0]`. -/
def IsSchwartzExtOnHalfSpace (a : TangentialSpace d × ℝ → ℂ)
    (aTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ) : Prop :=
  Set.EqOn (fun y => aTilde y) a (halfSpaceClosed d)

/-- The class `𝒞` of functions `a : ℝ^d × ℝ → ℂ` whose restriction to `H_-` extends to a Schwartz
function `aTilde ∈ 𝒮(ℝ^d × ℝ)` (`pde:def:tangential-sobolev` (1)). -/
def ClassC (d : ℕ) : Set (TangentialSpace d × ℝ → ℂ) :=
  {a | ∃ aTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ, IsSchwartzExtOnHalfSpace a aTilde}

/-- Slice-locality (`pde:def:tangential-sobolev` (1)): `m(D_x)` on `H_-` depends only on the
restriction to `H_-`, hence is independent of the chosen Schwartz extension. -/
theorem eqOn_tangentialMultiplierFn_halfSpaceClosed (m : TangentialSpace d → ℂ)
    {g₁ g₂ : TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn g₁ g₂ (halfSpaceClosed d)) :
    Set.EqOn (tangentialMultiplierFn m g₁) (tangentialMultiplierFn m g₂) (halfSpaceClosed d) := by
  intro y hy
  have hslice : (fun x' => g₁ (x', y.2)) = fun x' => g₂ (x', y.2) :=
    funext fun x' => heq hy
  simp only [tangentialMultiplierFn, hslice]

/-- Squared tangential Sobolev norm `‖a‖_{t, tan}² = ∫_{-∞}^0 ‖a(·, r)‖_{H^t}² dr ∈ [0, ∞]`. -/
noncomputable def tanNormSqENN (t : ℝ) (a : TangentialSpace d × ℝ → ℂ) : ENNReal :=
  ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn t (fun x => a (x, r))

/-- Real-valued companion `(tanNormSqENN t a).toReal`. -/
noncomputable def tanNormSqReal (t : ℝ) (a : TangentialSpace d × ℝ → ℂ) : ℝ :=
  (tanNormSqENN t a).toReal

/-- Flat `L²(H_-)` squared norm `‖a‖_{fl}² = ∫_{H_-} ‖a(y)‖² dy ∈ [0, ∞]`. -/
noncomputable def flatNormSqENN (a : TangentialSpace d × ℝ → ℂ) : ENNReal :=
  ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖a y‖ ^ 2)

/-- Boundary trace `a_b(x) = a(x, 0)` on `ℝ^d`. -/
def boundaryTrace (a : TangentialSpace d × ℝ → ℂ) : TangentialSpace d → ℂ :=
  fun x => a (x, 0)

theorem zero_mem_classC : (0 : TangentialSpace d × ℝ → ℂ) ∈ ClassC d :=
  ⟨0, fun _ _ => rfl⟩

theorem tanNormSqENN_congr_halfSpaceClosed (t : ℝ) {a₁ a₂ : TangentialSpace d × ℝ → ℂ}
    (heq : Set.EqOn a₁ a₂ (halfSpaceClosed d)) :
    tanNormSqENN t a₁ = tanNormSqENN t a₂ := by
  unfold tanNormSqENN
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r hr => ?_
  have hslice : (fun x => a₁ (x, r)) = fun x => a₂ (x, r) :=
    funext fun x => heq hr
  rw [hslice]

@[simp] theorem tanNormSqENN_zero (t : ℝ) :
    tanNormSqENN t (0 : TangentialSpace d × ℝ → ℂ) = 0 := by
  unfold tanNormSqENN
  simp
  exact sobolevNormSqFn_zero t

theorem tanNormSqENN_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (a : TangentialSpace d × ℝ → ℂ) :
    tanNormSqENN t₁ a ≤ tanNormSqENN t₂ a :=
  MeasureTheory.lintegral_mono fun r => sobolevNormSqFn_mono ht (fun x => a (x, r))

end HalfSpaceNorms

/-! ## Chart coefficients `a_{I,J}` and form tangential Sobolev norms `|||u|||_{s, 𝒱}²` -/

section FormTangentialSobolev

variable {n p q : ℕ} {S : Setting n} {z₀ : Cn n}

/-- Chart coefficient `a_{I,J} : ChartSpace n → ℂ` of a `(p,q)`-form `u` in an admissible chart
`𝒱 = (W, V, Φ, L)`: equals `(u_{I,J} ∘ Φ⁻¹)(y)` on `Φ(W) ∩ {r ≤ 0}` and `0` elsewhere
(`pde:def:tangential-sobolev` (2)). -/
noncomputable def chartCoeff (chart : BoundaryChart S z₀) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) : ChartSpace n → ℂ :=
  open Classical in
  fun y =>
    if y ∈ chart.Φ '' chart.W ∧ y.2 ≤ 0 then
      formFrameCoeffIJ chart.L u I J (chart.Φinv y)
    else 0

/-- [pde:def:tangential-sobolev] Squared tangential Sobolev norm
`|||u|||_{s, 𝒱}² = ∑'_{I,J} ‖a_{I,J}‖_{s, tan}² ∈ [0, ∞]` of a `(p,q)`-form `u` in an admissible
boundary chart `𝒱 = (W, V, Φ, L)` (Catlin 1987, p. 131). -/
noncomputable def tangentialSobolev (chart : BoundaryChart S z₀) (s : ℝ)
    (u : PQForm n p q) : ENNReal :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, tanNormSqENN s (chartCoeff chart u I J)

/-- Real-valued companion `(tangentialSobolev chart s u).toReal`. -/
noncomputable def tangentialSobolevReal (chart : BoundaryChart S z₀) (s : ℝ)
    (u : PQForm n p q) : ℝ :=
  (tangentialSobolev chart s u).toReal

/-- Squared boundary Sobolev norm `‖u_b‖_{H^t}² = ∑'_{I,J} ‖(a_{I,J})_b‖_{H^t}² ∈ [0, ∞]`
(`pde:def:tangential-sobolev` (2)). -/
noncomputable def boundarySobolevSq (chart : BoundaryChart S z₀) (t : ℝ)
    (u : PQForm n p q) : ENNReal :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
    sobolevNormSqFn t (boundaryTrace (chartCoeff chart u I J))

/-- Real-valued companion `(boundarySobolevSq chart t u).toReal`. -/
noncomputable def boundarySobolevSqReal (chart : BoundaryChart S z₀) (t : ℝ)
    (u : PQForm n p q) : ℝ :=
  (boundarySobolevSq chart t u).toReal

@[simp] theorem chartCoeff_zero (chart : BoundaryChart S z₀) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    chartCoeff chart (0 : PQForm n p q) I J = 0 := by
  classical
  funext y
  have h0 : formFrameCoeffIJ chart.L (0 : PQForm n p q) I J (chart.Φinv y) = 0 := by
    simp [formFrameCoeffIJ]
  by_cases hy : y ∈ chart.Φ '' chart.W ∧ y.2 ≤ 0 <;> simp [chartCoeff, hy, h0]

@[simp] theorem tangentialSobolev_zero (chart : BoundaryChart S z₀) (s : ℝ) :
    tangentialSobolev chart s (0 : PQForm n p q) = 0 := by
  simp [tangentialSobolev]

@[simp] theorem boundarySobolevSq_zero (chart : BoundaryChart S z₀) (t : ℝ) :
    boundarySobolevSq chart t (0 : PQForm n p q) = 0 := by
  have h0 : boundaryTrace (0 : ChartSpace n → ℂ) = 0 := rfl
  simp [boundarySobolevSq, h0, sobolevNormSqFn_zero]

theorem tangentialSobolev_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (chart : BoundaryChart S z₀)
    (u : PQForm n p q) :
    tangentialSobolev chart s₁ u ≤ tangentialSobolev chart s₂ u :=
  Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
    tanNormSqENN_mono hs (chartCoeff chart u I J)

theorem boundarySobolevSq_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (chart : BoundaryChart S z₀)
    (u : PQForm n p q) :
    boundarySobolevSq chart t₁ u ≤ boundarySobolevSq chart t₂ u :=
  Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
    sobolevNormSqFn_mono ht (boundaryTrace (chartCoeff chart u I J))

/-- Shrinking `V` leaves `chartCoeff`, `tangentialSobolev`, and `boundarySobolevSq` definitionally
unchanged since `W, Φ, Φinv, L` are unchanged. -/
@[simp] theorem chartCoeff_shrink_V (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V)
    (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    chartCoeff (chart.shrink_V hV' hz₀' hcl) u I J = chartCoeff chart u I J := rfl

@[simp] theorem tangentialSobolev_shrink_V (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V)
    (s : ℝ) (u : PQForm n p q) :
    tangentialSobolev (chart.shrink_V hV' hz₀' hcl) s u = tangentialSobolev chart s u := rfl

@[simp] theorem boundarySobolevSq_shrink_V (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V)
    (t : ℝ) (u : PQForm n p q) :
    boundarySobolevSq (chart.shrink_V hV' hz₀' hcl) t u = boundarySobolevSq chart t u := rfl

end FormTangentialSobolev

end Catlin.C87

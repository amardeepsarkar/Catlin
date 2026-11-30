import Catlin.C84.W3c.BarLambda
import Catlin.C84.W2a.ParamFamily

/-!
# Catlin.C84.W3c.SliceSystem

The slice systems `ℬ^θ` and `ℬ_ν(θ)` (`Catlin.C84.W3.sliceSystem`, blueprint `c84:aux:W3-def-slice`,
Catlin 1984, p. 569), the affine slice embedding `ℂ^{μ-1} → ℂⁿ` (`ζ' ↦ (ζ', θ, 0)`), slice
restriction of `(1,0)` vector fields (`sliceVField`), word restriction (`restrictWord`), and the
companion `1`-parameter family data `sliceParamData` and polynomial lift `slicePolyParam` for
`c84:aux:W3-slices` and `c84:aux:W3-family`.

## Unified Representation of `ℬ^θ` and `ℬ_ν(θ)`
* For `1 ≤ μ ≤ n`, `sliceSystem μ Ψ D' θ` has type `BoundaryData (μ - 1)`.
* Its `(1,0)` field tuple `(sliceSystem μ Ψ D' θ).L : Fin (μ - 1) → VField (μ - 1)` carries **all**
  restricted fields `L^θ_2, …, L^θ_{μ-1}` (`0`-based `1 ≤ k.val < μ - 1`) needed for `ℬ^θ` in
  `c84:aux:W3-slices` (applying Theorem 6.3 on `ℂ^{μ-1}`).
* Simultaneously, when viewed as a boundary system of rank `p` and codimension `(μ - 1) - ν`
  (`(sliceSystem μ Ψ D' θ).IsSystemAt Set.univ 0 p ν` / `BoundarySystem (μ - 1) Set.univ 0 p ν`),
  only `s^θ_1`, `s^θ_{p+2}, …, s^θ_ν` and `L^θ_2, …, L^θ_ν` are active, representing `ℬ_ν(θ)` with
  zero type duplication.
* `(sliceParamData μ Ψ D').sliceData θVec = sliceSystem μ Ψ D' (θVec 0)` holds definitionally
  (`rfl`), connecting `c84:aux:W3-slices` directly to `c84:aux:W3-family`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

variable {n : ℕ}

/-! ## 1. Affine slice `ℂ^{μ-1}_θ ⊆ ℂⁿ` and holomorphic embedding `sliceEmbed` -/

/-- Affine slice embedding `ℂ^{μ-1} → ℂⁿ` sending `ζ' = (ζ_1, …, ζ_{μ-1})` at parameter `θ ∈ ℂ`
to `(ζ', θ, 0)` (`0`-based slots `< μ - 1` get `ζ'`, slot `μ - 1` gets `θ` when `1 ≤ μ ≤ n`, and
slots `≥ μ` get `0`; `c84:aux:W3-def-slice`). -/
noncomputable def sliceEmbed {n : ℕ} (μ : ℕ) (ζ' : Cn (μ - 1)) (θ : ℂ) : Cn n :=
  Cn.mk fun j : Fin n =>
    if hj : j.val < μ - 1 then ζ' ⟨j.val, hj⟩
    else if j.val + 1 = μ then θ
    else 0

/-- Linear part `ζ' ↦ (ζ', 0, 0)` of `sliceEmbed μ · θ` as a continuous `ℂ`-linear map. -/
noncomputable def sliceLinearEmbed {n : ℕ} (μ : ℕ) : Cn (μ - 1) →L[ℂ] Cn n :=
  ∑ i : Fin (μ - 1),
    if hi : i.val < n then
      (EuclideanSpace.proj i : Cn (μ - 1) →L[ℂ] ℂ).smulRight (Cn.e ⟨i.val, hi⟩)
    else 0

/-- Base point `(0, …, 0, θ, 0, …, 0) = sliceEmbed μ 0 θ` corresponding to `Ψ⁻¹(i θ e_{j_1})`
(`c84:aux:W3-zeta` (c), `c84:aux:W3-def-slice`). -/
noncomputable def sliceOrigin {n : ℕ} (μ : ℕ) (θ : ℂ) : Cn n :=
  sliceEmbed μ 0 θ

/-- Complex affine subspace `ℂ^{μ-1}_θ := {ζ ∈ ℂⁿ : ζ_μ = θ and ζ_j = 0 (j > μ)}` of
`c84:aux:W3-zeta` (b) and `c84:aux:W3-def-slice`. -/
def sliceAffineSubspace {n : ℕ} (μ : ℕ) (θ : ℂ) : Set (Cn n) :=
  {z : Cn n | (∀ j : Fin n, j.val + 1 = μ → z j = θ) ∧ (∀ j : Fin n, μ ≤ j.val → z j = 0)}

@[simp] theorem sliceEmbed_of_lt {μ : ℕ} (ζ' : Cn (μ - 1)) (θ : ℂ) {j : Fin n}
    (hj : j.val < μ - 1) :
    sliceEmbed μ ζ' θ j = ζ' ⟨j.val, hj⟩ := by
  simp [sliceEmbed, hj]

theorem sliceEmbed_at_mu {μ : ℕ} (ζ' : Cn (μ - 1)) (θ : ℂ) {j : Fin n}
    (hj : j.val + 1 = μ) :
    sliceEmbed μ ζ' θ j = θ := by
  have hnot : ¬ j.val < μ - 1 := by omega
  simp [sliceEmbed, hnot, hj]

theorem sliceEmbed_of_ge {μ : ℕ} (ζ' : Cn (μ - 1)) (θ : ℂ) {j : Fin n}
    (hj : μ ≤ j.val) :
    sliceEmbed μ ζ' θ j = 0 := by
  have hnot1 : ¬ j.val < μ - 1 := by omega
  have hnot2 : j.val + 1 ≠ μ := by omega
  simp [sliceEmbed, hnot1, hnot2]

@[simp] theorem sliceEmbed_zero_zero (μ : ℕ) :
    sliceEmbed (n := n) μ 0 0 = 0 := by
  apply Cn.ext
  intro j
  simp [sliceEmbed]

theorem sliceEmbed_mem_sliceAffineSubspace (μ : ℕ) (ζ' : Cn (μ - 1)) (θ : ℂ) :
    sliceEmbed (n := n) μ ζ' θ ∈ sliceAffineSubspace μ θ :=
  ⟨fun _ hj => sliceEmbed_at_mu ζ' θ hj, fun _ hj => sliceEmbed_of_ge ζ' θ hj⟩

theorem range_sliceEmbed_eq_sliceAffineSubspace {μ : ℕ} (hμ : μ ≤ n + 1) (θ : ℂ) :
    Set.range (fun ζ' : Cn (μ - 1) => sliceEmbed (n := n) μ ζ' θ) =
      sliceAffineSubspace μ θ := by
  ext z
  constructor
  · rintro ⟨ζ', rfl⟩
    exact sliceEmbed_mem_sliceAffineSubspace μ ζ' θ
  · rintro ⟨h_at, h_ge⟩
    refine ⟨Cn.mk fun i : Fin (μ - 1) => z ⟨i.val, by omega⟩, ?_⟩
    apply Cn.ext
    intro j
    by_cases hj : j.val < μ - 1
    · simp [sliceEmbed, hj]
    · by_cases hm : j.val + 1 = μ
      · rw [sliceEmbed_at_mu _ θ hm, h_at j hm]
      · have hge : μ ≤ j.val := by omega
        rw [sliceEmbed_of_ge _ θ hge, h_ge j hge]

@[simp] theorem sliceLinearEmbed_apply (μ : ℕ) (ζ' : Cn (μ - 1)) (j : Fin n) :
    sliceLinearEmbed μ ζ' j = if hj : j.val < μ - 1 then ζ' ⟨j.val, hj⟩ else 0 := by
  rw [sliceLinearEmbed, sum_apply]
  rw [show (∑ i : Fin (μ - 1),
        (if hi : i.val < n then
          (EuclideanSpace.proj i : Cn (μ - 1) →L[ℂ] ℂ).smulRight (Cn.e ⟨i.val, hi⟩)
        else 0) ζ').ofLp j =
      (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)
        (∑ i : Fin (μ - 1),
          (if hi : i.val < n then
            (EuclideanSpace.proj i : Cn (μ - 1) →L[ℂ] ℂ).smulRight (Cn.e ⟨i.val, hi⟩)
          else 0) ζ') from rfl,
    map_sum]
  by_cases hj : j.val < μ - 1
  · simp only [hj, ↓reduceDIte]
    have hterm : ∀ i : Fin (μ - 1),
        (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)
          ((if hi : i.val < n then
            (EuclideanSpace.proj i : Cn (μ - 1) →L[ℂ] ℂ).smulRight (Cn.e ⟨i.val, hi⟩)
          else 0) ζ') = if i = ⟨j.val, hj⟩ then ζ' ⟨j.val, hj⟩ else 0 := by
      intro i
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
        change ζ' i * (Cn.e ⟨i.val, hi⟩ : Cn n) j = _
        by_cases hij : i = ⟨j.val, hj⟩
        · subst hij
          have heq : (⟨j.val, hi⟩ : Fin n) = j := Fin.ext rfl
          simp [heq]
        · have hne : j ≠ ⟨i.val, hi⟩ := fun h => hij (Fin.ext (congrArg Fin.val h).symm)
          simp [hij, hne]
      · have hij : i ≠ ⟨j.val, hj⟩ := fun h => hi (h ▸ j.isLt)
        simp [hi, hij]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      change ζ' i * (Cn.e ⟨i.val, hi⟩ : Cn n) j = 0
      have hne : j ≠ ⟨i.val, hi⟩ := fun h => hj (h ▸ i.isLt)
      simp [hne]
    · simp [hi]

theorem sliceEmbed_eq_linear_add_origin (μ : ℕ) (ζ' : Cn (μ - 1)) (θ : ℂ) :
    sliceEmbed (n := n) μ ζ' θ = sliceLinearEmbed μ ζ' + sliceOrigin μ θ := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < μ - 1
  · simp [sliceOrigin, sliceEmbed, hj]
  · simp [sliceOrigin, sliceEmbed, hj]

theorem hasFDerivAt_sliceEmbed (μ : ℕ) (θ : ℂ) (ζ' : Cn (μ - 1)) :
    HasFDerivAt (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) (sliceLinearEmbed μ) ζ' := by
  have heq : (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) =
      fun y => sliceLinearEmbed μ y + sliceOrigin μ θ :=
    funext fun y => sliceEmbed_eq_linear_add_origin μ y θ
  rw [heq]
  exact ((sliceLinearEmbed μ).hasFDerivAt).add_const (sliceOrigin μ θ)

theorem differentiable_sliceEmbed (μ : ℕ) (θ : ℂ) :
    Differentiable ℂ (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) :=
  fun ζ' => (hasFDerivAt_sliceEmbed μ θ ζ').differentiableAt

@[simp] theorem fderiv_sliceEmbed (μ : ℕ) (θ : ℂ) (ζ' : Cn (μ - 1)) :
    fderiv ℂ (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) ζ' = sliceLinearEmbed μ :=
  (hasFDerivAt_sliceEmbed μ θ ζ').fderiv

theorem contDiff_sliceEmbed (μ : ℕ) (θ : ℂ) :
    ContDiff ℝ ∞ (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) := by
  have heq : (fun y : Cn (μ - 1) => sliceEmbed (n := n) μ y θ) =
      fun y => (sliceLinearEmbed μ).restrictScalars ℝ y + sliceOrigin μ θ :=
    funext fun y => sliceEmbed_eq_linear_add_origin μ y θ
  rw [heq]
  exact ((sliceLinearEmbed μ).restrictScalars ℝ).contDiff.add contDiff_const

/-- Plurisubharmonicity of slice restrictions (`c84:aux:W3-slices` Step 2(a)): restricting a
plurisubharmonic function on `ℂⁿ` to `ℂ^{μ-1}_θ` yields a plurisubharmonic function on `ℂ^{μ-1}`. -/
theorem isPshOn_sliceEmbed {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) (μ : ℕ) (θ : ℂ) :
    IsPshOn Set.univ (fun ζ' : Cn (μ - 1) => r (sliceEmbed μ ζ' θ)) := by
  refine ⟨(contDiffOn_univ.mp hr.1).comp ((contDiff_sliceEmbed μ θ).of_le (by decide)) |>.contDiffOn,
    fun ζ' _ ξ => ?_⟩
  have hrc2 : ContDiffAt ℝ 2 (cplx r) (sliceEmbed μ ζ' θ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.1).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ _))
  have hlev : LeviForm (fun y : Cn (μ - 1) => r (sliceEmbed μ y θ)) ζ' ξ ξ =
      LeviForm r (sliceEmbed μ ζ' θ) (sliceLinearEmbed μ ξ) (sliceLinearEmbed μ ξ) := by
    unfold LeviForm
    have hcomp : cplx (fun y : Cn (μ - 1) => r (sliceEmbed μ y θ)) =
        cplx r ∘ fun y => sliceEmbed μ y θ := rfl
    rw [hcomp, leviAt_comp_holomorphic isOpen_univ (differentiable_sliceEmbed μ θ).differentiableOn
      (Set.mem_univ ζ') hrc2 ξ ξ, fderiv_sliceEmbed]
  rw [hlev]
  exact hr.2 (sliceEmbed μ ζ' θ) (Set.mem_univ _) (sliceLinearEmbed μ ξ)

/-! ## 2. Slice `(1,0)` fields `sliceVField` and chain-rule naturality (`c84:aux:W3-slices`) -/

/-- Restriction `L^θ := L''|_{ℂ^{μ-1}_θ} : VField (μ - 1)` of a `(1,0)` field `L''` on `ℂⁿ` to the
first `μ - 1` coordinates along `sliceEmbed μ · θ` (`c84:aux:W3-def-slice`). -/
noncomputable def sliceVField {n : ℕ} (μ : ℕ) (L'' : VField n) (θ : ℂ) : VField (μ - 1) :=
  fun ζ' => Cn.mk fun i : Fin (μ - 1) =>
    if hi : i.val < n then L'' (sliceEmbed μ ζ' θ) ⟨i.val, hi⟩ else 0

@[simp] theorem sliceVField_apply_of_lt {μ : ℕ} (L'' : VField n) (θ : ℂ) (ζ' : Cn (μ - 1))
    {i : Fin (μ - 1)} (hi : i.val < n) :
    sliceVField μ L'' θ ζ' i = L'' (sliceEmbed μ ζ' θ) ⟨i.val, hi⟩ := by
  simp [sliceVField, hi]

/-- Slice-tangency condition of `c84:aux:W3-zeta` (b): `L''` has vanishing components in all
coordinates `j ≥ μ` (`0`-based `μ - 1 ≤ j.val`), so `L''` is tangent to every affine slice
`ℂ^{μ-1}_θ`. -/
def IsSliceTangent {n : ℕ} (μ : ℕ) (L'' : VField n) : Prop :=
  ∀ z : Cn n, ∀ j : Fin n, μ - 1 ≤ j.val → L'' z j = 0

theorem sliceLinearEmbed_sliceVField {μ : ℕ} {L'' : VField n}
    (htan : IsSliceTangent μ L'') (θ : ℂ) (ζ' : Cn (μ - 1)) :
    sliceLinearEmbed μ (sliceVField μ L'' θ ζ') = L'' (sliceEmbed μ ζ' θ) := by
  apply Cn.ext
  intro j
  rw [sliceLinearEmbed_apply]
  by_cases hj : j.val < μ - 1
  · simp [hj, sliceVField, j.isLt]
  · simp only [hj, ↓reduceDIte]
    exact (htan (sliceEmbed μ ζ' θ) j (not_lt.mp hj)).symm

/-- First-order `(1,0)` slice restriction identity `(L^θ (g|_{ℂ^{μ-1}_θ}))(ζ') = (L'' g)(ζ', θ, 0)`
(`c84:aux:W3-slices` Step 1). -/
theorem sliceVField_apply_comp {μ : ℕ} {L'' : VField n}
    (htan : IsSliceTangent μ L'') (θ : ℂ) {g : Cn n → ℂ} {ζ' : Cn (μ - 1)}
    (hg : DifferentiableAt ℝ g (sliceEmbed μ ζ' θ)) :
    (sliceVField μ L'' θ).apply (fun y => g (sliceEmbed μ y θ)) ζ' =
      L''.apply g (sliceEmbed μ ζ' θ) := by
  rw [VField.apply_eq_dzDir, VField.apply_eq_dzDir]
  have hcomp : (fun y : Cn (μ - 1) => g (sliceEmbed μ y θ)) = g ∘ fun y => sliceEmbed μ y θ := rfl
  rw [hcomp, dzDir_comp_holomorphic (F := fun y => sliceEmbed μ y θ) hg
    (differentiable_sliceEmbed μ θ ζ'),
    fderiv_sliceEmbed, sliceLinearEmbed_sliceVField htan]

/-- First-order `(0,1)` slice restriction identity
`(L̄^θ (g|_{ℂ^{μ-1}_θ}))(ζ') = (L̄'' g)(ζ', θ, 0)` (`c84:aux:W3-slices` Step 1). -/
theorem sliceVField_applyBar_comp {μ : ℕ} {L'' : VField n}
    (htan : IsSliceTangent μ L'') (θ : ℂ) {g : Cn n → ℂ} {ζ' : Cn (μ - 1)}
    (hg : DifferentiableAt ℝ g (sliceEmbed μ ζ' θ)) :
    (sliceVField μ L'' θ).applyBar (fun y => g (sliceEmbed μ y θ)) ζ' =
      L''.applyBar g (sliceEmbed μ ζ' θ) := by
  rw [VField.applyBar_eq_dzbarDir, VField.applyBar_eq_dzbarDir]
  have hcomp : (fun y : Cn (μ - 1) => g (sliceEmbed μ y θ)) = g ∘ fun y => sliceEmbed μ y θ := rfl
  rw [hcomp, dzbarDir_comp_holomorphic (F := fun y => sliceEmbed μ y θ) hg
    (differentiable_sliceEmbed μ θ ζ'),
    fderiv_sliceEmbed, sliceLinearEmbed_sliceVField htan]

/-- Levi-form slice restriction identity
`∂∂̄(r|_{ℂ^{μ-1}_θ})(L^θ_1, L̄^θ_2)(ζ') = ∂∂̄r(L''_1, L̄''_2)(ζ', θ, 0)` (`c84:aux:W3-slices` Step 1). -/
theorem leviForm_sliceVField {μ : ℕ} {L''₁ L''₂ : VField n}
    (htan₁ : IsSliceTangent μ L''₁) (htan₂ : IsSliceTangent μ L''₂) (θ : ℂ)
    {r : Cn n → ℝ} {ζ' : Cn (μ - 1)} (hr : ContDiffAt ℝ 2 (cplx r) (sliceEmbed μ ζ' θ)) :
    LeviForm (fun y => r (sliceEmbed μ y θ)) ζ'
        (sliceVField μ L''₁ θ ζ') (sliceVField μ L''₂ θ ζ') =
      LeviForm r (sliceEmbed μ ζ' θ) (L''₁ (sliceEmbed μ ζ' θ)) (L''₂ (sliceEmbed μ ζ' θ)) := by
  unfold LeviForm
  have hcomp : cplx (fun y : Cn (μ - 1) => r (sliceEmbed μ y θ)) =
      cplx r ∘ fun y => sliceEmbed μ y θ := rfl
  rw [hcomp, leviAt_comp_holomorphic isOpen_univ (differentiable_sliceEmbed μ θ).differentiableOn
    (Set.mem_univ ζ') hr, fderiv_sliceEmbed,
    sliceLinearEmbed_sliceVField htan₁, sliceLinearEmbed_sliceVField htan₂]

/-! ## 3. Word restriction, `sliceBoundaryData`, and `sliceSystem` (`c84:aux:W3-def-slice`) -/

/-- Restrict a word `w : Word n` to `Word m` by retaining letters `(k, b)` with `k.val < m`
(preserving all words supported on `< m`, such as `D'.w k` for `k < ν ≤ μ - 1`). -/
def restrictWord {n : ℕ} (m : ℕ) (w : Word n) : Word m :=
  w.filterMap fun xb =>
    if h : xb.1.val < m then some (⟨xb.1.val, h⟩, xb.2) else none

@[simp] theorem restrictWord_nil (m : ℕ) :
    restrictWord (n := n) m [] = [] := rfl

theorem restrictWord_cons_of_lt {m : ℕ} {xb : Fin n × Bool} (h : xb.1.val < m) (w : Word n) :
    restrictWord m (xb :: w) = (⟨xb.1.val, h⟩, xb.2) :: restrictWord m w := by
  simp [restrictWord, h]

theorem length_restrictWord_of_forall_lt {m : ℕ} {w : Word n} (h : ∀ x ∈ w, x.1.val < m) :
    (restrictWord m w).length = w.length := by
  induction w with
  | nil => rfl
  | cons xb rest ih =>
      rw [restrictWord_cons_of_lt (h xb (by simp)), _root_.List.length_cons,
        _root_.List.length_cons, ih (fun x hx => h x (by simp [hx]))]

/-- Slice restriction of boundary-system data `D'' : BoundaryData n` along `sliceEmbed μ · θ`
to `BoundaryData (μ - 1)`. -/
noncomputable def sliceBoundaryData {n : ℕ} (μ : ℕ) (D'' : BoundaryData n) (θ : ℂ) :
    BoundaryData (μ - 1) where
  r := fun k ζ' => if hk : k.val < n then D''.r ⟨k.val, hk⟩ (sliceEmbed μ ζ' θ) else 0
  L := fun k => if hk : k.val < n then sliceVField μ (D''.L ⟨k.val, hk⟩) θ else 0
  c := fun k => if hk : k.val < n then D''.c ⟨k.val, hk⟩ else 0
  w := fun k => if hk : k.val < n then restrictWord (μ - 1) (D''.w ⟨k.val, hk⟩) else []
  useIm := fun k => if hk : k.val < n then D''.useIm ⟨k.val, hk⟩ else false

/-- [c84:aux:W3-def-slice] The slice system data `ℬ^θ` / `ℬ_ν(θ)` on `ℂ^{μ-1}` at parameter
`θ ∈ ℂ` (Catlin 1984, p. 569), with defining functions `s^θ_k(ζ') = ρ_k(Ψ(ζ', θ, 0))` and
`(1,0)` fields `L^θ_k = ((dΨ⁻¹) L'_k)|_{ℂ^{μ-1}_θ}` (`2 ≤ k ≤ μ - 1`). -/
noncomputable def sliceSystem {n : ℕ} (μ : ℕ) (Ψ : Cn n → Cn n) (D' : BoundaryData n)
    (θ : ℂ) : BoundaryData (μ - 1) :=
  sliceBoundaryData μ (D'.pullback Ψ) θ

theorem sliceSystem_def (μ : ℕ) (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ) :
    sliceSystem μ Ψ D' θ = sliceBoundaryData μ (D'.pullback Ψ) θ := rfl

@[simp] theorem sliceSystem_r_of_lt {μ : ℕ} (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ)
    {k : Fin (μ - 1)} (hk : k.val < n) (ζ' : Cn (μ - 1)) :
    (sliceSystem μ Ψ D' θ).r k ζ' = D'.r ⟨k.val, hk⟩ (Ψ (sliceEmbed μ ζ' θ)) := by
  simp [sliceSystem, sliceBoundaryData, hk]

@[simp] theorem sliceSystem_L_of_lt {μ : ℕ} (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ)
    {k : Fin (μ - 1)} (hk : k.val < n) :
    (sliceSystem μ Ψ D' θ).L k = sliceVField μ (VField.pullback Ψ (D'.L ⟨k.val, hk⟩)) θ := by
  simp [sliceSystem, sliceBoundaryData, hk]

@[simp] theorem sliceSystem_c_of_lt {μ : ℕ} (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ)
    {k : Fin (μ - 1)} (hk : k.val < n) :
    (sliceSystem μ Ψ D' θ).c k = D'.c ⟨k.val, hk⟩ := by
  simp [sliceSystem, sliceBoundaryData, hk]

@[simp] theorem sliceSystem_w_of_lt {μ : ℕ} (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ)
    {k : Fin (μ - 1)} (hk : k.val < n) :
    (sliceSystem μ Ψ D' θ).w k = restrictWord (μ - 1) (D'.w ⟨k.val, hk⟩) := by
  simp [sliceSystem, sliceBoundaryData, hk]

@[simp] theorem sliceSystem_useIm_of_lt {μ : ℕ} (Ψ : Cn n → Cn n) (D' : BoundaryData n) (θ : ℂ)
    {k : Fin (μ - 1)} (hk : k.val < n) :
    (sliceSystem μ Ψ D' θ).useIm k = D'.useIm ⟨k.val, hk⟩ := by
  simp [sliceSystem, sliceBoundaryData, hk]

/-! ## 4. `1`-parameter family `sliceParamData` and polynomial lift `slicePolyParam` -/

/-- `1`-parameter family raw data `ℬ_ν` on `ℂ^{μ-1} × ℂ` (`Cn (μ - 1) × Cn 1`) whose slice at
`θVec : Cn 1` is `sliceSystem μ Ψ D' (θVec 0)` (`c84:aux:W3-family`). -/
noncomputable def sliceParamData {n : ℕ} (μ : ℕ) (Ψ : Cn n → Cn n) (D' : BoundaryData n) :
    ParamData (μ - 1) 1 where
  r := fun k x => (sliceSystem μ Ψ D' (x.2 0)).r k x.1
  L := fun k x => (sliceSystem μ Ψ D' (x.2 0)).L k x.1
  c := fun θVec => (sliceSystem μ Ψ D' (θVec 0)).c
  w := fun θVec => (sliceSystem μ Ψ D' (θVec 0)).w
  useIm := fun θVec => (sliceSystem μ Ψ D' (θVec 0)).useIm

@[simp] theorem sliceData_sliceParamData (μ : ℕ) (Ψ : Cn n → Cn n) (D' : BoundaryData n)
    (θVec : Cn 1) :
    (sliceParamData μ Ψ D').sliceData θVec = sliceSystem μ Ψ D' (θVec 0) := rfl

/-- Variable substitution sending `z_j ↦ z_j` (`j < μ - 1`), `z_{μ-1} ↦ θ_0`, and `z_j ↦ 0`
(`j ≥ μ`), and similarly for barred variables. -/
noncomputable def slicePolyVar {n : ℕ} (μ : ℕ) : Fin n ⊕ Fin n → Poly (Fin (μ - 1) ⊕ Fin 1)
  | Sum.inl j =>
      if hj : j.val < μ - 1 then Poly.z (Sum.inl ⟨j.val, hj⟩)
      else if j.val + 1 = μ then Poly.z (Sum.inr 0)
      else 0
  | Sum.inr j =>
      if hj : j.val < μ - 1 then Poly.zbar (Sum.inl ⟨j.val, hj⟩)
      else if j.val + 1 = μ then Poly.zbar (Sum.inr 0)
      else 0

/-- Algebra homomorphism `ℂ[z, z̄] →ₐ[ℂ] ℂ[ζ', ζ̄', θ, θ̄]` restricting a formal polynomial on `ℂⁿ`
to `(ζ', θ, 0)` on `ℂ^{μ-1} × ℂ` (`c84:aux:W3-family`). -/
noncomputable def slicePolyParam {n : ℕ} (μ : ℕ) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin (μ - 1) ⊕ Fin 1) :=
  MvPolynomial.aeval (slicePolyVar μ)

theorem toFnParam_slicePolyParam (μ : ℕ) (P : Poly (Fin n)) (x : Cn (μ - 1) × Cn 1) :
    Poly.toFnParam (slicePolyParam μ P) x = Poly.toFn P (sliceEmbed μ x.1 (x.2 0)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [slicePolyParam, Poly.toFnParam, Poly.toFn, Poly.zeval]
  | add p q hp hq =>
      change Poly.zeval (slicePolyParam μ (p + q)) _ = Poly.zeval (p + q) _
      rw [map_add, Poly.zeval_add, Poly.zeval_add]
      exact congrArg₂ (· + ·) hp hq
  | mul_X p s hp =>
      have hX : slicePolyParam μ (MvPolynomial.X s) = slicePolyVar μ s := MvPolynomial.aeval_X _ s
      change Poly.zeval (slicePolyParam μ (p * MvPolynomial.X s)) _ =
        Poly.zeval (p * MvPolynomial.X s) _
      rw [map_mul, hX, Poly.zeval_mul, Poly.zeval_mul]
      refine congrArg₂ (· * ·) hp ?_
      cases s with
      | inl j =>
          change Poly.zeval (slicePolyVar μ (Sum.inl j)) _ = Poly.zeval (Poly.z j) _
          rw [Poly.zeval_z]
          by_cases hj : j.val < μ - 1
          · simp [slicePolyVar, hj]
          · by_cases hm : j.val + 1 = μ
            · simp [slicePolyVar, hj, hm, sliceEmbed]
            · simp [slicePolyVar, hj, hm, sliceEmbed, Poly.zeval]
      | inr j =>
          change Poly.zeval (slicePolyVar μ (Sum.inr j)) _ = Poly.zeval (Poly.zbar j) _
          rw [Poly.zeval_zbar]
          by_cases hj : j.val < μ - 1
          · simp [slicePolyVar, hj]
          · by_cases hm : j.val + 1 = μ
            · simp [slicePolyVar, hj, hm, sliceEmbed]
            · simp [slicePolyVar, hj, hm, sliceEmbed, Poly.zeval]

private theorem isWeightedHomogeneous_one_zero {σ : Type*} (w : σ → ℝ) :
    MvPolynomial.IsWeightedHomogeneous w (1 : MvPolynomial σ ℂ) 0 := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_one] at hd
  by_cases hd0 : 0 = d
  · subst hd0
    simp
  · simp [hd0] at hd

private theorem isWeightedHomogeneous_pow {σ : Type*} {w : σ → ℝ} {p : MvPolynomial σ ℂ}
    {m : ℝ} (hp : MvPolynomial.IsWeightedHomogeneous w p m) :
    ∀ k : ℕ, MvPolynomial.IsWeightedHomogeneous w (p ^ k) (k • m)
  | 0 => by
      rw [pow_zero, zero_smul]
      exact isWeightedHomogeneous_one_zero w
  | k + 1 => by
      rw [pow_succ, add_smul, one_smul]
      exact (isWeightedHomogeneous_pow hp k).mul hp

private theorem slicePolyVar_isHomog {μ : ℕ} (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    {recip : Fin n → ℝ} (s : Fin n ⊕ Fin n) :
    MvPolynomial.IsWeightedHomogeneous
      (Sum.elim
        (paramWt (N := 1) (fun i : Fin (μ - 1) => recip ⟨i.val, by omega⟩)
          (recip ⟨μ - 1, by omega⟩)⁻¹)
        (paramWt (N := 1) (fun i : Fin (μ - 1) => recip ⟨i.val, by omega⟩)
          (recip ⟨μ - 1, by omega⟩)⁻¹))
      (slicePolyVar μ s) (Sum.elim recip recip s) := by
  let wP := Sum.elim
    (paramWt (N := 1) (fun i : Fin (μ - 1) => recip ⟨i.val, by omega⟩)
      (recip ⟨μ - 1, by omega⟩)⁻¹)
    (paramWt (N := 1) (fun i : Fin (μ - 1) => recip ⟨i.val, by omega⟩)
      (recip ⟨μ - 1, by omega⟩)⁻¹)
  cases s with
  | inl j =>
      by_cases hj : j.val < μ - 1
      · simp only [slicePolyVar, hj, ↓reduceDIte, Poly.z]
        have hX := MvPolynomial.isWeightedHomogeneous_X ℂ wP (Sum.inl (Sum.inl ⟨j.val, hj⟩))
        have hw : wP (Sum.inl (Sum.inl ⟨j.val, hj⟩)) = recip j := by
          have hj_eq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
          simp [wP, paramWt, hj_eq]
        rwa [hw] at hX
      · by_cases hm : j.val + 1 = μ
        · simp only [slicePolyVar, hj, hm, ↓reduceDIte, ↓reduceIte, Poly.z]
          have hX := MvPolynomial.isWeightedHomogeneous_X ℂ wP (Sum.inl (Sum.inr 0))
          have hw : wP (Sum.inl (Sum.inr 0)) = recip j := by
            have hj_eq : (⟨μ - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            simp [wP, paramWt, hj_eq]
          rwa [hw] at hX
        · simp only [slicePolyVar, hj, hm, ↓reduceDIte, ↓reduceIte]
          exact MvPolynomial.isWeightedHomogeneous_zero ℂ wP (recip j)
  | inr j =>
      by_cases hj : j.val < μ - 1
      · simp only [slicePolyVar, hj, ↓reduceDIte, Poly.zbar]
        have hX := MvPolynomial.isWeightedHomogeneous_X ℂ wP (Sum.inr (Sum.inl ⟨j.val, hj⟩))
        have hw : wP (Sum.inr (Sum.inl ⟨j.val, hj⟩)) = recip j := by
          have hj_eq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
          simp [wP, paramWt, hj_eq]
        rwa [hw] at hX
      · by_cases hm : j.val + 1 = μ
        · simp only [slicePolyVar, hj, hm, ↓reduceDIte, ↓reduceIte, Poly.zbar]
          have hX := MvPolynomial.isWeightedHomogeneous_X ℂ wP (Sum.inr (Sum.inr 0))
          have hw : wP (Sum.inr (Sum.inr 0)) = recip j := by
            have hj_eq : (⟨μ - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            simp [wP, paramWt, hj_eq]
          rwa [hw] at hX
        · simp only [slicePolyVar, hj, hm, ↓reduceDIte, ↓reduceIte]
          exact MvPolynomial.isWeightedHomogeneous_zero ℂ wP (recip j)

/-- Weighted homogeneity preservation of `slicePolyParam` (`c84:aux:W3-family` (a)): if
`P ∈ Hclass recip τ` on `ℂⁿ`, then `slicePolyParam μ P` belongs to `HclassParam` for
`Λ* = (λ_1, …, λ_{μ-1}; λ_μ)` (where `ε = λ_μ = (recip ⟨μ - 1, _⟩)⁻¹`). -/
theorem slicePolyParam_mem_HclassParam {μ : ℕ} (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    {recip : Fin n → ℝ} {τ : ℝ}
    {P : Poly (Fin n)} (hP : P ∈ Hclass recip τ) :
    slicePolyParam μ P ∈ HclassParam (N := 1)
      (fun i : Fin (μ - 1) => recip ⟨i.val, by omega⟩)
      (recip ⟨μ - 1, by omega⟩)⁻¹ τ := by
  classical
  let μ' : Fin (μ - 1) → ℝ := fun i => recip ⟨i.val, by omega⟩
  let ε : ℝ := (recip ⟨μ - 1, by omega⟩)⁻¹
  have hmono : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
      slicePolyParam μ (MvPolynomial.monomial d 1) ∈
        HclassParam (N := 1) μ' ε (Finsupp.weight (Sum.elim recip recip) d) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
        have h1 : MvPolynomial.monomial (0 : (Fin n ⊕ Fin n) →₀ ℕ) (1 : ℂ) = 1 := by
          simp [MvPolynomial.monomial_zero']
        rw [h1, map_one, map_zero]
        exact isWeightedHomogeneous_one_zero _
    | @single_add s a d' hs ha ih =>
        have hmul : MvPolynomial.monomial (Finsupp.single s a + d') (1 : ℂ) =
            (MvPolynomial.X s) ^ a * MvPolynomial.monomial d' 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        have hwt_add : Finsupp.weight (Sum.elim recip recip) (Finsupp.single s a + d') =
            a • Sum.elim recip recip s + Finsupp.weight (Sum.elim recip recip) d' := by
          rw [map_add, Finsupp.weight_apply (Sum.elim recip recip) (Finsupp.single s a),
            Finsupp.sum_single_index (h := fun i (c : ℕ) => c • Sum.elim recip recip i)
              (zero_smul ℕ (Sum.elim recip recip s))]
        rw [hmul, map_mul, map_pow,
          show slicePolyParam μ (MvPolynomial.X s) = slicePolyVar μ s from MvPolynomial.aeval_X _ s,
          hwt_add]
        exact HclassParam.mul
          (isWeightedHomogeneous_pow (slicePolyVar_isHomog hμ1 hμn s) a) ih
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (fun q => q ∈ HclassParam (N := 1) μ' ε τ)
    (fun _ _ => HclassParam.add) (zero_mem_HclassParam μ' ε τ) fun d hd => ?_
  have hd_wt : Finsupp.weight (Sum.elim recip recip) d = τ :=
    hP (MvPolynomial.mem_support_iff.mp hd)
  have hcmul : MvPolynomial.monomial d (P.coeff d) =
      (P.coeff d) • MvPolynomial.monomial d (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hcmul, map_smul, ← hd_wt]
  exact HclassParam.smul (P.coeff d) (hmono d)

end Catlin.C84.W3

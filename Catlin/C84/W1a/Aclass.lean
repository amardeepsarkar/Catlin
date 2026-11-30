import Mathlib
import Catlin.C84.W1a.GermConvention
import Catlin.C84.W1a.Weight

/-!
# Catlin.C84.W1a.Aclass

Weighted vanishing classes `𝒜(t; Λ)`, `𝒱(w; Λ)`, and `𝒱^{1,0}(w; Λ)` (blueprint `c84:def:A-class`,
Catlin 1984 (3.1), p. 538 and Lemma 4.1, p. 543).

* Parameterized by reciprocal weights `μ : Fin n → ℝ` (`μ_i = 1 / λ_i`, `0` when `λ_i = ∞`),
  matching `Catlin.wt` and `Catlin.Poly.IsHomog` so both `Weight n` (`Λ.recip`) and real weights
  in chapter W2 compose directly.
* Smoothness near `0` uses `Catlin.SmoothNear` (`∃ U, IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U`),
  not `ContDiffAt`.
* Pure `(1,0)` fields use `VField n` (`Vclass10`) rather than `{Z : CVField n | Z.IsHol}`,
  avoiding reading junk values outside the open neighbourhood of `0` (`core-audit.md` §3.1).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:def:A-class] The weighted vanishing class `𝒜(t; Λ)` of smooth complex functions near
`0 ∈ ℂⁿ` whose Wirtinger derivatives `D^α D̄^β f(0)` vanish whenever `wt_μ(α, β) < t`
(`μ_i = 1 / λ_i`). -/
def Aclass (μ : Fin n → ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  {f | SmoothNear f 0 ∧ ∀ α β : Fin n → ℕ, wt μ α β < t → wirt α β f 0 = 0}

/-- The class `𝒱(w; Λ)` of smooth complex vector fields `Z` near `0` of weight shift `w`:
`Z^k, Z^{k̄} ∈ 𝒜(1/λ_k − w; Λ)` for all `k : Fin n` (`c84:def:A-class` (2)). -/
def Vclass (μ : Fin n → ℝ) (w : ℝ) : Set (CVField n) :=
  {Z | ∀ k : Fin n, Z.coeff k ∈ Aclass μ (μ k - w) ∧ Z.coeffBar k ∈ Aclass μ (μ k - w)}

/-- The class `𝒱^{1,0}(w; Λ)` of smooth `(1,0)` vector fields `L = ∑ a_k ∂_{z_k}` near `0` with
`a_k ∈ 𝒜(1/λ_k − w; Λ)` for all `k : Fin n` (`c84:def:A-class` (2)). -/
def Vclass10 (μ : Fin n → ℝ) (w : ℝ) : Set (VField n) :=
  {L | ∀ k : Fin n, L.coeff k ∈ Aclass μ (μ k - w)}

/-- Translated class `𝒜(t; Λ)` at a general base point `z₀ ∈ ℂⁿ` (`c84:def:A-class` (3)). -/
def AclassAt (μ : Fin n → ℝ) (t : ℝ) (z₀ : Cn n) : Set (Cn n → ℂ) :=
  {f | (fun z => f (z₀ + z)) ∈ Aclass μ t}

/-- Translated class `𝒱(w; Λ)` at a general base point `z₀ ∈ ℂⁿ`. -/
def VclassAt (μ : Fin n → ℝ) (w : ℝ) (z₀ : Cn n) : Set (CVField n) :=
  {Z | ∀ k : Fin n, Z.coeff k ∈ AclassAt μ (μ k - w) z₀ ∧ Z.coeffBar k ∈ AclassAt μ (μ k - w) z₀}

/-- Translated class `𝒱^{1,0}(w; Λ)` at a general base point `z₀ ∈ ℂⁿ`. -/
def Vclass10At (μ : Fin n → ℝ) (w : ℝ) (z₀ : Cn n) : Set (VField n) :=
  {L | ∀ k : Fin n, L.coeff k ∈ AclassAt μ (μ k - w) z₀}

/-- Convenience abbreviation `Λ.aclass t = Aclass Λ.recip t` for `Λ : Weight n`. -/
noncomputable abbrev Weight.aclass (Λ : Weight n) (t : ℝ) : Set (Cn n → ℂ) :=
  Aclass Λ.recip t

/-- Convenience abbreviation `Λ.vclass w = Vclass Λ.recip w` for `Λ : Weight n`. -/
noncomputable abbrev Weight.vclass (Λ : Weight n) (w : ℝ) : Set (CVField n) :=
  Vclass Λ.recip w

/-- Convenience abbreviation `Λ.vclass10 w = Vclass10 Λ.recip w` for `Λ : Weight n`. -/
noncomputable abbrev Weight.vclass10 (Λ : Weight n) (w : ℝ) : Set (VField n) :=
  Vclass10 Λ.recip w

section API

theorem mem_Aclass_iff {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ} :
    f ∈ Aclass μ t ↔ SmoothNear f 0 ∧ ∀ α β : Fin n → ℕ, wt μ α β < t → wirt α β f 0 = 0 :=
  Iff.rfl

@[simp] theorem AclassAt_zero (μ : Fin n → ℝ) (t : ℝ) :
    AclassAt μ t (0 : Cn n) = Aclass μ t := by
  ext f
  simp [AclassAt]

theorem Aclass.mono {μ : Fin n → ℝ} {t' t : ℝ} (htt' : t' ≤ t) :
    Aclass μ t ⊆ Aclass μ t' := by
  intro f hf
  exact ⟨hf.1, fun α β hlt => hf.2 α β (lt_of_lt_of_le hlt htt')⟩

theorem mem_Aclass_of_nonpos {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : ℝ} (ht : t ≤ 0)
    {f : Cn n → ℂ} (hf : SmoothNear f 0) : f ∈ Aclass μ t := by
  refine ⟨hf, fun α β hlt => ?_⟩
  exact False.elim (not_lt_of_ge (le_trans ht (wt_nonneg hμ α β)) hlt)

theorem Aclass.eval_zero_eq_zero {μ : Fin n → ℝ} {t : ℝ} (ht : 0 < t) {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : f 0 = 0 := by
  have h := hf.2 0 0 (by simpa using ht)
  simpa using h

theorem zero_mem_Aclass (μ : Fin n → ℝ) (t : ℝ) : (0 : Cn n → ℂ) ∈ Aclass μ t := by
  refine ⟨SmoothNear.of_contDiff contDiff_const 0, fun α β _ => ?_⟩
  have hzero : ∀ (m : ℕ) (e : Fin m → Cn n) (γ : Fin m → ℕ)
      (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ v, D v 0 = 0),
      (List.finRange m).foldr (fun j g => (D (e j))^[γ j] g) (0 : Cn n → ℂ) = 0 := by
    intro m e γ D hD
    have hiter : ∀ (v : Cn n) (k : ℕ), (D v)^[k] (0 : Cn n → ℂ) = 0 := by
      intro v k
      induction k with
      | zero => rfl
      | succ k ih => simp [ih, hD v]
    induction List.finRange m with
    | nil => rfl
    | cons j l ih => simp [ih, hiter]
  have hdz0 : ∀ v : Cn n, dzDir v (0 : Cn n → ℂ) = 0 := by
    intro v; funext x; simp [dzDir]
  have hdzb0 : ∀ v : Cn n, dzbarDir v (0 : Cn n → ℂ) = 0 := by
    intro v; funext x; simp [dzbarDir]
  change wirtDir (fun j => Cn.e j) α β (0 : Cn n → ℂ) 0 = 0
  unfold wirtDir
  rw [hzero n _ β dzbarDir hdzb0, hzero n _ α dzDir hdz0]
  rfl

/-- `𝒜(t; Λ)` depends only on the `nhds 0` germ of a smooth function near `0`. -/
theorem Aclass.congr_of_eventuallyEq {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hfg : f =ᶠ[nhds 0] g) (hg : SmoothNear g 0) (hf : f ∈ Aclass μ t) :
    g ∈ Aclass μ t :=
  ⟨hg, fun α β hlt => (wirt_congr_of_eventuallyEq α β hfg).symm.trans (hf.2 α β hlt)⟩

/-- Every `L ∈ 𝒱^{1,0}(w; Λ)` is smooth on a common open neighbourhood of `0`. -/
theorem Vclass10.smoothNear {μ : Fin n → ℝ} {w : ℝ} {L : VField n}
    (hL : L ∈ Vclass10 μ w) : SmoothNear L 0 := by
  choose U hUopen h0U hUsmooth using fun k : Fin n => (hL k).1
  refine ⟨⋂ k : Fin n, U k, isOpen_iInter_of_finite hUopen, Set.mem_iInter.mpr h0U, ?_⟩
  rw [VField.contDiffOn_iff_coeff]
  exact fun k => (hUsmooth k).mono (Set.iInter_subset U k)

/-- Every `Z ∈ 𝒱(w; Λ)` is smooth on a common open neighbourhood of `0`. -/
theorem Vclass.cvfieldSmoothNear {μ : Fin n → ℝ} {w : ℝ} {Z : CVField n}
    (hZ : Z ∈ Vclass μ w) : CVFieldSmoothNear Z 0 := by
  rw [cvfieldSmoothNear_iff]
  constructor
  · exact Vclass10.smoothNear fun k => (hZ k).1
  · choose U hUopen h0U hUsmooth using fun k : Fin n => (hZ k).2.1
    refine ⟨⋂ k : Fin n, U k, isOpen_iInter_of_finite hUopen, Set.mem_iInter.mpr h0U, ?_⟩
    rw [VField.contDiffOn_iff_coeff]
    intro k
    have hc : (Z.bar.coeff k) = fun z => conj (Z.coeffBar k z) := by
      funext z
      simp [CVField.coeffBar, VField.coeff]
    rw [hc]
    exact Complex.conjCLE.contDiff.comp_contDiffOn ((hUsmooth k).mono (Set.iInter_subset U k))

@[simp] theorem ofHol_mem_Vclass_iff {μ : Fin n → ℝ} {w : ℝ} {L : VField n} :
    CVField.ofHol L ∈ Vclass μ w ↔ L ∈ Vclass10 μ w := by
  constructor
  · intro h k
    exact (h k).1
  · intro h k
    refine ⟨h k, ?_⟩
    have h0 : (CVField.ofHol L).coeffBar k = 0 := by
      funext z
      simp [CVField.coeffBar]
    rw [h0]
    exact zero_mem_Aclass μ (μ k - w)

theorem Vclass.mono {μ : Fin n → ℝ} {w w' : ℝ} (hw : w ≤ w') :
    Vclass μ w ⊆ Vclass μ w' := fun _ hZ k =>
  ⟨Aclass.mono (by linarith) (hZ k).1, Aclass.mono (by linarith) (hZ k).2⟩

theorem Vclass10.mono {μ : Fin n → ℝ} {w w' : ℝ} (hw : w ≤ w') :
    Vclass10 μ w ⊆ Vclass10 μ w' := fun _ hL k =>
  Aclass.mono (by linarith) (hL k)

end API

end Catlin.C84

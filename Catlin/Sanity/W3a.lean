import Mathlib
import Catlin.Sanity.W1a
import Catlin.C84.W3a.OrbitM

/-!
# Catlin.Sanity.W3a

End-to-end non-vacuity and sign/index/curvature sanity checks for `Catlin.C84.W3a.OrbitM`
(blueprint `c84:conv:W3-codim1`, `c84:lem:7.1`, and `c84:aux:W3-def-M`):

1. **Flat `m = 2` model (`p = 0, v = 1, n = 2`, standard `(T2)` weight `Λ = (1, 4) ∈ Γ_2`):**
   * `flatL2 = ∂_{z_2}` satisfies `IsCodimOneField weight14.recip flatL2`.
   * `[X_3, X_4] = 0`, `orbitDim flatL2 = 2`, `orbitIdx weight14.recip flatL2 = {2, 3}`
     (1-based `{3, 4}`), and `orbitM weight14.recip flatL2 = {z ∈ ℂ² : z_1 = 0}` (the `z_2`-axis
     `A_2`, matching Lemma 7.4).

2. **Curved `m = 3` Heisenberg / Siegel model (`r₁(z_1, z_2) = 2 Re z_1 + ‖z_2‖²`, `Λ = (1, 2)`):**
   * `siegelL2 = -z̄_2 ∂_{z_1} + ∂_{z_2}` satisfies `IsCodimOneField weight12.recip siegelL2` and
     `IsCodimOneTField` for `siegelBS.toBoundaryData`.
   * Non-vanishing Lie bracket `[X_3, X_4] = -2 ∂_{x_2} ≠ 0` (`X_3 = 2 Re L_2`, `X_4 = -2 Im L_2`),
     while all brackets of length `≥ 3` vanish; `orbitDim siegelL2 = 3 > 2`.
   * Explicit curved `OrbitData` witness with `I = {1, 2, 3}` (1-based `{2, 3, 4}`), quadratic
     homogeneous coordinate polynomial `h_1(x) = -½(x_3² + x_4²) ∈ ℋ(1; Λ')`, and polynomial-module
     frame fields `Z_2 = -½[X_3, X_4]`, `Z_3 = X_3 + ½ x_4 [X_3, X_4]`,
     `Z_4 = X_4 - ½ x_3 [X_3, X_4]`.
   * Exact identification `orbitIdx weight12.recip siegelL2 = {1, 2, 3}` and
     `orbitM weight12.recip siegelL2 = {z ∈ ℂ² : siegelR1 z = 0}`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C84.W3 Catlin.Sanity.W1a

namespace Catlin.Sanity.W3a

/-! ## Helper lemmas on `ℂ²` (`Fin (2 * 2)`) and constant-coefficient brackets -/

@[simp] private theorem realCoord2_0 (z : Cn 2) : realCoord 0 z = (z 0).re := rfl
@[simp] private theorem realCoord2_1 (z : Cn 2) : realCoord 1 z = (z 0).im := rfl
@[simp] private theorem realCoord2_2 (z : Cn 2) : realCoord 2 z = (z 1).re := rfl
@[simp] private theorem realCoord2_3 (z : Cn 2) : realCoord 3 z = (z 1).im := rfl

private theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  have := k.isLt; omega

private theorem fin4_cases (q : Fin (2 * 2)) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  rcases q with ⟨v, hv⟩
  have h0 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h0 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem dz_const_fn {m : ℕ} (j : Fin m) (c : ℂ) (z : Cn m) :
    dz j (fun _ : Cn m => c) z = 0 := by
  simp [dz, dzDir]

private theorem dzbar_const_fn {m : ℕ} (j : Fin m) (c : ℂ) (z : Cn m) :
    dzbar j (fun _ : Cn m => c) z = 0 := by
  simp [dzbar, dzbarDir]

private theorem apply_const_fn {m : ℕ} (Z : CVField m) (c : ℂ) (z : Cn m) :
    Z.apply (fun _ : Cn m => c) z = 0 := by
  simp [CVField.apply, VField.apply_def, VField.applyBar_def, dz_const_fn, dzbar_const_fn]

private theorem bracket_zeroCVField_right {m : ℕ} (X : CVField m) :
    X.bracket (zeroCVField (n := m)) = zeroCVField := by
  have hc0 : ∀ k : Fin m, (0 : VField m).coeff k = fun _ => 0 := fun _ => rfl
  have happ0 : ∀ (f : Cn m → ℂ) (z : Cn m), (zeroCVField (n := m)).apply f z = 0 := fun f z => by
    simp [zeroCVField, CVField.apply, VField.apply_def, VField.applyBar_def]
  have hconj0 : (zeroCVField (n := m)).conjugate = zeroCVField := rfl
  ext z k
  · change X.apply ((0 : VField m).coeff k) z -
        (zeroCVField (n := m)).apply (X.hol.coeff k) z = 0
    rw [hc0 k, apply_const_fn, happ0, sub_zero]
  · change X.conjugate.apply ((0 : VField m).coeff k) z -
        (zeroCVField (n := m)).conjugate.apply (X.bar.coeff k) z = 0
    rw [hc0 k, hconj0, apply_const_fn, happ0, sub_zero]

private theorem bracket_self_eq_zero {m : ℕ} (X : CVField m) :
    X.bracket X = zeroCVField := by
  ext z k <;> simp [CVField.bracket, zeroCVField]

private theorem poly_one_mem_Hclass {m : ℕ} (μ : Fin m → ℝ) :
    (1 : Poly (Fin m)) ∈ Hclass μ 0 := by
  rw [mem_Hclass_iff]
  intro α β hne
  have h0 : α = 0 ∧ β = 0 := by
    by_contra hnot
    apply hne
    simp only [Poly.zcoeff, MvPolynomial.coeff_one]
    have hbi : (0 : (Fin m ⊕ Fin m) →₀ ℕ) ≠ Poly.biIdx α β := by
      intro he
      apply hnot
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl i)) he.symm
      · simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr i)) he.symm
    simp [hbi]
  rcases h0 with ⟨rfl, rfl⟩
  simp [wt]

/-! ## 1. Flat `m = 2` example (`Λ = (1, 4) ∈ Γ_2`, `L_2 = ∂_{z_2}`) -/

/-- Standard `(T2)` weight `Λ = (1, 4) ∈ Γ_2` (`λ_1 = 1`, `λ_2 = 4 ≥ 3`). -/
noncomputable def weight14 : Weight 2 where
  val := fun k => if k.val = 0 then 1 else ((4 : ℝ) : WithTop ℝ)
  one_le i := by
    rcases fin2_cases i with rfl | rfl
    · simp
    · simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> simp_all
  adm k := by
    rcases fin2_cases k with rfl | rfl
    · right
      refine ⟨![1, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]
      simp
    · right
      refine ⟨![0, 4], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 2)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]
      have h4 : wtRecip (4 : WithTop ℝ) = (4 : ℝ)⁻¹ := rfl
      simp [h4]

@[simp] private theorem wtRecip_four : wtRecip (4 : WithTop ℝ) = (4 : ℝ)⁻¹ := rfl

@[simp] theorem weight14_zero : weight14 0 = 1 := rfl

@[simp] theorem weight14_one : weight14 1 = ((4 : ℝ) : WithTop ℝ) := rfl

theorem weight14_recip_zero : weight14.recip 0 = 1 := by simp

theorem weight14_recip_one : weight14.recip 1 = (4 : ℝ)⁻¹ := by simp

/-- Constant coordinate `(1,0)` field `L_2 = ∂_{z_2}` on `ℂ²`. -/
noncomputable def flatL2 : VField 2 :=
  VField.coord 1

theorem isCodimOneField_flatL2 : IsCodimOneField weight14.recip flatL2 where
  hn := by decide
  μ_pos j := by
    rcases fin2_cases j with rfl | rfl
    · rw [weight14_recip_zero]; norm_num
    · rw [weight14_recip_one]; norm_num
  μ_anti := Weight.antitone_recip weight14
  L_homog k := by
    rcases fin2_cases k with rfl | rfl
    · refine ⟨0, zero_mem_Hclass _ _, ?_⟩
      funext z
      simp [flatL2, VField.coord, VField.coeff, Poly.toFn, Poly.zeval]
    · have hsub : weight14.recip 1 - weight14.recip ⟨2 - 1, by decide⟩ = 0 := by
        change weight14.recip 1 - weight14.recip 1 = 0
        ring
      rw [hsub]
      refine ⟨1, poly_one_mem_Hclass _, ?_⟩
      funext z
      simp [flatL2, VField.coord, VField.coeff, Poly.toFn, Poly.zeval]
  L_zero := rfl

theorem bracket_flatL2_eq_zero (X Y : CVField 2)
    (hX : X = fieldX1 flatL2 ∨ X = fieldX2 flatL2)
    (hY : Y = fieldX1 flatL2 ∨ Y = fieldX2 flatL2) :
    X.bracket Y = zeroCVField := by
  have hconstX : ∃ c : Fin 2 → ℂ, ∀ k z, X.hol.coeff k z = c k ∧ X.bar.coeff k z = c k := by
    rcases hX with rfl | rfl
    · exact ⟨fun k => Cn.e (1 : Fin 2) k, fun k z => ⟨rfl, rfl⟩⟩
    · exact ⟨fun k => (Complex.I • Cn.e (1 : Fin 2) : Cn 2) k, fun k z => ⟨rfl, rfl⟩⟩
  have hconstY : ∃ d : Fin 2 → ℂ, ∀ k z, Y.hol.coeff k z = d k ∧ Y.bar.coeff k z = d k := by
    rcases hY with rfl | rfl
    · exact ⟨fun k => Cn.e (1 : Fin 2) k, fun k z => ⟨rfl, rfl⟩⟩
    · exact ⟨fun k => (Complex.I • Cn.e (1 : Fin 2) : Cn 2) k, fun k z => ⟨rfl, rfl⟩⟩
  rcases hconstX with ⟨c, hc⟩
  rcases hconstY with ⟨d, hd⟩
  ext z k
  · have hYc : Y.hol.coeff k = fun _ => d k := funext fun w => (hd k w).1
    have hXc : X.hol.coeff k = fun _ => c k := funext fun w => (hc k w).1
    simp [CVField.bracket, hYc, hXc, apply_const_fn, zeroCVField]
  · have hYc : Y.bar.coeff k = fun _ => d k := funext fun w => (hd k w).2
    have hXc : X.bar.coeff k = fun _ => c k := funext fun w => (hc k w).2
    simp [CVField.bracket, hYc, hXc, apply_const_fn, zeroCVField]

theorem mem_rightBrackets_flatL2 {B : CVField 2}
    (hB : B ∈ rightBrackets {fieldX1 flatL2, fieldX2 flatL2}) :
    B = fieldX1 flatL2 ∨ B = fieldX2 flatL2 ∨ B = zeroCVField := by
  refine rightBrackets_ind
    (P := fun B => B = fieldX1 flatL2 ∨ B = fieldX2 flatL2 ∨ B = zeroCVField)
    (fun Y hY => ?_) (fun X hX B' _ ih => ?_) B hB
  · rcases hY with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right; right
    rcases ih with rfl | rfl | rfl
    · exact bracket_flatL2_eq_zero X (fieldX1 flatL2) hX (Or.inl rfl)
    · exact bracket_flatL2_eq_zero X (fieldX2 flatL2) hX (Or.inr rfl)
    · exact bracket_zeroCVField_right X

theorem orbitDim_flatL2 : orbitDim flatL2 = 2 := by
  apply le_antisymm _ isCodimOneField_flatL2.two_le_orbitDim
  let v : Fin 2 → Cn 2 := ![((fieldX1 flatL2).hol 0), ((fieldX2 flatL2).hol 0)]
  have hsub : bracketSpanAt flatL2 0 ≤ Submodule.span ℝ (Set.range v) := by
    rw [bracketSpanAt, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    rcases mem_rightBrackets_flatL2 hB with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.zero_mem _
  calc orbitDim flatL2
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := Submodule.finrank_mono hsub
    _ = 2 := (finrank_span_eq_card isCodimOneField_flatL2.linearIndependent_fieldX_zero).trans
        (Fintype.card_fin 2)

/-- Explicit polynomial tuple `hPoly = ![0, 0, X_2, X_3]` parametrizing the `z_2`-axis `{z_1 = 0}`. -/
noncomputable def flatHPoly : Fin (2 * 2) → MvPolynomial (Fin (2 * 2)) ℝ
  | 0 => 0
  | 1 => 0
  | 2 => MvPolynomial.X 2
  | 3 => MvPolynomial.X 3

private theorem flatHPoly_vars (q : Fin (2 * 2)) :
    (flatHPoly q).vars ⊆ ({2, 3} : Finset (Fin (2 * 2))) := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · simp [flatHPoly]
  · simp [flatHPoly]
  · simp [flatHPoly, MvPolynomial.vars_X]
  · simp [flatHPoly, MvPolynomial.vars_X]

private theorem flatHPoly_id (i : Fin (2 * 2)) (hi : i ∈ ({2, 3} : Finset (Fin (2 * 2)))) :
    flatHPoly i = MvPolynomial.X i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp_all [flatHPoly]

theorem range_flatHPoly_eq :
    Set.range (polyRealMap flatHPoly) = {z : Cn 2 | z 0 = 0} := by
  rw [range_polyRealMap_eq_graph flatHPoly_vars flatHPoly_id]
  ext z
  constructor
  · intro h
    apply Complex.ext
    · simpa [flatHPoly] using h 0 (by decide)
    · simpa [flatHPoly] using h 1 (by decide)
  · intro hz0 q hq
    change z 0 = 0 at hz0
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · simp [flatHPoly, hz0]
    · simp [flatHPoly, hz0]
    · exact absurd (by decide) hq
    · exact absurd (by decide) hq

private theorem mem_realTangent_flatAxis_of_zero {z u : Cn 2} (hz : z 0 = 0) (hu : u 0 = 0) :
    u ∈ realTangent {w : Cn 2 | w 0 = 0} z := by
  let γ : ℝ → Cn 2 := fun τ => z + τ • u
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight u).contDiff)
  have hγ_mem : ∀ τ : ℝ, γ τ ∈ {w : Cn 2 | w 0 = 0} := fun τ => by
    change (z + τ • u) 0 = 0
    simp [hz, hu]
  obtain ⟨v, hderiv, hv_tan⟩ :=
    exists_hasDerivAt_curve_in_set {w : Cn 2 | w 0 = 0} hγ_smooth hγ_mem 0
  have hd_γ : HasDerivAt γ (0 + (1 : ℝ) • u) 0 :=
    (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hv_eq : v = u := by simpa using hderiv.unique hd_γ
  rwa [hγ0, hv_eq] at hv_tan

/-- Explicit `OrbitData` witness for `flatL2` (`m = 2`, `M = {z_1 = 0}`). -/
noncomputable def flatOrbitData : OrbitData weight14.recip flatL2 :=
  OrbitData.ofPosRecip (by decide) isCodimOneField_flatL2.μ_pos {2, 3}
    (by decide) (by decide) flatHPoly flatHPoly_vars flatHPoly_id
    (fun q => by
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · exact MvPolynomial.isWeightedHomogeneous_zero ℝ _ _
      · exact MvPolynomial.isWeightedHomogeneous_zero ℝ _ _
      · exact MvPolynomial.isWeightedHomogeneous_X ℝ _ 2
      · exact MvPolynomial.isWeightedHomogeneous_X ℝ _ 3)
    (fun B hB z hz => by
      rw [range_flatHPoly_eq] at hz ⊢
      rcases mem_rightBrackets_flatL2 hB with rfl | rfl | rfl
      · exact mem_realTangent_flatAxis_of_zero hz (by simp [flatL2, VField.coord])
      · exact mem_realTangent_flatAxis_of_zero hz (by simp [flatL2, VField.coord])
      · exact Submodule.zero_mem _)
    (fun q => if q = 2 then fieldX1 flatL2 else if q = 3 then fieldX2 flatL2 else zeroCVField)
    (fun q hq => by rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp_all)
    (fun i hi => by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp at hi
      · simp at hi
      · exact InRealPolyBracketModule.of_mem_rightBrackets (mem_rightBrackets_of_mem (by simp))
      · exact InRealPolyBracketModule.of_mem_rightBrackets (mem_rightBrackets_of_mem (by simp)))
    (fun i hi i' hi' z _ => by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases i' with rfl | rfl | rfl | rfl <;>
        simp_all [flatL2, VField.coord])

theorem nonempty_orbitData_flatL2 : Nonempty (OrbitData weight14.recip flatL2) :=
  ⟨flatOrbitData⟩

theorem OrbitData_flatL2_I (O : OrbitData weight14.recip flatL2) :
    O.I = {2, 3} := by
  have hcard : O.I.card = 2 := O.card_I_eq_orbitDim.trans orbitDim_flatL2
  have hsubI : ({2, 3} : Finset (Fin (2 * 2))) ⊆ O.I := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact O.mem_I_penult
    · rw [Finset.mem_singleton.mp hq']
      exact O.mem_I_last
  exact (Finset.eq_of_subset_of_card_le hsubI (by simp [hcard])).symm

theorem orbitIdx_flatL2 : orbitIdx weight14.recip flatL2 = {2, 3} := by
  rw [← orbitDataOfNonempty_I nonempty_orbitData_flatL2]
  exact OrbitData_flatL2_I _

/-- For `flatL2 = ∂_{z_2}`, `orbitM` is the complex axis `{z ∈ ℂ² : z_1 = 0}`. -/
theorem orbitM_flatL2_eq_axis :
    orbitM weight14.recip flatL2 = {z : Cn 2 | z 0 = 0} := by
  apply orbitM_eq_of_forall_orbitData nonempty_orbitData_flatL2
  intro O
  have hOI : O.I = {2, 3} := OrbitData_flatL2_I O
  have hkill0 : ∀ q : Fin (2 * 2), q = 0 ∨ q = 1 →
      ∀ B ∈ rightBrackets {fieldX1 flatL2, fieldX2 flatL2},
        ∀ z : Cn 2, B.apply (cplx (realCoord q)) z = 0 := by
    intro q hq B hB z
    have hbar : B.bar = B.hol := bar_eq_hol_of_mem_rightBrackets (by rintro X (rfl | rfl) <;> rfl) hB
    rw [apply_cplx_eq_fderiv_of_bar_eq_hol hbar, fderiv_realCoord]
    rcases mem_rightBrackets_flatL2 hB with rfl | rfl | rfl <;>
      rcases hq with rfl | rfl <;>
      simp [flatL2, VField.coord, zeroCVField]
  have hM_sub : ∀ z ∈ O.M, z 0 = 0 := by
    intro z hz
    have h0 := O.eq_at_zero_on_M_of_rightBrackets_apply_zero (contDiff_realCoord 0)
      (hkill0 0 (Or.inl rfl)) z hz
    have h1 := O.eq_at_zero_on_M_of_rightBrackets_apply_zero (contDiff_realCoord 1)
      (hkill0 1 (Or.inr rfl)) z hz
    apply Complex.ext
    · simpa using h0
    · simpa using h1
  ext z
  constructor
  · exact hM_sub z
  · intro hz0
    change z 0 = 0 at hz0
    let w := O.h (realCoords z)
    have hwM : w ∈ O.M := ⟨realCoords z, rfl⟩
    have hw0 : w 0 = 0 := hM_sub w hwM
    have hwz : w = z := by
      apply realCoord_ext
      intro q
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · simp [hw0, hz0]
      · simp [hw0, hz0]
      · have h2 : realCoord 2 w = realCoord 2 z := by
          simp [w, OrbitData.h, O.hPoly_id 2 (by rw [hOI]; decide)]
        simpa using h2
      · have h3 : realCoord 3 w = realCoord 3 z := by
          simp [w, OrbitData.h, O.hPoly_id 3 (by rw [hOI]; decide)]
        simpa using h3
    exact hwz ▸ hwM

/-! ## 2. Curved `m = 3` Heisenberg / Siegel example (`r₁ = 2 Re z_1 + ‖z_2‖²`, `Λ = (1, 2)`) -/

theorem isCodimOneField_siegelL2 : IsCodimOneField weight12.recip siegelL2 where
  hn := by decide
  μ_pos j := by
    rcases fin2_cases j with rfl | rfl
    · rw [weight12_recip_zero]; norm_num
    · rw [weight12_recip_one]; norm_num
  μ_anti := Weight.antitone_recip weight12
  L_homog k := by
    rcases fin2_cases k with rfl | rfl
    · have hp : (-Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈
          Hclass weight12.recip (weight12.recip 0 - weight12.recip ⟨2 - 1, by decide⟩) := by
        have hw : weight12.recip 0 - weight12.recip ⟨2 - 1, by decide⟩ = (2 : ℝ)⁻¹ := by
          change weight12.recip 0 - weight12.recip 1 = (2 : ℝ)⁻¹
          rw [weight12_recip_zero, weight12_recip_one]
          norm_num
        rw [hw, mem_Hclass_iff]
        intro α β hne
        have h1 : α = 0 ∧ β = Pi.single 1 1 := by
          by_contra hnot
          apply hne
          simp only [Poly.zbar, Poly.zcoeff, MvPolynomial.coeff_neg, MvPolynomial.coeff_X,
            neg_eq_zero]
          have hbi : Finsupp.single (Sum.inr (1 : Fin 2)) 1 ≠ Poly.biIdx α β := by
            intro he
            apply hnot
            refine ⟨funext fun i => ?_, funext fun i => ?_⟩
            · simpa [Poly.biIdx_inl] using (congrArg (fun d => d (Sum.inl i)) he).symm
            · simpa [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm] using
                (congrArg (fun d => d (Sum.inr i)) he).symm
          simp [hbi]
        rcases h1 with ⟨rfl, rfl⟩
        rw [wt, Fin.sum_univ_two]
        simp
      refine ⟨-Poly.zbar 1, hp, ?_⟩
      funext z
      simp [siegelL2, VField.coeff, Poly.toFn, Poly.zeval, Poly.zbar]
    · have hsub : weight12.recip 1 - weight12.recip ⟨2 - 1, by decide⟩ = 0 := by
        change weight12.recip 1 - weight12.recip 1 = 0
        ring
      rw [hsub]
      refine ⟨1, poly_one_mem_Hclass _, ?_⟩
      funext z
      simp [siegelL2, VField.coeff, Poly.toFn, Poly.zeval]
  L_zero := by
    apply Cn.ext
    intro k
    rcases fin2_cases k with rfl | rfl <;> simp [siegelL2]

theorem isCodimOneTField_siegelL2 :
    IsCodimOneTField siegelBS.toBoundaryData 0 weight12 siegelL2 where
  toIsCodimOneField := isCodimOneField_siegelL2
  satisfiesT := by
    refine ⟨fun w _ => ?_, fun j hj1 hjp => by omega, fun k hk1 hk2 => by omega⟩
    exact siegelL2_tangential w

/-- The constant real vector field `-2 ∂_{x_2}` (`(-2 i, 0)` in complex coordinates). -/
noncomputable def negTwoDx2 : CVField 2 :=
  ⟨fun _ => (-2 : ℝ) • realBasis 1, fun _ => (-2 : ℝ) • realBasis 1⟩

/-- The opposite constant real vector field `+2 ∂_{x_2}` (`(2 i, 0)` in complex coordinates). -/
noncomputable def posTwoDx2 : CVField 2 :=
  ⟨fun _ => (2 : ℝ) • realBasis 1, fun _ => (2 : ℝ) • realBasis 1⟩

theorem negTwoDx2_ne_zero : negTwoDx2 ≠ zeroCVField := by
  intro heq
  have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
    realBasis_odd (0 : Fin 2)
  have h := congrArg (fun Z : CVField 2 => realCoord 1 (Z.hol 0)) heq
  simp [negTwoDx2, zeroCVField, hb1] at h

private theorem dz_neg_conj_z1 (k : Fin 2) (z : Cn 2) :
    dz k (fun w : Cn 2 => -conj (w 1)) z = 0 := by
  have heq : (fun w : Cn 2 => -conj (w 1)) = fun w => (-1 : ℂ) * conj (w 1) := by
    funext w; ring
  have hdiff : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 1)) z :=
    Complex.conjCLE.differentiableAt.comp z
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
  have hdzc : dz k (fun w : Cn 2 => conj (w 1)) z = 0 := by
    apply Complex.conjCLE.injective
    change conj _ = conj 0
    rw [conj_dz]
    simpa using Sanity.dzbar_coord 1 k z
  rw [heq]
  simp only [dz, dzDir, (hdiff.hasFDerivAt.const_mul (-1 : ℂ)).fderiv,
    smul_apply, smul_eq_mul]
  have hz0 : dzDir (Cn.e k) (fun w : Cn 2 => conj (w 1)) z = 0 := hdzc
  unfold dzDir at hz0
  linear_combination (-1 : ℂ) * hz0

private theorem dzbar_neg_conj_z1 (k : Fin 2) (z : Cn 2) :
    dzbar k (fun w : Cn 2 => -conj (w 1)) z = if k = 1 then -1 else 0 := by
  have heq : (fun w : Cn 2 => -conj (w 1)) = fun w => (-1 : ℂ) * conj (w 1) := by
    funext w; ring
  have hdiff : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 1)) z :=
    Complex.conjCLE.differentiableAt.comp z
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)
  have hdzbc : dzbar k (fun w : Cn 2 => conj (w 1)) z = if 1 = k then 1 else 0 := by
    rw [← conj_dz (f := fun w : Cn 2 => w 1), Sanity.dz_coord]
    by_cases hk : (1 : Fin 2) = k <;> simp [hk]
  rw [heq]
  have hlin : dzbar k (fun w : Cn 2 => (-1 : ℂ) * conj (w 1)) z =
      (-1 : ℂ) * dzbar k (fun w : Cn 2 => conj (w 1)) z := by
    simp only [dzbar, dzbarDir, (hdiff.hasFDerivAt.const_mul (-1 : ℂ)).fderiv,
      smul_apply, smul_eq_mul]
    ring
  rw [hlin, hdzbc]
  rcases fin2_cases k with rfl | rfl <;> simp

private theorem dz_neg_I_conj_z1 (k : Fin 2) (z : Cn 2) :
    dz k (fun w : Cn 2 => -Complex.I * conj (w 1)) z = 0 := by
  have heq : (fun w : Cn 2 => -Complex.I * conj (w 1)) =
      fun w => Complex.I * (-conj (w 1)) := by funext w; ring
  have hdiff : DifferentiableAt ℝ (fun w : Cn 2 => -conj (w 1)) z :=
    (Complex.conjCLE.differentiableAt.comp z
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)).neg
  rw [heq]
  have hlin : dz k (fun w : Cn 2 => Complex.I * -conj (w 1)) z =
      Complex.I * dz k (fun w : Cn 2 => -conj (w 1)) z := by
    simp only [dz, dzDir, (hdiff.hasFDerivAt.const_mul Complex.I).fderiv,
      smul_apply, smul_eq_mul]
    ring
  rw [hlin, dz_neg_conj_z1, mul_zero]

private theorem dzbar_neg_I_conj_z1 (k : Fin 2) (z : Cn 2) :
    dzbar k (fun w : Cn 2 => -Complex.I * conj (w 1)) z = if k = 1 then -Complex.I else 0 := by
  have heq : (fun w : Cn 2 => -Complex.I * conj (w 1)) =
      fun w => Complex.I * (-conj (w 1)) := by funext w; ring
  have hdiff : DifferentiableAt ℝ (fun w : Cn 2 => -conj (w 1)) z :=
    (Complex.conjCLE.differentiableAt.comp z
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt)).neg
  rw [heq]
  have hlin : dzbar k (fun w : Cn 2 => Complex.I * -conj (w 1)) z =
      Complex.I * dzbar k (fun w : Cn 2 => -conj (w 1)) z := by
    simp only [dzbar, dzbarDir, (hdiff.hasFDerivAt.const_mul Complex.I).fderiv,
      smul_apply, smul_eq_mul]
    ring
  rw [hlin, dzbar_neg_conj_z1]
  rcases fin2_cases k with rfl | rfl <;> simp

/-- Non-vanishing Lie bracket `[X_3, X_4] = -2 ∂_{x_2}` on `ℂ²`. -/
theorem bracket_fieldX1_fieldX2_siegelL2 :
    (fieldX1 siegelL2).bracket (fieldX2 siegelL2) = negTwoDx2 := by
  have hcX1_0 : (fieldX1 siegelL2).hol.coeff 0 = fun w => -conj (w 1) := rfl
  have hcX1_1 : (fieldX1 siegelL2).hol.coeff 1 = fun _ => 1 := rfl
  have hcX2_0 : (fieldX2 siegelL2).hol.coeff 0 = fun w => -Complex.I * conj (w 1) := by
    funext w; simp [fieldX2, siegelL2, VField.coeff]
  have hcX2_1 : (fieldX2 siegelL2).hol.coeff 1 = fun _ => Complex.I := by
    funext w; simp [fieldX2, siegelL2, VField.coeff]
  have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
    realBasis_odd (0 : Fin 2)
  have hhol : ((fieldX1 siegelL2).bracket (fieldX2 siegelL2)).hol =
      fun _ => (-2 : ℝ) • realBasis (1 : Fin (2 * 2)) := by
    funext z
    apply Cn.ext
    intro k
    rcases fin2_cases k with rfl | rfl
    · change (fieldX1 siegelL2).apply ((fieldX2 siegelL2).hol.coeff 0) z -
        (fieldX2 siegelL2).apply ((fieldX1 siegelL2).hol.coeff 0) z =
        ((-2 : ℝ) • realBasis (1 : Fin (2 * 2))) 0
      rw [hcX2_0, hcX1_0, hb1]
      simp only [fieldX1, fieldX2, CVField.apply, VField.apply_def, VField.applyBar_def,
        Fin.sum_univ_two, siegelL2, VField.ofCoeff_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, dz_neg_I_conj_z1, dzbar_neg_I_conj_z1, dz_neg_conj_z1,
        dzbar_neg_conj_z1, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, Cn.e_apply]
      simp
      ring
    · change (fieldX1 siegelL2).apply ((fieldX2 siegelL2).hol.coeff 1) z -
        (fieldX2 siegelL2).apply ((fieldX1 siegelL2).hol.coeff 1) z =
        ((-2 : ℝ) • realBasis (1 : Fin (2 * 2))) 1
      rw [hcX2_1, hcX1_1, hb1, apply_const_fn, apply_const_fn]
      simp
  have hbar_eq : ((fieldX1 siegelL2).bracket (fieldX2 siegelL2)).bar =
      ((fieldX1 siegelL2).bracket (fieldX2 siegelL2)).hol :=
    bar_eq_hol_of_mem_rightBrackets (G := {fieldX1 siegelL2, fieldX2 siegelL2})
      (by rintro X (rfl | rfl) <;> rfl)
      (bracket_mem_rightBrackets (by simp) (mem_rightBrackets_of_mem (by simp)))
  ext z k
  · exact congrArg (fun v : Cn 2 => v k) (congrFun hhol z)
  · rw [hbar_eq]
    exact congrArg (fun v : Cn 2 => v k) (congrFun hhol z)

theorem bracket_fieldX2_fieldX1_siegelL2 :
    (fieldX2 siegelL2).bracket (fieldX1 siegelL2) = posTwoDx2 := by
  have hskew_hol : ∀ z k,
      (((fieldX2 siegelL2).bracket (fieldX1 siegelL2)).hol z) k =
        -(((fieldX1 siegelL2).bracket (fieldX2 siegelL2)).hol z) k := by
    intro z k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    ring
  have hskew_bar : ∀ z k,
      (((fieldX2 siegelL2).bracket (fieldX1 siegelL2)).bar z) k =
        -(((fieldX1 siegelL2).bracket (fieldX2 siegelL2)).bar z) k := by
    intro z k
    simp only [CVField.bracket, VField.ofCoeff_apply]
    ring
  ext z k
  · rw [hskew_hol, bracket_fieldX1_fieldX2_siegelL2]
    simp [negTwoDx2, posTwoDx2, Complex.real_smul]
  · rw [hskew_bar, bracket_fieldX1_fieldX2_siegelL2]
    simp [negTwoDx2, posTwoDx2, Complex.real_smul]

/-- Every bracket of `X_3` or `X_4` with `c ∂_{x_2}` vanishes identically on `ℂ²`. -/
theorem bracket_constDx2_siegelL2 (X : CVField 2)
    (hX : X = fieldX1 siegelL2 ∨ X = fieldX2 siegelL2) (c : ℝ) :
    X.bracket ⟨fun _ => c • realBasis 1, fun _ => c • realBasis 1⟩ = zeroCVField := by
  let D : CVField 2 := ⟨fun _ => c • realBasis 1, fun _ => c • realBasis 1⟩
  have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
    realBasis_odd (0 : Fin 2)
  have hD_apply : ∀ (f : Cn 2 → ℂ) (z : Cn 2),
      dz 0 f z = 0 → dzbar 0 f z = 0 → D.apply f z = 0 := by
    intro f z hdz0 hdzb0
    simp [D, hb1, CVField.apply, VField.apply_def, VField.applyBar_def, Fin.sum_univ_two,
      hdz0, hdzb0]
  have hconjX : X.conjugate = X := by rcases hX with rfl | rfl <;> rfl
  have hconjD : D.conjugate = D := rfl
  have hbar_eq : (X.bracket D).bar = (X.bracket D).hol := by
    have hcb := conjugate_bracket X D
    rw [hconjX, hconjD] at hcb
    exact congrArg CVField.hol hcb
  have hDX : ∀ k z, D.apply (X.hol.coeff k) z = 0 := by
    intro k z
    rcases hX with rfl | rfl
    · rcases fin2_cases k with rfl | rfl
      · have hc0 : (fieldX1 siegelL2).hol.coeff 0 = fun w => -conj (w 1) := rfl
        rw [hc0]
        exact hD_apply _ z (dz_neg_conj_z1 0 z) (by simpa using dzbar_neg_conj_z1 0 z)
      · have hc1 : (fieldX1 siegelL2).hol.coeff 1 = fun _ => 1 := rfl
        rw [hc1]
        exact apply_const_fn D 1 z
    · rcases fin2_cases k with rfl | rfl
      · have hc0 : (fieldX2 siegelL2).hol.coeff 0 = fun w => -Complex.I * conj (w 1) := by
          funext w; simp [fieldX2, siegelL2, VField.coeff]
        rw [hc0]
        exact hD_apply _ z (dz_neg_I_conj_z1 0 z) (by simpa using dzbar_neg_I_conj_z1 0 z)
      · have hc1 : (fieldX2 siegelL2).hol.coeff 1 = fun _ => Complex.I := by
          funext w; simp [fieldX2, siegelL2, VField.coeff]
        rw [hc1]
        exact apply_const_fn D Complex.I z
  have hhol0 : ∀ z k, ((X.bracket D).hol z) k = 0 := by
    intro z k
    have hDc : D.hol.coeff k = fun _ => (c • realBasis (1 : Fin (2 * 2)) : Cn 2) k := rfl
    change X.apply (D.hol.coeff k) z - D.apply (X.hol.coeff k) z = 0
    rw [hDc, apply_const_fn, hDX k z, sub_zero]
  ext z k
  · exact hhol0 z k
  · change ((X.bracket D).bar z) k = 0
    rw [hbar_eq]
    exact hhol0 z k

theorem mem_rightBrackets_siegelL2 {B : CVField 2}
    (hB : B ∈ rightBrackets {fieldX1 siegelL2, fieldX2 siegelL2}) :
    B = fieldX1 siegelL2 ∨ B = fieldX2 siegelL2 ∨
      B = negTwoDx2 ∨ B = posTwoDx2 ∨ B = zeroCVField := by
  refine rightBrackets_ind
    (P := fun B => B = fieldX1 siegelL2 ∨ B = fieldX2 siegelL2 ∨
      B = negTwoDx2 ∨ B = posTwoDx2 ∨ B = zeroCVField)
    (fun Y hY => ?_) (fun X hX B' _ ih => ?_) B hB
  · rcases hY with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases ih with rfl | rfl | rfl | rfl | rfl
    · rcases hX with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (bracket_self_eq_zero _))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl bracket_fieldX2_fieldX1_siegelL2)))
    · rcases hX with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl bracket_fieldX1_fieldX2_siegelL2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (bracket_self_eq_zero _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (bracket_constDx2_siegelL2 X hX (-2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (bracket_constDx2_siegelL2 X hX 2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (bracket_zeroCVField_right X))))

/-- Curved polynomial graph tuple `hPoly` for `siegelR1(z) = 2 x_1 + x_3² + x_4² = 0`:
`h_1(x) = -½(x_3² + x_4²)`, `h_2 = x_2`, `h_3 = x_3`, `h_4 = x_4`. -/
noncomputable def siegelHPoly : Fin (2 * 2) → MvPolynomial (Fin (2 * 2)) ℝ
  | 0 => MvPolynomial.C (-1 / 2 : ℝ) * (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2)
  | 1 => MvPolynomial.X 1
  | 2 => MvPolynomial.X 2
  | 3 => MvPolynomial.X 3

private theorem siegelHPoly_vars (q : Fin (2 * 2)) :
    (siegelHPoly q).vars ⊆ ({1, 2, 3} : Finset (Fin (2 * 2))) := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · intro i hi
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exfalso
      rw [MvPolynomial.mem_vars_iff_mem_support] at hi
      rcases hi with ⟨d, hd, hd0⟩
      have hne : (siegelHPoly 0).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hd0_ne : d 0 ≠ 0 := Finsupp.mem_support_iff.mp hd0
      have hs2 : Finsupp.single (2 : Fin (2 * 2)) 2 ≠ d := fun he =>
        hd0_ne (by simpa using congrArg (fun f => f 0) he.symm)
      have hs3 : Finsupp.single (3 : Fin (2 * 2)) 2 ≠ d := fun he =>
        hd0_ne (by simpa using congrArg (fun f => f 0) he.symm)
      apply hne
      simp [siegelHPoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, hs2, hs3]
    · decide
    · decide
    · decide
  · simp [siegelHPoly, MvPolynomial.vars_X]
  · simp [siegelHPoly, MvPolynomial.vars_X]
  · simp [siegelHPoly, MvPolynomial.vars_X]

private theorem siegelHPoly_id (i : Fin (2 * 2)) (hi : i ∈ ({1, 2, 3} : Finset (Fin (2 * 2)))) :
    siegelHPoly i = MvPolynomial.X i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp_all [siegelHPoly]

theorem range_siegelHPoly_eq :
    Set.range (polyRealMap siegelHPoly) = {z : Cn 2 | siegelR1 z = 0} := by
  rw [range_polyRealMap_eq_graph siegelHPoly_vars siegelHPoly_id]
  ext z
  have hnorm : ‖z 1‖ ^ 2 = (z 1).re ^ 2 + (z 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  constructor
  · intro h
    have h0 := h 0 (by decide)
    simp only [siegelHPoly, map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      realCoords, realCoord2_0, realCoord2_2, realCoord2_3] at h0
    change siegelR1 z = 0
    simp only [siegelR1, hnorm]
    linarith
  · intro hz q hq
    change siegelR1 z = 0 at hz
    have hq0 : q = 0 := by rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp_all
    subst hq0
    simp only [siegelR1, hnorm] at hz
    simp only [siegelHPoly, map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      realCoords, realCoord2_0, realCoord2_2, realCoord2_3]
    linarith

private theorem mem_realTangent_siegelZero_of_re {z u : Cn 2} (hz : siegelR1 z = 0)
    (hu : (u 0).re = -((z 1).re * (u 1).re + (z 1).im * (u 1).im)) :
    u ∈ realTangent {w : Cn 2 | siegelR1 w = 0} z := by
  let b0 : Cn 2 := realBasis (0 : Fin (2 * 2))
  let c : ℝ := -((1 / 2 : ℝ) * ((u 1).re ^ 2 + (u 1).im ^ 2))
  let γ : ℝ → Cn 2 := fun τ => z + τ • u + (c * (τ * τ)) • b0
  have hγ0 : γ 0 = z := by simp [γ]
  have hL1 : ContDiff ℝ ∞ (fun τ : ℝ => τ • u) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight u).contDiff
  have hL2 : ContDiff ℝ ∞ (fun τ : ℝ => (c * (τ * τ)) • b0) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight b0).contDiff).comp
      (contDiff_const.mul (contDiff_fun_id.mul contDiff_fun_id))
  have hγ_smooth : ContDiff ℝ ∞ γ := (contDiff_const.add hL1).add hL2
  have hb0 : b0 = Cn.e (0 : Fin 2) := realBasis_even (0 : Fin 2)
  have hγ_mem : ∀ τ : ℝ, γ τ ∈ {w : Cn 2 | siegelR1 w = 0} := by
    intro τ
    have hnorm_z : ‖z 1‖ ^ 2 = (z 1).re ^ 2 + (z 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hz' : 2 * (z 0).re + ((z 1).re ^ 2 + (z 1).im ^ 2) = 0 := by
      simpa [siegelR1, hnorm_z] using hz
    change 2 * (γ τ 0).re + ‖γ τ 1‖ ^ 2 = 0
    have hnorm_γ : ‖γ τ 1‖ ^ 2 = (γ τ 1).re ^ 2 + (γ τ 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm_γ]
    simp only [γ, hb0, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Cn.e_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero, mul_one, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, c]
    linear_combination hz' + 2 * τ * hu
  obtain ⟨v, hderiv, hv_tan⟩ :=
    exists_hasDerivAt_curve_in_set {w : Cn 2 | siegelR1 w = 0} hγ_smooth hγ_mem 0
  have hd_quad : HasDerivAt (fun τ : ℝ => c * (τ * τ)) (c * ((1 : ℝ) * 0 + 0 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul c
  have hd_γ : HasDerivAt γ (0 + (1 : ℝ) • u + (c * ((1 : ℝ) * 0 + 0 * 1)) • b0) 0 :=
    ((hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const u)).add
      (hd_quad.smul_const b0)
  have hv_eq : v = u := by
    have huniq := hderiv.unique hd_γ
    simpa using huniq
  rwa [hγ0, hv_eq] at hv_tan

/-- Frame fields `Z_2, Z_3, Z_4` (0-based `1, 2, 3`) on `ℂ²` for `siegelOrbitData`. -/
noncomputable def siegelZ : Fin (2 * 2) → CVField 2
  | 0 => zeroCVField
  | 1 => ⟨fun z => (-1 / 2 : ℝ) • negTwoDx2.hol z,
          fun z => (-1 / 2 : ℝ) • negTwoDx2.bar z⟩
  | 2 => ⟨fun z => (fieldX1 siegelL2).hol z + ((1 / 2 : ℝ) * realCoord 3 z) • negTwoDx2.hol z,
          fun z => (fieldX1 siegelL2).bar z + ((1 / 2 : ℝ) * realCoord 3 z) • negTwoDx2.bar z⟩
  | 3 => ⟨fun z => (fieldX2 siegelL2).hol z + ((-1 / 2 : ℝ) * realCoord 2 z) • negTwoDx2.hol z,
          fun z => (fieldX2 siegelL2).bar z + ((-1 / 2 : ℝ) * realCoord 2 z) • negTwoDx2.bar z⟩

/-- Explicit curved `OrbitData` witness for `siegelL2` (`m = 3`, `M = {siegelR1 = 0}`). -/
noncomputable def siegelOrbitData : OrbitData weight12.recip siegelL2 :=
  OrbitData.ofPosRecip (by decide) isCodimOneField_siegelL2.μ_pos {1, 2, 3}
    (by decide) (by decide) siegelHPoly siegelHPoly_vars siegelHPoly_id
    (fun q => by
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · have hx2 : MvPolynomial.IsWeightedHomogeneous (doubledRecip weight12.recip)
            (MvPolynomial.X 2 : MvPolynomial (Fin (2 * 2)) ℝ) (2 : ℝ)⁻¹ := by
          have hd2 : doubledRecip weight12.recip 2 = (2 : ℝ)⁻¹ := weight12_recip_one
          rw [← hd2]
          exact MvPolynomial.isWeightedHomogeneous_X ℝ (doubledRecip weight12.recip) 2
        have hx3 : MvPolynomial.IsWeightedHomogeneous (doubledRecip weight12.recip)
            (MvPolynomial.X 3 : MvPolynomial (Fin (2 * 2)) ℝ) (2 : ℝ)⁻¹ := by
          have hd3 : doubledRecip weight12.recip 3 = (2 : ℝ)⁻¹ := weight12_recip_one
          rw [← hd3]
          exact MvPolynomial.isWeightedHomogeneous_X ℝ (doubledRecip weight12.recip) 3
        have hx2_sq : MvPolynomial.IsWeightedHomogeneous (doubledRecip weight12.recip)
            (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin (2 * 2)) ℝ) 1 := by
          have h12 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
          rw [sq, ← h12]
          exact hx2.mul hx2
        have hx3_sq : MvPolynomial.IsWeightedHomogeneous (doubledRecip weight12.recip)
            (MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin (2 * 2)) ℝ) 1 := by
          have h12 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
          rw [sq, ← h12]
          exact hx3.mul hx3
        have hd0 : doubledRecip weight12.recip 0 = 1 := weight12_recip_zero
        rw [hd0]
        simpa [siegelHPoly, zero_add] using
          (MvPolynomial.isWeightedHomogeneous_C (doubledRecip weight12.recip) (-1 / 2 : ℝ)).mul
            (hx2_sq.add hx3_sq)
      · exact MvPolynomial.isWeightedHomogeneous_X ℝ _ 1
      · exact MvPolynomial.isWeightedHomogeneous_X ℝ _ 2
      · exact MvPolynomial.isWeightedHomogeneous_X ℝ _ 3)
    (fun B hB z hz => by
      rw [range_siegelHPoly_eq] at hz ⊢
      change siegelR1 z = 0 at hz
      have hb1_tan : realBasis (1 : Fin (2 * 2)) ∈ realTangent {w : Cn 2 | siegelR1 w = 0} z := by
        have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
          realBasis_odd (0 : Fin 2)
        apply mem_realTangent_siegelZero_of_re hz
        simp [hb1]
      rcases mem_rightBrackets_siegelL2 hB with rfl | rfl | rfl | rfl | rfl
      · apply mem_realTangent_siegelZero_of_re hz
        simp [fieldX1, siegelL2]
      · apply mem_realTangent_siegelZero_of_re hz
        simp [fieldX2, siegelL2]
      · exact Submodule.smul_mem _ (-2 : ℝ) hb1_tan
      · exact Submodule.smul_mem _ (2 : ℝ) hb1_tan
      · exact Submodule.zero_mem _)
    siegelZ
    (fun q hq => by rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp_all [siegelZ])
    (fun i hi => by
      have hB12 : negTwoDx2 ∈ rightBrackets {fieldX1 siegelL2, fieldX2 siegelL2} := by
        rw [← bracket_fieldX1_fieldX2_siegelL2]
        exact bracket_mem_rightBrackets (by simp) (mem_rightBrackets_of_mem (by simp))
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp at hi
      · refine ⟨1, fun _ => MvPolynomial.C (-1 / 2 : ℝ), fun _ => negTwoDx2,
          fun _ => hB12, fun z => ?_⟩
        simp [siegelZ, realPolyEval]
      · refine ⟨2, ![1, MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 3],
          ![fieldX1 siegelL2, negTwoDx2], ?_, fun z => ?_⟩
        · intro r; rcases fin2_cases r with rfl | rfl
          · exact mem_rightBrackets_of_mem (by simp)
          · exact hB12
        · simp [siegelZ, Fin.sum_univ_two, realPolyEval, realCoords]
      · refine ⟨2, ![1, MvPolynomial.C (-1 / 2 : ℝ) * MvPolynomial.X 2],
          ![fieldX2 siegelL2, negTwoDx2], ?_, fun z => ?_⟩
        · intro r; rcases fin2_cases r with rfl | rfl
          · exact mem_rightBrackets_of_mem (by simp)
          · exact hB12
        · simp [siegelZ, Fin.sum_univ_two, realPolyEval, realCoords])
    (fun i hi i' hi' z _ => by
      have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
        realBasis_odd (0 : Fin 2)
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp at hi
      · rcases fin4_cases i' with rfl | rfl | rfl | rfl
        · simp at hi'
        · simp [siegelZ, negTwoDx2, hb1]
        · simp [siegelZ, negTwoDx2, hb1]
        · simp [siegelZ, negTwoDx2, hb1]
      · rcases fin4_cases i' with rfl | rfl | rfl | rfl
        · simp at hi'
        · simp [siegelZ, negTwoDx2, hb1, fieldX1, siegelL2]; ring
        · simp [siegelZ, negTwoDx2, hb1, fieldX1, siegelL2]
        · simp [siegelZ, negTwoDx2, hb1, fieldX1, siegelL2]
      · rcases fin4_cases i' with rfl | rfl | rfl | rfl
        · simp at hi'
        · simp [siegelZ, negTwoDx2, hb1, fieldX2, siegelL2]; ring
        · simp [siegelZ, negTwoDx2, hb1, fieldX2, siegelL2]
        · simp [siegelZ, negTwoDx2, hb1, fieldX2, siegelL2])

theorem nonempty_orbitData_siegelL2 : Nonempty (OrbitData weight12.recip siegelL2) :=
  ⟨siegelOrbitData⟩

/-- Curved model has bracket-generated dimension `orbitDim siegelL2 = 3 > 2`. -/
theorem orbitDim_siegelL2 : orbitDim siegelL2 = 3 :=
  siegelOrbitData.card_I_eq_orbitDim.symm.trans (by decide)

theorem OrbitData_siegelL2_I (O : OrbitData weight12.recip siegelL2) :
    O.I = {1, 2, 3} := by
  have hcard : O.I.card = 3 := O.card_I_eq_orbitDim.trans orbitDim_siegelL2
  have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
    realBasis_odd (0 : Fin 2)
  have h0_not : (0 : Fin (2 * 2)) ∉ O.I := by
    apply not_mem_of_realCoord_eq_zero_on_tangent O.hPoly_id O.h_zero
    intro v hv
    change v ∈ realTangent O.M 0 at hv
    rw [O.realTangent_eq_bracketSpanAt O.zero_mem_M] at hv
    have hker : bracketSpanAt siegelL2 0 ≤ LinearMap.ker (realCoordCLM 0).toLinearMap := by
      rw [bracketSpanAt, Submodule.span_le]
      rintro _ ⟨B, hB, rfl⟩
      change realCoordCLM 0 (B.hol 0) = 0
      rw [realCoordCLM_apply]
      rcases mem_rightBrackets_siegelL2 hB with rfl | rfl | rfl | rfl | rfl
      · rw [isCodimOneField_siegelL2.fieldX1_hol_zero, realCoord_realBasis]; simp
      · rw [isCodimOneField_siegelL2.fieldX2_hol_zero, realCoord_realBasis]; simp
      · simp [negTwoDx2, hb1]
      · simp [posTwoDx2, hb1]
      · simp [zeroCVField]
    exact hker hv
  have hsub : O.I ⊆ ({1, 2, 3} : Finset (Fin (2 * 2))) := by
    intro q hq
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · exact absurd hq h0_not
    · decide
    · decide
    · decide
  exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])

theorem orbitIdx_siegelL2 : orbitIdx weight12.recip siegelL2 = {1, 2, 3} := by
  rw [← orbitDataOfNonempty_I nonempty_orbitData_siegelL2]
  exact OrbitData_siegelL2_I _

/-- For the curved Siegel model `siegelL2 = -z̄_2 ∂_{z_1} + ∂_{z_2}`, `orbitM` is the entire curved
hypersurface `{z ∈ ℂ² : 2 Re z_1 + ‖z_2‖² = 0}`. -/
theorem orbitM_siegelL2_eq_zeroLocus :
    orbitM weight12.recip siegelL2 = {z : Cn 2 | siegelR1 z = 0} := by
  apply orbitM_eq_of_forall_orbitData nonempty_orbitData_siegelL2
  intro O
  have hOI : O.I = {1, 2, 3} := OrbitData_siegelL2_I O
  have hLbar_tang : ∀ z : Cn 2, siegelL2.applyBar (cplx siegelR1) z = 0 := by
    intro z
    rw [VField.applyBar_def, Fin.sum_univ_two]
    simp [siegelL2, dzbar_siegelR1]
  have hb1 : realBasis (1 : Fin (2 * 2)) = Complex.I • Cn.e (0 : Fin 2) :=
    realBasis_odd (0 : Fin 2)
  have hkill : ∀ B ∈ rightBrackets {fieldX1 siegelL2, fieldX2 siegelL2},
      ∀ z : Cn 2, B.apply (cplx siegelR1) z = 0 := by
    intro B hB z
    rcases mem_rightBrackets_siegelL2 hB with rfl | rfl | rfl | rfl | rfl
    · simp [fieldX1_apply, siegelL2_tangential, hLbar_tang]
    · simp [fieldX2_apply, siegelL2_tangential, hLbar_tang]
    · simp [negTwoDx2, hb1, CVField.apply, VField.apply_def, VField.applyBar_def,
        Fin.sum_univ_two, dz_siegelR1, dzbar_siegelR1, map_ofNat]
    · simp [posTwoDx2, hb1, CVField.apply, VField.apply_def, VField.applyBar_def,
        Fin.sum_univ_two, dz_siegelR1, dzbar_siegelR1, map_ofNat]
    · simp [zeroCVField, CVField.apply, VField.apply_def, VField.applyBar_def]
  have hM_sub : ∀ z ∈ O.M, siegelR1 z = 0 := by
    intro z hz
    have h0 := O.eq_at_zero_on_M_of_rightBrackets_apply_zero contDiff_siegelR1 hkill z hz
    simpa [siegelR1] using h0
  ext z
  constructor
  · exact hM_sub z
  · intro hz0
    change siegelR1 z = 0 at hz0
    let w := O.h (realCoords z)
    have hwM : w ∈ O.M := ⟨realCoords z, rfl⟩
    have hw0 : siegelR1 w = 0 := hM_sub w hwM
    have hw_coord : ∀ i ∈ ({1, 2, 3} : Finset (Fin (2 * 2))), realCoord i w = realCoord i z := by
      intro i hi
      have hiO : i ∈ O.I := hOI ▸ hi
      simp [w, OrbitData.h, O.hPoly_id i hiO]
    have hw1 : w 1 = z 1 := by
      apply Complex.ext
      · simpa using hw_coord 2 (by decide)
      · simpa using hw_coord 3 (by decide)
    have hw0_re : (w 0).re = (z 0).re := by
      simp only [siegelR1, hw1] at hw0 hz0
      linarith
    have hw0_im : (w 0).im = (z 0).im := by
      simpa using hw_coord 1 (by decide)
    have hwz : w = z := by
      apply Cn.ext
      intro k
      rcases fin2_cases k with rfl | rfl
      · exact Complex.ext hw0_re hw0_im
      · exact hw1
    exact hwz ▸ hwM

end Catlin.Sanity.W3a

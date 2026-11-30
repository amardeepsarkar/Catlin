import Catlin.C84.W4d.Model10

/-!
# Catlin.Sanity.W4d

Non-vacuity, canonical-field, slice, word-bijection, and junk-value sanity suite for chapter `W4d`
(`Catlin/C84/W4d/Model10.lean`, blueprint node `c84:aux:W4-63-model`):

1. **Degenerate-dimension and junk-value checks:**
   * `model10_empty_cases`: verifies `IsEmpty` when `n = 0`, `n = η + 1` (codimension `≤ 1`),
     `η < p + 1`, or `n < η + 2`.
   * `canonicalMatrix_zero_and_singular_fallback`: checks `canonicalMatrix D p 0 _ z = 1`, verifies
     that when `canonicalMatrix` is singular (`0`), `canonicalField` falls back to `Cn.e j`
     (`∂_{z_j}`), and checks `IsTailTangent` when `j.val < η`.
   * `word_bijection_and_order_check`: tests `wordToSlice`, `wordFromSlice`, `bijOn_wordToSlice`,
     `isOrdered_wordToSlice_iff`, `countIdx_wordToSlice_lt`, and `countIdx_wordToSlice_last` on
     `ℂ⁵` (`p = 0, η = 2, j = 4`).
2. **Worked rank-`0` §10-model on `ℂ³` (`quarticModel : model10 3 0 1`) with non-constant
   polynomial canonical field:**
   * Weight `Λ' = (1, 4, 4) ∈ Γ_{3, 2}` (`m = 4 ≥ 3`), plurisubharmonic normalized system
     `ρ_1(z_1, z_2, z_3) = 2 Re z_1 + |z_2|⁴` (`f_1(z_2, z_3) = |z_2|⁴ ≠ 0`, Levi rank `0` at `0`).
   * Proves `quarticModel.L' 1 z = (-2 z_2 z̄_2², 1, 0)` (genuinely non-constant polynomial head
     coefficient `d^2_1 = -2 z_2 z̄_2²`, non-coordinate at `(0, 1, 0)` while reducing to `∂_{z_2}`
     along `A_2 = {z_1 = z_2 = 0}`), and `quarticModel.L' 2 = ∂_{z_3}`.
   * Demonstrates that `HypVj` is neither trivial nor vacuous: `quarticModel.HypVj 2 0` holds at
     tail index `j = 2` (`1`-based `j = 3`), whereas `¬ quarticModel.HypVj 1 0` fails at `j = 1`
     (`1`-based `j = 2`, witnessed by the ordered length-`4` word `[(1, false), (1, true),
     (1, false), (1, true)]` whose list evaluation at `0` equals `4 ≠ 0`).
3. **Worked rank-`1` §10-model on `ℂ⁴` (`siegelModel4 : model10 4 1 2`) and `toSliceParamFamily`:**
   * Weight `Λ' = (1, 2, 3, 3) ∈ Γ_{4, 3}` (`m = 3`), `ρ_1 = 2 Re z_1 + |z_2|²`, special field
     `L'_2 = -z̄_2 ∂_{z_1} + ∂_{z_2}` (`IsTailTangent 2`), and non-diagonal invertible `2 × 2`
     canonical matrix `!![1, z̄_2; 0, 1]`.
   * Verifies that every slice `siegelModel4.sliceData 2 θ` (`θ ∈ ℂ¹`) is a boundary system on
     `ℂ³` and upgrades `siegelModel4.sliceParamData 2` via `toSliceParamFamily` to a genuine
     `ParamFamily 3 1 1 2`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C84.W4

namespace Catlin.Sanity.W4d

/-! ## 1. Degenerate-dimension, junk-value, and word-bijection checks -/

theorem model10_empty_cases :
    IsEmpty (model10 0 0 1) ∧
      IsEmpty (model10 2 0 1) ∧
      IsEmpty (model10 3 1 1) ∧
      IsEmpty (model10 3 1 2) :=
  ⟨model10.isEmpty_zero_dim,
   model10.isEmpty_codim_le_one le_rfl,
   model10.isEmpty_of_not_bounds (by omega),
   model10.isEmpty_codim_le_one le_rfl⟩

/-- Zero `BoundaryData` on `ℂ³` for testing singular `canonicalMatrix` fallback. -/
private def zeroBD3 : BoundaryData 3 where
  r := fun _ _ => 0
  L := fun _ => 0
  c := fun _ => 0
  w := fun _ => []
  useIm := fun _ => false

theorem canonicalMatrix_zero_and_singular_fallback (z : Cn 3) :
    canonicalMatrix zeroBD3 0 0 (Nat.zero_le 3) z = 1 ∧
      ¬ IsUnit (canonicalMatrix zeroBD3 0 1 (by omega) z) ∧
      canonicalField zeroBD3 0 1 (by omega) 1 z = Cn.e 1 ∧
      IsTailTangent 1 (canonicalField zeroBD3 0 1 (by omega) 0) := by
  have hmat0 : canonicalMatrix zeroBD3 0 1 (by omega) z = 0 := by
    ext r i
    have hr : r = 0 := Fin.ext (by omega)
    have hi : i = 0 := Fin.ext (by omega)
    subst hr; subst hi
    simp [canonicalMatrix, zeroBD3, dz, dzDir]
  have hnotUnit : ¬ IsUnit (canonicalMatrix zeroBD3 0 1 (by omega) z) := by
    rw [hmat0, Matrix.isUnit_iff_isUnit_det]
    simp
  exact ⟨canonicalMatrix_zero zeroBD3 0 z,
    hnotUnit,
    canonicalField_of_not_isUnit zeroBD3 0 1 (by omega) (j := 1) (by decide) hnotUnit,
    canonicalField_isTailTangent_of_lt zeroBD3 0 1 (by omega) (j := 0) (by decide)⟩

theorem word_bijection_and_order_check :
    let w : Word 5 := [(4, false), (1, true), (1, false)]
    let w' : Word 3 := [(2, false), (1, true), (1, false)]
    wordToSlice 2 w = w' ∧
      wordFromSlice 2 (4 : Fin 5) w' = w ∧
      IsSliceWord 0 2 (4 : Fin 5) w ∧
      w.IsOrdered ∧
      w'.IsStepWord 0 (Fin.last 2) ∧
      w'.IsOrdered ∧
      (wordToSlice 2 w).countIdx 1 = 2 ∧
      (wordToSlice 2 w).countIdx (Fin.last 2) = 1 ∧
      Set.BijOn (wordToSlice (n := 5) 2)
        {v : Word 5 | IsSliceWord 0 2 (4 : Fin 5) v ∧ v.IsOrdered}
        {v' : Word 3 | v'.IsStepWord 0 (Fin.last 2) ∧ v'.IsOrdered} := by
  intro w w'
  have hw_slice : IsSliceWord 0 2 (4 : Fin 5) w := by
    refine ⟨by decide, fun x hx => ?_⟩
    simp only [w, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide⟩
  have hw_ord : w.IsOrdered := by
    simp [w, Word.IsOrdered]
  have hto : wordToSlice 2 w = w' := by
    decide
  have hfrom : wordFromSlice 2 (4 : Fin 5) w' = w := by
    rw [← hto]
    exact wordFromSlice_wordToSlice (hj := (by decide : 2 ≤ (4 : Fin 5).val))
      (fun x hx => (hw_slice.2 x hx).imp And.right id)
  refine ⟨hto, hfrom, hw_slice, hw_ord, ?_, ?_, by decide, by decide,
    bijOn_wordToSlice (n := 5) (p := 0) (η := 2) (j := 4) (by decide) (by decide)⟩
  · rw [← hto]
    exact isStepWord_wordToSlice (by decide) (by decide) hw_slice
  · rw [← hto]
    exact (isOrdered_wordToSlice_iff (by decide)
      (fun x hx => (hw_slice.2 x hx).imp And.right id)).mpr hw_ord

/-! ## 2. Polynomial and weight helpers -/

private theorem toFn_mem_Aclass_of_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) : Poly.toFn p ∈ Aclass μ t := by
  refine ⟨SmoothNear.of_contDiff (Poly.contDiff_toFn p) 0, fun α β hlt => ?_⟩
  have hcoeff0 : Poly.zcoeff p α β = 0 := by
    by_contra hne
    have hwt := (mem_Hclass_iff.mp hp) α β hne
    linarith
  have hw := Poly.wirt_toFn_zero α β p
  rw [hcoeff0, zero_mul] at hw
  exact hw

@[simp] private theorem wtRecip_one : wtRecip (1 : WithTop ℝ) = 1 := by simp [wtRecip]
@[simp] private theorem wtRecip_two : wtRecip (2 : WithTop ℝ) = (2 : ℝ)⁻¹ := rfl
@[simp] private theorem wtRecip_three : wtRecip (3 : WithTop ℝ) = (3 : ℝ)⁻¹ := rfl
@[simp] private theorem wtRecip_four : wtRecip (4 : WithTop ℝ) = (4 : ℝ)⁻¹ := rfl

private theorem cvfield_apply_const {n : ℕ} (Z : CVField n) (c : ℂ) :
    Z.apply (fun _ => c) = 0 := by
  funext z
  simp [CVField.apply_def, dz, dzbar, dzDir, dzbarDir]

/-! ## 3. Worked rank-`0` §10-model on `ℂ³` (`quarticModel : model10 3 0 1`) -/

private theorem four_mem_adm_bot1 : (4 : ℝ) ∈ adm (⊥ : Weight 1) := by
  have hfin : (⊥ : Weight 1).IsFinite := fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp
  refine natCast_mem_adm hfin (N := 4) (by decide) fun i => ?_
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simp [Weight.toRealTuple]

/-- Standard finite weight `Λ' = (1, 4, 4) ∈ Γ_{3, 2}` on `ℂ³`. -/
noncomputable def weight144 : Weight 3 :=
  extendWeight 3 (⊥ : Weight 1) four_mem_adm_bot1

theorem weight144_props :
    IsStandardWeight 0 weight144 ∧ weight144.InGammaNV 2 := by
  refine ⟨⟨extendWeight_isFinite _ _, ⟨fun _ => ?_, fun _ hj1 hjp => by omega⟩, fun j hj => ?_⟩,
    extendWeight_inGammaNV _ _⟩
  · simp [weight144]
  · rw [weight144, extendWeight_apply_of_ge _ _ j hj]
    exact WithTop.coe_le_coe.mpr (by norm_num)

@[simp] theorem weight144_recip_zero : weight144.recip 0 = 1 := by
  simp [weight144, Weight.recip]

@[simp] theorem weight144_recip_one : weight144.recip 1 = (4 : ℝ)⁻¹ := by
  simp [weight144, Weight.recip]

@[simp] theorem weight144_recip_two : weight144.recip 2 = (4 : ℝ)⁻¹ := by
  simp [weight144, Weight.recip]

/-- Quartic normal-form monomial `f_1(z_1, z_2, z_3) = z_2² z̄_2²` on `ℂ³` for `Normalized`. -/
noncomputable def quarticF1 : Poly (Fin 3) :=
  Poly.zmono ![0, 2, 0] ![0, 2, 0]

/-- Polynomial `z_1 + z̄_1 + z_2² z̄_2² ∈ ℋ(1; (1, 4, 4))` representing `quarticRho1`. -/
noncomputable def quarticPoly : Poly (Fin 3) :=
  Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.z 1 * Poly.zbar 1 * Poly.zbar 1

/-- Plurisubharmonic defining function `ρ_1(z_1, z_2, z_3) = 2 Re z_1 + ‖z_2‖⁴` on `ℂ³`. -/
noncomputable def quarticRho1 (z : Cn 3) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 4

theorem cplx_quarticRho1_eq_toFn : cplx quarticRho1 = Poly.toFn quarticPoly := by
  funext z
  simp only [cplx, quarticRho1, quarticPoly, Poly.toFn, Poly.zeval_add, Poly.zeval_mul,
    Poly.zeval_z, Poly.zeval_zbar, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hre : (2 : ℂ) * ((z 0).re : ℂ) = (z 0 : ℂ) + conj (z 0 : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hnorm : ((‖z 1‖ : ℂ) ^ 4) = (z 1 : ℂ) * (z 1 : ℂ) * conj (z 1 : ℂ) * conj (z 1 : ℂ) := by
    have h2 : ((‖z 1‖ : ℂ) ^ 2) = (z 1 : ℂ) * conj (z 1 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    calc ((‖z 1‖ : ℂ) ^ 4) = ((‖z 1‖ : ℂ) ^ 2) ^ 2 := by ring
      _ = ((z 1 : ℂ) * conj (z 1 : ℂ)) ^ 2 := by rw [h2]
      _ = (z 1 : ℂ) * (z 1 : ℂ) * conj (z 1 : ℂ) * conj (z 1 : ℂ) := by ring
  rw [hre, hnorm]

theorem quarticPoly_mem_Hclass : quarticPoly ∈ Hclass weight144.recip 1 := by
  have hz0 : (Poly.z (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip 1 := by
    rw [← weight144_recip_zero]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight144.recip weight144.recip) (Sum.inl (0 : Fin 3))
  have hzb0 : (Poly.zbar (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip 1 := by
    rw [← weight144_recip_zero]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight144.recip weight144.recip) (Sum.inr (0 : Fin 3))
  have hz1 : (Poly.z (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip (4 : ℝ)⁻¹ := by
    rw [← weight144_recip_one]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight144.recip weight144.recip) (Sum.inl (1 : Fin 3))
  have hzb1 : (Poly.zbar (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip (4 : ℝ)⁻¹ := by
    rw [← weight144_recip_one]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight144.recip weight144.recip) (Sum.inr (1 : Fin 3))
  have h4 : Poly.z 1 * Poly.z 1 * Poly.zbar 1 * Poly.zbar 1 ∈ Hclass weight144.recip 1 := by
    have hm := Hclass.mul (Hclass.mul (Hclass.mul hz1 hz1) hzb1) hzb1
    norm_num at hm
    exact hm
  exact Hclass.add (Hclass.add hz0 hzb0) h4

theorem contDiff_quarticRho1 : ContDiff ℝ ∞ quarticRho1 := by
  have heq : quarticRho1 = fun z => (Poly.toFn quarticPoly z).re := by
    funext z
    have hc := congrFun cplx_quarticRho1_eq_toFn z
    simpa [cplx] using congrArg Complex.re hc
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn quarticPoly)

theorem dz_quarticRho1 (k : Fin 3) (z : Cn 3) :
    dz k (cplx quarticRho1) z =
      if k = 0 then 1
      else if k = 1 then 2 * z 1 * conj (z 1) ^ 2
      else 0 := by
  rw [cplx_quarticRho1_eq_toFn, Poly.dz_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
    ring
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

theorem dzbar_quarticRho1 (k : Fin 3) (z : Cn 3) :
    dzbar k (cplx quarticRho1) z =
      if k = 0 then 1
      else if k = 1 then 2 * z 1 ^ 2 * conj (z 1)
      else 0 := by
  rw [cplx_quarticRho1_eq_toFn, Poly.dzbar_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
    ring
  · simp [quarticPoly, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

theorem dz_dzbar_quarticRho1 (j k : Fin 3) (z : Cn 3) :
    dz j (dzbar k (cplx quarticRho1)) z =
      if j = 1 ∧ k = 1 then 4 * z 1 * conj (z 1) else 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have hb : dzbar 0 (cplx quarticRho1) = fun _ => 1 := by
      funext w; simp [dzbar_quarticRho1]
    rw [hb]
    simp [dz, dzDir]
  · let p1 : Poly (Fin 3) := MvPolynomial.C (2 : ℂ) * Poly.z 1 * Poly.z 1 * Poly.zbar 1
    have hb : dzbar 1 (cplx quarticRho1) = Poly.toFn p1 := by
      funext w
      rw [dzbar_quarticRho1]
      simp only [one_ne_zero, ↓reduceIte, p1, Poly.toFn, Poly.zeval_mul, Poly.zeval_C,
        Poly.zeval_z, Poly.zeval_zbar]
      ring
    rw [hb, Poly.dz_toFn]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp [p1, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
    · simp [p1, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
      ring
    · simp [p1, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  · have hb : dzbar 2 (cplx quarticRho1) = fun _ => 0 := by
      funext w; simp [dzbar_quarticRho1]
    rw [hb]
    simp [dz, dzDir]

theorem LeviForm_quarticRho1 (z ξ η : Cn 3) :
    LeviForm quarticRho1 z ξ η = 4 * z 1 * conj (z 1) * ξ 1 * conj (η 1) := by
  rw [LeviForm_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, dz_dzbar_quarticRho1]
  simp

theorem isLocalDefining_quarticRho1 : IsLocalDefining Set.univ quarticRho1 where
  isOpen := isOpen_univ
  smooth := contDiff_quarticRho1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_quarticRho1]⟩

theorem isPshOn_quarticRho1 : IsPshOn Set.univ quarticRho1 := by
  refine ⟨(contDiff_quarticRho1.of_le (by decide)).contDiffOn, fun z _ ξ => ?_⟩
  have h : LeviForm quarticRho1 z ξ ξ = ((4 * ‖z 1‖ ^ 2 * ‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [LeviForm_quarticRho1]
    have hz : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hξ : ξ 1 * conj (ξ 1) = ((‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc 4 * z 1 * conj (z 1) * ξ 1 * conj (ξ 1)
        = 4 * (z 1 * conj (z 1)) * (ξ 1 * conj (ξ 1)) := by ring
      _ = 4 * ((‖z 1‖ ^ 2 : ℝ) : ℂ) * ((‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by rw [hz, hξ]
      _ = ((4 * ‖z 1‖ ^ 2 * ‖ξ 1‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_re]
  positivity

theorem leviRank_quarticRho1_zero : leviRank quarticRho1 0 = 0 := by
  have hnull : leviNull quarticRho1 0 = holTangent quarticRho1 0 := by
    apply le_antisymm (leviNull_le_holTangent _ _)
    intro ξ hξ
    refine ⟨hξ, fun η _ => ?_⟩
    simp [LeviForm_quarticRho1]
  rw [leviRank, hnull, Nat.sub_self]

/-- Boundary system `Σ` of rank `p = 0` and codimension `2` (`η = 1`) for `quarticRho1` at `0 ∈ ℂ³`. -/
noncomputable def quarticSys : BoundarySystem 3 Set.univ 0 0 1 where
  r := fun k => if k = 0 then quarticRho1 else fun _ => 0
  L := fun _ => 0
  c := fun _ => 1
  w := fun _ => []
  useIm := fun _ => false
  hn := by decide
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_quarticRho1
  r1_zero := by change quarticRho1 0 = 0; simp [quarticRho1]
  rank_eq := leviRank_quarticRho1_zero
  rk_smooth _ hk1 hkv := by omega
  Lj_smooth _ hj1 hjv := by omega
  ck_pos _ hk1 hkv := by omega
  bs1_tang _ hj1 hjp := by omega
  bs1_inv := by simp
  bs2_a _ hk1 hkv := by omega
  bs2_b _ hk1 hkv := by omega
  bs2_c _ hk1 hkv := by omega
  bs2_d _ hk1 hkv := by omega
  bs2_e _ hk1 hkv := by omega

theorem quarticSys_homog : quarticSys ∈ HomogeneousSystem 0 1 weight144 := by
  refine ⟨⟨weight144_props.1.hasBaseWeights, ?_, fun _ hk1 hkv => by omega⟩, ?_⟩
  · change cplx quarticRho1 ∈ Aclass weight144.recip (weight144.recip 0)
    rw [weight144_recip_zero, cplx_quarticRho1_eq_toFn]
    exact toFn_mem_Aclass_of_mem_Hclass quarticPoly_mem_Hclass
  · rw [isHomogRelativeTo_univ_iff]
    refine ⟨?_, fun _ hk1 hkv => by omega, fun _ hi1 hiv => by omega⟩
    change cplx quarticRho1 ∈ HclassFn weight144.recip (weight144.recip 0)
    rw [weight144_recip_zero]
    exact ⟨quarticPoly, quarticPoly_mem_Hclass, cplx_quarticRho1_eq_toFn⟩

theorem quarticSys_norm : Normalized 0 1 quarticSys.toBoundaryData := by
  refine ⟨{
    hpv := le_rfl
    hvn := by decide
    f := fun i => if i = 0 then quarticF1 else 0
    noPure := fun i hi => by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp only [↓reduceIte]
      have hzm : W2.IsZMixed quarticF1 := by
        intro α β hc
        rw [quarticF1, Poly.zcoeff_zmono] at hc
        by_cases h : (![0, 2, 0] : Fin 3 → ℕ) = α ∧ (![0, 2, 0] : Fin 3 → ℕ) = β
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨fun ha => by have := congrFun ha 1; simp at this,
            fun hb => by have := congrFun hb 1; simp at this⟩
        · simp [h] at hc
      exact hzm.withoutPureTerms
    dep_base := fun i hi => by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp only [↓reduceIte, W2.DependsOnZFrom, W2.DependsOnZ]
      intro α β hc m hm
      rw [quarticF1, Poly.zcoeff_zmono] at hc
      by_cases h : (![0, 2, 0] : Fin 3 → ℕ) = α ∧ (![0, 2, 0] : Fin 3 → ℕ) = β
      · obtain ⟨rfl, rfl⟩ := h
        have hm0 : m = 0 := Fin.ext (by simp at hm; omega)
        subst hm0; simp
      · simp [h] at hc
    dep_rk := fun _ hk1 hkv => by omega
    eq_rk := fun _ hk1 hkv => by omega
    eq_r1 := fun z => by
      change cplx quarticRho1 z = _
      have hf1 : Poly.toFn quarticF1 z = (z 1 : ℂ) ^ 2 * conj (z 1 : ℂ) ^ 2 := by
        simp [quarticF1, Poly.toFn, Poly.zeval_mono, Fin.prod_univ_three]
      simp [quarticRho1, cplx, hf1]
      have h2 : ((‖z 1‖ : ℂ) ^ 2) = (z 1 : ℂ) * conj (z 1 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc ((‖z 1‖ : ℂ) ^ 4) = ((‖z 1‖ : ℂ) ^ 2) ^ 2 := by ring
        _ = ((z 1 : ℂ) * conj (z 1 : ℂ)) ^ 2 := by rw [h2]
        _ = (z 1 : ℂ) ^ 2 * conj (z 1 : ℂ) ^ 2 := by ring
  }⟩

/-- Explicit non-constant canonical `(1,0)` field `L'_2 = -2 z_2 z̄_2² ∂_{z_1} + ∂_{z_2}` on `ℂ³`. -/
noncomputable def quarticL2 : VField 3 :=
  VField.ofCoeff ![fun z => -2 * z 1 * conj (z 1) ^ 2, fun _ => 1, fun _ => 0]

/-- Explicit canonical `(1,0)` field `L'_3 = ∂_{z_3}` on `ℂ³`. -/
noncomputable def quarticL3 : VField 3 :=
  VField.coord 2

/-- Worked §10-model on `ℂ³` (`n = 3, p = 0, η = 1`) built via `model10.ofTailFields`. -/
noncomputable def quarticModel : model10 3 0 1 :=
  model10.ofTailFields
    (hpη := le_rfl)
    (hηn := le_rfl)
    (Λ' := weight144)
    (Λ'_std := weight144_props.1)
    (Λ'_gamma := weight144_props.2)
    (sys := quarticSys)
    (sys_homog := quarticSys_homog)
    (sys_norm := quarticSys_norm)
    (rho1_psh := isPshOn_quarticRho1)
    (ctype_eq := by
      ext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp [commutatorMultitypeV, Weight.prefixTuple, weight144])
    (sys_L_tangent := fun _ hk1 hkη => by omega)
    (canon_mat_unit := fun z => by
      have hmat : canonicalMatrix quarticSys.toBoundaryData 0 1 (by omega) z = 1 := by
        ext r i
        have hr : r = 0 := Fin.ext (by omega)
        have hi : i = 0 := Fin.ext (by omega)
        subst hr; subst hi
        simp [canonicalMatrix, quarticSys, dz_quarticRho1]
      rw [hmat]
      exact isUnit_one)
    (L_tail := fun i => if i = 1 then quarticL2 else quarticL3)
    (htail_coeff := fun i hi l hl z => by
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
        rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;>
        simp [quarticL2, quarticL3, VField.coord])
    (htail_T := fun i hi => by
      refine ⟨fun z _ => ?_, fun _ hm1 hmp => by omega, fun _ hk1 hkη => by omega⟩
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · change quarticL2.apply (cplx quarticRho1) z = 0
        rw [VField.apply_def, Fin.sum_univ_three]
        simp [quarticL2, dz_quarticRho1]
      · change quarticL3.apply (cplx quarticRho1) z = 0
        rw [VField.apply_def, Fin.sum_univ_three]
        simp [quarticL3, VField.coord, dz_quarticRho1])
    (htail_homog := fun i hi => by
      have hz1 : (Poly.z (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip (4 : ℝ)⁻¹ := by
        rw [← weight144_recip_one]
        exact MvPolynomial.isWeightedHomogeneous_X ℂ
          (Sum.elim weight144.recip weight144.recip) (Sum.inl (1 : Fin 3))
      have hzb1 : (Poly.zbar (1 : Fin 3) : Poly (Fin 3)) ∈ Hclass weight144.recip (4 : ℝ)⁻¹ := by
        rw [← weight144_recip_one]
        exact MvPolynomial.isWeightedHomogeneous_X ℂ
          (Sum.elim weight144.recip weight144.recip) (Sum.inr (1 : Fin 3))
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · intro k
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · refine ⟨(-2 : ℂ) • (Poly.z 1 * Poly.zbar 1 * Poly.zbar 1), ?_, ?_⟩
          · have hdiff : weight144.recip 0 - weight144.recip 1 = (3 / 4 : ℝ) := by
              rw [weight144_recip_zero, weight144_recip_one]; norm_num
            rw [hdiff]
            have hm := Hclass.mul (Hclass.mul hz1 hzb1) hzb1
            norm_num at hm
            exact Hclass.smul (-2 : ℂ) hm
          · funext z
            change quarticL2.coeff 0 z =
              Poly.toFn ((-2 : ℂ) • (Poly.z 1 * Poly.zbar 1 * Poly.zbar 1)) z
            rw [quarticL2, VField.coeff_ofCoeff, MvPolynomial.smul_eq_C_mul]
            simp only [Matrix.cons_val_zero, Poly.toFn, Poly.zeval_mul, Poly.zeval_C,
              Poly.zeval_z, Poly.zeval_zbar]
            ring
        · refine ⟨Poly.zmono 0 0, ?_, ?_⟩
          · rw [sub_self]
            simpa [Hclass, wt] using Poly.isHomog_zmono weight144.recip (0 : Fin 3 → ℕ) 0
          · funext z
            simp [quarticL2, Poly.toFn, Poly.zeval_mono]
        · exact ⟨0, zero_mem_Hclass _ _, by funext z; simp [quarticL2, Poly.toFn, Poly.zeval]⟩
      · intro k
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact ⟨0, zero_mem_Hclass _ _, by
            funext z; simp [quarticL3, VField.coord, Poly.toFn, Poly.zeval]⟩
        · exact ⟨0, zero_mem_Hclass _ _, by
            funext z; simp [quarticL3, VField.coord, Poly.toFn, Poly.zeval]⟩
        · refine ⟨Poly.zmono 0 0, ?_, ?_⟩
          · rw [sub_self]
            simpa [Hclass, wt] using Poly.isHomog_zmono weight144.recip (0 : Fin 3 → ℕ) 0
          · funext z
            simp [quarticL3, VField.coord, Poly.toFn, Poly.zeval_mono])

private theorem evalListD_quarticL3_zero (f : Cn 3 → ℂ) :
    ∀ Ls : _root_.List (CVField 3),
      (∀ Z ∈ Ls, Z = CVField.ofHol quarticL3 ∨ Z = CVField.ofBar quarticL3) →
      evalListD f Ls = 0
  | [], _ => rfl
  | [_], _ => rfl
  | [X, Y], hLs => by
    have hX := hLs X _root_.List.mem_cons_self
    have hY := hLs Y (_root_.List.mem_cons_of_mem _ _root_.List.mem_cons_self)
    have hbr_hol : (X.bracket Y).hol = 0 := by
      funext z
      apply Cn.ext
      intro k
      change X.apply (Y.coeff k) z - Y.apply (X.coeff k) z = 0
      have hXc : ∃ c : ℂ, X.coeff k = fun _ => c := by
        rcases hX with rfl | rfl
        · exact ⟨(Cn.e 2 : Cn 3) k, rfl⟩
        · exact ⟨0, rfl⟩
      have hYc : ∃ c : ℂ, Y.coeff k = fun _ => c := by
        rcases hY with rfl | rfl
        · exact ⟨(Cn.e 2 : Cn 3) k, rfl⟩
        · exact ⟨0, rfl⟩
      rcases hXc with ⟨cx, hcx⟩
      rcases hYc with ⟨cy, hcy⟩
      rw [hcx, hcy, cvfield_apply_const, cvfield_apply_const]
      simp
    funext z
    rw [evalListD_pair]
    simp [CVField.d, hbr_hol, dAt_def]
  | Z :: Z₁ :: Z₂ :: rest, hLs => by
    rw [evalListD_cons_of_two_le _ Z (by simp)]
    have ih := evalListD_quarticL3_zero f (Z₁ :: Z₂ :: rest)
      (fun W hW => hLs W (_root_.List.mem_cons_of_mem _ hW))
    rw [ih]
    exact cvfield_apply_const Z 0

/-- Verifies weight projections, non-constant canonical field `L'_2 = quarticL2`, coordinate
reduction along `q_θ = (0, 0, θ_0)`, and the contrast `quarticModel.HypVj 2 0` vs
`¬ quarticModel.HypVj 1 0`. -/
theorem quarticModel_canonical_and_slices :
    quarticModel.m = 4 ∧
      quarticModel.L' 1 = quarticL2 ∧
      quarticModel.L' 2 = quarticL3 ∧
      quarticModel.L' 1 (Cn.mk ![0, 1, 0]) ≠ Cn.e 1 ∧
      (∀ θ : Cn 1, quarticModel.L' 1 (quarticModel.q 1 θ) = Cn.e 1) ∧
      quarticModel.HypVj 2 0 ∧
      ¬ quarticModel.HypVj 1 0 := by
  have hL1 : quarticModel.L' 1 = quarticL2 := by
    symm
    refine quarticModel.L'_eq_of_satisfiesTOn (by decide) ?_ ?_
    · refine ⟨fun z _ => ?_, fun _ hm1 hmp => by omega, fun _ hk1 hkη => by omega⟩
      change quarticL2.apply (cplx quarticRho1) z = 0
      rw [VField.apply_def, Fin.sum_univ_three]
      simp [quarticL2, dz_quarticRho1]
    · intro l hl z
      rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> simp [quarticL2]
  have hL2 : quarticModel.L' 2 = quarticL3 := by
    symm
    refine quarticModel.L'_eq_of_satisfiesTOn (by decide) ?_ ?_
    · refine ⟨fun z _ => ?_, fun _ hm1 hmp => by omega, fun _ hk1 hkη => by omega⟩
      change quarticL3.apply (cplx quarticRho1) z = 0
      rw [VField.apply_def, Fin.sum_univ_three]
      simp [quarticL3, VField.coord, dz_quarticRho1]
    · intro l hl z
      rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> simp [quarticL3, VField.coord]
  refine ⟨?_, hL1, hL2, ?_, ?_, ?_, ?_⟩
  · change weight144.toRealTuple 1 = 4
    simp [weight144, Weight.toRealTuple, Weight.recip]
  · rw [hL1]
    intro heq
    have h0 := congrArg (fun v : Cn 3 => v 0) heq
    simp [quarticL2] at h0
  · intro θ
    apply quarticModel.L'_eq_coord_of_deriv_zero (by decide)
    · change dz 1 (cplx quarticRho1) (sliceBasePoint 1 1 θ) = 0
      have hq1 : sliceBasePoint 1 (1 : Fin 3) θ 1 = 0 :=
        sliceBasePoint_apply_le (by decide) θ le_rfl
      simp [dz_quarticRho1, hq1]
    · intro _ hk1 hkη; omega
    · intro _ hm1 hmp; omega
  · have hq0 : quarticModel.q 2 0 = 0 :=
      sliceBasePoint_last (η := 1) (j := (2 : Fin 3)) (by decide) rfl 0
    refine ⟨⟨by rw [hq0]; change quarticRho1 0 = 0; simp [quarticRho1],
      fun _ hk1 hkη => by omega⟩, ?_⟩
    intro w hw _ _
    have hmem : ∀ Z ∈ Word.realize quarticModel.L' w,
        Z = CVField.ofHol quarticL3 ∨ Z = CVField.ofBar quarticL3 := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, b⟩, hxb, rfl⟩
      have hidx : idx = 2 := by
        rcases hw.2 (idx, b) hxb with ⟨hk1, hkη⟩ | heq
        · omega
        · exact heq
      rw [hidx, hL2]
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [evalListD_quarticL3_zero _ _ hmem]
    rfl
  · intro hV
    let w4 : Word 3 := [(1, false), (1, true), (1, false), (1, true)]
    have hw4_slice : IsSliceWord 0 1 (1 : Fin 3) w4 := by
      refine ⟨by decide, fun x hx => ?_⟩
      simp only [w4, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Or.inr rfl
    have hw4_ord : w4.IsOrdered := by
      simp [w4, Word.IsOrdered]
    have hw4_wt : quarticModel.lowerWtSum w4 < 1 := by
      have h0 : quarticModel.lowerWtSum w4 = 0 := by
        unfold model10.lowerWtSum
        rw [Fin.sum_univ_three]
        simp
      linarith
    have hvan := hV.2 w4 hw4_slice hw4_ord hw4_wt
    have hq0 : quarticModel.q 1 0 = 0 := sliceEmbed_zero_zero 1 1
    rw [hq0] at hvan
    have hreal : Word.realize quarticModel.L' w4 =
        [CVField.ofHol quarticL2, CVField.ofBar quarticL2,
         CVField.ofHol quarticL2, CVField.ofBar quarticL2] := by
      simp only [w4, Word.realize, _root_.List.map_cons, _root_.List.map_nil,
        Bool.false_eq_true, ↓reduceIte, hL1]
    rw [hreal] at hvan
    let p_g2 : Poly (Fin 3) := MvPolynomial.C (4 : ℂ) * Poly.z 1 * Poly.zbar 1
    let p_g3 : Poly (Fin 3) := MvPolynomial.C (4 : ℂ) * Poly.z 1
    have hg2 : evalListD (cplx quarticModel.rho1)
        [CVField.ofHol quarticL2, CVField.ofBar quarticL2] = Poly.toFn p_g2 := by
      funext z
      rw [evalListD_pair]
      change dAt (cplx quarticRho1) z
        (((CVField.ofHol quarticL2).bracket (CVField.ofBar quarticL2)).hol z) = _
      rw [dAt_def, Fin.sum_univ_three]
      have hdz : ∀ k : Fin 3, k ≠ 0 →
          ((CVField.ofHol quarticL2).bracket (CVField.ofBar quarticL2)).hol z k = 0 := by
        intro k hk
        change (CVField.ofHol quarticL2).apply ((CVField.ofBar quarticL2).coeff k) z -
          (CVField.ofBar quarticL2).apply ((CVField.ofHol quarticL2).coeff k) z = 0
        have hc1 : (CVField.ofBar quarticL2).coeff k = fun _ => 0 := rfl
        have hc2 : (CVField.ofHol quarticL2).coeff k = fun _ => if k = 1 then 1 else 0 := by
          funext w
          rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp [CVField.coeff, quarticL2]
        rw [hc1, hc2, cvfield_apply_const, cvfield_apply_const]
        simp
      have hbr0 : ((CVField.ofHol quarticL2).bracket (CVField.ofBar quarticL2)).hol z 0 =
          4 * z 1 * conj (z 1) := by
        change (CVField.ofHol quarticL2).apply ((CVField.ofBar quarticL2).coeff 0) z -
          (CVField.ofBar quarticL2).apply ((CVField.ofHol quarticL2).coeff 0) z = _
        have hc1 : (CVField.ofBar quarticL2).coeff 0 = fun _ => 0 := rfl
        let q0 : Poly (Fin 3) := MvPolynomial.C (-2 : ℂ) * Poly.z 1 * Poly.zbar 1 * Poly.zbar 1
        have hc2 : (CVField.ofHol quarticL2).coeff 0 = Poly.toFn q0 := by
          funext w
          simp only [CVField.coeff, CVField.ofHol_hol, VField.coeff, quarticL2,
            VField.ofCoeff_apply, Matrix.cons_val_zero, q0, Poly.toFn, Poly.zeval_mul,
            Poly.zeval_C, Poly.zeval_z, Poly.zeval_zbar]
          ring
        rw [hc1, hc2, cvfield_apply_const]
        simp only [Pi.zero_apply, zero_sub, CVField.apply_ofBar, VField.applyBar_def,
          Fin.sum_univ_three, Poly.dzbar_toFn]
        simp [quarticL2, q0, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
        ring
      rw [hbr0, hdz 1 (by decide), hdz 2 (by decide)]
      simp [dz_quarticRho1, p_g2, Poly.toFn]
    have hg3 : evalListD (cplx quarticModel.rho1)
        [CVField.ofBar quarticL2, CVField.ofHol quarticL2, CVField.ofBar quarticL2] =
        Poly.toFn p_g3 := by
      rw [evalListD_cons_of_two_le _ _ (by decide), hg2]
      funext z
      rw [CVField.apply_ofBar, VField.applyBar_def, Fin.sum_univ_three]
      simp [Poly.dzbar_toFn, quarticL2, p_g2, p_g3, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
    rw [evalListD_cons_of_two_le _ _ (by decide), hg3] at hvan
    rw [CVField.apply_ofHol, VField.apply_def, Fin.sum_univ_three] at hvan
    simp [Poly.dz_toFn, quarticL2, p_g3, Poly.toFn, Poly.zeval, Poly.z] at hvan

/-! ## 4. Worked rank-`1` §10-model on `ℂ⁴` (`siegelModel4 : model10 4 1 2`) -/

private theorem two_mem_adm_bot1 : (2 : ℝ) ∈ adm (⊥ : Weight 1) := by
  have hfin : (⊥ : Weight 1).IsFinite := fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp
  refine natCast_mem_adm hfin (N := 2) (by decide) fun i => ?_
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simp [Weight.toRealTuple]

/-- Prefix weight `(1, 2) ∈ Γ_2`. -/
noncomputable def weight12' : Weight 2 :=
  extendWeight 2 (⊥ : Weight 1) two_mem_adm_bot1

private theorem three_mem_adm_weight12' : (3 : ℝ) ∈ adm weight12' := by
  have hfin : weight12'.IsFinite := extendWeight_isFinite _ _
  refine natCast_mem_adm hfin (N := 3) (by decide) fun i => ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [weight12', Weight.toRealTuple, Weight.recip]
  · simp [weight12', Weight.toRealTuple, Weight.recip]; norm_num

/-- Standard finite weight `Λ' = (1, 2, 3, 3) ∈ Γ_{4, 3}` on `ℂ⁴`. -/
noncomputable def weight1233 : Weight 4 :=
  extendWeight 4 weight12' three_mem_adm_weight12'

theorem weight1233_props :
    IsStandardWeight 1 weight1233 ∧ weight1233.InGammaNV 3 := by
  refine ⟨⟨extendWeight_isFinite _ _, ⟨fun _ => ?_, fun j hj1 hjp => ?_⟩, fun j hj => ?_⟩,
    extendWeight_inGammaNV _ _⟩
  · simp [weight1233, weight12']
  · have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simp [weight1233, weight12']
  · rw [weight1233, extendWeight_apply_of_ge _ _ j hj]

@[simp] theorem weight1233_recip_zero : weight1233.recip 0 = 1 := by
  simp [weight1233, weight12', Weight.recip]

@[simp] theorem weight1233_recip_one : weight1233.recip 1 = (2 : ℝ)⁻¹ := by
  simp [weight1233, weight12', Weight.recip]

/-- Siegel polynomial `z_1 + z̄_1 + z_2 z̄_2` on `ℂ⁴`. -/
noncomputable def siegelPoly4 : Poly (Fin 4) :=
  Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1

/-- Siegel defining function `ρ_1(z_1, z_2, z_3, z_4) = 2 Re z_1 + ‖z_2‖²` on `ℂ⁴`. -/
noncomputable def siegelRho4 (z : Cn 4) : ℝ :=
  2 * (z 0).re + ‖z 1‖ ^ 2

/-- Special tangential `(1,0)` field `L'_2 = -z̄_2 ∂_{z_1} + ∂_{z_2}` on `ℂ⁴` (`IsTailTangent 2`). -/
noncomputable def siegelL2_4 : VField 4 :=
  VField.ofCoeff ![fun z => -conj (z 1), fun _ => 1, fun _ => 0, fun _ => 0]

theorem cplx_siegelRho4_eq_toFn : cplx siegelRho4 = Poly.toFn siegelPoly4 := by
  funext z
  simp only [cplx, siegelRho4, siegelPoly4, Poly.toFn, Poly.zeval_add, Poly.zeval_mul,
    Poly.zeval_z, Poly.zeval_zbar, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hre : (2 : ℂ) * ((z 0).re : ℂ) = (z 0 : ℂ) + conj (z 0 : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hnorm : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = (z 1 : ℂ) * conj (z 1 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hre, hnorm]

theorem siegelPoly4_mem_Hclass : siegelPoly4 ∈ Hclass weight1233.recip 1 := by
  have hz0 : (Poly.z (0 : Fin 4) : Poly (Fin 4)) ∈ Hclass weight1233.recip 1 := by
    rw [← weight1233_recip_zero]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight1233.recip weight1233.recip) (Sum.inl (0 : Fin 4))
  have hzb0 : (Poly.zbar (0 : Fin 4) : Poly (Fin 4)) ∈ Hclass weight1233.recip 1 := by
    rw [← weight1233_recip_zero]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight1233.recip weight1233.recip) (Sum.inr (0 : Fin 4))
  have hz1 : (Poly.z (1 : Fin 4) : Poly (Fin 4)) ∈ Hclass weight1233.recip (2 : ℝ)⁻¹ := by
    rw [← weight1233_recip_one]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight1233.recip weight1233.recip) (Sum.inl (1 : Fin 4))
  have hzb1 : (Poly.zbar (1 : Fin 4) : Poly (Fin 4)) ∈ Hclass weight1233.recip (2 : ℝ)⁻¹ := by
    rw [← weight1233_recip_one]
    exact MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight1233.recip weight1233.recip) (Sum.inr (1 : Fin 4))
  have hm1 : Poly.z 1 * Poly.zbar 1 ∈ Hclass weight1233.recip 1 := by
    have hm := Hclass.mul hz1 hzb1
    norm_num at hm
    exact hm
  exact Hclass.add (Hclass.add hz0 hzb0) hm1

theorem contDiff_siegelRho4 : ContDiff ℝ ∞ siegelRho4 := by
  have heq : siegelRho4 = fun z => (Poly.toFn siegelPoly4 z).re := by
    funext z
    have hc := congrFun cplx_siegelRho4_eq_toFn z
    simpa [cplx] using congrArg Complex.re hc
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn siegelPoly4)

theorem dz_siegelRho4 (k : Fin 4) (z : Cn 4) :
    dz k (cplx siegelRho4) z = if k = 0 then 1 else if k = 1 then conj (z 1) else 0 := by
  rw [cplx_siegelRho4_eq_toFn, Poly.dz_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [siegelPoly4, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

theorem dz_dzbar_siegelRho4 (j k : Fin 4) (z : Cn 4) :
    dz j (dzbar k (cplx siegelRho4)) z = if j = 1 ∧ k = 1 then 1 else 0 := by
  have hdzbar : ∀ m : Fin 4, dzbar m (cplx siegelRho4) =
      if m = 0 then (fun _ => 1) else if m = 1 then (fun w => w 1) else (fun _ => 0) := by
    intro m
    funext w
    rw [cplx_siegelRho4_eq_toFn, Poly.dzbar_toFn]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp [siegelPoly4, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hdzbar 0]; simp [dz, dzDir]
  · rw [hdzbar 1]; simp only [one_ne_zero, ↓reduceIte]; rw [dz_coord]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp
  · rw [hdzbar 2]; simp [dz, dzDir]
  · rw [hdzbar 3]; simp [dz, dzDir]

theorem LeviForm_siegelRho4 (z ξ η : Cn 4) :
    LeviForm siegelRho4 z ξ η = ξ 1 * conj (η 1) := by
  rw [LeviForm_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, dz_dzbar_siegelRho4]
  simp

theorem leviRank_siegelRho4_zero : leviRank siegelRho4 0 = 1 := by
  have hmem_tan : ∀ ξ : Cn 4, ξ ∈ holTangent siegelRho4 0 ↔ ξ 0 = 0 := by
    intro ξ
    rw [mem_holTangent, dAt_def, Fin.sum_univ_four]
    simp [dz_siegelRho4]
  have hmem_null : ∀ ξ : Cn 4, ξ ∈ leviNull siegelRho4 0 ↔ ξ 0 = 0 ∧ ξ 1 = 0 := by
    intro ξ
    rw [mem_leviNull_iff, hmem_tan]
    constructor
    · rintro ⟨h0, hall⟩
      have he1 : (Cn.e 1 : Cn 4) ∈ holTangent siegelRho4 0 := (hmem_tan _).mpr (by simp)
      have h1 := hall (Cn.e 1) he1
      rw [LeviForm_siegelRho4] at h1
      exact ⟨h0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun η _ => by simp [LeviForm_siegelRho4, h1]⟩
  let proj0 : Cn 4 →ₗ[ℂ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 4) : Cn 4 →L[ℂ] ℂ).toLinearMap
  have htan_eq : holTangent siegelRho4 0 = LinearMap.ker proj0 := by
    ext ξ; exact hmem_tan ξ
  have hsurj0 : Function.Surjective proj0 :=
    fun c => ⟨c • Cn.e 0, by simp [proj0]⟩
  have hdim_tan : Module.finrank ℂ (holTangent siegelRho4 0) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker proj0
    rw [LinearMap.range_eq_top.mpr hsurj0, finrank_top, Module.finrank_self, finrank_Cn,
      ← htan_eq] at h
    omega
  let proj01 : Cn 4 →ₗ[ℂ] ℂ × ℂ :=
    proj0.prod ((EuclideanSpace.proj (1 : Fin 4) : Cn 4 →L[ℂ] ℂ).toLinearMap)
  have hnull_eq : leviNull siegelRho4 0 = LinearMap.ker proj01 := by
    ext ξ; simp [hmem_null, proj01, proj0]
  have hsurj01 : Function.Surjective proj01 :=
    fun p => ⟨p.1 • Cn.e 0 + p.2 • Cn.e 1, by simp [proj01, proj0]⟩
  have hdim_null : Module.finrank ℂ (leviNull siegelRho4 0) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker proj01
    rw [LinearMap.range_eq_top.mpr hsurj01, finrank_top, Module.finrank_prod,
      Module.finrank_self, finrank_Cn, ← hnull_eq] at h
    omega
  simp [leviRank, hdim_tan, hdim_null]

/-- Siegel boundary system `Σ` of rank `p = 1` and codimension `2` (`η = 2`) on `ℂ⁴`. -/
noncomputable def siegelSys4 : BoundarySystem 4 Set.univ 0 1 2 where
  r := fun k => if k = 0 then siegelRho4 else fun _ => 0
  L := fun k => if k = 1 then siegelL2_4 else 0
  c := fun k => if k = 0 then 1 else 2
  w := fun _ => []
  useIm := fun _ => false
  hn := by decide
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def := {
    isOpen := isOpen_univ
    smooth := contDiff_siegelRho4.contDiffOn
    dr_ne := fun z _ => by
      rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
      exact ⟨0, by simp [dz_siegelRho4]⟩
  }
  r1_zero := by change siegelRho4 0 = 0; simp [siegelRho4]
  rank_eq := leviRank_siegelRho4_zero
  rk_smooth _ hk1 hkv := by omega
  Lj_smooth j hj1 hjv := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simp only [↓reduceIte, VField.contDiffOn_iff_coeff]
    intro k
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp only [siegelL2_4, VField.coeff_ofCoeff]
      exact ((Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj (1 : Fin 4) : Cn 4 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).neg).contDiffOn
    · simp only [siegelL2_4, VField.coeff_ofCoeff]; exact contDiffOn_const
    · simp only [siegelL2_4, VField.coeff_ofCoeff]; exact contDiffOn_const
    · simp only [siegelL2_4, VField.coeff_ofCoeff]; exact contDiffOn_const
  ck_pos _ hk1 hkv := by omega
  bs1_tang j hj1 hjp z _ := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simp only [↓reduceIte]
    change siegelL2_4.apply (cplx siegelRho4) z = 0
    rw [VField.apply_def, Fin.sum_univ_four]
    simp [siegelL2_4, dz_siegelRho4]
  bs1_inv := by
    let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun (i j : Fin 1) =>
      CVField.ddbar (cplx siegelRho4)
        (CVField.ofHol ((fun k : Fin 4 => if k = 1 then siegelL2_4 else 0) ⟨i.val + 1, by omega⟩))
        (CVField.ofBar ((fun k : Fin 4 => if k = 1 then siegelL2_4 else 0) ⟨j.val + 1, by omega⟩)) 0
    have hdet : M.det = 1 := by
      rw [Matrix.det_unique]
      change CVField.ddbar (cplx siegelRho4) (CVField.ofHol siegelL2_4) (CVField.ofBar siegelL2_4) 0 = 1
      rw [CVField.ddbar_ofHol_ofBar]
      change LeviForm siegelRho4 0 (siegelL2_4 0) (siegelL2_4 0) = 1
      simp [LeviForm_siegelRho4, siegelL2_4]
    change IsUnit M.det
    rw [hdet]
    exact isUnit_one
  bs2_a _ hk1 hkv := by omega
  bs2_b _ hk1 hkv := by omega
  bs2_c _ hk1 hkv := by omega
  bs2_d _ hk1 hkv := by omega
  bs2_e _ hk1 hkv := by omega

/-- Non-diagonal upper-unitriangular `2 × 2` canonical matrix `!![1, z̄_2; 0, 1]` of `siegelSys4`. -/
theorem canonicalMatrix_siegelSys4 (z : Cn 4) :
    canonicalMatrix siegelSys4.toBoundaryData 1 2 (by omega) z = !![1, conj (z 1); 0, 1] := by
  ext r i
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [canonicalMatrix, siegelSys4, dz_siegelRho4]
  · simp [canonicalMatrix, siegelSys4, dz_siegelRho4]
  · simp [canonicalMatrix, siegelSys4, LeviForm_siegelRho4, siegelL2_4]
  · simp [canonicalMatrix, siegelSys4, LeviForm_siegelRho4, siegelL2_4]

/-- Worked rank-`1` §10-model on `ℂ⁴` (`n = 4, p = 1, η = 2`). -/
noncomputable def siegelModel4 : model10 4 1 2 :=
  model10.ofTailFields
    (hpη := le_rfl)
    (hηn := le_rfl)
    (Λ' := weight1233)
    (Λ'_std := weight1233_props.1)
    (Λ'_gamma := weight1233_props.2)
    (sys := siegelSys4)
    (sys_homog := by
      refine ⟨⟨weight1233_props.1.hasBaseWeights, ?_, fun _ hk1 hkv => by omega⟩, ?_⟩
      · change cplx siegelRho4 ∈ Aclass weight1233.recip (weight1233.recip 0)
        rw [weight1233_recip_zero, cplx_siegelRho4_eq_toFn]
        exact toFn_mem_Aclass_of_mem_Hclass siegelPoly4_mem_Hclass
      · rw [isHomogRelativeTo_univ_iff]
        have hf0 : (⟨0, siegelSys4.hn⟩ : Fin 4) = 0 := rfl
        refine ⟨⟨siegelPoly4, by rw [hf0, weight1233_recip_zero]; exact siegelPoly4_mem_Hclass,
          cplx_siegelRho4_eq_toFn⟩, fun _ hk1 hkv => by omega, fun i hi1 hiv => ?_⟩
        have hi : i = 1 := Fin.ext (by omega)
        subst hi
        intro j
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · refine ⟨(-1 : ℂ) • Poly.zbar 1, ?_, ?_⟩
          · have hdiff : weight1233.recip 0 - weight1233.recip 1 = (2 : ℝ)⁻¹ := by
              rw [weight1233_recip_zero, weight1233_recip_one]; norm_num
            rw [hdiff]
            have hzb1 : (Poly.zbar (1 : Fin 4) : Poly (Fin 4)) ∈ Hclass weight1233.recip (2 : ℝ)⁻¹ := by
              rw [← weight1233_recip_one]
              exact MvPolynomial.isWeightedHomogeneous_X ℂ
                (Sum.elim weight1233.recip weight1233.recip) (Sum.inr (1 : Fin 4))
            exact Hclass.smul (-1 : ℂ) hzb1
          · funext z
            rw [MvPolynomial.smul_eq_C_mul]
            simp [siegelSys4, siegelL2_4, Poly.toFn, Poly.zeval, Poly.zbar]
        · refine ⟨Poly.zmono 0 0, ?_, ?_⟩
          · rw [sub_self]
            simpa [Hclass, wt] using Poly.isHomog_zmono weight1233.recip (0 : Fin 4 → ℕ) 0
          · funext z; simp [siegelSys4, siegelL2_4, Poly.toFn, Poly.zeval_mono]
        · exact ⟨0, zero_mem_Hclass _ _, by funext z; simp [siegelSys4, siegelL2_4, Poly.toFn, Poly.zeval]⟩
        · exact ⟨0, zero_mem_Hclass _ _, by funext z; simp [siegelSys4, siegelL2_4, Poly.toFn, Poly.zeval]⟩)
    (sys_norm := ⟨{
      hpv := le_rfl
      hvn := by decide
      f := fun _ => 0
      noPure := fun _ _ => W2.withoutPureTerms_zero
      dep_base := fun _ _ => W2.dependsOnZ_zero _
      dep_rk := fun _ hk1 hkv => by omega
      eq_rk := fun _ hk1 hkv => by omega
      eq_r1 := fun z => by
        change cplx siegelRho4 z = _
        simp [cplx, siegelRho4, Poly.toFn, Poly.zeval]
    }⟩)
    (rho1_psh := by
      refine ⟨(contDiff_siegelRho4.of_le (by decide)).contDiffOn, fun z _ ξ => ?_⟩
      change 0 ≤ (LeviForm siegelRho4 z ξ ξ).re
      rw [LeviForm_siegelRho4, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _)
    (ctype_eq := by
      ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [commutatorMultitypeV, Weight.prefixTuple, weight1233, weight12']
      · simp [commutatorMultitypeV, commutatorEntry_of_le_p siegelSys4 (k := 1) le_rfl le_rfl,
          Weight.prefixTuple, weight1233, weight12'])
    (sys_L_tangent := fun k hk1 hkη l hl z => by
      have hk : k = 1 := Fin.ext (by omega)
      subst hk
      rcases (by omega : l = 2 ∨ l = 3) with rfl | rfl <;> simp [siegelSys4, siegelL2_4])
    (canon_mat_unit := fun z => by
      rw [canonicalMatrix_siegelSys4, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      simp)
    (L_tail := fun i => VField.coord i)
    (htail_coeff := fun i _ l _ z => by simp [VField.coord, eq_comm])
    (htail_T := fun i hi => by
      refine ⟨fun z _ => ?_, fun m hm1 hmp z _ => ?_, fun _ hk1 hkη => by omega⟩
      · rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;>
          (change (VField.coord _).apply (cplx siegelRho4) z = 0;
           rw [VField.apply_def, Fin.sum_univ_four];
           simp [VField.coord, dz_siegelRho4])
      · have hm : m = 1 := Fin.ext (by omega)
        subst hm
        rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
        rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;>
          simp [LeviForm_siegelRho4, VField.coord, siegelSys4, siegelL2_4])
    (htail_homog := fun i _ k => by
      by_cases hki : k = i
      · subst hki
        refine ⟨Poly.zmono 0 0, ?_, ?_⟩
        · rw [sub_self]
          simpa [Hclass, wt] using Poly.isHomog_zmono weight1233.recip (0 : Fin 4 → ℕ) 0
        · funext z; simp [VField.coord, Poly.toFn, Poly.zeval_mono]
      · exact ⟨0, zero_mem_Hclass _ _, by
          funext z; simp [VField.coord, Ne.symm hki, Poly.toFn, Poly.zeval]⟩)

theorem siegelModel4_props :
    siegelModel4.m = 3 ∧
      siegelModel4.sys ∈ NormalizedSystem 1 2 weight1233 ∧
      canonicalMatrix siegelModel4.sys.toBoundaryData 1 2 (by omega) (Cn.mk ![0, 1, 0, 0]) ≠ 1 ∧
      siegelModel4.L' 2 = VField.coord 2 ∧
      siegelModel4.L' 3 = VField.coord 3 := by
  refine ⟨?_, siegelModel4.sys_mem_normalizedSystem, ?_, ?_, ?_⟩
  · change weight1233.toRealTuple 2 = 3
    simp [weight1233, Weight.toRealTuple, Weight.recip]
  · rw [show siegelModel4.sys = siegelSys4 from rfl, canonicalMatrix_siegelSys4]
    intro heq
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) heq
    simp at h01
  · symm
    refine siegelModel4.L'_eq_of_satisfiesTOn (by decide) ?_ (fun l hl _ => by
      rcases (by omega : l = 2 ∨ l = 3) with rfl | rfl <;> simp [VField.coord])
    refine ⟨fun z _ => ?_, fun m hm1 hmp z _ => ?_, fun _ hk1 hkη => by omega⟩
    · change (VField.coord 2).apply (cplx siegelRho4) z = 0
      rw [VField.apply_def, Fin.sum_univ_four]; simp [VField.coord, dz_siegelRho4]
    · have hm : m = 1 := Fin.ext (by omega)
      subst hm
      rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
      simp [LeviForm_siegelRho4, VField.coord, siegelModel4, model10.ofTailFields, siegelSys4, siegelL2_4]
  · symm
    refine siegelModel4.L'_eq_of_satisfiesTOn (by decide) ?_ (fun l hl _ => by
      rcases (by omega : l = 2 ∨ l = 3) with rfl | rfl <;> simp [VField.coord])
    refine ⟨fun z _ => ?_, fun m hm1 hmp z _ => ?_, fun _ hk1 hkη => by omega⟩
    · change (VField.coord 3).apply (cplx siegelRho4) z = 0
      rw [VField.apply_def, Fin.sum_univ_four]; simp [VField.coord, dz_siegelRho4]
    · have hm : m = 1 := Fin.ext (by omega)
      subst hm
      rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
      simp [LeviForm_siegelRho4, VField.coord, siegelModel4, model10.ofTailFields, siegelSys4, siegelL2_4]

/-- Siegel polynomial `u_1 + ū_1 + u_2 ū_2` on the `3`-dimensional slice `ℂ³`. -/
noncomputable def siegelPoly3 : Poly (Fin 3) :=
  Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1

/-- Sliced defining function `ρ_1^θ(u_1, u_2, u_3) = 2 Re u_1 + ‖u_2‖²` on `ℂ³`. -/
noncomputable def siegelRho3 (u : Cn 3) : ℝ :=
  2 * (u 0).re + ‖u 1‖ ^ 2

/-- Sliced tangential `(1,0)` field `(L'_2)^θ = -ū_2 ∂_{u_1} + ∂_{u_2}` on `ℂ³`. -/
noncomputable def siegelL2_3 : VField 3 :=
  VField.ofCoeff ![fun u => -conj (u 1), fun _ => 1, fun _ => 0]

private theorem cplx_siegelRho3_eq_toFn : cplx siegelRho3 = Poly.toFn siegelPoly3 := by
  funext u
  simp only [cplx, siegelRho3, siegelPoly3, Poly.toFn, Poly.zeval_add, Poly.zeval_mul,
    Poly.zeval_z, Poly.zeval_zbar, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hre : (2 : ℂ) * ((u 0).re : ℂ) = (u 0 : ℂ) + conj (u 0 : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hnorm : ((‖u 1‖ ^ 2 : ℝ) : ℂ) = (u 1 : ℂ) * conj (u 1 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hre, hnorm]

private theorem contDiff_siegelRho3 : ContDiff ℝ ∞ siegelRho3 := by
  have heq : siegelRho3 = fun u => (Poly.toFn siegelPoly3 u).re := by
    funext u
    have hc := congrFun cplx_siegelRho3_eq_toFn u
    simpa [cplx] using congrArg Complex.re hc
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn siegelPoly3)

private theorem dz_siegelRho3 (k : Fin 3) (u : Cn 3) :
    dz k (cplx siegelRho3) u = if k = 0 then 1 else if k = 1 then conj (u 1) else 0 := by
  rw [cplx_siegelRho3_eq_toFn, Poly.dz_toFn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [siegelPoly3, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

private theorem dz_dzbar_siegelRho3 (j k : Fin 3) (u : Cn 3) :
    dz j (dzbar k (cplx siegelRho3)) u = if j = 1 ∧ k = 1 then 1 else 0 := by
  have hdzbar : ∀ m : Fin 3, dzbar m (cplx siegelRho3) =
      if m = 0 then (fun _ => 1) else if m = 1 then (fun w => w 1) else (fun _ => 0) := by
    intro m
    funext w
    rw [cplx_siegelRho3_eq_toFn, Poly.dzbar_toFn]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      simp [siegelPoly3, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [hdzbar 0]; simp [dz, dzDir]
  · rw [hdzbar 1]; simp only [one_ne_zero, ↓reduceIte]; rw [dz_coord]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp
  · rw [hdzbar 2]; simp [dz, dzDir]

private theorem LeviForm_siegelRho3 (u ξ η : Cn 3) :
    LeviForm siegelRho3 u ξ η = ξ 1 * conj (η 1) := by
  rw [LeviForm_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, dz_dzbar_siegelRho3]
  simp

private theorem leviRank_siegelRho3_zero : leviRank siegelRho3 0 = 1 := by
  have hmem_tan : ∀ ξ : Cn 3, ξ ∈ holTangent siegelRho3 0 ↔ ξ 0 = 0 := by
    intro ξ
    rw [mem_holTangent, dAt_def, Fin.sum_univ_three]
    simp [dz_siegelRho3]
  have hmem_null : ∀ ξ : Cn 3, ξ ∈ leviNull siegelRho3 0 ↔ ξ 0 = 0 ∧ ξ 1 = 0 := by
    intro ξ
    rw [mem_leviNull_iff, hmem_tan]
    constructor
    · rintro ⟨h0, hall⟩
      have he1 : (Cn.e 1 : Cn 3) ∈ holTangent siegelRho3 0 := (hmem_tan _).mpr (by simp)
      have h1 := hall (Cn.e 1) he1
      rw [LeviForm_siegelRho3] at h1
      exact ⟨h0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun η _ => by simp [LeviForm_siegelRho3, h1]⟩
  let proj0 : Cn 3 →ₗ[ℂ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 3) : Cn 3 →L[ℂ] ℂ).toLinearMap
  have htan_eq : holTangent siegelRho3 0 = LinearMap.ker proj0 := by
    ext ξ; exact hmem_tan ξ
  have hsurj0 : Function.Surjective proj0 :=
    fun c => ⟨c • Cn.e 0, by simp [proj0]⟩
  have hdim_tan : Module.finrank ℂ (holTangent siegelRho3 0) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker proj0
    rw [LinearMap.range_eq_top.mpr hsurj0, finrank_top, Module.finrank_self, finrank_Cn,
      ← htan_eq] at h
    omega
  let proj01 : Cn 3 →ₗ[ℂ] ℂ × ℂ :=
    proj0.prod ((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).toLinearMap)
  have hnull_eq : leviNull siegelRho3 0 = LinearMap.ker proj01 := by
    ext ξ; simp [hmem_null, proj01, proj0]
  have hsurj01 : Function.Surjective proj01 :=
    fun p => ⟨p.1 • Cn.e 0 + p.2 • Cn.e 1, by simp [proj01, proj0]⟩
  have hdim_null : Module.finrank ℂ (leviNull siegelRho3 0) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker proj01
    rw [LinearMap.range_eq_top.mpr hsurj01, finrank_top, Module.finrank_prod,
      Module.finrank_self, finrank_Cn, ← hnull_eq] at h
    omega
  simp [leviRank, hdim_tan, hdim_null]

private theorem siegelModel4_sliceData_r0 (θ : Cn 1) :
    (siegelModel4.sliceData 2 θ).r 0 = siegelRho3 := by
  funext u
  have hr := siegelModel4.sliceData_r_zero 2 θ u
  change (siegelModel4.sliceData 2 θ).r 0 u = siegelRho4 (sliceEmbed 2 2 θ u) at hr
  rw [hr]
  simp [siegelRho4, siegelRho3]

private theorem siegelModel4_sliceData_L1 (θ : Cn 1) :
    (siegelModel4.sliceData 2 θ).L 1 = siegelL2_3 := by
  rw [siegelModel4.sliceData_L_lt 2 θ (a := 1) le_rfl (by decide)]
  have hfin : (⟨(1 : Fin 3).val, lt_of_lt_of_le (by decide : (1 : Fin 3).val < 2)
      siegelModel4.hη_le_n⟩ : Fin 4) = 1 := rfl
  rw [hfin]
  have hL : siegelModel4.L' 1 = siegelL2_4 := by
    rw [siegelModel4.L'_of_lt (by decide)]
    rfl
  rw [hL]
  funext u
  apply Cn.ext
  intro a
  fin_cases a <;> simp [sliceVField, siegelL2_4, siegelL2_3]

theorem siegelModel4_slice_isSystemAt (θ : Cn 1) :
    (siegelModel4.sliceData 2 θ).IsSystemAt Set.univ 0 1 2 := by
  have hr0 := siegelModel4_sliceData_r0 θ
  have hL1 := siegelModel4_sliceData_L1 θ
  refine ⟨({
    toBoundaryData := siegelModel4.sliceData 2 θ
    hn := by decide
    hpv := le_rfl
    hvn := by decide
    hz₀ := Set.mem_univ 0
    r1_def := by
      change IsLocalDefining Set.univ ((siegelModel4.sliceData 2 θ).r 0)
      rw [hr0]
      exact {
        isOpen := isOpen_univ
        smooth := contDiff_siegelRho3.contDiffOn
        dr_ne := fun u _ => by
          rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
          exact ⟨0, by simp [dz_siegelRho3]⟩
      }
    r1_zero := by
      change (siegelModel4.sliceData 2 θ).r 0 0 = 0
      rw [hr0]; simp [siegelRho3]
    rank_eq := by
      change leviRank ((siegelModel4.sliceData 2 θ).r 0) 0 = 1
      rw [hr0]; exact leviRank_siegelRho3_zero
    rk_smooth := fun _ hk1 hkv => by omega
    Lj_smooth := fun j hj1 hjv => by
      have hj : j = 1 := Fin.ext (by omega)
      subst hj
      rw [hL1, VField.contDiffOn_iff_coeff]
      intro k
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp only [siegelL2_3, VField.coeff_ofCoeff]
        exact ((Complex.conjCLE.contDiff.comp
          (((EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).neg).contDiffOn
      · simp only [siegelL2_3, VField.coeff_ofCoeff]; exact contDiffOn_const
      · simp only [siegelL2_3, VField.coeff_ofCoeff]; exact contDiffOn_const
    ck_pos := fun _ hk1 hkv => by omega
    bs1_tang := fun j hj1 hjp u _ => by
      have hj : j = 1 := Fin.ext (by omega)
      subst hj
      change ((siegelModel4.sliceData 2 θ).L 1).apply (cplx ((siegelModel4.sliceData 2 θ).r 0)) u = 0
      rw [hL1, hr0, VField.apply_def, Fin.sum_univ_three]
      simp [siegelL2_3, dz_siegelRho3]
    bs1_inv := by
      let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun (i j : Fin 1) =>
        CVField.ddbar (cplx ((siegelModel4.sliceData 2 θ).r 0))
          (CVField.ofHol ((siegelModel4.sliceData 2 θ).L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar ((siegelModel4.sliceData 2 θ).L ⟨j.val + 1, by omega⟩)) 0
      have hdet : A.det = 1 := by
        rw [Matrix.det_unique]
        change CVField.ddbar (cplx ((siegelModel4.sliceData 2 θ).r 0))
          (CVField.ofHol ((siegelModel4.sliceData 2 θ).L 1))
          (CVField.ofBar ((siegelModel4.sliceData 2 θ).L 1)) 0 = 1
        rw [hr0, hL1, CVField.ddbar_ofHol_ofBar]
        change LeviForm siegelRho3 0 (siegelL2_3 0) (siegelL2_3 0) = 1
        simp [LeviForm_siegelRho3, siegelL2_3]
      change IsUnit A.det
      rw [hdet]
      exact isUnit_one
    bs2_a := fun _ hk1 hkv => by omega
    bs2_b := fun _ hk1 hkv => by omega
    bs2_c := fun _ hk1 hkv => by omega
    bs2_d := fun _ hk1 hkv => by omega
    bs2_e := fun _ hk1 hkv => by omega
  } : BoundarySystem 3 Set.univ 0 1 2), rfl⟩

/-- Upgrades `siegelModel4.sliceParamData 2` via `model10.toSliceParamFamily` to a genuine
`1`-parameter family of boundary systems on `ℂ³`. -/
noncomputable def siegelSliceParamFamily : ParamFamily 3 1 1 2 :=
  siegelModel4.toSliceParamFamily 2 siegelModel4_slice_isSystemAt

theorem siegelModel4_sliceParamFamily (θ : Cn 1) :
    (siegelModel4.sliceData 2 θ).IsSystemAt Set.univ 0 1 2 ∧
      (siegelSliceParamFamily.sliceData θ).L (Fin.last 2) = VField.coord (Fin.last 2) := by
  refine ⟨siegelModel4_slice_isSystemAt θ, ?_⟩
  change (siegelModel4.sliceData 2 θ).L (Fin.last 2) = VField.coord (Fin.last 2)
  rw [siegelModel4.sliceData_L_last 2 θ, siegelModel4_props.2.2.2.1]
  funext u
  apply Cn.ext
  intro a
  fin_cases a <;> simp [sliceVField, VField.coord]

end Catlin.Sanity.W4d

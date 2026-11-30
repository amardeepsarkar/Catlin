import Mathlib
import Catlin.Sanity.W1a
import Catlin.Sanity.W1b
import Catlin.C84.W1c.HypT
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

/-!
# Catlin.Sanity.W1c

Non-vacuity, non-homogeneous truncation, multi-step (`v > p + 1`), positive-codimension,
`Γ_{n,v+1}`-independence, and rejection sanity checks for chapter `W1c`
(`Catlin.C84.HypT`, blueprint convention `c84:conv:W1-T`):

1. **Siegel hypersurface & genuinely non-homogeneous perturbation on `ℂ²` (`n = 2, p = 1, v = 2`):**
   * `HypT weight12 siegelBS`;
   * `pertSiegelBS` (`r_1 = 2 Re z_1 + |z_2|^2 + |z_2|^4`, `L_2 = -z̄_2(1 + 2|z_2|^2) ∂_{z_1} + ∂_{z_2}`)
     satisfies `pertSiegelBS ∉ HomogeneousSystem 1 2 weight12` and `HypT weight12 pertSiegelBS`;
   * `truncPolyR`, `truncFunR`, and `truncSpecialField` strip the higher-weight terms to recover the
     polynomial data of `siegelBS`, and `truncation weight12 pertSiegelBS.toBoundaryData` forms a
     global homogeneous boundary system on `ℂ²` (`HypT.isHomogRelativeTo_of_toBoundaryData_eq_truncation`).
2. **Multi-step witness with `v > p + 1` on `ℂ²` (`n = 2, p = 0, v = 2`, `weight13 = (1, 3)`):**
   * `cubicBS : BoundarySystem 2 Set.univ 0 0 2` (`r_1 = 2 Re z_1 + 2|z_2|^2 Re z_2`, `r_2 = 4 Re z_2`,
     `c_2 = 3 = c*_2`);
   * `cubicBS ∈ HomogeneousSystem 0 2 weight13`, `commutatorMultitypeV cubicBS = weight13.prefixTuple 2`,
     and `HypT weight13 cubicBS`, non-vacuously exercising `HypT.rk_mem` at `k = 1` with
     `cplx (cubicBS.r 1) ∉ Aclass weight13.recip 1`.
3. **Positive codimension (`v = 1 < n`), finiteness separation, `Γ_{n,v+1}` independence, and `truncWordList`:**
   * `HypT weight13 flatBS` vs `HypWv weight1Top flatBS ∧ ¬ HypT weight1Top flatBS`, contrasting
     `Poly.zcoeff (truncPolyR weight13 flatBS.toBoundaryData 0) ![1, 0] ![0, 0] = 1` with the infinite-weight
     fallback `truncPolyR weight1Top flatBS.toBoundaryData 0 = 0`;
   * on `ℂ³` (`n = 3, p = 0, v = 1`), `HypT weight134 flatBS3 ∧ ¬ weight134.InGammaNV 2` vs
     `HypT weight133 flatBS3 ∧ weight133.InGammaNV 2`;
   * `truncWordList` evaluation across `v < n` and `v = n`.
4. **Rejection checks:** `¬ HypT weight1Top flatBS`, `¬ HypT (⊥ : Weight 2) siegelBS`, and `HypT.not_zero_dim`.
-/

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C84 Catlin.Sanity.W1a Catlin.Sanity.W1b

namespace Catlin.Sanity.W1c

/-! ## Private polynomial-truncation helpers -/

@[simp] private theorem zeval_zero_poly {n : ℕ} (x : Fin n → ℂ) :
    Poly.zeval (0 : Poly (Fin n)) x = 0 := by
  simp [Poly.zeval]

@[simp] private theorem zeval_one_poly {n : ℕ} (x : Fin n → ℂ) :
    Poly.zeval (1 : Poly (Fin n)) x = 1 := by
  simp [Poly.zeval]

@[simp] private theorem zeval_ofNat_poly {n : ℕ} (k : ℕ) [k.AtLeastTwo] (x : Fin n → ℂ) :
    Poly.zeval (OfNat.ofNat k : Poly (Fin n)) x = (OfNat.ofNat k : ℂ) := by
  simp [Poly.zeval]

@[simp] private theorem zeval_neg_poly {n : ℕ} (p : Poly (Fin n)) (x : Fin n → ℂ) :
    Poly.zeval (-p) x = -Poly.zeval p x := by
  simp [Poly.zeval]

@[simp] private theorem zeval_smul_poly {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (x : Fin n → ℂ) :
    Poly.zeval (c • p) x = c * Poly.zeval p x := by
  simp [Poly.zeval]

@[simp] private theorem zeval_pow_poly {n : ℕ} (p : Poly (Fin n)) (k : ℕ) (x : Fin n → ℂ) :
    Poly.zeval (p ^ k) x = (Poly.zeval p x) ^ k := by
  simp [Poly.zeval]

@[simp] private theorem zeval_X_inl {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    Poly.zeval (MvPolynomial.X (Sum.inl i) : Poly (Fin n)) x = x i := by
  simp [Poly.zeval]

@[simp] private theorem zeval_X_inr {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    Poly.zeval (MvPolynomial.X (Sum.inr i) : Poly (Fin n)) x = conj (x i) := by
  simp [Poly.zeval]

private theorem toFn_mem_Aclass_of_Hclass_ge {n : ℕ} {μ : Fin n → ℝ} {s t : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) (hst : s ≤ t) :
    Poly.toFn p ∈ Aclass μ s := by
  refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
  rw [Poly.wirt_toFn_zero]
  have hc0 : Poly.zcoeff p α β = 0 := by
    by_contra hne
    have hwt := mem_Hclass_iff.mp hp α β hne
    linarith
  rw [hc0, zero_mul]

private theorem toFn_add_mem_Aclass_of_Hclass_ge {n : ℕ} {μ : Fin n → ℝ} {s t₁ t₂ : ℝ}
    {p q : Poly (Fin n)} (hp : p ∈ Hclass μ t₁) (hq : q ∈ Hclass μ t₂)
    (ht1 : s ≤ t₁) (ht2 : s ≤ t₂) :
    Poly.toFn (p + q) ∈ Aclass μ s := by
  refine ⟨Poly.smoothNear_toFn (p + q) 0, fun α β hlt => ?_⟩
  rw [Poly.wirt_toFn_zero]
  have hc_add : Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
    simp [Poly.zcoeff, AddMonoidAlgebra.coeff_add]
  have hcp : Poly.zcoeff p α β = 0 := by
    by_contra hne
    have hwt := mem_Hclass_iff.mp hp α β hne
    linarith
  have hcq : Poly.zcoeff q α β = 0 := by
    by_contra hne
    have hwt := mem_Hclass_iff.mp hq α β hne
    linarith
  rw [hc_add, hcp, hcq, add_zero, zero_mul]

private theorem pi_toFn_of_Hclass {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {s : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ s) :
    pi μ s (Poly.toFn p) = p := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi hμ, ← Poly.zcoeff_eq_wirt_div]
  by_cases hwt : wt μ α β = s
  · simp [hwt]
  · simp only [hwt, ↓reduceIte]
    by_contra hne
    exact hwt (mem_Hclass_iff.mp hp α β (Ne.symm hne))

private theorem pi_toFn_of_Hclass_ne {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {s t : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) (hst : s ≠ t) :
    pi μ s (Poly.toFn p) = 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi hμ, ← Poly.zcoeff_eq_wirt_div]
  change (if wt μ α β = s then Poly.zcoeff p α β else 0) = 0
  split_ifs with hwt
  · by_contra hne
    exact hst (hwt.symm.trans (mem_Hclass_iff.mp hp α β hne))
  · rfl

private theorem pi_toFn_add {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    (p q : Poly (Fin n)) :
    pi μ s (Poly.toFn (p + q)) = pi μ s (Poly.toFn p) + pi μ s (Poly.toFn q) := by
  apply Poly.ext_coeff
  intro α β
  have hz_add : ∀ r₁ r₂ : Poly (Fin n),
      Poly.zcoeff (r₁ + r₂) α β = Poly.zcoeff r₁ α β + Poly.zcoeff r₂ α β := by
    intro r₁ r₂
    simp [Poly.zcoeff, AddMonoidAlgebra.coeff_add]
  rw [hz_add, zcoeff_pi hμ, zcoeff_pi hμ, zcoeff_pi hμ,
    ← Poly.zcoeff_eq_wirt_div, ← Poly.zcoeff_eq_wirt_div, ← Poly.zcoeff_eq_wirt_div, hz_add]
  split_ifs <;> ring

/-! ## 1. Siegel hypersurface and non-homogeneous perturbation (`n = 2, p = 1, v = 2`) -/

/-- `siegelBS : BoundarySystem 2 Set.univ 0 1 2` satisfies Hypothesis `(T_2)` with `weight12`. -/
theorem hypT_siegelBS : HypT weight12 siegelBS :=
  HypT.of_mem_homogeneousSystem weight12_isFinite hypW_weight12 siegelBS_mem_HomogeneousSystem

/-- At `v = n = 2`, `weight12.InGammaNV (2 + 1)` holds automatically. -/
theorem siegel_inGammaNV_succ :
    weight12.InGammaNV (2 + 1) ∧ ((2 < 2 → weight12.InGammaNV 3) ↔ weight12.InGammaNV 3) :=
  ⟨weight12.inGammaNV_succ_self, hypT_siegelBS.imp_inGammaNV_succ_iff⟩

/-- Weighted-homogeneous polynomial `z_1 + z̄_1 + z_2 z̄_2` of `(1, 2)`-weight `1`. -/
noncomputable def siegelPoly : Poly (Fin 2) :=
  Poly.z 0 + Poly.zbar 0 + Poly.z 1 * Poly.zbar 1

/-- Higher-weight perturbation `(z_2 z̄_2)^2` of `(1, 2)`-weight `2 > 1`. -/
noncomputable def quarticPertPoly : Poly (Fin 2) :=
  (Poly.z 1 * Poly.zbar 1) * (Poly.z 1 * Poly.zbar 1)

/-- Combined non-homogeneous polynomial `z_1 + z̄_1 + z_2 z̄_2 + (z_2 z̄_2)^2`. -/
noncomputable def pertSiegelPoly : Poly (Fin 2) :=
  siegelPoly + quarticPertPoly

theorem siegelPoly_mem_Hclass : siegelPoly ∈ Hclass weight12.recip 1 := by
  have hz0 : (Poly.z (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip 1 := by
    rw [← weight12_recip_zero]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 0))
  have hzb0 : (Poly.zbar (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip 1 := by
    rw [← weight12_recip_zero]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 0))
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
  have hprod : Poly.z (1 : Fin 2) * Poly.zbar 1 ∈ Hclass weight12.recip 1 := by
    have h := Hclass.mul hz1 hzb1
    norm_num at h
    exact h
  exact Hclass.add (Hclass.add hz0 hzb0) hprod

theorem quarticPertPoly_mem_Hclass : quarticPertPoly ∈ Hclass weight12.recip 2 := by
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
  have hquad : Poly.z (1 : Fin 2) * Poly.zbar 1 ∈ Hclass weight12.recip 1 := by
    have h := Hclass.mul hz1 hzb1
    norm_num at h
    exact h
  have h4 := Hclass.mul hquad hquad
  norm_num at h4
  exact h4

/-- Perturbed Siegel defining function `r_1(z_1, z_2) = 2 Re z_1 + |z_2|^2 + |z_2|^4` on `ℂ²`. -/
noncomputable def pertSiegelR1 (z : Cn 2) : ℝ :=
  siegelR1 z + (Complex.normSq (z 1)) ^ 2

theorem cplx_pertSiegelR1 : cplx pertSiegelR1 = Poly.toFn pertSiegelPoly := by
  funext z
  have hn1 : z 1 * conj (z 1) = (Complex.normSq (z 1) : ℂ) := Complex.mul_conj (z 1)
  calc cplx pertSiegelR1 z
      = cplx siegelR1 z + (Complex.normSq (z 1) : ℂ) ^ 2 := by
        simp [cplx, pertSiegelR1]
    _ = (z 0 + conj (z 0) + z 1 * conj (z 1)) + (z 1 * conj (z 1)) * (z 1 * conj (z 1)) := by
        rw [cplx_siegelR1, ← hn1]
        ring
    _ = Poly.toFn pertSiegelPoly z := by
        simp [pertSiegelPoly, siegelPoly, quarticPertPoly, Poly.toFn]

theorem cplx_siegelR1_eq_toFn : cplx siegelR1 = Poly.toFn siegelPoly := by
  funext z
  rw [cplx_siegelR1]
  simp [siegelPoly, Poly.toFn]

theorem dz_pertSiegelR1_zero (z : Cn 2) : dz 0 (cplx pertSiegelR1) z = 1 := by
  rw [cplx_pertSiegelR1, Poly.dz_toFn]
  simp [pertSiegelPoly, siegelPoly, quarticPertPoly, Poly.z, Poly.zbar,
    MvPolynomial.pderiv_X, Poly.toFn]

theorem dz_pertSiegelR1_one (z : Cn 2) :
    dz 1 (cplx pertSiegelR1) z = conj (z 1) + 2 * z 1 * (conj (z 1) * conj (z 1)) := by
  rw [cplx_pertSiegelR1, Poly.dz_toFn]
  simp [pertSiegelPoly, siegelPoly, quarticPertPoly, Poly.z, Poly.zbar,
    MvPolynomial.pderiv_X, Poly.toFn]
  ring

theorem contDiff_pertSiegelR1 : ContDiff ℝ ∞ pertSiegelR1 := by
  have heq : pertSiegelR1 = fun z => (Poly.toFn pertSiegelPoly z).re := by
    funext z
    have h := congrFun cplx_pertSiegelR1 z
    simpa [cplx] using congrArg Complex.re h
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real pertSiegelPoly)

theorem isLocalDefining_pertSiegelR1 : IsLocalDefining Set.univ pertSiegelR1 where
  isOpen := isOpen_univ
  smooth := contDiff_pertSiegelR1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_pertSiegelR1_zero]⟩

theorem dzbar_pertSiegelR1_zero : dzbar 0 (cplx pertSiegelR1) = fun _ => 1 := by
  funext z
  have h : conj (dz 0 (cplx pertSiegelR1) z) = dzbar 0 (cplx pertSiegelR1) z := by
    simpa [cplx] using conj_dz 0 (cplx pertSiegelR1) z
  rw [← h, dz_pertSiegelR1_zero, map_one]

theorem dzbar_pertSiegelR1_one :
    dzbar 1 (cplx pertSiegelR1) =
      Poly.toFn (Poly.z 1 + (2 : ℂ) • (Poly.zbar 1 * (Poly.z 1 * Poly.z 1))) := by
  funext z
  have h : conj (dz 1 (cplx pertSiegelR1) z) = dzbar 1 (cplx pertSiegelR1) z := by
    simpa [cplx] using conj_dz 1 (cplx pertSiegelR1) z
  have hc2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [← h, dz_pertSiegelR1_one]
  simp [Poly.toFn]
  rw [hc2]
  ring

theorem LeviForm_pertSiegelR1_zero (ξ η : Cn 2) :
    LeviForm pertSiegelR1 0 ξ η = LeviForm siegelR1 0 ξ η := by
  rw [LeviForm_def, LeviForm_siegelR1]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : dz 0 (dzbar 0 (cplx pertSiegelR1)) 0 = 0 := by
    rw [dzbar_pertSiegelR1_zero]
    simp [dz, dzDir]
  have h10 : dz 1 (dzbar 0 (cplx pertSiegelR1)) 0 = 0 := by
    rw [dzbar_pertSiegelR1_zero]
    simp [dz, dzDir]
  have h01 : dz 0 (dzbar 1 (cplx pertSiegelR1)) 0 = 0 := by
    rw [dzbar_pertSiegelR1_one, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  have h11 : dz 1 (dzbar 1 (cplx pertSiegelR1)) 0 = 1 := by
    rw [dzbar_pertSiegelR1_one, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  rw [h00, h01, h10, h11]
  ring

theorem holTangent_pertSiegelR1_zero :
    holTangent pertSiegelR1 0 = holTangent siegelR1 0 := by
  ext ξ
  rw [mem_holTangent, mem_holTangent, dAt_def, dAt_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [dz_pertSiegelR1_zero, dz_pertSiegelR1_one, dz_siegelR1]

theorem leviNull_pertSiegelR1_zero :
    leviNull pertSiegelR1 0 = leviNull siegelR1 0 := by
  ext ξ
  change (ξ ∈ holTangent pertSiegelR1 0 ∧ ∀ η ∈ holTangent pertSiegelR1 0,
      LeviForm pertSiegelR1 0 ξ η = 0) ↔
    (ξ ∈ holTangent siegelR1 0 ∧ ∀ η ∈ holTangent siegelR1 0,
      LeviForm siegelR1 0 ξ η = 0)
  simp [holTangent_pertSiegelR1_zero, LeviForm_pertSiegelR1_zero]

theorem leviRank_pertSiegelR1_zero : leviRank pertSiegelR1 0 = 1 := by
  unfold leviRank
  rw [holTangent_pertSiegelR1_zero, leviNull_pertSiegelR1_zero]
  exact leviRank_siegelR1_zero

/-- Cubic perturbation `-2 z_2 z̄_2^2` in the first coefficient of `pertSiegelL2` (weight `3/2`). -/
noncomputable def pertL2CubicPoly : Poly (Fin 2) :=
  (-2 : ℂ) • (Poly.z 1 * (Poly.zbar 1 * Poly.zbar 1))

theorem pertL2CubicPoly_mem_Hclass : pertL2CubicPoly ∈ Hclass weight12.recip (3 / 2) := by
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
    rw [← weight12_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
  have h3 : Poly.z (1 : Fin 2) * (Poly.zbar 1 * Poly.zbar 1) ∈ Hclass weight12.recip (3 / 2) := by
    have h := Hclass.mul hz1 (Hclass.mul hzb1 hzb1)
    norm_num at h
    exact h
  exact Hclass.smul (-2 : ℂ) h3

/-- Tangential `(1,0)` field `pertSiegelL2 = -z̄_2(1 + 2|z_2|^2) ∂_{z_1} + ∂_{z_2}` for `pertSiegelR1`. -/
noncomputable def pertSiegelL2 : VField 2 :=
  VField.ofCoeff fun k =>
    if k = 0 then Poly.toFn ((-1 : ℂ) • Poly.zbar 1 + pertL2CubicPoly)
    else Poly.toFn (Poly.zmono 0 0)

theorem contDiffOn_pertSiegelL2 : ContDiffOn ℝ ∞ pertSiegelL2 Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simpa [pertSiegelL2] using
      (Poly.contDiff_toFn_real ((-1 : ℂ) • Poly.zbar (1 : Fin 2) + pertL2CubicPoly)).contDiffOn
  · simpa [pertSiegelL2] using (Poly.contDiff_toFn_real (Poly.zmono (0 : Fin 2 → ℕ) 0)).contDiffOn

private theorem isUnit_det_of_fin_one {f : Fin 1 → Fin 1 → ℂ} (h : f 0 0 = 1) :
    IsUnit (Matrix.of f).det := by
  rw [Matrix.det_unique]
  change IsUnit (f 0 0)
  rw [h]
  exact isUnit_one

/-- Non-homogeneous boundary system `pertSiegelBS : BoundarySystem 2 Set.univ 0 1 2`. -/
noncomputable def pertSiegelBS : BoundarySystem 2 Set.univ 0 1 2 where
  r := fun k => if k = 0 then pertSiegelR1 else fun _ => 0
  L := fun j => if j = 1 then pertSiegelL2 else 0
  c := fun _ => 2
  w := fun _ => []
  useIm := fun _ => false
  hn := Nat.zero_lt_succ 1
  hpv := le_rfl
  hvn := le_rfl
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_pertSiegelR1
  r1_zero := by simp [pertSiegelR1, siegelR1]
  rank_eq := leviRank_pertSiegelR1_zero
  rk_smooth k hk1 hkv := by omega
  Lj_smooth j hj1 hjv := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simpa using contDiffOn_pertSiegelL2
  ck_pos k hk1 hkv := by omega
  bs1_tang j hj1 hjp z _ := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    change pertSiegelL2.apply (cplx pertSiegelR1) z = 0
    rw [VField.apply_def, Fin.sum_univ_two, dz_pertSiegelR1_zero, dz_pertSiegelR1_one]
    simp [pertSiegelL2, pertL2CubicPoly, Poly.toFn, Poly.zeval_mono]
    ring
  bs1_inv := by
    refine isUnit_det_of_fin_one ?_
    rw [CVField.ddbar_ofHol_ofBar]
    change LeviForm pertSiegelR1 0 (pertSiegelL2 0) (pertSiegelL2 0) = 1
    rw [LeviForm_pertSiegelR1_zero, LeviForm_siegelR1]
    simp [pertSiegelL2, Poly.toFn, Poly.zeval_mono]
  bs2_a k hk1 hkv := by omega
  bs2_b k hk1 hkv := by omega
  bs2_c k hk1 hkv := by omega
  bs2_d k hk1 hkv := by omega
  bs2_e k hk1 hkv := by omega

/-- `pertSiegelBS` satisfies `(T_2)` with `weight12 = (1, 2)`. -/
theorem hypT_pertSiegelBS : HypT weight12 pertSiegelBS := by
  refine HypT.of_r1_one weight12_isFinite hypW_weight12 ?_ (fun _ hk1 hkv => by omega)
  change cplx pertSiegelR1 ∈ Aclass weight12.recip 1
  rw [cplx_pertSiegelR1]
  exact toFn_add_mem_Aclass_of_Hclass_ge siegelPoly_mem_Hclass quarticPertPoly_mem_Hclass
    le_rfl (by norm_num)

/-- Polynomial truncation of `pertSiegelBS` drops `|z_2|^4` and recovers `siegelPoly`. -/
theorem truncPolyR_pertSiegelBS :
    truncPolyR weight12 pertSiegelBS.toBoundaryData 0 = siegelPoly := by
  have h0 : truncPolyR weight12 pertSiegelBS.toBoundaryData 0 =
      truncPolyR weight12 pertSiegelBS.toBoundaryData ⟨0, pertSiegelBS.hn⟩ :=
    congrArg _ (Fin.ext rfl)
  rw [h0, hypT_pertSiegelBS.truncPolyR_zero_eq]
  have hr1 : pertSiegelBS.r1 = pertSiegelR1 := rfl
  rw [hr1, cplx_pertSiegelR1, pertSiegelPoly, pi_toFn_add hypT_pertSiegelBS.recip_pos,
    pi_toFn_of_Hclass hypT_pertSiegelBS.recip_pos siegelPoly_mem_Hclass,
    pi_toFn_of_Hclass_ne hypT_pertSiegelBS.recip_pos quarticPertPoly_mem_Hclass (by norm_num),
    add_zero]

/-- `pertSiegelBS` is genuinely **not** homogeneous relative to `weight12 = (1, 2)`. -/
theorem pertSiegelBS_not_mem_HomogeneousSystem :
    pertSiegelBS ∉ HomogeneousSystem 1 2 weight12 := by
  intro hH
  obtain ⟨P, hP_hom, hP_eq⟩ := ((isHomogRelativeTo_univ_iff weight12 pertSiegelBS).mp hH.2).1
  have hr0 : weight12.recip ⟨0, pertSiegelBS.hn⟩ = 1 := weight12_recip_zero
  rw [hr0] at hP_hom
  have hP : P = pertSiegelPoly :=
    Poly.toFn_injective (hP_eq.symm.trans cplx_pertSiegelR1)
  subst hP
  have hpi1 : pi weight12.recip 1 (Poly.toFn pertSiegelPoly) = pertSiegelPoly :=
    pi_toFn_of_Hclass hypT_pertSiegelBS.recip_pos hP_hom
  have hpi2 : pi weight12.recip 1 (Poly.toFn pertSiegelPoly) = siegelPoly := by
    rw [pertSiegelPoly, pi_toFn_add hypT_pertSiegelBS.recip_pos,
      pi_toFn_of_Hclass hypT_pertSiegelBS.recip_pos siegelPoly_mem_Hclass,
      pi_toFn_of_Hclass_ne hypT_pertSiegelBS.recip_pos quarticPertPoly_mem_Hclass (by norm_num),
      add_zero]
  have hq0 : quarticPertPoly = 0 := by
    have heq : siegelPoly + quarticPertPoly = siegelPoly := hpi1.symm.trans hpi2
    linear_combination heq
  have heval := congrFun (congrArg Poly.toFn hq0) (Cn.mk ![0, 1])
  simp [quarticPertPoly, Poly.toFn] at heval

/-- Real defining-function truncation of `pertSiegelBS` equals `siegelR1` on `ℂ²`. -/
theorem truncFunR_pertSiegelBS :
    truncFunR weight12 pertSiegelBS.toBoundaryData 0 = siegelR1 := by
  funext z
  rw [truncFunR, truncPolyR_pertSiegelBS, ← cplx_siegelR1_eq_toFn]
  rfl

/-- Vector-field truncation of `pertSiegelBS` drops `-2 z_2 z̄_2^2 ∂_{z_1}` and equals `siegelL2`. -/
theorem truncSpecialField_pertSiegelBS :
    truncSpecialField weight12 pertSiegelBS.toBoundaryData 1 = siegelL2 := by
  rw [hypT_pertSiegelBS.truncSpecialField_of_between_eq le_rfl le_rfl]
  have hL1 : pertSiegelBS.L 1 = pertSiegelL2 := rfl
  rw [hL1]
  ext z k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · change piFn weight12.recip (weight12.recip 0 - (2 : ℝ)⁻¹) (pertSiegelL2.coeff 0) z =
      siegelL2 z 0
    have hdiff : weight12.recip 0 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [weight12_recip_zero]; norm_num
    have hzb1 : (-1 : ℂ) • Poly.zbar (1 : Fin 2) ∈ Hclass weight12.recip (2 : ℝ)⁻¹ := by
      refine Hclass.smul (-1 : ℂ) ?_
      rw [← weight12_recip_one]
      simpa [Hclass, Poly.IsHomog, Poly.zbar] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight12.recip weight12.recip) (Sum.inr 1))
    have hc0 : pertSiegelL2.coeff 0 = Poly.toFn ((-1 : ℂ) • Poly.zbar 1 + pertL2CubicPoly) := rfl
    rw [hdiff, hc0, piFn, pi_toFn_add hypT_pertSiegelBS.recip_pos,
      pi_toFn_of_Hclass hypT_pertSiegelBS.recip_pos hzb1,
      pi_toFn_of_Hclass_ne hypT_pertSiegelBS.recip_pos pertL2CubicPoly_mem_Hclass (by norm_num),
      add_zero]
    simp [siegelL2, Poly.toFn]
  · change piFn weight12.recip (weight12.recip 1 - (2 : ℝ)⁻¹) (pertSiegelL2.coeff 1) z =
      siegelL2 z 1
    have hdiff : weight12.recip 1 - (2 : ℝ)⁻¹ = 0 := by
      rw [weight12_recip_one]; norm_num
    have hm0 : Poly.zmono (0 : Fin 2 → ℕ) 0 ∈ Hclass weight12.recip 0 := by
      simpa [Hclass] using Poly.isHomog_zmono weight12.recip (0 : Fin 2 → ℕ) 0
    have hc1 : pertSiegelL2.coeff 1 = Poly.toFn (Poly.zmono 0 0) := rfl
    rw [hdiff, hc1, piFn, pi_toFn_of_Hclass hypT_pertSiegelBS.recip_pos hm0]
    simp [siegelL2, Poly.toFn, Poly.zeval_mono]

private theorem truncFunR_pertSiegelBS_mk0 (hn : 0 < 2) :
    truncFunR weight12 pertSiegelBS.toBoundaryData ⟨0, hn⟩ = siegelR1 :=
  (congrArg (truncFunR weight12 pertSiegelBS.toBoundaryData) (Fin.ext rfl)).trans
    truncFunR_pertSiegelBS

private theorem truncSpecialField_pertSiegelBS_mk1 {m : ℕ} (hm : m = 1) (hlt : m < 2) :
    truncSpecialField weight12 pertSiegelBS.toBoundaryData ⟨m, hlt⟩ = siegelL2 :=
  (congrArg (truncSpecialField weight12 pertSiegelBS.toBoundaryData) (Fin.ext hm)).trans
    truncSpecialField_pertSiegelBS

private noncomputable def mkSiegelLikeBS (D : BoundaryData 2)
    (hr : D.r ⟨0, Nat.zero_lt_succ 1⟩ = siegelR1)
    (hL : ∀ {m : ℕ} (_hm : m = 1) (hlt : m < 2), D.L ⟨m, hlt⟩ = siegelL2) :
    BoundarySystem 2 Set.univ 0 1 2 :=
  BoundarySystem.mk D (Nat.zero_lt_succ 1) le_rfl le_rfl (Set.mem_univ 0)
    (by rw [hr]; exact isLocalDefining_siegelR1)
    (by rw [hr]; simp [siegelR1])
    (by rw [hr]; exact leviRank_siegelR1_zero)
    (fun _ hk1 hkv => by omega)
    (fun j hj1 hjv => by
      have hj : j = ⟨1, by decide⟩ := Fin.ext (show j.val = 1 by omega)
      rw [hj, hL rfl]
      exact siegelBS.Lj_smooth 1 le_rfl (by decide))
    (fun _ hk1 hkv => by omega)
    (fun j hj1 hjp z hz => by
      have hj : j = ⟨1, by decide⟩ := Fin.ext (show j.val = 1 by omega)
      rw [hj, hL rfl, hr]
      exact siegelBS.bs1_tang 1 le_rfl le_rfl z hz)
    (by
      refine isUnit_det_of_fin_one ?_
      rw [CVField.ddbar_ofHol_ofBar, hL (rfl : (0 : Fin 1).val + 1 = 1), hr]
      change LeviForm siegelR1 0 (siegelL2 0) (siegelL2 0) = 1
      simp [LeviForm_siegelR1, siegelL2])
    (fun _ hk1 hkv => by omega)
    (fun _ hk1 hkv => by omega)
    (fun _ hk1 hkv => by omega)
    (fun _ hk1 hkv => by omega)
    (fun _ hk1 hkv => by omega)

/-- Global boundary system built directly on `truncation weight12 pertSiegelBS.toBoundaryData`. -/
noncomputable def pertSiegelTruncBS : BoundarySystem 2 Set.univ 0 1 2 :=
  mkSiegelLikeBS (truncation weight12 pertSiegelBS.toBoundaryData)
    (truncFunR_pertSiegelBS_mk0 (Nat.zero_lt_succ 1))
    (fun hm hlt => truncSpecialField_pertSiegelBS_mk1 hm hlt)

/-- `pertSiegelTruncBS` belongs to `HomogeneousSystem 1 2 weight12` via
`HypT.isHomogRelativeTo_of_toBoundaryData_eq_truncation`. -/
theorem pertSiegelTruncBS_mem_HomogeneousSystem :
    pertSiegelTruncBS ∈ HomogeneousSystem 1 2 weight12 := by
  have hr_eq : pertSiegelTruncBS.r = truncFunR weight12 pertSiegelBS.toBoundaryData := rfl
  have hp_eq : truncPolyR weight12 pertSiegelBS.toBoundaryData ⟨0, pertSiegelBS.hn⟩ =
      siegelPoly :=
    (congrArg (truncPolyR weight12 pertSiegelBS.toBoundaryData) (Fin.ext rfl)).trans
      truncPolyR_pertSiegelBS
  refine ⟨⟨hypT_pertSiegelBS.hasBaseWeights, ?_, fun _ hk1 hkv => by omega⟩, ?_⟩
  · rw [hr_eq, truncFunR_pertSiegelBS_mk0]
    have hrec0 : weight12.recip ⟨0, pertSiegelTruncBS.hn⟩ = 1 := weight12_recip_zero
    rw [hrec0]
    exact siegelR1_mem_Aclass_weight12
  · refine hypT_pertSiegelBS.isHomogRelativeTo_of_toBoundaryData_eq_truncation rfl ?_
      (fun _ hk1 hkv => by omega)
    rw [hr_eq, truncFunR_pertSiegelBS_mk0, hp_eq, cplx_siegelR1_eq_toFn]

/-! ## 2. Multi-step witness with `v > p + 1` (`n = 2, p = 0, v = 2`, `weight13 = (1, 3)`) -/

@[simp] theorem weight13_zero : weight13 0 = 1 := rfl
@[simp] theorem weight13_one : weight13 1 = ((3 : ℝ) : WithTop ℝ) := rfl

theorem weight13_recip_zero : weight13.recip 0 = 1 := by simp [Weight.recip]

theorem weight13_recip_one : weight13.recip 1 = (3 : ℝ)⁻¹ := by
  change wtRecip ((3 : ℝ) : WithTop ℝ) = (3 : ℝ)⁻¹
  rw [wtRecip_coe]

theorem weight13_isFinite : weight13.IsFinite := by
  intro i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- Cubic homogeneous polynomial `z_1 + z̄_1 + z_2^2 z̄_2 + z_2 z̄_2^2` of `(1, 3)`-weight `1`. -/
noncomputable def cubicPoly1 : Poly (Fin 2) :=
  Poly.z 0 + Poly.zbar 0 + (Poly.z 1 * Poly.z 1) * Poly.zbar 1 +
    Poly.z 1 * (Poly.zbar 1 * Poly.zbar 1)

/-- Secondary linear polynomial `2 z_2 + 2 z̄_2` of `(1, 3)`-weight `1/3`. -/
noncomputable def cubicPoly2 : Poly (Fin 2) :=
  (2 : ℂ) • Poly.z 1 + (2 : ℂ) • Poly.zbar 1

/-- Coefficient polynomial `-2 z_2 z̄_2 - z̄_2^2` of `(1, 3)`-weight `2/3 = 1 - 1/3`. -/
noncomputable def cubicL2Coeff0Poly : Poly (Fin 2) :=
  (-2 : ℂ) • (Poly.z 1 * Poly.zbar 1) + (-1 : ℂ) • (Poly.zbar 1 * Poly.zbar 1)

theorem cubicPoly1_mem_Hclass : cubicPoly1 ∈ Hclass weight13.recip 1 := by
  have hz0 : (Poly.z (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip 1 := by
    rw [← weight13_recip_zero]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inl 0))
  have hzb0 : (Poly.zbar (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip 1 := by
    rw [← weight13_recip_zero]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inr 0))
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inr 1))
  have hc1 : (Poly.z (1 : Fin 2) * Poly.z 1) * Poly.zbar 1 ∈ Hclass weight13.recip 1 := by
    have h := Hclass.mul (Hclass.mul hz1 hz1) hzb1
    norm_num at h
    exact h
  have hc2 : Poly.z (1 : Fin 2) * (Poly.zbar 1 * Poly.zbar 1) ∈ Hclass weight13.recip 1 := by
    have h := Hclass.mul hz1 (Hclass.mul hzb1 hzb1)
    norm_num at h
    exact h
  exact Hclass.add (Hclass.add (Hclass.add hz0 hzb0) hc1) hc2

theorem cubicPoly2_mem_Hclass : cubicPoly2 ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inr 1))
  exact Hclass.add (Hclass.smul (2 : ℂ) hz1) (Hclass.smul (2 : ℂ) hzb1)

theorem cubicL2Coeff0Poly_mem_Hclass : cubicL2Coeff0Poly ∈ Hclass weight13.recip (2 / 3) := by
  have hz1 : (Poly.z (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inl 1))
  have hzb1 : (Poly.zbar (1 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip (3 : ℝ)⁻¹ := by
    rw [← weight13_recip_one]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim weight13.recip weight13.recip) (Sum.inr 1))
  have ht1 : Poly.z (1 : Fin 2) * Poly.zbar 1 ∈ Hclass weight13.recip (2 / 3) := by
    have h := Hclass.mul hz1 hzb1
    norm_num at h
    exact h
  have ht2 : Poly.zbar (1 : Fin 2) * Poly.zbar 1 ∈ Hclass weight13.recip (2 / 3) := by
    have h := Hclass.mul hzb1 hzb1
    norm_num at h
    exact h
  exact Hclass.add (Hclass.smul (-2 : ℂ) ht1) (Hclass.smul (-1 : ℂ) ht2)

/-- Primary cubic defining function `r_1(z_1, z_2) = 2 Re z_1 + 2 |z_2|^2 Re z_2` (`p = 0`). -/
def cubicR1 (z : Cn 2) : ℝ :=
  2 * (z 0).re + 2 * Complex.normSq (z 1) * (z 1).re

/-- Secondary defining function `r_2(z_1, z_2) = 4 Re z_2`. -/
def cubicR2 (z : Cn 2) : ℝ :=
  4 * (z 1).re

theorem cplx_cubicR1 : cplx cubicR1 = Poly.toFn cubicPoly1 := by
  funext z
  have h0 : z 0 + conj (z 0) = (2 : ℂ) * ((z 0).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have h1 : z 1 + conj (z 1) = (2 : ℂ) * ((z 1).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hn1 : z 1 * conj (z 1) = (Complex.normSq (z 1) : ℂ) := Complex.mul_conj (z 1)
  calc cplx cubicR1 z
      = (2 : ℂ) * ((z 0).re : ℂ) + (Complex.normSq (z 1) : ℂ) * ((2 : ℂ) * ((z 1).re : ℂ)) := by
        simp [cplx, cubicR1]; ring
    _ = (z 0 + conj (z 0)) + (z 1 * conj (z 1)) * (z 1 + conj (z 1)) := by
        rw [← h0, ← h1, ← hn1]
    _ = Poly.toFn cubicPoly1 z := by
        simp [cubicPoly1, Poly.toFn]; ring

theorem cplx_cubicR2 : cplx cubicR2 = Poly.toFn cubicPoly2 := by
  funext z
  have h1 : z 1 + conj (z 1) = (2 : ℂ) * ((z 1).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  calc cplx cubicR2 z
      = (2 : ℂ) * ((2 : ℂ) * ((z 1).re : ℂ)) := by simp [cplx, cubicR2]; ring
    _ = (2 : ℂ) * (z 1 + conj (z 1)) := by rw [← h1]
    _ = Poly.toFn cubicPoly2 z := by simp [cubicPoly2, Poly.toFn]; ring

theorem dz_cubicR1_zero (z : Cn 2) : dz 0 (cplx cubicR1) z = 1 := by
  rw [cplx_cubicR1, Poly.dz_toFn]
  simp [cubicPoly1, Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]

theorem dz_cubicR1_one (z : Cn 2) :
    dz 1 (cplx cubicR1) z = 2 * z 1 * conj (z 1) + conj (z 1) * conj (z 1) := by
  rw [cplx_cubicR1, Poly.dz_toFn]
  simp [cubicPoly1, Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  ring

theorem contDiff_cubicR1 : ContDiff ℝ ∞ cubicR1 := by
  have heq : cubicR1 = fun z => (Poly.toFn cubicPoly1 z).re := by
    funext z
    have h := congrFun cplx_cubicR1 z
    simpa [cplx] using congrArg Complex.re h
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real cubicPoly1)

theorem contDiff_cubicR2 : ContDiff ℝ ∞ cubicR2 := by
  have heq : cubicR2 = fun z => (Poly.toFn cubicPoly2 z).re := by
    funext z
    have h := congrFun cplx_cubicR2 z
    simpa [cplx] using congrArg Complex.re h
  rw [heq]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real cubicPoly2)

theorem isLocalDefining_cubicR1 : IsLocalDefining Set.univ cubicR1 where
  isOpen := isOpen_univ
  smooth := contDiff_cubicR1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_cubicR1_zero]⟩

theorem dzbar_cubicR1_zero : dzbar 0 (cplx cubicR1) = fun _ => 1 := by
  funext z
  have h : conj (dz 0 (cplx cubicR1) z) = dzbar 0 (cplx cubicR1) z := by
    simpa [cplx] using conj_dz 0 (cplx cubicR1) z
  rw [← h, dz_cubicR1_zero, map_one]

theorem dzbar_cubicR1_one :
    dzbar 1 (cplx cubicR1) =
      Poly.toFn ((2 : ℂ) • (Poly.zbar 1 * Poly.z 1) + Poly.z 1 * Poly.z 1) := by
  funext z
  have h : conj (dz 1 (cplx cubicR1) z) = dzbar 1 (cplx cubicR1) z := by
    simpa [cplx] using conj_dz 1 (cplx cubicR1) z
  have hc2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [← h, dz_cubicR1_one]
  simp [Poly.toFn]
  rw [hc2]
  ring

theorem LeviForm_cubicR1_zero (ξ η : Cn 2) : LeviForm cubicR1 0 ξ η = 0 := by
  rw [LeviForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : dz 0 (dzbar 0 (cplx cubicR1)) 0 = 0 := by
    rw [dzbar_cubicR1_zero]
    simp [dz, dzDir]
  have h10 : dz 1 (dzbar 0 (cplx cubicR1)) 0 = 0 := by
    rw [dzbar_cubicR1_zero]
    simp [dz, dzDir]
  have h01 : dz 0 (dzbar 1 (cplx cubicR1)) 0 = 0 := by
    rw [dzbar_cubicR1_one, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  have h11 : dz 1 (dzbar 1 (cplx cubicR1)) 0 = 0 := by
    rw [dzbar_cubicR1_one, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  rw [h00, h01, h10, h11]
  ring

theorem leviRank_cubicR1_zero : leviRank cubicR1 0 = 0 := by
  have hnull : leviNull cubicR1 0 = holTangent cubicR1 0 := by
    apply le_antisymm (leviNull_le_holTangent cubicR1 0)
    intro ξ hξ
    exact ⟨hξ, fun η _ => LeviForm_cubicR1_zero ξ η⟩
  unfold leviRank
  rw [hnull, Nat.sub_self]

/-- Special `(1,0)` field `cubicL2 = -(2 z_2 z̄_2 + z̄_2^2) ∂_{z_1} + ∂_{z_2}` for `cubicR1`. -/
noncomputable def cubicL2 : VField 2 :=
  VField.ofCoeff fun k =>
    if k = 0 then Poly.toFn cubicL2Coeff0Poly else Poly.toFn (Poly.zmono 0 0)

theorem contDiffOn_cubicL2 : ContDiffOn ℝ ∞ cubicL2 Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simpa [cubicL2] using (Poly.contDiff_toFn_real cubicL2Coeff0Poly).contDiffOn
  · simpa [cubicL2] using (Poly.contDiff_toFn_real (Poly.zmono (0 : Fin 2 → ℕ) 0)).contDiffOn

theorem cubicL2_tang (z : Cn 2) : cubicL2.apply (cplx cubicR1) z = 0 := by
  rw [VField.apply_def, Fin.sum_univ_two, dz_cubicR1_zero, dz_cubicR1_one]
  simp [cubicL2, cubicL2Coeff0Poly, Poly.toFn, Poly.zeval_mono]
  ring

theorem evalListD_cubic_pair (z : Cn 2) :
    evalListD (cplx cubicR1) [CVField.ofHol cubicL2, CVField.ofBar cubicL2] z =
      Poly.toFn cubicPoly2 z := by
  rw [evalListD_pair]
  simp only [CVField.d, dAt_def, Fin.sum_univ_two, dz_cubicR1_zero, dz_cubicR1_one]
  have hc0 : ((CVField.ofHol cubicL2).bracket (CVField.ofBar cubicL2)).coeff 0 z =
      2 * z 1 + 2 * conj (z 1) := by
    rw [CVField.bracket_coeff]
    have hbar0 : (CVField.ofBar cubicL2).coeff 0 = 0 := rfl
    have hhol0 : (CVField.ofHol cubicL2).coeff 0 = Poly.toFn cubicL2Coeff0Poly := rfl
    rw [hbar0, hhol0, CVField.apply_ofHol, CVField.apply_ofBar]
    have hap0 : cubicL2.apply 0 z = 0 := by
      simp [VField.apply_def, dz, dzDir]
    rw [hap0, VField.applyBar_def, Fin.sum_univ_two, Poly.dzbar_toFn, Poly.dzbar_toFn]
    simp [cubicL2, cubicL2Coeff0Poly, Poly.z, Poly.zbar,
      MvPolynomial.pderiv_X, Poly.toFn, Poly.zeval_mono]
    ring
  have hc1 : ((CVField.ofHol cubicL2).bracket (CVField.ofBar cubicL2)).coeff 1 z = 0 := by
    rw [CVField.bracket_coeff]
    have hbar1 : (CVField.ofBar cubicL2).coeff 1 = 0 := rfl
    have hhol1 : (CVField.ofHol cubicL2).coeff 1 = fun _ => 1 := by
      funext w
      simp [CVField.coeff, cubicL2, Poly.toFn, Poly.zeval_mono]
    rw [hbar1, hhol1, CVField.apply_ofHol, CVField.apply_ofBar]
    simp [VField.apply_def, VField.applyBar_def, dz, dzDir, dzbar, dzbarDir]
  change 1 * ((CVField.ofHol cubicL2).bracket (CVField.ofBar cubicL2)).coeff 0 z +
      (2 * z 1 * conj (z 1) + conj (z 1) * conj (z 1)) *
        ((CVField.ofHol cubicL2).bracket (CVField.ofBar cubicL2)).coeff 1 z =
      Poly.toFn cubicPoly2 z
  rw [hc0, hc1]
  simp [cubicPoly2, Poly.toFn]

theorem cubicL2_apply_cubicR2 (z : Cn 2) :
    cubicL2.apply (cplx cubicR2) z = 2 := by
  rw [cplx_cubicR2, VField.apply_def, Fin.sum_univ_two, Poly.dz_toFn, Poly.dz_toFn]
  simp [cubicL2, cubicPoly2, Poly.z, Poly.zbar, MvPolynomial.pderiv_X,
    Poly.toFn, Poly.zeval_mono]

theorem evalListD_cubic_triple (z : Cn 2) :
    evalListD (cplx cubicR1)
      [CVField.ofHol cubicL2, CVField.ofHol cubicL2, CVField.ofBar cubicL2] z = 2 := by
  rw [evalListD_cons_of_two_le _ _ (by simp)]
  have hpair : evalListD (cplx cubicR1) [CVField.ofHol cubicL2, CVField.ofBar cubicL2] =
      cplx cubicR2 := by
    funext w
    rw [evalListD_cubic_pair, cplx_cubicR2]
  rw [hpair, CVField.apply_ofHol]
  exact cubicL2_apply_cubicR2 z

/-- Raw boundary data for `cubicBS`. -/
noncomputable def cubicData : BoundaryData 2 where
  r := fun k => if k = 0 then cubicR1 else cubicR2
  L := fun j => if j = 1 then cubicL2 else 0
  c := fun _ => 3
  w := fun _ => [(1, false), (1, false), (1, true)]
  useIm := fun _ => false

private theorem dzbar_mul_zero_of_eq_zero {n : ℕ} {f g : Cn n → ℂ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) (hdb : ∀ k : Fin n, dzbar k g 0 = 0) (k : Fin n) :
    dzbar k (f * g) 0 = 0 := by
  have hm : dzbar k (fun y => f y * g y) 0 = dzbar k f 0 * g 0 + f 0 * dzbar k g 0 := by
    simpa only [dzbar_eq_dbarPartial] using CConvexGromov.Standard.Mkh.dbarPartial_mul hf hg k
  change dzbar k (fun y => f y * g y) 0 = 0
  rw [hm, hg0, hdb k, mul_zero, mul_zero, add_zero]

private theorem dz_mul_zero_of_eq_zero {n : ℕ} {f g : Cn n → ℂ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) (hd : ∀ k : Fin n, dz k g 0 = 0) (k : Fin n) :
    dz k (f * g) 0 = 0 := by
  have hfc : DifferentiableAt ℝ (fun w => conj (f w)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 hf
  have hgc : DifferentiableAt ℝ (fun w => conj (g w)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 hg
  apply Complex.conjCLE.injective
  change conj (dz k (f * g) 0) = conj 0
  rw [map_zero, conj_dz]
  have hfg : (fun y => conj ((f * g) y)) = (fun w => conj (f w)) * (fun w => conj (g w)) := by
    funext y
    exact map_mul _ (f y) (g y)
  rw [hfg]
  exact dzbar_mul_zero_of_eq_zero hfc hgc (by simp [hg0])
    (fun j => by rw [← conj_dz, hd j, map_zero]) k

private theorem evalListD_cubic_len2_eq_zero {g : GermConvention 2 Set.univ 0}
    (hsec : cubicData.IsSectionT Set.univ 0 1 (Nat.zero_lt_succ 1) 0 g)
    (b₁ b₂ : Bool) :
    evalListD (cplx cubicR1)
      (Word.realizeWith cubicData.L 1 g.field [(1, b₁), (1, b₂)]) 0 = 0 := by
  let X := g.field
  let qPoly : Poly (Fin 2) := (2 : ℂ) • (Poly.z 1 * Poly.zbar 1) + Poly.zbar 1 * Poly.zbar 1
  have hq_eq : dz 1 (cplx cubicR1) = Poly.toFn qPoly := by
    funext u
    rw [dz_cubicR1_one]
    simp [qPoly, Poly.toFn]
    ring
  have hz1 : dz 1 (cplx cubicR1) 0 = 0 := by
    simp [dz_cubicR1_one]
  have hq0 : Poly.toFn qPoly 0 = 0 := by
    rw [← hq_eq]
    exact hz1
  have hdq : ∀ k : Fin 2, dz k (Poly.toFn qPoly) 0 = 0 := by
    intro k
    rw [Poly.dz_toFn]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [qPoly, Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  have hdbq : ∀ k : Fin 2, dzbar k (Poly.toFn qPoly) 0 = 0 := by
    intro k
    rw [Poly.dzbar_toFn]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [qPoly, Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  have hev : X.coeff 0 =ᶠ[nhds 0] ((-X.coeff 1) * Poly.toFn qPoly) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨g.nhd, g.isOpen_nhd.mem_nhds g.mem_nhd, ?_⟩
    intro u hu
    have h0 := hsec.1 u hu
    change X.apply (cplx cubicR1) u = 0 at h0
    rw [VField.apply_def, Fin.sum_univ_two, dz_cubicR1_zero, hq_eq] at h0
    change X.coeff 0 u * 1 + X.coeff 1 u * Poly.toFn qPoly u = 0 at h0
    change X.coeff 0 u = -X.coeff 1 u * Poly.toFn qPoly u
    linear_combination h0
  have hX1_diff : DifferentiableAt ℝ (X.coeff 1) 0 :=
    (((VField.contDiffOn_iff_coeff X g.nhd).mp g.smooth_field 1).contDiffAt
      (g.isOpen_nhd.mem_nhds g.mem_nhd)).differentiableAt (by simp)
  have hZ_X0 : ∀ Z : CVField 2, Z.apply (X.coeff 0) 0 = 0 := by
    intro Z
    have hcongr : Z.apply (X.coeff 0) 0 = Z.apply ((-X.coeff 1) * Poly.toFn qPoly) 0 := by
      simp only [CVField.apply_def, dz, dzDir, dzbar, dzbarDir, hev.fderiv_eq]
    rw [hcongr, CVField.apply_def]
    simp only [dz_mul_zero_of_eq_zero hX1_diff.neg (Poly.differentiable_toFn qPoly 0) hq0 hdq,
      dzbar_mul_zero_of_eq_zero hX1_diff.neg (Poly.differentiable_toFn qPoly 0) hq0 hdbq,
      mul_zero, Finset.sum_const_zero, add_zero]
  have hZ_zero : ∀ Z : CVField 2, Z.apply (fun _ => 0) 0 = 0 := by
    intro Z
    change Z.apply (0 : Cn 2 → ℂ) 0 = 0
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]
  let A : CVField 2 := if b₁ then CVField.ofBar X else CVField.ofHol X
  let B : CVField 2 := if b₂ then CVField.ofBar X else CVField.ofHol X
  have hrealize : Word.realizeWith cubicData.L 1 X [(1, b₁), (1, b₂)] = [A, B] := by
    simp [Word.realizeWith, Word.realize, A, B]
  rw [hrealize, evalListD_pair]
  simp only [CVField.d, dAt_def, Fin.sum_univ_two, dz_cubicR1_zero, hz1, zero_mul, add_zero,
    one_mul]
  change (A.bracket B).coeff 0 0 = 0
  rw [CVField.bracket_coeff]
  have hAc : A.coeff 0 = (fun _ => 0) ∨ A.coeff 0 = X.coeff 0 := by
    cases b₁
    · exact Or.inr rfl
    · exact Or.inl (funext fun _ => rfl)
  have hBc : B.coeff 0 = (fun _ => 0) ∨ B.coeff 0 = X.coeff 0 := by
    cases b₂
    · exact Or.inr rfl
    · exact Or.inl (funext fun _ => rfl)
  rcases hBc with hB0 | hBX <;> rcases hAc with hA0 | hAX
  · rw [hB0, hA0, hZ_zero, hZ_zero, sub_self]
  · rw [hB0, hAX, hZ_zero, hZ_X0, sub_self]
  · rw [hBX, hA0, hZ_X0, hZ_zero, sub_self]
  · rw [hBX, hAX, hZ_X0, hZ_X0, sub_self]

theorem cStar_cubicData : cubicData.cStar Set.univ 0 1 0 = 3 := by
  apply le_antisymm
  · let w₀ : Word 2 := [(1, false), (1, false), (1, true)]
    let g₀ : GermConvention 2 Set.univ 0 :=
      GermConvention.ofGlobal isOpen_univ (Set.mem_univ 0) cubicL2 contDiffOn_cubicL2
    have hord : w₀.IsOrdered := by simp [w₀, Word.IsOrdered]
    have hlow : w₀.lowerWeightSum 0 (1 : Fin 2) cubicData.c = 0 := by
      simp [Word.lowerWeightSum, Fin.sum_univ_two]
    have hcnt : w₀.countIdx 1 = 3 := by decide
    have hadm : w₀.IsAdmissible 0 (1 : Fin 2) cubicData.c := by
      refine ⟨⟨by simp [w₀], fun x hx => ?_⟩, by rw [hcnt]; decide, by linarith⟩
      simp only [w₀, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    have hsec : cubicData.IsSectionT Set.univ 0 1 (Nat.zero_lt_succ 1) 0 g₀ :=
      ⟨fun u _ => cubicL2_tang u, fun _ hj1 hjp => by omega, fun _ hk1 hkμ => by omega⟩
    have hreal : Word.realizeWith cubicData.L 1 g₀.field w₀ =
        [CVField.ofHol cubicL2, CVField.ofHol cubicL2, CVField.ofBar cubicL2] := by
      simp [Word.realizeWith, Word.realize, w₀, g₀, GermConvention.ofGlobal, cubicData]
    have hne : evalListD (cplx (cubicData.r 0))
        (Word.realizeWith cubicData.L 1 g₀.field w₀) 0 ≠ 0 := by
      change evalListD (cplx cubicR1) (Word.realizeWith cubicData.L 1 g₀.field w₀) 0 ≠ 0
      rw [hreal, evalListD_cubic_triple]
      norm_num
    have hle := cubicData.cStar_le_of_witness (Nat.zero_lt_succ 1) (by decide : 1 < 2)
      hord hadm hsec hne
    have hk1_mk : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hcval : w₀.cVal 0 ⟨1, by decide⟩ cubicData.c = 3 := by
      rw [hk1_mk]
      simp [Word.cVal, hlow, hcnt]
    rw [hcval] at hle
    exact hle
  · have h3_eq : ((3 : ℝ) : WithTop ℝ) = ennrealToWithTopReal (3 : ℝ≥0∞) := by
      simpa using (ennrealToWithTopReal_natCast 3).symm
    change ((3 : ℝ) : WithTop ℝ) ≤ cubicData.cStar Set.univ 0 1 0
    rw [BoundaryData.cStar, h3_eq, ennrealToWithTopReal_le_iff]
    have hcond : 0 < 2 ∧ 1 < 2 := ⟨by decide, by decide⟩
    simp only [BoundaryData.cStarENNReal, hcond]
    refine le_sInf ?_
    rintro t ⟨w, g, _, hadm, hsec, hne, rfl⟩
    have hall1 : ∀ x ∈ w, x.1 = (1 : Fin 2) := by
      intro x hx
      have h := hadm.1.2 x hx
      exact Fin.ext (by omega)
    have hcnt_len : w.countIdx 1 = w.length := by
      unfold Word.countIdx
      rw [_root_.List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall1 x hx))]
    have hlow : w.lowerWeightSum 0 (1 : Fin 2) cubicData.c = 0 := by
      simp [Word.lowerWeightSum, Fin.sum_univ_two]
    have hcval : w.cVal 0 (1 : Fin 2) cubicData.c = (w.length : ℝ) := by
      simp [Word.cVal, hlow, hcnt_len]
    have hlen3 : 3 ≤ w.length := by
      have hlen2 : 2 ≤ w.length := hadm.1.1
      by_contra hlt
      have heq2 : w.length = 2 := by omega
      rcases w with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
      · simp at heq2
      · simp at heq2
      · have hx1 : x₁.1 = 1 := hall1 x₁ (by simp)
        have hx2 : x₂.1 = 1 := hall1 x₂ (by simp)
        have hw_eq : [x₁, x₂] = [(1, x₁.2), (1, x₂.2)] := by
          rcases x₁ with ⟨i₁, b₁⟩
          rcases x₂ with ⟨i₂, b₂⟩
          simp only at hx1 hx2
          subst hx1; subst hx2; rfl
        rw [hw_eq] at hne
        exact hne (evalListD_cubic_len2_eq_zero hsec x₁.2 x₂.2)
      · simp at heq2
    have hk1_cond : (⟨1, hcond.2⟩ : Fin 2) = 1 := rfl
    rw [hk1_cond, hcval]
    have h3_ofReal : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3_ofReal]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hlen3)

/-- Full multi-step (`v = 2 > p + 1 = 1`) boundary system `cubicBS` on `ℂ²` (`p = 0, v = 2`). -/
noncomputable def cubicBS : BoundarySystem 2 Set.univ 0 0 2 where
  toBoundaryData := cubicData
  hn := Nat.zero_lt_succ 1
  hpv := by decide
  hvn := le_rfl
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_cubicR1
  r1_zero := by simp [cubicData, cubicR1]
  rank_eq := leviRank_cubicR1_zero
  rk_smooth k hk1 hkv := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    exact contDiff_cubicR2.contDiffOn
  Lj_smooth j hj1 hjv := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    simpa [cubicData] using contDiffOn_cubicL2
  ck_pos _ _ _ := by norm_num [cubicData]
  bs1_tang _ hj1 hjp := by omega
  bs1_inv := by simp [Matrix.det_fin_zero]
  bs2_a k hk1 hkv := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    exact ⟨fun z _ => cubicL2_tang z, fun _ hj1 hjp => by omega, fun _ hm1 hmk => by omega⟩
  bs2_b k hk1 hkv := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    have hlow : Word.lowerWeightSum 0 (1 : Fin 2) (fun _ => 3)
        [(1, false), (1, false), (1, true)] = 0 := by
      simp [Word.lowerWeightSum, Fin.sum_univ_two]
    have hcnt : Word.countIdx ([(1, false), (1, false), (1, true)] : Word 2) 1 = 3 := by decide
    refine ⟨by simp [cubicData], by simp [cubicData, Word.IsOrdered], ?_, ?_, ?_⟩
    · refine ⟨⟨by simp [cubicData], fun x hx => ?_⟩, by simp [cubicData, hcnt], ?_⟩
      · simp only [cubicData, _root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · change Word.lowerWeightSum 0 (1 : Fin 2) (fun _ => 3)
          [(1, false), (1, false), (1, true)] < 1
        linarith
    · change (Word.countIdx ([(1, false), (1, false), (1, true)] : Word 2) 1 : ℝ) /
        (1 - Word.lowerWeightSum 0 (1 : Fin 2) (fun _ => 3)
          [(1, false), (1, false), (1, true)]) = 3
      rw [hcnt, hlow]
      norm_num
    · change evalListD (cplx cubicR1)
        [CVField.ofHol cubicL2, CVField.ofHol cubicL2, CVField.ofBar cubicL2] 0 ≠ 0
      rw [evalListD_cubic_triple]
      norm_num
  bs2_c k hk1 hkv := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    exact cStar_cubicData.symm
  bs2_d k hk1 hkv z _ := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    change cubicR2 z = (evalListD (cplx cubicR1)
      [CVField.ofHol cubicL2, CVField.ofBar cubicL2] z).re
    rw [evalListD_cubic_pair, ← cplx_cubicR2]
    rfl
  bs2_e k hk1 hkv := by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    change cubicL2.apply (cplx cubicR2) 0 ≠ 0
    rw [cubicL2_apply_cubicR2]
    norm_num

/-- `cubicBS` is a global homogeneous boundary system relative to `weight13 = (1, 3)`. -/
theorem cubicBS_mem_HomogeneousSystem : cubicBS ∈ HomogeneousSystem 0 2 weight13 := by
  refine ⟨⟨⟨fun _ => rfl, fun _ hj1 hjp => by omega⟩, ?_, ?_⟩, ?_⟩
  · change cplx cubicR1 ∈ Aclass weight13.recip (weight13.recip 0)
    rw [weight13_recip_zero, cplx_cubicR1]
    exact toFn_mem_Aclass_of_Hclass_ge cubicPoly1_mem_Hclass le_rfl
  · intro k hk1 hkv
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    change cplx cubicR2 ∈ Aclass weight13.recip (weight13.recip 1)
    rw [weight13_recip_one, cplx_cubicR2]
    exact toFn_mem_Aclass_of_Hclass_ge cubicPoly2_mem_Hclass le_rfl
  · rw [isHomogRelativeTo_univ_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hr0 : weight13.recip ⟨0, cubicBS.hn⟩ = 1 := weight13_recip_zero
      rw [hr0]
      exact ⟨cubicPoly1, cubicPoly1_mem_Hclass, cplx_cubicR1⟩
    · intro k hk1 hkv
      have hk : k = 1 := Fin.ext (by omega)
      subst hk
      rw [weight13_recip_one]
      exact ⟨cubicPoly2, cubicPoly2_mem_Hclass, cplx_cubicR2⟩
    · intro i hi1 hiv
      have hi : i = 1 := Fin.ext (by omega)
      subst hi
      intro j
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hdiff : weight13.recip 0 - weight13.recip 1 = 2 / 3 := by
          rw [weight13_recip_zero, weight13_recip_one]; norm_num
        rw [hdiff]
        exact ⟨cubicL2Coeff0Poly, cubicL2Coeff0Poly_mem_Hclass, rfl⟩
      · rw [sub_self]
        refine ⟨Poly.zmono 0 0, ?_, rfl⟩
        simpa [Hclass] using Poly.isHomog_zmono weight13.recip (0 : Fin 2 → ℕ) 0

theorem cubicBS_commutatorMultitypeV :
    commutatorMultitypeV cubicBS = weight13.prefixTuple 2 := by
  rw [Weight.prefixTuple_self]
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [commutatorMultitypeV, Weight.toTuple]
  · simp [commutatorMultitypeV, commutatorEntry, cubicBS, cubicData, Weight.toTuple]

/-- `cubicBS` satisfies `(T_2)` with `weight13 = (1, 3)` via `HypT.of_commutatorMultitypeV_eq_prefix`,
exercising `HypT.rk_mem` non-vacuously at `k = 1` (`p + 1 = 1 ≤ 1 < 2 = v`). -/
theorem hypT_cubicBS : HypT weight13 cubicBS := by
  refine HypT.of_commutatorMultitypeV_eq_prefix weight13_isFinite cubicBS_commutatorMultitypeV
    (fun _ => le_rfl) ?_ ?_
  · change cplx cubicR1 ∈ Aclass weight13.recip 1
    rw [cplx_cubicR1]
    exact toFn_mem_Aclass_of_Hclass_ge cubicPoly1_mem_Hclass le_rfl
  · intro k hk1 hkv
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    change cplx cubicR2 ∈ Aclass weight13.recip (weight13.recip 1)
    rw [weight13_recip_one, cplx_cubicR2]
    exact toFn_mem_Aclass_of_Hclass_ge cubicPoly2_mem_Hclass le_rfl

/-- `cubicBS.r 1` lies in `𝒜(1/3; weight13)` (from `hypT_cubicBS.rk_mem`), yet does **not** lie in
`𝒜(1; weight13)`, confirming that the `1/λ_k` threshold in `rk_mem` is nontrivial. -/
theorem cubicR2_mem_and_not_one :
    cplx (cubicBS.r 1) ∈ Aclass weight13.recip (weight13.recip 1) ∧
      cplx (cubicBS.r 1) ∉ Aclass weight13.recip 1 := by
  refine ⟨hypT_cubicBS.rk_mem 1 le_rfl (by decide), fun h1 => ?_⟩
  have hwt : wt weight13.recip ![0, 1] ![0, 0] < 1 := by
    rw [wt, Fin.sum_univ_two, weight13_recip_zero, weight13_recip_one]
    norm_num
  have hw0 := h1.2 ![0, 1] ![0, 0] hwt
  change wirt ![0, 1] ![0, 0] (cplx cubicR2) 0 = 0 at hw0
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), 1] := by decide
  change wirtDir (fun j => Cn.e j) ![0, 1] ![0, 0] (cplx cubicR2) 0 = 0 at hw0
  unfold wirtDir at hw0
  rw [hfin2] at hw0
  simp only [_root_.List.foldr_cons, _root_.List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Function.iterate_zero, id_eq, Function.iterate_one] at hw0
  change dz 1 (cplx cubicR2) 0 = 0 at hw0
  rw [cplx_cubicR2, Poly.dz_toFn] at hw0
  simp [cubicPoly2, Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn] at hw0

/-! ## 3. Positive codimension (`v = 1 < n`), finiteness vs `(W_v)`, and `Γ_{n,v+1}` independence -/

/-- `flatBS` (`n = 2, p = 0, v = 1 < n`) satisfies `(T_1)` for finite `weight13 = (1, 3)`. -/
theorem hypT_flatBS_weight13 : HypT weight13 flatBS :=
  ⟨hypWv_flatBS_finite_and_infinite.1, weight13_isFinite⟩

/-- Infinite `weight1Top = (1, ∞)` satisfies `(W_1)` yet is rejected by `(T_1)`
(Erratum `c84:err:W1-p544`). -/
theorem hypWv_and_not_hypT_flatBS_weight1Top :
    HypWv weight1Top flatBS ∧ ¬ HypT weight1Top flatBS :=
  ⟨hypWv_flatBS_finite_and_infinite.2, fun h => not_isFinite_weight1Top h.isFinite⟩

/-- Under finite `weight13`, `truncPolyR` preserves the `z_1` coefficient `1` of `flatR1`,
whereas under infinite `weight1Top`, `truncPolyR` degenerates to `0`. -/
theorem truncPolyR_flatBS_finite_vs_infinite :
    Poly.zcoeff (truncPolyR weight13 flatBS.toBoundaryData 0) ![1, 0] ![0, 0] = 1 ∧
      truncPolyR weight1Top flatBS.toBoundaryData 0 = 0 := by
  refine ⟨?_, truncPolyR_eq_zero_of_not_isFinite not_isFinite_weight1Top flatBS.toBoundaryData 0⟩
  rw [hypT_flatBS_weight13.zcoeff_truncPolyR]
  have hwt : wt weight13.recip ![1, 0] ![0, 0] = weight13.recip 0 := by
    simp [wt, Fin.sum_univ_two]
  have hwirt : wirt ![1, 0] ![0, 0] (cplx flatR1) 0 = 1 := by
    have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), 1] := by decide
    change wirtDir (fun j => Cn.e j) ![1, 0] ![0, 0] (cplx flatR1) 0 = 1
    unfold wirtDir
    rw [hfin2]
    simp only [_root_.List.foldr_cons, _root_.List.foldr_nil, Matrix.cons_val_zero,
      Matrix.cons_val_one, Function.iterate_zero, id_eq, Function.iterate_one]
    change dz 0 (cplx flatR1) 0 = 1
    simp [dz_flatR1]
  have hfact1 : midxFact (![1, 0] : Fin 2 → ℕ) = 1 := by simp [midxFact, Fin.prod_univ_two]
  have hfact0 : midxFact (![0, 0] : Fin 2 → ℕ) = 1 := by simp [midxFact, Fin.prod_univ_two]
  have hr0 : flatBS.r 0 = flatR1 := rfl
  simp [hr0, hwt, hwirt, hfact1, hfact0]

/-- Flat hyperplane defining function `r_1(z_1, z_2, z_3) = 2 Re z_1` on `ℂ³` (`p = 0`). -/
def flatR1_3 (z : Cn 3) : ℝ :=
  2 * (z 0).re

theorem cplx_flatR1_3 : cplx flatR1_3 = Poly.toFn (Poly.z 0 + Poly.zbar 0) := by
  funext z
  have h0 : z 0 + conj (z 0) = (2 : ℂ) * ((z 0).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  calc cplx flatR1_3 z
      = (2 : ℂ) * ((z 0).re : ℂ) := by simp [cplx, flatR1_3]
    _ = z 0 + conj (z 0) := h0.symm
    _ = Poly.toFn (Poly.z 0 + Poly.zbar 0) z := by simp [Poly.toFn]

theorem isLocalDefining_flatR1_3 : IsLocalDefining Set.univ flatR1_3 where
  isOpen := isOpen_univ
  smooth := by
    have heq : flatR1_3 = fun z => (Poly.toFn (Poly.z (0 : Fin 3) + Poly.zbar 0) z).re := by
      funext z
      have h := congrFun cplx_flatR1_3 z
      simpa [cplx] using congrArg Complex.re h
    rw [heq]
    exact (Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real _)).contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    refine ⟨0, ?_⟩
    rw [cplx_flatR1_3, Poly.dz_toFn]
    simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]

theorem leviRank_flatR1_3_zero : leviRank flatR1_3 0 = 0 := by
  have hdb : ∀ k : Fin 3, dzbar k (cplx flatR1_3) = fun _ => if k = 0 then (1 : ℂ) else 0 := by
    intro k
    funext z
    rw [cplx_flatR1_3, Poly.dzbar_toFn]
    fin_cases k <;> simp [Poly.z, Poly.zbar, MvPolynomial.pderiv_X, Poly.toFn]
  have hL : ∀ ξ η : Cn 3, LeviForm flatR1_3 0 ξ η = 0 := by
    intro ξ η
    rw [LeviForm_def]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [hdb k]
    simp [dz, dzDir]
  have hnull : leviNull flatR1_3 0 = holTangent flatR1_3 0 := by
    apply le_antisymm (leviNull_le_holTangent flatR1_3 0)
    intro ξ hξ
    exact ⟨hξ, fun η _ => hL ξ η⟩
  unfold leviRank
  rw [hnull, Nat.sub_self]

/-- Codimension-2 (`v = 1 < n = 3`) boundary system of rank `p = 0` on `ℂ³`. -/
noncomputable def flatBS3 : BoundarySystem 3 Set.univ 0 0 1 where
  r := fun k => if k.val = 0 then flatR1_3 else fun _ => 0
  L := fun _ => 0
  c := fun _ => 1
  w := fun _ => []
  useIm := fun _ => false
  hn := by decide
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_flatR1_3
  r1_zero := by simp [flatR1_3]
  rank_eq := leviRank_flatR1_3_zero
  rk_smooth _ hk1 hkv := by omega
  Lj_smooth _ hj1 hjv := by omega
  ck_pos _ hk1 hkv := by omega
  bs1_tang _ hj1 hjp := by omega
  bs1_inv := by simp [Matrix.det_fin_zero]
  bs2_a _ hk1 hkv := by omega
  bs2_b _ hk1 hkv := by omega
  bs2_c _ hk1 hkv := by omega
  bs2_d _ hk1 hkv := by omega
  bs2_e _ hk1 hkv := by omega

/-- Finite weight `weight134 = (1, 3, 4) ∈ Γ_3` (`∉ Γ_{3,2}`). -/
noncomputable def weight134 : Weight 3 where
  val := ![1, ((3 : ℝ) : WithTop ℝ), ((4 : ℝ) : WithTop ℝ)]
  one_le i := by
    fin_cases i
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · right
      refine ⟨![1, 0, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]; simp
    · right
      refine ⟨![0, 3, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]; simp
      change (3 : ℝ) * (3 : ℝ)⁻¹ = 1; norm_num
    · right
      refine ⟨![0, 0, 4], by simp, ?_⟩
      have hIic : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hIic]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      simp
      change (4 : ℝ) * (4 : ℝ)⁻¹ = 1; norm_num

/-- Finite weight `weight133 = (1, 3, 3) ∈ Γ_{3,2} ⊆ Γ_3`. -/
noncomputable def weight133 : Weight 3 where
  val := ![1, ((3 : ℝ) : WithTop ℝ), ((3 : ℝ) : WithTop ℝ)]
  one_le i := by
    fin_cases i
    · simp
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  mono i j hij := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact le_rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  adm k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · right
      refine ⟨![1, 0, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
      rw [hIic, Finset.sum_singleton]; simp
    · right
      refine ⟨![0, 3, 0], by simp, ?_⟩
      have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
      rw [hIic, Finset.sum_pair (by decide)]; simp
      change (3 : ℝ) * (3 : ℝ)⁻¹ = 1; norm_num
    · right
      refine ⟨![0, 0, 3], by simp, ?_⟩
      have hIic : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hIic]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      simp
      change (3 : ℝ) * (3 : ℝ)⁻¹ = 1; norm_num

private theorem flatR1_3_mem_Aclass {Λ : Weight 3} (h0 : Λ.recip 0 = 1) :
    cplx flatR1_3 ∈ Aclass Λ.recip 1 := by
  rw [cplx_flatR1_3]
  have hz0 : (Poly.z (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass Λ.recip 1 := by
    rw [← h0]
    simpa [Hclass, Poly.IsHomog, Poly.z] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ.recip Λ.recip) (Sum.inl 0))
  have hzb0 : (Poly.zbar (0 : Fin 3) : Poly (Fin 3)) ∈ Hclass Λ.recip 1 := by
    rw [← h0]
    simpa [Hclass, Poly.IsHomog, Poly.zbar] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ.recip Λ.recip) (Sum.inr 0))
  exact toFn_mem_Aclass_of_Hclass_ge (Hclass.add hz0 hzb0) le_rfl

/-- Independence of `Λ ∈ Γ_{n,v+1}` from `HypT` (`c84:conv:W1-T`): on `flatBS3` (`v = 1 < n = 3`),
`weight134` satisfies `HypT` while `¬ weight134.InGammaNV 2`, whereas `weight133` satisfies both
`HypT` and `weight133.InGammaNV 2`. -/
theorem hypT_flatBS3_inGammaNV_indep :
    (HypT weight134 flatBS3 ∧ ¬ weight134.InGammaNV (1 + 1)) ∧
      (HypT weight133 flatBS3 ∧ weight133.InGammaNV (1 + 1)) := by
  have hfin134 : weight134.IsFinite := by
    intro i; fin_cases i <;> simp [weight134]
  have hfin133 : weight133.IsFinite := by
    intro i; fin_cases i <;> simp [weight133]
  have hW134 : HypW 0 weight134 :=
    HypW.of_three_le_first (by decide) rfl (fun _ hj1 hjp => by omega) (fun _ => le_rfl)
  have hW133 : HypW 0 weight133 :=
    HypW.of_three_le_first (by decide) rfl (fun _ hj1 hjp => by omega) (fun _ => le_rfl)
  refine ⟨⟨HypT.of_r1_one hfin134 hW134 (flatR1_3_mem_Aclass (by simp [Weight.recip, weight134]))
    (fun _ hk1 hkv => by omega), ?_⟩,
    ⟨HypT.of_r1_one hfin133 hW133 (flatR1_3_mem_Aclass (by simp [Weight.recip, weight133]))
      (fun _ hk1 hkv => by omega), ?_⟩⟩
  · intro hNV
    have h12 := hNV 1 2 (by simp) (by simp)
    change ((3 : ℝ) : WithTop ℝ) = ((4 : ℝ) : WithTop ℝ) at h12
    rw [WithTop.coe_eq_coe] at h12
    norm_num at h12
  · intro i j hi hj
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> rfl

/-- `truncWordList` exercises both the `v < n` branch (`v = 1 < 2`) and the `v = n` / no-step-letter
branch (`v = 2 = n`). -/
theorem truncWordList_lt_and_ge_sanity (L : VField 2) :
    truncWordList weight13 1 flatBS.toBoundaryData L [(1, false), (1, true)] =
      [CVField.ofHol (truncStepField weight13 1 L),
       CVField.ofBar (truncStepField weight13 1 L)] ∧
    truncWordList weight12 2 pertSiegelBS.toBoundaryData L [(1, false), (1, true)] =
      [CVField.ofHol siegelL2, CVField.ofBar siegelL2] := by
  refine ⟨?_, ?_⟩
  · rw [truncWordList_of_lt weight13 (by decide : 1 < 2)]
    simp [Word.realizeWith, Word.realize]
  · rw [truncWordList_eq_realize_of_lt_slot weight12 2 pertSiegelBS.toBoundaryData L
      (fun x hx => x.1.isLt)]
    simp [Word.realize, truncSpecialField_pertSiegelBS]

/-! ## 4. Rejection checks -/

/-- `(⊥ : Weight 2) = (1, 1)` is finite yet fails `(T_2)` on `siegelBS` because `(W)` fails. -/
theorem not_hypT_bot_siegelBS : ¬ HypT (⊥ : Weight 2) siegelBS :=
  fun h => not_hypW_bot_weight2.2 h.hypW

/-- Ambient dimension `n = 0` admits no `HypT` witnesses. -/
theorem not_hypT_zero_dim_sanity {U : Set (Cn 0)} {p v : ℕ}
    (Λ : Weight 0) (B : BoundarySystem 0 U 0 p v) : ¬ HypT Λ B :=
  HypT.not_zero_dim Λ B

end Catlin.Sanity.W1c

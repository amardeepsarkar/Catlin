import Catlin.DF78.W3b.NullSpace
import Catlin.DF78.W3b.NullTangentFields
import Catlin.DF78.W3b.GraphData

/-!
# Catlin.Sanity.W3b

Non-vacuity and worked sanity checks for all three definitions of Chapter W3b
(`Catlin.DF78.nullSpace`, `Catlin.DF78.nullTangentFields`, and `Catlin.DF78.GraphData`):

1. **Nontrivial Levi-null space (`nullSpace`):** On `ℂ²`, for the smooth plurisubharmonic function
   `r(w) = |w₀|² = (Re w₀)² + (Im w₀)²`, `Cn.e 1 ∈ nullSpace r 0` and `Cn.e 0 ∉ nullSpace r 0`
   (so `⊥ < nullSpace r 0 < ⊤`), and `Catlin.C84.IsPshOn Set.univ r` holds.
2. **Flat generic graph data (`flatGraphData : GraphData 2`) and nonzero `nullTangentFields`:**
   `s₀(w) = 2 Re w₀`, `t = (Im w₀, Re w₁, Im w₁)` on `ℂ²`, with `M = {Re w₀ = 0}`,
   `dim_ℝ T₀M = 3`, `E₀ = ∂_{w₁}`, and `reField flatGraphData.E0 ∈ nullTangentFields Set.univ r M`
   with `reField flatGraphData.E0 ≠ 0`.
3. **Curved `W3c`-style generic graph data (`lewyGraphData : GraphData 2`):**
   `s₀(w) = 2 Re w₀ + 2 |w₁|²`, `t = (Im w₀, Re w₁, Im w₁)` on `ℂ²` (matching the triangular
   graph structure of `c84:aux:W3-V-in-boundary`), verifying `lewyGraphData.lam 0 0 = 2 ≠ 0`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.DF78

namespace Catlin.Sanity.W3b

/-! ### 1. Worked `nullSpace` example on `ℂ²`: `r(w) = |w₀|²` -/

/-- Plurisubharmonic model function `r(w) = |w₀|² = (Re w₀)² + (Im w₀)²` on `ℂ²`. -/
def modelPsh (w : Cn 2) : ℝ :=
  (w 0).re * (w 0).re + (w 0).im * (w 0).im

private theorem cplx_modelPsh :
    cplx modelPsh = Poly.toFn (Poly.z (0 : Fin 2) * Poly.zbar (0 : Fin 2)) := by
  funext w
  simp only [cplx, modelPsh, Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar]
  apply Complex.ext
  · simp
  · simp; ring

theorem isRealPoly_modelPsh : IsRealPoly modelPsh :=
  ⟨Poly.z 0 * Poly.zbar 0, cplx_modelPsh⟩

private theorem dz_cplx_modelPsh (a : Fin 2) (w : Cn 2) :
    dz a (cplx modelPsh) w = if a = 0 then conj (w 0) else 0 := by
  rw [cplx_modelPsh, Catlin.Cited.polyIdentity_dz]
  fin_cases a <;>
    simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]

private theorem dzbar_cplx_modelPsh (b : Fin 2) (w : Cn 2) :
    dzbar b (cplx modelPsh) w = if b = 0 then w 0 else 0 := by
  rw [cplx_modelPsh, Catlin.Cited.polyIdentity_dzbar]
  fin_cases b <;>
    simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]

private theorem dz_dzbar_cplx_modelPsh (a b : Fin 2) (w : Cn 2) :
    dz a (dzbar b (cplx modelPsh)) w = if a = 0 ∧ b = 0 then 1 else 0 := by
  have hb0 : dzbar (0 : Fin 2) (cplx modelPsh) = Poly.toFn (Poly.z (0 : Fin 2)) := by
    funext z
    rw [dzbar_cplx_modelPsh]
    simp [Poly.toFn, Poly.zeval, Poly.z]
  have hb1 : dzbar (1 : Fin 2) (cplx modelPsh) = 0 := by
    funext z
    rw [dzbar_cplx_modelPsh]
    simp
  fin_cases b
  · change dz a (dzbar 0 (cplx modelPsh)) w = _
    rw [hb0, Catlin.Cited.polyIdentity_dz]
    fin_cases a <;> simp [Poly.toFn, Poly.zeval, Poly.z, MvPolynomial.pderiv_X]
  · change dz a (dzbar 1 (cplx modelPsh)) w = _
    rw [hb1]
    fin_cases a <;> simp [dz, dzDir]

theorem isPshOn_modelPsh : Catlin.C84.IsPshOn Set.univ modelPsh := by
  refine ⟨isRealPoly_modelPsh.contDiff.contDiffOn, fun z _ ξ => ?_⟩
  simp only [Catlin.C84.LeviForm, leviAt_def, Fin.sum_univ_two, dz_dzbar_cplx_modelPsh]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, add_zero]
  have hre : (ξ 0 * conj (ξ 0)).re = (ξ 0).re * (ξ 0).re + (ξ 0).im * (ξ 0).im := by
    simp
  change 0 ≤ (ξ 0 * conj (ξ 0)).re
  rw [hre]
  nlinarith

/-- `e₁ = (0, 1)` lies in `nullSpace modelPsh 0`. -/
theorem e1_mem_nullSpace_modelPsh :
    (Cn.e 1 : Cn 2) ∈ nullSpace modelPsh 0 := by
  rw [mem_nullSpace_iff]
  refine ⟨?_, fun b => ?_⟩
  · simp [dAt_def, dz_cplx_modelPsh]
  · fin_cases b <;> simp [dz_dzbar_cplx_modelPsh]

/-- `e₀ = (1, 0)` does NOT lie in `nullSpace modelPsh 0` (non-triviality of `nullSpace`). -/
theorem e0_not_mem_nullSpace_modelPsh :
    (Cn.e 0 : Cn 2) ∉ nullSpace modelPsh 0 := by
  rw [mem_nullSpace_iff]
  rintro ⟨_, hh⟩
  have h0 := hh 0
  simp [dz_dzbar_cplx_modelPsh] at h0

/-! ### 2. Flat generic graph data `flatGraphData : GraphData 2` and nonzero `nullTangentFields` -/

/-- Defining polynomial `s₀(w) = 2 Re w₀` on `ℂ²`. -/
def flatS : Fin 1 → Cn 2 → ℝ :=
  fun _ w => 2 * (w 0).re

/-- Transverse coordinates `t = (Im w₀, Re w₁, Im w₁)` on `ℂ²`. -/
def stdT : Fin 3 → Cn 2 → ℝ
  | ⟨0, _⟩, w => (w 0).im
  | ⟨1, _⟩, w => (w 1).re
  | ⟨2, _⟩, w => (w 1).im

/-- Inverse map `Ψ_flat(u, v) = (½ u₀ + i v₀, v₁ + i v₂)`. -/
noncomputable def flatInv (y : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : Cn 2 :=
  Cn.mk fun a =>
    match a with
    | ⟨0, _⟩ => (((1 / 2 : ℝ) * y.1 0 : ℝ) : ℂ) + Complex.I * (y.2 0 : ℂ)
    | ⟨1, _⟩ => (y.2 1 : ℂ) + Complex.I * (y.2 2 : ℂ)

private theorem isRealPoly_stdT (k : Fin 3) : IsRealPoly (stdT k) := by
  fin_cases k
  · exact isRealPoly_im 0
  · exact isRealPoly_re 1
  · exact isRealPoly_im 1

private theorem isRealPolyMap_flatInv : IsRealPolyMap flatInv := by
  intro a
  fin_cases a
  · refine ⟨⟨MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (Sum.inl 0), fun y => ?_⟩,
      ⟨MvPolynomial.X (Sum.inr 0), fun y => ?_⟩⟩
    · simp [flatInv]
    · simp [flatInv]
  · refine ⟨⟨MvPolynomial.X (Sum.inr 1), fun y => ?_⟩,
      ⟨MvPolynomial.X (Sum.inr 2), fun y => ?_⟩⟩
    · simp [flatInv]
    · simp [flatInv]

private theorem cplx_flatS :
    cplx (flatS 0) = Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2)) := by
  funext z
  simp only [cplx, flatS, Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
  apply Complex.ext
  · simp; ring
  · simp

private theorem dz0_flatS (w : Cn 2) :
    dz 0 (cplx (flatS 0)) w = 1 := by
  rw [cplx_flatS, Catlin.Cited.polyIdentity_dz]
  simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

private theorem dz1_flatS (w : Cn 2) :
    dz 1 (cplx (flatS 0)) w = 0 := by
  rw [cplx_flatS, Catlin.Cited.polyIdentity_dz]
  simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]

/-- Non-vacuous flat generic graph data on `ℂ²` (`M = {w ∈ ℂ² : Re w₀ = 0}`). -/
noncomputable def flatGraphData : GraphData 2 where
  two_le := le_rfl
  s := flatS
  t := stdT
  s_poly := fun _ => (isRealPoly_re 0).smul 2
  t_poly := isRealPoly_stdT
  g1 := by
    refine ⟨flatInv, isRealPolyMap_flatInv, fun w => ?_, fun y => ?_⟩
    · apply Cn.ext
      intro a
      fin_cases a
      · simp only [flatInv, Cn.mk_apply, flatS, stdT]
        apply Complex.ext <;> simp
      · simp only [flatInv, Cn.mk_apply, stdT]
        apply Complex.ext <;> simp
    · ext i
      · fin_cases i
        simp [flatS, flatInv]
      · fin_cases i <;> simp [stdT, flatInv]
  g2 := by
    intro w
    have hU : graphMatrixU flatS w = 1 := by
      ext j a
      fin_cases j; fin_cases a
      simpa [graphMatrixU] using dz0_flatS w
    rw [hU]
    exact isUnit_one
  s_zero := fun _ => by simp [flatS]
  t_zero := fun k => by fin_cases k <;> simp [stdT]

/-- `dim_ℝ T₀M = 3` on `flatGraphData`. -/
theorem finrank_flatM_at_zero :
    Module.finrank ℝ (Catlin.C84.realTangent flatGraphData.M 0) = 3 :=
  flatGraphData.finrank_realTangent_M flatGraphData.zero_mem_M

/-- On `flatGraphData`, `E₀ = ∂_{w₁}`. -/
theorem flatGraphData_E0_eq :
    flatGraphData.E0 = VField.coord 1 := by
  funext w
  rw [flatGraphData.E0_apply w]
  have hlast : flatGraphData.lastIdx = (1 : Fin 2) := rfl
  have hs : flatGraphData.s = flatS := rfl
  rw [hlast, Fin.sum_univ_one, hs, dz1_flatS w, zero_smul, sub_zero]
  rfl

/-- `reField flatGraphData.E0` is a nonzero element of
`nullTangentFields Set.univ modelPsh flatGraphData.M`. -/
theorem reField_E0_mem_nullTangentFields :
    reField flatGraphData.E0 ∈ nullTangentFields Set.univ modelPsh flatGraphData.M ∧
      reField flatGraphData.E0 ≠ (0 : CVField 2) := by
  constructor
  · refine reField_mem_nullTangentFields flatGraphData.contDiffOn_E0 (fun w hw => ?_) (fun w _ => ?_)
    · rw [flatGraphData.mem_realTangent_M_iff hw]
      intro j
      rw [Catlin.C84.fderiv_eq_two_re_dAt]
      have hd : dAt (cplx (flatGraphData.s j)) w ((reField flatGraphData.E0).hol w) = 0 := by
        rw [dAt_eq_dzDir, reField_hol, Pi.smul_apply, show ((1 / 2 : ℝ) • flatGraphData.E0 w) =
          ((1 / 2 : ℝ) : ℂ) • flatGraphData.E0 w by ext k; simp [Complex.real_smul],
          dzDir_smul_dir, ← dAt_eq_dzDir, flatGraphData.dAt_s_E0 j w, mul_zero]
      rw [hd]
      simp
    · rw [flatGraphData_E0_eq, VField.coord, mem_nullSpace_iff]
      refine ⟨?_, fun b => ?_⟩
      · simp [dAt_def, dz_cplx_modelPsh]
      · fin_cases b <;> simp [dz_dzbar_cplx_modelPsh]
  · intro h0
    have hcoord := congrArg (fun X : CVField 2 => X.hol 0 1) h0
    simp [reField, flatGraphData_E0_eq, VField.coord] at hcoord

/-! ### 3. Curved Lewy generic graph data `lewyGraphData : GraphData 2` (`W3c` pattern) -/

/-- Curved Lewy graph polynomial `s₀(w) = 2 Re w₀ + 2 |w₁|²` on `ℂ²`. -/
def lewyS : Fin 1 → Cn 2 → ℝ :=
  fun _ w => 2 * (w 0).re + 2 * ((w 1).re * (w 1).re + (w 1).im * (w 1).im)

/-- Polynomial inverse `Ψ_lewy(u, v) = (½ (u₀ - 2(v₁² + v₂²)) + i v₀, v₁ + i v₂)`. -/
noncomputable def lewyInv (y : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : Cn 2 :=
  Cn.mk fun a =>
    match a with
    | ⟨0, _⟩ =>
        (((1 / 2 : ℝ) * (y.1 0 - 2 * (y.2 1 * y.2 1 + y.2 2 * y.2 2)) : ℝ) : ℂ) +
          Complex.I * (y.2 0 : ℂ)
    | ⟨1, _⟩ => (y.2 1 : ℂ) + Complex.I * (y.2 2 : ℂ)

private theorem cplx_lewyS :
    cplx (lewyS 0) =
      Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar (0 : Fin 2) +
        MvPolynomial.C (2 : ℂ) * (Poly.z (1 : Fin 2) * Poly.zbar (1 : Fin 2))) := by
  funext w
  simp only [cplx, lewyS, Poly.toFn, Poly.zeval_add, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_z,
    Poly.zeval_zbar]
  apply Complex.ext
  · simp; ring
  · simp; ring

private theorem isRealPoly_lewyS : IsRealPoly (lewyS 0) :=
  ⟨_, cplx_lewyS⟩

private theorem isRealPolyMap_lewyInv : IsRealPolyMap lewyInv := by
  intro a
  fin_cases a
  · refine ⟨⟨MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.X (Sum.inl 0) -
          MvPolynomial.C (2 : ℝ) *
            (MvPolynomial.X (Sum.inr 1) * MvPolynomial.X (Sum.inr 1) +
              MvPolynomial.X (Sum.inr 2) * MvPolynomial.X (Sum.inr 2))), fun y => ?_⟩,
      ⟨MvPolynomial.X (Sum.inr 0), fun y => ?_⟩⟩
    · simp [lewyInv]
    · simp [lewyInv]
  · refine ⟨⟨MvPolynomial.X (Sum.inr 1), fun y => ?_⟩,
      ⟨MvPolynomial.X (Sum.inr 2), fun y => ?_⟩⟩
    · simp [lewyInv]
    · simp [lewyInv]

/-- Curved Lewy generic graph data on `ℂ²`, instantiating the triangular graph pattern of `W3c`. -/
noncomputable def lewyGraphData : GraphData 2 where
  two_le := le_rfl
  s := lewyS
  t := stdT
  s_poly := fun _ => isRealPoly_lewyS
  t_poly := isRealPoly_stdT
  g1 := by
    refine ⟨lewyInv, isRealPolyMap_lewyInv, fun w => ?_, fun y => ?_⟩
    · apply Cn.ext
      intro a
      fin_cases a
      · simp only [lewyInv, Cn.mk_apply, lewyS, stdT]
        apply Complex.ext <;> simp
      · simp only [lewyInv, Cn.mk_apply, stdT]
        apply Complex.ext <;> simp
    · ext i
      · fin_cases i
        change lewyS 0 (lewyInv y) = y.1 0
        simp only [lewyS, lewyInv, Cn.mk_apply]
        have hre0 : (((((1 / 2 : ℝ) * (y.1 0 - 2 * (y.2 1 * y.2 1 + y.2 2 * y.2 2)) : ℝ) : ℂ) +
            Complex.I * (y.2 0 : ℂ))).re =
            (1 / 2 : ℝ) * (y.1 0 - 2 * (y.2 1 * y.2 1 + y.2 2 * y.2 2)) := by simp
        have hre1 : ((y.2 1 : ℂ) + Complex.I * (y.2 2 : ℂ)).re = y.2 1 := by simp
        have him1 : ((y.2 1 : ℂ) + Complex.I * (y.2 2 : ℂ)).im = y.2 2 := by simp
        rw [hre0, hre1, him1]
        ring
      · fin_cases i <;> simp [stdT, lewyInv]
  g2 := by
    intro w
    have hdz0 : dz 0 (cplx (lewyS 0)) w = 1 := by
      rw [cplx_lewyS, Catlin.Cited.polyIdentity_dz]
      simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]
    have hU : graphMatrixU lewyS w = 1 := by
      ext j a
      fin_cases j; fin_cases a
      simpa [graphMatrixU] using hdz0
    rw [hU]
    exact isUnit_one
  s_zero := fun _ => by simp [lewyS]
  t_zero := fun k => by fin_cases k <;> simp [stdT]

/-- On the curved Lewy hypersurface, `E₀(0) = ∂_{w₁}` and the normal Levi curvature
`λ₀(0) = ∂∂̄s₀(E₀, Ē₀)(0)` equals `2 ≠ 0`. -/
theorem lewyGraphData_lam_zero :
    lewyGraphData.lam 0 0 = 2 := by
  have hdz1_zero : dz 1 (cplx (lewyS 0)) 0 = 0 := by
    rw [cplx_lewyS, Catlin.Cited.polyIdentity_dz]
    simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]
  have hE0_zero : lewyGraphData.E0 0 = Cn.e 1 := by
    rw [lewyGraphData.E0_apply 0]
    have hlast : lewyGraphData.lastIdx = (1 : Fin 2) := rfl
    have hs : lewyGraphData.s = lewyS := rfl
    rw [hlast, Fin.sum_univ_one, hs, hdz1_zero, zero_smul, sub_zero]
  have hddbar : ∀ a b : Fin 2,
      dz a (dzbar b (cplx (lewyS 0))) 0 = if a = 1 ∧ b = 1 then 2 else 0 := by
    intro a b
    rw [cplx_lewyS, Catlin.Cited.polyIdentity_dzbar, Catlin.Cited.polyIdentity_dz]
    fin_cases a <;> fin_cases b <;>
      simp [Poly.toFn, Poly.zeval, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]
  rw [GraphData.lam, hE0_zero]
  have hs : lewyGraphData.s = lewyS := rfl
  rw [hs, leviAt_def]
  simp [hddbar]

end Catlin.Sanity.W3b

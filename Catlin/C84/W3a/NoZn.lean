import Mathlib
import Catlin.C84.W3a.OrbitM
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem fderiv_coord {n : ℕ} (j : Fin n) (z v : Cn n) :
    fderiv ℝ (fun w : Cn n => w j) z v = v j := by
  let pj : Cn n →L[ℝ] ℂ :=
    (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ
  have heq : (fun w : Cn n => w j) = ⇑pj := by
    funext w
    simp [pj]
  rw [heq, pj.fderiv]
  simp [pj]

private theorem dz_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz k (fun w : Cn n => w j) z = if k = j then 1 else 0 := by
  simp only [dz, dzDir, fderiv_coord, PiLp.smul_apply, smul_eq_mul]
  have h1 : (1 / 2 : ℂ) * ((Cn.e k : Cn n) j - Complex.I * (Complex.I * (Cn.e k : Cn n) j)) =
      (Cn.e k : Cn n) j := by
    calc (1 / 2 : ℂ) * ((Cn.e k : Cn n) j - Complex.I * (Complex.I * (Cn.e k : Cn n) j))
        = (1 / 2 : ℂ) * ((1 - Complex.I * Complex.I) * (Cn.e k : Cn n) j) := by ring
      _ = (Cn.e k : Cn n) j := by rw [Complex.I_mul_I]; ring
  rw [h1, Cn.e_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := Ne.symm hkj
    simp [hkj, hjk]

private theorem dzbar_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar k (fun w : Cn n => w j) z = 0 := by
  simp only [dzbar, dzbarDir, fderiv_coord, PiLp.smul_apply, smul_eq_mul]
  calc (1 / 2 : ℂ) * ((Cn.e k : Cn n) j + Complex.I * (Complex.I * (Cn.e k : Cn n) j))
      = (1 / 2 : ℂ) * ((1 + Complex.I * Complex.I) * (Cn.e k : Cn n) j) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

private theorem dz_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz k (fun w : Cn n => conj (w j)) z = 0 := by
  rw [← conj_dzbar k (fun w : Cn n => w j) z, dzbar_coord, map_zero]

private theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar k (fun w : Cn n => conj (w j)) z = if k = j then 1 else 0 := by
  rw [← conj_dz k (fun w : Cn n => w j) z, dz_coord]
  by_cases hkj : k = j <;> simp [hkj]

private theorem cvfield_apply_coord {n : ℕ} (Z : CVField n) (j : Fin n) (z : Cn n) :
    Z.apply (fun w => w j) z = Z.hol z j := by
  rw [Z.apply_def]
  have hs1 : (∑ k : Fin n, Z.coeff k z * dz k (fun w => w j) z) = Z.hol z j := by
    have hcongr : ∀ k : Fin n,
        Z.coeff k z * dz k (fun w => w j) z = if k = j then Z.hol z j else 0 := by
      intro k
      rw [dz_coord]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, mul_one]
        rfl
      · simp [hkj]
    rw [Finset.sum_congr rfl fun k _ => hcongr k]
    simp
  have hs2 : (∑ k : Fin n, Z.coeffBar k z * dzbar k (fun w => w j) z) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [dzbar_coord, mul_zero]
  rw [hs1, hs2, add_zero]

private theorem cvfield_apply_conj_coord {n : ℕ} (Z : CVField n) (j : Fin n) (z : Cn n) :
    Z.apply (fun w => conj (w j)) z = conj (Z.bar z j) := by
  rw [Z.apply_def]
  have hs1 : (∑ k : Fin n, Z.coeff k z * dz k (fun w => conj (w j)) z) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [dz_conj_coord, mul_zero]
  have hs2 : (∑ k : Fin n, Z.coeffBar k z * dzbar k (fun w => conj (w j)) z) = conj (Z.bar z j) := by
    have hcongr : ∀ k : Fin n,
        Z.coeffBar k z * dzbar k (fun w => conj (w j)) z =
          if k = j then conj (Z.bar z j) else 0 := by
      intro k
      rw [dzbar_conj_coord]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, mul_one]
        rfl
      · simp [hkj]
    rw [Finset.sum_congr rfl fun k _ => hcongr k]
    simp
  rw [hs1, hs2, zero_add]

private theorem gen_coeff_last_const {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) {Z : CVField n}
    (hZ : Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) :
    (∃ c : ℂ, Z.hol.coeff ⟨n - 1, by have := h.hn; omega⟩ = fun _ => c) ∧
    (∃ c : ℂ, Z.bar.coeff ⟨n - 1, by have := h.hn; omega⟩ = fun _ => c) := by
  rcases hZ with rfl | rfl
  · refine ⟨⟨1, funext fun z => h.coeff_last_eq_one z⟩, ⟨0, ?_⟩⟩
    funext z
    simp [VField.coeff]
  · refine ⟨⟨0, ?_⟩, ⟨1, funext fun z => h.coeff_last_eq_one z⟩⟩
    funext z
    simp [VField.coeff]

private theorem rightBracket_coeff_last_const {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n)
    {Xs : _root_.List (CVField n)}
    (hXs : ∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n)
    {Y : CVField n} (hY : Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) :
    (∃ c : ℂ, (rightBracket Xs Y).hol.coeff ⟨n - 1, by have := h.hn; omega⟩ = fun _ => c) ∧
    (∃ c : ℂ, (rightBracket Xs Y).bar.coeff ⟨n - 1, by have := h.hn; omega⟩ = fun _ => c) := by
  induction Xs with
  | nil => exact gen_coeff_last_const h hY
  | cons Z Xs' ih =>
    rcases gen_coeff_last_const h (hXs Z _root_.List.mem_cons_self) with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    rcases ih (fun U hU => hXs U (_root_.List.mem_cons_of_mem Z hU)) with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    refine ⟨⟨0, funext fun z => ?_⟩, ⟨0, funext fun z => ?_⟩⟩
    · change Z.apply ((rightBracket Xs' Y).hol.coeff ⟨n - 1, by have := h.hn; omega⟩) z -
        (rightBracket Xs' Y).apply (Z.hol.coeff ⟨n - 1, by have := h.hn; omega⟩) z = 0
      rw [hc₁, hd₁, CVField.apply_const, CVField.apply_const, sub_self]
    · change Z.conjugate.apply ((rightBracket Xs' Y).bar.coeff ⟨n - 1, by have := h.hn; omega⟩) z -
        (rightBracket Xs' Y).conjugate.apply (Z.bar.coeff ⟨n - 1, by have := h.hn; omega⟩) z = 0
      rw [hc₂, hd₂, CVField.apply_const, CVField.apply_const, sub_self]

/-! ### Complex linear combinations of smooth real brackets (`c84:aux:W3-no-zn` Step 3) -/

private def addCV {n : ℕ} (A B : CVField n) : CVField n :=
  ⟨A.hol + B.hol, A.bar + B.bar⟩

private noncomputable def smulCV {n : ℕ} (c : ℂ) (A : CVField n) : CVField n :=
  ⟨c • A.hol, conj c • A.bar⟩

private noncomputable def evalLinComb {n : ℕ} : _root_.List (ℂ × CVField n) → CVField n
  | [] => zeroCVField
  | (c, B) :: rest => addCV (smulCV c B) (evalLinComb rest)

private theorem cvfield_ext {n : ℕ} {A B : CVField n}
    (hhol : ∀ z k, A.hol z k = B.hol z k) (hbar : ∀ z k, A.bar z k = B.bar z k) :
    A = B :=
  CVField.ext (funext fun z => Cn.ext (hhol z)) (funext fun z => Cn.ext (hbar z))

private theorem addCV_zero_right {n : ℕ} (A : CVField n) :
    addCV A zeroCVField = A :=
  cvfield_ext (fun z k => by simp [addCV, zeroCVField]) (fun z k => by simp [addCV, zeroCVField])

private theorem zeroCVField_apply {n : ℕ} (f : Cn n → ℂ) (z : Cn n) :
    (zeroCVField (n := n)).apply f z = 0 := by
  simp [zeroCVField, CVField.apply, VField.apply_def, VField.applyBar_def]

private theorem addCV_apply {n : ℕ} (A B : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    (addCV A B).apply f z = A.apply f z + B.apply f z := by
  simp only [addCV, CVField.apply, VField.apply_def, VField.applyBar_def, Pi.add_apply,
    PiLp.add_apply, add_mul, map_add, Finset.sum_add_distrib]
  ring

private theorem smulCV_apply {n : ℕ} (c : ℂ) (A : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    (smulCV c A).apply f z = c * A.apply f z := by
  simp only [smulCV, CVField.apply, VField.apply_def, VField.applyBar_def, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, Finset.mul_sum, mul_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

private theorem smulCV_conjugate {n : ℕ} (c : ℂ) (A : CVField n) :
    (smulCV c A).conjugate = smulCV (conj c) A.conjugate :=
  cvfield_ext (fun _ _ => rfl) (fun _ _ => by simp [smulCV, CVField.conjugate])

private theorem vfield_apply_contDiffOn_univ {n : ℕ} {L : VField n}
    (hL : ContDiffOn ℝ ∞ L Set.univ) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ContDiffOn ℝ ∞ (L.apply f) Set.univ :=
  ContDiffOn.sum fun k _ =>
    (((VField.contDiffOn_iff_coeff L Set.univ).mp hL) k).mul (hf.dz isOpen_univ k)

private theorem vfield_applyBar_contDiffOn_univ {n : ℕ} {L : VField n}
    (hL : ContDiffOn ℝ ∞ L Set.univ) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ContDiffOn ℝ ∞ (L.applyBar f) Set.univ :=
  ContDiffOn.sum fun k _ =>
    (Complex.conjCLE.contDiff.comp_contDiffOn
      (((VField.contDiffOn_iff_coeff L Set.univ).mp hL) k)).mul (hf.dzbar isOpen_univ k)

private theorem cvfield_apply_contDiffOn_univ {n : ℕ} {Z : CVField n}
    (hZ : Z.SmoothOn Set.univ) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ContDiffOn ℝ ∞ (Z.apply f) Set.univ :=
  (vfield_apply_contDiffOn_univ hZ.1 hf).add (vfield_applyBar_contDiffOn_univ hZ.2 hf)

private theorem bracket_smooth_univ {n : ℕ} {A B : CVField n}
    (hA : A.SmoothOn Set.univ) (hB : B.SmoothOn Set.univ) :
    (A.bracket B).SmoothOn Set.univ := by
  have hAc : A.conjugate.SmoothOn Set.univ := ⟨hA.2, hA.1⟩
  have hBc : B.conjugate.SmoothOn Set.univ := ⟨hB.2, hB.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (cvfield_apply_contDiffOn_univ hA
      ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB.1 k)).sub
      (cvfield_apply_contDiffOn_univ hB
        ((VField.contDiffOn_iff_coeff A.hol Set.univ).mp hA.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (cvfield_apply_contDiffOn_univ hAc
      ((VField.contDiffOn_iff_coeff B.bar Set.univ).mp hB.2 k)).sub
      (cvfield_apply_contDiffOn_univ hBc
        ((VField.contDiffOn_iff_coeff A.bar Set.univ).mp hA.2 k))

private theorem diff_hol_coeff_of_smooth {n : ℕ} {A : CVField n} (hA : A.SmoothOn Set.univ)
    (k : Fin n) (z : Cn n) :
    DifferentiableAt ℝ (A.hol.coeff k) z :=
  (((VField.contDiffOn_iff_coeff A.hol Set.univ).mp hA.1 k).contDiffAt
    Filter.univ_mem).differentiableAt (by simp)

private theorem diff_bar_coeff_of_smooth {n : ℕ} {A : CVField n} (hA : A.SmoothOn Set.univ)
    (k : Fin n) (z : Cn n) :
    DifferentiableAt ℝ (A.bar.coeff k) z :=
  (((VField.contDiffOn_iff_coeff A.bar Set.univ).mp hA.2 k).contDiffAt
    Filter.univ_mem).differentiableAt (by simp)

private theorem zeroCVField_smooth {n : ℕ} : (zeroCVField (n := n)).SmoothOn Set.univ :=
  ⟨contDiffOn_const, contDiffOn_const⟩

private theorem addCV_smooth {n : ℕ} {A B : CVField n}
    (hA : A.SmoothOn Set.univ) (hB : B.SmoothOn Set.univ) :
    (addCV A B).SmoothOn Set.univ :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

private theorem smulCV_smooth {n : ℕ} (c : ℂ) {A : CVField n} (hA : A.SmoothOn Set.univ) :
    (smulCV c A).SmoothOn Set.univ :=
  ⟨contDiffOn_const.smul hA.1, contDiffOn_const.smul hA.2⟩

private theorem evalLinComb_smooth {n : ℕ} {l : _root_.List (ℂ × CVField n)}
    (hl : ∀ p ∈ l, p.2.SmoothOn Set.univ) :
    (evalLinComb l).SmoothOn Set.univ := by
  induction l with
  | nil => exact zeroCVField_smooth
  | cons hd tl ih =>
    exact addCV_smooth
      (smulCV_smooth hd.1 (hl hd _root_.List.mem_cons_self))
      (ih fun p hp => hl p (_root_.List.mem_cons_of_mem hd hp))

private theorem fieldX1_smooth {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) :
    (fieldX1 L_n).SmoothOn Set.univ :=
  ⟨h.contDiff_L.contDiffOn, h.contDiff_L.contDiffOn⟩

private theorem fieldX2_smooth {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) :
    (fieldX2 L_n).SmoothOn Set.univ :=
  ⟨(contDiff_const.smul h.contDiff_L).contDiffOn,
    (contDiff_const.smul h.contDiff_L).contDiffOn⟩

private theorem smooth_of_mem_rightBrackets {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) {B : CVField n}
    (hB : B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n}) :
    B.SmoothOn Set.univ := by
  refine rightBrackets_ind (P := fun C : CVField n => C.SmoothOn Set.univ)
    (fun Y hY => ?_) (fun A hA _ _ ih => ?_) B hB
  · rcases Set.mem_insert_iff.mp hY with rfl | hY'
    · exact fieldX1_smooth h
    · rw [Set.mem_singleton_iff.mp hY']
      exact fieldX2_smooth h
  · have hAs : A.SmoothOn Set.univ := by
      rcases Set.mem_insert_iff.mp hA with rfl | hA'
      · exact fieldX1_smooth h
      · rw [Set.mem_singleton_iff.mp hA']
        exact fieldX2_smooth h
    exact bracket_smooth_univ hAs ih

private theorem bracket_zero_right {n : ℕ} (A : CVField n) :
    A.bracket zeroCVField = zeroCVField := by
  have hz : ∀ k : Fin n, (zeroCVField (n := n)).hol.coeff k = fun _ => 0 :=
    fun _ => funext fun _ => rfl
  have hzb : ∀ k : Fin n, (zeroCVField (n := n)).bar.coeff k = fun _ => 0 :=
    fun _ => funext fun _ => rfl
  have hzc : (zeroCVField (n := n)).conjugate = zeroCVField := rfl
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change A.apply ((zeroCVField (n := n)).hol.coeff k) z -
      (zeroCVField (n := n)).apply (A.hol.coeff k) z = 0
    rw [hz, CVField.apply_const, zeroCVField_apply, sub_self]
  · change A.conjugate.apply ((zeroCVField (n := n)).bar.coeff k) z -
      (zeroCVField (n := n)).conjugate.apply (A.bar.coeff k) z = 0
    rw [hzb, hzc, CVField.apply_const, zeroCVField_apply, sub_self]

private theorem bracket_smulCV_left {n : ℕ} (c : ℂ) (A B : CVField n) :
    (smulCV c A).bracket B = smulCV c (A.bracket B) := by
  have hhol : ∀ k : Fin n, (smulCV c A).hol.coeff k = fun z => c * A.hol.coeff k z :=
    fun _ => funext fun _ => rfl
  have hbar : ∀ k : Fin n, (smulCV c A).bar.coeff k = fun z => conj c * A.bar.coeff k z :=
    fun _ => funext fun _ => rfl
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change (smulCV c A).apply (B.hol.coeff k) z - B.apply ((smulCV c A).hol.coeff k) z =
      c * (A.apply (B.hol.coeff k) z - B.apply (A.hol.coeff k) z)
    rw [smulCV_apply, hhol, CVField.apply_const_mul]
    ring
  · change (smulCV c A).conjugate.apply (B.bar.coeff k) z -
      B.conjugate.apply ((smulCV c A).bar.coeff k) z =
      conj c * (A.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A.bar.coeff k) z)
    rw [smulCV_conjugate, smulCV_apply, hbar, CVField.apply_const_mul]
    ring

private theorem bracket_smulCV_right {n : ℕ} (c : ℂ) (A B : CVField n) :
    A.bracket (smulCV c B) = smulCV c (A.bracket B) := by
  have hhol : ∀ k : Fin n, (smulCV c B).hol.coeff k = fun z => c * B.hol.coeff k z :=
    fun _ => funext fun _ => rfl
  have hbar : ∀ k : Fin n, (smulCV c B).bar.coeff k = fun z => conj c * B.bar.coeff k z :=
    fun _ => funext fun _ => rfl
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change A.apply ((smulCV c B).hol.coeff k) z - (smulCV c B).apply (A.hol.coeff k) z =
      c * (A.apply (B.hol.coeff k) z - B.apply (A.hol.coeff k) z)
    rw [hhol, CVField.apply_const_mul, smulCV_apply]
    ring
  · change A.conjugate.apply ((smulCV c B).bar.coeff k) z -
      (smulCV c B).conjugate.apply (A.bar.coeff k) z =
      conj c * (A.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A.bar.coeff k) z)
    rw [hbar, CVField.apply_const_mul, smulCV_conjugate, smulCV_apply]
    ring

private theorem bracket_addCV_left {n : ℕ} {A₁ A₂ : CVField n}
    (hA₁ : A₁.SmoothOn Set.univ) (hA₂ : A₂.SmoothOn Set.univ) (B : CVField n) :
    (addCV A₁ A₂).bracket B = addCV (A₁.bracket B) (A₂.bracket B) := by
  have hhol : ∀ k : Fin n, (addCV A₁ A₂).hol.coeff k = A₁.hol.coeff k + A₂.hol.coeff k :=
    fun _ => funext fun _ => rfl
  have hbar : ∀ k : Fin n, (addCV A₁ A₂).bar.coeff k = A₁.bar.coeff k + A₂.bar.coeff k :=
    fun _ => funext fun _ => rfl
  have hconj : (addCV A₁ A₂).conjugate = addCV A₁.conjugate A₂.conjugate := rfl
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change (addCV A₁ A₂).apply (B.hol.coeff k) z - B.apply ((addCV A₁ A₂).hol.coeff k) z =
      (A₁.apply (B.hol.coeff k) z - B.apply (A₁.hol.coeff k) z) +
        (A₂.apply (B.hol.coeff k) z - B.apply (A₂.hol.coeff k) z)
    rw [addCV_apply, hhol,
      B.apply_add (diff_hol_coeff_of_smooth hA₁ k z) (diff_hol_coeff_of_smooth hA₂ k z)]
    ring
  · change (addCV A₁ A₂).conjugate.apply (B.bar.coeff k) z -
      B.conjugate.apply ((addCV A₁ A₂).bar.coeff k) z =
      (A₁.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A₁.bar.coeff k) z) +
        (A₂.conjugate.apply (B.bar.coeff k) z - B.conjugate.apply (A₂.bar.coeff k) z)
    rw [hconj, addCV_apply, hbar,
      B.conjugate.apply_add (diff_bar_coeff_of_smooth hA₁ k z)
        (diff_bar_coeff_of_smooth hA₂ k z)]
    ring

private theorem bracket_addCV_right {n : ℕ} (A : CVField n) {B₁ B₂ : CVField n}
    (hB₁ : B₁.SmoothOn Set.univ) (hB₂ : B₂.SmoothOn Set.univ) :
    A.bracket (addCV B₁ B₂) = addCV (A.bracket B₁) (A.bracket B₂) := by
  have hhol : ∀ k : Fin n, (addCV B₁ B₂).hol.coeff k = B₁.hol.coeff k + B₂.hol.coeff k :=
    fun _ => funext fun _ => rfl
  have hbar : ∀ k : Fin n, (addCV B₁ B₂).bar.coeff k = B₁.bar.coeff k + B₂.bar.coeff k :=
    fun _ => funext fun _ => rfl
  have hconj : (addCV B₁ B₂).conjugate = addCV B₁.conjugate B₂.conjugate := rfl
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change A.apply ((addCV B₁ B₂).hol.coeff k) z - (addCV B₁ B₂).apply (A.hol.coeff k) z =
      (A.apply (B₁.hol.coeff k) z - B₁.apply (A.hol.coeff k) z) +
        (A.apply (B₂.hol.coeff k) z - B₂.apply (A.hol.coeff k) z)
    rw [hhol, A.apply_add (diff_hol_coeff_of_smooth hB₁ k z) (diff_hol_coeff_of_smooth hB₂ k z),
      addCV_apply]
    ring
  · change A.conjugate.apply ((addCV B₁ B₂).bar.coeff k) z -
      (addCV B₁ B₂).conjugate.apply (A.bar.coeff k) z =
      (A.conjugate.apply (B₁.bar.coeff k) z - B₁.conjugate.apply (A.bar.coeff k) z) +
        (A.conjugate.apply (B₂.bar.coeff k) z - B₂.conjugate.apply (A.bar.coeff k) z)
    rw [hbar, A.conjugate.apply_add (diff_bar_coeff_of_smooth hB₁ k z)
      (diff_bar_coeff_of_smooth hB₂ k z), hconj, addCV_apply]
    ring

private theorem evalLinComb_append {n : ℕ} (l₁ l₂ : _root_.List (ℂ × CVField n)) :
    evalLinComb (l₁ ++ l₂) = addCV (evalLinComb l₁) (evalLinComb l₂) := by
  induction l₁ with
  | nil =>
    exact cvfield_ext
      (fun z k => by simp [evalLinComb, addCV, zeroCVField])
      (fun z k => by simp [evalLinComb, addCV, zeroCVField])
  | cons hd tl ih =>
    rcases hd with ⟨c, B⟩
    simp only [_root_.List.cons_append, evalLinComb, ih]
    exact cvfield_ext
      (fun z k => by change c * B.hol z k + ((evalLinComb tl).hol z k + (evalLinComb l₂).hol z k) =
        (c * B.hol z k + (evalLinComb tl).hol z k) + (evalLinComb l₂).hol z k; ring)
      (fun z k => by change conj c * B.bar z k +
        ((evalLinComb tl).bar z k + (evalLinComb l₂).bar z k) =
        (conj c * B.bar z k + (evalLinComb tl).bar z k) + (evalLinComb l₂).bar z k; ring)

private theorem smulCV_evalLinComb {n : ℕ} (a : ℂ) (l : _root_.List (ℂ × CVField n)) :
    smulCV a (evalLinComb l) = evalLinComb (l.map fun p => (a * p.1, p.2)) := by
  induction l with
  | nil =>
    exact cvfield_ext
      (fun z k => by simp [evalLinComb, smulCV, zeroCVField])
      (fun z k => by simp [evalLinComb, smulCV, zeroCVField])
  | cons hd tl ih =>
    rcases hd with ⟨c, B⟩
    simp only [_root_.List.map_cons, evalLinComb, ← ih]
    exact cvfield_ext
      (fun z k => by
        change a * (c * B.hol z k + (evalLinComb tl).hol z k) =
          (a * c) * B.hol z k + a * (evalLinComb tl).hol z k
        ring)
      (fun z k => by
        change conj a * (conj c * B.bar z k + (evalLinComb tl).bar z k) =
          conj (a * c) * B.bar z k + conj a * (evalLinComb tl).bar z k
        rw [map_mul]
        ring)

private theorem bracket_evalLinComb {n : ℕ} (A : CVField n)
    {l : _root_.List (ℂ × CVField n)} (hl : ∀ p ∈ l, p.2.SmoothOn Set.univ) :
    A.bracket (evalLinComb l) = evalLinComb (l.map fun p => (p.1, A.bracket p.2)) := by
  induction l with
  | nil => simpa [evalLinComb] using bracket_zero_right A
  | cons hd tl ih =>
    rcases hd with ⟨c, B⟩
    have hBs : B.SmoothOn Set.univ := hl (c, B) _root_.List.mem_cons_self
    have htls : ∀ p ∈ tl, p.2.SmoothOn Set.univ :=
      fun p hp => hl p (_root_.List.mem_cons_of_mem (c, B) hp)
    simp only [_root_.List.map_cons, evalLinComb]
    rw [bracket_addCV_right A (smulCV_smooth c hBs) (evalLinComb_smooth htls),
      bracket_smulCV_right, ih htls]

private theorem ofHol_eq_addCV {n : ℕ} (L_n : VField n) :
    CVField.ofHol L_n =
      addCV (smulCV (1 / 2 : ℂ) (fieldX1 L_n))
        (smulCV (-(1 / 2 : ℂ) * Complex.I) (fieldX2 L_n)) := by
  refine cvfield_ext (fun z k => ?_) (fun z k => ?_)
  · change L_n z k =
      (1 / 2 : ℂ) * L_n z k + (-(1 / 2 : ℂ) * Complex.I) * (Complex.I * L_n z k)
    calc L_n z k
        = ((1 / 2 : ℂ) - (1 / 2 : ℂ) * (Complex.I * Complex.I)) * L_n z k := by
          rw [Complex.I_mul_I]; ring
      _ = (1 / 2 : ℂ) * L_n z k + (-(1 / 2 : ℂ) * Complex.I) * (Complex.I * L_n z k) := by
          ring
  · change (0 : ℂ) =
      conj (1 / 2 : ℂ) * L_n z k +
        conj (-(1 / 2 : ℂ) * Complex.I) * (Complex.I * L_n z k)
    have hc1 : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      apply Complex.ext <;> simp
    have hc2 : conj (-(1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hc1, hc2]
    calc (0 : ℂ)
        = ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.I * Complex.I)) * L_n z k := by
          rw [Complex.I_mul_I]; ring
      _ = (1 / 2 : ℂ) * L_n z k + ((1 / 2 : ℂ) * Complex.I) * (Complex.I * L_n z k) := by
          ring

private theorem gen_exists_addCV {n : ℕ} (L_n : VField n) {Z : CVField n}
    (hZ : Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n) :
    ∃ a₁ a₂ : ℂ, Z = addCV (smulCV a₁ (fieldX1 L_n)) (smulCV a₂ (fieldX2 L_n)) := by
  rcases hZ with rfl | rfl
  · exact ⟨1 / 2, -(1 / 2 : ℂ) * Complex.I, ofHol_eq_addCV L_n⟩
  · have hconj := congrArg CVField.conjugate (ofHol_eq_addCV L_n)
    change CVField.ofBar L_n =
      addCV (smulCV (1 / 2 : ℂ) (fieldX1 L_n)).conjugate
        (smulCV (-(1 / 2 : ℂ) * Complex.I) (fieldX2 L_n)).conjugate at hconj
    rw [smulCV_conjugate, smulCV_conjugate, fieldX1_conjugate, fieldX2_conjugate] at hconj
    exact ⟨conj (1 / 2 : ℂ), conj (-(1 / 2 : ℂ) * Complex.I), hconj⟩

private theorem exists_linComb_rightBracket {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n)
    (Xs : _root_.List (CVField n))
    (hXs : ∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n)
    {Y : CVField n} (hY : Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) :
    ∃ l : _root_.List (ℂ × CVField n),
      (∀ p ∈ l, p.2 ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n}) ∧
      rightBracket Xs Y = evalLinComb l := by
  have hX1_mem : fieldX1 L_n ∈ ({fieldX1 L_n, fieldX2 L_n} : Set (CVField n)) :=
    Set.mem_insert _ _
  have hX2_mem : fieldX2 L_n ∈ ({fieldX1 L_n, fieldX2 L_n} : Set (CVField n)) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  induction Xs with
  | nil =>
    rcases gen_exists_addCV L_n hY with ⟨a₁, a₂, hY_eq⟩
    refine ⟨[(a₁, fieldX1 L_n), (a₂, fieldX2 L_n)], ?_, ?_⟩
    · intro p hp
      rcases _root_.List.mem_cons.mp hp with rfl | hp'
      · exact mem_rightBrackets_of_mem hX1_mem
      · rcases _root_.List.mem_cons.mp hp' with rfl | hp''
        · exact mem_rightBrackets_of_mem hX2_mem
        · cases hp''
    · simp only [rightBracket_nil, evalLinComb, addCV_zero_right]
      exact hY_eq
  | cons Z Xs' ih =>
    rcases gen_exists_addCV L_n (hXs Z _root_.List.mem_cons_self) with ⟨a₁, a₂, hZ_eq⟩
    rcases ih (fun U hU => hXs U (_root_.List.mem_cons_of_mem Z hU)) with ⟨l, hl_mem, hB_eq⟩
    have hl_sm : ∀ p ∈ l, p.2.SmoothOn Set.univ :=
      fun p hp => smooth_of_mem_rightBrackets h (hl_mem p hp)
    let l₁ := l.map fun p => (a₁ * p.1, (fieldX1 L_n).bracket p.2)
    let l₂ := l.map fun p => (a₂ * p.1, (fieldX2 L_n).bracket p.2)
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · intro p hp
      rcases _root_.List.mem_append.mp hp with hp₁ | hp₂
      · rcases _root_.List.mem_map.mp hp₁ with ⟨q, hq, rfl⟩
        exact bracket_mem_rightBrackets hX1_mem (hl_mem q hq)
      · rcases _root_.List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
        exact bracket_mem_rightBrackets hX2_mem (hl_mem q hq)
    · rw [rightBracket_cons, hZ_eq, hB_eq,
        bracket_addCV_left (smulCV_smooth a₁ (fieldX1_smooth h))
          (smulCV_smooth a₂ (fieldX2_smooth h)),
        bracket_smulCV_left, bracket_smulCV_left,
        bracket_evalLinComb (fieldX1 L_n) hl_sm,
        bracket_evalLinComb (fieldX2 L_n) hl_sm,
        smulCV_evalLinComb, smulCV_evalLinComb,
        _root_.List.map_map, _root_.List.map_map, ← evalLinComb_append]
      rfl

private theorem evalLinComb_re_im_mem_bracketSpanAt {n : ℕ} {L_n : VField n}
    {l : _root_.List (ℂ × CVField n)}
    (hl : ∀ p ∈ l, p.2 ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n}) :
    (evalLinComb l).hol 0 + (evalLinComb l).bar 0 ∈ bracketSpanAt L_n 0 ∧
      Complex.I • ((evalLinComb l).hol 0 - (evalLinComb l).bar 0) ∈ bracketSpanAt L_n 0 := by
  have hG_real : ∀ A ∈ ({fieldX1 L_n, fieldX2 L_n} : Set (CVField n)), A.bar = A.hol := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl | hA'
    · rfl
    · rw [Set.mem_singleton_iff.mp hA']
      rfl
  induction l with
  | nil =>
    have h0 : (evalLinComb ([] : _root_.List (ℂ × CVField n))).hol 0 = 0 := rfl
    have h0b : (evalLinComb ([] : _root_.List (ℂ × CVField n))).bar 0 = 0 := rfl
    rw [h0, h0b, add_zero, sub_self, smul_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, B⟩
    have hB_mem_rb : B ∈ rightBrackets {fieldX1 L_n, fieldX2 L_n} :=
      hl (c, B) _root_.List.mem_cons_self
    have hB_bar : B.bar = B.hol := bar_eq_hol_of_mem_rightBrackets hG_real hB_mem_rb
    have hB_span : B.hol 0 ∈ bracketSpanAt L_n 0 :=
      Submodule.subset_span ⟨B, hB_mem_rb, rfl⟩
    rcases ih (fun p hp => hl p (_root_.List.mem_cons_of_mem (c, B) hp)) with ⟨ih1, ih2⟩
    let R := evalLinComb tl
    have hhol : (evalLinComb ((c, B) :: tl)).hol 0 = c • B.hol 0 + R.hol 0 := rfl
    have hbar : (evalLinComb ((c, B) :: tl)).bar 0 = conj c • B.hol 0 + R.bar 0 := by
      change conj c • B.bar 0 + R.bar 0 = _
      rw [hB_bar]
    rw [hhol, hbar]
    refine ⟨?_, ?_⟩
    · have hsum_eq : (c • B.hol 0 + R.hol 0) + (conj c • B.hol 0 + R.bar 0) =
          (2 * c.re : ℝ) • B.hol 0 + (R.hol 0 + R.bar 0) := by
        have hc : c + conj c = ((2 * c.re : ℝ) : ℂ) := by
          (apply Complex.ext <;> simp); ring
        calc (c • B.hol 0 + R.hol 0) + (conj c • B.hol 0 + R.bar 0)
            = (c • B.hol 0 + conj c • B.hol 0) + (R.hol 0 + R.bar 0) := by abel
          _ = (c + conj c) • B.hol 0 + (R.hol 0 + R.bar 0) := by rw [← add_smul]
          _ = (2 * c.re : ℝ) • B.hol 0 + (R.hol 0 + R.bar 0) := by
            rw [hc, Complex.coe_smul]
      rw [hsum_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB_span) ih1
    · have hdiff_eq : Complex.I • ((c • B.hol 0 + R.hol 0) - (conj c • B.hol 0 + R.bar 0)) =
          (-2 * c.im : ℝ) • B.hol 0 + Complex.I • (R.hol 0 - R.bar 0) := by
        have hc : Complex.I * (c - conj c) = ((-2 * c.im : ℝ) : ℂ) := by
          (apply Complex.ext <;> simp); ring
        calc Complex.I • ((c • B.hol 0 + R.hol 0) - (conj c • B.hol 0 + R.bar 0))
            = Complex.I • ((c • B.hol 0 - conj c • B.hol 0) + (R.hol 0 - R.bar 0)) := by
              rw [add_sub_add_comm]
          _ = (Complex.I * (c - conj c)) • B.hol 0 + Complex.I • (R.hol 0 - R.bar 0) := by
              rw [smul_add, ← sub_smul, smul_smul]
          _ = (-2 * c.im : ℝ) • B.hol 0 + Complex.I • (R.hol 0 - R.bar 0) := by
              rw [hc, Complex.coe_smul]
      rw [hdiff_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB_span) ih2

private theorem eq_zero_of_mem_bracketSpanAt_zero {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n) (hm : orbitDim L_n = 2) {v : Cn n}
    (hv_span : v ∈ bracketSpanAt L_n 0)
    (hv_last : v ⟨n - 1, by have := h.hn; omega⟩ = 0) :
    v = 0 := by
  let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
  rw [h.bracketSpanAt_zero_eq_of_orbitDim_eq_two hm, Submodule.mem_span_pair] at hv_span
  rcases hv_span with ⟨α, β, hv_eq⟩
  have hX1 : (fieldX1 L_n).hol 0 = Cn.e lastIdx := h.L_zero
  have hX2 : (fieldX2 L_n).hol 0 = Complex.I • Cn.e lastIdx := by
    change Complex.I • L_n 0 = Complex.I • Cn.e lastIdx
    rw [h.L_zero]
  rw [hX1, hX2] at hv_eq
  have hcoord : v lastIdx = (α : ℂ) + (β : ℂ) * Complex.I := by
    rw [← hv_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      Complex.real_smul, Complex.real_smul, smul_eq_mul, Cn.e_apply]
    simp only [↓reduceIte]
    ring
  have h0 : (α : ℂ) + (β : ℂ) * Complex.I = 0 := by
    rw [← hcoord]
    exact hv_last
  have hα : α = 0 := by
    have hre := congrArg Complex.re h0
    simpa using hre
  have hβ : β = 0 := by
    have him := congrArg Complex.im h0
    simpa using him
  rw [← hv_eq, hα, hβ, zero_smul, zero_smul, add_zero]

/-- [c84:aux:W3-no-zn] Every right-normed iterated bracket `W` of `{L_n, L̄_n}` of length `≥ 2`
satisfies `W(z_n) ≡ 0 ≡ W(z̄_n)`, and if `m = 2` (`orbitDim L_n = 2`) then `W(0) = 0`. -/
theorem noZn {n : ℕ} {μ : Fin n → ℝ} {L_n : VField n}
    (h : IsCodimOneField μ L_n)
    {X : CVField n} (hX : X = CVField.ofHol L_n ∨ X = CVField.ofBar L_n)
    {Xs : _root_.List (CVField n)}
    (hXs : ∀ Z ∈ Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n)
    {Y : CVField n} (hY : Y = CVField.ofHol L_n ∨ Y = CVField.ofBar L_n) :
    let W : CVField n := rightBracket (X :: Xs) Y
    let lastIdx : Fin n := ⟨n - 1, by have := h.hn; omega⟩
    (∀ z : Cn n,
      W.apply (fun w => w lastIdx) z = 0 ∧
      W.apply (fun w => conj (w lastIdx)) z = 0) ∧
    (orbitDim L_n = 2 → W.hol 0 = 0 ∧ W.bar 0 = 0) := by
  intro W lastIdx
  rcases gen_coeff_last_const h hX with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
  rcases rightBracket_coeff_last_const h hXs hY with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  have hW_hol_last : ∀ z : Cn n, W.hol z lastIdx = 0 := by
    intro z
    change X.apply ((rightBracket Xs Y).hol.coeff ⟨n - 1, by have := h.hn; omega⟩) z -
      (rightBracket Xs Y).apply (X.hol.coeff ⟨n - 1, by have := h.hn; omega⟩) z = 0
    rw [hc₁, hd₁, CVField.apply_const, CVField.apply_const, sub_self]
  have hW_bar_last : ∀ z : Cn n, W.bar z lastIdx = 0 := by
    intro z
    change X.conjugate.apply ((rightBracket Xs Y).bar.coeff ⟨n - 1, by have := h.hn; omega⟩) z -
      (rightBracket Xs Y).conjugate.apply (X.bar.coeff ⟨n - 1, by have := h.hn; omega⟩) z = 0
    rw [hc₂, hd₂, CVField.apply_const, CVField.apply_const, sub_self]
  have step1 : ∀ z : Cn n, W.apply (fun w => w lastIdx) z = 0 := by
    intro z
    rw [cvfield_apply_coord, hW_hol_last]
  have step2 : ∀ z : Cn n, W.apply (fun w => conj (w lastIdx)) z = 0 := by
    intro z
    rw [cvfield_apply_conj_coord, hW_bar_last, map_zero]
  have step3 : orbitDim L_n = 2 → W.hol 0 = 0 ∧ W.bar 0 = 0 := by
    intro hm
    have hXXs : ∀ Z ∈ X :: Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n := by
      intro Z hZ
      rcases _root_.List.mem_cons.mp hZ with rfl | hZ'
      · exact hX
      · exact hXs Z hZ'
    rcases exists_linComb_rightBracket h (X :: Xs) hXXs hY with ⟨l, hl_mem, hW_eq⟩
    have hre_im := evalLinComb_re_im_mem_bracketSpanAt hl_mem
    change (evalLinComb l).hol 0 + (evalLinComb l).bar 0 ∈ bracketSpanAt L_n 0 ∧
      Complex.I • ((evalLinComb l).hol 0 - (evalLinComb l).bar 0) ∈ bracketSpanAt L_n 0 at hre_im
    rw [← hW_eq] at hre_im
    have hsum_last : (W.hol 0 + W.bar 0) ⟨n - 1, by have := h.hn; omega⟩ = 0 := by
      change W.hol 0 lastIdx + W.bar 0 lastIdx = 0
      rw [hW_hol_last 0, hW_bar_last 0, add_zero]
    have hdiff_last : (Complex.I • (W.hol 0 - W.bar 0)) ⟨n - 1, by have := h.hn; omega⟩ = 0 := by
      change Complex.I * (W.hol 0 lastIdx - W.bar 0 lastIdx) = 0
      rw [hW_hol_last 0, hW_bar_last 0, sub_self, mul_zero]
    have hsum0 : W.hol 0 + W.bar 0 = 0 :=
      eq_zero_of_mem_bracketSpanAt_zero h hm hre_im.1 hsum_last
    have hIdiff0 : Complex.I • (W.hol 0 - W.bar 0) = 0 :=
      eq_zero_of_mem_bracketSpanAt_zero h hm hre_im.2 hdiff_last
    have hdiff0 : W.hol 0 - W.bar 0 = 0 :=
      (smul_eq_zero.mp hIdiff0).resolve_left Complex.I_ne_zero
    have hbar_eq : W.bar 0 = W.hol 0 := (sub_eq_zero.mp hdiff0).symm
    rw [hbar_eq, ← two_smul ℝ (W.hol 0)] at hsum0
    have hhol0 : W.hol 0 = 0 :=
      (smul_eq_zero.mp hsum0).resolve_left (by norm_num)
    exact ⟨hhol0, hbar_eq.trans hhol0⟩
  exact ⟨fun z => ⟨step1 z, step2 z⟩, step3⟩

end Catlin.C84.W3

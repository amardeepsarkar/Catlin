import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.HomogT
import Catlin.C84.W3a.NormalForm
import Catlin.C84.W1b.Prop36
import Catlin.C84.W1b.LeviBlock
import Catlin.C84.W1b.AclassBasic
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private def restrictEmbed (n η : ℕ) (ζ' : Cn (η + 1)) : Cn n :=
  Cn.mk fun j => if hj : j.val < η + 1 then ζ' ⟨j.val, hj⟩ else 0

private def projEmbed {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) (w : Cn n) : Cn (η + 1) :=
  Cn.mk fun j : Fin (η + 1) => w ⟨j.val, by omega⟩

private def IsTangentialVField {n : ℕ} (η : ℕ) (X : VField n) : Prop :=
  ∀ j : Fin n, η + 1 ≤ j.val → ∀ w : Cn n, X w j = 0

private def restrictVField {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) (X : VField n) :
    VField (η + 1) :=
  fun ζ' => projEmbed η hηn (X (restrictEmbed n η ζ'))

private def restrictCVField {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) (Z : CVField n) :
    CVField (η + 1) :=
  ⟨restrictVField η hηn Z.hol, restrictVField η hηn Z.bar⟩

private def restrictWord {n : ℕ} (η : ℕ) (w : Word n) : Word (η + 1) :=
  w.map fun xb =>
    if h : xb.1.val < η + 1 then (⟨xb.1.val, h⟩, xb.2) else (⟨0, Nat.zero_lt_succ η⟩, xb.2)

private def liftWord {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) (w : Word (η + 1)) : Word n :=
  w.map fun xb => (⟨xb.1.val, by omega⟩, xb.2)

private noncomputable def restrictData {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n)
    (D : BoundaryData n) : BoundaryData (η + 1) where
  r := fun k ζ' => D.r ⟨k.val, by omega⟩ (restrictEmbed n η ζ')
  L := fun k => restrictVField η hηn (D.L ⟨k.val, by omega⟩)
  c := fun k => D.c ⟨k.val, by omega⟩
  w := fun k => restrictWord η (D.w ⟨k.val, by omega⟩)
  useIm := fun k => D.useIm ⟨k.val, by omega⟩

/-! ### Step 1 helpers: embedding calculus, tangency, brackets, and list evaluation -/

private def restrictEmbedLM (n η : ℕ) : Cn (η + 1) →ₗ[ℂ] Cn n where
  toFun := restrictEmbed n η
  map_add' ζ₁ ζ₂ := by
    apply Cn.ext
    intro j
    change restrictEmbed n η (ζ₁ + ζ₂) j = restrictEmbed n η ζ₁ j + restrictEmbed n η ζ₂ j
    by_cases hj : j.val < η + 1
    · simp only [restrictEmbed, hj, ↓reduceDIte]
      rfl
    · simp only [restrictEmbed, hj, ↓reduceDIte, add_zero]
  map_smul' c ζ' := by
    apply Cn.ext
    intro j
    simp only [RingHom.id_apply]
    change restrictEmbed n η (c • ζ') j = c • restrictEmbed n η ζ' j
    by_cases hj : j.val < η + 1
    · simp only [restrictEmbed, hj, ↓reduceDIte]
      rfl
    · simp only [restrictEmbed, hj, ↓reduceDIte, smul_zero]

private noncomputable def restrictEmbedCLM (n η : ℕ) : Cn (η + 1) →L[ℂ] Cn n :=
  (restrictEmbedLM n η).toContinuousLinearMap

private theorem coe_restrictEmbedCLM (n η : ℕ) :
    (restrictEmbedCLM n η : Cn (η + 1) → Cn n) = restrictEmbed n η := rfl

private theorem restrictEmbed_hasFDerivAt (n η : ℕ) (ζ' : Cn (η + 1)) :
    HasFDerivAt (restrictEmbed n η) (restrictEmbedCLM n η) ζ' := by
  rw [← coe_restrictEmbedCLM]
  exact (restrictEmbedCLM n η).hasFDerivAt

private theorem restrictEmbed_contDiffOn (n η : ℕ) :
    ContDiffOn ℝ ∞ (restrictEmbed n η) Set.univ := by
  rw [← coe_restrictEmbedCLM]
  exact ((restrictEmbedCLM n η).restrictScalars ℝ).contDiff.contDiffOn

private theorem restrictEmbed_zero (n η : ℕ) : restrictEmbed n η 0 = 0 := by
  apply Cn.ext
  intro j
  simp [restrictEmbed]

private theorem restrictEmbed_projEmbed {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n)
    {v : Cn n} (hv : ∀ j : Fin n, η + 1 ≤ j.val → v j = 0) :
    restrictEmbed n η (projEmbed η hηn v) = v := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < η + 1
  · simp only [restrictEmbed, projEmbed, hj, ↓reduceDIte]
  · have hge : η + 1 ≤ j.val := not_lt.mp hj
    simp only [restrictEmbed, hj, ↓reduceDIte]
    exact (hv j hge).symm

private theorem restrictVField_apply {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {X : VField n} (hX : IsTangentialVField η X)
    {f : Cn n → ℂ} {ζ' : Cn (η + 1)} (hf : DifferentiableAt ℝ f (restrictEmbed n η ζ')) :
    (restrictVField η hηn X).apply (f ∘ restrictEmbed n η) ζ' = X.apply f (restrictEmbed n η ζ') := by
  have hι_fd := restrictEmbed_hasFDerivAt n η ζ'
  have hι_apply : fderiv ℂ (restrictEmbed n η) ζ' (restrictVField η hηn X ζ') =
      X (restrictEmbed n η ζ') := by
    rw [hι_fd.fderiv, coe_restrictEmbedCLM]
    exact restrictEmbed_projEmbed η hηn fun j hj => hX j hj (restrictEmbed n η ζ')
  rw [VField.apply_eq_dzDir, dzDir_comp_holomorphic hf hι_fd.differentiableAt, hι_apply,
    ← VField.apply_eq_dzDir]

private theorem restrictVField_applyBar {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {X : VField n} (hX : IsTangentialVField η X)
    {f : Cn n → ℂ} {ζ' : Cn (η + 1)} (hf : DifferentiableAt ℝ f (restrictEmbed n η ζ')) :
    (restrictVField η hηn X).applyBar (f ∘ restrictEmbed n η) ζ' =
      X.applyBar f (restrictEmbed n η ζ') := by
  have hι_fd := restrictEmbed_hasFDerivAt n η ζ'
  have hι_apply : fderiv ℂ (restrictEmbed n η) ζ' (restrictVField η hηn X ζ') =
      X (restrictEmbed n η ζ') := by
    rw [hι_fd.fderiv, coe_restrictEmbedCLM]
    exact restrictEmbed_projEmbed η hηn fun j hj => hX j hj (restrictEmbed n η ζ')
  rw [VField.applyBar_eq_dzbarDir, dzbarDir_comp_holomorphic hf hι_fd.differentiableAt, hι_apply,
    ← VField.applyBar_eq_dzbarDir]

private theorem restrictCVField_apply {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {Z : CVField n} (hZ_hol : IsTangentialVField η Z.hol) (hZ_bar : IsTangentialVField η Z.bar)
    {f : Cn n → ℂ} {ζ' : Cn (η + 1)} (hf : DifferentiableAt ℝ f (restrictEmbed n η ζ')) :
    (restrictCVField η hηn Z).apply (f ∘ restrictEmbed n η) ζ' =
      Z.apply f (restrictEmbed n η ζ') := by
  change (restrictVField η hηn Z.hol).apply (f ∘ restrictEmbed n η) ζ' +
      (restrictVField η hηn Z.bar).applyBar (f ∘ restrictEmbed n η) ζ' =
    Z.hol.apply f (restrictEmbed n η ζ') + Z.bar.applyBar f (restrictEmbed n η ζ')
  rw [restrictVField_apply hηn hZ_hol hf, restrictVField_applyBar hηn hZ_bar hf]

private theorem restrictVField_ddbar {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {X Y : VField n} (hX : IsTangentialVField η X) (hY : IsTangentialVField η Y)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 2 f Set.univ) (ζ' : Cn (η + 1)) :
    CVField.ddbar (f ∘ restrictEmbed n η)
        (CVField.ofHol (restrictVField η hηn X))
        (CVField.ofBar (restrictVField η hηn Y)) ζ' =
      CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (restrictEmbed n η ζ') := by
  have hι_diff : DifferentiableOn ℂ (restrictEmbed n η) Set.univ :=
    fun x _ => (restrictEmbed_hasFDerivAt n η x).differentiableAt.differentiableWithinAt
  have hf_at : ContDiffAt ℝ 2 f (restrictEmbed n η ζ') :=
    hf.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar,
    leviAt_comp_holomorphic isOpen_univ hι_diff (Set.mem_univ ζ') hf_at]
  have hι_fd := restrictEmbed_hasFDerivAt n η ζ'
  have hXeq : fderiv ℂ (restrictEmbed n η) ζ' (restrictVField η hηn X ζ') =
      X (restrictEmbed n η ζ') := by
    rw [hι_fd.fderiv, coe_restrictEmbedCLM]
    exact restrictEmbed_projEmbed η hηn fun j hj => hX j hj (restrictEmbed n η ζ')
  have hYeq : fderiv ℂ (restrictEmbed n η) ζ' (restrictVField η hηn Y ζ') =
      Y (restrictEmbed n η ζ') := by
    rw [hι_fd.fderiv, coe_restrictEmbedCLM]
    exact restrictEmbed_projEmbed η hηn fun j hj => hY j hj (restrictEmbed n η ζ')
  rw [hXeq, hYeq]

private theorem cvfield_apply_contDiffOn_univ {n : ℕ} {Z : CVField n} {g : Cn n → ℂ}
    (hZ : Z.SmoothOn Set.univ) (hg : ContDiffOn ℝ ∞ g Set.univ) :
    ContDiffOn ℝ ∞ (Z.apply g) Set.univ :=
  CVField.SmoothOn.apply_contDiffOn isOpen_univ hZ hg

private theorem evalListD_contDiffOn_univ {n : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ)
    (Ls : _root_.List (CVField n)) (hLs : ∀ Z ∈ Ls, Z.SmoothOn Set.univ) :
    ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ := by
  suffices h : ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k → (∀ Z ∈ Ls, Z.SmoothOn Set.univ) →
      ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ from h Ls.length Ls rfl hLs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls hk hLs
    cases Ls with
    | nil => change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ; exact contDiffOn_const
    | cons A rest =>
      cases rest with
      | nil => change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) Set.univ; exact contDiffOn_const
      | cons B tl =>
        cases tl with
        | nil =>
          have hA := hLs A (by simp)
          have hB := hLs B (by simp)
          have hd_fn : evalListD f [A, B] =
              fun z => ∑ m : Fin n, dz m f z * (A.bracket B).hol z m := by
            funext z; rfl
          rw [hd_fn]
          refine ContDiffOn.sum fun m _ => (hf.dz isOpen_univ m).mul ?_
          have hm : (fun z => (A.bracket B).hol z m) =
              fun z => A.apply (B.hol.coeff m) z - B.apply (A.hol.coeff m) z := rfl
          rw [hm]
          exact (cvfield_apply_contDiffOn_univ hA
              ((VField.contDiffOn_iff_coeff B.hol Set.univ).mp hB.1 m)).sub
            (cvfield_apply_contDiffOn_univ hB
              ((VField.contDiffOn_iff_coeff A.hol Set.univ).mp hA.1 m))
        | cons C tl' =>
          have hrest_sm : ContDiffOn ℝ ∞ (evalListD f (B :: C :: tl')) Set.univ :=
            ih (B :: C :: tl').length (by simp [← hk]) (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons : evalListD f (A :: B :: C :: tl') = A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons]
          exact cvfield_apply_contDiffOn_univ (hLs A (by simp)) hrest_sm

private theorem bracket_isTangential {n : ℕ} {η : ℕ} {X Y : CVField n}
    (hX_hol : IsTangentialVField η X.hol) (hX_bar : IsTangentialVField η X.bar)
    (hY_hol : IsTangentialVField η Y.hol) (hY_bar : IsTangentialVField η Y.bar) :
    IsTangentialVField η (X.bracket Y).hol ∧ IsTangentialVField η (X.bracket Y).bar := by
  constructor <;> intro j hj w
  · change X.apply (Y.hol.coeff j) w - Y.apply (X.hol.coeff j) w = 0
    have hY0 : Y.hol.coeff j = 0 := funext fun z => hY_hol j hj z
    have hX0 : X.hol.coeff j = 0 := funext fun z => hX_hol j hj z
    rw [hY0, hX0]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]
  · change X.conjugate.apply (Y.bar.coeff j) w - Y.conjugate.apply (X.bar.coeff j) w = 0
    have hY0 : Y.bar.coeff j = 0 := funext fun z => hY_bar j hj z
    have hX0 : X.bar.coeff j = 0 := funext fun z => hX_bar j hj z
    rw [hY0, hX0]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]

private theorem restrictCVField_bracket {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {X Y : CVField n} (hX_sm : X.SmoothOn Set.univ) (hY_sm : Y.SmoothOn Set.univ)
    (hX_hol : IsTangentialVField η X.hol) (hX_bar : IsTangentialVField η X.bar)
    (hY_hol : IsTangentialVField η Y.hol) (hY_bar : IsTangentialVField η Y.bar) :
    (restrictCVField η hηn X).bracket (restrictCVField η hηn Y) =
      restrictCVField η hηn (X.bracket Y) := by
  refine CVField.ext (funext fun ζ' => Cn.ext fun a => ?_)
    (funext fun ζ' => Cn.ext fun a => ?_)
  · have ha : a.val < n := lt_of_lt_of_le a.isLt hηn
    have hcfY : (restrictCVField η hηn Y).hol.coeff a =
        (Y.hol.coeff ⟨a.val, ha⟩) ∘ restrictEmbed n η := rfl
    have hcfX : (restrictCVField η hηn X).hol.coeff a =
        (X.hol.coeff ⟨a.val, ha⟩) ∘ restrictEmbed n η := rfl
    have hdY : DifferentiableAt ℝ (Y.hol.coeff ⟨a.val, ha⟩) (restrictEmbed n η ζ') :=
      (((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY_sm.1 ⟨a.val, ha⟩).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ (X.hol.coeff ⟨a.val, ha⟩) (restrictEmbed n η ζ') :=
      (((VField.contDiffOn_iff_coeff X.hol Set.univ).mp hX_sm.1 ⟨a.val, ha⟩).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    change (restrictCVField η hηn X).apply ((restrictCVField η hηn Y).hol.coeff a) ζ' -
        (restrictCVField η hηn Y).apply ((restrictCVField η hηn X).hol.coeff a) ζ' =
      (X.bracket Y).hol (restrictEmbed n η ζ') ⟨a.val, ha⟩
    rw [hcfY, hcfX, restrictCVField_apply hηn hX_hol hX_bar hdY,
      restrictCVField_apply hηn hY_hol hY_bar hdX]
    rfl
  · have ha : a.val < n := lt_of_lt_of_le a.isLt hηn
    have hcfY : (restrictCVField η hηn Y).bar.coeff a =
        (Y.bar.coeff ⟨a.val, ha⟩) ∘ restrictEmbed n η := rfl
    have hcfX : (restrictCVField η hηn X).bar.coeff a =
        (X.bar.coeff ⟨a.val, ha⟩) ∘ restrictEmbed n η := rfl
    have hdY : DifferentiableAt ℝ (Y.bar.coeff ⟨a.val, ha⟩) (restrictEmbed n η ζ') :=
      (((VField.contDiffOn_iff_coeff Y.bar Set.univ).mp hY_sm.2 ⟨a.val, ha⟩).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ (X.bar.coeff ⟨a.val, ha⟩) (restrictEmbed n η ζ') :=
      (((VField.contDiffOn_iff_coeff X.bar Set.univ).mp hX_sm.2 ⟨a.val, ha⟩).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    change (restrictCVField η hηn X).conjugate.apply ((restrictCVField η hηn Y).bar.coeff a) ζ' -
        (restrictCVField η hηn Y).conjugate.apply ((restrictCVField η hηn X).bar.coeff a) ζ' =
      (X.bracket Y).bar (restrictEmbed n η ζ') ⟨a.val, ha⟩
    have hXc : (restrictCVField η hηn X).conjugate = restrictCVField η hηn X.conjugate := rfl
    have hYc : (restrictCVField η hηn Y).conjugate = restrictCVField η hηn Y.conjugate := rfl
    rw [hXc, hYc, hcfY, hcfX,
      restrictCVField_apply hηn hX_bar hX_hol hdY,
      restrictCVField_apply hηn hY_bar hY_hol hdX]
    rfl

private theorem evalListD_map_restrictCVField {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k →
      (∀ Z ∈ Ls, Z.SmoothOn Set.univ ∧
        IsTangentialVField η Z.hol ∧ IsTangentialVField η Z.bar) →
      ∀ ζ' : Cn (η + 1),
        evalListD (f ∘ restrictEmbed n η) (Ls.map (restrictCVField η hηn)) ζ' =
          evalListD f Ls (restrictEmbed n η ζ') := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Ls hk hLs ζ'
    cases Ls with
    | nil => rfl
    | cons A rest =>
      cases rest with
      | nil => rfl
      | cons B tl =>
        cases tl with
        | nil =>
          rcases hLs A (by simp) with ⟨hAsm, hA_hol, hA_bar⟩
          rcases hLs B (by simp) with ⟨hBsm, hB_hol, hB_bar⟩
          change CVField.d (f ∘ restrictEmbed n η)
              ((restrictCVField η hηn A).bracket (restrictCVField η hηn B)) ζ' =
            CVField.d f (A.bracket B) (restrictEmbed n η ζ')
          rw [restrictCVField_bracket hηn hAsm hBsm hA_hol hA_bar hB_hol hB_bar]
          have hBr_tan := bracket_isTangential hA_hol hA_bar hB_hol hB_bar
          have hd_f : DifferentiableAt ℝ f (restrictEmbed n η ζ') :=
            (hf.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
          have hι_fd := restrictEmbed_hasFDerivAt n η ζ'
          have hι_apply : fderiv ℂ (restrictEmbed n η) ζ'
              ((restrictCVField η hηn (A.bracket B)).hol ζ') =
              (A.bracket B).hol (restrictEmbed n η ζ') := by
            rw [hι_fd.fderiv, coe_restrictEmbedCLM]
            exact restrictEmbed_projEmbed η hηn fun j hj => hBr_tan.1 j hj (restrictEmbed n η ζ')
          rw [CVField.d, CVField.d, dAt_comp_holomorphic hd_f hι_fd.differentiableAt, hι_apply]
        | cons C tl' =>
          have hlen_rest : (B :: C :: tl').length < k := by simp [← hk]
          have hrest_eq : ∀ v : Cn (η + 1),
              evalListD (f ∘ restrictEmbed n η)
                ((B :: C :: tl').map (restrictCVField η hηn)) v =
                evalListD f (B :: C :: tl') (restrictEmbed n η v) :=
            ih (B :: C :: tl').length hlen_rest (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons1 : evalListD (f ∘ restrictEmbed n η)
                ((A :: B :: C :: tl').map (restrictCVField η hηn)) =
              (restrictCVField η hηn A).apply
                (evalListD (f ∘ restrictEmbed n η)
                  ((B :: C :: tl').map (restrictCVField η hηn))) := rfl
          have hcons2 : evalListD f (A :: B :: C :: tl') =
              A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons1, hcons2, funext hrest_eq]
          have hsm_rest := evalListD_contDiffOn_univ hf (B :: C :: tl')
            fun Z hZ => (hLs Z (_root_.List.mem_cons_of_mem _ hZ)).1
          have hd_rest : DifferentiableAt ℝ (evalListD f (B :: C :: tl'))
              (restrictEmbed n η ζ') :=
            (hsm_rest.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt
              (by simp)
          rcases hLs A (by simp) with ⟨_, hA_hol, hA_bar⟩
          exact restrictCVField_apply hηn hA_hol hA_bar hd_rest


/-! ### Step 2 helpers: polynomial and weight restriction -/

private noncomputable def restrictPolySubst (n η : ℕ) : Fin n ⊕ Fin n → Poly (Fin (η + 1)) :=
  Sum.elim
    (fun i => if hi : i.val < η + 1 then Poly.z ⟨i.val, hi⟩ else 0)
    (fun i => if hi : i.val < η + 1 then Poly.zbar ⟨i.val, hi⟩ else 0)

private noncomputable def restrictPoly (n η : ℕ) (q : Poly (Fin n)) : Poly (Fin (η + 1)) :=
  MvPolynomial.aeval (restrictPolySubst n η) q

private theorem toFn_restrictPoly (n η : ℕ) (q : Poly (Fin n)) (ζ' : Cn (η + 1)) :
    Poly.toFn (restrictPoly n η q) ζ' = Poly.toFn q (restrictEmbed n η ζ') := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [restrictPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp [Poly.toFn]
  | add p r hp hr =>
    rw [restrictPoly, map_add]
    change Poly.toFn (restrictPoly n η p + restrictPoly n η r) ζ' =
      Poly.toFn (p + r) (restrictEmbed n η ζ')
    simp only [Poly.toFn, Poly.zeval_add] at hp hr ⊢
    rw [hp, hr]
  | mul_X p s ih =>
    rw [restrictPoly, map_mul]
    change Poly.toFn (restrictPoly n η p * MvPolynomial.aeval (restrictPolySubst n η) (MvPolynomial.X s)) ζ' =
      Poly.toFn (p * MvPolynomial.X s) (restrictEmbed n η ζ')
    simp only [Poly.toFn, Poly.zeval_mul] at ih ⊢
    rw [ih, MvPolynomial.aeval_X]
    congr 1
    rcases s with i | i
    · dsimp only [restrictPolySubst, Sum.elim_inl]
      by_cases hi : i.val < η + 1
      · simp only [hi, ↓reduceDIte]
        change Poly.zeval (Poly.z ⟨i.val, hi⟩) (fun j => ζ' j) =
          Poly.zeval (Poly.z i) (fun j => restrictEmbed n η ζ' j)
        rw [Poly.zeval_z, Poly.zeval_z]
        simp only [restrictEmbed, hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte, Poly.zeval]
        change 0 = Poly.zeval (Poly.z i) (fun j => restrictEmbed n η ζ' j)
        rw [Poly.zeval_z]
        simp only [restrictEmbed, hi, ↓reduceDIte]
    · dsimp only [restrictPolySubst, Sum.elim_inr]
      by_cases hi : i.val < η + 1
      · simp only [hi, ↓reduceDIte]
        change Poly.zeval (Poly.zbar ⟨i.val, hi⟩) (fun j => ζ' j) =
          Poly.zeval (Poly.zbar i) (fun j => restrictEmbed n η ζ' j)
        rw [Poly.zeval_zbar, Poly.zeval_zbar]
        simp only [restrictEmbed, hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte, Poly.zeval]
        change 0 = Poly.zeval (Poly.zbar i) (fun j => restrictEmbed n η ζ' j)
        rw [Poly.zeval_zbar]
        simp only [restrictEmbed, hi, ↓reduceDIte, map_zero]

private def extendMidx {n : ℕ} (η : ℕ) (α' : Fin (η + 1) → ℕ) : Fin n → ℕ :=
  fun i => if hi : i.val < η + 1 then α' ⟨i.val, hi⟩ else 0

private def varIdx {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | Sum.inl i => i.val
  | Sum.inr i => i.val

private def liftSum {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) :
    Fin (η + 1) ⊕ Fin (η + 1) → Fin n ⊕ Fin n
  | Sum.inl j => Sum.inl ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩
  | Sum.inr j => Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩

private noncomputable def projBiIdx {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n)
    (d : (Fin n ⊕ Fin n) →₀ ℕ) : (Fin (η + 1) ⊕ Fin (η + 1)) →₀ ℕ :=
  Poly.biIdx (fun j => d (Sum.inl ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩))
    (fun j => d (Sum.inr ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩))

private theorem restrictPoly_monomial {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    restrictPoly n η (MvPolynomial.monomial d 1) =
      if _ : ∀ s ∈ d.support, varIdx s < η + 1 then
        MvPolynomial.monomial (projBiIdx η hηn d) 1
      else 0 := by
  induction d using Finsupp.induction with
  | zero =>
    have h0 : ∀ s ∈ (0 : (Fin n ⊕ Fin n) →₀ ℕ).support, varIdx s < η + 1 := by simp
    have hp0 : projBiIdx η hηn 0 = 0 := by
      apply Finsupp.ext
      intro x
      cases x <;> simp [projBiIdx, Poly.biIdx_inl, Poly.biIdx_inr]
    split_ifs
    · rw [hp0, MvPolynomial.monomial_zero', MvPolynomial.monomial_zero']
      simp [restrictPoly]
    · contradiction
  | @single_add s k d₀ hs hk ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single s k + d₀) (1 : ℂ) =
        MvPolynomial.X s ^ k * MvPolynomial.monomial d₀ 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, restrictPoly, map_mul, map_pow, MvPolynomial.aeval_X]
    change restrictPolySubst n η s ^ k * restrictPoly n η (MvPolynomial.monomial d₀ 1) = _
    by_cases hs_lt : varIdx s < η + 1
    · have hs_subst : ∃ s' : Fin (η + 1) ⊕ Fin (η + 1),
          liftSum η hηn s' = s ∧ restrictPolySubst n η s = MvPolynomial.X s' := by
        rcases s with i | i
        · have hi : i.val < η + 1 := hs_lt
          refine ⟨Sum.inl ⟨i.val, hi⟩, by simp [liftSum], ?_⟩
          simp only [restrictPolySubst, Sum.elim_inl, hi, ↓reduceDIte, Poly.z]
        · have hi : i.val < η + 1 := hs_lt
          refine ⟨Sum.inr ⟨i.val, hi⟩, by simp [liftSum], ?_⟩
          simp only [restrictPolySubst, Sum.elim_inr, hi, ↓reduceDIte, Poly.zbar]
      rcases hs_subst with ⟨s', rfl, hsub⟩
      rw [hsub]
      by_cases hd₀ : ∀ t ∈ d₀.support, varIdx t < η + 1
      · have htot : ∀ t ∈ (Finsupp.single (liftSum η hηn s') k + d₀).support, varIdx t < η + 1 := by
          intro t ht
          rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht1 | ht2
          · have hts := Finset.mem_singleton.mp (Finsupp.support_single_subset ht1)
            rwa [hts]
          · exact hd₀ t ht2
        split_ifs at ih
        swap
        · contradiction
        rw [ih]
        split_ifs
        swap
        · contradiction
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        congr 1
        congr 1
        apply Finsupp.ext
        intro x
        rcases x with j | j <;> rcases s' with a | a <;>
          simp only [projBiIdx, Finsupp.add_apply, Poly.biIdx_inl, Poly.biIdx_inr,
            Finsupp.single_apply, liftSum, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, ↓reduceIte]
        · by_cases haj : a = j
          · subst haj; simp
          · have hne : (⟨a.val, lt_of_lt_of_le a.isLt hηn⟩ : Fin n) ≠
                ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩ :=
              fun h => haj (Fin.ext (Fin.mk.inj h))
            simp [haj, hne]
        · by_cases haj : a = j
          · subst haj; simp
          · have hne : (⟨a.val, lt_of_lt_of_le a.isLt hηn⟩ : Fin n) ≠
                ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩ :=
              fun h => haj (Fin.ext (Fin.mk.inj h))
            simp [haj, hne]
      · have hntot : ¬ ∀ t ∈ (Finsupp.single (liftSum η hηn s') k + d₀).support, varIdx t < η + 1 := by
          intro htot
          apply hd₀
          intro t ht
          refine htot t ?_
          rw [Finsupp.mem_support_iff] at ht ⊢
          simp only [Finsupp.add_apply]
          omega
        split_ifs at ih
        · contradiction
        rw [ih, mul_zero]
        split_ifs
        · contradiction
        · rfl
    · have hsub0 : restrictPolySubst n η s = 0 := by
        rcases s with i | i
        · have hi : ¬ i.val < η + 1 := hs_lt
          simp only [restrictPolySubst, Sum.elim_inl, hi, ↓reduceDIte]
        · have hi : ¬ i.val < η + 1 := hs_lt
          simp only [restrictPolySubst, Sum.elim_inr, hi, ↓reduceDIte]
      have hntot : ¬ ∀ t ∈ (Finsupp.single s k + d₀).support, varIdx t < η + 1 := by
        intro htot
        apply hs_lt
        refine htot s ?_
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        have hd₀_s : d₀ s = 0 := Finsupp.notMem_support_iff.mp hs
        omega
      rw [hsub0, zero_pow hk, zero_mul]
      split_ifs
      · contradiction
      · rfl

private theorem zcoeff_restrictPoly {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    (q : Poly (Fin n)) (α' β' : Fin (η + 1) → ℕ) :
    Poly.zcoeff (restrictPoly n η q) α' β' =
      Poly.zcoeff q (extendMidx η α') (extendMidx η β') := by
  classical
  have hq : restrictPoly n η q =
      ∑ d ∈ q.support, q.coeff d • restrictPoly n η (MvPolynomial.monomial d 1) := by
    conv_lhs => rw [q.as_sum, restrictPoly, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsm : MvPolynomial.monomial d (q.coeff d) =
        q.coeff d • MvPolynomial.monomial d (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul]
    rfl
  let d₀ : (Fin n ⊕ Fin n) →₀ ℕ := Poly.biIdx (extendMidx η α') (extendMidx η β')
  rw [hq]
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ q.support,
      (q.coeff d • restrictPoly n η (MvPolynomial.monomial d 1)).coeff (Poly.biIdx α' β') =
        if d = d₀ then q.coeff d₀ else 0 := by
    intro d _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, restrictPoly_monomial hηn d]
    by_cases hsup : ∀ s ∈ d.support, varIdx s < η + 1
    · have hif : (if _ : ∀ s ∈ d.support, varIdx s < η + 1 then
            MvPolynomial.monomial (projBiIdx η hηn d) (1 : ℂ) else 0) =
          MvPolynomial.monomial (projBiIdx η hηn d) 1 := by
        split_ifs
        rfl
      rw [hif, MvPolynomial.coeff_monomial]
      by_cases hpb : projBiIdx η hηn d = Poly.biIdx α' β'
      · have hd_eq : d = d₀ := by
          ext x
          rcases x with i | i
          · by_cases hi : i.val < η + 1
            · have h := congrArg (fun f => f (Sum.inl ⟨i.val, hi⟩)) hpb
              simpa [projBiIdx, Poly.biIdx_inl, d₀, extendMidx, hi] using h
            · have hni : (Sum.inl i : Fin n ⊕ Fin n) ∉ d.support := fun hm => hi (hsup (Sum.inl i) hm)
              have hd_i : d (Sum.inl i) = 0 := Finsupp.notMem_support_iff.mp hni
              simp [d₀, Poly.biIdx_inl, extendMidx, hi, hd_i]
          · by_cases hi : i.val < η + 1
            · have h := congrArg (fun f => f (Sum.inr ⟨i.val, hi⟩)) hpb
              simpa [projBiIdx, Poly.biIdx_inr, d₀, extendMidx, hi] using h
            · have hni : (Sum.inr i : Fin n ⊕ Fin n) ∉ d.support := fun hm => hi (hsup (Sum.inr i) hm)
              have hd_i : d (Sum.inr i) = 0 := Finsupp.notMem_support_iff.mp hni
              simp [d₀, Poly.biIdx_inr, extendMidx, hi, hd_i]
        rw [hpb]
        simp [hd_eq]
      · have hd_ne : d ≠ d₀ := by
          intro heq
          apply hpb
          subst heq
          apply Finsupp.ext
          intro x
          rcases x with j | j
          · simp [projBiIdx, d₀, Poly.biIdx_inl, extendMidx]; intro h; omega
          · simp [projBiIdx, d₀, Poly.biIdx_inr, extendMidx]; intro h; omega
        rw [show (if projBiIdx η hηn d = Poly.biIdx α' β' then (1 : ℂ) else 0) = 0 from by
          split_ifs
          rfl]
        simp [hd_ne]
    · have hd_ne : d ≠ d₀ := by
        intro heq
        apply hsup
        subst heq
        intro s hs
        rcases s with i | i
        · by_contra hi
          have hi' : ¬ i.val < η + 1 := hi
          have h0 : d₀ (Sum.inl i) = 0 := by simp [d₀, Poly.biIdx_inl, extendMidx, hi']
          exact Finsupp.mem_support_iff.mp hs h0
        · by_contra hi
          have hi' : ¬ i.val < η + 1 := hi
          have h0 : d₀ (Sum.inr i) = 0 := by simp [d₀, Poly.biIdx_inr, extendMidx, hi']
          exact Finsupp.mem_support_iff.mp hs h0
      have hif : (if _ : ∀ s ∈ d.support, varIdx s < η + 1 then
            MvPolynomial.monomial (projBiIdx η hηn d) (1 : ℂ) else 0) = 0 := by
        split_ifs
        rfl
      rw [hif]
      simp [hd_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hd₀ : d₀ ∈ q.support
  · simp [hd₀, d₀]
  · simp only [hd₀, ↓reduceIte]
    exact (MvPolynomial.notMem_support_iff.mp hd₀).symm

private theorem restrictPoly_mem_Hclass {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    (Λ : Weight n) {t : ℝ} {q : Poly (Fin n)} (hq : q ∈ Hclass Λ.recip t) :
    restrictPoly n η q ∈ Hclass (W4.prefixWeight (η + 1) Λ).recip t := by
  rw [mem_Hclass_iff] at hq ⊢
  intro α' β' hc
  rw [zcoeff_restrictPoly hηn] at hc
  have hwt := hq (extendMidx η α') (extendMidx η β') hc
  rw [← hwt]
  unfold wt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < η + 1)]
  have htail0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < η + 1),
      ((extendMidx η α' i : ℝ) + (extendMidx η β' i : ℝ)) * Λ.recip i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni := (Finset.mem_filter.mp hi).2
    simp [extendMidx, hni]
  rw [htail0, add_zero]
  refine Finset.sum_bij (fun (j : Fin (η + 1)) _ => ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩)
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro i hi
    have hi_lt : i.val < η + 1 := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hi_lt⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    have hj_lt : j.val < n := lt_of_lt_of_le j.isLt hηn
    simp only [extendMidx, j.isLt, ↓reduceDIte, Weight.recip_apply,
      W4.prefixWeight_apply_of_lt Λ j hj_lt]

private theorem withoutPureTerms_restrictPoly {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    {q : Poly (Fin n)} (hq : W2.WithoutPureTerms q) :
    W2.WithoutPureTerms (restrictPoly n η q) := by
  intro α' β' hc hpure
  rw [zcoeff_restrictPoly hηn] at hc
  apply hq (extendMidx η α') (extendMidx η β') hc
  have hex_zero : ∀ γ' : Fin (η + 1) → ℕ, extendMidx (n := n) η γ' = 0 ↔ γ' = 0 := by
    intro γ'
    constructor
    · intro h0
      funext j
      have := congrFun h0 ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩
      simpa [extendMidx, j.isLt] using this
    · rintro rfl
      funext i
      simp [extendMidx]
  rcases hpure with ⟨hβ, hα⟩ | ⟨hα, hβ⟩
  · left
    exact ⟨(hex_zero β').mpr hβ, fun h => hα ((hex_zero α').mp h)⟩
  · right
    exact ⟨(hex_zero α').mpr hα, fun h => hβ ((hex_zero β').mp h)⟩

private theorem dependsOnZFrom_restrictPoly {n : ℕ} {η m : ℕ} (hηn : η + 1 ≤ n)
    {q : Poly (Fin n)} (hq : W2.DependsOnZFrom m q) :
    W2.DependsOnZFrom m (restrictPoly n η q) := by
  intro α' β' hc j hj
  rw [zcoeff_restrictPoly hηn] at hc
  have hj' := hq (extendMidx η α') (extendMidx η β') hc ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩
    (by intro hm; apply hj; exact hm)
  simpa [extendMidx, j.isLt] using hj'

private theorem HclassFn_restrict {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n) (Λ : Weight n) {t : ℝ}
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip t) :
    (f ∘ restrictEmbed n η) ∈ HclassFn (W4.prefixWeight (η + 1) Λ).recip t := by
  rcases hf with ⟨q, hq, rfl⟩
  refine ⟨restrictPoly n η q, restrictPoly_mem_Hclass hηn Λ hq, ?_⟩
  funext ζ'
  exact (toFn_restrictPoly n η q ζ').symm

/-! ### Step 4 and Step 5 helpers: word restriction, lifting, smoothness, and `SatisfiesTOn` -/

private theorem restrictVField_zero {n : ℕ} (η : ℕ) (hηn : η + 1 ≤ n) :
    restrictVField η hηn (0 : VField n) = 0 := by
  ext ζ' j
  rfl

private theorem contDiffOn_of_mem_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {w : ℝ}
    {X : VField n} (hX : X ∈ HclassVF10 μ w) : ContDiffOn ℝ ∞ X Set.univ := by
  refine (VField.contDiffOn_iff_coeff X Set.univ).mpr fun k => ?_
  obtain ⟨P, _, hP⟩ := hX k
  rw [hP]
  exact (Poly.contDiff_toFn_real P).contDiffOn

private theorem HclassVF10_restrict {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n) (Λ : Weight n)
    {k : Fin (η + 1)} {X : VField n}
    (hX : X ∈ HclassVF10 Λ.recip (Λ.recip ⟨k.val, lt_of_lt_of_le k.isLt hηn⟩)) :
    restrictVField η hηn X ∈
      HclassVF10 (W4.prefixWeight (η + 1) Λ).recip
        ((W4.prefixWeight (η + 1) Λ).recip k) := by
  intro j
  have hk_n : k.val < n := lt_of_lt_of_le k.isLt hηn
  have hj_n : j.val < n := lt_of_lt_of_le j.isLt hηn
  have hcf : (restrictVField η hηn X).coeff j =
      X.coeff ⟨j.val, hj_n⟩ ∘ restrictEmbed n η := rfl
  have hrec_k : (W4.prefixWeight (η + 1) Λ).recip k = Λ.recip ⟨k.val, hk_n⟩ := by
    rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
      W4.prefixWeight_apply_of_lt Λ k hk_n]
  have hrec_j : (W4.prefixWeight (η + 1) Λ).recip j = Λ.recip ⟨j.val, hj_n⟩ := by
    rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
      W4.prefixWeight_apply_of_lt Λ j hj_n]
  rw [hcf, hrec_k, hrec_j]
  exact HclassFn_restrict hηn Λ (hX ⟨j.val, hj_n⟩)

private theorem restrictWord_tail {n : ℕ} (η : ℕ) (w : Word n) :
    (restrictWord η w).tail = restrictWord η w.tail := by
  cases w <;> simp [restrictWord]

private theorem isOrdered_restrictWord {n : ℕ} {η : ℕ} {w : Word n}
    (hw_lt : ∀ x ∈ w, x.1.val < η + 1) (hord : w.IsOrdered) :
    (restrictWord η w).IsOrdered := by
  unfold Word.IsOrdered at hord ⊢
  induction w with
  | nil => simp [restrictWord]
  | cons a rest ih =>
    simp only [restrictWord, _root_.List.map_cons, _root_.List.pairwise_cons] at hord ⊢
    have ha : a.1.val < η + 1 := hw_lt a (by simp)
    have hrest : ∀ x ∈ rest, x.1.val < η + 1 := fun x hx => hw_lt x (by simp [hx])
    refine ⟨?_, ih hrest hord.2⟩
    intro y hy
    rcases _root_.List.mem_map.mp hy with ⟨z, hz, rfl⟩
    rcases _root_.List.mem_map.mp hz with ⟨b, hb, rfl⟩
    have hb_lt : b.1.val < η + 1 := hrest b hb
    have hab := hord.1 b.1 (_root_.List.mem_map.mpr ⟨b, hb, rfl⟩)
    simp only [ha, ↓reduceDIte, hb_lt]
    exact hab

private theorem countIdx_restrictWord {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n) {w : Word n}
    (hw_lt : ∀ x ∈ w, x.1.val < η + 1) (j : Fin (η + 1)) :
    (restrictWord η w).countIdx j = w.countIdx ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩ := by
  unfold Word.countIdx
  induction w with
  | nil => simp [restrictWord]
  | cons a rest ih =>
    have ha : a.1.val < η + 1 := hw_lt a (by simp)
    have hrest : ∀ x ∈ rest, x.1.val < η + 1 := fun x hx => hw_lt x (by simp [hx])
    have hcons : restrictWord η (a :: rest) = (⟨a.1.val, ha⟩, a.2) :: restrictWord η rest := by
      simp only [restrictWord, _root_.List.map_cons, ha, ↓reduceDIte]
    rw [hcons, _root_.List.filter_cons, _root_.List.filter_cons]
    by_cases heq : a.1 = ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩
    · have h1 : decide ((⟨a.1.val, ha⟩ : Fin (η + 1)) = j) = true :=
        decide_eq_true (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
      have h2 : decide (a.1 = ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩) = true := decide_eq_true heq
      rw [h1, h2]
      simp [ih hrest]
    · have h1 : decide ((⟨a.1.val, ha⟩ : Fin (η + 1)) = j) = false :=
        decide_eq_false (fun h => heq (Fin.ext (congrArg (Fin.val : Fin (η + 1) → ℕ) h)))
      have h2 : decide (a.1 = ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩) = false := decide_eq_false heq
      rw [h1, h2]
      simp [ih hrest]

private theorem isStepWord_restrictWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    {k : Fin (η + 1)} {w : Word n}
    (hw : w.IsStepWord p ⟨k.val, lt_of_lt_of_le k.isLt hηn⟩) :
    (restrictWord η w).IsStepWord p k := by
  refine ⟨by simp [restrictWord, hw.1], fun y hy => ?_⟩
  rcases _root_.List.mem_map.mp hy with ⟨x, hx, rfl⟩
  have hxr := hw.2 x hx
  have hx_lt : x.1.val < η + 1 := lt_of_le_of_lt hxr.2 k.isLt
  simp only [hx_lt, ↓reduceDIte]
  exact hxr

private theorem lowerWeightSum_restrictWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    (c : Fin n → ℝ) (k : Fin (η + 1)) {w : Word n}
    (hw_lt : ∀ x ∈ w, x.1.val < η + 1) :
    (restrictWord η w).lowerWeightSum p k (fun j => c ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩) =
      w.lowerWeightSum p ⟨k.val, lt_of_lt_of_le k.isLt hηn⟩ c := by
  unfold Word.lowerWeightSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < η + 1)]
  have htail0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < η + 1),
      if p + 1 ≤ i.val ∧ i.val < k.val then (w.countIdx i : ℝ) / c i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : ¬ i.val < η + 1 := (Finset.mem_filter.mp hi).2
    have hik : ¬ (p + 1 ≤ i.val ∧ i.val < k.val) := fun h => hni (lt_trans h.2 k.isLt)
    split_ifs
    rfl
  rw [htail0, add_zero]
  refine Finset.sum_bij (fun (j : Fin (η + 1)) _ => ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩)
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro i hi
    exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    dsimp only
    rw [countIdx_restrictWord hηn hw_lt j]

private theorem isAdmissible_restrictWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    (c : Fin n → ℝ) {k : Fin (η + 1)} {w : Word n}
    (hadm : w.IsAdmissible p ⟨k.val, lt_of_lt_of_le k.isLt hηn⟩ c) :
    (restrictWord η w).IsAdmissible p k (fun j => c ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩) := by
  have hw_lt : ∀ x ∈ w, x.1.val < η + 1 := fun x hx => lt_of_le_of_lt (hadm.1.2 x hx).2 k.isLt
  refine ⟨isStepWord_restrictWord hηn hadm.1, ?_, ?_⟩
  · rw [countIdx_restrictWord hηn hw_lt k]
    exact hadm.2.1
  · rw [lowerWeightSum_restrictWord hηn c k hw_lt]
    exact hadm.2.2

private theorem cVal_restrictWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    (c : Fin n → ℝ) {k : Fin (η + 1)} {w : Word n}
    (hw_lt : ∀ x ∈ w, x.1.val < η + 1) :
    (restrictWord η w).cVal p k (fun j => c ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩) =
      w.cVal p ⟨k.val, lt_of_lt_of_le k.isLt hηn⟩ c := by
  unfold Word.cVal
  rw [countIdx_restrictWord hηn hw_lt k, lowerWeightSum_restrictWord hηn c k hw_lt]

private theorem realize_restrictWord {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    (L : Fin n → VField n) {w : Word n} (hw_lt : ∀ x ∈ w, x.1.val < η + 1) :
    Word.realize (fun j : Fin (η + 1) => restrictVField η hηn (L ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩))
        (restrictWord η w) =
      (Word.realize L w).map (restrictCVField η hηn) := by
  induction w with
  | nil => simp [restrictWord, Word.realize]
  | cons a rest ih =>
    have ha : a.1.val < η + 1 := hw_lt a (by simp)
    have hrest : ∀ x ∈ rest, x.1.val < η + 1 := fun x hx => hw_lt x (by simp [hx])
    simp only [restrictWord, _root_.List.map_cons, ha, ↓reduceDIte, Word.realize_cons]
    congr 1
    · cases a.2 <;> simp [restrictCVField, CVField.ofHol, CVField.ofBar, restrictVField_zero]
    · exact ih hrest

private theorem isOrdered_liftWord {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n) {w : Word (η + 1)}
    (hord : w.IsOrdered) : (liftWord η hηn w).IsOrdered := by
  unfold Word.IsOrdered at hord ⊢
  induction w with
  | nil => simp [liftWord]
  | cons a rest ih =>
    simp only [liftWord, _root_.List.map_cons, _root_.List.pairwise_cons] at hord ⊢
    refine ⟨?_, ih hord.2⟩
    intro y hy
    rcases _root_.List.mem_map.mp hy with ⟨z, hz, rfl⟩
    rcases _root_.List.mem_map.mp hz with ⟨b, hb, rfl⟩
    exact hord.1 b.1 (_root_.List.mem_map.mpr ⟨b, hb, rfl⟩)

private theorem countIdx_liftWord {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n) (w : Word (η + 1))
    (i : Fin n) :
    (liftWord η hηn w).countIdx i =
      if hi : i.val < η + 1 then w.countIdx ⟨i.val, hi⟩ else 0 := by
  unfold Word.countIdx
  induction w with
  | nil => simp [liftWord]
  | cons a rest ih =>
    by_cases hi : i.val < η + 1
    · by_cases heq : a.1 = ⟨i.val, hi⟩
      · simp only [liftWord, _root_.List.map_cons, _root_.List.filter_cons, hi, ↓reduceDIte,
          heq, decide_true]
        have ih' := ih
        simp only [hi, ↓reduceDIte] at ih'
        exact congrArg Nat.succ ih'
      · have heq' : (⟨a.1.val, lt_of_lt_of_le a.1.isLt hηn⟩ : Fin n) ≠ i :=
          fun h => heq (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        simp only [liftWord, _root_.List.map_cons, _root_.List.filter_cons, hi, ↓reduceDIte,
          heq, heq', decide_false]
        have ih' := ih
        simp only [hi, ↓reduceDIte] at ih'
        exact ih'
    · have hne : (⟨a.1.val, lt_of_lt_of_le a.1.isLt hηn⟩ : Fin n) ≠ i := by
        intro h
        apply hi
        rw [← congrArg (Fin.val : Fin n → ℕ) h]
        exact a.1.isLt
      simp only [liftWord, _root_.List.map_cons, _root_.List.filter_cons, hi, ↓reduceDIte,
        hne, decide_false]
      have ih' := ih
      simp only [hi, ↓reduceDIte] at ih'
      exact ih'

private theorem isStepWord_liftWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n) (hη_lt : η < η + 1)
    (hη_n : η < n) {w : Word (η + 1)} (hw : w.IsStepWord p ⟨η, hη_lt⟩) :
    (liftWord η hηn w).IsStepWord p ⟨η, hη_n⟩ := by
  refine ⟨by simp [liftWord, hw.1], fun y hy => ?_⟩
  rcases _root_.List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hw.2 x hx

private theorem lowerWeightSum_liftWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    (hη_lt : η < η + 1) (hη_n : η < n) (Λ : Weight n) (w : Word (η + 1)) :
    (liftWord η hηn w).lowerWeightSum p ⟨η, hη_n⟩ Λ.toRealTuple =
      w.lowerWeightSum p ⟨η, hη_lt⟩ (W4.prefixWeight (η + 1) Λ).toRealTuple := by
  unfold Word.lowerWeightSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < η + 1)]
  have htail0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < η + 1),
      if p + 1 ≤ i.val ∧ i.val < η then ((liftWord η hηn w).countIdx i : ℝ) / Λ.toRealTuple i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : ¬ i.val < η + 1 := (Finset.mem_filter.mp hi).2
    have hbad : ¬ (p + 1 ≤ i.val ∧ i.val < η) := fun h => hni (Nat.lt_succ_of_lt h.2)
    split_ifs
    rfl
  rw [htail0, add_zero]
  symm
  refine Finset.sum_bij (fun (j : Fin (η + 1)) _ => ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩)
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro i hi
    exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    have hj_n : j.val < n := lt_of_lt_of_le j.isLt hηn
    dsimp only
    rw [countIdx_liftWord hηn w ⟨j.val, hj_n⟩]
    simp only [j.isLt, ↓reduceDIte, Weight.toRealTuple, Weight.recip_apply,
      W4.prefixWeight_apply_of_lt Λ j hj_n]

private theorem isAdmissible_liftWord {n : ℕ} {η p : ℕ} (hηn : η + 1 ≤ n)
    (hη_lt : η < η + 1) (hη_n : η < n) (Λ : Weight n) {w : Word (η + 1)}
    (hadm : w.IsAdmissible p ⟨η, hη_lt⟩ (W4.prefixWeight (η + 1) Λ).toRealTuple) :
    (liftWord η hηn w).IsAdmissible p ⟨η, hη_n⟩ Λ.toRealTuple := by
  refine ⟨isStepWord_liftWord hηn hη_lt hη_n hadm.1, ?_, ?_⟩
  · rw [countIdx_liftWord hηn w ⟨η, hη_n⟩]
    simp only [hη_lt, ↓reduceDIte]
    exact hadm.2.1
  · rw [lowerWeightSum_liftWord hηn hη_lt hη_n Λ w]
    exact hadm.2.2

private theorem realizeWith_liftWord {n : ℕ} {η : ℕ} (hηn : η + 1 ≤ n)
    (hη_lt : η < η + 1) (hη_n : η < n)
    (L : Fin n → VField n) (X : VField n) (w : Word (η + 1)) :
    Word.realizeWith (fun j : Fin (η + 1) => restrictVField η hηn (L ⟨j.val, lt_of_lt_of_le j.isLt hηn⟩))
        ⟨η, hη_lt⟩ (restrictVField η hηn X) w =
      (Word.realizeWith L ⟨η, hη_n⟩ X (liftWord η hηn w)).map (restrictCVField η hηn) := by
  unfold Word.realizeWith
  induction w with
  | nil => simp [liftWord, Word.realize]
  | cons a rest ih =>
    simp only [liftWord, _root_.List.map_cons, Word.realize_cons]
    refine congrArg₂ _root_.List.cons ?_ ih
    by_cases ha : a.1 = ⟨η, hη_lt⟩
    · cases a.2 <;>
        simp [ha, Function.update_self, restrictCVField, CVField.ofHol, CVField.ofBar,
          restrictVField_zero]
    · have ha' : (⟨a.1.val, lt_of_lt_of_le a.1.isLt hηn⟩ : Fin n) ≠ ⟨η, hη_n⟩ :=
        fun h => ha (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      cases a.2 <;>
        simp [ha, ha', Function.update_of_ne, restrictCVField, CVField.ofHol, CVField.ofBar,
          restrictVField_zero]

private theorem restrictData_satisfiesTOn {n : ℕ} {η p μ : ℕ} (hηn : η + 1 ≤ n)
    (hη_pos : 0 < η + 1) (B' : BoundarySystem n Set.univ 0 p η)
    (hTan : ∀ k : Fin n, 1 ≤ k.val → k.val < η →
      ∀ j : Fin n, η + 1 ≤ j.val → ∀ w : Cn n, B'.L k w j = 0)
    (hμ : μ ≤ η)
    {X : VField n} (hXT : B'.toBoundaryData.SatisfiesTOn p μ B'.hn Set.univ X)
    (hXtan : IsTangentialVField η X) :
    (restrictData η hηn B'.toBoundaryData).SatisfiesTOn p μ hη_pos Set.univ
      (restrictVField η hηn X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ζ' _
    have hsm : ContDiffOn ℝ ∞ (cplx B'.r1) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth
    have hdiff : DifferentiableAt ℝ (cplx B'.r1) (restrictEmbed n η ζ') :=
      (hsm.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    change (restrictVField η hηn X).apply (cplx B'.r1 ∘ restrictEmbed n η) ζ' = 0
    rw [restrictVField_apply hηn hXtan hdiff]
    exact hXT.1 (restrictEmbed n η ζ') (Set.mem_univ _)
  · intro j hj1 hjp ζ' _
    have hj_n : j.val < n := lt_of_lt_of_le j.isLt hηn
    have hj_η : j.val < η := lt_of_le_of_lt hjp B'.hpv
    have hj_tan : IsTangentialVField η (B'.L ⟨j.val, hj_n⟩) :=
      hTan ⟨j.val, hj_n⟩ hj1 hj_η
    have hsm : ContDiffOn ℝ 2 (cplx B'.r1) Set.univ :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth).of_le (by simp)
    change CVField.ddbar (cplx B'.r1 ∘ restrictEmbed n η)
        (CVField.ofHol (restrictVField η hηn X))
        (CVField.ofBar (restrictVField η hηn (B'.L ⟨j.val, hj_n⟩))) ζ' = 0
    rw [restrictVField_ddbar hηn hXtan hj_tan hsm]
    exact hXT.2.1 ⟨j.val, hj_n⟩ hj1 hjp (restrictEmbed n η ζ') (Set.mem_univ _)
  · intro k hk1 hkμ ζ' _
    have hk_n : k.val < n := lt_of_lt_of_le k.isLt hηn
    have hk_η : k.val < η := lt_of_lt_of_le hkμ hμ
    have hsm : ContDiffOn ℝ ∞ (cplx (B'.r ⟨k.val, hk_n⟩)) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (B'.rk_smooth ⟨k.val, hk_n⟩ hk1 hk_η)
    have hdiff : DifferentiableAt ℝ (cplx (B'.r ⟨k.val, hk_n⟩)) (restrictEmbed n η ζ') :=
      (hsm.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    change (restrictVField η hηn X).apply (cplx (B'.r ⟨k.val, hk_n⟩) ∘ restrictEmbed n η) ζ' = 0
    rw [restrictVField_apply hηn hXtan hdiff]
    exact hXT.2.2 ⟨k.val, hk_n⟩ hk1 hkμ (restrictEmbed n η ζ') (Set.mem_univ _)

/-- [c84:aux:W3-restriction] If `ℬ'` on `ℂⁿ` (`η + 2 ≤ n`) satisfies `(T1)`–`(T6)` at level `v = η`
with weight `Λ` and its fields `L'_2, …, L'_η` are tangent to `ℂ^{η+1} = {w_{η+2} = ⋯ = w_n = 0}`,
then the restricted system `ℬ^♭ = {ρ_k ∘ ι; L'_k|_{ℂ^{η+1}}}` along the coordinate inclusion
`ι : ℂ^{η+1} → ℂⁿ` satisfies `(T1)`–`(T6)` on `ℂ^{η+1}` with `v = η`, `n = η + 1`, and weight
`Λ^♭ = (λ_1, …, λ_{η+1})`. -/
theorem restriction {n p η : ℕ} (hηn : η + 2 ≤ n)
    {B' : BoundarySystem n Set.univ 0 p η} {Λ : Weight n}
    (h : W4.Thm61Hyp p η Λ B')
    (hTan : ∀ k : Fin n, 1 ≤ k.val → k.val < η →
      ∀ j : Fin n, η + 1 ≤ j.val → ∀ w : Cn n, B'.L k w j = 0) :
    let ι : Cn (η + 1) → Cn n :=
      fun ζ' => Cn.mk fun j => if hj : j.val < η + 1 then ζ' ⟨j.val, hj⟩ else 0
    ∃ Bflat : BoundarySystem (η + 1) Set.univ 0 p η,
      (∀ (k : Fin (η + 1)) (ζ' : Cn (η + 1)),
        Bflat.r k ζ' = B'.r ⟨k.val, by omega⟩ (ι ζ')) ∧
      (∀ k : Fin (η + 1), 1 ≤ k.val → k.val < η →
        ∀ (ζ' : Cn (η + 1)) (j : Fin (η + 1)),
          Bflat.L k ζ' j = B'.L ⟨k.val, by omega⟩ (ι ζ') ⟨j.val, by omega⟩) ∧
      W4.Thm61Hyp p η (W4.prefixWeight (η + 1) Λ) Bflat := by
  intro ι
  have hη1n : η + 1 ≤ n := by omega
  have hι_eq : ι = restrictEmbed n η := rfl
  let Λflat : Weight (η + 1) := W4.prefixWeight (η + 1) Λ
  let Dflat : BoundaryData (η + 1) := restrictData η hη1n B'.toBoundaryData
  -- Step 1: Chain rule and list restriction along `ι` for tangential smooth vector fields.
  have step1 :
      (∀ X : VField n, IsTangentialVField η X →
        ∀ f : Cn n → ℂ, ContDiffOn ℝ ∞ f Set.univ →
          ∀ ζ' : Cn (η + 1),
            (restrictVField η hη1n X).apply (f ∘ ι) ζ' = X.apply f (ι ζ')) ∧
      (∀ X Y : VField n, IsTangentialVField η X → IsTangentialVField η Y →
        ∀ f : Cn n → ℂ, ContDiffOn ℝ 2 f Set.univ →
          ∀ ζ' : Cn (η + 1),
            CVField.ddbar (f ∘ ι)
              (CVField.ofHol (restrictVField η hη1n X))
              (CVField.ofBar (restrictVField η hη1n Y)) ζ' =
              CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) (ι ζ')) ∧
      (∀ f : Cn n → ℂ, ContDiffOn ℝ ∞ f Set.univ →
        ∀ Ls : _root_.List (CVField n),
          (∀ Z ∈ Ls, Z.SmoothOn Set.univ ∧
            IsTangentialVField η Z.hol ∧ IsTangentialVField η Z.bar) →
          ∀ ζ' : Cn (η + 1),
            evalListD (f ∘ ι) (Ls.map (restrictCVField η hη1n)) ζ' =
              evalListD f Ls (ι ζ')) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX f hf ζ'
      have hd : DifferentiableAt ℝ f (restrictEmbed n η ζ') :=
        (hf.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
      exact restrictVField_apply hη1n hX hd
    · intro X Y hX hY f hf ζ'
      exact restrictVField_ddbar hη1n hX hY hf ζ'
    · intro f hf Ls hLs ζ'
      exact evalListD_map_restrictCVField hη1n hf Ls.length Ls rfl hLs ζ'
  -- Step 2: (T2), (T3), (T6) and weight properties for `Λflat` and `Dflat`.
  have step2 :
      Λflat.InGammaNV (η + 1) ∧
      IsStandardWeight p Λflat ∧
      HypW p Λflat ∧
      (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) ∈
        HclassFn Λflat.recip (Λflat.recip ⟨0, Nat.zero_lt_succ η⟩) ∧
        (∀ k : Fin (η + 1), p + 1 ≤ k.val → k.val < η →
          cplx (Dflat.r k) ∈ HclassFn Λflat.recip (Λflat.recip k)) ∧
        (∀ i : Fin (η + 1), 1 ≤ i.val → i.val < η →
          Dflat.L i ∈ HclassVF10 Λflat.recip (Λflat.recip i))) ∧
      (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) ∈ Aclass Λflat.recip 1 ∧
        (∀ k : Fin (η + 1), p + 1 ≤ k.val → k.val < η →
          cplx (Dflat.r k) ∈ Aclass Λflat.recip (Λflat.recip k))) ∧
      Normalized p η Dflat ∧
      IsPshOn Set.univ (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) := by
    have hGamma : Λflat.InGammaNV (η + 1) := by
      intro i j hi hj
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [hij]
    have hStd : IsStandardWeight p Λflat := by
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · exact W4.prefixWeight_isFinite_of_ne_top (Nat.zero_lt_succ η) hη1n
          (h.isStandard.isFinite ⟨η, by omega⟩)
      · intro hn0
        dsimp only [Λflat]
        rw [W4.prefixWeight_apply_of_lt Λ ⟨0, hn0⟩ B'.hn]
        exact h.isStandard.hasBaseWeights.1 B'.hn
      · intro j hj1 hjp
        dsimp only [Λflat]
        rw [W4.prefixWeight_apply_of_lt Λ j (lt_of_lt_of_le j.isLt hη1n)]
        exact h.isStandard.hasBaseWeights.2 ⟨j.val, lt_of_lt_of_le j.isLt hη1n⟩ hj1 hjp
      · intro j hj
        dsimp only [Λflat]
        rw [W4.prefixWeight_apply_of_lt Λ j (lt_of_lt_of_le j.isLt hη1n)]
        exact h.isStandard.three_le hj
    have hW_flat : HypW p Λflat :=
      HypW.of_hasBaseWeights (by have := B'.hpv; omega) hStd.hasBaseWeights (fun j hj => hStd.three_le hj)
    obtain ⟨hr1_H, hrk_H, hL_H⟩ := (isHomogRelativeTo_univ_iff Λ B').mp h.isHomog.2
    have h_r1_H : cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) ∈
        HclassFn Λflat.recip (Λflat.recip ⟨0, Nat.zero_lt_succ η⟩) := by
      have hfn : cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) = cplx B'.r1 ∘ restrictEmbed n η := rfl
      have hrec : Λflat.recip ⟨0, Nat.zero_lt_succ η⟩ = Λ.recip ⟨0, B'.hn⟩ := by
        dsimp only [Λflat]
        rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
          W4.prefixWeight_apply_of_lt Λ ⟨0, Nat.zero_lt_succ η⟩ B'.hn]
      rw [hfn, hrec]
      exact HclassFn_restrict hη1n Λ hr1_H
    have h_rk_H : ∀ k : Fin (η + 1), p + 1 ≤ k.val → k.val < η →
        cplx (Dflat.r k) ∈ HclassFn Λflat.recip (Λflat.recip k) := by
      intro k hk1 hkη
      have hfn : cplx (Dflat.r k) =
          cplx (B'.r ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩) ∘ restrictEmbed n η := rfl
      have hrec : Λflat.recip k = Λ.recip ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩ := by
        dsimp only [Λflat]
        rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
          W4.prefixWeight_apply_of_lt Λ k (lt_of_lt_of_le k.isLt hη1n)]
      rw [hfn, hrec]
      exact HclassFn_restrict hη1n Λ (hrk_H ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩ hk1 hkη)
    have h_L_H : ∀ i : Fin (η + 1), 1 ≤ i.val → i.val < η →
        Dflat.L i ∈ HclassVF10 Λflat.recip (Λflat.recip i) := by
      intro i hi1 hiη j
      have hi_n : i.val < n := lt_of_lt_of_le i.isLt hη1n
      have hj_n : j.val < n := lt_of_lt_of_le j.isLt hη1n
      have hcf : (Dflat.L i).coeff j =
          (B'.L ⟨i.val, hi_n⟩).coeff ⟨j.val, hj_n⟩ ∘ restrictEmbed n η := rfl
      have hrec_i : Λflat.recip i = Λ.recip ⟨i.val, hi_n⟩ := by
        dsimp only [Λflat]
        rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
          W4.prefixWeight_apply_of_lt Λ i hi_n]
      have hrec_j : Λflat.recip j = Λ.recip ⟨j.val, hj_n⟩ := by
        dsimp only [Λflat]
        rw [Weight.recip_apply, Weight.recip_apply, Weight.val_eq_coe, Weight.val_eq_coe,
          W4.prefixWeight_apply_of_lt Λ j hj_n]
      rw [hcf, hrec_i, hrec_j]
      exact HclassFn_restrict hη1n Λ (hL_H ⟨i.val, hi_n⟩ hi1 hiη ⟨j.val, hj_n⟩)
    have h_r1_A : cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) ∈ Aclass Λflat.recip 1 := by
      have hrec1 : Λflat.recip ⟨0, Nat.zero_lt_succ η⟩ = 1 := hW_flat.recip_zero (Nat.zero_lt_succ η)
      rw [← hrec1]
      exact ((Aclass.basic Λflat).2.2.2.2.1).2.1 _ h_r1_H
    have h_rk_A : ∀ k : Fin (η + 1), p + 1 ≤ k.val → k.val < η →
        cplx (Dflat.r k) ∈ Aclass Λflat.recip (Λflat.recip k) := by
      intro k hk1 hkη
      exact ((Aclass.basic Λflat).2.2.2.2.1).2.1 _ (h_rk_H k hk1 hkη)
    have hNorm_flat : Normalized p η Dflat := by
      obtain ⟨W⟩ := h.isNormalized
      rw [normalized_iff]
      refine ⟨W.hpv, Nat.le_succ η, fun i => restrictPoly n η (W.f ⟨i.val, lt_of_lt_of_le i.isLt hη1n⟩),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hiη
        exact withoutPureTerms_restrictPoly hη1n
          (W.noPure ⟨i.val, lt_of_lt_of_le i.isLt hη1n⟩ hiη)
      · intro i hip
        exact dependsOnZFrom_restrictPoly hη1n
          (W.dep_base ⟨i.val, lt_of_lt_of_le i.isLt hη1n⟩ hip)
      · intro k hk1 hkη
        exact dependsOnZFrom_restrictPoly hη1n
          (W.dep_rk ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩ hk1 hkη)
      · intro k hk1 hkη ζ'
        change cplx (B'.r ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩) (restrictEmbed n η ζ') =
          ((2 * (ζ' k).re : ℝ) : ℂ) +
            Poly.toFn (restrictPoly n η (W.f ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩)) ζ'
        rw [W.eq_rk ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩ hk1 hkη (restrictEmbed n η ζ'),
          toFn_restrictPoly n η (W.f ⟨k.val, lt_of_lt_of_le k.isLt hη1n⟩) ζ']
        simp only [restrictEmbed, k.isLt, ↓reduceDIte]
      · intro ζ'
        have h0_lt : (0 : ℕ) < η + 1 := Nat.zero_lt_succ η
        have hj_lt : ∀ j : Fin p, j.val + 1 < η + 1 := fun j => by
          have := W.hpv; have := j.isLt; omega
        have h_lhs : cplx (Dflat.r ⟨0, by omega⟩) ζ' =
            cplx (B'.r ⟨0, by have := W.hpv; have := W.hvn; omega⟩) (restrictEmbed n η ζ') := rfl
        have h_r1 := W.eq_r1 (restrictEmbed n η ζ')
        have hι0 : restrictEmbed n η ζ' ⟨0, by have := W.hpv; have := W.hvn; omega⟩ =
            ζ' ⟨0, by omega⟩ := by
          simp only [restrictEmbed, h0_lt, ↓reduceDIte]
        have hιj : ∀ j : Fin p,
            restrictEmbed n η ζ' ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ =
              ζ' ⟨j.val + 1, by have := W.hpv; have := j.isLt; omega⟩ := fun j => by
          simp only [restrictEmbed, hj_lt j, ↓reduceDIte]
        have hsum1 : (∑ j : Fin p,
              ‖restrictEmbed n η ζ' ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩‖ ^ 2) =
            ∑ j : Fin p, ‖ζ' ⟨j.val + 1, by have := W.hpv; have := j.isLt; omega⟩‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hιj j]
        have hf0 : Poly.toFn (W.f ⟨0, by have := W.hpv; have := W.hvn; omega⟩)
              (restrictEmbed n η ζ') =
            Poly.toFn (restrictPoly n η (W.f ⟨0, lt_of_lt_of_le h0_lt hη1n⟩)) ζ' :=
          (toFn_restrictPoly n η _ ζ').symm
        have hsum2 : (∑ j : Fin p,
              ((2 * (restrictEmbed n η ζ' ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ *
                Poly.toFn (W.f ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩)
                  (restrictEmbed n η ζ')).re : ℝ) : ℂ)) =
            ∑ j : Fin p,
              ((2 * (ζ' ⟨j.val + 1, by have := W.hpv; have := j.isLt; omega⟩ *
                Poly.toFn (restrictPoly n η (W.f ⟨j.val + 1, lt_of_lt_of_le (hj_lt j) hη1n⟩))
                  ζ').re : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hιj j, ← toFn_restrictPoly n η _ ζ']
        rw [h_lhs, h_r1, hι0, hsum1, hf0, hsum2]
    have hPsh_flat : IsPshOn Set.univ (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) := by
      have hpsh := Catlin.Cited.w4PshRestriction_headTail_univ hη1n h.isPsh (0 : Cn (n - (η + 1)))
      have heq : Dflat.r ⟨0, Nat.zero_lt_succ η⟩ = fun u : Cn (η + 1) =>
          B'.r1 (Cn.mk fun k : Fin n =>
            if hk : k.val < η + 1 then u ⟨k.val, hk⟩
            else (0 : Cn (n - (η + 1))) ⟨k.val - (η + 1), by have := k.isLt; omega⟩) := by
        funext u
        change B'.r1 (restrictEmbed n η u) = _
        exact congrArg B'.r1 (Cn.ext fun k => by
          by_cases hk : k.val < η + 1
          · simp only [restrictEmbed, hk, ↓reduceDIte]
          · simp only [restrictEmbed, hk, ↓reduceDIte, PiLp.zero_apply])
      rw [heq]
      exact hpsh
    exact ⟨hGamma, hStd, hW_flat, ⟨h_r1_H, h_rk_H, h_L_H⟩, ⟨h_r1_A, h_rk_A⟩, hNorm_flat, hPsh_flat⟩
  -- Step 3: Rank at `0` is `p` and base boundary system `Bflat_{p+1}` holds.
  have step3 :
      ∃ Bbase : BoundarySystem (η + 1) Set.univ 0 p (p + 1),
        Bbase.toBoundaryData = Dflat ∧
        commutatorMultitypeV Bbase = Λflat.prefixTuple (p + 1) := by
    rcases step2 with ⟨_, hStd, hW_flat, _, hAclass_data, _, _⟩
    obtain ⟨_, _, _, _, h_norm_dz, _⟩ :=
      normalForm h.hv B' Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized h.commutator_eq h.isPsh
    have hdz0_one : ∀ ζ' : Cn (η + 1),
        dz ⟨0, Nat.zero_lt_succ η⟩ (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) ζ' = 1 := by
      intro ζ'
      have hι_fd := restrictEmbed_hasFDerivAt n η ζ'
      have hf_diff : DifferentiableAt ℝ (cplx B'.r1) (restrictEmbed n η ζ') :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
      have hfn : cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) = cplx B'.r1 ∘ restrictEmbed n η := rfl
      rw [hfn, dz_comp_holomorphic hf_diff hι_fd.differentiableAt ⟨0, Nat.zero_lt_succ η⟩]
      have hterm : ∀ k : Fin n,
          dz k (cplx B'.r1) (restrictEmbed n η ζ') *
              dz ⟨0, Nat.zero_lt_succ η⟩ (fun y => restrictEmbed n η y k) ζ' =
            if k = ⟨0, B'.hn⟩ then dz ⟨0, B'.hn⟩ (cplx B'.r1) (restrictEmbed n η ζ') else 0 := by
        intro k
        by_cases hk0 : k = ⟨0, B'.hn⟩
        · subst hk0
          have hcoord : (fun y : Cn (η + 1) => restrictEmbed n η y ⟨0, B'.hn⟩) =
              fun y => y ⟨0, Nat.zero_lt_succ η⟩ := by
            funext y
            simp only [restrictEmbed, Nat.zero_lt_succ η, ↓reduceDIte]
          rw [hcoord, dz_coord]
          simp
        · have hk_ne_0 : k.val ≠ 0 := fun h0 => hk0 (Fin.ext h0)
          by_cases hk_lt : k.val < η + 1
          · have hcoord : (fun y : Cn (η + 1) => restrictEmbed n η y k) =
                fun y => y ⟨k.val, hk_lt⟩ := by
              funext y
              simp only [restrictEmbed, hk_lt, ↓reduceDIte]
            rw [hcoord, dz_coord]
            simp only [Fin.ext_iff, hk_ne_0, ↓reduceIte, mul_zero]
          · have hcoord : (fun y : Cn (η + 1) => restrictEmbed n η y k) = fun _ => 0 := by
              funext y
              simp only [restrictEmbed, hk_lt, ↓reduceDIte]
            rw [hcoord]
            have hdz_c : dz ⟨0, Nat.zero_lt_succ η⟩ (fun _ : Cn (η + 1) => (0 : ℂ)) ζ' = 0 :=
              dzDir_const _ 0 ζ'
            rw [hdz_c, mul_zero]
            simp only [Fin.ext_iff, hk_ne_0, ↓reduceIte]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact h_norm_dz.1 (restrictEmbed n η ζ')
    have hr1_def_flat : IsLocalDefining Set.univ (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) := by
      have hr_sm : ContDiffOn ℝ ∞ (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) Set.univ := by
        change ContDiffOn ℝ ∞ (B'.r1 ∘ restrictEmbed n η) Set.univ
        exact B'.r1_def.smooth.comp (restrictEmbed_contDiffOn n η) (Set.mapsTo_univ _ _)
      refine ⟨isOpen_univ, hr_sm, ?_⟩
      intro ζ' _ hfd0
      have hr_diff : DifferentiableAt ℝ (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) ζ' :=
        (hr_sm.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
      have hc_fd : HasFDerivAt (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) (0 : Cn (η + 1) →L[ℝ] ℂ) ζ' := by
        have h0 : HasFDerivAt (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) (0 : Cn (η + 1) →L[ℝ] ℝ) ζ' :=
          hfd0 ▸ hr_diff.hasFDerivAt
        have hcomp : HasFDerivAt (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩))
            (Complex.ofRealCLM.comp (0 : Cn (η + 1) →L[ℝ] ℝ)) ζ' :=
          Complex.ofRealCLM.hasFDerivAt.comp ζ' h0
        rwa [ContinuousLinearMap.comp_zero] at hcomp
      have hdz0 : dz ⟨0, Nat.zero_lt_succ η⟩ (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) ζ' = 0 := by
        rw [dz, dzDir, hc_fd.fderiv]
        simp
      rw [hdz0_one ζ'] at hdz0
      exact one_ne_zero hdz0
    have hr1_zero_flat : Dflat.r ⟨0, Nat.zero_lt_succ η⟩ 0 = 0 := by
      change B'.r ⟨0, B'.hn⟩ (restrictEmbed n η 0) = 0
      rw [restrictEmbed_zero]
      exact B'.r1_zero
    have hL_smooth_flat : ∀ j : Fin (η + 1), 1 ≤ j.val → j.val < p + 1 →
        ContDiffOn ℝ ∞ (Dflat.L j) Set.univ := by
      intro j hj1 hjp
      rw [VField.contDiffOn_iff_coeff]
      intro m
      have hjn : j.val < n := lt_of_lt_of_le j.isLt hη1n
      have hmn : m.val < n := lt_of_lt_of_le m.isLt hη1n
      have hjη : j.val < η := lt_of_lt_of_le hjp B'.hpv
      have hcf : (Dflat.L j).coeff m = (B'.L ⟨j.val, hjn⟩).coeff ⟨m.val, hmn⟩ ∘ restrictEmbed n η := rfl
      rw [hcf]
      exact (((VField.contDiffOn_iff_coeff (B'.L ⟨j.val, hjn⟩) Set.univ).mp
        (B'.Lj_smooth ⟨j.val, hjn⟩ hj1 hjη) ⟨m.val, hmn⟩)).comp
        (restrictEmbed_contDiffOn n η) (Set.mapsTo_univ _ _)
    have hbs1_tang_flat : ∀ j : Fin (η + 1), 1 ≤ j.val → j.val ≤ p →
        ∀ ζ' ∈ Set.univ, (Dflat.L j).apply (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) ζ' = 0 := by
      intro j hj1 hjp ζ' _
      have hjn : j.val < n := lt_of_lt_of_le j.isLt hη1n
      have hjη : j.val < η := lt_of_lt_of_le (Nat.lt_succ_of_le hjp) B'.hpv
      have htan_j : IsTangentialVField η (B'.L ⟨j.val, hjn⟩) := hTan ⟨j.val, hjn⟩ hj1 hjη
      have hsm_r1 : ContDiffOn ℝ ∞ (cplx B'.r1) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth
      have happ : (Dflat.L j).apply (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) ζ' =
          (B'.L ⟨j.val, hjn⟩).apply (cplx B'.r1) (ι ζ') :=
        step1.1 (B'.L ⟨j.val, hjn⟩) htan_j (cplx B'.r1) hsm_r1 ζ'
      rw [happ]
      exact B'.bs1_tang ⟨j.val, hjn⟩ hj1 hjp (ι ζ') (Set.mem_univ _)
    have hbs1_inv_flat : IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩))
          (CVField.ofHol (Dflat.L ⟨i.val + 1, by have := B'.hpv; have := i.isLt; omega⟩))
          (CVField.ofBar (Dflat.L ⟨j.val + 1, by have := B'.hpv; have := j.isLt; omega⟩)) 0).det := by
      have hmat : (Matrix.of fun (i j : Fin p) =>
          CVField.ddbar (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩))
            (CVField.ofHol (Dflat.L ⟨i.val + 1, by have := B'.hpv; have := i.isLt; omega⟩))
            (CVField.ofBar (Dflat.L ⟨j.val + 1, by have := B'.hpv; have := j.isLt; omega⟩)) 0) =
          Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx (B'.r ⟨0, B'.hn⟩))
              (CVField.ofHol (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; have := i.isLt; omega⟩))
              (CVField.ofBar (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; have := j.isLt; omega⟩)) 0 := by
        ext i j
        have hiη : i.val + 1 < η := lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) B'.hpv
        have hjη : j.val + 1 < η := lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) B'.hpv
        have htan_i : IsTangentialVField η (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; have := i.isLt; omega⟩) :=
          hTan ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; have := i.isLt; omega⟩ (by simp) hiη
        have htan_j : IsTangentialVField η (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; have := j.isLt; omega⟩) :=
          hTan ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; have := j.isLt; omega⟩ (by simp) hjη
        have hsm_r1 : ContDiffOn ℝ 2 (cplx B'.r1) Set.univ :=
          (Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth).of_le (by simp)
        have hdd := step1.2.1
          (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; have := i.isLt; omega⟩)
          (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; have := j.isLt; omega⟩)
          htan_i htan_j (cplx B'.r1) hsm_r1 0
        have hι0 : ι 0 = 0 := restrictEmbed_zero n η
        rw [hι0] at hdd
        exact hdd
      rw [hmat]
      exact B'.bs1_inv
    have hrank_flat : leviRank (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) 0 = p := by
      let L_spec : Fin p → VField (η + 1) :=
        fun j => Dflat.L ⟨j.val + 1, by have := B'.hpv; have := j.isLt; omega⟩
      have hL_spec_sm : ∀ j : Fin p, SmoothNear (L_spec j) 0 := fun j =>
        ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
          hL_smooth_flat ⟨j.val + 1, by have := B'.hpv; have := j.isLt; omega⟩
            (by dsimp; omega) (by dsimp; have := j.isLt; omega)⟩
      have hL_spec_tang : ∀ j : Fin p,
          (L_spec j).apply (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩)) =ᶠ[nhds 0] 0 := fun j =>
        Filter.Eventually.of_forall fun ζ' =>
          hbs1_tang_flat ⟨j.val + 1, by have := B'.hpv; have := j.isLt; omega⟩
            (by dsimp; omega) (by dsimp; have := j.isLt; omega) ζ' (Set.mem_univ ζ')
      have hG_unit : IsUnit (Matrix.of fun i j : Fin p =>
          CVField.ddbar (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩))
            (CVField.ofHol (L_spec i)) (CVField.ofBar (L_spec j)) 0) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr hbs1_inv_flat
      have hLB := leviBlock Λflat hW_flat (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) hAclass_data.1
        hr1_zero_flat (hr1_def_flat.dr_ne 0 (Set.mem_univ 0)) L_spec hL_spec_sm hL_spec_tang hG_unit
      exact hLB.2.2.2.2.2.2.2.2
    let Bbase : BoundarySystem (η + 1) Set.univ 0 p (p + 1) :=
      { toBoundaryData := Dflat
        hn := Nat.zero_lt_succ η
        hpv := le_rfl
        hvn := by have := B'.hpv; omega
        hz₀ := Set.mem_univ 0
        r1_def := hr1_def_flat
        r1_zero := hr1_zero_flat
        rank_eq := hrank_flat
        rk_smooth := fun k hk1 hkp => absurd hkp (by omega)
        Lj_smooth := hL_smooth_flat
        ck_pos := fun k hk1 hkp => absurd hkp (by omega)
        bs1_tang := hbs1_tang_flat
        bs1_inv := hbs1_inv_flat
        bs2_a := fun k hk1 hkp => absurd hkp (by omega)
        bs2_b := fun k hk1 hkp => absurd hkp (by omega)
        bs2_c := fun k hk1 hkp => absurd hkp (by omega)
        bs2_d := fun k hk1 hkp => absurd hkp (by omega)
        bs2_e := fun k hk1 hkp => absurd hkp (by omega) }
    refine ⟨Bbase, rfl, ?_⟩
    apply WeightTuple.ext
    intro i
    rw [commutatorMultitypeV_get,
      Weight.prefixTuple_get_of_lt Λflat i (by have := i.isLt; have := B'.hpv; omega)]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
      rw [hi_eq, commutatorEntry_zero]
      exact (hStd.hasBaseWeights.1 (Nat.zero_lt_succ η)).symm
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have hip : i.val ≤ p := Nat.lt_succ_iff.mp i.isLt
      rw [commutatorEntry_of_le_p Bbase hi1 hip]
      exact (hStd.hasBaseWeights.2 ⟨i.val, by have := B'.hpv; have := i.isLt; omega⟩ hi1 hip).symm
  -- Step 4: Inductive verification of (T1) and (T4) from `j = p + 1` to `η`.
  have step4 :
      ∃ Bflat : BoundarySystem (η + 1) Set.univ 0 p η,
        Bflat.toBoundaryData = Dflat ∧
        commutatorMultitypeV Bflat = Λflat.prefixTuple η := by
    rcases step2 with ⟨_, hStd_flat, hW_flat, _, hAclass_data, _, _⟩
    have hind : ∀ v : ℕ, p + 1 ≤ v → v ≤ η →
        ∃ Bv : BoundarySystem (η + 1) Set.univ 0 p v,
          Bv.toBoundaryData = Dflat ∧
          commutatorMultitypeV Bv = Λflat.prefixTuple v := by
      intro v hpv hvη
      induction v, hpv using Nat.le_induction with
      | base => exact step3
      | @succ v hpv ih =>
        rcases ih (Nat.le_of_succ_le hvη) with ⟨Bv, hBv_data, hBv_comm⟩
        have hv_lt : v < η := hvη
        have hv_lt1 : v < η + 1 := Nat.lt_succ_of_lt hv_lt
        have hv_n : v < n := lt_of_lt_of_le hv_lt1 hη1n
        let vIdx : Fin (η + 1) := ⟨v, hv_lt1⟩
        let vN : Fin n := ⟨v, hv_n⟩
        have hr_v_sm : ContDiffOn ℝ ∞ (Bv.toBoundaryData.r vIdx) Set.univ := by
          rw [hBv_data]
          change ContDiffOn ℝ ∞ (B'.r vN ∘ restrictEmbed n η) Set.univ
          exact (B'.rk_smooth vN hpv hv_lt).comp (restrictEmbed_contDiffOn n η)
            (Set.mapsTo_univ _ _)
        have hL_v_sm : ContDiffOn ℝ ∞ (Bv.toBoundaryData.L vIdx) Set.univ := by
          rw [hBv_data, VField.contDiffOn_iff_coeff]
          intro m
          have hm_n : m.val < n := lt_of_lt_of_le m.isLt hη1n
          have hcf : (Dflat.L vIdx).coeff m =
              (B'.L vN).coeff ⟨m.val, hm_n⟩ ∘ restrictEmbed n η := rfl
          rw [hcf]
          exact (((VField.contDiffOn_iff_coeff (B'.L vN) Set.univ).mp
            (B'.Lj_smooth vN (by dsimp [vN]; omega) hv_lt) ⟨m.val, hm_n⟩)).comp
            (restrictEmbed_contDiffOn n η) (Set.mapsTo_univ _ _)
        have h_v_a : Bv.toBoundaryData.SatisfiesTOn p v Bv.hn Set.univ (Bv.toBoundaryData.L vIdx) := by
          rw [hBv_data]
          exact restrictData_satisfiesTOn hη1n (Nat.zero_lt_succ η) B' hTan (le_of_lt hv_lt)
            (B'.bs2_a vN hpv hv_lt) (hTan vN (by dsimp [vN]; omega) hv_lt)
        have h_v_b : 3 ≤ (Bv.toBoundaryData.w vIdx).length ∧
            (Bv.toBoundaryData.w vIdx).IsOrdered ∧
            (Bv.toBoundaryData.w vIdx).IsAdmissible p vIdx Bv.toBoundaryData.c ∧
            (Bv.toBoundaryData.w vIdx).cVal p vIdx Bv.toBoundaryData.c = Bv.toBoundaryData.c vIdx ∧
            evalListD (cplx (Bv.toBoundaryData.r ⟨0, Bv.hn⟩))
              (Word.realize Bv.toBoundaryData.L (Bv.toBoundaryData.w vIdx)) 0 ≠ 0 := by
          obtain ⟨hlen, hord, hadm, hcval, hne⟩ := B'.bs2_b vN hpv hv_lt
          have hw_lt : ∀ x ∈ B'.w vN, x.1.val < η + 1 := fun x hx =>
            lt_of_le_of_lt (hadm.1.2 x hx).2 hv_lt1
          have hw_sm_tan : ∀ Z ∈ Word.realize B'.L (B'.w vN),
              Z.SmoothOn Set.univ ∧ IsTangentialVField η Z.hol ∧ IsTangentialVField η Z.bar := by
            intro Z hZ
            rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, isBar⟩, hmem, rfl⟩
            have hrange := hadm.1.2 ⟨idx, isBar⟩ hmem
            dsimp only at hrange
            have hidx_ge : 1 ≤ idx.val := by have := hrange.1; omega
            have hidx_lt : idx.val < η := lt_of_le_of_lt (show idx.val ≤ v from hrange.2) hv_lt
            have hsm_idx : ContDiffOn ℝ ∞ (B'.L idx) Set.univ :=
              B'.Lj_smooth idx hidx_ge hidx_lt
            have htan_idx : IsTangentialVField η (B'.L idx) :=
              hTan idx hidx_ge hidx_lt
            cases isBar
            · exact ⟨⟨hsm_idx, contDiffOn_const⟩, htan_idx, fun _ _ _ => rfl⟩
            · exact ⟨⟨contDiffOn_const, hsm_idx⟩, fun _ _ _ => rfl, htan_idx⟩
          have hreal_w : Word.realize Dflat.L (Dflat.w vIdx) =
              (Word.realize B'.L (B'.w vN)).map (restrictCVField η hη1n) :=
            realize_restrictWord hη1n B'.L hw_lt
          have hsm_r1 : ContDiffOn ℝ ∞ (cplx B'.r1) Set.univ :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth
          have hev := step1.2.2 (cplx B'.r1) hsm_r1 (Word.realize B'.L (B'.w vN)) hw_sm_tan 0
          have hι0 : ι 0 = 0 := restrictEmbed_zero n η
          rw [hBv_data]
          refine ⟨?_, isOrdered_restrictWord hw_lt hord, isAdmissible_restrictWord hη1n B'.c hadm, ?_, ?_⟩
          · change (restrictWord η (B'.w vN)).length ≥ 3
            simpa [restrictWord] using hlen
          · change (restrictWord η (B'.w vN)).cVal p vIdx (fun j => B'.c ⟨j.val, _⟩) = B'.c vN
            rw [cVal_restrictWord hη1n B'.c hw_lt]
            exact hcval
          · change evalListD (cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩))
                (Word.realize Dflat.L (Dflat.w vIdx)) 0 ≠ 0
            have hr0 : cplx (Dflat.r ⟨0, Nat.zero_lt_succ η⟩) = cplx B'.r1 ∘ ι := rfl
            rw [hr0, hreal_w, hev, hι0]
            exact hne
        have h_v_c : ((Bv.toBoundaryData.c vIdx : ℝ) : WithTop ℝ) =
            Bv.toBoundaryData.cStar Set.univ p v 0 := by
          have hc_le : Bv.toBoundaryData.cStar Set.univ p v 0 ≤
              ((Bv.toBoundaryData.c vIdx : ℝ) : WithTop ℝ) := by
            let g : GermConvention (η + 1) Set.univ 0 :=
              GermConvention.ofGlobal isOpen_univ (Set.mem_univ 0) (Bv.toBoundaryData.L vIdx) hL_v_sm
            have hg : Bv.toBoundaryData.IsSectionT Set.univ p v Bv.hn 0 g := h_v_a
            have hne_g : evalListD (cplx (Bv.toBoundaryData.r ⟨0, Bv.hn⟩))
                (Word.realizeWith Bv.toBoundaryData.L vIdx g.field (Bv.toBoundaryData.w vIdx)) 0 ≠ 0 := by
              change evalListD (cplx (Bv.toBoundaryData.r ⟨0, Bv.hn⟩))
                (Word.realizeWith Bv.toBoundaryData.L vIdx (Bv.toBoundaryData.L vIdx)
                  (Bv.toBoundaryData.w vIdx)) 0 ≠ 0
              rw [Word.realizeWith_self]
              exact h_v_b.2.2.2.2
            have hle := Bv.toBoundaryData.cStar_le_of_witness Bv.hn hv_lt1 h_v_b.2.1 h_v_b.2.2.1 hg hne_g
            rwa [h_v_b.2.2.2.1] at hle
          have hr1_Bv : cplx Bv.r1 ∈ Aclass Λflat.recip 1 := by
            change cplx (Bv.toBoundaryData.r ⟨0, Bv.hn⟩) ∈ Aclass Λflat.recip 1
            have h0 : (⟨0, Bv.hn⟩ : Fin (η + 1)) = ⟨0, Nat.zero_lt_succ η⟩ := rfl
            rw [hBv_data, h0]
            exact hAclass_data.1
          have hprop := prop36 Λflat Bv hW_flat hr1_Bv hBv_comm
          have hlam_le : Λflat vIdx ≤ Bv.toBoundaryData.cStar Set.univ p v 0 := hprop.2 hv_lt1
          have hlam_eq : Λflat vIdx = ((Bv.toBoundaryData.c vIdx : ℝ) : WithTop ℝ) := by
            have hc_eq : B'.c vN = Λ.toRealTuple vN :=
              W4.c_eq_toRealTuple_of_commutatorMultitypeV h.isStandard.isFinite h.commutator_eq hpv hv_lt
            have hBv_c : Bv.toBoundaryData.c vIdx = B'.c vN := by
              rw [hBv_data]; rfl
            rw [hBv_c, hc_eq]
            dsimp only [Λflat]
            rw [W4.prefixWeight_apply_of_lt Λ vIdx hv_n]
            exact (Λ.coe_toRealTuple_of_ne_top (h.isStandard.isFinite vN)).symm
          rw [hlam_eq] at hlam_le
          exact le_antisymm hlam_le hc_le
        have h_v_d : ∀ ζ' ∈ Set.univ, Bv.toBoundaryData.r vIdx ζ' =
            realPartChoice (Bv.toBoundaryData.useIm vIdx)
              (evalListD (cplx (Bv.toBoundaryData.r ⟨0, Bv.hn⟩))
                (Word.realize Bv.toBoundaryData.L (Bv.toBoundaryData.w vIdx).tail) ζ') := by
          intro ζ' _
          rw [hBv_data]
          obtain ⟨hlen, _, hadm, _, _⟩ := B'.bs2_b vN hpv hv_lt
          have hw_tail_lt : ∀ x ∈ (B'.w vN).tail, x.1.val < η + 1 := fun x hx =>
            lt_of_le_of_lt (hadm.1.2 x (_root_.List.mem_of_mem_tail hx)).2 hv_lt1
          have hw_tail_sm : ∀ Z ∈ Word.realize B'.L (B'.w vN).tail,
              Z.SmoothOn Set.univ ∧ IsTangentialVField η Z.hol ∧ IsTangentialVField η Z.bar := by
            intro Z hZ
            rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, isBar⟩, hmem, rfl⟩
            have hrange := hadm.1.2 ⟨idx, isBar⟩ (_root_.List.mem_of_mem_tail hmem)
            dsimp only at hrange
            have hidx_ge : 1 ≤ idx.val := by have := hrange.1; omega
            have hidx_lt : idx.val < η := lt_of_le_of_lt (show idx.val ≤ v from hrange.2) hv_lt
            have hsm_idx : ContDiffOn ℝ ∞ (B'.L idx) Set.univ :=
              B'.Lj_smooth idx hidx_ge hidx_lt
            have htan_idx : IsTangentialVField η (B'.L idx) :=
              hTan idx hidx_ge hidx_lt
            cases isBar
            · exact ⟨⟨hsm_idx, contDiffOn_const⟩, htan_idx, fun _ _ _ => rfl⟩
            · exact ⟨⟨contDiffOn_const, hsm_idx⟩, fun _ _ _ => rfl, htan_idx⟩
          have hreal_tail : Word.realize Dflat.L (Dflat.w vIdx).tail =
              (Word.realize B'.L (B'.w vN).tail).map (restrictCVField η hη1n) := by
            change Word.realize Dflat.L (restrictWord η (B'.w vN)).tail = _
            rw [restrictWord_tail]
            exact realize_restrictWord hη1n B'.L hw_tail_lt
          have hsm_r1 : ContDiffOn ℝ ∞ (cplx B'.r1) Set.univ :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth
          have hev := step1.2.2 (cplx B'.r1) hsm_r1 (Word.realize B'.L (B'.w vN).tail) hw_tail_sm ζ'
          have hr0 : cplx (Dflat.r ⟨0, Bv.hn⟩) = cplx B'.r1 ∘ ι := rfl
          rw [hr0, hreal_tail, hev]
          exact B'.bs2_d vN hpv hv_lt (ι ζ') (Set.mem_univ _)
        have h_v_e : (Bv.toBoundaryData.L vIdx).apply (cplx (Bv.toBoundaryData.r vIdx)) 0 ≠ 0 := by
          rw [hBv_data]
          have hsm_rv : ContDiffOn ℝ ∞ (cplx (B'.r vN)) Set.univ :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn (B'.rk_smooth vN hpv hv_lt)
          have htan_v : IsTangentialVField η (B'.L vN) := hTan vN (by dsimp [vN]; omega) hv_lt
          have happ := step1.1 (B'.L vN) htan_v (cplx (B'.r vN)) hsm_rv 0
          have hι0 : ι 0 = 0 := restrictEmbed_zero n η
          change (restrictVField η hη1n (B'.L vN)).apply (cplx (B'.r vN) ∘ ι) 0 ≠ 0
          rw [happ, hι0]
          exact B'.bs2_e vN hpv hv_lt
        let Bv' : BoundarySystem (η + 1) Set.univ 0 p (v + 1) :=
          { toBoundaryData := Bv.toBoundaryData
            hn := Bv.hn
            hpv := by omega
            hvn := by omega
            hz₀ := Bv.hz₀
            r1_def := Bv.r1_def
            r1_zero := Bv.r1_zero
            rank_eq := Bv.rank_eq
            rk_smooth := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.rk_smooth k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact hr_v_sm)
            Lj_smooth := fun j hj1 hjv =>
              (Nat.lt_succ_iff.mp hjv).lt_or_eq.elim
                (fun hj => Bv.Lj_smooth j hj1 hj)
                (fun hj => by
                  have hjeq : j = vIdx := Fin.ext hj
                  subst hjeq; exact hL_v_sm)
            ck_pos := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.ck_pos k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; rw [hBv_data]; exact B'.ck_pos vN hpv hv_lt)
            bs1_tang := Bv.bs1_tang
            bs1_inv := Bv.bs1_inv
            bs2_a := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.bs2_a k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact h_v_a)
            bs2_b := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.bs2_b k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact h_v_b)
            bs2_c := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.bs2_c k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact h_v_c)
            bs2_d := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.bs2_d k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact h_v_d)
            bs2_e := fun k hk1 hkv =>
              (Nat.lt_succ_iff.mp hkv).lt_or_eq.elim
                (fun hk => Bv.bs2_e k hk1 hk)
                (fun hk => by
                  have hkeq : k = vIdx := Fin.ext hk
                  subst hkeq; exact h_v_e) }
        refine ⟨Bv', hBv_data, ?_⟩
        apply WeightTuple.ext
        intro i
        rw [commutatorMultitypeV_get,
          Weight.prefixTuple_get_of_lt Λflat i (by have := i.isLt; omega)]
        rcases (Nat.lt_succ_iff.mp i.isLt).lt_or_eq with hiv | hiv
        · have hi_v := congrArg (fun T => WeightTuple.get T ⟨i.val, hiv⟩) hBv_comm
          rw [commutatorMultitypeV_get,
            Weight.prefixTuple_get_of_lt Λflat ⟨i.val, hiv⟩ (by omega)] at hi_v
          refine Eq.trans ?_ hi_v
          by_cases hi0 : i.val = 0
          · rw [hi0, commutatorEntry_zero Bv', commutatorEntry_zero Bv]
          · by_cases hip : i.val ≤ p
            · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
              rw [commutatorEntry_of_le_p Bv' hi1 hip, commutatorEntry_of_le_p Bv hi1 hip]
            · have hi1 : p + 1 ≤ i.val := by omega
              rw [commutatorEntry_of_between Bv' ⟨i.val, lt_trans hiv hv_lt1⟩ hi1 i.isLt,
                commutatorEntry_of_between Bv ⟨i.val, lt_trans hiv hv_lt1⟩ hi1 hiv]
        · have hi_lhs : commutatorEntry Bv' i.val = commutatorEntry Bv' v :=
            congrArg (commutatorEntry Bv') hiv
          have hi_rhs : Λflat ⟨i.val, by have := i.isLt; omega⟩ = Λflat vIdx :=
            congrArg Λflat (Fin.ext hiv)
          change commutatorEntry Bv' i.val = Λflat ⟨i.val, by have := i.isLt; omega⟩
          rw [hi_lhs, hi_rhs,
            commutatorEntry_of_between Bv' vIdx (by dsimp [vIdx]; omega) (by dsimp [vIdx]; omega)]
          have hc_eq : B'.c vN = Λ.toRealTuple vN :=
            W4.c_eq_toRealTuple_of_commutatorMultitypeV h.isStandard.isFinite h.commutator_eq hpv hv_lt
          have hBv_c : Bv'.c vIdx = B'.c vN := by
            change Bv.toBoundaryData.c vIdx = B'.c vN
            rw [hBv_data]; rfl
          rw [hBv_c, hc_eq]
          dsimp only [Λflat]
          rw [W4.prefixWeight_apply_of_lt Λ vIdx hv_n]
          change ((Λ.toRealTuple vN : ℝ) : WithTop ℝ) = Λ vN
          exact Λ.coe_toRealTuple_of_ne_top (h.isStandard.isFinite vN)
    exact hind η B'.hpv le_rfl
  rcases step4 with ⟨Bflat, hBflat_data, hBflat_comm⟩
  rcases step2 with ⟨hGamma_flat, hStd_flat, _, hHomog_data, hAclass_data, hNorm_data, hPsh_data⟩
  have hHomog_flat : Bflat ∈ HomogeneousSystem p η Λflat := by
    refine ⟨⟨hStd_flat.hasBaseWeights, ?_, ?_⟩, ?_⟩
    · change cplx (Bflat.toBoundaryData.r ⟨0, Bflat.hn⟩) ∈ _
      rw [hBflat_data]
      have h0 : (⟨0, Bflat.hn⟩ : Fin (η + 1)) = ⟨0, Nat.zero_lt_succ η⟩ := rfl
      rw [h0, Weight.recip_apply, hStd_flat.hasBaseWeights.1 Bflat.hn, wtRecip_one]
      exact hAclass_data.1
    · intro k hk1 hkη
      rw [hBflat_data]
      exact hAclass_data.2 k hk1 hkη
    · rw [isHomogRelativeTo_univ_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [hBflat_data]
        have h0 : (⟨0, Bflat.hn⟩ : Fin (η + 1)) = ⟨0, Nat.zero_lt_succ η⟩ := rfl
        rw [h0]
        exact hHomog_data.1
      · intro k hk1 hkη
        rw [hBflat_data]
        exact hHomog_data.2.1 k hk1 hkη
      · intro i hi1 hiη
        rw [hBflat_data]
        exact hHomog_data.2.2 i hi1 hiη
  have hNorm_flat : Normalized p η Bflat.toBoundaryData := hBflat_data ▸ hNorm_data
  have hPsh_flat : IsPshOn Set.univ (Bflat.r ⟨0, Bflat.hn⟩) := by
    rw [show Bflat.r ⟨0, Bflat.hn⟩ = Dflat.r ⟨0, Nat.zero_lt_succ η⟩ from
      congrArg (fun D : BoundaryData (η + 1) => D.r ⟨0, Nat.zero_lt_succ η⟩) hBflat_data]
    exact hPsh_data
  -- Step 5: (T5) via `homogT` on `ℂ^{η+1}` and `ℂⁿ`, Step 1, and (T5) for `B'`.
  have step5 : W4.AllHomogAdmissibleListsVanish p η Λflat Bflat.toBoundaryData := by
    intro hη_lt w X hw_ord hw_adm hX_H hX_T
    have hT_flat := homogT hη_lt Bflat Λflat hGamma_flat hStd_flat hHomog_flat
      hNorm_flat hBflat_comm hPsh_flat (k := ⟨η, hη_lt⟩) B'.hpv le_rfl
    have hT_big := homogT h.hv B' Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized
      h.commutator_eq h.isPsh (k := ⟨η, h.hv⟩) B'.hpv le_rfl
    let a : Cn n := restrictEmbed n η (X 0)
    have ha_supp : ∀ j : Fin n, ¬(η ≤ j.val ∧ Λ j = Λ ⟨η, h.hv⟩) → a j = 0 := by
      intro j hj
      by_cases hjη : j.val < η
      · have hj1 : j.val < η + 1 := Nat.lt_succ_of_lt hjη
        have ha_eq : a j = X 0 ⟨j.val, hj1⟩ := by
          simp only [a, restrictEmbed, hj1, ↓reduceDIte]
        rw [ha_eq]
        exact hT_flat.2.2 X hX_H hX_T ⟨j.val, hj1⟩ (by dsimp; omega)
      · by_cases hjeq : j.val = η
        · exfalso; apply hj
          exact ⟨le_of_eq hjeq.symm, congrArg Λ (Fin.ext hjeq)⟩
        · have hnj : ¬ j.val < η + 1 := by omega
          simp only [a, restrictEmbed, hnj, ↓reduceDIte]
    obtain ⟨Xtilde, hXt_H, hXt_T, hXt_0, _, hXt_tail⟩ := hT_big.2.1 a ha_supp
    have ha_tail : ∀ j : Fin n, η < j.val → a j = 0 := by
      intro j hj
      have hnj : ¬ j.val < η + 1 := by omega
      simp only [a, restrictEmbed, hnj, ↓reduceDIte]
    have hXt_tan : IsTangentialVField η Xtilde := by
      intro j hj w0
      exact hXt_tail η le_rfl ha_tail j hj w0
    let X' : VField (η + 1) := restrictVField η hη1n Xtilde
    have hX'_H : X' ∈ HclassVF10 Λflat.recip (Λflat.recip ⟨η, hη_lt⟩) :=
      HclassVF10_restrict hη1n Λ hXt_H
    have hX'_T : Bflat.toBoundaryData.SatisfiesTOn p η Bflat.hn Set.univ X' := by
      rw [hBflat_data]
      exact restrictData_satisfiesTOn hη1n (Nat.zero_lt_succ η) B' hTan le_rfl hXt_T hXt_tan
    have hX'_0 : X' 0 = X 0 := by
      apply Cn.ext
      intro j
      change Xtilde (restrictEmbed n η 0) ⟨j.val, lt_of_lt_of_le j.isLt hη1n⟩ = X 0 j
      rw [restrictEmbed_zero, hXt_0]
      simp only [a, restrictEmbed, j.isLt, ↓reduceDIte]
    have hX'_eq : X' = X :=
      hT_flat.1 X' X hX'_H hX'_T hX_H hX_T hX'_0
    let wtilde : Word n := liftWord η hη1n w
    have hwtilde_ord : wtilde.IsOrdered := isOrdered_liftWord hη1n hw_ord
    have hwtilde_adm : wtilde.IsAdmissible p ⟨η, h.hv⟩ Λ.toRealTuple :=
      isAdmissible_liftWord hη1n hη_lt h.hv Λ hw_adm
    have hreal_eq : Word.realizeWith Bflat.toBoundaryData.L ⟨η, hη_lt⟩ X w =
        (Word.realizeWith B'.L ⟨η, h.hv⟩ Xtilde wtilde).map (restrictCVField η hη1n) := by
      rw [← hX'_eq, hBflat_data]
      exact realizeWith_liftWord hη1n hη_lt h.hv B'.L Xtilde w
    have hw_sm_tan : ∀ Z ∈ Word.realizeWith B'.L ⟨η, h.hv⟩ Xtilde wtilde,
        Z.SmoothOn Set.univ ∧ IsTangentialVField η Z.hol ∧ IsTangentialVField η Z.bar := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨⟨idx, isBar⟩, hmem, rfl⟩
      have hidx_rng := hwtilde_adm.1.2 ⟨idx, isBar⟩ hmem
      dsimp only at hidx_rng
      dsimp only
      by_cases hidx_eq : idx = ⟨η, h.hv⟩
      · have hsm : ContDiffOn ℝ ∞ (Function.update B'.L ⟨η, h.hv⟩ Xtilde idx) Set.univ := by
          rw [hidx_eq, Function.update_self]
          exact contDiffOn_of_mem_HclassVF10 hXt_H
        have htan : IsTangentialVField η (Function.update B'.L ⟨η, h.hv⟩ Xtilde idx) := by
          rw [hidx_eq, Function.update_self]
          exact hXt_tan
        cases isBar
        · exact ⟨⟨hsm, contDiffOn_const⟩, htan, fun _ _ _ => rfl⟩
        · exact ⟨⟨contDiffOn_const, hsm⟩, fun _ _ _ => rfl, htan⟩
      · have hidx_ge : 1 ≤ idx.val := by have := hidx_rng.1; omega
        have hidx_lt : idx.val < η := by
          have hne : idx.val ≠ η := fun hval => hidx_eq (Fin.ext hval)
          have := hidx_rng.2
          omega
        have hsm : ContDiffOn ℝ ∞ (Function.update B'.L ⟨η, h.hv⟩ Xtilde idx) Set.univ := by
          rw [Function.update_of_ne hidx_eq]
          exact B'.Lj_smooth idx hidx_ge hidx_lt
        have htan : IsTangentialVField η (Function.update B'.L ⟨η, h.hv⟩ Xtilde idx) := by
          rw [Function.update_of_ne hidx_eq]
          exact hTan idx hidx_ge hidx_lt
        cases isBar
        · exact ⟨⟨hsm, contDiffOn_const⟩, htan, fun _ _ _ => rfl⟩
        · exact ⟨⟨contDiffOn_const, hsm⟩, fun _ _ _ => rfl, htan⟩
    have hsm_r1 : ContDiffOn ℝ ∞ (cplx B'.r1) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth
    have hev := step1.2.2 (cplx B'.r1) hsm_r1 (Word.realizeWith B'.L ⟨η, h.hv⟩ Xtilde wtilde)
      hw_sm_tan 0
    have hr0 : cplx (Bflat.toBoundaryData.r ⟨0, Nat.zero_lt_of_lt hη_lt⟩) = cplx B'.r1 ∘ ι := by
      rw [hBflat_data]; rfl
    have hι0 : ι 0 = 0 := restrictEmbed_zero n η
    rw [hr0, hreal_eq, hev, hι0]
    exact h.lists_vanish h.hv wtilde Xtilde hwtilde_ord hwtilde_adm hXt_H hXt_T
  refine ⟨Bflat, ?_, ?_, ?_⟩
  · intro k ζ'
    have hr := congrArg BoundaryData.r hBflat_data
    change Bflat.toBoundaryData.r k ζ' = _
    rw [hr]
    rfl
  · intro k hk1 hkη ζ' j
    have hL := congrArg BoundaryData.L hBflat_data
    change Bflat.toBoundaryData.L k ζ' j = _
    rw [hL]
    rfl
  · exact
      { hv := Nat.lt_succ_self η
        inGammaNV := hGamma_flat
        isStandard := hStd_flat
        isHomog := hHomog_flat
        isNormalized := hNorm_flat
        isPsh := hPsh_flat
        commutator_eq := hBflat_comm
        lists_vanish := step5 }

end Catlin.C84.W3


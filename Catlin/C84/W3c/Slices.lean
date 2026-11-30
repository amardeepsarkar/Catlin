import Mathlib
import Catlin.C84.W3c.SliceSystem
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3c.ZetaCoords
import Catlin.C84.W3c.BarLambdaProps
import Catlin.C84.W3c.Lem76
import Catlin.C84.W3c.RankOnR
import Catlin.C84.W3c.VinBoundary
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W3a.WeightVars
import Catlin.C84.W4b.ListWeight
import Catlin.C84.W1b.VclassCalculus
import Catlin.DF78.W3b.MemNullSpaceIff
import Catlin.Cited.W4PshRestriction

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

section Helpers

private theorem isBiholomorphOn_psiMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : IsBiholomorphOn (psiMap A) Set.univ Set.univ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨isOpen_univ, isOpen_univ, (differentiable_psiMap A).differentiableOn,
    Set.mapsTo_univ _ _, psiMap A⁻¹, (differentiable_psiMap A⁻¹).differentiableOn,
    Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro w _
    rw [← psiMap_mul, Matrix.nonsing_inv_mul A hdet, psiMap_one]
  · intro z _
    rw [← psiMap_mul, Matrix.mul_nonsing_inv A hdet, psiMap_one]

private noncomputable def psiMapCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Cn n →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := psiMap A
      map_add' := psiMap_add_vec A
      map_smul' := psiMap_smul_vec A }

@[simp] private theorem fderiv_psiMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) :
    fderiv ℂ (psiMap A) z = psiMapCLM A :=
  (psiMapCLM A).hasFDerivAt.fderiv

private theorem contDiffOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : ContDiffOn ℝ ∞ L Set.univ := by
  rw [VField.contDiffOn_iff_coeff]
  intro j
  rcases hL j with ⟨p, _, hp⟩
  rw [hp, contDiffOn_univ]
  exact IsCodimOneField.contDiff_polyToFn p

private theorem ofHol_smoothOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : (CVField.ofHol L).SmoothOn Set.univ :=
  ⟨contDiffOn_of_HclassVF10 hL, contDiffOn_const⟩

private theorem ofBar_smoothOn_of_HclassVF10 {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : (CVField.ofBar L).SmoothOn Set.univ :=
  ⟨contDiffOn_const, contDiffOn_of_HclassVF10 hL⟩

private theorem ofHol_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofHol L ∈ HclassVF μ s := by
  intro k
  refine ⟨hL k, ?_⟩
  exact ⟨0, zero_mem_Hclass μ (μ k - s), by
    funext z
    simp [CVField.coeffBar, Poly.toFn, Poly.zeval]⟩

private theorem ofBar_mem_HclassVF {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {L : VField n}
    (hL : L ∈ HclassVF10 μ s) : CVField.ofBar L ∈ HclassVF μ s := by
  intro k
  refine ⟨?_, W4.HclassFn.conj (hL k)⟩
  exact ⟨0, zero_mem_Hclass μ (μ k - s), by
    funext z
    simp [CVField.coeff, VField.coeff, Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_zero_eq_const {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip 0) (w : Cn n) :
    f w = f 0 := by
  rcases hf with ⟨P, hP, rfl⟩
  have hlam : ∀ i : Fin n, 0 < Λ.toRealTuple i :=
    fun i => lt_of_lt_of_le zero_lt_one (Λ.one_le_toRealTuple (hfin i))
  have hrec : (fun i : Fin n => 1 / Λ.toRealTuple i) = Λ.recip := by
    funext i; simp [Weight.toRealTuple]
  have hP' : P ∈ Hclass (fun i => 1 / Λ.toRealTuple i) 0 := hrec.symm ▸ hP
  obtain ⟨c, rfl⟩ := (weightVars hlam hP').1.2 rfl
  simp [Poly.toFn]

private theorem bracket_smoothOn_univ {n : ℕ} {X Y : CVField n}
    (hX : X.SmoothOn Set.univ) (hY : Y.SmoothOn Set.univ) :
    (X.bracket Y).SmoothOn Set.univ := by
  have hXc : X.conjugate.SmoothOn Set.univ := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn Set.univ := ⟨hY.2, hY.1⟩
  constructor
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hX.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY.1 k)).sub
      (hY.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff X.hol Set.univ).mp hX.1 k))
  · rw [VField.contDiffOn_iff_coeff]
    intro k
    exact (hXc.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff Y.bar Set.univ).mp hY.2 k)).sub
      (hYc.apply_contDiffOn isOpen_univ
        ((VField.contDiffOn_iff_coeff X.bar Set.univ).mp hX.2 k))

private theorem evalListD_contDiffOn_univ {n : ℕ} {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Set.univ)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn Set.univ) :
    ContDiffOn ℝ ∞ (evalListD f Ls) Set.univ := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · have hbr := bracket_smoothOn_univ (hLs L (by simp)) (hLs M (by simp))
        have hhol := (VField.contDiffOn_iff_coeff (L.bracket M).hol Set.univ).mp hbr.1
        change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, dz k f z * (L.bracket M).hol z k) Set.univ
        exact ContDiffOn.sum fun k _ => (hf.dz isOpen_univ k).mul (hhol k)
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [evalListD_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn isOpen_univ
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem evalListD_pullback_univ {n : ℕ} {Φ : Cn n → Cn n}
    (hΦ : IsBiholomorphOn Φ Set.univ Set.univ) {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn Set.univ) (w : Cn n) :
    evalListD (f ∘ Φ) (Ls.map (CVField.pullback Φ)) w = evalListD f Ls (Φ w) := by
  induction Ls generalizing w with
  | nil => rfl
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · rfl
    · rcases tail with _ | ⟨N, tail'⟩
      · simp only [_root_.List.map_cons, _root_.List.map_nil, evalListD_pair]
        have hL := hLs L (by simp)
        have hM := hLs M (by simp)
        have hbr := (CVField.pullback_bracket hΦ hL hM (Set.mem_univ w)).1
        have hEq : CVField.d (f ∘ Φ) ((CVField.pullback Φ L).bracket (CVField.pullback Φ M)) w =
            CVField.d (f ∘ Φ) (CVField.pullback Φ (L.bracket M)) w := by
          simp only [CVField.d, hbr]
        rw [hEq]
        exact CVField.pullback_d hΦ (L.bracket M) (Set.mem_univ w)
          ((hf.contDiffAt Filter.univ_mem).differentiableAt (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        have hlen_map : 2 ≤ ((M :: N :: tail').map (CVField.pullback Φ)).length := by simp
        change evalListD (f ∘ Φ)
            (CVField.pullback Φ L :: (M :: N :: tail').map (CVField.pullback Φ)) w =
          evalListD f (L :: M :: N :: tail') (Φ w)
        rw [evalListD_cons_of_two_le (f ∘ Φ) (CVField.pullback Φ L) hlen_map,
          evalListD_cons_of_two_le f L hlen]
        have hrest : ∀ K ∈ (M :: N :: tail'), K.SmoothOn Set.univ :=
          fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK)
        have hev : evalListD (f ∘ Φ) ((M :: N :: tail').map (CVField.pullback Φ)) =ᶠ[nhds w]
            (evalListD f (M :: N :: tail') ∘ Φ) := by
          filter_upwards with y
          exact ih hrest y
        rw [CVField.apply_congr_of_eventuallyEq _ hev]
        have htail_smooth := evalListD_contDiffOn_univ hf hrest
        exact CVField.pullback_apply hΦ L (Set.mem_univ w)
          ((htail_smooth.contDiffAt Filter.univ_mem).differentiableAt (by simp))

private noncomputable def sliceCVField {n : ℕ} (μ : ℕ) (θ : ℂ) (Z : CVField n) :
    CVField (μ - 1) where
  hol := sliceVField μ Z.hol θ
  bar := sliceVField μ Z.bar θ

private theorem sliceCVField_ofHol {n : ℕ} (μ : ℕ) (θ : ℂ) (L : VField n) :
    sliceCVField μ θ (CVField.ofHol L) = CVField.ofHol (sliceVField μ L θ) := by
  ext ζ' i <;> simp [sliceCVField, sliceVField]

private theorem sliceCVField_ofBar {n : ℕ} (μ : ℕ) (θ : ℂ) (L : VField n) :
    sliceCVField μ θ (CVField.ofBar L) = CVField.ofBar (sliceVField μ L θ) := by
  ext ζ' i <;> simp [sliceCVField, sliceVField]

private theorem sliceCVField_apply {n : ℕ} {μ : ℕ} {Z : CVField n}
    (htan_hol : IsSliceTangent μ Z.hol) (htan_bar : IsSliceTangent μ Z.bar)
    (θ : ℂ) {g : Cn n → ℂ} {ζ' : Cn (μ - 1)}
    (hg : DifferentiableAt ℝ g (sliceEmbed μ ζ' θ)) :
    (sliceCVField μ θ Z).apply (fun y => g (sliceEmbed μ y θ)) ζ' =
      Z.apply g (sliceEmbed μ ζ' θ) := by
  simp only [CVField.apply, sliceCVField]
  rw [sliceVField_apply_comp htan_hol θ hg, sliceVField_applyBar_comp htan_bar θ hg]

private theorem sliceTangent_bracket {n : ℕ} {μ : ℕ} {X Y : CVField n}
    (htX_hol : IsSliceTangent μ X.hol) (htX_bar : IsSliceTangent μ X.bar)
    (htY_hol : IsSliceTangent μ Y.hol) (htY_bar : IsSliceTangent μ Y.bar) :
    IsSliceTangent μ (X.bracket Y).hol ∧ IsSliceTangent μ (X.bracket Y).bar := by
  constructor <;> intro z j hj
  · change X.apply (Y.hol.coeff j) z - Y.apply (X.hol.coeff j) z = 0
    have hY0 : Y.hol.coeff j = 0 := funext fun w => htY_hol w j hj
    have hX0 : X.hol.coeff j = 0 := funext fun w => htX_hol w j hj
    rw [hY0, hX0]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]
  · change X.conjugate.apply (Y.bar.coeff j) z - Y.conjugate.apply (X.bar.coeff j) z = 0
    have hY0 : Y.bar.coeff j = 0 := funext fun w => htY_bar w j hj
    have hX0 : X.bar.coeff j = 0 := funext fun w => htX_bar w j hj
    rw [hY0, hX0]
    simp [CVField.apply_def, dz, dzDir, dzbar, dzbarDir]

private theorem sliceCVField_bracket {n : ℕ} {μ : ℕ} (hμ : μ ≤ n + 1)
    {X Y : CVField n} (hX : X.SmoothOn Set.univ) (hY : Y.SmoothOn Set.univ)
    (htX_hol : IsSliceTangent μ X.hol) (htX_bar : IsSliceTangent μ X.bar)
    (htY_hol : IsSliceTangent μ Y.hol) (htY_bar : IsSliceTangent μ Y.bar) (θ : ℂ) :
    sliceCVField μ θ (X.bracket Y) = (sliceCVField μ θ X).bracket (sliceCVField μ θ Y) := by
  ext ζ' i
  · have hi : i.val < n := by omega
    have hY_coeff : (sliceCVField μ θ Y).hol.coeff i =
        fun y => Y.hol.coeff ⟨i.val, hi⟩ (sliceEmbed μ y θ) := by
      funext y; simp [sliceCVField, sliceVField, hi]
    have hX_coeff : (sliceCVField μ θ X).hol.coeff i =
        fun y => X.hol.coeff ⟨i.val, hi⟩ (sliceEmbed μ y θ) := by
      funext y; simp [sliceCVField, sliceVField, hi]
    have hdY : DifferentiableAt ℝ (Y.hol.coeff ⟨i.val, hi⟩) (sliceEmbed μ ζ' θ) :=
      (((VField.contDiffOn_iff_coeff Y.hol Set.univ).mp hY.1 ⟨i.val, hi⟩).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ (X.hol.coeff ⟨i.val, hi⟩) (sliceEmbed μ ζ' θ) :=
      (((VField.contDiffOn_iff_coeff X.hol Set.univ).mp hX.1 ⟨i.val, hi⟩).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    change sliceVField μ (X.bracket Y).hol θ ζ' i =
      (sliceCVField μ θ X).apply ((sliceCVField μ θ Y).hol.coeff i) ζ' -
        (sliceCVField μ θ Y).apply ((sliceCVField μ θ X).hol.coeff i) ζ'
    rw [sliceVField_apply_of_lt _ _ _ hi, hY_coeff, hX_coeff,
      sliceCVField_apply htX_hol htX_bar θ hdY, sliceCVField_apply htY_hol htY_bar θ hdX]
    rfl
  · have hi : i.val < n := by omega
    have hY_coeff : (sliceCVField μ θ Y).bar.coeff i =
        fun y => Y.bar.coeff ⟨i.val, hi⟩ (sliceEmbed μ y θ) := by
      funext y; simp [sliceCVField, sliceVField, hi]
    have hX_coeff : (sliceCVField μ θ X).bar.coeff i =
        fun y => X.bar.coeff ⟨i.val, hi⟩ (sliceEmbed μ y θ) := by
      funext y; simp [sliceCVField, sliceVField, hi]
    have hdY : DifferentiableAt ℝ (Y.bar.coeff ⟨i.val, hi⟩) (sliceEmbed μ ζ' θ) :=
      (((VField.contDiffOn_iff_coeff Y.bar Set.univ).mp hY.2 ⟨i.val, hi⟩).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ (X.bar.coeff ⟨i.val, hi⟩) (sliceEmbed μ ζ' θ) :=
      (((VField.contDiffOn_iff_coeff X.bar Set.univ).mp hX.2 ⟨i.val, hi⟩).contDiffAt
        Filter.univ_mem).differentiableAt (by simp)
    change sliceVField μ (X.bracket Y).bar θ ζ' i =
      (sliceCVField μ θ X).conjugate.apply ((sliceCVField μ θ Y).bar.coeff i) ζ' -
        (sliceCVField μ θ Y).conjugate.apply ((sliceCVField μ θ X).bar.coeff i) ζ'
    have hXc : (sliceCVField μ θ X).conjugate = sliceCVField μ θ X.conjugate := rfl
    have hYc : (sliceCVField μ θ Y).conjugate = sliceCVField μ θ Y.conjugate := rfl
    rw [sliceVField_apply_of_lt _ _ _ hi, hXc, hYc, hY_coeff, hX_coeff,
      sliceCVField_apply htX_bar htX_hol θ hdY, sliceCVField_apply htY_bar htY_hol θ hdX]
    rfl

private theorem evalListD_map_sliceCVField {n : ℕ} {μ : ℕ} (hμ : μ ≤ n) (θ : ℂ)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f Set.univ) :
    ∀ (k : ℕ) (Ls : _root_.List (CVField n)),
      Ls.length = k →
      (∀ Z ∈ Ls, Z.SmoothOn Set.univ ∧ IsSliceTangent μ Z.hol ∧ IsSliceTangent μ Z.bar) →
      ∀ ζ' : Cn (μ - 1),
        evalListD (fun y => f (sliceEmbed μ y θ)) (Ls.map (sliceCVField μ θ)) ζ' =
          evalListD f Ls (sliceEmbed μ ζ' θ) := by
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
          change CVField.d (fun y => f (sliceEmbed μ y θ))
              ((sliceCVField μ θ A).bracket (sliceCVField μ θ B)) ζ' =
            CVField.d f (A.bracket B) (sliceEmbed μ ζ' θ)
          rw [← sliceCVField_bracket (by omega) hAsm hBsm hA_hol hA_bar hB_hol hB_bar θ]
          have hBr_tan := sliceTangent_bracket hA_hol hA_bar hB_hol hB_bar
          have hd_f : DifferentiableAt ℝ f (sliceEmbed μ ζ' θ) :=
            (hf.contDiffAt Filter.univ_mem).differentiableAt (by simp)
          have hι_apply : fderiv ℂ (fun y => sliceEmbed (n := n) μ y θ) ζ'
              ((sliceCVField μ θ (A.bracket B)).hol ζ') =
              (A.bracket B).hol (sliceEmbed μ ζ' θ) := by
            rw [fderiv_sliceEmbed]
            exact sliceLinearEmbed_sliceVField hBr_tan.1 θ ζ'
          have hcomp : (fun y : Cn (μ - 1) => f (sliceEmbed μ y θ)) =
              f ∘ fun y => sliceEmbed μ y θ := rfl
          rw [CVField.d, CVField.d, hcomp,
            dAt_comp_holomorphic hd_f (differentiable_sliceEmbed μ θ ζ')]
          change dAt f (sliceEmbed μ ζ' θ) _ = _
          rw [show (sliceCVField μ θ (A.bracket B)).hol ζ' =
              sliceVField μ (A.bracket B).hol θ ζ' from rfl,
            ← hι_apply]
          rfl
        | cons C tl' =>
          have hlen_rest : (B :: C :: tl').length < k := by simp [← hk]
          have hrest_eq : ∀ v : Cn (μ - 1),
              evalListD (fun y => f (sliceEmbed μ y θ))
                ((B :: C :: tl').map (sliceCVField μ θ)) v =
                evalListD f (B :: C :: tl') (sliceEmbed μ v θ) :=
            ih (B :: C :: tl').length hlen_rest (B :: C :: tl') rfl
              fun Z hZ => hLs Z (_root_.List.mem_cons_of_mem _ hZ)
          have hcons1 : evalListD (fun y => f (sliceEmbed μ y θ))
                ((A :: B :: C :: tl').map (sliceCVField μ θ)) =
              (sliceCVField μ θ A).apply
                (evalListD (fun y => f (sliceEmbed μ y θ))
                  ((B :: C :: tl').map (sliceCVField μ θ))) := rfl
          have hcons2 : evalListD f (A :: B :: C :: tl') =
              A.apply (evalListD f (B :: C :: tl')) := rfl
          rw [hcons1, hcons2, funext hrest_eq]
          have hsm_rest := evalListD_contDiffOn_univ hf
            (fun Z hZ => (hLs Z (_root_.List.mem_cons_of_mem _ hZ)).1)
          have hd_rest : DifferentiableAt ℝ (evalListD f (B :: C :: tl'))
              (sliceEmbed μ ζ' θ) :=
            (hsm_rest.contDiffAt Filter.univ_mem).differentiableAt (by simp)
          rcases hLs A (by simp) with ⟨_, hA_hol, hA_bar⟩
          exact sliceCVField_apply hA_hol hA_bar θ hd_rest

private theorem restrictWord_tail {n : ℕ} (m : ℕ) {w : Word n} (hw : ∀ x ∈ w, x.1.val < m) :
    (restrictWord m w).tail = restrictWord m w.tail := by
  cases w with
  | nil => rfl
  | cons xb rest =>
    have h : xb.1.val < m := hw xb (by simp)
    rw [restrictWord_cons_of_lt h]
    rfl

private theorem isOrdered_restrictWord {n : ℕ} {m : ℕ} {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < m) (hord : w.IsOrdered) :
    (restrictWord m w).IsOrdered := by
  induction w with
  | nil => simp [Word.IsOrdered, restrictWord]
  | cons xb rest ih =>
    have hxb : xb.1.val < m := hw xb (by simp)
    have hrest : ∀ x ∈ rest, x.1.val < m := fun x hx => hw x (by simp [hx])
    rw [restrictWord_cons_of_lt hxb]
    simp only [Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord ⊢
    refine ⟨fun y hy => ?_, ih hrest hord.2⟩
    rcases _root_.List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have hz_mem : z ∈ restrictWord m rest := hz
    simp only [restrictWord, _root_.List.mem_filterMap] at hz_mem
    rcases hz_mem with ⟨u, hu, hu_eq⟩
    by_cases hu_lt : u.1.val < m
    · simp only [hu_lt, ↓reduceDIte, Option.some.injEq] at hu_eq
      subst hu_eq
      exact hord.1 u.1 (_root_.List.mem_map.mpr ⟨u, hu, rfl⟩)
    · simp [hu_lt] at hu_eq

private theorem countIdx_restrictWord {n : ℕ} {m : ℕ} (hmn : m ≤ n) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < m) (k : Fin m) :
    (restrictWord m w).countIdx k = w.countIdx ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  induction w with
  | nil => simp [Word.countIdx]
  | cons xb rest ih =>
    have hxb : xb.1.val < m := hw xb (by simp)
    have hrest : ∀ x ∈ rest, x.1.val < m := fun x hx => hw x (by simp [hx])
    rw [restrictWord_cons_of_lt hxb]
    rw [Word.countIdx, Word.countIdx, _root_.List.filter_cons, _root_.List.filter_cons]
    have hiff : ((⟨xb.1.val, hxb⟩ : Fin m) = k) ↔
        (xb.1 = ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩) := by
      simp [Fin.ext_iff]
    by_cases h1 : (⟨xb.1.val, hxb⟩ : Fin m) = k
    · have h2 : xb.1 = ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := hiff.mp h1
      rw [decide_eq_true h1, decide_eq_true h2]
      simp only [↓reduceIte, _root_.List.length_cons]
      exact congrArg (· + 1) (ih hrest)
    · have h2 : xb.1 ≠ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := fun hc => h1 (hiff.mpr hc)
      rw [decide_eq_false h1, decide_eq_false h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hrest

private def liftWord {n : ℕ} (m : ℕ) (hmn : m ≤ n) (w : Word m) : Word n :=
  w.map fun xb => (⟨xb.1.val, lt_of_lt_of_le xb.1.isLt hmn⟩, xb.2)

private theorem restrictWord_liftWord {n : ℕ} {m : ℕ} (hmn : m ≤ n) (w : Word m) :
    restrictWord m (liftWord m hmn w) = w := by
  induction w with
  | nil => rfl
  | cons xb rest ih =>
    have hlt : xb.1.val < m := xb.1.isLt
    change restrictWord m ((⟨xb.1.val, lt_of_lt_of_le hlt hmn⟩, xb.2) :: liftWord m hmn rest) =
      xb :: rest
    rw [restrictWord_cons_of_lt (xb := (⟨xb.1.val, lt_of_lt_of_le hlt hmn⟩, xb.2)) hlt, ih]

private theorem isOrdered_liftWord {n : ℕ} {m : ℕ} (hmn : m ≤ n) {w : Word m}
    (hord : w.IsOrdered) : (liftWord m hmn w).IsOrdered := by
  induction w with
  | nil => simp [Word.IsOrdered, liftWord]
  | cons xb rest ih =>
    simp only [liftWord, Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord ⊢
    refine ⟨fun y hy => ?_, ih hord.2⟩
    rcases _root_.List.mem_map.mp hy with ⟨z, hz, rfl⟩
    rcases _root_.List.mem_map.mp hz with ⟨u, hu, rfl⟩
    exact hord.1 u.1 (_root_.List.mem_map.mpr ⟨u, hu, rfl⟩)

private theorem countIdx_liftWord_of_lt {n : ℕ} {m : ℕ} (hmn : m ≤ n) (w : Word m)
    (k : Fin m) :
    (liftWord m hmn w).countIdx ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ = w.countIdx k := by
  rw [← countIdx_restrictWord hmn (fun x hx => by
    rcases _root_.List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.1.isLt) k, restrictWord_liftWord hmn w]

private theorem countIdx_liftWord_of_ge {n : ℕ} {m : ℕ} (hmn : m ≤ n) (w : Word m)
    {k : Fin n} (hk : m ≤ k.val) : (liftWord m hmn w).countIdx k = 0 := by
  rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
  intro x hx hxk
  rcases _root_.List.mem_map.mp hx with ⟨y, _, rfl⟩
  have h1 : (⟨y.1.val, lt_of_lt_of_le y.1.isLt hmn⟩ : Fin n) = k := of_decide_eq_true hxk
  have h2 : y.1.val < m := y.1.isLt
  have h3 : y.1.val = k.val := congrArg Fin.val h1
  omega

private theorem sum_fin_length_eq_sum_countIdx {n : ℕ} (w : Word n) (f : Fin n → ℝ) :
    (∑ i : Fin w.length, f (w.get i).1) = ∑ k : Fin n, (w.countIdx k : ℝ) * f k := by
  induction w with
  | nil => simp [Word.countIdx]
  | cons xb tl ih =>
    simp only [_root_.List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [_root_.List.get_eq_getElem, Fin.val_zero, _root_.List.getElem_cons_zero,
      Fin.val_succ, _root_.List.getElem_cons_succ]
    change f xb.1 + ∑ i : Fin tl.length, f (tl.get i).1 = _
    rw [ih]
    have hcnt : ∀ k : Fin n,
        Word.countIdx (xb :: tl) k = (if xb.1 = k then 1 else 0) + Word.countIdx tl k := by
      intro k
      by_cases hxk : xb.1 = k <;> simp [Word.countIdx, hxk, add_comm]
    simp_rw [hcnt, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have hsingle : (∑ k : Fin n, ((if xb.1 = k then (1 : ℕ) else 0 : ℕ) : ℝ) * f k) = f xb.1 := by
      rw [Finset.sum_eq_single xb.1]
      · simp
      · intro k _ hkx
        simp [Ne.symm hkx]
      · intro hm
        exact absurd (Finset.mem_univ xb.1) hm
    exact hsingle.symm

private theorem leviForm_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (r₁ : Cn n → ℝ) (z : Cn n) (f : ι → Cn n) (η : Cn n) :
    LeviForm r₁ z (∑ i ∈ s, f i) η = ∑ i ∈ s, LeviForm r₁ z (f i) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, LeviForm_add_left, ih]

end Helpers

/-- [c84:aux:W3-slices] On every complex slice `ℂ^{μ-1}_θ` (`θ ∈ ℂ`), the restricted data satisfy Theorem 6.3 (`(1)`, `(2)`, `(3)`, `(3')`, `(4)`) at level `ν` with weight `Λ̄`, so `ℬ_ν(θ)` is a boundary system with `𝒞^ν(ℬ_ν(θ)) = (λ_1, …, λ_ν)`, `c*_{ν+1}(ℬ_ν(θ); 0) ≥ λ̄_{ν+1}`, and `c*_{ν+1}(ℬ_ν(θ); 0) ≥ λ_{ν+1} > λ̄_{ν+1}` for `θ ∈ ℝ`. -/
theorem slices {n p : ℕ}
    (B : BoundarySystem n Set.univ 0 p (n - 1))
    (Λ : Weight n)
    (hT : W4.Thm61Hyp p (n - 1) Λ B)
    (hP : W4.levelPredicate p (n - 2))
    (L_n : VField n)
    (hLn : IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : 3 ≤ orbitDim L_n) :
    let D' := bPrimeData B.toBoundaryData Λ.recip L_n
    let j₁ := orbitFirstIdx B.hn Λ.recip L_n
    let L' := fieldLPrime B.toBoundaryData Λ.recip L_n
    let ρ₁ := rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    let R := axisR Λ.recip L_n
    let μ := defMu p L' j₁
    let ν := defNu p μ Λ.recip L' ρ₁ R
    let barLam := barLambda p μ ν Λ.recip L' ρ₁ R
    let ValidMatrix : Matrix (Fin n) (Fin n) ℂ → Prop := fun A =>
      IsUnit A ∧
      (∀ k : Fin n, k.val ≤ p → ∀ j : Fin n, A j k = (Cn.e k : Cn n) j) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ → ∀ j : Fin n, A j k = L' k 0 j) ∧
      (∀ k : Fin n, k.val + 1 = μ → ∀ j : Fin n, A j k = (Complex.I • (Cn.e j₁ : Cn n)) j) ∧
      LambdaBlockDiag Λ A
    ∃ (hν_lt_n : ν < n) (hν_lt_mu : ν < μ - 1) (hbar : barLam ∈ W4.adm (W4.prefixWeight ν Λ)),
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ValidMatrix A →
        let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
        ∀ θ : ℂ,
          W4.Thm63Hyp Set.univ 0 p ν (barLambdaWeight μ ν hbar) (sliceSystem μ Ψ D' θ) ∧
          W4.Thm63Concl Set.univ 0 p ν (barLambdaWeight μ ν hbar) (sliceSystem μ Ψ D' θ) ∧
          (∃ Bθ : BoundarySystem (μ - 1) Set.univ 0 p ν,
            Bθ.toBoundaryData = sliceSystem μ Ψ D' θ ∧
            commutatorMultitypeV Bθ = Λ.prefixTuple ν ∧
            ((barLam : ℝ) : WithTop ℝ) ≤ (sliceSystem μ Ψ D' θ).cStar Set.univ p ν 0) ∧
          (θ.im = 0 →
            Λ ⟨ν, hν_lt_n⟩ ≤ (sliceSystem μ Ψ D' θ).cStar Set.univ p ν 0 ∧
            ((barLam : ℝ) : WithTop ℝ) < Λ ⟨ν, hν_lt_n⟩) := by
  intro D' j₁ L' ρ₁ R μ ν barLam ValidMatrix
  obtain ⟨hμ3, hμn, hν_lo, hν_hi, _, _⟩ := existsNu B Λ hT L_n hLn hm
  change p + 3 ≤ μ at hμ3
  change μ ≤ n at hμn
  change p + 1 ≤ ν at hν_lo
  change ν ≤ μ - 2 at hν_hi
  obtain ⟨_, hν_lt_n, hbarProps, hSubweightR, hbar, hbarFin, hbarStd, hbarGamma, _⟩ :=
    barLambdaProps B Λ hT L_n hLn hm
  change ν < n at hν_lt_n
  have hμ_pos : 0 < μ - 1 := by omega
  have hμ_sub_lt : μ - 1 < μ := by omega
  have hμ_sub_n : μ - 1 < n := by omega
  have hμ_sub_le : μ - 1 ≤ n - 1 := by omega
  have hν_lt_mu : ν < μ - 1 := by omega
  have hν_lt_n1 : ν < n - 1 := by omega
  have h63_ν : W4.Level63 p ν := hP.thm63 hν_lo (by omega)
  have hBp := Bprime B Λ hT L_n hLn hm
  dsimp only at hBp
  obtain ⟨⟨B', hB'_data, _, hB'_psh, hB'_mt, _⟩,
      hρ_homog, hL'_homog, _, hdz0, _, _, _, _⟩ := hBp.1
  have hB'_r : B'.r = D'.r := congrArg BoundaryData.r hB'_data
  have hB'_L : B'.L = D'.L := congrArg BoundaryData.L hB'_data
  have hB'_c : B'.c = D'.c := congrArg BoundaryData.c hB'_data
  have hB'_w : B'.w = D'.w := congrArg BoundaryData.w hB'_data
  have hB'_useIm : B'.useIm = D'.useIm := congrArg BoundaryData.useIm hB'_data
  have hρ1_eq : B'.r1 = ρ₁ := by
    change B'.r ⟨0, B'.hn⟩ = rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
    rw [hB'_r]; rfl
  have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ1_eq ▸ B'.r1_def.smooth
  have hρ₁_psh : IsPshOn Set.univ ρ₁ := hρ1_eq ▸ hB'_psh
  have hL'_eq_B' : ∀ k : Fin n, k.val < n - 1 → L' k = B'.L k := by
    intro k hk
    have hne : k.val + 1 ≠ n := by omega
    rw [hB'_L]
    change (if k.val + 1 = n then fieldLnPrime B.toBoundaryData Λ.recip L_n else D'.L k) = D'.L k
    simp [hne]
  have hVin := VinBoundary B Λ hT L_n hLn hm
  dsimp only at hVin
  have hRankR := rankOnR B Λ hT L_n hLn hm
  dsimp only at hRankR
  refine ⟨hν_lt_n, hν_lt_mu, hbar, ?_⟩
  intro A hA Ψ θ
  let Dθ : BoundaryData (μ - 1) := sliceSystem μ Ψ D' θ
  have hZero_lt : (0 : ℕ) < μ - 1 := hμ_pos
  have hΨ_def : Ψ = psiMap A := rfl
  have hBiΨ : IsBiholomorphOn Ψ Set.univ Set.univ := by
    rw [hΨ_def]
    exact isBiholomorphOn_psiMap hA.1
  let L'' : Fin n → VField n := fun k => VField.pullback Ψ (L' k)
  obtain ⟨_, ⟨hL''_tri, _⟩, hL''_tan, hΨ_origin⟩ := (zetaCoords B Λ hT L_n hLn hm).2 A hA
  change Ψ ∈ Λ.kmaps at *
  have hL''_tri' : ∀ k : Fin n, p + 1 ≤ k.val → k.val + 1 < μ →
      ∃ dCoeff : Fin n → Cn n → ℂ, ∀ ζ : Cn n,
        L'' k ζ = Cn.e k + ∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ k),
          dCoeff j ζ • Cn.e j := hL''_tri
  have hL''_tan' : ∀ k : Fin n, 1 ≤ k.val → k.val + 1 < μ →
      IsSliceTangent μ (L'' k) := fun k hk1 hk2 => (hL''_tan k hk1 hk2).1
  have hΨ_origin' : ∀ θ : ℂ,
      Ψ (sliceOrigin μ θ) = (Complex.I * θ) • Cn.e j₁ ∧
      Ψ (sliceOrigin μ θ) ∈ R ∧
      (Ψ (sliceOrigin μ θ) ∈ curveT B.toBoundaryData Λ.recip L_n ↔ θ.im = 0) := hΨ_origin
  have hSubweightR' : ∀ w : Word n, w.IsOrdered →
      (∀ x ∈ w, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ) →
      barLowerSum p ν Λ.recip w + (barUpperCount ν μ w : ℝ) / barLam < 1 →
      ∀ z ∈ R, evalListD (cplx ρ₁) (Word.realize L' w) z = 0 := hSubweightR
  have hbar_lt_real : barLam < Λ.toRealTuple ⟨ν, hν_lt_n⟩ := hbarProps.2.2.2.2.1
  have hDθ_r0 : Dθ.r ⟨0, hZero_lt⟩ = fun y => ρ₁ (Ψ (sliceEmbed μ y θ)) := by
    funext y
    exact sliceSystem_r_of_lt Ψ D' θ B.hn y
  have hDθ_L : ∀ (j : Fin (μ - 1)) (hj : j.val < n),
      Dθ.L j = sliceVField μ (L'' ⟨j.val, hj⟩) θ := by
    intro j hj
    have hj_lt : j.val < n - 1 := by have := j.isLt; omega
    have hL_eq : D'.L ⟨j.val, hj⟩ = L' ⟨j.val, hj⟩ := by
      rw [← hB'_L, hL'_eq_B' ⟨j.val, hj⟩ hj_lt]
    rw [sliceSystem_L_of_lt Ψ D' θ hj, hL_eq]
  have hL''_smooth : ∀ k : Fin n, 1 ≤ k.val → ContDiffOn ℝ ∞ (L'' k) Set.univ :=
    fun k hk => VField.pullback_contDiffOn hBiΨ (contDiffOn_of_HclassVF10 (hL'_homog k hk))
  -- Step 1: Naturality under `Ψ` and slice restriction to `ℂ^{μ-1}_θ`.
  have step1 :
      (∀ (j : Fin (μ - 1)) (hj : j.val < n) (g : Cn n → ℝ),
        1 ≤ j.val → ContDiffOn ℝ ∞ g Set.univ → ∀ ζ' : Cn (μ - 1),
          (Dθ.L j).apply (cplx (fun y => g (Ψ (sliceEmbed μ y θ)))) ζ' =
            (L' ⟨j.val, hj⟩).apply (cplx g) (Ψ (sliceEmbed μ ζ' θ))) ∧
      (∀ (i j : Fin (μ - 1)) (hi : i.val < n) (hj : j.val < n),
        1 ≤ i.val → 1 ≤ j.val → ∀ ζ' : Cn (μ - 1),
          CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
            (CVField.ofHol (Dθ.L i)) (CVField.ofBar (Dθ.L j)) ζ' =
            CVField.ddbar (cplx ρ₁)
              (CVField.ofHol (L' ⟨i.val, hi⟩)) (CVField.ofBar (L' ⟨j.val, hj⟩))
              (Ψ (sliceEmbed μ ζ' θ))) ∧
      (∀ w : Word n, (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < μ - 1) → ∀ ζ' : Cn (μ - 1),
        evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (Word.realize Dθ.L (restrictWord (μ - 1) w)) ζ' =
          evalListD (cplx ρ₁) (Word.realize L' w) (Ψ (sliceEmbed μ ζ' θ))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj g hj1 hg ζ'
      have hj_mu : j.val + 1 < μ := by have := j.isLt; omega
      have htan := hL''_tan' ⟨j.val, hj⟩ hj1 hj_mu
      have hg_cplx : ContDiffOn ℝ ∞ (cplx g) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn hg
      have hg_diff_Ψ : DifferentiableAt ℝ (cplx g) (Ψ (sliceEmbed μ ζ' θ)) :=
        (hg_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
      have hg_diff_comp : DifferentiableAt ℝ (cplx g ∘ Ψ) (sliceEmbed μ ζ' θ) :=
        hg_diff_Ψ.comp _ ((hBiΨ.differentiableOn.differentiableAt
          Filter.univ_mem).restrictScalars ℝ)
      rw [hDθ_L j hj]
      have hcomp1 : cplx (fun y => g (Ψ (sliceEmbed μ y θ))) =
          fun y => (cplx g ∘ Ψ) (sliceEmbed μ y θ) := rfl
      rw [hcomp1, sliceVField_apply_comp htan θ hg_diff_comp]
      exact VField.pullback_apply hBiΨ (L' ⟨j.val, hj⟩) (Set.mem_univ _) hg_diff_Ψ
    · intro i j hi hj hi1 hj1 ζ'
      have hi_mu : i.val + 1 < μ := by have := i.isLt; omega
      have hj_mu : j.val + 1 < μ := by have := j.isLt; omega
      have htan_i := hL''_tan' ⟨i.val, hi⟩ hi1 hi_mu
      have htan_j := hL''_tan' ⟨j.val, hj⟩ hj1 hj_mu
      have hρ₁_cplx : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth
      have hcomp_c2 : ContDiffAt ℝ 2 (cplx (ρ₁ ∘ Ψ)) (sliceEmbed μ ζ' θ) := by
        have hΨ2 : ContDiffOn ℝ 2 Ψ Set.univ :=
          (hBiΨ.differentiableOn.contDiffOn_real isOpen_univ le_rfl).of_le (by simp)
        exact ((hρ₁_cplx.of_le (by simp)).comp hΨ2 (Set.mapsTo_univ _ _)).contDiffAt
          Filter.univ_mem
      have hρ_c2 : ContDiffAt ℝ 2 (cplx ρ₁) (Ψ (sliceEmbed μ ζ' θ)) :=
        ((hρ₁_cplx.of_le (by simp)).contDiffAt Filter.univ_mem)
      rw [hDθ_r0, hDθ_L i hi, hDθ_L j hj, CVField.ddbar_ofHol_ofBar]
      change LeviForm (fun y => (ρ₁ ∘ Ψ) (sliceEmbed μ y θ)) ζ'
          (sliceVField μ (L'' ⟨i.val, hi⟩) θ ζ') (sliceVField μ (L'' ⟨j.val, hj⟩) θ ζ') = _
      rw [leviForm_sliceVField htan_i htan_j θ hcomp_c2]
      change leviAt (cplx ρ₁ ∘ Ψ) (sliceEmbed μ ζ' θ)
          (L'' ⟨i.val, hi⟩ (sliceEmbed μ ζ' θ)) (L'' ⟨j.val, hj⟩ (sliceEmbed μ ζ' θ)) = _
      rw [← CVField.ddbar_ofHol_ofBar]
      dsimp only [L'']
      rw [← CVField.pullback_ofHol, ← CVField.pullback_ofBar]
      exact CVField.pullback_ddbar hBiΨ _ _ (Set.mem_univ _) hρ_c2
    · intro w hw ζ'
      have hmap_slice :
          Word.realize Dθ.L (restrictWord (μ - 1) w) =
            (Word.realize L'' w).map (sliceCVField μ θ) := by
        induction w with
        | nil => rfl
        | cons xb rest ih =>
          have hxb := hw xb (by simp)
          have hrest : ∀ x ∈ rest, 1 ≤ x.1.val ∧ x.1.val < μ - 1 :=
            fun x hx => hw x (by simp [hx])
          rw [restrictWord_cons_of_lt hxb.2, Word.realize_cons, Word.realize_cons,
            _root_.List.map_cons, ih hrest]
          congr 1
          have hL_eq := hDθ_L ⟨xb.1.val, hxb.2⟩ (lt_trans hxb.2 (by omega))
          have hxb_eq : (⟨xb.1.val, lt_trans hxb.2 (by omega)⟩ : Fin n) = xb.1 := Fin.ext rfl
          rw [hxb_eq] at hL_eq
          cases xb.2
          · simp [hL_eq, sliceCVField_ofHol]
          · simp [hL_eq, sliceCVField_ofBar]
      have hmap_pb : Word.realize L'' w = (Word.realize L' w).map (CVField.pullback Ψ) := by
        clear hw hmap_slice
        induction w with
        | nil => rfl
        | cons xb rest ih =>
          rw [Word.realize_cons, Word.realize_cons, _root_.List.map_cons, ih]
          cases xb.2 <;> simp [L'']
      have hρ₁_cplx : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth
      have hΨ_smooth : ContDiffOn ℝ ∞ Ψ Set.univ :=
        hBiΨ.differentiableOn.contDiffOn_real isOpen_univ le_rfl
      have hcomp_sm : ContDiffOn ℝ ∞ (cplx ρ₁ ∘ Ψ) Set.univ :=
        hρ₁_cplx.comp hΨ_smooth (Set.mapsTo_univ _ _)
      have hLs_L'' : ∀ Z ∈ Word.realize L'' w,
          Z.SmoothOn Set.univ ∧ IsSliceTangent μ Z.hol ∧ IsSliceTangent μ Z.bar := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨xb, hxb, rfl⟩
        have hxb_rng := hw xb hxb
        have hsm := hL''_smooth xb.1 hxb_rng.1
        have htan := hL''_tan' xb.1 hxb_rng.1 (by omega)
        cases xb.2
        · exact ⟨⟨hsm, contDiffOn_const⟩, htan, fun _ _ _ => rfl⟩
        · exact ⟨⟨contDiffOn_const, hsm⟩, fun _ _ _ => rfl, htan⟩
      have hLs_L' : ∀ Z ∈ Word.realize L' w, Z.SmoothOn Set.univ := by
        intro Z hZ
        rcases _root_.List.mem_map.mp hZ with ⟨xb, hxb, rfl⟩
        have hxb_rng := hw xb hxb
        cases xb.2
        · exact ofHol_smoothOn_of_HclassVF10 (hL'_homog xb.1 hxb_rng.1)
        · exact ofBar_smoothOn_of_HclassVF10 (hL'_homog xb.1 hxb_rng.1)
      have hDθ_cplx : cplx (Dθ.r ⟨0, hZero_lt⟩) =
          fun y => (cplx ρ₁ ∘ Ψ) (sliceEmbed μ y θ) := by
        funext y; rw [hDθ_r0]; rfl
      rw [hDθ_cplx, hmap_slice, evalListD_map_sliceCVField hμn θ hcomp_sm _ _ rfl hLs_L'' ζ',
        hmap_pb, evalListD_pullback_univ hBiΨ hρ₁_cplx hLs_L']
  -- Step 2: Hypothesis (1) of Theorem 6.3 for `Dθ`.
  have step2 :
      Dθ.r ⟨0, hZero_lt⟩ 0 = 0 ∧
      IsLocalDefining Set.univ (Dθ.r ⟨0, hZero_lt⟩) ∧
      LeviPscNear Set.univ (Dθ.r ⟨0, hZero_lt⟩) 0 ∧
      IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (Dθ.L ⟨j.val + 1, by omega⟩)) 0).det ∧
      (∀ i j : Fin (μ - 1), 1 ≤ i.val → 1 ≤ j.val → (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L i)) (CVField.ofBar (Dθ.L j)) 0 = 0) ∧
      (∀ i j : Fin (μ - 1), p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ ζ' ∈ Set.univ,
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L i)) (CVField.ofBar (Dθ.L j)) ζ' = 0) := by
    let w₀ : Cn n := Ψ (sliceOrigin μ θ)
    have hw₀_pt : w₀ = (Complex.I * θ) • Cn.e j₁ := (hΨ_origin' θ).1
    have hw₀_R : w₀ ∈ R := (hΨ_origin' θ).2.1
    have hw₀_V : w₀ ∈ subspaceV Λ.recip L_n := by
      rw [hw₀_pt]
      intro j hj
      have hne : j ≠ j₁ := fun h => hj (h ▸ orbitFirstIdx_mem B.hn Λ.recip L_n)
      simp [hne]
    have hStep2b : Dθ.r ⟨0, hZero_lt⟩ 0 = 0 := by
      rw [hDθ_r0]
      exact hVin.1 w₀ hw₀_V
    have hF_diff : Differentiable ℂ (fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ)) :=
      (hΨ_def ▸ differentiable_psiMap A).comp (differentiable_sliceEmbed μ θ)
    have hF_smooth : ContDiffOn ℝ ∞ (fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ)) Set.univ :=
      (hΨ_def ▸ contDiff_psiMap A).comp_contDiffOn (contDiff_sliceEmbed μ θ).contDiffOn
    have hStep2c : IsLocalDefining Set.univ (Dθ.r ⟨0, hZero_lt⟩) := by
      refine ⟨isOpen_univ, ?_, ?_⟩
      · rw [hDθ_r0]
        exact hρ₁_smooth.comp hF_smooth (Set.mapsTo_univ _ _)
      · intro ζ' _ hzero
        have hF_e0 : fderiv ℂ (fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ)) ζ'
            (Cn.e ⟨0, hZero_lt⟩) = Cn.e ⟨0, B.hn⟩ := by
          have h1 : HasFDerivAt (fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ))
              ((psiMapCLM A).comp (sliceLinearEmbed μ)) ζ' := by
            have hΨ_at : HasFDerivAt Ψ (psiMapCLM A) (sliceEmbed μ ζ' θ) := by
              rw [hΨ_def]; exact (psiMapCLM A).hasFDerivAt
            exact hΨ_at.comp ζ' (hasFDerivAt_sliceEmbed μ θ ζ')
          rw [h1.fderiv]
          change Ψ (sliceLinearEmbed μ (Cn.e ⟨0, hZero_lt⟩)) = Cn.e ⟨0, B.hn⟩
          have hsl : sliceLinearEmbed (n := n) μ (Cn.e ⟨0, hZero_lt⟩) = Cn.e ⟨0, B.hn⟩ := by
            apply Cn.ext
            intro j
            rw [sliceLinearEmbed_apply]
            by_cases hj : j.val < μ - 1
            · simp only [hj, ↓reduceDIte]
              by_cases hj0 : j.val = 0
              · have h2' : j = ⟨0, B.hn⟩ := Fin.ext hj0
                simp [h2']
              · have h1' : (⟨j.val, hj⟩ : Fin (μ - 1)) ≠ ⟨0, hZero_lt⟩ :=
                  fun h => hj0 (congrArg Fin.val h)
                have h2' : j ≠ ⟨0, B.hn⟩ := fun h => hj0 (congrArg Fin.val h)
                simp [h1', h2']
            · have h2' : j ≠ ⟨0, B.hn⟩ := fun h => hj (by rw [h]; exact hZero_lt)
              simp [hj, h2']
          rw [hsl]
          apply Cn.ext
          intro j
          change (∑ k : Fin n, A j k * (Cn.e ⟨0, B.hn⟩ : Cn n) k) = (Cn.e ⟨0, B.hn⟩ : Cn n) j
          have hsing : (∑ k : Fin n, A j k * (Cn.e ⟨0, B.hn⟩ : Cn n) k) = A j ⟨0, B.hn⟩ := by
            refine (Finset.sum_eq_single ⟨0, B.hn⟩ (fun k _ hk => ?_)
              (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)
            simp [hk]
          rw [hsing]
          exact hA.2.1 ⟨0, B.hn⟩ (Nat.zero_le p) j
        have hdz_one : dz ⟨0, hZero_lt⟩ (cplx (Dθ.r ⟨0, hZero_lt⟩)) ζ' = 1 := by
          have hρ₁_cplx : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth
          have hdiff_ρ : DifferentiableAt ℝ (cplx ρ₁) (Ψ (sliceEmbed μ ζ' θ)) :=
            (hρ₁_cplx.contDiffAt Filter.univ_mem).differentiableAt (by simp)
          have hcomp : cplx (Dθ.r ⟨0, hZero_lt⟩) =
              cplx ρ₁ ∘ fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ) := by
            funext y; rw [hDθ_r0]; rfl
          rw [dz, ← dAt_eq_dzDir, hcomp,
            dAt_comp_holomorphic (F := fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ))
              hdiff_ρ (hF_diff ζ'),
            hF_e0, dAt_eq_dzDir]
          exact hdz0 (Ψ (sliceEmbed μ ζ' θ))
        have hfd_c : fderiv ℝ (cplx (Dθ.r ⟨0, hZero_lt⟩)) ζ' = 0 := by
          have hzero' : fderiv ℝ (fun y : Cn (μ - 1) => ρ₁ (Ψ (sliceEmbed μ y θ))) ζ' = 0 := by
            rwa [← hDθ_r0]
          have hcomp : cplx (Dθ.r ⟨0, hZero_lt⟩) =
              Complex.ofRealCLM ∘ fun y : Cn (μ - 1) => ρ₁ (Ψ (sliceEmbed μ y θ)) := by
            funext y; rw [hDθ_r0]; rfl
          have hdiff_r :
              DifferentiableAt ℝ (fun y : Cn (μ - 1) => ρ₁ (Ψ (sliceEmbed μ y θ))) ζ' :=
            ((hρ₁_smooth.comp hF_smooth (Set.mapsTo_univ _ _)).contDiffAt
              Filter.univ_mem).differentiableAt (by simp)
          rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp ζ' hdiff_r.hasFDerivAt).fderiv, hzero']
          simp
        have hdz_zero : dz ⟨0, hZero_lt⟩ (cplx (Dθ.r ⟨0, hZero_lt⟩)) ζ' = 0 := by
          simp [dz, dzDir, hfd_c]
        rw [hdz_one] at hdz_zero
        exact one_ne_zero hdz_zero
    have hStep2a : LeviPscNear Set.univ (Dθ.r ⟨0, hZero_lt⟩) 0 := by
      have hcomp : Dθ.r ⟨0, hZero_lt⟩ =
          fun y : Cn (μ - 1) => ρ₁ (Ψ (sliceEmbed μ y θ)) := hDθ_r0
      rw [hcomp]
      exact Catlin.Cited.w4PshRestriction_leviPscNear_univ_of_differentiable hF_diff hρ₁_psh 0
    have hStep2d : IsUnit (Matrix.of fun (i j : Fin p) =>
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L ⟨i.val + 1, by omega⟩))
          (CVField.ofBar (Dθ.L ⟨j.val + 1, by omega⟩)) 0).det := by
      have hmat :
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
              (CVField.ofHol (Dθ.L ⟨i.val + 1, by omega⟩))
              (CVField.ofBar (Dθ.L ⟨j.val + 1, by omega⟩)) 0) =
          (Matrix.of fun (i j : Fin p) =>
            CVField.ddbar (cplx B'.r1)
              (CVField.ofHol (B'.L ⟨i.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩))
              (CVField.ofBar (B'.L ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩)) 0) := by
        ext i j
        simp only [Matrix.of_apply]
        have hi_lt : i.val + 1 < μ - 1 := by have := i.isLt; omega
        have hj_lt : j.val + 1 < μ - 1 := by have := j.isLt; omega
        have hi_n : i.val + 1 < n := lt_trans hi_lt hμ_sub_n
        have hj_n : j.val + 1 < n := lt_trans hj_lt hμ_sub_n
        rw [step1.2.1 ⟨i.val + 1, hi_lt⟩ ⟨j.val + 1, hj_lt⟩ hi_n hj_n
          (Nat.le_add_left 1 i.val) (Nat.le_add_left 1 j.val) 0]
        have h0_eq : sliceEmbed (n := n) μ (0 : Cn (μ - 1)) θ = sliceOrigin μ θ := rfl
        rw [h0_eq]
        change CVField.ddbar (cplx ρ₁)
            (CVField.ofHol (L' ⟨i.val + 1, hi_n⟩))
            (CVField.ofBar (L' ⟨j.val + 1, hj_n⟩)) w₀ = _
        have hcalc := (Vclass.calculus Λ).2
        have hρ1_H : cplx ρ₁ ∈ HclassFn Λ.recip 1 := by
          have h := hρ_homog ⟨0, B.hn⟩ (Or.inl rfl)
          have h0 : Λ ⟨0, B.hn⟩ = 1 := hT.isStandard.hasBaseWeights.1 B.hn
          rwa [Weight.recip_apply, h0, wtRecip_one] at h
        have hLi_H : CVField.ofHol (L' ⟨i.val + 1, hi_n⟩) ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
          have h := ofHol_mem_HclassVF (hL'_homog ⟨i.val + 1, hi_n⟩ (Nat.le_add_left 1 i.val))
          have hi2 : Λ ⟨i.val + 1, hi_n⟩ = ((2 : ℝ) : WithTop ℝ) :=
            hT.isStandard.hasBaseWeights.2 ⟨i.val + 1, hi_n⟩ (Nat.le_add_left 1 i.val)
              (Nat.succ_le_of_lt i.isLt)
          rwa [Weight.recip_apply, hi2, wtRecip_coe] at h
        have hLj_H : CVField.ofBar (L' ⟨j.val + 1, hj_n⟩) ∈ HclassVF Λ.recip (2⁻¹ : ℝ) := by
          have h := ofBar_mem_HclassVF (hL'_homog ⟨j.val + 1, hj_n⟩ (Nat.le_add_left 1 j.val))
          have hj2 : Λ ⟨j.val + 1, hj_n⟩ = ((2 : ℝ) : WithTop ℝ) :=
            hT.isStandard.hasBaseWeights.2 ⟨j.val + 1, hj_n⟩ (Nat.le_add_left 1 j.val)
              (Nat.succ_le_of_lt j.isLt)
          rwa [Weight.recip_apply, hj2, wtRecip_coe] at h
        have hdd_H : CVField.ddbar (cplx ρ₁) (CVField.ofHol (L' ⟨i.val + 1, hi_n⟩))
            (CVField.ofBar (L' ⟨j.val + 1, hj_n⟩)) ∈ HclassFn Λ.recip 0 := by
          have h := hcalc.2.2.2.1 (1 : ℝ) (2⁻¹ : ℝ) (2⁻¹ : ℝ) (cplx ρ₁) hρ1_H _ hLi_H _ hLj_H
          have hsub : (1 : ℝ) - 2⁻¹ - 2⁻¹ = 0 := by norm_num
          rwa [hsub] at h
        rw [hclassFn_zero_eq_const hT.isStandard.isFinite hdd_H w₀,
          hL'_eq_B' ⟨i.val + 1, hi_n⟩ (lt_of_lt_of_le hi_lt hμ_sub_le),
          hL'_eq_B' ⟨j.val + 1, hj_n⟩ (lt_of_lt_of_le hj_lt hμ_sub_le), hρ1_eq]
      rw [hmat]
      exact B'.bs1_inv
    have hStep2g : ∀ i j : Fin (μ - 1), 1 ≤ i.val → 1 ≤ j.val → (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L i)) (CVField.ofBar (Dθ.L j)) 0 = 0 := by
      intro i j hi1 hj1 hij
      have hi_n : i.val < n := lt_trans i.isLt hμ_sub_n
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      rw [step1.2.1 i j hi_n hj_n hi1 hj1 0, CVField.ddbar_ofHol_ofBar]
      change LeviForm ρ₁ w₀ (L' ⟨i.val, hi_n⟩ w₀) (L' ⟨j.val, hj_n⟩ w₀) = 0
      rcases hij with hi_ge | hj_ge
      · have hnull : L' ⟨i.val, hi_n⟩ w₀ ∈ DF78.nullSpace ρ₁ w₀ :=
          hRankR.1 w₀ hw₀_R ⟨i.val, hi_n⟩ hi_ge
        exact ((DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ w₀) _).2
          hnull (L' ⟨j.val, hj_n⟩ w₀)).1
      · have hnull : L' ⟨j.val, hj_n⟩ w₀ ∈ DF78.nullSpace ρ₁ w₀ :=
          hRankR.1 w₀ hw₀_R ⟨j.val, hj_n⟩ hj_ge
        exact ((DF78.memNullSpaceIff isOpen_univ hρ₁_smooth hρ₁_psh (Set.mem_univ w₀) _).2
          hnull (L' ⟨i.val, hi_n⟩ w₀)).2
    have hStep2h : ∀ i j : Fin (μ - 1), p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ ζ' ∈ Set.univ,
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L i)) (CVField.ofBar (Dθ.L j)) ζ' = 0 := by
      intro i j hi1 hj1 hjp ζ' _
      have hi_n : i.val < n := lt_trans i.isLt hμ_sub_n
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      rw [step1.2.1 i j hi_n hj_n (Nat.le_trans (Nat.le_add_left 1 p) hi1) hj1 ζ',
        hL'_eq_B' ⟨i.val, hi_n⟩ (lt_of_lt_of_le i.isLt hμ_sub_le),
        hL'_eq_B' ⟨j.val, hj_n⟩ (lt_of_lt_of_le j.isLt hμ_sub_le), ← hρ1_eq]
      exact (B'.bs2_a ⟨i.val, hi_n⟩ hi1 (lt_of_lt_of_le i.isLt hμ_sub_le)).2.1
        ⟨j.val, hj_n⟩ hj1 hjp (Ψ (sliceEmbed μ ζ' θ)) (Set.mem_univ _)
    exact ⟨hStep2b, hStep2c, hStep2a, hStep2d, hStep2g, hStep2h⟩
  -- Step 3: Hypothesis (2) of Theorem 6.3 (`rk_smooth`, `Lj_smooth`, `tang_lower`, `fields_linIndep`).
  have step3 :
      (∀ k : Fin (μ - 1), p + 1 ≤ k.val → k.val < ν → ContDiffOn ℝ ∞ (Dθ.r k) Set.univ) ∧
      (∀ j : Fin (μ - 1), 1 ≤ j.val → ContDiffOn ℝ ∞ (Dθ.L j) Set.univ) ∧
      (∀ k j : Fin (μ - 1), W4.IsActiveSystemIdx p ν k → 1 ≤ j.val → k.val < j.val →
        ∀ ζ' ∈ Set.univ, (Dθ.L j).apply (cplx (Dθ.r k)) ζ' = 0) ∧
      LinearIndependent ℂ (fun i : {j : Fin (μ - 1) // 1 ≤ j.val} => Dθ.L i.1 0) := by
    have hF_smooth : ContDiffOn ℝ ∞ (fun y : Cn (μ - 1) => Ψ (sliceEmbed μ y θ)) Set.univ :=
      (hΨ_def ▸ contDiff_psiMap A).comp_contDiffOn (contDiff_sliceEmbed μ θ).contDiffOn
    have hrk_sm : ∀ k : Fin (μ - 1), p + 1 ≤ k.val → k.val < ν →
        ContDiffOn ℝ ∞ (Dθ.r k) Set.univ := by
      intro k hk1 hkν
      have hk_n : k.val < n := lt_trans k.isLt hμ_sub_n
      have heq : Dθ.r k = fun y => B'.r ⟨k.val, hk_n⟩ (Ψ (sliceEmbed μ y θ)) := by
        funext y
        rw [sliceSystem_r_of_lt Ψ D' θ hk_n y, hB'_r]
      rw [heq]
      exact (B'.rk_smooth ⟨k.val, hk_n⟩ hk1 (lt_trans hkν hν_lt_n1)).comp
        hF_smooth (Set.mapsTo_univ _ _)
    have hLj_sm : ∀ j : Fin (μ - 1), 1 ≤ j.val → ContDiffOn ℝ ∞ (Dθ.L j) Set.univ := by
      intro j hj1
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      rw [hDθ_L j hj_n, VField.contDiffOn_iff_coeff]
      intro i
      have hi_n : i.val < n := lt_trans i.isLt hμ_sub_n
      have heq : (sliceVField μ (L'' ⟨j.val, hj_n⟩) θ).coeff i =
          fun ζ' => (EuclideanSpace.proj ⟨i.val, hi_n⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ
            (L'' ⟨j.val, hj_n⟩ (sliceEmbed μ ζ' θ)) := by
        funext ζ'
        change sliceVField μ (L'' ⟨j.val, hj_n⟩) θ ζ' i = _
        rw [sliceVField_apply_of_lt _ _ _ hi_n]
        rfl
      rw [heq]
      exact ((EuclideanSpace.proj ⟨i.val, hi_n⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        ((hL''_smooth ⟨j.val, hj_n⟩ hj1).comp (contDiff_sliceEmbed μ θ).contDiffOn
          (Set.mapsTo_univ _ _))
    have hTang : ∀ k j : Fin (μ - 1), W4.IsActiveSystemIdx p ν k → 1 ≤ j.val → k.val < j.val →
        ∀ ζ' ∈ Set.univ, (Dθ.L j).apply (cplx (Dθ.r k)) ζ' = 0 := by
      intro k j hk hj1 hkj ζ' _
      have hk_n : k.val < n := lt_trans k.isLt hμ_sub_n
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      have hj_lt : j.val < n - 1 := lt_of_lt_of_le j.isLt hμ_sub_le
      have heq_rk : Dθ.r k = fun y => B'.r ⟨k.val, hk_n⟩ (Ψ (sliceEmbed μ y θ)) := by
        funext y
        rw [sliceSystem_r_of_lt Ψ D' θ hk_n y, hB'_r]
      rw [heq_rk, step1.1 j hj_n (B'.r ⟨k.val, hk_n⟩) hj1 _ ζ', hL'_eq_B' ⟨j.val, hj_n⟩ hj_lt]
      · by_cases hjp : j.val ≤ p
        · have hk0 : k.val = 0 := by
            rcases hk with hk0 | ⟨hk1, _⟩
            · exact hk0
            · omega
          have hk_eq : (⟨k.val, hk_n⟩ : Fin n) = ⟨0, B'.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact B'.bs1_tang ⟨j.val, hj_n⟩ hj1 hjp _ (Set.mem_univ _)
        · have hjp_gt : p + 1 ≤ j.val := by omega
          have hsat := B'.bs2_a ⟨j.val, hj_n⟩ hjp_gt hj_lt
          rcases hk with hk0 | ⟨hk1, _⟩
          · have hk_eq : (⟨k.val, hk_n⟩ : Fin n) = ⟨0, B'.hn⟩ := Fin.ext hk0
            rw [hk_eq]
            exact hsat.1 _ (Set.mem_univ _)
          · exact hsat.2.2 ⟨k.val, hk_n⟩ hk1 hkj _ (Set.mem_univ _)
      · rcases hk with hk0 | ⟨hk1, hkν⟩
        · have hk_eq : (⟨k.val, hk_n⟩ : Fin n) = ⟨0, B'.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact B'.r1_def.smooth
        · exact B'.rk_smooth ⟨k.val, hk_n⟩ hk1 (lt_trans hkν hν_lt_n1)
    have hLin : LinearIndependent ℂ (fun i : {j : Fin (μ - 1) // 1 ≤ j.val} => Dθ.L i.1 0) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hp_lt : ∀ i : Fin p, i.val + 1 < μ - 1 := fun i => by have := i.isLt; omega
      let G : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx (Dθ.r ⟨0, hZero_lt⟩))
          (CVField.ofHol (Dθ.L ⟨i.val + 1, hp_lt i⟩))
          (CVField.ofBar (Dθ.L ⟨j.val + 1, hp_lt j⟩)) 0
      have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr step2.2.2.2.1
      have hc_le : ∀ k : {j : Fin (μ - 1) // 1 ≤ j.val}, k.1.val ≤ p → c k = 0 := by
        let cSub : Fin p → ℂ := fun i => c ⟨⟨i.val + 1, hp_lt i⟩, Nat.le_add_left 1 i.val⟩
        have hmul0 : G.transpose.mulVec cSub = 0 := by
          ext j
          have hlevi := congrArg (fun v => LeviForm (Dθ.r ⟨0, hZero_lt⟩) 0 v
            (Dθ.L ⟨j.val + 1, hp_lt j⟩ 0)) hc
          rw [leviForm_sum_left, LeviForm_zero_left] at hlevi
          simp only [LeviForm_smul_left] at hlevi
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : {j : Fin (μ - 1) // 1 ≤ j.val} => k.1.val ≤ p)] at hlevi
          have htail0 : ∑ k ∈ Finset.univ.filter
              (fun k : {j : Fin (μ - 1) // 1 ≤ j.val} => ¬ k.1.val ≤ p),
              c k * LeviForm (Dθ.r ⟨0, hZero_lt⟩) 0 (Dθ.L k.1 0)
                (Dθ.L ⟨j.val + 1, hp_lt j⟩ 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_filter] at hk
            have hk_ge : p + 1 ≤ k.1.val := by omega
            have h0 := step2.2.2.2.2.1 k.1 ⟨j.val + 1, hp_lt j⟩ k.2 (Nat.le_add_left 1 j.val)
              (Or.inl hk_ge)
            rw [CVField.ddbar_ofHol_ofBar] at h0
            change LeviForm (Dθ.r ⟨0, hZero_lt⟩) 0 (Dθ.L k.1 0)
              (Dθ.L ⟨j.val + 1, hp_lt j⟩ 0) = 0 at h0
            rw [h0, mul_zero]
          rw [htail0, add_zero] at hlevi
          have hsum_eq : ∑ i : Fin p, G.transpose j i * cSub i =
              ∑ k ∈ Finset.univ.filter (fun k : {j : Fin (μ - 1) // 1 ≤ j.val} => k.1.val ≤ p),
                c k * LeviForm (Dθ.r ⟨0, hZero_lt⟩) 0 (Dθ.L k.1 0)
                  (Dθ.L ⟨j.val + 1, hp_lt j⟩ 0) := by
            symm
            refine Finset.sum_bij (fun k hk => ⟨k.1.val - 1, by
                have := (Finset.mem_filter.mp hk).2; have := k.2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ hk₁ k₂ hk₂ heq => by
                have h1 := k₁.2; have h2 := k₂.2
                have hval : k₁.1.val - 1 = k₂.1.val - 1 := congrArg Fin.val heq
                exact Subtype.ext (Fin.ext (by omega)))
              (fun i _ => ⟨⟨⟨i.val + 1, hp_lt i⟩, Nat.le_add_left 1 i.val⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩,
                Fin.ext (by simp)⟩)
              (fun k hk => by
                have hk1 := k.2
                have hk_lt_mu := k.1.isLt
                have hk_eq : (⟨(k.1.val - 1) + 1, by omega⟩ : Fin (μ - 1)) = k.1 :=
                  Fin.ext (by dsimp; omega)
                have hk_sub : (⟨⟨(k.1.val - 1) + 1, by omega⟩, by dsimp; omega⟩ :
                    {j : Fin (μ - 1) // 1 ≤ j.val}) = k := Subtype.ext hk_eq
                dsimp only [G, Matrix.transpose_apply, Matrix.of_apply, cSub]
                rw [hk_sub, hk_eq, CVField.ddbar_ofHol_ofBar]
                change c k * leviAt (cplx (Dθ.r ⟨0, hZero_lt⟩)) 0 (Dθ.L k.1 0)
                    (Dθ.L ⟨j.val + 1, hp_lt j⟩ 0) = _
                rw [mul_comm])
          change (∑ i : Fin p, G.transpose j i * cSub i) = 0
          rw [hsum_eq, hlevi]
        have hGt_det : IsUnit G.transpose.det := by
          rw [Matrix.det_transpose]
          exact step2.2.2.2.1
        have hcSub0 : cSub = 0 := by
          calc cSub = (G.transpose⁻¹ * G.transpose).mulVec cSub := by
                rw [Matrix.nonsing_inv_mul _ hGt_det, Matrix.one_mulVec]
            _ = G.transpose⁻¹.mulVec (G.transpose.mulVec cSub) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
        intro k hkp
        let i : Fin p := ⟨k.1.val - 1, by have := k.2; omega⟩
        have hk_eq : k = ⟨⟨i.val + 1, hp_lt i⟩, Nat.le_add_left 1 i.val⟩ :=
          Subtype.ext (Fin.ext (by dsimp [i]; have := k.2; omega))
        rw [hk_eq]
        exact congrFun hcSub0 i
      have hc_all : ∀ d : ℕ, ∀ k : {j : Fin (μ - 1) // 1 ≤ j.val},
          (μ - 1) - k.1.val = d → c k = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro k hkd
          by_cases hkp : k.1.val ≤ p
          · exact hc_le k hkp
          · have hk1 : p + 1 ≤ k.1.val := by omega
            have hk_n : k.1.val < n := lt_trans k.1.isLt hμ_sub_n
            have hcoord := congrArg (fun v : Cn (μ - 1) => v k.1) hc
            change (EuclideanSpace.proj k.1)
              (∑ r : {j : Fin (μ - 1) // 1 ≤ j.val}, c r • Dθ.L r.1 0) = 0 at hcoord
            rw [map_sum (EuclideanSpace.proj k.1)] at hcoord
            change (∑ r : {j : Fin (μ - 1) // 1 ≤ j.val}, (c r • Dθ.L r.1 0) k.1) = 0 at hcoord
            have hterm : ∀ r : {j : Fin (μ - 1) // 1 ≤ j.val},
                (c r • Dθ.L r.1 0) k.1 = if r = k then c k else 0 := by
              intro r
              by_cases hrp : r.1.val ≤ p
              · have hrk : r ≠ k := fun h => by subst h; omega
                simp [hrk, hc_le r hrp]
              · have hr1 : p + 1 ≤ r.1.val := by omega
                have hr_n : r.1.val < n := lt_trans r.1.isLt hμ_sub_n
                have hr_mu : r.1.val + 1 < μ := by have := r.1.isLt; omega
                rcases lt_trichotomy r.1.val k.1.val with hlt | heq | hgt
                · have hrk : r ≠ k := fun h => by subst h; omega
                  simp only [hrk, ↓reduceIte]
                  obtain ⟨dCoeff, hdCoeff⟩ := hL''_tri' ⟨r.1.val, hr_n⟩ hr1 hr_mu
                  have hval : Dθ.L r.1 0 k.1 = L'' ⟨r.1.val, hr_n⟩ (sliceOrigin μ θ) ⟨k.1.val, hk_n⟩ := by
                    rw [hDθ_L r.1 hr_n, sliceVField_apply_of_lt _ _ _ hk_n]
                    rfl
                  have hL_eval := hdCoeff (sliceOrigin μ θ)
                  have hek : (Cn.e ⟨r.1.val, hr_n⟩ : Cn n) ⟨k.1.val, hk_n⟩ = 0 := by
                    have hne : (⟨k.1.val, hk_n⟩ : Fin n) ≠ ⟨r.1.val, hr_n⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simp [hne]
                  have hsum0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                      dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) ⟨k.1.val, hk_n⟩ = 0 := by
                    change (EuclideanSpace.proj (⟨k.1.val, hk_n⟩ : Fin n))
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                          dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) = 0
                    rw [map_sum (EuclideanSpace.proj (⟨k.1.val, hk_n⟩ : Fin n))]
                    refine Finset.sum_eq_zero fun j hj => ?_
                    rw [Finset.mem_filter] at hj
                    have hle : Λ ⟨r.1.val, hr_n⟩ ≤ Λ ⟨k.1.val, hk_n⟩ :=
                      Λ.mono (Fin.mk_le_mk.mpr (le_of_lt hlt))
                    have hne : (⟨k.1.val, hk_n⟩ : Fin n) ≠ j :=
                      fun h => not_lt_of_ge hle (h ▸ hj.2)
                    change dCoeff j (sliceOrigin μ θ) * (Cn.e j : Cn n) ⟨k.1.val, hk_n⟩ = 0
                    simp [hne]
                  have h0 : Dθ.L r.1 0 k.1 = 0 := by
                    rw [hval, hL_eval]
                    change (Cn.e ⟨r.1.val, hr_n⟩ : Cn n) ⟨k.1.val, hk_n⟩ +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                        dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) ⟨k.1.val, hk_n⟩ = 0
                    rw [hek, hsum0, add_zero]
                  change c r * Dθ.L r.1 0 k.1 = 0
                  rw [h0, mul_zero]
                · have hrk : r = k := Subtype.ext (Fin.ext heq)
                  subst hrk
                  simp only [↓reduceIte]
                  obtain ⟨dCoeff, hdCoeff⟩ := hL''_tri' ⟨r.1.val, hr_n⟩ hr1 hr_mu
                  have hval : Dθ.L r.1 0 r.1 = L'' ⟨r.1.val, hr_n⟩ (sliceOrigin μ θ) ⟨r.1.val, hr_n⟩ := by
                    rw [hDθ_L r.1 hr_n, sliceVField_apply_of_lt _ _ _ hr_n]
                    rfl
                  have hL_eval := hdCoeff (sliceOrigin μ θ)
                  have hek : (Cn.e ⟨r.1.val, hr_n⟩ : Cn n) ⟨r.1.val, hr_n⟩ = 1 := by simp
                  have hsum0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                      dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) ⟨r.1.val, hr_n⟩ = 0 := by
                    change (EuclideanSpace.proj (⟨r.1.val, hr_n⟩ : Fin n))
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                          dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) = 0
                    rw [map_sum (EuclideanSpace.proj (⟨r.1.val, hr_n⟩ : Fin n))]
                    refine Finset.sum_eq_zero fun j hj => ?_
                    rw [Finset.mem_filter] at hj
                    have hne : (⟨r.1.val, hr_n⟩ : Fin n) ≠ j :=
                      fun h => ne_of_gt hj.2 (congrArg Λ h)
                    change dCoeff j (sliceOrigin μ θ) * (Cn.e j : Cn n) ⟨r.1.val, hr_n⟩ = 0
                    simp [hne]
                  have h1 : Dθ.L r.1 0 r.1 = 1 := by
                    rw [hval, hL_eval]
                    change (Cn.e ⟨r.1.val, hr_n⟩ : Cn n) ⟨r.1.val, hr_n⟩ +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => Λ j < Λ ⟨r.1.val, hr_n⟩),
                        dCoeff j (sliceOrigin μ θ) • (Cn.e j : Cn n)) ⟨r.1.val, hr_n⟩ = 1
                    rw [hek, hsum0, add_zero]
                  change c r * Dθ.L r.1 0 r.1 = c r
                  rw [h1, mul_one]
                · have hrk : r ≠ k := fun h => by subst h; omega
                  have hrd_lt : (μ - 1) - r.1.val < d := by
                    have := r.1.isLt; have := k.1.isLt; omega
                  simp [hrk, ih ((μ - 1) - r.1.val) hrd_lt r rfl]
            rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_ite_eq'] at hcoord
            simpa using hcoord
      intro k
      exact hc_all ((μ - 1) - k.1.val) k rfl
    exact ⟨hrk_sm, hLj_sm, hTang, hLin⟩
  -- Step 4: Hypothesis (3) of Theorem 6.3 (`word_props`, `word_eval_ne_zero`, `rj_eq`).
  have step4 :
      ∀ (ΛW : Weight (μ - 1)),
        (∀ j : Fin (μ - 1), j.val < ν → ΛW.recip j = Λ.recip ⟨j.val, lt_trans j.isLt hμ_sub_n⟩) →
        (∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν → Dθ.c j = ΛW.toRealTuple j) ∧
        (∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν →
          (Dθ.w j).IsStepWord p j ∧
          (Dθ.w j).IsOrdered ∧
          (Dθ.w j).head?.map Prod.fst = some j ∧
          (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
            ((Dθ.w j).countIdx k : ℝ) * ΛW.recip k) = 1) ∧
        (∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν →
          evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L (Dθ.w j)) 0 ≠ 0) ∧
        (∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν → ∀ ζ' ∈ Set.univ,
          Dθ.r j ζ' = realPartChoice (Dθ.useIm j)
            (evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L (Dθ.w j).tail) ζ')) := by
    intro ΛW hPre
    have hc_eq_Λ : ∀ k : Fin n, p + 1 ≤ k.val → k.val < ν → B'.c k = Λ.toRealTuple k := by
      intro k hk1 hkν
      have hk_lt : k.val < n - 1 := lt_trans hkν hν_lt_n1
      have h1 : commutatorEntry B' k.val = (Λ.prefixTuple (n - 1)).get ⟨k.val, hk_lt⟩ := by
        rw [← commutatorMultitypeV_get B' ⟨k.val, hk_lt⟩, hB'_mt]
      rw [commutatorEntry_of_between B' k hk1 hk_lt, Weight.prefixTuple_get_of_lt Λ ⟨k.val, hk_lt⟩ k.isLt] at h1
      have hfin := hT.isStandard.isFinite k
      rw [← Λ.coe_toRealTuple_of_ne_top hfin] at h1
      exact WithTop.coe_inj.mp h1
    have hc_eq : ∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν → Dθ.c j = ΛW.toRealTuple j := by
      intro j hj1 hjν
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      rw [sliceSystem_c_of_lt Ψ D' θ hj_n, ← hB'_c, hc_eq_Λ ⟨j.val, hj_n⟩ hj1 hjν]
      simp only [Weight.toRealTuple, hPre j hjν]
    have hw_props : ∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν →
        (Dθ.w j).IsStepWord p j ∧
        (Dθ.w j).IsOrdered ∧
        (Dθ.w j).head?.map Prod.fst = some j ∧
        (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
          ((Dθ.w j).countIdx k : ℝ) * ΛW.recip k) = 1 := by
      intro j hj1 hjν
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      let j' : Fin n := ⟨j.val, hj_n⟩
      have hj_lt : j'.val < n - 1 := lt_trans hjν hν_lt_n1
      obtain ⟨hlen, hord, hadm, hcval, _⟩ := B'.bs2_b j' hj1 hj_lt
      have hw_lt : ∀ x ∈ B'.w j', x.1.val < μ - 1 := fun x hx =>
        lt_of_le_of_lt (hadm.1.2 x hx).2 j.isLt
      have hw_eq : Dθ.w j = restrictWord (μ - 1) (B'.w j') := by
        rw [sliceSystem_w_of_lt Ψ D' θ hj_n, hB'_w]
      rw [hw_eq]
      refine ⟨?_, isOrdered_restrictWord hw_lt hord, ?_, ?_⟩
      · refine ⟨?_, fun y hy => ?_⟩
        · rw [length_restrictWord_of_forall_lt hw_lt]
          exact hadm.1.1
        · simp only [restrictWord, _root_.List.mem_filterMap] at hy
          rcases hy with ⟨x, hx, hx_eq⟩
          by_cases hx_lt : x.1.val < μ - 1
          · simp only [hx_lt, ↓reduceDIte, Option.some.injEq] at hx_eq
            subst hx_eq
            exact hadm.1.2 x hx
          · simp [hx_lt] at hx_eq
      · cases hw_cons : B'.w j' with
        | nil => simp [hw_cons] at hlen
        | cons xb rest =>
          have hxb_lt : xb.1.val < μ - 1 := hw_lt xb (by rw [hw_cons]; simp)
          rw [restrictWord_cons_of_lt hxb_lt]
          simp only [_root_.List.head?_cons, Option.map_some]
          congr 1
          have hxb_le : xb.1.val ≤ j.val := (hadm.1.2 xb (by rw [hw_cons]; simp)).2
          have hcnt_pos : 0 < (B'.w j').countIdx j' := hadm.2.1
          rw [Word.countIdx, _root_.List.length_pos_iff_exists_mem] at hcnt_pos
          rcases hcnt_pos with ⟨y, hy⟩
          rw [_root_.List.mem_filter] at hy
          have hy_j : y.1 = j' := of_decide_eq_true hy.2
          have hy_le_xb : y.1.val ≤ xb.1.val := by
            rw [hw_cons, Word.IsOrdered, _root_.List.map_cons, _root_.List.pairwise_cons] at hord
            rcases _root_.List.mem_cons.mp (by rw [hw_cons] at hy; exact hy.1) with rfl | hy_rest
            · exact le_rfl
            · exact hord.1 y.1 (_root_.List.mem_map.mpr ⟨y, hy_rest, rfl⟩)
          exact Fin.ext (by dsimp; rw [hy_j] at hy_le_xb; exact le_antisymm hxb_le hy_le_xb)
      · have hsplit :
            (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
              ((restrictWord (μ - 1) (B'.w j')).countIdx k : ℝ) * ΛW.recip k) =
            (B'.w j').lowerWeightSum p j' B'.c + ((B'.w j').countIdx j' : ℝ) / B'.c j' := by
          have hsum1 :
              (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
                ((restrictWord (μ - 1) (B'.w j')).countIdx k : ℝ) * ΛW.recip k) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
                ((B'.w j').countIdx ⟨k.val, lt_trans k.isLt hμ_sub_n⟩ : ℝ) /
                  B'.c ⟨k.val, lt_trans k.isLt hμ_sub_n⟩ := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_le : k.val ≤ j.val := (Finset.mem_filter.mp hk).2.2
            have hk1 : p + 1 ≤ k.val := (Finset.mem_filter.mp hk).2.1
            have hkν : k.val < ν := lt_of_le_of_lt hk_le hjν
            have hk_n : k.val < n := lt_trans k.isLt hμ_sub_n
            rw [countIdx_restrictWord (le_of_lt hμ_sub_n) hw_lt k, hPre k hkν,
              hc_eq_Λ ⟨k.val, hk_n⟩ hk1 hkν, Weight.toRealTuple, div_inv_eq_mul]
          rw [hsum1]
          have hset : Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val) =
              insert j (Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val < j.val)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hj_notMem : j ∉ Finset.univ.filter
              (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val < j.val) := by simp
          rw [hset, Finset.sum_insert hj_notMem, add_comm]
          congr 1
          unfold Word.lowerWeightSum
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun k _ => ⟨k.val, lt_trans k.isLt hμ_sub_n⟩) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨_, hk1, hkj⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hkj⟩
          · intro k₁ _ k₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro k' hk'
            rcases Finset.mem_filter.mp hk' with ⟨_, hk1, hkj⟩
            exact ⟨⟨k'.val, lt_trans hkj j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hkj⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hsplit, ← hcval]
        exact Word.lowerWeightSum_add_div_cVal_eq_one hadm
    have hword_ne : ∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν →
        evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L (Dθ.w j)) 0 ≠ 0 := by
      intro j hj1 hjν
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      let j' : Fin n := ⟨j.val, hj_n⟩
      have hj_lt : j'.val < n - 1 := lt_trans hjν hν_lt_n1
      obtain ⟨hlen, _, hadm, _, hne0⟩ := B'.bs2_b j' hj1 hj_lt
      have hw_rng : ∀ x ∈ B'.w j', 1 ≤ x.1.val ∧ x.1.val < μ - 1 := fun x hx =>
        ⟨Nat.le_trans (Nat.le_add_left 1 p) (hadm.1.2 x hx).1,
          lt_of_le_of_lt (hadm.1.2 x hx).2 j.isLt⟩
      have hw_eq : Dθ.w j = restrictWord (μ - 1) (B'.w j') := by
        rw [sliceSystem_w_of_lt Ψ D' θ hj_n, hB'_w]
      rw [hw_eq, step1.2.2 (B'.w j') hw_rng 0]
      let Ls := Word.realize L' (B'.w j')
      have heq_len : Ls.length = (B'.w j').length := Word.length_realize L' (B'.w j')
      have hLs_len : 2 ≤ Ls.length := by
        rw [heq_len]
        exact le_trans (by norm_num) hlen
      let σ : Fin Ls.length → ℝ := fun i =>
        Λ.recip ((B'.w j').get ⟨i.val, heq_len ▸ i.isLt⟩).1
      have hLs_mem : ∀ i : Fin Ls.length,
          Ls.get i ∈ HclassVF Λ.recip (σ i) ∧ (Ls.get i).IsPure := by
        intro i
        let i' : Fin (B'.w j').length := ⟨i.val, heq_len ▸ i.isLt⟩
        have hget : Ls.get i =
            (if ((B'.w j').get i').2 then CVField.ofBar (L' ((B'.w j').get i').1)
             else CVField.ofHol (L' ((B'.w j').get i').1)) := by
          change Ls[i.val] = if ((B'.w j')[i.val]'(heq_len ▸ i.isLt)).2 then
              CVField.ofBar (L' ((B'.w j')[i.val]'(heq_len ▸ i.isLt)).1)
            else CVField.ofHol (L' ((B'.w j')[i.val]'(heq_len ▸ i.isLt)).1)
          simp only [Ls, Word.realize, _root_.List.getElem_map]
        have hx1 : 1 ≤ ((B'.w j').get i').1.val :=
          (hw_rng _ (_root_.List.get_mem _ _)).1
        have hL_hom := hL'_homog _ hx1
        rw [hget]
        cases hxb2 : ((B'.w j').get i').2
        · exact ⟨ofHol_mem_HclassVF hL_hom, CVField.isPure_ofHol _⟩
        · exact ⟨ofBar_mem_HclassVF hL_hom, CVField.isPure_ofBar _⟩
      have hσ_sum : (∑ i : Fin Ls.length, σ i) = 1 := by
        have h1 : (∑ i : Fin Ls.length, σ i) =
            ∑ i : Fin (B'.w j').length, Λ.recip ((B'.w j').get i).1 := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, heq_len ▸ i.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun i _ => ⟨⟨i.val, heq_len.symm ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [h1, sum_fin_length_eq_sum_countIdx]
        have hsum_filt :
            (∑ k : Fin n, ((B'.w j').countIdx k : ℝ) * Λ.recip k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val ≤ j.val),
              ((Dθ.w j).countIdx k : ℝ) * ΛW.recip k := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val)]
          have hnot : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (p + 1 ≤ k.val ∧ k.val ≤ j.val)),
              ((B'.w j').countIdx k : ℝ) * Λ.recip k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_filter] at hk
            have hcnt0 : (B'.w j').countIdx k = 0 := by
              rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
              intro x hx hxk
              have h1' : x.1 = k := of_decide_eq_true hxk
              have h2' := hadm.1.2 x hx
              exact hk.2 ⟨h1' ▸ h2'.1, h1' ▸ h2'.2⟩
            simp [hcnt0]
          rw [hnot, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨k.val, lt_of_le_of_lt (Finset.mem_filter.mp hk).2.2 j.isLt⟩)
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun k hk => ⟨⟨k.val, lt_trans k.isLt hμ_sub_n⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩)
            (fun k hk => ?_)
          have hkj : k.val ≤ j.val := (Finset.mem_filter.mp hk).2.2
          have hkν : k.val < ν := lt_of_le_of_lt hkj hjν
          have hk_lt : k.val < μ - 1 := lt_of_le_of_lt hkj j.isLt
          have hcnt : (B'.w j').countIdx k = (Dθ.w j).countIdx ⟨k.val, hk_lt⟩ := by
            rw [hw_eq, countIdx_restrictWord (le_of_lt hμ_sub_n) (fun x hx => (hw_rng x hx).2)]
          have hrec := hPre ⟨k.val, hk_lt⟩ hkν
          have hk_eq : (⟨k.val, lt_trans hk_lt hμ_sub_n⟩ : Fin n) = k := Fin.ext rfl
          rw [hk_eq] at hrec
          rw [hcnt, hrec]
        rw [hsum_filt]
        exact (hw_props j hj1 hjν).2.2.2
      have hρ₁_H : cplx ρ₁ ∈ HclassFn Λ.recip 1 := by
        have h := hρ_homog ⟨0, B.hn⟩ (Or.inl rfl)
        have h0 : Λ ⟨0, B.hn⟩ = 1 := hT.isStandard.hasBaseWeights.1 B.hn
        rwa [Weight.recip_apply, h0, wtRecip_one] at h
      obtain ⟨c_const, hc_const⟩ :=
        ((W4.listWeight Λ hT.isStandard.isFinite hρ₁_H Ls hLs_len σ hLs_mem).2.2.2.2 hσ_sum).1
      have hLs_B' : Ls = Word.realize B'.L (B'.w j') := by
        refine _root_.List.map_congr_left fun x hx => ?_
        have hlt : x.1.val < n - 1 := lt_of_lt_of_le (hw_rng x hx).2 hμ_sub_le
        rw [hL'_eq_B' x.1 hlt]
      rw [hc_const (Ψ (sliceEmbed μ 0 θ)), ← hc_const 0, hLs_B', ← hρ1_eq]
      exact hne0
    have hrj_eq : ∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν → ∀ ζ' ∈ Set.univ,
        Dθ.r j ζ' = realPartChoice (Dθ.useIm j)
          (evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L (Dθ.w j).tail) ζ') := by
      intro j hj1 hjν ζ' _
      have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
      let j' : Fin n := ⟨j.val, hj_n⟩
      have hj_lt : j'.val < n - 1 := lt_trans hjν hν_lt_n1
      obtain ⟨_, _, hadm, _, _⟩ := B'.bs2_b j' hj1 hj_lt
      have hw_lt : ∀ x ∈ B'.w j', x.1.val < μ - 1 := fun x hx =>
        lt_of_le_of_lt (hadm.1.2 x hx).2 j.isLt
      have hw_tail : ∀ x ∈ (B'.w j').tail, 1 ≤ x.1.val ∧ x.1.val < μ - 1 := fun x hx => by
        have hx' := _root_.List.mem_of_mem_tail hx
        exact ⟨Nat.le_trans (Nat.le_add_left 1 p) (hadm.1.2 x hx').1, hw_lt x hx'⟩
      have hw_eq0 : Dθ.w j = restrictWord (μ - 1) (B'.w j') := by
        rw [sliceSystem_w_of_lt Ψ D' θ hj_n, hB'_w]
      have hw_eq : (Dθ.w j).tail = restrictWord (μ - 1) (B'.w j').tail := by
        rw [hw_eq0, restrictWord_tail (μ - 1) hw_lt]
      rw [hw_eq, step1.2.2 (B'.w j').tail hw_tail ζ', sliceSystem_r_of_lt Ψ D' θ hj_n ζ',
        sliceSystem_useIm_of_lt Ψ D' θ hj_n, ← hB'_r, ← hB'_useIm]
      have hreal_eq : Word.realize L' (B'.w j').tail = Word.realize B'.L (B'.w j').tail := by
        refine _root_.List.map_congr_left fun x hx => ?_
        have hlt : x.1.val < n - 1 := lt_of_lt_of_le (hw_tail x hx).2 hμ_sub_le
        rw [hL'_eq_B' x.1 hlt]
      rw [hreal_eq, ← hρ1_eq]
      exact B'.bs2_d j' hj1 hj_lt (Ψ (sliceEmbed μ ζ' θ)) (Set.mem_univ _)
    exact ⟨hc_eq, hw_props, hword_ne, hrj_eq⟩
  -- Step 5: Hypothesis (3') (`pivot_ne_zero`).
  have step5 :
      ∀ j : Fin (μ - 1), p + 1 ≤ j.val → j.val < ν →
        (Dθ.L j).apply (cplx (Dθ.r j)) 0 ≠ 0 := by
    intro j hj1 hjν
    have hj_n : j.val < n := lt_trans j.isLt hμ_sub_n
    let j' : Fin n := ⟨j.val, hj_n⟩
    have hj_lt : j'.val < n - 1 := lt_trans hjν hν_lt_n1
    have heq_r : Dθ.r j = fun y => B'.r j' (Ψ (sliceEmbed μ y θ)) := by
      funext y
      rw [sliceSystem_r_of_lt Ψ D' θ hj_n y, hB'_r]
    rw [heq_r, step1.1 j hj_n (B'.r j') (Nat.le_trans (Nat.le_add_left 1 p) hj1)
        (B'.rk_smooth j' hj1 hj_lt) 0,
      hL'_eq_B' j' hj_lt]
    have hcalc := (Vclass.calculus Λ).2
    have hrj_H : cplx (B'.r j') ∈ HclassFn Λ.recip (Λ.recip j') := by
      rw [hB'_r]
      exact hρ_homog j' (Or.inr ⟨hj1, hj_lt⟩)
    have hLj_H : CVField.ofHol (B'.L j') ∈ HclassVF Λ.recip (Λ.recip j') := by
      rw [← hL'_eq_B' j' hj_lt]
      exact ofHol_mem_HclassVF (hL'_homog j' (Nat.le_trans (Nat.le_add_left 1 p) hj1))
    have hdiag_H : (B'.L j').apply (cplx (B'.r j')) ∈ HclassFn Λ.recip 0 := by
      have h := hcalc.1 (Λ.recip j') (Λ.recip j') (cplx (B'.r j')) hrj_H _ hLj_H
      rwa [CVField.apply_ofHol, sub_self] at h
    rw [hclassFn_zero_eq_const hT.isStandard.isFinite hdiag_H (Ψ (sliceEmbed μ 0 θ))]
    exact B'.bs2_e j' hj1 hj_lt
  -- Common `Thm63Hyp` builder for any weight `ΛW` agreeing with `Λ` on `< ν`.
  let mkHyp :
      ∀ (ΛW : Weight (μ - 1)),
        ΛW.InGammaNV (ν + 1) →
        IsStandardWeight p ΛW →
        (∀ j : Fin (μ - 1), j.val < ν → ΛW.recip j = Λ.recip ⟨j.val, lt_trans j.isLt hμ_sub_n⟩) →
        (∀ w : Word (μ - 1),
          w.IsRangeWord (p + 1) ((μ - 1) - 1) →
          w.IsOrdered →
          (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val),
            (w.countIdx k : ℝ) * ΛW.recip k) < 1 →
          evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L w) 0 = 0) →
        W4.Thm63Hyp Set.univ 0 p ν ΛW Dθ := fun ΛW hΓ hStd hPre hSub =>
    { hpv := hν_lo
      hvn := le_of_lt hν_lt_mu
      hz₀ := Set.mem_univ 0
      rk_smooth := step3.1
      Lj_smooth := step3.2.1
      inGammaNV := hΓ
      isStandard := hStd
      c_eq := (step4 ΛW hPre).1
      r1_zero := step2.1
      r1_def := step2.2.1
      r1_psc := step2.2.2.1
      levi_special_inv := step2.2.2.2.1
      levi_nonspecial_zero_at := step2.2.2.2.2.1
      levi_mixed_zero_on := step2.2.2.2.2.2
      tang_lower := step3.2.2.1
      fields_linIndep := step3.2.2.2
      word_props := (step4 ΛW hPre).2.1
      word_eval_ne_zero := (step4 ΛW hPre).2.2.1
      rj_eq := (step4 ΛW hPre).2.2.2
      pivot_ne_zero := step5
      subweight_lists_zero := hSub }
  -- Step 6: Hypothesis (4) for `Λ̄`, yielding `Thm63Hyp`, `Thm63Concl`, and `Bθ` data.
  have step6 : W4.Thm63Hyp Set.univ 0 p ν (barLambdaWeight μ ν hbar) Dθ := by
    refine mkHyp (barLambdaWeight μ ν hbar) hbarGamma hbarStd ?_ ?_
    · intro j hj
      rw [barLambdaWeight_recip_eq μ (le_of_lt hν_lt_n) hbar,
        barLambdaRecip_of_lt _ _ hj (lt_trans hj hν_lt_n)]
    · intro w hw_rng hw_ord hw_sum
      let w' : Word n := liftWord (μ - 1) (le_of_lt hμ_sub_n) w
      have hw'_rng : ∀ x ∈ w', p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ := by
        intro x hx
        rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact ⟨(hw_rng.2 y hy).1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt y.1.isLt) hμ_sub_lt⟩
      have hw'_rng1 : ∀ x ∈ w', 1 ≤ x.1.val ∧ x.1.val < μ - 1 := by
        intro x hx
        rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact ⟨Nat.le_trans (Nat.le_add_left 1 p) (hw_rng.2 y hy).1, y.1.isLt⟩
      have hw'_ord : w'.IsOrdered := isOrdered_liftWord (le_of_lt hμ_sub_n) hw_ord
      have hw'_sum : barLowerSum p ν Λ.recip w' + (barUpperCount ν μ w' : ℝ) / barLam < 1 := by
        have heq_sum :
            barLowerSum p ν Λ.recip w' + (barUpperCount ν μ w' : ℝ) / barLam =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * (barLambdaWeight μ ν hbar).recip k := by
          rw [barLambdaWeight_recip_eq μ (le_of_lt hν_lt_n) hbar]
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val))
            (fun k : Fin (μ - 1) => k.val < ν)]
          congr 1
          · unfold barLowerSum
            refine Finset.sum_bij
              (fun k hk => ⟨k.val, lt_trans (mem_barLowerFinset_iff.mp hk).2 hν_lt_mu⟩)
              ?_ ?_ ?_ ?_
            · intro k hk
              rw [mem_barLowerFinset_iff] at hk
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, hk.2⟩
            · intro _ _ _ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨k.val, lt_trans k.isLt hμ_sub_n⟩,
                mem_barLowerFinset_iff.mpr hk, Fin.ext rfl⟩
            · intro k hk
              rw [mem_barLowerFinset_iff] at hk
              have hk_lt_mu : k.val < μ - 1 := lt_trans hk.2 hν_lt_mu
              rw [barLambdaRecip_of_lt _ _ hk.2 k.isLt]
              have hcnt := countIdx_liftWord_of_lt (le_of_lt hμ_sub_n) w ⟨k.val, hk_lt_mu⟩
              have hk_eq : (⟨k.val, lt_trans hk_lt_mu hμ_sub_n⟩ : Fin n) = k := Fin.ext rfl
              rw [hk_eq] at hcnt
              change (w'.countIdx k : ℝ) * Λ.recip k =
                (w.countIdx ⟨k.val, hk_lt_mu⟩ : ℝ) * Λ.recip ⟨k.val, k.isLt⟩
              rw [hcnt]
          · unfold barUpperCount
            rw [Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_bij (fun k hk =>
                ⟨k.val, Nat.lt_sub_of_add_lt (mem_barUpperFinset_iff.mp hk).2⟩)
              ?_ ?_ ?_ ?_
            · intro k hk
              rw [mem_barUpperFinset_iff] at hk
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hν_lo hk.1⟩,
                  not_lt.mpr hk.1⟩
            · intro _ _ _ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨k.val, lt_trans k.isLt hμ_sub_n⟩,
                mem_barUpperFinset_iff.mpr
                  ⟨not_lt.mp hk.2, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt k.isLt) hμ_sub_lt⟩,
                Fin.ext rfl⟩
            · intro k hk
              rw [mem_barUpperFinset_iff] at hk
              have hk_lt_mu : k.val < μ - 1 := Nat.lt_sub_of_add_lt hk.2
              rw [barLambdaRecip_of_ge _ _ hk.1, div_eq_mul_inv]
              have hcnt := countIdx_liftWord_of_lt (le_of_lt hμ_sub_n) w ⟨k.val, hk_lt_mu⟩
              have hk_eq : (⟨k.val, lt_trans hk_lt_mu hμ_sub_n⟩ : Fin n) = k := Fin.ext rfl
              rw [hk_eq] at hcnt
              change (w'.countIdx k : ℝ) * barLam⁻¹ =
                (w.countIdx ⟨k.val, hk_lt_mu⟩ : ℝ) * barLam⁻¹
              rw [hcnt]
        linarith
      have heq_eval : evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L w) 0 =
          evalListD (cplx ρ₁) (Word.realize L' w') (Ψ (sliceOrigin μ θ)) := by
        have hrw := restrictWord_liftWord (n := n) (m := μ - 1) (le_of_lt hμ_sub_n) w
        conv_lhs => rw [← hrw]
        exact step1.2.2 w' hw'_rng1 0
      rw [heq_eval]
      exact hSubweightR' w' hw'_ord hw'_rng hw'_sum (Ψ (sliceOrigin μ θ)) (hΨ_origin' θ).2.1
  have hConcl_bar :
      W4.Thm63Concl Set.univ 0 p ν (barLambdaWeight μ ν hbar) Dθ :=
    h63_ν Set.univ 0 (barLambdaWeight μ ν hbar) Dθ step6
  have step6_concl :
      ∃ Bθ : BoundarySystem (μ - 1) Set.univ 0 p ν,
        Bθ.toBoundaryData = Dθ ∧
        commutatorMultitypeV Bθ = Λ.prefixTuple ν ∧
        ((barLam : ℝ) : WithTop ℝ) ≤ Dθ.cStar Set.univ p ν 0 := by
    rcases hConcl_bar with ⟨Bθ, hBθ_data, hBθ_mt, hBθ_cStar⟩
    refine ⟨Bθ, hBθ_data, ?_, ?_⟩
    · rw [hBθ_mt]
      apply WeightTuple.ext
      intro i
      rw [Weight.prefixTuple_get_of_lt _ i (lt_trans i.isLt hν_lt_mu),
        Weight.prefixTuple_get_of_lt _ i (lt_trans i.isLt hν_lt_n)]
      rw [barLambdaWeight, W4.extendWeight_apply_of_lt _ hbar ⟨i.val, lt_trans i.isLt hν_lt_mu⟩ i.isLt,
        W4.prefixWeight_apply_of_lt Λ i (lt_trans i.isLt hν_lt_n)]
    · have hle := hBθ_cStar hν_lt_mu
      have hbar_val : barLambdaWeight μ ν hbar ⟨ν, hν_lt_mu⟩ = (barLam : WithTop ℝ) := by
        rw [barLambdaWeight, W4.extendWeight_apply_of_ge _ hbar _ le_rfl]
      rwa [hbar_val] at hle
  -- Step 7: Real-slice strengthening `θ.im = 0` via weight `Λ♯` and `lem76`.
  have step7 :
      θ.im = 0 →
        Λ ⟨ν, hν_lt_n⟩ ≤ Dθ.cStar Set.univ p ν 0 ∧
        ((barLam : ℝ) : WithTop ℝ) < Λ ⟨ν, hν_lt_n⟩ := by
    intro hθ
    have hlam_nu_adm : Λ.toRealTuple ⟨ν, hν_lt_n⟩ ∈ W4.adm (W4.prefixWeight ν Λ) :=
      W4.toRealTuple_mem_adm_prefixWeight Λ hν_lt_n (hT.isStandard.isFinite ⟨ν, hν_lt_n⟩)
    let Λsharp : Weight (μ - 1) := W4.extendWeight (μ - 1) (W4.prefixWeight ν Λ) hlam_nu_adm
    have h3_sharp : (3 : ℝ) ≤ Λ.toRealTuple ⟨ν, hν_lt_n⟩ := by
      have h3 := hT.isStandard.2.2 ⟨ν, hν_lt_n⟩ hν_lo
      rw [← Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν, hν_lt_n⟩)] at h3
      exact WithTop.coe_le_coe.mp h3
    have hsharpGamma : Λsharp.InGammaNV (ν + 1) :=
      W4.extendWeight_inGammaNV (W4.prefixWeight ν Λ) hlam_nu_adm
    have hsharpStd : IsStandardWeight p Λsharp :=
      barLambdaWeight_isStandardWeight hT.isStandard μ hν_lo (le_of_lt hν_lt_n) hlam_nu_adm h3_sharp
    have hsharpPre : ∀ j : Fin (μ - 1), j.val < ν →
        Λsharp.recip j = Λ.recip ⟨j.val, lt_trans j.isLt hμ_sub_n⟩ := by
      intro j hj
      rw [W4.extendWeight_recip_of_lt _ hlam_nu_adm j hj]
      simp [Weight.recip, lt_trans j.isLt hμ_sub_n]
    have hsharpSub : ∀ w : Word (μ - 1),
        w.IsRangeWord (p + 1) ((μ - 1) - 1) →
        w.IsOrdered →
        (∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λsharp.recip k) < 1 →
        evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L w) 0 = 0 := by
      intro w hw_rng hw_ord hw_sum
      let w' : Word n := liftWord (μ - 1) (le_of_lt hμ_sub_n) w
      have hw'_len : 2 ≤ w'.length := by simp [w', liftWord, hw_rng.1]
      have hw'_rng : ∀ x ∈ w', p + 1 ≤ x.1.val := by
        intro x hx
        rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact (hw_rng.2 y hy).1
      have hw'_rng1 : ∀ x ∈ w', 1 ≤ x.1.val ∧ x.1.val < μ - 1 := by
        intro x hx
        rcases _root_.List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact ⟨Nat.le_trans (Nat.le_add_left 1 p) (hw_rng.2 y hy).1, y.1.isLt⟩
      have hw'_ord : w'.IsOrdered := isOrdered_liftWord (le_of_lt hμ_sub_n) hw_ord
      have hw'_wt : w'.weightVal Λ.recip < 1 := by
        have hle_sum : w'.weightVal Λ.recip ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val),
              (w.countIdx k : ℝ) * Λsharp.recip k := by
          unfold Word.weightVal
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < μ - 1)]
          have hnot0 : ∑ k ∈ Finset.univ.filter
              (fun k : Fin n => ¬ (p + 1 ≤ k.val ∧ k.val < μ - 1)),
              (w'.countIdx k : ℝ) * Λ.recip k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_filter] at hk
            by_cases hk_lt : k.val < μ - 1
            · have hkp : ¬ p + 1 ≤ k.val := fun h => hk.2 ⟨h, hk_lt⟩
              have hcnt0 : w'.countIdx k = 0 := by
                rw [Word.countIdx, _root_.List.length_eq_zero_iff, _root_.List.filter_eq_nil_iff]
                intro x hx hxk
                have h1' : x.1 = k := of_decide_eq_true hxk
                exact hkp (h1' ▸ hw'_rng x hx)
              simp [hcnt0]
            · rw [countIdx_liftWord_of_ge (le_of_lt hμ_sub_n) w (not_lt.mp hk_lt),
                Nat.cast_zero, zero_mul]
          rw [hnot0, add_zero]
          have hbij :
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < μ - 1),
                (w'.countIdx k : ℝ) * Λ.recip k) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val),
                (w.countIdx k : ℝ) * Λ.recip ⟨k.val, lt_trans k.isLt hμ_sub_n⟩ := by
            refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2.2⟩)
              (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun k hk => ⟨⟨k.val, lt_trans k.isLt hμ_sub_n⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, k.isLt⟩,
                Fin.ext rfl⟩)
              (fun k hk => ?_)
            have hk_lt : k.val < μ - 1 := (Finset.mem_filter.mp hk).2.2
            have hcnt := countIdx_liftWord_of_lt (le_of_lt hμ_sub_n) w ⟨k.val, hk_lt⟩
            have hk_eq : (⟨k.val, lt_trans hk_lt hμ_sub_n⟩ : Fin n) = k := Fin.ext rfl
            rw [hk_eq] at hcnt
            rw [hcnt]
          rw [hbij]
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          by_cases hkν : k.val < ν
          · rw [hsharpPre k hkν]
          · have hge : ν ≤ k.val := not_lt.mp hkν
            rw [W4.extendWeight_recip_of_ge _ hlam_nu_adm k hge]
            have hinv : (Λ.toRealTuple ⟨ν, hν_lt_n⟩)⁻¹ = Λ.recip ⟨ν, hν_lt_n⟩ := by
              simp [Weight.toRealTuple]
            rw [hinv]
            exact Λ.antitone_recip (Fin.mk_le_mk.mpr hge)
        exact lt_of_le_of_lt hle_sum hw_sum
      have hw₀_T : Ψ (sliceOrigin μ θ) ∈ curveT B.toBoundaryData Λ.recip L_n :=
        (hΨ_origin' θ).2.2.mpr hθ
      have hw₀_M' : Ψ (sliceOrigin μ θ) ∈ orbitMPrime B.toBoundaryData Λ.recip L_n := hw₀_T.1
      have heq_eval : evalListD (cplx (Dθ.r ⟨0, hZero_lt⟩)) (Word.realize Dθ.L w) 0 =
          evalListD (cplx ρ₁) (Word.realize L' w') (Ψ (sliceOrigin μ θ)) := by
        have hrw := restrictWord_liftWord (n := n) (m := μ - 1) (le_of_lt hμ_sub_n) w
        conv_lhs => rw [← hrw]
        exact step1.2.2 w' hw'_rng1 0
      rw [heq_eval]
      exact lem76 B Λ hT L_n hLn hm w' hw'_len hw'_rng hw'_ord hw'_wt _ hw₀_M'
    have hHyp_sharp : W4.Thm63Hyp Set.univ 0 p ν Λsharp Dθ :=
      mkHyp Λsharp hsharpGamma hsharpStd hsharpPre hsharpSub
    obtain ⟨Bsharp, _, _, hcStar_sharp⟩ := h63_ν Set.univ 0 Λsharp Dθ hHyp_sharp
    have hle_sharp := hcStar_sharp hν_lt_mu
    have hsharp_val : Λsharp ⟨ν, hν_lt_mu⟩ = Λ ⟨ν, hν_lt_n⟩ := by
      dsimp [Λsharp]
      rw [W4.extendWeight_apply_of_ge _ hlam_nu_adm _ le_rfl,
        Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν, hν_lt_n⟩)]
    rw [hsharp_val] at hle_sharp
    refine ⟨hle_sharp, ?_⟩
    rw [← Λ.coe_toRealTuple_of_ne_top (hT.isStandard.isFinite ⟨ν, hν_lt_n⟩)]
    exact WithTop.coe_lt_coe.mpr hbar_lt_real
  exact ⟨step6, hConcl_bar, step6_concl, step7⟩

end Catlin.C84.W3

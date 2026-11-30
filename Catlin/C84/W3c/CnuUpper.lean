import Mathlib
import Catlin.C84.W3c.SliceSystem
import Catlin.C84.W3c.Slices
import Catlin.C84.W3c.BarLambdaProps
import Catlin.C84.W3c.ZetaCoords
import Catlin.C84.W3c.Bprime
import Catlin.C84.W3c.ExistsNu
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4e.MultiFieldBound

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

private theorem countIdx_restrictWord {n : ℕ} {m : ℕ} (hmn : m ≤ n) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < m) (k : Fin m) :
    (restrictWord m w).countIdx k = w.countIdx ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  induction w with
  | nil => rfl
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

private theorem mem_restrictWord_of_mem {n m : ℕ} {w : Word n} {x : Fin n × Bool}
    (hx : x ∈ w) (hm : x.1.val < m) :
    (⟨x.1.val, hm⟩, x.2) ∈ restrictWord m w := by
  induction w with
  | nil => cases hx
  | cons y rest ih =>
    rcases _root_.List.mem_cons.mp hx with rfl | hrest
    · rw [restrictWord_cons_of_lt hm]
      exact _root_.List.mem_cons_self
    · by_cases hy : y.1.val < m
      · rw [restrictWord_cons_of_lt hy]
        exact _root_.List.mem_cons_of_mem _ (ih hrest)
      · have hsub : restrictWord m (y :: rest) = restrictWord m rest := by
          simp [restrictWord, hy]
        rw [hsub]
        exact ih hrest

private theorem mem_of_mem_restrictWord {n m : ℕ} {w : Word n} {y : Fin m × Bool}
    (hy : y ∈ restrictWord m w) :
    ∃ x ∈ w, x.1.val = y.1.val ∧ x.2 = y.2 := by
  simp only [restrictWord, _root_.List.mem_filterMap] at hy
  rcases hy with ⟨x, hx, hfx⟩
  by_cases hx_lt : x.1.val < m
  · simp only [hx_lt, ↓reduceDIte, Option.some.injEq] at hfx
    exact ⟨x, hx, congrArg (fun p : Fin m × Bool => p.1.val) hfx, congrArg Prod.snd hfx⟩
  · simp [hx_lt] at hfx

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

end Helpers

/-- [c84:aux:W3-cnu-upper] Attainment of the critical slice value: there exists `θ₀ ∈ ℂ` such that `c*_{ν+1}(ℬ_ν(θ₀); 0) = λ̄_{ν+1}` (closes OPEN-W3-1 via the multi-field bound at level `ν`). -/
theorem cnuUpper {n p : ℕ}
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
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ValidMatrix A →
      let Ψ : Cn n → Cn n := fun ζ => Cn.mk fun j => ∑ k : Fin n, A j k * ζ k
      ∃ θ₀ : ℂ,
        (sliceSystem μ Ψ D' θ₀).cStar Set.univ p ν 0 = ((barLam : ℝ) : WithTop ℝ) := by
  intro D' j₁ L' ρ₁ R μ ν barLam ValidMatrix A hA Ψ
  -- Step 1: Extract index bounds and the minimizing candidate word `w₀` with `λ(w₀) = barLam`.
  obtain ⟨hμ3, hμn, hν_lo, hν_hi, _, _⟩ := existsNu B Λ hT L_n hLn hm
  change p + 3 ≤ μ at hμ3
  change μ ≤ n at hμn
  change p + 1 ≤ ν at hν_lo
  change ν ≤ μ - 2 at hν_hi
  have hμ_sub_n : μ - 1 < n := by omega
  have hμ_sub_lt : μ - 1 < μ := by omega
  have hν_le_pred : ν ≤ n - 2 := by omega
  obtain ⟨hν_pos, hν_lt, ⟨hw_props, _, ⟨w₀, hw₀, hw₀_eq⟩, _, _, _, _, _⟩, _, _⟩ :=
    barLambdaProps B Λ hT L_n hLn hm
  obtain ⟨hup₀, _, hpos₀, _, heq_one₀⟩ := hw_props w₀ hw₀
  change 1 ≤ barUpperCount ν μ w₀ at hup₀
  have hbar_pos : 0 < barLam := by
    change 0 < barLambda p μ ν Λ.recip L' ρ₁ R
    rw [← hw₀_eq]
    exact hpos₀
  have hsum_one : barLowerSum p ν Λ.recip w₀ + (barUpperCount ν μ w₀ : ℝ) / barLam = 1 := by
    change barLowerSum p ν Λ.recip w₀ +
      (barUpperCount ν μ w₀ : ℝ) / barLambda p μ ν Λ.recip L' ρ₁ R = 1
    rw [← hw₀_eq, div_eq_mul_inv, mul_comm]
    exact heq_one₀
  obtain ⟨hw₀_nat, ⟨z₀, hz₀_R, hz₀_ne⟩⟩ := hw₀
  obtain ⟨_, hw₀_J⟩ := (Word.hasPropertyJNat_succ_iff p μ ν Λ.recip w₀).mp hw₀_nat
  have hw₀_len : 2 ≤ w₀.length := hw₀_J.2.2.1
  have hw₀_letters : ∀ x ∈ w₀, p + 1 ≤ x.1.val ∧ x.1.val + 1 < μ := hw₀_J.2.2.2.2.1
  have hw₀_lt_mu : ∀ x ∈ w₀, x.1.val < μ - 1 := fun x hx => by
    have := (hw₀_letters x hx).2; omega
  have hw₀_rng1 : ∀ x ∈ w₀, 1 ≤ x.1.val ∧ x.1.val < μ - 1 := fun x hx => by
    have := hw₀_letters x hx; omega
  -- Step 2: Choose `θ₀` so that `Ψ (sliceOrigin μ θ₀) = z₀ ∈ R`.
  have hz₀_axis : z₀ ∈ coordAxis j₁ := by
    simpa [R, axisR, B.hn, j₁] using hz₀_R
  let θ₀ : ℂ := -Complex.I * z₀ j₁
  obtain ⟨_, _, hL''_tan, hΨ_origin⟩ := (zetaCoords B Λ hT L_n hLn hm).2 A hA
  have hΨ_pt : Ψ (sliceOrigin μ θ₀) = (Complex.I * θ₀) • (Cn.e j₁ : Cn n) :=
    (hΨ_origin θ₀).1
  have hI_θ₀ : Complex.I * θ₀ = z₀ j₁ := by
    dsimp only [θ₀]
    calc Complex.I * (-Complex.I * z₀ j₁)
        = -(Complex.I * Complex.I) * z₀ j₁ := by ring
      _ = z₀ j₁ := by rw [Complex.I_mul_I]; ring
  have hΨ_z₀ : Ψ (sliceOrigin μ θ₀) = z₀ := by
    rw [hΨ_pt, hI_θ₀]
    apply Cn.ext
    intro j
    by_cases hj : j = j₁
    · subst hj; simp
    · simp [hj, hz₀_axis j hj]
  -- Step 3: Apply `slices` at `θ₀` to get the lower bound and `BoundarySystem` `Bθ`.
  obtain ⟨hν_lt_n, hν_lt_mu, hbar, hslices⟩ := slices B Λ hT hP L_n hLn hm
  obtain ⟨h63_hyp, _, ⟨Bθ, hBθ_data, _, hcStar_ge⟩, _⟩ := hslices A hA θ₀
  refine ⟨θ₀, le_antisymm ?_ hcStar_ge⟩
  rw [← hBθ_data]
  -- Step 4: Restrict `w₀` to `ℂ^{μ-1}` and verify the hypotheses of `W4.multiFieldBound`.
  let w₀' : Word (μ - 1) := restrictWord (μ - 1) w₀
  let Ls : _root_.List (CVField (μ - 1)) := Word.realize Bθ.L w₀'
  have hw₀'_len : w₀'.length = w₀.length := length_restrictWord_of_forall_lt hw₀_lt_mu
  have hLs_len_eq : Ls.length = w₀'.length := Word.length_realize Bθ.L w₀'
  have hLs_len : 2 ≤ Ls.length := by
    rw [hLs_len_eq, hw₀'_len]
    exact hw₀_len
  let kOf : Fin Ls.length → Fin (μ - 1) := fun i => (w₀'.get ⟨i.val, hLs_len_eq ▸ i.isLt⟩).1
  let ηf : Fin Ls.length → Fin (μ - 1) :=
    fun i => if (kOf i).val < ν then kOf i else ⟨ν, hν_lt_mu⟩
  have hkOf_ge : ∀ i : Fin Ls.length, p + 1 ≤ (kOf i).val := by
    intro i
    let i' : Fin w₀'.length := ⟨i.val, hLs_len_eq ▸ i.isLt⟩
    rcases mem_of_mem_restrictWord (_root_.List.get_mem w₀' i') with ⟨x, hx_mem, hx_val, _⟩
    have hx_rng := hw₀_letters x hx_mem
    change p + 1 ≤ (w₀'.get i').1.val
    rw [← hx_val]
    exact hx_rng.1
  have hBθ_L : Bθ.toBoundaryData.L = (sliceSystem μ Ψ D' θ₀).L :=
    congrArg BoundaryData.L hBθ_data
  have hBθ_c : Bθ.toBoundaryData.c = (sliceSystem μ Ψ D' θ₀).c :=
    congrArg BoundaryData.c hBθ_data
  have hBθ_r : Bθ.toBoundaryData.r = (sliceSystem μ Ψ D' θ₀).r :=
    congrArg BoundaryData.r hBθ_data
  have hpsc : LeviPscNear Set.univ Bθ.r1 0 := by
    have hr1_eq : Bθ.r1 = (sliceSystem μ Ψ D' θ₀).r ⟨0, h63_hyp.hn⟩ :=
      congrFun (congrArg BoundaryData.r hBθ_data) ⟨0, Bθ.hn⟩
    rw [hr1_eq]
    exact h63_hyp.r1_psc
  have hletters : ∀ i : Fin Ls.length,
      p + 1 ≤ (ηf i).val ∧ (ηf i).val ≤ ν ∧
      ∃ g : GermConvention (μ - 1) Set.univ 0,
        Bθ.toBoundaryData.IsSectionT Set.univ p (ηf i).val Bθ.hn 0 g ∧
        (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field) := by
    intro i
    have hk_lo := hkOf_ge i
    have hLk_sm : ContDiffOn ℝ ∞ (Bθ.L (kOf i)) Set.univ := by
      rw [hBθ_L]
      exact h63_hyp.Lj_smooth (kOf i) (by omega)
    let g : GermConvention (μ - 1) Set.univ 0 :=
      GermConvention.ofGlobal isOpen_univ (Set.mem_univ 0) (Bθ.L (kOf i)) hLk_sm
    have hη_lo : p + 1 ≤ (ηf i).val := by
      dsimp [ηf]
      split_ifs <;> omega
    have hη_le : (ηf i).val ≤ ν := by
      dsimp [ηf]
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have hsec : Bθ.toBoundaryData.IsSectionT Set.univ p (ηf i).val Bθ.hn 0 g := by
      change Bθ.toBoundaryData.SatisfiesTOn p (ηf i).val Bθ.hn Set.univ (Bθ.L (kOf i))
      by_cases hlt : (kOf i).val < ν
      · have hη_eq : ηf i = kOf i := by dsimp [ηf]; simp [hlt]
        rw [hη_eq]
        exact Bθ.bs2_a (kOf i) hk_lo hlt
      · have hk_ge_ν : ν ≤ (kOf i).val := not_lt.mp hlt
        have hη_eq : (ηf i).val = ν := by dsimp [ηf]; simp [hlt]
        rw [hη_eq]
        change Bθ.toBoundaryData.SatisfiesTOn p ν Bθ.hn Set.univ (Bθ.toBoundaryData.L (kOf i))
        rw [hBθ_data]
        refine ⟨fun ζ' _ => ?_, fun j hj1 hjp ζ' _ => ?_, fun m hm1 hmν ζ' _ => ?_⟩
        · exact h63_hyp.tang_lower ⟨0, h63_hyp.hn⟩ (kOf i)
            (W4.zero_isActiveSystemIdx h63_hyp.hn p ν) (by omega)
            (Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) hk_lo) ζ' (Set.mem_univ _)
        · exact h63_hyp.levi_mixed_zero_on (kOf i) j (by omega) hj1 hjp ζ' (Set.mem_univ _)
        · exact h63_hyp.tang_lower m (kOf i)
            (W4.isActiveSystemIdx_of_between hm1 hmν) (by omega) (lt_of_lt_of_le hmν hk_ge_ν)
            ζ' (Set.mem_univ _)
    have hget : Ls.get i =
        (if (w₀'.get ⟨i.val, hLs_len_eq ▸ i.isLt⟩).2 then
          CVField.ofBar (Bθ.L (kOf i))
        else CVField.ofHol (Bθ.L (kOf i))) := by
      change Ls[i.val] = if (w₀'[i.val]'(hLs_len_eq ▸ i.isLt)).2 then
          CVField.ofBar (Bθ.L (kOf i))
        else CVField.ofHol (Bθ.L (kOf i))
      simp only [Ls, Word.realize, _root_.List.getElem_map, kOf]
      rfl
    refine ⟨hη_lo, hη_le, g, hsec, ?_⟩
    cases hb : (w₀'.get ⟨i.val, hLs_len_eq ▸ i.isLt⟩).2
    · left; rw [hget, hb]; rfl
    · right; rw [hget, hb]; rfl
  have hI_iff : ∀ i : Fin Ls.length, (ηf i).val = ν ↔ ν ≤ (kOf i).val := by
    intro i
    dsimp [ηf]
    split_ifs with h
    · omega
    · exact iff_of_true rfl (not_lt.mp h)
  have hI : (Finset.univ.filter (fun i : Fin Ls.length => (ηf i).val = ν)).Nonempty := by
    have hex_k : ∃ k ∈ barUpperFinset n ν μ, 0 < w₀.countIdx k := by
      by_contra hnone
      push Not at hnone
      have hzero : barUpperCount ν μ w₀ = 0 := by
        unfold barUpperCount
        exact Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (hnone k hk)
      omega
    rcases hex_k with ⟨k, hk_mem, hk_pos⟩
    rcases Word.exists_mem_of_countIdx_pos hk_pos with ⟨x, hx_mem, hxk⟩
    have hx_lt : x.1.val < μ - 1 := hw₀_lt_mu x hx_mem
    have hx_ge : ν ≤ x.1.val := by
      have hk_ge : ν ≤ k.val := (mem_barUpperFinset_iff.mp hk_mem).1
      rwa [← hxk] at hk_ge
    have hy_mem : (⟨x.1.val, hx_lt⟩, x.2) ∈ w₀' := mem_restrictWord_of_mem hx_mem hx_lt
    rcases _root_.List.mem_iff_get.mp hy_mem with ⟨i', hi'⟩
    let i : Fin Ls.length := ⟨i'.val, hLs_len_eq.symm ▸ i'.isLt⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hI_iff i).mpr ?_⟩⟩
    change ν ≤ (w₀'.get i').1.val
    rw [hi']
    exact hx_ge
  have hsum :
      let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (ηf i).val = ν)
      (∑ i ∈ Finset.univ \ I, 1 / Bθ.c (ηf i)) + (I.card : ℝ) / barLam ≤ 1 := by
    intro I
    have hlow_eq :
        (∑ i ∈ Finset.univ \ I, 1 / Bθ.c (ηf i)) = barLowerSum p ν Λ.recip w₀ := by
      have hsdiff_eq :
          Finset.univ \ I = Finset.univ.filter (fun i : Fin Ls.length => (kOf i).val < ν) := by
        ext i
        simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          hI_iff i, not_le]
      rw [hsdiff_eq, Finset.sum_filter]
      have hterm :
          (∑ i : Fin Ls.length,
            if (kOf i).val < ν then 1 / Bθ.c (ηf i) else 0) =
          ∑ i : Fin Ls.length,
            if (kOf i).val < ν then Λ.recip ⟨(kOf i).val, lt_trans (kOf i).isLt hμ_sub_n⟩
            else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : (kOf i).val < ν
        · simp only [hlt, ↓reduceIte]
          have hη_eq : ηf i = kOf i := by dsimp [ηf]; simp [hlt]
          have hlo_i := hkOf_ge i
          have hc_eq : Bθ.c (ηf i) = (barLambdaWeight μ ν hbar).toRealTuple (ηf i) := by
            rw [hBθ_c]
            exact h63_hyp.c_eq (ηf i) (by rw [hη_eq]; exact hlo_i) (by rw [hη_eq]; exact hlt)
          rw [hc_eq, Weight.toRealTuple, one_div, inv_inv,
            barLambdaWeight_recip_eq μ (le_of_lt hν_lt_n) hbar,
            barLambdaRecip_of_lt _ _ (by rw [hη_eq]; exact hlt)
              (lt_trans (ηf i).isLt hμ_sub_n),
            hη_eq]
        · simp [hlt]
      rw [hterm]
      let f : Fin (μ - 1) → ℝ := fun k =>
        if k.val < ν then Λ.recip ⟨k.val, lt_trans k.isLt hμ_sub_n⟩ else 0
      have hcast :
          (∑ i : Fin Ls.length, f (kOf i)) =
            ∑ i' : Fin w₀'.length, f (w₀'.get i').1 := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, hLs_len_eq ▸ i.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i' _ => ⟨⟨i'.val, hLs_len_eq.symm ▸ i'.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      change (∑ i : Fin Ls.length, f (kOf i)) = barLowerSum p ν Λ.recip w₀
      rw [hcast, sum_fin_length_eq_sum_countIdx]
      unfold barLowerSum
      have hsub :
          (∑ k : Fin (μ - 1), (w₀'.countIdx k : ℝ) * f k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => p + 1 ≤ k.val ∧ k.val < ν),
              (w₀'.countIdx k : ℝ) * f k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        rw [Finset.mem_filter] at hk
        by_cases hk_lt : k.val < ν
        · have hk_p : ¬ p + 1 ≤ k.val := fun hp => hk ⟨Finset.mem_univ k, hp, hk_lt⟩
          have hcnt0 : w₀'.countIdx k = 0 := by
            refine Word.countIdx_eq_zero_of_forall_ne fun y hy hyk => ?_
            rcases mem_of_mem_restrictWord hy with ⟨x, hx_mem, hx_val, _⟩
            have h1 := (hw₀_letters x hx_mem).1
            have h2 : y.1.val = k.val := congrArg Fin.val hyk
            omega
          simp [hcnt0]
        · simp [f, hk_lt]
      rw [hsub]
      refine Finset.sum_bij (fun k _ => ⟨k.val, lt_trans k.isLt hμ_sub_n⟩) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hk1, hk2⟩
        exact mem_barLowerFinset_iff.mpr ⟨hk1, hk2⟩
      · intro _ _ _ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk
        rcases mem_barLowerFinset_iff.mp hk with ⟨hk1, hk2⟩
        exact ⟨⟨k.val, lt_trans hk2 hν_lt_mu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩, Fin.ext rfl⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, _, hk2⟩
        rw [countIdx_restrictWord (le_of_lt hμ_sub_n) hw₀_lt_mu k]
        simp [f, hk2]
    have hcard_eq : (I.card : ℝ) = (barUpperCount ν μ w₀ : ℝ) := by
      have hI_eq : I = Finset.univ.filter (fun i : Fin Ls.length => ν ≤ (kOf i).val) := by
        ext i
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hI_iff i]
      rw [hI_eq, Finset.card_filter, Nat.cast_sum]
      let g : Fin (μ - 1) → ℝ := fun k => if ν ≤ k.val then 1 else 0
      have h1 :
          (∑ i : Fin Ls.length, ((if ν ≤ (kOf i).val then (1 : ℕ) else 0 : ℕ) : ℝ)) =
            ∑ i' : Fin w₀'.length, g (w₀'.get i').1 := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, hLs_len_eq ▸ i.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i' _ => ⟨⟨i'.val, hLs_len_eq.symm ▸ i'.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by dsimp [g, kOf]; split_ifs <;> simp)
      rw [h1, sum_fin_length_eq_sum_countIdx]
      unfold barUpperCount
      rw [Nat.cast_sum]
      have hsub :
          (∑ k : Fin (μ - 1), (w₀'.countIdx k : ℝ) * g k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (μ - 1) => ν ≤ k.val),
              (w₀'.countIdx k : ℝ) * g k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        rw [Finset.mem_filter] at hk
        have hnot : ¬ ν ≤ k.val := fun h => hk ⟨Finset.mem_univ k, h⟩
        simp [g, hnot]
      rw [hsub]
      refine Finset.sum_bij (fun k _ => ⟨k.val, lt_trans k.isLt hμ_sub_n⟩) ?_ ?_ ?_ ?_
      · intro k hk
        have hk_ge : ν ≤ k.val := (Finset.mem_filter.mp hk).2
        have hk_mu : k.val + 1 < μ := by have := k.isLt; omega
        exact mem_barUpperFinset_iff.mpr ⟨hk_ge, hk_mu⟩
      · intro _ _ _ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk
        rcases mem_barUpperFinset_iff.mp hk with ⟨hk1, hk2⟩
        exact ⟨⟨k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, Fin.ext rfl⟩
      · intro k hk
        have hk_ge : ν ≤ k.val := (Finset.mem_filter.mp hk).2
        rw [countIdx_restrictWord (le_of_lt hμ_sub_n) hw₀_lt_mu k]
        simp [g, hk_ge]
    rw [hlow_eq, hcard_eq, hsum_one]
  have hne : evalListD (cplx Bθ.r1) Ls 0 ≠ 0 := by
    have hBp := Bprime B Λ hT L_n hLn hm
    dsimp only at hBp
    obtain ⟨⟨B', hB'_data, _, _, _, _⟩, _, hL'_homog, _, _⟩ := hBp.1
    have hB'_r : B'.r = D'.r := congrArg BoundaryData.r hB'_data
    have hB'_L : B'.L = D'.L := congrArg BoundaryData.L hB'_data
    have hρ1_eq : B'.r1 = ρ₁ := by
      change B'.r ⟨0, B'.hn⟩ = rhoFn B.toBoundaryData Λ.recip L_n ⟨0, B.hn⟩
      rw [hB'_r]; rfl
    have hρ₁_smooth : ContDiffOn ℝ ∞ ρ₁ Set.univ := hρ1_eq ▸ B'.r1_def.smooth
    have hL'_eq_B' : ∀ k : Fin n, k.val < n - 1 → L' k = B'.L k := by
      intro k hk
      have hne_k : k.val + 1 ≠ n := by omega
      rw [hB'_L]
      change (if k.val + 1 = n then fieldLnPrime B.toBoundaryData Λ.recip L_n else D'.L k) = D'.L k
      simp [hne_k]
    have hBiΨ : IsBiholomorphOn Ψ Set.univ Set.univ := isBiholomorphOn_psiMap hA.1
    let L'' : Fin n → VField n := fun k => VField.pullback Ψ (L' k)
    have hL''_smooth : ∀ k : Fin n, 1 ≤ k.val → ContDiffOn ℝ ∞ (L'' k) Set.univ :=
      fun k hk => VField.pullback_contDiffOn hBiΨ (contDiffOn_of_HclassVF10 (hL'_homog k hk))
    have hL''_tan' : ∀ k : Fin n, 1 ≤ k.val → k.val + 1 < μ → IsSliceTangent μ (L'' k) :=
      fun k hk1 hk2 => (hL''_tan k hk1 hk2).1
    let Dθ := sliceSystem μ Ψ D' θ₀
    have hDθ_r0 : Dθ.r ⟨0, h63_hyp.hn⟩ = fun y => ρ₁ (Ψ (sliceEmbed μ y θ₀)) := by
      funext y
      exact sliceSystem_r_of_lt Ψ D' θ₀ B.hn y
    have hDθ_L : ∀ (j : Fin (μ - 1)) (hj : j.val < n),
        Dθ.L j = sliceVField μ (L'' ⟨j.val, hj⟩) θ₀ := by
      intro j hj
      have hj_lt : j.val < n - 1 := by omega
      have hL_eq : D'.L ⟨j.val, hj⟩ = L' ⟨j.val, hj⟩ := by
        rw [← hB'_L, hL'_eq_B' ⟨j.val, hj⟩ hj_lt]
      rw [sliceSystem_L_of_lt Ψ D' θ₀ hj, hL_eq]
    have hmap_slice_aux : ∀ w : Word n, (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < μ - 1) →
        Word.realize Dθ.L (restrictWord (μ - 1) w) =
          (Word.realize L'' w).map (sliceCVField μ θ₀) := by
      intro w hw
      induction w with
      | nil => rfl
      | cons xb rest ih =>
        have hxb := hw xb (by simp)
        have hrest : ∀ x ∈ rest, 1 ≤ x.1.val ∧ x.1.val < μ - 1 :=
          fun x hx => hw x (by simp [hx])
        rw [restrictWord_cons_of_lt hxb.2, Word.realize_cons, Word.realize_cons,
          _root_.List.map_cons, ih hrest]
        congr 1
        have hL_eq := hDθ_L ⟨xb.1.val, hxb.2⟩ (lt_trans hxb.2 hμ_sub_n)
        have hxb_eq : (⟨xb.1.val, lt_trans hxb.2 hμ_sub_n⟩ : Fin n) = xb.1 := Fin.ext rfl
        rw [hxb_eq] at hL_eq
        cases xb.2
        · simp [hL_eq, sliceCVField_ofHol]
        · simp [hL_eq, sliceCVField_ofBar]
    have hmap_slice :
        Word.realize Dθ.L w₀' = (Word.realize L'' w₀).map (sliceCVField μ θ₀) :=
      hmap_slice_aux w₀ hw₀_rng1
    have hmap_pb_aux : ∀ w : Word n,
        Word.realize L'' w = (Word.realize L' w).map (CVField.pullback Ψ) := by
      intro w
      induction w with
      | nil => rfl
      | cons xb rest ih =>
        rw [Word.realize_cons, Word.realize_cons, _root_.List.map_cons, ih]
        cases xb.2 <;> simp [L'']
    have hmap_pb : Word.realize L'' w₀ = (Word.realize L' w₀).map (CVField.pullback Ψ) :=
      hmap_pb_aux w₀
    have hρ₁_cplx : ContDiffOn ℝ ∞ (cplx ρ₁) Set.univ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hρ₁_smooth
    have hΨ_smooth : ContDiffOn ℝ ∞ Ψ Set.univ :=
      hBiΨ.differentiableOn.contDiffOn_real isOpen_univ le_rfl
    have hcomp_sm : ContDiffOn ℝ ∞ (cplx ρ₁ ∘ Ψ) Set.univ :=
      hρ₁_cplx.comp hΨ_smooth (Set.mapsTo_univ _ _)
    have hLs_L'' : ∀ Z ∈ Word.realize L'' w₀,
        Z.SmoothOn Set.univ ∧ IsSliceTangent μ Z.hol ∧ IsSliceTangent μ Z.bar := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨xb, hxb, rfl⟩
      have hxb_rng := hw₀_rng1 xb hxb
      have hsm := hL''_smooth xb.1 hxb_rng.1
      have htan := hL''_tan' xb.1 hxb_rng.1 (by omega)
      cases xb.2
      · exact ⟨⟨hsm, contDiffOn_const⟩, htan, fun _ _ _ => rfl⟩
      · exact ⟨⟨contDiffOn_const, hsm⟩, fun _ _ _ => rfl, htan⟩
    have hLs_L' : ∀ Z ∈ Word.realize L' w₀, Z.SmoothOn Set.univ := by
      intro Z hZ
      rcases _root_.List.mem_map.mp hZ with ⟨xb, hxb, rfl⟩
      have hxb_rng := hw₀_rng1 xb hxb
      cases xb.2
      · exact ofHol_smoothOn_of_HclassVF10 (hL'_homog xb.1 hxb_rng.1)
      · exact ofBar_smoothOn_of_HclassVF10 (hL'_homog xb.1 hxb_rng.1)
    have hBθ_r1_eq : cplx Bθ.r1 = fun y => (cplx ρ₁ ∘ Ψ) (sliceEmbed μ y θ₀) := by
      funext y
      change cplx (Bθ.toBoundaryData.r ⟨0, Bθ.hn⟩) y = _
      rw [hBθ_r]
      change ((Dθ.r ⟨0, h63_hyp.hn⟩ y : ℝ) : ℂ) = _
      rw [hDθ_r0]
      rfl
    have hLs_eq : Ls = Word.realize Dθ.L w₀' := by
      change Word.realize Bθ.toBoundaryData.L w₀' = Word.realize Dθ.L w₀'
      rw [hBθ_L]
    rw [hBθ_r1_eq, hLs_eq, hmap_slice,
      evalListD_map_sliceCVField hμn θ₀ hcomp_sm _ _ rfl hLs_L'' 0,
      hmap_pb, evalListD_pullback_univ hBiΨ hρ₁_cplx hLs_L']
    change evalListD (cplx ρ₁) (Word.realize L' w₀) (Ψ (sliceOrigin μ θ₀)) ≠ 0
    rw [hΨ_z₀]
    exact hz₀_ne
  exact W4.multiFieldBound hν_lt_mu Bθ hpsc hbar_pos Ls ηf hLs_len hletters hI hsum hne
    (hP.thm22a hν_lo hν_le_pred) (hP.thm22b hν_lo hν_le_pred)

end Catlin.C84.W3

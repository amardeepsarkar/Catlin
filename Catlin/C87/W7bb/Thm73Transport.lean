import Catlin.C87.W7ba.Def41Reading
import Catlin.C87.W7bb.Thm73Setting
import Catlin.C87.W7ba.Naturality
import Catlin.C87.W7ba.Def41Bridge
import Catlin.C87.W7bb.Shear
import Catlin.Cited.FaaDiBruno
import Catlin.Cited.Pullback
import Catlin.Cited.WirtingerChainRule
import Catlin.Standard.Calculus.SchwarzMixed

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private noncomputable def trMaxK (K'_max K''_max : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Finset.Iic m).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩
    fun j => max (K'_max j) (max 1 (K''_max j))

private theorem one_le_trMaxK (K'_max K''_max : ℕ → ℝ) (m : ℕ) :
    1 ≤ trMaxK K'_max K''_max m := by
  have h0 : 0 ∈ Finset.Iic m := Finset.mem_Iic.mpr (Nat.zero_le m)
  have hle : max (K'_max 0) (max 1 (K''_max 0)) ≤ trMaxK K'_max K''_max m :=
    Finset.le_sup' (fun j => max (K'_max j) (max 1 (K''_max j))) h0
  exact ((le_max_left 1 (K''_max 0)).trans (le_max_right _ _)).trans hle

private theorem trMaxK_mono (K'_max K''_max : ℕ → ℝ) : Monotone (trMaxK K'_max K''_max) := by
  intro m₁ m₂ hm
  refine Finset.sup'_le _ _ fun j hj => ?_
  exact Finset.le_sup' (fun j => max (K'_max j) (max 1 (K''_max j)))
    (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj).trans hm))

private theorem le_trMaxK_of_le (K'_max K''_max : ℕ → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    max (K'_max j) (max 1 (K''_max j)) ≤ trMaxK K'_max K''_max m :=
  Finset.le_sup' (fun i => max (K'_max i) (max 1 (K''_max i))) (Finset.mem_Iic.mpr hjm)

private noncomputable def trEvalListBound (n : ℕ) (B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | 2 => fun m => 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m * B (m + 2) * (B m) ^ 2
  | l + 3 => fun m =>
      2 * (n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B (l + 2) (m + 1)

private theorem trEvalListBound_nonneg {n : ℕ} {B : ℕ → ℝ} (hB : ∀ m : ℕ, 0 ≤ B m)
    (len m : ℕ) : 0 ≤ trEvalListBound n B len m := by
  induction len generalizing m with
  | zero => simp [trEvalListBound]
  | succ len ih =>
    cases len with
    | zero => simp [trEvalListBound]
    | succ len =>
      cases len with
      | zero =>
        simp only [trEvalListBound]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (pow_nonneg (by norm_num) _)) (hB _)) (sq_nonneg _)
      | succ l =>
        simp only [trEvalListBound]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
          (pow_nonneg (by norm_num) _)) (hB m)) (ih (m + 1))

private theorem trEvalListBound_mono {n : ℕ} {B : ℕ → ℝ} (hB0 : ∀ m : ℕ, 0 ≤ B m)
    (hBm : Monotone B) (len : ℕ) : Monotone (trEvalListBound n B len) := by
  induction len with
  | zero => intro _ _ _; simp [trEvalListBound]
  | succ len ih =>
    cases len with
    | zero => intro _ _ _; simp [trEvalListBound]
    | succ len =>
      cases len with
      | zero =>
        intro m₁ m₂ hm
        simp only [trEvalListBound]
        have h1 : (16 : ℝ) ^ m₁ ≤ (16 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
        have h2 : B (m₁ + 2) ≤ B (m₂ + 2) := hBm (Nat.add_le_add_right hm 2)
        have h3 : (B m₁) ^ 2 ≤ (B m₂) ^ 2 := by
          have hb := hBm hm
          nlinarith [hB0 m₁, hB0 m₂]
        have h12 : 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₁ ≤ 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₂ :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (sq_nonneg _))
        have h123 : 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₁ * B (m₁ + 2) ≤
            2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₂ * B (m₂ + 2) :=
          mul_le_mul h12 h2 (hB0 _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (pow_nonneg (by norm_num) _))
        exact mul_le_mul h123 h3 (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sq_nonneg _)) (pow_nonneg (by norm_num) _)) (hB0 _))
      | succ l =>
        intro m₁ m₂ hm
        simp only [trEvalListBound]
        have h1 : (4 : ℝ) ^ m₁ ≤ (4 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
        have h2 : B m₁ ≤ B m₂ := hBm hm
        have h3 : trEvalListBound n B (l + 2) (m₁ + 1) ≤ trEvalListBound n B (l + 2) (m₂ + 1) :=
          ih (Nat.add_le_add_right hm 1)
        have h12 : 2 * (n : ℝ) * (4 : ℝ) ^ m₁ ≤ 2 * (n : ℝ) * (4 : ℝ) ^ m₂ :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
        have h123 : 2 * (n : ℝ) * (4 : ℝ) ^ m₁ * B m₁ ≤
            2 * (n : ℝ) * (4 : ℝ) ^ m₂ * B m₂ :=
          mul_le_mul h12 h2 (hB0 _) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
            (pow_nonneg (by norm_num) _))
        exact mul_le_mul h123 h3 (trEvalListBound_nonneg hB0 (l + 2) (m₁ + 1))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
            (pow_nonneg (by norm_num) _)) (hB0 _))

private noncomputable def trSFullBound (n T : ℕ) (K'_max K''_max : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (trMaxK K'_max K''_max m)
    ((Finset.Iic T).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩
      fun len => trEvalListBound n (trMaxK K'_max K''_max) len m)

private theorem one_le_trSFullBound (n T : ℕ) (K'_max K''_max : ℕ → ℝ) (m : ℕ) :
    1 ≤ trSFullBound n T K'_max K''_max m :=
  (one_le_trMaxK K'_max K''_max m).trans (le_max_left _ _)

private theorem trSFullBound_mono (n T : ℕ) (K'_max K''_max : ℕ → ℝ) :
    Monotone (trSFullBound n T K'_max K''_max) := by
  intro m₁ m₂ hm
  refine max_le_max (trMaxK_mono K'_max K''_max hm) ?_
  refine Finset.sup'_le _ _ fun len hlen => ?_
  have hB0 : ∀ k : ℕ, 0 ≤ trMaxK K'_max K''_max k :=
    fun k => zero_le_one.trans (one_le_trMaxK K'_max K''_max k)
  exact (trEvalListBound_mono hB0 (trMaxK_mono K'_max K''_max) len hm).trans
    (Finset.le_sup' (fun l => trEvalListBound n (trMaxK K'_max K''_max) l m₂) hlen)

private noncomputable def trKappaMin (T : ℕ) (ρ₃_min : ℝ) : ℝ :=
  (min (1 / 4 : ℝ) ρ₃_min / 2) ^ T

private theorem trKappaMin_pos (T : ℕ) {ρ₃_min : ℝ} (hρ₃ : 0 < ρ₃_min) :
    0 < trKappaMin T ρ₃_min :=
  pow_pos (half_pos (lt_min (by norm_num) hρ₃)) T

private theorem trKappaMin_le_one (T : ℕ) {ρ₃_min : ℝ} (hρ₃ : 0 < ρ₃_min) :
    trKappaMin T ρ₃_min ≤ 1 := by
  have hle : min (1 / 4 : ℝ) ρ₃_min / 2 ≤ 1 := by
    have := min_le_left (1 / 4 : ℝ) ρ₃_min
    linarith
  exact pow_le_one₀ (half_pos (lt_min (by norm_num) hρ₃)).le hle

private noncomputable def trRHatBound (n T : ℕ) (K'_max K''_max : ℕ → ℝ)
    (C_G_max ρ₃_min : ℝ) (m : ℕ) : ℝ :=
  (trKappaMin T ρ₃_min)⁻¹ *
    ((Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
      trSFullBound n T K'_max K''_max m * (max C_G_max 1) ^ m)

private theorem trRHatBound_pos (n T : ℕ) (K'_max K''_max : ℕ → ℝ)
    (C_G_max : ℝ) {ρ₃_min : ℝ} (hρ₃ : 0 < ρ₃_min) (m : ℕ) :
    0 < trRHatBound n T K'_max K''_max C_G_max ρ₃_min m := by
  have h1 : 0 < (trKappaMin T ρ₃_min)⁻¹ := inv_pos.mpr (trKappaMin_pos T hρ₃)
  have h2 : (0 : ℝ) < (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 := by
    have := Catlin.Cited.one_le_faaDiBrunoBound n m
    positivity
  have h3 : 0 < trSFullBound n T K'_max K''_max m :=
    lt_of_lt_of_le zero_lt_one (one_le_trSFullBound n T K'_max K''_max m)
  have h4 : 0 < (max C_G_max 1) ^ m := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) m
  exact mul_pos h1 (mul_pos (mul_pos h2 h3) h4)

private noncomputable def trLHatBound (n T : ℕ) (K'_max K''_max : ℕ → ℝ)
    (C_G_max C_GInv_max ρ₃_min : ℝ) (m : ℕ) : ℝ :=
  (trKappaMin T ρ₃_min)⁻¹ *
    ((Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
      ((n : ℝ) * (4 : ℝ) ^ m * max C_GInv_max 1 * trMaxK K'_max K''_max m) *
      (max C_G_max 1) ^ m)

private noncomputable def trC (n T : ℕ) (K'_max K''_max : ℕ → ℝ)
    (C_G_max C_GInv_max ρ₃_min : ℝ) (m : ℕ) : ℝ :=
  max (trRHatBound n T K'_max K''_max C_G_max ρ₃_min m + 4 + 4 * (n : ℝ))
    (trLHatBound n T K'_max K''_max C_G_max C_GInv_max ρ₃_min m)

private theorem trC_pos (n T : ℕ) (K'_max K''_max : ℕ → ℝ)
    (C_G_max C_GInv_max : ℝ) {ρ₃_min : ℝ} (hρ₃ : 0 < ρ₃_min) (m : ℕ) :
    0 < trC n T K'_max K''_max C_G_max C_GInv_max ρ₃_min m := by
  have h1 : 0 < trRHatBound n T K'_max K''_max C_G_max ρ₃_min m + 4 + 4 * (n : ℝ) := by
    have hr := trRHatBound_pos n T K'_max K''_max C_G_max hρ₃ m
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact lt_of_lt_of_le h1 (le_max_left _ _)

private theorem evalListDdbar_contDiffOn_open {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (C84.evalListDdbar f Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · exact Catlin.Standard.Holomorphic.CVField.SmoothOn.ddbar_contDiffOn
          hU hf (hLs L (by simp)) (hLs M (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [C84.evalListDdbar_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun K hK => hLs K (_root_.List.mem_cons_of_mem L hK))

private theorem contDiffOn_realPartChoice {n : ℕ} (b : Bool) {U : Set (Cn n)}
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun w => C84.realPartChoice b (g w)) U := by
  cases b
  · change ContDiffOn ℝ ∞ (Complex.reCLM ∘ g) U
    exact Complex.reCLM.contDiff.comp_contDiffOn hg
  · change ContDiffOn ℝ ∞ (Complex.imCLM ∘ g) U
    exact Complex.imCLM.contDiff.comp_contDiffOn hg

private theorem realize_map_pullback {n : ℕ} (G : Cn n → Cn n) (X : Fin n → VField n)
    (w : C84.Word n) :
    (C84.Word.realize X w).map (CVField.pullback G) =
      C84.Word.realize (fun j => VField.pullback G (X j)) w := by
  induction w with
  | nil => rfl
  | cons xb tail _ =>
    rcases xb with ⟨j, b⟩
    cases b <;> simp [C84.Word.realize]

private theorem realize_hat_eq_scaled {n : ℕ}
    (κ : ℝ) (wt : Fin n → ℝ) (Δ : Cn n → Cn n) (LT : Fin n → VField n) (w : C84.Word n) :
    C84.Word.realize (fun j => (Real.rpow κ (wt j) : ℂ) • VField.pullback Δ (LT j)) w =
      _root_.List.ofFn fun j : Fin (C84.Word.realize LT w).length =>
        { hol := (Real.rpow κ (wt (w.get ⟨j.val, by simpa using j.isLt⟩).1) : ℂ) •
            (CVField.pullback Δ ((C84.Word.realize LT w).get j)).hol
          bar := (Real.rpow κ (wt (w.get ⟨j.val, by simpa using j.isLt⟩).1) : ℂ) •
            (CVField.pullback Δ ((C84.Word.realize LT w).get j)).bar } := by
  refine _root_.List.ext_get (by simp) fun i hi1 hi2 => ?_
  have hiw : i < w.length := by simpa using hi1
  simp only [_root_.List.get_eq_getElem, _root_.List.getElem_ofFn, C84.Word.realize,
    _root_.List.getElem_map]
  cases h : (w[i]'hiw).2
  · ext <;> simp [CVField.ofHol, CVField.pullback, VField.pullback_zero]
  · ext <;> simp [CVField.ofBar, CVField.pullback, VField.pullback_zero]

private theorem tr_exists_add_single {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (j : Fin n) (α' : Fin n → ℕ), α = α' + Pi.single j 1 := by
  have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun i => if i = j then α i - 1 else α i, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij; simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
  · simp [Pi.add_apply, hij]

private theorem tr_wirt_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    wirt α β (0 : Cn n → ℂ) = fun _ => 0 := by
  have heq : (0 : Cn n → ℂ) = fun x => (0 : ℂ) * (fun _ : Cn n => (1 : ℂ)) x := by
    funext x; simp
  have h := wirtDir_const_mul (fun j : Fin n => (Cn.e j : Cn n)) α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))
  rw [← heq] at h
  simpa [wirt] using h

private theorem tr_contDiff_cplx {n : ℕ} {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (cplx g) :=
  Complex.ofRealCLM.contDiff.comp hg

private theorem tr_unitMidx_ne_zero {n : ℕ} (j : Fin n) : unitMidx j ≠ 0 := fun h => by
  have := congrFun h j
  simp [unitMidx] at this

private theorem tr_unitMidx_eq_single_iff {n : ℕ} (j k : Fin n) :
    unitMidx j = Pi.single k 1 ↔ j = k := by
  constructor
  · intro h
    by_contra hne
    have := congrFun h j
    simp [unitMidx, hne] at this
  · intro h; subst h; rfl

private theorem tr_wirt_const {n : ℕ} (α β : Fin n → ℕ) (c : ℂ) (z : Cn n) :
    wirt α β (fun _ : Cn n => c) z = if α = 0 ∧ β = 0 then c else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = 0
    · subst hα; simp [wirt_zero]
    · obtain ⟨j, α', rfl⟩ := tr_exists_add_single hα
      have h0 : wirt (α' + Pi.single j 1) 0 (fun _ : Cn n => c) z = 0 := by
        rw [← wirt_dz_on j α' 0 (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Cn n => c) Set.univ)
          isOpen_univ (by simp) (Set.mem_univ z)]
        have hdz : dz j (fun _ : Cn n => c) = (0 : Cn n → ℂ) := funext fun y => dz_const j c y
        rw [hdz, tr_wirt_zero_fn]
      simp [h0, hα]
  · obtain ⟨j, β', rfl⟩ := tr_exists_add_single hβ
    have h0 : wirt α (β' + Pi.single j 1) (fun _ : Cn n => c) z = 0 := by
      rw [← wirt_dzbar_on j α β' (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Cn n => c) Set.univ)
        isOpen_univ (by simp) (Set.mem_univ z)]
      have hdzb : dzbar j (fun _ : Cn n => c) = (0 : Cn n → ℂ) := funext fun y => dzbar_const j c y
      rw [hdzb, tr_wirt_zero_fn]
    simp [h0, hβ]

private theorem tr_contDiff_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => w k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem tr_contDiff_conj_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun w : Cn n => conj (w k)) :=
  Complex.conjCLE.contDiff.comp (tr_contDiff_coord k)

private theorem tr_wirt_coord {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z =
      if β = 0 then (if α = 0 then z k else if α = Pi.single k 1 then 1 else 0) else 0 := by
  have hcd : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ := (tr_contDiff_coord k).contDiffOn
  by_cases hβ : β = 0
  · subst hβ
    simp only [↓reduceIte]
    by_cases hα : α = 0
    · subst hα; simp [wirt_zero]
    · obtain ⟨j, α', rfl⟩ := tr_exists_add_single hα
      rw [← wirt_dz_on j α' 0 hcd isOpen_univ (by simp) (Set.mem_univ z)]
      have hdz : dz j (fun w : Cn n => w k) = fun _ => if k = j then (1 : ℂ) else 0 :=
        funext fun y => dz_coord j k y
      rw [hdz, tr_wirt_const]
      by_cases hkj : k = j
      · subst hkj
        by_cases hα' : α' = 0
        · subst hα'; simp
        · have hne : α' + Pi.single k 1 ≠ Pi.single k 1 := by
            intro heq
            have h0 := add_right_cancel (heq.trans (zero_add _).symm)
            exact hα' h0
          simp [hα, hα', hne]
      · have hne : α' + Pi.single j 1 ≠ Pi.single k 1 := by
          intro heq
          have hj1 := congrFun heq j
          simp [Pi.add_apply, Ne.symm hkj] at hj1
        simp [hα, hkj, hne]
  · obtain ⟨j, β', rfl⟩ := tr_exists_add_single hβ
    rw [← wirt_dzbar_on j α β' hcd isOpen_univ (by simp) (Set.mem_univ z)]
    have hdzb : dzbar j (fun w : Cn n => w k) = (0 : Cn n → ℂ) := funext fun y => dzbar_coord j k y
    rw [hdzb, tr_wirt_zero_fn]
    simp [hβ]

private theorem tr_wirt_conj_coord {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (fun w : Cn n => conj (w k)) z = conj (wirt β α (fun w : Cn n => w k) z) :=
  wirt_conj α β (SmoothNear.of_contDiff (tr_contDiff_coord k) z)

private theorem tr_cplx_two_re {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => 2 * (w k).re) = (fun w => w k) + (fun w => conj (w k)) := by
  funext w
  apply Complex.ext <;> (simp [cplx]; try ring)

private theorem tr_cplx_normSq {n : ℕ} (k : Fin n) :
    cplx (fun w : Cn n => ‖w k‖ ^ 2) = (fun w => w k) * (fun w => conj (w k)) := by
  funext w
  rw [cplx_apply, Pi.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem tr_wirt_normSq {n : ℕ} (α β : Fin n → ℕ) (k : Fin n) (z : Cn n) :
    wirt α β (cplx (fun w : Cn n => ‖w k‖ ^ 2)) z =
      wirt α 0 (fun w : Cn n => w k) z * wirt 0 β (fun w : Cn n => conj (w k)) z := by
  rw [tr_cplx_normSq, wirt_mul α β (SmoothNear.of_contDiff (tr_contDiff_coord k) z)
    (SmoothNear.of_contDiff (tr_contDiff_conj_coord k) z)]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single 0]
    · simp [midxChoose]
    · intro ν _ hν0
      simp [tr_wirt_coord α ν k z, hν0]
    · intro hmem; exact False.elim (hmem (Finset.mem_Iic.mpr (fun _ => Nat.zero_le _)))
  · intro μ hμ hμα
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hsub : α - μ ≠ 0 := by
      intro h0
      apply hμα
      exact le_antisymm (Finset.mem_Iic.mp hμ) fun j => Nat.le_of_sub_eq_zero (congrFun h0 j)
    rw [tr_wirt_conj_coord (α - μ) (β - ν) k z, tr_wirt_coord (β - ν) (α - μ) k z]
    simp [hsub]
  · intro hmem; exact False.elim (hmem (Finset.mem_Iic.mpr le_rfl))

private theorem tr_rpow_eq_pow (a b : ℝ) : Real.rpow a b = a ^ b := rfl

private theorem tr_midxAbs_le {n : ℕ} {μ α : Fin n → ℕ} (h : μ ≤ α) :
    midxAbs μ ≤ midxAbs α :=
  Finset.sum_le_sum fun i _ => h i

private theorem tr_midxAbs_add {n : ℕ} (a b : Fin n → ℕ) :
    midxAbs (a + b) = midxAbs a + midxAbs b := by
  simp [midxAbs, Pi.add_apply, Finset.sum_add_distrib]

private theorem tr_midxAbs_add_single {n : ℕ} (a : Fin n → ℕ) (k : Fin n) :
    midxAbs (a + Pi.single k 1) = midxAbs a + 1 := by
  simp [midxAbs, Pi.add_apply, Finset.sum_add_distrib]

private theorem tr_midxAbs_list_sum {n : ℕ} (L : _root_.List (Fin n → ℕ)) :
    midxAbs L.sum = (L.map midxAbs).sum := by
  induction L with
  | nil => simp [midxAbs]
  | cons a tail ih =>
    simp only [_root_.List.sum_cons, _root_.List.map_cons, tr_midxAbs_add, ih]

private theorem tr_contDiffOn_conj {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => conj (f y)) U :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hf

private theorem tr_vfield_coeff_contDiffOn {n : ℕ} {U : Set (Cn n)} {L : VField n}
    (hL : ContDiffOn ℝ ∞ L U) (k : Fin n) : ContDiffOn ℝ ∞ (L.coeff k) U :=
  (VField.contDiffOn_iff_coeff L U).mp hL k

private theorem tr_wirt_mul_bound {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hf_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν f w‖ ≤ M₁)
    (hg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν g w‖ ≤ M₂) :
    ‖wirt α β (f * g) w‖ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
  rw [wirt_mul_on α β hf hg hU (by simp) hw]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ ∈ Finset.Iic α, ‖∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) * wirt μ ν f w *
          wirt (α - μ) (β - ν) g w‖
      ≤ ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * M₁ * M₂ := by
        refine Finset.sum_le_sum fun μ hμ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun ν hν => ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : ‖wirt μ ν f w‖ ≤ M₁ := hf_bd μ ν (Finset.mem_Iic.mp hμ) (Finset.mem_Iic.mp hν)
        have h2 : ‖wirt (α - μ) (β - ν) g w‖ ≤ M₂ := hg_bd (α - μ) (β - ν) tsub_le_self tsub_le_self
        have hle12 : ‖wirt μ ν f w‖ * ‖wirt (α - μ) (β - ν) g w‖ ≤ M₁ * M₂ :=
          mul_le_mul h1 h2 (norm_nonneg _) hM₁
        have hcoeff_nn : (0 : ℝ) ≤ (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) := by positivity
        calc (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * ‖wirt μ ν f w‖ *
              ‖wirt (α - μ) (β - ν) g w‖
            = ((midxChoose α μ : ℝ) * (midxChoose β ν : ℝ)) *
                (‖wirt μ ν f w‖ * ‖wirt (α - μ) (β - ν) g w‖) := by ring
          _ ≤ ((midxChoose α μ : ℝ) * (midxChoose β ν : ℝ)) * (M₁ * M₂) :=
              mul_le_mul_of_nonneg_left hle12 hcoeff_nn
          _ = (midxChoose α μ : ℝ) * (midxChoose β ν : ℝ) * M₁ * M₂ := by ring
    _ = ((∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          midxChoose α μ * midxChoose β ν : ℕ) : ℝ) * M₁ * M₂ := by
        push_cast
        simp only [Finset.sum_mul]
    _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
        rw [sum_Iic_midxChoose_mul]
        push_cast
        rfl

private theorem tr_wirt_mul3_bound {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f g h : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U)
    {M₁ M₂ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν f w‖ ≤ M₁)
    (hg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν g w‖ ≤ M₂)
    (hh_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β → ‖wirt μ ν h w‖ ≤ M₃) :
    ‖wirt α β (fun y => f y * g y * h y) w‖ ≤
      (4 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ * M₃ := by
  have hfg : ContDiffOn ℝ ∞ (f * g) U := hf.mul hg
  have hfg_bd : ∀ μ ν : Fin n → ℕ, μ ≤ α → ν ≤ β →
      ‖wirt μ ν (f * g) w‖ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by
    intro μ ν hμ hν
    have h1 := tr_wirt_mul_bound hU hf hg μ ν hw hM₁ hM₂
      (fun μ' ν' hμ' hν' => hf_bd μ' ν' (hμ'.trans hμ) (hν'.trans hν))
      (fun μ' ν' hμ' hν' => hg_bd μ' ν' (hμ'.trans hμ) (hν'.trans hν))
    have hexp : midxAbs μ + midxAbs ν ≤ midxAbs α + midxAbs β :=
      Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
    have hpow : (2 : ℝ) ^ (midxAbs μ + midxAbs ν) ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hM12 : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
    calc ‖wirt μ ν (f * g) w‖
        ≤ (2 : ℝ) ^ (midxAbs μ + midxAbs ν) * (M₁ * M₂) := by simpa [mul_assoc] using h1
      _ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right hpow hM12
      _ = (2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ := by ring
  have hmul := tr_wirt_mul_bound hU hfg hh α β hw (by positivity) hM₃ hfg_bd hh_bd
  have hpow4 : (2 : ℝ) ^ (midxAbs α + midxAbs β) * (2 : ℝ) ^ (midxAbs α + midxAbs β) =
      (4 : ℝ) ^ (midxAbs α + midxAbs β) := by
    rw [← mul_pow]; norm_num
  calc ‖wirt α β (fun y => f y * g y * h y) w‖
      = ‖wirt α β ((f * g) * h) w‖ := rfl
    _ ≤ (2 : ℝ) ^ (midxAbs α + midxAbs β) *
          ((2 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂) * M₃ := hmul
    _ = (4 : ℝ) ^ (midxAbs α + midxAbs β) * M₁ * M₂ * M₃ := by
        rw [← mul_assoc, ← mul_assoc, hpow4]

private theorem tr_evalListBound_mono {n : ℕ} {B : ℕ → ℝ}
    (hB0 : ∀ m : ℕ, 0 ≤ B m) (hB : Monotone B) (len : ℕ) :
    Monotone (trEvalListBound n B len) := by
  induction len with
  | zero => intro _ _ _; simp [trEvalListBound]
  | succ len ih =>
    cases len with
    | zero => intro _ _ _; simp [trEvalListBound]
    | succ len =>
      cases len with
      | zero =>
        intro m₁ m₂ hm
        simp only [trEvalListBound]
        have hp1 : (16 : ℝ) ^ m₁ ≤ (16 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
        have hb1 : B (m₁ + 2) ≤ B (m₂ + 2) := hB (Nat.add_le_add_right hm 2)
        have hb2 : (B m₁) ^ 2 ≤ (B m₂) ^ 2 :=
          pow_le_pow_left₀ (hB0 m₁) (hB hm) 2
        have h1 : 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₁ ≤ 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₂ :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        have h2 : 2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₁ * B (m₁ + 2) ≤
            2 * (n : ℝ) ^ 2 * (16 : ℝ) ^ m₂ * B (m₂ + 2) :=
          mul_le_mul h1 hb1 (hB0 _) (by positivity)
        exact mul_le_mul h2 hb2 (sq_nonneg _) (mul_nonneg (by positivity) (hB0 _))
      | succ len =>
        intro m₁ m₂ hm
        simp only [trEvalListBound]
        have hp1 : (4 : ℝ) ^ m₁ ≤ (4 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hm
        have hb1 : B m₁ ≤ B m₂ := hB hm
        have hev : trEvalListBound n B (len + 2) (m₁ + 1) ≤
            trEvalListBound n B (len + 2) (m₂ + 1) :=
          ih (Nat.add_le_add_right hm 1)
        have h1 : 2 * (n : ℝ) * (4 : ℝ) ^ m₁ ≤ 2 * (n : ℝ) * (4 : ℝ) ^ m₂ :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        have h2 : 2 * (n : ℝ) * (4 : ℝ) ^ m₁ * B m₁ ≤
            2 * (n : ℝ) * (4 : ℝ) ^ m₂ * B m₂ :=
          mul_le_mul h1 hb1 (hB0 _) (by positivity)
        exact mul_le_mul h2 hev (trEvalListBound_nonneg hB0 (len + 2) (m₁ + 1))
          (mul_nonneg (by positivity) (hB0 _))

private theorem tr_wirt_leviAt_le {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Z₁ Z₂ : CVField n} (hZ₁ : Z₁.SmoothOn U) (hZ₂ : Z₂.SmoothOn U)
    {B : ℕ → ℝ} (hB0 : ∀ m : ℕ, 0 ≤ B m) (hB : Monotone B)
    (hf_bd : ∀ μ ν : Fin n → ℕ, ∀ w ∈ U, ‖wirt μ ν f w‖ ≤ B (midxAbs μ + midxAbs ν))
    (hZ₁_bd : ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ w ∈ U,
      ‖wirt μ ν (Z₁.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν))
    (hZ₂_bd : ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ w ∈ U,
      ‖wirt μ ν (Z₂.bar.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν))
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (fun z => leviAt f z (Z₁.hol z) (Z₂.bar z)) w‖ ≤
      (n : ℝ) ^ 2 * (16 : ℝ) ^ (midxAbs α + midxAbs β) *
        B (midxAbs α + midxAbs β + 2) * (B (midxAbs α + midxAbs β)) ^ 2 := by
  let m := midxAbs α + midxAbs β
  have hterm_sm : ∀ (j k : Fin n),
      ContDiffOn ℝ ∞ (fun z : Cn n => dz j (dzbar k f) z * Z₁.coeff j z * conj (Z₂.bar.coeff k z)) U :=
    fun j k =>
      (((hf.dzbar hU k).dz hU j).mul (tr_vfield_coeff_contDiffOn hZ₁.1 j)).mul
        (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hZ₂.2 k))
  have hinner_sm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffOn ℝ ∞ (fun z : Cn n =>
        ∑ k : Fin n, dz j (dzbar k f) z * Z₁.coeff j z * conj (Z₂.bar.coeff k z)) U :=
    fun j _ => ContDiffOn.sum fun k _ => hterm_sm j k
  have hlev_eq : (fun z : Cn n => leviAt f z (Z₁.hol z) (Z₂.bar z)) =
      fun z => ∑ j : Fin n, ∑ k : Fin n,
        dz j (dzbar k f) z * Z₁.coeff j z * conj (Z₂.bar.coeff k z) := by
    funext z; rfl
  rw [hlev_eq, wirt_sum_on α β Finset.univ hinner_sm hU (by simp) hw]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin n, ‖wirt α β (fun z =>
        ∑ k : Fin n, dz j (dzbar k f) z * Z₁.coeff j z * conj (Z₂.bar.coeff k z)) w‖
      ≤ ∑ j : Fin n, ∑ k : Fin n,
          (16 : ℝ) ^ m * B (m + 2) * (B m) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [wirt_sum_on α β Finset.univ (fun k _ => hterm_sm j k) hU (by simp) hw]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have hm3 := tr_wirt_mul3_bound hU
          ((hf.dzbar hU k).dz hU j) (tr_vfield_coeff_contDiffOn hZ₁.1 j)
          (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hZ₂.2 k))
          α β hw (hB0 (m + 2)) (hB0 m) (hB0 m)
          (fun μ ν hμ hν => by
            rw [wirt_dz_on j μ ν (hf.dzbar hU k) hU (by simp) hw,
              wirt_dzbar_on k (μ + Pi.single j 1) ν hf hU (by simp) hw]
            have hle : midxAbs (μ + Pi.single j 1) + midxAbs (ν + Pi.single k 1) ≤ m + 2 := by
              rw [tr_midxAbs_add_single, tr_midxAbs_add_single]
              have := Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
              dsimp [m]; omega
            exact (hf_bd _ _ w hw).trans (hB hle))
          (fun μ ν hμ hν =>
            (hZ₁_bd j μ ν w hw).trans (hB (Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν))))
          (fun μ ν hμ hν => by
            rw [wirt_conj μ ν (SmoothNear.of_contDiffOn (tr_vfield_coeff_contDiffOn hZ₂.2 k) hU hw),
              Complex.norm_conj]
            have hle : midxAbs ν + midxAbs μ ≤ m := by
              have := Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
              dsimp [m]; omega
            exact (hZ₂_bd k ν μ w hw).trans (hB hle))
        have hpow16 : (4 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        calc ‖wirt α β (fun y => dz j (dzbar k f) y * Z₁.coeff j y * conj (Z₂.bar.coeff k y)) w‖
            ≤ (4 : ℝ) ^ m * B (m + 2) * B m * B m := hm3
          _ ≤ (16 : ℝ) ^ m * B (m + 2) * (B m) ^ 2 := by
              have hle' : (4 : ℝ) ^ m * (B (m + 2) * (B m) ^ 2) ≤
                  (16 : ℝ) ^ m * (B (m + 2) * (B m) ^ 2) :=
                mul_le_mul_of_nonneg_right hpow16 (mul_nonneg (hB0 _) (sq_nonneg _))
              nlinarith [sq (B m)]
    _ = (n : ℝ) ^ 2 * (16 : ℝ) ^ m * B (m + 2) * (B m) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem tr_wirt_ddbar_le {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U)
    {B : ℕ → ℝ} (hB0 : ∀ m : ℕ, 0 ≤ B m) (hB : Monotone B)
    (hf_bd : ∀ μ ν : Fin n → ℕ, ∀ w ∈ U, ‖wirt μ ν f w‖ ≤ B (midxAbs μ + midxAbs ν))
    (hX_bd : ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ w ∈ U,
      ‖wirt μ ν (X.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν) ∧
      ‖wirt μ ν (X.bar.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν))
    (hY_bd : ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ w ∈ U,
      ‖wirt μ ν (Y.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν) ∧
      ‖wirt μ ν (Y.bar.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν))
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (CVField.ddbar f X Y) w‖ ≤ trEvalListBound n B 2 (midxAbs α + midxAbs β) := by
  have hsm1 : ContDiffOn ℝ ∞ (fun z => leviAt f z (X.hol z) (Y.bar z)) U := by
    have heq : (fun z : Cn n => leviAt f z (X.hol z) (Y.bar z)) =
        fun z => ∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k f) z * X.coeff j z * conj (Y.bar.coeff k z) := funext fun _ => rfl
    rw [heq]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      (((hf.dzbar hU k).dz hU j).mul (tr_vfield_coeff_contDiffOn hX.1 j)).mul
        (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hY.2 k))
  have hsm2 : ContDiffOn ℝ ∞ (fun z => leviAt f z (Y.hol z) (X.bar z)) U := by
    have heq : (fun z : Cn n => leviAt f z (Y.hol z) (X.bar z)) =
        fun z => ∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k f) z * Y.coeff j z * conj (X.bar.coeff k z) := funext fun _ => rfl
    rw [heq]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      (((hf.dzbar hU k).dz hU j).mul (tr_vfield_coeff_contDiffOn hY.1 j)).mul
        (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hX.2 k))
  have hsub : CVField.ddbar f X Y =
      (fun z => leviAt f z (X.hol z) (Y.bar z)) -
        (fun z => leviAt f z (Y.hol z) (X.bar z)) := funext fun _ => rfl
  rw [hsub, wirt_sub α β (SmoothNear.of_contDiffOn hsm1 hU hw) (SmoothNear.of_contDiffOn hsm2 hU hw)]
  have hb1 := tr_wirt_leviAt_le hU hf hX hY hB0 hB hf_bd
    (fun k μ ν z hz => (hX_bd k μ ν z hz).1) (fun k μ ν z hz => (hY_bd k μ ν z hz).2) α β hw
  have hb2 := tr_wirt_leviAt_le hU hf hY hX hB0 hB hf_bd
    (fun k μ ν z hz => (hY_bd k μ ν z hz).1) (fun k μ ν z hz => (hX_bd k μ ν z hz).2) α β hw
  calc ‖wirt α β (fun z => leviAt f z (X.hol z) (Y.bar z)) w -
          wirt α β (fun z => leviAt f z (Y.hol z) (X.bar z)) w‖
      ≤ ‖wirt α β (fun z => leviAt f z (X.hol z) (Y.bar z)) w‖ +
          ‖wirt α β (fun z => leviAt f z (Y.hol z) (X.bar z)) w‖ := norm_sub_le _ _
    _ ≤ (n : ℝ) ^ 2 * (16 : ℝ) ^ (midxAbs α + midxAbs β) *
          B (midxAbs α + midxAbs β + 2) * (B (midxAbs α + midxAbs β)) ^ 2 +
        (n : ℝ) ^ 2 * (16 : ℝ) ^ (midxAbs α + midxAbs β) *
          B (midxAbs α + midxAbs β + 2) * (B (midxAbs α + midxAbs β)) ^ 2 := add_le_add hb1 hb2
    _ = trEvalListBound n B 2 (midxAbs α + midxAbs β) := by
        simp only [trEvalListBound]; ring

private theorem tr_norm_wirt_evalListDdbar_le {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U)
    {B : ℕ → ℝ} (hB0 : ∀ m : ℕ, 0 ≤ B m) (hB : Monotone B)
    (hf_bd : ∀ μ ν : Fin n → ℕ, ∀ w ∈ U, ‖wirt μ ν f w‖ ≤ B (midxAbs μ + midxAbs ν))
    (hLs_bd : ∀ L ∈ Ls, ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ w ∈ U,
      ‖wirt μ ν (L.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν) ∧
      ‖wirt μ ν (L.bar.coeff k) w‖ ≤ B (midxAbs μ + midxAbs ν))
    (α β : Fin n → ℕ) {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (C84.evalListDdbar f Ls) w‖ ≤
      trEvalListBound n B Ls.length (midxAbs α + midxAbs β) := by
  induction Ls generalizing α β with
  | nil =>
    change ‖wirt α β (0 : Cn n → ℂ) w‖ ≤ _
    rw [tr_wirt_zero_fn, norm_zero]
    exact trEvalListBound_nonneg hB0 0 _
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · change ‖wirt α β (0 : Cn n → ℂ) w‖ ≤ _
      rw [tr_wirt_zero_fn, norm_zero]
      exact trEvalListBound_nonneg hB0 1 _
    · rcases tail with _ | ⟨N, tail'⟩
      · exact tr_wirt_ddbar_le hU hf
          (hLs L (by simp)) (hLs M (by simp)) hB0 hB hf_bd
          (hLs_bd L (by simp)) (hLs_bd M (by simp)) α β hw
      · let rest' := M :: N :: tail'
        have hlen : 2 ≤ rest'.length := by simp [rest']
        have hrest_sm : ∀ X ∈ rest', X.SmoothOn U := fun X hX => hLs X (by simp [rest', hX])
        have hrest_bd : ∀ X ∈ rest', ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ z ∈ U,
            ‖wirt μ ν (X.coeff k) z‖ ≤ B (midxAbs μ + midxAbs ν) ∧
            ‖wirt μ ν (X.bar.coeff k) z‖ ≤ B (midxAbs μ + midxAbs ν) :=
          fun X hX => hLs_bd X (by simp [rest', hX])
        let g := C84.evalListDdbar f rest'
        have hg_cd : ContDiffOn ℝ ∞ g U := evalListDdbar_contDiffOn_open hU hf hrest_sm
        have hL_sm := hLs L (by simp)
        have hL_bd := hLs_bd L (by simp)
        have hterm1 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            ContDiffOn ℝ ∞ (fun z => L.coeff k z * dz k g z) U :=
          fun k _ => (tr_vfield_coeff_contDiffOn hL_sm.1 k).mul (hg_cd.dz hU k)
        have hterm2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            ContDiffOn ℝ ∞ (fun z => conj (L.bar.coeff k z) * dzbar k g z) U :=
          fun k _ => (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hL_sm.2 k)).mul (hg_cd.dzbar hU k)
        have hsm_sum1 : ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, L.coeff k z * dz k g z) U :=
          ContDiffOn.sum hterm1
        have hsm_sum2 : ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n, conj (L.bar.coeff k z) * dzbar k g z) U :=
          ContDiffOn.sum hterm2
        have hev_eq : C84.evalListDdbar f (L :: M :: N :: tail') =
            (fun z => ∑ k : Fin n, L.coeff k z * dz k g z) +
              (fun z => ∑ k : Fin n, conj (L.bar.coeff k z) * dzbar k g z) := by
          rw [C84.evalListDdbar_cons_of_two_le f L hlen]
          funext z; rfl
        let m := midxAbs α + midxAbs β
        have hB_m : 0 ≤ B m := hB0 m
        have hG_m1 : 0 ≤ trEvalListBound n B rest'.length (m + 1) := trEvalListBound_nonneg hB0 _ _
        have hpow24 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        rw [hev_eq, wirt_add α β (SmoothNear.of_contDiffOn hsm_sum1 hU hw) (SmoothNear.of_contDiffOn hsm_sum2 hU hw),
          wirt_sum_on α β Finset.univ hterm1 hU (by simp) hw,
          wirt_sum_on α β Finset.univ hterm2 hU (by simp) hw]
        have hs1 : ‖∑ k : Fin n, wirt α β (fun z => L.coeff k z * dz k g z) w‖ ≤
            (n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin n, ‖wirt α β (fun z => L.coeff k z * dz k g z) w‖
              ≤ ∑ k : Fin n, (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hmk := tr_wirt_mul_bound hU (tr_vfield_coeff_contDiffOn hL_sm.1 k)
                  (hg_cd.dz hU k) α β hw hB_m hG_m1
                  (fun μ ν hμ hν =>
                    ((hL_bd k μ ν w hw).1).trans (hB (Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν))))
                  (fun μ ν hμ hν => by
                    rw [wirt_dz_on k μ ν hg_cd hU (by simp) hw]
                    have hle : midxAbs (μ + Pi.single k 1) + midxAbs ν ≤ m + 1 := by
                      rw [tr_midxAbs_add_single]
                      have := Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
                      dsimp [m]; omega
                    exact (ih hrest_sm hrest_bd (μ + Pi.single k 1) ν).trans
                      (tr_evalListBound_mono hB0 hB _ hle))
                calc ‖wirt α β (fun z => L.coeff k z * dz k g z) w‖
                    ≤ (2 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := hmk
                  _ ≤ (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                      refine mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hpow24 hB_m) hG_m1
            _ = (n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        have hs2 : ‖∑ k : Fin n, wirt α β (fun z => conj (L.bar.coeff k z) * dzbar k g z) w‖ ≤
            (n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin n, ‖wirt α β (fun z => conj (L.bar.coeff k z) * dzbar k g z) w‖
              ≤ ∑ k : Fin n, (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hmk := tr_wirt_mul_bound hU
                  (tr_contDiffOn_conj (tr_vfield_coeff_contDiffOn hL_sm.2 k))
                  (hg_cd.dzbar hU k) α β hw hB_m hG_m1
                  (fun μ ν hμ hν => by
                    rw [wirt_conj μ ν (SmoothNear.of_contDiffOn (tr_vfield_coeff_contDiffOn hL_sm.2 k) hU hw),
                      Complex.norm_conj]
                    have hle : midxAbs ν + midxAbs μ ≤ m := by
                      have := Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
                      dsimp [m]; omega
                    exact ((hL_bd k ν μ w hw).2).trans (hB hle))
                  (fun μ ν hμ hν => by
                    rw [wirt_dzbar_on k μ ν hg_cd hU (by simp) hw]
                    have hle : midxAbs μ + midxAbs (ν + Pi.single k 1) ≤ m + 1 := by
                      rw [tr_midxAbs_add_single]
                      have := Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)
                      dsimp [m]; omega
                    exact (ih hrest_sm hrest_bd μ (ν + Pi.single k 1)).trans
                      (tr_evalListBound_mono hB0 hB _ hle))
                calc ‖wirt α β (fun z => conj (L.bar.coeff k z) * dzbar k g z) w‖
                    ≤ (2 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := hmk
                  _ ≤ (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                      refine mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hpow24 hB_m) hG_m1
            _ = (n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        calc ‖(∑ k : Fin n, wirt α β (fun z => L.coeff k z * dz k g z) w) +
                (∑ k : Fin n, wirt α β (fun z => conj (L.bar.coeff k z) * dzbar k g z) w)‖
            ≤ ‖∑ k : Fin n, wirt α β (fun z => L.coeff k z * dz k g z) w‖ +
                ‖∑ k : Fin n, wirt α β (fun z => conj (L.bar.coeff k z) * dzbar k g z) w‖ :=
              norm_add_le _ _
          _ ≤ 2 * ((n : ℝ) * (4 : ℝ) ^ m * B m * trEvalListBound n B rest'.length (m + 1)) := by
              linarith
          _ = trEvalListBound n B (L :: M :: N :: tail').length m := by
              simp only [_root_.List.length_cons, rest', trEvalListBound]
              ring

private theorem tr_norm_wirt_realPartChoice_le {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (b : Bool) {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (α β : Fin n → ℕ)
    {w : Cn n} (hw : w ∈ U) :
    ‖wirt α β (cplx (fun y => C84.realPartChoice b (g y))) w‖ ≤
      max ‖wirt α β g w‖ ‖wirt β α g w‖ := by
  have hg_sm : SmoothNear g w := SmoothNear.of_contDiffOn hg hU hw
  have hconj_sm : SmoothNear (fun y => conj (g y)) w :=
    SmoothNear.of_contDiffOn (tr_contDiffOn_conj hg) hU hw
  cases b
  · have hc : cplx (fun y => C84.realPartChoice false (g y)) =
        fun y => ((1 / 2 : ℂ) * (g y + conj (g y))) := by
      funext y; apply Complex.ext <;> (simp [cplx, C84.realPartChoice]; try ring)
    have hadd : (fun y => g y + conj (g y)) = g + (fun y => conj (g y)) := rfl
    rw [hc, wirt_const_mul]
    dsimp only
    rw [hadd, wirt_add α β hg_sm hconj_sm, wirt_conj α β hg_sm, norm_mul]
    have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hnorm]
    have htri : ‖wirt α β g w + conj (wirt β α g w)‖ ≤
        ‖wirt α β g w‖ + ‖wirt β α g w‖ := by
      calc ‖wirt α β g w + conj (wirt β α g w)‖
          ≤ ‖wirt α β g w‖ + ‖conj (wirt β α g w)‖ := norm_add_le _ _
        _ = ‖wirt α β g w‖ + ‖wirt β α g w‖ := by rw [Complex.norm_conj]
    have hm1 : ‖wirt α β g w‖ ≤ max ‖wirt α β g w‖ ‖wirt β α g w‖ := le_max_left _ _
    have hm2 : ‖wirt β α g w‖ ≤ max ‖wirt α β g w‖ ‖wirt β α g w‖ := le_max_right _ _
    linarith
  · have hc : cplx (fun y => C84.realPartChoice true (g y)) =
        fun y => (-(Complex.I / 2)) * (g y - conj (g y)) := by
      funext y; apply Complex.ext <;> (simp [cplx, C84.realPartChoice]; try ring)
    have hsub : (fun y => g y - conj (g y)) = g - (fun y => conj (g y)) := rfl
    rw [hc, wirt_const_mul]
    dsimp only
    rw [hsub, wirt_sub α β hg_sm hconj_sm, wirt_conj α β hg_sm, norm_mul]
    have hnorm : ‖-(Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [norm_neg, norm_div, Complex.norm_I]; norm_num
    rw [hnorm]
    have htri : ‖wirt α β g w - conj (wirt β α g w)‖ ≤
        ‖wirt α β g w‖ + ‖wirt β α g w‖ := by
      calc ‖wirt α β g w - conj (wirt β α g w)‖
          ≤ ‖wirt α β g w‖ + ‖conj (wirt β α g w)‖ := norm_sub_le _ _
        _ = ‖wirt α β g w‖ + ‖wirt β α g w‖ := by rw [Complex.norm_conj]
    have hm1 : ‖wirt α β g w‖ ≤ max ‖wirt α β g w‖ ‖wirt β α g w‖ := le_max_left _ _
    have hm2 : ‖wirt β α g w‖ ≤ max ‖wirt α β g w‖ ‖wirt β α g w‖ := le_max_right _ _
    linarith

private theorem tr_wirt_tailLinear_ge_two_zero {n : ℕ} (k : Fin n)
    (A : Matrix {i : Fin n // k ≤ i} {i : Fin n // k ≤ i} ℂ) (r : Fin n)
    {ν : Fin n → ℕ} (hν : 2 ≤ midxAbs ν) (w : Cn n) :
    wirt ν 0 (fun z => tailLinear k A z r) w = 0 := by
  have hne0 : ν ≠ 0 := fun h => by simp [h, midxAbs] at hν
  have hne1 : ∀ m : Fin n, ν ≠ Pi.single m 1 := fun m h => by
    have hm : midxAbs ν = 1 := by simp [h, midxAbs]
    omega
  by_cases hr : k ≤ r
  · have heq : (fun z : Cn n => tailLinear k A z r) =
        fun z => ∑ m : {i : Fin n // k ≤ i}, A ⟨r, hr⟩ m * z m.1 := by
      funext z; simp [tailLinear, hr]
    have hterm_sm : ∀ m ∈ (Finset.univ : Finset {i : Fin n // k ≤ i}),
        ContDiffOn ℝ ∞ (fun z : Cn n => A ⟨r, hr⟩ m * z m.1) Set.univ := fun m _ =>
      (contDiff_const.mul (tr_contDiff_coord m.1)).contDiffOn
    rw [heq, wirt_sum_on ν 0 Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ w)]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hcm := congrFun (wirt_const_mul ν 0 (A ⟨r, hr⟩ m) (fun z : Cn n => z m.1)) w
    dsimp only at hcm
    rw [hcm, tr_wirt_coord]
    simp [hne0, hne1 m.1]
  · have heq : (fun z : Cn n => tailLinear k A z r) = fun z => z r := by
      funext z; simp [tailLinear, hr]
    rw [heq, tr_wirt_coord]
    simp [hne0, hne1 r]

private theorem tr_wirt_hol_eq_zero_of_ne_zero {n : ℕ} {g : Cn n → ℂ} (hg : Differentiable ℂ g)
    (μ : Fin n → ℕ) {ν : Fin n → ℕ} (hν : ν ≠ 0) (w : Cn n) :
    wirt μ ν g w = 0 := by
  have heq : g = g ∘ (_root_.id : Cn n → Cn n) := rfl
  rw [heq]
  exact Catlin.Cited.faaDiBruno_holomorphic_zero isOpen_univ isOpen_univ
    differentiableOn_id (Set.mapsTo_univ _ _) hg.differentiableOn μ hν (Set.mem_univ w)

private theorem tr_hol_linear_pigeonhole_zero {n : ℕ} (N : ℕ)
    {g : Cn n → ℂ} (hg : Differentiable ℂ g)
    (hg_deg : ∀ μ : Fin n → ℕ, N < midxAbs μ → wirt μ 0 g = 0)
    {K : Cn n → Cn n} (hK : Differentiable ℂ K)
    (hK_lin : ∀ (ν : Fin n → ℕ) (r : Fin n), 2 ≤ midxAbs ν →
      wirt ν 0 (fun y => K y r) = 0)
    {α₀ : Fin n → ℕ} (hα₀ : N < midxAbs α₀) (w : Cn n) :
    wirt α₀ 0 (g ∘ K) w = 0 := by
  rw [Catlin.Cited.faaDiBruno_holomorphic_entire hK hg α₀ w]
  refine Finset.sum_eq_zero fun t ht => ?_
  by_cases htg : N < midxAbs t.α
  · simp [hg_deg t.α htg]
  · have hsum : (t.holBlocks.map Prod.fst).sum = α₀ :=
      Catlin.Standard.Holomorphic.faaTerms_holBlocks_sum ht
    have hlen : t.holBlocks.length = midxAbs t.α := t.midxAbs_α.symm
    have hex : ∃ b ∈ t.holBlocks, 2 ≤ midxAbs b.1 := by
      by_contra hall
      push Not at hall
      have hle_sum : ∀ (L : _root_.List ((Fin n → ℕ) × Fin n)),
          (∀ b ∈ L, midxAbs b.1 ≤ 1) → midxAbs (L.map Prod.fst).sum ≤ L.length := by
        intro L hL
        induction L with
        | nil => simp [midxAbs]
        | cons b bs ihL =>
          simp only [_root_.List.map_cons, _root_.List.sum_cons, tr_midxAbs_add,
            _root_.List.length_cons]
          have hb1 := hL b (by simp)
          have hbs := ihL fun x hx => hL x (by simp [hx])
          omega
      have hle1 : midxAbs α₀ ≤ t.holBlocks.length := by
        rw [← hsum]
        exact hle_sum t.holBlocks fun b hb => Nat.lt_succ_iff.mp (hall b hb)
      omega
    obtain ⟨b, hb_mem, hb2⟩ := hex
    have hzero : wirt b.1 0 (fun y => K y b.2) w = 0 := congrFun (hK_lin b.1 b.2 hb2) w
    rw [Catlin.Standard.Holomorphic.FaaDiBrunoTerm.holProd_eq_zero_of_mem t hb_mem hzero, mul_zero]

private theorem tr_list_length_eq_sum_countIdx {n : ℕ} (w : C84.Word n)
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ x ∈ w, P x.1) :
    (∑ μ : Fin n, if P μ then w.countIdx μ else 0) = w.length := by
  induction w with
  | nil => simp [C84.Word.countIdx]
  | cons x xs ih =>
    have hcons : ∀ μ : Fin n, C84.Word.countIdx (x :: xs) μ =
        (if x.1 = μ then 1 else 0) + C84.Word.countIdx xs μ := by
      intro μ
      simp only [C84.Word.countIdx, _root_.List.filter_cons]
      by_cases hx : x.1 = μ <;> simp [hx, Nat.add_comm]
    have hsplit : (∑ μ : Fin n, if P μ then C84.Word.countIdx (x :: xs) μ else 0) =
        (∑ μ : Fin n, if P μ then (if x.1 = μ then 1 else 0) else 0) +
          (∑ μ : Fin n, if P μ then C84.Word.countIdx xs μ else 0) := by
      simp_rw [hcons]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      split_ifs <;> simp
    rw [hsplit, ih fun y hy => hP y (by simp [hy])]
    have h1 : (∑ μ : Fin n, if P μ then (if x.1 = μ then 1 else 0) else 0) = 1 := by
      rw [Finset.sum_eq_single x.1]
      · simp [hP x (by simp)]
      · intro μ _ hμx
        have hne : x.1 ≠ μ := Ne.symm hμx
        by_cases hp : P μ <;> simp [hp, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ x.1))
    rw [h1, _root_.List.length_cons]
    omega

private theorem tr_two_re_wirt_le_four {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} {R : ℝ} (hz : z ∈ polydiscR n R) (hR : R ≤ 2) :
    ‖wirt α β (cplx (fun w => 2 * (w k).re)) z‖ ≤ 4 := by
  have hzk : ‖z k‖ < 2 := lt_of_lt_of_le (hz k) hR
  have hcoord : ∀ μ ν : Fin n → ℕ, ‖wirt μ ν (fun w : Cn n => w k) z‖ ≤ 2 := by
    intro μ ν
    rw [tr_wirt_coord]
    split_ifs
    · linarith
    · simp
    · simp
    · simp
  rw [tr_cplx_two_re, wirt_add α β (SmoothNear.of_contDiff (tr_contDiff_coord k) z)
    (SmoothNear.of_contDiff (tr_contDiff_conj_coord k) z), tr_wirt_conj_coord]
  calc ‖wirt α β (fun w => w k) z + conj (wirt β α (fun w => w k) z)‖
      ≤ ‖wirt α β (fun w => w k) z‖ + ‖conj (wirt β α (fun w => w k) z)‖ := norm_add_le _ _
    _ = ‖wirt α β (fun w => w k) z‖ + ‖wirt β α (fun w => w k) z‖ := by rw [Complex.norm_conj]
    _ ≤ 4 := by linarith [hcoord α β, hcoord β α]

private theorem tr_normSq_wirt_le_four {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} {R : ℝ} (hz : z ∈ polydiscR n R) (hR : R ≤ 2) :
    ‖wirt α β (cplx (fun w => ‖w k‖ ^ 2)) z‖ ≤ 4 := by
  have hzk : ‖z k‖ < 2 := lt_of_lt_of_le (hz k) hR
  have hcoord : ∀ μ ν : Fin n → ℕ, ‖wirt μ ν (fun w : Cn n => w k) z‖ ≤ 2 := by
    intro μ ν
    rw [tr_wirt_coord]
    split_ifs
    · linarith
    · simp
    · simp
    · simp
  rw [tr_wirt_normSq, tr_wirt_conj_coord, norm_mul, Complex.norm_conj]
  calc ‖wirt α 0 (fun w => w k) z‖ * ‖wirt β 0 (fun w => w k) z‖
      ≤ 2 * 2 := mul_le_mul (hcoord α 0) (hcoord β 0) (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private theorem tr_ddbar_ofHol_ofBar_conj {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (X Y : VField n) {z : Cn n} (hz : z ∈ U) :
    CVField.ddbar (cplx f) (CVField.ofHol X) (CVField.ofBar Y) z =
      conj (CVField.ddbar (cplx f) (CVField.ofHol Y) (CVField.ofBar X) z) := by
  have hf2 : ContDiffAt ℝ 2 f z := (hf.of_le (by simp)).contDiffAt (hU.mem_nhds hz)
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar,
    ← Catlin.conj_leviAt_cplx hf2 (Y z) (X z)]

private theorem tr_norm_wirt_coord_le_two {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ polydiscR n 2) :
    ‖wirt α β (fun w : Cn n => w k) z‖ ≤ 2 := by
  rw [tr_wirt_coord]
  split_ifs
  · exact (hz k).le
  · norm_num
  · norm_num
  · norm_num

private theorem tr_norm_wirt_two_re_le_four {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ polydiscR n 2) :
    ‖wirt α β (cplx (fun w : Cn n => 2 * (w k).re)) z‖ ≤ 4 := by
  rw [tr_cplx_two_re, wirt_add α β (SmoothNear.of_contDiff (tr_contDiff_coord k) z)
    (SmoothNear.of_contDiff (tr_contDiff_conj_coord k) z)]
  have h1 := tr_norm_wirt_coord_le_two α β k hz
  have h2 : ‖wirt α β (fun w : Cn n => conj (w k)) z‖ ≤ 2 := by
    rw [tr_wirt_conj_coord, Complex.norm_conj]
    exact tr_norm_wirt_coord_le_two β α k hz
  exact (norm_add_le _ _).trans (by linarith)

private theorem tr_norm_wirt_normSq_le_four {n : ℕ} (α β : Fin n → ℕ) (k : Fin n)
    {z : Cn n} (hz : z ∈ polydiscR n 2) :
    ‖wirt α β (cplx (fun w : Cn n => ‖w k‖ ^ 2)) z‖ ≤ 4 := by
  rw [tr_wirt_normSq, norm_mul, tr_wirt_conj_coord, Complex.norm_conj]
  have h1 := tr_norm_wirt_coord_le_two α 0 k hz
  have h2 := tr_norm_wirt_coord_le_two β 0 k hz
  nlinarith [norm_nonneg (wirt α 0 (fun w : Cn n => w k) z),
    norm_nonneg (wirt β 0 (fun w : Cn n => w k) z)]

private theorem tr_countIdx_nil {n : ℕ} (k : Fin n) :
    C84.Word.countIdx ([] : C84.Word n) k = 0 := rfl

private theorem tr_countIdx_cons {n : ℕ} (xb : Fin n × Bool) (w : C84.Word n) (k : Fin n) :
    C84.Word.countIdx (xb :: w) k = (if xb.1 = k then 1 else 0) + C84.Word.countIdx w k := by
  unfold C84.Word.countIdx
  rw [List.filter_cons]
  by_cases h : xb.1 = k <;> simp [h, Nat.add_comm]

private theorem tr_countIdx_eq_zero_of_forall_ne {n : ℕ} {w : C84.Word n} {k : Fin n}
    (h : ∀ x ∈ w, x.1 ≠ k) : C84.Word.countIdx w k = 0 := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
      rw [tr_countIdx_cons]
      have h1 : x.1 ≠ k := h x (List.mem_cons.mpr (Or.inl rfl))
      have h2 : C84.Word.countIdx rest k = 0 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp [h1, h2]

private theorem tr_exists_mem_of_countIdx_pos {n : ℕ} {w : C84.Word n} {k : Fin n}
    (h : 0 < C84.Word.countIdx w k) : ∃ x ∈ w, x.1 = k := by
  by_contra hno
  have h0 : C84.Word.countIdx w k = 0 :=
    tr_countIdx_eq_zero_of_forall_ne fun x hx hxk => hno ⟨x, hx, hxk⟩
  omega

private theorem tr_sum_fin_word_eq {n : ℕ} (f : Fin n → ℝ) (w : C84.Word n) :
    (∑ m : Fin w.length, f (w.get m).1) = ∑ μ : Fin n, (w.countIdx μ : ℝ) * f μ := by
  induction w with
  | nil => simp [tr_countIdx_nil]
  | cons xb rest ih =>
      simp only [_root_.List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        _root_.List.get_eq_getElem, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ]
      change f xb.1 + ∑ x : Fin rest.length, f (rest.get x).1 = _
      rw [ih]
      have hcnt : ∀ μ : Fin n,
          ((C84.Word.countIdx (xb :: rest) μ : ℕ) : ℝ) =
            (if xb.1 = μ then (1 : ℝ) else 0) + (C84.Word.countIdx rest μ : ℝ) := by
        intro μ
        rw [tr_countIdx_cons]
        split_ifs <;> simp [Nat.cast_add]
      simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem tr_word_head_eq_of_ordered {n : ℕ} {a : ℕ} {k : Fin n}
    {w : C84.Word n} (hlen : 1 ≤ w.length) (hrange : w.IsRangeWord a k.val)
    (hord : w.IsOrdered) (hcnt : 1 ≤ w.countIdx k) :
    ∃ (xb : Fin n × Bool) (tl : C84.Word n), w = xb :: tl ∧ xb.1 = k := by
  rcases w with _ | ⟨xb, tl⟩
  · simp at hlen
  · have hxb_le : xb.1.val ≤ k.val := (hrange.2 xb (List.mem_cons.mpr (Or.inl rfl))).2
    obtain ⟨y, hy_mem, hy_k⟩ := tr_exists_mem_of_countIdx_pos hcnt
    have hk_le_xb : k.val ≤ xb.1.val := by
      rcases List.mem_cons.mp hy_mem with rfl | hy_tl
      · exact le_of_eq (congrArg Fin.val hy_k.symm)
      · simp only [C84.Word.IsOrdered, List.map_cons, List.pairwise_cons] at hord
        have hle := hord.1 y.1 (List.mem_map.mpr ⟨y, hy_tl, rfl⟩)
        rw [hy_k] at hle
        exact Fin.le_def.mp hle
    exact ⟨xb, tl, rfl, Fin.ext (le_antisymm hxb_le hk_le_xb)⟩

private theorem tr_realPartChoice_ofReal_mul (b : Bool) (c : ℝ) (z : ℂ) :
    C84.realPartChoice b ((c : ℂ) * z) = c * C84.realPartChoice b z := by
  cases b <;> simp [C84.realPartChoice]

private theorem tr_realize_congr_of_lt {n : ℕ} (X Y : Fin n → VField n) {w : C84.Word n}
    (h : ∀ x ∈ w, X x.1 = Y x.1) :
    C84.Word.realize X w = C84.Word.realize Y w := by
  refine List.map_congr_left fun x hx => ?_
  rw [h x hx]

private theorem tr_fderiv_eq_zero_of_dz_cplx_eq_zero {n : ℕ} {f : Cn n → ℝ} {x : Cn n}
    (hdz : ∀ j : Fin n, dz j (cplx f) x = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hdzbar : ∀ j : Fin n, dzbar j (cplx f) x = 0 := by
    intro j
    have hc := conj_dz j (cplx f) x
    have hc_eq : (fun y : Cn n => conj (cplx f y)) = cplx f := by funext y; simp [cplx]
    rw [hc_eq] at hc
    rw [← hc, hdz j, map_zero]
  have hofReal : (fderiv ℝ f x v : ℂ) = fderiv ℝ (cplx f) x v := by
    by_cases hf : DifferentiableAt ℝ f x
    · have hcomp : fderiv ℝ (cplx f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
      rw [hcomp]; rfl
    · have hcplx : ¬ DifferentiableAt ℝ (cplx f) x := by
        intro hcd; apply hf
        have hre : f = Complex.reCLM ∘ cplx f := by funext y; simp [cplx]
        rw [hre]
        exact Complex.reCLM.differentiableAt.comp x hcd
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcplx]
      simp
  have hsum : fderiv ℝ (cplx f) x v = 0 := by
    rw [← dzDir_add_dzbarDir v (cplx f) x, dzDir_eq_sum, dzbarDir_eq_sum]
    simp [hdz, hdzbar]
  rw [hsum] at hofReal
  exact Complex.ofReal_eq_zero.mp hofReal

private theorem tildeWeight_eq_two_of_le_pPlus {n : ℕ} {S : StandingData n} {B : BoundDatum}
    {p v : ℕ} {R₀ R : ℝ} {sys : ApproxBoundarySystemOnR R₀ S B p v}
    (st : thm73Setting S B p v R₀ R sys) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ st.pPlus) :
    st.tildeWeight j = 2 := by
  by_cases hjlt : j.val < v
  · rw [st.tildeWeight_of_lt hjlt]
    have hj_len : j.val < sys.Λ.length := by rw [sys.cl_i_len]; exact hjlt
    have hj_le_p : j.val ≤ p := by
      rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
      · have hv_eq := (st.h_l2_lam hl2).2
        omega
      · rw [st.pPlus_eq_of_lgt2 hlgt2] at hjp
        exact hjp
    exact sys.cl_i_two j.val hj_len hj1 hj_le_p
  · have hl2 : st.ell = 2 := by
      by_contra hne
      have hlgt2 : 2 < st.ell := lt_of_le_of_ne st.two_le_ell (Ne.symm hne)
      rw [st.pPlus_eq_of_lgt2 hlgt2] at hjp
      have := sys.hpv
      omega
    rw [st.tildeWeight_of_ge (not_lt.mp hjlt)]
    exact (st.h_l2_lam hl2).1

/-- [c87:aux:W7b-73-transport] Verification of Definition 4.1 clauses `(v)`–`(ix)`, `(xi)`, and `(xii)` (including `(vi-b)`) on `P_R` for the extended system `{r̂_i; L̂_j}` at rank `p^+` and dimension `v + 1`. -/
theorem thm73Transport (n T : ℕ)
    {K'_max K''_max : ℕ → ℝ} {c72_min c_l2_min C_G_max C_GInv_max ρ₃_min : ℝ}
    (hK'_seq : IsPackageSeq K'_max) (hc72 : 0 < c72_min) (hcl2 : 0 < c_l2_min)
    (hCG : 0 < C_G_max) (hCGInv : 0 < C_GInv_max) (hρ₃ : 0 < ρ₃_min) :
    ∃ (C_tr : ℕ → ℝ) (c_viii_tr C_viii_tr c_xi_tr C_xi_tr : ℝ),
      (∀ m : ℕ, 0 < C_tr m) ∧
      c_viii_tr ∈ Set.Ioc (0 : ℝ) 1 ∧
      1 ≤ C_viii_tr ∧
      c_xi_tr ∈ Set.Ioc (0 : ℝ) 1 ∧
      1 ≤ C_xi_tr ∧
      ∀ {S : StandingData n} {B : BoundDatum} {p v : ℕ} {R₀ R : ℝ}
        {sys : ApproxBoundarySystemOnR R₀ S B p v}
        (st : thm73Setting S B p v R₀ R sys),
        S.T = T →
        (∀ m : ℕ, st.K' m ≤ K'_max m) →
        (∀ m : ℕ, st.K'' m ≤ K''_max m) →
        c72_min ≤ st.c72 →
        c_l2_min ≤ st.c_l2 →
        st.C_Gchi ≤ C_G_max →
        st.C_GInv ≤ C_GInv_max →
        ρ₃_min ≤ st.ρ₃ →
        ContDiffOn ℝ ∞ (st.rHat ⟨0, S.n_pos⟩) (polydiscR n R) ∧
        (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
          ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R)) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < v + 1 →
          ContDiffOn ℝ ∞ (st.LHat k) (polydiscR n R)) ∧
        (∃ R₁_hat : Cn n → ℝ,
          ContDiffOn ℝ ∞ R₁_hat (polydiscR n R) ∧
          R₁_hat 0 = 0 ∧
          fderiv ℝ R₁_hat 0 = 0 ∧
          (∀ z ∈ polydiscR n R,
            st.rHat ⟨0, S.n_pos⟩ z =
              2 * (z ⟨0, S.n_pos⟩).re +
                (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) +
                R₁_hat z) ∧
          (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
            wirt α 0 (cplx R₁_hat) 0 = 0) ∧
          (∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
            dz j (dzbar j (cplx R₁_hat)) 0 = 0) ∧
          (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ st.pPlus →
            midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
            wirt α 0 (dzbar j (cplx R₁_hat)) 0 = 0) ∧
          (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
            ‖wirt α β (cplx R₁_hat) z‖ ≤ C_tr (midxAbs α + midxAbs β))) ∧
        (∃ Rk_hat : Fin n → Cn n → ℝ,
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            ContDiffOn ℝ ∞ (Rk_hat k) (polydiscR n R)) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
            st.rHat k z = 2 * (z k).re + Rk_hat k z) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
              (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk_hat k)) 0 = 0) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            dz k (cplx (Rk_hat k)) 0 = 0) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
              ‖wirt α β (cplx (Rk_hat k)) z‖ ≤ C_tr (midxAbs α + midxAbs β))) ∧
        (∀ (k i : Fin n), 1 ≤ k.val → k.val < v + 1 →
          ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
            ‖wirt α β ((st.LHat k).coeff i) z‖ ≤ C_tr (midxAbs α + midxAbs β)) ∧
        ((∀ k : Fin n, 1 ≤ k.val → k.val ≤ st.pPlus → ∀ z ∈ polydiscR n R,
            c_viii_tr ≤
              (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
                (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ∧
            (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ≤ C_viii_tr) ∧
          (∀ z ∈ polydiscR n R,
            c_viii_tr ≤ ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ∧
            ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ≤ C_viii_tr)) ∧
        ((∀ (i k : Fin n), 1 ≤ i.val → i.val < v + 1 →
            (k.val = 0 ∨ (st.pPlus + 1 ≤ k.val ∧ k.val < v + 1)) → k < i →
            ∀ z ∈ polydiscR n R, (st.LHat i).apply (cplx (st.rHat k)) z = 0) ∧
          (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ st.pPlus → 1 ≤ i.val → i.val < v + 1 → i ≠ j →
            ∀ z ∈ polydiscR n R,
              CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
                (CVField.ofHol (st.LHat i)) (CVField.ofBar (st.LHat j)) z = 0)) ∧
        ((∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            3 ≤ (st.wNext k).length) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            (st.wNext k).IsRangeWord (st.pPlus + 1) k.val) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            (st.wNext k).IsOrdered) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            1 ≤ (st.wNext k).countIdx k ∧
            (∑ μ : Fin n, if st.pPlus + 1 ≤ μ.val ∧ μ ≤ k then
                ((st.wNext k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
            c_xi_tr ≤
              ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
                (C84.Word.realize st.LHat (st.wNext k)) 0‖ ∧
            ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (C84.Word.realize st.LHat (st.wNext k)) 0‖ ≤ C_xi_tr) ∧
          (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
            st.rHat k z =
              C84.realPartChoice (st.useImNext k)
                (C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
                  (C84.Word.realize st.LHat (st.wNext k).tail) z))) := by
  have _ := hCGInv
  let C_tr : ℕ → ℝ := trC n T K'_max K''_max C_G_max C_GInv_max ρ₃_min
  let c_viii_tr : ℝ :=
    min 1 (min ((2 : ℝ)⁻¹ * (K'_max 0)⁻¹)
      (min ((2 : ℝ)⁻¹ * c72_min) ((2 : ℝ)⁻¹ * ((K'_max 0)⁻¹ * Real.sqrt c_l2_min))))
  let C_viii_tr : ℝ :=
    max 1 (max ((n : ℝ) ^ 2 * (C_tr 2 + (n : ℝ) + 2) * (C_tr 0) ^ 2)
      ((n.factorial : ℝ) * (C_tr 0) ^ n))
  let c_xi_tr : ℝ := min 1 (min (K'_max 0)⁻¹ c72_min)
  let C_xi_tr : ℝ := max 1 (trSFullBound n T K'_max K''_max 0)
  have hK'0_pos : 0 < K'_max 0 := lt_of_lt_of_le zero_lt_one hK'_seq.2
  have hCtr_pos : ∀ m : ℕ, 0 < C_tr m := fun m =>
    trC_pos n T K'_max K''_max C_G_max C_GInv_max hρ₃ m
  have hc_viii_mem : c_viii_tr ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨?_, min_le_left _ _⟩
    have h1 : 0 < (2 : ℝ)⁻¹ * (K'_max 0)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hK'0_pos)
    have h2 : 0 < (2 : ℝ)⁻¹ * c72_min := mul_pos (by norm_num) hc72
    have h3 : 0 < (2 : ℝ)⁻¹ * ((K'_max 0)⁻¹ * Real.sqrt c_l2_min) :=
      mul_pos (by norm_num) (mul_pos (inv_pos.mpr hK'0_pos) (Real.sqrt_pos.mpr hcl2))
    exact lt_min zero_lt_one (lt_min h1 (lt_min h2 h3))
  have hC_viii_ge : 1 ≤ C_viii_tr := le_max_left _ _
  have hc_xi_mem : c_xi_tr ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (lt_min (inv_pos.mpr hK'0_pos) hc72), min_le_left _ _⟩
  have hC_xi_ge : 1 ≤ C_xi_tr := le_max_left _ _
  refine ⟨C_tr, c_viii_tr, C_viii_tr, c_xi_tr, C_xi_tr,
    hCtr_pos, hc_viii_mem, hC_viii_ge, hc_xi_mem, hC_xi_ge, ?_⟩
  intro S B p v R₀ R sys st hT hK' hK'' hc72_st hcl2_st hCG_st hCGInv_st hρ₃_st
  -- Step 1 (Pull-back by G): smoothness on U_θ, G⁻¹(U_θ) biholomorphism, and list/apply pull-back.
  have hΦ_maps_unit : Set.MapsTo st.Φ (unitPolydisc n) (unitPolydisc n) := by
    intro w hw j
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hr_lt : Real.rpow st.γ (1 / (S.T : ℝ)) < 1 :=
      Real.rpow_lt_one st.γ_pos.le st.γ_lt_one (one_div_pos.mpr hT_pos)
    have hphi_lt : st.phiScale j < 1 := (st.phiScale_le_rpow_T j).trans_lt hr_lt
    change ‖(st.phiScale j : ℂ) * w j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (st.phiScale_pos j).le]
    calc st.phiScale j * ‖w j‖ ≤ st.phiScale j * 1 :=
          mul_le_mul_of_nonneg_left (hw j).le (st.phiScale_pos j).le
      _ = st.phiScale j := mul_one _
      _ < 1 := hphi_lt
  have hΦ_pre : IsOpen (st.Φ ⁻¹' unitPolydisc n) ∧
      IsBiholomorphOn st.Φ (st.Φ ⁻¹' unitPolydisc n) (unitPolydisc n) :=
    Catlin.Cited.pullback_of_eq_diagReal_biholomorph_preimage isOpen_unitPolydisc
      st.phiScale_pos (fun _ _ => rfl)
  have hΦ_cd : ContDiffOn ℝ ∞ st.Φ (unitPolydisc n) :=
    (st.isPolyAutomorphism_Φ.differentiable.differentiableOn.contDiffOn_real isOpen_univ le_rfl).mono
      (Set.subset_univ _)
  have hs_smooth : ∀ i : Fin n, (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v)) →
      ContDiffOn ℝ ∞ (st.s i) (unitPolydisc n) := by
    intro i hi
    let sys₁ := sys.toApproxBoundarySystem st.hR₀.1
    have hr : ContDiffOn ℝ ∞ (sys.rSys i) (unitPolydisc n) := by
      rcases hi with hi0 | ⟨hp, hv⟩
      · have hi_eq : i = ⟨0, S.n_pos⟩ := Fin.ext hi0
        rw [hi_eq]; exact sys₁.smooth_r1
      · exact sys₁.smooth_rk i hp hv
    change ContDiffOn ℝ ∞ (fun w => Real.rpow st.γ (-(1 / st.tildeWeight i)) * sys.rSys i (st.Φ w))
      (unitPolydisc n)
    exact contDiffOn_const.mul (hr.comp hΦ_cd hΦ_maps_unit)
  have hLPrime_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v →
      ContDiffOn ℝ ∞ (st.LPrime j) (unitPolydisc n) := by
    intro j hj1 hjv
    let sys₁ := sys.toApproxBoundarySystem st.hR₀.1
    have hpb : ContDiffOn ℝ ∞ (VField.pullback st.Φ (sys.L j)) (st.Φ ⁻¹' unitPolydisc n) :=
      VField.pullback_contDiffOn hΦ_pre.2 (sys₁.smooth_Lk j hj1 hjv)
    have hsub : unitPolydisc n ⊆ st.Φ ⁻¹' unitPolydisc n := fun w hw => hΦ_maps_unit hw
    exact Catlin.Standard.Holomorphic.VField.smul_contDiffOn _ (hpb.mono hsub)
  have hLSharp_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v + 1 →
      ContDiffOn ℝ ∞ (st.LSharp j) st.U_θ := by
    intro j hj1 hjv
    by_cases hjlt : j.val < v
    · have heq : st.LSharp j = st.LPrime j := by simp [thm73Setting.LSharp, sharpFieldOf, hjlt.ne]
      rw [heq]
      exact (hLPrime_smooth j hj1 hjlt).mono st.hU_θ_sub
    · have hj_eq : j.val = v := by omega
      have heq : st.LSharp j = st.Lθ := by simp [thm73Setting.LSharp, sharpFieldOf, hj_eq]
      rw [heq]
      exact st.hLθ_smooth
  have hsNext_smooth : ContDiffOn ℝ ∞ st.sNext st.U_θ := by
    have hlist_sm : ∀ L ∈ C84.Word.realize st.LSharp st.w_θ.tail, L.SmoothOn st.U_θ := by
      intro L hL
      rcases _root_.List.mem_map.mp hL with ⟨⟨j, b⟩, hj_mem, rfl⟩
      obtain ⟨hpj, hjv⟩ := st.hw_θ_range.2 (j, b) (_root_.List.mem_of_mem_tail hj_mem)
      dsimp only at hpj hjv
      have hj_sm : ContDiffOn ℝ ∞ (st.LSharp j) st.U_θ :=
        hLSharp_smooth j (by omega) (by omega)
      cases b
      · exact ⟨hj_sm, contDiffOn_const⟩
      · exact ⟨contDiffOn_const, hj_sm⟩
    have hev_sm := evalListDdbar_contDiffOn_open st.hU_θ_open
      ((hs_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).mono st.hU_θ_sub).cplx hlist_sm
    exact contDiffOn_realPartChoice st.useIm_θ hev_sm
  have hG_pre : IsOpen (st.G ⁻¹' st.U_θ) ∧ IsBiholomorphOn st.G (st.G ⁻¹' st.U_θ) st.U_θ := by
    have h := st.isBiholomorphOn_G.restr_target st.hU_θ_open (Set.subset_univ _)
    simpa [Set.univ_inter] using h
  have hΔ_maps : Set.MapsTo st.DeltaKappa (polydiscR n R) (st.G ⁻¹' st.U_θ) := by
    intro z hz
    have hz2 : z ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono st.hR.2 (polydiscR_subset_closedPolydiscR R hz)
    exact st.hρ₀_sub_U_θ (st.G_comp_DeltaKappa_mapsTo_closedPolydiscR_ρ₀ hz2)
  have hsFull_smooth : ∀ i : Fin n, (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
      ContDiffOn ℝ ∞ (st.sFull i) st.U_θ ∧ ContDiffOn ℝ ∞ (st.rTilde i) (st.G ⁻¹' st.U_θ) := by
    intro i hi
    have hsF : ContDiffOn ℝ ∞ (st.sFull i) st.U_θ := by
      by_cases hiv : i.val = v
      · have heq : st.sFull i = st.sNext := by simp [thm73Setting.sFull, hiv]
        rw [heq]; exact hsNext_smooth
      · have heq : st.sFull i = st.s i := by simp [thm73Setting.sFull, hiv]
        rw [heq]
        refine (hs_smooth i ?_).mono st.hU_θ_sub
        rcases hi with hi0 | ⟨hp, hv⟩
        · exact Or.inl hi0
        · refine Or.inr ⟨le_trans ?_ hp, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) hiv⟩
          by_cases hl2 : st.ell = 2
          · rw [st.pPlus_eq_of_l2 hl2]; omega
          · rw [st.pPlus_eq_of_lgt2 (lt_of_le_of_ne st.two_le_ell (Ne.symm hl2))]
    have hG_cd : ContDiffOn ℝ ∞ st.G (st.G ⁻¹' st.U_θ) :=
      hG_pre.2.differentiableOn.contDiffOn_real hG_pre.1 le_rfl
    exact ⟨hsF, hsF.comp hG_cd hG_pre.2.mapsTo⟩
  have hLTilde_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v + 1 →
      ContDiffOn ℝ ∞ (st.LSharp j) st.U_θ ∧ ContDiffOn ℝ ∞ (st.LTilde j) (st.G ⁻¹' st.U_θ) := by
    intro j hj1 hjv
    have hLS := hLSharp_smooth j hj1 hjv
    exact ⟨hLS, VField.pullback_contDiffOn hG_pre.2 hLS⟩
  have step1 :
      IsOpen (st.G ⁻¹' st.U_θ) ∧
      IsBiholomorphOn st.G (st.G ⁻¹' st.U_θ) st.U_θ ∧
      Set.MapsTo st.DeltaKappa (polydiscR n R) (st.G ⁻¹' st.U_θ) ∧
      (∀ i : Fin n, (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
        ContDiffOn ℝ ∞ (st.sFull i) st.U_θ ∧ ContDiffOn ℝ ∞ (st.rTilde i) (st.G ⁻¹' st.U_θ)) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val < v + 1 →
        ContDiffOn ℝ ∞ (st.LSharp j) st.U_θ ∧ ContDiffOn ℝ ∞ (st.LTilde j) (st.G ⁻¹' st.U_θ)) ∧
      (∀ (j : Fin n) (f : Cn n → ℂ), 1 ≤ j.val → j.val < v + 1 →
        ContDiffOn ℝ ∞ f st.U_θ → ∀ u ∈ st.G ⁻¹' st.U_θ,
          (st.LTilde j).apply (f ∘ st.G) u = (st.LSharp j).apply f (st.G u)) ∧
      (∀ (w : C84.Word n), (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v + 1) →
        ∀ u ∈ st.G ⁻¹' st.U_θ,
          C84.evalListDdbar (cplx (st.rTilde ⟨0, S.n_pos⟩)) (C84.Word.realize st.LTilde w) u =
            C84.evalListDdbar (cplx (st.sFull ⟨0, S.n_pos⟩)) (C84.Word.realize st.LSharp w) (st.G u)) := by
    refine ⟨hG_pre.1, hG_pre.2, hΔ_maps, hsFull_smooth, hLTilde_smooth, ?_, ?_⟩
    · intro j f _ _ hf u hu
      have hf_diff : DifferentiableAt ℝ f (st.G u) :=
        (hf.contDiffAt (st.hU_θ_open.mem_nhds hu)).differentiableAt (by simp)
      exact VField.pullback_apply st.isBiholomorphOn_G (st.LSharp j) (Set.mem_univ u) hf_diff
    · intro w hw u hu
      by_cases hw2 : 2 ≤ w.length
      · have hpure : C84.IsPureFieldList st.U_θ (C84.Word.realize st.LSharp w) := by
          refine ⟨by simpa using hw2, fun L hL => ?_⟩
          rcases _root_.List.mem_map.mp hL with ⟨⟨j, b⟩, hj_mem, rfl⟩
          have hj := hw (j, b) hj_mem
          have hLS := hLSharp_smooth j hj.1 hj.2
          cases b
          · exact ⟨⟨hLS, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
          · exact ⟨⟨contDiffOn_const, hLS⟩, CVField.isPure_ofBar _⟩
        have hf0 := (hsFull_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).1.cplx
        have hnat := Catlin.C87.W7b.naturality.1 hG_pre.2 hf0 hpure u hu
        rw [realize_map_pullback] at hnat
        exact hnat
      · have hlt : w.length < 2 := Nat.lt_of_not_le hw2
        match w with
        | [] => simp [C84.Word.realize]
        | [_] => simp [C84.Word.realize]
  -- Step 2 (Dilation by Δ_κ): Wirtinger, field-apply, and list-∂∂̄ scaling.
  have step2 :
      (∀ (i : Fin n) (α β : Fin n → ℕ),
        (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
        ∀ z ∈ polydiscR n R,
          wirt α β (cplx (st.rHat i)) z =
            (Real.rpow st.κ (-(1 / st.tildeWeight i) +
              ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) : ℂ) *
              wirt α β (cplx (st.rTilde i)) (st.DeltaKappa z)) ∧
      (∀ (j k : Fin n), 1 ≤ j.val → j.val < v + 1 →
        (k.val = 0 ∨ (st.pPlus + 1 ≤ k.val ∧ k.val < v + 1)) →
        ∀ z ∈ polydiscR n R,
          (st.LHat j).apply (cplx (st.rHat k)) z =
            (Real.rpow st.κ (1 / st.tildeWeight j - 1 / st.tildeWeight k) : ℂ) *
              (st.LTilde j).apply (cplx (st.rTilde k)) (st.DeltaKappa z)) ∧
      (∀ (w : C84.Word n), (∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v + 1) →
        ∀ z ∈ polydiscR n R,
          C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩)) (C84.Word.realize st.LHat w) z =
            (Real.rpow st.κ ((∑ j : Fin w.length, 1 / st.tildeWeight (w.get j).1) - 1) : ℂ) *
              C84.evalListDdbar (cplx (st.rTilde ⟨0, S.n_pos⟩))
                (C84.Word.realize st.LTilde w) (st.DeltaKappa z)) := by
    have hΔ_eq : ∀ (z : Cn n) (k : Fin n),
        st.DeltaKappa z k = (Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) * z k :=
      fun _ _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i α β hi z hz
      have hr_eq : cplx (st.rHat i) =
          fun y => (Real.rpow st.κ (-(1 / st.tildeWeight i)) : ℂ) *
            cplx (st.rTilde i) (st.DeltaKappa y) := by
        funext y
        simp [thm73Setting.rHat, cplx]
      rw [hr_eq]
      exact Catlin.Cited.pullback_wirt_const_mul_rpow_diag st.κ_pos
        (fun j => 1 / st.tildeWeight j) hΔ_eq hG_pre.1
        (hsFull_smooth i hi).2.cplx (1 / st.tildeWeight i) α β (hΔ_maps hz)
    · intro j k hj1 hjv hk z hz
      have hk_diff : DifferentiableAt ℝ (cplx (st.rTilde k)) (st.DeltaKappa z) :=
        ((hsFull_smooth k hk).2.cplx.contDiffAt (hG_pre.1.mem_nhds (hΔ_maps hz))).differentiableAt
          (by simp)
      have hr_eq : cplx (st.rHat k) =
          fun y => (Real.rpow st.κ (-(1 / st.tildeWeight k)) : ℂ) *
            (cplx (st.rTilde k) ∘ st.DeltaKappa) y := by
        funext y
        simp [thm73Setting.rHat, cplx]
      have hpb_apply :
          (VField.pullback st.DeltaKappa (st.LTilde j)).apply
              (cplx (st.rTilde k) ∘ st.DeltaKappa) z =
            (st.LTilde j).apply (cplx (st.rTilde k)) (st.DeltaKappa z) :=
        VField.pullback_apply st.isPolyAutomorphism_DeltaKappa.isBiholomorphOn_univ
          (st.LTilde j) (Set.mem_univ z) hk_diff
      change ((Real.rpow st.κ (1 / st.tildeWeight j) : ℂ) •
          VField.pullback st.DeltaKappa (st.LTilde j)).apply (cplx (st.rHat k)) z = _
      have hrp : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun _ _ => rfl
      rw [Catlin.Standard.Holomorphic.VField.smul_apply, hr_eq,
        VField.apply_const_mul _ _ _ z, hpb_apply, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [hrp, ← Real.rpow_add st.κ_pos, sub_eq_add_neg]
    · intro w hw z hz
      by_cases hw2 : 2 ≤ w.length
      · have hpure : C84.IsPureFieldList (st.G ⁻¹' st.U_θ) (C84.Word.realize st.LTilde w) := by
          refine ⟨by simpa using hw2, fun L hL => ?_⟩
          rcases _root_.List.mem_map.mp hL with ⟨⟨j, b⟩, hj_mem, rfl⟩
          have hj := hw (j, b) hj_mem
          have hLT := (hLTilde_smooth j hj.1 hj.2).2
          cases b
          · exact ⟨⟨hLT, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
          · exact ⟨⟨contDiffOn_const, hLT⟩, CVField.isPure_ofBar _⟩
        have hnat := Catlin.C87.W7b.naturality.2 (fun j => 1 / st.tildeWeight j) st.κ_pos 1
          hG_pre.1 (hsFull_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).2.cplx hpure
          (fun j : Fin (C84.Word.realize st.LTilde w).length =>
            1 / st.tildeWeight (w.get ⟨j.val, by simpa using j.isLt⟩).1)
          z (hΔ_maps hz)
        have hhatf :
            (fun y => (Real.rpow st.κ (-1) : ℂ) *
              cplx (st.rTilde ⟨0, S.n_pos⟩) (dilationWt (fun j => 1 / st.tildeWeight j) st.κ y)) =
            cplx (st.rHat ⟨0, S.n_pos⟩) := by
          funext y
          simp only [thm73Setting.rHat, st.tildeWeight_zero, div_one, cplx, Complex.ofReal_mul]
          rfl
        have hhatLs :
            (_root_.List.ofFn fun j : Fin (C84.Word.realize st.LTilde w).length =>
              ({ hol := (Real.rpow st.κ (1 / st.tildeWeight (w.get ⟨j.val, by simpa using j.isLt⟩).1) : ℂ) •
                  (CVField.pullback (dilationWt (fun j => 1 / st.tildeWeight j) st.κ)
                    ((C84.Word.realize st.LTilde w).get j)).hol
                 bar := (Real.rpow st.κ (1 / st.tildeWeight (w.get ⟨j.val, by simpa using j.isLt⟩).1) : ℂ) •
                  (CVField.pullback (dilationWt (fun j => 1 / st.tildeWeight j) st.κ)
                    ((C84.Word.realize st.LTilde w).get j)).bar } : CVField n)) =
            C84.Word.realize st.LHat w := by
          change _ = C84.Word.realize
            (fun j => (Real.rpow st.κ (1 / st.tildeWeight j) : ℂ) •
              VField.pullback st.DeltaKappa (st.LTilde j)) w
          rw [realize_hat_eq_scaled]
          rfl
        rw [hhatf, hhatLs] at hnat
        rw [hnat]
        have hsum_eq :
            (∑ j : Fin (C84.Word.realize st.LTilde w).length,
              1 / st.tildeWeight (w.get ⟨j.val, by simpa using j.isLt⟩).1) =
            ∑ j : Fin w.length, 1 / st.tildeWeight (w.get j).1 :=
          Fintype.sum_equiv (finCongr (by simp)) _ _ fun _ => rfl
        rw [hsum_eq]
        rfl
      · have hlt : w.length < 2 := Nat.lt_of_not_le hw2
        match w with
        | [] => simp [C84.Word.realize]
        | [_] => simp [C84.Word.realize]
  -- Step 3 ((v), jets of r̃_1, case ℓ > 2).
  have step3 : 2 < st.ell →
      SatisfiesP1 S.T (st.rTilde ⟨0, S.n_pos⟩) ∧
      ∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
        SatisfiesP2At S.T j (st.rTilde ⟨0, S.n_pos⟩) := by
    intro hlgt2
    have hrT_eq : st.rTilde ⟨0, S.n_pos⟩ = st.s ⟨0, S.n_pos⟩ ∘ st.G := by
      have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := Nat.ne_of_lt st.one_le_v
      funext z
      simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, hne, thm73Setting.G]
    have hs1_cT : ContDiffAt ℝ (S.T + 1 : ℕ) (st.s ⟨0, S.n_pos⟩) 0 :=
      ((hs_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).contDiffAt
        (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    have hsh := (Catlin.C87.W7b.shear S.T st.admissible_G).1
    have h0_lt : (⟨0, S.n_pos⟩ : Fin n) < st.vIdx := st.one_le_v
    have hsh0 := hsh ⟨0, S.n_pos⟩ h0_lt (f := st.s ⟨0, S.n_pos⟩)
    rw [hrT_eq]
    refine ⟨?_, fun j hj1 hjp => ?_⟩
    · rw [satisfiesP1_iff (hn := S.n_pos)]
      have hs1_p1 := (satisfiesP1_iff (hn := S.n_pos) S.T (st.s ⟨0, S.n_pos⟩)).mp st.hS2_P1
      exact ⟨hsh0.2.2.1.trans hs1_p1.1,
        (hsh0.2.2.2.1 (hs1_cT.of_le (by exact_mod_cast (by omega : 1 ≤ S.T + 1)))).trans hs1_p1.2.1,
        hsh0.1 hs1_cT hs1_p1.2.2⟩
    · have hj_le_p : j.val ≤ p := by rwa [st.pPlus_eq_of_lgt2 hlgt2] at hjp
      have hj_lt : j < st.vIdx := Fin.lt_def.mpr (by
        have := sys.hpv
        simp [thm73Setting.vIdx]
        omega)
      have hshj := hsh j hj_lt (f := st.s ⟨0, S.n_pos⟩)
      have hs1_p2 := st.hS2_P2 j hj1 hj_le_p
      have h1T := S.one_le_T
      exact ⟨(hshj.2.2.2.2 (hs1_cT.of_le (by exact_mod_cast (by omega : 2 ≤ S.T + 1)))).trans hs1_p2.1,
        hshj.2.1 hs1_cT hs1_p2.2⟩
  -- Step 4 ((v), jets of r̃_1, case ℓ = 2).
  have step4 : st.ell = 2 →
      SatisfiesP1 S.T (st.rTilde ⟨0, S.n_pos⟩) ∧
      ∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
        SatisfiesP2At S.T j (st.rTilde ⟨0, S.n_pos⟩) := by
    intro hl2
    have hn := st.h_l2_norm hl2
    have hrT_eq : st.rTilde ⟨0, S.n_pos⟩ =
        rescaledFnOf sys.Λ st.lam_next
          ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.rSys ⟨0, S.n_pos⟩ ∘
          (tailLinear st.vIdx st.A ∘ coordShear st.vIdx st.chiDiag st.chiShear) := by
      have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := Nat.ne_of_lt st.one_le_v
      funext z
      simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, hne,
        thm73Setting.s, thm73Setting.γ, thm73Setting.Γ, thm73Setting.χ,
        thm73Setting.δ', thm73Setting.Λ_prime]
    rw [hrT_eq, st.pPlus_eq_of_l2 hl2]
    exact ⟨hn.1, hn.2.1⟩
  -- Step 5 ((v), remaining jet conditions for any real f with (P1) and (P2) up to p^+).
  have step5 :
      ∀ (f : Cn n → ℝ),
        ContDiffOn ℝ ∞ f (polydiscR n R) →
        SatisfiesP1 S.T f →
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus → SatisfiesP2At S.T j f) →
        let Rf : Cn n → ℝ := fun z =>
          f z - (2 * (z ⟨0, S.n_pos⟩).re +
            ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0)
        ContDiffOn ℝ ∞ Rf (polydiscR n R) ∧
        Rf 0 = 0 ∧
        fderiv ℝ Rf 0 = 0 ∧
        (∀ z ∈ polydiscR n R,
          f z = 2 * (z ⟨0, S.n_pos⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) + Rf z) ∧
        (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          wirt α 0 (cplx Rf) 0 = 0) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
          dz j (dzbar j (cplx Rf)) 0 = 0) ∧
        (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ st.pPlus →
          midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
          wirt α 0 (dzbar j (cplx Rf)) 0 = 0) := by
    intro f hf_cd hf_P1 hf_P2 Rf
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one st.hR.1
    have h0R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
    have hre_cd : ContDiff ℝ ∞ (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord ⟨0, S.n_pos⟩))
    have hterm_cd : ∀ k : Fin n,
        ContDiff ℝ ∞ (fun z : Cn n => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) :=
      fun k => by
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ st.pPlus
        · simp only [hk, and_self, ↓reduceIte]
          exact ((tr_contDiff_coord k).norm_sq ℝ)
        · simp only [hk, ↓reduceIte]; exact contDiff_const
    have hquad_cd : ContDiff ℝ ∞
        (fun z : Cn n => ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) :=
      ContDiff.sum fun k _ => hterm_cd k
    have hRf_cd : ContDiffOn ℝ ∞ Rf (polydiscR n R) :=
      hf_cd.sub (hre_cd.add hquad_cd).contDiffOn
    have hRf0 : Rf 0 = 0 := by
      simp [Rf, hf_P1.1]
    have hcplx_Rf : cplx Rf =
        cplx f - (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re) +
          fun z : Cn n => ∑ k : Fin n,
            if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w : Cn n => ‖w k‖ ^ 2) z else 0) := by
      funext z
      simp only [Rf, cplx_apply, Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_sum]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    have hsm_f : SmoothNear (cplx f) 0 := SmoothNear.of_contDiffOn hf_cd.cplx (isOpen_polydiscR R) h0R
    have hsm_re : SmoothNear (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re)) 0 :=
      SmoothNear.of_contDiff (tr_contDiff_cplx hre_cd) 0
    have hsm_quad : SmoothNear (fun z : Cn n => ∑ k : Fin n,
        if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w : Cn n => ‖w k‖ ^ 2) z else 0) 0 :=
      SmoothNear.of_contDiff (ContDiff.sum fun k _ => by
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ st.pPlus
        · simp only [hk, and_self, ↓reduceIte]; exact tr_contDiff_cplx ((tr_contDiff_coord k).norm_sq ℝ)
        · simp only [hk, ↓reduceIte]; exact contDiff_const) 0
    have hterm_sm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ContDiffOn ℝ ∞ (fun z : Cn n =>
          if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w : Cn n => ‖w k‖ ^ 2) z else 0)
          Set.univ := fun k _ => by
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ st.pPlus
      · simp only [hk, and_self, ↓reduceIte]; exact (tr_contDiff_cplx ((tr_contDiff_coord k).norm_sq ℝ)).contDiffOn
      · simp only [hk, ↓reduceIte]; exact contDiffOn_const
    have hdz_Rf : ∀ j : Fin n, dz j (cplx Rf) 0 = 0 := by
      intro j
      rw [← wirt_unitMidx_left j (cplx Rf), hcplx_Rf,
        wirt_sub (unitMidx j) 0 hsm_f (hsm_re.add hsm_quad),
        wirt_add (unitMidx j) 0 hsm_re hsm_quad,
        wirt_sum_on (unitMidx j) 0 Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ 0),
        wirt_unitMidx_left, wirt_unitMidx_left]
      have hf_dz : dz j (cplx f) 0 = if j = ⟨0, S.n_pos⟩ then 1 else 0 := by
        have hp := (satisfiesP1_iff (hn := S.n_pos) S.T f).mp hf_P1
        by_cases hj0 : j = ⟨0, S.n_pos⟩
        · subst hj0; simpa using hp.2.1
        · have h0lt : ⟨0, S.n_pos⟩ < j := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h))
          simpa [hj0] using hp.2.2.dz_zero_of_gt S.one_le_T h0lt
      have hre_dz : dz j (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re)) 0 =
          if j = ⟨0, S.n_pos⟩ then 1 else 0 := by
        rw [← wirt_unitMidx_left, tr_cplx_two_re,
          wirt_add (unitMidx j) 0 (SmoothNear.of_contDiff (tr_contDiff_coord ⟨0, S.n_pos⟩) 0)
            (SmoothNear.of_contDiff (tr_contDiff_conj_coord ⟨0, S.n_pos⟩) 0),
          tr_wirt_conj_coord, tr_wirt_coord, tr_wirt_coord]
        simp [tr_unitMidx_ne_zero j, tr_unitMidx_eq_single_iff]
      have hquad_dz : (∑ k : Fin n, wirt (unitMidx j) 0
          (fun z => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w => ‖w k‖ ^ 2) z else 0) 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [tr_wirt_normSq, tr_wirt_conj_coord, tr_wirt_coord]; simp
        · rw [tr_wirt_const]; simp
      rw [hf_dz, hre_dz, hquad_dz, add_zero, sub_self]
    have hRf_df0 : fderiv ℝ Rf 0 = 0 := tr_fderiv_eq_zero_of_dz_cplx_eq_zero hdz_Rf
    have hRfa : ∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
        wirt α 0 (cplx Rf) 0 = 0 := by
      intro α hα0 h1 hle
      rw [hcplx_Rf, wirt_sub α 0 hsm_f (hsm_re.add hsm_quad),
        wirt_add α 0 hsm_re hsm_quad,
        wirt_sum_on α 0 Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ 0)]
      have hfa : wirt α 0 (cplx f) 0 = 0 :=
        ((satisfiesP1_iff (hn := S.n_pos) S.T f).mp hf_P1).2.2 α h1 hle fun i hi => by
          have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext (Nat.le_zero.mp hi)
          subst hi0; exact hα0
      have hre_a : wirt α 0 (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re)) 0 = 0 := by
        rw [tr_cplx_two_re, wirt_add α 0
          (SmoothNear.of_contDiff (tr_contDiff_coord ⟨0, S.n_pos⟩) 0)
          (SmoothNear.of_contDiff (tr_contDiff_conj_coord ⟨0, S.n_pos⟩) 0),
          tr_wirt_conj_coord, tr_wirt_coord, tr_wirt_coord]
        have hα_ne0 : α ≠ 0 := fun h => by simp [h, midxAbs] at h1
        have hα_ne1 : α ≠ Pi.single ⟨0, S.n_pos⟩ 1 := by
          intro h
          have hv := congrFun h ⟨0, S.n_pos⟩
          simp [hα0] at hv
        simp [hα_ne0, hα_ne1]
      have hquad_a : (∑ k : Fin n, wirt α 0
          (fun z => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w => ‖w k‖ ^ 2) z else 0) 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [tr_wirt_normSq, tr_wirt_conj_coord, tr_wirt_coord]; simp
        · rw [tr_wirt_const]; simp [show α ≠ 0 from fun h => by simp [h, midxAbs] at h1]
      rw [hfa, hre_a, hquad_a, add_zero, sub_zero]
    have hRfb : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
        dz j (dzbar j (cplx Rf)) 0 = 0 := by
      intro j hj1 hjp
      rw [← wirt_unitMidx_left, ← wirt_single_bar_eq,
        hcplx_Rf, wirt_sub (unitMidx j) (unitMidx j) hsm_f (hsm_re.add hsm_quad),
        wirt_add (unitMidx j) (unitMidx j) hsm_re hsm_quad,
        wirt_sum_on (unitMidx j) (unitMidx j) Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ 0)]
      have hfb : wirt (unitMidx j) (unitMidx j) (cplx f) 0 = 1 := by
        rw [wirt_single_bar_eq, wirt_unitMidx_left]
        exact (hf_P2 j hj1 hjp).1
      have hre_b : wirt (unitMidx j) (unitMidx j) (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re)) 0 = 0 := by
        rw [tr_cplx_two_re, wirt_add _ _
          (SmoothNear.of_contDiff (tr_contDiff_coord ⟨0, S.n_pos⟩) 0)
          (SmoothNear.of_contDiff (tr_contDiff_conj_coord ⟨0, S.n_pos⟩) 0),
          tr_wirt_conj_coord, tr_wirt_coord]
        simp [tr_unitMidx_ne_zero j]
      have hquad_b : (∑ k : Fin n, wirt (unitMidx j) (unitMidx j)
          (fun z => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w => ‖w k‖ ^ 2) z else 0) 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · have hj_cond : 1 ≤ j.val ∧ j.val ≤ st.pPlus := ⟨hj1, hjp⟩
          simp only [hj_cond, and_self, ↓reduceIte]
          rw [tr_wirt_normSq, tr_wirt_conj_coord, tr_wirt_coord]
          simp [tr_unitMidx_ne_zero j, tr_unitMidx_eq_single_iff]
        · intro k _ hkj
          split_ifs
          · rw [tr_wirt_normSq, tr_wirt_conj_coord, tr_wirt_coord]
            have hne : unitMidx j ≠ Pi.single k 1 := fun h => hkj (by
              have := congrFun h k
              simp [unitMidx, hkj.symm] at this)
            simp [hne]
          · rw [tr_wirt_const]; simp
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      rw [hfb, hre_b, hquad_b, zero_add, sub_self]
    have hRfc : ∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ st.pPlus →
        midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx Rf)) 0 = 0 := by
      intro j α hj1 hjp hle hzero
      rw [wirt_dzbar_on j α 0 hRf_cd.cplx (isOpen_polydiscR R) (by simp) h0R, zero_add]
      change wirt α (unitMidx j) (cplx Rf) 0 = 0
      by_cases hα0 : α = 0
      · subst hα0
        have hc_eq : (fun y : Cn n => conj (cplx Rf y)) = cplx Rf := by funext y; simp [cplx]
        have hwc := wirt_conj (0 : Fin n → ℕ) (unitMidx j)
          (SmoothNear.of_contDiffOn hRf_cd.cplx (isOpen_polydiscR R) h0R)
        rw [hc_eq] at hwc
        rw [hwc, wirt_unitMidx_left, hdz_Rf j, map_zero]
      · have hα1 : 1 ≤ midxAbs α := by
          by_contra hlt
          have h0 : midxAbs α = 0 := by omega
          apply hα0
          funext i
          have hi : α i ≤ midxAbs α :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          change α i = 0; omega
        rw [hcplx_Rf, wirt_sub α (unitMidx j) hsm_f (hsm_re.add hsm_quad),
          wirt_add α (unitMidx j) hsm_re hsm_quad,
          wirt_sum_on α (unitMidx j) Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ 0)]
        have hfc : wirt α (unitMidx j) (cplx f) 0 = 0 :=
          (satisfiesLJ_iff_unitMidx S.T j f).mp (hf_P2 j hj1 hjp).2 α hα1 hle hzero
        have hre_c : wirt α (unitMidx j) (cplx (fun z : Cn n => 2 * (z ⟨0, S.n_pos⟩).re)) 0 = 0 := by
          rw [tr_cplx_two_re, wirt_add _ _
            (SmoothNear.of_contDiff (tr_contDiff_coord ⟨0, S.n_pos⟩) 0)
            (SmoothNear.of_contDiff (tr_contDiff_conj_coord ⟨0, S.n_pos⟩) 0),
            tr_wirt_conj_coord, tr_wirt_coord, tr_wirt_coord]
          have hne := tr_unitMidx_ne_zero j
          simp [hne, hα0]
        have hquad_c : (∑ k : Fin n, wirt α (unitMidx j)
            (fun z => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun w => ‖w k‖ ^ 2) z else 0) 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs
          · rw [tr_wirt_normSq]
            by_cases hkj : k = j
            · subst hkj
              have hne_k : α ≠ Pi.single k 1 := fun h => by
                have hk0 := hzero k le_rfl
                have hk1 := congrFun h k
                simp [hk0] at hk1
              rw [tr_wirt_coord]
              simp [hne_k]
            · rw [tr_wirt_conj_coord, tr_wirt_coord α 0 k 0, tr_wirt_coord (unitMidx j) 0 k 0]
              simp [tr_unitMidx_ne_zero j, tr_unitMidx_eq_single_iff, Ne.symm hkj]
          · rw [tr_wirt_const]; simp [hα0]
        rw [hfc, hre_c, hquad_c, add_zero, sub_zero]
    exact ⟨hRf_cd, hRf0, hRf_df0, fun z _ => by simp [Rf], hRfa, hRfb, hRfc⟩
  -- Step 6 ((v) for r̂_1, smooth + jet normal form of R₁_hat).
  let R₁_hat : Cn n → ℝ := fun z =>
    st.rHat ⟨0, S.n_pos⟩ z - (2 * (z ⟨0, S.n_pos⟩).re +
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0)
  have step6 :
      ContDiffOn ℝ ∞ (st.rHat ⟨0, S.n_pos⟩) (polydiscR n R) ∧
      ContDiffOn ℝ ∞ R₁_hat (polydiscR n R) ∧
      R₁_hat 0 = 0 ∧
      fderiv ℝ R₁_hat 0 = 0 ∧
      (∀ z ∈ polydiscR n R,
        st.rHat ⟨0, S.n_pos⟩ z =
          2 * (z ⟨0, S.n_pos⟩).re +
            (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ st.pPlus then ‖z k‖ ^ 2 else 0) +
            R₁_hat z) ∧
      (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
        wirt α 0 (cplx R₁_hat) 0 = 0) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
        dz j (dzbar j (cplx R₁_hat)) 0 = 0) ∧
      (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ st.pPlus →
        midxAbs α ≤ S.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
        wirt α 0 (dzbar j (cplx R₁_hat)) 0 = 0) := by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one st.hR.1
    have h0R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
    have hΔ_cd : ContDiffOn ℝ ∞ st.DeltaKappa (polydiscR n R) :=
      (st.isPolyAutomorphism_DeltaKappa.differentiable.differentiableOn.contDiffOn_real
        isOpen_univ le_rfl).mono (Set.subset_univ _)
    have hrHat0_cd : ContDiffOn ℝ ∞ (st.rHat ⟨0, S.n_pos⟩) (polydiscR n R) := by
      change ContDiffOn ℝ ∞ (fun z => Real.rpow st.κ (-(1 / st.tildeWeight ⟨0, S.n_pos⟩)) *
        st.rTilde ⟨0, S.n_pos⟩ (st.DeltaKappa z)) (polydiscR n R)
      exact contDiffOn_const.mul ((hsFull_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).2.comp hΔ_cd hΔ_maps)
    have hrT_jets : SatisfiesP1 S.T (st.rTilde ⟨0, S.n_pos⟩) ∧
        ∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
          SatisfiesP2At S.T j (st.rTilde ⟨0, S.n_pos⟩) := by
      rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
      · exact step4 hl2
      · exact step3 hlgt2
    have hrHat0_P1 : SatisfiesP1 S.T (st.rHat ⟨0, S.n_pos⟩) := by
      rw [satisfiesP1_iff (hn := S.n_pos)]
      have hT_p1 := (satisfiesP1_iff (hn := S.n_pos) S.T (st.rTilde ⟨0, S.n_pos⟩)).mp hrT_jets.1
      refine ⟨?_, ?_, ?_⟩
      · simp [thm73Setting.rHat, hT_p1.1]
      · rw [← wirt_unitMidx_left, step2.1 ⟨0, S.n_pos⟩ (unitMidx ⟨0, S.n_pos⟩) 0 (Or.inl rfl) 0 h0R,
          st.DeltaKappa_zero, wirt_unitMidx_left, hT_p1.2.1, mul_one]
        have hexp : -(1 / st.tildeWeight ⟨0, S.n_pos⟩) +
            ∑ j : Fin n, ((unitMidx ⟨0, S.n_pos⟩ j + (0 : Fin n → ℕ) j : ℕ) : ℝ) *
              (1 / st.tildeWeight j) = 0 := by
          have hsum : (∑ j : Fin n, ((unitMidx ⟨0, S.n_pos⟩ j + (0 : Fin n → ℕ) j : ℕ) : ℝ) *
                (1 / st.tildeWeight j)) = 1 / st.tildeWeight ⟨0, S.n_pos⟩ := by
            rw [Finset.sum_eq_single ⟨0, S.n_pos⟩]
            · simp [unitMidx]
            · intro j _ hj0; simp [unitMidx, hj0]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum]; ring
        rw [hexp]; simp
      · intro α hα1 hαT hα0
        rw [step2.1 ⟨0, S.n_pos⟩ α 0 (Or.inl rfl) 0 h0R, st.DeltaKappa_zero,
          hT_p1.2.2 α hα1 hαT hα0, mul_zero]
    have hrHat0_P2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ st.pPlus →
        SatisfiesP2At S.T j (st.rHat ⟨0, S.n_pos⟩) := by
      intro j hj1 hjp
      have hT_p2 := hrT_jets.2 j hj1 hjp
      have htw2 : st.tildeWeight j = 2 := tildeWeight_eq_two_of_le_pPlus st hj1 hjp
      refine ⟨?_, ?_⟩
      · rw [← wirt_unitMidx_left, ← wirt_single_bar_eq,
          step2.1 ⟨0, S.n_pos⟩ (unitMidx j) (unitMidx j) (Or.inl rfl) 0 h0R,
          st.DeltaKappa_zero, wirt_single_bar_eq, wirt_unitMidx_left, hT_p2.1, mul_one]
        have hexp : -(1 / st.tildeWeight ⟨0, S.n_pos⟩) +
            ∑ l : Fin n, ((unitMidx j l + unitMidx j l : ℕ) : ℝ) * (1 / st.tildeWeight l) = 0 := by
          rw [st.tildeWeight_zero, div_one]
          have hsum : (∑ l : Fin n, ((unitMidx j l + unitMidx j l : ℕ) : ℝ) * (1 / st.tildeWeight l)) =
              2 * (1 / st.tildeWeight j) := by
            rw [Finset.sum_eq_single j]
            · simp [unitMidx]
            · intro l _ hlj; simp [unitMidx, hlj]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
          rw [hsum, htw2]
          ring
        rw [hexp]; simp
      · have hT_lj := (satisfiesLJ_iff_unitMidx S.T j (st.rTilde ⟨0, S.n_pos⟩)).mp hT_p2.2
        rw [satisfiesLJ_iff_unitMidx]
        intro α hα1 hαT hα0
        rw [step2.1 ⟨0, S.n_pos⟩ α (unitMidx j) (Or.inl rfl) 0 h0R, st.DeltaKappa_zero,
          hT_lj α hα1 hαT hα0, mul_zero]
    exact ⟨hrHat0_cd, step5 (st.rHat ⟨0, S.n_pos⟩) hrHat0_cd hrHat0_P1 hrHat0_P2⟩
  -- Step 7 (Derivative bounds in (v), (vi) on P_R).
  let Rk_hat : Fin n → Cn n → ℝ := fun k z => st.rHat k z - 2 * (z k).re
  have htrKappa_le : trKappaMin T ρ₃_min ≤ st.κ := by
    have hρ_le : min (1 / 4 : ℝ) ρ₃_min / 2 ≤ st.ρ₃ / 2 := by
      have h1 : min (1 / 4 : ℝ) ρ₃_min ≤ st.ρ₃ := (min_le_right _ _).trans hρ₃_st
      linarith
    have hnonneg : 0 ≤ min (1 / 4 : ℝ) ρ₃_min / 2 :=
      (half_pos (lt_min (by norm_num) hρ₃)).le
    simpa [trKappaMin, thm73Setting.κ, hT] using pow_le_pow_left₀ hnonneg hρ_le S.T
  have hκ_inv_le : st.κ⁻¹ ≤ (trKappaMin T ρ₃_min)⁻¹ :=
    inv_anti₀ (trKappaMin_pos T hρ₃) htrKappa_le
  have hLSharp_coeff_bd : ∀ (j k : Fin n) (μ ν : Fin n → ℕ) {w : Cn n},
      1 ≤ j.val → j.val < v + 1 → w ∈ st.U_θ →
      ‖wirt μ ν ((st.LSharp j).coeff k) w‖ ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) := by
    intro j k μ ν w hj1 hjv hwU
    have hself : ∀ m : ℕ, max (K'_max m) (max 1 (K''_max m)) ≤ trMaxK K'_max K''_max m := fun m =>
      Finset.le_sup' (fun i => max (K'_max i) (max 1 (K''_max i))) (Finset.mem_Iic.mpr le_rfl)
    by_cases hjlt : j.val < v
    · have heq : st.LSharp j = st.LPrime j := by simp [thm73Setting.LSharp, sharpFieldOf, hjlt.ne]
      rw [heq]
      exact (st.hS1_b j k hj1 hjlt μ ν w (st.hU_θ_sub hwU)).trans
        ((hK' _).trans ((le_max_left _ _).trans (hself _)))
    · have hj_eq : j.val = v := by omega
      have heq : st.LSharp j = st.Lθ := by simp [thm73Setting.LSharp, sharpFieldOf, hj_eq]
      rw [heq]
      exact (st.hLθ_bound k μ ν w hwU).trans
        ((hK'' _).trans (((le_max_right (1 : ℝ) _).trans (le_max_right _ _)).trans (hself _)))
  have hw_θ_len_le_T : st.w_θ.length ≤ T := by
    have hΛ_getD : ∀ μ : Fin n, st.pPlus + 1 ≤ μ.val → μ.val ≤ v →
        st.Λ_ext.getD μ.val 0 = st.tildeWeight μ := by
      intro μ _ hμv
      have hlen : sys.Λ.length = v := sys.cl_i_len
      simp only [thm73Setting.Λ_ext]
      by_cases hlt : μ.val < v
      · have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen]; omega
        rw [List.getD_eq_getElem _ _ hlt', List.getElem_append_left (by omega),
          st.tildeWeight_of_lt hlt]
      · have heq : μ.val = v := by omega
        have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen, heq]
        rw [List.getD_eq_getElem _ _ hlt']
        simp only [heq, ← hlen, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        exact (st.tildeWeight_of_ge (by omega)).symm
    have hlen_nat : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then st.w_θ.countIdx μ else 0) =
        st.w_θ.length :=
      tr_list_length_eq_sum_countIdx st.w_θ (fun μ => p + 1 ≤ μ.val ∧ μ.val ≤ v) st.hw_θ_range.2
    have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
    have hle_sum : (st.w_θ.length : ℝ) / (S.T : ℝ) ≤ 1 := by
      calc (st.w_θ.length : ℝ) / (S.T : ℝ)
          = (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (st.w_θ.countIdx μ : ℝ) / (S.T : ℝ) else 0) := by
            rw [← hlen_nat]
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun μ _ => ?_
            split_ifs <;> simp
        _ ≤ ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ.val ≤ v then
              (st.w_θ.countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            split_ifs with hμ
            · have hget : st.Λ_ext.getD μ.val 0 = st.tildeWeight μ := by
                have hlen : sys.Λ.length = v := sys.cl_i_len
                simp only [thm73Setting.Λ_ext]
                by_cases hlt : μ.val < v
                · have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen]; omega
                  rw [List.getD_eq_getElem _ _ hlt', List.getElem_append_left (by omega),
                    st.tildeWeight_of_lt hlt]
                · have heq : μ.val = v := by omega
                  have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen, heq]
                  rw [List.getD_eq_getElem _ _ hlt']
                  simp only [heq, ← hlen, List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_singleton]
                  exact (st.tildeWeight_of_ge (by omega)).symm
              rw [hget]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                (st.tildeWeight_pos μ) (st.tildeWeight_le_T μ)
            · exact le_rfl
        _ = 1 := st.hw_θ_wt.2
    have hle_T_real : (st.w_θ.length : ℝ) ≤ (S.T : ℝ) := (div_le_one hT_pos).mp hle_sum
    have hle_ST : st.w_θ.length ≤ S.T := by exact_mod_cast hle_T_real
    exact hT ▸ hle_ST
  have hsFull_bd : ∀ (i : Fin n) (α β : Fin n → ℕ),
      (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
      ∀ w ∈ st.U_θ,
        ‖wirt α β (cplx (st.sFull i)) w‖ ≤
          trSFullBound n T K'_max K''_max (midxAbs α + midxAbs β) := by
    intro i α β hi w hwU
    by_cases hiv : i.val < v
    · have hi' : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < v) := by
        rcases hi with h0 | ⟨hp1, _⟩
        · exact Or.inl h0
        · have : p ≤ st.pPlus := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · rw [st.pPlus_eq_of_l2 hl2]; omega
            · rw [st.pPlus_eq_of_lgt2 hlgt2]
          exact Or.inr ⟨by omega, hiv⟩
      have heq : st.sFull i = st.s i := by simp [thm73Setting.sFull, hiv.ne]
      rw [heq]
      have hself : max (K'_max (midxAbs α + midxAbs β)) (max 1 (K''_max (midxAbs α + midxAbs β))) ≤
          trMaxK K'_max K''_max (midxAbs α + midxAbs β) :=
        Finset.le_sup' (fun j => max (K'_max j) (max 1 (K''_max j))) (Finset.mem_Iic.mpr le_rfl)
      exact (st.hS1_s i hi' α β w (st.hU_θ_sub hwU)).trans
        ((hK' _).trans (((le_max_left _ _).trans hself).trans (le_max_left _ _)))
    · have hi_eq : i.val = v := by
        rcases hi with h0 | ⟨_, hlt⟩
        · exact False.elim (hiv (by rw [h0]; exact st.one_le_v))
        · omega
      have heq : st.sFull i = st.sNext := by simp [thm73Setting.sFull, hi_eq]
      rw [heq]
      let Ls := C84.Word.realize st.LSharp st.w_θ.tail
      have hLs_sm : ∀ L ∈ Ls, L.SmoothOn st.U_θ := by
        intro L hL
        simp only [Ls, C84.Word.realize, List.mem_map] at hL
        obtain ⟨x, hx_mem, rfl⟩ := hL
        have hx_w : x ∈ st.w_θ := List.mem_of_mem_tail hx_mem
        have hx_rng := st.hw_θ_range.2 x hx_w
        have hx1 : 1 ≤ x.1.val := Nat.le_trans (by omega : 1 ≤ p + 1) hx_rng.1
        have hxv : x.1.val < v + 1 := Nat.lt_succ_of_le hx_rng.2
        have hsm := (step1.2.2.2.2.1 x.1 hx1 hxv).1
        split_ifs
        · exact ⟨contDiffOn_const, hsm⟩
        · exact ⟨hsm, contDiffOn_const⟩
      have hLs_bd : ∀ L ∈ Ls, ∀ (k : Fin n) (μ ν : Fin n → ℕ), ∀ y ∈ st.U_θ,
          ‖wirt μ ν (L.coeff k) y‖ ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) ∧
          ‖wirt μ ν (L.bar.coeff k) y‖ ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) := by
        intro L hL k μ ν y hy
        simp only [Ls, C84.Word.realize, List.mem_map] at hL
        obtain ⟨x, hx_mem, rfl⟩ := hL
        have hx_w : x ∈ st.w_θ := List.mem_of_mem_tail hx_mem
        have hx_rng := st.hw_θ_range.2 x hx_w
        have hx1 : 1 ≤ x.1.val := Nat.le_trans (by omega : 1 ≤ p + 1) hx_rng.1
        have hxv : x.1.val < v + 1 := Nat.lt_succ_of_le hx_rng.2
        have h0_le : 0 ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) :=
          (zero_le_one.trans (one_le_trMaxK K'_max K''_max _))
        split_ifs
        · refine ⟨?_, ?_⟩
          · change ‖wirt μ ν (0 : Cn n → ℂ) y‖ ≤ _
            rw [tr_wirt_zero_fn, norm_zero]
            exact h0_le
          · exact hLSharp_coeff_bd x.1 k μ ν hx1 hxv hy
        · refine ⟨?_, ?_⟩
          · exact hLSharp_coeff_bd x.1 k μ ν hx1 hxv hy
          · change ‖wirt μ ν (0 : Cn n → ℂ) y‖ ≤ _
            rw [tr_wirt_zero_fn, norm_zero]
            exact h0_le
      have hs0_sm : ContDiffOn ℝ ∞ (cplx (st.s ⟨0, S.n_pos⟩)) st.U_θ :=
        ((hs_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).mono st.hU_θ_sub).cplx
      have hs0_bd : ∀ μ ν : Fin n → ℕ, ∀ y ∈ st.U_θ,
          ‖wirt μ ν (cplx (st.s ⟨0, S.n_pos⟩)) y‖ ≤
            trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) :=
        fun μ ν y hy =>
          (st.hS1_s ⟨0, S.n_pos⟩ (Or.inl rfl) μ ν y (st.hU_θ_sub hy)).trans
            ((hK' _).trans ((le_max_left _ _).trans
              (Finset.le_sup' (fun j => max (K'_max j) (max 1 (K''_max j))) (Finset.mem_Iic.mpr le_rfl))))
      have hev_sm := evalListDdbar_contDiffOn_open st.hU_θ_open hs0_sm hLs_sm
      have hB0 : ∀ m, 0 ≤ trMaxK K'_max K''_max m :=
        fun m => zero_le_one.trans (one_le_trMaxK K'_max K''_max m)
      have hB_mono : Monotone (trMaxK K'_max K''_max) := trMaxK_mono K'_max K''_max
      have hb1 := tr_norm_wirt_evalListDdbar_le st.hU_θ_open hs0_sm hLs_sm hB0 hB_mono
        hs0_bd hLs_bd α β hwU
      have hb2 := tr_norm_wirt_evalListDdbar_le st.hU_θ_open hs0_sm hLs_sm hB0 hB_mono
        hs0_bd hLs_bd β α hwU
      have hmax := tr_norm_wirt_realPartChoice_le st.hU_θ_open st.useIm_θ hev_sm α β hwU
      have hle_ev : max ‖wirt α β (C84.evalListDdbar (cplx (st.s ⟨0, S.n_pos⟩)) Ls) w‖
            ‖wirt β α (C84.evalListDdbar (cplx (st.s ⟨0, S.n_pos⟩)) Ls) w‖ ≤
          trEvalListBound n (trMaxK K'_max K''_max) Ls.length (midxAbs α + midxAbs β) :=
        max_le hb1 (by rwa [Nat.add_comm (midxAbs β) (midxAbs α)] at hb2)
      have hlen_le : Ls.length ≤ T := by
        dsimp [Ls]
        rw [C84.Word.realize, List.length_map, List.length_tail]
        exact (Nat.sub_le _ _).trans hw_θ_len_le_T
      have hmem : Ls.length ∈ Finset.Iic T := Finset.mem_Iic.mpr hlen_le
      have hsup : trEvalListBound n (trMaxK K'_max K''_max) Ls.length (midxAbs α + midxAbs β) ≤
          trSFullBound n T K'_max K''_max (midxAbs α + midxAbs β) :=
        (Finset.le_sup' (fun len => trEvalListBound n (trMaxK K'_max K''_max) len _) hmem).trans
          (le_max_right _ _)
      exact (hmax.trans hle_ev).trans hsup
  have hG_lin_deg : ∀ (ν : Fin n → ℕ) (r : Fin n), S.T < midxAbs ν →
      wirt ν 0 (fun y => st.G y r) = 0 := by
    intro ν r hν
    have h2 : 2 ≤ midxAbs ν := by have := S.two_le_T; omega
    have hne0 : ν ≠ 0 := fun h => by simp [h, midxAbs] at h2
    have hne1 : ∀ m : Fin n, ν ≠ Pi.single m 1 := fun m h => by
      have hm : midxAbs ν = 1 := by simp [h, midxAbs]
      omega
    have hχ_deg : ∀ m : Fin n, wirt ν 0 (fun y => st.χ y m) = 0 := by
      intro m
      by_cases hm : m = st.vIdx
      · subst hm
        have heq : (fun y : Cn n => st.χ y st.vIdx) =
            (fun y => st.chiDiag * y st.vIdx) + st.chiShear := by
          funext y; simp [thm73Setting.χ, coordShear]
        have hsm1 : ContDiff ℝ ∞ (fun y : Cn n => st.chiDiag * y st.vIdx) :=
          contDiff_const.mul (tr_contDiff_coord st.vIdx)
        have hsm2 : ContDiff ℝ ∞ st.chiShear := st.hchiShear_poly.contDiff
        funext w
        rw [heq, wirt_add ν 0 (SmoothNear.of_contDiff hsm1 w) (SmoothNear.of_contDiff hsm2 w)]
        have hcm := congrFun (wirt_const_mul ν 0 st.chiDiag (fun y : Cn n => y st.vIdx)) w
        dsimp only at hcm
        rw [Pi.zero_apply, hcm, tr_wirt_coord, st.hchiShear_deg ν hν, Pi.zero_apply]
        simp [hne0, hne1 st.vIdx]
      · have heq : (fun y : Cn n => st.χ y m) = fun y => y m := by
          funext y; simp [thm73Setting.χ, coordShear, hm]
        funext w; rw [heq, tr_wirt_coord]; simp [hne0, hne1 m]
    by_cases hr : st.vIdx ≤ r
    · have heq : (fun y : Cn n => st.G y r) =
          fun y => ∑ m : {i : Fin n // st.vIdx ≤ i}, st.A ⟨r, hr⟩ m * st.χ y m.1 := by
        funext y; simp only [thm73Setting.G, thm73Setting.Γ, tailLinear, Function.comp_apply,
          Cn.mk_apply, hr, dite_true]
        rfl
      have hterm_sm : ∀ m ∈ (Finset.univ : Finset {i : Fin n // st.vIdx ≤ i}),
          ContDiffOn ℝ ∞ (fun y : Cn n => st.A ⟨r, hr⟩ m * st.χ y m.1) Set.univ := fun m _ =>
        (contDiff_const.mul (((EuclideanSpace.proj m.1 : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
          st.admissible_χ.1.isPolyAutomorphism.contDiff)).contDiffOn
      funext w
      rw [heq, wirt_sum_on ν 0 Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ w)]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hcm := congrFun (wirt_const_mul ν 0 (st.A ⟨r, hr⟩ m) (fun y => st.χ y m.1)) w
      dsimp only at hcm
      rw [hcm, congrFun (hχ_deg m.1) w, Pi.zero_apply, mul_zero]
    · have heq : (fun y : Cn n => st.G y r) = fun y => st.χ y r := by
        funext y; simp [thm73Setting.G, thm73Setting.Γ, tailLinear, hr]
      rw [heq]; exact hχ_deg r
  have hrHat_bd : ∀ (i : Fin n) (α β : Fin n → ℕ),
      (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
      ∀ z ∈ polydiscR n R,
        ‖wirt α β (cplx (st.rHat i)) z‖ ≤
          trRHatBound n T K'_max K''_max C_G_max ρ₃_min (midxAbs α + midxAbs β) := by
    intro i α β hi z hz
    have hu : st.DeltaKappa z ∈ st.G ⁻¹' st.U_θ := hΔ_maps hz
    have hz2 : z ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono st.hR.2 fun j => (hz j).le
    have hu_ρ3 : st.DeltaKappa z ∈ closedPolydiscR n st.ρ₃ :=
      st.DeltaKappa_mapsTo_closedPolydiscR_two.1 hz2
    have hu2 : st.DeltaKappa z ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono (by linarith [st.ρ₃_le_quarter]) hu_ρ3
    let N := midxAbs α + midxAbs β
    have hG_bd : ∀ (μ : Fin n → ℕ) (r : Fin n), 1 ≤ midxAbs μ → midxAbs μ ≤ N →
        ‖wirt μ 0 (fun y => st.G y r) (st.DeltaKappa z)‖ ≤ C_G_max := by
      intro μ r _ _
      by_cases hμT : midxAbs μ ≤ S.T
      · have hc := norm_wirt_le_CTnorm_closedPolydiscR st.admissible_G.differentiable (i := r) hμT hu2
        have hdiv : st.C_Gchi / (n : ℝ) ≤ st.C_Gchi :=
          div_le_self st.C_Gchi_pos.le (by exact_mod_cast S.one_le_n)
        exact hc.trans (st.hG_CTnorm.trans (hdiv.trans hCG_st))
      · have hgt : S.T < midxAbs μ := Nat.lt_of_not_le hμT
        rw [congrFun (hG_lin_deg μ r hgt) (st.DeltaKappa z), Pi.zero_apply, norm_zero]
        exact hCG.le
    have hrT_eq : cplx (st.rTilde i) = cplx (st.sFull i) ∘ st.G := by
      funext y; simp [cplx, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.G]
    have hf_bd : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ N →
        (α + β ≠ 0 → 1 ≤ midxAbs α' + midxAbs β') →
        ‖wirt α' β' (cplx (st.sFull i)) (st.G (st.DeltaKappa z))‖ ≤
          trSFullBound n T K'_max K''_max N := by
      intro α' β' hord _
      exact (hsFull_bd i α' β' hi (st.G (st.DeltaKappa z)) hu).trans
        (trSFullBound_mono n T K'_max K''_max hord)
    have hrT_bd : ‖wirt α β (cplx (st.rTilde i)) (st.DeltaKappa z)‖ ≤
        (Catlin.Cited.faaDiBrunoBound n N : ℝ) ^ 2 *
          trSFullBound n T K'_max K''_max N * (max C_G_max 1) ^ N := by
      rw [hrT_eq]
      exact Catlin.Cited.faaDiBruno_uniform_norm_le step1.1 st.hU_θ_open
        st.admissible_G.differentiable.differentiableOn (fun _ hy => hy)
        ((step1.2.2.2.1 i hi).1.cplx.of_le (by simp)) le_rfl hu
        (zero_le_one.trans (one_le_trSFullBound n T K'_max K''_max N)) hf_bd hG_bd
    have hexp_ge : -1 ≤ -(1 / st.tildeWeight i) +
        ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j) := by
      have h1 : 1 / st.tildeWeight i ≤ 1 :=
        div_le_one_of_le₀ (st.one_le_tildeWeight i) (st.tildeWeight_pos i).le
      have h2 : 0 ≤ ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (st.tildeWeight_pos j).le)
      linarith
    have hrpow_le : Real.rpow st.κ (-(1 / st.tildeWeight i) +
          ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) ≤
        (trKappaMin T ρ₃_min)⁻¹ := by
      calc Real.rpow st.κ (-(1 / st.tildeWeight i) +
            ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j))
          ≤ Real.rpow st.κ (-1) :=
            Real.rpow_le_rpow_of_exponent_ge st.κ_pos st.κ_lt_one.le hexp_ge
        _ = st.κ⁻¹ := Real.rpow_neg_one st.κ
        _ ≤ (trKappaMin T ρ₃_min)⁻¹ := hκ_inv_le
    rw [step2.1 i α β hi z hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [tr_rpow_eq_pow]
    rw [abs_of_pos (Real.rpow_pos_of_pos st.κ_pos _)]
    simp_rw [← tr_rpow_eq_pow]
    exact mul_le_mul hrpow_le hrT_bd (norm_nonneg _) (inv_nonneg.mpr (trKappaMin_pos T hρ₃).le)
  have step7 :
      (∀ (i : Fin n) (α β : Fin n → ℕ),
        (i.val = 0 ∨ (st.pPlus + 1 ≤ i.val ∧ i.val < v + 1)) →
        ∀ z ∈ polydiscR n R,
          ‖wirt α β (cplx (st.rHat i)) z‖ ≤
            trRHatBound n T K'_max K''_max C_G_max ρ₃_min (midxAbs α + midxAbs β)) ∧
      (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
        ‖wirt α β (cplx R₁_hat) z‖ ≤ C_tr (midxAbs α + midxAbs β)) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β (cplx (Rk_hat k)) z‖ ≤ C_tr (midxAbs α + midxAbs β)) := by
    refine ⟨hrHat_bd, fun α β z hz => ?_, fun k hk1 hkv α β z hz => ?_⟩
    · have hc : cplx R₁_hat = cplx (st.rHat ⟨0, S.n_pos⟩) -
          (cplx (fun w : Cn n => 2 * (w ⟨0, S.n_pos⟩).re) +
            fun w : Cn n => ∑ k : Fin n,
              if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y : Cn n => ‖y k‖ ^ 2) w else 0) := by
        funext w
        simp only [R₁_hat, cplx_apply, Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub,
          Complex.ofReal_add, Complex.ofReal_sum]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      have hsm1 : SmoothNear (cplx (st.rHat ⟨0, S.n_pos⟩)) z :=
        SmoothNear.of_contDiffOn step6.1.cplx (isOpen_polydiscR R) hz
      have hsm_re : SmoothNear (cplx (fun w : Cn n => 2 * (w ⟨0, S.n_pos⟩).re)) z :=
        SmoothNear.of_contDiff
          (tr_contDiff_cplx (contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord ⟨0, S.n_pos⟩)))) z
      have hterm_sm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          ContDiffOn ℝ ∞ (fun w : Cn n =>
            if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y : Cn n => ‖y k‖ ^ 2) w else 0)
            Set.univ := fun k _ => by
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ st.pPlus
        · simp only [hk, and_self, ↓reduceIte]
          exact (tr_contDiff_cplx ((tr_contDiff_coord k).norm_sq ℝ)).contDiffOn
        · simp only [hk, ↓reduceIte]; exact contDiffOn_const
      have hsm_quad : SmoothNear (fun w : Cn n => ∑ k : Fin n,
          if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y : Cn n => ‖y k‖ ^ 2) w else 0) z :=
        SmoothNear.of_contDiffOn (ContDiffOn.sum hterm_sm) isOpen_univ (Set.mem_univ z)
      rw [hc, wirt_sub α β hsm1 (hsm_re.add hsm_quad), wirt_add α β hsm_re hsm_quad,
        wirt_sum_on α β Finset.univ hterm_sm isOpen_univ (by simp) (Set.mem_univ z)]
      have hbd1 := hrHat_bd ⟨0, S.n_pos⟩ α β (Or.inl rfl) z hz
      have hbd_re := tr_two_re_wirt_le_four α β ⟨0, S.n_pos⟩ hz st.hR.2
      have hbd_quad : ‖∑ k : Fin n, wirt α β
          (fun w => if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y => ‖y k‖ ^ 2) w else 0) z‖ ≤
          4 * (n : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k : Fin n, ‖wirt α β (fun w =>
              if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y => ‖y k‖ ^ 2) w else 0) z‖
            ≤ ∑ _k : Fin n, (4 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact tr_normSq_wirt_le_four α β k hz st.hR.2
              · rw [tr_wirt_const]
                split_ifs <;> norm_num
          _ = 4 * (n : ℝ) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have htri : ‖wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) z -
            (wirt α β (cplx (fun w => 2 * (w ⟨0, S.n_pos⟩).re)) z +
              ∑ k : Fin n, wirt α β (fun w =>
                if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y => ‖y k‖ ^ 2) w else 0) z)‖ ≤
          trRHatBound n T K'_max K''_max C_G_max ρ₃_min (midxAbs α + midxAbs β) + 4 + 4 * (n : ℝ) := by
        have h1 := norm_sub_le (wirt α β (cplx (st.rHat ⟨0, S.n_pos⟩)) z)
          (wirt α β (cplx (fun w => 2 * (w ⟨0, S.n_pos⟩).re)) z +
            ∑ k : Fin n, wirt α β (fun w =>
              if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y => ‖y k‖ ^ 2) w else 0) z)
        have h2 := norm_add_le (wirt α β (cplx (fun w => 2 * (w ⟨0, S.n_pos⟩).re)) z)
          (∑ k : Fin n, wirt α β (fun w =>
            if 1 ≤ k.val ∧ k.val ≤ st.pPlus then cplx (fun y => ‖y k‖ ^ 2) w else 0) z)
        linarith
      exact htri.trans (le_max_left _ _)
    · have hΔ_cd : ContDiffOn ℝ ∞ st.DeltaKappa (polydiscR n R) :=
        (st.isPolyAutomorphism_DeltaKappa.differentiable.differentiableOn.contDiffOn_real
          isOpen_univ le_rfl).mono (Set.subset_univ _)
      have hrHat_k_cd : ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R) := by
        change ContDiffOn ℝ ∞ (fun w => Real.rpow st.κ (-(1 / st.tildeWeight k)) *
          st.rTilde k (st.DeltaKappa w)) (polydiscR n R)
        exact contDiffOn_const.mul ((step1.2.2.2.1 k (Or.inr ⟨hk1, hkv⟩)).2.comp hΔ_cd hΔ_maps)
      have hc : cplx (Rk_hat k) = cplx (st.rHat k) - cplx (fun w : Cn n => 2 * (w k).re) := by
        funext w; simp [Rk_hat, cplx]
      have hsm1 : SmoothNear (cplx (st.rHat k)) z :=
        SmoothNear.of_contDiffOn hrHat_k_cd.cplx (isOpen_polydiscR R) hz
      have hsm2 : SmoothNear (cplx (fun w : Cn n => 2 * (w k).re)) z :=
        SmoothNear.of_contDiff
          (tr_contDiff_cplx (contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord k)))) z
      rw [hc, wirt_sub α β hsm1 hsm2]
      have hbd1 := hrHat_bd k α β (Or.inr ⟨hk1, hkv⟩) z hz
      have hbd2 := tr_two_re_wirt_le_four α β k hz st.hR.2
      have hnn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
      calc ‖wirt α β (cplx (st.rHat k)) z - wirt α β (cplx (fun w => 2 * (w k).re)) z‖
          ≤ ‖wirt α β (cplx (st.rHat k)) z‖ + ‖wirt α β (cplx (fun w => 2 * (w k).re)) z‖ :=
            norm_sub_le _ _
        _ ≤ trRHatBound n T K'_max K''_max C_G_max ρ₃_min (midxAbs α + midxAbs β) + 4 + 4 * (n : ℝ) := by
            linarith
        _ ≤ C_tr (midxAbs α + midxAbs β) := le_max_left _ _
  -- Step 8 ((vi) for r̃_i, p + 2 ≤ i ≤ v).
  have step8 :
      ∀ i : Fin n, p + 1 ≤ i.val → i.val < v →
        dz i (cplx (st.rTilde i)) 0 = 1 ∧ SatisfiesPJ S.T i (st.rTilde i) := by
    intro i hp hiv
    have hrT_eq : st.rTilde i = st.s i ∘ st.G := by
      have hne : i.val ≠ v := hiv.ne
      funext z
      simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, hne, thm73Setting.G]
    have hsi_cT : ContDiffAt ℝ (S.T + 1 : ℕ) (st.s i) 0 :=
      ((hs_smooth i (Or.inr ⟨hp, hiv⟩)).contDiffAt
        (isOpen_unitPolydisc.mem_nhds zero_mem_unitPolydisc)).of_le (by simp)
    have hsh := (Catlin.C87.W7b.shear S.T st.admissible_G).1 i hiv (f := st.s i)
    have hS3 := st.hS3 i hp hiv
    rw [hrT_eq]
    exact ⟨(hsh.2.2.2.1 (hsi_cT.of_le (by exact_mod_cast (by omega : 1 ≤ S.T + 1)))).trans hS3.1,
      hsh.1 hsi_cT hS3.2⟩
  -- Step 9 ((vi) for r̃_{v+1}, ℓ > 2).
  have step9 :
      2 < st.ell →
        dz st.vIdx (cplx (st.rTilde st.vIdx)) 0 = 1 ∧ SatisfiesPJ S.T st.vIdx (st.rTilde st.vIdx) := by
    intro hlgt2
    have hn := st.h_lgt2_norm hlgt2
    have hLPrime_eq : st.LPrime = rescaledFieldOf sys.Λ st.lam_next
        ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.L := by
      funext j
      simp [thm73Setting.LPrime, thm73Setting.γ, thm73Setting.δ', thm73Setting.Λ_prime]
    have hLSharp_eq : st.LSharp = sharpFieldOf v (rescaledFieldOf sys.Λ st.lam_next
        ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.L) st.Lθ := by
      funext j
      simp [thm73Setting.LSharp, hLPrime_eq]
    have hrT_eq : st.rTilde st.vIdx =
        auxFnNextOf
          (rescaledFnOf sys.Λ st.lam_next
            ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.rSys ⟨0, S.n_pos⟩)
          (sharpFieldOf v (rescaledFieldOf sys.Λ st.lam_next
            ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.L) st.Lθ)
          st.w_θ st.useIm_θ ∘
          (tailLinear st.vIdx st.A ∘ coordShear st.vIdx st.chiDiag st.chiShear) := by
      funext z
      simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, thm73Setting.sNext,
        thm73Setting.s, thm73Setting.γ, thm73Setting.Γ, thm73Setting.χ, thm73Setting.vIdx,
        thm73Setting.δ', thm73Setting.Λ_prime, hLSharp_eq]
    rw [hrT_eq]
    exact hn
  -- Step 10 ((vi) for r̂_i and Rk_hat).
  have step10 :
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R)) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (Rk_hat k) (polydiscR n R)) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
        st.rHat k z = 2 * (z k).re + Rk_hat k z) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk_hat k)) 0 = 0) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        dz k (cplx (Rk_hat k)) 0 = 0) := by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one st.hR.1
    have h0R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
    have hΔ_cd : ContDiffOn ℝ ∞ st.DeltaKappa (polydiscR n R) :=
      (st.isPolyAutomorphism_DeltaKappa.differentiable.differentiableOn.contDiffOn_real
        isOpen_univ le_rfl).mono (Set.subset_univ _)
    have hrHat_cd : ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.rHat k) (polydiscR n R) := by
      intro k hk1 hkv
      change ContDiffOn ℝ ∞ (fun z => Real.rpow st.κ (-(1 / st.tildeWeight k)) *
        st.rTilde k (st.DeltaKappa z)) (polydiscR n R)
      exact contDiffOn_const.mul ((hsFull_smooth k (Or.inr ⟨hk1, hkv⟩)).2.comp hΔ_cd hΔ_maps)
    have hrHat_jets : ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        dz k (cplx (st.rHat k)) 0 = 1 ∧ SatisfiesPJ S.T k (st.rHat k) := by
      intro k hk1 hkv
      have hrT_jets : dz k (cplx (st.rTilde k)) 0 = 1 ∧ SatisfiesPJ S.T k (st.rTilde k) := by
        by_cases hkv_lt : k.val < v
        · have hp_le : p + 1 ≤ st.pPlus + 1 := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · rw [st.pPlus_eq_of_l2 hl2]; omega
            · rw [st.pPlus_eq_of_lgt2 hlgt2]
          exact step8 k (hp_le.trans hk1) hkv_lt
        · have hk_eq : k = st.vIdx := Fin.ext (by simp [thm73Setting.vIdx]; omega)
          have hlgt2 : 2 < st.ell := by
            rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
            · have hv_eq := (st.h_l2_lam hl2).2
              rw [st.pPlus_eq_of_l2 hl2] at hk1
              omega
            · exact hlgt2
          rw [hk_eq]
          exact step9 hlgt2
      refine ⟨?_, ?_⟩
      · rw [← wirt_unitMidx_left, step2.1 k (unitMidx k) 0 (Or.inr ⟨hk1, hkv⟩) 0 h0R,
          st.DeltaKappa_zero, wirt_unitMidx_left, hrT_jets.1, mul_one]
        have hexp : -(1 / st.tildeWeight k) +
            ∑ j : Fin n, ((unitMidx k j + (0 : Fin n → ℕ) j : ℕ) : ℝ) *
              (1 / st.tildeWeight j) = 0 := by
          have hsum : (∑ j : Fin n, ((unitMidx k j + (0 : Fin n → ℕ) j : ℕ) : ℝ) *
                (1 / st.tildeWeight j)) = 1 / st.tildeWeight k := by
            rw [Finset.sum_eq_single k]
            · simp [unitMidx]
            · intro j _ hjk; simp [unitMidx, hjk]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
          rw [hsum]
          ring
        rw [hexp]; simp
      · intro α hα1 hαT hα0
        rw [step2.1 k α 0 (Or.inr ⟨hk1, hkv⟩) 0 h0R, st.DeltaKappa_zero,
          hrT_jets.2 α hα1 hαT hα0, mul_zero]
    refine ⟨hrHat_cd, fun k hk1 hkv => ?_, fun k hk1 hkv z _ => by simp [Rk_hat],
      fun k hk1 hkv α hα1 hαT hα0 => ?_, fun k hk1 hkv => ?_⟩
    · exact (hrHat_cd k hk1 hkv).sub
        (contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord k))).contDiffOn
    · have hsm1 : SmoothNear (cplx (st.rHat k)) 0 :=
        SmoothNear.of_contDiffOn (hrHat_cd k hk1 hkv).cplx (isOpen_polydiscR R) h0R
      have hsm2 : SmoothNear (cplx (fun z : Cn n => 2 * (z k).re)) 0 :=
        SmoothNear.of_contDiff
          (tr_contDiff_cplx (contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord k)))) 0
      have hc : cplx (Rk_hat k) = cplx (st.rHat k) - cplx (fun z : Cn n => 2 * (z k).re) := by
        funext z; simp [Rk_hat, cplx]
      rw [hc, wirt_sub α 0 hsm1 hsm2, (hrHat_jets k hk1 hkv).2 α hα1 hαT hα0,
        tr_cplx_two_re, wirt_add α 0
          (SmoothNear.of_contDiff (tr_contDiff_coord k) 0)
          (SmoothNear.of_contDiff (tr_contDiff_conj_coord k) 0),
        tr_wirt_conj_coord, tr_wirt_coord, tr_wirt_coord]
      have hα_ne0 : α ≠ 0 := fun h => by simp [h, midxAbs] at hα1
      have hα_ne1 : α ≠ Pi.single k 1 := by
        intro h
        have hk0 := hα0 k le_rfl
        have hk1 := congrFun h k
        simp [hk0] at hk1
      simp [hα_ne0, hα_ne1]
    · have hsm1 : SmoothNear (cplx (st.rHat k)) 0 :=
        SmoothNear.of_contDiffOn (hrHat_cd k hk1 hkv).cplx (isOpen_polydiscR R) h0R
      have hsm2 : SmoothNear (cplx (fun z : Cn n => 2 * (z k).re)) 0 :=
        SmoothNear.of_contDiff
          (tr_contDiff_cplx (contDiff_const.mul (Complex.reCLM.contDiff.comp (tr_contDiff_coord k)))) 0
      have hc : cplx (Rk_hat k) = cplx (st.rHat k) - cplx (fun z : Cn n => 2 * (z k).re) := by
        funext z; simp [Rk_hat, cplx]
      rw [hc, ← wirt_unitMidx_left, wirt_sub (unitMidx k) 0 hsm1 hsm2, wirt_unitMidx_left,
        (hrHat_jets k hk1 hkv).1, tr_cplx_two_re, wirt_add (unitMidx k) 0
          (SmoothNear.of_contDiff (tr_contDiff_coord k) 0)
          (SmoothNear.of_contDiff (tr_contDiff_conj_coord k) 0),
        tr_wirt_conj_coord, tr_wirt_coord, tr_wirt_coord]
      simp [unitMidx]
  -- Step 11 ((vii): smoothness and derivative bounds for L̂_k).
  have step11 :
      (∀ k : Fin n, 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.LHat k) (polydiscR n R)) ∧
      (∀ (k i : Fin n), 1 ≤ k.val → k.val < v + 1 →
        ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R,
          ‖wirt α β ((st.LHat k).coeff i) z‖ ≤ C_tr (midxAbs α + midxAbs β)) := by
    have hLHat_smooth : ∀ k : Fin n, 1 ≤ k.val → k.val < v + 1 →
        ContDiffOn ℝ ∞ (st.LHat k) (polydiscR n R) := by
      intro k hk1 hkv
      have hBi_Δ_full : IsBiholomorphOn st.DeltaKappa Set.univ Set.univ :=
        Catlin.Cited.pullback_of_eq_diagReal_biholomorph st.deltaKappaScale_pos fun _ _ => rfl
      have hBi_Δ : IsBiholomorphOn st.DeltaKappa
          (st.DeltaKappa ⁻¹' (st.G ⁻¹' st.U_θ)) (st.G ⁻¹' st.U_θ) := by
        simpa [Set.univ_inter] using (hBi_Δ_full.restr_target step1.1 (Set.subset_univ _)).2
      have hpb : ContDiffOn ℝ ∞ (VField.pullback st.DeltaKappa (st.LTilde k))
          (st.DeltaKappa ⁻¹' (st.G ⁻¹' st.U_θ)) :=
        VField.pullback_contDiffOn hBi_Δ (step1.2.2.2.2.1 k hk1 hkv).2
      have hmono : ContDiffOn ℝ ∞ (VField.pullback st.DeltaKappa (st.LTilde k)) (polydiscR n R) :=
        hpb.mono fun z hz => hΔ_maps hz
      exact Catlin.Standard.Holomorphic.VField.smul_contDiffOn _ hmono
    refine ⟨hLHat_smooth, fun k i hk1 hkv α β z hz => ?_⟩
    have hGInv_lin : ∀ (ν : Fin n → ℕ) (r : Fin n), S.T < midxAbs ν →
        wirt ν 0 (fun y => st.GInv y r) = 0 := by
      intro ν r hν
      have h2 : 2 ≤ midxAbs ν := by have := S.two_le_T; omega
      have hΓInv_lin : ∀ (ν' : Fin n → ℕ) (r' : Fin n), 2 ≤ midxAbs ν' →
          wirt ν' 0 (fun y => st.ΓInv y r') = 0 :=
        fun ν' r' hν' => funext fun y => tr_wirt_tailLinear_ge_two_zero st.vIdx st.AInv r' hν' y
      have hΓInv_diff : Differentiable ℂ st.ΓInv :=
        (isHolPolyMap_tailLinear st.vIdx st.AInv).differentiable
      by_cases hr : r = st.vIdx
      · subst hr
        have hcomp : (fun y : Cn n => st.GInv y st.vIdx) =
            (fun y => st.chiDiag⁻¹ * st.ΓInv y st.vIdx) -
              (fun y => st.chiDiag⁻¹ * (st.chiShear ∘ st.ΓInv) y) := by
          funext y
          simp only [thm73Setting.GInv, thm73Setting.χInv, coordShearInv, Cn.mk_apply,
            Function.comp_apply, Pi.sub_apply, ↓reduceIte]
          ring
        have hsm1 : ContDiff ℝ ∞ (fun y : Cn n => st.chiDiag⁻¹ * st.ΓInv y st.vIdx) :=
          contDiff_const.mul (((EuclideanSpace.proj st.vIdx : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
            (isHolPolyMap_tailLinear st.vIdx st.AInv).contDiff)
        have hsm2 : ContDiff ℝ ∞ (fun y : Cn n => st.chiDiag⁻¹ * (st.chiShear ∘ st.ΓInv) y) :=
          contDiff_const.mul (st.hchiShear_poly.contDiff.comp (isHolPolyMap_tailLinear st.vIdx st.AInv).contDiff)
        funext w
        rw [hcomp, wirt_sub ν 0 (SmoothNear.of_contDiff hsm1 w) (SmoothNear.of_contDiff hsm2 w),
          Pi.zero_apply]
        have hcm1 := congrFun (wirt_const_mul ν 0 st.chiDiag⁻¹ (fun y => st.ΓInv y st.vIdx)) w
        have hcm2 := congrFun (wirt_const_mul ν 0 st.chiDiag⁻¹ (st.chiShear ∘ st.ΓInv)) w
        dsimp only at hcm1 hcm2
        rw [hcm1, hcm2, congrFun (hΓInv_lin ν st.vIdx h2) w, Pi.zero_apply,
          tr_hol_linear_pigeonhole_zero S.T st.hchiShear_poly.differentiable
            st.hchiShear_deg hΓInv_diff hΓInv_lin hν w]
        simp
      · have heq : (fun y : Cn n => st.GInv y r) = fun y => st.ΓInv y r := by
          funext y; simp [thm73Setting.GInv, thm73Setting.χInv, coordShearInv, hr]
        rw [heq]
        exact hΓInv_lin ν r h2
    have hLT_eq : Set.EqOn ((st.LTilde k).coeff i)
        (fun u => ∑ m : Fin n, dz m (fun y => st.GInv y i) (st.G u) *
          (st.LSharp k).coeff m (st.G u)) (st.G ⁻¹' st.U_θ) := by
      intro u _
      exact VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
        st.isBiholomorphOn_G.differentiableOn
        st.admissible_GInv.differentiable.differentiableOn
        (Set.mapsTo_univ _ _) (fun y _ => st.leftInverse_GInv y)
        (fun y _ => st.rightInverse_GInv y) (st.LSharp k) i (Set.mem_univ u)
    have hu : st.DeltaKappa z ∈ st.G ⁻¹' st.U_θ := hΔ_maps hz
    have hwU : st.G (st.DeltaKappa z) ∈ st.U_θ := hu
    have hz2 : z ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono st.hR.2 fun j => (hz j).le
    have hu_ρ3 : st.DeltaKappa z ∈ closedPolydiscR n st.ρ₃ :=
      st.DeltaKappa_mapsTo_closedPolydiscR_two.1 hz2
    have hu2 : st.DeltaKappa z ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono (by linarith [st.ρ₃_le_quarter]) hu_ρ3
    have hw_ρ0 : st.G (st.DeltaKappa z) ∈ closedPolydiscR n st.ρ₀ :=
      st.G_comp_DeltaKappa_mapsTo_closedPolydiscR_ρ₀ hz2
    have hw2 : st.G (st.DeltaKappa z) ∈ closedPolydiscR n 2 :=
      closedPolydiscR_mono (by linarith [st.hρ₀.2]) hw_ρ0
    let F : Cn n → ℂ := fun w => ∑ m : Fin n,
      dz m (fun y => st.GInv y i) w * (st.LSharp k).coeff m w
    have hGInv_i_diff : Differentiable ℂ (fun y : Cn n => st.GInv y i) :=
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp st.admissible_GInv.differentiable
    have hGInv_i_cd : ContDiff ℝ ∞ (fun y : Cn n => st.GInv y i) :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        st.admissible_GInv.isPolyAutomorphism.contDiff
    have hF_term_sm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
        ContDiffOn ℝ ∞ (fun w : Cn n =>
          dz m (fun y => st.GInv y i) w * (st.LSharp k).coeff m w) st.U_θ := fun m _ =>
      (hGInv_i_cd.contDiffOn.dz isOpen_univ m).mono (Set.subset_univ _) |>.mul
        (tr_vfield_coeff_contDiffOn (step1.2.2.2.2.1 k hk1 hkv).1 m)
    have hF_sm : ContDiffOn ℝ ∞ F st.U_θ := ContDiffOn.sum hF_term_sm
    let N := midxAbs α + midxAbs β
    have hdzGInv_bd : ∀ (m : Fin n) (μ ν : Fin n → ℕ), midxAbs μ + midxAbs ν ≤ N →
        ‖wirt μ ν (dz m (fun y => st.GInv y i)) (st.G (st.DeltaKappa z))‖ ≤
          max C_GInv_max 1 := by
      intro m μ ν _
      rw [wirt_dz_on m μ ν hGInv_i_cd.contDiffOn isOpen_univ (by simp)
        (Set.mem_univ (st.G (st.DeltaKappa z)))]
      by_cases hν0 : ν = 0
      · subst hν0
        by_cases hμT : midxAbs (μ + Pi.single m 1) ≤ S.T
        · have hc := norm_wirt_le_CTnorm_closedPolydiscR st.admissible_GInv.differentiable (i := i) hμT hw2
          exact hc.trans (st.hGInv_CTnorm.trans (hCGInv_st.trans (le_max_left _ _)))
        · have hgt : S.T < midxAbs (μ + Pi.single m 1) := Nat.lt_of_not_le hμT
          rw [congrFun (hGInv_lin (μ + Pi.single m 1) i hgt) (st.G (st.DeltaKappa z)),
            Pi.zero_apply, norm_zero]
          exact (zero_le_one.trans (le_max_right C_GInv_max 1))
      · rw [tr_wirt_hol_eq_zero_of_ne_zero hGInv_i_diff (μ + Pi.single m 1) hν0 _, norm_zero]
        exact (zero_le_one.trans (le_max_right C_GInv_max 1))
    have hF_bd : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ N →
        (α + β ≠ 0 → 1 ≤ midxAbs α' + midxAbs β') →
        ‖wirt α' β' F (st.G (st.DeltaKappa z))‖ ≤
          (n : ℝ) * (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N := by
      intro α' β' hord _
      change ‖wirt α' β' (fun w => ∑ m : Fin n,
          dz m (fun y => st.GInv y i) w * (st.LSharp k).coeff m w) (st.G (st.DeltaKappa z))‖ ≤ _
      rw [wirt_sum_on α' β' Finset.univ hF_term_sm st.hU_θ_open (by simp) hwU]
      refine (norm_sum_le _ _).trans ?_
      have hpow24 : (2 : ℝ) ^ (midxAbs α' + midxAbs β') ≤ (4 : ℝ) ^ N :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
          (pow_le_pow_right₀ (by norm_num) hord)
      calc ∑ m : Fin n, ‖wirt α' β' (fun w =>
              dz m (fun y => st.GInv y i) w * (st.LSharp k).coeff m w) (st.G (st.DeltaKappa z))‖
          ≤ ∑ _m : Fin n, (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hmul := tr_wirt_mul_bound st.hU_θ_open
              ((hGInv_i_cd.contDiffOn.dz isOpen_univ m).mono (Set.subset_univ _))
              (tr_vfield_coeff_contDiffOn (step1.2.2.2.2.1 k hk1 hkv).1 m)
              α' β' hwU (zero_le_one.trans (le_max_right _ _))
              (zero_le_one.trans (one_le_trMaxK K'_max K''_max N))
              (fun μ ν hμ hν => hdzGInv_bd m μ ν
                ((Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)).trans hord))
              (fun μ ν hμ hν => (hLSharp_coeff_bd k m μ ν hk1 hkv hwU).trans
                (trMaxK_mono K'_max K''_max
                  ((Nat.add_le_add (tr_midxAbs_le hμ) (tr_midxAbs_le hν)).trans hord)))
            calc _ ≤ (2 : ℝ) ^ (midxAbs α' + midxAbs β') * max C_GInv_max 1 *
                    trMaxK K'_max K''_max N := hmul
              _ ≤ (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow24 (zero_le_one.trans (le_max_right _ _)))
                    (zero_le_one.trans (one_le_trMaxK K'_max K''_max N))
        _ = (n : ℝ) * (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hG_bd : ∀ (μ : Fin n → ℕ) (r : Fin n), 1 ≤ midxAbs μ → midxAbs μ ≤ N →
        ‖wirt μ 0 (fun y => st.G y r) (st.DeltaKappa z)‖ ≤ C_G_max := by
      intro μ r _ _
      by_cases hμT : midxAbs μ ≤ S.T
      · have hc := norm_wirt_le_CTnorm_closedPolydiscR st.admissible_G.differentiable (i := r) hμT hu2
        have hdiv : st.C_Gchi / (n : ℝ) ≤ st.C_Gchi :=
          div_le_self st.C_Gchi_pos.le (by exact_mod_cast S.one_le_n)
        exact hc.trans (st.hG_CTnorm.trans (hdiv.trans hCG_st))
      · have hgt : S.T < midxAbs μ := Nat.lt_of_not_le hμT
        rw [congrFun (hG_lin_deg μ r hgt) (st.DeltaKappa z), Pi.zero_apply, norm_zero]
        exact hCG.le
    have hF_nn : 0 ≤ (n : ℝ) * (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (zero_le_one.trans (le_max_right _ _)))
        (zero_le_one.trans (one_le_trMaxK K'_max K''_max N))
    have hLT_bd : ‖wirt α β ((st.LTilde k).coeff i) (st.DeltaKappa z)‖ ≤
        (Catlin.Cited.faaDiBrunoBound n N : ℝ) ^ 2 *
          ((n : ℝ) * (4 : ℝ) ^ N * max C_GInv_max 1 * trMaxK K'_max K''_max N) *
          (max C_G_max 1) ^ N := by
      have hev : (st.LTilde k).coeff i =ᶠ[nhds (st.DeltaKappa z)] (F ∘ st.G) := by
        filter_upwards [step1.1.mem_nhds hu] with u hu'
        exact hLT_eq hu'
      rw [(wirt_eventuallyEq α β hev).eq_of_nhds]
      exact Catlin.Cited.faaDiBruno_uniform_norm_le step1.1 st.hU_θ_open
        st.admissible_G.differentiable.differentiableOn (fun _ hy => hy)
        (hF_sm.of_le (by simp)) le_rfl hu hF_nn hF_bd hG_bd
    have hLHat_eq : (st.LHat k).coeff i = fun y =>
        (Real.rpow st.κ (1 / st.tildeWeight k - 1 / st.tildeWeight i) : ℂ) *
          (((st.LTilde k).coeff i) ∘ st.DeltaKappa) y := by
      funext y
      have hc : (st.LHat k).coeff i y =
          (Real.rpow st.κ (1 / st.tildeWeight k) : ℂ) *
            (VField.pullback st.DeltaKappa (st.LTilde k)).coeff i y := by
        simp only [thm73Setting.LHat, VField.coeff_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hc, Catlin.Cited.pullback_of_eq_diagReal_vf_coeff st.deltaKappaScale_pos
        (fun _ _ => rfl) (st.LTilde k) y i]
      have hdk : (st.deltaKappaScale i : ℂ)⁻¹ =
          (Real.rpow st.κ (-(1 / st.tildeWeight i)) : ℂ) := by
        simp only [thm73Setting.deltaKappaScale, ← Complex.ofReal_inv]
        congr 1
        simp_rw [tr_rpow_eq_pow]
        exact (Real.rpow_neg st.κ_pos.le (1 / st.tildeWeight i)).symm
      rw [hdk, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      simp_rw [tr_rpow_eq_pow]
      rw [← Real.rpow_add st.κ_pos, ← sub_eq_add_neg]
    have hexp_ge : -1 ≤ (1 / st.tildeWeight k - 1 / st.tildeWeight i) +
        ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j) := by
      have h1 : 0 ≤ 1 / st.tildeWeight k := one_div_nonneg.mpr (st.tildeWeight_pos k).le
      have h2 : 1 / st.tildeWeight i ≤ 1 :=
        div_le_one_of_le₀ (st.one_le_tildeWeight i) (st.tildeWeight_pos i).le
      have h3 : 0 ≤ ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (st.tildeWeight_pos j).le)
      linarith
    have hprod_eq : (∏ j : Fin n, (st.deltaKappaScale j : ℂ) ^ (α j + β j)) =
        (Real.rpow st.κ (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) : ℂ) := by
      have hr : (∏ j : Fin n, st.deltaKappaScale j ^ (α j + β j)) =
          Real.rpow st.κ (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) := by
        calc ∏ j : Fin n, st.deltaKappaScale j ^ (α j + β j)
            = ∏ j : Fin n, Real.rpow st.κ (((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← Real.rpow_natCast (st.deltaKappaScale j) (α j + β j)]
              dsimp only [thm73Setting.deltaKappaScale]
              simp_rw [tr_rpow_eq_pow]
              rw [← Real.rpow_mul st.κ_pos.le, mul_comm]
          _ = Real.rpow st.κ (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) :=
              (Real.rpow_sum_of_pos st.κ_pos _ _).symm
      simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_prod, hr]
    have hrpow_le : Real.rpow st.κ ((1 / st.tildeWeight k - 1 / st.tildeWeight i) +
          ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) ≤
        (trKappaMin T ρ₃_min)⁻¹ := by
      calc _ ≤ Real.rpow st.κ (-1) :=
            Real.rpow_le_rpow_of_exponent_ge st.κ_pos st.κ_lt_one.le hexp_ge
        _ = st.κ⁻¹ := Real.rpow_neg_one st.κ
        _ ≤ (trKappaMin T ρ₃_min)⁻¹ := hκ_inv_le
    rw [hLHat_eq, wirt_const_mul]
    change ‖(Real.rpow st.κ (1 / st.tildeWeight k - 1 / st.tildeWeight i) : ℂ) *
        wirt α β (((st.LTilde k).coeff i) ∘ st.DeltaKappa) z‖ ≤ _
    rw [Catlin.Cited.pullback_wirt_diagReal
      (fun _ _ => rfl) step1.1 (tr_vfield_coeff_contDiffOn (step1.2.2.2.2.1 k hk1 hkv).2 i) α β hu,
      hprod_eq, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul_rpow : Real.rpow st.κ (1 / st.tildeWeight k - 1 / st.tildeWeight i) *
          Real.rpow st.κ (∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) =
        Real.rpow st.κ ((1 / st.tildeWeight k - 1 / st.tildeWeight i) +
          ∑ j : Fin n, ((α j + β j : ℕ) : ℝ) * (1 / st.tildeWeight j)) := by
      simp_rw [tr_rpow_eq_pow]
      exact (Real.rpow_add st.κ_pos _ _).symm
    rw [hmul_rpow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [tr_rpow_eq_pow]
    rw [abs_of_pos (Real.rpow_pos_of_pos st.κ_pos _)]
    simp_rw [← tr_rpow_eq_pow]
    have hLHat_bd := mul_le_mul hrpow_le hLT_bd (norm_nonneg _)
      (inv_nonneg.mpr (trKappaMin_pos T hρ₃).le)
    exact hLHat_bd.trans (le_max_right _ _)
  -- Step 12 ((ix), annihilation L̂_i r̂_k ≡ 0 on P_R).
  have step12 :
      ∀ (i k : Fin n), 1 ≤ i.val → i.val < v + 1 →
        (k.val = 0 ∨ (st.pPlus + 1 ≤ k.val ∧ k.val < v + 1)) → k < i →
        ∀ z ∈ polydiscR n R, (st.LHat i).apply (cplx (st.rHat k)) z = 0 := by
    intro i k hi1 hiv hk hki z hz
    have hu : st.DeltaKappa z ∈ st.G ⁻¹' st.U_θ := hΔ_maps hz
    have hwU : st.G (st.DeltaKappa z) ∈ st.U_θ := hu
    have hw_unit : st.G (st.DeltaKappa z) ∈ unitPolydisc n := st.hU_θ_sub hwU
    have hkv_lt : k.val < v := by
      have := Fin.lt_def.mp hki
      omega
    have hk' : k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v) := by
      rcases hk with h0 | ⟨hp1, _⟩
      · exact Or.inl h0
      · have hp_le : p ≤ st.pPlus := by
          rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
          · rw [st.pPlus_eq_of_l2 hl2]; omega
          · rw [st.pPlus_eq_of_lgt2 hlgt2]
        exact Or.inr ⟨by omega, hkv_lt⟩
    have hrT_eq : cplx (st.rTilde k) = cplx (st.sFull k) ∘ st.G := by
      funext y; simp [cplx, thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.G]
    have hsF_eq : st.sFull k = st.s k := by simp [thm73Setting.sFull, hkv_lt.ne]
    rw [step2.2.1 i k hi1 hiv hk z hz, hrT_eq,
      step1.2.2.2.2.2.1 i (cplx (st.sFull k)) hi1 hiv (step1.2.2.2.1 k hk).1.cplx _ hu,
      hsF_eq]
    have hzero : (st.LSharp i).apply (cplx (st.s k)) (st.G (st.DeltaKappa z)) = 0 := by
      by_cases hi_lt : i.val < v
      · have hLS_eq : st.LSharp i = st.LPrime i := by
          simp [thm73Setting.LSharp, sharpFieldOf, hi_lt.ne]
        rw [hLS_eq]
        exact st.hS5_tang i k hi1 hi_lt hk' hki (st.G (st.DeltaKappa z)) hw_unit
      · have hi_eq : i.val = v := by omega
        have hLS_eq : st.LSharp i = st.Lθ := by
          simp [thm73Setting.LSharp, sharpFieldOf, hi_eq]
        rw [hLS_eq]
        exact st.hLθ_tang k hk' (st.G (st.DeltaKappa z)) hwU
    rw [hzero, mul_zero]
  -- Step 13 ((ix), Levi orthogonality ∂∂̄ r̂_1(L̂_i, L̄̂_j) ≡ 0 on P_R).
  have step13 :
      ∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ st.pPlus → 1 ≤ i.val → i.val < v + 1 → i ≠ j →
        ∀ z ∈ polydiscR n R,
          CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LHat i)) (CVField.ofBar (st.LHat j)) z = 0 := by
    intro i j hj1 hjp hi1 hiv hij z hz
    have hu : st.DeltaKappa z ∈ st.G ⁻¹' st.U_θ := hΔ_maps hz
    have hwU : st.G (st.DeltaKappa z) ∈ st.U_θ := hu
    have hw_unit : st.G (st.DeltaKappa z) ∈ unitPolydisc n := st.hU_θ_sub hwU
    let w : C84.Word n := [(i, false), (j, true)]
    have hw_mem : ∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v + 1 := by
      intro x hx
      simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hi1, hiv⟩
      · exact ⟨hj1, lt_of_le_of_lt hjp st.pPlus_add_one_le_v_add_one⟩
    have hev_eq : CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
          (CVField.ofHol (st.LHat i)) (CVField.ofBar (st.LHat j)) z =
        (Real.rpow st.κ (∑ m : Fin w.length, 1 / st.tildeWeight (w.get m).1 - 1) : ℂ) *
          CVField.ddbar (cplx (st.sFull ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LSharp i)) (CVField.ofBar (st.LSharp j))
            (st.G (st.DeltaKappa z)) := by
      change C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩)) (C84.Word.realize st.LHat w) z = _
      rw [step2.2.2 w hw_mem z hz, step1.2.2.2.2.2.2 w hw_mem _ hu]
      rfl
    have hsF0 : st.sFull ⟨0, S.n_pos⟩ = st.s ⟨0, S.n_pos⟩ := by
      have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := by simp; have := st.one_le_v; omega
      simp [thm73Setting.sFull, hne]
    rw [hev_eq, hsF0]
    have hzero : CVField.ddbar (cplx (st.s ⟨0, S.n_pos⟩))
        (CVField.ofHol (st.LSharp i)) (CVField.ofBar (st.LSharp j))
        (st.G (st.DeltaKappa z)) = 0 := by
      by_cases hj_lt : j.val < v
      · have hj_le_p : j.val ≤ p := by
          rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
          · have hv_eq := (st.h_l2_lam hl2).2
            omega
          · rwa [st.pPlus_eq_of_lgt2 hlgt2] at hjp
        have hLSj : st.LSharp j = st.LPrime j := by
          simp [thm73Setting.LSharp, sharpFieldOf, hj_lt.ne]
        rw [hLSj]
        by_cases hi_lt : i.val < v
        · have hLSi : st.LSharp i = st.LPrime i := by
            simp [thm73Setting.LSharp, sharpFieldOf, hi_lt.ne]
          rw [hLSi]
          exact st.hS5_orth i j hj1 hj_le_p hi1 hi_lt hij (st.G (st.DeltaKappa z)) hw_unit
        · have hi_eq : i.val = v := by omega
          have hLSi : st.LSharp i = st.Lθ := by
            simp [thm73Setting.LSharp, sharpFieldOf, hi_eq]
          rw [hLSi]
          exact st.hLθ_orth j hj1 hj_le_p (st.G (st.DeltaKappa z)) hwU
      · have hj_eq : j.val = v := by
          have := lt_of_le_of_lt hjp st.pPlus_add_one_le_v_add_one
          omega
        have hl2 : st.ell = 2 := by
          by_contra hne
          have hlgt2 : 2 < st.ell := lt_of_le_of_ne st.two_le_ell (Ne.symm hne)
          rw [st.pPlus_eq_of_lgt2 hlgt2] at hjp
          have := sys.hpv
          omega
        have hv_eq := (st.h_l2_lam hl2).2
        have hi_lt : i.val < v := by
          by_contra hni
          have hi_eq : i.val = v := by omega
          exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
        have hi_le_p : i.val ≤ p := by omega
        have hLSi : st.LSharp i = st.LPrime i := by
          simp [thm73Setting.LSharp, sharpFieldOf, hi_lt.ne]
        have hLSj : st.LSharp j = st.Lθ := by
          simp [thm73Setting.LSharp, sharpFieldOf, hj_eq]
        have h0 : CVField.ddbar (cplx (st.s ⟨0, S.n_pos⟩))
            (CVField.ofHol st.Lθ) (CVField.ofBar (st.LPrime i)) (st.G (st.DeltaKappa z)) = 0 :=
          st.hLθ_orth i hi1 hi_le_p (st.G (st.DeltaKappa z)) hwU
        rw [hLSi, hLSj, tr_ddbar_ofHol_ofBar_conj isOpen_unitPolydisc
          (hs_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)) (st.LPrime i) st.Lθ hw_unit, h0, map_zero]
    rw [hzero, mul_zero]
  -- Step 14 ((viii) lower bounds on P̄_{ρ_3} for r̃_1, L̃).
  have step14 :
      (∀ k : Fin n, 1 ≤ k.val → k.val ≤ st.pPlus → ∀ w ∈ closedPolydiscR n st.ρ₃,
        c_viii_tr ≤
          (CVField.ddbar (cplx (st.rTilde ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LTilde k)) (CVField.ofBar (st.LTilde k)) w).re) ∧
      (∀ w ∈ closedPolydiscR n st.ρ₃,
        c_viii_tr ≤ ‖(leviSubmatrix st.LTilde st.pPlus st.pPlus_add_one_le_n w).det‖) := by
    have hK'0_pos : 0 < st.K' 0 := lt_of_lt_of_le zero_lt_one st.hK'0
    have hinv_le : (K'_max 0)⁻¹ ≤ (st.K' 0)⁻¹ :=
      inv_anti₀ hK'0_pos (hK' 0)
    have hc_le_K : c_viii_tr ≤ (2 : ℝ)⁻¹ * (st.K' 0)⁻¹ := by
      have hc1 : c_viii_tr ≤ (2 : ℝ)⁻¹ * (K'_max 0)⁻¹ :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact hc1.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
    have hc_le_c72 : c_viii_tr ≤ (2 : ℝ)⁻¹ * st.c72 := by
      have hc1 : c_viii_tr ≤ (2 : ℝ)⁻¹ * c72_min :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact hc1.trans (mul_le_mul_of_nonneg_left hc72_st (by norm_num))
    have hc_le_l2 : c_viii_tr ≤ (2 : ℝ)⁻¹ * ((st.K' 0)⁻¹ * Real.sqrt st.c_l2) := by
      have hc1 : c_viii_tr ≤ (2 : ℝ)⁻¹ * ((K'_max 0)⁻¹ * Real.sqrt c_l2_min) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact hc1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hinv_le (Real.sqrt_le_sqrt hcl2_st) (Real.sqrt_nonneg _)
          (inv_nonneg.mpr hK'0_pos.le)) (by norm_num))
    have hrT1_eq : st.rTilde ⟨0, S.n_pos⟩ =
        rescaledFnOf sys.Λ st.lam_next
          ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.rSys ⟨0, S.n_pos⟩ ∘
          (tailLinear st.vIdx st.A ∘ coordShear st.vIdx st.chiDiag st.chiShear) := by
      have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := by simp; have := st.one_le_v; omega
      funext w
      simp [thm73Setting.rTilde, thm73Setting.ρSys, thm73Setting.sFull, hne,
        thm73Setting.s, thm73Setting.γ, thm73Setting.δ', thm73Setting.Λ_prime,
        thm73Setting.Γ, thm73Setting.χ]
    have hLPrime_eq : st.LPrime =
        rescaledFieldOf sys.Λ st.lam_next
          ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.L := by
      funext m
      simp [thm73Setting.LPrime, thm73Setting.γ, thm73Setting.δ', thm73Setting.Λ_prime]
    have hLT_eq : st.LTilde = fun j =>
        VField.pullback (tailLinear st.vIdx st.A ∘ coordShear st.vIdx st.chiDiag st.chiShear)
          (sharpFieldOf v (rescaledFieldOf sys.Λ st.lam_next
            ((S.delta (sys.Λ ++ [st.lam_succ])) ^ (S.T ^ (n - 1))) st.Dγ sys.L) st.Lθ j) := by
      funext j
      simp [thm73Setting.LTilde, thm73Setting.G, thm73Setting.Γ, thm73Setting.χ,
        thm73Setting.LSharp, hLPrime_eq]
    have hdet_eq : ∀ (L : Fin n → VField n) (q₁ q₂ : ℕ) (hq1 : q₁ < n) (hq2 : q₂ < n)
        (hq : q₁ = q₂) (w : Cn n),
        (leviSubmatrix L q₁ hq1 w).det = (leviSubmatrix L q₂ hq2 w).det := by
      intro L q₁ q₂ hq1 hq2 hq w; subst hq; rfl
    refine ⟨fun k hk1 hkp w hw => ?_, fun w hw => ?_⟩
    · rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
      · rw [st.pPlus_eq_of_l2 hl2] at hkp
        by_cases hk_le : k.val ≤ p
        · have hlow := st.hρ₃_levi_old k hk1 hk_le w hw
          rw [hrT1_eq, hLT_eq]
          exact hc_le_K.trans hlow
        · have hv_eq := (st.h_l2_lam hl2).2
          have hk_eq : k = st.vIdx := Fin.ext (by simp [thm73Setting.vIdx]; omega)
          have hlow := st.hρ₃_levi_l2 hl2 w hw
          rw [hk_eq, hrT1_eq, hLT_eq]
          exact hc_le_c72.trans hlow
      · rw [st.pPlus_eq_of_lgt2 hlgt2] at hkp
        have hlow := st.hρ₃_levi_old k hk1 hkp w hw
        rw [hrT1_eq, hLT_eq]
        exact hc_le_K.trans hlow
    · rcases st.ell_eq_two_or_gt_two with hl2 | hlgt2
      · have hlow := st.hρ₃_det_l2 hl2 w hw
        rw [hdet_eq st.LTilde st.pPlus (p + 1) st.pPlus_add_one_le_n
          (by have := (st.h_l2_lam hl2).2; have := st.v_lt_n; omega) (st.pPlus_eq_of_l2 hl2) w,
          hLT_eq]
        exact hc_le_l2.trans hlow
      · have hlow := st.hρ₃_det_lgt2 hlgt2 w hw
        rw [hdet_eq st.LTilde st.pPlus p st.pPlus_add_one_le_n (sys.hpv.trans sys.hvn)
          (st.pPlus_eq_of_lgt2 hlgt2) w, hLT_eq]
        exact hc_le_K.trans hlow
  -- Step 15 ((viii) lower and upper bounds on P_R for r̂_1, L̂).
  have step15 :
      (∀ k : Fin n, 1 ≤ k.val → k.val ≤ st.pPlus → ∀ z ∈ polydiscR n R,
        c_viii_tr ≤
          (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ∧
        (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
          (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re ≤ C_viii_tr) ∧
      (∀ z ∈ polydiscR n R,
        c_viii_tr ≤ ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ∧
        ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ ≤ C_viii_tr) := by
    have hlow_levi : ∀ k : Fin n, 1 ≤ k.val → k.val ≤ st.pPlus → ∀ z ∈ polydiscR n R,
        c_viii_tr ≤
          (CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z).re := by
      intro k hk1 hkp z hz
      have hz2 : z ∈ closedPolydiscR n 2 :=
        closedPolydiscR_mono st.hR.2 fun j => (hz j).le
      have hw_ρ3 : st.DeltaKappa z ∈ closedPolydiscR n st.ρ₃ :=
        st.DeltaKappa_mapsTo_closedPolydiscR_two.1 hz2
      let w : C84.Word n := [(k, false), (k, true)]
      have hw_mem : ∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v + 1 := by
        intro x hx
        simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨hk1, lt_of_le_of_lt hkp st.pPlus_add_one_le_v_add_one⟩
      have htw2 : st.tildeWeight k = 2 := tildeWeight_eq_two_of_le_pPlus st hk1 hkp
      have hexp : ∑ m : Fin w.length, 1 / st.tildeWeight (w.get m).1 - 1 = 0 := by
        rw [tr_sum_fin_word_eq (fun μ => 1 / st.tildeWeight μ) w]
        have hcnt : ∀ μ : Fin n, (w.countIdx μ : ℝ) = if k = μ then 2 else 0 := by
          intro μ
          simp only [w, tr_countIdx_cons, tr_countIdx_nil]
          split_ifs <;> norm_num
        simp only [hcnt, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, htw2]
        norm_num
      have hdd_eq : CVField.ddbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LHat k)) (CVField.ofBar (st.LHat k)) z =
          CVField.ddbar (cplx (st.rTilde ⟨0, S.n_pos⟩))
            (CVField.ofHol (st.LTilde k)) (CVField.ofBar (st.LTilde k)) (st.DeltaKappa z) := by
        change C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩)) (C84.Word.realize st.LHat w) z = _
        rw [step2.2.2 w hw_mem z hz, hexp]
        simp
        rfl
      rw [hdd_eq]
      exact step14.1 k hk1 hkp (st.DeltaKappa z) hw_ρ3
    have hlow_det : ∀ z ∈ polydiscR n R,
        c_viii_tr ≤ ‖(leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z).det‖ := by
      intro z hz
      have hz2 : z ∈ closedPolydiscR n 2 :=
        closedPolydiscR_mono st.hR.2 fun j => (hz j).le
      have hw_ρ3 : st.DeltaKappa z ∈ closedPolydiscR n st.ρ₃ :=
        st.DeltaKappa_mapsTo_closedPolydiscR_two.1 hz2
      have hmat : leviSubmatrix st.LHat st.pPlus st.pPlus_add_one_le_n z =
          leviSubmatrix st.LTilde st.pPlus st.pPlus_add_one_le_n (st.DeltaKappa z) := by
        ext a b
        have hpn := st.pPlus_add_one_le_n
        have ha := a.isLt
        have hb := b.isLt
        simp only [leviSubmatrix_apply]
        have ha1 : 1 ≤ (⟨a.val + 1, by omega⟩ : Fin n).val := Nat.succ_pos _
        have hap : (⟨a.val + 1, by omega⟩ : Fin n).val ≤ st.pPlus := ha
        have hb1 : 1 ≤ (⟨b.val + 1, by omega⟩ : Fin n).val := Nat.succ_pos _
        have hbp : (⟨b.val + 1, by omega⟩ : Fin n).val ≤ st.pPlus := hb
        have htwa := tildeWeight_eq_two_of_le_pPlus st ha1 hap
        have htwb := tildeWeight_eq_two_of_le_pPlus st hb1 hbp
        have hc : (st.LHat ⟨a.val + 1, by omega⟩).coeff ⟨b.val + 1, by omega⟩ z =
            (Real.rpow st.κ (1 / st.tildeWeight ⟨a.val + 1, by omega⟩) : ℂ) *
              (VField.pullback st.DeltaKappa (st.LTilde ⟨a.val + 1, by omega⟩)).coeff
                ⟨b.val + 1, by omega⟩ z := by
          simp only [thm73Setting.LHat, VField.coeff_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hc, Catlin.Cited.pullback_of_eq_diagReal_vf_coeff st.deltaKappaScale_pos
          (fun _ _ => rfl) (st.LTilde ⟨a.val + 1, by omega⟩) z ⟨b.val + 1, by omega⟩]
        simp only [thm73Setting.deltaKappaScale, htwa, htwb]
        have hinv_eq : ((Real.rpow st.κ (1 / 2 : ℝ) : ℂ)⁻¹) * (Real.rpow st.κ (1 / 2 : ℝ) : ℂ) = 1 :=
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos st.κ_pos _).ne')
        have hne0 : (Real.rpow st.κ (1 / 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos st.κ_pos _).ne'
        calc (Real.rpow st.κ (1 / 2 : ℝ) : ℂ) *
              ((Real.rpow st.κ (1 / 2 : ℝ) : ℂ)⁻¹ *
                (st.LTilde ⟨a.val + 1, _⟩).coeff ⟨b.val + 1, _⟩ (st.DeltaKappa z))
            = ((Real.rpow st.κ (1 / 2 : ℝ) : ℂ) * (Real.rpow st.κ (1 / 2 : ℝ) : ℂ)⁻¹) *
                (st.LTilde ⟨a.val + 1, _⟩).coeff ⟨b.val + 1, _⟩ (st.DeltaKappa z) := by ring
          _ = (st.LTilde ⟨a.val + 1, _⟩).coeff ⟨b.val + 1, _⟩ (st.DeltaKappa z) := by
              rw [mul_inv_cancel₀ hne0, one_mul]
      rw [hmat]
      exact step14.2 (st.DeltaKappa z) hw_ρ3
    have hbr := (def41Bridge st.pPlus_add_one_le_v_add_one st.v_add_one_le_n st.hR).2.2
      (st.rHat ⟨0, S.n_pos⟩) R₁_hat st.LHat C_tr c_viii_tr
      step6.2.1 step6.2.2.2.2.1 step7.2.1 step11.2 hlow_levi hlow_det
    exact ⟨hbr.2.1, hbr.2.2⟩
  have hs0_eval_word :
      ∀ (k : Fin n) (w : C84.Word n),
        k.val ≤ v →
        3 ≤ w.length →
        w.IsRangeWord (p + 1) k.val →
        w.IsOrdered →
        1 ≤ w.countIdx k →
        (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
            (w.countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1 →
        ((C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩)) (C84.Word.realize st.LHat w) 0 =
            C84.evalListDdbar (cplx (st.s ⟨0, S.n_pos⟩)) (C84.Word.realize st.LSharp w) 0) ∧
          ‖C84.evalListDdbar (cplx (st.s ⟨0, S.n_pos⟩)) (C84.Word.realize st.LSharp w) 0‖ ≤ C_xi_tr) ∧
        (∀ z ∈ polydiscR n R,
          C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩)) (C84.Word.realize st.LHat w.tail) z =
            (Real.rpow st.κ (-(1 / st.tildeWeight k)) : ℂ) *
              C84.evalListDdbar (cplx (st.s ⟨0, S.n_pos⟩))
                (C84.Word.realize st.LSharp w.tail) (st.G (st.DeltaKappa z))) := by
    intro k w hkv hlen hw_range hw_ord hcnt hwt
    have hw_mem : ∀ x ∈ w, 1 ≤ x.1.val ∧ x.1.val < v + 1 := by
      intro x hx
      have hx_r := hw_range.2 x hx
      exact ⟨by omega, by omega⟩
    have hΛ_eq : ∀ μ : Fin n, μ.val ≤ v → st.Λ_ext.getD μ.val 0 = st.tildeWeight μ := by
      intro μ hμv
      have hlen_sys : sys.Λ.length = v := sys.cl_i_len
      simp only [thm73Setting.Λ_ext]
      by_cases hlt : μ.val < v
      · have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen_sys]; omega
        rw [List.getD_eq_getElem _ _ hlt', List.getElem_append_left (by omega),
          st.tildeWeight_of_lt hlt]
      · have heq : μ.val = v := by omega
        have hlt' : μ.val < (sys.Λ ++ [st.lam_next]).length := by simp [hlen_sys, heq]
        rw [List.getD_eq_getElem _ _ hlt']
        simp only [heq, ← hlen_sys, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
        exact (st.tildeWeight_of_ge (by omega)).symm
    have hsum_tw : (∑ j : Fin w.length, 1 / st.tildeWeight (w.get j).1) = 1 := by
      rw [tr_sum_fin_word_eq (fun μ => 1 / st.tildeWeight μ) w]
      calc ∑ μ : Fin n, (w.countIdx μ : ℝ) * (1 / st.tildeWeight μ)
          = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
              (w.countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0 := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            by_cases hμ : p + 1 ≤ μ.val ∧ μ ≤ k
            · have hμv : μ.val ≤ v := le_trans (Fin.le_def.mp hμ.2) hkv
              simp only [hμ, and_self, ↓reduceIte, hΛ_eq μ hμv]
              ring
            · have hcnt0 : w.countIdx μ = 0 := by
                refine tr_countIdx_eq_zero_of_forall_ne fun x hx hxk => ?_
                have hx_r := hw_range.2 x hx
                exact hμ ⟨by simpa [hxk] using hx_r.1, Fin.le_def.mpr (by simpa [hxk] using hx_r.2)⟩
              simp only [hμ, ↓reduceIte, hcnt0, Nat.cast_zero, zero_mul]
        _ = 1 := hwt
    have hw_len_le_T : w.length ≤ T := by
      have hT_pos : (0 : ℝ) < (S.T : ℝ) := by exact_mod_cast S.one_le_T
      have hle_sum : (w.length : ℝ) / (S.T : ℝ) ≤ 1 := by
        calc (w.length : ℝ) / (S.T : ℝ)
            = ∑ _j : Fin w.length, (1 / (S.T : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ j : Fin w.length, 1 / st.tildeWeight (w.get j).1 := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact div_le_div_of_nonneg_left zero_le_one (st.tildeWeight_pos _)
                (st.tildeWeight_le_T _)
          _ = 1 := hsum_tw
      have hle_T_real : (w.length : ℝ) ≤ (S.T : ℝ) := (div_le_one hT_pos).mp hle_sum
      have hle_ST : w.length ≤ S.T := by exact_mod_cast hle_T_real
      exact hT ▸ hle_ST
    have hsF0 : st.sFull ⟨0, S.n_pos⟩ = st.s ⟨0, S.n_pos⟩ := by
      have hne : (⟨0, S.n_pos⟩ : Fin n).val ≠ v := by simp; have := st.one_le_v; omega
      simp [thm73Setting.sFull, hne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h0R : (0 : Cn n) ∈ polydiscR n R :=
        zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one st.hR.1)
      have hu0 : st.DeltaKappa 0 ∈ st.G ⁻¹' st.U_θ := hΔ_maps h0R
      rw [step2.2.2 w hw_mem 0 h0R, hsum_tw, sub_self, tr_rpow_eq_pow, Real.rpow_zero,
        Complex.ofReal_one, one_mul,
        step1.2.2.2.2.2.2 w hw_mem _ hu0, st.DeltaKappa_zero, st.admissible_G.map_zero, hsF0]
    · let Ls := C84.Word.realize st.LSharp w
      have h0U : (0 : Cn n) ∈ st.U_θ :=
        st.hρ₀_sub_U_θ (zero_mem_closedPolydiscR st.hρ₀.1.le)
      have hLs_sm : ∀ L ∈ Ls, L.SmoothOn st.U_θ := by
        intro L hL
        simp only [Ls, C84.Word.realize, List.mem_map] at hL
        obtain ⟨x, hx_mem, rfl⟩ := hL
        have hx := hw_mem x hx_mem
        have hsm := (step1.2.2.2.2.1 x.1 hx.1 hx.2).1
        split_ifs
        · exact ⟨contDiffOn_const, hsm⟩
        · exact ⟨hsm, contDiffOn_const⟩
      have hLs_bd : ∀ L ∈ Ls, ∀ (m : Fin n) (μ ν : Fin n → ℕ), ∀ y ∈ st.U_θ,
          ‖wirt μ ν (L.coeff m) y‖ ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) ∧
          ‖wirt μ ν (L.bar.coeff m) y‖ ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) := by
        intro L hL m μ ν y hy
        simp only [Ls, C84.Word.realize, List.mem_map] at hL
        obtain ⟨x, hx_mem, rfl⟩ := hL
        have hx := hw_mem x hx_mem
        have h0_le : 0 ≤ trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) :=
          zero_le_one.trans (one_le_trMaxK K'_max K''_max _)
        split_ifs
        · refine ⟨?_, hLSharp_coeff_bd x.1 m μ ν hx.1 hx.2 hy⟩
          change ‖wirt μ ν (0 : Cn n → ℂ) y‖ ≤ _
          rw [tr_wirt_zero_fn, norm_zero]
          exact h0_le
        · refine ⟨hLSharp_coeff_bd x.1 m μ ν hx.1 hx.2 hy, ?_⟩
          change ‖wirt μ ν (0 : Cn n → ℂ) y‖ ≤ _
          rw [tr_wirt_zero_fn, norm_zero]
          exact h0_le
      have hs0_sm : ContDiffOn ℝ ∞ (cplx (st.s ⟨0, S.n_pos⟩)) st.U_θ :=
        ((hs_smooth ⟨0, S.n_pos⟩ (Or.inl rfl)).mono st.hU_θ_sub).cplx
      have hs0_bd : ∀ μ ν : Fin n → ℕ, ∀ y ∈ st.U_θ,
          ‖wirt μ ν (cplx (st.s ⟨0, S.n_pos⟩)) y‖ ≤
            trMaxK K'_max K''_max (midxAbs μ + midxAbs ν) :=
        fun μ ν y hy =>
          (st.hS1_s ⟨0, S.n_pos⟩ (Or.inl rfl) μ ν y (st.hU_θ_sub hy)).trans
            ((hK' _).trans ((le_max_left _ _).trans
              (Finset.le_sup' (fun j => max (K'_max j) (max 1 (K''_max j)))
                (Finset.mem_Iic.mpr le_rfl))))
      have hB0 : ∀ m, 0 ≤ trMaxK K'_max K''_max m :=
        fun m => zero_le_one.trans (one_le_trMaxK K'_max K''_max m)
      have hB_mono : Monotone (trMaxK K'_max K''_max) := trMaxK_mono K'_max K''_max
      have hb := tr_norm_wirt_evalListDdbar_le st.hU_θ_open hs0_sm hLs_sm hB0 hB_mono
        hs0_bd hLs_bd 0 0 h0U
      rw [wirt_zero] at hb
      simp only [midxAbs_zero, add_zero] at hb
      have hlen_Ls : Ls.length ≤ T := by simpa [Ls, C84.Word.length_realize] using hw_len_le_T
      have hsup : trEvalListBound n (trMaxK K'_max K''_max) Ls.length 0 ≤
          trSFullBound n T K'_max K''_max 0 :=
        (Finset.le_sup' (fun len => trEvalListBound n (trMaxK K'_max K''_max) len 0)
          (Finset.mem_Iic.mpr hlen_Ls)).trans (le_max_right _ _)
      exact (hb.trans hsup).trans (le_max_right 1 _)
    · intro z hz
      obtain ⟨xb, tl, hw_cons, hxb⟩ := tr_word_head_eq_of_ordered (by omega) hw_range hw_ord hcnt
      have htl : w.tail = tl := by rw [hw_cons]; rfl
      have htl_mem : ∀ x ∈ tl, 1 ≤ x.1.val ∧ x.1.val < v + 1 :=
        fun x hx => hw_mem x (by rw [hw_cons]; exact List.mem_cons_of_mem _ hx)
      have hsum_cons : (∑ j : Fin (xb :: tl).length, 1 / st.tildeWeight ((xb :: tl).get j).1) =
          1 / st.tildeWeight k + ∑ j : Fin tl.length, 1 / st.tildeWeight (tl.get j).1 := by
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
          List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, hxb]
      have hsum_w_eq : (∑ j : Fin (xb :: tl).length, 1 / st.tildeWeight ((xb :: tl).get j).1) =
          ∑ j : Fin w.length, 1 / st.tildeWeight (w.get j).1 := by
        rw [tr_sum_fin_word_eq (fun μ => 1 / st.tildeWeight μ) (xb :: tl),
          tr_sum_fin_word_eq (fun μ => 1 / st.tildeWeight μ) w, hw_cons]
      have hexp_tl : (∑ j : Fin tl.length, 1 / st.tildeWeight (tl.get j).1) - 1 =
          -(1 / st.tildeWeight k) := by linarith
      rw [htl, step2.2.2 tl htl_mem z hz, hexp_tl,
        step1.2.2.2.2.2.2 tl htl_mem _ (hΔ_maps hz), hsF0]
  -- Step 16 ((xi), transported lists p + 2 ≤ k ≤ v).
  have step16 :
      ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v →
        3 ≤ (st.wNext k).length ∧
        (st.wNext k).IsRangeWord (st.pPlus + 1) k.val ∧
        (st.wNext k).IsOrdered ∧
        (1 ≤ (st.wNext k).countIdx k ∧
          (∑ μ : Fin n, if st.pPlus + 1 ≤ μ.val ∧ μ ≤ k then
              ((st.wNext k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1) ∧
        (c_xi_tr ≤
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext k)) 0‖ ∧
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext k)) 0‖ ≤ C_xi_tr) := by
    intro k hk1 hkv
    have hlgt2 : 2 < st.ell := by
      by_contra hne
      have hl2 : st.ell = 2 := le_antisymm (not_lt.mp hne) st.two_le_ell
      have hv_eq := (st.h_l2_lam hl2).2
      rw [st.pPlus_eq_of_l2 hl2] at hk1
      omega
    rw [st.pPlus_eq_of_lgt2 hlgt2] at hk1 ⊢
    have hw_eq : st.wNext k = sys.w k := by simp [thm73Setting.wNext, hkv.ne]
    rw [hw_eq]
    have hwt_ext : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((sys.w k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1 := by
      have hlen_sys : sys.Λ.length = v := sys.cl_i_len
      calc (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
              ((sys.w k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0)
          = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
              ((sys.w k).countIdx μ : ℝ) / sys.Λ.getD μ.val 0 else 0 := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            split_ifs with hμ
            · have hμv : μ.val < v := lt_of_le_of_lt (Fin.le_def.mp hμ.2) hkv
              have hμ_ext : μ.val < st.Λ_ext.length := by rw [st.Λ_ext_length]; omega
              have hμ_sys : μ.val < sys.Λ.length := by rw [hlen_sys]; exact hμv
              have hget : st.Λ_ext.getD μ.val 0 = sys.Λ.getD μ.val 0 := by
                rw [List.getD_eq_getElem _ _ hμ_ext, List.getD_eq_getElem _ _ hμ_sys]
                simp only [thm73Setting.Λ_ext]
                exact List.getElem_append_left hμ_sys
              rw [hget]
            · rfl
        _ = 1 := (sys.cl_xi_gamma k hk1 hkv).2
    have hlen := sys.cl_xi_len k hk1 hkv
    have hrange := sys.cl_xi_alpha k hk1 hkv
    have hord := sys.cl_xi_beta k hk1 hkv
    have hcnt := (sys.cl_xi_gamma k hk1 hkv).1
    have hev := (hs0_eval_word k (sys.w k) hkv.le hlen hrange hord hcnt hwt_ext).1
    have hK'0_pos : 0 < st.K' 0 := lt_of_lt_of_le zero_lt_one st.hK'0
    have hinv_le : (K'_max 0)⁻¹ ≤ (st.K' 0)⁻¹ := inv_anti₀ hK'0_pos (hK' 0)
    have hc_le : c_xi_tr ≤ (st.K' 0)⁻¹ := (min_le_right _ _ |>.trans (min_le_left _ _)).trans hinv_le
    have hreal_eq : C84.Word.realize st.LSharp (sys.w k) = C84.Word.realize st.LPrime (sys.w k) := by
      refine tr_realize_congr_of_lt st.LSharp st.LPrime fun x hx => ?_
      have hx_lt : x.1.val < v := lt_of_le_of_lt (hrange.2 x hx).2 hkv
      simp [thm73Setting.LSharp, sharpFieldOf, hx_lt.ne]
    refine ⟨hlen, hrange, hord, ⟨hcnt, hwt_ext⟩, ?_, ?_⟩
    · rw [hev.1, hreal_eq]
      exact hc_le.trans (st.hS6_amp k hk1 hkv)
    · rw [hev.1]
      exact hev.2
  -- Step 17 ((xi), new list k = v + 1, ℓ > 2).
  have step17 :
      2 < st.ell →
        3 ≤ (st.wNext st.vIdx).length ∧
        (st.wNext st.vIdx).IsRangeWord (st.pPlus + 1) st.vIdx.val ∧
        (st.wNext st.vIdx).IsOrdered ∧
        (1 ≤ (st.wNext st.vIdx).countIdx st.vIdx ∧
          (∑ μ : Fin n, if st.pPlus + 1 ≤ μ.val ∧ μ ≤ st.vIdx then
              ((st.wNext st.vIdx).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1) ∧
        (c_xi_tr ≤
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext st.vIdx)) 0‖ ∧
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext st.vIdx)) 0‖ ≤ C_xi_tr) := by
    intro hlgt2
    rw [st.pPlus_eq_of_lgt2 hlgt2]
    have hw_eq : st.wNext st.vIdx = st.w_θ := by simp [thm73Setting.wNext, thm73Setting.vIdx]
    rw [hw_eq]
    have hv_val : st.vIdx.val = v := rfl
    have hwt_v : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ st.vIdx then
        (st.w_θ.countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1 := by
      simpa only [Fin.le_def, hv_val, thm73Setting.Λ_ext] using st.hw_θ_wt.2
    have hlen : 3 ≤ st.w_θ.length := hlgt2
    have hrange : st.w_θ.IsRangeWord (p + 1) st.vIdx.val := st.hw_θ_range
    have hord := st.hw_θ_ord
    have hcnt := st.hw_θ_wt.1
    have hev := (hs0_eval_word st.vIdx st.w_θ le_rfl hlen hrange hord hcnt hwt_v).1
    have hc_le : c_xi_tr ≤ st.c72 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans hc72_st
    refine ⟨hlen, hrange, hord, ⟨hcnt, hwt_v⟩, ?_, ?_⟩
    · rw [hev.1]
      exact hc_le.trans st.hw_θ_amp
    · rw [hev.1]
      exact hev.2
  -- Step 18 ((xii), transported r̂_k for p + 2 ≤ k ≤ v).
  have step18 :
      ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v → ∀ z ∈ polydiscR n R,
        st.rHat k z =
          C84.realPartChoice (st.useImNext k)
            (C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (C84.Word.realize st.LHat (st.wNext k).tail) z) := by
    intro k hk1 hkv z hz
    have hlgt2 : 2 < st.ell := by
      by_contra hne
      have hl2 : st.ell = 2 := le_antisymm (not_lt.mp hne) st.two_le_ell
      have hv_eq := (st.h_l2_lam hl2).2
      rw [st.pPlus_eq_of_l2 hl2] at hk1
      omega
    rw [st.pPlus_eq_of_lgt2 hlgt2] at hk1
    have h16 := step16 k (by rw [st.pPlus_eq_of_lgt2 hlgt2]; exact hk1) hkv
    have hw_eq : st.wNext k = sys.w k := by simp [thm73Setting.wNext, hkv.ne]
    have hu_eq : st.useImNext k = sys.useIm k := by simp [thm73Setting.useImNext, hkv.ne]
    have hs_eq : st.sFull k = st.s k := by simp [thm73Setting.sFull, hkv.ne]
    have hwt_v : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((sys.w k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1 := by
      simpa only [hw_eq, st.pPlus_eq_of_lgt2 hlgt2] using h16.2.2.2.1.2
    have htail_eq := (hs0_eval_word k (sys.w k) hkv.le (sys.cl_xi_len k hk1 hkv)
      (sys.cl_xi_alpha k hk1 hkv) (sys.cl_xi_beta k hk1 hkv)
      (sys.cl_xi_gamma k hk1 hkv).1 hwt_v).2 z hz
    have hreal_tail : C84.Word.realize st.LSharp (sys.w k).tail =
        C84.Word.realize st.LPrime (sys.w k).tail := by
      refine tr_realize_congr_of_lt st.LSharp st.LPrime fun x hx => ?_
      have hx_lt : x.1.val < v :=
        lt_of_le_of_lt ((sys.cl_xi_alpha k hk1 hkv).2 x (List.mem_of_mem_tail hx)).2 hkv
      simp [thm73Setting.LSharp, sharpFieldOf, hx_lt.ne]
    have hwU : st.G (st.DeltaKappa z) ∈ st.U_θ := hΔ_maps hz
    have hw_unit : st.G (st.DeltaKappa z) ∈ unitPolydisc n := st.hU_θ_sub hwU
    rw [hw_eq, hu_eq, htail_eq, hreal_tail, tr_realPartChoice_ofReal_mul]
    change Real.rpow st.κ (-(1 / st.tildeWeight k)) * st.sFull k (st.G (st.DeltaKappa z)) = _
    rw [hs_eq]
    congr 1
    exact st.hS6_xii k hk1 hkv (st.G (st.DeltaKappa z)) hw_unit
  -- Step 19 ((xii), new r̂_{v+1} for ℓ > 2).
  have step19 :
      2 < st.ell → ∀ z ∈ polydiscR n R,
        st.rHat st.vIdx z =
          C84.realPartChoice (st.useImNext st.vIdx)
            (C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (C84.Word.realize st.LHat (st.wNext st.vIdx).tail) z) := by
    intro hlgt2 z hz
    have h17 := step17 hlgt2
    have hw_eq : st.wNext st.vIdx = st.w_θ := by simp [thm73Setting.wNext, thm73Setting.vIdx]
    have hu_eq : st.useImNext st.vIdx = st.useIm_θ := by
      simp [thm73Setting.useImNext, thm73Setting.vIdx]
    have hs_eq : st.sFull st.vIdx = st.sNext := by
      simp [thm73Setting.sFull, thm73Setting.vIdx]
    have hwt_v : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ st.vIdx then
        (st.w_θ.countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1 := by
      simpa only [hw_eq, st.pPlus_eq_of_lgt2 hlgt2] using h17.2.2.2.1.2
    have htail_eq := (hs0_eval_word st.vIdx st.w_θ le_rfl hlgt2 st.hw_θ_range st.hw_θ_ord
      st.hw_θ_wt.1 hwt_v).2 z hz
    rw [hw_eq, hu_eq, htail_eq, tr_realPartChoice_ofReal_mul]
    change Real.rpow st.κ (-(1 / st.tildeWeight st.vIdx)) *
      st.sFull st.vIdx (st.G (st.DeltaKappa z)) = _
    rw [hs_eq]
    rfl
  -- Step 20 (Lengths and assembly of clauses (xi), (xii)).
  have step20 :
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        3 ≤ (st.wNext k).length) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        (st.wNext k).IsRangeWord (st.pPlus + 1) k.val) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        (st.wNext k).IsOrdered) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        1 ≤ (st.wNext k).countIdx k ∧
        (∑ μ : Fin n, if st.pPlus + 1 ≤ μ.val ∧ μ ≤ k then
            ((st.wNext k).countIdx μ : ℝ) / st.Λ_ext.getD μ.val 0 else 0) = 1) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 →
        c_xi_tr ≤
          ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
            (C84.Word.realize st.LHat (st.wNext k)) 0‖ ∧
        ‖C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
          (C84.Word.realize st.LHat (st.wNext k)) 0‖ ≤ C_xi_tr) ∧
      (∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ∀ z ∈ polydiscR n R,
        st.rHat k z =
          C84.realPartChoice (st.useImNext k)
            (C84.evalListDdbar (cplx (st.rHat ⟨0, S.n_pos⟩))
              (C84.Word.realize st.LHat (st.wNext k).tail) z)) := by
    have hv_case : ∀ k : Fin n, st.pPlus + 1 ≤ k.val → k.val < v + 1 → ¬ k.val < v →
        k = st.vIdx ∧ 2 < st.ell := by
      intro k hk1 hkv hnk
      have hk_eq : k = st.vIdx := Fin.ext (by simp [thm73Setting.vIdx]; omega)
      have hlgt2 : 2 < st.ell := by
        by_contra hne
        have hl2 : st.ell = 2 := le_antisymm (not_lt.mp hne) st.two_le_ell
        have hv_eq := (st.h_l2_lam hl2).2
        rw [st.pPlus_eq_of_l2 hl2] at hk1
        omega
      exact ⟨hk_eq, hlgt2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hkv
      by_cases hlt : k.val < v
      · exact (step16 k hk1 hlt).1
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact (step17 hlgt2).1
    · intro k hk1 hkv
      by_cases hlt : k.val < v
      · exact (step16 k hk1 hlt).2.1
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact (step17 hlgt2).2.1
    · intro k hk1 hkv
      by_cases hlt : k.val < v
      · exact (step16 k hk1 hlt).2.2.1
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact (step17 hlgt2).2.2.1
    · intro k hk1 hkv
      by_cases hlt : k.val < v
      · exact (step16 k hk1 hlt).2.2.2.1
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact (step17 hlgt2).2.2.2.1
    · intro k hk1 hkv
      by_cases hlt : k.val < v
      · exact (step16 k hk1 hlt).2.2.2.2
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact (step17 hlgt2).2.2.2.2
    · intro k hk1 hkv z hz
      by_cases hlt : k.val < v
      · exact step18 k hk1 hlt z hz
      · obtain ⟨rfl, hlgt2⟩ := hv_case k hk1 hkv hlt
        exact step19 hlgt2 z hz
  exact ⟨step6.1, step10.1, step11.1,
    ⟨R₁_hat, step6.2.1, step6.2.2.1, step6.2.2.2.1, step6.2.2.2.2.1,
      step6.2.2.2.2.2.1, step6.2.2.2.2.2.2.1, step6.2.2.2.2.2.2.2, step7.2.1⟩,
    ⟨Rk_hat, step10.2.1, step10.2.2.1, step10.2.2.2.1, step10.2.2.2.2, step7.2.2⟩,
    step11.2, step15, ⟨step12, step13⟩, step20⟩

end Catlin.C87.W7b

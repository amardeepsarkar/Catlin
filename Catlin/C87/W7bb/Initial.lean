import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bb.NormalPureJet
import Catlin.C87.W7bb.TailDisc
import Catlin.C87.W7a3.DilationEquivariance
import Catlin.Cited.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

private noncomputable def initialNormalPureJetCgen (n T : ℕ) (A M : ℝ) : ℝ :=
  if h : 1 ≤ T then (normalPureJet n T h).choose A M else 1

private theorem initialNormalPureJetCgen_pos (n T : ℕ) (A M : ℝ) :
    0 < initialNormalPureJetCgen n T A M := by
  unfold initialNormalPureJetCgen
  split_ifs with h
  · exact (normalPureJet n T h).choose_spec.choose_spec.1 A M
  · exact zero_lt_one

private noncomputable def initialPackage (n T : ℕ) (r₀ c_dz1 : ℝ) (r_norm : ℕ → ℝ) :
    ConstPackage :=
  let A₀ : ℝ := if 0 < c_dz1 then c_dz1⁻¹ else 1
  let M₀ : ℝ := max (r_norm T) 1
  let C_np : ℝ := initialNormalPureJetCgen n T A₀ M₀
  let B_np : ℝ := max C_np 1
  let B_m : ℕ → ℝ := fun k =>
    (Catlin.Cited.faaDiBrunoBound n k : ℝ) ^ 2 * max (r_norm k) 0 * B_np ^ k
  let C_m : ℕ → ℝ := fun m => 4 * (max n 1 : ℝ) * B_m 1 + B_m m + 5
  let C_iii_val : ℝ := max 1 (max A₀ C_np)
  let c_iii_val : ℝ := (max (r_norm 1) 1)⁻¹
  let c_Pi_val : ℝ := if 0 < r₀ then min r₀ 1 else 1
  { B :=
      { C := C_m
        C_pos := fun m => by
          have hB_nn : ∀ k : ℕ, 0 ≤ B_m k := fun k =>
            mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))
              (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) k)
          have h1 : 0 ≤ 4 * (max n 1 : ℝ) * B_m 1 := by positivity
          have hm : 0 ≤ B_m m := hB_nn m
          dsimp [C_m]
          linarith
        C_iii := C_iii_val
        c_iii := c_iii_val
        C_ord := 1
        C_x := 1
        c_viii := 1
        C_viii := 1
        c_xi := 1
        C_xi := 1
        one_le_C_iii := le_max_left _ _
        c_iii_pos := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        c_iii_le_one := inv_le_one_of_one_le₀ (le_max_right _ _)
        one_le_C_ord := le_rfl
        one_le_C_x := le_rfl
        c_viii_pos := zero_lt_one
        c_viii_le_one := le_rfl
        one_le_C_viii := le_rfl
        c_xi_pos := zero_lt_one
        c_xi_le_one := le_rfl
        one_le_C_xi := le_rfl }
    hCx := rfl
    c_Pi := c_Pi_val
    c_Pi_pos := by
      dsimp [c_Pi_val]
      split_ifs with h
      · exact lt_min h zero_lt_one
      · exact zero_lt_one
    c_Pi_le_one := by
      dsimp [c_Pi_val]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    c_piv := 1
    c_piv_pos := zero_lt_one }

private theorem wirt_zero_fn_pt {n : ℕ} (α β : Fin n → ℕ) (x : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) x = 0 := by
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) x
  simpa using h

private theorem wirt_const_eq_zero_of_ne_zero {n : ℕ} {α β : Fin n → ℕ}
    (h : α ≠ 0 ∨ β ≠ 0) (c : ℂ) (x : Cn n) :
    wirt α β (fun _ : Cn n => c) x = 0 := by
  have exists_pos : ∀ {γ : Fin n → ℕ}, γ ≠ 0 → ∃ l : Fin n, 1 ≤ γ l := by
    intro γ hγ
    by_contra hall
    push Not at hall
    apply hγ
    funext l
    exact Nat.lt_one_iff.mp (hall l)
  rcases h with hα | hβ
  · obtain ⟨l, hl⟩ := exists_pos hα
    let α' : Fin n → ℕ := fun i => if i = l then α l - 1 else α i
    have heq : α' + Pi.single l 1 = α := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [α']; omega
      · simp [α', hi]
    rw [← heq, ← wirt_dz l α' β (SmoothNear.const c x)]
    have hdz : dz l (fun _ : Cn n => c) = fun _ => 0 :=
      funext fun y => dzDir_const (Cn.e l) c y
    rw [hdz, wirt_zero_fn_pt]
  · obtain ⟨l, hl⟩ := exists_pos hβ
    let β' : Fin n → ℕ := fun i => if i = l then β l - 1 else β i
    have heq : β' + Pi.single l 1 = β := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [β']; omega
      · simp [β', hi]
    rw [← heq, ← wirt_dzbar l α β' (SmoothNear.const c x)]
    have hdz : dzbar l (fun _ : Cn n => c) = fun _ => 0 :=
      funext fun y => dzbarDir_const (Cn.e l) c y
    rw [hdz, wirt_zero_fn_pt]

private theorem two_re_eq_add_conj_pt (w : ℂ) :
    2 * (w.re : ℂ) = w + conj w := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem contDiff_coord_pt {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => z k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff

private theorem contDiff_conj_coord_pt {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => conj (z k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord_pt k)

private theorem contDiff_two_re_pt {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun z : Cn n => 2 * ((z k).re : ℂ)) := by
  have heq : (fun z : Cn n => 2 * ((z k).re : ℂ)) =
      (fun z => z k) + (fun z => conj (z k)) :=
    funext fun z => two_re_eq_add_conj_pt (z k)
  rw [heq]
  exact (contDiff_coord_pt k).add (contDiff_conj_coord_pt k)

private theorem dz_two_re_pt {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj_pt (w k)
  have hdz_conj : dz j (fun w : Cn n => conj (w k)) z = 0 := by
    rw [← conj_dzbar j (fun w => w k) z, dzbar_coord, map_zero]
  rw [heq, dz_add j ((contDiff_coord_pt k).differentiable (by simp) z)
    ((contDiff_conj_coord_pt k).differentiable (by simp) z), dz_coord, hdz_conj, add_zero]

private theorem dzbar_two_re_pt {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => 2 * ((w k).re : ℂ)) z = if k = j then 1 else 0 := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) :=
    funext fun w => two_re_eq_add_conj_pt (w k)
  have hdzbar_conj : dzbar j (fun w : Cn n => conj (w k)) z = if k = j then 1 else 0 := by
    rw [← conj_dz j (fun w => w k) z, dz_coord]
    split_ifs <;> simp
  rw [heq, dzbar_add j ((contDiff_coord_pt k).differentiable (by simp) z)
    ((contDiff_conj_coord_pt k).differentiable (by simp) z), dzbar_coord, hdzbar_conj, zero_add]

private theorem wirt_two_re_hol_zero_pt {n : ℕ} (k : Fin n) (α : Fin n → ℕ)
    (hαk : α k = 0) (hα1 : 1 ≤ midxAbs α) (x : Cn n) :
    wirt α 0 (fun w : Cn n => 2 * ((w k).re : ℂ)) x = 0 := by
  have hex : ∃ l : Fin n, 1 ≤ α l := by
    by_contra h
    push Not at h
    have h0 : midxAbs α = 0 := Finset.sum_eq_zero fun l _ => Nat.lt_one_iff.mp (h l)
    omega
  obtain ⟨l, hl⟩ := hex
  have hlk : l ≠ k := fun heq => by subst heq; omega
  let α' : Fin n → ℕ := fun i => if i = l then α l - 1 else α i
  have heq : α' + Pi.single l 1 = α := by
    funext i
    by_cases hi : i = l
    · subst hi; simp [α']; omega
    · simp [α', hi]
  rw [← heq, ← wirt_dz l α' 0 (SmoothNear.of_contDiff (contDiff_two_re_pt k) x)]
  have hdz : dz l (fun w : Cn n => 2 * ((w k).re : ℂ)) = fun _ => 0 := by
    funext w
    rw [dz_two_re_pt, ite_eq_right_iff]
    intro h
    exact (hlk h.symm).elim
  rw [hdz, wirt_zero_fn_pt]

private theorem norm_wirt_two_re_le_one_pt {n : ℕ} (k : Fin n) {α β : Fin n → ℕ}
    (hord : 1 ≤ midxAbs α + midxAbs β) (x : Cn n) :
    ‖wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) x‖ ≤ 1 := by
  have hsm : SmoothNear (fun w : Cn n => 2 * ((w k).re : ℂ)) x :=
    SmoothNear.of_contDiff (contDiff_two_re_pt k) x
  by_cases hα : α = 0
  · subst hα
    have hβ1 : 1 ≤ midxAbs β := by simpa using hord
    have hex : ∃ l : Fin n, 1 ≤ β l := by
      by_contra h
      push Not at h
      have h0 : midxAbs β = 0 := Finset.sum_eq_zero fun l _ => Nat.lt_one_iff.mp (h l)
      omega
    obtain ⟨l, hl⟩ := hex
    let β' : Fin n → ℕ := fun i => if i = l then β l - 1 else β i
    have heq : β' + Pi.single l 1 = β := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [β']; omega
      · simp [β', hi]
    rw [← heq, ← wirt_dzbar l 0 β' hsm]
    have hdzbar : dzbar l (fun w : Cn n => 2 * ((w k).re : ℂ)) =
        fun _ => if k = l then (1 : ℂ) else 0 :=
      funext fun w => dzbar_two_re_pt l k w
    rw [hdzbar]
    by_cases hβ' : β' = 0
    · rw [hβ', wirt_zero]
      split_ifs <;> norm_num
    · rw [wirt_const_eq_zero_of_ne_zero (Or.inr hβ'), norm_zero]
      exact zero_le_one
  · have hex : ∃ l : Fin n, 1 ≤ α l := by
      by_contra h
      push Not at h
      apply hα
      funext l
      exact Nat.lt_one_iff.mp (h l)
    obtain ⟨l, hl⟩ := hex
    let α' : Fin n → ℕ := fun i => if i = l then α l - 1 else α i
    have heq : α' + Pi.single l 1 = α := by
      funext i
      by_cases hi : i = l
      · subst hi; simp [α']; omega
      · simp [α', hi]
    rw [← heq, ← wirt_dz l α' β hsm]
    have hdz : dz l (fun w : Cn n => 2 * ((w k).re : ℂ)) =
        fun _ => if k = l then (1 : ℂ) else 0 :=
      funext fun w => dz_two_re_pt l k w
    rw [hdz]
    by_cases hother : α' ≠ 0 ∨ β ≠ 0
    · rw [wirt_const_eq_zero_of_ne_zero hother, norm_zero]
      exact zero_le_one
    · push Not at hother
      rw [hother.1, hother.2, wirt_zero]
      split_ifs <;> norm_num

private theorem wirt_comp_add_left_pt {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) (z₀ w : Cn n) :
    wirt α β (fun x => f (z₀ + x)) w = wirt α β f (z₀ + w) := by
  have hdz : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzDir v (fun x => g (z₀ + x)) = fun x => dzDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzDir, fderiv_comp_add_left]
  have hdzb : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzbarDir v (fun x => g (z₀ + x)) = fun x => dzbarDir v g (z₀ + x) := by
    intro v g
    funext x
    simp [dzbarDir, fderiv_comp_add_left]
  have hiter : ∀ (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (v : Cn n) (k : ℕ) (g : Cn n → ℂ),
      (D v)^[k] (fun x => g (z₀ + x)) = fun x => (D v)^[k] g (z₀ + x) := by
    intro D hD v k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply' (D v) k, ih g, hD v ((D v)^[k] g)]
      funext x
      rw [Function.iterate_succ_apply' (D v) k]
  have hfold : ∀ (l : _root_.List (Fin n)) (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (γ : Fin n → ℕ) (g : Cn n → ℂ),
      l.foldr (fun j h => (D (Cn.e j))^[γ j] h) (fun x => g (z₀ + x)) =
        fun x => l.foldr (fun j h => (D (Cn.e j))^[γ j] h) g (z₀ + x) := by
    intro l D hD γ g
    induction l with
    | nil => rfl
    | cons a tail ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact hiter D hD (Cn.e a) (γ a) _
  change (List.finRange n).foldr (fun j h => (dzDir (Cn.e j))^[α j] h)
    ((List.finRange n).foldr (fun j h => (dzbarDir (Cn.e j))^[β j] h) (fun x => f (z₀ + x))) w =
      wirt α β f (z₀ + w)
  rw [hfold (List.finRange n) dzbarDir hdzb β f, hfold (List.finRange n) dzDir hdz α _]
  rfl

private theorem fderiv_eq_zero_of_dz_cplx_eq_zero {n : ℕ} {f : Cn n → ℝ} {x : Cn n}
    (hdz : ∀ j : Fin n, dz j (cplx f) x = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hdzbar : ∀ j : Fin n, dzbar j (cplx f) x = 0 := by
    intro j
    have hc := conj_dz j (cplx f) x
    have hc_eq : (fun y : Cn n => conj (cplx f y)) = cplx f := by
      funext y
      simp [cplx]
    rw [hc_eq] at hc
    rw [← hc, hdz j, map_zero]
  have hofReal : (fderiv ℝ f x v : ℂ) = fderiv ℝ (cplx f) x v := by
    by_cases hf : DifferentiableAt ℝ f x
    · have hcomp : fderiv ℝ (cplx f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
      rw [hcomp]
      rfl
    · have hcplx : ¬ DifferentiableAt ℝ (cplx f) x := by
        intro hcd
        apply hf
        have hre : f = Complex.reCLM ∘ cplx f := by
          funext y
          simp [cplx]
        rw [hre]
        exact Complex.reCLM.differentiableAt.comp x hcd
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcplx]
      simp
  have hsum : fderiv ℝ (cplx f) x v = 0 := by
    rw [← dzDir_add_dzbarDir v (cplx f) x, dzDir_eq_sum, dzbarDir_eq_sum]
    simp [hdz, hdzbar]
  rw [hsum] at hofReal
  exact Complex.ofReal_eq_zero.mp hofReal

private theorem holJacMatrix_comp_pt {n : ℕ} {F G : Cn n → Cn n} {z : Cn n}
    (hF : DifferentiableAt ℂ F (G z)) (hG : DifferentiableAt ℂ G z) :
    Catlin.holJacMatrix (F ∘ G) z =
      Catlin.holJacMatrix F (G z) * Catlin.holJacMatrix G z := by
  rw [← clmMatrix_fderiv_eq_holJacMatrix (hF.comp z hG),
    fderiv_comp z hF hG, clmMatrix_comp,
    clmMatrix_fderiv_eq_holJacMatrix hF, clmMatrix_fderiv_eq_holJacMatrix hG]

private theorem det_holJacMatrix_diag_pt {n : ℕ} (c : Fin n → ℂ) (w : Cn n) :
    (Catlin.holJacMatrix (fun z : Cn n => Cn.mk fun j => c j * z j) w).det = ∏ j : Fin n, c j := by
  have hmat : Catlin.holJacMatrix (fun z : Cn n => Cn.mk fun j => c j * z j) w =
      Matrix.diagonal c := by
    ext i j
    simp only [holJacMatrix_apply, dz_const_mul, dz_coord, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.det_diagonal]

private theorem det_holJacMatrix_add_const_pt {n : ℕ} (z₀ w : Cn n) :
    (Catlin.holJacMatrix (fun u : Cn n => z₀ + u) w).det = 1 := by
  have hmat : Catlin.holJacMatrix (fun u : Cn n => z₀ + u) w = 1 := by
    ext i j
    have hfn : (fun u : Cn n => (z₀ + u) i) = (fun _ => z₀ i) + (fun u => u i) := by
      funext u; simp
    change dz j (fun u : Cn n => (z₀ + u) i) w = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    have hsum : dz j ((fun _ => z₀ i) + (fun u : Cn n => u i)) w =
        dz j (fun _ : Cn n => z₀ i) w + dz j (fun u : Cn n => u i) w :=
      dz_add j (differentiableAt_const (z₀ i))
        ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt.restrictScalars ℝ)
    rw [hfn, hsum]
    change dzDir (Cn.e j) (fun _ : Cn n => z₀ i) w + dz j (fun u : Cn n => u i) w = _
    rw [dzDir_const, dz_coord, zero_add, Matrix.one_apply]
  rw [hmat, Matrix.det_one]

private theorem det_holJacMatrix_coordShear_pt {n : ℕ} (k : Fin n) (a : ℂ) {h : Cn n → ℂ}
    (hh_poly : IsHolPolyFn h)
    (hh_strict : ∀ z w : Cn n, (∀ i : Fin n, k.val < i.val → z i = w i) → h z = h w)
    (w : Cn n) :
    (Catlin.holJacMatrix (coordShear k a h) w).det = a := by
  let N := Catlin.holJacMatrix (coordShear k a h) w
  have hdz_h : ∀ (j : Fin n), j.val ≤ k.val → ∀ x : Cn n, dz j h x = 0 := by
    intro j hj x
    refine congrFun (Catlin.dz_eq_zero_of_indep fun y c => hh_strict _ _ fun i hi => ?_) x
    have hij : i ≠ j := fun heq => by subst heq; omega
    simp [hij]
  have hN_ne : ∀ (i j : Fin n), i ≠ k → N i j = if i = j then 1 else 0 := by
    intro i j hik
    have hfn : (fun u : Cn n => coordShear k a h u i) = fun u => u i :=
      funext fun u => coordShear_apply_ne hik a h u
    change dz j (fun u => coordShear k a h u i) w = _
    rw [hfn, dz_coord]
  have hN_k_le : ∀ (j : Fin n), j.val ≤ k.val → N k j = if k = j then a else 0 := by
    intro j hj
    have hfn : (fun u : Cn n => coordShear k a h u k) = (fun u => a * u k) + h := by
      funext u; exact coordShear_apply_self k a h u
    change dz j (fun u => coordShear k a h u k) w = _
    have h1 : DifferentiableAt ℝ (fun u : Cn n => a * u k) w :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.const_mul a
    have h2 : DifferentiableAt ℝ h w := (hh_poly.differentiable w).restrictScalars ℝ
    rw [hfn, dz_add j h1 h2, dz_const_mul, dz_coord, hdz_h j hj w, add_zero]
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj]
  have hupper : ∀ (i j : Fin n), j < i → N i j = 0 := by
    intro i j hji
    by_cases hik : i = k
    · subst hik
      have hj_le : j.val ≤ i.val := Nat.le_of_lt hji
      rw [hN_k_le j hj_le]
      simp [hji.ne']
    · rw [hN_ne i j hik]
      simp [hji.ne']
  have hdet := Matrix.det_of_isUpperTriangular (M := N) hupper
  have hdiag : (∏ i : Fin n, N i i) = a := by
    rw [Finset.prod_eq_single k]
    · rw [hN_k_le k le_rfl]
      simp
    · intro i _ hik
      rw [hN_ne i i hik]
      simp
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem
  exact hdet.trans hdiag

private theorem wirt_coord_higher_zero_pt {n : ℕ} {ν : Fin n → ℕ}
    (hν : 2 ≤ midxAbs ν) (r : Fin n) (z : Cn n) :
    wirt ν 0 (fun w : Cn n => w r) z = 0 := by
  have hex1 : ∃ l : Fin n, 1 ≤ ν l := by
    by_contra h
    push Not at h
    have h0 : midxAbs ν = 0 := Finset.sum_eq_zero fun l _ => Nat.lt_one_iff.mp (h l)
    omega
  obtain ⟨l, hl⟩ := hex1
  let ν' : Fin n → ℕ := fun i => if i = l then ν l - 1 else ν i
  have heq1 : ν' + Pi.single l 1 = ν := by
    funext i
    by_cases hi : i = l
    · subst hi; simp [ν']; omega
    · simp [ν', hi]
  have hν'_ne : ν' ≠ 0 := by
    intro h0
    have hsum : midxAbs ν = midxAbs ν' + 1 := by
      rw [← heq1]
      simp [midxAbs, Pi.add_apply, Finset.sum_add_distrib]
    rw [h0, midxAbs_zero] at hsum
    omega
  rw [← heq1, ← wirt_dz l ν' 0 (SmoothNear.of_contDiff (contDiff_coord_pt r) z)]
  have hdz : dz l (fun w : Cn n => w r) = fun _ => if r = l then (1 : ℂ) else 0 :=
    funext fun w => dz_coord l r w
  rw [hdz, wirt_const_eq_zero_of_ne_zero (Or.inl hν'_ne)]

/-- [c87:aux:W7b-initial] Construction of the initial tracked approximate boundary system `ℬ_1 = {r_1}` of rank `0`, dimension `1`, and multitype `Λ_1 = (1)` on `P_2` at `z₀' ∈ Ū₁ ∩ bΩ` (with Clause `(iv)` on `V ∩ bΩ`). -/
theorem initial :
    ∃ K₁_fn : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ConstPackage,
      ∀ {n : ℕ} (S : standing n) (st3 : Stage3Data S),
        let K₁ : ConstPackage := K₁_fn n S.T st3.r₀ st3.c_dz1 st3.r_norm
        (∃ δ_init_core : ℝ, 0 < δ_init_core ∧
          IsInitialStage4At S st3 K₁ δ_init_core ∧
          ∀ {z₀' : Cn n} (hz₀' : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω)
            {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
            δ₀ ≤ δ_init_core →
            δ₀ ≤ st3.r₀ ^ 4 →
            ∃ pre : PreTrackedNoIvX 2
                (S.toStandingData hδ₀_pos hδ₀_lt z₀' (st3.closedBall_U₁_sub hz₀'.1) hz₀'.2)
                K₁ 0 1,
              pre.SatisfiesX ∧
              pre.Λ = [1] ∧
              pre.ψ = st3.ψ₁ z₀' ∧
              pre.ψInv = st3.ψ₁Inv z₀' ∧
              pre.κ = st3.r₀ ∧
              pre.M = (fun _ => st3.r₀) ∧
              pre.rSys ⟨0, S.n_pos⟩ = (fun ζ => st3.r₀⁻¹ * S.r (st3.ψ₁ z₀' ζ))) ∧
        (∀ (st6 : ConstantOrderUpToStage6 S),
          st6.toStage3Data = st3 →
          K₁.Dominates st6.KStarAll →
          ∃ δ_init : ℝ, 0 < δ_init ∧
            ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
              δ₀ ≤ δ_init →
              ∀ {z₀' : Cn n} (hzV : z₀' ∈ st6.V) (hzf : z₀' ∈ frontier S.Ω),
                ∃ sys₁ : Tracked 2 (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf) K₁ 0 1,
                  sys₁.Λ = [1] ∧
                  sys₁.ψ = st3.ψ₁ z₀' ∧
                  sys₁.ψInv = st3.ψ₁Inv z₀' ∧
                  sys₁.κ = st3.r₀ ∧
                  sys₁.M = (fun _ => st3.r₀) ∧
                  sys₁.rSys ⟨0, S.n_pos⟩ = (fun ζ => st3.r₀⁻¹ * S.r (st3.ψ₁ z₀' ζ))) := by
  refine ⟨initialPackage, ?_⟩
  intro n S st3
  dsimp only
  set K₁ : ConstPackage := initialPackage n S.T st3.r₀ st3.c_dz1 st3.r_norm
  have hpart1 :
      ∀ {z₀' : Cn n} (hz₀' : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω)
        {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
        δ₀ ≤ st3.r₀ ^ 4 →
        ∃ pre : PreTrackedNoIvX 2
            (S.toStandingData hδ₀_pos hδ₀_lt z₀' (st3.closedBall_U₁_sub hz₀'.1) hz₀'.2)
            K₁ 0 1,
          pre.SatisfiesX ∧
          pre.Λ = [1] ∧
          pre.ψ = st3.ψ₁ z₀' ∧
          pre.ψInv = st3.ψ₁Inv z₀' ∧
          pre.κ = st3.r₀ ∧
          pre.M = (fun _ => st3.r₀) ∧
          pre.rSys ⟨0, S.n_pos⟩ = (fun ζ => st3.r₀⁻¹ * S.r (st3.ψ₁ z₀' ζ)) ∧
          dz ⟨0, S.n_pos⟩ (cplx (pre.rSys ⟨0, S.n_pos⟩)) 0 = 1 := by
    intro z₀' hz₀' δ₀ hδ₀_pos hδ₀_lt hδ₀_le_r0
    let S_pt : StandingData n :=
      S.toStandingData hδ₀_pos hδ₀_lt z₀' (st3.closedBall_U₁_sub hz₀'.1) hz₀'.2
    let r₁ : Cn n → ℝ := fun ζ => st3.r₀⁻¹ * S.r (st3.ψ₁ z₀' ζ)
    let R₁ : Cn n → ℝ := fun ζ => r₁ ζ - 2 * (ζ ⟨0, S.n_pos⟩).re
    let a : ℂ := dz ⟨0, S.n_pos⟩ (cplx S.r) z₀'
    let h_poly : Cn n → ℂ := st3.initShearPoly z₀'
    let χ : Cn n → Cn n := coordShear ⟨0, S.n_pos⟩ a⁻¹ h_poly
    let Φ_dil : Cn n → Cn n := fun ζ => Cn.mk fun j => (st3.r₀ : ℂ) * ζ j
    have hΦ_dil_eq : ∀ ζ : Cn n, Φ_dil ζ = (st3.r₀ : ℂ) • ζ := by
      intro ζ; apply Cn.ext; intro j; simp [Φ_dil]
    have ha_ne : a ≠ 0 := st3.dz1_ne_zero hz₀'.1
    have htail_lt : ∀ z w : Cn n, (∀ i : Fin n, ⟨0, S.n_pos⟩ < i → z i = w i) →
        h_poly z = h_poly w :=
      fun z w hzw => st3.h_initShear_tail z₀' hz₀' z w fun i hi =>
        hzw i (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
    have hχ_adm := AdmissibleMap.coordShear ⟨0, S.n_pos⟩ (inv_ne_zero ha_ne)
      (st3.h_initShear_poly z₀' hz₀') (st3.h_initShear_zero z₀' hz₀') htail_lt
    -- Step 1: ψ₁ is a polynomial automorphism, ψ₁(0) = z₀', ψ₁(P̄_2) ⊆ U₀, and ψ₁⁻¹ is its inverse
    have step1 :
        IsPolyAutomorphism (st3.ψ₁ z₀') ∧
        st3.ψ₁ z₀' 0 = z₀' ∧
        Set.MapsTo (st3.ψ₁ z₀') (closedPolydiscR n 2) S.U₀ ∧
        Function.LeftInverse (st3.ψ₁Inv z₀') (st3.ψ₁ z₀') ∧
        Function.RightInverse (st3.ψ₁Inv z₀') (st3.ψ₁ z₀') ∧
        IsHolPolyMap (st3.ψ₁Inv z₀') :=
      ⟨st3.isPolyAutomorphism_ψ₁ hz₀', st3.ψ₁_zero hz₀', st3.ψ₁_mapsTo hz₀',
        st3.leftInverse_ψ₁Inv hz₀', st3.rightInverse_ψ₁Inv hz₀', st3.isHolPolyMap_ψ₁Inv hz₀'⟩
    have hψ_maps_P2 : Set.MapsTo (st3.ψ₁ z₀') (polydiscR n 2) S.U₀ :=
      step1.2.2.1.mono_left (polydiscR_subset_closedPolydiscR 2)
    have hψ_cd : ContDiff ℝ ∞ (st3.ψ₁ z₀') := step1.1.contDiff
    have hr_cd : ContDiffOn ℝ ∞ S.r S.U₀ := S.isDefiningOn.smooth
    have hr_z0 : S.r z₀' = 0 := S_pt.r_z₀'_eq_zero
    -- Step 2: Clause (v) with p = 0 and smoothness on P_2
    have hr1_smooth : ContDiffOn ℝ ∞ r₁ (polydiscR n 2) :=
      (hr_cd.comp hψ_cd.contDiffOn hψ_maps_P2).const_smul st3.r₀⁻¹
    have hR1_smooth : ContDiffOn ℝ ∞ R₁ (polydiscR n 2) := by
      have hre_cd : ContDiff ℝ ∞ (fun ζ : Cn n => 2 * (ζ ⟨0, S.n_pos⟩).re) :=
        contDiff_const.mul
          (Complex.reCLM.comp
            ((EuclideanSpace.proj ⟨0, S.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff
      exact hr1_smooth.sub hre_cd.contDiffOn
    let f_trans : Cn n → ℝ := fun u => S.r (z₀' + u)
    let g_shear : Cn n → ℝ := fun u => S.r (z₀' + χ u)
    have hf_trans_cd : ContDiffAt ℝ (S.T + 1 : ℕ) f_trans 0 := by
      have h0 : z₀' + (0 : Cn n) ∈ S_pt.U₀ := by rw [add_zero]; exact S_pt.z₀'_mem_U₀
      have hadd_cd : ContDiffAt ℝ ∞ (fun u : Cn n => z₀' + u) 0 :=
        (contDiff_const.add contDiff_id).contDiffAt
      have hr_at : ContDiffAt ℝ ∞ S.r (z₀' + 0) :=
        hr_cd.contDiffAt (S_pt.isOpen_U₀.mem_nhds h0)
      exact (hr_at.comp 0 hadd_cd).of_le (by simp)
    have hdz_f_trans : dz ⟨0, S.n_pos⟩ (cplx f_trans) 0 = a := by
      have hc : cplx f_trans = fun u => cplx S.r (z₀' + u) := rfl
      rw [← wirt_unitMidx_left ⟨0, S.n_pos⟩, hc, wirt_comp_add_left_pt, add_zero, wirt_unitMidx_left]
    have hdz_f_ne : dz ⟨0, S.n_pos⟩ (cplx f_trans) 0 ≠ 0 := by
      rw [hdz_f_trans]; exact ha_ne
    have hnp := ((normalPureJet n S.T S.one_le_T).choose_spec.choose_spec.2.2
      hf_trans_cd hdz_f_ne).2 h_poly (st3.h_initShear_poly z₀' hz₀') (st3.h_initShear_zero z₀' hz₀')
      htail_lt (st3.h_initShear_deg z₀' hz₀') (by
        have heq : f_trans ∘ coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx f_trans) 0)⁻¹ h_poly =
            g_shear := by
          funext u; simp [f_trans, g_shear, χ, hdz_f_trans]
        rw [heq]
        exact st3.h_initShear_pj z₀' hz₀')
    have hdz_g : dz ⟨0, S.n_pos⟩ (cplx g_shear) 0 = 1 := by
      have heq : f_trans ∘ coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx f_trans) 0)⁻¹ h_poly =
          g_shear := by
        funext u; simp [f_trans, g_shear, χ, hdz_f_trans]
      simpa [heq] using hnp.2.1.1
    let U_g : Set (Cn n) := (fun u : Cn n => z₀' + χ u) ⁻¹' S.U₀
    have hU_g_open : IsOpen U_g :=
      S_pt.isOpen_U₀.preimage (continuous_const.add hχ_adm.1.isPolyAutomorphism.continuous)
    have hg_cd : ContDiffOn ℝ ∞ (cplx g_shear) U_g := by
      have hmap : Set.MapsTo (fun u : Cn n => z₀' + χ u) U_g S.U₀ := fun _ hu => hu
      have hcomp_cd : ContDiffOn ℝ ∞ (fun u : Cn n => z₀' + χ u) U_g :=
        (contDiff_const.add hχ_adm.1.isPolyAutomorphism.contDiff).contDiffOn
      exact (hr_cd.cplx).comp hcomp_cd hmap
    have hΦ_maps : Set.MapsTo Φ_dil (polydiscR n 2) U_g := by
      intro ζ hζ
      have h1 : st3.ψ₁ z₀' ζ ∈ S.U₀ := hψ_maps_P2 hζ
      simpa [U_g, Stage3Data.ψ₁, χ, a, h_poly, hΦ_dil_eq] using h1
    have hdil := dilationEquivariance (fun _ : Fin n => st3.r₀_pos)
      (isOpen_polydiscR 2) hU_g_open hg_cd hΦ_maps
    have hr1_eq_dil : ∀ α β : Fin n → ℕ, ∀ ζ ∈ polydiscR n 2,
        wirt α β (cplx r₁) ζ =
          (st3.r₀⁻¹ : ℂ) * ((scaleProd (fun _ => st3.r₀) (α + β) : ℂ) *
            wirt α β (cplx g_shear) (Φ_dil ζ)) := by
      intro α β ζ hζ
      have heq : cplx r₁ = (st3.r₀⁻¹ : ℂ) • (cplx g_shear ∘ Φ_dil) := by
        funext w
        simp [r₁, g_shear, Stage3Data.ψ₁, χ, a, h_poly, hΦ_dil_eq, cplx]
      rw [heq, wirt_smul, Pi.smul_apply, smul_eq_mul, hdil.1 α β ζ hζ]
    have step2 :
        ContDiffOn ℝ ∞ r₁ (polydiscR n 2) ∧
        ContDiffOn ℝ ∞ R₁ (polydiscR n 2) ∧
        r₁ 0 = 0 ∧
        dz ⟨0, S.n_pos⟩ (cplx r₁) 0 = 1 ∧
        SatisfiesPJ S.T ⟨0, S.n_pos⟩ r₁ ∧
        R₁ 0 = 0 ∧
        fderiv ℝ R₁ 0 = 0 ∧
        (∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          wirt α 0 (cplx R₁) 0 = 0) := by
      have hr1_0 : r₁ 0 = 0 := by simp [r₁, step1.2.1, hr_z0]
      have hdz_r1 : dz ⟨0, S.n_pos⟩ (cplx r₁) 0 = 1 := by
        rw [← wirt_unitMidx_left, hr1_eq_dil _ _ 0 (zero_mem_polydiscR (by norm_num))]
        have hΦ0 : Φ_dil 0 = 0 := by apply Cn.ext; intro j; simp [Φ_dil]
        rw [hΦ0, add_zero, scaleProd_unitMidx, wirt_unitMidx_left, hdz_g, mul_one]
        norm_cast
        exact inv_mul_cancel₀ st3.r₀_pos.ne'
      have hPJ_r1 : SatisfiesPJ S.T ⟨0, S.n_pos⟩ r₁ := by
        intro α hα1 hαT hα0
        rw [hr1_eq_dil α 0 0 (zero_mem_polydiscR (by norm_num))]
        have hΦ0 : Φ_dil 0 = 0 := by apply Cn.ext; intro j; simp [Φ_dil]
        rw [hΦ0, add_zero, st3.h_initShear_pj z₀' hz₀' α hα1 hαT hα0]
        simp
      have hR1_0 : R₁ 0 = 0 := by simp [R₁, hr1_0]
      have hR1_a : ∀ α : Fin n → ℕ, α ⟨0, S.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S.T →
          wirt α 0 (cplx R₁) 0 = 0 := by
        intro α hα0 hα1 hαT
        have hsm1 : SmoothNear (cplx r₁) 0 :=
          SmoothNear.of_contDiffOn hr1_smooth.cplx (isOpen_polydiscR 2)
            (zero_mem_polydiscR (by norm_num))
        have hsm2 : SmoothNear (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) 0 :=
          SmoothNear.of_contDiff (contDiff_two_re_pt ⟨0, S.n_pos⟩) 0
        have hc : cplx R₁ = cplx r₁ - (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) := by
          funext w; simp [R₁, cplx]
        rw [hc, wirt_sub α 0 hsm1 hsm2, hPJ_r1 α hα1 hαT (fun i hi => by
          have hi0 : i = ⟨0, S.n_pos⟩ := Fin.ext (Nat.le_zero.mp hi)
          subst hi0; exact hα0), wirt_two_re_hol_zero_pt ⟨0, S.n_pos⟩ α hα0 hα1 0, sub_zero]
      have hR1_df : fderiv ℝ R₁ 0 = 0 := by
        refine fderiv_eq_zero_of_dz_cplx_eq_zero fun j => ?_
        have hsm1 : SmoothNear (cplx r₁) 0 :=
          SmoothNear.of_contDiffOn hr1_smooth.cplx (isOpen_polydiscR 2)
            (zero_mem_polydiscR (by norm_num))
        have hsm2 : SmoothNear (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) 0 :=
          SmoothNear.of_contDiff (contDiff_two_re_pt ⟨0, S.n_pos⟩) 0
        have hc : cplx R₁ = cplx r₁ - (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) := by
          funext w; simp [R₁, cplx]
        rw [hc, ← wirt_unitMidx_left, wirt_sub _ 0 hsm1 hsm2, wirt_unitMidx_left,
          wirt_unitMidx_left, dz_two_re_pt]
        by_cases hj0 : j = ⟨0, S.n_pos⟩
        · subst hj0; rw [hdz_r1]; simp
        · have h0_lt : ⟨0, S.n_pos⟩ < j :=
            Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h))
          have hr1_j : dz j (cplx r₁) 0 = 0 :=
            hPJ_r1.dz_zero_of_gt S.one_le_T h0_lt
          have h0j : (⟨0, S.n_pos⟩ : Fin n) ≠ j := Ne.symm hj0
          simp [hr1_j, h0j]
      exact ⟨hr1_smooth, hR1_smooth, hr1_0, hdz_r1, hPJ_r1, hR1_0, hR1_df, hR1_a⟩
    -- Bounds on χ via normalPureJet
    let A₀ : ℝ := if 0 < st3.c_dz1 then st3.c_dz1⁻¹ else 1
    let M₀ : ℝ := max (st3.r_norm S.T) 1
    let C_np : ℝ := initialNormalPureJetCgen n S.T A₀ M₀
    let B_np : ℝ := max C_np 1
    have hA₀_eq : A₀ = st3.c_dz1⁻¹ := by simp [A₀, st3.hc_dz1_pos]
    have hC_np_eq : C_np = (normalPureJet n S.T S.one_le_T).choose A₀ M₀ := by
      simp [C_np, initialNormalPureJetCgen, S.one_le_T]
    have hCT_χ : CTnorm S.T (closedPolydiscR n 8) χ ≤ C_np := by
      have hA_pos : 0 < A₀ := by rw [hA₀_eq]; exact inv_pos.mpr st3.hc_dz1_pos
      have hA_inv : A₀⁻¹ ≤ ‖dz ⟨0, S.n_pos⟩ (cplx f_trans) 0‖ := by
        rw [hdz_f_trans, hA₀_eq, inv_inv]
        exact st3.h_dz1_ge z₀' hz₀'.1
      have hM_full : fullCTnormScalar S.T {0} (cplx f_trans) ≤ M₀ := by
        unfold fullCTnormScalar
        rw [← NNReal.coe_mk M₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le,
          NNReal.coe_le_coe, Finset.sup_le_iff]
        intro p hp
        rw [Standard.Calculus.mem_biMidxLe] at hp
        apply Real.toNNReal_le_iff_le_coe.mpr
        rw [Set.image_singleton, csSup_singleton]
        have hc : cplx f_trans = fun u => cplx S.r (z₀' + u) := rfl
        rw [hc, wirt_comp_add_left_pt, add_zero]
        exact (st3.hr_norm_bound S.T p.1 p.2 hp z₀'
          (subset_closure (st3.closedBall_U₁_sub hz₀'.1))).trans (le_max_left _ _)
      have hct := hnp.2.2.1 hA_pos hA_inv hM_full
      have heq_χ : coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx f_trans) 0)⁻¹ h_poly = χ := by
        simp [χ, hdz_f_trans]
      rw [heq_χ] at hct
      have hinv_nn : 0 ≤ CTnorm S.T (closedPolydiscR n 8)
          (coordShearInv ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx f_trans) 0)⁻¹ h_poly) :=
        CTnorm_nonneg _ _ _
      rw [hC_np_eq]
      linarith
    have hχ_wirt_bound : ∀ (μ : Fin n → ℕ) (i : Fin n), 1 ≤ midxAbs μ →
        ∀ w ∈ closedPolydiscR n 8, ‖wirt μ 0 (fun y => χ y i) w‖ ≤ B_np := by
      intro μ i hμ1 w hw
      by_cases hμT : midxAbs μ ≤ S.T
      · exact (norm_wirt_le_CTnorm_closedPolydiscR hχ_adm.1.differentiable hμT hw).trans
          (hCT_χ.trans (le_max_left _ _))
      · have hgt : S.T < midxAbs μ := Nat.lt_of_not_ge hμT
        have h2 : 2 ≤ midxAbs μ := by have := S.three_le_T; omega
        have hzero : wirt μ 0 (fun y => χ y i) w = 0 := by
          by_cases hi0 : i = ⟨0, S.n_pos⟩
          · subst hi0
            have hfn : (fun y : Cn n => χ y ⟨0, S.n_pos⟩) =
                (fun y => a⁻¹ * y ⟨0, S.n_pos⟩) + h_poly := by
              funext y; exact coordShear_apply_self ⟨0, S.n_pos⟩ a⁻¹ h_poly y
            have hsm1 : SmoothNear (fun y : Cn n => a⁻¹ * y ⟨0, S.n_pos⟩) w :=
              SmoothNear.of_contDiff
                ((contDiff_coord_pt ⟨0, S.n_pos⟩).const_smul a⁻¹) w
            have hsm2 : SmoothNear h_poly w :=
              SmoothNear.of_contDiff (st3.h_initShear_poly z₀' hz₀').contDiff w
            rw [hfn, wirt_add μ 0 hsm1 hsm2]
            have hcm : wirt μ 0 (fun y : Cn n => a⁻¹ * y ⟨0, S.n_pos⟩) w =
                a⁻¹ * wirt μ 0 (fun y : Cn n => y ⟨0, S.n_pos⟩) w :=
              congrFun (wirt_const_mul μ 0 a⁻¹ (fun y : Cn n => y ⟨0, S.n_pos⟩)) w
            rw [hcm, wirt_coord_higher_zero_pt h2 ⟨0, S.n_pos⟩ w,
              st3.wirt_initShearPoly_eq_zero hz₀' hgt w, mul_zero, zero_add]
          · have hfn : (fun y : Cn n => χ y i) = fun y => y i :=
              funext fun y => coordShear_apply_ne hi0 a⁻¹ h_poly y
            rw [hfn, wirt_coord_higher_zero_pt h2 i w]
        rw [hzero, norm_zero]
        exact le_trans zero_le_one (le_max_right _ _)
    have hχ_dil_wirt : ∀ (μ : Fin n → ℕ) (i : Fin n), 1 ≤ midxAbs μ →
        ∀ ζ ∈ polydiscR n 2, ‖wirt μ 0 (fun y => st3.ψ₁ z₀' y i) ζ‖ ≤ st3.r₀ * B_np := by
      intro μ i hμ1 ζ hζ
      have hμ_ne : μ ≠ 0 := fun h => by simp [h, midxAbs] at hμ1
      have hsplit : (fun y : Cn n => st3.ψ₁ z₀' y i) =
          (fun _ => z₀' i) + (fun y => (fun u => χ u i) (Φ_dil y)) := by
        funext y
        simp [Stage3Data.ψ₁, χ, a, h_poly, hΦ_dil_eq]
      have hsm1 : SmoothNear (fun _ : Cn n => z₀' i) ζ := SmoothNear.const _ ζ
      have hχi_cd : ContDiff ℝ ∞ (fun u : Cn n => χ u i) :=
        ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
          hχ_adm.1.isPolyAutomorphism.contDiff
      have hΦ_cd : ContDiff ℝ ∞ Φ_dil := by
        have heq : Φ_dil = ⇑((st3.r₀ : ℝ) • ContinuousLinearMap.id ℝ (Cn n)) := by
          funext y; apply Cn.ext; intro j; simp [Φ_dil, Complex.real_smul]
        rw [heq]
        exact ContinuousLinearMap.contDiff _
      have hsm2 : SmoothNear (fun y => (fun u => χ u i) (Φ_dil y)) ζ :=
        SmoothNear.of_contDiff (hχi_cd.comp hΦ_cd) ζ
      rw [hsplit, wirt_add μ 0 hsm1 hsm2, wirt_const_eq_zero_of_ne_zero (Or.inl hμ_ne), zero_add]
      have hdil_χ := dilationEquivariance (fun _ : Fin n => st3.r₀_pos)
        isOpen_univ isOpen_univ hχi_cd.contDiffOn (fun _ _ => Set.mem_univ _)
      have hw := hdil_χ.1 μ 0 ζ (Set.mem_univ ζ)
      change wirt μ 0 (fun y => χ (Φ_dil y) i) ζ =
        (scaleProd (fun _ => st3.r₀) (μ + 0) : ℂ) * wirt μ 0 (fun u => χ u i) (Φ_dil ζ) at hw
      rw [hw, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (scaleProd_nonneg (fun _ => st3.r₀_pos.le) μ)]
      have hscale : scaleProd (fun _ : Fin n => st3.r₀) μ = st3.r₀ ^ midxAbs μ := by
        unfold scaleProd midxAbs
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hscale]
      have hpow_le : st3.r₀ ^ midxAbs μ ≤ st3.r₀ := by
        calc st3.r₀ ^ midxAbs μ ≤ st3.r₀ ^ 1 :=
              pow_le_pow_of_le_one st3.r₀_pos.le st3.r₀_le_one hμ1
          _ = st3.r₀ := pow_one _
      have hmem8 : Φ_dil ζ ∈ closedPolydiscR n 8 := by
        intro j
        have hζj : ‖ζ j‖ < 2 := hζ j
        have heq : Φ_dil ζ j = (st3.r₀ : ℂ) * ζ j := rfl
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg st3.r₀_pos.le]
        calc st3.r₀ * ‖ζ j‖ ≤ 1 * 2 := mul_le_mul st3.r₀_le_one hζj.le (norm_nonneg _) zero_le_one
          _ ≤ 8 := by norm_num
      exact mul_le_mul hpow_le (hχ_wirt_bound μ i hμ1 (Φ_dil ζ) hmem8)
        (norm_nonneg _) st3.r₀_pos.le
    -- Step 3: Derivative bounds on P_2 for R₁
    let B_m : ℕ → ℝ := fun k =>
      (Catlin.Cited.faaDiBrunoBound n k : ℝ) ^ 2 * max (st3.r_norm k) 0 * B_np ^ k
    have hr1_deriv_nz : ∀ {α β : Fin n → ℕ}, 1 ≤ midxAbs α + midxAbs β →
        ∀ ζ ∈ polydiscR n 2, ‖wirt α β (cplx r₁) ζ‖ ≤ B_m (midxAbs α + midxAbs β) := by
      intro α β hord ζ hζ
      have hne_or : α ≠ 0 ∨ β ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2, midxAbs_zero, add_zero] at hord
        omega
      set m : ℕ := midxAbs α + midxAbs β
      have hB_np_one : 1 ≤ B_np := le_max_right _ _
      have hB_np_nn : 0 ≤ B_np := le_trans zero_le_one hB_np_one
      have heq_r1 : cplx r₁ = (st3.r₀⁻¹ : ℂ) • (cplx S.r ∘ st3.ψ₁ z₀') := by
        funext w; simp [r₁, cplx]
      rw [heq_r1, wirt_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg st3.r₀_pos.le]
      have hfaa := Catlin.Cited.faaDiBruno_norm_le (isOpen_polydiscR 2) S_pt.isOpen_U₀
        step1.1.differentiable.differentiableOn hψ_maps_P2
        ((hr_cd.cplx).of_le (by simp)) (le_rfl : midxAbs α + midxAbs β ≤ m) hζ
      have hterm : ∀ t ∈ Catlin.Cited.faaTerms n n α β,
          (t.coeff : ℝ) * ‖wirt t.α t.β (cplx S.r) (st3.ψ₁ z₀' ζ)‖ *
            ‖t.holProd (st3.ψ₁ z₀') ζ‖ * ‖t.antiProd (st3.ψ₁ z₀') ζ‖ ≤
            (Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0 * (st3.r₀ * B_np ^ m) := by
        intro t ht
        have hcoeff : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n m : ℝ) := by
          exact_mod_cast Catlin.Cited.faaTerms_coeff_le (le_rfl : midxAbs α + midxAbs β ≤ m) ht
        have hα_le : midxAbs t.α ≤ midxAbs α := (Catlin.Cited.faaTerms_midxAbs_α ht).1
        have hβ_le : midxAbs t.β ≤ midxAbs β := (Catlin.Cited.faaTerms_midxAbs_β ht).1
        have htot : midxAbs t.α + midxAbs t.β ≤ m := Nat.add_le_add hα_le hβ_le
        have hr_bd : ‖wirt t.α t.β (cplx S.r) (st3.ψ₁ z₀' ζ)‖ ≤ max (st3.r_norm m) 0 :=
          (st3.hr_norm_bound m t.α t.β htot (st3.ψ₁ z₀' ζ)
            (subset_closure (hψ_maps_P2 hζ))).trans (le_max_left _ _)
        have hhol_blk : ∀ b ∈ t.holBlocks,
            ‖wirt b.1 0 (fun y => st3.ψ₁ z₀' y b.2) ζ‖ ≤ st3.r₀ * B_np := by
          intro b hb
          have hne0 : b.1 ≠ 0 := Catlin.Cited.faaTerms_holBlocks_nonempty ht b hb
          have hb1 : 1 ≤ midxAbs b.1 := by
            by_contra hlt
            have h0 : midxAbs b.1 = 0 := by omega
            apply hne0
            funext j
            have hj : b.1 j ≤ midxAbs b.1 :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change b.1 j = 0
            omega
          exact hχ_dil_wirt b.1 b.2 hb1 ζ hζ
        have hanti_blk : ∀ c ∈ t.antiBlocks,
            ‖wirt c.1 0 (fun y => st3.ψ₁ z₀' y c.2) ζ‖ ≤ st3.r₀ * B_np := by
          intro c hc
          have hne0 : c.1 ≠ 0 := Catlin.Cited.faaTerms_antiBlocks_nonempty ht c hc
          have hc1 : 1 ≤ midxAbs c.1 := by
            by_contra hlt
            have h0 : midxAbs c.1 = 0 := by omega
            apply hne0
            funext j
            have hj : c.1 j ≤ midxAbs c.1 :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change c.1 j = 0
            omega
          exact hχ_dil_wirt c.1 c.2 hc1 ζ hζ
        have hhol_pow : ‖t.holProd (st3.ψ₁ z₀') ζ‖ ≤ (st3.r₀ * B_np) ^ t.holBlocks.length :=
          t.norm_holProd_le_pow hhol_blk
        have hanti_pow : ‖t.antiProd (st3.ψ₁ z₀') ζ‖ ≤ (st3.r₀ * B_np) ^ t.antiBlocks.length :=
          t.norm_antiProd_le_pow hanti_blk
        have hlen1 : 1 ≤ t.holBlocks.length + t.antiBlocks.length := by
          rw [← t.midxAbs_α, ← t.midxAbs_β]
          rcases hne_or with hα | hβ
          · exact Nat.le_trans ((Catlin.Cited.faaTerms_midxAbs_α ht).2 hα) (Nat.le_add_right _ _)
          · exact Nat.le_trans ((Catlin.Cited.faaTerms_midxAbs_β ht).2 hβ) (Nat.le_add_left _ _)
        have hlen_m : t.holBlocks.length + t.antiBlocks.length ≤ m := by
          rw [← t.midxAbs_α, ← t.midxAbs_β]
          exact htot
        have hr0_pow : st3.r₀ ^ (t.holBlocks.length + t.antiBlocks.length) ≤ st3.r₀ :=
          (pow_le_pow_of_le_one st3.r₀_pos.le st3.r₀_le_one hlen1).trans_eq (pow_one _)
        have hB_pow : B_np ^ (t.holBlocks.length + t.antiBlocks.length) ≤ B_np ^ m :=
          pow_le_pow_right₀ hB_np_one hlen_m
        have hprod_le : ‖t.holProd (st3.ψ₁ z₀') ζ‖ * ‖t.antiProd (st3.ψ₁ z₀') ζ‖ ≤
            st3.r₀ * B_np ^ m := by
          calc ‖t.holProd (st3.ψ₁ z₀') ζ‖ * ‖t.antiProd (st3.ψ₁ z₀') ζ‖
              ≤ (st3.r₀ * B_np) ^ t.holBlocks.length * (st3.r₀ * B_np) ^ t.antiBlocks.length :=
                mul_le_mul hhol_pow hanti_pow (norm_nonneg _)
                  (pow_nonneg (mul_nonneg st3.r₀_pos.le hB_np_nn) _)
            _ = st3.r₀ ^ (t.holBlocks.length + t.antiBlocks.length) *
                  B_np ^ (t.holBlocks.length + t.antiBlocks.length) := by
                rw [← pow_add, mul_pow]
            _ ≤ st3.r₀ * B_np ^ m :=
                mul_le_mul hr0_pow hB_pow (pow_nonneg hB_np_nn _) st3.r₀_pos.le
        calc (t.coeff : ℝ) * ‖wirt t.α t.β (cplx S.r) (st3.ψ₁ z₀' ζ)‖ *
              ‖t.holProd (st3.ψ₁ z₀') ζ‖ * ‖t.antiProd (st3.ψ₁ z₀') ζ‖
            = ((t.coeff : ℝ) * ‖wirt t.α t.β (cplx S.r) (st3.ψ₁ z₀' ζ)‖) *
                (‖t.holProd (st3.ψ₁ z₀') ζ‖ * ‖t.antiProd (st3.ψ₁ z₀') ζ‖) := by ring
          _ ≤ ((Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0) *
                (st3.r₀ * B_np ^ m) :=
              mul_le_mul (mul_le_mul hcoeff hr_bd (norm_nonneg _) (Nat.cast_nonneg _))
                hprod_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
          _ = (Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0 *
                (st3.r₀ * B_np ^ m) := by ring
      have hsum_le : ‖wirt α β (cplx S.r ∘ st3.ψ₁ z₀') ζ‖ ≤
          (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * max (st3.r_norm m) 0 *
            (st3.r₀ * B_np ^ m) := by
        have h1 := hfaa.trans (Finset.sum_le_sum hterm)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hcard : ((Catlin.Cited.faaTerms n n α β).card : ℝ) ≤
            (Catlin.Cited.faaDiBrunoBound n m : ℝ) := by
          exact_mod_cast Catlin.Cited.faaTerms_card_le (le_rfl : midxAbs α + midxAbs β ≤ m)
        have hnn : 0 ≤ (Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0 *
            (st3.r₀ * B_np ^ m) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
            (mul_nonneg st3.r₀_pos.le (pow_nonneg hB_np_nn _))
        calc ‖wirt α β (cplx S.r ∘ st3.ψ₁ z₀') ζ‖
            ≤ ((Catlin.Cited.faaTerms n n α β).card : ℝ) *
                ((Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0 *
                  (st3.r₀ * B_np ^ m)) := h1
          _ ≤ (Catlin.Cited.faaDiBrunoBound n m : ℝ) *
                ((Catlin.Cited.faaDiBrunoBound n m : ℝ) * max (st3.r_norm m) 0 *
                  (st3.r₀ * B_np ^ m)) := mul_le_mul_of_nonneg_right hcard hnn
          _ = (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * max (st3.r_norm m) 0 *
                (st3.r₀ * B_np ^ m) := by ring
      calc st3.r₀⁻¹ * ‖wirt α β (cplx S.r ∘ st3.ψ₁ z₀') ζ‖
          ≤ st3.r₀⁻¹ * ((Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * max (st3.r_norm m) 0 *
              (st3.r₀ * B_np ^ m)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr st3.r₀_pos.le)
        _ = (st3.r₀⁻¹ * st3.r₀) *
              ((Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * max (st3.r_norm m) 0 * B_np ^ m) := by
            ring
        _ = B_m m := by rw [inv_mul_cancel₀ st3.r₀_pos.ne', one_mul]
    have hB_m_nn : ∀ k : ℕ, 0 ≤ B_m k := fun k =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))
        (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
    have step3 :
        ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n 2,
          ‖wirt α β (cplx R₁) z‖ ≤ K₁.B.C (midxAbs α + midxAbs β) := by
      intro α β z hz
      have hK_eq : K₁.B.C (midxAbs α + midxAbs β) =
          4 * (max n 1 : ℝ) * B_m 1 + B_m (midxAbs α + midxAbs β) + 5 := rfl
      rw [hK_eq]
      by_cases hord : 1 ≤ midxAbs α + midxAbs β
      · have hsm1 : SmoothNear (cplx r₁) z :=
          SmoothNear.of_contDiffOn hr1_smooth.cplx (isOpen_polydiscR 2) hz
        have hsm2 : SmoothNear (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) z :=
          SmoothNear.of_contDiff (contDiff_two_re_pt ⟨0, S.n_pos⟩) z
        have hc : cplx R₁ = cplx r₁ - (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) := by
          funext w; simp [R₁, cplx]
        rw [hc, wirt_sub α β hsm1 hsm2]
        have htri : ‖wirt α β (cplx r₁) z - wirt α β (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) z‖ ≤
            ‖wirt α β (cplx r₁) z‖ + ‖wirt α β (fun w : Cn n => 2 * ((w ⟨0, S.n_pos⟩).re : ℂ)) z‖ :=
          norm_sub_le _ _
        have h1 := hr1_deriv_nz hord z hz
        have h2 := norm_wirt_two_re_le_one_pt ⟨0, S.n_pos⟩ hord z
        have h0_le : 0 ≤ 4 * (max n 1 : ℝ) * B_m 1 := by
          have : 0 ≤ B_m 1 := hB_m_nn 1
          positivity
        linarith
      · have h0 : midxAbs α + midxAbs β = 0 := by omega
        have hα_abs0 : midxAbs α = 0 := by omega
        have hβ_abs0 : midxAbs β = 0 := by omega
        have hα0 : α = 0 := funext fun j => by
          have hj : α j ≤ midxAbs α :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change α j = 0
          omega
        have hβ0 : β = 0 := funext fun j => by
          have hj : β j ≤ midxAbs β :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change β j = 0
          omega
        subst hα0; subst hβ0
        simp only [midxAbs_zero, add_zero, wirt_zero, cplx, Complex.norm_real, Real.norm_eq_abs]
        have hre_bd : |2 * (z ⟨0, S.n_pos⟩).re| ≤ 4 := by
          have hz0 : ‖z ⟨0, S.n_pos⟩‖ ≤ 2 := (hz ⟨0, S.n_pos⟩).le
          have hre_le : |(z ⟨0, S.n_pos⟩).re| ≤ ‖z ⟨0, S.n_pos⟩‖ := Complex.abs_re_le_norm _
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        have hr1_bd : |r₁ z| ≤ 4 * (n : ℝ) * B_m 1 := by
          let γ : ℝ → Cn n := fun t => t • z
          have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polydiscR n 2 := by
            intro t ht j
            have htj : ‖(t • z) j‖ = |t| * ‖z j‖ := by
              rw [PiLp.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            rw [htj]
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
            have hzj : ‖z j‖ < 2 := hz j
            nlinarith [abs_nonneg t, norm_nonneg (z j)]
          have hderiv_at : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => r₁ (γ s)) (fderiv ℝ r₁ (γ t) z) t := by
            intro t ht
            have hγt : HasDerivAt γ z t := by
              simpa [γ] using (hasDerivAt_id t).smul_const z
            have hr1_diff : DifferentiableAt ℝ r₁ (γ t) :=
              (hr1_smooth.contDiffAt ((isOpen_polydiscR 2).mem_nhds (hγ_mem t ht))).differentiableAt
                (by simp)
            exact HasFDerivAt.comp_hasDerivAt t hr1_diff.hasFDerivAt hγt
          have hderiv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖fderiv ℝ r₁ (γ t) z‖ ≤ 4 * (n : ℝ) * B_m 1 := by
            intro t ht
            have hr1_diff : DifferentiableAt ℝ r₁ (γ t) :=
              (hr1_smooth.contDiffAt ((isOpen_polydiscR 2).mem_nhds (hγ_mem t ht))).differentiableAt
                (by simp)
            have hofReal : (fderiv ℝ r₁ (γ t) z : ℂ) = fderiv ℝ (cplx r₁) (γ t) z := by
              have hcomp : fderiv ℝ (cplx r₁) (γ t) = Complex.ofRealCLM.comp (fderiv ℝ r₁ (γ t)) :=
                (Complex.ofRealCLM.hasFDerivAt.comp (γ t) hr1_diff.hasFDerivAt).fderiv
              rw [hcomp]
              rfl
            have hnorm_eq : ‖fderiv ℝ r₁ (γ t) z‖ = ‖fderiv ℝ (cplx r₁) (γ t) z‖ := by
              rw [← hofReal, Complex.norm_real]
            rw [hnorm_eq, ← dzDir_add_dzbarDir z (cplx r₁) (γ t), dzDir_eq_sum, dzbarDir_eq_sum]
            have hdz_bd : ∀ j : Fin n, ‖dz j (cplx r₁) (γ t)‖ ≤ B_m 1 := by
              intro j
              rw [← wirt_unitMidx_left]
              have hord1 : 1 ≤ midxAbs (unitMidx j) + midxAbs (0 : Fin n → ℕ) := by simp
              have heq1 : midxAbs (unitMidx j) + midxAbs (0 : Fin n → ℕ) = 1 := by simp
              simpa [heq1] using hr1_deriv_nz hord1 (γ t) (hγ_mem t ht)
            have hdzbar_bd : ∀ j : Fin n, ‖dzbar j (cplx r₁) (γ t)‖ ≤ B_m 1 := by
              intro j
              rw [← wirt_unitMidx_right]
              have hord1 : 1 ≤ midxAbs (0 : Fin n → ℕ) + midxAbs (unitMidx j) := by simp
              have heq1 : midxAbs (0 : Fin n → ℕ) + midxAbs (unitMidx j) = 1 := by simp
              simpa [heq1] using hr1_deriv_nz hord1 (γ t) (hγ_mem t ht)
            have hsum1 : ‖∑ j : Fin n, dz j (cplx r₁) (γ t) * z j‖ ≤ 2 * (n : ℝ) * B_m 1 := by
              calc ‖∑ j : Fin n, dz j (cplx r₁) (γ t) * z j‖
                  ≤ ∑ j : Fin n, ‖dz j (cplx r₁) (γ t) * z j‖ := norm_sum_le _ _
                _ = ∑ j : Fin n, ‖dz j (cplx r₁) (γ t)‖ * ‖z j‖ := by
                    refine Finset.sum_congr rfl fun j _ => norm_mul _ _
                _ ≤ ∑ _ : Fin n, B_m 1 * 2 := by
                    refine Finset.sum_le_sum fun j _ =>
                      mul_le_mul (hdz_bd j) (hz j).le (norm_nonneg _) (hB_m_nn 1)
                _ = 2 * (n : ℝ) * B_m 1 := by simp; ring
            have hsum2 : ‖∑ j : Fin n, dzbar j (cplx r₁) (γ t) * conj (z j)‖ ≤
                2 * (n : ℝ) * B_m 1 := by
              calc ‖∑ j : Fin n, dzbar j (cplx r₁) (γ t) * conj (z j)‖
                  ≤ ∑ j : Fin n, ‖dzbar j (cplx r₁) (γ t) * conj (z j)‖ := norm_sum_le _ _
                _ = ∑ j : Fin n, ‖dzbar j (cplx r₁) (γ t)‖ * ‖z j‖ := by
                    refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]
                _ ≤ ∑ _ : Fin n, B_m 1 * 2 := by
                    refine Finset.sum_le_sum fun j _ =>
                      mul_le_mul (hdzbar_bd j) (hz j).le (norm_nonneg _) (hB_m_nn 1)
                _ = 2 * (n : ℝ) * B_m 1 := by simp; ring
            calc ‖(∑ j : Fin n, dz j (cplx r₁) (γ t) * z j) +
                    ∑ j : Fin n, dzbar j (cplx r₁) (γ t) * conj (z j)‖
                ≤ ‖∑ j : Fin n, dz j (cplx r₁) (γ t) * z j‖ +
                    ‖∑ j : Fin n, dzbar j (cplx r₁) (γ t) * conj (z j)‖ := norm_add_le _ _
              _ ≤ 2 * (n : ℝ) * B_m 1 + 2 * (n : ℝ) * B_m 1 := add_le_add hsum1 hsum2
              _ = 4 * (n : ℝ) * B_m 1 := by ring
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht => (hderiv_at t ht).hasDerivWithinAt) hderiv_bd
            (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          have h0_eq : r₁ (γ 0) = 0 := by
            have : γ 0 = 0 := by simp [γ]
            rw [this, step2.2.2.1]
          have h1_eq : r₁ (γ 1) = r₁ z := by
            have : γ 1 = z := by simp [γ]
            rw [this]
          rw [h1_eq, h0_eq, sub_zero, Real.norm_eq_abs] at hmv
          simpa using hmv
        have htri : |R₁ z| ≤ |r₁ z| + |2 * (z ⟨0, S.n_pos⟩).re| := abs_sub _ _
        have hn_le : (n : ℝ) ≤ (max n 1 : ℝ) := by exact_mod_cast le_max_left n 1
        have hr1_bd' : |r₁ z| ≤ 4 * (max n 1 : ℝ) * B_m 1 := by
          calc |r₁ z| ≤ 4 * (n : ℝ) * B_m 1 := hr1_bd
            _ ≤ 4 * (max n 1 : ℝ) * B_m 1 := by
              have := hB_m_nn 1
              nlinarith
        have hB0_nn : 0 ≤ B_m 0 := hB_m_nn 0
        linarith
    -- Step 4: Clause (iii) scale and Jacobian bounds
    have step4 :
        (Real.rpow (S_pt.delta (seqPlus S.T [1])) ((1 : ℝ) / 4) ≤ st3.r₀ ∧
          ∀ _j : Fin n, st3.r₀ ≤ 1) ∧
        (∀ (i j : Fin n), ∀ z ∈ polydiscR n 2,
          ‖dz j (fun w => st3.ψ₁ z₀' w i) z‖ ≤ K₁.B.C_iii * st3.r₀) ∧
        (∀ z ∈ polydiscR n 2,
          K₁.B.c_iii * (∏ _j : Fin n, st3.r₀) ≤ ‖(Catlin.holJacMatrix (st3.ψ₁ z₀') z).det‖ ∧
          ‖(Catlin.holJacMatrix (st3.ψ₁ z₀') z).det‖ ≤ K₁.B.C_iii * (∏ _j : Fin n, st3.r₀)) := by
      have hiii_a : Real.rpow (S_pt.delta (seqPlus S.T [1])) ((1 : ℝ) / 4) ≤ st3.r₀ ∧
          ∀ _j : Fin n, st3.r₀ ≤ 1 := by
        refine ⟨?_, fun _ => st3.r₀_le_one⟩
        have h1 : S_pt.delta (seqPlus S.T [1]) ≤ δ₀ := S_pt.delta_le_δ₀ _
        have h2 : S_pt.delta (seqPlus S.T [1]) ≤ st3.r₀ ^ 4 := h1.trans hδ₀_le_r0
        have h3 : Real.rpow (S_pt.delta (seqPlus S.T [1])) ((1 : ℝ) / 4) ≤
            Real.rpow (st3.r₀ ^ 4) ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (S_pt.delta_pos _).le h2 (by norm_num)
        have h4 : Real.rpow (st3.r₀ ^ 4) ((1 : ℝ) / 4) = st3.r₀ := by
          change (st3.r₀ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = st3.r₀
          rw [← Real.rpow_natCast st3.r₀ 4, ← Real.rpow_mul st3.r₀_pos.le]
          norm_num
        exact h3.trans_eq h4
      have hiii_d : ∀ (i j : Fin n), ∀ z ∈ polydiscR n 2,
          ‖dz j (fun w => st3.ψ₁ z₀' w i) z‖ ≤ K₁.B.C_iii * st3.r₀ := by
        intro i j z hz
        rw [← wirt_unitMidx_left]
        have hle := hχ_dil_wirt (unitMidx j) i (by simp) z hz
        have hB_le : B_np ≤ K₁.B.C_iii := by
          change max C_np 1 ≤ max 1 (max A₀ C_np)
          exact max_le ((le_max_right A₀ C_np).trans (le_max_right 1 _)) (le_max_left 1 _)
        calc ‖wirt (unitMidx j) 0 (fun w => st3.ψ₁ z₀' w i) z‖
            ≤ st3.r₀ * B_np := hle
          _ ≤ st3.r₀ * K₁.B.C_iii := mul_le_mul_of_nonneg_left hB_le st3.r₀_pos.le
          _ = K₁.B.C_iii * st3.r₀ := mul_comm _ _
      have hiii_e : ∀ z ∈ polydiscR n 2,
          K₁.B.c_iii * (∏ _j : Fin n, st3.r₀) ≤ ‖(Catlin.holJacMatrix (st3.ψ₁ z₀') z).det‖ ∧
          ‖(Catlin.holJacMatrix (st3.ψ₁ z₀') z).det‖ ≤ K₁.B.C_iii * (∏ _j : Fin n, st3.r₀) := by
        intro z _
        have hψ_comp : st3.ψ₁ z₀' = (fun u : Cn n => z₀' + u) ∘ (χ ∘ Φ_dil) := by
          funext w
          simp [Stage3Data.ψ₁, χ, a, h_poly, hΦ_dil_eq]
        have hdiff_add : Differentiable ℂ (fun u : Cn n => z₀' + u) :=
          differentiable_const _ |>.add differentiable_id
        have hdiff_χ : Differentiable ℂ χ := hχ_adm.1.differentiable
        have hdiff_Φ : Differentiable ℂ Φ_dil := by
          have heq : Φ_dil = fun y : Cn n => (st3.r₀ : ℂ) • y := funext hΦ_dil_eq
          rw [heq]
          exact differentiable_id.const_smul (st3.r₀ : ℂ)
        have hdet_eq : ‖(Catlin.holJacMatrix (st3.ψ₁ z₀') z).det‖ =
            ‖a‖⁻¹ * (∏ _j : Fin n, st3.r₀) := by
          rw [hψ_comp,
            holJacMatrix_comp_pt (hdiff_add _) (hdiff_χ.comp hdiff_Φ z),
            holJacMatrix_comp_pt (hdiff_χ _) (hdiff_Φ z),
            Matrix.det_mul, Matrix.det_mul,
            det_holJacMatrix_add_const_pt,
            det_holJacMatrix_coordShear_pt ⟨0, S.n_pos⟩ a⁻¹
              (st3.h_initShear_poly z₀' hz₀') htail_lt _,
            det_holJacMatrix_diag_pt,
            one_mul, norm_mul, norm_inv]
          congr 1
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg st3.r₀_pos.le]
        rw [hdet_eq]
        have hprod_nn : 0 ≤ ∏ _j : Fin n, st3.r₀ :=
          Finset.prod_nonneg fun _ _ => st3.r₀_pos.le
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
        have ha_le : ‖a‖ ≤ max (st3.r_norm 1) 1 := by
          have ha_bd := st3.hr_norm_bound 1 (unitMidx ⟨0, S.n_pos⟩) 0 (by simp) z₀'
            (subset_closure (st3.closedBall_U₁_sub hz₀'.1))
          have hw : wirt (unitMidx ⟨0, S.n_pos⟩) 0 (cplx S.r) z₀' = a :=
            congrFun (wirt_unitMidx_left ⟨0, S.n_pos⟩ (cplx S.r)) z₀'
          rw [hw] at ha_bd
          exact ha_bd.trans (le_max_left _ _)
        have hc_le : K₁.B.c_iii ≤ ‖a‖⁻¹ := by
          change (max (st3.r_norm 1) 1)⁻¹ ≤ ‖a‖⁻¹
          exact inv_anti₀ ha_pos ha_le
        have hC_ge : ‖a‖⁻¹ ≤ K₁.B.C_iii := by
          have h1 : ‖a‖⁻¹ ≤ st3.c_dz1⁻¹ := inv_anti₀ st3.hc_dz1_pos (st3.h_dz1_ge z₀' hz₀'.1)
          have h2 : st3.c_dz1⁻¹ = A₀ := hA₀_eq.symm
          have h3 : A₀ ≤ K₁.B.C_iii := by
            change A₀ ≤ max 1 (max A₀ C_np)
            exact (le_max_left A₀ C_np).trans (le_max_right 1 _)
          exact h1.trans (h2 ▸ h3)
        exact ⟨mul_le_mul_of_nonneg_right hc_le hprod_nn,
          mul_le_mul_of_nonneg_right hC_ge hprod_nn⟩
      exact ⟨hiii_a, hiii_d, hiii_e⟩
    -- Step 5: Assemble PreTrackedNoIvX and verify Clause (x) and (T1)
    let pre : PreTrackedNoIvX 2 S_pt K₁ 0 1 :=
      { rSys := fun _ => r₁
        L := fun _ => 0
        hR := ⟨by norm_num, le_rfl⟩
        hpv := le_rfl
        hvn := S.one_le_n
        smooth_r1 := step2.1
        smooth_rk := fun k hk1 hkv => by omega
        smooth_Lk := fun k hk1 hkv => by omega
        Λ := [1]
        cl_i_len := rfl
        cl_i_mem := singleton_one_mem_GammaPrime n S.q S.T
        cl_i_two := fun i hi hi1 hi0 => by omega
        ψ := st3.ψ₁ z₀'
        ψInv := st3.ψ₁Inv z₀'
        κ := st3.r₀
        cl_ii_hol_ψ := step1.1.differentiable
        cl_ii_hol_ψInv := step1.2.2.2.2.2.differentiable
        cl_ii_leftInv := step1.2.2.2.1
        cl_ii_rightInv := step1.2.2.2.2.1
        cl_ii_origin := step1.2.1
        cl_ii_mapsTo := hψ_maps_P2
        cl_ii_κ_pos := st3.r₀_pos
        cl_ii_r1 := fun _ _ => rfl
        M := fun _ => st3.r₀
        cl_iii_a := step4.1
        cl_iii_b := fun _ _ => rfl
        cl_iii_c := fun _ _ _ => by
          have : K₁.B.C_ord = 1 := rfl
          rw [this, one_mul]
        cl_iii_d := step4.2.1
        cl_iii_e := step4.2.2
        R₁ := R₁
        cl_v_smooth := step2.2.1
        cl_v_zero := step2.2.2.2.2.2.1
        cl_v_dzero := step2.2.2.2.2.2.2.1
        cl_v_eq := fun z _ => by
          have hsum : (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ 0 then ‖z k‖ ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs with hk
            · omega
            · rfl
          rw [hsum, add_zero]
          dsimp [R₁]
          ring
        cl_v_a := step2.2.2.2.2.2.2.2
        cl_v_b := fun j hj1 hj0 => by omega
        cl_v_c := fun j α hj1 hj0 => by omega
        cl_v_d := step3
        Rk := fun _ _ => 0
        cl_vi_smooth := fun k hk1 hkv => by omega
        cl_vi_eq := fun k hk1 hkv => by omega
        cl_vi_a := fun k hk1 hkv => by omega
        cl_vi_b := fun k hk1 hkv => by omega
        cl_vi_c := fun k hk1 hkv => by omega
        cl_vii := fun k i hk1 hkv => by omega
        cl_viii_levi := fun k hk1 hk0 => by omega
        cl_viii_det := fun z _ => by
          rw [leviSubmatrix_det_zero, norm_one]
          have hc : K₁.B.c_viii = 1 := rfl
          have hC : K₁.B.C_viii = 1 := rfl
          rw [hc, hC]
          exact ⟨le_rfl, le_rfl⟩
        cl_ix_tang := fun i k hi1 hiv => by omega
        cl_ix_orth := fun i j hj1 hj0 => by omega
        w := fun _ => []
        useIm := fun _ => false
        cl_xi_len := fun k hk1 hkv => by omega
        cl_xi_alpha := fun k hk1 hkv => by omega
        cl_xi_beta := fun k hk1 hkv => by omega
        cl_xi_gamma := fun k hk1 hkv => by omega
        cl_xi_delta := fun k hk1 hkv => by omega
        cl_xii := fun k hk1 hkv => by omega
        mapsTo_closed := step1.2.2.1
        record_ge := by
          have hcPi : K₁.c_Pi = st3.r₀ := by
            change (if 0 < st3.r₀ then min st3.r₀ 1 else 1) = st3.r₀
            simp [st3.r₀_pos, st3.r₀_le_one]
          simp [hcPi]
        pivots_ge := fun k hk1 hkv => by omega }
    have hx : pre.SatisfiesX := by
      intro α β hw
      have hrecip : listRecip n [1] = fun _ => 1 := by
        funext i
        by_cases hi : i.val < 1
        · have hi0 : i.val = 0 := by omega
          simp [listRecip, hi0]
        · rw [listRecip_of_ge [1] (by simp) (Nat.le_of_not_lt hi)]
          simp
      have hwt : listWt [1] (α + β) = ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
        simp [listWt, hrecip, midxAbs, Nat.cast_sum, Finset.sum_add_distrib]
      rw [hwt] at hw
      have h0_nat : midxAbs α + midxAbs β = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ midxAbs α + midxAbs β)
        linarith
      have hα_abs0 : midxAbs α = 0 := by omega
      have hβ_abs0 : midxAbs β = 0 := by omega
      have hα0 : α = 0 := funext fun j => by
        have hj : α j ≤ midxAbs α :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change α j = 0
        omega
      have hβ0 : β = 0 := funext fun j => by
        have hj : β j ≤ midxAbs β :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change β j = 0
        omega
      subst hα0; subst hβ0
      have hr0 : pre.rSys ⟨0, S.n_pos⟩ 0 = 0 := step2.2.2.1
      simp [wirt_zero, cplx, hr0]
      exact mul_nonneg K₁.B.C_x_pos.le (Real.rpow_nonneg (S_pt.delta_pos _).le _)
    exact ⟨pre, hx, rfl, rfl, rfl, rfl, rfl, rfl, step2.2.2.2.1⟩
  refine ⟨⟨1, zero_lt_one, ?_, ?_⟩, ?_⟩
  · intro z₀' hz₀' δ₀ hδ₀_pos hδ₀_lt _ hδ₀_le_r0
    obtain ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM, _, _⟩ := hpart1 hz₀' hδ₀_pos hδ₀_lt hδ₀_le_r0
    exact ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM⟩
  · intro z₀' hz₀' δ₀ hδ₀_pos hδ₀_lt _ hδ₀_le_r0
    obtain ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM, hr, _⟩ := hpart1 hz₀' hδ₀_pos hδ₀_lt hδ₀_le_r0
    exact ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM, hr⟩
  · -- Step 6: Clause (iv) on V ∩ bΩ via tailDisc with μ = 1
    intro st6 hst3 hdom
    obtain ⟨δ_tail, hδ_tail_pos, htail⟩ :=
      tailDisc n S.T (st6.ops.one_le_C_star S) (st6.ops.c_star_mem_Ioc S)
        st6.KStarAll.hc_Pi st6.hc34_pos (st3.hr_norm_nonneg 1)
    refine ⟨min 1 (min (st3.r₀ ^ 4) δ_tail),
      lt_min zero_lt_one (lt_min (pow_pos st3.r₀_pos 4) hδ_tail_pos), ?_⟩
    intro δ₀ hδ₀_pos hδ₀_lt hδ₀_le z₀' hzV hzf
    have hδ₀_le_r0 : δ₀ ≤ st3.r₀ ^ 4 :=
      (hδ₀_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδ₀_le_tail : δ₀ ≤ δ_tail :=
      (hδ₀_le.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hz_cb : z₀' ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω := by
      have hz_rad : z₀' ∈ Metric.closedBall S.z₀ st6.rad_U₁ := st6.V_subset_closedBall_U₁ hzV
      rw [hst3] at hz_rad
      exact ⟨hz_rad, hzf⟩
    obtain ⟨pre, hx, hΛ, hψ, hψInv, hκ, hM, hr, hdz⟩ :=
      hpart1 hz_cb hδ₀_pos hδ₀_lt hδ₀_le_r0
    let S_pt : StandingData n := st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hzV hzf
    have hpre_iv : pre.SatisfiesIv := by
      intro _ η hη
      let pre' : PreTrackedNoIvX 2 S_pt st6.KStarAll 0 1 := pre.mono_package hdom
      have hΛ' : pre'.Λ = [1] := hΛ
      have hM_pos : ∀ j : Fin n, 0 ≤ pre'.M j := fun j => by
        change 0 ≤ pre.M j
        rw [hM]
        exact st3.r₀_pos.le
      have hprod_nn : 0 ≤ ∏ j : Fin n, pre'.M j := Finset.prod_nonneg fun j _ => hM_pos j
      have hψ0_mem : pre'.ψ 0 ∈ st6.V ∩ frontier S_pt.Ω := by
        rw [pre'.cl_ii_origin]
        exact ⟨hzV, hzf⟩
      have hψ_maps1 : Set.MapsTo pre'.ψ (closedPolydiscR n 1) S_pt.U₀ :=
        pre'.mapsTo_closed.mono_left (closedPolydiscR_mono (by norm_num : (1 : ℝ) ≤ 2))
      have hC_ord_le : st6.KStarAll.B.C_ord ≤ st6.C_star := le_max_right _ _
      have hC_iii_le : st6.KStarAll.B.C_iii ≤ st6.C_star := le_max_left _ _
      have h1d : 1 ≤ n - S_pt.q + 1 := Nat.le_add_left 1 _
      have hη' : η ∈ Set.Ioc (0 : ℝ)
          (Real.rpow (S_pt.delta (seqPlus S_pt.T [1])) (((S_pt.T₀ + 1 : ℕ) : ℝ)⁻¹)) := by
        simpa [hΛ] using hη
      have hiv := htail S_pt rfl hδ₀_le_tail
        (fun {ζ} hζ {σ} hσ {g} hnorm hmaps hg0 hbdd =>
          st6.thm34_est_on_V hζ hσ hnorm hmaps hg0 hbdd)
        (fun z hz α β hord => st3.hr_norm_bound 1 α β hord z (subset_closure hz))
        (μ := 1) le_rfl h1d (Λ := [1]) rfl (singleton_one_mem_GammaPrime n S_pt.q S_pt.T)
        (ψ := pre'.ψ) (M := pre'.M) (Pi := pre'.κ) (r₁ := pre'.rSys ⟨0, S_pt.n_pos⟩)
        (pre'.cl_ii_hol_ψ.differentiableOn.mono (Set.subset_univ _))
        (pre'.cl_ii_hol_ψ.continuous.continuousOn)
        hψ0_mem hψ_maps1
        (by simpa [hΛ'] using pre'.cl_iii_a.1)
        pre'.cl_iii_a.2
        (fun j hj => by simpa using pre'.cl_iii_b j (by omega))
        (fun i j hij => (pre'.cl_iii_c i j hij).trans
          (mul_le_mul_of_nonneg_right hC_ord_le (hM_pos j)))
        (fun i j z hz => (pre'.cl_iii_d i j z (unitPolydisc_subset_polydiscR (by norm_num) hz)).trans
          (mul_le_mul_of_nonneg_right hC_iii_le (hM_pos j)))
        (fun z hz => (pre'.cl_iii_e z (unitPolydisc_subset_polydiscR (by norm_num) hz)).1)
        pre'.cl_ii_κ_pos
        (by simpa [hΛ'] using pre'.record_ge)
        (fun z hz => pre'.cl_ii_r1 z (unitPolydisc_subset_polydiscR (by norm_num) hz))
        hdz η hη'
      change η ^ (S_pt.T₀ + 1) ≤
        sSup ((fun z => |pre'.rSys ⟨0, S_pt.n_pos⟩ z|) '' Catlin.C87.tailDisc n S_pt.q η)
      simpa [hΛ] using hiv
    exact ⟨pre.toTracked hpre_iv hx, hΛ, hψ, hψInv, hκ, hM, hr⟩

end Catlin.C87.W7b

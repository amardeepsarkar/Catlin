import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.List
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

private theorem apply_eq_zero_of_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (Z : CVField n) {g : Cn n → ℂ} (hg : ∀ w ∈ U, g w = 0) {z : Cn n} (hz : z ∈ U) :
    Z.apply g z = 0 := by
  have heq : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hg w hw
  rw [(cvfield_apply_eventuallyEq ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩ heq).eq_of_nhds]
  exact Z.apply_const 0 z

private theorem d_eq_apply_of_isHol {n : ℕ} (f : Cn n → ℂ) {Z : CVField n} (hZ : Z.IsHol)
    (z : Cn n) : CVField.d f Z z = Z.apply f z := by
  have hZ' : Z = CVField.ofHol Z.hol := by
    cases Z
    simp only [CVField.IsHol] at hZ
    subst hZ
    rfl
  rw [hZ', CVField.d_ofHol, CVField.apply_ofHol]

private theorem d_bracket_antisymm {n : ℕ} (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.d f (X.bracket Y) z = -CVField.d f (Y.bracket X) z := by
  simp only [CVField.d, dAt_def, CVField.bracket, VField.ofCoeff_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem hol_coeff_eq_zero_of_isAntiHol {n : ℕ} {Z : CVField n} (hZ : Z.IsAntiHol)
    (j : Fin n) : Z.hol.coeff j = fun _ => 0 := by
  rw [CVField.IsAntiHol] at hZ
  funext u
  simp [VField.coeff, hZ]

private theorem bar_coeff_eq_zero_of_isHol {n : ℕ} {Z : CVField n} (hZ : Z.IsHol)
    (k : Fin n) : Z.bar.coeff k = fun _ => 0 := by
  rw [CVField.IsHol] at hZ
  funext u
  simp [VField.coeff, hZ]

private theorem coeff_apply_eq_zero_of_isAntiHol {n : ℕ} {Z : CVField n} (hZ : Z.IsAntiHol)
    (j : Fin n) (w : Cn n) : Z.coeff j w = 0 := by
  rw [CVField.IsAntiHol] at hZ
  simp [CVField.coeff, VField.coeff, hZ]

private theorem coeffBar_apply_eq_zero_of_isHol {n : ℕ} {Z : CVField n} (hZ : Z.IsHol)
    (k : Fin n) (w : Cn n) : Z.coeffBar k w = 0 := by
  rw [CVField.IsHol] at hZ
  simp [CVField.coeffBar, hZ]

/-- [c84:aux:W1-bracket-levi] On pure smooth complex vector fields whose `(1,0)` members
annihilate `f`, `∂f([X, Y]) = ∂∂̄f(X, Y)` on `U`, and hence `ℒ ∂f = ℒ ∂∂̄f` on `U`. -/
theorem bracketEqLevi {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    (∀ X Y : CVField n,
      X.SmoothOn U → Y.SmoothOn U → X.IsPure → Y.IsPure →
      (X.IsHol → ∀ z ∈ U, X.apply f z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply f z = 0) →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z) ∧
    (∀ Ls : _root_.List (CVField n),
      IsPureFieldList U Ls →
      (∀ L ∈ Ls, L.IsHol → ∀ z ∈ U, L.apply f z = 0) →
      ∀ z ∈ U, evalListD f Ls z = evalListDdbar f Ls z) := by
  have step1 : ∀ (X Y : CVField n),
      X.SmoothOn U → Y.SmoothOn U → X.IsHol → Y.IsHol →
      (∀ z ∈ U, X.apply f z = 0) → (∀ z ∈ U, Y.apply f z = 0) →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    intro X Y hX hY hXh hYh hXf hYf z hz
    have hbr_hol : (X.bracket Y).IsHol := by
      funext w
      apply Cn.ext
      intro k
      simp [CVField.bracket, bar_coeff_eq_zero_of_isHol hYh k,
        bar_coeff_eq_zero_of_isHol hXh k]
    rw [d_eq_apply_of_isHol f hbr_hol z, hX.bracket_apply hY hf hU hz,
      apply_eq_zero_of_eqOn_zero hU X hYf hz,
      apply_eq_zero_of_eqOn_zero hU Y hXf hz, sub_self]
    rw [CVField.IsHol] at hXh hYh
    simp [CVField.ddbar, leviAt_def, hXh, hYh]
  have step2 : ∀ (X Y : CVField n),
      X.IsAntiHol → Y.IsAntiHol →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    intro X Y hXa hYa z _
    have hbr_anti : (X.bracket Y).IsAntiHol := by
      funext w
      apply Cn.ext
      intro j
      simp [CVField.bracket, hol_coeff_eq_zero_of_isAntiHol hYa j,
        hol_coeff_eq_zero_of_isAntiHol hXa j]
    rw [CVField.IsAntiHol] at hbr_anti hXa hYa
    simp [CVField.d, dAt_def, CVField.ddbar, leviAt_def, hbr_anti, hXa, hYa]
  have step3 : ∀ (X Y : CVField n),
      Y.IsAntiHol → ∀ z : Cn n,
      CVField.d f (X.bracket Y) z = -∑ j : Fin n, Y.apply (X.coeff j) z * dz j f z := by
    intro X Y hYa z
    simp only [CVField.d, dAt_def, CVField.bracket, VField.ofCoeff_apply,
      hol_coeff_eq_zero_of_isAntiHol hYa, CVField.apply_const, zero_sub, CVField.coeff]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have step4 : ∀ (X Y : CVField n),
      X.SmoothOn U → X.IsHol → Y.IsAntiHol →
      (∀ z ∈ U, X.apply f z = 0) →
      ∀ z ∈ U, (0 : ℂ) =
        (∑ j : Fin n, Y.apply (X.coeff j) z * dz j f z) +
          ∑ j : Fin n, ∑ k : Fin n, X.coeff j z * Y.coeffBar k z * dz j (dzbar k f) z := by
    intro X Y hX hXh hYa hXf z hz
    have hYX0 : Y.apply (X.apply f) z = 0 := apply_eq_zero_of_eqOn_zero hU Y hXf hz
    have hX_eq : X.apply f = fun w => ∑ j : Fin n, (X.coeff j * dz j f) w := by
      funext w
      simp [CVField.apply_def, coeffBar_apply_eq_zero_of_isHol hXh]
    have hXc_diff : ∀ j : Fin n, DifferentiableAt ℝ (X.coeff j) z := fun j =>
      (((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 j).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by simp)
    have hdz_diff : ∀ j : Fin n, DifferentiableAt ℝ (dz j f) z := fun j =>
      ((hf.dz hU j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hf2 : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
    rw [← hYX0, hX_eq,
      Y.apply_sum Finset.univ (fun j _ => (hXc_diff j).mul (hdz_diff j))]
    have hmul : (∑ j : Fin n, Y.apply (X.coeff j * dz j f) z) =
        (∑ j : Fin n, Y.apply (X.coeff j) z * dz j f z) +
          ∑ j : Fin n, X.coeff j z * Y.apply (dz j f) z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Y.apply_mul (hXc_diff j) (hdz_diff j)
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CVField.apply_def]
    simp only [coeff_apply_eq_zero_of_isAntiHol hYa, zero_mul, Finset.sum_const_zero,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← dz_dzbar_comm hf2 j k]
    ring
  have step5 : ∀ (X Y : CVField n),
      X.SmoothOn U → X.IsHol → Y.IsAntiHol →
      (∀ z ∈ U, X.apply f z = 0) →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    intro X Y hX hXh hYa hXf z hz
    have h3 := step3 X Y hYa z
    have h4 := step4 X Y hX hXh hYa hXf z hz
    have hddb : CVField.ddbar f X Y z =
        ∑ j : Fin n, ∑ k : Fin n, X.coeff j z * Y.coeffBar k z * dz j (dzbar k f) z := by
      rw [ddbar_eq_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_apply_eq_zero_of_isAntiHol hYa j z]
      ring
    linear_combination h3 + h4 - hddb
  have step6 : ∀ (X Y : CVField n),
      Y.SmoothOn U → X.IsAntiHol → Y.IsHol →
      (∀ z ∈ U, Y.apply f z = 0) →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    intro X Y hY hXa hYh hYf z hz
    rw [d_bracket_antisymm f X Y z, step5 Y X hY hYh hXa hYf z hz,
      CVField.ddbar_antisymm f X Y z, neg_neg]
  have hpair : ∀ X Y : CVField n,
      X.SmoothOn U → Y.SmoothOn U → X.IsPure → Y.IsPure →
      (X.IsHol → ∀ z ∈ U, X.apply f z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply f z = 0) →
      ∀ z ∈ U, CVField.d f (X.bracket Y) z = CVField.ddbar f X Y z := by
    intro X Y hX hY hXp hYp hXf hYf z hz
    rcases hXp with hXh | hXa <;> rcases hYp with hYh | hYa
    · exact step1 X Y hX hY hXh hYh (hXf hXh) (hYf hYh) z hz
    · exact step5 X Y hX hXh hYa (hXf hXh) z hz
    · exact step6 X Y hY hXa hYh (hYf hYh) z hz
    · exact step2 X Y hXa hYa z hz
  have step7 : ∀ Ls : _root_.List (CVField n),
      IsPureFieldList U Ls →
      (∀ L ∈ Ls, L.IsHol → ∀ z ∈ U, L.apply f z = 0) →
      ∀ z ∈ U, evalListD f Ls z = evalListDdbar f Ls z := by
    intro Ls hLs hHol
    induction Ls with
    | nil =>
      intro _ _
      rfl
    | cons L rest ih =>
      rcases rest with _ | ⟨M, tail⟩
      · intro _ _
        rfl
      · rcases tail with _ | ⟨N, tail'⟩
        · intro z hz
          rw [evalListD_pair, evalListDdbar_pair]
          have hL_mem : L ∈ ([L, M] : _root_.List (CVField n)) := by simp
          have hM_mem : M ∈ ([L, M] : _root_.List (CVField n)) := by simp
          exact hpair L M (hLs.2 L hL_mem).1 (hLs.2 M hM_mem).1
            (hLs.2 L hL_mem).2 (hLs.2 M hM_mem).2
            (hHol L hL_mem) (hHol M hM_mem) z hz
        · have hlen : 2 ≤ (M :: N :: tail').length := by simp
          have hrest_pure : IsPureFieldList U (M :: N :: tail') :=
            ⟨hlen, fun K hK => hLs.2 K (_root_.List.mem_cons_of_mem L hK)⟩
          have hrest_hol : ∀ K ∈ (M :: N :: tail'), K.IsHol → ∀ w ∈ U, K.apply f w = 0 :=
            fun K hK => hHol K (_root_.List.mem_cons_of_mem L hK)
          have hrest_eq : ∀ w ∈ U,
              evalListD f (M :: N :: tail') w = evalListDdbar f (M :: N :: tail') w :=
            ih hrest_pure hrest_hol
          intro z hz
          rw [evalListD_cons_of_two_le f L hlen, evalListDdbar_cons_of_two_le f L hlen]
          have hev : evalListD f (M :: N :: tail') =ᶠ[nhds z]
              evalListDdbar f (M :: N :: tail') := by
            filter_upwards [hU.mem_nhds hz] with w hw
            exact hrest_eq w hw
          exact (cvfield_apply_eventuallyEq
            ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩ hev).eq_of_nhds
  exact ⟨hpair, step7⟩

end Catlin.C84

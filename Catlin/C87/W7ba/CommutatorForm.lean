import Catlin.C87.W7ba.Standing
import Catlin.Cited.Cartan

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.C84 Catlin.C87
open Catlin.Standard.Holomorphic Catlin.Standard.Calculus.Cartan

namespace Catlin.C87.W7b

private theorem eta_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun w => formFiberToAlt 1 0 (dHolCoord (scalarForm g) w)) U := by
  let e : Fin n → FormFiber n 1 0 := fun j =>
    (EuclideanSpace.single (multiIdxSingleton j, (default : MultiIdx n 0)) (1 : ℂ) :
      FormFiber n 1 0)
  have heq : dHolCoord (scalarForm g) = fun w => ∑ j : Fin n, dz j g w • e j := by
    funext w
    apply FormFiber.ext
    intro I J
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    obtain ⟨j₀, rfl⟩ := exists_multiIdxSingleton I
    change FormFiber.coeff (dHolCoord (scalarForm g) w) (multiIdxSingleton j₀) default =
      FormFiber.coeff (∑ j : Fin n, dz j g w • e j) (multiIdxSingleton j₀) default
    rw [dHolCoord_scalarForm_coeff]
    let p : FormFiber n 1 0 →L[ℂ] ℂ :=
      EuclideanSpace.proj (multiIdxSingleton j₀, (default : MultiIdx n 0))
    change dz j₀ g w = p (∑ j : Fin n, dz j g w • e j)
    rw [map_sum]
    have hsum : (∑ j : Fin n, p (dz j g w • e j)) =
        ∑ j : Fin n, dz j g w *
          if (multiIdxSingleton j, (default : MultiIdx n 0)) =
              (multiIdxSingleton j₀, (default : MultiIdx n 0)) then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      change (e j) (multiIdxSingleton j₀, default) = _
      simp [e, PiLp.single_apply, eq_comm]
    rw [hsum, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne
      have hne' : ¬ (multiIdxSingleton j, (default : MultiIdx n 0)) =
          (multiIdxSingleton j₀, (default : MultiIdx n 0)) := by
        intro h
        exact hne (multiIdxSingleton_injective (Prod.ext_iff.mp h).1)
      simp [hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₀))
  have hdh : ContDiffOn ℝ ∞ (dHolCoord (scalarForm g)) U := by
    rw [heq]
    exact ContDiffOn.sum fun j _ => (hg.dz hU j).smul_const (e j)
  let L : FormFiber n 1 0 →L[ℝ] (Cn n [⋀^Fin 1]→L[ℝ] ℂ) :=
    ((formFiberToAlt (n := n) 1 0).restrictScalars ℝ).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn hdh

private theorem d_eq_zero_of_pure_tangent {n : ℕ} {U : Set (Cn n)} (f : Cn n → ℂ)
    {Z : CVField n} (hZp : Z.IsPure) (hZf : Z.IsHol → ∀ w ∈ U, Z.apply f w = 0) :
    ∀ w ∈ U, CVField.d f Z w = 0 := by
  intro w hw
  rcases hZp with hZh | hZa
  · have hZ' : Z = CVField.ofHol Z.hol := by
      cases Z
      simp only [CVField.IsHol] at hZh
      subst hZh
      rfl
    rw [hZ', CVField.d_ofHol]
    have h := hZf hZh w hw
    rwa [hZ', CVField.apply_ofHol] at h
  · rw [CVField.IsAntiHol] at hZa
    simp [CVField.d, dAt_def, hZa]

private theorem apply_eq_zero_of_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (Z : CVField n) {g : Cn n → ℂ} (hg : ∀ w ∈ U, g w = 0) {z : Cn n} (hz : z ∈ U) :
    Z.apply g z = 0 := by
  have heq : g =ᶠ[nhds z] fun _ => 0 := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hg
  have hdf : fderiv ℝ g z = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 0
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
    hdf, zero_apply]
  ring

private theorem apply_congr_of_eqOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (Z : CVField n) {g₁ g₂ : Cn n → ℂ} (hg : ∀ w ∈ U, g₁ w = g₂ w) {z : Cn n} (hz : z ∈ U) :
    Z.apply g₁ z = Z.apply g₂ z := by
  have hev : g₁ =ᶠ[nhds z] g₂ := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hg
  have hdf : fderiv ℝ g₁ z = fderiv ℝ g₂ z := hev.fderiv_eq
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
    hdf]

private theorem d_bracket_antisymm {n : ℕ} (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.d f (X.bracket Y) z = -CVField.d f (Y.bracket X) z := by
  simp only [CVField.d, dAt_def, CVField.bracket, VField.ofCoeff_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- [c87:aux:W7b-commutator-form] For a smooth real function `f` on an open set `U` and smooth pure-type vector fields tangent to `f` via their `(1, 0)` counterparts, `∂f([X, Y]) = ∂∂̄f(X, Y)` on `U`, and hence the 1984 list values `ℒ(∂f)` agree with `ℒ ∂∂̄f` on `U`. -/
theorem commutatorForm {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    (∀ X Y : CVField n,
      X.SmoothOn U → Y.SmoothOn U → X.IsPure → Y.IsPure →
      (X.IsHol → ∀ z ∈ U, X.apply (cplx f) z = 0) →
      (X.IsAntiHol → ∀ z ∈ U, X.conjugate.apply (cplx f) z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply (cplx f) z = 0) →
      (Y.IsAntiHol → ∀ z ∈ U, Y.conjugate.apply (cplx f) z = 0) →
      ∀ z ∈ U,
        CVField.d (cplx f) (X.bracket Y) z = CVField.ddbar (cplx f) X Y z ∧
        (((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
          CVField.d (cplx f) (X.bracket Y) z = 0 ∧ CVField.ddbar (cplx f) X Y z = 0)) ∧
    (∀ Ls : _root_.List (CVField n),
      C84.IsPureFieldList U Ls →
      (∀ L ∈ Ls,
        (L.IsHol → ∀ z ∈ U, L.apply (cplx f) z = 0) ∧
        (L.IsAntiHol → ∀ z ∈ U, L.conjugate.apply (cplx f) z = 0)) →
      ∀ z ∈ U, C84.evalListD (cplx f) Ls z = C84.evalListDdbar (cplx f) Ls z) := by
  have hfc : ContDiffOn ℝ ∞ (cplx f) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hfc2 : ContDiffOn ℝ 2 (cplx f) U := hfc.of_le (by simp)
  let η : Cn n → (Cn n [⋀^Fin 1]→L[ℝ] ℂ) := fun w =>
    formFiberToAlt 1 0 (dHolCoord (scalarForm (cplx f)) w)
  have hη : ContDiffOn ℝ ∞ η U := eta_contDiffOn hU hfc
  have hev_eq : ∀ Z : CVField n,
      (fun w => complexEval1 (η w) (cvfieldToComplexVec Z w)) = CVField.d (cplx f) Z := by
    intro Z
    funext w
    exact complexEval1_formFiberToAlt_dHol (cplx f) Z w
  -- Step 1: `d(∂f) = ∂̄∂f = -∂∂̄f` as `2`-forms (`d = ∂ + ∂̄`, `∂² = 0`).
  have step1 : ∀ (X Y : CVField n) {z : Cn n}, z ∈ U →
      extDeriv η z =
        bidegreeInject (rfl : 1 + 1 = 2) (dbarCoord (dHolCoord (scalarForm (cplx f))) z) ∧
      complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
        -CVField.ddbar (cplx f) X Y z := by
    intro X Y z hz
    have hfz : ContDiffAt ℝ 2 (cplx f) z := hfc2.contDiffAt (hU.mem_nhds hz)
    have hu : DifferentiableAt ℝ (dHolCoord (scalarForm (cplx f))) z :=
      differentiableAt_dHolCoord_scalarForm hfz
    refine ⟨?_, complexEval2_extDeriv_formFiberToAlt_dHol hfz X Y⟩
    rw [extDeriv_formFiberToAlt hu, dHolCoord_dHolCoord_scalarForm_eq_zero hfz, map_zero, zero_add]
  -- Step 2: For `X` of type `(1,0)` tangent to `f` and `Y` of type `(0,1)`,
  -- `d(∂f)(X, Y) = X(∂f(Y)) - Y(∂f(X)) - ∂f([X, Y]) = 0 - Y(Xf) - ∂f([X, Y]) = -∂f([X, Y])`.
  have step2 : ∀ (X Y : CVField n),
      X.SmoothOn U → Y.SmoothOn U → X.IsHol → Y.IsAntiHol →
      (∀ z ∈ U, X.apply (cplx f) z = 0) →
      ∀ z ∈ U,
        complexEval2 (extDeriv η z) (cvfieldToComplexVec X z) (cvfieldToComplexVec Y z) =
          -CVField.d (cplx f) (X.bracket Y) z := by
    intro X Y hX hY hXh hYa hXf z hz
    have hc := Catlin.Cited.cartan_cvfield (r := ∞) (by simp) hU hη hX hY z hz
    rw [hev_eq Y, hev_eq X, complexEval1_formFiberToAlt_dHol (cplx f) (X.bracket Y) z] at hc
    have hdY0 : ∀ w ∈ U, CVField.d (cplx f) Y w = 0 := by
      intro w _
      rw [CVField.IsAntiHol] at hYa
      simp [CVField.d, dAt_def, hYa]
    have hdX0 : ∀ w ∈ U, CVField.d (cplx f) X w = 0 :=
      d_eq_zero_of_pure_tangent (cplx f) (Or.inl hXh) (fun _ => hXf)
    have hXY0 : X.apply (CVField.d (cplx f) Y) z = 0 :=
      apply_eq_zero_of_eqOn_zero hU X hdY0 hz
    have hYX0 : Y.apply (CVField.d (cplx f) X) z = 0 :=
      apply_eq_zero_of_eqOn_zero hU Y hdX0 hz
    rw [hXY0, hYX0, sub_self, zero_sub] at hc
    exact hc
  -- Step 3: Steps 1--2 give `∂f([X, Y]) = ∂∂̄f(X, Y)` for opposite types (`(1,0),(0,1)` and `(0,1),(1,0)` via antisymmetry).
  have step3 : ∀ (X Y : CVField n),
      X.SmoothOn U → Y.SmoothOn U →
      ((X.IsHol ∧ Y.IsAntiHol) ∨ (X.IsAntiHol ∧ Y.IsHol)) →
      (X.IsHol → ∀ z ∈ U, X.apply (cplx f) z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply (cplx f) z = 0) →
      ∀ z ∈ U, CVField.d (cplx f) (X.bracket Y) z = CVField.ddbar (cplx f) X Y z := by
    intro X Y hX hY hOpp hXf hYf z hz
    rcases hOpp with ⟨hXh, hYa⟩ | ⟨hXa, hYh⟩
    · have h1 := (step1 X Y hz).2
      have h2 := step2 X Y hX hY hXh hYa (hXf hXh) z hz
      linear_combination h2 - h1
    · have h1 := (step1 Y X hz).2
      have h2 := step2 Y X hY hX hYh hXa (hYf hYh) z hz
      have hYX : CVField.d (cplx f) (Y.bracket X) z = CVField.ddbar (cplx f) Y X z := by
        linear_combination h2 - h1
      rw [d_bracket_antisymm (cplx f) X Y z, hYX, CVField.ddbar_antisymm, neg_neg]
  -- Step 4: Same-type pairs `(1,0),(1,0)` and `(0,1),(0,1)`: both `∂f([X, Y])` and `∂∂̄f(X, Y)` vanish.
  have step4 : ∀ (X Y : CVField n),
      X.SmoothOn U → Y.SmoothOn U →
      ((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
      (X.IsHol → ∀ z ∈ U, X.apply (cplx f) z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply (cplx f) z = 0) →
      ∀ z ∈ U,
        CVField.d (cplx f) (X.bracket Y) z = 0 ∧ CVField.ddbar (cplx f) X Y z = 0 := by
    intro X Y hX hY hSame hXf hYf z hz
    rcases hSame with ⟨hXh, hYh⟩ | ⟨hXa, hYa⟩
    · have hdd : CVField.ddbar (cplx f) X Y z = 0 := by
        rw [CVField.IsHol] at hXh hYh
        simp [CVField.ddbar, leviAt_def, hXh, hYh]
      have h1 := (step1 X Y hz).2
      have hc := Catlin.Cited.cartan_cvfield (r := ∞) (by simp) hU hη hX hY z hz
      rw [hev_eq Y, hev_eq X, complexEval1_formFiberToAlt_dHol (cplx f) (X.bracket Y) z] at hc
      have hdY0 : ∀ w ∈ U, CVField.d (cplx f) Y w = 0 :=
        d_eq_zero_of_pure_tangent (cplx f) (Or.inl hYh) hYf
      have hdX0 : ∀ w ∈ U, CVField.d (cplx f) X w = 0 :=
        d_eq_zero_of_pure_tangent (cplx f) (Or.inl hXh) hXf
      have hXY0 : X.apply (CVField.d (cplx f) Y) z = 0 :=
        apply_eq_zero_of_eqOn_zero hU X hdY0 hz
      have hYX0 : Y.apply (CVField.d (cplx f) X) z = 0 :=
        apply_eq_zero_of_eqOn_zero hU Y hdX0 hz
      have hd0 : CVField.d (cplx f) (X.bracket Y) z = 0 := by
        rw [hXY0, hYX0, sub_self, zero_sub, h1, hdd, neg_zero] at hc
        exact neg_eq_zero.mp hc.symm
      exact ⟨hd0, hdd⟩
    · have hdd : CVField.ddbar (cplx f) X Y z = 0 := by
        rw [CVField.IsAntiHol] at hXa hYa
        simp [CVField.ddbar, leviAt_def, hXa, hYa]
      have hbr : (X.bracket Y).hol = 0 := by
        rw [CVField.IsAntiHol] at hXa hYa
        funext w
        apply Cn.ext
        intro j
        have h0 : VField.coeff (0 : VField n) j = fun _ => 0 := rfl
        simp [CVField.bracket, hXa, hYa, h0]
      have hd0 : CVField.d (cplx f) (X.bracket Y) z = 0 := by
        simp [CVField.d, dAt_def, hbr]
      exact ⟨hd0, hdd⟩
  -- Combined pairwise statement from Steps 3 and 4.
  have hpair : ∀ X Y : CVField n,
      X.SmoothOn U → Y.SmoothOn U → X.IsPure → Y.IsPure →
      (X.IsHol → ∀ z ∈ U, X.apply (cplx f) z = 0) →
      (X.IsAntiHol → ∀ z ∈ U, X.conjugate.apply (cplx f) z = 0) →
      (Y.IsHol → ∀ z ∈ U, Y.apply (cplx f) z = 0) →
      (Y.IsAntiHol → ∀ z ∈ U, Y.conjugate.apply (cplx f) z = 0) →
      ∀ z ∈ U,
        CVField.d (cplx f) (X.bracket Y) z = CVField.ddbar (cplx f) X Y z ∧
        (((X.IsHol ∧ Y.IsHol) ∨ (X.IsAntiHol ∧ Y.IsAntiHol)) →
          CVField.d (cplx f) (X.bracket Y) z = 0 ∧ CVField.ddbar (cplx f) X Y z = 0) := by
    intro X Y hX hY hXp hYp hXf _ hYf _ z hz
    refine ⟨?_, fun hsame => step4 X Y hX hY hsame hXf hYf z hz⟩
    rcases hXp with hXh | hXa <;> rcases hYp with hYh | hYa
    · have h0 := step4 X Y hX hY (Or.inl ⟨hXh, hYh⟩) hXf hYf z hz
      exact h0.1.trans h0.2.symm
    · exact step3 X Y hX hY (Or.inl ⟨hXh, hYa⟩) hXf hYf z hz
    · exact step3 X Y hX hY (Or.inr ⟨hXa, hYh⟩) hXf hYf z hz
    · have h0 := step4 X Y hX hY (Or.inr ⟨hXa, hYa⟩) hXf hYf z hz
      exact h0.1.trans h0.2.symm
  -- Step 5: List consequence (`evalListD (cplx f) Ls = evalListDdbar (cplx f) Ls` on `U`).
  have step5 : ∀ Ls : _root_.List (CVField n),
      C84.IsPureFieldList U Ls →
      (∀ L ∈ Ls,
        (L.IsHol → ∀ z ∈ U, L.apply (cplx f) z = 0) ∧
        (L.IsAntiHol → ∀ z ∈ U, L.conjugate.apply (cplx f) z = 0)) →
      ∀ z ∈ U, C84.evalListD (cplx f) Ls z = C84.evalListDdbar (cplx f) Ls z := by
    intro Ls hLs htan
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
          rw [C84.evalListD_pair, C84.evalListDdbar_pair]
          have hL_mem : L ∈ ([L, M] : _root_.List (CVField n)) := by simp
          have hM_mem : M ∈ ([L, M] : _root_.List (CVField n)) := by simp
          exact (hpair L M (hLs.2 L hL_mem).1 (hLs.2 M hM_mem).1
            (hLs.2 L hL_mem).2 (hLs.2 M hM_mem).2
            (htan L hL_mem).1 (htan L hL_mem).2
            (htan M hM_mem).1 (htan M hM_mem).2 z hz).1
        · have hlen : 2 ≤ (M :: N :: tail').length := by simp
          have hrest_pure : C84.IsPureFieldList U (M :: N :: tail') :=
            ⟨hlen, fun K hK => hLs.2 K (_root_.List.mem_cons_of_mem L hK)⟩
          have hrest_tan : ∀ K ∈ (M :: N :: tail'),
              (K.IsHol → ∀ w ∈ U, K.apply (cplx f) w = 0) ∧
              (K.IsAntiHol → ∀ w ∈ U, K.conjugate.apply (cplx f) w = 0) :=
            fun K hK => htan K (_root_.List.mem_cons_of_mem L hK)
          have ih_eq := ih hrest_pure hrest_tan
          intro z hz
          rw [C84.evalListD_cons_of_two_le _ L hlen, C84.evalListDdbar_cons_of_two_le _ L hlen]
          exact apply_congr_of_eqOn hU L ih_eq hz
  exact ⟨hpair, step5⟩

end Catlin.C87.W7b

import Catlin.DF78.W3b.NullTangentFields
import Catlin.DF78.W3b.MemNullSpaceIff
import Catlin.DF78.W3b.BracketCoord
import Catlin.Cited.TangentDerivative
import Catlin.Cited.Leibniz

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.DF78

private theorem bracket_smoothOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X Y : CVField N} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  refine ⟨(VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_,
    (VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_⟩
  · exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem bracket_mem_realTangent {N : ℕ} {U M : Set (Cn N)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {X Y : CVField N} (hX_sm : X.SmoothOn U) (hY_sm : Y.SmoothOn U)
    (hX_real : IsRealOn U X) (hY_real : IsRealOn U Y)
    (hX_tan : ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    (hY_tan : ∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) :
    ∀ z ∈ M, (X.bracket Y).hol z ∈ Catlin.C84.realTangent M z := by
  intro z hzM φ ⟨W, hW_open, hzW, hφ_sm, hφ_van⟩
  have hzU : z ∈ U := hMU hzM
  have hbr_real : IsRealOn U (X.bracket Y) := IsRealOn.bracket hU hX_real hY_real
  suffices h0 : (X.bracket Y).apply (cplx φ) z = 0 by
    have hre := hbr_real.apply_cplx hzU φ
    rw [h0] at hre
    exact Complex.ofReal_eq_zero.mp hre.symm
  let V : Set (Cn N) := U ∩ W
  have hV_open : IsOpen V := hU.inter hW_open
  have hzV : z ∈ V := ⟨hzU, hzW⟩
  have hX_V : X.SmoothOn V :=
    ⟨hX_sm.1.mono Set.inter_subset_left, hX_sm.2.mono Set.inter_subset_left⟩
  have hY_V : Y.SmoothOn V :=
    ⟨hY_sm.1.mono Set.inter_subset_left, hY_sm.2.mono Set.inter_subset_left⟩
  have hφ_V : ContDiffOn ℝ ∞ (cplx φ) V := (hφ_sm.mono Set.inter_subset_right).cplx
  have hvan_apply : ∀ {A B : CVField N},
      B.SmoothOn V →
      IsRealOn U A → IsRealOn U B →
      (∀ w ∈ M, A.hol w ∈ Catlin.C84.realTangent M w) →
      (∀ w ∈ M, B.hol w ∈ Catlin.C84.realTangent M w) →
      A.apply (B.apply (cplx φ)) z = 0 := by
    intro A B hB_V hA_real hB_real hA_tan hB_tan
    have hBφ_sm : ContDiffOn ℝ ∞ (B.apply (cplx φ)) V := hB_V.apply_contDiffOn hV_open hφ_V
    have hBφ_diff : DifferentiableAt ℝ (B.apply (cplx φ)) z :=
      (hBφ_sm.contDiffAt (hV_open.mem_nhds hzV)).differentiableAt (by simp)
    have hBφ_van : ∀ w ∈ M ∩ V, B.apply (cplx φ) w = 0 := by
      rintro w ⟨hwM, hwU, hwW⟩
      have hfd : fderiv ℝ φ w (B.hol w) = 0 :=
        hB_tan w hwM φ ⟨W, hW_open, hwW, hφ_sm, hφ_van⟩
      rw [hB_real.apply_cplx hwU φ, hfd]
      simp
    exact Catlin.Cited.tangentDerivative_realCVField_on hM hV_open hzM hzV
      (hA_real z hzU) (hA_tan z hzM) hBφ_diff hBφ_van
  rw [CVField.SmoothOn.bracket_apply hX_V hY_V hφ_V hV_open hzV,
    hvan_apply hY_V hX_real hY_real hX_tan hY_tan,
    hvan_apply hX_V hY_real hX_real hY_tan hX_tan, sub_zero]

private theorem dzbar_sum {N : ℕ} {ι : Type*} [DecidableEq ι] (l : Fin N) (s : Finset ι)
    {F : ι → Cn N → ℂ} {z : Cn N} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dzbar l (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dzbar l (F i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp [dzbar, dzbarDir]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (F a) z := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z :=
      DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    change dzbar l (F a + fun w => ∑ i ∈ s, F i w) z = _
    rw [Catlin.dzbar_add l ha_diff hs_diff, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- [df78:prop:2] Diederich–Fornæss Proposition 2: module and Lie-bracket closure of null-tangent vector fields and Levi-nullity from bracket generation. -/
theorem prop2 {N : ℕ} {U : Set (Cn N)} {r : Cn N → ℝ} {M : Set (Cn N)}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U) (hpsh : Catlin.C84.IsPshOn U r)
    (hMU : M ⊆ U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) :
    ((0 : CVField N) ∈ nullTangentFields U r M ∧
      (∀ X ∈ nullTangentFields U r M, ∀ Y ∈ nullTangentFields U r M,
        X + Y ∈ nullTangentFields U r M) ∧
      (∀ (c : ℝ), ∀ X ∈ nullTangentFields U r M,
        c • X ∈ nullTangentFields U r M) ∧
      (∀ X ∈ nullTangentFields U r M, ∀ f : Cn N → ℝ, ContDiffOn ℝ ∞ f U →
        smulRealFn f X ∈ nullTangentFields U r M)) ∧
    (∀ X ∈ nullTangentFields U r M, ∀ Y ∈ nullTangentFields U r M,
      X.bracket Y ∈ nullTangentFields U r M) ∧
    (∀ L : VField N, ContDiffOn ℝ ∞ L U →
      (∀ z ∈ M, (reField L).hol z ∈ Catlin.C84.realTangent M z ∧
        (imField L).hol z ∈ Catlin.C84.realTangent M z) →
      (∀ z ∈ M, L.apply (cplx r) z = 0) →
      (∀ z ∈ M, leviAt (cplx r) z (L z) (L z) = 0) →
      (∀ Y : CVField N,
        (∃ (m : ℕ) (f : Fin m → Cn N → ℝ) (B : Fin m → CVField N),
          (∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U) ∧
          (∀ i : Fin m, B i ∈ iteratedBrackets ({reField L, imField L} : Set (CVField N))) ∧
          ∀ z ∈ U, Y.hol z = (∑ i : Fin m, smulRealFn (f i) (B i)).hol z ∧
            Y.bar z = (∑ i : Fin m, smulRealFn (f i) (B i)).bar z) →
        Y ∈ nullTangentFields U r M) ∧
      (∀ z ∈ M,
        Catlin.C84.realTangent M z =
          Submodule.span ℝ
            ((fun B : CVField N => B.hol z) ''
              iteratedBrackets ({reField L, imField L} : Set (CVField N))) →
        ∀ X ∈ Catlin.C84.realTangent M z,
          X ∈ nullSpace r z ∧ dAt (cplx r) z X = 0 ∧ leviAt (cplx r) z X X = 0)) := by
  have hr_cplx : ContDiffOn ℝ ∞ (cplx r) U := hr.cplx
  have step1 :
      (0 : CVField N) ∈ nullTangentFields U r M ∧
        (∀ X ∈ nullTangentFields U r M, ∀ Y ∈ nullTangentFields U r M,
          X + Y ∈ nullTangentFields U r M) ∧
        (∀ (c : ℝ), ∀ X ∈ nullTangentFields U r M,
          c • X ∈ nullTangentFields U r M) ∧
        (∀ X ∈ nullTangentFields U r M, ∀ f : Cn N → ℝ, ContDiffOn ℝ ∞ f U →
          smulRealFn f X ∈ nullTangentFields U r M) :=
    ⟨zero_mem_nullTangentFields U r M,
     fun _ hX _ hY => add_mem_nullTangentFields hX hY,
     fun c _ hX => smul_mem_nullTangentFields c hX,
     fun _ hX _ hf => smulRealFn_mem_nullTangentFields hf hX⟩
  have hbracket :
      ∀ X ∈ nullTangentFields U r M, ∀ Y ∈ nullTangentFields U r M,
        X.bracket Y ∈ nullTangentFields U r M := by
    intro X hX Y hY
    let a : Fin N → Cn N → ℂ := fun j => X.apply (fun w => w j)
    let b : Fin N → Cn N → ℂ := fun j => Y.apply (fun w => w j)
    have ha_eq : ∀ j : Fin N, ∀ w : Cn N, a j w = X.hol w j :=
      fun j w => apply_coord_eq_hol X j w
    have hb_eq : ∀ j : Fin N, ∀ w : Cn N, b j w = Y.hol w j :=
      fun j w => apply_coord_eq_hol Y j w
    have ha_sm : ∀ j : Fin N, ContDiffOn ℝ ∞ (a j) U := by
      intro j
      have hcoef : ContDiffOn ℝ ∞ (X.hol.coeff j) U :=
        (VField.contDiffOn_iff_coeff X.hol U).mp hX.1.1 j
      exact hcoef.congr fun w _ => ha_eq j w
    have hb_sm : ∀ j : Fin N, ContDiffOn ℝ ∞ (b j) U := by
      intro j
      have hcoef : ContDiffOn ℝ ∞ (Y.hol.coeff j) U :=
        (VField.contDiffOn_iff_coeff Y.hol U).mp hY.1.1 j
      exact hcoef.congr fun w _ => hb_eq j w
    have hX_bc := bracketCoord hU hX.1 hX.2.1 hY.1 hY.2.1
    have hY_bc := bracketCoord hU hY.1 hY.2.1 hX.1 hX.2.1
    have step2 :
        (X.bracket Y).SmoothOn U ∧ IsRealOn U (X.bracket Y) ∧
          ∀ z ∈ M, (X.bracket Y).hol z ∈ Catlin.C84.realTangent M z :=
      ⟨bracket_smoothOn hU hX.1 hY.1, IsRealOn.bracket hU hX.2.1 hY.2.1,
        bracket_mem_realTangent hU hM hMU hX.1 hY.1 hX.2.1 hY.2.1
          (fun z hz => (hX.2.2 z hz).1) (fun z hz => (hY.2.2 z hz).1)⟩
    have step3_to_13 : ∀ z ∈ M, (X.bracket Y).hol z ∈ nullSpace r z := by
      intro z hz
      have hzU : z ∈ U := hMU hz
      have hr2_z : ContDiffAt ℝ 2 (cplx r) z :=
        (hr_cplx.contDiffAt (hU.mem_nhds hzU)).of_le (by simp)
      have hdz_sm : ∀ j : Fin N, ContDiffOn ℝ ∞ (dz j (cplx r)) U :=
        fun j => hr_cplx.dz hU j
      have hdzbar_sm : ∀ k : Fin N, ContDiffOn ℝ ∞ (dzbar k (cplx r)) U :=
        fun k => hr_cplx.dzbar hU k
      have hdz_dzbar_sm : ∀ j k : Fin N, ContDiffOn ℝ ∞ (dz j (dzbar k (cplx r))) U :=
        fun j k => (hdzbar_sm k).dz hU j
      have step3 :
          let φ : Cn N → ℂ := fun w => ∑ j : Fin N, dz j (cplx r) w * b j w
          let φ' : Cn N → ℂ := fun w => ∑ j : Fin N, dz j (cplx r) w * a j w
          (∀ w ∈ M, φ w = 0 ∧ φ' w = 0) ∧ X.apply φ z = 0 ∧ Y.apply φ' z = 0 := by
        intro φ φ'
        have hvan : ∀ w ∈ M, φ w = 0 ∧ φ' w = 0 := by
          intro w hw
          refine ⟨?_, ?_⟩
          · change ∑ j : Fin N, dz j (cplx r) w * b j w = 0
            simp_rw [hb_eq]
            exact dAt_eq_zero_of_mem_nullSpace (hY.2.2 w hw).2
          · change ∑ j : Fin N, dz j (cplx r) w * a j w = 0
            simp_rw [ha_eq]
            exact dAt_eq_zero_of_mem_nullSpace (hX.2.2 w hw).2
        have hφ_sm : ContDiffOn ℝ ∞ φ U :=
          ContDiffOn.sum fun j _ => (hdz_sm j).mul (hb_sm j)
        have hφ'_sm : ContDiffOn ℝ ∞ φ' U :=
          ContDiffOn.sum fun j _ => (hdz_sm j).mul (ha_sm j)
        have hφ_diff : DifferentiableAt ℝ φ z :=
          (hφ_sm.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hφ'_diff : DifferentiableAt ℝ φ' z :=
          (hφ'_sm.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        refine ⟨hvan, ?_, ?_⟩
        · exact Catlin.Cited.tangentDerivative_nullTangentFields_on hM hU hX hz hzU hφ_diff
            fun w hw => (hvan w hw.1).1
        · exact Catlin.Cited.tangentDerivative_nullTangentFields_on hM hU hY hz hzU hφ'_diff
            fun w hw => (hvan w hw.1).2
      have step4 :
          dAt (cplx r) z ((X.bracket Y).hol z) =
            -∑ j : Fin N, X.apply (dz j (cplx r)) z * b j z +
              ∑ j : Fin N, Y.apply (dz j (cplx r)) z * a j z := by
        let φ : Cn N → ℂ := fun w => ∑ j : Fin N, dz j (cplx r) w * b j w
        let φ' : Cn N → ℂ := fun w => ∑ j : Fin N, dz j (cplx r) w * a j w
        have hdz_diff : ∀ j : Fin N, DifferentiableAt ℝ (dz j (cplx r)) z := fun j =>
          ((hdz_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have ha_diff : ∀ j : Fin N, DifferentiableAt ℝ (a j) z := fun j =>
          ((ha_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hb_diff : ∀ j : Fin N, DifferentiableAt ℝ (b j) z := fun j =>
          ((hb_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hXφ : X.apply φ z =
            ∑ j : Fin N, (X.apply (dz j (cplx r)) z * b j z +
              dz j (cplx r) z * X.apply (b j) z) := by
          dsimp only [φ]
          rw [X.apply_sum Finset.univ fun j _ => (hdz_diff j).fun_mul (hb_diff j)]
          exact Finset.sum_congr rfl fun j _ => X.apply_mul (hdz_diff j) (hb_diff j)
        have hYφ' : Y.apply φ' z =
            ∑ j : Fin N, (Y.apply (dz j (cplx r)) z * a j z +
              dz j (cplx r) z * Y.apply (a j) z) := by
          dsimp only [φ']
          rw [Y.apply_sum Finset.univ fun j _ => (hdz_diff j).fun_mul (ha_diff j)]
          exact Finset.sum_congr rfl fun j _ => Y.apply_mul (hdz_diff j) (ha_diff j)
        rw [Finset.sum_add_distrib] at hXφ hYφ'
        have hX0 : X.apply φ z = 0 := step3.2.1
        have hY0 : Y.apply φ' z = 0 := step3.2.2
        have hcoord : ∀ j : Fin N,
            (X.bracket Y).hol z j = X.apply (b j) z - Y.apply (a j) z := fun j => by
          rw [← apply_coord_eq_hol (X.bracket Y) j z]
          exact hX_bc.1 j z hzU
        calc
          dAt (cplx r) z ((X.bracket Y).hol z)
              = ∑ j : Fin N, dz j (cplx r) z * (X.apply (b j) z - Y.apply (a j) z) := by
                rw [dAt_def]
                exact Finset.sum_congr rfl fun j _ => by rw [hcoord j]
          _ = (∑ j : Fin N, dz j (cplx r) z * X.apply (b j) z) -
                ∑ j : Fin N, dz j (cplx r) z * Y.apply (a j) z := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
          _ = -∑ j : Fin N, X.apply (dz j (cplx r)) z * b j z +
                ∑ j : Fin N, Y.apply (dz j (cplx r)) z * a j z := by
                linear_combination (hXφ.symm.trans hX0) - (hYφ'.symm.trans hY0)
      have step5 :
          -∑ j : Fin N, X.apply (dz j (cplx r)) z * b j z +
              ∑ j : Fin N, Y.apply (dz j (cplx r)) z * a j z =
            ∑ k : Fin N, starRingEnd ℂ (b k z) * (∑ j : Fin N, dz j (dzbar k (cplx r)) z * a j z) -
              ∑ k : Fin N, starRingEnd ℂ (a k z) * (∑ j : Fin N, dz j (dzbar k (cplx r)) z * b j z) := by
        have hX_exp : ∀ j : Fin N,
            X.apply (dz j (cplx r)) z =
              (∑ k : Fin N, a k z * dz k (dz j (cplx r)) z) +
                ∑ k : Fin N, starRingEnd ℂ (a k z) * dzbar k (dz j (cplx r)) z := fun j =>
          hX_bc.2 (dz j (cplx r)) ((hdz_sm j).of_le (by simp)) z hzU
        have hY_exp : ∀ j : Fin N,
            Y.apply (dz j (cplx r)) z =
              (∑ k : Fin N, b k z * dz k (dz j (cplx r)) z) +
                ∑ k : Fin N, starRingEnd ℂ (b k z) * dzbar k (dz j (cplx r)) z := fun j =>
          hY_bc.2 (dz j (cplx r)) ((hdz_sm j).of_le (by simp)) z hzU
        have hhol_cancel :
            (∑ j : Fin N, (∑ k : Fin N, a k z * dz k (dz j (cplx r)) z) * b j z) =
              ∑ j : Fin N, (∑ k : Fin N, b k z * dz k (dz j (cplx r)) z) * a j z := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Catlin.Cited.leibniz_dz_comm hr2_z k j]
          ring
        have hanti_X :
            (∑ j : Fin N, (∑ k : Fin N, starRingEnd ℂ (a k z) * dzbar k (dz j (cplx r)) z) * b j z) =
              ∑ k : Fin N, starRingEnd ℂ (a k z) * (∑ j : Fin N, dz j (dzbar k (cplx r)) z * b j z) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Catlin.Cited.leibniz_dz_dzbar_comm hr2_z j k]
          ring
        have hanti_Y :
            (∑ j : Fin N, (∑ k : Fin N, starRingEnd ℂ (b k z) * dzbar k (dz j (cplx r)) z) * a j z) =
              ∑ k : Fin N, starRingEnd ℂ (b k z) * (∑ j : Fin N, dz j (dzbar k (cplx r)) z * a j z) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Catlin.Cited.leibniz_dz_dzbar_comm hr2_z j k]
          ring
        simp_rw [hX_exp, hY_exp, add_mul, Finset.sum_add_distrib]
        linear_combination -hhol_cancel - hanti_X + hanti_Y
      have step6 : dAt (cplx r) z ((X.bracket Y).hol z) = 0 := by
        rw [step4, step5]
        have ha_null : ∀ k : Fin N, ∑ j : Fin N, dz j (dzbar k (cplx r)) z * a j z = 0 := by
          intro k
          simp_rw [ha_eq]
          exact sum_hessian_eq_zero_of_mem_nullSpace (hX.2.2 z hz).2 k
        have hb_null : ∀ k : Fin N, ∑ j : Fin N, dz j (dzbar k (cplx r)) z * b j z = 0 := by
          intro k
          simp_rw [hb_eq]
          exact sum_hessian_eq_zero_of_mem_nullSpace (hY.2.2 z hz).2 k
        simp [ha_null, hb_null]
      have hlevi_real : ∀ (c : ℂ) (w : Cn N), w ∈ U →
          cplx (fun y => (leviAt (cplx r) y (Y.hol y + c • X.hol y) (Y.hol y + c • X.hol y)).re) w =
            leviAt (cplx r) w (Y.hol w + c • X.hol w) (Y.hol w + c • X.hol w) := by
        intro c w hw
        have hr2_w : ContDiffAt ℝ 2 r w := (hr.contDiffAt (hU.mem_nhds hw)).of_le (by simp)
        have hH := (complexHessian_isHermitian hr2_w).transpose
        let u := Y.hol w + c • X.hol w
        have him : (leviAt (cplx r) w u u).im = 0 := by
          rw [leviAt_eq_dotProduct_complexHessian]
          exact isHermitian_dotProduct_mulVec_im_zero hH (fun j => u j)
        dsimp only [u] at him
        apply Complex.ext
        · simp [cplx]
        · simp [cplx]
          exact him.symm
      have step7 :
          ∀ c : ℂ,
            let φ_c : Cn N → ℝ :=
              fun w => (leviAt (cplx r) w (Y.hol w + c • X.hol w) (Y.hol w + c • X.hol w)).re
            ContDiffOn ℝ ∞ φ_c U ∧ (∀ w ∈ U, 0 ≤ φ_c w) ∧ (∀ w ∈ M, φ_c w = 0) := by
        intro c φ_c
        let u : Cn N → Cn N := fun w => Y.hol w + c • X.hol w
        have hcu : ContDiffOn ℝ ∞ (fun w => c • X.hol w) U :=
          (contDiffOn_const (c := c)).smul hX.1.1
        have hu_sm : ContDiffOn ℝ ∞ u U := hY.1.1.add hcu
        have hu_comp : ∀ j : Fin N, ContDiffOn ℝ ∞ (fun w => u w j) U :=
          fun j => (VField.contDiffOn_iff_coeff u U).mp hu_sm j
        have hψ_sm : ContDiffOn ℝ ∞ (fun w => leviAt (cplx r) w (u w) (u w)) U := by
          have heq : (fun w => leviAt (cplx r) w (u w) (u w)) =
              fun w => ∑ j : Fin N, ∑ k : Fin N,
                dz j (dzbar k (cplx r)) w * u w j * starRingEnd ℂ (u w k) := by
            funext w
            exact leviAt_def (cplx r) w (u w) (u w)
          rw [heq]
          refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
          exact ((hdz_dzbar_sm j k).mul (hu_comp j)).mul
            (Complex.conjCLE.contDiff.comp_contDiffOn (hu_comp k))
        refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hψ_sm, ?_, ?_⟩
        · intro w hw
          exact hpsh.2 w hw (u w)
        · intro w hw
          have hwU : w ∈ U := hMU hw
          have hu_null : u w ∈ nullSpace r w :=
            Submodule.add_mem _ (hY.2.2 w hw).2 (Submodule.smul_mem _ c (hX.2.2 w hw).2)
          have hlevi0 : leviAt (cplx r) w (u w) (u w) = 0 :=
            ((memNullSpaceIff hU hr hpsh hwU (u w)).1.mp hu_null).2
          simp [φ_c, u, hlevi0]
      have step8 :
          ∀ (c : ℂ) (l : Fin N),
            let φ_c : Cn N → ℝ :=
              fun w => (leviAt (cplx r) w (Y.hol w + c • X.hol w) (Y.hol w + c • X.hol w)).re
            dzbar l (cplx φ_c) z = 0 := by
        intro c l φ_c
        obtain ⟨_, hnonneg, hvan⟩ := step7 c
        have hz0 : φ_c z = 0 := hvan z hz
        have hmin : IsLocalMin φ_c z := by
          refine Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => ?_
          rw [hz0]
          exact hnonneg w hw
        have hf0 : fderiv ℝ φ_c z = 0 := hmin.fderiv_eq_zero
        have hfc0 : ∀ v : Cn N, fderiv ℝ (cplx φ_c) z v = 0 := fun v => by
          rw [Catlin.C84.fderiv_cplx, hf0]
          simp
        simp [dzbar, dzbarDir, hfc0]
      have step9 :
          ∀ (c : ℂ) (l : Fin N),
            ∑ j : Fin N, ∑ k : Fin N,
              dzbar l (dz j (dzbar k (cplx r))) z *
                (Y.hol z j + c * X.hol z j) * starRingEnd ℂ (Y.hol z k + c * X.hol z k) = 0 := by
        intro c l
        let u : Cn N → Cn N := fun w => Y.hol w + c • X.hol w
        let φ_c : Cn N → ℝ := fun w => (leviAt (cplx r) w (u w) (u w)).re
        let ψ_c : Cn N → ℂ := fun w => leviAt (cplx r) w (u w) (u w)
        have hev : cplx φ_c =ᶠ[nhds z] ψ_c := by
          filter_upwards [hU.mem_nhds hzU] with w hw
          exact hlevi_real c w hw
        have hψ0 : dzbar l ψ_c z = 0 := by
          rw [← dzbar_congr_of_eventuallyEq hev l]
          exact step8 c l
        have hcu : ContDiffOn ℝ ∞ (fun w => c • X.hol w) U :=
          (contDiffOn_const (c := c)).smul hX.1.1
        have hu_sm : ContDiffOn ℝ ∞ u U := hY.1.1.add hcu
        have hu_comp : ∀ j : Fin N, ContDiffOn ℝ ∞ (fun w => u w j) U :=
          fun j => (VField.contDiffOn_iff_coeff u U).mp hu_sm j
        have hH_diff : ∀ j k : Fin N, DifferentiableAt ℝ (dz j (dzbar k (cplx r))) z :=
          fun j k => ((hdz_dzbar_sm j k).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hu_diff : ∀ j : Fin N, DifferentiableAt ℝ (fun w => u w j) z :=
          fun j => ((hu_comp j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hv_diff : ∀ k : Fin N, DifferentiableAt ℝ (fun w => starRingEnd ℂ (u w k)) z :=
          fun k => (Complex.conjCLE.differentiableAt.comp z (hu_diff k))
        have hu_null : u z ∈ nullSpace r z :=
          Submodule.add_mem _ (hY.2.2 z hz).2 (Submodule.smul_mem _ c (hX.2.2 z hz).2)
        have hexpand :
            dzbar l ψ_c z =
              (∑ j : Fin N, ∑ k : Fin N,
                dzbar l (dz j (dzbar k (cplx r))) z * u z j * starRingEnd ℂ (u z k)) +
              (∑ j : Fin N, dzbar l (fun w => u w j) z *
                (∑ k : Fin N, dz j (dzbar k (cplx r)) z * starRingEnd ℂ (u z k))) +
              (∑ k : Fin N, (∑ j : Fin N, dz j (dzbar k (cplx r)) z * u z j) *
                dzbar l (fun w => starRingEnd ℂ (u w k)) z) := by
          have hψ_eq : ψ_c = fun w => ∑ j : Fin N, ∑ k : Fin N,
              dz j (dzbar k (cplx r)) w * u w j * starRingEnd ℂ (u w k) := by
            funext w
            exact leviAt_def (cplx r) w (u w) (u w)
          rw [hψ_eq, dzbar_sum l Finset.univ fun j _ =>
            DifferentiableAt.fun_sum fun k _ => ((hH_diff j k).fun_mul (hu_diff j)).fun_mul (hv_diff k)]
          have hterm : ∀ j : Fin N,
              dzbar l (fun w => ∑ k : Fin N,
                dz j (dzbar k (cplx r)) w * u w j * starRingEnd ℂ (u w k)) z =
                (∑ k : Fin N,
                  dzbar l (dz j (dzbar k (cplx r))) z * u z j * starRingEnd ℂ (u z k)) +
                dzbar l (fun w => u w j) z *
                  (∑ k : Fin N, dz j (dzbar k (cplx r)) z * starRingEnd ℂ (u z k)) +
                ∑ k : Fin N, (dz j (dzbar k (cplx r)) z * u z j) *
                  dzbar l (fun w => starRingEnd ℂ (u w k)) z := by
            intro j
            rw [dzbar_sum l Finset.univ fun k _ =>
              ((hH_diff j k).fun_mul (hu_diff j)).fun_mul (hv_diff k)]
            have hjk : ∀ k : Fin N,
                dzbar l (fun w => dz j (dzbar k (cplx r)) w * u w j * starRingEnd ℂ (u w k)) z =
                  dzbar l (dz j (dzbar k (cplx r))) z * u z j * starRingEnd ℂ (u z k) +
                  dzbar l (fun w => u w j) z * (dz j (dzbar k (cplx r)) z * starRingEnd ℂ (u z k)) +
                  (dz j (dzbar k (cplx r)) z * u z j) * dzbar l (fun w => starRingEnd ℂ (u w k)) z := by
              intro k
              have h1 : dzbar l (fun w => dz j (dzbar k (cplx r)) w * u w j * starRingEnd ℂ (u w k)) z =
                  dzbar l (fun w => dz j (dzbar k (cplx r)) w * u w j) z * starRingEnd ℂ (u z k) +
                    (dz j (dzbar k (cplx r)) z * u z j) * dzbar l (fun w => starRingEnd ℂ (u w k)) z :=
                Catlin.Cited.leibniz_dzbar_mul ((hH_diff j k).fun_mul (hu_diff j)) (hv_diff k) l
              have h2 : dzbar l (fun w => dz j (dzbar k (cplx r)) w * u w j) z =
                  dzbar l (dz j (dzbar k (cplx r))) z * u z j +
                    dz j (dzbar k (cplx r)) z * dzbar l (fun w => u w j) z :=
                Catlin.Cited.leibniz_dzbar_mul (hH_diff j k) (hu_diff j) l
              rw [h1, h2]
              ring
            simp_rw [hjk, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul]
        have hrem1 : ∀ j : Fin N,
            (∑ k : Fin N, dz j (dzbar k (cplx r)) z * starRingEnd ℂ (u z k)) = 0 := by
          intro j
          have hlevi : leviAt (cplx r) z (Cn.e j) (u z) = 0 :=
            ((memNullSpaceIff hU hr hpsh hzU (u z)).2 hu_null (Cn.e j)).2
          rw [leviAt_def, Finset.sum_eq_single j] at hlevi
          · simpa [Cn.e_apply] using hlevi
          · intro a _ haj
            simp [haj]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        have hrem2 : ∀ k : Fin N,
            (∑ j : Fin N, dz j (dzbar k (cplx r)) z * u z j) = 0 :=
          sum_hessian_eq_zero_of_mem_nullSpace hu_null
        rw [hexpand] at hψ0
        simp only [hrem1, hrem2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hψ0
        simpa [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hψ0
      have step10 :
          ∀ l : Fin N,
            let T_l : Cn N → Cn N → ℂ := fun u v =>
              ∑ j : Fin N, ∑ k : Fin N,
                dzbar l (dz j (dzbar k (cplx r))) z * u j * starRingEnd ℂ (v k)
            T_l (Y.hol z) (X.hol z) = 0 ∧ T_l (X.hol z) (Y.hol z) = 0 := by
        intro l T_l
        let A := T_l (X.hol z) (X.hol z)
        let B := T_l (Y.hol z) (Y.hol z)
        let P := T_l (Y.hol z) (X.hol z)
        let Q := T_l (X.hol z) (Y.hol z)
        have hpoly : ∀ c : ℂ, B + starRingEnd ℂ c * P + c * Q + (c * starRingEnd ℂ c) * A = 0 := by
          intro c
          have h9 := step9 c l
          have hexp :
              (∑ j : Fin N, ∑ k : Fin N,
                dzbar l (dz j (dzbar k (cplx r))) z *
                  (Y.hol z j + c * X.hol z j) * starRingEnd ℂ (Y.hol z k + c * X.hol z k)) =
                B + starRingEnd ℂ c * P + c * Q + (c * starRingEnd ℂ c) * A := by
            simp only [map_add, map_mul, T_l, A, B, P, Q, Finset.mul_sum]
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          rw [← hexp]
          exact h9
        have hc1 := hpoly 1
        have hcm1 := hpoly (-1)
        have hcI := hpoly Complex.I
        have hcmI := hpoly (-Complex.I)
        simp only [map_one, map_neg, Complex.conj_I] at hc1 hcm1 hcI hcmI
        have hPQ : P + Q = 0 := by linear_combination (hc1 - hcm1) / 2
        have hQP_I : Complex.I * (Q - P) = 0 := by linear_combination (hcI - hcmI) / 2
        have hQP : Q - P = 0 := (mul_eq_zero.mp hQP_I).resolve_left Complex.I_ne_zero
        refine ⟨?_, ?_⟩
        · linear_combination (hPQ - hQP) / 2
        · linear_combination (hPQ + hQP) / 2
      have step11 :
          ∀ l : Fin N,
            ∑ j : Fin N, dz j (dzbar l (cplx r)) z * ((X.bracket Y).hol z j) =
              -∑ j : Fin N, X.apply (dz j (dzbar l (cplx r))) z * b j z +
                ∑ j : Fin N, Y.apply (dz j (dzbar l (cplx r))) z * a j z := by
        intro l
        let g_l : Cn N → ℂ := dzbar l (cplx r)
        let ψ_l : Cn N → ℂ := fun w => ∑ j : Fin N, dz j g_l w * b j w
        let ψ'_l : Cn N → ℂ := fun w => ∑ j : Fin N, dz j g_l w * a j w
        have hvan : ∀ w ∈ M, ψ_l w = 0 ∧ ψ'_l w = 0 := by
          intro w hw
          refine ⟨?_, ?_⟩
          · change ∑ j : Fin N, dz j (dzbar l (cplx r)) w * b j w = 0
            simp_rw [hb_eq]
            exact sum_hessian_eq_zero_of_mem_nullSpace (hY.2.2 w hw).2 l
          · change ∑ j : Fin N, dz j (dzbar l (cplx r)) w * a j w = 0
            simp_rw [ha_eq]
            exact sum_hessian_eq_zero_of_mem_nullSpace (hX.2.2 w hw).2 l
        have hdz_gl_sm : ∀ j : Fin N, ContDiffOn ℝ ∞ (dz j g_l) U := fun j => hdz_dzbar_sm j l
        have hψ_sm : ContDiffOn ℝ ∞ ψ_l U :=
          ContDiffOn.sum fun j _ => (hdz_gl_sm j).mul (hb_sm j)
        have hψ'_sm : ContDiffOn ℝ ∞ ψ'_l U :=
          ContDiffOn.sum fun j _ => (hdz_gl_sm j).mul (ha_sm j)
        have hψ_diff : DifferentiableAt ℝ ψ_l z :=
          (hψ_sm.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hψ'_diff : DifferentiableAt ℝ ψ'_l z :=
          (hψ'_sm.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hX0 : X.apply ψ_l z = 0 :=
          Catlin.Cited.tangentDerivative_nullTangentFields_on hM hU hX hz hzU hψ_diff
            fun w hw => (hvan w hw.1).1
        have hY0 : Y.apply ψ'_l z = 0 :=
          Catlin.Cited.tangentDerivative_nullTangentFields_on hM hU hY hz hzU hψ'_diff
            fun w hw => (hvan w hw.1).2
        have hdz_gl_diff : ∀ j : Fin N, DifferentiableAt ℝ (dz j g_l) z := fun j =>
          ((hdz_gl_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have ha_diff : ∀ j : Fin N, DifferentiableAt ℝ (a j) z := fun j =>
          ((ha_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hb_diff : ∀ j : Fin N, DifferentiableAt ℝ (b j) z := fun j =>
          ((hb_sm j).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hXψ : X.apply ψ_l z =
            ∑ j : Fin N, (X.apply (dz j g_l) z * b j z +
              dz j g_l z * X.apply (b j) z) := by
          dsimp only [ψ_l]
          rw [X.apply_sum Finset.univ fun j _ => (hdz_gl_diff j).fun_mul (hb_diff j)]
          exact Finset.sum_congr rfl fun j _ => X.apply_mul (hdz_gl_diff j) (hb_diff j)
        have hYψ' : Y.apply ψ'_l z =
            ∑ j : Fin N, (Y.apply (dz j g_l) z * a j z +
              dz j g_l z * Y.apply (a j) z) := by
          dsimp only [ψ'_l]
          rw [Y.apply_sum Finset.univ fun j _ => (hdz_gl_diff j).fun_mul (ha_diff j)]
          exact Finset.sum_congr rfl fun j _ => Y.apply_mul (hdz_gl_diff j) (ha_diff j)
        rw [Finset.sum_add_distrib] at hXψ hYψ'
        have hcoord : ∀ j : Fin N,
            (X.bracket Y).hol z j = X.apply (b j) z - Y.apply (a j) z := fun j => by
          rw [← apply_coord_eq_hol (X.bracket Y) j z]
          exact hX_bc.1 j z hzU
        calc
          ∑ j : Fin N, dz j g_l z * ((X.bracket Y).hol z j)
              = ∑ j : Fin N, dz j g_l z * (X.apply (b j) z - Y.apply (a j) z) :=
                Finset.sum_congr rfl fun j _ => by rw [hcoord j]
          _ = (∑ j : Fin N, dz j g_l z * X.apply (b j) z) -
                ∑ j : Fin N, dz j g_l z * Y.apply (a j) z := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
          _ = -∑ j : Fin N, X.apply (dz j g_l) z * b j z +
                ∑ j : Fin N, Y.apply (dz j g_l) z * a j z := by
                linear_combination (hXψ.symm.trans hX0) - (hYψ'.symm.trans hY0)
      have step12 :
          ∀ l : Fin N,
            ∑ j : Fin N, dz j (dzbar l (cplx r)) z * ((X.bracket Y).hol z j) = 0 := by
        intro l
        let g_l : Cn N → ℂ := dzbar l (cplx r)
        rw [step11 l]
        change -∑ j : Fin N, X.apply (dz j g_l) z * b j z +
          ∑ j : Fin N, Y.apply (dz j g_l) z * a j z = 0
        have hgl_2 : ContDiffAt ℝ 2 g_l z :=
          ((hdzbar_sm l).contDiffAt (hU.mem_nhds hzU)).of_le (by simp)
        have hX_exp : ∀ j : Fin N,
            X.apply (dz j g_l) z =
              (∑ k : Fin N, a k z * dz k (dz j g_l) z) +
                ∑ k : Fin N, starRingEnd ℂ (a k z) * dzbar k (dz j g_l) z := fun j =>
          hX_bc.2 (dz j g_l) ((hdz_dzbar_sm j l).of_le (by simp)) z hzU
        have hY_exp : ∀ j : Fin N,
            Y.apply (dz j g_l) z =
              (∑ k : Fin N, b k z * dz k (dz j g_l) z) +
                ∑ k : Fin N, starRingEnd ℂ (b k z) * dzbar k (dz j g_l) z := fun j =>
          hY_bc.2 (dz j g_l) ((hdz_dzbar_sm j l).of_le (by simp)) z hzU
        have hhol_cancel :
            (∑ j : Fin N, (∑ k : Fin N, a k z * dz k (dz j g_l) z) * b j z) =
              ∑ j : Fin N, (∑ k : Fin N, b k z * dz k (dz j g_l) z) * a j z := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Catlin.Cited.leibniz_dz_comm hgl_2 k j]
          ring
        have hcomm3 : ∀ j k : Fin N,
            dzbar k (dz j (dzbar l (cplx r))) z = dzbar l (dz j (dzbar k (cplx r))) z := by
          intro j k
          have hev1 : dz j (dzbar l (cplx r)) =ᶠ[nhds z] dzbar l (dz j (cplx r)) := by
            filter_upwards [hU.mem_nhds hzU] with w hw
            have hr2_w : ContDiffAt ℝ 2 (cplx r) w :=
              (hr_cplx.contDiffAt (hU.mem_nhds hw)).of_le (by simp)
            exact Catlin.Cited.leibniz_dz_dzbar_comm hr2_w j l
          have hev2 : dzbar k (dz j (cplx r)) =ᶠ[nhds z] dz j (dzbar k (cplx r)) := by
            filter_upwards [hU.mem_nhds hzU] with w hw
            have hr2_w : ContDiffAt ℝ 2 (cplx r) w :=
              (hr_cplx.contDiffAt (hU.mem_nhds hw)).of_le (by simp)
            exact (Catlin.Cited.leibniz_dz_dzbar_comm hr2_w j k).symm
          have hdz_j_2 : ContDiffAt ℝ 2 (dz j (cplx r)) z :=
            ((hdz_sm j).contDiffAt (hU.mem_nhds hzU)).of_le (by simp)
          rw [dzbar_congr_of_eventuallyEq hev1 k, Catlin.Cited.leibniz_dzbar_comm hdz_j_2 k l,
            dzbar_congr_of_eventuallyEq hev2 l]
        let T_l : Cn N → Cn N → ℂ := fun u v =>
          ∑ j : Fin N, ∑ k : Fin N,
            dzbar l (dz j (dzbar k (cplx r))) z * u j * starRingEnd ℂ (v k)
        have hanti_X :
            (∑ j : Fin N, (∑ k : Fin N, starRingEnd ℂ (a k z) * dzbar k (dz j g_l) z) * b j z) =
              T_l (Y.hol z) (X.hol z) := by
          simp_rw [Finset.sum_mul, hb_eq, ha_eq]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hcomm3 j k]
          ring
        have hanti_Y :
            (∑ j : Fin N, (∑ k : Fin N, starRingEnd ℂ (b k z) * dzbar k (dz j g_l) z) * a j z) =
              T_l (X.hol z) (Y.hol z) := by
          simp_rw [Finset.sum_mul, ha_eq, hb_eq]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hcomm3 j k]
          ring
        obtain ⟨hT1, hT2⟩ := step10 l
        simp_rw [hX_exp, hY_exp, add_mul, Finset.sum_add_distrib]
        linear_combination -hhol_cancel - hanti_X + hanti_Y - hT1 + hT2
      have step13 : (X.bracket Y).hol z ∈ nullSpace r z :=
        (mem_nullSpace_iff r z ((X.bracket Y).hol z)).mpr ⟨step6, step12⟩
      exact step13
    exact ⟨step2.1, step2.2.1, fun z hz => ⟨step2.2.2 z hz, step3_to_13 z hz⟩⟩
  have step14 :
      ∀ L : VField N, ContDiffOn ℝ ∞ L U →
        (∀ z ∈ M, (reField L).hol z ∈ Catlin.C84.realTangent M z ∧
          (imField L).hol z ∈ Catlin.C84.realTangent M z) →
        (∀ z ∈ M, L.apply (cplx r) z = 0) →
        (∀ z ∈ M, leviAt (cplx r) z (L z) (L z) = 0) →
        reField L ∈ nullTangentFields U r M ∧ imField L ∈ nullTangentFields U r M := by
    intro L hL_sm hL_tan hLr hLlevi
    have hL_null : ∀ z ∈ M, L z ∈ nullSpace r z := by
      intro z hz
      have hd : dAt (cplx r) z (L z) = 0 := by
        have heq : dAt (cplx r) z (L z) = L.apply (cplx r) z := by
          rw [dAt_def, VField.apply_def]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [heq]
        exact hLr z hz
      exact (memNullSpaceIff hU hr hpsh (hMU hz) (L z)).1.mpr ⟨hd, hLlevi z hz⟩
    exact ⟨reField_mem_nullTangentFields hL_sm (fun z hz => (hL_tan z hz).1) hL_null,
      imField_mem_nullTangentFields hL_sm (fun z hz => (hL_tan z hz).2) hL_null⟩
  have step15 :
      ∀ L : VField N, ContDiffOn ℝ ∞ L U →
        (∀ z ∈ M, (reField L).hol z ∈ Catlin.C84.realTangent M z ∧
          (imField L).hol z ∈ Catlin.C84.realTangent M z) →
        (∀ z ∈ M, L.apply (cplx r) z = 0) →
        (∀ z ∈ M, leviAt (cplx r) z (L z) (L z) = 0) →
        (∀ Y : CVField N,
          (∃ (m : ℕ) (f : Fin m → Cn N → ℝ) (B : Fin m → CVField N),
            (∀ i : Fin m, ContDiffOn ℝ ∞ (f i) U) ∧
            (∀ i : Fin m, B i ∈ iteratedBrackets ({reField L, imField L} : Set (CVField N))) ∧
            ∀ z ∈ U, Y.hol z = (∑ i : Fin m, smulRealFn (f i) (B i)).hol z ∧
              Y.bar z = (∑ i : Fin m, smulRealFn (f i) (B i)).bar z) →
          Y ∈ nullTangentFields U r M) ∧
        (∀ z ∈ M,
          Catlin.C84.realTangent M z =
            Submodule.span ℝ
              ((fun B : CVField N => B.hol z) ''
                iteratedBrackets ({reField L, imField L} : Set (CVField N))) →
          ∀ X ∈ Catlin.C84.realTangent M z,
            X ∈ nullSpace r z ∧ dAt (cplx r) z X = 0 ∧ leviAt (cplx r) z X X = 0) := by
    intro L hL_sm hL_tan hLr hLlevi
    obtain ⟨hre, him⟩ := step14 L hL_sm hL_tan hLr hLlevi
    have hiter : ∀ B ∈ iteratedBrackets ({reField L, imField L} : Set (CVField N)),
        B ∈ nullTangentFields U r M := by
      refine iteratedBrackets_ind ?_ ?_
      · intro Z hZ
        rcases hZ with rfl | rfl
        · exact hre
        · exact him
      · intro A hA B _ hB
        have hA_mem : A ∈ nullTangentFields U r M := by
          rcases hA with rfl | rfl
          · exact hre
          · exact him
        exact hbracket A hA_mem B hB
    refine ⟨?_, ?_⟩
    · rintro Y ⟨m, f, B, hf, hB, hYeq⟩
      have hsum : ∀ s : Finset (Fin m),
          (∑ i ∈ s, smulRealFn (f i) (B i)) ∈ nullTangentFields U r M := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using step1.1
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact step1.2.1 _ (step1.2.2.2 (B a) (hiter (B a) (hB a)) (f a) (hf a)) _ ih
      have hS := hsum Finset.univ
      let S : CVField N := ∑ i : Fin m, smulRealFn (f i) (B i)
      refine ⟨⟨hS.1.1.congr fun z hz => (hYeq z hz).1,
          hS.1.2.congr fun z hz => (hYeq z hz).2⟩,
        fun z hz => ?_, fun z hz => ?_⟩
      · rw [(hYeq z hz).1, (hYeq z hz).2]
        exact hS.2.1 z hz
      · rw [(hYeq z (hMU hz)).1]
        exact hS.2.2 z hz
    · intro z hz hspan X hX
      have hle : Submodule.span ℝ ((fun B : CVField N => B.hol z) ''
            iteratedBrackets ({reField L, imField L} : Set (CVField N))) ≤
          (nullSpace r z).restrictScalars ℝ := by
        rw [Submodule.span_le]
        rintro _ ⟨B, hB, rfl⟩
        exact ((hiter B hB).2.2 z hz).2
      have hX_null : X ∈ nullSpace r z := by
        rw [hspan] at hX
        exact hle hX
      exact ⟨hX_null, (memNullSpaceIff hU hr hpsh (hMU hz) X).1.mp hX_null⟩
  exact ⟨step1, hbracket, step15⟩

end Catlin.DF78

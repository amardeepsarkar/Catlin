import Catlin.Core.VectorField
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.NullTangentFields
import Catlin.Cited.TangentDerivative
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

/-!
# Brackets depend only on restrictions (`found:bracket-restriction`)

Statement of Lemma 35.52 (`found:bracket-restriction`): if smooth real vector fields on an open
neighbourhood `U` of an embedded smooth submanifold `M ⊆ ℂⁿ` are tangent to `M` along `M` and
agree on `M`, then their Lie brackets and right-normed iterated brackets agree on `M`.
-/

open scoped ContDiff Catlin.DF78

namespace Catlin.Standard

private theorem bracket_smoothOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {X Y : CVField n} (hX : X.SmoothOn U) (hY : Y.SmoothOn U) :
    (X.bracket Y).SmoothOn U := by
  have hXc : X.conjugate.SmoothOn U := ⟨hX.2, hX.1⟩
  have hYc : Y.conjugate.SmoothOn U := ⟨hY.2, hY.1⟩
  refine ⟨(VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_,
    (VField.contDiffOn_iff_coeff _ U).mpr fun k => ?_⟩
  · exact (hX.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.hol U).mp hY.1 k)).sub
      (hY.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.hol U).mp hX.1 k))
  · exact (hXc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff Y.bar U).mp hY.2 k)).sub
      (hYc.apply_contDiffOn hU ((VField.contDiffOn_iff_coeff X.bar U).mp hX.2 k))

private theorem bracket_hol_antisymm {n : ℕ} (X Y : CVField n) (z : Cn n) :
    (X.bracket Y).hol z = -(Y.bracket X).hol z := by
  apply Cn.ext
  intro k
  simp only [PiLp.neg_apply, CVField.bracket, VField.ofCoeff_apply, neg_sub]

private theorem bracket_mem_realTangent {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {X Y : CVField n} (hX_sm : X.SmoothOn U) (hY_sm : Y.SmoothOn U)
    (hX_real : Catlin.DF78.IsRealOn U X) (hY_real : Catlin.DF78.IsRealOn U Y)
    (hX_tan : ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    (hY_tan : ∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) :
    ∀ z ∈ M, (X.bracket Y).hol z ∈ Catlin.C84.realTangent M z := by
  intro z hzM φ ⟨W, hW_open, hzW, hφ_sm, hφ_van⟩
  have hzU : z ∈ U := hMU hzM
  have hbr_real : Catlin.DF78.IsRealOn U (X.bracket Y) :=
    Catlin.DF78.IsRealOn.bracket hU hX_real hY_real
  suffices h0 : (X.bracket Y).apply (cplx φ) z = 0 by
    have hre := hbr_real.apply_cplx hzU φ
    rw [h0] at hre
    exact Complex.ofReal_eq_zero.mp hre.symm
  let V : Set (Cn n) := U ∩ W
  have hV_open : IsOpen V := hU.inter hW_open
  have hzV : z ∈ V := ⟨hzU, hzW⟩
  have hX_V : X.SmoothOn V :=
    ⟨hX_sm.1.mono Set.inter_subset_left, hX_sm.2.mono Set.inter_subset_left⟩
  have hY_V : Y.SmoothOn V :=
    ⟨hY_sm.1.mono Set.inter_subset_left, hY_sm.2.mono Set.inter_subset_left⟩
  have hφ_V : ContDiffOn ℝ ∞ (cplx φ) V := (hφ_sm.mono Set.inter_subset_right).cplx
  have hvan_apply : ∀ {A B : CVField n},
      B.SmoothOn V →
      Catlin.DF78.IsRealOn U A → Catlin.DF78.IsRealOn U B →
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

private theorem rightBracket_good {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U)
    {Xs : List (CVField n)} {Y : CVField n}
    (hXs : ∀ X ∈ Xs, X.SmoothOn U ∧ Catlin.DF78.IsRealOn U X ∧
      ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z)
    (hY_sm : Y.SmoothOn U) (hY_real : Catlin.DF78.IsRealOn U Y)
    (hY_tan : ∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) :
    (Catlin.DF78.rightBracket Xs Y).SmoothOn U ∧
      Catlin.DF78.IsRealOn U (Catlin.DF78.rightBracket Xs Y) ∧
      ∀ z ∈ M, (Catlin.DF78.rightBracket Xs Y).hol z ∈ Catlin.C84.realTangent M z := by
  induction Xs with
  | nil => exact ⟨hY_sm, hY_real, hY_tan⟩
  | cons X Xs ih =>
    obtain ⟨hX_sm, hX_real, hX_tan⟩ := hXs X List.mem_cons_self
    obtain ⟨hB_sm, hB_real, hB_tan⟩ :=
      ih fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ)
    exact ⟨bracket_smoothOn hU hX_sm hB_sm,
      Catlin.DF78.IsRealOn.bracket hU hX_real hB_real,
      bracket_mem_realTangent hU hM hMU hX_sm hB_sm hX_real hB_real hX_tan hB_tan⟩

/-- [found:bracket-restriction] If smooth real vector fields tangent to an embedded submanifold `M`
along `M` agree on `M`, then their Lie brackets and iterated brackets agree on `M`. -/
theorem bracketRestriction {n : ℕ} {U M : Set (Cn n)}
    (hU : IsOpen U) (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hMU : M ⊆ U) :
    (∀ {X X' Y : CVField n},
      X.SmoothOn U → X'.SmoothOn U → Y.SmoothOn U →
      Catlin.DF78.IsRealOn U X → Catlin.DF78.IsRealOn U X' → Catlin.DF78.IsRealOn U Y →
      (∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z) →
      (∀ z ∈ M, X'.hol z ∈ Catlin.C84.realTangent M z) →
      (∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) →
      (∀ z ∈ M, X.hol z = X'.hol z) →
      ∀ z ∈ M, (X.bracket Y).hol z = (X'.bracket Y).hol z) ∧
    (∀ {Xs Xs' : List (CVField n)} {Y Y' : CVField n},
      (∀ X ∈ Xs, X.SmoothOn U ∧ Catlin.DF78.IsRealOn U X ∧
        ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z) →
      (∀ X' ∈ Xs', X'.SmoothOn U ∧ Catlin.DF78.IsRealOn U X' ∧
        ∀ z ∈ M, X'.hol z ∈ Catlin.C84.realTangent M z) →
      Y.SmoothOn U → Catlin.DF78.IsRealOn U Y →
      (∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) →
      Y'.SmoothOn U → Catlin.DF78.IsRealOn U Y' →
      (∀ z ∈ M, Y'.hol z ∈ Catlin.C84.realTangent M z) →
      List.Forall₂ (fun X X' => ∀ z ∈ M, X.hol z = X'.hol z) Xs Xs' →
      (∀ z ∈ M, Y.hol z = Y'.hol z) →
      ∀ z ∈ M,
        (Catlin.DF78.rightBracket Xs Y).hol z = (Catlin.DF78.rightBracket Xs' Y').hol z) := by
  have hsingle :
      ∀ {X X' Y : CVField n},
        X.SmoothOn U → X'.SmoothOn U → Y.SmoothOn U →
        Catlin.DF78.IsRealOn U X → Catlin.DF78.IsRealOn U X' → Catlin.DF78.IsRealOn U Y →
        (∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z) →
        (∀ z ∈ M, X'.hol z ∈ Catlin.C84.realTangent M z) →
        (∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) →
        (∀ z ∈ M, X.hol z = X'.hol z) →
        ∀ z ∈ M, (X.bracket Y).hol z = (X'.bracket Y).hol z := by
    intro X X' Y hX_sm hX'_sm hY_sm hX_real hX'_real hY_real _ _ hY_tan hXX' z hz
    let Z : CVField n := X - X'
    have step1 : (∀ w ∈ M, Z.hol w = 0 ∧ Z.bar w = 0) ∧
        ∀ k : Fin n, (X.bracket Y).hol.coeff k z - (X'.bracket Y).hol.coeff k z =
          Z.apply (Y.hol.coeff k) z - Y.apply (Z.hol.coeff k) z := by
      refine ⟨fun w hw => ?_, fun k => ?_⟩
      · have hhol : Z.hol w = 0 := by
          simp [Z, Catlin.DF78.sub_hol, hXX' w hw]
        have hbar : Z.bar w = 0 := by
          have hwU : w ∈ U := hMU hw
          simp [Z, Catlin.DF78.sub_bar, hX_real w hwU, hX'_real w hwU, hXX' w hw]
        exact ⟨hhol, hbar⟩
      · have hX_diff : DifferentiableAt ℝ (X.hol.coeff k) z :=
          (((VField.contDiffOn_iff_coeff X.hol U).mp hX_sm.1 k).contDiffAt
            (hU.mem_nhds (hMU hz))).differentiableAt (by simp)
        have hX'_diff : DifferentiableAt ℝ (X'.hol.coeff k) z :=
          (((VField.contDiffOn_iff_coeff X'.hol U).mp hX'_sm.1 k).contDiffAt
            (hU.mem_nhds (hMU hz))).differentiableAt (by simp)
        have hZk_eq : Z.hol.coeff k = X.hol.coeff k - X'.hol.coeff k := by
          funext w
          simp [Z, VField.coeff, Catlin.DF78.sub_hol]
        have hZ_apply : Z.apply (Y.hol.coeff k) z =
            X.apply (Y.hol.coeff k) z - X'.apply (Y.hol.coeff k) z := by
          simp only [Z, CVField.apply_def, CVField.coeff, CVField.coeffBar, VField.coeff,
            Catlin.DF78.sub_hol, Catlin.DF78.sub_bar, Pi.sub_apply, PiLp.sub_apply,
            map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        simp only [CVField.bracket, VField.coeff, VField.ofCoeff_apply]
        rw [hZ_apply, hZk_eq, Y.apply_sub hX_diff hX'_diff]
        ring
    have step2 : ∀ k : Fin n,
        Z.apply (Y.hol.coeff k) z = 0 ∧ Y.apply (Z.hol.coeff k) z = 0 := by
      intro k
      obtain ⟨hZ_hol, hZ_bar⟩ := step1.1 z hz
      refine ⟨?_, ?_⟩
      · simp [CVField.apply_def, CVField.coeff, CVField.coeffBar, VField.coeff, hZ_hol, hZ_bar]
      · have hZ_hol_sm : ContDiffOn ℝ ∞ Z.hol U := hX_sm.1.sub hX'_sm.1
        have hZk_sm : ContDiffOn ℝ ∞ (Z.hol.coeff k) U :=
          (VField.contDiffOn_iff_coeff Z.hol U).mp hZ_hol_sm k
        have hZk_diff : DifferentiableAt ℝ (Z.hol.coeff k) z :=
          (hZk_sm.contDiffAt (hU.mem_nhds (hMU hz))).differentiableAt (by simp)
        have hZk_van : ∀ w ∈ M ∩ U, Z.hol.coeff k w = 0 := fun w hw => by
          simp [VField.coeff, (step1.1 w hw.1).1]
        exact Catlin.Cited.tangentDerivative_realCVField_on hM hU hz (hMU hz)
          (hY_real z (hMU hz)) (hY_tan z hz) hZk_diff hZk_van
    apply Cn.ext
    intro k
    have h1 := step1.2 k
    obtain ⟨h2a, h2b⟩ := step2 k
    rw [h2a, h2b, sub_zero] at h1
    exact sub_eq_zero.mp h1
  have step3 :
      ∀ {Xs Xs' : List (CVField n)} {Y Y' : CVField n},
        (∀ X ∈ Xs, X.SmoothOn U ∧ Catlin.DF78.IsRealOn U X ∧
          ∀ z ∈ M, X.hol z ∈ Catlin.C84.realTangent M z) →
        (∀ X' ∈ Xs', X'.SmoothOn U ∧ Catlin.DF78.IsRealOn U X' ∧
          ∀ z ∈ M, X'.hol z ∈ Catlin.C84.realTangent M z) →
        Y.SmoothOn U → Catlin.DF78.IsRealOn U Y →
        (∀ z ∈ M, Y.hol z ∈ Catlin.C84.realTangent M z) →
        Y'.SmoothOn U → Catlin.DF78.IsRealOn U Y' →
        (∀ z ∈ M, Y'.hol z ∈ Catlin.C84.realTangent M z) →
        List.Forall₂ (fun X X' => ∀ z ∈ M, X.hol z = X'.hol z) Xs Xs' →
        (∀ z ∈ M, Y.hol z = Y'.hol z) →
        ∀ z ∈ M,
          (Catlin.DF78.rightBracket Xs Y).hol z = (Catlin.DF78.rightBracket Xs' Y').hol z := by
    intro Xs Xs' Y Y' hXs hXs' hY_sm hY_real hY_tan hY'_sm hY'_real hY'_tan hfor hYY'
    induction hfor with
    | nil =>
      exact hYY'
    | @cons X X' Xs Xs' hXX' hrest ih =>
      intro z hz
      have hXs_tail : ∀ Z ∈ Xs, Z.SmoothOn U ∧ Catlin.DF78.IsRealOn U Z ∧
          ∀ w ∈ M, Z.hol w ∈ Catlin.C84.realTangent M w :=
        fun Z hZ => hXs Z (List.mem_cons_of_mem X hZ)
      have hXs'_tail : ∀ Z ∈ Xs', Z.SmoothOn U ∧ Catlin.DF78.IsRealOn U Z ∧
          ∀ w ∈ M, Z.hol w ∈ Catlin.C84.realTangent M w :=
        fun Z hZ => hXs' Z (List.mem_cons_of_mem X' hZ)
      have hB_eq : ∀ w ∈ M,
          (Catlin.DF78.rightBracket Xs Y).hol w =
            (Catlin.DF78.rightBracket Xs' Y').hol w :=
        ih hXs_tail hXs'_tail
      obtain ⟨hX_sm, hX_real, hX_tan⟩ := hXs X List.mem_cons_self
      obtain ⟨hX'_sm, hX'_real, hX'_tan⟩ := hXs' X' List.mem_cons_self
      obtain ⟨hB_sm, hB_real, hB_tan⟩ :=
        rightBracket_good hU hM hMU hXs_tail hY_sm hY_real hY_tan
      obtain ⟨hB'_sm, hB'_real, hB'_tan⟩ :=
        rightBracket_good hU hM hMU hXs'_tail hY'_sm hY'_real hY'_tan
      simp only [Catlin.DF78.rightBracket_cons]
      have h1 : (X.bracket (Catlin.DF78.rightBracket Xs Y)).hol z =
          (X'.bracket (Catlin.DF78.rightBracket Xs Y)).hol z :=
        hsingle hX_sm hX'_sm hB_sm hX_real hX'_real hB_real hX_tan hX'_tan hB_tan hXX' z hz
      have h2 : (X'.bracket (Catlin.DF78.rightBracket Xs Y)).hol z =
          (X'.bracket (Catlin.DF78.rightBracket Xs' Y')).hol z := by
        rw [bracket_hol_antisymm X', bracket_hol_antisymm X']
        congr 1
        exact hsingle hB_sm hB'_sm hX'_sm hB_real hB'_real hX'_real
          hB_tan hB'_tan hX'_tan hB_eq z hz
      exact h1.trans h2
  exact ⟨hsingle, step3⟩

end Catlin.Standard

import Mathlib
import Catlin.Sanity.W5a
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps

/-!
# Catlin.Sanity.W5b

Non-vacuity, boundary-regularity, Koszul-sign, divergence, and strict-positivity sanity checks for
Chapter `W5b` (`Catlin.C87.W5b.StandingChart` and `Catlin.C87.W5b.FrameOps`) on the concrete
Euclidean unit disc `unitDiscSetting` and admissible chart `unitBoundaryChart` at `z₀ = 1 ∈ bΩ`:
1. `standingChart` (`pde:conv:W5-standing-b`): instantiates `standingChart` for `(0, 1)` and `(1, 1)`,
   proves `coeffSupNorm unitDiscSetting unitBoundaryChart (fun z => z 0) = 1` and chart-side
   invariance `chartCoeffSupNorm ... = 1`.
2. `frameOps.A` (`pde:def:W5-frame-ops`): verifies on zero-extended boundary-rough `(0, 0)`- and
   `(1, 0)`-forms that `frameOps.A` evaluates to `+1` and `-1` (Koszul sign) right at the boundary
   point `z₀ = 1 ∈ bΩ`, matching `dbar unitDiscSetting` at `z₀` on `(0, 0)`-forms.
3. `frameOps.delta` and `frameOps.B`: verifies explicit nonzero values and Koszul signs on `(0, 1)`-
   and `(1, 1)`-forms with weight `φ = unitDiscR`, plus the weight-difference identity.
4. `frameOps.div`, `frameOps.divBar`, `frameOps.dσ`, and `frameOps.bdryIntegral`: verifies `C^∞`
   regularity of `d_0`, conjugation `d̄_0 = conj d_0`, chart divergence product rule, vanishing of
   `bdryIntegral` for `unitDiscR`, and strict positivity `0 < (ops01.bdryIntegral ...).re` on `bΩ`.
-/

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.Sanity.W5a
open scoped ContDiff ComplexConjugate

namespace Catlin.Sanity.W5b

/-! ## 1. `standingChart` and `coeffSupNorm` on `unitDiscSetting` -/

/-- Non-vacuous `standingChart` instance at bidegree `(0, 1)` on the unit disc. -/
theorem unitStandingChart01 : standingChart unitDiscSetting unitBoundaryChart 0 1 :=
  standingChart.of_bounds unitBoundaryChart (Nat.zero_le 1) le_rfl le_rfl

/-- Non-vacuous `standingChart` instance at bidegree `(1, 1)` on the unit disc. -/
theorem unitStandingChart11 : standingChart unitDiscSetting unitBoundaryChart 1 1 :=
  standingChart.of_bounds unitBoundaryChart le_rfl le_rfl le_rfl

/-- Bundled `StandingChart 1` record on the unit disc. -/
noncomputable def unitStandingData01 : StandingChart 1 :=
  unitStandingChart01.toData

/-- Degenerate degree `q = 0` is excluded from `standingChart`. -/
example : ¬ standingChart unitDiscSetting unitBoundaryChart 0 0 :=
  not_standingChart_zero_right unitDiscSetting unitBoundaryChart 0

/-- Exact evaluation `coeffSupNorm unitDiscSetting unitBoundaryChart (fun z => z 0) = 1` over
`closure V ∩ closure Ω`, and chart-side equality via `chartIdentify`. -/
theorem unitDisc_coeffSupNorm_coord_eq_one :
    coeffSupNorm unitDiscSetting unitBoundaryChart (fun z : Cn 1 => z 0) = 1 ∧
      chartCoeffSupNorm unitDiscSetting unitBoundaryChart
        (chartIdentify unitBoundaryChart fun z : Cn 1 => z 0) = 1 := by
  have hcont : ContinuousOn (fun z : Cn 1 => z 0)
      (standingCompactSet unitDiscSetting unitBoundaryChart) :=
    ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).continuous).continuousOn
  have hle : coeffSupNorm unitDiscSetting unitBoundaryChart (fun z : Cn 1 => z 0) ≤ 1 := by
    refine coeffSupNorm_le_of_forall_le unitDiscSetting unitBoundaryChart _ zero_le_one
      fun z hz => ?_
    have hrz : unitDiscR z ≤ 0 :=
      (unitDiscSetting.mem_closure_iff z).mp hz.2
    rw [unitDiscR_eq_norm_sq] at hrz
    nlinarith [norm_nonneg (z 0)]
  have hge : 1 ≤ coeffSupNorm unitDiscSetting unitBoundaryChart (fun z : Cn 1 => z 0) := by
    have hz₀ := le_coeffSupNorm_of_continuousOn unitDiscSetting unitBoundaryChart hcont
      (z₀_mem_standingCompactSet unitDiscSetting unitBoundaryChart)
    simpa [Cn.e] using hz₀
  have heq : coeffSupNorm unitDiscSetting unitBoundaryChart (fun z : Cn 1 => z 0) = 1 :=
    le_antisymm hle hge
  exact ⟨heq, (chartCoeffSupNorm_chartIdentify unitDiscSetting unitBoundaryChart _).trans heq⟩

/-! ## 2. `frameOps.A` at `z₀ ∈ bΩ` on zero-extended forms and Koszul sign -/

/-- Function equal to `conj(z_0)` on `closure unitDiscΩ` and `0` outside `closure unitDiscΩ`. -/
noncomputable def zeroExtConj0 (z : Cn 1) : ℂ :=
  open Classical in
  if z ∈ closure unitDiscΩ then conj (z 0) else 0

theorem unitFrameL_at_e0 : unitFrameL 0 (Cn.e 0) = Cn.e 0 := by
  apply Cn.ext
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hnsq : unitNormSq (Cn.e 0) = 1 := by simp [unitNormSq, Cn.e]
  simp [unitFrameL, hnsq, Cn.e]

theorem dzbarClosure_zeroExtConj0_e0 :
    dzbarClosure unitDiscSetting.Ω 0 zeroExtConj0 (Cn.e 0) = 1 := by
  have hg : ContDiffOn ℝ 1 (fun z : Cn 1 => conj (z 0)) Set.univ :=
    (Complex.conjCLE.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hzcl : (Cn.e 0 : Cn 1) ∈ closure unitDiscSetting.Ω :=
    frontier_subset_closure unitBoundaryChart.hz₀
  have heq : Set.EqOn (fun z : Cn 1 => conj (z 0)) zeroExtConj0
      (Set.univ ∩ closure unitDiscSetting.Ω) := by
    intro z hz
    have hzc : z ∈ closure unitDiscΩ := hz.2
    simp [zeroExtConj0, hzc]
  rw [dzbarClosure_eq_of_ext unitDiscSetting.isOpen_Ω isOpen_univ hg heq 0 (Set.mem_univ _) hzcl,
    ← conj_dz, Catlin.Sanity.dz_coord]
  simp

/-- Singleton multi-index `{0} : MultiIdx 1 1`. -/
def unitIdx1 : MultiIdx 1 1 := ⟨{0}, rfl⟩

noncomputable def uZeroExt00 : PQForm 1 0 0 :=
  PQForm.ofCoeff fun _ _ => zeroExtConj0

noncomputable def uZeroExt10 : PQForm 1 1 0 :=
  ofFormFrameCoeff unitBoundaryChart.L (PQForm.ofCoeff fun _ _ => zeroExtConj0)

/-- At the boundary point `z₀ = Cn.e 0 ∈ bΩ`, `(frameOps ... 0 0).A` on the zero-extended `(0, 0)`
form evaluates to `+1` (matching `dbar unitDiscSetting`), while `(frameOps ... 1 0).A` on the
corresponding frame-coefficient `(1, 0)`-form evaluates to `-1` (`koszulSign 1 = -1`). -/
theorem frameOps_A_boundary_and_koszul :
    let ops00 := frameOps unitDiscSetting unitBoundaryChart 0 0
    let ops10 := frameOps unitDiscSetting unitBoundaryChart 1 0
    PQForm.coeff (ops00.A uZeroExt00) default unitIdx1 (Cn.e 0) = 1 ∧
      ops00.A uZeroExt00 (Cn.e 0) = dbar unitDiscSetting uZeroExt00 (Cn.e 0) ∧
      PQForm.coeff (ops10.A uZeroExt10) unitIdx1 unitIdx1 (Cn.e 0) = -1 := by
  dsimp only
  have hfunL : (fun a : Fin 1 => unitBoundaryChart.L a (Cn.e 0)) = Cn.e := by
    funext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simpa [unitBoundaryChart] using unitFrameL_at_e0
  have hof01 : ∀ c : FormFiber 1 0 1,
      ofFrameCoeff (fun a => unitBoundaryChart.L a (Cn.e 0)) c = c := by
    intro c; rw [hfunL]; simp [ofFrameCoeff, frameMatrix_coord]
  have hof11 : ∀ c : FormFiber 1 1 1,
      ofFrameCoeff (fun a => unitBoundaryChart.L a (Cn.e 0)) c = c := by
    intro c; rw [hfunL]; simp [ofFrameCoeff, frameMatrix_coord]
  have hfij00 : formFrameCoeffIJ unitBoundaryChart.L uZeroExt00 default default = zeroExtConj0 := by
    funext z
    change FormFiber.coeff (frameCoeff (fun a => unitFrameL a z) (uZeroExt00 z)) default default = _
    unfold frameCoeff exteriorMap
    rw [FormFiber.coeff_ofCoeff, Fintype.sum_unique, Fintype.sum_unique]
    have hd1 : (((frameMatrix fun a => unitFrameL a z).submatrix
        (default : MultiIdx 1 0).toTuple (default : MultiIdx 1 0).toTuple).det) = 1 :=
      Matrix.det_isEmpty
    have hd2 : ((((frameMatrix fun a => unitFrameL a z).map conj).submatrix
        (default : MultiIdx 1 0).toTuple (default : MultiIdx 1 0).toTuple).det) = 1 :=
      Matrix.det_isEmpty
    rw [hd1, hd2]
    change zeroExtConj0 z * 1 * 1 = zeroExtConj0 z
    ring
  have hbar00 : vfieldApplyBarClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (formFrameCoeffIJ unitBoundaryChart.L uZeroExt00 default default) (Cn.e 0) = 1 := by
    rw [hfij00]
    simp [vfieldApplyBarClosure, unitBoundaryChart, unitFrameL_at_e0, Cn.e,
      dzbarClosure_zeroExtConj0_e0]
  have hA00 : PQForm.coeff ((frameOps unitDiscSetting unitBoundaryChart 0 0).A uZeroExt00)
      default unitIdx1 (Cn.e 0) = 1 := by
    change FormFiber.coeff
      (ofFrameCoeff (fun a => unitBoundaryChart.L a (Cn.e 0))
        (frameOpACoeff unitDiscSetting unitBoundaryChart.L uZeroExt00 (Cn.e 0))) default unitIdx1 = 1
    rw [hof01]
    unfold frameOpACoeff
    rw [Fin.sum_univ_one, createBarCoeff_coeff_of_mem 0 _ default (Finset.mem_singleton_self (0 : Fin 1))]
    have her : MultiIdx.erase unitIdx1 0 (Finset.mem_singleton_self (0 : Fin 1)) = default :=
      Subsingleton.elim _ _
    rw [her]
    have hc_app : FormFiber.coeff
        (applyFormFrameCoeff unitDiscSetting unitBoundaryChart.L
          (CVField.ofBar (unitBoundaryChart.L 0)) uZeroExt00 (Cn.e 0)) default default =
        vfieldApplyBarClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
          (formFrameCoeffIJ unitBoundaryChart.L uZeroExt00 default default) (Cn.e 0) := by
      change cvfieldApplyClosure unitDiscSetting.Ω (CVField.ofBar (unitBoundaryChart.L 0))
        (formFrameCoeffIJ unitBoundaryChart.L uZeroExt00 default default) (Cn.e 0) = _
      rw [cvfieldApplyClosure_ofBar]
    rw [hc_app, hbar00]
    simp [unitIdx1, koszulSign, wedgeSign_def]
  have hdbar00 : (frameOps unitDiscSetting unitBoundaryChart 0 0).A uZeroExt00 (Cn.e 0) =
      dbar unitDiscSetting uZeroExt00 (Cn.e 0) := by
    apply FormFiber.ext
    intro I J
    have hI : I = default := Subsingleton.elim I default
    have hJ : J = unitIdx1 := by
      apply MultiIdx.ext
      apply Finset.eq_of_subset_of_card_le
      · intro x _; have hx : x = 0 := Subsingleton.elim x 0; subst hx; simp [unitIdx1]
      · rw [J.2]; rfl
    subst hI; subst hJ
    rw [show FormFiber.coeff
        ((frameOps unitDiscSetting unitBoundaryChart 0 0).A uZeroExt00 (Cn.e 0)) default unitIdx1 = 1
        from hA00]
    symm
    change koszulSign 0 *
      ∑ k ∈ ({0} : Finset (Fin 1)).attach,
        wedgeSign {0} k.1 *
          dzbarClosure unitDiscSetting.Ω k.1
            (PQForm.coeff uZeroExt00 default (MultiIdx.erase unitIdx1 k.1 k.2)) (Cn.e 0) = 1
    have hsum : (∑ k ∈ ({0} : Finset (Fin 1)).attach,
        wedgeSign {0} k.1 *
          dzbarClosure unitDiscSetting.Ω k.1
            (PQForm.coeff uZeroExt00 default (MultiIdx.erase unitIdx1 k.1 k.2)) (Cn.e 0)) =
      wedgeSign ({0} : Finset (Fin 1)) (0 : Fin 1) *
        dzbarClosure unitDiscSetting.Ω (0 : Fin 1) zeroExtConj0 (Cn.e 0) := by
      have her : ∀ k ∈ ({0} : Finset (Fin 1)).attach,
          PQForm.coeff uZeroExt00 default (MultiIdx.erase unitIdx1 k.1 k.2) = zeroExtConj0 := by
        intro k _
        have he : MultiIdx.erase unitIdx1 k.1 k.2 = default := Subsingleton.elim _ _
        rw [he]; rfl
      have hs1 : (∑ k ∈ ({0} : Finset (Fin 1)).attach,
          wedgeSign {0} k.1 *
            dzbarClosure unitDiscSetting.Ω k.1
              (PQForm.coeff uZeroExt00 default (MultiIdx.erase unitIdx1 k.1 k.2)) (Cn.e 0)) =
        ∑ k ∈ ({0} : Finset (Fin 1)).attach,
          wedgeSign {0} k.1 * dzbarClosure unitDiscSetting.Ω k.1 zeroExtConj0 (Cn.e 0) :=
        Finset.sum_congr rfl fun k hk => by rw [her k hk]
      rw [hs1,
        Finset.sum_attach ({0} : Finset (Fin 1))
          (fun a => wedgeSign ({0} : Finset (Fin 1)) a *
            dzbarClosure unitDiscSetting.Ω a zeroExtConj0 (Cn.e 0)),
        Finset.sum_singleton]
    rw [hsum, dzbarClosure_zeroExtConj0_e0]
    simp [koszulSign, wedgeSign_def]
  have hbar10 : vfieldApplyBarClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (formFrameCoeffIJ unitBoundaryChart.L uZeroExt10 unitIdx1 default) (Cn.e 0) = 1 := by
    have hg : ContDiffOn ℝ 1 (fun z : Cn 1 => conj (z 0)) unitBoundaryChart.W :=
      (Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top)
    have heq : Set.EqOn (fun z : Cn 1 => conj (z 0))
        (formFrameCoeffIJ unitBoundaryChart.L uZeroExt10 unitIdx1 default)
        (unitBoundaryChart.W ∩ closure unitDiscSetting.Ω) := by
      intro z ⟨hzW, hzcl⟩
      have hdet := (unitBoundaryChart.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
      change conj (z 0) =
        FormFiber.coeff (frameCoeff (fun a => unitBoundaryChart.L a z)
          (ofFrameCoeff (fun a => unitBoundaryChart.L a z)
            ((PQForm.ofCoeff fun _ _ => zeroExtConj0) z))) unitIdx1 default
      rw [frameCoeff_ofFrameCoeff hdet]
      have hzc : z ∈ closure unitDiscΩ := hzcl
      change conj (z 0) = zeroExtConj0 z
      simp [zeroExtConj0, hzc]
    rw [vfieldApplyBarClosure_eq_of_ext unitDiscSetting.isOpen_Ω unitBoundaryChart.isOpen_W
      (unitBoundaryChart.L 0) hg heq unitBoundaryChart.z₀_mem_W
      (frontier_subset_closure unitBoundaryChart.hz₀)]
    rw [VField.applyBar_def, Fin.sum_univ_one, show unitBoundaryChart.L = unitFrameL from rfl,
      unitFrameL_at_e0, ← conj_dz, Catlin.Sanity.dz_coord]
    simp [Cn.e]
  have hA10 : PQForm.coeff ((frameOps unitDiscSetting unitBoundaryChart 1 0).A uZeroExt10)
      unitIdx1 unitIdx1 (Cn.e 0) = -1 := by
    change FormFiber.coeff
      (ofFrameCoeff (fun a => unitBoundaryChart.L a (Cn.e 0))
        (frameOpACoeff unitDiscSetting unitBoundaryChart.L uZeroExt10 (Cn.e 0))) unitIdx1 unitIdx1 = -1
    rw [hof11]
    unfold frameOpACoeff
    rw [Fin.sum_univ_one, createBarCoeff_coeff_of_mem 0 _ unitIdx1 (Finset.mem_singleton_self (0 : Fin 1))]
    have her : MultiIdx.erase unitIdx1 0 (Finset.mem_singleton_self (0 : Fin 1)) = default :=
      Subsingleton.elim _ _
    rw [her]
    have hc_app : FormFiber.coeff
        (applyFormFrameCoeff unitDiscSetting unitBoundaryChart.L
          (CVField.ofBar (unitBoundaryChart.L 0)) uZeroExt10 (Cn.e 0)) unitIdx1 default =
        vfieldApplyBarClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
          (formFrameCoeffIJ unitBoundaryChart.L uZeroExt10 unitIdx1 default) (Cn.e 0) := by
      change cvfieldApplyClosure unitDiscSetting.Ω (CVField.ofBar (unitBoundaryChart.L 0))
        (formFrameCoeffIJ unitBoundaryChart.L uZeroExt10 unitIdx1 default) (Cn.e 0) = _
      rw [cvfieldApplyClosure_ofBar]
    rw [hc_app, hbar10]
    simp [unitIdx1, koszulSign, wedgeSign_def]
  exact ⟨hA00, hdbar00, hA10⟩

/-! ## 3. `frameOps.delta` and `frameOps.B` sign & weight-difference checks -/

noncomputable def uUnit01 : PQForm 1 0 1 :=
  ofFormFrameCoeff unitBoundaryChart.L (PQForm.ofCoeff fun _ _ _ => (1 : ℂ))

noncomputable def uUnit11 : PQForm 1 1 1 :=
  ofFormFrameCoeff unitBoundaryChart.L (PQForm.ofCoeff fun _ _ _ => (1 : ℂ))

/-- Explicit evaluation of `delta`, `B_φ`, `B_0`, and `B_φ - B_0` at `z₀ = Cn.e 0 ∈ bΩ` on
unit-frame-coefficient `(0, 1)`- and `(1, 1)`-forms with weight `φ = unitDiscR`. -/
theorem frameOps_B_signs_and_weight_diff :
    let ops01 := frameOps unitDiscSetting unitBoundaryChart 0 1
    let ops11 := frameOps unitDiscSetting unitBoundaryChart 1 1
    ops01.delta unitDiscR 0 (fun _ => (1 : ℂ)) (Cn.e 0) = -1 ∧
      formFrameCoeffIJ unitBoundaryChart.L (ops01.B unitDiscR uUnit01) default default (Cn.e 0) = 1 ∧
      formFrameCoeffIJ unitBoundaryChart.L (ops11.B unitDiscR uUnit11) unitIdx1 default (Cn.e 0) = -1 ∧
      formFrameCoeffIJ unitBoundaryChart.L (ops01.B 0 uUnit01) default default (Cn.e 0) = 0 ∧
      formFrameCoeffIJ unitBoundaryChart.L
        (ops01.B unitDiscR uUnit01 - ops01.B 0 uUnit01) default default (Cn.e 0) = 1 := by
  dsimp only
  have hLr : vfieldApplyClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (cplx unitDiscR) (Cn.e 0) = 1 := by
    have hsm : ContDiffOn ℝ 1 (cplx unitDiscR) Set.univ :=
      (Complex.ofRealCLM.contDiff.comp contDiff_unitDiscR).contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [vfieldApplyClosure_eq_of_contDiffOn unitDiscSetting.isOpen_Ω isOpen_univ
      (unitBoundaryChart.L 0) hsm (Set.mem_univ _)]
    have hap := unitFrameL_apply_r unitBoundaryChart.z₀_mem_W
    have hn0 : unitDiscSetting.normalIdx = 0 := Subsingleton.elim _ 0
    have hnsq : unitNormSq (Cn.e 0) = 1 := by simp [unitNormSq, Cn.e]
    rw [hn0] at hap
    simpa [unitBoundaryChart, unitDiscSetting, hnsq] using hap
  have hLconst : vfieldApplyClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (fun _ => (1 : ℂ)) (Cn.e 0) = 0 := by
    rw [vfieldApplyClosure_eq_of_contDiffOn unitDiscSetting.isOpen_Ω isOpen_univ
      (unitBoundaryChart.L 0) contDiffOn_const (Set.mem_univ _)]
    simp [VField.apply_def, dz, dzDir]
  have hdelta : (frameOps unitDiscSetting unitBoundaryChart 0 1).delta unitDiscR 0
      (fun _ => (1 : ℂ)) (Cn.e 0) = -1 := by
    change deltaScalar unitDiscSetting unitBoundaryChart.L unitDiscR 0 (fun _ => (1 : ℂ)) (Cn.e 0) = -1
    simp [deltaScalar, hLconst, hLr]
  have hprep01 : Set.EqOn (fun _ : Cn 1 => (1 : ℂ))
      (formFrameCoeffPrependBar unitBoundaryChart.L uUnit01 default 0 default)
      (unitBoundaryChart.W ∩ closure unitDiscSetting.Ω) := by
    intro z ⟨hzW, _⟩
    have hdet := (unitBoundaryChart.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
    have hnot : (0 : Fin 1) ∉ (default : MultiIdx 1 0).1 := by simp
    change (1 : ℂ) = FormFiber.prependBar
      (frameCoeff (fun a => unitBoundaryChart.L a z)
        (ofFrameCoeff (fun a => unitBoundaryChart.L a z)
          (((PQForm.ofCoeff fun _ _ _ => (1 : ℂ)) : PQForm 1 0 1) z)))
      (default : MultiIdx 1 0) (0 : Fin 1) (default : MultiIdx 1 0)
    rw [frameCoeff_ofFrameCoeff hdet]
    simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot, PQForm.ofCoeff]
  have hprep11 : Set.EqOn (fun _ : Cn 1 => (1 : ℂ))
      (formFrameCoeffPrependBar unitBoundaryChart.L uUnit11 unitIdx1 0 default)
      (unitBoundaryChart.W ∩ closure unitDiscSetting.Ω) := by
    intro z ⟨hzW, _⟩
    have hdet := (unitBoundaryChart.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
    have hnot : (0 : Fin 1) ∉ (default : MultiIdx 1 0).1 := by simp
    change (1 : ℂ) = FormFiber.prependBar
      (frameCoeff (fun a => unitBoundaryChart.L a z)
        (ofFrameCoeff (fun a => unitBoundaryChart.L a z)
          (((PQForm.ofCoeff fun _ _ _ => (1 : ℂ)) : PQForm 1 1 1) z)))
      unitIdx1 (0 : Fin 1) (default : MultiIdx 1 0)
    rw [frameCoeff_ofFrameCoeff hdet]
    simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot, PQForm.ofCoeff]
  have hv01 : vfieldApplyClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (formFrameCoeffPrependBar unitBoundaryChart.L uUnit01 default 0 default) (Cn.e 0) = 0 := by
    rw [vfieldApplyClosure_eq_of_ext unitDiscSetting.isOpen_Ω unitBoundaryChart.isOpen_W
      (unitBoundaryChart.L 0) contDiffOn_const hprep01 unitBoundaryChart.z₀_mem_W
      (frontier_subset_closure unitBoundaryChart.hz₀)]
    simp [VField.apply_def, dz, dzDir]
  have hv11 : vfieldApplyClosure unitDiscSetting.Ω (unitBoundaryChart.L 0)
      (formFrameCoeffPrependBar unitBoundaryChart.L uUnit11 unitIdx1 0 default) (Cn.e 0) = 0 := by
    rw [vfieldApplyClosure_eq_of_ext unitDiscSetting.isOpen_Ω unitBoundaryChart.isOpen_W
      (unitBoundaryChart.L 0) contDiffOn_const hprep11 unitBoundaryChart.z₀_mem_W
      (frontier_subset_closure unitBoundaryChart.hz₀)]
    simp [VField.apply_def, dz, dzDir]
  have hp01_e0 : formFrameCoeffPrependBar unitBoundaryChart.L uUnit01 default 0 default (Cn.e 0) = 1 :=
    (hprep01 ⟨unitBoundaryChart.z₀_mem_W, frontier_subset_closure unitBoundaryChart.hz₀⟩).symm
  have hp11_e0 : formFrameCoeffPrependBar unitBoundaryChart.L uUnit11 unitIdx1 0 default (Cn.e 0) = 1 :=
    (hprep11 ⟨unitBoundaryChart.z₀_mem_W, frontier_subset_closure unitBoundaryChart.hz₀⟩).symm
  have hB01 : formFrameCoeffIJ unitBoundaryChart.L
      ((frameOps unitDiscSetting unitBoundaryChart 0 1).B unitDiscR uUnit01)
      default default (Cn.e 0) = 1 := by
    rw [frameOps_B, formFrameCoeffIJ_frameOpB unitBoundaryChart.adapted unitDiscR uUnit01
      default default unitBoundaryChart.z₀_mem_W, Fin.sum_univ_one]
    simp [deltaScalar, hv01, hLr, hp01_e0, koszulSign]
  have hB11 : formFrameCoeffIJ unitBoundaryChart.L
      ((frameOps unitDiscSetting unitBoundaryChart 1 1).B unitDiscR uUnit11)
      unitIdx1 default (Cn.e 0) = -1 := by
    rw [frameOps_B, formFrameCoeffIJ_frameOpB unitBoundaryChart.adapted unitDiscR uUnit11
      unitIdx1 default unitBoundaryChart.z₀_mem_W, Fin.sum_univ_one]
    simp [deltaScalar, hv11, hLr, hp11_e0, koszulSign]
  have hB0 : formFrameCoeffIJ unitBoundaryChart.L
      ((frameOps unitDiscSetting unitBoundaryChart 0 1).B 0 uUnit01)
      default default (Cn.e 0) = 0 := by
    rw [frameOps_B, formFrameCoeffIJ_frameOpB unitBoundaryChart.adapted 0 uUnit01
      default default unitBoundaryChart.z₀_mem_W, Fin.sum_univ_one]
    simp [hv01]
  have hBdiff : formFrameCoeffIJ unitBoundaryChart.L
      ((frameOps unitDiscSetting unitBoundaryChart 0 1).B unitDiscR uUnit01 -
        (frameOps unitDiscSetting unitBoundaryChart 0 1).B 0 uUnit01)
      default default (Cn.e 0) = 1 := by
    rw [frameOps_B, formFrameCoeffIJ_frameOpB_sub_zero unitBoundaryChart.adapted unitDiscR uUnit01
      default default unitBoundaryChart.z₀_mem_W, Fin.sum_univ_one, hLr, hp01_e0]
    simp [koszulSign]
  exact ⟨hdelta, hB01, hB11, hB0, hBdiff⟩

/-! ## 4. Divergence smoothness, conjugation, and strict positivity of `bdryIntegral` -/

/-- Smoothness of `d_0` on `unitBoundaryChart.W` and exact conjugation `d̄_0 = conj d_0`. -/
example :
    let ops01 := frameOps unitDiscSetting unitBoundaryChart 0 1
    ContDiffOn ℝ ∞ (ops01.div 0) unitBoundaryChart.W ∧
      ops01.divBar 0 = fun z => conj (ops01.div 0 z) :=
  ⟨contDiffOn_divFrame unitDiscSetting unitBoundaryChart 0, rfl⟩

/-- Vanishing of `bdryIntegral` for `cplx unitDiscR` (which vanishes on `bΩ`, though not on `Ω`). -/
theorem unitDisc_bdryIntegral_r_eq_zero :
    (frameOps unitDiscSetting unitBoundaryChart 0 1).bdryIntegral (cplx unitDiscR) = 0 := by
  rw [frameOps_bdryIntegral]
  refine boundaryIntegral_eq_zero_of_eqOn_frontier unitDiscSetting unitBoundaryChart fun z hz => ?_
  have hr0 : unitDiscR z = 0 := (unitDiscSetting.isDef.frontier_iff z).mp hz.2
  simp [cplx, hr0]

/-- Nonnegative bump `max 0 (1/4 - Im(z_0)²)` compactly supported inside the boundary slice of
`unitBoundaryChart`. -/
noncomputable def boundaryBump (z : Cn 1) : ℝ :=
  max 0 (1 / 4 - (z 0).im ^ 2)

/-- Strict positivity of `(frameOps ...).bdryIntegral` on `boundaryBump`, proving that the
boundary measure `dσ` and `boundaryIntegral` are genuinely non-trivial and positive. -/
theorem unitDisc_bdryIntegral_bump_pos :
    0 < ((frameOps unitDiscSetting unitBoundaryChart 0 1).bdryIntegral (cplx boundaryBump)).re := by
  rw [frameOps_bdryIntegral, boundaryIntegral_cplx, Complex.ofReal_re]
  unfold boundaryIntegralReal
  let S_slice := chartBoundarySlice unitBoundaryChart
  let K : Set (TangentialSpace 1) := Metric.closedBall 0 (1 / 2)
  let hfn : TangentialSpace 1 → ℝ := fun x =>
    boundaryBump (unitBoundaryChart.Φinv (x, 0)) *
      kappaChart unitDiscSetting unitBoundaryChart (x, 0)
  have hbump_eval : ∀ x : TangentialSpace 1,
      boundaryBump (unitBoundaryChart.Φinv (x, 0)) = max 0 (1 / 4 - (x 0) ^ 2) := by
    intro x
    rfl
  have hK_sub : K ⊆ S_slice := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx0 : |x 0| ≤ 1 / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
    have hsq : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hx0]
    change (x, (0 : ℝ)) ∈ unitChartΦ '' unitChartW
    rw [unitChart_image_eq]
    change (1 / 4 : ℝ) < 0 + 1 - (x 0) ^ 2
    linarith
  have hzero_out : ∀ x ∈ S_slice, x ∉ K → hfn x = 0 := by
    intro x _ hxK
    rw [Metric.mem_closedBall, dist_zero_right, not_le, PiLp.norm_eq_of_L2, Fin.sum_univ_one] at hxK
    have hsq : (1 / 4 : ℝ) < (x 0) ^ 2 := by
      have hnorm : ‖x 0‖ ^ 2 = (x 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Real.sqrt_sq_eq_abs] at hxK
      have hsq_abs : (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs (x 0)).symm
      rw [hsq_abs]
      nlinarith [abs_nonneg (x 0)]
    have hb0 : boundaryBump (unitBoundaryChart.Φinv (x, 0)) = 0 := by
      rw [hbump_eval x]
      exact max_eq_left (by linarith)
    simp [hfn, hb0]
  have hloc : (∫ x in S_slice, hfn x) = ∫ x in K, hfn x := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_chartBoundarySlice unitBoundaryChart).nullMeasurableSet hK_sub ?_
    exact Filter.Eventually.of_forall fun x ⟨hxS, hxK⟩ => hzero_out x hxS hxK
  rw [hloc]
  have hcont_slice : ContinuousOn hfn S_slice := by
    have hc1 : Continuous (fun x : TangentialSpace 1 => max (0 : ℝ) (1 / 4 - (x 0) ^ 2)) :=
      continuous_const.max (continuous_const.sub
        (((EuclideanSpace.proj (0 : Fin 1) : TangentialSpace 1 →L[ℝ] ℝ).continuous).pow 2))
    have hc2 : ContinuousOn (fun x : TangentialSpace 1 =>
        kappaChart unitDiscSetting unitBoundaryChart (x, 0)) S_slice :=
      (contDiffOn_kappaChart unitDiscSetting unitBoundaryChart).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => hx)
    exact (hc1.continuousOn.congr (fun x _ => hbump_eval x)).mul hc2
  have hint_K : MeasureTheory.IntegrableOn hfn K MeasureTheory.volume :=
    (hcont_slice.mono hK_sub).integrableOn_compact (isCompact_closedBall 0 (1 / 2))
  have h0_S : (0 : TangentialSpace 1) ∈ S_slice :=
    hK_sub (Metric.mem_closedBall_self (by norm_num))
  have hpos0 : 0 < hfn 0 := by
    have hb0 : boundaryBump (unitBoundaryChart.Φinv (0, 0)) = 1 / 4 := by
      rw [hbump_eval 0]
      simp
    have hk0 : 0 < kappaChart unitDiscSetting unitBoundaryChart (0, 0) :=
      kappaChart_pos unitDiscSetting unitBoundaryChart h0_S
    dsimp only [hfn]
    rw [hb0]
    linarith
  have hcont0 : ContinuousAt hfn 0 :=
    hcont_slice.continuousAt ((isOpen_chartBoundarySlice unitBoundaryChart).mem_nhds h0_S)
  have hev : ∀ᶠ x in nhds (0 : TangentialSpace 1), hfn 0 / 2 < hfn x :=
    hcont0.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (half_lt_self hpos0))
  obtain ⟨δ, hδ_pos, hball_lt⟩ := Metric.eventually_nhds_iff.mp hev
  let r := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  let B := Metric.ball (0 : TangentialSpace 1) r
  have hB_sub_K : B ⊆ K :=
    (Metric.ball_subset_ball (min_le_right δ (1 / 2))).trans Metric.ball_subset_closedBall
  have hnonneg_K : ∀ x ∈ K, 0 ≤ hfn x := by
    intro x hx
    exact mul_nonneg (by rw [hbump_eval x]; exact le_max_left _ _)
      (kappaChart_pos unitDiscSetting unitBoundaryChart (hK_sub hx)).le
  have hB_le_K : (∫ x in B, hfn x) ≤ ∫ x in K, hfn x :=
    MeasureTheory.setIntegral_mono_set hint_K
      (Filter.eventually_of_mem (MeasureTheory.self_mem_ae_restrict Metric.isClosed_closedBall.measurableSet)
        fun x hxK => hnonneg_K x hxK)
      (Filter.Eventually.of_forall hB_sub_K)
  have hc_le_B : (∫ _ in B, hfn 0 / 2) ≤ ∫ x in B, hfn x := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
      (hint_K.mono_set hB_sub_K) Metric.isOpen_ball.measurableSet fun x hxB => ?_
    have hdist : dist x 0 < δ := lt_of_lt_of_le (Metric.mem_ball.mp hxB) (min_le_left δ (1 / 2))
    exact (hball_lt hdist).le
  have hvol_pos : 0 < (MeasureTheory.volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 hr_pos).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hconst_int : (∫ _ in B, hfn 0 / 2) = (MeasureTheory.volume B).toReal * (hfn 0 / 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
  have hpos_const : 0 < ∫ _ in B, hfn 0 / 2 := by
    rw [hconst_int]
    exact mul_pos hvol_pos (half_pos hpos0)
  exact lt_of_lt_of_le hpos_const (hc_le_B.trans hB_le_K)

end Catlin.Sanity.W5b

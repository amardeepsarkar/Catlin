import Mathlib
import Catlin.Sanity.W1a
import Catlin.Sanity.W2a
import Catlin.Sanity.W4b
import Catlin.C84.W4a.Notation
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.External
import Catlin.C84.W4a.LevelInterfaces

set_option autoImplicit false

/-!
# Catlin.Sanity.W4a

Non-vacuity, concrete inhabitants, erratum regression, and junk-value sanity suite for chapter `W4a`
(`Catlin.C84.W4.«notation»`, `Catlin.C84.W4.external`, `Catlin.C84.W4.levelPredicate`, and
`Catlin.C84.W4.levelInterfaces` across `Catlin/C84/W4a/*.lean`):

1. `Notation` (`c84:aux:W4-conv-notation`): inhabited on `(2, 1, 2, weight12)` and `(2, 0, 1, weight13)`,
   refuted on infinite weight `⊤`, out-of-range level `v < p + 1`, and dimension `n = 0`; concrete
   `headProj`, `tailProj`, `tailSubspace`, `IsTailFree`, `tailDeg`, `IsTailFreePoly`, and
   `HasPosTailDeg` checks on `ℂ³`.
2. Non-vacuity of `Thm61Hyp` and `Thm62W3Hyp` (`(6.1)_v` and `(6.2)_v`, with `v < n`): constructs
   `flatBS : BoundarySystem 2 Set.univ 0 0 1` (`n = 2, p = 0, v = 1 < 2`) for `r_1(z) = 2 Re z_1`
   with `weight13 = (1, 3) ∈ Γ_{2, 2}`, exhibits the nonzero homogeneous step field `∂_{z_2}` in
   `IsHomogStepTField 0 1 weight13 flatBS.toBoundaryData` and an explicit ordered `2`-admissible
   word `[(1, false), (1, true)]`, and proves `Thm61Hyp`, `Thm62W3Hyp`, `Thm61Concl`, and
   `Thm62Concl`.
3. Non-vacuity of `Thm63Hyp` (`(6.3)_v`) & Erratum `c84:aux:W4-err-63` check: constructs a complete
   `Thm63Hyp Set.univ 0 1 2 weight12 siegelBS.toBoundaryData` inhabitant on `ℂ²` (`p = 1, v = 2`)
   and proves `Thm63Concl`; also proves `thm63Hyp_rejects_zero_pivot` showing that `(3')`
   (`pivot_ne_zero`) rejects any degenerate `BoundaryData` with `r_j ≡ 0`.
4. Master induction predicate, external bundle, and W2/W3 level interfaces: exercises
   `levelPredicate_base`, `levelAt_of_le_p`, `InterfaceI62At.base`, `InterfaceI64At.base`,
   `inductiveStep_of_components`, `masterInduction_of_step`, and `stmtE9_holds`.
-/

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C84.W4
open Catlin.Sanity.W1a Catlin.Sanity.W2a Catlin.Sanity.W4b

namespace Catlin.Sanity.W4a

/-! ## 1. `Notation` (`c84:aux:W4-conv-notation`) and tail calculus on `ℂ³` -/

theorem notation_inhabited_and_refuted :
    «notation» 2 1 2 weight12 ∧
    NotationSetting 2 0 1 weight13 ∧
    ¬ «notation» 2 1 2 (⊤ : Weight 2) ∧
    ¬ «notation» 2 1 1 weight12 ∧
    ¬ «notation» 0 0 1 (⊥ : Weight 0) := by
  refine ⟨⟨le_rfl, le_rfl, weight12_isFinite⟩,
    ⟨le_rfl, by decide, weight13_isFinite⟩, ?_, ?_, «notation».not_zero_dim 0 1 ⊥⟩
  · intro h
    exact h.isFinite 0 rfl
  · intro h
    have := h.hpv
    omega

/-- On `ℂ³` at level `v = 2`, `z_1 + z̄_1 + |z_2|²` is tail-free (`tailDeg = 0`) while `|z_3|⁴` has
positive tail degree (`4 > 0`) and induces a non-tail-free function. -/
theorem cn3_tailFree_vs_posTailDeg :
    let pHead : Poly (Fin 3) :=
      Poly.zmono ![1, 0, 0] ![0, 0, 0] +
      Poly.zmono ![0, 0, 0] ![1, 0, 0] +
      Poly.zmono ![0, 1, 0] ![0, 1, 0]
    let pTail : Poly (Fin 3) := Poly.zmono ![0, 0, 2] ![0, 0, 2]
    IsTailFreePoly 2 pHead ∧
    IsTailFree 2 (Poly.toFn pHead) ∧
    HasPosTailDeg 2 pTail ∧
    ¬ IsTailFree 2 (Poly.toFn pTail) := by
  intro pHead pTail
  have hz0 : IsTailFreePoly 2 (Poly.zmono ![1, 0, 0] ![0, 0, 0] : Poly (Fin 3)) := by
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![1, 0, 0] : Fin 3 → ℕ) = α ∧ (![0, 0, 0] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      rw [tailDeg_eq_zero_iff]; intro i hi
      have hi2 : i = 2 := Fin.ext (show i.val = 2 by have := i.isLt; omega)
      subst hi2; simp
    · simp [h] at hc
  have hzb0 : IsTailFreePoly 2 (Poly.zmono ![0, 0, 0] ![1, 0, 0] : Poly (Fin 3)) := by
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 0, 0] : Fin 3 → ℕ) = α ∧ (![1, 0, 0] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      rw [tailDeg_eq_zero_iff]; intro i hi
      have hi2 : i = 2 := Fin.ext (show i.val = 2 by have := i.isLt; omega)
      subst hi2; simp
    · simp [h] at hc
  have hz1zb1 : IsTailFreePoly 2 (Poly.zmono ![0, 1, 0] ![0, 1, 0] : Poly (Fin 3)) := by
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 1, 0] : Fin 3 → ℕ) = α ∧ (![0, 1, 0] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      rw [tailDeg_eq_zero_iff]; intro i hi
      have hi2 : i = 2 := Fin.ext (show i.val = 2 by have := i.isLt; omega)
      subst hi2; simp
    · simp [h] at hc
  have hpHead : IsTailFreePoly 2 pHead := (hz0.add hzb0).add hz1zb1
  have hpTail : HasPosTailDeg 2 pTail := by
    intro α β hc
    rw [Poly.zcoeff_zmono] at hc
    by_cases h : (![0, 0, 2] : Fin 3 → ℕ) = α ∧ (![0, 0, 2] : Fin 3 → ℕ) = β
    · obtain ⟨rfl, rfl⟩ := h
      rw [tailDeg_pos_iff]
      exact ⟨2, le_rfl, Or.inl (by simp)⟩
    · simp [h] at hc
  refine ⟨hpHead, hpHead.isTailFree_toFn, hpTail, ?_⟩
  intro htf
  have hval := htf (Cn.mk ![0, 0, 1])
  have hhead : headProj 2 (Cn.mk ![0, 0, 1] : Cn 3) = 0 := by
    apply Cn.ext; intro i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [headProj, Cn.mk]
  rw [hhead] at hval
  have h1 : Poly.toFn pTail (Cn.mk ![0, 0, 1]) = 1 := by
    simp [pTail, Poly.toFn, Poly.zeval_mono, Fin.prod_univ_three]
  have h0 : Poly.toFn pTail 0 = 0 := by
    simp [pTail, Poly.toFn, Poly.zeval_mono, Fin.prod_univ_three]
  rw [h1, h0] at hval
  exact one_ne_zero hval

/-! ## 2. Non-vacuity of `Thm61Hyp` and `Thm62W3Hyp` on `ℂ²` (`n = 2, p = 0, v = 1 < 2`) -/

/-- Flat Levi-rank-`0` defining function `r_1(z) = 2 Re z_1` on `ℂ²`. -/
noncomputable def flatR1 (z : Cn 2) : ℝ :=
  2 * (z 0).re

theorem cplx_flatR1_eq_toFn :
    cplx flatR1 = Poly.toFn (Poly.z (0 : Fin 2) + Poly.zbar 0) := by
  funext z
  simp only [flatR1, cplx, Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
  have hre : (z 0 : ℂ) + conj (z 0) = ((2 * (z 0).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  exact hre.symm

theorem dz_flatR1 (k : Fin 2) (z : Cn 2) :
    dz k (cplx flatR1) z = if k = 0 then 1 else 0 := by
  rw [cplx_flatR1_eq_toFn, Poly.dz_toFn]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [Poly.z, Poly.zbar, Poly.toFn, Poly.zeval]

theorem dzbar_flatR1 (k : Fin 2) (z : Cn 2) :
    dzbar k (cplx flatR1) z = if k = 0 then 1 else 0 := by
  rw [cplx_flatR1_eq_toFn, Poly.dzbar_toFn]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [Poly.z, Poly.zbar, Poly.toFn, Poly.zeval]

theorem LeviForm_flatR1 (z ξ η : Cn 2) :
    LeviForm flatR1 z ξ η = 0 := by
  have hdd : ∀ j k : Fin 2, dz j (dzbar k (cplx flatR1)) z = 0 := by
    intro j k
    have hb : dzbar k (cplx flatR1) = fun _ => if k = 0 then (1 : ℂ) else 0 :=
      funext fun w => dzbar_flatR1 k w
    rw [hb]
    simp [dz, dzDir]
  simp [LeviForm_def, hdd]

theorem contDiff_flatR1 : ContDiff ℝ ∞ flatR1 :=
  contDiff_const.mul (Complex.reCLM.contDiff.comp
    (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff))

theorem isLocalDefining_flatR1 : IsLocalDefining Set.univ flatR1 where
  isOpen := isOpen_univ
  smooth := contDiff_flatR1.contDiffOn
  dr_ne z _ := by
    rw [fderiv_ne_zero_iff_exists_dz_ne_zero]
    exact ⟨0, by simp [dz_flatR1]⟩

theorem isPshOn_flatR1 : IsPshOn Set.univ flatR1 :=
  ⟨(contDiff_flatR1.of_le (by decide)).contDiffOn,
   fun z _ ξ => by simp [LeviForm_flatR1]⟩

theorem leviRank_flatR1_zero : leviRank flatR1 0 = 0 := by
  have hnull : leviNull flatR1 0 = holTangent flatR1 0 := by
    ext ξ
    simp [mem_leviNull_iff, LeviForm_flatR1]
  unfold leviRank
  rw [hnull, Nat.sub_self]

/-- Boundary system of rank `p = 0` and level `v = 1 < 2` (`codimension 1`) on `ℂ²`. -/
noncomputable def flatBS : BoundarySystem 2 Set.univ 0 0 1 where
  r := fun k => if k.val = 0 then flatR1 else fun _ => 0
  L := fun _ => 0
  c := fun k => if k.val = 0 then 1 else 3
  w := fun _ => []
  useIm := fun _ => false
  hn := by decide
  hpv := le_rfl
  hvn := by decide
  hz₀ := Set.mem_univ 0
  r1_def := isLocalDefining_flatR1
  r1_zero := by change flatR1 0 = 0; simp [flatR1]
  rank_eq := leviRank_flatR1_zero
  rk_smooth _ hk1 hkv := by omega
  Lj_smooth _ hj1 hjv := by omega
  ck_pos _ hk1 hkv := by omega
  bs1_tang _ hj1 hjp _ _ := by omega
  bs1_inv := by
    rw [Matrix.det_fin_zero]
    exact isUnit_one
  bs2_a _ hk1 hkv := by omega
  bs2_b _ hk1 hkv := by omega
  bs2_c _ hk1 hkv := by omega
  bs2_d _ hk1 hkv := by omega
  bs2_e _ hk1 hkv := by omega

theorem weight13_isStandard_zero : IsStandardWeight 0 weight13 := by
  refine ⟨weight13_isFinite, ⟨fun _ => rfl, fun _ hj1 hjp => by omega⟩, fun i hi => ?_⟩
  have hi1 : i = 1 := Fin.ext (by omega)
  subst hi1
  exact le_rfl

theorem weight13_inGammaNV_two : weight13.InGammaNV 2 := by
  intro i j hi hj
  have hi1 : i = 1 := Fin.ext (by omega)
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hi1; subst hj1; rfl

private theorem hclassFn_subset_aclass {n : ℕ} {μ : Fin n → ℝ} {s : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ s) : f ∈ Aclass μ s := by
  rcases hf with ⟨p, hp, rfl⟩
  refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
  have hzc : Poly.zcoeff p α β = 0 := by
    by_contra hne
    have hwt := (mem_Hclass_iff.mp hp) α β hne
    linarith
  rw [Poly.wirt_toFn_zero, hzc, zero_mul]

theorem flatBS_mem_HomogeneousSystem : flatBS ∈ HomogeneousSystem 0 1 weight13 := by
  have hz0 : (Poly.z (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip 1 := by
    have hm := MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight13.recip weight13.recip) (Sum.inl (0 : Fin 2))
    simpa [Hclass, Poly.IsHomog, Poly.z, weight13_recip_zero] using hm
  have hzb0 : (Poly.zbar (0 : Fin 2) : Poly (Fin 2)) ∈ Hclass weight13.recip 1 := by
    have hm := MvPolynomial.isWeightedHomogeneous_X ℂ
      (Sum.elim weight13.recip weight13.recip) (Sum.inr (0 : Fin 2))
    simpa [Hclass, Poly.IsHomog, Poly.zbar, weight13_recip_zero] using hm
  have hH : cplx (flatBS.r ⟨0, flatBS.hn⟩) ∈
      HclassFn weight13.recip (weight13.recip ⟨0, flatBS.hn⟩) := by
    have hr0 : flatBS.r ⟨0, flatBS.hn⟩ = flatR1 := rfl
    have hrec0 : weight13.recip ⟨0, flatBS.hn⟩ = 1 := weight13_recip_zero
    rw [hr0, hrec0]
    exact ⟨Poly.z 0 + Poly.zbar 0, Hclass.add hz0 hzb0, cplx_flatR1_eq_toFn⟩
  refine ⟨⟨weight13_isStandard_zero.hasBaseWeights, hclassFn_subset_aclass hH,
    fun _ hk1 hkv => by omega⟩, ?_⟩
  rw [isHomogRelativeTo_univ_iff]
  exact ⟨hH, fun _ hk1 hkv => by omega, fun _ hi1 hiv => by omega⟩

theorem flatBS_normalized : Normalized 0 1 flatBS.toBoundaryData := by
  refine ⟨{
    hpv := le_rfl
    hvn := by decide
    f := fun _ => 0
    noPure := fun _ _ => W2.withoutPureTerms_zero
    dep_base := fun _ _ => W2.dependsOnZ_zero _
    dep_rk := fun _ hk1 hkv => by omega
    eq_rk := fun _ hk1 hkv => by omega
    eq_r1 := fun z => ?_ }⟩
  change cplx flatR1 z = _
  simp [flatR1, cplx, Poly.toFn, Poly.zeval]

theorem flatBS_commutatorMultitypeV :
    commutatorMultitypeV flatBS = weight13.prefixTuple 1 := by
  have hget : ∀ i : Fin 1,
      (commutatorMultitypeV flatBS).get i = (weight13.prefixTuple 1).get i := by
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp [commutatorMultitypeV, Weight.prefixTuple]
  exact congrArg toLex (funext hget)

private theorem cvfield_apply_zero_fn {n : ℕ} (Z : CVField n) :
    Z.apply (fun _ : Cn n => (0 : ℂ)) = 0 := by
  funext z
  simp [CVField.apply_def, dz, dzbar, dzDir, dzbarDir]

private theorem evalListD_flatR1_eq_zero_of_coeff_zero (Ls : _root_.List (CVField 2))
    (h0 : ∀ L ∈ Ls, L.coeff 0 = 0) :
    evalListD (cplx flatR1) Ls = 0 := by
  unfold evalListD
  induction Ls with
  | nil => rfl
  | cons L rest ih =>
    cases rest with
    | nil => rfl
    | cons Y tail =>
      cases tail with
      | nil =>
        change CVField.d (cplx flatR1) (L.bracket Y) = 0
        have hL0 : L.coeff 0 = 0 := h0 L (by simp)
        have hY0 : Y.coeff 0 = 0 := h0 Y (by simp)
        have hbr0 : ∀ z : Cn 2, (L.bracket Y).hol z 0 = 0 := by
          intro z
          change (L.bracket Y).coeff 0 z = 0
          rw [CVField.bracket_coeff, hY0, hL0]
          have ha1 := congrFun (cvfield_apply_zero_fn L) z
          have ha2 := congrFun (cvfield_apply_zero_fn Y) z
          change L.apply (fun _ => 0) z - Y.apply (fun _ => 0) z = 0
          rw [ha1, ha2, sub_self]
        funext z
        simp [CVField.d, dAt_def, dz_flatR1, hbr0 z]
      | cons Z more =>
        change L.apply (evalListForm (CVField.d (cplx flatR1)) (Y :: Z :: more)) = 0
        have hrest : evalListForm (CVField.d (cplx flatR1)) (Y :: Z :: more) = 0 :=
          ih fun M hM => h0 M (_root_.List.mem_cons_of_mem L hM)
        rw [hrest]
        exact cvfield_apply_zero_fn L

/-- Constant tangential vector field `∂_{z_2}` on `ℂ²` is a nonzero element of
`IsHomogStepTField 0 1 weight13 flatBS.toBoundaryData`, and `[(1, false), (1, true)]` is an
ordered `2`-admissible word. -/
noncomputable def flatStepField : VField 2 :=
  fun _ => Cn.mk ![0, 1]

theorem flatStepField_nonvacuous :
    flatStepField ≠ 0 ∧
    IsHomogStepTField 0 1 weight13 flatBS.toBoundaryData flatStepField ∧
    Word.IsOrdered ([(1, false), (1, true)] : Word 2) ∧
    Word.IsAdmissible 0 1 weight13.toRealTuple ([(1, false), (1, true)] : Word 2) := by
  refine ⟨?_, ⟨by decide, ?_, ?_⟩, by simp [Word.IsOrdered], ?_⟩
  · intro h0
    have := congrArg (fun V : VField 2 => V 0 1) h0
    simp [flatStepField] at this
  · intro k
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine ⟨0, zero_mem_Hclass _ _, ?_⟩
      funext z
      simp [flatStepField, VField.coeff, Poly.toFn, Poly.zeval]
    · have heq1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [heq1, sub_self]
      have hm : Poly.zmono (0 : Fin 2 → ℕ) 0 ∈ Hclass weight13.recip 0 := by
        change Poly.IsHomog weight13.recip 0 (Poly.zmono 0 0)
        rw [← wt_zero weight13.recip]
        exact Poly.isHomog_zmono weight13.recip 0 0
      refine ⟨Poly.zmono 0 0, hm, ?_⟩
      funext z
      simp [flatStepField, VField.coeff, Poly.toFn, Poly.zeval_mono]
  · refine ⟨fun z _ => ?_, fun _ hj1 hjp => by omega, fun _ hk1 hkv => by omega⟩
    change flatStepField.apply (cplx flatR1) z = 0
    rw [VField.apply_def, Fin.sum_univ_two]
    simp [flatStepField, dz_flatR1]
  · refine ⟨⟨by decide, ?_⟩, ?_, ?_⟩
    · intro x hx
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · decide
    · have hlow : Word.lowerWeightSum 0 1 weight13.toRealTuple
          ([(1, false), (1, true)] : Word 2) = 0 := by
        unfold Word.lowerWeightSum
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · omega
        · rfl
      rw [hlow]
      norm_num

/-- Non-vacuous inhabitant of `Thm61Hyp` (and `Thm62W3Hyp`) at `n = 2, p = 0, v = 1 < 2`. -/
theorem thm61Hyp_flatBS : Thm61Hyp 0 1 weight13 flatBS where
  hv := by decide
  inGammaNV := weight13_inGammaNV_two
  isStandard := weight13_isStandard_zero
  isHomog := flatBS_mem_HomogeneousSystem
  isNormalized := flatBS_normalized
  isPsh := isPshOn_flatR1
  commutator_eq := flatBS_commutatorMultitypeV
  lists_vanish := by
    intro hv w X _ hadm _ hT
    have hv1 : (⟨1, hv⟩ : Fin 2) = 1 := rfl
    have hX0 : X.coeff 0 = 0 := by
      funext z
      have hz := hT.1 z (Set.mem_univ z)
      rw [VField.apply_def, Fin.sum_univ_two] at hz
      simpa [flatBS, dz_flatR1, VField.coeff] using hz
    have hLs0 : ∀ L ∈ Word.realizeWith flatBS.L ⟨1, hv⟩ X w, L.coeff 0 = 0 := by
      intro L hL
      simp only [Word.realizeWith, Word.realize, _root_.List.mem_map] at hL
      rcases hL with ⟨⟨j, b⟩, hmem, rfl⟩
      have hj_range := hadm.1.2 (j, b) hmem
      have hj_bounds : 1 ≤ j.val ∧ j.val ≤ 1 := hj_range
      have hj1 : j = ⟨1, hv⟩ := Fin.ext (by omega)
      subst hj1
      cases b
      · simp [CVField.coeff, hX0]
      · funext z; simp [CVField.coeff, VField.coeff]
    have hall := evalListD_flatR1_eq_zero_of_coeff_zero (Word.realizeWith flatBS.L ⟨1, hv⟩ X w) hLs0
    exact congrFun hall 0

theorem thm62W3Hyp_flatBS : Thm62W3Hyp 0 1 weight13 flatBS :=
  thm61Hyp_iff_thm62W3Hyp.mp thm61Hyp_flatBS

theorem thm61Concl_and_thm62Concl_flatBS :
    Thm61Concl 0 1 flatBS.toBoundaryData ∧ Thm62Concl 0 1 flatBS.toBoundaryData := by
  have htf : Thm61Concl 0 1 flatBS.toBoundaryData := by
    intro k hk z
    have hk0 : k = 0 := Fin.ext ((isActiveSystemIdx_base 0 k).mp hk)
    subst hk0
    change flatR1 z = flatR1 (headProj 1 z)
    simp [flatR1, headProj, Cn.mk]
  refine ⟨htf, fun k hk z hz => ?_⟩
  have hk0 : k = 0 := Fin.ext ((isActiveSystemIdx_base 0 k).mp hk)
  subst hk0
  rw [(htf 0 hk).eq_zero_pt_on_tailSubspace hz]
  exact flatBS.r1_zero

/-! ## 3. Non-vacuity of `Thm63Hyp` (`(6.3)_v`) and Erratum `c84:aux:W4-err-63` check -/

theorem thm63Hyp_siegelBS :
    Thm63Hyp Set.univ 0 1 2 weight12 siegelBS.toBoundaryData where
  hpv := le_rfl
  hvn := le_rfl
  hz₀ := Set.mem_univ 0
  rk_smooth _ hk1 hkv := by omega
  Lj_smooth j hj1 := by
    have hj : j = 1 := Fin.ext (by omega)
    subst hj
    exact siegelL2_smooth
  inGammaNV := inGammaNV_succ_self weight12
  isStandard := weight12_isStandard
  c_eq _ hj1 hjv := by omega
  r1_zero := siegelBS.r1_zero
  r1_def := isLocalDefining_siegelR1
  r1_psc := ⟨Set.univ, isOpen_univ, Set.mem_univ 0, Set.Subset.rfl, leviPscOn_siegelR1⟩
  levi_special_inv := siegelBS.bs1_inv
  levi_nonspecial_zero_at i j _ _ hge := by
    have := i.isLt; have := j.isLt; omega
  levi_mixed_zero_on i _ hi _ _ _ _ := by
    have := i.isLt; omega
  tang_lower k j hk hj1 _ z _ := by
    have hk0 : k = 0 := Fin.ext ((isActiveSystemIdx_base 1 k).mp hk)
    have hj : j = 1 := Fin.ext (by omega)
    subst hk0; subst hj
    exact siegelL2_tangential z
  fields_linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have huniq : ∀ x : {j : Fin 2 // 1 ≤ j.val}, x = ⟨1, le_rfl⟩ :=
      fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (show j.val = 1 by have := j.isLt; omega))
    rw [huniq i]
    have hsum : (∑ x : {j : Fin 2 // 1 ≤ j.val}, g x • siegelBS.L x.1 0) =
        g ⟨1, le_rfl⟩ • siegelL2 0 := by
      have huniv : (Finset.univ : Finset {j : Fin 2 // 1 ≤ j.val}) = {⟨1, le_rfl⟩} := by
        ext x; simp [huniq x]
      rw [huniv, Finset.sum_singleton]
      rfl
    rw [hsum] at hg
    have hcoord := congrArg (fun v : Cn 2 => v 1) hg
    simpa [siegelL2, VField.ofCoeff] using hcoord
  word_props _ hj1 hjv := by omega
  word_eval_ne_zero _ hj1 hjv := by omega
  rj_eq _ hj1 hjv _ _ := by omega
  pivot_ne_zero _ hj1 hjv := by omega
  subweight_lists_zero w hw _ _ := by
    cases w with
    | nil =>
      have := hw.1
      simp at this
    | cons x _ =>
      have hx := hw.2 x (by simp)
      omega

theorem thm63Concl_siegelBS :
    Thm63Concl Set.univ 0 1 2 weight12 siegelBS.toBoundaryData := by
  refine ⟨siegelBS, rfl, ?_, fun hv => by omega⟩
  have hget : ∀ i : Fin 2,
      (commutatorMultitypeV siegelBS).get i = (weight12.prefixTuple 2).get i := by
    intro i
    have hcm := congrArg (fun T => WeightTuple.get T i) siegelBS_commutatorMultitype
    have hi : i.val ≤ 1 := by have := i.isLt; omega
    simpa [commutatorMultitypeV, commutatorMultitype, Weight.prefixTuple, Weight.toTuple,
      i.isLt, hi] using hcm
  exact congrArg toLex (funext hget)

/-- Regression check for Erratum `c84:aux:W4-err-63`: at any level `v > p + 1` (`v ≤ n`), if a
candidate `D : BoundaryData n` has `D.r ⟨p + 1, _⟩ ≡ 0` (the wrong `{Re, Im}` sign pathology),
`Thm63Hyp` rejects `D` via `pivot_ne_zero` (`(3')`). -/
theorem thm63Hyp_rejects_zero_pivot {n p v : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {Λ : Weight n}
    {D : BoundaryData n} (hpv : p + 2 ≤ v) (hvn : v ≤ n)
    (hr_zero : D.r ⟨p + 1, by omega⟩ = 0) :
    ¬ Thm63Hyp U z₀ p v Λ D := by
  intro h
  let idx : Fin n := ⟨p + 1, by omega⟩
  apply h.pivot_ne_zero idx (by simp [idx]) (by simp [idx]; omega)
  change (D.L idx).apply (cplx (D.r ⟨p + 1, by omega⟩)) z₀ = 0
  rw [hr_zero]
  have hc0 : cplx (0 : Cn n → ℝ) = fun _ => (0 : ℂ) := by
    funext z; simp [cplx]
  rw [hc0]
  have ha := congrFun (cvfield_apply_zero_fn (CVField.ofHol (D.L idx))) z₀
  simpa using ha

/-! ## 4. Master predicate, external bundle, and W2/W3 interface checks -/

theorem master_induction_and_external_checks (p : ℕ) :
    levelPredicate p p ∧
    LevelAt p p ∧
    StmtE9 ∧
    (InterfaceI62At p (p + 1) → Level62 p (p + 1)) ∧
    (InterfaceI64At p (p + 1) → Level61 p (p + 1) → Level64 p (p + 1)) ∧
    ((∀ η : ℕ, p + 1 ≤ η → levelPredicate p (η - 1) → levelPredicate p η) →
      ∀ η : ℕ, levelPredicate p η) :=
  ⟨levelPredicate_base p, levelAt_of_le_p le_rfl, stmtE9_holds,
   InterfaceI62At.base, InterfaceI64At.base, masterInduction_of_step⟩

end Catlin.Sanity.W4a

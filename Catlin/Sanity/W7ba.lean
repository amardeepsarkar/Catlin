import Catlin.Sanity.Core
import Catlin.Sanity.W7a1
import Catlin.C87.W7ba.Standing
import Catlin.C87.W7ba.Def41Reading
import Catlin.C87.W7ba.Tracked
import Catlin.C87.W7ba.InterfaceW7a
import Catlin.C87.W7ba.Interface1984
import Catlin.C87.W7ba.WeightedDefs
import Catlin.C87.W7ba.RescaledClass

/-!
# Catlin.Sanity.W7ba

Non-vacuity and API sanity suite for the 7 definition and convention nodes of Chapter `W7ba`
(Catlin 1987, §7 (I): Lemma 7.1 and Proposition 7.2):

1. `Standing.lean` (`c87:aux:W7b-standing`, `Catlin.C87.W7b.standing`):
   instantiates `standing 2` on the Siegel domain (`siegelW7bStanding`), verifies `d = 2`,
   `3 ≤ T`, `0 < NGamma 2 1 4`, `tildeLambdaVec = tildeWeightOf`, `c84WeightOfGammaPrime` on
   `[1, 4]` (`IsFinite`, `InGammaNV 2`, `.recip = listRecip 2 [1, 4]`, `C84.IsStandardWeight 0`),
   and `realize_sharpFieldOf_eq_realizeWith`.
2. `Def41Reading.lean` (`c87:aux:W7b-def41-reading`, `Catlin.C87.W7b.def41Reading`):
   constructs unconditional witnesses `siegelDef41Rank0`, `siegelDef41Rank1`, and `quarticDef41`,
   verifies `record = 1`, `cl_x_unit`, `ConstPackage.toSeq`, `dominatedBySeq_toSeq`, and
   `dominates_ofSeq_of_dominatedBySeq`.
3. `Tracked.lean` (`c87:aux:W7b-tracked`, `Catlin.C87.W7b.Tracked`):
   constructs unconditional witnesses `siegelTrackedRank0` (`p = 0, v = 1`) and `quarticTracked`
   (`p = 0, v = 2`, exercising `(T2)` non-vacuously with `‖L_2 r_2(0)‖ = 1 ≥ c_piv = 1`), and
   verifies `record_ge_rpow`, `pivot_ne_zero`, `restrict`, `mono_package`, and `ofDominatedBySeq`.
4. `InterfaceW7a.lean` (`c87:aux:W7b-interface-W7a`, `Catlin.C87.W7b.interfaceW7a`) and
   `Interface1984.lean` (`c87:aux:W7b-interface-1984`, `Catlin.C87.W7b.interface1984`):
   verifies `stmtC84Thm63_of_levelPredicate`, `stmtC84Thm61_of_levelPredicate`,
   `interface1984.of_levelPredicate_and_external`, `interfaceW7a.prop53_def41Reading`,
   `interfaceW7a.thm34_standing` (`ℝ≥0∞` `iSup` form), and `interfaceW7a.thm34_standing_sSup`.
5. `WeightedDefs.lean` (`c87:aux:W7b-weighted-defs`, `Catlin.C87.W7b.weightedDefs`):
   instantiates `weightedDefs 2 (listRecip 2 [1, 2])`, proves `cm1 1 2 2 ∈ aclassPlusList 2 [1, 2] 1`
   with `truncPolyList [1, 2] 1 (cm1 1 2 2) = 0` and `truncFnList [1, 2] 1 (cm1 1 2 2) = 0`, and
   verifies `dilationWt_mul` and `dilationWt_mapsTo_closedPolydiscR`.
6. `RescaledClass.lean` (`c87:aux:W7b-class`, `Catlin.C87.W7b.RescaledClass`):
   constructs an unconditional witness `siegelRescaledSys` in
   `RescaledClass 4 1 0 [1, 2] (fun _ => 3) (1 / 2)` satisfying all ten clauses `(S1)`–`(S10)` with
   active `(S9)` witness `ᾱ = β̄ = ![0, 1]`, and exercises `mono_K`, `c84Weight`, and `s10_leviAt`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C84 Catlin.C87 Catlin.C87.W7b

namespace Catlin.Sanity.W7ba

/-! ## 1. `standing` (`c87:aux:W7b-standing`) and `Γ'(T) → C84.Weight n` bridges -/

/-- Concrete `standing 2` (`q = 1, d = 2`) on the Siegel model hypersurface given `D_1(0) < ∞`. -/
noncomputable def siegelW7bStanding (hDq : Dq W7a1.siegelR 0 1 < ⊤) : standing 2 where
  q := 1
  two_le_n := le_rfl
  one_le_q := le_rfl
  q_le_n_sub_one := le_rfl
  Ω := W7a1.siegelOmega
  U₀ := Set.univ
  r := W7a1.siegelR
  isDefiningOn := W7a1.isDefiningOn_siegel
  leviPscOn := W7a1.leviPscOn_siegel
  z₀ := 0
  z₀_mem_U₀ := Set.mem_univ 0
  z₀_mem_frontier := W7a1.siegelStanding.z₀'_mem_frontier
  Dq_lt_top := hDq

theorem siegelW7bStanding_props (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    (siegelW7bStanding hDq).d = 2 ∧
    3 ≤ (siegelW7bStanding hDq).T ∧
    0 < (siegelW7bStanding hDq).NGammaVal ∧
    (siegelW7bStanding hDq).r (siegelW7bStanding hDq).z₀ = 0 :=
  ⟨rfl,
   (siegelW7bStanding hDq).three_le_T,
   (siegelW7bStanding hDq).NGammaVal_pos,
   (siegelW7bStanding hDq).r_z₀_eq_zero⟩

theorem sanity_NGamma_pos : 0 < NGamma 2 1 4 :=
  NGamma_pos 2 1 4

theorem pair_one_four_mem_GammaPrime : ([1, 4] : _root_.List ℝ) ∈ GammaPrime 2 1 4 := by
  simpa using W7a1.pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 4)
    (by decide) (by decide) le_rfl

theorem sanity_c84Weight_quartic :
    (c84WeightOfGammaPrime pair_one_four_mem_GammaPrime).IsFinite ∧
    (c84WeightOfGammaPrime pair_one_four_mem_GammaPrime).InGammaNV 2 ∧
    (c84WeightOfGammaPrime pair_one_four_mem_GammaPrime).recip = listRecip 2 [1, 4] ∧
    C84.IsStandardWeight 0 (c84WeightOfGammaPrime pair_one_four_mem_GammaPrime) := by
  refine ⟨c84WeightOfGammaPrime_isFinite pair_one_four_mem_GammaPrime,
    c84WeightOfGammaPrime_inGammaNV pair_one_four_mem_GammaPrime,
    c84WeightOfGammaPrime_recip pair_one_four_mem_GammaPrime,
    c84WeightOfGammaPrime_isStandardWeight pair_one_four_mem_GammaPrime le_rfl ?_ ?_⟩
  · intro i _ h1 hp
    omega
  · norm_num

theorem sanity_tildeLambdaVec_append :
    tildeLambdaVec 2 ([1] ++ [2]) = tildeWeightOf [1] 2 :=
  tildeLambdaVec_append_eq_tildeWeightOf [1] 2

theorem sanity_realize_sharpFieldOf (LPrime : Fin 2 → VField 2) (Lθ : VField 2)
    (w : C84.Word 2) :
    C84.Word.realize (sharpFieldOf 1 LPrime Lθ) w =
      C84.Word.realizeWith LPrime ⟨1, by decide⟩ Lθ w :=
  realize_sharpFieldOf_eq_realizeWith (by decide) LPrime Lθ w

/-! ## 2. `def41Reading` (`c87:aux:W7b-def41-reading`) and `ConstPackage` -/

noncomputable def siegelDef41Rank0 :
    def41Reading 1 W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 0 1 :=
  def41Reading.ofApproxBoundarySystem W7a1.siegelSysRank0 rfl

noncomputable def siegelDef41Rank1 :
    def41Reading 1 W7a1.siegelStanding (BoundDatum.constUnit 2 (by norm_num)) 1 2 :=
  def41Reading.ofApproxBoundarySystem W7a1.siegelSysRank1 rfl

noncomputable def quarticDef41 :
    def41Reading 1 W7a1.quarticStanding W7a1.quarticBounds 0 2 :=
  def41Reading.ofApproxBoundarySystem W7a1.quarticSys rfl

theorem siegelDef41Rank0_record :
    siegelDef41Rank0.record = 1 ∧ siegelDef41Rank0.r1 0 = 0 :=
  ⟨rfl, siegelDef41Rank0.r1_zero_eq_zero⟩

def quarticPkg : ConstPackage where
  B := W7a1.quarticBounds
  hCx := rfl
  c_Pi := 1
  c_Pi_pos := zero_lt_one
  c_Pi_le_one := le_rfl
  c_piv := 1
  c_piv_pos := zero_lt_one

theorem sanity_quarticPkg_seq :
    IsPackageSeq quarticPkg.toSeq ∧
    quarticPkg.DominatedBySeq quarticPkg.toSeq ∧
    quarticPkg.Dominates (ConstPackage.ofSeq quarticPkg.isPackageSeq_toSeq) :=
  ⟨quarticPkg.isPackageSeq_toSeq,
   quarticPkg.dominatedBySeq_toSeq,
   ConstPackage.dominates_ofSeq_of_dominatedBySeq quarticPkg.dominatedBySeq_toSeq⟩

/-! ## 3. `Tracked` (`c87:aux:W7b-tracked`) with non-vacuous `(T2)` pivot -/

noncomputable def siegelTrackedRank0 :
    Tracked 1 W7a1.siegelStanding (ConstPackage.constUnit 2 (by norm_num)) 0 1 where
  todef41Reading := siegelDef41Rank0
  mapsTo_closed := fun _ _ => Set.mem_univ _
  record_ge := by
    have hc : (ConstPackage.constUnit 2 (by norm_num)).c_Pi = 1 := rfl
    have hκ : siegelDef41Rank0.κ = 1 := rfl
    change (ConstPackage.constUnit 2 (by norm_num)).c_Pi *
      Real.rpow (W7a1.siegelStanding.delta (seqPlus W7a1.siegelStanding.T siegelDef41Rank0.Λ))
        (((1 - 1 : ℕ) : ℝ) * ((W7a1.siegelStanding.T : ℝ) ^ (2 + 1))⁻¹) ≤
      siegelDef41Rank0.κ
    rw [hc, hκ]
    simp
  pivots_ge := fun _ hk1 hkv => by omega

private theorem contDiff_cm1_local (c : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (W7a1.cm1 c a b) := by
  have hz1 : ContDiff ℝ ∞ (fun y : Cn 2 => y 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hcz1 : ContDiff ℝ ∞ (fun y : Cn 2 => conj (y 1)) :=
    Complex.conjCLE.contDiff.comp hz1
  exact (contDiff_const.mul (hz1.pow a)).mul (hcz1.pow b)

/-- Non-vacuous `Tracked` witness at `(p, v) = (0, 2)` on the quartic model, actively exercising
`(T2)` at `k = 1` (`‖L_2 r_2(0)‖ = 1 ≥ c_piv = 1`). -/
noncomputable def quarticTracked :
    Tracked 1 W7a1.quarticStanding quarticPkg 0 2 where
  todef41Reading := quarticDef41
  mapsTo_closed := fun _ _ => Set.mem_univ _
  record_ge := by
    have hc : quarticPkg.c_Pi = 1 := rfl
    have hΛ : quarticDef41.Λ = [1, 4] := rfl
    have hκ : quarticDef41.κ = 1 := rfl
    have hd_pos : 0 < W7a1.quarticStanding.delta (seqPlus W7a1.quarticStanding.T [1, 4]) :=
      W7a1.quarticStanding.delta_pos _
    have hd_lt : W7a1.quarticStanding.delta (seqPlus W7a1.quarticStanding.T [1, 4]) < 1 :=
      W7a1.quarticStanding.delta_lt_one _
    have hexp_nn :
        0 ≤ (((2 - 1 : ℕ) : ℝ) * ((W7a1.quarticStanding.T : ℝ) ^ (2 + 1))⁻¹) := by
      positivity
    change quarticPkg.c_Pi *
      Real.rpow (W7a1.quarticStanding.delta (seqPlus W7a1.quarticStanding.T quarticDef41.Λ))
        (((2 - 1 : ℕ) : ℝ) * ((W7a1.quarticStanding.T : ℝ) ^ (2 + 1))⁻¹) ≤
      quarticDef41.κ
    rw [hc, hΛ, hκ, one_mul]
    exact Real.rpow_le_one hd_pos.le hd_lt.le hexp_nn
  pivots_ge := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    have hdz1 : dz 1 (cplx (fun z : Cn 2 => 2 * (z 1).re)) 0 = 1 := by
      have hcplx : cplx (fun z : Cn 2 => 2 * (z 1).re) =
          W7a1.cm1 1 1 0 + W7a1.cm1 1 0 1 := by
        funext z
        apply Complex.ext <;> simp [cplx, W7a1.cm1]; ring
      have hsm1 : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 0) (unitPolydisc 2) :=
        (contDiff_cm1_local 1 1 0).contDiffOn
      have hsm2 : ContDiffOn ℝ ∞ (W7a1.cm1 1 0 1) (unitPolydisc 2) :=
        (contDiff_cm1_local 1 0 1).contDiffOn
      rw [← wirt_unitMidx_left, hcplx,
        wirt_add_on (unitMidx 1) 0 hsm1 hsm2 isOpen_unitPolydisc (by simp) zero_mem_unitPolydisc]
      have hv1 : wirt (unitMidx 1) 0 (W7a1.cm1 1 1 0) 0 = 1 := by
        rw [wirt_unitMidx_left]
        have hz1 : W7a1.cm1 1 1 0 = (fun z : Cn 2 => z 1) := by funext z; simp [W7a1.cm1]
        rw [hz1, Sanity.dz_coord]
        simp
      have hv2 : wirt (unitMidx 1) 0 (W7a1.cm1 1 0 1) 0 = 0 :=
        (W7a1.wirt_cm1_props (unitMidx 1) 0 1 0 1).2 (Or.inr (Or.inr (Or.inl (by simp [unitMidx]))))
      rw [hv1, hv2, add_zero]
    have happly :
        (W7a1.quarticL2).apply (cplx (fun z : Cn 2 => 2 * (z 1).re)) 0 = 1 := by
      rw [VField.apply_def, Fin.sum_univ_two, hdz1]
      simp [W7a1.quarticL2]
    change quarticPkg.c_piv ≤
      ‖(W7a1.quarticLFam 1).apply (cplx (W7a1.quarticR12 1)) 0‖
    have hl : W7a1.quarticLFam 1 = W7a1.quarticL2 := rfl
    have hr : W7a1.quarticR12 1 = (fun z : Cn 2 => 2 * (z 1).re) := rfl
    rw [hl, hr, happly, norm_one]
    exact le_rfl

theorem quarticTracked_pivot_ne_zero :
    (quarticTracked.L 1).apply (cplx (quarticTracked.rSys 1)) 0 ≠ 0 :=
  quarticTracked.pivot_ne_zero le_rfl (by decide)

noncomputable def quarticTrackedPromoted :
    Tracked 1 W7a1.quarticStanding (ConstPackage.ofSeq quarticPkg.isPackageSeq_toSeq) 0 2 :=
  quarticTracked.ofDominatedBySeq quarticPkg.dominatedBySeq_toSeq

/-! ## 4. `interfaceW7a` (`c87:aux:W7b-interface-W7a`) and `interface1984` (`c87:aux:W7b-interface-1984`) -/

theorem sanity_interface1984_extract (hInd : ∀ p η : ℕ, C84.W4.levelPredicate p η) :
    StmtC84Thm63 ∧ StmtC84Thm61 :=
  ⟨stmtC84Thm63_of_levelPredicate hInd, stmtC84Thm61_of_levelPredicate hInd⟩

theorem sanity_interfaceW7a_prop53 (hI : interfaceW7a)
    (hδ₀ : W7a1.siegelStanding.δ₀ ≤
      (BoundDatum.constUnit 2 (by norm_num)).deltaFiveOne 2 W7a1.siegelStanding.q
        W7a1.siegelStanding.T) :
    ∃ (i₀ : Fin (siegelDef41Rank0.toSec5Standing le_rfl).candCount)
      (hi_succ : i₀.val + 1 < (siegelDef41Rank0.toSec5Standing le_rfl).candCount),
      IsProp53Crossing (siegelDef41Rank0.toSec5Standing le_rfl) i₀ hi_succ :=
  hI.prop53_def41Reading siegelDef41Rank0 le_rfl hδ₀

theorem sanity_interfaceW7a_thm34 (hI : interfaceW7a) (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    let S := siegelW7bStanding hDq
    ∃ (rad c34 : ℝ), 0 < rad ∧ 0 < c34 ∧
      Metric.ball S.z₀ rad ⊆ S.U₀ ∧
      ∀ {ζ : Cn 2}, ζ ∈ Metric.ball S.z₀ rad ∩ frontier S.Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn S.q → Cn 2},
        IsNormalizedManifold σ g 1 1 →
        Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
        g 0 = ζ →
        ENNReal.ofReal (c34 * σ ^ S.T₀) ≤
          ⨆ u ∈ Metric.ball (0 : Cn S.q) σ, ENNReal.ofReal |S.r (g u)| :=
  hI.thm34_standing (siegelW7bStanding hDq) le_rfl ⟨zero_lt_one, le_rfl⟩

theorem sanity_interfaceW7a_thm34_sSup (hI : interfaceW7a) (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    let S := siegelW7bStanding hDq
    ∃ (rad c34 : ℝ), 0 < rad ∧ 0 < c34 ∧
      Metric.ball S.z₀ rad ⊆ S.U₀ ∧
      ∀ {ζ : Cn 2}, ζ ∈ Metric.ball S.z₀ rad ∩ frontier S.Ω →
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {g : Cn S.q → Cn 2},
        IsNormalizedManifold σ g 1 1 →
        Set.MapsTo g (Metric.ball (0 : Cn S.q) σ) S.U₀ →
        g 0 = ζ →
        BddAbove ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) →
        c34 * σ ^ S.T₀ ≤ sSup ((fun u => |S.r (g u)|) '' Metric.ball (0 : Cn S.q) σ) :=
  hI.thm34_standing_sSup (siegelW7bStanding hDq) le_rfl ⟨zero_lt_one, le_rfl⟩

/-! ## 5. `weightedDefs` (`c87:aux:W7b-weighted-defs`) -/

theorem pair_one_two_mem_GammaPrime : ([1, 2] : _root_.List ℝ) ∈ GammaPrime 2 1 4 := by
  simpa using W7a1.pair_one_nat_mem_GammaPrime (n := 2) (q := 1) (m := 2)
    (by decide) le_rfl (by decide)

theorem siegelWeightedDefs : weightedDefs 2 (listRecip 2 [1, 2]) :=
  weightedDefs.ofGammaPrime pair_one_two_mem_GammaPrime

/-- `z_2² z̄_2²` has `(1, 2)`-weight `2 > 1`, so it lies in `𝒜_+(1; (1, 2))` and its weight-`1`
truncation vanishes identically. -/
theorem cm1_2_2_mem_aclassPlus :
    W7a1.cm1 1 2 2 ∈ aclassPlusList 2 [1, 2] 1 := by
  refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ 0, (contDiff_cm1_local 1 2 2).contDiffOn⟩, ?_⟩
  intro α β hw
  have hw_eq : wt (listRecip 2 [1, 2]) α β =
      ((α 0 + β 0 : ℕ) : ℝ) + ((α 1 + β 1 : ℕ) : ℝ) / 2 := by
    rw [← listWt_add_eq_wt]
    simp [listWt, Fin.sum_univ_two, listRecip]
    ring
  rw [hw_eq] at hw
  have hnot : α 0 ≠ 0 ∨ β 0 ≠ 0 ∨ α 1 ≠ 2 ∨ β 1 ≠ 2 := by
    by_cases h1 : α 1 = 2 ∧ β 1 = 2
    · exfalso
      have hnn : (0 : ℝ) ≤ ((α 0 + β 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [h1.1, h1.2] at hw
      norm_num at hw
      linarith
    · by_cases ha1 : α 1 = 2
      · exact Or.inr (Or.inr (Or.inr fun hb1 => h1 ⟨ha1, hb1⟩))
      · exact Or.inr (Or.inr (Or.inl ha1))
  exact (W7a1.wirt_cm1_props α β 1 2 2).2 hnot

theorem trunc_cm1_2_2_eq_zero :
    truncPolyList [1, 2] 1 (W7a1.cm1 1 2 2) = 0 ∧
    truncFnList [1, 2] 1 (W7a1.cm1 1 2 2) = 0 :=
  ⟨truncPoly_eq_zero_of_mem_AclassPlus cm1_2_2_mem_aclassPlus,
   truncFn_eq_zero_of_mem_AclassPlus cm1_2_2_mem_aclassPlus⟩

theorem sanity_dilation_closedPolydisc :
    Set.MapsTo (dilationList [1, 2] (1 / 4)) (closedPolydiscR 2 2) (closedPolydiscR 2 2) :=
  dilationWt_mapsTo_closedPolydiscR siegelWeightedDefs.recip_pos (by norm_num) (by norm_num)

/-! ## 6. `RescaledClass` (`c87:aux:W7b-class`) non-vacuous witness `(S1)`–`(S10)` -/

private theorem iter_dzDir_zero2 (v : Cn 2) : ∀ m : ℕ, (dzDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzDir_zero2 v m]; funext x; simp [dzDir]

private theorem iter_dzbarDir_zero2 (v : Cn 2) : ∀ m : ℕ, (dzbarDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzbarDir_zero2 v m]; funext x; simp [dzbarDir]

private theorem wirt_coord0_props (α β : Fin 2 → ℕ) :
    (∀ w ∈ unitPolydisc 2, ‖wirt α β (fun z : Cn 2 => z 0) w‖ ≤ 1) ∧
    (wirt α β (fun z : Cn 2 => z 0) 0 = if α 0 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ β 1 = 0 then 1 else 0) := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hdb : ∀ j : Fin 2, dzbarDir (Cn.e j) (fun z : Cn 2 => z 0) = 0 := by
    intro j; funext z; exact Sanity.dzbar_coord 0 j z
  have hd1 : dzDir (Cn.e 1) (fun z : Cn 2 => z 0) = 0 := by
    funext z; change dz 1 (fun w : Cn 2 => w 0) z = 0; rw [Sanity.dz_coord]; simp
  have hd0 : dzDir (Cn.e 0) (fun z : Cn 2 => z 0) = fun _ => 1 := by
    funext z; change dz 0 (fun w : Cn 2 => w 0) z = 1; rw [Sanity.dz_coord]; simp
  have hd0_const : dzDir (Cn.e 0) (fun _ : Cn 2 => (1 : ℂ)) = 0 := by
    funext z; simp [dzDir]
  have hform : wirt α β (fun z : Cn 2 => z 0) =
      if β 1 = 0 ∧ β 0 = 0 ∧ α 1 = 0 then
        if α 0 = 0 then (fun z : Cn 2 => z 0)
        else if α 0 = 1 then (fun _ : Cn 2 => 1)
        else 0
      else 0 := by
    simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
    cases β 1 with
    | succ _ =>
      rw [Function.iterate_succ_apply, hdb 1, iter_dzbarDir_zero2, iter_dzbarDir_zero2,
        iter_dzDir_zero2, iter_dzDir_zero2]
      simp
    | zero =>
      simp only [Function.iterate_zero, id_eq, true_and]
      cases β 0 with
      | succ _ =>
        rw [Function.iterate_succ_apply, hdb 0, iter_dzbarDir_zero2, iter_dzDir_zero2,
          iter_dzDir_zero2]
        simp
      | zero =>
        simp only [Function.iterate_zero, id_eq, true_and]
        cases α 1 with
        | succ _ =>
          rw [Function.iterate_succ_apply, hd1, iter_dzDir_zero2, iter_dzDir_zero2]
          simp
        | zero =>
          simp only [Function.iterate_zero, id_eq, ↓reduceIte]
          cases α 0 with
          | zero => simp
          | succ r =>
            rw [Function.iterate_succ_apply, hd0]
            cases r with
            | zero => simp
            | succ r' =>
              rw [Function.iterate_succ_apply, hd0_const, iter_dzDir_zero2]
              simp
  rw [hform]
  refine ⟨fun w hw => ?_, ?_⟩
  · split_ifs with h1 h2 h3
    · exact (hw 0).le
    · simp
    · simp
    · simp
  · by_cases hb1 : β 1 = 0 <;> by_cases hb0 : β 0 = 0 <;>
      by_cases ha1 : α 1 = 0 <;> by_cases ha0 : α 0 = 1
    · simp [hb1, hb0, ha1, ha0]
    · by_cases ha00 : α 0 = 0 <;> simp [hb1, hb0, ha1, ha0, ha00]
    all_goals simp [hb1, hb0, ha1, ha0]

private theorem wirt_siegelR_bound_on_unitPolydisc (α β : Fin 2 → ℕ) {w : Cn 2}
    (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx W7a1.siegelR) w‖ ≤ 3 := by
  have hz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => z 0) (unitPolydisc 2) :=
    (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn
  have hcz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => conj (z 0)) (unitPolydisc 2) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hz0_sm
  have hsum_sm : ContDiffOn ℝ ∞ ((fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0)))
      (unitPolydisc 2) := hz0_sm.add hcz0_sm
  have hcm_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 1) (unitPolydisc 2) :=
    (contDiff_cm1_local 1 1 1).contDiffOn
  have heq : cplx W7a1.siegelR =
      ((fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0))) + W7a1.cm1 1 1 1 :=
    funext W7a1.cplx_siegelR
  rw [heq,
    wirt_add_on α β hsum_sm hcm_sm isOpen_unitPolydisc (by simp) hw,
    wirt_add_on α β hz0_sm hcz0_sm isOpen_unitPolydisc (by simp) hw]
  have h1 : ‖wirt α β (fun z : Cn 2 => z 0) w‖ ≤ 1 := (wirt_coord0_props α β).1 w hw
  have h2 : ‖wirt α β (fun z : Cn 2 => conj (z 0)) w‖ ≤ 1 := by
    rw [wirt_conj_on α β hz0_sm isOpen_unitPolydisc (by simp) hw, RCLike.norm_conj]
    exact (wirt_coord0_props β α).1 w hw
  have h3 : ‖wirt α β (W7a1.cm1 1 1 1) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 1 1).1 w hw
  have hab1 := norm_add_le
    (wirt α β (fun z : Cn 2 => z 0) w + wirt α β (fun z : Cn 2 => conj (z 0)) w)
    (wirt α β (W7a1.cm1 1 1 1) w)
  have hab2 := norm_add_le
    (wirt α β (fun z : Cn 2 => z 0) w)
    (wirt α β (fun z : Cn 2 => conj (z 0)) w)
  linarith

/-- Non-vacuous witness of `RescaledClass` at `(n, T, v, p) = (2, 4, 1, 0)` with
`Λ_ext = [1, 2]`, `K_m = 3`, and `ε = 1 / 2`. -/
noncomputable def siegelRescaledSys :
    RescaledClass (n := 2) 4 1 0 [1, 2] (fun _ => 3) (1 / 2) where
  rSys := fun _ => W7a1.siegelR
  L := fun _ => 0
  hpv := le_rfl
  hvn := by decide
  hΛ_len := rfl
  hΛ_mem := pair_one_two_mem_GammaPrime
  hΛ_two := fun _ _ h1 hp => by omega
  hK_mono := monotone_const
  hK0 := by norm_num
  hε := ⟨by norm_num, by norm_num⟩
  smooth_s1 := W7a1.contDiff_siegelR.contDiffOn
  smooth_si := fun _ hi1 hiv => by omega
  smooth_L := fun _ hj1 hjv => by omega
  s1_bound_s := fun i hi α β w hw => by
    rcases hi with hi0 | ⟨hi1, hiv⟩
    · have hieq : i = 0 := Fin.ext hi0
      subst hieq
      exact wirt_siegelR_bound_on_unitPolydisc α β hw
    · omega
  s1_bound_b := fun _ _ hj1 hjv => by omega
  s2_zero := by simp [W7a1.siegelR]
  R₁ := W7a1.siegelSysRank0.R₁
  s2_smooth := W7a1.siegelSysRank0.cl_v_smooth
  s2_R1_zero := W7a1.siegelSysRank0.cl_v_zero
  s2_R1_dzero := W7a1.siegelSysRank0.cl_v_dzero
  s2_eq := fun w _ => by simp [W7a1.siegelR, W7a1.siegelSysRank0]
  s2_va := fun α _ _ _ => by
    have hcplx_eq : cplx W7a1.siegelSysRank0.R₁ = W7a1.cm1 1 1 1 := by
      funext z
      simp [W7a1.siegelSysRank0, cplx, W7a1.cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcplx_eq]
    exact (W7a1.wirt_cm1_props α 0 1 1 1).2 (Or.inr (Or.inr (Or.inr (by simp))))
  s2_vb := fun _ hj1 hjp => by omega
  s2_vc := fun _ _ hj1 hjp => by omega
  s2_vd := fun α β w hw =>
    (W7a1.siegelSysRank0.cl_v_d α β w hw).trans (by norm_num)
  Rk := fun _ _ => 0
  s3_smooth := fun _ hi1 hiv => by omega
  s3_eq := fun _ hi1 hiv => by omega
  s3_via := fun _ hi1 hiv => by omega
  s3_vib := fun _ hi1 hiv => by omega
  s3_vic := fun _ hi1 hiv => by omega
  s4_levi := fun _ hk1 hkp => by omega
  s4_det := by simp; norm_num
  s5_tang := fun _ _ hi1 hiv => by omega
  s5_orth := fun _ _ hj1 hjp => by omega
  w := fun _ => []
  useIm := fun _ => false
  s6_len := fun _ hk1 hkv => by omega
  s6_alpha := fun _ hk1 hkv => by omega
  s6_beta := fun _ hk1 hkv => by omega
  s6_gamma := fun _ hk1 hkv => by omega
  s6_amp := fun _ hk1 hkv => by omega
  s6_xii := fun _ hk1 hkv => by omega
  s7_piv := fun _ hk1 hkv => by omega
  s8_s := fun i hi α β => by
    have hieq : i = 0 := by
      rcases hi with hi0 | ⟨hi1, hiv⟩
      · exact Fin.ext hi0
      · omega
    subst hieq
    change ‖wirt α β (cplx W7a1.siegelR) 0‖ ≤
      3 * Real.rpow (1 / 2) (listRecip 2 [1, 2] 0 - listWt [1, 2] (α + β))
    have hz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => z 0) (unitPolydisc 2) :=
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn
    have hcz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => conj (z 0)) (unitPolydisc 2) :=
      Complex.conjCLE.contDiff.comp_contDiffOn hz0_sm
    have hsum_sm : ContDiffOn ℝ ∞ ((fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0)))
        (unitPolydisc 2) := hz0_sm.add hcz0_sm
    have hcm_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 1) (unitPolydisc 2) :=
      (contDiff_cm1_local 1 1 1).contDiffOn
    have heq : cplx W7a1.siegelR =
        ((fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0))) + W7a1.cm1 1 1 1 :=
      funext W7a1.cplx_siegelR
    by_cases hwt : listWt [1, 2] (α + β) = 1
    · have hrec0 : listRecip 2 [1, 2] 0 = 1 := by simp [listRecip]
      rw [hrec0, hwt, sub_self, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
      exact wirt_siegelR_bound_on_unitPolydisc α β zero_mem_unitPolydisc
    · have hw_eq : listWt [1, 2] (α + β) =
          ((α 0 + β 0 : ℕ) : ℝ) + ((α 1 + β 1 : ℕ) : ℝ) / 2 := by
        simp [listWt, Fin.sum_univ_two, listRecip]
        ring
      have hnot_z0 : ¬ (α 0 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ β 1 = 0) := by
        rintro ⟨ha0, ha1, hb0, hb1⟩
        apply hwt
        rw [hw_eq, ha0, ha1, hb0, hb1]
        norm_num
      have hnot_cz0 : ¬ (β 0 = 1 ∧ β 1 = 0 ∧ α 0 = 0 ∧ α 1 = 0) := by
        rintro ⟨hb0, hb1, ha0, ha1⟩
        apply hwt
        rw [hw_eq, ha0, ha1, hb0, hb1]
        norm_num
      have hnot_cm : α 0 ≠ 0 ∨ β 0 ≠ 0 ∨ α 1 ≠ 1 ∨ β 1 ≠ 1 := by
        by_cases hall : α 0 = 0 ∧ β 0 = 0 ∧ α 1 = 1 ∧ β 1 = 1
        · exfalso
          apply hwt
          rw [hw_eq, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
          norm_num
        · by_cases ha0 : α 0 = 0
          · by_cases hb0 : β 0 = 0
            · by_cases ha1 : α 1 = 1
              · exact Or.inr (Or.inr (Or.inr fun hb1 => hall ⟨ha0, hb0, ha1, hb1⟩))
              · exact Or.inr (Or.inr (Or.inl ha1))
            · exact Or.inr (Or.inl hb0)
          · exact Or.inl ha0
      have hv0 : wirt α β (cplx W7a1.siegelR) 0 = 0 := by
        rw [heq,
          wirt_add_on α β hsum_sm hcm_sm isOpen_unitPolydisc (by simp) zero_mem_unitPolydisc,
          wirt_add_on α β hz0_sm hcz0_sm isOpen_unitPolydisc (by simp) zero_mem_unitPolydisc,
          wirt_conj_on α β hz0_sm isOpen_unitPolydisc (by simp) zero_mem_unitPolydisc,
          (wirt_coord0_props α β).2, (wirt_coord0_props β α).2,
          (W7a1.wirt_cm1_props α β 1 1 1).2 hnot_cm]
        simp [hnot_z0, hnot_cz0]
      rw [hv0, norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  s8_b := fun _ _ hj1 hjv => by omega
  alphaBar := unitMidx 1
  betaBar := unitMidx 1
  s9_wt := by
    simp [listWt, Fin.sum_univ_two, listRecip, unitMidx]
    norm_num
  s9_tail_pos := by
    simp [tailAbs, Fin.sum_univ_two, unitMidx]
  s9_amp := by
    have hval : wirt (unitMidx 1) (unitMidx 1) (cplx W7a1.siegelR) 0 = 1 := by
      rw [wirt_single_bar_eq, wirt_unitMidx_left, W7a1.dz_dzbar_siegelR]
      simp
    change (3 : ℝ)⁻¹ ≤ ‖wirt (unitMidx 1) (unitMidx 1) (cplx W7a1.siegelR) 0‖
    rw [hval, norm_one]
    norm_num
  s10_psc := W7a1.leviPscOn_siegel.mono (Set.subset_univ _)

noncomputable def siegelRescaledSysPromoted :
    RescaledClass (n := 2) 4 1 0 [1, 2] (fun m => 4 + (m : ℝ)) (1 / 2) :=
  siegelRescaledSys.mono_K
    (fun m₁ m₂ hm => by
      have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
      linarith)
    (fun m => by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)

theorem siegelRescaledSys_props :
    siegelRescaledSys.lamNext = 2 ∧
    siegelRescaledSys.lamPrev = 1 ∧
    siegelRescaledSys.c84Weight.InGammaNV 2 :=
  ⟨rfl, rfl, siegelRescaledSys.c84Weight_inGammaNV⟩

end Catlin.Sanity.W7ba

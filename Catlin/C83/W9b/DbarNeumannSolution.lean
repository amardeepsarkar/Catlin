import Catlin.C83.W9a.Setting
import Catlin.Cited.W9Hilbert
import Catlin.Cited.W9Elliptic
import Catlin.Standard.DbarTheory.W9Friedrichs

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate InnerProductSpace Topology MeasureTheory

namespace Catlin.C83.W9

/-! ## Private helpers: Measure equivalence, `L²` Hilbert space `L2G`, and weak operators -/

section Helpers

private lemma dVg_restrict_ac_volume {n : ℕ} (S : Setting n) :
    S.dVg.restrict S.Ω ≪ MeasureTheory.volume.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.metricMeasure_restrict_ac_volume S.isOpen_Ω S.kappa

private lemma volume_restrict_ac_dVg {n : ℕ} (S : Setting n) :
    MeasureTheory.volume.restrict S.Ω ≪ S.dVg.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.volume_restrict_ac_metricMeasure S.isOpen_Ω
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))

private lemma exists_fiberNormSq_bounds {n : ℕ} (S : Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
        c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂ * ‖f‖ ^ 2 := by
  simpa [Setting.fiberNormSq] using
    Catlin.Standard.DbarTheory.W9Friedrichs.exists_fiberMetricNormSq_kappa_equiv
      S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd S.smooth_G S.posDef_G
      (κ := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => zero_lt_one) p q

private lemma memL2Form_iff_memLp {n p q : ℕ} (S : Setting n) {u : PQForm n p q} :
    MemL2Form S u ↔ MeasureTheory.MemLp u 2 (S.dVg.restrict S.Ω) := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ := exists_fiberNormSq_bounds S p q
  constructor
  · rintro ⟨hu_m, hu_int⟩
    rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hu_m]
    refine (hu_int.const_mul c₁⁻¹).mono' (hu_m.norm.pow 2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have h1 := (hbd z (subset_closure hz) (u z)).1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖u z‖ ^ 2 = c₁⁻¹ * (c₁ * ‖u z‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * S.fiberNormSq z (u z) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)
  · intro hu_lp
    have hu_m_dVg : MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω) :=
      hu_lp.aestronglyMeasurable
    have hu_m_vol : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) :=
      hu_m_dVg.mono_ac (volume_restrict_ac_dVg S)
    have hsq_dVg : MeasureTheory.IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω S.dVg :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm hu_m_dVg).mp hu_lp
    have hκ_int : MeasureTheory.IntegrableOn (fun z => S.kappa z * ‖u z‖ ^ 2)
        S.Ω MeasureTheory.volume := by
      have hi := (Catlin.Standard.DbarTheory.W9Friedrichs.integrableOn_metricMeasure_iff
        S.isOpen_Ω S.continuousOn_kappa_closure
        (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))
        (f := fun z => ‖u z‖ ^ 2)).mp hsq_dVg
      refine hi.congr_fun (fun z _ => by simp [smul_eq_mul]) S.isOpen_Ω.measurableSet
    -- Obtain uniform positive lower bound for `S.kappa` on `closure S.Ω`
    have hκ_pos_cl : ∀ z ∈ closure S.Ω, 0 < S.kappa z := fun _ hz =>
      S.kappa_pos (S.closure_sub_Nhd hz)
    have hκ_lb : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ z ∈ closure S.Ω, κ₀ ≤ S.kappa z := by
      by_cases hne : (closure S.Ω).Nonempty
      · obtain ⟨z₀, hz₀, hmin⟩ := S.isCompact_closure.exists_isMinOn hne
          S.continuousOn_kappa_closure
        exact ⟨S.kappa z₀, hκ_pos_cl z₀ hz₀, fun z hz => hmin hz⟩
      · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
    obtain ⟨κ₀, hκ₀, hκ_ge⟩ := hκ_lb
    have hsq_vol : MeasureTheory.IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω MeasureTheory.volume := by
      refine (hκ_int.const_mul κ₀⁻¹).mono' (hu_m_vol.norm.pow 2) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hkz := hκ_ge z (subset_closure hz)
      calc ‖u z‖ ^ 2 = κ₀⁻¹ * (κ₀ * ‖u z‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hκ₀.ne', one_mul]
        _ ≤ κ₀⁻¹ * (S.kappa z * ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkz (sq_nonneg _))
              (inv_nonneg.mpr hκ₀.le)
    exact (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mpr
      ⟨hu_m_vol, hsq_vol⟩

private lemma memL2Form_congr_ae {n p q : ℕ} {S : Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) (hu : MemL2Form S u) : MemL2Form S v := by
  rw [memL2Form_iff_memLp S] at hu ⊢
  exact hu.ae_eq huv

private lemma l2Inner_congr_ae {n p q : ℕ} {S : Setting n} {u₁ u₂ v₁ v₂ : PQForm n p q}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hv : v₁ =ᵐ[S.dVg.restrict S.Ω] v₂) :
    S.l2Inner u₁ v₁ = S.l2Inner u₂ v₂ := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hu, hv] with z hzu hzv
  rw [hzu, hzv]

private lemma l2NormSq_congr_ae {n p q : ℕ} {S : Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) : S.l2NormSq u = S.l2NormSq v := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [huv] with z hz
  rw [hz]

private lemma l2Norm_congr_ae {n p q : ℕ} {S : Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) : S.l2Norm u = S.l2Norm v :=
  congrArg Real.sqrt (l2NormSq_congr_ae huv)

private lemma l2Inner_self_re {n p q : ℕ} {S : Setting n} {u : PQForm n p q}
    (hu : MemL2Form S u) : (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hu hu)).symm

private structure L2G {n : ℕ} (S : Setting n) (p q : ℕ) where
  toLp : MeasureTheory.Lp (FormFiber n p q) 2 (S.dVg.restrict S.Ω)

private noncomputable def L2G.rep {n p q : ℕ} {S : Setting n} (x : L2G S p q) : PQForm n p q :=
  (x.toLp : Cn n → FormFiber n p q)

private lemma L2G.memL2 {n p q : ℕ} {S : Setting n} (x : L2G S p q) : MemL2Form S x.rep :=
  (memL2Form_iff_memLp S).mpr (MeasureTheory.Lp.memLp x.toLp)

private noncomputable def L2G.ofForm {n p q : ℕ} {S : Setting n} (u : PQForm n p q)
    (hu : MemL2Form S u) : L2G S p q :=
  ⟨((memL2Form_iff_memLp S).mp hu).toLp u⟩

private lemma L2G.rep_ofForm {n p q : ℕ} {S : Setting n} {u : PQForm n p q}
    (hu : MemL2Form S u) : (L2G.ofForm u hu).rep =ᵐ[S.dVg.restrict S.Ω] u :=
  MeasureTheory.MemLp.coeFn_toLp ((memL2Form_iff_memLp S).mp hu)

private lemma L2G.eq_of_rep_ae {n p q : ℕ} {S : Setting n} {x y : L2G S p q}
    (h : x.rep =ᵐ[S.dVg.restrict S.Ω] y.rep) : x = y := by
  cases x
  cases y
  congr 1
  exact MeasureTheory.Lp.ext h

private noncomputable instance instAddCommGroupL2G {n p q : ℕ} (S : Setting n) :
    AddCommGroup (L2G S p q) where
  add x y := ⟨x.toLp + y.toLp⟩
  add_assoc x y z := congrArg L2G.mk (add_assoc x.toLp y.toLp z.toLp)
  zero := ⟨0⟩
  zero_add x := congrArg L2G.mk (zero_add x.toLp)
  add_zero x := congrArg L2G.mk (add_zero x.toLp)
  nsmul k x := ⟨k • x.toLp⟩
  nsmul_zero x := congrArg L2G.mk (zero_smul ℕ x.toLp)
  nsmul_succ k x := congrArg L2G.mk (succ_nsmul x.toLp k)
  neg x := ⟨-x.toLp⟩
  zsmul k x := ⟨k • x.toLp⟩
  zsmul_zero' x := congrArg L2G.mk (zero_smul ℤ x.toLp)
  zsmul_succ' k x := congrArg L2G.mk (SubNegMonoid.zsmul_succ' k x.toLp)
  zsmul_neg' k x := congrArg L2G.mk (SubNegMonoid.zsmul_neg' k x.toLp)
  neg_add_cancel x := congrArg L2G.mk (neg_add_cancel x.toLp)
  add_comm x y := congrArg L2G.mk (add_comm x.toLp y.toLp)

private noncomputable instance instModuleL2G {n p q : ℕ} (S : Setting n) :
    Module ℂ (L2G S p q) where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := congrArg L2G.mk (one_smul ℂ x.toLp)
  mul_smul c d x := congrArg L2G.mk (mul_smul c d x.toLp)
  smul_zero c := congrArg L2G.mk (smul_zero c)
  smul_add c x y := congrArg L2G.mk (smul_add c x.toLp y.toLp)
  add_smul c d x := congrArg L2G.mk (add_smul c d x.toLp)
  zero_smul x := congrArg L2G.mk (zero_smul ℂ x.toLp)

private lemma L2G.toLp_zero {n p q : ℕ} {S : Setting n} :
    (0 : L2G S p q).toLp = 0 := rfl

private lemma L2G.toLp_add {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    (x + y).toLp = x.toLp + y.toLp := rfl

private lemma L2G.toLp_neg {n p q : ℕ} {S : Setting n} (x : L2G S p q) :
    (-x).toLp = -x.toLp := rfl

private lemma L2G.toLp_sub {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    (x - y).toLp = x.toLp - y.toLp := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

private lemma L2G.toLp_smul {n p q : ℕ} {S : Setting n} (c : ℂ) (x : L2G S p q) :
    (c • x).toLp = c • x.toLp := rfl

private lemma L2G.rep_zero {n p q : ℕ} {S : Setting n} :
    (0 : L2G S p q).rep =ᵐ[S.dVg.restrict S.Ω] 0 :=
  MeasureTheory.Lp.coeFn_zero _ 2 _

private lemma L2G.rep_add {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    (x + y).rep =ᵐ[S.dVg.restrict S.Ω] x.rep + y.rep :=
  MeasureTheory.Lp.coeFn_add x.toLp y.toLp

private lemma L2G.rep_neg {n p q : ℕ} {S : Setting n} (x : L2G S p q) :
    (-x).rep =ᵐ[S.dVg.restrict S.Ω] -x.rep :=
  MeasureTheory.Lp.coeFn_neg x.toLp

private lemma L2G.rep_sub {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    (x - y).rep =ᵐ[S.dVg.restrict S.Ω] x.rep - y.rep := by
  rw [L2G.rep, L2G.toLp_sub]
  exact MeasureTheory.Lp.coeFn_sub x.toLp y.toLp

private lemma L2G.rep_smul {n p q : ℕ} {S : Setting n} (c : ℂ) (x : L2G S p q) :
    (c • x).rep =ᵐ[S.dVg.restrict S.Ω] c • x.rep :=
  MeasureTheory.Lp.coeFn_smul c x.toLp

private noncomputable def l2gB {n p q : ℕ} {S : Setting n} (x y : L2G S p q) : ℂ :=
  S.l2Inner x.rep y.rep

private lemma l2gB_def {n p q : ℕ} {S : Setting n} (x : L2G S p q) (h : l2gB x x = 0) :
    x = 0 := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ := exists_fiberNormSq_bounds S p q
  have hsq0 : S.l2NormSq x.rep = 0 := by
    rw [← l2Inner_self_re x.memL2]
    change (l2gB x x).re = 0
    rw [h, Complex.zero_re]
  have hnn : 0 ≤ᵐ[S.dVg.restrict S.Ω] fun z => S.fiberNormSq z (x.rep z) := by
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (x.rep z)
  have hae0 : (fun z => S.fiberNormSq z (x.rep z)) =ᵐ[S.dVg.restrict S.Ω] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn x.memL2.2).mp hsq0
  have hrep0 : x.rep =ᵐ[S.dVg.restrict S.Ω] 0 := by
    filter_upwards [hae0, MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz hzΩ
    have h1 := (hbd z (subset_closure hzΩ) (x.rep z)).1
    have hz' : S.fiberNormSq z (x.rep z) = 0 := hz
    rw [hz'] at h1
    have hnorm0 : ‖x.rep z‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm_eq : ‖x.rep z‖ = 0 := by
      have : ‖x.rep z‖ ^ 2 = 0 := le_antisymm hnorm0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    exact norm_eq_zero.mp hnorm_eq
  exact L2G.eq_of_rep_ae (hrep0.trans L2G.rep_zero.symm)

@[instance_reducible]
private noncomputable def l2gCore {n p q : ℕ} (S : Setting n) :
    InnerProductSpace.Core ℂ (L2G S p q) :=
  Catlin.Standard.Calculus.W9Hilbert.firstSlotCore (V := L2G S p q) l2gB
    (fun x y z => by
      unfold l2gB
      rw [l2Inner_congr_ae (L2G.rep_add x y) Filter.EventuallyEq.rfl]
      exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left x.memL2 y.memL2 z.memL2)
    (fun c x y => by
      unfold l2gB
      rw [l2Inner_congr_ae (L2G.rep_smul c x) Filter.EventuallyEq.rfl]
      exact S.l2Inner_smul_left c x.rep y.rep)
    (fun x y => S.l2Inner_symm x.rep y.rep)
    (fun x => by
      unfold l2gB
      rw [l2Inner_self_re x.memL2]
      exact S.l2NormSq_nonneg x.rep)
    l2gB_def

private noncomputable instance instNormedAddCommGroupL2G {n p q : ℕ} (S : Setting n) :
    NormedAddCommGroup (L2G S p q) :=
  letI : InnerProductSpace.Core ℂ (L2G S p q) := l2gCore S
  letI : Norm (L2G S p q) := InnerProductSpace.Core.toNorm
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (E := L2G S p q) (l2gCore S).toNormedSpaceCore

private noncomputable instance instInnerProductSpaceL2G {n p q : ℕ} (S : Setting n) :
    InnerProductSpace ℂ (L2G S p q) :=
  letI : InnerProductSpace.Core ℂ (L2G S p q) := l2gCore S
  letI : Norm (L2G S p q) := InnerProductSpace.Core.toNorm
  let nscore := (l2gCore S).toNormedSpaceCore
  { toModule := inferInstance
    norm_smul_le := fun r x => (nscore.norm_smul r x).le
    inner := (l2gCore S).inner
    norm_sq_eq_re_inner := fun x => by
      change (√(l2gB x x).re) ^ 2 = (l2gB x x).re
      exact Real.sq_sqrt ((l2gCore S).re_inner_nonneg x)
    conj_inner_symm := (l2gCore S).conj_inner_symm
    add_left := (l2gCore S).add_left
    smul_left := (l2gCore S).smul_left }

private lemma L2G.inner_eq {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    ⟪x, y⟫_ℂ = S.l2Inner y.rep x.rep := rfl

private lemma L2G.firstSlotInner_eq {n p q : ℕ} {S : Setting n} (x y : L2G S p q) :
    Catlin.Standard.Calculus.W9Hilbert.firstSlotInner x y = S.l2Inner x.rep y.rep := rfl

private lemma L2G.norm_eq {n p q : ℕ} {S : Setting n} (x : L2G S p q) :
    ‖x‖ = S.l2Norm x.rep := by
  change √(S.l2Inner x.rep x.rep).re = Real.sqrt (S.l2NormSq x.rep)
  rw [l2Inner_self_re x.memL2]

private lemma L2G.norm_lp_sq {n p q : ℕ} {S : Setting n} (x : L2G S p q) :
    ‖x.toLp‖ ^ 2 = ∫ z in S.Ω, ‖x.rep z‖ ^ 2 ∂S.dVg := by
  have h1 : (‖x.toLp‖ ^ 2 : ℝ) = (⟪x.toLp, x.toLp⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, MeasureTheory.L2.inner_def]
  have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) x.toLp x.toLp
  have hre : (∫ a in S.Ω, ⟪(x.toLp : Cn n → FormFiber n p q) a,
      (x.toLp : Cn n → FormFiber n p q) a⟫_ℂ ∂S.dVg).re =
      ∫ a in S.Ω, (⟪(x.toLp : Cn n → FormFiber n p q) a,
        (x.toLp : Cn n → FormFiber n p q) a⟫_ℂ).re ∂S.dVg :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (⟪x.rep z, x.rep z⟫_ℂ).re = ‖x.rep z‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma L2G.norm_equiv_lp {n p q : ℕ} (S : Setting n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : L2G S p q,
      c₁ * ‖x.toLp‖ ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ c₂ * ‖x.toLp‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_fiberNormSq_bounds S p q
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun x => ?_⟩
  rw [L2G.norm_eq, L2G.norm_lp_sq, Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg x.rep)]
  have hsq_int : MeasureTheory.Integrable (fun z => ‖x.rep z‖ ^ 2) (S.dVg.restrict S.Ω) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (MeasureTheory.Lp.aestronglyMeasurable x.toLp)).mp (MeasureTheory.Lp.memLp x.toLp)
  have hfib_int : MeasureTheory.Integrable (fun z => S.fiberNormSq z (x.rep z))
      (S.dVg.restrict S.Ω) := x.memL2.2
  change c₁ * (∫ z, ‖x.rep z‖ ^ 2 ∂(S.dVg.restrict S.Ω)) ≤
      ∫ z, S.fiberNormSq z (x.rep z) ∂(S.dVg.restrict S.Ω) ∧
    ∫ z, S.fiberNormSq z (x.rep z) ∂(S.dVg.restrict S.Ω) ≤
      c₂ * (∫ z, ‖x.rep z‖ ^ 2 ∂(S.dVg.restrict S.Ω))
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  constructor
  · refine MeasureTheory.integral_mono_ae (hsq_int.const_mul c₁) hfib_int ?_
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (x.rep z)).1
  · refine MeasureTheory.integral_mono_ae hfib_int (hsq_int.const_mul c₂) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (x.rep z)).2

private instance instCompleteSpaceL2G {n p q : ℕ} (S : Setting n) :
    CompleteSpace (L2G S p q) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := L2G.norm_equiv_lp (p := p) (q := q) S
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hsc₁ : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hsc₂ : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h_cauchy_lp : CauchySeq (fun m => (u m).toLp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt c₁ * ε) (mul_pos hsc₁ hε)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hdk := hN m hm k hk
    rw [dist_eq_norm] at hdk ⊢
    have hlow : Real.sqrt c₁ * ‖(u m).toLp - (u k).toLp‖ ≤ ‖u m - u k‖ := by
      rw [← L2G.toLp_sub, ← Real.sqrt_sq (norm_nonneg ((u m - u k).toLp)),
        ← Real.sqrt_mul hc₁.le, ← Real.sqrt_sq (norm_nonneg (u m - u k))]
      exact Real.sqrt_le_sqrt (hbd (u m - u k)).1
    have hlt : Real.sqrt c₁ * ‖(u m).toLp - (u k).toLp‖ < Real.sqrt c₁ * ε :=
      lt_of_le_of_lt hlow hdk
    exact lt_of_mul_lt_mul_left hlt hsc₁.le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h_cauchy_lp
  refine ⟨⟨y⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hy
  obtain ⟨N, hN⟩ := hy (ε / Real.sqrt c₂) (div_pos hε hsc₂)
  refine ⟨N, fun m hm => ?_⟩
  have hdm := hN m hm
  rw [dist_eq_norm] at hdm ⊢
  have hhi : ‖u m - ⟨y⟩‖ ≤ Real.sqrt c₂ * ‖(u m).toLp - y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (u m - ⟨y⟩)),
      ← Real.sqrt_sq (norm_nonneg ((u m).toLp - y)),
      ← Real.sqrt_mul hc₂.le]
    have hbd' := (hbd (u m - ⟨y⟩)).2
    rw [L2G.toLp_sub] at hbd'
    exact Real.sqrt_le_sqrt hbd'
  calc ‖u m - ⟨y⟩‖ ≤ Real.sqrt c₂ * ‖(u m).toLp - y‖ := hhi
    _ < Real.sqrt c₂ * (ε / Real.sqrt c₂) := mul_lt_mul_of_pos_left hdm hsc₂
    _ = ε := mul_div_cancel₀ ε hsc₂.ne'

/-! ### Smooth test-form constructions, `testFormFlat`, and formal-adjoint integration by parts -/

private lemma contDiff_of_coeff {n p q : ℕ} {k : WithTop ℕ∞} {φ : PQForm n p q}
    (h : ∀ I J, ContDiff ℝ k (PQForm.coeff φ I J)) : ContDiff ℝ k φ := by
  have hpi : ContDiff ℝ k (fun z (IJ : FormIdx n p q) => (φ z).ofLp IJ) :=
    contDiff_pi.mpr fun IJ => h IJ.1 IJ.2
  exact ((PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : FormIdx n p q => ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hpi

private noncomputable def singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J => if I = I₀ ∧ J = J₀ then f z else 0

private lemma coeff_singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    PQForm.coeff (singleForm I₀ J₀ f) I J z = if I = I₀ ∧ J = J₀ then f z else 0 := rfl

private lemma contDiff_singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (singleForm I₀ J₀ f) := by
  refine contDiff_of_coeff fun I J => ?_
  change ContDiff ℝ ∞ (fun z => if I = I₀ ∧ J = J₀ then f z else 0)
  split_ifs
  · exact hf
  · exact contDiff_const

private lemma tsupport_singleForm_subset {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) : tsupport (singleForm I₀ J₀ f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  apply subset_tsupport f
  intro hf0
  apply hz
  apply FormFiber.ext
  intro I J
  simp [singleForm, hf0]

private lemma orthoInner_singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) (u : FormFiber n p q) (z : Cn n) :
    C87.orthoInner u (singleForm I₀ J₀ f z) = FormFiber.coeff u I₀ J₀ * conj (f z) := by
  unfold C87.orthoInner
  rw [Finset.sum_eq_single I₀]
  · rw [Finset.sum_eq_single J₀]
    · simp [singleForm]
    · intro J _ hJ
      simp [singleForm, hJ]
    · intro hJ; exact False.elim (hJ (Finset.mem_univ J₀))
  · intro I _ hI
    refine Finset.sum_eq_zero fun J _ => ?_
    simp [singleForm, hI]
  · intro hI; exact False.elim (hI (Finset.mem_univ I₀))

private lemma orthoInner_smul_right_real {n p q : ℕ} (r : ℝ) (f h : FormFiber n p q) :
    C87.orthoInner f ((r : ℂ) • h) = (r : ℂ) * C87.orthoInner f h := by
  unfold C87.orthoInner
  simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private lemma setting_metricSharp_smul {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (h : FormFiber n p q) :
    metricSharp G (c • h) = c • metricSharp G h := by
  apply FormFiber.ext
  intro I J
  simp [metricSharp, C87.exteriorMap, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma contDiffOn_metricFlat {n p q : ℕ} (S : Setting n) {u : PQForm n p q}
    (hu : ContDiffOn ℝ ∞ u S.Nhd) :
    ContDiffOn ℝ ∞ (fun z => metricFlat (S.G z) (u z)) S.Nhd := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I K
  have hcoeff : PQForm.coeff (fun z => metricFlat (S.G z) (u z)) I K =
      fun z => ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q,
        PQForm.coeff u I' K' z *
          (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [PQForm.coeff_apply, metricFlat, C87.exteriorMap, FormFiber.ofLp_ofCoeff, FormFiber.coeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K' _ => ?_
  have huI'K' : ContDiffOn ℝ ∞ (PQForm.coeff u I' K') S.Nhd := (PQForm.contDiffOn_iff_coeff u S.Nhd).mp hu I' K'
  have hdet1 : ContDiffOn ℝ ∞ (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) S.Nhd := by
    have heq : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin p, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => S.smooth_G _ _)
  have hdet2 : ContDiffOn ℝ ∞ (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) S.Nhd := by
    have heq : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin q, S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => S.smooth_G _ _)
  exact huI'K'.mul (hdet1.mul hdet2)

private lemma contDiffOn_metricSharp {n p q : ℕ} (S : Setting n) {u : PQForm n p q}
    (hu : ContDiffOn ℝ ∞ u S.Nhd) :
    ContDiffOn ℝ ∞ (fun z => metricSharp (S.G z) (u z)) S.Nhd := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I K
  have hcoeff : PQForm.coeff (fun z => metricSharp (S.G z) (u z)) I K =
      fun z => ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q,
        PQForm.coeff u I' K' z *
          ((((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [PQForm.coeff_apply, metricSharp, C87.exteriorMap, FormFiber.ofLp_ofCoeff, FormFiber.coeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K' _ => ?_
  have huI'K' : ContDiffOn ℝ ∞ (PQForm.coeff u I' K') S.Nhd := (PQForm.contDiffOn_iff_coeff u S.Nhd).mp hu I' K'
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) S.Nhd := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin p, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
  have hdet2 : ContDiffOn ℝ ∞ (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) S.Nhd := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin q, (S.G z)⁻¹ (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
  exact huI'K'.mul (hdet1.mul hdet2)

open Classical in
private lemma contDiff_of_contDiffOn_Nhd_tsupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Setting n)
    {f : Cn n → F} {K : Set (Cn n)} (hK_closed : IsClosed K) (hK_sub : K ⊆ S.Ω)
    (hf_cd : ContDiffOn ℝ ∞ f S.Nhd) (hf_zero : ∀ z, z ∉ K → f z = 0) :
    ContDiff ℝ ∞ (fun z => if z ∈ S.Nhd then f z else 0) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_of_locally_contDiffOn fun z _ => ?_
  by_cases hz : z ∈ S.Nhd
  · refine ⟨S.Nhd, S.isOpen_Nhd, hz, (hf_cd.mono Set.inter_subset_right).congr fun w hw => ?_⟩
    simp [hw.2]
  · have hznK : z ∉ K := fun hm => hz (S.sub_Nhd (hK_sub hm))
    refine ⟨Kᶜ, hK_closed.isOpen_compl, hznK, (contDiffOn_const (c := (0 : F))).congr fun w hw => ?_⟩
    by_cases hwN : w ∈ S.Nhd
    · simp [hwN, hf_zero w hw.2]
    · simp [hwN]

open Classical in
private noncomputable def testFormFlat {n p q : ℕ} (S : Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ψ : Cn n → ℂ) : PQForm n p q :=
  let H₀ := singleForm I₀ J₀ (fun z => conj (ψ z))
  fun z => if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (H₀ z) else 0

open Classical in
private lemma testFormFlat_contDiff {n p q : ℕ} (S : Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) {ψ : Cn n → ℂ} (hψ : C87.IsTestFnOn S.Ω ψ) :
    ContDiff ℝ ∞ (testFormFlat S I₀ J₀ ψ) := by
  let H₀ := singleForm I₀ J₀ (fun z => conj (ψ z))
  have hH₀_cd : ContDiff ℝ ∞ H₀ :=
    contDiff_singleForm I₀ J₀ (Complex.conjCLE.contDiff.comp hψ.1)
  have hκ_c : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
  have hκ_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) S.Nhd :=
    hκ_c.inv fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos hz).ne'
  have hmf : ContDiffOn ℝ ∞ (fun z => metricFlat (S.G z) (H₀ z)) S.Nhd :=
    contDiffOn_metricFlat S hH₀_cd.contDiffOn
  refine contDiff_of_contDiffOn_Nhd_tsupport S (isClosed_tsupport ψ) hψ.2.2 (hκ_inv.smul hmf) ?_
  intro z hzn
  have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzn
  have hH₀0 : H₀ z = 0 := by
    apply FormFiber.ext
    intro I J
    simp [H₀, singleForm, hψ0]
  change ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (H₀ z) = 0
  rw [hH₀0, metricFlat_zero, smul_zero]

open Classical in
private lemma testFormFlat_tsupport_subset {n p q : ℕ} (S : Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ψ : Cn n → ℂ) :
    tsupport (testFormFlat S I₀ J₀ ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro z hz
  apply subset_tsupport ψ
  intro hψ0
  apply hz
  by_cases hzN : z ∈ S.Nhd
  · have hH₀0 : singleForm I₀ J₀ (fun w => conj (ψ w)) z = 0 := by
      apply FormFiber.ext; intro I J; simp [singleForm, hψ0]
    change (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) •
      metricFlat (S.G z) (singleForm I₀ J₀ (fun w => conj (ψ w)) z) else 0) = 0
    simp only [hzN, ↓reduceIte, hH₀0, metricFlat_zero, smul_zero]
  · change (if z ∈ S.Nhd then _ else 0) = 0
    simp only [hzN, ↓reduceIte]

private lemma testFormFlat_hasCompactSupport {n p q : ℕ} (S : Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) {ψ : Cn n → ℂ} (hψ : C87.IsTestFnOn S.Ω ψ) :
    HasCompactSupport (testFormFlat S I₀ J₀ ψ) :=
  HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact
    ((subset_tsupport _).trans (testFormFlat_tsupport_subset S I₀ J₀ ψ))

private lemma l2Inner_eq_setIntegral_orthoInner {n p q : ℕ} (S : Setting n)
    (u w : PQForm n p q) :
    S.l2Inner u w =
      ∫ z in S.Ω, C87.orthoInner (u z) ((S.kappa z : ℂ) • metricSharp (S.G z) (w z)) := by
  unfold Setting.l2Inner Setting.fiberInner
  rw [show S.dVg = Catlin.Standard.DbarTheory.W9Friedrichs.metricMeasure S.kappa from rfl,
    Catlin.Standard.DbarTheory.W9Friedrichs.setIntegral_metricMeasure_eq
      S.isOpen_Ω S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
    Complex.real_smul, ← orthoInner_smul_right_real]

open Classical in
private lemma l2Inner_testFormFlat {n p q : ℕ} (S : Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ψ : Cn n → ℂ) (f : PQForm n p q) :
    S.l2Inner f (testFormFlat S I₀ J₀ ψ) = ∫ z in S.Ω, PQForm.coeff f I₀ J₀ z * ψ z := by
  rw [l2Inner_eq_setIntegral_orthoInner]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  have hzN : z ∈ S.Nhd := S.sub_Nhd hz
  have hsh : (S.kappa z : ℂ) • metricSharp (S.G z) (testFormFlat S I₀ J₀ ψ z) =
      singleForm I₀ J₀ (fun w => conj (ψ w)) z := by
    change (S.kappa z : ℂ) • metricSharp (S.G z)
        (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) •
          metricFlat (S.G z) (singleForm I₀ J₀ (fun w => conj (ψ w)) z) else 0) = _
    simp only [hzN, ↓reduceIte]
    rw [setting_metricSharp_smul, metricSharp_metricFlat (S.isUnit_det_G hzN),
      smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]
  rw [hsh, orthoInner_singleForm, Complex.conj_conj]
  rfl

private lemma integrableOn_coeff_mul_testFn {n p q : ℕ} (S : Setting n)
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (K : MultiIdx n q)
    {η : Cn n → ℂ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η) :
    MeasureTheory.IntegrableOn (fun z => PQForm.coeff u I K z * η z) S.Ω MeasureTheory.volume := by
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu
  have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e I K
  have hη_lp : MeasureTheory.MemLp η 2 MeasureTheory.volume :=
    CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hη_cont hη_cs
  have hi : MeasureTheory.Integrable
      (fun z => S.Ω.indicator (PQForm.coeff u I K) z * η z) MeasureTheory.volume :=
    hu_lp.integrable_mul hη_lp
  rw [MeasureTheory.IntegrableOn]
  refine (hi.integrableOn).congr_fun ?_ S.isOpen_Ω.measurableSet
  intro z hz
  simp [hz]

private lemma isTestFnOn_conj {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) : C87.IsTestFnOn Ω (fun z => conj (f z)) := by
  refine ⟨Complex.conjCLE.contDiff.comp hf.1, hf.2.1.comp_left (map_zero _), ?_⟩
  refine (closure_mono ?_).trans hf.2.2
  intro z hz
  simpa using hz

private lemma isTestFnOn_dzbar {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) (k : Fin n) : C87.IsTestFnOn Ω (dzbar k f) := by
  have hfn : dzbar k f = CConvexGromov.dbarPartial k f :=
    funext fun z => dzbar_eq_dbarPartial k f z
  rw [hfn]
  exact ⟨CConvexGromov.contDiff_dbarPartial hf.1 (by simp) k,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.1,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.2⟩

private lemma isTestFnOn_dz {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) (k : Fin n) : C87.IsTestFnOn Ω (dz k f) := by
  have hfn : dz k f = CConvexGromov.dPartial k f :=
    funext fun z => dz_eq_dPartial k f z
  rw [hfn]
  exact ⟨CConvexGromov.contDiff_dPartial hf.1 (by simp) k,
    (CConvexGromov.IsTestFn.dPartial hf k).2.1,
    (CConvexGromov.IsTestFn.dPartial hf k).2.2⟩

private lemma isTestFnOn_prependBar {n p r : ℕ} {Ω : Set (Cn n)} {H₀ : PQForm n p (r + 1)}
    (hH₀_cd : ContDiff ℝ ∞ H₀) (hH₀_cs : HasCompactSupport H₀) (hH₀_ts : tsupport H₀ ⊆ Ω)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    C87.IsTestFnOn Ω (PQForm.prependBar (q := r + 1) H₀ I k K) := by
  by_cases hk : k ∈ K.1
  · have hz0 : PQForm.prependBar (q := r + 1) H₀ I k K = 0 := by
      funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    rw [hz0]
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp
  · have heq : PQForm.prependBar (q := r + 1) H₀ I k K =
        fun w => wedgeSign K.1 k * PQForm.coeff H₀ I (MultiIdx.insert k K hk) w := by
      funext w
      simp only [PQForm.prependBar_apply, FormFiber.prependBar, prependCoeff_succ,
        formCoeffExt_of_notMem _ hk]
      rfl
    rw [heq]
    have hcd := Catlin.Standard.DbarTheory.W9Elliptic.contDiff_coeff hH₀_cd I (MultiIdx.insert k K hk)
    have hcs := Catlin.Standard.DbarTheory.W9Elliptic.hasCompactSupport_coeff hH₀_cs I (MultiIdx.insert k K hk)
    have hts := (Catlin.Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset
      (φ := H₀) I (MultiIdx.insert k K hk)).trans hH₀_ts
    refine ⟨contDiff_const.mul hcd, hcs.mul_left, ?_⟩
    refine (closure_mono ?_).trans hts
    intro z hz
    exact (mul_ne_zero_iff.mp hz).2

open Classical in
private lemma l2Inner_vartheta_eq_sum {n p r : ℕ} (S : Setting n)
    {u : PQForm n p r} (hu : MemL2Form S u)
    {ϕ : PQForm n p (r + 1)} (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ)
    (hϕ_ts : tsupport ϕ ⊆ S.Ω) :
    let H₀ : PQForm n p (r + 1) :=
      fun z => if z ∈ S.Nhd then (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) else 0
    ContDiff ℝ ∞ H₀ ∧ HasCompactSupport H₀ ∧ tsupport H₀ ⊆ S.Ω ∧
    (∀ z ∈ S.Ω, H₀ z = (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z)) ∧
    S.l2Inner u (S.vartheta (q := r + 1) ϕ) =
      ∑ I : MultiIdx n p, -(koszulSign p *
        ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z *
            dzbar k.1 (fun w => conj (PQForm.coeff H₀ I J w)) z) := by
  intro H₀
  have hH₀_eq_all : ∀ z : Cn n, H₀ z = (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) := by
    intro z
    by_cases hzN : z ∈ S.Nhd
    · change (if z ∈ S.Nhd then _ else 0) = _
      simp only [hzN, ↓reduceIte]
    · have hz_nts : z ∉ tsupport ϕ := fun hm => hzN (S.sub_Nhd (hϕ_ts hm))
      have hϕ0 : ϕ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
      change (if z ∈ S.Nhd then _ else 0) = _
      simp only [hzN, ↓reduceIte, hϕ0, metricSharp_zero, smul_zero]
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hκ : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
    have hms := contDiffOn_metricSharp S hϕ_cd.contDiffOn
    refine contDiff_of_contDiffOn_Nhd_tsupport S (isClosed_tsupport ϕ) hϕ_ts (hκ.smul hms) ?_
    intro z hzn
    have hϕ0 : ϕ z = 0 := image_eq_zero_of_notMem_tsupport hzn
    change (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) = 0
    rw [hϕ0, metricSharp_zero, smul_zero]
  have hH₀_ts : tsupport H₀ ⊆ tsupport ϕ := by
    refine closure_minimal ?_ (isClosed_tsupport ϕ)
    intro z hz
    apply subset_tsupport ϕ
    intro hϕ0
    apply hz
    rw [hH₀_eq_all z, hϕ0, metricSharp_zero, smul_zero]
  have hH₀_cs : HasCompactSupport H₀ :=
    HasCompactSupport.of_support_subset_isCompact hϕ_cs.isCompact
      ((subset_tsupport _).trans hH₀_ts)
  refine ⟨hH₀_cd, hH₀_cs, hH₀_ts.trans hϕ_ts, fun z _ => hH₀_eq_all z, ?_⟩
  have hvt_cd := Catlin.Standard.DbarTheory.W9Elliptic.contDiff_vartheta0 (q := r + 1) hH₀_cd
  have hvt_cs := Catlin.Standard.DbarTheory.W9Elliptic.hasCompactSupport_vartheta0 (q := r + 1) hH₀_cs
  have hLHS : S.l2Inner u (S.vartheta (q := r + 1) ϕ) =
      ∫ z in S.Ω, C87.orthoInner (u z)
        (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
    rw [l2Inner_eq_setIntegral_orthoInner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have hzN : z ∈ S.Nhd := S.sub_Nhd hz
    have htilde : (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (ϕ w)) = H₀ :=
      funext fun w => (hH₀_eq_all w).symm
    have hvt_z : S.vartheta (q := r + 1) ϕ z =
        ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z)
          (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) := by
      unfold Setting.vartheta
      rw [htilde]
      congr 2
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dzLim_eq_of_mem_open S.isOpen_Ω _ _ hz]
    rw [hvt_z, setting_metricSharp_smul,
      metricSharp_metricFlat (S.isUnit_det_G hzN), smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]
  rw [hLHS]
  have hi_IK : ∀ I : MultiIdx n p, ∀ K : MultiIdx n r,
      MeasureTheory.IntegrableOn (fun z => PQForm.coeff u I K z *
        conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z))
        S.Ω MeasureTheory.volume := fun I K => by
    have hcd_c : ContDiff ℝ ∞ (fun z =>
        conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z)) :=
      Complex.conjCLE.contDiff.comp
        (Catlin.Standard.DbarTheory.W9Elliptic.contDiff_coeff hvt_cd I K)
    have hcs_v : HasCompactSupport
        (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K) :=
      Catlin.Standard.DbarTheory.W9Elliptic.hasCompactSupport_coeff hvt_cs I K
    have hcs_c : HasCompactSupport (fun z =>
        conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z)) :=
      hcs_v.comp_left (map_zero (starRingEnd ℂ))
    exact integrableOn_coeff_mul_testFn S hu I K hcd_c.continuous hcs_c
  have hsum_IK : (∫ z in S.Ω, C87.orthoInner (u z)
        (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z)) =
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        ∫ z in S.Ω, PQForm.coeff u I K z *
          conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z) := by
    have hpt : (fun z => C87.orthoInner (u z)
          (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z)) =
        fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, PQForm.coeff u I K z *
          conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z) := by
      funext z; rfl
    rw [hpt, MeasureTheory.integral_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hi_IK I K]
    refine Finset.sum_congr rfl fun I _ =>
      MeasureTheory.integral_finsetSum _ fun K _ => hi_IK I K
  rw [hsum_IK]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hi_k : ∀ K : MultiIdx n r, ∀ k : Fin n,
      MeasureTheory.IntegrableOn (fun z => PQForm.coeff u I K z *
        conj (dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z)) S.Ω MeasureTheory.volume := by
    intro K k
    have hpre := isTestFnOn_prependBar hH₀_cd hH₀_cs (hH₀_ts.trans hϕ_ts) I k K
    have hdzc := isTestFnOn_conj (isTestFnOn_dz hpre k)
    exact integrableOn_coeff_mul_testFn S hu I K hdzc.1.continuous hdzc.2.1
  have hK_eq : (∑ K : MultiIdx n r,
        ∫ z in S.Ω, PQForm.coeff u I K z *
          conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z)) =
      -koszulSign p * ∑ K : MultiIdx n r, ∑ k : Fin n,
        ∫ z in S.Ω, PQForm.coeff u I K z *
          conj (dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hpt : (fun z => PQForm.coeff u I K z *
          conj (PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z)) =
        fun z => (-koszulSign p) * ∑ k : Fin n, PQForm.coeff u I K z *
          conj (dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z) := by
      funext z
      have hc : PQForm.coeff (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀) I K z =
          -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z := rfl
      have hconj_ks : conj (koszulSign p) = koszulSign p := by
        unfold koszulSign; simp
      rw [hc, map_mul, map_neg, hconj_ks, map_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hpt, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun k _ => hi_k K k]
  rw [hK_eq, neg_mul]
  congr 1
  congr 1
  rw [MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
    (fun k J hk => wedgeSign J.1 k *
      ∫ z in S.Ω, PQForm.coeff u I (MultiIdx.erase J k hk) z *
        dzbar k (fun w => conj (PQForm.coeff H₀ I J w)) z)]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ K.1
  · have hp0 : PQForm.prependBar (q := r + 1) H₀ I k K = 0 := by
      funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    simp [hk, hp0, dz, dzDir]
  · simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert]
    have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := by
      change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
      exact wedgeSign_insert_self K.1 k
    have hpre_k : PQForm.prependBar (q := r + 1) H₀ I k K =
        fun z => wedgeSign K.1 k * PQForm.coeff H₀ I (MultiIdx.insert k K hk) z := by
      funext z
      simp only [PQForm.prependBar_apply, FormFiber.prependBar, prependCoeff_succ,
        formCoeffExt_of_notMem _ hk]
      rfl
    have hdz_cm : dz k (fun z => wedgeSign K.1 k *
          PQForm.coeff H₀ I (MultiIdx.insert k K hk) z) =
        fun z => wedgeSign K.1 k * dz k (PQForm.coeff H₀ I (MultiIdx.insert k K hk)) z := by
      funext z
      have hd := (Catlin.Standard.DbarTheory.W9Elliptic.contDiff_coeff hH₀_cd I
        (MultiIdx.insert k K hk)).differentiable (by simp) z
      simp only [dz, dzDir, CConvexGromov.fderiv_const_mul_apply _ hd]
      ring
    have hconj_ws : conj (wedgeSign K.1 k) = wedgeSign K.1 k := by
      unfold wedgeSign; simp
    rw [hws, hpre_k, hdz_cm]
    have hint_eq : (∫ z in S.Ω, PQForm.coeff u I K z *
          conj (wedgeSign K.1 k * dz k (PQForm.coeff H₀ I (MultiIdx.insert k K hk)) z)) =
        wedgeSign K.1 k * ∫ z in S.Ω, PQForm.coeff u I K z *
          dzbar k (fun w => conj (PQForm.coeff H₀ I (MultiIdx.insert k K hk) w)) z := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      rw [map_mul, hconj_ws, conj_dz]
      ring
    rw [hint_eq]

open Classical in
private lemma isDbarStar_of_testFn {n p q : ℕ} (S : Setting n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {ϕ : PQForm n p q} (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ)
    (hϕ_ts : tsupport ϕ ⊆ S.Ω) :
    IsDbarStar S ϕ (S.vartheta ϕ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
  have hϕ_l2 : MemL2Form S ϕ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous hϕ_cd.continuous
  let H₀ : PQForm n p (r + 1) :=
    fun z => if z ∈ S.Nhd then (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) else 0
  have hH₀_eq_all : ∀ z : Cn n, H₀ z = (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) := by
    intro z
    by_cases hzN : z ∈ S.Nhd
    · change (if z ∈ S.Nhd then _ else 0) = _
      simp only [hzN, ↓reduceIte]
    · have hz_nts : z ∉ tsupport ϕ := fun hm => hzN (S.sub_Nhd (hϕ_ts hm))
      have hϕ0 : ϕ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
      change (if z ∈ S.Nhd then _ else 0) = _
      simp only [hzN, ↓reduceIte, hϕ0, metricSharp_zero, smul_zero]
  have hH₀_props := l2Inner_vartheta_eq_sum S (MemL2Form.zero S (p := p) (q := r)) hϕ_cd hϕ_cs hϕ_ts
  have hH₀_cd : ContDiff ℝ ∞ H₀ := hH₀_props.1
  have hH₀_cs : HasCompactSupport H₀ := hH₀_props.2.1
  have hH₀_ts : tsupport H₀ ⊆ S.Ω := hH₀_props.2.2.1
  have hvt_l2 : MemL2Form S (S.vartheta (q := r + 1) ϕ) := by
    have hvt0_cd := Catlin.Standard.DbarTheory.W9Elliptic.contDiff_vartheta0 (q := r + 1) hH₀_cd
    let w : PQForm n p r := fun z =>
      if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z)
        (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) else 0
    have hw_cd : ContDiff ℝ ∞ w := by
      have hκ_c : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
      have hκ_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) S.Nhd :=
        hκ_c.inv fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos hz).ne'
      have hmf := contDiffOn_metricFlat S hvt0_cd.contDiffOn
      refine contDiff_of_contDiffOn_Nhd_tsupport S (isClosed_tsupport H₀) hH₀_ts
        (hκ_inv.smul hmf) ?_
      intro z hzn
      have hvt0_z : Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z = 0 := by
        apply FormFiber.ext
        intro I K
        change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z = 0
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        have hpre_nts : z ∉ tsupport (PQForm.prependBar (q := r + 1) H₀ I k K) := by
          intro hm
          apply hzn
          by_cases hk : k ∈ K.1
          · have hz0 : PQForm.prependBar (q := r + 1) H₀ I k K = 0 := by
              funext x; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
            rw [hz0, tsupport_zero] at hm
            exact False.elim hm
          · have heq : PQForm.prependBar (q := r + 1) H₀ I k K =
                fun x => wedgeSign K.1 k * PQForm.coeff H₀ I (MultiIdx.insert k K hk) x := by
              funext x
              simp only [PQForm.prependBar_apply, FormFiber.prependBar, prependCoeff_succ,
                formCoeffExt_of_notMem _ hk]
              rfl
            rw [heq] at hm
            have hsub : tsupport (fun x => wedgeSign K.1 k *
                  PQForm.coeff H₀ I (MultiIdx.insert k K hk) x) ⊆
                tsupport (PQForm.coeff H₀ I (MultiIdx.insert k K hk)) :=
              closure_mono fun x hx => (mul_ne_zero_iff.mp hx).2
            exact Catlin.Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset _ _ (hsub hm)
        have hf0 : fderiv ℝ (PQForm.prependBar (q := r + 1) H₀ I k K) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hpre_nts (tsupport_fderiv_subset ℝ hm)
        simp [dz, dzDir, hf0]
      change ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z)
          (Catlin.Standard.DbarTheory.W9Elliptic.vartheta0Succ H₀ z) = 0
      rw [hvt0_z, metricFlat_zero, smul_zero]
    have hw_l2 : MemL2Form S w :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous hw_cd.continuous
    refine memL2Form_congr_ae ?_ hw_l2
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have htilde : (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (ϕ x)) = H₀ :=
      funext fun x => (hH₀_eq_all x).symm
    have hzN : z ∈ S.Nhd := S.sub_Nhd hz
    change (if z ∈ S.Nhd then _ else 0) = _
    simp only [hzN, ↓reduceIte]
    unfold Setting.vartheta
    rw [htilde]
    congr 2
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := r + 1) H₀ I k K) z =
      -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar (q := r + 1) H₀ I k K) z
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dzLim_eq_of_mem_open S.isOpen_Ω _ _ hz]
  refine ⟨hq_le, hϕ_l2, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨hvt_l2, fun v g hvg => ?_⟩
  have hsum := (l2Inner_vartheta_eq_sum S hvg.1 hϕ_cd hϕ_cs hϕ_ts).2.2.2.2
  have hweak_term : ∀ I : MultiIdx n p,
      -(koszulSign p * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z *
            dzbar k.1 (fun w => conj (PQForm.coeff H₀ I J w)) z) =
        ∑ J : MultiIdx n (r + 1), ∫ z in S.Ω,
          PQForm.coeff g I J z * conj (PQForm.coeff H₀ I J z) := by
    intro I
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hψ_test : C87.IsTestFnOn S.Ω (fun w => conj (PQForm.coeff H₀ I J w)) :=
      isTestFnOn_conj
        ⟨Catlin.Standard.DbarTheory.W9Elliptic.contDiff_coeff hH₀_cd I J,
         Catlin.Standard.DbarTheory.W9Elliptic.hasCompactSupport_coeff hH₀_cs I J,
         (Catlin.Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset I J).trans hH₀_ts⟩
    exact (hvg.2.2 I J _ hψ_test).symm
  have hvt_eq : S.l2Inner v (S.vartheta (q := r + 1) ϕ) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1), ∫ z in S.Ω,
        PQForm.coeff g I J z * conj (PQForm.coeff H₀ I J z) :=
    hsum.trans (Finset.sum_congr rfl fun I _ => hweak_term I)
  rw [hvt_eq]
  have hi_g : ∀ I : MultiIdx n p, ∀ J : MultiIdx n (r + 1),
      MeasureTheory.IntegrableOn
        (fun z => PQForm.coeff g I J z * conj (PQForm.coeff H₀ I J z))
        S.Ω MeasureTheory.volume := fun I J => by
    have hc := isTestFnOn_conj
      ⟨Catlin.Standard.DbarTheory.W9Elliptic.contDiff_coeff hH₀_cd I J,
       Catlin.Standard.DbarTheory.W9Elliptic.hasCompactSupport_coeff hH₀_cs I J,
       (Catlin.Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset I J).trans hH₀_ts⟩
    exact integrableOn_coeff_mul_testFn S hvg.2.1 I J hc.1.continuous hc.2.1
  have hsum_g : (∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
        ∫ z in S.Ω, PQForm.coeff g I J z * conj (PQForm.coeff H₀ I J z)) =
      ∫ z in S.Ω, C87.orthoInner (g z) (H₀ z) := by
    symm
    have hpt : (fun z => C87.orthoInner (g z) (H₀ z)) =
        fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
          PQForm.coeff g I J z * conj (PQForm.coeff H₀ I J z) := by
      funext z; rfl
    rw [hpt, MeasureTheory.integral_finsetSum _ fun I _ =>
      MeasureTheory.integrable_finsetSum Finset.univ fun J _ => hi_g I J]
    refine Finset.sum_congr rfl fun I _ =>
      MeasureTheory.integral_finsetSum _ fun J _ => hi_g I J
  rw [hsum_g]
  have hRHS : S.l2Inner g ϕ = ∫ z in S.Ω, C87.orthoInner (g z) (H₀ z) := by
    rw [l2Inner_eq_setIntegral_orthoInner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    rw [hH₀_eq_all z]
  exact hRHS

/-! ### Weak `∂̄` (`IsWeakDbar`, `IsWeakDbarPred`) and adjoint (`IsDbarStar`) algebraic/topological API -/

private lemma isWeakDbar_congr_ae {n p q : ℕ} {S : Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hg : g₁ =ᵐ[S.dVg.restrict S.Ω] g₂)
    (h : IsWeakDbar S u₁ g₁) : IsWeakDbar S u₂ g₂ := by
  have hu_v : u₁ =ᵐ[MeasureTheory.volume.restrict S.Ω] u₂ := (volume_restrict_ac_dVg S).ae_eq hu
  have hg_v : g₁ =ᵐ[MeasureTheory.volume.restrict S.Ω] g₂ := (volume_restrict_ac_dVg S).ae_eq hg
  refine ⟨memL2Form_congr_ae hu h.1, memL2Form_congr_ae hg h.2.1, fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z) =
      ∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z := by
    refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hg_v] with z hz hzΩ
    have hz' := hz hzΩ
    change FormFiber.coeff (g₂ z) I J * ψ z = FormFiber.coeff (g₁ z) I J * ψ z
    rw [hz']
  have hrhs : ∀ k : {i // i ∈ J.1},
      (∫ z in S.Ω, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z in S.Ω, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k
    refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hu_v] with z hz hzΩ
    have hz' := hz hzΩ
    change FormFiber.coeff (u₁ z) I _ * _ = FormFiber.coeff (u₂ z) I _ * _
    rw [hz']
  rw [hlhs, h.2.2 I J ψ hψ]
  congr 2
  exact Finset.sum_congr rfl fun k _ => congrArg (wedgeSign J.1 k.1 * ·) (hrhs k)

private lemma isWeakDbar_add {n p q : ℕ} {S : Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : IsWeakDbar S u₁ g₁) (h₂ : IsWeakDbar S u₂ g₂) :
    IsWeakDbar S (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add h₁.1 h₂.1,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add h₁.2.1 h₂.2.1,
    fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff (g₁ + g₂) I J z * ψ z) =
      (∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z) +
        (∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z) := by
    have hi1 := integrableOn_coeff_mul_testFn S h₁.2.1 I J hψ.1.continuous hψ.2.1
    have hi2 := integrableOn_coeff_mul_testFn S h₂.2.1 I J hψ.1.continuous hψ.2.1
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    simp only [PQForm.coeff_add, Pi.add_apply, add_mul]
  have hrhs : ∀ k : {i // i ∈ J.1},
      (∫ z in S.Ω, PQForm.coeff (u₁ + u₂) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        (∫ z in S.Ω, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) +
          (∫ z in S.Ω, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) := by
    intro k
    have hdz := isTestFnOn_dzbar hψ k.1
    have hi1 := integrableOn_coeff_mul_testFn S h₁.1 I (MultiIdx.erase J k.1 k.2)
      hdz.1.continuous hdz.2.1
    have hi2 := integrableOn_coeff_mul_testFn S h₂.1 I (MultiIdx.erase J k.1 k.2)
      hdz.1.continuous hdz.2.1
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    simp only [PQForm.coeff_add, Pi.add_apply, add_mul]
  rw [hlhs, h₁.2.2 I J ψ hψ, h₂.2.2 I J ψ hψ]
  simp only [hrhs, mul_add, Finset.sum_add_distrib]
  ring

private lemma isWeakDbar_smul {n p q : ℕ} {S : Setting n} (c : ℂ) {u : PQForm n p q}
    {g : PQForm n p (q + 1)} (h : IsWeakDbar S u g) :
    IsWeakDbar S (c • u) (c • g) := by
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c h.1,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c h.2.1,
    fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff (c • g) I J z * ψ z) =
      c * ∫ z in S.Ω, PQForm.coeff g I J z * ψ z := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (c * FormFiber.coeff (g z) I J) * ψ z = c * (FormFiber.coeff (g z) I J * ψ z)
    ring
  have hrhs : ∀ k : {i // i ∈ J.1},
      (∫ z in S.Ω, PQForm.coeff (c • u) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        c * ∫ z in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (c * FormFiber.coeff (u z) I _) * dzbar k.1 ψ z = c * (FormFiber.coeff (u z) I _ * dzbar k.1 ψ z)
    ring
  rw [hlhs, h.2.2 I J ψ hψ]
  simp only [hrhs, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma isWeakDbar_sub {n p q : ℕ} {S : Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : IsWeakDbar S u₁ g₁) (h₂ : IsWeakDbar S u₂ g₂) :
    IsWeakDbar S (u₁ - u₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ g₂]
  exact isWeakDbar_add h₁ (isWeakDbar_smul (-1) h₂)

private lemma ae_eq_zero_of_l2Inner_testFormFlat {n p q : ℕ} {S : Setting n}
    {f : PQForm n p q} (hf : MemL2Form S f)
    (horth : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (χ : Cn n → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ S.Ω →
        S.l2Inner f (testFormFlat S I J (fun z => (χ z : ℂ))) = 0) :
    f =ᵐ[S.dVg.restrict S.Ω] 0 := by
  have hf_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S f).mp hf
  have hf_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hf_e
  have hcoeff_ae : ∀ IJ : FormIdx n p q,
      PQForm.coeff f IJ.1 IJ.2 =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
    intro ⟨I, J⟩
    have hloc_ind : MeasureTheory.LocallyIntegrableOn
        (S.Ω.indicator (PQForm.coeff f I J)) S.Ω MeasureTheory.volume :=
      ((hf_lp I J).locallyIntegrable one_le_two).locallyIntegrableOn S.Ω
    have hind_ae : ∀ᵐ z ∂MeasureTheory.volume,
        z ∈ S.Ω → S.Ω.indicator (PQForm.coeff f I J) z = 0 := by
      refine S.isOpen_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_ind fun χ hχ hχc hχsub => ?_
      have h0 := horth I J χ hχ hχc hχsub
      rw [l2Inner_testFormFlat] at h0
      have hint_eq : (∫ z, χ z • S.Ω.indicator (PQForm.coeff f I J) z) =
          ∫ z in S.Ω, PQForm.coeff f I J z * (χ z : ℂ) := by
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ S.Ω
        · simp [hz, Complex.real_smul, mul_comm]
        · simp [hz]
      rw [hint_eq]
      exact h0
    dsimp only
    change ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω), PQForm.coeff f I J z = 0
    rw [MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
    filter_upwards [hind_ae] with z hz hzΩ
    have h1 := hz hzΩ
    simpa [hzΩ] using h1
  have hf_vol : f =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
    have hall := MeasureTheory.ae_all_iff.mpr hcoeff_ae
    filter_upwards [hall] with z hz
    apply FormFiber.ext
    intro I J
    exact hz (I, J)
  exact (dVg_restrict_ac_volume S).ae_eq hf_vol

private lemma isWeakDbar_unique {n p q : ℕ} {S : Setting n} {u : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)} (h₁ : IsWeakDbar S u g₁) (h₂ : IsWeakDbar S u g₂) :
    g₁ =ᵐ[S.dVg.restrict S.Ω] g₂ := by
  have hd_l2 : MemL2Form S (g₁ - g₂) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub h₁.2.1 h₂.2.1
  have hsub_0 : g₁ - g₂ =ᵐ[S.dVg.restrict S.Ω] 0 := by
    refine ae_eq_zero_of_l2Inner_testFormFlat hd_l2 fun I J χ hχ hχc hχsub => ?_
    rw [l2Inner_testFormFlat]
    have hψ : C87.IsTestFnOn S.Ω (fun z => (χ z : ℂ)) :=
      CConvexGromov.isTestFn_ofReal_comp hχ hχc hχsub
    have hi1 := integrableOn_coeff_mul_testFn S h₁.2.1 I J hψ.1.continuous hψ.2.1
    have hi2 := integrableOn_coeff_mul_testFn S h₂.2.1 I J hψ.1.continuous hψ.2.1
    have hsplit : (∫ z in S.Ω, PQForm.coeff (g₁ - g₂) I J z * (χ z : ℂ)) =
        (∫ z in S.Ω, PQForm.coeff g₁ I J z * (χ z : ℂ)) -
          (∫ z in S.Ω, PQForm.coeff g₂ I J z * (χ z : ℂ)) := by
      rw [← MeasureTheory.integral_sub hi1 hi2]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      simp only [PQForm.coeff_sub, Pi.sub_apply, sub_mul]
    rw [hsplit, h₁.2.2 I J _ hψ, h₂.2.2 I J _ hψ, sub_self]
  filter_upwards [hsub_0] with z hz
  exact sub_eq_zero.mp hz

private lemma isWeakDbar_tendsto {n p q : ℕ} {S : Setting n}
    {u_k : ℕ → PQForm n p q} {g_k : ℕ → PQForm n p (q + 1)}
    {u : PQForm n p q} {g : PQForm n p (q + 1)}
    (h_mem : ∀ m, IsWeakDbar S (u_k m) (g_k m))
    (hu : MemL2Form S u) (hg : MemL2Form S g)
    (hlim_u : Filter.Tendsto (fun m => S.l2Norm (u_k m - u)) Filter.atTop (𝓝 0))
    (hlim_g : Filter.Tendsto (fun m => S.l2Norm (g_k m - g)) Filter.atTop (𝓝 0)) :
    IsWeakDbar S u g := by
  have hlim_u_sq : Filter.Tendsto (fun m => S.l2NormSq (u_k m - u)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_u.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (u_k m - u))]
  have hlim_g_sq : Filter.Tendsto (fun m => S.l2NormSq (g_k m - g)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_g.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (g_k m - g))]
  refine ⟨hu, hg, fun I J ψ hψ => ?_⟩
  let ϕL := testFormFlat S I J ψ
  have hϕL_l2 : MemL2Form S ϕL :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
      (testFormFlat_contDiff S I J hψ).continuous
  have htL : Filter.Tendsto (fun m => ∫ z in S.Ω, PQForm.coeff (g_k m) I J z * ψ z)
      Filter.atTop (𝓝 (∫ z in S.Ω, PQForm.coeff g I J z * ψ z)) := by
    simp_rw [← l2Inner_testFormFlat S I J ψ]
    exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
      (fun m => (h_mem m).2.1) hg hϕL_l2 hlim_g_sq
  have htR : Filter.Tendsto
      (fun m => -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff (u_k m) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z))
      Filter.atTop
      (𝓝 (-(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z))) := by
    refine Filter.Tendsto.neg (Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_))
    refine Filter.Tendsto.const_mul _ ?_
    have hdz := isTestFnOn_dzbar hψ k.1
    let ϕk := testFormFlat S I (MultiIdx.erase J k.1 k.2) (dzbar k.1 ψ)
    have hϕk_l2 : MemL2Form S ϕk :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
        (testFormFlat_contDiff S I (MultiIdx.erase J k.1 k.2) hdz).continuous
    simp_rw [← l2Inner_testFormFlat S I (MultiIdx.erase J k.1 k.2) (dzbar k.1 ψ)]
    exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
      (fun m => (h_mem m).1) hu hϕk_l2 hlim_u_sq
  exact tendsto_nhds_unique htL (htR.congr fun m => ((h_mem m).2.2 I J ψ hψ).symm)

private lemma isWeakDbar_comp_zero {n p r : ℕ} {S : Setting n}
    {u : PQForm n p r} {g : PQForm n p (r + 1)} (h : IsWeakDbar S u g) :
    IsWeakDbar S g 0 := by
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp h.1
  have hg_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S g).mp h.2.1
  have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  have hg_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hg_e
  refine ⟨h.2.1, MemL2Form.zero S, fun I₀ K ψ hψ => ?_⟩
  have hks2 : koszulSign p ^ 2 = 1 := by
    unfold koszulSign; simp [sq, ← pow_add]
  let uL2 : CConvexGromov.L2Form n r :=
    WithLp.toLp 2 fun L => (hu_lp I₀ L).toLp (S.Ω.indicator (PQForm.coeff u I₀ L))
  let fL2 : CConvexGromov.L2Form n (r + 1) :=
    WithLp.toLp 2 fun J => MeasureTheory.MemLp.toLp
      (koszulSign p • S.Ω.indicator (PQForm.coeff g I₀ J))
      ((hg_lp I₀ J).const_smul (koszulSign p))
  have hcc : CConvexGromov.IsDbar S.Ω uL2 fL2 := by
    constructor
    · intro J
      have hae : ((fL2.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume]
          (koszulSign p • S.Ω.indicator (PQForm.coeff g I₀ J)) :=
        MeasureTheory.MemLp.coeFn_toLp ((hg_lp I₀ J).const_smul (koszulSign p))
      change ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ωᶜ), _ = 0
      rw [MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet.compl]
      filter_upwards [hae] with z hz hzc
      have hzΩ : z ∉ S.Ω := hzc
      simp [hz, hzΩ]
    · intro J φ hφ
      have hae_f : ((fL2.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume]
          (koszulSign p • S.Ω.indicator (PQForm.coeff g I₀ J)) :=
        MeasureTheory.MemLp.coeFn_toLp ((hg_lp I₀ J).const_smul (koszulSign p))
      have hlhs : (∫ z, ((fL2.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) z * φ z) =
          koszulSign p * ∫ z in S.Ω, PQForm.coeff g I₀ J z * φ z := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hae_f] with z hz
        rw [hz]
        by_cases hzΩ : z ∈ S.Ω
        · simp [hzΩ]; ring
        · simp [hzΩ]
      have hrhs : ∀ k : {i // i ∈ J.1},
          (∫ z, ((uL2.ofLp (CConvexGromov.MultiIdx.erase J k.1 k.2) : CConvexGromov.L2Fn n) :
              Cn n → ℂ) z * CConvexGromov.dbarPartial k.1 φ z) =
            ∫ z in S.Ω, PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 φ z := by
        intro k
        have hae_u : ((uL2.ofLp (CConvexGromov.MultiIdx.erase J k.1 k.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume]
            S.Ω.indicator (PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2)) :=
          MeasureTheory.MemLp.coeFn_toLp (hu_lp I₀ (MultiIdx.erase J k.1 k.2))
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hae_u] with z hz
        rw [hz]
        by_cases hzΩ : z ∈ S.Ω
        · simp [hzΩ, dzbar_eq_dbarPartial]
        · simp [hzΩ]
      rw [hlhs, h.2.2 I₀ J φ hφ, mul_neg, ← mul_assoc, ← sq, hks2, one_mul]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
      rw [hrhs k]
  have hzero := (hcc.comp_zero).2 K ψ hψ
  have hzero_L : (∫ z, (((0 : CConvexGromov.L2Form n (r + 1 + 1)).ofLp K :
      CConvexGromov.L2Fn n) : Cn n → ℂ) z * ψ z) = 0 :=
    CConvexGromov.integral_zero_l2Fn_mul ψ
  rw [hzero_L] at hzero
  have hrhs_eq : ∀ k : {i // i ∈ K.1},
      (∫ z, ((fL2.ofLp (CConvexGromov.MultiIdx.erase K k.1 k.2) : CConvexGromov.L2Fn n) :
          Cn n → ℂ) z * CConvexGromov.dbarPartial k.1 ψ z) =
        koszulSign p * ∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z := by
    intro k
    have hae_f : ((fL2.ofLp (CConvexGromov.MultiIdx.erase K k.1 k.2) :
        CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume]
        (koszulSign p • S.Ω.indicator (PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2))) :=
      MeasureTheory.MemLp.coeFn_toLp ((hg_lp I₀ (MultiIdx.erase K k.1 k.2)).const_smul (koszulSign p))
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae_f] with z hz
    rw [hz]
    by_cases hzΩ : z ∈ S.Ω
    · simp [hzΩ, dzbar_eq_dbarPartial]; ring
    · simp [hzΩ]
  have hL0 : (∫ z in S.Ω, PQForm.coeff (0 : PQForm n p (r + 1 + 1)) I₀ K z * ψ z) = 0 := by
    simp
  rw [hL0]
  symm
  rw [neg_eq_zero]
  have hsum_zero : (∑ k ∈ K.1.attach, wedgeSign K.1 k.1 *
      ∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z) = 0 := by
    have h0' := neg_eq_zero.mp hzero.symm
    have hmul : (∑ k ∈ K.1.attach, CConvexGromov.wedgeSign K.1 k.1 *
        (koszulSign p * ∫ z in S.Ω,
          PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z)) = 0 := by
      simpa [hrhs_eq] using h0'
    have hpull : koszulSign p * ∑ k ∈ K.1.attach, wedgeSign K.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z = 0 := by
      rw [Finset.mul_sum]
      calc (∑ k ∈ K.1.attach, koszulSign p * (wedgeSign K.1 k.1 *
              ∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z))
          = ∑ k ∈ K.1.attach, CConvexGromov.wedgeSign K.1 k.1 *
              (koszulSign p * ∫ z in S.Ω,
                PQForm.coeff g I₀ (MultiIdx.erase K k.1 k.2) z * dzbar k.1 ψ z) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              change koszulSign p * (CConvexGromov.wedgeSign K.1 k.1 * _) = _
              ring
        _ = 0 := hmul
    have hks_ne : koszulSign p ≠ 0 := by
      intro h0
      have := hks2
      rw [h0] at this
      norm_num at this
    exact (mul_eq_zero.mp hpull).resolve_left hks_ne
  rw [hsum_zero, mul_zero]

private lemma isWeakDbarPred_congr_ae {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {v₁ v₂ : PQForm n p (q - 1)} {g₁ g₂ : PQForm n p q}
    (hv : v₁ =ᵐ[S.dVg.restrict S.Ω] v₂) (hg : g₁ =ᵐ[S.dVg.restrict S.Ω] g₂)
    (h : IsWeakDbarPred S v₁ g₁) : IsWeakDbarPred S v₂ g₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
  exact isWeakDbar_congr_ae hv hg h

private lemma isDbarStar_congr_ae {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hw : w₁ =ᵐ[S.dVg.restrict S.Ω] w₂)
    (h : IsDbarStar S u₁ w₁) : IsDbarStar S u₂ w₂ := by
  obtain ⟨hqn, hu1, hrest⟩ := h
  simp only [hq_pos, ↓reduceIte] at hrest
  refine ⟨hqn, memL2Form_congr_ae hu hu1, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨memL2Form_congr_ae hw hrest.1, fun v g hvg => ?_⟩
  rw [← l2Inner_congr_ae Filter.EventuallyEq.rfl hu,
    ← l2Inner_congr_ae Filter.EventuallyEq.rfl hw]
  exact hrest.2 v g hvg

private lemma isDbarStar_add {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsDbarStar S u₁ w₁) (h₂ : IsDbarStar S u₂ w₂) :
    IsDbarStar S (u₁ + u₂) (w₁ + w₂) := by
  obtain ⟨hqn, hu1, hrest1⟩ := h₁
  obtain ⟨_, hu2, hrest2⟩ := h₂
  simp only [hq_pos, ↓reduceIte] at hrest1 hrest2
  refine ⟨hqn, Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hu1 hu2, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hrest1.1 hrest2.1,
    fun v g hvg => ?_⟩
  rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hvg.2.1 hu1 hu2,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hvg.1 hrest1.1 hrest2.1,
    hrest1.2 v g hvg, hrest2.2 v g hvg]

private lemma isDbarStar_smul {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    (c : ℂ) {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (h : IsDbarStar S u w) : IsDbarStar S (c • u) (c • w) := by
  obtain ⟨hqn, hu, hrest⟩ := h
  simp only [hq_pos, ↓reduceIte] at hrest
  refine ⟨hqn, Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c hu, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c hrest.1,
    fun v g hvg => ?_⟩
  rw [S.l2Inner_smul_right, S.l2Inner_smul_right, hrest.2 v g hvg]

private lemma isDbarStar_unique {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsDbarStar S u w₁) (h₂ : IsDbarStar S u w₂) :
    w₁ =ᵐ[S.dVg.restrict S.Ω] w₂ := by
  obtain ⟨_, _, hrest1⟩ := h₁
  obtain ⟨_, _, hrest2⟩ := h₂
  simp only [hq_pos, ↓reduceIte] at hrest1 hrest2
  have hd_l2 : MemL2Form S (w₁ - w₂) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hrest1.1 hrest2.1
  have hsub0 : w₁ - w₂ =ᵐ[S.dVg.restrict S.Ω] 0 := by
    refine ae_eq_zero_of_l2Inner_testFormFlat hd_l2 fun I K χ hχ hχc hχsub => ?_
    let ψ : Cn n → ℂ := fun z => (χ z : ℂ)
    have hψ : C87.IsTestFnOn S.Ω ψ := CConvexGromov.isTestFn_ofReal_comp hχ hχc hχsub
    let ϕ : PQForm n p (q - 1) := testFormFlat S I K ψ
    have hϕ_cd : ContDiff ℝ ∞ ϕ := testFormFlat_contDiff S I K hψ
    have hϕ_sm : C87.SmoothOnClosure S.Ω ϕ :=
      ⟨Set.univ, ϕ, isOpen_univ, Set.subset_univ _, hϕ_cd.contDiffOn, fun _ _ => rfl⟩
    have hϕ_weak : IsWeakDbarPred S ϕ (S.dbarPred ϕ) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbarPred_of_c87SmoothOnClosure S hϕ_sm
    have hϕ_l2 : MemL2Form S ϕ := hϕ_weak.1
    have h1 := hrest1.2 ϕ (S.dbarPred ϕ) hϕ_weak
    have h2 := hrest2.2 ϕ (S.dbarPred ϕ) hϕ_weak
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_left hrest1.1 hrest2.1 hϕ_l2,
      S.l2Inner_symm ϕ w₁, S.l2Inner_symm ϕ w₂, ← h1, ← h2, sub_self]
  filter_upwards [hsub0] with z hz
  exact sub_eq_zero.mp hz

private lemma dbarStar_eq_ae_of_isDbarStar {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u : PQForm n p q} {w : PQForm n p (q - 1)} (h : IsDbarStar S u w) :
    S.dbarStar u =ᵐ[S.dVg.restrict S.Ω] w :=
  isDbarStar_unique hq_pos (S.dbarStar_spec ⟨w, h⟩) h

private lemma mem_domDbarStar_congr_ae {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h : u₁ ∈ DomDbarStar S p q) : u₂ ∈ DomDbarStar S p q :=
  ⟨S.dbarStar u₁, isDbarStar_congr_ae hq_pos hu Filter.EventuallyEq.rfl (S.dbarStar_spec h)⟩

private lemma dbarStar_congr_ae {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : u₁ ∈ DomDbarStar S p q) :
    S.dbarStar u₁ =ᵐ[S.dVg.restrict S.Ω] S.dbarStar u₂ := by
  have h₂ : u₂ ∈ DomDbarStar S p q := mem_domDbarStar_congr_ae hq_pos hu h₁
  exact isDbarStar_unique hq_pos (S.dbarStar_spec h₁)
    (isDbarStar_congr_ae hq_pos hu.symm Filter.EventuallyEq.rfl (S.dbarStar_spec h₂))

/-! ### Closed densely defined `∂̄` as a `LinearPMap` on `L2G` -/

private noncomputable def domDbarSubmodule {n : ℕ} (S : Setting n) (p q : ℕ) :
    Submodule ℂ (L2G S p q) where
  carrier := {x | ∃ y : L2G S p (q + 1), IsWeakDbar S x.rep y.rep}
  zero_mem' := ⟨0, isWeakDbar_congr_ae L2G.rep_zero.symm L2G.rep_zero.symm (isWeakDbar_zero S)⟩
  add_mem' := by
    rintro x y ⟨gx, hgx⟩ ⟨gy, hgy⟩
    refine ⟨gx + gy, isWeakDbar_congr_ae (L2G.rep_add x y).symm (L2G.rep_add gx gy).symm ?_⟩
    exact isWeakDbar_add hgx hgy
  smul_mem' := by
    rintro c x ⟨gx, hgx⟩
    refine ⟨c • gx, isWeakDbar_congr_ae (L2G.rep_smul c x).symm (L2G.rep_smul c gx).symm ?_⟩
    exact isWeakDbar_smul c hgx

private noncomputable def dbarPMap {n : ℕ} (S : Setting n) (p q : ℕ) :
    L2G S p q →ₗ.[ℂ] L2G S p (q + 1) where
  domain := domDbarSubmodule S p q
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x y => by
        have hx : IsWeakDbar S x.1.rep (Classical.choose x.2).rep := Classical.choose_spec x.2
        have hy : IsWeakDbar S y.1.rep (Classical.choose y.2).rep := Classical.choose_spec y.2
        have hxy : IsWeakDbar S (x.1 + y.1).rep (Classical.choose (x + y).2).rep :=
          Classical.choose_spec (x + y).2
        have hsum : IsWeakDbar S (x.1 + y.1).rep
            ((Classical.choose x.2) + (Classical.choose y.2)).rep :=
          isWeakDbar_congr_ae (L2G.rep_add x.1 y.1).symm
            (L2G.rep_add (Classical.choose x.2) (Classical.choose y.2)).symm (isWeakDbar_add hx hy)
        exact L2G.eq_of_rep_ae (isWeakDbar_unique hxy hsum)
      map_smul' := fun c x => by
        have hx : IsWeakDbar S x.1.rep (Classical.choose x.2).rep := Classical.choose_spec x.2
        have hcx : IsWeakDbar S (c • x.1).rep (Classical.choose (c • x).2).rep :=
          Classical.choose_spec (c • x).2
        have hsm : IsWeakDbar S (c • x.1).rep (c • Classical.choose x.2).rep :=
          isWeakDbar_congr_ae (L2G.rep_smul c x.1).symm
            (L2G.rep_smul c (Classical.choose x.2)).symm (isWeakDbar_smul c hx)
        exact L2G.eq_of_rep_ae (isWeakDbar_unique hcx hsm) }

private lemma mem_dbarPMap_graph_iff {n p q : ℕ} {S : Setting n}
    {x : L2G S p q} {y : L2G S p (q + 1)} :
    (x, y) ∈ (dbarPMap S p q).graph ↔ IsWeakDbar S x.rep y.rep := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have hx' : (hx : L2G S p q) = x := h1
    have hy' : dbarPMap S p q hx = y := h2
    rw [← hx', ← hy']
    exact Classical.choose_spec hx.2
  · intro hxy
    have hx : x ∈ (dbarPMap S p q).domain := ⟨y, hxy⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    exact L2G.eq_of_rep_ae (isWeakDbar_unique (Classical.choose_spec hx) hxy)

private lemma mem_dbarPMap_ker_iff {n p q : ℕ} {S : Setting n} {x : L2G S p q} :
    x ∈ (dbarPMap S p q).ker ↔ IsWeakDbar S x.rep 0 := by
  rw [LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨y, hy, h0⟩
    have hg : (x, (0 : L2G S p (q + 1))) ∈ (dbarPMap S p q).graph := by
      rw [LinearPMap.mem_graph_iff]
      exact ⟨y, hy.symm, h0⟩
    rw [mem_dbarPMap_graph_iff] at hg
    exact isWeakDbar_congr_ae Filter.EventuallyEq.rfl L2G.rep_zero hg
  · intro h0
    have hg : (x, (0 : L2G S p (q + 1))) ∈ (dbarPMap S p q).graph := by
      rw [mem_dbarPMap_graph_iff]
      exact isWeakDbar_congr_ae Filter.EventuallyEq.rfl L2G.rep_zero.symm h0
    rw [LinearPMap.mem_graph_iff] at hg
    rcases hg with ⟨y, hy, h2⟩
    exact ⟨y, hy.symm, h2⟩

private lemma dbarPMap_isClosed {n p q : ℕ} (S : Setting n) : (dbarPMap S p q).IsClosed := by
  change IsClosed ((dbarPMap S p q).graph : Set (L2G S p q × L2G S p (q + 1)))
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p_lim hmem hlim
  rw [SetLike.mem_coe, mem_dbarPMap_graph_iff]
  have h1 : Filter.Tendsto (fun m => S.l2Norm ((pseq m).1.rep - p_lim.1.rep)) Filter.atTop (𝓝 0) := by
    have ht := ((continuous_fst.tendsto p_lim).comp hlim)
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht
    refine ht.congr fun m => ?_
    rw [L2G.norm_eq]
    exact l2Norm_congr_ae (L2G.rep_sub (pseq m).1 p_lim.1)
  have h2 : Filter.Tendsto (fun m => S.l2Norm ((pseq m).2.rep - p_lim.2.rep)) Filter.atTop (𝓝 0) := by
    have ht := ((continuous_snd.tendsto p_lim).comp hlim)
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht
    refine ht.congr fun m => ?_
    rw [L2G.norm_eq]
    exact l2Norm_congr_ae (L2G.rep_sub (pseq m).2 p_lim.2)
  exact isWeakDbar_tendsto (fun m => (mem_dbarPMap_graph_iff).mp (hmem m))
    p_lim.1.memL2 p_lim.2.memL2 h1 h2

private lemma dbarPMap_dense {n p q : ℕ} (S : Setting n) :
    Dense ((dbarPMap S p q).domain : Set (L2G S p q)) := by
  have horth : (dbarPMap S p q).domainᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    refine L2G.eq_of_rep_ae ?_
    refine (ae_eq_zero_of_l2Inner_testFormFlat h.memL2 fun I J χ hχ hχc hχsub => ?_).trans
      L2G.rep_zero.symm
    let ψ : Cn n → ℂ := fun z => (χ z : ℂ)
    have hψ : C87.IsTestFnOn S.Ω ψ := CConvexGromov.isTestFn_ofReal_comp hχ hχc hχsub
    let ϕ : PQForm n p q := testFormFlat S I J ψ
    have hϕ_cd : ContDiff ℝ ∞ ϕ := testFormFlat_contDiff S I J hψ
    have hϕ_sm : C87.SmoothOnClosure S.Ω ϕ :=
      ⟨Set.univ, ϕ, isOpen_univ, Set.subset_univ _, hϕ_cd.contDiffOn, fun _ _ => rfl⟩
    have hϕ_weak : IsWeakDbar S ϕ (S.dbar ϕ) :=
      (Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure S hϕ_sm).1
    let ϕL : L2G S p q := L2G.ofForm ϕ hϕ_weak.1
    let dϕL : L2G S p (q + 1) := L2G.ofForm (S.dbar ϕ) hϕ_weak.2.1
    have hϕL_dom : ϕL ∈ (dbarPMap S p q).domain :=
      ⟨dϕL, isWeakDbar_congr_ae (L2G.rep_ofForm hϕ_weak.1).symm
        (L2G.rep_ofForm hϕ_weak.2.1).symm hϕ_weak⟩
    have h0 : ⟪ϕL, h⟫_ℂ = 0 := ((dbarPMap S p q).domain.mem_orthogonal h).mp hh ϕL hϕL_dom
    rw [L2G.inner_eq, l2Inner_congr_ae Filter.EventuallyEq.rfl (L2G.rep_ofForm hϕ_weak.1)] at h0
    exact h0
  have hclos : (dbarPMap S p q).domain.topologicalClosure = ⊤ :=
    (dbarPMap S p q).domain.topologicalClosure_eq_top_iff.mpr horth
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hclos]
  rfl

private lemma mem_dbarPMap_adjoint_graph_iff {n p r : ℕ} {S : Setting n} (hq_le : r + 1 ≤ n)
    {x : L2G S p (r + 1)} {w : L2G S p r} :
    (x, w) ∈ (dbarPMap S p r).adjoint.graph ↔ IsDbarStar S (q := r + 1) x.rep w.rep := by
  have h1r : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
  constructor
  · intro hx
    rw [LinearPMap.mem_graph_iff] at hx
    rcases hx with ⟨y, hy, hw⟩
    refine ⟨hq_le, x.memL2, ?_⟩
    simp only [h1r, ↓reduceIte]
    refine ⟨w.memL2, fun v g hvg => ?_⟩
    have hvg' : IsWeakDbar S v g := hvg
    let vL : L2G S p r := L2G.ofForm v hvg'.1
    let gL : L2G S p (r + 1) := L2G.ofForm g hvg'.2.1
    have hmem : (vL, gL) ∈ (dbarPMap S p r).graph := by
      rw [mem_dbarPMap_graph_iff]
      exact isWeakDbar_congr_ae (L2G.rep_ofForm hvg'.1).symm (L2G.rep_ofForm hvg'.2.1).symm hvg'
    rw [LinearPMap.mem_graph_iff] at hmem
    rcases hmem with ⟨z, hz1, hz2⟩
    have hlin := Catlin.Cited.w9Hilbert_adjoint_firstSlotInner_eq (dbarPMap_dense S) z y
    have h1 : (dbarPMap S p r z : L2G S p (r + 1)) = gL := hz2
    have h2 : (z : L2G S p r) = vL := hz1
    have hy' : (y : L2G S p (r + 1)) = x := hy
    rw [h1, hy', h2, hw] at hlin
    rw [L2G.firstSlotInner_eq, L2G.firstSlotInner_eq,
      l2Inner_congr_ae (L2G.rep_ofForm hvg'.2.1) Filter.EventuallyEq.rfl,
      l2Inner_congr_ae (L2G.rep_ofForm hvg'.1) Filter.EventuallyEq.rfl] at hlin
    exact hlin
  · intro h
    obtain ⟨_, _, hrest⟩ := h
    simp only [h1r, ↓reduceIte] at hrest
    have hfs : ∀ z : ↥(dbarPMap S p r).domain,
        Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (dbarPMap S p r z) x =
          Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (z : L2G S p r) w := by
      intro z
      have hgz : ((z : L2G S p r), dbarPMap S p r z) ∈ (dbarPMap S p r).graph := by
        rw [LinearPMap.mem_graph_iff]
        exact ⟨z, rfl, rfl⟩
      rw [mem_dbarPMap_graph_iff] at hgz
      have hweak : IsWeakDbarPred (q := r + 1) S (z : L2G S p r).rep (dbarPMap S p r z).rep := hgz
      rw [L2G.firstSlotInner_eq, L2G.firstSlotInner_eq]
      exact hrest.2 _ _ hweak
    obtain ⟨hx, hxw⟩ := Catlin.Cited.w9Hilbert_adjoint_apply_eq_of_firstSlot (dbarPMap_dense S) hfs
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨x, hx⟩, rfl, hxw⟩

private lemma isDbarStar_sub {n p q : ℕ} {S : Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsDbarStar S u₁ w₁) (h₂ : IsDbarStar S u₂ w₂) :
    IsDbarStar S (u₁ - u₂) (w₁ - w₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ w₂]
  exact isDbarStar_add hq_pos h₁ (isDbarStar_smul hq_pos (-1) h₂)

private lemma mem_adjoint_of_domDbarStar {n p r : ℕ} {S : Setting n} (hq_le : r + 1 ≤ n)
    {u : PQForm n p (r + 1)} (hu : u ∈ DomDbarStar S p (r + 1))
    {uL : L2G S p (r + 1)} (huL : uL.rep =ᵐ[S.dVg.restrict S.Ω] u) :
    ∃ hx : uL ∈ (dbarPMap S p r).adjoint.domain,
      ((dbarPMap S p r).adjoint ⟨uL, hx⟩).rep =ᵐ[S.dVg.restrict S.Ω] S.dbarStar u := by
  have h1r : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
  have hspec := S.dbarStar_spec hu
  have hspec_cp := hspec
  obtain ⟨_, _, hrest⟩ := hspec_cp
  simp only [h1r, ↓reduceIte] at hrest
  let wL : L2G S p r := L2G.ofForm (S.dbarStar u) hrest.1
  have hstar : IsDbarStar S (q := r + 1) uL.rep wL.rep :=
    isDbarStar_congr_ae h1r huL.symm (L2G.rep_ofForm hrest.1).symm hspec
  have hg : (uL, wL) ∈ (dbarPMap S p r).adjoint.graph :=
    (mem_dbarPMap_adjoint_graph_iff hq_le).mpr hstar
  rw [LinearPMap.mem_graph_iff] at hg
  rcases hg with ⟨y, hy, hyw⟩
  have hy_uL : uL = y := hy.symm
  have hdom : uL ∈ (dbarPMap S p r).adjoint.domain := hy_uL ▸ y.2
  refine ⟨hdom, ?_⟩
  have hy_eq : (dbarPMap S p r).adjoint ⟨uL, hdom⟩ = wL :=
    (congrArg (dbarPMap S p r).adjoint (Subtype.ext hy_uL)).trans hyw
  rw [hy_eq]
  exact L2G.rep_ofForm hrest.1

private lemma domDbarStar_of_mem_adjoint {n p r : ℕ} {S : Setting n} (hq_le : r + 1 ≤ n)
    {x : L2G S p (r + 1)} (hx : x ∈ (dbarPMap S p r).adjoint.domain) :
    IsDbarStar S (q := r + 1) x.rep ((dbarPMap S p r).adjoint ⟨x, hx⟩).rep ∧
      x.rep ∈ DomDbarStar S p (r + 1) ∧
      S.dbarStar x.rep =ᵐ[S.dVg.restrict S.Ω] ((dbarPMap S p r).adjoint ⟨x, hx⟩).rep := by
  have hg : (x, (dbarPMap S p r).adjoint ⟨x, hx⟩) ∈ (dbarPMap S p r).adjoint.graph := by
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨x, hx⟩, rfl, rfl⟩
  have hstar : IsDbarStar S (q := r + 1) x.rep ((dbarPMap S p r).adjoint ⟨x, hx⟩).rep :=
    (mem_dbarPMap_adjoint_graph_iff hq_le).mp hg
  have hdom : x.rep ∈ DomDbarStar S p (r + 1) := ⟨_, hstar⟩
  exact ⟨hstar, hdom, dbarStar_eq_ae_of_isDbarStar (Nat.succ_le_succ (Nat.zero_le r)) hstar⟩

private noncomputable def KSub {n : ℕ} (S : Setting n) (p r : ℕ) :
    Submodule ℂ (L2G S p (r + 1)) :=
  (dbarPMap S p (r + 1)).ker ⊓ (dbarPMap S p r).adjoint.domain

private lemma ksub_complete_aux {n p r : ℕ} (S : Setting n) (hq_le : r + 1 ≤ n)
    {CK : ℝ} (hCK_pos : 0 < CK)
    (hcoercive : ∀ ψ : PQForm n p (r + 1),
      IsWeakDbar S ψ 0 → ψ ∈ DomDbarStar S p (r + 1) →
        S.l2Norm ψ ≤ CK * S.l2Norm (S.dbarStar ψ))
    (u_k : ℕ → ↥(KSub S p r))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k →
      ‖(dbarPMap S p r).adjoint ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
        (dbarPMap S p r).adjoint ⟨(u_k k : L2G S p (r + 1)), (u_k k).2.2⟩‖ < ε) :
    ∃ w : ↥(KSub S p r),
      ∀ ε > 0, ∃ N : ℕ, ∀ m, N ≤ m →
        ‖(dbarPMap S p r).adjoint ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
          (dbarPMap S p r).adjoint ⟨(w : L2G S p (r + 1)), w.2.2⟩‖ < ε := by
  let A := (dbarPMap S p r).adjoint
  let v_k : ℕ → L2G S p r := fun m => A ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩
  have hv_cauchy : CauchySeq v_k := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    exact hN m k hm hk
  obtain ⟨v_lim, hv_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hu_cauchy : CauchySeq (fun m => (u_k m : L2G S p (r + 1))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / CK) (div_pos hε hCK_pos)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have hdiff_ker : (u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1)) ∈ (dbarPMap S p (r + 1)).ker :=
      (dbarPMap S p (r + 1)).ker.sub_mem (u_k m).2.1 (u_k k).2.1
    have hdiff_dom : (u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1)) ∈ A.domain :=
      A.domain.sub_mem (u_k m).2.2 (u_k k).2.2
    have hdiff_dbar : IsWeakDbar S ((u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1))).rep 0 :=
      (mem_dbarPMap_ker_iff).mp hdiff_ker
    obtain ⟨_, hdiff_star, hdiff_ae⟩ := domDbarStar_of_mem_adjoint hq_le hdiff_dom
    have hsubA : A ⟨(u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1)), hdiff_dom⟩ =
        v_k m - v_k k :=
      A.map_sub ⟨_, (u_k m).2.2⟩ ⟨_, (u_k k).2.2⟩
    have hnorm_diff : S.l2Norm (S.dbarStar ((u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1))).rep) =
        ‖v_k m - v_k k‖ := by
      rw [l2Norm_congr_ae hdiff_ae, hsubA, L2G.norm_eq]
    have hcoer := hcoercive _ hdiff_dbar hdiff_star
    rw [← L2G.norm_eq, hnorm_diff] at hcoer
    calc ‖(u_k m : L2G S p (r + 1)) - (u_k k : L2G S p (r + 1))‖
        ≤ CK * ‖v_k m - v_k k‖ := hcoer
      _ < CK * (ε / CK) := mul_lt_mul_of_pos_left (hN m k hm hk) hCK_pos
      _ = ε := mul_div_cancel₀ ε hCK_pos.ne'
  obtain ⟨wL, hwL_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hker_closed : IsClosed ((dbarPMap S p (r + 1)).ker : Set (L2G S p (r + 1))) :=
    Catlin.Cited.w9Hilbert_isClosed_ker (dbarPMap_isClosed S)
  have hwL_ker : wL ∈ (dbarPMap S p (r + 1)).ker :=
    hker_closed.mem_of_tendsto hwL_lim (Filter.Eventually.of_forall fun m => (u_k m).2.1)
  have hA_closed : A.IsClosed := Catlin.Cited.w9Hilbert_adjoint_isClosed (dbarPMap_dense S)
  have hgraph_mem : (wL, v_lim) ∈ (A.graph : Set (L2G S p (r + 1) × L2G S p r)) := by
    refine hA_closed.mem_of_tendsto (hwL_lim.prodMk_nhds hv_lim)
      (Filter.Eventually.of_forall fun m => ?_)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩, rfl, rfl⟩
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph_mem
  rcases hgraph_mem with ⟨y, hy, hyv⟩
  have hy_wL : wL = y := hy.symm
  have hwL_dom : wL ∈ A.domain := hy_wL ▸ y.2
  have hAw : A ⟨wL, hwL_dom⟩ = v_lim :=
    (congrArg A (Subtype.ext hy_wL)).trans hyv
  refine ⟨⟨wL, hwL_ker, hwL_dom⟩, fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hv_lim
  obtain ⟨N, hN⟩ := hv_lim ε hε
  refine ⟨N, fun m hm => ?_⟩
  have hdm := hN m hm
  rw [dist_eq_norm] at hdm
  change ‖v_k m - A ⟨wL, hwL_dom⟩‖ < ε
  rw [hAw]
  exact hdm

end Helpers

/-- [c83:aux:W9-W] Existence, variational characterization, `L²` bound `‖W‖_g ≤ C_K² ‖F‖_g`, and interior `C^∞` regularity of `v = ∂̄*_g W` for the `∂̄`-Neumann solution associated to `F ∈ ker ∂̄ ⊆ L²_{(p,q)}(Ω)`. -/
theorem dbarNeumannSolution {n p q : ℕ} (S : Setting n)
    (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {CK : ℝ} (hCK_pos : 0 < CK)
    (hcoercive : ∀ ψ : PQForm n p q,
      IsWeakDbar S ψ 0 → ψ ∈ DomDbarStar S p q →
        S.l2Norm ψ ≤ CK * S.l2Norm (S.dbarStar ψ))
    {F : PQForm n p q} (hF : IsWeakDbar S F 0) :
    ∃ W : PQForm n p q,
      IsWeakDbar S W 0 ∧
      W ∈ DomDbarStar S p q ∧
      (∀ ϕ ∈ DomQ S p q, S.l2Inner (S.dbarStar W) (S.dbarStar ϕ) = S.l2Inner F ϕ) ∧
      S.l2Norm W ≤ CK ^ 2 * S.l2Norm F ∧
      (∀ ϕ ∈ DomQ S p q, S.Q1 W ϕ = S.l2Inner (F + W) ϕ) ∧
      IsWeakDbarPred S (S.dbarStar W) F ∧
      IsWeakVartheta S (S.dbarStar W) 0 ∧
      (ContDiffOn ℝ ∞ F S.Ω →
        ∃ v : PQForm n p (q - 1),
          (v =ᵐ[S.dVg.restrict S.Ω] S.dbarStar W) ∧
          IsDbarStar S W v ∧
          (∀ ϕ ∈ DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ) ∧
          ContDiffOn ℝ ∞ v S.Ω ∧
          ∀ z ∈ S.Ω, S.dbarPred v z = F z ∧ S.vartheta v z = 0) := by
  -- Step 1: `∂̄` is closed and densely defined; `ker ∂̄` is closed and `K := ker ∂̄ ∩ Dom(∂̄*_g)` is linear.
  have step1 :
      (∀ u₁ u₂ : PQForm n p q, IsWeakDbar S u₁ 0 → IsWeakDbar S u₂ 0 →
        IsWeakDbar S (u₁ + u₂) 0) ∧
      (∀ (c : ℂ) (u : PQForm n p q), IsWeakDbar S u 0 → IsWeakDbar S (c • u) 0) ∧
      (∀ (u_k : ℕ → PQForm n p q) (u : PQForm n p q),
        (∀ m, IsWeakDbar S (u_k m) 0) → MemL2Form S u →
        Filter.Tendsto (fun m => S.l2Norm (u_k m - u)) Filter.atTop (nhds 0) →
        IsWeakDbar S u 0) ∧
      (∀ u₁ u₂ : PQForm n p q, u₁ ∈ DomDbarStar S p q → u₂ ∈ DomDbarStar S p q →
        u₁ + u₂ ∈ DomDbarStar S p q) ∧
      (∀ (c : ℂ) (u : PQForm n p q), u ∈ DomDbarStar S p q → c • u ∈ DomDbarStar S p q) ∧
      (∀ ϕ : PQForm n p q, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ S.Ω →
        ϕ ∈ DomDbar S p q) := by
    refine ⟨fun u₁ u₂ h₁ h₂ => by simpa using isWeakDbar_add h₁ h₂,
      fun c u h => by simpa using isWeakDbar_smul c h,
      fun u_k u hk hu hlim => ?_,
      fun u₁ u₂ h₁ h₂ => ⟨S.dbarStar u₁ + S.dbarStar u₂,
        isDbarStar_add hq_pos (S.dbarStar_spec h₁) (S.dbarStar_spec h₂)⟩,
      fun c u h => ⟨c • S.dbarStar u, isDbarStar_smul hq_pos c (S.dbarStar_spec h)⟩,
      fun ϕ hcd hcs hts => ?_⟩
    · have h0 : Filter.Tendsto (fun _ : ℕ => S.l2Norm ((0 : PQForm n p (q + 1)) - 0))
          Filter.atTop (nhds 0) := by
        have hz : S.l2Norm ((0 : PQForm n p (q + 1)) - 0) = 0 := by
          rw [sub_self, l2Norm_congr_ae L2G.rep_zero.symm, ← L2G.norm_eq (0 : L2G S p (q + 1)), norm_zero]
        have hfun : (fun _ : ℕ => S.l2Norm ((0 : PQForm n p (q + 1)) - 0)) = fun _ => 0 :=
          funext fun _ => hz
        rw [hfun]
        exact tendsto_const_nhds
      exact isWeakDbar_tendsto hk hu (MemL2Form.zero S) hlim h0
    · have hsm : C87.SmoothOnClosure S.Ω ϕ :=
        ⟨Set.univ, ϕ, isOpen_univ, Set.subset_univ _, hcd.contDiffOn, fun _ _ => rfl⟩
      exact ⟨S.dbar ϕ,
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure S hsm).1⟩
  -- Step 2: `⟨ψ₁, ψ₂⟩_K := (∂̄*_g ψ₁, ∂̄*_g ψ₂)_g` is a complete inner product on `K` with `‖ψ‖_g ≤ C_K ‖ψ‖_K`.
  have step2 :
      (∀ ψ : PQForm n p q, IsWeakDbar S ψ 0 → ψ ∈ DomDbarStar S p q →
        S.l2Norm ψ ≤ CK * S.l2Norm (S.dbarStar ψ)) ∧
      (∀ (ψ_k : ℕ → PQForm n p q),
        (∀ m, IsWeakDbar S (ψ_k m) 0 ∧ ψ_k m ∈ DomDbarStar S p q) →
        (∀ ε > 0, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k →
          S.l2Norm (S.dbarStar (ψ_k m) - S.dbarStar (ψ_k k)) < ε) →
        ∃ w : PQForm n p q, IsWeakDbar S w 0 ∧ w ∈ DomDbarStar S p q ∧
          ∀ ε > 0, ∃ N : ℕ, ∀ m, N ≤ m →
            S.l2Norm (S.dbarStar (ψ_k m) - S.dbarStar w) < ε) := by
    refine ⟨hcoercive, fun ψ_k h_mem hcauchy => ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    let xL : ℕ → L2G S p (r + 1) := fun m => L2G.ofForm (ψ_k m) (h_mem m).1.1
    have hx_ker : ∀ m, xL m ∈ (dbarPMap S p (r + 1)).ker := fun m =>
      (mem_dbarPMap_ker_iff).mpr (isWeakDbar_congr_ae (L2G.rep_ofForm (h_mem m).1.1).symm
        Filter.EventuallyEq.rfl (h_mem m).1)
    have hx_dom : ∀ m, xL m ∈ (dbarPMap S p r).adjoint.domain ∧
        ((dbarPMap S p r).adjoint ⟨xL m, (mem_adjoint_of_domDbarStar hq_le (h_mem m).2
          (L2G.rep_ofForm (h_mem m).1.1)).choose⟩).rep =ᵐ[S.dVg.restrict S.Ω] S.dbarStar (ψ_k m) := by
      intro m
      have h := mem_adjoint_of_domDbarStar hq_le (h_mem m).2 (L2G.rep_ofForm (h_mem m).1.1)
      exact ⟨h.choose, h.choose_spec⟩
    let u_k : ℕ → ↥(KSub S p r) := fun m => ⟨xL m, hx_ker m, (hx_dom m).1⟩
    have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k →
        ‖(dbarPMap S p r).adjoint ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
          (dbarPMap S p r).adjoint ⟨(u_k k : L2G S p (r + 1)), (u_k k).2.2⟩‖ < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m k hm hk => ?_⟩
      have hdiff_ae : ((dbarPMap S p r).adjoint ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
            (dbarPMap S p r).adjoint ⟨(u_k k : L2G S p (r + 1)), (u_k k).2.2⟩).rep =ᵐ[S.dVg.restrict S.Ω]
          S.dbarStar (ψ_k m) - S.dbarStar (ψ_k k) := by
        refine (L2G.rep_sub _ _).trans ?_
        exact (hx_dom m).2.sub (hx_dom k).2
      rw [L2G.norm_eq, l2Norm_congr_ae hdiff_ae]
      exact hN m k hm hk
    obtain ⟨w, hw⟩ := ksub_complete_aux S hq_le hCK_pos hcoercive u_k hu_cauchy
    obtain ⟨_, hw_star, hw_ae⟩ := domDbarStar_of_mem_adjoint hq_le w.2.2
    refine ⟨(w : L2G S p (r + 1)).rep, (mem_dbarPMap_ker_iff).mp w.2.1, hw_star, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hw ε hε
    refine ⟨N, fun m hm => ?_⟩
    have hdiff_ae : (S.dbarStar (ψ_k m) - S.dbarStar (w : L2G S p (r + 1)).rep) =ᵐ[S.dVg.restrict S.Ω]
        ((dbarPMap S p r).adjoint ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
          (dbarPMap S p r).adjoint ⟨(w : L2G S p (r + 1)), w.2.2⟩).rep := by
      refine ((hx_dom m).2.symm.sub hw_ae).trans (L2G.rep_sub _ _).symm
    rw [l2Norm_congr_ae hdiff_ae, ← L2G.norm_eq]
    exact hN m hm
  -- Step 3: `ψ ↦ (ψ, F)_g` is bounded on `K` with norm `≤ C_K ‖F‖_g`; Riesz yields `W ∈ K` with `‖W‖_g ≤ C_K² ‖F‖_g`.
  have step3 :
      ∃ W : PQForm n p q,
        IsWeakDbar S W 0 ∧
        W ∈ DomDbarStar S p q ∧
        (∀ ψ : PQForm n p q, IsWeakDbar S ψ 0 → ψ ∈ DomDbarStar S p q →
          S.l2Inner (S.dbarStar ψ) (S.dbarStar W) = S.l2Inner ψ F) ∧
        S.l2Norm (S.dbarStar W) ≤ CK * S.l2Norm F ∧
        S.l2Norm W ≤ CK ^ 2 * S.l2Norm F := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    let A := (dbarPMap S p r).adjoint
    let B : ↥(KSub S p r) → ↥(KSub S p r) → ℂ := fun x y =>
      Catlin.Standard.Calculus.W9Hilbert.firstSlotInner
        (A ⟨(x : L2G S p (r + 1)), x.2.2⟩) (A ⟨(y : L2G S p (r + 1)), y.2.2⟩)
    let FL : L2G S p (r + 1) := L2G.ofForm F hF.1
    let ℓ : ↥(KSub S p r) →ₗ[ℂ] ℂ :=
      { toFun := fun x => Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (x : L2G S p (r + 1)) FL
        map_add' := fun x y => by
          change ⟪FL, (x : L2G S p (r + 1)) + (y : L2G S p (r + 1))⟫_ℂ =
            ⟪FL, (x : L2G S p (r + 1))⟫_ℂ + ⟪FL, (y : L2G S p (r + 1))⟫_ℂ
          exact inner_add_right _ _ _
        map_smul' := fun c x => by
          change ⟪FL, c • (x : L2G S p (r + 1))⟫_ℂ =
            c * ⟪FL, (x : L2G S p (r + 1))⟫_ℂ
          exact inner_smul_right _ _ _ }
    have h_fs_norm : ∀ v : L2G S p r,
        √(Catlin.Standard.Calculus.W9Hilbert.firstSlotInner v v).re = ‖v‖ := fun v => by
      change √(⟪v, v⟫_ℂ).re = ‖v‖
      have hsq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      rw [hsq, Real.sqrt_sq (norm_nonneg v)]
    have hB_add : ∀ x₁ x₂ y : ↥(KSub S p r), B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
      dsimp only [B]
      have haddA : A ⟨((x₁ + x₂ : ↥(KSub S p r)) : L2G S p (r + 1)), (x₁ + x₂).2.2⟩ =
          A ⟨(x₁ : L2G S p (r + 1)), x₁.2.2⟩ + A ⟨(x₂ : L2G S p (r + 1)), x₂.2.2⟩ :=
        A.map_add ⟨_, x₁.2.2⟩ ⟨_, x₂.2.2⟩
      rw [haddA]
      exact inner_add_right _ _ _
    have hB_smul : ∀ (c : ℂ) (x y : ↥(KSub S p r)), B (c • x) y = c * B x y := fun c x y => by
      dsimp only [B]
      have hsmA : A ⟨((c • x : ↥(KSub S p r)) : L2G S p (r + 1)), (c • x).2.2⟩ =
          c • A ⟨(x : L2G S p (r + 1)), x.2.2⟩ :=
        A.map_smul c ⟨_, x.2.2⟩
      rw [hsmA]
      exact inner_smul_right _ _ _
    have hB_symm : ∀ x y : ↥(KSub S p r), B y x = conj (B x y) := fun x y => by
      dsimp only [B]
      exact (inner_conj_symm _ _).symm
    have hB_nonneg : ∀ x : ↥(KSub S p r), 0 ≤ (B x x).re := fun x => by
      dsimp only [B]
      change 0 ≤ (⟪A ⟨(x : L2G S p (r + 1)), x.2.2⟩, A ⟨(x : L2G S p (r + 1)), x.2.2⟩⟫_ℂ).re
      simpa [RCLike.re_to_complex] using
        (inner_self_nonneg (𝕜 := ℂ) :
          (0 : ℝ) ≤ RCLike.re ⟪A ⟨(x : L2G S p (r + 1)), x.2.2⟩,
            A ⟨(x : L2G S p (r + 1)), x.2.2⟩⟫_ℂ)
    have hB_def : ∀ x : ↥(KSub S p r), B x x = 0 → x = 0 := fun x hx => by
      have hAx0 : A ⟨(x : L2G S p (r + 1)), x.2.2⟩ = 0 := by
        rw [← norm_eq_zero, ← h_fs_norm]
        change √(B x x).re = 0
        rw [hx, Complex.zero_re, Real.sqrt_zero]
      have hx_dbar : IsWeakDbar S (x : L2G S p (r + 1)).rep 0 := (mem_dbarPMap_ker_iff).mp x.2.1
      obtain ⟨_, hx_star, hx_ae⟩ := domDbarStar_of_mem_adjoint hq_le x.2.2
      have hcoer := hcoercive _ hx_dbar hx_star
      have hds0 : S.l2Norm (S.dbarStar (x : L2G S p (r + 1)).rep) = 0 := by
        rw [l2Norm_congr_ae hx_ae, hAx0, ← L2G.norm_eq, norm_zero]
      rw [hds0, mul_zero, ← L2G.norm_eq] at hcoer
      exact Subtype.ext (norm_le_zero_iff.mp hcoer)
    have hB_complete : ∀ u_k : ℕ → ↥(KSub S p r),
        (∀ ε > 0, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k → √(B (u_k m - u_k k) (u_k m - u_k k)).re < ε) →
        ∃ w : ↥(KSub S p r),
          ∀ ε > 0, ∃ N : ℕ, ∀ m, N ≤ m → √(B (u_k m - w) (u_k m - w)).re < ε := by
      intro u_k hcauchy
      have hB_eq_norm : ∀ z : ↥(KSub S p r), √(B z z).re = ‖A ⟨(z : L2G S p (r + 1)), z.2.2⟩‖ :=
        fun z => h_fs_norm _
      have hc2 : ∀ ε > 0, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k →
          ‖A ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
            A ⟨(u_k k : L2G S p (r + 1)), (u_k k).2.2⟩‖ < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy ε hε
        refine ⟨N, fun m k hm hk => ?_⟩
        have hsubA : A ⟨((u_k m - u_k k : ↥(KSub S p r)) : L2G S p (r + 1)), (u_k m - u_k k).2.2⟩ =
            A ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
              A ⟨(u_k k : L2G S p (r + 1)), (u_k k).2.2⟩ :=
          A.map_sub ⟨_, (u_k m).2.2⟩ ⟨_, (u_k k).2.2⟩
        rw [← hsubA, ← hB_eq_norm]
        exact hN m k hm hk
      obtain ⟨w, hw⟩ := ksub_complete_aux S hq_le hCK_pos hcoercive u_k hc2
      refine ⟨w, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hw ε hε
      refine ⟨N, fun m hm => ?_⟩
      have hsubA : A ⟨((u_k m - w : ↥(KSub S p r)) : L2G S p (r + 1)), (u_k m - w).2.2⟩ =
          A ⟨(u_k m : L2G S p (r + 1)), (u_k m).2.2⟩ -
            A ⟨(w : L2G S p (r + 1)), w.2.2⟩ :=
        A.map_sub ⟨_, (u_k m).2.2⟩ ⟨_, w.2.2⟩
      rw [hB_eq_norm, hsubA]
      exact hN m hm
    have hℓ_bdd : ∀ x : ↥(KSub S p r), ‖ℓ x‖ ≤ (CK * S.l2Norm F) * √(B x x).re := fun x => by
      have hx_dbar : IsWeakDbar S (x : L2G S p (r + 1)).rep 0 := (mem_dbarPMap_ker_iff).mp x.2.1
      obtain ⟨_, hx_star, hx_ae⟩ := domDbarStar_of_mem_adjoint hq_le x.2.2
      have hcoer := hcoercive _ hx_dbar hx_star
      have hds : S.l2Norm (S.dbarStar (x : L2G S p (r + 1)).rep) = √(B x x).re := by
        rw [l2Norm_congr_ae hx_ae, ← L2G.norm_eq]
        exact (h_fs_norm _).symm
      rw [hds, ← L2G.norm_eq] at hcoer
      have hcs : ‖ℓ x‖ ≤ ‖FL‖ * ‖(x : L2G S p (r + 1))‖ := by
        change ‖⟪FL, (x : L2G S p (r + 1))⟫_ℂ‖ ≤ ‖FL‖ * ‖(x : L2G S p (r + 1))‖
        exact norm_inner_le_norm FL (x : L2G S p (r + 1))
      have hFL_norm : ‖FL‖ = S.l2Norm F := by
        rw [L2G.norm_eq]
        exact l2Norm_congr_ae (L2G.rep_ofForm hF.1)
      rw [hFL_norm] at hcs
      calc ‖ℓ x‖ ≤ S.l2Norm F * ‖(x : L2G S p (r + 1))‖ := hcs
        _ ≤ S.l2Norm F * (CK * √(B x x).re) :=
            mul_le_mul_of_nonneg_left hcoer (Real.sqrt_nonneg _)
        _ = (CK * S.l2Norm F) * √(B x x).re := by ring
    obtain ⟨W₀, ⟨hW₀_eq, _, hW₀_norm⟩, _⟩ :=
      Catlin.Cited.w9Hilbert_riesz_of_firstSlotSesquilinear B hB_add hB_smul hB_symm hB_nonneg
        hB_def hB_complete ℓ (mul_nonneg hCK_pos.le (Real.sqrt_nonneg _)) hℓ_bdd
    let W : PQForm n p (r + 1) := (W₀ : L2G S p (r + 1)).rep
    have hW_dbar : IsWeakDbar S W 0 := (mem_dbarPMap_ker_iff).mp W₀.2.1
    obtain ⟨_, hW_star, hW_ae⟩ := domDbarStar_of_mem_adjoint hq_le W₀.2.2
    refine ⟨W, hW_dbar, hW_star, ?_, ?_, ?_⟩
    · intro ψ hψ_dbar hψ_star
      let ψL : L2G S p (r + 1) := L2G.ofForm ψ hψ_dbar.1
      have hψ_ker : ψL ∈ (dbarPMap S p (r + 1)).ker := (mem_dbarPMap_ker_iff).mpr
        (isWeakDbar_congr_ae (L2G.rep_ofForm hψ_dbar.1).symm Filter.EventuallyEq.rfl hψ_dbar)
      have hψ_adj := mem_adjoint_of_domDbarStar hq_le hψ_star (L2G.rep_ofForm hψ_dbar.1)
      let x : ↥(KSub S p r) := ⟨ψL, hψ_ker, hψ_adj.choose⟩
      have hBx : Catlin.Standard.Calculus.W9Hilbert.firstSlotInner
            (A ⟨(x : L2G S p (r + 1)), x.2.2⟩) (A ⟨(W₀ : L2G S p (r + 1)), W₀.2.2⟩) =
          Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (x : L2G S p (r + 1)) FL :=
        hW₀_eq x
      rw [L2G.firstSlotInner_eq, L2G.firstSlotInner_eq] at hBx
      have hL := l2Inner_congr_ae hψ_adj.choose_spec hW_ae.symm
      have hR := l2Inner_congr_ae (L2G.rep_ofForm hψ_dbar.1) (L2G.rep_ofForm hF.1)
      rw [hL, hR] at hBx
      exact hBx
    · have hdsW : S.l2Norm (S.dbarStar W) = √(B W₀ W₀).re := by
        rw [l2Norm_congr_ae hW_ae, ← L2G.norm_eq]
        exact (h_fs_norm _).symm
      rw [hdsW]
      exact hW₀_norm
    · calc S.l2Norm W ≤ CK * S.l2Norm (S.dbarStar W) := hcoercive W hW_dbar hW_star
        _ ≤ CK * (CK * S.l2Norm F) := by
            have hdsW : S.l2Norm (S.dbarStar W) ≤ CK * S.l2Norm F := by
              rw [l2Norm_congr_ae hW_ae, ← L2G.norm_eq, ← h_fs_norm]
              exact hW₀_norm
            exact mul_le_mul_of_nonneg_left hdsW hCK_pos.le
        _ = CK ^ 2 * S.l2Norm F := by ring
  obtain ⟨W, hW_dbar, hW_star, hW_riesz, hW_dstar_norm, hW_norm⟩ := step3
  -- Step 4: `(ker ∂̄)ᗮ ⊆ ker ∂̄*_g`.
  have step4 :
      ∀ w : PQForm n p q, MemL2Form S w →
        (∀ u : PQForm n p q, IsWeakDbar S u 0 → S.l2Inner w u = 0) →
        IsDbarStar S w 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    intro w hw horth
    let wL : L2G S p (r + 1) := L2G.ofForm w hw
    have hfs : ∀ z : ↥(dbarPMap S p r).domain,
        Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (dbarPMap S p r z) wL =
          Catlin.Standard.Calculus.W9Hilbert.firstSlotInner (z : L2G S p r) 0 := by
      intro z
      have hgz : ((z : L2G S p r), dbarPMap S p r z) ∈ (dbarPMap S p r).graph := by
        rw [LinearPMap.mem_graph_iff]; exact ⟨z, rfl, rfl⟩
      rw [mem_dbarPMap_graph_iff] at hgz
      have hd0 : IsWeakDbar S (dbarPMap S p r z).rep 0 := isWeakDbar_comp_zero hgz
      have h0 : S.l2Inner w (dbarPMap S p r z).rep = 0 := horth _ hd0
      have h1 : S.l2Inner (dbarPMap S p r z).rep w = 0 := by
        rw [S.l2Inner_symm, h0, map_zero]
      rw [L2G.firstSlotInner_eq, l2Inner_congr_ae Filter.EventuallyEq.rfl (L2G.rep_ofForm hw), h1,
        L2G.firstSlotInner_eq, l2Inner_congr_ae Filter.EventuallyEq.rfl L2G.rep_zero,
        S.l2Inner_symm, S.l2Inner_zero_left, map_zero]
    obtain ⟨hx, hxw⟩ := Catlin.Cited.w9Hilbert_adjoint_apply_eq_of_firstSlot (dbarPMap_dense S) hfs
    have hgraph : (wL, (0 : L2G S p r)) ∈ (dbarPMap S p r).adjoint.graph := by
      rw [LinearPMap.mem_graph_iff]
      exact ⟨⟨wL, hx⟩, rfl, hxw⟩
    have hstar : IsDbarStar S (q := r + 1) wL.rep (0 : L2G S p r).rep :=
      (mem_dbarPMap_adjoint_graph_iff hq_le).mp hgraph
    exact isDbarStar_congr_ae (Nat.succ_le_succ (Nat.zero_le r)) (L2G.rep_ofForm hw) L2G.rep_zero hstar
  -- Step 5: Orthogonal projection `P` onto `ker ∂̄`: for `ϕ ∈ DomQ`, `(I - P)ϕ ∈ ker ∂̄*_g`, `Pϕ ∈ K`, `∂̄*_g(Pϕ) = ∂̄*_g ϕ`, `(F, ϕ)_g = (F, Pϕ)_g`.
  have step5 :
      ∀ ϕ ∈ DomQ S p q,
        ∃ Pϕ : PQForm n p q,
          IsWeakDbar S Pϕ 0 ∧
          Pϕ ∈ DomDbarStar S p q ∧
          IsDbarStar S (ϕ - Pϕ) 0 ∧
          (S.dbarStar Pϕ =ᵐ[S.dVg.restrict S.Ω] S.dbarStar ϕ) ∧
          S.l2Inner F ϕ = S.l2Inner F Pϕ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    intro ϕ hϕ
    have hϕ_star : ϕ ∈ DomDbarStar S p (r + 1) := hϕ.2
    have hϕ_l2 : MemL2Form S ϕ := (S.dbarStar_spec hϕ_star).2.1
    let ϕL : L2G S p (r + 1) := L2G.ofForm ϕ hϕ_l2
    let E := (dbarPMap S p (r + 1)).ker
    have hE : IsClosed (E : Set (L2G S p (r + 1))) :=
      Catlin.Cited.w9Hilbert_isClosed_ker (dbarPMap_isClosed S)
    let PL : L2G S p (r + 1) := Catlin.Cited.w9Hilbert_proj E hE ϕL
    refine ⟨PL.rep, (mem_dbarPMap_ker_iff).mp (Catlin.Cited.w9Hilbert_proj_mem E hE ϕL), ?_⟩
    have hsub_star : IsDbarStar S (ϕ - PL.rep) 0 := by
      refine step4 (ϕ - PL.rep)
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hϕ_l2 PL.memL2)
        fun u hu => ?_
      let uL : L2G S p (r + 1) := L2G.ofForm u hu.1
      have huE : uL ∈ E := (mem_dbarPMap_ker_iff).mpr
        (isWeakDbar_congr_ae (L2G.rep_ofForm hu.1).symm Filter.EventuallyEq.rfl hu)
      have horth := Catlin.Cited.w9Hilbert_firstSlotInner_sub_proj_eq_zero E hE ϕL huE
      rw [L2G.firstSlotInner_eq,
        l2Inner_congr_ae ((L2G.rep_sub ϕL PL).trans ((L2G.rep_ofForm hϕ_l2).sub Filter.EventuallyEq.rfl))
          (L2G.rep_ofForm hu.1)] at horth
      exact horth
    have hPϕ_star : IsDbarStar S PL.rep (S.dbarStar ϕ) := by
      have heq_ae : ϕ - (ϕ - PL.rep) =ᵐ[S.dVg.restrict S.Ω] PL.rep :=
        Filter.Eventually.of_forall fun z => by simp [sub_sub_cancel]
      have hsub_ae : S.dbarStar ϕ - 0 =ᵐ[S.dVg.restrict S.Ω] S.dbarStar ϕ :=
        Filter.Eventually.of_forall fun z => by simp [sub_zero]
      exact isDbarStar_congr_ae (Nat.succ_le_succ (Nat.zero_le r)) heq_ae hsub_ae
        (isDbarStar_sub (Nat.succ_le_succ (Nat.zero_le r)) (S.dbarStar_spec hϕ_star) hsub_star)
    have hPϕ_dom : PL.rep ∈ DomDbarStar S p (r + 1) := ⟨_, hPϕ_star⟩
    have hPϕ_ae : S.dbarStar PL.rep =ᵐ[S.dVg.restrict S.Ω] S.dbarStar ϕ :=
      dbarStar_eq_ae_of_isDbarStar (Nat.succ_le_succ (Nat.zero_le r)) hPϕ_star
    have hF_eq : S.l2Inner F ϕ = S.l2Inner F PL.rep := by
      let FL : L2G S p (r + 1) := L2G.ofForm F hF.1
      have hFE : FL ∈ E := (mem_dbarPMap_ker_iff).mpr
        (isWeakDbar_congr_ae (L2G.rep_ofForm hF.1).symm Filter.EventuallyEq.rfl hF)
      have horth := Catlin.Cited.w9Hilbert_firstSlotInner_sub_proj_eq_zero E hE ϕL hFE
      rw [L2G.firstSlotInner_eq,
        l2Inner_congr_ae ((L2G.rep_sub ϕL PL).trans ((L2G.rep_ofForm hϕ_l2).sub Filter.EventuallyEq.rfl))
          (L2G.rep_ofForm hF.1)] at horth
      have hsym : S.l2Inner F (ϕ - PL.rep) = 0 := by
        rw [S.l2Inner_symm, horth, map_zero]
      rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right hF.1 hϕ_l2 PL.memL2] at hsym
      exact sub_eq_zero.mp hsym
    exact ⟨hPϕ_dom, hsub_star, hPϕ_ae, hF_eq⟩
  -- Step 6: Variational identity `(∂̄*_g W, ∂̄*_g ϕ)_g = (F, ϕ)_g` for all `ϕ ∈ DomQ`.
  have step6 :
      ∀ ϕ ∈ DomQ S p q, S.l2Inner (S.dbarStar W) (S.dbarStar ϕ) = S.l2Inner F ϕ := by
    intro ϕ hϕ
    obtain ⟨Pϕ, hP_dbar, hP_star, _, hP_ae, hF_eq⟩ := step5 ϕ hϕ
    rw [l2Inner_congr_ae Filter.EventuallyEq.rfl hP_ae.symm,
      S.l2Inner_symm (S.dbarStar Pϕ) (S.dbarStar W), hW_riesz Pϕ hP_dbar hP_star,
      ← S.l2Inner_symm Pϕ F, hF_eq]
  -- Step 7: `Q₁(W, ϕ) = (F + W, ϕ)_g` for all `ϕ ∈ DomQ`.
  have step7 :
      ∀ ϕ ∈ DomQ S p q, S.Q1 W ϕ = S.l2Inner (F + W) ϕ := by
    intro ϕ hϕ
    have hϕ_l2 : MemL2Form S ϕ := (S.dbarStar_spec hϕ.2).2.1
    unfold Setting.Q1 Setting.Q
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hF.1 hW_dbar.1 hϕ_l2,
      step6 ϕ hϕ]
    have hwdW : S.weakDbar W =ᵐ[S.dVg.restrict S.Ω] 0 := by
      unfold Setting.weakDbar
      split_ifs with h
      · exact isWeakDbar_unique (Classical.choose_spec h) hW_dbar
      · exact Filter.EventuallyEq.rfl
    have hwd0 : S.l2Inner (S.weakDbar W) (S.weakDbar ϕ) = 0 := by
      rw [l2Inner_congr_ae hwdW Filter.EventuallyEq.rfl, S.l2Inner_zero_left]
    rw [hwd0, zero_add]
  -- Step 8: `∂̄ v = F` distributionally on `Ω` for `v = ∂̄*_g W`.
  have step8 : IsWeakDbarPred S (S.dbarStar W) F := by
    classical
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    have h1r : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hW_spec := S.dbarStar_spec hW_star
    have hW_spec' := hW_spec
    obtain ⟨_, _, hW_rest⟩ := hW_spec'
    simp only [h1r, ↓reduceIte] at hW_rest
    refine ⟨hW_rest.1, hF.1, fun I J ψ hψ => ?_⟩
    let ϕ : PQForm n p (r + 1) := testFormFlat S I J ψ
    have hϕ_cd : ContDiff ℝ ∞ ϕ := testFormFlat_contDiff S I J hψ
    have hϕ_cs : HasCompactSupport ϕ := testFormFlat_hasCompactSupport S I J hψ
    have hϕ_ts : tsupport ϕ ⊆ S.Ω := (testFormFlat_tsupport_subset S I J ψ).trans hψ.2.2
    have hϕ_dbar : ϕ ∈ DomDbar S p (r + 1) := step1.2.2.2.2.2 ϕ hϕ_cd hϕ_cs hϕ_ts
    have hϕ_dbarStar : IsDbarStar S ϕ (S.vartheta (q := r + 1) ϕ) :=
      isDbarStar_of_testFn S h1r hq_le hϕ_cd hϕ_cs hϕ_ts
    have hϕ_star_dom : ϕ ∈ DomDbarStar S p (r + 1) := ⟨_, hϕ_dbarStar⟩
    have hϕ_domQ : ϕ ∈ DomQ S p (r + 1) := ⟨hϕ_dbar, hϕ_star_dom⟩
    have hvar := step6 ϕ hϕ_domQ
    have hϕ_star_ae : S.dbarStar ϕ =ᵐ[S.dVg.restrict S.Ω] S.vartheta (q := r + 1) ϕ :=
      dbarStar_eq_ae_of_isDbarStar h1r hϕ_dbarStar
    rw [l2Inner_congr_ae Filter.EventuallyEq.rfl hϕ_star_ae, l2Inner_testFormFlat] at hvar
    have hsum := l2Inner_vartheta_eq_sum S hW_rest.1 hϕ_cd hϕ_cs hϕ_ts
    rcases hsum with ⟨_, _, _, _, hl2_vt⟩
    have hH₀_eq_sf : (fun z => if z ∈ S.Nhd then (S.kappa z : ℂ) • metricSharp (S.G z) (ϕ z) else 0) =
        singleForm I J (fun w => conj (ψ w)) := by
      funext z
      by_cases hzN : z ∈ S.Nhd
      · change (if z ∈ S.Nhd then (S.kappa z : ℂ) • metricSharp (S.G z) (testFormFlat S I J ψ z) else 0) = _
        simp only [hzN, ↓reduceIte]
        change (S.kappa z : ℂ) • metricSharp (S.G z)
            (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) •
              metricFlat (S.G z) (singleForm I J (fun w => conj (ψ w)) z) else 0) = _
        simp only [hzN, ↓reduceIte]
        rw [setting_metricSharp_smul, metricSharp_metricFlat (S.isUnit_det_G hzN),
          smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]
      · have hz_nts : z ∉ tsupport ψ := fun hm => hzN (S.sub_Nhd (hψ.2.2 hm))
        have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
        change (if z ∈ S.Nhd then _ else 0) = _
        simp only [hzN, ↓reduceIte]
        symm
        apply FormFiber.ext
        intro I' J'
        simp [singleForm, hψ0]
    rw [hl2_vt, hH₀_eq_sf] at hvar
    have hterm : ∀ I' : MultiIdx n p,
        -(koszulSign p * ∑ J' : MultiIdx n (r + 1), ∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff (S.dbarStar W) I' (MultiIdx.erase J' k.1 k.2) z *
              dzbar k.1 (fun w => conj (PQForm.coeff (singleForm I J (fun w => conj (ψ w))) I' J' w)) z) =
          if I' = I then
            -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              ∫ z in S.Ω, PQForm.coeff (S.dbarStar W) I (MultiIdx.erase J k.1 k.2) z *
                dzbar k.1 ψ z)
          else 0 := by
      intro I'
      by_cases hI : I' = I
      · subst hI
        simp only [↓reduceIte]
        congr 2
        rw [Finset.sum_eq_single J]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have heq_f : (fun w => conj (PQForm.coeff (singleForm I' J (fun w => conj (ψ w))) I' J w)) =
              ψ := by
            funext w
            simp [singleForm]
          rw [heq_f]
        · intro J' _ hJ'
          refine Finset.sum_eq_zero fun k _ => ?_
          have heq_f : (fun w => conj (PQForm.coeff (singleForm I' J (fun w => conj (ψ w))) I' J' w)) =
              0 := by
            funext w
            simp [singleForm, hJ']
          have hdz0 : ∀ z, dzbar k.1 (0 : Cn n → ℂ) z = 0 := fun z => by
            dsimp only [dzbar, dzDir]; simp
          rw [heq_f]
          simp [hdz0]
        · intro hJ; exact False.elim (hJ (Finset.mem_univ J))
      · simp only [hI, ↓reduceIte]
        have h0 : (∑ J' : MultiIdx n (r + 1), ∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff (S.dbarStar W) I' (MultiIdx.erase J' k.1 k.2) z *
              dzbar k.1 (fun w => conj (PQForm.coeff (singleForm I J (fun w => conj (ψ w))) I' J' w)) z) =
            0 := by
          refine Finset.sum_eq_zero fun J' _ => Finset.sum_eq_zero fun k _ => ?_
          have heq_f : (fun w => conj (PQForm.coeff (singleForm I J (fun w => conj (ψ w))) I' J' w)) =
              0 := by
            funext w
            simp [singleForm, hI]
          have hdz0 : ∀ z, dzbar k.1 (0 : Cn n → ℂ) z = 0 := fun z => by
            dsimp only [dzbar, dzDir]; simp
          rw [heq_f]
          simp [hdz0]
        rw [h0, mul_zero, neg_zero]
    have hvar2 : (∑ I' : MultiIdx n p, if I' = I then
          -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff (S.dbarStar W) I (MultiIdx.erase J k.1 k.2) z *
              dzbar k.1 ψ z)
        else 0) = ∫ z in S.Ω, PQForm.coeff F I J z * ψ z :=
      (Finset.sum_congr rfl fun I' _ => (hterm I').symm).trans hvar
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hvar2
    exact hvar2.symm
  -- Step 9: `ϑ_g v = 0` distributionally on `Ω` for `v = ∂̄*_g W`.
  have step9 : IsWeakVartheta S (S.dbarStar W) 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq_pos)
    have h1r : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hW_spec := S.dbarStar_spec hW_star
    have hW_spec' := hW_spec
    obtain ⟨_, _, hW_rest⟩ := hW_spec'
    simp only [h1r, ↓reduceIte] at hW_rest
    intro ϕ hϕ_cd hϕ_cs hϕ_ts
    rcases r with _ | m
    · have h0 : S.dbarPred (q := 0) ϕ = 0 := by
        unfold Setting.dbarPred
        funext z
        apply FormFiber.ext
        intro I J
        change koszulSign p * ∑ x ∈ J.1.attach, wedgeSign J.1 x.1 *
            dzbarLim S.Ω x.1 (PQForm.coeff ϕ I (MultiIdx.erasePred J x.1 x.2)) z = 0
        have hJ0 : (J : Finset (Fin n)) = ∅ := Finset.card_eq_zero.mp J.2
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
        exact False.elim (Finset.notMem_empty x.1 (hJ0 ▸ x.2))
      rw [h0, S.l2Inner_zero_left, S.l2Inner_zero_right]
    · have hsm : C87.SmoothOnClosure S.Ω ϕ :=
        ⟨Set.univ, ϕ, isOpen_univ, Set.subset_univ _, hϕ_cd.contDiffOn, fun _ _ => rfl⟩
      have hϕ_dbar : IsWeakDbar S ϕ (S.dbar ϕ) :=
        (Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure S hsm).1
      have h0 : IsWeakDbarPred (q := m + 1 + 1) S (S.dbar ϕ) 0 := isWeakDbar_comp_zero hϕ_dbar
      have hpair := hW_rest.2 (S.dbar ϕ) 0 h0
      rw [S.l2Inner_zero_left] at hpair
      change S.l2Inner (S.dbar ϕ) (S.dbarStar W) = S.l2Inner ϕ 0
      rw [← hpair, S.l2Inner_zero_right]
  -- Step 10: If `F ∈ C^∞(Ω)`, interior elliptic regularity gives a `C^∞(Ω)` representative `v` satisfying the pointwise equations.
  have step10 :
      ContDiffOn ℝ ∞ F S.Ω →
        ∃ v : PQForm n p (q - 1),
          (v =ᵐ[S.dVg.restrict S.Ω] S.dbarStar W) ∧
          IsDbarStar S W v ∧
          (∀ ϕ ∈ DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ) ∧
          ContDiffOn ℝ ∞ v S.Ω ∧
          ∀ z ∈ S.Ω, S.dbarPred v z = F z ∧ S.vartheta v z = 0 :=
    Catlin.Cited.w9Elliptic_of_dbarNeumann S hq_pos hW_star step6 step8 step9
  exact ⟨W, hW_dbar, hW_star, step6, hW_norm, step7, step8, step9, step10⟩

end Catlin.C83.W9

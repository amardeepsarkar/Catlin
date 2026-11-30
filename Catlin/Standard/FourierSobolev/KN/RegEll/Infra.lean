import Catlin.Standard.FourierSobolev.KN.RegEll.Defs
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.Standard.Calculus.W9Hilbert
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.FourierSobolev.KN.CommutatorSymbol
import CConvexGromov.Standard.KohnNirenberg.K13H1
import CConvexGromov.Standard.KohnNirenberg.Cover
import Catlin.Standard.Algebra.GramSchmidt
import Catlin.Standard.Calculus.RegularValue

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Infra

Verified infrastructure for regularized elliptic estimates, made public so that the
`RegEll/*` sub-files can share it: measure equivalence, the Hilbert space `L2G` of `L²(Ω, dV_g)`
classes, `Q₁` bilinear algebra, weak `∂̄`/`ϑ`/coordinate-derivative closure lemmas, `C^∞(Ω̄)` algebra,
real cutoffs, and basic facts on the `H¹`-graph closure `InSmoothH1Closure` (`st-p10-kn-regEllSplit`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section L2GAndWeakInfra

/-! ### Measure equivalence, `L2G`, `Q₁` bilinear algebra, and weak operators -/

lemma dVg_restrict_ac_volume {n : ℕ} (S : C83.W9.Setting n) :
    S.dVg.restrict S.Ω ≪ MeasureTheory.volume.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.metricMeasure_restrict_ac_volume S.isOpen_Ω S.kappa

lemma volume_restrict_ac_dVg {n : ℕ} (S : C83.W9.Setting n) :
    MeasureTheory.volume.restrict S.Ω ≪ S.dVg.restrict S.Ω :=
  Catlin.Standard.DbarTheory.W9Friedrichs.volume_restrict_ac_metricMeasure S.isOpen_Ω
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))

lemma exists_fiberNormSq_bounds {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
        c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂ * ‖f‖ ^ 2 := by
  simpa [C83.W9.Setting.fiberNormSq] using
    Catlin.Standard.DbarTheory.W9Friedrichs.exists_fiberMetricNormSq_kappa_equiv
      S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd S.smooth_G S.posDef_G
      (κ := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => zero_lt_one) p q

lemma memL2Form_iff_memLp {n p q : ℕ} (S : C83.W9.Setting n) {u : PQForm n p q} :
    C83.W9.MemL2Form S u ↔ MeasureTheory.MemLp u 2 (S.dVg.restrict S.Ω) := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_fiberNormSq_bounds S p q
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
    obtain ⟨κ₀, _, hκ₀, _, hκ_ge⟩ := W9KohnNirenberg.kappa_bounds_closure S
    have hsq_vol : MeasureTheory.IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω MeasureTheory.volume := by
      refine (hκ_int.const_mul κ₀⁻¹).mono' (hu_m_vol.norm.pow 2) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hkz := (hκ_ge z (subset_closure hz)).1
      calc ‖u z‖ ^ 2 = κ₀⁻¹ * (κ₀ * ‖u z‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hκ₀.ne', one_mul]
        _ ≤ κ₀⁻¹ * (S.kappa z * ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkz (sq_nonneg _))
              (inv_nonneg.mpr hκ₀.le)
    exact (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mpr
      ⟨hu_m_vol, hsq_vol⟩

lemma memL2Form_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) (hu : C83.W9.MemL2Form S u) : C83.W9.MemL2Form S v := by
  rw [memL2Form_iff_memLp S] at hu ⊢
  exact hu.ae_eq huv

lemma l2Inner_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ v₁ v₂ : PQForm n p q}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hv : v₁ =ᵐ[S.dVg.restrict S.Ω] v₂) :
    S.l2Inner u₁ v₁ = S.l2Inner u₂ v₂ := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hu, hv] with z hzu hzv
  rw [hzu, hzv]

lemma l2NormSq_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) : S.l2NormSq u = S.l2NormSq v := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [huv] with z hz
  rw [hz]

lemma l2Norm_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (huv : u =ᵐ[S.dVg.restrict S.Ω] v) : S.l2Norm u = S.l2Norm v :=
  congrArg Real.sqrt (l2NormSq_congr_ae huv)

lemma l2Inner_self_re {n p q : ℕ} {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hu hu)).symm

lemma l2Inner_cauchySchwarz_re {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    |(S.l2Inner u v).re| ≤ S.l2Norm u * S.l2Norm v := by
  refine (Complex.abs_re_le_norm (S.l2Inner u v)).trans ?_
  rw [C83.W9.Setting.l2Norm, C83.W9.Setting.l2Norm, ← Real.sqrt_mul (S.l2NormSq_nonneg u)]
  exact Real.le_sqrt_of_sq_le (Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hu hv)

structure L2G {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) where
  toLp : MeasureTheory.Lp (FormFiber n p q) 2 (S.dVg.restrict S.Ω)

noncomputable def L2G.rep {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) : PQForm n p q :=
  (x.toLp : Cn n → FormFiber n p q)

lemma L2G.memL2 {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) :
    C83.W9.MemL2Form S x.rep :=
  (memL2Form_iff_memLp S).mpr (MeasureTheory.Lp.memLp x.toLp)

noncomputable def L2G.ofForm {n p q : ℕ} {S : C83.W9.Setting n} (u : PQForm n p q)
    (hu : C83.W9.MemL2Form S u) : L2G S p q :=
  ⟨((memL2Form_iff_memLp S).mp hu).toLp u⟩

lemma L2G.rep_ofForm {n p q : ℕ} {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : (L2G.ofForm u hu).rep =ᵐ[S.dVg.restrict S.Ω] u :=
  MeasureTheory.MemLp.coeFn_toLp ((memL2Form_iff_memLp S).mp hu)

lemma L2G.eq_of_rep_ae {n p q : ℕ} {S : C83.W9.Setting n} {x y : L2G S p q}
    (h : x.rep =ᵐ[S.dVg.restrict S.Ω] y.rep) : x = y := by
  cases x
  cases y
  congr 1
  exact MeasureTheory.Lp.ext h

noncomputable instance instAddCommGroupL2G {n p q : ℕ} (S : C83.W9.Setting n) :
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

noncomputable instance instModuleL2G {n p q : ℕ} (S : C83.W9.Setting n) :
    Module ℂ (L2G S p q) where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := congrArg L2G.mk (one_smul ℂ x.toLp)
  mul_smul c d x := congrArg L2G.mk (mul_smul c d x.toLp)
  smul_zero c := congrArg L2G.mk (smul_zero c)
  smul_add c x y := congrArg L2G.mk (smul_add c x.toLp y.toLp)
  add_smul c d x := congrArg L2G.mk (add_smul c d x.toLp)
  zero_smul x := congrArg L2G.mk (zero_smul ℂ x.toLp)

lemma L2G.toLp_sub {n p q : ℕ} {S : C83.W9.Setting n} (x y : L2G S p q) :
    (x - y).toLp = x.toLp - y.toLp := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

lemma L2G.rep_zero {n p q : ℕ} {S : C83.W9.Setting n} :
    (0 : L2G S p q).rep =ᵐ[S.dVg.restrict S.Ω] 0 :=
  MeasureTheory.Lp.coeFn_zero _ 2 _

lemma L2G.rep_add {n p q : ℕ} {S : C83.W9.Setting n} (x y : L2G S p q) :
    (x + y).rep =ᵐ[S.dVg.restrict S.Ω] x.rep + y.rep :=
  MeasureTheory.Lp.coeFn_add x.toLp y.toLp

lemma L2G.rep_sub {n p q : ℕ} {S : C83.W9.Setting n} (x y : L2G S p q) :
    (x - y).rep =ᵐ[S.dVg.restrict S.Ω] x.rep - y.rep := by
  rw [L2G.rep, L2G.toLp_sub]
  exact MeasureTheory.Lp.coeFn_sub x.toLp y.toLp

lemma L2G.rep_smul {n p q : ℕ} {S : C83.W9.Setting n} (c : ℂ) (x : L2G S p q) :
    (c • x).rep =ᵐ[S.dVg.restrict S.Ω] c • x.rep :=
  MeasureTheory.Lp.coeFn_smul c x.toLp

noncomputable def l2gB {n p q : ℕ} {S : C83.W9.Setting n} (x y : L2G S p q) : ℂ :=
  S.l2Inner x.rep y.rep

lemma l2gB_def {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) (h : l2gB x x = 0) :
    x = 0 := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_fiberNormSq_bounds S p q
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
noncomputable def l2gCore {n p q : ℕ} (S : C83.W9.Setting n) :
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

noncomputable instance instNormedAddCommGroupL2G {n p q : ℕ} (S : C83.W9.Setting n) :
    NormedAddCommGroup (L2G S p q) :=
  letI : InnerProductSpace.Core ℂ (L2G S p q) := l2gCore S
  letI : Norm (L2G S p q) := InnerProductSpace.Core.toNorm
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (E := L2G S p q) (l2gCore S).toNormedSpaceCore

noncomputable instance instInnerProductSpaceL2G {n p q : ℕ} (S : C83.W9.Setting n) :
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

lemma L2G.norm_eq {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) :
    ‖x‖ = S.l2Norm x.rep := by
  change √(S.l2Inner x.rep x.rep).re = Real.sqrt (S.l2NormSq x.rep)
  rw [l2Inner_self_re x.memL2]

lemma L2G.norm_sq_eq {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) :
    ‖x‖ ^ 2 = S.l2NormSq x.rep := by
  rw [L2G.norm_eq, C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg x.rep)]

lemma L2G.norm_lp_sq {n p q : ℕ} {S : C83.W9.Setting n} (x : L2G S p q) :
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

lemma L2G.norm_equiv_lp {n p q : ℕ} (S : C83.W9.Setting n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : L2G S p q,
      c₁ * ‖x.toLp‖ ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ c₂ * ‖x.toLp‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_fiberNormSq_bounds S p q
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun x => ?_⟩
  rw [L2G.norm_eq, L2G.norm_lp_sq, C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg x.rep)]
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

instance instCompleteSpaceL2G {n p q : ℕ} (S : C83.W9.Setting n) :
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

noncomputable def singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) : PQForm n p q :=
  open Classical in
  fun z => FormFiber.ofCoeff fun I J => if I = I₀ ∧ J = J₀ then f z else 0

lemma contDiff_singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (singleForm I₀ J₀ f) := by
  classical
  have hpi : ContDiff ℝ ∞ (fun z IJ => (singleForm I₀ J₀ f z).ofLp IJ) := by
    refine contDiff_pi.mpr fun ⟨I, J⟩ => ?_
    change ContDiff ℝ ∞ fun z => if I = I₀ ∧ J = J₀ then f z else 0
    by_cases h : I = I₀ ∧ J = J₀
    · simp [h, hf]
    · simp [h]; exact contDiff_const
  exact ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : FormIdx n p q => ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hpi

lemma orthoInner_singleForm {n p q : ℕ} (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (f : Cn n → ℂ) (u : FormFiber n p q) (z : Cn n) :
    C87.orthoInner u (singleForm I₀ J₀ f z) = FormFiber.coeff u I₀ J₀ * conj (f z) := by
  classical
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

lemma orthoInner_smul_right_real {n p q : ℕ} (r : ℝ) (f h : FormFiber n p q) :
    C87.orthoInner f ((r : ℂ) • h) = (r : ℂ) * C87.orthoInner f h := by
  unfold C87.orthoInner
  simp only [FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

lemma setting_metricSharp_smul {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (h : FormFiber n p q) :
    C83.W9.metricSharp G (c • h) = c • C83.W9.metricSharp G h := by
  apply FormFiber.ext
  intro I J
  simp [C83.W9.metricSharp, C87.exteriorMap, Finset.mul_sum, mul_left_comm, mul_comm]

lemma contDiffOn_metricFlat {n p q : ℕ} (S : C83.W9.Setting n) {u : PQForm n p q}
    (hu : ContDiffOn ℝ ∞ u S.Nhd) :
    ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (u z)) S.Nhd := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I K
  have hcoeff : PQForm.coeff (fun z => C83.W9.metricFlat (S.G z) (u z)) I K =
      fun z => ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n q,
        PQForm.coeff u I' K' z *
          (((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K'.toTuple K.toTuple).det) := by
    funext z
    simp only [PQForm.coeff_apply, C83.W9.metricFlat, C87.exteriorMap, FormFiber.ofLp_ofCoeff,
      FormFiber.coeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun K' _ => mul_assoc _ _ _
  rw [hcoeff]
  refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K' _ => ?_
  have huI'K' : ContDiffOn ℝ ∞ (PQForm.coeff u I' K') S.Nhd :=
    (PQForm.contDiffOn_iff_coeff u S.Nhd).mp hu I' K'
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

open Classical in
lemma contDiff_of_contDiffOn_Nhd_tsupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : C83.W9.Setting n)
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
noncomputable def testFormFlat {n p q : ℕ} (S : C83.W9.Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ψ : Cn n → ℂ) : PQForm n p q :=
  let H₀ := singleForm I₀ J₀ (fun z => conj (ψ z))
  fun z => if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (H₀ z) else 0

open Classical in
lemma testFormFlat_contDiff {n p q : ℕ} (S : C83.W9.Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) {ψ : Cn n → ℂ} (hψ : C87.IsTestFnOn S.Ω ψ) :
    ContDiff ℝ ∞ (testFormFlat S I₀ J₀ ψ) := by
  let H₀ := singleForm I₀ J₀ (fun z => conj (ψ z))
  have hH₀_cd : ContDiff ℝ ∞ H₀ :=
    contDiff_singleForm I₀ J₀ (Complex.conjCLE.contDiff.comp hψ.1)
  have hκ_c : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
  have hκ_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) S.Nhd :=
    hκ_c.inv fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos hz).ne'
  have hmf : ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (H₀ z)) S.Nhd :=
    contDiffOn_metricFlat S hH₀_cd.contDiffOn
  refine contDiff_of_contDiffOn_Nhd_tsupport S (isClosed_tsupport ψ) hψ.2.2 (hκ_inv.smul hmf) ?_
  intro z hzn
  have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzn
  have hH₀0 : H₀ z = 0 := by
    apply FormFiber.ext
    intro I J
    simp [H₀, singleForm, hψ0]
  change ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (H₀ z) = 0
  rw [hH₀0, C83.W9.metricFlat_zero, smul_zero]

lemma l2Inner_eq_setIntegral_orthoInner {n p q : ℕ} (S : C83.W9.Setting n)
    (u w : PQForm n p q) :
    S.l2Inner u w =
      ∫ z in S.Ω, C87.orthoInner (u z) ((S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (w z)) := by
  unfold C83.W9.Setting.l2Inner C83.W9.Setting.fiberInner
  rw [show S.dVg = Catlin.Standard.DbarTheory.W9Friedrichs.metricMeasure S.kappa from rfl,
    Catlin.Standard.DbarTheory.W9Friedrichs.setIntegral_metricMeasure_eq
      S.isOpen_Ω S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
    Complex.real_smul, ← orthoInner_smul_right_real]

open Classical in
lemma l2Inner_testFormFlat {n p q : ℕ} (S : C83.W9.Setting n)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ψ : Cn n → ℂ) (f : PQForm n p q) :
    S.l2Inner f (testFormFlat S I₀ J₀ ψ) = ∫ z in S.Ω, PQForm.coeff f I₀ J₀ z * ψ z := by
  rw [l2Inner_eq_setIntegral_orthoInner]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  have hzN : z ∈ S.Nhd := S.sub_Nhd hz
  have hsh : (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (testFormFlat S I₀ J₀ ψ z) =
      singleForm I₀ J₀ (fun w => conj (ψ w)) z := by
    change (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z)
        (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) •
          C83.W9.metricFlat (S.G z) (singleForm I₀ J₀ (fun w => conj (ψ w)) z) else 0) = _
    simp only [hzN, ↓reduceIte]
    rw [setting_metricSharp_smul, C83.W9.metricSharp_metricFlat (S.isUnit_det_G hzN),
      smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]
  rw [hsh, orthoInner_singleForm, Complex.conj_conj]
  rfl

lemma integrableOn_coeff_mul_testFn {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) (I : MultiIdx n p) (K : MultiIdx n q)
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

lemma isTestFnOn_dzbar {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) (k : Fin n) : C87.IsTestFnOn Ω (dzbar k f) := by
  have hfn : dzbar k f = CConvexGromov.dbarPartial k f :=
    funext fun z => dzbar_eq_dbarPartial k f z
  rw [hfn]
  exact ⟨CConvexGromov.contDiff_dbarPartial hf.1 (by simp) k,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.1,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.2⟩

lemma isTestFnOn_fderiv_apply {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) (v : Cn n) :
    C87.IsTestFnOn Ω (fun z => fderiv ℝ f z v) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_, ?_⟩
  · exact hf.2.1.fderiv_apply ℝ v
  · refine (closure_minimal ?_ (isClosed_tsupport f)).trans hf.2.2
    intro z hz
    by_contra hnot
    have hev : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hz (by simp [hev.fderiv_eq])

lemma ae_eq_zero_of_l2Inner_testFormFlat {n p q : ℕ} {S : C83.W9.Setting n}
    {f : PQForm n p q} (hf : C83.W9.MemL2Form S f)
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

/-! ### `IsWeakDbar`, `IsDbarStar`, and `Q₁` sesquilinear/limit API -/

lemma isWeakDbar_zero {n p q : ℕ} (S : C83.W9.Setting n) :
    C83.W9.IsWeakDbar S (0 : PQForm n p q) 0 := by
  refine ⟨C83.W9.MemL2Form.zero S, C83.W9.MemL2Form.zero S, fun _ _ _ _ => by simp⟩

lemma isWeakDbar_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hg : g₁ =ᵐ[S.dVg.restrict S.Ω] g₂)
    (h : C83.W9.IsWeakDbar S u₁ g₁) : C83.W9.IsWeakDbar S u₂ g₂ := by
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

lemma isWeakDbar_add {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : C83.W9.IsWeakDbar S u₁ g₁) (h₂ : C83.W9.IsWeakDbar S u₂ g₂) :
    C83.W9.IsWeakDbar S (u₁ + u₂) (g₁ + g₂) := by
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

lemma isWeakDbar_smul {n p q : ℕ} {S : C83.W9.Setting n} (c : ℂ) {u : PQForm n p q}
    {g : PQForm n p (q + 1)} (h : C83.W9.IsWeakDbar S u g) :
    C83.W9.IsWeakDbar S (c • u) (c • g) := by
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

lemma isWeakDbar_sub {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : C83.W9.IsWeakDbar S u₁ g₁) (h₂ : C83.W9.IsWeakDbar S u₂ g₂) :
    C83.W9.IsWeakDbar S (u₁ - u₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ g₂]
  exact isWeakDbar_add h₁ (isWeakDbar_smul (-1) h₂)

lemma isWeakDbar_unique {n p q : ℕ} {S : C83.W9.Setting n} {u : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)} (h₁ : C83.W9.IsWeakDbar S u g₁) (h₂ : C83.W9.IsWeakDbar S u g₂) :
    g₁ =ᵐ[S.dVg.restrict S.Ω] g₂ :=
  W9KohnNirenberg.isWeakDbar_unique_ae h₁ h₂

lemma weakDbar_eq_ae_of_isWeakDbar {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} {g : PQForm n p (q + 1)} (h : C83.W9.IsWeakDbar S u g) :
    S.weakDbar u =ᵐ[S.dVg.restrict S.Ω] g :=
  isWeakDbar_unique (S.weakDbar_spec ⟨g, h⟩) h

lemma isWeakDbar_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {u_k : ℕ → PQForm n p q} {g_k : ℕ → PQForm n p (q + 1)}
    {u : PQForm n p q} {g : PQForm n p (q + 1)}
    (h_mem : ∀ m, C83.W9.IsWeakDbar S (u_k m) (g_k m))
    (hu : C83.W9.MemL2Form S u) (hg : C83.W9.MemL2Form S g)
    (hlim_u : Filter.Tendsto (fun m => S.l2Norm (u_k m - u)) Filter.atTop (𝓝 0))
    (hlim_g : Filter.Tendsto (fun m => S.l2Norm (g_k m - g)) Filter.atTop (𝓝 0)) :
    C83.W9.IsWeakDbar S u g := by
  have hlim_u_sq : Filter.Tendsto (fun m => S.l2NormSq (u_k m - u)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_u.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (u_k m - u))]
  have hlim_g_sq : Filter.Tendsto (fun m => S.l2NormSq (g_k m - g)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_g.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (g_k m - g))]
  refine ⟨hu, hg, fun I J ψ hψ => ?_⟩
  let ϕL := testFormFlat S I J ψ
  have hϕL_l2 : C83.W9.MemL2Form S ϕL :=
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
    have hϕk_l2 : C83.W9.MemL2Form S ϕk :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
        (testFormFlat_contDiff S I (MultiIdx.erase J k.1 k.2) hdz).continuous
    simp_rw [← l2Inner_testFormFlat S I (MultiIdx.erase J k.1 k.2) (dzbar k.1 ψ)]
    exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
      (fun m => (h_mem m).1) hu hϕk_l2 hlim_u_sq
  exact tendsto_nhds_unique htL (htR.congr fun m => ((h_mem m).2.2 I J ψ hψ).symm)

lemma isDbarStar_zero {n p q : ℕ} (S : C83.W9.Setting n) (hq_le : q ≤ n) :
    C83.W9.IsDbarStar S (0 : PQForm n p q) 0 := by
  refine ⟨hq_le, C83.W9.MemL2Form.zero S, ?_⟩
  split_ifs
  · exact ⟨C83.W9.MemL2Form.zero S, fun _ _ _ => by simp⟩
  · rfl

lemma isDbarStar_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hw : w₁ =ᵐ[S.dVg.restrict S.Ω] w₂)
    (h : C83.W9.IsDbarStar S u₁ w₁) : C83.W9.IsDbarStar S u₂ w₂ := by
  obtain ⟨hqn, hu1, hrest⟩ := h
  simp only [hq_pos, ↓reduceIte] at hrest
  refine ⟨hqn, memL2Form_congr_ae hu hu1, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨memL2Form_congr_ae hw hrest.1, fun v g hvg => ?_⟩
  rw [← l2Inner_congr_ae Filter.EventuallyEq.rfl hu,
    ← l2Inner_congr_ae Filter.EventuallyEq.rfl hw]
  exact hrest.2 v g hvg

lemma isDbarStar_add {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : C83.W9.IsDbarStar S u₁ w₁) (h₂ : C83.W9.IsDbarStar S u₂ w₂) :
    C83.W9.IsDbarStar S (u₁ + u₂) (w₁ + w₂) := by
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

lemma isDbarStar_smul {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q)
    (c : ℂ) {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (h : C83.W9.IsDbarStar S u w) : C83.W9.IsDbarStar S (c • u) (c • w) := by
  obtain ⟨hqn, hu, hrest⟩ := h
  simp only [hq_pos, ↓reduceIte] at hrest
  refine ⟨hqn, Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c hu, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c hrest.1,
    fun v g hvg => ?_⟩
  rw [S.l2Inner_smul_right, S.l2Inner_smul_right, hrest.2 v g hvg]

lemma isDbarStar_sub {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : C83.W9.IsDbarStar S u₁ w₁) (h₂ : C83.W9.IsDbarStar S u₂ w₂) :
    C83.W9.IsDbarStar S (u₁ - u₂) (w₁ - w₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ w₂]
  exact isDbarStar_add hq_pos h₁ (isDbarStar_smul hq_pos (-1) h₂)

lemma dbarStar_eq_ae_of_isDbarStar {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} {w : PQForm n p (q - 1)} (h : C83.W9.IsDbarStar S u w) :
    S.dbarStar u =ᵐ[S.dVg.restrict S.Ω] w :=
  W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec ⟨w, h⟩) h

lemma isDbarStar_tendsto {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q) (hqn : q ≤ n)
    {u_k : ℕ → PQForm n p q} {w_k : ℕ → PQForm n p (q - 1)}
    {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (h_mem : ∀ m, C83.W9.IsDbarStar S (u_k m) (w_k m))
    (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w)
    (hlim_u : Filter.Tendsto (fun m => S.l2Norm (u_k m - u)) Filter.atTop (𝓝 0))
    (hlim_w : Filter.Tendsto (fun m => S.l2Norm (w_k m - w)) Filter.atTop (𝓝 0)) :
    C83.W9.IsDbarStar S u w := by
  have hlim_u_sq : Filter.Tendsto (fun m => S.l2NormSq (u_k m - u)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_u.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (u_k m - u))]
  have hlim_w_sq : Filter.Tendsto (fun m => S.l2NormSq (w_k m - w)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_w.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (w_k m - w))]
  refine ⟨hqn, hu, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨hw, fun v g hvg => ?_⟩
  have hw_mem : ∀ m, C83.W9.MemL2Form S (w_k m) := fun m => by
    have hrest := (h_mem m).2.2
    simp only [hq_pos, ↓reduceIte] at hrest
    exact hrest.1
  have htL : Filter.Tendsto (fun m => S.l2Inner g (u_k m)) Filter.atTop (𝓝 (S.l2Inner g u)) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
      hvg.2.1 hu (fun m => (h_mem m).2.1) hlim_u_sq
  have htR : Filter.Tendsto (fun m => S.l2Inner v (w_k m)) Filter.atTop (𝓝 (S.l2Inner v w)) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
      hvg.1 hw hw_mem hlim_w_sq
  refine tendsto_nhds_unique htL (htR.congr fun m => ?_)
  have hrest := (h_mem m).2.2
  simp only [hq_pos, ↓reduceIte] at hrest
  exact (hrest.2 v g hvg).symm

lemma memL2Form_weakDbar_of_domQ {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) :
    C83.W9.MemL2Form S u ∧ C83.W9.MemL2Form S (S.weakDbar u) ∧
      C83.W9.MemL2Form S (S.dbarStar u) := by
  have hdb := S.weakDbar_spec hu.1
  have hds := S.dbarStar_spec hu.2
  by_cases hq : 1 ≤ q
  · have hrest := hds.2.2
    simp only [hq, ↓reduceIte] at hrest
    exact ⟨hdb.1, hdb.2.1, hrest.1⟩
  · have hds0 : S.dbarStar u = 0 := by
      have hrest := hds.2.2
      simp only [hq, ↓reduceIte] at hrest
      exact hrest
    rw [hds0]
    exact ⟨hdb.1, hdb.2.1, C83.W9.MemL2Form.zero S⟩

lemma weakDbar_add_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomDbar S p q) (h₂ : u₂ ∈ C83.W9.DomDbar S p q) :
    S.weakDbar (u₁ + u₂) =ᵐ[S.dVg.restrict S.Ω] S.weakDbar u₁ + S.weakDbar u₂ :=
  weakDbar_eq_ae_of_isWeakDbar (isWeakDbar_add (S.weakDbar_spec h₁) (S.weakDbar_spec h₂))

lemma weakDbar_sub_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomDbar S p q) (h₂ : u₂ ∈ C83.W9.DomDbar S p q) :
    S.weakDbar (u₁ - u₂) =ᵐ[S.dVg.restrict S.Ω] S.weakDbar u₁ - S.weakDbar u₂ :=
  weakDbar_eq_ae_of_isWeakDbar (isWeakDbar_sub (S.weakDbar_spec h₁) (S.weakDbar_spec h₂))

lemma weakDbar_smul_ae {n p q : ℕ} {S : C83.W9.Setting n} (c : ℂ)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomDbar S p q) :
    S.weakDbar (c • u) =ᵐ[S.dVg.restrict S.Ω] c • S.weakDbar u :=
  weakDbar_eq_ae_of_isWeakDbar (isWeakDbar_smul c (S.weakDbar_spec hu))

lemma dbarStar_add_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomDbarStar S p q)
    (h₂ : u₂ ∈ C83.W9.DomDbarStar S p q) :
    S.dbarStar (u₁ + u₂) =ᵐ[S.dVg.restrict S.Ω] S.dbarStar u₁ + S.dbarStar u₂ :=
  dbarStar_eq_ae_of_isDbarStar (isDbarStar_add hq (S.dbarStar_spec h₁) (S.dbarStar_spec h₂))

lemma dbarStar_sub_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomDbarStar S p q)
    (h₂ : u₂ ∈ C83.W9.DomDbarStar S p q) :
    S.dbarStar (u₁ - u₂) =ᵐ[S.dVg.restrict S.Ω] S.dbarStar u₁ - S.dbarStar u₂ :=
  dbarStar_eq_ae_of_isDbarStar (isDbarStar_sub hq (S.dbarStar_spec h₁) (S.dbarStar_spec h₂))

lemma dbarStar_smul_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q) (c : ℂ)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomDbarStar S p q) :
    S.dbarStar (c • u) =ᵐ[S.dVg.restrict S.Ω] c • S.dbarStar u :=
  dbarStar_eq_ae_of_isDbarStar (isDbarStar_smul hq c (S.dbarStar_spec hu))

lemma weakDbar_congr_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : u₁ ∈ C83.W9.DomDbar S p q) :
    S.weakDbar u₁ =ᵐ[S.dVg.restrict S.Ω] S.weakDbar u₂ := by
  have h₂ : u₂ ∈ C83.W9.DomDbar S p q :=
    ⟨S.weakDbar u₁, isWeakDbar_congr_ae hu Filter.EventuallyEq.rfl (S.weakDbar_spec h₁)⟩
  exact isWeakDbar_unique (S.weakDbar_spec h₁)
    (isWeakDbar_congr_ae hu.symm Filter.EventuallyEq.rfl (S.weakDbar_spec h₂))

lemma dbarStar_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : u₁ ∈ C83.W9.DomDbarStar S p q) :
    S.dbarStar u₁ =ᵐ[S.dVg.restrict S.Ω] S.dbarStar u₂ := by
  have h₂ : u₂ ∈ C83.W9.DomDbarStar S p q :=
    ⟨S.dbarStar u₁, isDbarStar_congr_ae hq hu Filter.EventuallyEq.rfl (S.dbarStar_spec h₁)⟩
  exact W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec h₁)
    (isDbarStar_congr_ae hq hu.symm Filter.EventuallyEq.rfl (S.dbarStar_spec h₂))

lemma mem_domQ_add {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomQ S p q) (h₂ : u₂ ∈ C83.W9.DomQ S p q) :
    u₁ + u₂ ∈ C83.W9.DomQ S p q :=
  ⟨⟨_, isWeakDbar_add (S.weakDbar_spec h₁.1) (S.weakDbar_spec h₂.1)⟩,
   ⟨_, isDbarStar_add hq (S.dbarStar_spec h₁.2) (S.dbarStar_spec h₂.2)⟩⟩

lemma mem_domQ_smul {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q) (c : ℂ)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) :
    c • u ∈ C83.W9.DomQ S p q :=
  ⟨⟨_, isWeakDbar_smul c (S.weakDbar_spec hu.1)⟩,
   ⟨_, isDbarStar_smul hq c (S.dbarStar_spec hu.2)⟩⟩

lemma mem_domQ_sub {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomQ S p q) (h₂ : u₂ ∈ C83.W9.DomQ S p q) :
    u₁ - u₂ ∈ C83.W9.DomQ S p q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ u₂]
  exact mem_domQ_add hq h₁ (mem_domQ_smul hq (-1) h₂)

lemma Q1_self_re {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) :
    (S.Q1 u u).re = S.Q1Diag u := by
  obtain ⟨hu_l2, hdb_l2, hds_l2⟩ := memL2Form_weakDbar_of_domQ hu
  simp only [C83.W9.Setting.Q1, C83.W9.Setting.Q, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag,
    Complex.add_re, l2Inner_self_re hdb_l2, l2Inner_self_re hds_l2, l2Inner_self_re hu_l2]

lemma Q1Diag_nonneg {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) :
    0 ≤ S.Q1Diag u := by
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  linarith [S.l2NormSq_nonneg (S.weakDbar u), S.l2NormSq_nonneg (S.dbarStar u), S.l2NormSq_nonneg u]

lemma Q1_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ v₁ v₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (hv : v₁ =ᵐ[S.dVg.restrict S.Ω] v₂)
    (hu₁ : u₁ ∈ C83.W9.DomQ S p q) (hv₁ : v₁ ∈ C83.W9.DomQ S p q) :
    S.Q1 u₁ v₁ = S.Q1 u₂ v₂ := by
  unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [l2Inner_congr_ae (weakDbar_congr_ae hu hu₁.1) (weakDbar_congr_ae hv hv₁.1),
    l2Inner_congr_ae (dbarStar_congr_ae hq hu hu₁.2) (dbarStar_congr_ae hq hv hv₁.2),
    l2Inner_congr_ae hu hv]

lemma Q1Diag_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hu₁ : u₁ ∈ C83.W9.DomQ S p q) :
    S.Q1Diag u₁ = S.Q1Diag u₂ := by
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_congr_ae hu hu₁.1),
    l2NormSq_congr_ae (dbarStar_congr_ae hq hu hu₁.2),
    l2NormSq_congr_ae hu]

lemma Q1_add_left {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ v : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomQ S p q) (h₂ : u₂ ∈ C83.W9.DomQ S p q)
    (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1 (u₁ + u₂) v = S.Q1 u₁ v + S.Q1 u₂ v := by
  obtain ⟨hu₁_l2, hd₁_l2, hs₁_l2⟩ := memL2Form_weakDbar_of_domQ h₁
  obtain ⟨hu₂_l2, hd₂_l2, hs₂_l2⟩ := memL2Form_weakDbar_of_domQ h₂
  obtain ⟨hv_l2, hdv_l2, hsv_l2⟩ := memL2Form_weakDbar_of_domQ hv
  unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [l2Inner_congr_ae (weakDbar_add_ae h₁.1 h₂.1) Filter.EventuallyEq.rfl,
    l2Inner_congr_ae (dbarStar_add_ae hq h₁.2 h₂.2) Filter.EventuallyEq.rfl,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hd₁_l2 hd₂_l2 hdv_l2,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hs₁_l2 hs₂_l2 hsv_l2,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hu₁_l2 hu₂_l2 hv_l2]
  ring

lemma Q1_smul_left {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q) (c : ℂ)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) :
    S.Q1 (c • u) v = c * S.Q1 u v := by
  unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [l2Inner_congr_ae (weakDbar_smul_ae c hu.1) Filter.EventuallyEq.rfl,
    l2Inner_congr_ae (dbarStar_smul_ae hq c hu.2) Filter.EventuallyEq.rfl,
    S.l2Inner_smul_left, S.l2Inner_smul_left, S.l2Inner_smul_left]
  ring

lemma Q1_symm {n p q : ℕ} (S : C83.W9.Setting n) (u v : PQForm n p q) :
    S.Q1 v u = starRingEnd ℂ (S.Q1 u v) := by
  unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [S.l2Inner_symm (S.weakDbar u) (S.weakDbar v),
    S.l2Inner_symm (S.dbarStar u) (S.dbarStar v), S.l2Inner_symm u v, map_add, map_add]

lemma Q1_sub_left {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u₁ u₂ v : PQForm n p q} (h₁ : u₁ ∈ C83.W9.DomQ S p q) (h₂ : u₂ ∈ C83.W9.DomQ S p q)
    (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1 (u₁ - u₂) v = S.Q1 u₁ v - S.Q1 u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ u₂, Q1_add_left hq h₁ (mem_domQ_smul hq (-1) h₂) hv,
    Q1_smul_left hq (-1) h₂]
  ring

lemma Q1_add_right {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v₁ v₂ : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    (h₁ : v₁ ∈ C83.W9.DomQ S p q) (h₂ : v₂ ∈ C83.W9.DomQ S p q) :
    S.Q1 u (v₁ + v₂) = S.Q1 u v₁ + S.Q1 u v₂ := by
  rw [Q1_symm S (v₁ + v₂) u, Q1_add_left hq h₁ h₂ hu, map_add, ← Q1_symm S v₁ u, ← Q1_symm S v₂ u]

lemma Q1_sub_right {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v₁ v₂ : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    (h₁ : v₁ ∈ C83.W9.DomQ S p q) (h₂ : v₂ ∈ C83.W9.DomQ S p q) :
    S.Q1 u (v₁ - v₂) = S.Q1 u v₁ - S.Q1 u v₂ := by
  rw [Q1_symm S (v₁ - v₂) u, Q1_sub_left hq h₁ h₂ hu, map_sub, ← Q1_symm S v₁ u, ← Q1_symm S v₂ u]

lemma Q1_cauchySchwarz_re {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    |(S.Q1 u v).re| ≤ Real.sqrt (S.Q1Diag u) * Real.sqrt (S.Q1Diag v) := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  have h1 := l2Inner_cauchySchwarz_re hdb_u hdb_v
  have h2 := l2Inner_cauchySchwarz_re hds_u hds_v
  have h3 := l2Inner_cauchySchwarz_re hu_l2 hv_l2
  have hre : (S.Q1 u v).re = (S.l2Inner (S.weakDbar u) (S.weakDbar v)).re +
      (S.l2Inner (S.dbarStar u) (S.dbarStar v)).re + (S.l2Inner u v).re := by
    simp [C83.W9.Setting.Q1, C83.W9.Setting.Q, add_assoc]
  rw [hre]
  have habs : |(S.l2Inner (S.weakDbar u) (S.weakDbar v)).re +
        (S.l2Inner (S.dbarStar u) (S.dbarStar v)).re + (S.l2Inner u v).re| ≤
      S.l2Norm (S.weakDbar u) * S.l2Norm (S.weakDbar v) +
        S.l2Norm (S.dbarStar u) * S.l2Norm (S.dbarStar v) + S.l2Norm u * S.l2Norm v := by
    calc |(S.l2Inner (S.weakDbar u) (S.weakDbar v)).re +
          (S.l2Inner (S.dbarStar u) (S.dbarStar v)).re + (S.l2Inner u v).re|
        ≤ |(S.l2Inner (S.weakDbar u) (S.weakDbar v)).re +
            (S.l2Inner (S.dbarStar u) (S.dbarStar v)).re| + |(S.l2Inner u v).re| := abs_add_le _ _
      _ ≤ (|(S.l2Inner (S.weakDbar u) (S.weakDbar v)).re| +
            |(S.l2Inner (S.dbarStar u) (S.dbarStar v)).re|) + |(S.l2Inner u v).re| := by
            gcongr; exact abs_add_le _ _
      _ ≤ S.l2Norm (S.weakDbar u) * S.l2Norm (S.weakDbar v) +
            S.l2Norm (S.dbarStar u) * S.l2Norm (S.dbarStar v) + S.l2Norm u * S.l2Norm v := by linarith
  have hcs3 : (S.l2Norm (S.weakDbar u) * S.l2Norm (S.weakDbar v) +
        S.l2Norm (S.dbarStar u) * S.l2Norm (S.dbarStar v) + S.l2Norm u * S.l2Norm v) ^ 2 ≤
      S.Q1Diag u * S.Q1Diag v := by
    have hq_u : S.l2Norm (S.weakDbar u) ^ 2 + S.l2Norm (S.dbarStar u) ^ 2 + S.l2Norm u ^ 2 =
        S.Q1Diag u := by
      simp only [C83.W9.Setting.l2Norm, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag,
        Real.sq_sqrt (S.l2NormSq_nonneg _)]
    have hq_v : S.l2Norm (S.weakDbar v) ^ 2 + S.l2Norm (S.dbarStar v) ^ 2 + S.l2Norm v ^ 2 =
        S.Q1Diag v := by
      simp only [C83.W9.Setting.l2Norm, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag,
        Real.sq_sqrt (S.l2NormSq_nonneg _)]
    nlinarith [sq_nonneg (S.l2Norm (S.weakDbar u) * S.l2Norm (S.dbarStar v) -
        S.l2Norm (S.dbarStar u) * S.l2Norm (S.weakDbar v)),
      sq_nonneg (S.l2Norm (S.weakDbar u) * S.l2Norm v - S.l2Norm u * S.l2Norm (S.weakDbar v)),
      sq_nonneg (S.l2Norm (S.dbarStar u) * S.l2Norm v - S.l2Norm u * S.l2Norm (S.dbarStar v)),
      hq_u, hq_v]
  refine habs.trans ?_
  rw [← Real.sqrt_mul (Q1Diag_nonneg S u)]
  exact Real.le_sqrt_of_sq_le hcs3

/-! ### `IsWeakCoordDeriv`, `partialDirWeak`, and `gradL2Inner` -/

noncomputable def coordVec (n : ℕ) (k : Fin (2 * n)) : Cn n :=
  (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)

lemma coordVec_orthonormal (n : ℕ) :
    Orthonormal ℝ (coordVec n) := by
  rw [orthonormal_iff_ite]
  intro i j
  show @inner ℝ (Cn n) _
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single i 1))
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single j 1)) =
    if i = j then 1 else 0
  rw [(W9KohnNirenberg.cnRealEquiv n).symm.inner_map_map]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

lemma isWeakCoordDeriv_zero {n p q : ℕ} (S : C83.W9.Setting n) (k : Fin (2 * n)) :
    IsWeakCoordDeriv S k (0 : PQForm n p q) 0 :=
  ⟨C83.W9.MemL2Form.zero S, C83.W9.MemL2Form.zero S, fun _ _ _ _ => by simp⟩

lemma isWeakCoordDeriv_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ g₁ g₂ : PQForm n p q}
    (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (hg : g₁ =ᵐ[S.dVg.restrict S.Ω] g₂)
    (h : IsWeakCoordDeriv S k u₁ g₁) : IsWeakCoordDeriv S k u₂ g₂ := by
  have hu_v : u₁ =ᵐ[MeasureTheory.volume.restrict S.Ω] u₂ := (volume_restrict_ac_dVg S).ae_eq hu
  have hg_v : g₁ =ᵐ[MeasureTheory.volume.restrict S.Ω] g₂ := (volume_restrict_ac_dVg S).ae_eq hg
  refine ⟨memL2Form_congr_ae hu h.1, memL2Form_congr_ae hg h.2.1, fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff u₂ I J z * fderiv ℝ ψ z (coordVec n k)) =
      ∫ z in S.Ω, PQForm.coeff u₁ I J z * fderiv ℝ ψ z (coordVec n k) := by
    refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hu_v] with z hz hzΩ
    have hz' := hz hzΩ
    change FormFiber.coeff (u₂ z) I J * _ = FormFiber.coeff (u₁ z) I J * _
    rw [hz']
  have hrhs : (∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z) =
      ∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z := by
    refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hg_v] with z hz hzΩ
    have hz' := hz hzΩ
    change FormFiber.coeff (g₂ z) I J * _ = FormFiber.coeff (g₁ z) I J * _
    rw [hz']
  change ∫ z in S.Ω, PQForm.coeff u₂ I J z * fderiv ℝ ψ z (coordVec n k) = _
  rw [hlhs, hrhs]
  exact h.2.2 I J ψ hψ

lemma isWeakCoordDeriv_add {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ g₁ g₂ : PQForm n p q}
    (h₁ : IsWeakCoordDeriv S k u₁ g₁) (h₂ : IsWeakCoordDeriv S k u₂ g₂) :
    IsWeakCoordDeriv S k (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add h₁.1 h₂.1,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add h₁.2.1 h₂.2.1,
    fun I J ψ hψ => ?_⟩
  have hfd := isTestFnOn_fderiv_apply hψ (coordVec n k)
  have hlhs : (∫ z in S.Ω, PQForm.coeff (u₁ + u₂) I J z * fderiv ℝ ψ z (coordVec n k)) =
      (∫ z in S.Ω, PQForm.coeff u₁ I J z * fderiv ℝ ψ z (coordVec n k)) +
        (∫ z in S.Ω, PQForm.coeff u₂ I J z * fderiv ℝ ψ z (coordVec n k)) := by
    have hi1 := integrableOn_coeff_mul_testFn S h₁.1 I J hfd.1.continuous hfd.2.1
    have hi2 := integrableOn_coeff_mul_testFn S h₂.1 I J hfd.1.continuous hfd.2.1
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    simp only [PQForm.coeff_add, Pi.add_apply, add_mul]
  have hrhs : (∫ z in S.Ω, PQForm.coeff (g₁ + g₂) I J z * ψ z) =
      (∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z) +
        (∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z) := by
    have hi1 := integrableOn_coeff_mul_testFn S h₁.2.1 I J hψ.1.continuous hψ.2.1
    have hi2 := integrableOn_coeff_mul_testFn S h₂.2.1 I J hψ.1.continuous hψ.2.1
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    simp only [PQForm.coeff_add, Pi.add_apply, add_mul]
  have he1 : (∫ z in S.Ω, PQForm.coeff u₁ I J z * fderiv ℝ ψ z (coordVec n k)) =
      -∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z := h₁.2.2 I J ψ hψ
  have he2 : (∫ z in S.Ω, PQForm.coeff u₂ I J z * fderiv ℝ ψ z (coordVec n k)) =
      -∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z := h₂.2.2 I J ψ hψ
  change ∫ z in S.Ω, PQForm.coeff (u₁ + u₂) I J z * fderiv ℝ ψ z (coordVec n k) = _
  rw [hlhs, hrhs, he1, he2]
  ring

lemma isWeakCoordDeriv_smul {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    (c : ℂ) {u g : PQForm n p q} (h : IsWeakCoordDeriv S k u g) :
    IsWeakCoordDeriv S k (c • u) (c • g) := by
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c h.1,
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul c h.2.1,
    fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff (c • u) I J z * fderiv ℝ ψ z (coordVec n k)) =
      c * ∫ z in S.Ω, PQForm.coeff u I J z * fderiv ℝ ψ z (coordVec n k) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (c * FormFiber.coeff (u z) I J) * _ = c * (FormFiber.coeff (u z) I J * _)
    ring
  have hrhs : (∫ z in S.Ω, PQForm.coeff (c • g) I J z * ψ z) =
      c * ∫ z in S.Ω, PQForm.coeff g I J z * ψ z := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (c * FormFiber.coeff (g z) I J) * ψ z = c * (FormFiber.coeff (g z) I J * ψ z)
    ring
  have he : (∫ z in S.Ω, PQForm.coeff u I J z * fderiv ℝ ψ z (coordVec n k)) =
      -∫ z in S.Ω, PQForm.coeff g I J z * ψ z := h.2.2 I J ψ hψ
  change ∫ z in S.Ω, PQForm.coeff (c • u) I J z * fderiv ℝ ψ z (coordVec n k) = _
  rw [hlhs, hrhs, he]
  ring

lemma isWeakCoordDeriv_sub {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ g₁ g₂ : PQForm n p q}
    (h₁ : IsWeakCoordDeriv S k u₁ g₁) (h₂ : IsWeakCoordDeriv S k u₂ g₂) :
    IsWeakCoordDeriv S k (u₁ - u₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ g₂]
  exact isWeakCoordDeriv_add k h₁ (isWeakCoordDeriv_smul k (-1) h₂)

lemma isWeakCoordDeriv_unique {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u g₁ g₂ : PQForm n p q}
    (h₁ : IsWeakCoordDeriv S k u g₁) (h₂ : IsWeakCoordDeriv S k u g₂) :
    g₁ =ᵐ[S.dVg.restrict S.Ω] g₂ := by
  have hd_l2 : C83.W9.MemL2Form S (g₁ - g₂) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub h₁.2.1 h₂.2.1
  have hsub0 : g₁ - g₂ =ᵐ[S.dVg.restrict S.Ω] 0 := by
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
    rw [hsplit]
    have he1 := h₁.2.2 I J _ hψ
    have he2 := h₂.2.2 I J _ hψ
    linear_combination he1 - he2
  filter_upwards [hsub0] with z hz
  exact sub_eq_zero.mp hz

lemma partialDirWeak_eq_ae_of_isWeakCoordDeriv {n p q : ℕ} {S : C83.W9.Setting n}
    (k : Fin (2 * n)) {u g : PQForm n p q} (h : IsWeakCoordDeriv S k u g) :
    partialDirWeak S u k =ᵐ[S.dVg.restrict S.Ω] g := by
  classical
  have hex : ∃ g' : PQForm n p q, IsWeakCoordDeriv S k u g' := ⟨g, h⟩
  simp only [partialDirWeak, hex, ↓reduceDIte]
  exact isWeakCoordDeriv_unique k hex.choose_spec h

lemma isWeakCoordDeriv_tendsto {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u_m g_m : ℕ → PQForm n p q} {u g : PQForm n p q}
    (h_mem : ∀ m, IsWeakCoordDeriv S k (u_m m) (g_m m))
    (hu : C83.W9.MemL2Form S u) (hg : C83.W9.MemL2Form S g)
    (hlim_u : Filter.Tendsto (fun m => S.l2Norm (u_m m - u)) Filter.atTop (𝓝 0))
    (hlim_g : Filter.Tendsto (fun m => S.l2Norm (g_m m - g)) Filter.atTop (𝓝 0)) :
    IsWeakCoordDeriv S k u g := by
  have hlim_u_sq : Filter.Tendsto (fun m => S.l2NormSq (u_m m - u)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_u.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (u_m m - u))]
  have hlim_g_sq : Filter.Tendsto (fun m => S.l2NormSq (g_m m - g)) Filter.atTop (𝓝 0) := by
    have hsq := hlim_g.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr fun m => ?_
    rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg (g_m m - g))]
  refine ⟨hu, hg, fun I J ψ hψ => ?_⟩
  have hfd := isTestFnOn_fderiv_apply hψ (coordVec n k)
  let ϕL := testFormFlat S I J (fun z => fderiv ℝ ψ z (coordVec n k))
  let ϕR := testFormFlat S I J ψ
  have hϕL_l2 : C83.W9.MemL2Form S ϕL :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
      (testFormFlat_contDiff S I J hfd).continuous
  have hϕR_l2 : C83.W9.MemL2Form S ϕR :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
      (testFormFlat_contDiff S I J hψ).continuous
  have htL : Filter.Tendsto (fun m => ∫ z in S.Ω, PQForm.coeff (u_m m) I J z *
        fderiv ℝ ψ z (coordVec n k))
      Filter.atTop (𝓝 (∫ z in S.Ω, PQForm.coeff u I J z * fderiv ℝ ψ z (coordVec n k))) := by
    simp_rw [← l2Inner_testFormFlat S I J (fun z => fderiv ℝ ψ z (coordVec n k))]
    exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
      (fun m => (h_mem m).1) hu hϕL_l2 hlim_u_sq
  have htR : Filter.Tendsto (fun m => -∫ z in S.Ω, PQForm.coeff (g_m m) I J z * ψ z)
      Filter.atTop (𝓝 (-∫ z in S.Ω, PQForm.coeff g I J z * ψ z)) := by
    refine Filter.Tendsto.neg ?_
    simp_rw [← l2Inner_testFormFlat S I J ψ]
    exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
      (fun m => (h_mem m).2.1) hg hϕR_l2 hlim_g_sq
  exact tendsto_nhds_unique htL (htR.congr fun m => ((h_mem m).2.2 I J ψ hψ).symm)

lemma partialDirWeak_memL2 {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) (k : Fin (2 * n)) : C83.W9.MemL2Form S (partialDirWeak S u k) := by
  classical
  unfold partialDirWeak
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact C83.W9.MemL2Form.zero S

lemma gradL2NormSq_nonneg {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) :
    0 ≤ gradL2NormSq S u :=
  Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg (partialDirWeak S u k)

lemma gradL2Inner_self_re {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) :
    (gradL2Inner S u u).re = gradL2NormSq S u := by
  unfold gradL2Inner gradL2NormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => l2Inner_self_re (partialDirWeak_memL2 S u k)

lemma gradL2Inner_symm {n p q : ℕ} (S : C83.W9.Setting n) (u v : PQForm n p q) :
    gradL2Inner S v u = starRingEnd ℂ (gradL2Inner S u v) := by
  unfold gradL2Inner
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => S.l2Inner_symm _ _

lemma hasWeakCoordDeriv_exists {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (k : Fin (2 * n)) (h : ∃ g, IsWeakCoordDeriv S k u g) :
    IsWeakCoordDeriv S k u (partialDirWeak S u k) := by
  classical
  simp only [partialDirWeak, h, ↓reduceDIte]
  exact h.choose_spec

lemma partialDirWeak_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂)
    (h₁ : ∃ g, IsWeakCoordDeriv S k u₁ g) :
    partialDirWeak S u₁ k =ᵐ[S.dVg.restrict S.Ω] partialDirWeak S u₂ k := by
  have h1 := hasWeakCoordDeriv_exists k h₁
  exact (partialDirWeak_eq_ae_of_isWeakCoordDeriv k
    (isWeakCoordDeriv_congr_ae k hu Filter.EventuallyEq.rfl h1)).symm

lemma partialDirWeak_add_ae {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ : PQForm n p q} (h₁ : ∃ g, IsWeakCoordDeriv S k u₁ g)
    (h₂ : ∃ g, IsWeakCoordDeriv S k u₂ g) :
    partialDirWeak S (u₁ + u₂) k =ᵐ[S.dVg.restrict S.Ω]
      partialDirWeak S u₁ k + partialDirWeak S u₂ k :=
  partialDirWeak_eq_ae_of_isWeakCoordDeriv k
    (isWeakCoordDeriv_add k (hasWeakCoordDeriv_exists k h₁) (hasWeakCoordDeriv_exists k h₂))

lemma partialDirWeak_smul_ae {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    (c : ℂ) {u : PQForm n p q} (h : ∃ g, IsWeakCoordDeriv S k u g) :
    partialDirWeak S (c • u) k =ᵐ[S.dVg.restrict S.Ω] c • partialDirWeak S u k :=
  partialDirWeak_eq_ae_of_isWeakCoordDeriv k
    (isWeakCoordDeriv_smul k c (hasWeakCoordDeriv_exists k h))

lemma partialDirWeak_sub_ae {n p q : ℕ} {S : C83.W9.Setting n} (k : Fin (2 * n))
    {u₁ u₂ : PQForm n p q} (h₁ : ∃ g, IsWeakCoordDeriv S k u₁ g)
    (h₂ : ∃ g, IsWeakCoordDeriv S k u₂ g) :
    partialDirWeak S (u₁ - u₂) k =ᵐ[S.dVg.restrict S.Ω]
      partialDirWeak S u₁ k - partialDirWeak S u₂ k :=
  partialDirWeak_eq_ae_of_isWeakCoordDeriv k
    (isWeakCoordDeriv_sub k (hasWeakCoordDeriv_exists k h₁) (hasWeakCoordDeriv_exists k h₂))

noncomputable def classicalDir {n p q : ℕ} (S : C83.W9.Setting n)
    (k : Fin (2 * n)) (u : PQForm n p q) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J =>
    C83.W9.fderivLim S.Ω (PQForm.coeff u I J) z (coordVec n k)

lemma ckInterClosureW9_add {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Df + Dg, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hxf : ContDiffAt ℝ m f x := (hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  have hxg : ContDiffAt ℝ m g x := (hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  rw [Pi.add_apply, hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hxf hxg]

lemma ckInterClosureW9_sum {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ)
    {ι : Type} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, C83.W9.CkInterClosureW9 k I O (f i)) :
    C83.W9.CkInterClosureW9 k I O (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, by simpa using continuousOn_const, fun m _ _ => ?_⟩
    exact ⟨fun _ => 0, continuousOn_const, fun _ _ => by simp⟩
  | @insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = (f a) + (fun z => ∑ i ∈ s, f i z) := by
      ext z
      exact Finset.sum_insert ha
    rw [heq]
    exact ckInterClosureW9_add hI hO (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma ckInterClosureW9_comp_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ)
    {G₁ G₂ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (Φ : G₁ →L[ℝ] G₂) {g : E → G₁} (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (fun y => Φ (g y)) := by
  have hcd : ContDiffOn ℝ k (fun y => Φ (g y)) (O ∩ I) :=
    (Φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).comp hg.1
      (fun _ _ => Set.mem_univ _)
  have hcont : ContinuousOn (fun y => Φ (g y)) (O ∩ closure I) :=
    Φ.continuous.comp_continuousOn hg.2.1
  refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hg.2.2 m hm1 hmk
  let compL : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G₁ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G₂ :=
    LinearMap.mkContinuous
      { toFun := Φ.compContinuousMultilinearMap
        map_add' := fun M₁ M₂ => by ext v; simp
        map_smul' := fun c M => by ext v; simp }
      ‖Φ‖ (fun M => Φ.norm_compContinuousMultilinearMap_le M)
  refine ⟨fun y => Φ.compContinuousMultilinearMap (Dm y),
    compL.continuous.comp_continuousOn hDm_cont, fun x hx => ?_⟩
  dsimp only
  rw [hDm_eq x hx]
  have hca : ContDiffAt ℝ k g x := hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  exact (Φ.iteratedFDeriv_comp_left hca (by exact_mod_cast hmk)).symm

lemma ckInterClosureW9_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {u : E → F}
    (hu : C83.W9.CkInterClosureW9 (k + 1) I O u) :
    ∃ u₁ : E → (E →L[ℝ] F), C83.W9.CkInterClosureW9 k I O u₁ ∧
      ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hu.2.2 1 (by omega) (by omega)
  let u₁ : E → (E →L[ℝ] F) := fun y => continuousMultilinearCurryFin1 ℝ E F (D₁ y)
  have hu₁_eq : ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
    intro x hx
    dsimp [u₁]
    rw [hD₁_eq x hx]
    ext v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hu₁_cd : ContDiffOn ℝ k u₁ (O ∩ I) := by
    have hfd_cd : ContDiffOn ℝ k (fderiv ℝ u) (O ∩ I) := by
      rw [(hO.inter hI).contDiffOn_iff]
      intro x hx
      exact (hu.1.contDiffAt ((hO.inter hI).mem_nhds hx)).fderiv_right
        (by norm_cast : (k : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞))
    exact hfd_cd.congr fun x hx => hu₁_eq x hx
  have hu₁_cont : ContinuousOn u₁ (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD₁_cont
  refine ⟨u₁, ⟨hu₁_cd, hu₁_cont, fun m hm1 hmk => ?_⟩, hu₁_eq⟩
  obtain ⟨Dm₁, hDm₁_cont, hDm₁_eq⟩ := hu.2.2 (m + 1) (by omega) (by omega)
  let Dm : E → E [×m]→L[ℝ] (E →L[ℝ] F) := fun y =>
    continuousMultilinearCurryRightEquiv' ℝ m E F (Dm₁ y)
  refine ⟨Dm, (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm₁_cont,
    fun x hx => ?_⟩
  dsimp [Dm]
  rw [hDm₁_eq x hx, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hev : fderiv ℝ u =ᶠ[𝓝 x] u₁ := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hu₁_eq z hz).symm⟩
  exact (hev.iteratedFDeriv ℝ m).eq_of_nhds

lemma ckInterClosureW9_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ) :
    ∀ {G₁ G₂ G₃ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {g₁ : E → G₁} {g₂ : E → G₂},
      ContDiffOn ℝ ∞ g₁ O → C83.W9.CkInterClosureW9 k I O g₂ →
      C83.W9.CkInterClosureW9 k I O (fun y => B (g₁ y) (g₂ y)) := by
  induction k with
  | zero =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      B.continuous₂.comp_continuousOn ((hg₁.continuousOn.mono Set.inter_subset_left).prodMk hg₂.2.1)
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) := by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact B.continuous₂.comp_continuousOn
        ((hg₁.continuousOn.mono Set.inter_subset_left).prodMk (contDiffOn_zero.mp hg₂.1))
    exact ⟨hcd0, hcont, fun m hm1 hm0 => absurd (hm1.trans hm0) (by decide)⟩
  | succ k ih =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) :=
      ((B.contDiff.comp_contDiffOn (hg₁.mono Set.inter_subset_left)).of_le
        (WithTop.coe_le_coe.mpr le_top)).clm_apply hg₂.1
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      (B.continuous.comp_continuousOn (hg₁.continuousOn.mono Set.inter_subset_left)).clm_apply hg₂.2.1
    obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv hI hO hg₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : (E →L[ℝ] G₁) →L[ℝ] G₂ →L[ℝ] (E →L[ℝ] G₃) :=
      ((ContinuousLinearMap.compL ℝ E G₁ G₃).flip).bilinearComp
        (ContinuousLinearMap.id ℝ (E →L[ℝ] G₁)) B.flip
    have ht1 : C83.W9.CkInterClosureW9 k I O (fun y => B₁ (g₁ y) (u₁ y)) :=
      ih B₁ hg₁ hu₁_ck
    have ht2 : C83.W9.CkInterClosureW9 k I O (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y)) :=
      ih B₂ (hg₁.fderiv_of_isOpen hO le_rfl)
        ⟨hg₂.1.of_le (by norm_cast; omega), hg₂.2.1, fun m hm1 hmk => hg₂.2.2 m hm1 (by omega)⟩
    have hsum := ckInterClosureW9_add hI hO ht1 ht2
    let D_sum : E → E →L[ℝ] G₃ :=
      (fun y => B₁ (g₁ y) (u₁ y)) + (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y))
    have hD_sum_eq : ∀ x ∈ O ∩ I, D_sum x = fderiv ℝ (fun y => B (g₁ y) (g₂ y)) x := by
      intro x hx
      have hg₁_da : DifferentiableAt ℝ g₁ x :=
        (hg₁.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx.1)
      have hg₂_da : DifferentiableAt ℝ g₂ x :=
        (hg₂.1.differentiableOn (by norm_cast)).differentiableAt ((hO.inter hI).mem_nhds hx)
      have hfd1 : HasFDerivAt (fun y => B (g₁ y)) (B.comp (fderiv ℝ g₁ x)) x :=
        (B.hasFDerivAt).comp x hg₁_da.hasFDerivAt
      have hfd_tot := hfd1.clm_apply hg₂_da.hasFDerivAt
      rw [hfd_tot.fderiv]
      ext v
      dsimp [D_sum, B₁, B₂]
      rw [hu₁_eq x hx]
      simp
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    rcases m with _ | m'
    · exact absurd hm1 (by omega)
    · by_cases hm0 : m' = 0
      · subst hm0
        refine ⟨fun y => (continuousMultilinearCurryFin1 ℝ E G₃).symm (D_sum y),
          (continuousMultilinearCurryFin1 ℝ E G₃).symm.continuous.comp_continuousOn hsum.2.1,
          fun x hx => ?_⟩
        dsimp only
        rw [hD_sum_eq x hx]
        symm
        rw [← (continuousMultilinearCurryFin1 ℝ E G₃).symm_apply_apply (iteratedFDeriv ℝ 1 _ x)]
        congr 1
        ext v
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rfl
      · have hm'_ge1 : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        obtain ⟨Dm', hDm'_cont, hDm'_eq⟩ := hsum.2.2 m' hm'_ge1 (by omega)
        refine ⟨fun y => (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm (Dm' y),
          (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm.continuous.comp_continuousOn hDm'_cont,
          fun x hx => ?_⟩
        dsimp only
        rw [hDm'_eq x hx, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        congr 1
        have hev : fderiv ℝ (fun y => B (g₁ y) (g₂ y)) =ᶠ[𝓝 x] D_sum :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hD_sum_eq z hz).symm⟩
        exact (hev.symm.iteratedFDeriv ℝ m').eq_of_nhds

lemma ckInterClosureW9_congr_closure {n : ℕ} {S : C83.W9.Setting n} {k : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Cn n → F}
    (hg : C83.W9.CkInterClosureW9 k S.Ω Set.univ g)
    (heq : ∀ z ∈ closure S.Ω, f z = g z) :
    C83.W9.CkInterClosureW9 k S.Ω Set.univ f := by
  have heq_O : Set.EqOn f g (Set.univ ∩ S.Ω) := fun z hz => heq z (subset_closure hz.2)
  have heq_cl : Set.EqOn f g (Set.univ ∩ closure S.Ω) := fun z hz => heq z hz.2
  have h1 : ContDiffOn ℝ k f (Set.univ ∩ S.Ω) := hg.1.congr heq_O
  have h2 : ContinuousOn f (Set.univ ∩ closure S.Ω) := hg.2.1.congr heq_cl
  refine ⟨h1, h2, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  have hev : f =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨S.Ω, S.isOpen_Ω.mem_nhds hx.2, fun y hy => heq y (subset_closure hy)⟩
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, hDm_eq x hx]

noncomputable def realSmulCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ →L[ℝ] E →L[ℝ] E :=
  LinearMap.mkContinuous₂ (LinearMap.lsmul ℝ E) 1 fun r v => by
    rw [one_mul, LinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]

lemma smoothOnClosureW9_smul_real {n p q : ℕ} (S : C83.W9.Setting n)
    {η : Cn n → ℝ} (hη : ContDiff ℝ ∞ η) {u : PQForm n p q}
    (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (fun z => (η z : ℂ) • u z) := by
  have heq : (fun z => (η z : ℂ) • u z) = fun z =>
      realSmulCLM (FormFiber n p q) (η z) (u z) := by
    ext z i
    simp [realSmulCLM, Complex.real_smul]
  rw [heq]
  intro k
  exact ckInterClosureW9_bilinear S.isOpen_Ω isOpen_univ k
    (realSmulCLM (FormFiber n p q)) hη.contDiffOn (hu k)

lemma smoothOnClosureW9_add {n : ℕ} (S : C83.W9.Setting n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) (hg : C83.W9.SmoothOnClosureW9 S.Ω g) :
    C83.W9.SmoothOnClosureW9 S.Ω (f + g) := fun k =>
  ckInterClosureW9_add S.isOpen_Ω isOpen_univ (hf k) (hg k)

lemma smoothOnClosureW9_smul {n : ℕ} (S : C83.W9.Setting n) (c : ℂ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {f : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) :
    C83.W9.SmoothOnClosureW9 S.Ω (c • f) := fun k =>
  ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k
    ((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ) (hf k)

lemma smoothOnClosureW9_sub {n : ℕ} (S : C83.W9.Setting n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {f g : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) (hg : C83.W9.SmoothOnClosureW9 S.Ω g) :
    C83.W9.SmoothOnClosureW9 S.Ω (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact smoothOnClosureW9_add S hf (smoothOnClosureW9_smul S (-1) hg)

lemma smoothOnClosureW9_ofCoeff {n p q : ℕ} (S : C83.W9.Setting n)
    (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    (hc : ∀ I J, C83.W9.SmoothOnClosureW9 S.Ω (c I J)) :
    C83.W9.SmoothOnClosureW9 S.Ω (PQForm.ofCoeff c) := by
  let eBasis : MultiIdx n p → MultiIdx n q → FormFiber n p q := fun I J =>
    FormFiber.ofCoeff fun I' J' => if I' = I ∧ J' = J then (1 : ℂ) else 0
  let basisMul (I : MultiIdx n p) (J : MultiIdx n q) : ℂ →L[ℝ] FormFiber n p q :=
    (ContinuousLinearMap.id ℝ ℂ).smulRight (eBasis I J)
  have heq : (PQForm.ofCoeff c : Cn n → FormFiber n p q) =
      fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, basisMul I J (c I J z) := by
    funext z
    apply FormFiber.ext
    intro I₀ J₀
    simp only [PQForm.ofCoeff]
    have hsum : ∀ {α : Type} (s : Finset α) (g : α → FormFiber n p q),
        (∑ i ∈ s, g i).coeff I₀ J₀ = ∑ i ∈ s, (g i).coeff I₀ J₀ := by
      intro α s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [FormFiber.coeff]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FormFiber.coeff_add, ih]
    rw [hsum]
    simp_rw [hsum]
    have hterm : ∀ I J, (basisMul I J (c I J z)).coeff I₀ J₀ =
        if I = I₀ then (if J = J₀ then c I J z else 0) else 0 := fun I J => by
      change (c I J z • eBasis I J).coeff I₀ J₀ = _
      simp only [FormFiber.coeff_smul, eBasis, FormFiber.coeff_ofCoeff]
      by_cases hI : I = I₀
      · subst hI
        by_cases hJ : J = J₀
        · subst hJ; simp
        · have hJ' : J₀ ≠ J := fun h => hJ h.symm
          simp [hJ, hJ']
      · have hI' : I₀ ≠ I := fun h => hI h.symm
        simp [hI, hI']
    simp_rw [hterm]
    simp
  rw [heq]
  intro k
  refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ k Finset.univ _ fun I _ => ?_
  refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ k Finset.univ _ fun J _ => ?_
  exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k (basisMul I J) ((hc I J) k)

lemma smoothOnClosureW9_fderivLim {n : ℕ} (S : C83.W9.Setting n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) :
    C83.W9.SmoothOnClosureW9 S.Ω (C83.W9.fderivLim S.Ω f) := fun k => by
  obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv S.isOpen_Ω isOpen_univ (hf (k + 1))
  refine ckInterClosureW9_congr_closure hu₁_ck fun z hzcl => ?_
  have ht : Filter.Tendsto (fderiv ℝ f) (𝓝[S.Ω] z) (𝓝 (u₁ z)) := by
    have hcont : ContinuousWithinAt u₁ S.Ω z :=
      (hu₁_ck.2.1 z ⟨Set.mem_univ z, hzcl⟩).mono fun x hx => ⟨Set.mem_univ x, subset_closure hx⟩
    have hev : Filter.EventuallyEq (𝓝[S.Ω] z) (fderiv ℝ f) u₁ :=
      eventually_nhdsWithin_of_forall fun x hx => (hu₁_eq x ⟨Set.mem_univ x, hx⟩).symm
    exact hcont.tendsto.congr' hev.symm
  exact C83.W9.fderivLim_eq_of_tendsto hzcl ht

lemma smoothOnClosureW9_classicalDir {n p q : ℕ} (S : C83.W9.Setting n)
    (k : Fin (2 * n)) {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (classicalDir S k u) := by
  change C83.W9.SmoothOnClosureW9 S.Ω
    (PQForm.ofCoeff fun I J z => C83.W9.fderivLim S.Ω (PQForm.coeff u I J) z (coordVec n k))
  refine smoothOnClosureW9_ofCoeff S _ fun I J m => ?_
  let projIJ : FormFiber n p q →L[ℝ] ℂ :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ
  have hc_sm : C83.W9.SmoothOnClosureW9 S.Ω (PQForm.coeff u I J) := fun r =>
    ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ r projIJ (hu r)
  exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ m
    (ContinuousLinearMap.apply ℝ ℂ (coordVec n k)) (smoothOnClosureW9_fderivLim S hc_sm m)

lemma isWeakCoordDeriv_of_smoothOnClosureW9 {n p q : ℕ} (S : C83.W9.Setting n)
    (k : Fin (2 * n)) {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    IsWeakCoordDeriv S k u (classicalDir S k u) := by
  have hu_cd : ContDiffOn ℝ ∞ u S.Ω := by
    rw [contDiffOn_infty]
    intro m
    simpa using (hu m).1
  have hu_l2 : C83.W9.MemL2Form S u :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      (by simpa using hu.continuousOn)
  have hdu_l2 : C83.W9.MemL2Form S (classicalDir S k u) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      (by simpa using (smoothOnClosureW9_classicalDir S k hu).continuousOn)
  refine ⟨hu_l2, hdu_l2, fun I J ψ hψ => ?_⟩
  let f : Cn n → ℂ := PQForm.coeff u I J
  have hf_cd : ContDiffOn ℝ ∞ f S.Ω :=
    ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hu_cd
  let hfun : Cn n → ℂ := fun z => f z * ψ z
  have hfun_cd1 : ContDiff ℝ 1 hfun := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S.Ω
    · exact ((hf_cd.contDiffAt (S.isOpen_Ω.mem_nhds hz)).of_le (by simp)).mul
        (hψ.1.contDiffAt.of_le (by simp))
    · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
      have hloc : hfun =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [hfun, hw]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hloc
  have hfun_cs : HasCompactSupport hfun := hψ.2.1.mul_left
  have hint0 : (∫ z : Cn n, fderiv ℝ hfun z (coordVec n k)) = 0 :=
    CConvexGromov.integral_fderiv_eq_zero hfun_cd1 hfun_cs (coordVec n k)
  have hset0 : (∫ z in S.Ω, fderiv ℝ hfun z (coordVec n k)) = 0 := by
    rw [← integral_indicator S.isOpen_Ω.measurableSet, ← hint0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S.Ω
    · simp [hz]
    · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
      have hloc : hfun =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [hfun, hw]
      simp [hz, hloc.fderiv_eq]
  have hfd_eq : ∀ z ∈ S.Ω, fderiv ℝ hfun z (coordVec n k) =
      f z * fderiv ℝ ψ z (coordVec n k) +
        PQForm.coeff (classicalDir S k u) I J z * ψ z := fun z hz => by
    have hdf : DifferentiableAt ℝ f z :=
      (hf_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hz)
    have hdψ : DifferentiableAt ℝ ψ z := (hψ.1.differentiable (by simp)) z
    have hmul := (hdf.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv
    change fderiv ℝ (f * ψ) z (coordVec n k) = _
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hcd : PQForm.coeff (classicalDir S k u) I J z = fderiv ℝ f z (coordVec n k) := by
      change C83.W9.fderivLim S.Ω f z (coordVec n k) = fderiv ℝ f z (coordVec n k)
      rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω f hz]
    rw [hcd]
    ring
  have hfd_psi := isTestFnOn_fderiv_apply hψ (coordVec n k)
  have hi1 : IntegrableOn (fun z => f z * fderiv ℝ ψ z (coordVec n k)) S.Ω volume :=
    integrableOn_coeff_mul_testFn S hu_l2 I J hfd_psi.1.continuous hfd_psi.2.1
  have hi2 : IntegrableOn (fun z => PQForm.coeff (classicalDir S k u) I J z * ψ z) S.Ω volume :=
    integrableOn_coeff_mul_testFn S hdu_l2 I J hψ.1.continuous hψ.2.1
  have hsum_int : (∫ z in S.Ω, fderiv ℝ hfun z (coordVec n k)) =
      (∫ z in S.Ω, f z * fderiv ℝ ψ z (coordVec n k)) +
        ∫ z in S.Ω, PQForm.coeff (classicalDir S k u) I J z * ψ z := by
    rw [← MeasureTheory.integral_add hi1 hi2]
    exact MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet hfd_eq
  rw [hset0] at hsum_int
  change ∫ z in S.Ω, f z * fderiv ℝ ψ z (coordVec n k) = _
  linear_combination -hsum_int

lemma partialDirWeak_eq_ae_classicalDir {n p q : ℕ} {S : C83.W9.Setting n}
    (k : Fin (2 * n)) {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    partialDirWeak S u k =ᵐ[S.dVg.restrict S.Ω] classicalDir S k u :=
  partialDirWeak_eq_ae_of_isWeakCoordDeriv k (isWeakCoordDeriv_of_smoothOnClosureW9 S k hu)

lemma isWeakCoordDeriv_cutoff_real {n p q : ℕ} (S : C83.W9.Setting n)
    (k : Fin (2 * n)) {u g : PQForm n p q} (h : IsWeakCoordDeriv S k u g)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) :
    let χC : Cn n → ℂ := fun z => (χ z : ℂ)
    let dχ : Cn n → ℂ := fun z => fderiv ℝ χC z (coordVec n k)
    IsWeakCoordDeriv S k (fun z => χC z • u z) (fun z => χC z • g z + dχ z • u z) := by
  intro χC dχ
  have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hu_cut : C83.W9.MemL2Form S (fun z => χC z • u z) :=
    W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn h.1
  have hg_cut : C83.W9.MemL2Form S (fun z => χC z • g z + dχ z • u z) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add
      (W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn h.2.1)
      (W9KohnNirenberg.memL2Form_smul_continuousOn hdχ_cd.continuous.continuousOn h.1)
  refine ⟨hu_cut, hg_cut, fun I J ψ hψ => ?_⟩
  let ϕ : Cn n → ℂ := fun z => χC z * ψ z
  have hϕ_test : C87.IsTestFnOn S.Ω ϕ := by
    refine ⟨hχC_cd.mul hψ.1, hψ.2.1.mul_left, ?_⟩
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hψ.2.2
    intro z hz
    exact subset_tsupport ψ (mul_ne_zero_iff.mp hz).2
  have htest : (∫ z in S.Ω, PQForm.coeff u I J z * fderiv ℝ ϕ z (coordVec n k)) =
      -∫ z in S.Ω, PQForm.coeff g I J z * ϕ z := h.2.2 I J ϕ hϕ_test
  have hfd_ϕ : ∀ z, fderiv ℝ ϕ z (coordVec n k) =
      χC z * fderiv ℝ ψ z (coordVec n k) + dχ z * ψ z := fun z => by
    have hd1 : DifferentiableAt ℝ χC z := (hχC_cd.differentiable (by simp)) z
    have hd2 : DifferentiableAt ℝ ψ z := (hψ.1.differentiable (by simp)) z
    have hmul := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
    change fderiv ℝ (χC * ψ) z (coordVec n k) = _
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp [dχ]
    ring
  have hdψ := isTestFnOn_fderiv_apply hψ (coordVec n k)
  have hi1 : IntegrableOn (fun z => PQForm.coeff u I J z * (χC z * fderiv ℝ ψ z (coordVec n k)))
      S.Ω volume := by
    have hb := integrableOn_coeff_mul_testFn S h.1 I J
      (hχC_cd.continuous.mul hdψ.1.continuous) hdψ.2.1.mul_left
    exact hb.congr_fun (fun z _ => by simp only [Pi.mul_apply]) S.isOpen_Ω.measurableSet
  have hi2 : IntegrableOn (fun z => PQForm.coeff u I J z * (dχ z * ψ z)) S.Ω volume := by
    have hb := integrableOn_coeff_mul_testFn S h.1 I J
      (hdχ_cd.continuous.mul hψ.1.continuous) hψ.2.1.mul_left
    exact hb.congr_fun (fun z _ => by simp only [Pi.mul_apply]) S.isOpen_Ω.measurableSet
  have hL_eq : (∫ z in S.Ω, PQForm.coeff u I J z * fderiv ℝ ϕ z (coordVec n k)) =
      (∫ z in S.Ω, PQForm.coeff (fun w => χC w • u w) I J z * fderiv ℝ ψ z (coordVec n k)) +
        ∫ z in S.Ω, (dχ z * PQForm.coeff u I J z) * ψ z := by
    have hsum := MeasureTheory.integral_add hi1 hi2
    refine (MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_).trans hsum |>.trans ?_
    · rw [hfd_ϕ z, mul_add]
    · congr 1
      · refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
        rw [show PQForm.coeff (fun w => χC w • u w) I J z = χC z * PQForm.coeff u I J z from
          FormFiber.coeff_smul (χC z) (u z) I J]
        ring
      · refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
        ring
  have hR_eq : (∫ z in S.Ω, PQForm.coeff g I J z * ϕ z) =
      ∫ z in S.Ω, (χC z * PQForm.coeff g I J z) * ψ z := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    dsimp [ϕ]; ring
  have hRHS_eq : (∫ z in S.Ω, PQForm.coeff (fun w => χC w • g w + dχ w • u w) I J z * ψ z) =
      (∫ z in S.Ω, (χC z * PQForm.coeff g I J z) * ψ z) +
        ∫ z in S.Ω, (dχ z * PQForm.coeff u I J z) * ψ z := by
    have ha1 := integrableOn_coeff_mul_testFn S
      (W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn h.2.1)
      I J hψ.1.continuous hψ.2.1
    have ha2 := integrableOn_coeff_mul_testFn S
      (W9KohnNirenberg.memL2Form_smul_continuousOn hdχ_cd.continuous.continuousOn h.1)
      I J hψ.1.continuous hψ.2.1
    have hadd := MeasureTheory.integral_add ha1 ha2
    refine (MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_).trans hadd |>.trans ?_
    · rw [show PQForm.coeff (fun w => χC w • g w + dχ w • u w) I J z =
          PQForm.coeff (fun w => χC w • g w) I J z + PQForm.coeff (fun w => dχ w • u w) I J z from
        FormFiber.coeff_add (χC z • g z) (dχ z • u z) I J, add_mul]
    · congr 1
  rw [hL_eq, hR_eq] at htest
  change ∫ z in S.Ω, PQForm.coeff (fun w => χC w • u w) I J z * fderiv ℝ ψ z (coordVec n k) = _
  rw [hRHS_eq]
  linear_combination htest

/-! ### Cutoff preservation in `DomQ`, `SmoothDomQ` subspace, and `DpqW9 ⊆ SmoothDomQ ⊆ DomQ` -/

lemma isWeakDbar_cutoff_real {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} {g : PQForm n p (q + 1)} (h : C83.W9.IsWeakDbar S u g)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ g_cut : PQForm n p (q + 1),
      C83.W9.IsWeakDbar S (fun z => (χ z : ℂ) • u z) g_cut := by
  let χC : Cn n → ℂ := fun z => (χ z : ℂ)
  have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχC_cs : HasCompactSupport χC := hχ_cs.comp_left Complex.ofReal_zero
  exact ⟨_, Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbarPred_cutoff (q := q + 1)
    S h χC hχC_cd hχC_cs⟩

open Classical in
lemma isDbarStar_cutoff_real {n p q : ℕ} (S : C83.W9.Setting n) (hq : 1 ≤ q)
    {u : PQForm n p q} {w : PQForm n p (q - 1)} (h : C83.W9.IsDbarStar S u w)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    ∃ w_cut : PQForm n p (q - 1),
      C83.W9.IsDbarStar S (fun z => (χ z : ℂ) • u z) w_cut := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  revert w h
  simp only [Nat.succ_sub_one]
  intro w h
  obtain ⟨hqn, hu_l2, hrest⟩ := h
  simp only [Nat.le_add_left 1 r, ↓reduceIte] at hrest
  obtain ⟨hw_l2, hibp⟩ := hrest
  let χC : Cn n → ℂ := fun z => (χ z : ℂ)
  have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχC_cs : HasCompactSupport χC := hχ_cs.comp_left Complex.ofReal_zero
  have hu_cut_l2 : C83.W9.MemL2Form S (fun z => χC z • u z) :=
    W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn hu_l2
  have hw_cut_l2 : C83.W9.MemL2Form S (fun z => χC z • w z) :=
    W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn hw_l2
  let H_u : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)
  let M_flat : PQForm n p r := PQForm.ofCoeff fun I₀ K z =>
    ∑ k : Fin n, if hk : k ∈ K.1 then 0 else
      conj (koszulSign p * wedgeSign K.1 k * dzbar k χC z) *
        PQForm.coeff H_u I₀ (MultiIdx.insert k K hk) z
  let M_u : PQForm n p r := fun z =>
    if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (M_flat z) else 0
  have hHu_euclid : Catlin.Standard.DbarTheory.W9Friedrichs.MemEuclidL2Form S.Ω H_u := by
    have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu_l2
    have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr fun I J => ?_
    have heq_coeff : S.Ω.indicator (PQForm.coeff H_u I J) =
        fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1),
          ((if z ∈ S.Ω then (S.kappa z : ℂ) *
            (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det else 0) *
            S.Ω.indicator (PQForm.coeff u I' J') z) := by
      ext z
      by_cases hz : z ∈ S.Ω
      · rw [Set.indicator_of_mem hz]
        change FormFiber.coeff ((S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)) I J = _
        rw [FormFiber.coeff_smul, C83.W9.metricSharp,
          C87.exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        simp only [hz, ↓reduceIte, Set.indicator_of_mem]
        dsimp only [PQForm.coeff, FormFiber.coeff]; ring
      · simp [hz]
    rw [heq_coeff]
    refine MeasureTheory.memLp_finsetSum _ fun I' _ => MeasureTheory.memLp_finsetSum _ fun J' _ => ?_
    let cfn : Cn n → ℂ := fun z => if z ∈ S.Ω then (S.kappa z : ℂ) *
      (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
      (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det else 0
    have hcont_cl : ContinuousOn (fun z => (S.kappa z : ℂ) *
        (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
        (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) (closure S.Ω) := by
      refine (Complex.ofRealCLM.continuous.comp_continuousOn S.continuousOn_kappa_closure).mul ?_ |>.mul ?_
      · have hdet : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ =>
            (S.contDiffOn_inv_G _ _).continuousOn.mono S.closure_sub_Nhd)
      · have hdet : (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin (r + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin (r + 1), (S.G z)⁻¹ (J'.toTuple (σ k)) (J.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ =>
            (S.contDiffOn_inv_G _ _).continuousOn.mono S.closure_sub_Nhd)
    obtain ⟨M, hM⟩ := (S.isCompact_closure.image_of_continuousOn hcont_cl).isBounded.subset_closedBall 0
    have hcfn_m : AEStronglyMeasurable cfn volume := by
      rw [show cfn = S.Ω.indicator (fun z => (S.kappa z : ℂ) *
        (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
        (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) from by ext z; by_cases hz : z ∈ S.Ω <;> simp [cfn, hz]]
      exact (aestronglyMeasurable_indicator_iff S.isOpen_Ω.measurableSet).mpr
        ((hcont_cl.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet)
    refine (hu_lp I' J').of_le_mul (c := max M 0)
      (hcfn_m.mul (hu_lp I' J').aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hz : z ∈ S.Ω
    · simp only [hz, ↓reduceIte]
      have hz_mem := hM ⟨z, subset_closure hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
      exact hz_mem.trans (le_max_left _ _)
    · simp [hz]
  have hMflat_euclid : Catlin.Standard.DbarTheory.W9Friedrichs.MemEuclidL2Form S.Ω M_flat := by
    have hHu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hHu_euclid
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr fun I₀ K => ?_
    have heq_coeff : S.Ω.indicator (PQForm.coeff M_flat I₀ K) =
        fun z => ∑ k : Fin n, if hk : k ∈ K.1 then 0 else
          conj (koszulSign p * wedgeSign K.1 k * dzbar k χC z) *
            S.Ω.indicator (PQForm.coeff H_u I₀ (MultiIdx.insert k K hk)) z := by
      ext z
      by_cases hz : z ∈ S.Ω
      · simp only [hz, Set.indicator_of_mem, M_flat, PQForm.coeff_ofCoeff]
      · simp [hz]
    rw [heq_coeff]
    refine MeasureTheory.memLp_finsetSum _ fun k _ => ?_
    by_cases hk : k ∈ K.1
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      have h1 : ContDiff ℝ ∞ (fun z => dzbar k χC z) := by
        have : dzbar k χC = CConvexGromov.dbarPartial k χC := funext fun z => dzbar_eq_dbarPartial k χC z
        rw [this]
        exact CConvexGromov.contDiff_dbarPartial hχC_cd (by simp) k
      have hdz_cd : ContDiff ℝ ∞ (fun z => conj (koszulSign p * wedgeSign K.1 k * dzbar k χC z)) :=
        Complex.conjCLE.contDiff.comp (contDiff_const.mul h1)
      have hdz_cs : HasCompactSupport (fun z => conj (koszulSign p * wedgeSign K.1 k * dzbar k χC z)) := by
        refine hχC_cs.mono' fun z hz => by
          by_contra hnot
          have hev : χC =ᶠ[𝓝 z] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport χC)ᶜ, (isClosed_tsupport χC).isOpen_compl.mem_nhds hnot,
               fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
          have hfd : fderiv ℝ χC z = 0 := by rw [hev.fderiv_eq]; simp
          exact hz (by simp [dzbar, dzbarDir, hfd])
      obtain ⟨M, hM⟩ := hdz_cs.exists_bound_of_continuous hdz_cd.continuous
      refine (hHu_lp I₀ (MultiIdx.insert k K hk)).of_le_mul (c := max M 0)
        (hdz_cd.continuous.aestronglyMeasurable.mul (hHu_lp I₀ _).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
  have hMu_l2 : C83.W9.MemL2Form S M_u := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form]
    have hMf_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hMflat_euclid
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr fun I K => ?_
    have heq_coeff : S.Ω.indicator (PQForm.coeff M_u I K) =
        fun z => ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r,
          ((if z ∈ S.Ω then ((S.kappa z)⁻¹ : ℂ) *
            ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K'.toTuple K.toTuple).det else 0) *
            S.Ω.indicator (PQForm.coeff M_flat I' K') z) := by
      ext z
      by_cases hz : z ∈ S.Ω
      · rw [Set.indicator_of_mem hz]
        change FormFiber.coeff (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (M_flat z) else 0) I K = _
        have hzN : z ∈ S.Nhd := S.sub_Nhd hz
        simp only [hzN, ↓reduceIte]
        rw [FormFiber.coeff_smul, C83.W9.metricFlat, C87.exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K' _ => ?_
        simp only [hz, ↓reduceIte, Set.indicator_of_mem]
        dsimp only [PQForm.coeff, FormFiber.coeff]; ring
      · simp [hz]
    rw [heq_coeff]
    refine MeasureTheory.memLp_finsetSum _ fun I' _ => MeasureTheory.memLp_finsetSum _ fun K' _ => ?_
    let cfn : Cn n → ℂ := fun z => if z ∈ S.Ω then ((S.kappa z)⁻¹ : ℂ) *
      ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
      ((S.G z).submatrix K'.toTuple K.toTuple).det else 0
    have hcont_cl : ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ) *
        ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
        ((S.G z).submatrix K'.toTuple K.toTuple).det) (closure S.Ω) := by
      refine (ContinuousOn.inv₀ (Complex.ofRealCLM.continuous.comp_continuousOn S.continuousOn_kappa_closure)
        fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.closure_sub_Nhd hz)).ne').mul ?_ |>.mul ?_
      · have hdet : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ => (S.smooth_G _ _).continuousOn.mono S.closure_sub_Nhd)
      · have hdet : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin r, S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ => (S.smooth_G _ _).continuousOn.mono S.closure_sub_Nhd)
    obtain ⟨M, hM⟩ := (S.isCompact_closure.image_of_continuousOn hcont_cl).isBounded.subset_closedBall 0
    have hcfn_m : AEStronglyMeasurable cfn volume := by
      rw [show cfn = S.Ω.indicator (fun z => ((S.kappa z)⁻¹ : ℂ) *
        ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
        ((S.G z).submatrix K'.toTuple K.toTuple).det) from by ext z; by_cases hz : z ∈ S.Ω <;> simp [cfn, hz]]
      exact (aestronglyMeasurable_indicator_iff S.isOpen_Ω.measurableSet).mpr
        ((hcont_cl.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet)
    refine (hMf_lp I' K').of_le_mul (c := max M 0)
      (hcfn_m.mul (hMf_lp I' K').aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hz : z ∈ S.Ω
    · simp only [hz, ↓reduceIte]
      have hz_mem := hM ⟨z, subset_closure hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
      exact hz_mem.trans (le_max_left _ _)
    · simp [hz]
  refine ⟨fun z => χC z • w z - M_u z, hqn, hu_cut_l2, ?_⟩
  simp only [Nat.le_add_left 1 r, ↓reduceIte]
  refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hw_cut_l2 hMu_l2, fun v g hvg => ?_⟩
  let K_v : PQForm n p (r + 1) := PQForm.ofCoeff fun I₀ J w' =>
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 χC w' * PQForm.coeff v I₀ (J.erasePred k.1 k.2) w'
  have hKv_l2 : C83.W9.MemL2Form S K_v := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form]
    have hv_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S v).mp hvg.1
    have hv_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hv_e
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr fun I₀ J => ?_
    have heq_coeff : S.Ω.indicator (PQForm.coeff K_v I₀ J) =
        fun z => ∑ k ∈ J.1.attach, (koszulSign p * wedgeSign J.1 k.1 * dzbar k.1 χC z) *
          S.Ω.indicator (PQForm.coeff v I₀ (J.erasePred k.1 k.2)) z := by
      ext z
      by_cases hz : z ∈ S.Ω
      · simp only [hz, Set.indicator_of_mem, K_v, PQForm.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · simp [hz]
    rw [heq_coeff]
    refine MeasureTheory.memLp_finsetSum _ fun k _ => ?_
    have h1 : ContDiff ℝ ∞ (fun z => dzbar k.1 χC z) := by
      have : dzbar k.1 χC = CConvexGromov.dbarPartial k.1 χC := funext fun z => dzbar_eq_dbarPartial k.1 χC z
      rw [this]
      exact CConvexGromov.contDiff_dbarPartial hχC_cd (by simp) k.1
    have hdz_cd : ContDiff ℝ ∞ (fun z => koszulSign p * wedgeSign J.1 k.1 * dzbar k.1 χC z) :=
      contDiff_const.mul h1
    have hdz_cs : HasCompactSupport (fun z => koszulSign p * wedgeSign J.1 k.1 * dzbar k.1 χC z) := by
      refine hχC_cs.mono' fun z hz => by
        by_contra hnot
        have hev : χC =ᶠ[𝓝 z] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport χC)ᶜ, (isClosed_tsupport χC).isOpen_compl.mem_nhds hnot,
             fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
        have hfd : fderiv ℝ χC z = 0 := by rw [hev.fderiv_eq]; simp
        exact hz (by simp [dzbar, dzbarDir, hfd])
    obtain ⟨M, hM⟩ := hdz_cs.exists_bound_of_continuous hdz_cd.continuous
    refine (hv_lp I₀ (J.erasePred k.1 k.2)).of_le_mul (c := max M 0)
      (hdz_cd.continuous.aestronglyMeasurable.mul (hv_lp I₀ _).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
  have hcut_weak := Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbarPred_cutoff
    S hvg χC hχC_cd hχC_cs
  have hibp_cut := hibp (fun z => χC z • v z) (fun z => χC z • g z + K_v z) hcut_weak
  have hreal_l : S.l2Inner g (fun z => χC z • u z) = S.l2Inner (fun z => χC z • g z) u := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have hsm1 : S.fiberInner z (g z) (χC z • u z) =
        conj (χC z) * S.fiberInner z (g z) (u z) :=
      C87.fiberMetricInner_smul_right _ _ _ _
    have hsm2 : S.fiberInner z (χC z • g z) (u z) =
        χC z * S.fiberInner z (g z) (u z) :=
      C87.fiberMetricInner_smul_left _ _ _ _
    have hc_real : conj (χC z) = χC z := Complex.conj_ofReal (χ z)
    rw [hsm1, hsm2, hc_real]
  have hreal_r : S.l2Inner (fun z => χC z • v z) w = S.l2Inner v (fun z => χC z • w z) := by
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have hsm1 : S.fiberInner z (χC z • v z) (w z) =
        χC z * S.fiberInner z (v z) (w z) :=
      C87.fiberMetricInner_smul_left _ _ _ _
    have hsm2 : S.fiberInner z (v z) (χC z • w z) =
        conj (χC z) * S.fiberInner z (v z) (w z) :=
      C87.fiberMetricInner_smul_right _ _ _ _
    have hc_real : conj (χC z) = χC z := Complex.conj_ofReal (χ z)
    rw [hsm1, hsm2, hc_real]
  have hMv_eq : S.l2Inner v M_u = S.l2Inner K_v u := by
    rw [l2Inner_eq_setIntegral_orthoInner, l2Inner_eq_setIntegral_orthoInner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have hzN : z ∈ S.Nhd := S.sub_Nhd hz
    have hsh : (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (M_u z) = M_flat z := by
      simp only [M_u, hzN, ↓reduceIte]
      rw [setting_metricSharp_smul, C83.W9.metricSharp_metricFlat (S.isUnit_det_G hzN),
        smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]
    rw [hsh]
    change C87.orthoInner (v z) (M_flat z) = C87.orthoInner (K_v z) (H_u z)
    unfold C87.orthoInner
    refine Finset.sum_congr rfl fun I₀ _ => ?_
    change (∑ K : MultiIdx n r, FormFiber.coeff (v z) I₀ K *
          conj (FormFiber.coeff (M_flat z) I₀ K)) =
        ∑ J : MultiIdx n (r + 1), FormFiber.coeff (K_v z) I₀ J *
          conj (FormFiber.coeff (H_u z) I₀ J)
    have hswapL : (∑ K : MultiIdx n r, FormFiber.coeff (v z) I₀ K *
          conj (FormFiber.coeff (M_flat z) I₀ K)) =
        ∑ K : MultiIdx n r, ∑ k : Fin n,
          if hk : k ∉ K.1 then
            (koszulSign p * wedgeSign K.1 k * dzbar k χC z * FormFiber.coeff (v z) I₀ K) *
              conj (PQForm.coeff H_u I₀ (MultiIdx.insert k K hk) z)
          else 0 := by
      refine Finset.sum_congr rfl fun K _ => ?_
      change FormFiber.coeff (v z) I₀ K *
          conj (∑ k : Fin n, if hk : k ∈ K.1 then 0 else
            conj (koszulSign p * wedgeSign K.1 k * dzbar k χC z) *
              PQForm.coeff H_u I₀ (MultiIdx.insert k K hk) z) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ K.1
      · simp [hk]
      · simp only [hk, not_false_eq_true, ↓reduceDIte, map_mul, Complex.conj_conj]
        ring
    have hR0 : (∑ J : MultiIdx n (r + 1), FormFiber.coeff (K_v z) I₀ J *
          conj (FormFiber.coeff (H_u z) I₀ J)) =
        ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
          (koszulSign p * wedgeSign J.1 k.1 * dzbar k.1 χC z *
            FormFiber.coeff (v z) I₀ (MultiIdx.erase J k.1 k.2)) *
            conj (PQForm.coeff H_u I₀ J z) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [K_v, PQForm.coeff_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he_eq : J.erasePred k.1 k.2 = J.erase k.1 k.2 := rfl
      rw [he_eq]
      dsimp only [FormFiber.coeff]
      ring
    rw [hR0, MultiIdx.sum_attach_eq_sum_insert (n := n) (q := r)
      (fun k J hk => (koszulSign p * wedgeSign J.1 k * dzbar k χC z *
        FormFiber.coeff (v z) I₀ (MultiIdx.erase J k hk)) * conj (PQForm.coeff H_u I₀ J z))]
    refine hswapL.trans (Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k ∈ K.1
    · simp [hk]
    · simp only [hk, not_false_eq_true, ↓reduceDIte, MultiIdx.erase_insert, MultiIdx.coe_insert,
        wedgeSign_insert_self]
  have hg_cut_l2 : C83.W9.MemL2Form S (fun z => χC z • g z) :=
    W9KohnNirenberg.memL2Form_smul_continuousOn hχC_cd.continuous.continuousOn hvg.2.1
  have hibp_split : S.l2Inner (fun z => χC z • g z + K_v z) u =
      S.l2Inner (fun z => χC z • g z) u + S.l2Inner K_v u :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hg_cut_l2 hKv_l2 hu_l2
  have hsub_r : S.l2Inner v (fun z => χC z • w z - M_u z) =
      S.l2Inner v (fun z => χC z • w z) - S.l2Inner v M_u :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right hvg.1 hw_cut_l2 hMu_l2
  rw [hreal_l, hsub_r]
  rw [hibp_split, hreal_r] at hibp_cut
  linear_combination hibp_cut + hMv_eq

lemma domQ_cutoff_real {n p q : ℕ} (S : C83.W9.Setting n) (hq : 1 ≤ q)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) :
    (fun z => (χ z : ℂ) • u z) ∈ C83.W9.DomQ S p q :=
  ⟨isWeakDbar_cutoff_real S (S.weakDbar_spec hu.1) hχ_cd hχ_cs,
   isDbarStar_cutoff_real S hq (S.dbarStar_spec hu.2) hχ_cd hχ_cs⟩

lemma vanishesNormalIntrinsic_zero {n p q : ℕ} (S : C83.W9.Setting n) (z : Cn n) :
    BoundaryCoords.VanishesNormalIntrinsic S z (0 : FormFiber n p q) := by
  intro ρ Vρ _ _ om _ _ I J _
  unfold C83.W9.coframeCoeff C87.frameCoeff C87.exteriorMap
  simp

lemma vanishesNormalIntrinsic_add {n p q : ℕ} (S : C83.W9.Setting n) (z : Cn n)
    {f g : FormFiber n p q}
    (hf : BoundaryCoords.VanishesNormalIntrinsic S z f)
    (hg : BoundaryCoords.VanishesNormalIntrinsic S z g) :
    BoundaryCoords.VanishesNormalIntrinsic S z (f + g) := by
  intro ρ Vρ hz hρ om hom hom_n I J hmemJ
  have hlin : C83.W9.coframeCoeff om (f + g) = C83.W9.coframeCoeff om f + C83.W9.coframeCoeff om g := by
    simp [C83.W9.coframeCoeff, C87.frameCoeff_add]
  change (C83.W9.coframeCoeff om (f + g)).coeff I J = 0
  rw [hlin, FormFiber.coeff_add, hf ρ Vρ hz hρ om hom hom_n I J hmemJ,
    hg ρ Vρ hz hρ om hom hom_n I J hmemJ, add_zero]

lemma vanishesNormalIntrinsic_smul {n p q : ℕ} (S : C83.W9.Setting n) (z : Cn n)
    (c : ℂ) {f : FormFiber n p q} (hf : BoundaryCoords.VanishesNormalIntrinsic S z f) :
    BoundaryCoords.VanishesNormalIntrinsic S z (c • f) := by
  intro ρ Vρ hz hρ om hom hom_n I J hmemJ
  have hlin : C83.W9.coframeCoeff om (c • f) = c • C83.W9.coframeCoeff om f := by
    simp [C83.W9.coframeCoeff, C87.frameCoeff_smul]
  change (C83.W9.coframeCoeff om (c • f)).coeff I J = 0
  rw [hlin, FormFiber.coeff_smul, hf ρ Vρ hz hρ om hom hom_n I J hmemJ, mul_zero]

lemma smoothDomQ_zero {n p q : ℕ} (S : C83.W9.Setting n) :
    (0 : PQForm n p q) ∈ SmoothDomQ S p q :=
  ⟨Catlin.Standard.DbarTheory.W9Friedrichs.smoothOnClosureW9_of_contDiff S.isOpen_Ω contDiff_const,
   fun z _ => vanishesNormalIntrinsic_zero S z⟩

lemma smoothDomQ_add {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) (hv : v ∈ SmoothDomQ S p q) :
    u + v ∈ SmoothDomQ S p q :=
  ⟨smoothOnClosureW9_add S hu.1 hv.1, fun z hz => vanishesNormalIntrinsic_add S z (hu.2 z hz) (hv.2 z hz)⟩

lemma smoothDomQ_smul {n p q : ℕ} {S : C83.W9.Setting n} (c : ℂ)
    {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    c • u ∈ SmoothDomQ S p q :=
  ⟨smoothOnClosureW9_smul S c hu.1, fun z hz => vanishesNormalIntrinsic_smul S z c (hu.2 z hz)⟩

lemma smoothDomQ_sub {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) (hv : v ∈ SmoothDomQ S p q) :
    u - v ∈ SmoothDomQ S p q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v]
  exact smoothDomQ_add hu (smoothDomQ_smul (-1) hv)

lemma smoothDomQ_smul_real {n p q : ℕ} {S : C83.W9.Setting n}
    {η : Cn n → ℝ} (hη : ContDiff ℝ ∞ η) {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    (fun z => (η z : ℂ) • u z) ∈ SmoothDomQ S p q :=
  ⟨smoothOnClosureW9_smul_real S hη hu.1, fun z hz => vanishesNormalIntrinsic_smul S z _ (hu.2 z hz)⟩

lemma smoothDomQ_subset_domQ {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hqn : q ≤ n) {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    u ∈ C83.W9.DomQ S p q :=
  (BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hu.1 hu.2).1

lemma dpqW9_subset_smoothDomQ {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {ϕ : PQForm n p q} (hϕ : ϕ ∈ C83.W9.DpqW9 S U p q) :
    ϕ ∈ SmoothDomQ S p q := by
  refine ⟨hϕ.2.2.1, fun z hz => ?_⟩
  by_cases hzU : z ∈ U
  · have hzUc := hU_sub hzU
    exact (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz
      (sys.Uc_sub_Nhd hzUc) (sys.Uc_sub_Vr hzUc) (ϕ z)).mpr (hϕ.2.2.2.2 z ⟨hz, hzU⟩)
  · obtain ⟨K, _, hK_sub, hK_zero⟩ := hϕ.2.2.2.1
    have hz_cl : z ∈ closure S.Ω := frontier_subset_closure hz
    have hz_nK : z ∉ K := fun hm => hzU (hK_sub hm).1
    rw [hK_zero z hz_cl hz_nK]
    exact vanishesNormalIntrinsic_zero S z

lemma classicalEnergy_eq_Q1Diag_of_smoothDomQ {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hqn : q ≤ n) {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) :
    S.classicalEnergy u = S.Q1Diag u := by
  obtain ⟨_, hdb, hds⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hu.1 hu.2
  have hdb_ae := weakDbar_eq_ae_of_isWeakDbar hdb
  have hds_ae := dbarStar_eq_ae_of_isDbarStar hds
  unfold C83.W9.Setting.classicalEnergy C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae hdb_ae, l2NormSq_congr_ae hds_ae]

lemma l2NormSq_add_le {n p q : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    S.l2NormSq (u + v) ≤ 2 * S.l2NormSq u + 2 * S.l2NormSq v := by
  have huv := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hu hv
  have h1 : S.l2NormSq (u + v) =
      S.l2NormSq u + 2 * (S.l2Inner u v).re + S.l2NormSq v := by
    rw [← l2Inner_self_re huv,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hu hv huv,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hu hu hv,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hv hu hv,
      S.l2Inner_symm v u]
    simp only [Complex.add_re, Complex.conj_re, l2Inner_self_re hu, l2Inner_self_re hv]
    ring
  have hcs := l2Inner_cauchySchwarz_re hu hv
  have hsq : 2 * (S.l2Inner u v).re ≤ S.l2NormSq u + S.l2NormSq v := by
    have h0 := sq_nonneg (S.l2Norm u - S.l2Norm v)
    have hnu : S.l2Norm u ^ 2 = S.l2NormSq u := by
      rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg _)]
    have hnv : S.l2Norm v ^ 2 = S.l2NormSq v := by
      rw [C83.W9.Setting.l2Norm, Real.sq_sqrt (S.l2NormSq_nonneg _)]
    have hle : (S.l2Inner u v).re ≤ S.l2Norm u * S.l2Norm v := (le_abs_self _).trans hcs
    nlinarith
  linarith

lemma l2NormSq_sum_le {ι : Type*} [Fintype ι] {n p q : ℕ} {S : C83.W9.Setting n}
    (s : Finset ι) (u : ι → PQForm n p q) (hu : ∀ i ∈ s, C83.W9.MemL2Form S (u i)) :
    S.l2NormSq (∑ i ∈ s, u i) ≤ (s.card : ℝ) * ∑ i ∈ s, S.l2NormSq (u i) := by
  classical
  let x : ι → L2G S p q := fun i => if h : i ∈ s then L2G.ofForm (u i) (hu i h) else 0
  have hsum_rep : ∀ t : Finset ι, t ⊆ s →
      C83.W9.MemL2Form S (∑ i ∈ t, u i) ∧
      (∑ i ∈ t, x i).rep =ᵐ[S.dVg.restrict S.Ω] (∑ i ∈ t, u i) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨C83.W9.MemL2Form.zero S, L2G.rep_zero⟩
    | insert a t ha ih =>
      have ha_s : a ∈ s := ht (Finset.mem_insert_self a t)
      have ht_s : t ⊆ s := fun i hi => ht (Finset.mem_insert_of_mem hi)
      obtain ⟨ht_mem, ht_ae⟩ := ih ht_s
      have ha_mem : C83.W9.MemL2Form S (u a) := hu a ha_s
      have ha_ae : (x a).rep =ᵐ[S.dVg.restrict S.Ω] u a := by
        simp only [x, ha_s, ↓reduceDIte]
        exact L2G.rep_ofForm ha_mem
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add ha_mem ht_mem, ?_⟩
      exact (L2G.rep_add (x a) (∑ i ∈ t, x i)).trans (ha_ae.add ht_ae)
  obtain ⟨hs_mem, hs_ae⟩ := hsum_rep s Finset.Subset.rfl
  have hnorm_sum : S.l2NormSq (∑ i ∈ s, u i) = ‖∑ i ∈ s, x i‖ ^ 2 := by
    rw [l2NormSq_congr_ae hs_ae.symm, ← L2G.norm_sq_eq (∑ i ∈ s, x i)]
  have hnorm_each : ∀ i ∈ s, ‖x i‖ ^ 2 = S.l2NormSq (u i) := fun i hi => by
    have hae : (x i).rep =ᵐ[S.dVg.restrict S.Ω] u i := by
      simp only [x, hi, ↓reduceDIte]
      exact L2G.rep_ofForm (hu i hi)
    rw [L2G.norm_sq_eq (x i), l2NormSq_congr_ae hae]
  rw [hnorm_sum]
  calc ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s x) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ) * ∑ i ∈ s, S.l2NormSq (u i) := by
        congr 1; exact Finset.sum_congr rfl fun i hi => hnorm_each i hi

lemma Q1Diag_add_le {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u + v) ≤ 2 * S.Q1Diag u + 2 * S.Q1Diag v := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_add_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_add_ae hq hu.2 hv.2)]
  have h1 := l2NormSq_add_le hdb_u hdb_v
  have h2 := l2NormSq_add_le hds_u hds_v
  have h3 := l2NormSq_add_le hu_l2 hv_l2
  linarith

lemma Q1Diag_sum_le {ι : Type*} [Fintype ι] {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    (hqn : q ≤ n)
    (s : Finset ι) (u : ι → PQForm n p q) (hu : ∀ i ∈ s, u i ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (∑ i ∈ s, u i) ≤ (s.card : ℝ) * ∑ i ∈ s, S.Q1Diag (u i) := by
  classical
  have hmem_each : ∀ i ∈ s, C83.W9.MemL2Form S (u i) ∧
      C83.W9.MemL2Form S (S.weakDbar (u i)) ∧ C83.W9.MemL2Form S (S.dbarStar (u i)) :=
    fun i hi => memL2Form_weakDbar_of_domQ (hu i hi)
  have hsum_dom : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, u i) ∈ C83.W9.DomQ S p q ∧
      S.weakDbar (∑ i ∈ t, u i) =ᵐ[S.dVg.restrict S.Ω] (∑ i ∈ t, S.weakDbar (u i)) ∧
      S.dbarStar (∑ i ∈ t, u i) =ᵐ[S.dVg.restrict S.Ω] (∑ i ∈ t, S.dbarStar (u i)) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨⟨⟨0, isWeakDbar_zero S⟩, ⟨0, isDbarStar_zero S (by omega)⟩⟩, ?_, ?_⟩
      · exact isWeakDbar_unique (S.weakDbar_spec ⟨0, isWeakDbar_zero S⟩) (isWeakDbar_zero S)
      · exact W9KohnNirenberg.isDbarStar_unique_ae
          (S.dbarStar_spec ⟨0, isDbarStar_zero S (by omega)⟩) (isDbarStar_zero S (by omega))
    | insert a t ha ih =>
      obtain ⟨ht_dom, ht_db, ht_ds⟩ := ih (fun i hi => ht (Finset.mem_insert_of_mem hi))
      have ha_dom := hu a (ht (Finset.mem_insert_self a t))
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨mem_domQ_add hq ha_dom ht_dom, ?_, ?_⟩
      · exact (weakDbar_add_ae ha_dom.1 ht_dom.1).trans
          (Filter.EventuallyEq.rfl.add ht_db)
      · exact (dbarStar_add_ae hq ha_dom.2 ht_dom.2).trans
          (Filter.EventuallyEq.rfl.add ht_ds)
  obtain ⟨_, hs_db, hs_ds⟩ := hsum_dom s Finset.Subset.rfl
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae hs_db, l2NormSq_congr_ae hs_ds]
  have h1 := l2NormSq_sum_le s (fun i => S.weakDbar (u i)) fun i hi => (hmem_each i hi).2.1
  have h2 := l2NormSq_sum_le s (fun i => S.dbarStar (u i)) fun i hi => (hmem_each i hi).2.2
  have h3 := l2NormSq_sum_le s u fun i hi => (hmem_each i hi).1
  simp only [Finset.sum_add_distrib, mul_add]
  linarith

lemma l2NormSq_le_euclid {n p q : ℕ} (S : C83.W9.Setting n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      S.l2NormSq u ≤ C * ∑ IJ : FormIdx n p q, ∫ z in S.Ω, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
  obtain ⟨_, c₂, _, _, hbd⟩ := exists_fiberNormSq_bounds S p q
  obtain ⟨_, κ₁, _, hκ₁_ge, hκ_bd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  let C : ℝ := max (c₂ * κ₁) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun u hu => ?_⟩
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu
  have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      (MeasureTheory.volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hκ_top : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [C83.W9.Setting.l2NormSq, C83.W9.Setting.dVg,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hκ_aem hκ_top _ S.isOpen_Ω.measurableSet]
  have hint_L : MeasureTheory.IntegrableOn (fun z => S.kappa z * S.fiberNormSq z (u z))
      S.Ω MeasureTheory.volume := by
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.integrableOn_metricMeasure_iff
      S.isOpen_Ω S.continuousOn_kappa_closure
      (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))).mp hu.2 |>.congr_fun
      (fun z _ => by simp [smul_eq_mul]) S.isOpen_Ω.measurableSet
  have hint_c : ∀ IJ : FormIdx n p q,
      MeasureTheory.IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) S.Ω MeasureTheory.volume :=
    fun IJ => ((MeasureTheory.memLp_two_iff_integrable_sq_norm
      ((hu_lp IJ.1 IJ.2).aestronglyMeasurable)).mp (hu_lp IJ.1 IJ.2)).integrableOn.congr_fun
      (fun z hz => by simp [Set.indicator_of_mem hz]) S.isOpen_Ω.measurableSet
  have hint_R : MeasureTheory.IntegrableOn
      (fun z => C * ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) S.Ω MeasureTheory.volume :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun IJ _ => hint_c IJ).const_mul C
  have hcongr_L : (∫ z in S.Ω, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberNormSq z (u z)) =
      ∫ z in S.Ω, S.kappa z * S.fiberNormSq z (u z) :=
    MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => by
      rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, smul_eq_mul]
  have hsum_R : (∫ z in S.Ω, C * ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) =
      C * ∑ IJ : FormIdx n p q, ∫ z in S.Ω, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun IJ _ => hint_c IJ]
  rw [hcongr_L, ← hsum_R]
  refine MeasureTheory.setIntegral_mono_on hint_L hint_R S.isOpen_Ω.measurableSet fun z hz => ?_
  have hz_cl : z ∈ closure S.Ω := subset_closure hz
  have h1 := (hbd z hz_cl (u z)).2
  have h2 := (hκ_bd z hz_cl).2
  have hfn_nn : 0 ≤ S.fiberNormSq z (u z) := C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hnorm_sq : ‖u z‖ ^ 2 = ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
    rw [FormFiber.norm_sq_eq, ← Fintype.sum_prod_type']
    rfl
  calc S.kappa z * S.fiberNormSq z (u z)
      ≤ κ₁ * (c₂ * ‖u z‖ ^ 2) := mul_le_mul h2 h1 hfn_nn (by linarith [S.kappa_pos (S.sub_Nhd hz), h2])
    _ = (c₂ * κ₁) * ‖u z‖ ^ 2 := by ring
    _ ≤ C * ‖u z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ = C * ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by rw [hnorm_sq]

lemma Q1Diag_sub_eq_classical_of_smoothDomQ {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hq : 1 ≤ q) (hqn : q ≤ n)
    {φ u : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q) (hu : u ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (φ - u) = S.l2NormSq (S.dbar φ - S.weakDbar u) +
      S.l2NormSq (S.vartheta φ - S.dbarStar u) + S.l2NormSq (φ - u) := by
  obtain ⟨_, hdb_φ, hds_φ⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have hdb_ae := (weakDbar_sub_ae (smoothDomQ_subset_domQ hp hqn hφ).1 hu.1).trans
    ((weakDbar_eq_ae_of_isWeakDbar hdb_φ).sub Filter.EventuallyEq.rfl)
  have hds_ae := (dbarStar_sub_ae hq (smoothDomQ_subset_domQ hp hqn hφ).2 hu.2).trans
    ((dbarStar_eq_ae_of_isDbarStar hds_φ).sub Filter.EventuallyEq.rfl)
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae hdb_ae, l2NormSq_congr_ae hds_ae]

end L2GAndWeakInfra

section SmoothH1ClosureBasics

lemma l2NormSq_le_Q1Diag {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) :
    S.l2NormSq u ≤ S.Q1Diag u := by
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  linarith [S.l2NormSq_nonneg (S.weakDbar u), S.l2NormSq_nonneg (S.dbarStar u)]

lemma gradL2Inner_re_le {n p q : ℕ} (S : C83.W9.Setting n) (u v : PQForm n p q) :
    (gradL2Inner S u v).re ≤ gradL2NormSq S u + gradL2NormSq S v / 4 := by
  unfold gradL2Inner gradL2NormSq
  rw [Complex.re_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := l2Inner_cauchySchwarz_re (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S v k)
  have hu := Real.sq_sqrt (S.l2NormSq_nonneg (partialDirWeak S u k))
  have hv := Real.sq_sqrt (S.l2NormSq_nonneg (partialDirWeak S v k))
  simp only [C83.W9.Setting.l2Norm] at h
  nlinarith [le_abs_self (S.l2Inner (partialDirWeak S u k) (partialDirWeak S v k)).re,
    sq_nonneg (Real.sqrt (S.l2NormSq (partialDirWeak S u k)) -
      Real.sqrt (S.l2NormSq (partialDirWeak S v k)) / 2)]

lemma gradL2NormSq_zero {n p q : ℕ} (S : C83.W9.Setting n) :
    gradL2NormSq S (0 : PQForm n p q) = 0 := by
  unfold gradL2NormSq
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [l2NormSq_congr_ae (partialDirWeak_eq_ae_of_isWeakCoordDeriv k (isWeakCoordDeriv_zero S k))]
  simp

lemma Q1Diag_zero_of_le {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    S.Q1Diag (0 : PQForm n p q) = 0 := by
  have h0 : (0 : PQForm n p q) ∈ C83.W9.DomQ S p q :=
    smoothDomQ_subset_domQ hp hqn (smoothDomQ_zero S)
  rw [← Q1_self_re h0]
  have h := Q1_smul_left hq1 (0 : ℂ) (v := (0 : PQForm n p q)) h0
  rw [zero_smul, zero_mul] at h
  rw [h, Complex.zero_re]

lemma inSmoothH1Closure_of_smoothDomQ {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {φ : PQForm n p q}
    (hφ : φ ∈ SmoothDomQ S p q) : InSmoothH1Closure S p q φ := by
  refine ⟨smoothDomQ_subset_domQ hp hqn hφ,
    fun k => ⟨_, isWeakCoordDeriv_of_smoothOnClosureW9 S k hφ.1⟩, fun _ => φ, fun _ => hφ, ?_⟩
  simp only [sub_self, Q1Diag_zero_of_le S hp hq1 hqn, gradL2NormSq_zero, add_zero]
  exact tendsto_const_nhds

end SmoothH1ClosureBasics

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

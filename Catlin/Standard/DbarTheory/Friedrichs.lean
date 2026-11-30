import Mathlib
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Catlin.Core.Forms
import Catlin.Core.Wirtinger
import Catlin.Core.Domain
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Standard.Mkh.PartAMollify
import CConvexGromov.Standard.Mkh.WeakLeibniz
import CConvexGromov.Standard.Mkh.PartFHardy
import CConvexGromov.Paper.S18.Lem_18_23_8
import CConvexGromov.Paper.S18.Lem_18_23_26
import CConvexGromov.Paper.S18.Lem_18_27_6
import CConvexGromov.Paper.S18.Lem_18_27_10
import CConvexGromov.Paper.S18.Lem_18_27_11
import CConvexGromov.Paper.S18.Lem_18_27_35

/-!
# Catlin.Standard.DbarTheory.Friedrichs

Friedrichs' lemma for the `∂̄` operator on smoothly bounded open sets `Ω ⊆ ℂⁿ`:
* `IsWeakDbarOn Ω v g`: weak `∂̄` relation on an open set `Ω` for scalar `(0,q)` coefficient
  families `v : MultiIdx n q → Cn n → ℂ` and `g : MultiIdx n (q + 1) → Cn n → ℂ` in `L²(Ω)`.
* `isWeakDbarOn_of_contDiffOn`: `C¹` forms on `Ω` with `L²` values and `L²` classical `∂̄` lie in
  `Dom(∂̄)` with weak `∂̄` equal to classical `∂̄`.
* `friedrichsComm`: the Friedrichs commutator operator
  `R_φ(a, h)(y) = ∫ z, h(z) (a(z) - a(y)) ∂_e(η_φ(y - z)) dz` with uniform `L²` Schur bound and
  strong `L²` convergence to `0` for `e`-invariant smooth `a` with bounded derivatives.
* `friedrichs_local_cform`, `friedrichs_local_pqform`, `friedrichs_pqform`: localized and global
  density of smooth forms in `Dom(∂̄)` on bounded open sets `Ω ⊆ ℂⁿ` with smooth boundary
  (`CConvexGromov.HasSmoothBoundary Ω`), proving both `found:friedrichs` and providing the shared
  engine for `found:W9-friedrichs`.
-/

set_option autoImplicit false

open Catlin CConvexGromov CConvexGromov.Paper CConvexGromov.Standard.Mkh
  CConvexGromov.Standard.KohnNirenberg
open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal InnerProductSpace

namespace Catlin.Standard.DbarTheory

/-! ## Section 1: Weak `∂̄` on open sets and `C¹` inclusion -/

section WeakDbarOn

variable {n q : ℕ}

/-- `MemLp (Ω.indicator f) 2 volume` iff `f` is a.e. strongly measurable on `Ω` and `‖f‖²` is
integrable on `Ω`. -/
theorem memLp_indicator_two_iff {Ω : Set (Cn n)} (hΩ : MeasurableSet Ω) {f : Cn n → ℂ} :
    MemLp (Ω.indicator f) 2 volume ↔
      AEStronglyMeasurable f (volume.restrict Ω) ∧ IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume := by
  rw [memLp_indicator_iff_restrict hΩ]
  constructor
  · intro hf
    exact ⟨hf.aestronglyMeasurable, (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf⟩
  · rintro ⟨hm, hi⟩
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- For `MemLp (Ω.indicator f) 2 volume`, `∫ z in Ω, ‖f z‖ ^ 2 = (eLpNorm (Ω.indicator f) 2 volume).toReal ^ 2`. -/
theorem setIntegral_norm_sq_eq_eLpNorm {Ω : Set (Cn n)} (hΩ : MeasurableSet Ω) {f : Cn n → ℂ}
    (hf : MemLp (Ω.indicator f) 2 volume) :
    (∫ z in Ω, ‖f z‖ ^ 2) = (eLpNorm (Ω.indicator f) 2 volume).toReal ^ 2 := by
  have h1 : (∫ z in Ω, ‖f z‖ ^ 2) = ∫ z, ‖Ω.indicator f z‖ ^ 2 := by
    rw [← integral_indicator hΩ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Ω
    · simp [hz]
    · simp [hz]
  rw [h1, integral_norm_sq_eq_eLpNorm hf]

/-- Weak `∂̄` equation on an open set `Ω ⊆ ℂⁿ` in Lebesgue `L²(Ω)` for `(0, q)` coefficient
families `v` and `g`. -/
def IsWeakDbarOn (Ω : Set (Cn n)) (v : MultiIdx n q → Cn n → ℂ)
    (g : MultiIdx n (q + 1) → Cn n → ℂ) : Prop :=
  (∀ I, MemLp (Ω.indicator (v I)) 2 volume) ∧
  (∀ J, MemLp (Ω.indicator (g J)) 2 volume) ∧
  ∀ (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ), IsTestFn Ω ψ →
    (∫ z in Ω, g J z * ψ z) =
      -∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in Ω, v (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z

/-- Congruence of `IsWeakDbarOn` under a.e. equality on `Ω`. -/
theorem IsWeakDbarOn.congr_ae {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v₁ v₂ : MultiIdx n q → Cn n → ℂ} {g₁ g₂ : MultiIdx n (q + 1) → Cn n → ℂ}
    (hv : ∀ I, v₁ I =ᵐ[volume.restrict Ω] v₂ I)
    (hg : ∀ J, g₁ J =ᵐ[volume.restrict Ω] g₂ J)
    (h : IsWeakDbarOn Ω v₁ g₁) : IsWeakDbarOn Ω v₂ g₂ := by
  have hv_ind : ∀ I, Ω.indicator (v₁ I) =ᵐ[volume] Ω.indicator (v₂ I) := by
    intro I
    have hD := (ae_restrict_iff' hΩ.measurableSet).mp (hv I)
    filter_upwards [hD] with z hz
    by_cases hzΩ : z ∈ Ω
    · simp [hzΩ, hz hzΩ]
    · simp [hzΩ]
  have hg_ind : ∀ J, Ω.indicator (g₁ J) =ᵐ[volume] Ω.indicator (g₂ J) := by
    intro J
    have hD := (ae_restrict_iff' hΩ.measurableSet).mp (hg J)
    filter_upwards [hD] with z hz
    by_cases hzΩ : z ∈ Ω
    · simp [hzΩ, hz hzΩ]
    · simp [hzΩ]
  refine ⟨fun I => (h.1 I).ae_eq (hv_ind I), fun J => (h.2.1 J).ae_eq (hg_ind J),
    fun J ψ hψ => ?_⟩
  have hl : (∫ z in Ω, g₂ J z * ψ z) = ∫ z in Ω, g₁ J z * ψ z := by
    refine setIntegral_congr_ae hΩ.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp (hg J)] with z hgz hzΩ
    rw [hgz hzΩ]
  have hr : ∀ k : {i // i ∈ J.1},
      (∫ z in Ω, v₂ (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z) =
        ∫ z in Ω, v₁ (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z := by
    intro k
    refine setIntegral_congr_ae hΩ.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp (hv (MultiIdx.erase J k.1 k.2))]
      with z hvz hzΩ
    rw [hvz hzΩ]
  rw [hl, h.2.2 J ψ hψ]
  simp only [hr]

/-- Any `C¹(Ω)` `(0,q)` coefficient family with `L²(Ω)` coefficients and `L²(Ω)` classical `∂̄`
satisfies `IsWeakDbarOn Ω v (classicalDbarCoeff v)`. -/
theorem isWeakDbarOn_of_contDiffOn {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (v : MultiIdx n q → Cn n → ℂ)
    (hv_c1 : ∀ I, ContDiffOn ℝ 1 (v I) Ω)
    (hv_l2 : ∀ I, MemLp (Ω.indicator (v I)) 2 volume)
    (hd_l2 : ∀ J, MemLp (Ω.indicator (classicalDbarCoeff v J)) 2 volume) :
    IsWeakDbarOn Ω v (classicalDbarCoeff v) := by
  refine ⟨hv_l2, hd_l2, fun J ψ hψ => ?_⟩
  let uL2 : L2Form n q := WithLp.toLp 2 fun I => (hv_l2 I).toLp (Ω.indicator (v I))
  let fL2 : L2Form n (q + 1) :=
    WithLp.toLp 2 fun J => (hd_l2 J).toLp (Ω.indicator (classicalDbarCoeff v J))
  have hf_supp : SupportedIn Ω fL2 := by
    intro J'
    have hcoe : ((fL2.ofLp J' : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        Ω.indicator (classicalDbarCoeff v J') :=
      MemLp.coeFn_toLp (hd_l2 J')
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hΩ.measurableSet.compl] with z hz hzC
    rw [hz, Pi.zero_apply, Set.indicator_of_notMem hzC]
  have hu_ae : ∀ I, ((uL2.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Ω] v I := by
    intro I
    have hcoe : ((uL2.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume] Ω.indicator (v I) :=
      MemLp.coeFn_toLp (hv_l2 I)
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    rw [hz, Set.indicator_of_mem hzΩ]
  have hf_ae : ∀ J', ((fL2.ofLp J' : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Ω]
      classicalDbarCoeff v J' := by
    intro J'
    have hcoe : ((fL2.ofLp J' : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        Ω.indicator (classicalDbarCoeff v J') :=
      MemLp.coeFn_toLp (hd_l2 J')
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    rw [hz, Set.indicator_of_mem hzΩ]
  have hdbar := isDbar_of_contDiffOn hΩ v hf_supp hv_c1 hu_ae hf_ae
  have hweak := hdbar.2 J ψ hψ
  have hl : (∫ z in Ω, classicalDbarCoeff v J z * ψ z) =
      ∫ z, ((fL2.ofLp J : L2Fn n) : Cn n → ℂ) z * ψ z := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hd_l2 J)] with z hz
    rw [hz]
    by_cases hzΩ : z ∈ Ω
    · simp [hzΩ]
    · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzΩ (hψ.2.2 hm)
      simp [hzΩ, hψ0]
  have hr : ∀ k : {i // i ∈ J.1},
      (∫ z in Ω, v (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z) =
        ∫ z, ((uL2.ofLp (MultiIdx.erase J k.1 k.2) : L2Fn n) : Cn n → ℂ) z *
          dbarPartial k.1 ψ z := by
    intro k
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hv_l2 (MultiIdx.erase J k.1 k.2))] with z hz
    rw [hz]
    by_cases hzΩ : z ∈ Ω
    · simp [hzΩ]
    · have hψ0 : dbarPartial k.1 ψ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hzΩ ((hψ.dbarPartial k.1).2.2 hm)
      simp [hzΩ, hψ0]
  rw [hl, hweak]
  simp only [hr]

/-- If `v = 0` a.e. on `Ω \ K` (with `K` compact) and `IsWeakDbarOn Ω v g`, then `g = 0` a.e.
on `Ω \ K`. -/
theorem isWeakDbarOn_ae_eq_zero_sdiff {Ω K : Set (Cn n)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {v : MultiIdx n q → Cn n → ℂ} {g : MultiIdx n (q + 1) → Cn n → ℂ}
    (hg : IsWeakDbarOn Ω v g)
    (hv0 : ∀ I, v I =ᵐ[volume.restrict (Ω \ K)] 0) :
    ∀ J, g J =ᵐ[volume.restrict (Ω \ K)] 0 := by
  intro J
  have hOK_open : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  have hg_loc : LocallyIntegrableOn (g J) (Ω \ K) volume := by
    have hmem : MemLp (g J) 2 (volume.restrict Ω) :=
      (memLp_indicator_iff_restrict hΩ.measurableSet).mp (hg.2.1 J)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hmem.mono_measure (Measure.restrict_mono (Set.sdiff_subset (s := Ω) (t := K)) le_rfl)).locallyIntegrable
        one_le_two)
  have hae : ∀ᵐ z ∂volume, z ∈ Ω \ K → g J z = 0 := by
    refine hOK_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc fun χ hχ hχc hχsub => ?_
    have htest : IsTestFn Ω (fun x => (χ x : ℂ)) :=
      isTestFn_ofReal_comp hχ hχc (hχsub.trans Set.sdiff_subset)
    have hweak := hg.2.2 J (fun x => (χ x : ℂ)) htest
    have hrhs0 : ∀ k : {i // i ∈ J.1},
        (∫ z in Ω, v (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 (fun x => (χ x : ℂ)) z) = 0 := by
      intro k
      have hk_supp : tsupport (dbarPartial k.1 (fun x => (χ x : ℂ))) ⊆ Ω \ K := by
        have h1 : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ := by
          refine closure_minimal ?_ (isClosed_tsupport χ)
          intro x hx
          exact subset_tsupport _ (by simpa using hx)
        exact (tsupport_dbarPartial_subset k.1 _).trans (h1.trans hχsub)
      have heq_sdiff : (∫ z in Ω, v (MultiIdx.erase J k.1 k.2) z *
            dbarPartial k.1 (fun x => (χ x : ℂ)) z) =
          ∫ z in Ω \ K, v (MultiIdx.erase J k.1 k.2) z *
            dbarPartial k.1 (fun x => (χ x : ℂ)) z := by
        rw [← integral_indicator hΩ.measurableSet, ← integral_indicator hOK_open.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ Ω \ K
        · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
        · have hz_not : z ∉ tsupport (dbarPartial k.1 (fun x => (χ x : ℂ))) :=
            fun hm => hz (hk_supp hm)
          have hd0 : dbarPartial k.1 (fun x => (χ x : ℂ)) z = 0 :=
            image_eq_zero_of_notMem_tsupport hz_not
          simp [hz, hd0]
      rw [heq_sdiff]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv0 (MultiIdx.erase J k.1 k.2)] with z hz
      simp [hz]
    have hlhs_eq : (∫ z, χ z • g J z) = ∫ z in Ω, g J z * (χ z : ℂ) := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Ω
      · simp [hz, Complex.real_smul, mul_comm]
      · have hz_not : z ∉ tsupport χ := fun hm => hz (hχsub hm).1
        have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
        simp [hz, hχ0]
    rw [hlhs_eq, hweak]
    simp [hrhs0]
  exact (ae_restrict_iff' hOK_open.measurableSet).mpr hae

/-- Cut-off product rule for `IsWeakDbarOn`: multiplying by `χ ∈ C^∞(ℂⁿ)` with compact support
yields `(v_cut, g_cut)` satisfying `IsWeakDbarOn Ω`, and if `tsupport χ ⊆ Ω` then
`WeakDbar Set.univ v_cut g_cut` holds globally on `ℂⁿ`. -/
theorem isWeakDbarOn_cutoff {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v : MultiIdx n q → Cn n → ℂ} {g : MultiIdx n (q + 1) → Cn n → ℂ}
    (h : IsWeakDbarOn Ω v g) (χ : Cn n → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let v_cut : MultiIdx n q → Cn n → ℂ := fun I x => Ω.indicator (fun y => χ y * v I y) x
    let g_cut : MultiIdx n (q + 1) → Cn n → ℂ := fun J x =>
      Ω.indicator (fun y => χ y * g J y + ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dbarPartial k.1 χ y * v (J.erase k.1 k.2) y) x
    IsWeakDbarOn Ω v_cut g_cut ∧
      (tsupport χ ⊆ Ω → WeakDbar Set.univ v_cut g_cut) := by
  intro v_cut g_cut
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hv_cut_lp : ∀ I, MemLp (v_cut I) 2 volume := by
    intro I
    have h1 := memLp_cs_mul hχ.continuous hχc (h.1 I)
    refine h1.ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [v_cut, hx]
  have hg_cut_lp : ∀ J, MemLp (g_cut J) 2 volume := by
    intro J
    have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
    have h1 := memLp_cs_mul hχ.continuous hχc (h.2.1 J)
    have h2 : MemLp (fun x => ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dbarPartial k.1 χ x * Ω.indicator (v (J.erase k.1 k.2)) x) 2 volume := by
      refine memLp_finsetSum _ fun k _ => ?_
      have hd_cont : Continuous (dbarPartial k.1 χ) := (contDiff_dbarPartial hχ1 h01 k.1).continuous
      have hd_cs : HasCompactSupport (dbarPartial k.1 χ) :=
        hχc.mono' ((subset_tsupport _).trans (tsupport_dbarPartial_subset k.1 χ))
      have hterm := memLp_cs_mul hd_cont hd_cs (h.1 (J.erase k.1 k.2))
      have hconst := hterm.const_mul (wedgeSign J.1 k.1)
      refine hconst.ae_eq (ae_of_all _ fun x => ?_)
      simp only [mul_assoc]
    refine (h1.add h2).ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [g_cut, hx]
  have hv_cut_ind : ∀ I, MemLp (Ω.indicator (v_cut I)) 2 volume := by
    intro I
    have heq : Ω.indicator (v_cut I) = v_cut I := by
      funext z; by_cases hz : z ∈ Ω <;> simp [v_cut, hz]
    rw [heq]
    exact hv_cut_lp I
  have hg_cut_ind : ∀ J, MemLp (Ω.indicator (g_cut J)) 2 volume := by
    intro J
    have heq : Ω.indicator (g_cut J) = g_cut J := by
      funext z; by_cases hz : z ∈ Ω <;> simp [g_cut, hz]
    rw [heq]
    exact hg_cut_lp J
  have hw_eq : ∀ (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
      IsTestFn Ω (fun x => χ x * ψ x) → ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ z in Ω, g_cut J z * ψ z) =
        -∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in Ω, v_cut (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z := by
    intro J ψ hT hψ1 hψc
    have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
    have key := h.2.2 J (fun x => χ x * ψ x) hT
    have cχ := hχ.continuous
    have cψ := hψ1.continuous
    have dχ : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ1.differentiable one_ne_zero) x
    have dψ : ∀ x, DifferentiableAt ℝ ψ x := fun x => (hψ1.differentiable one_ne_zero) x
    have cdχ : ∀ k : Fin n, Continuous (dbarPartial k χ) :=
      fun k => (contDiff_dbarPartial hχ1 h01 k).continuous
    have cdψ : ∀ k : Fin n, Continuous (dbarPartial k ψ) :=
      fun k => (contDiff_dbarPartial hψ1 h01 k).continuous
    have sdψ : ∀ k : Fin n, HasCompactSupport (dbarPartial k ψ) :=
      fun k => hψc.mono' ((subset_tsupport _).trans (tsupport_dbarPartial_subset k ψ))
    have ia : ∀ k : {i // i ∈ J.1},
        IntegrableOn (fun z => v (J.erase k.1 k.2) z * (dbarPartial k.1 χ z * ψ z)) Ω volume := by
      intro k
      have hi := integrable_l2_mul_cs (h.1 (J.erase k.1 k.2)) ((cdχ k.1).mul cψ) hψc.mul_left
      rw [← integrableOn_univ] at hi
      have hi' := hi.mono_set (Set.subset_univ Ω)
      refine hi'.congr_fun (fun z hz => by simp [hz]) hΩ.measurableSet
    have ib : ∀ k : {i // i ∈ J.1},
        IntegrableOn (fun z => v (J.erase k.1 k.2) z * (χ z * dbarPartial k.1 ψ z)) Ω volume := by
      intro k
      have hi := integrable_l2_mul_cs (h.1 (J.erase k.1 k.2)) (cχ.mul (cdψ k.1))
        (sdψ k.1).mul_left
      rw [← integrableOn_univ] at hi
      have hi' := hi.mono_set (Set.subset_univ Ω)
      refine hi'.congr_fun (fun z hz => by simp [hz]) hΩ.measurableSet
    have hsplit : ∀ k : {i // i ∈ J.1},
        (∫ z in Ω, v (J.erase k.1 k.2) z * dbarPartial k.1 (fun y => χ y * ψ y) z) =
          (∫ z in Ω, v (J.erase k.1 k.2) z * (dbarPartial k.1 χ z * ψ z)) +
            ∫ z in Ω, v (J.erase k.1 k.2) z * (χ z * dbarPartial k.1 ψ z) := by
      intro k
      rw [← integral_add (ia k) (ib k)]
      refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
      rw [dbarPartial_mul (dχ z) (dψ z)]
      ring
    have i0 : IntegrableOn (fun z => g J z * (χ z * ψ z)) Ω volume := by
      have hi := integrable_l2_mul_cs (h.2.1 J) (cχ.mul cψ) hψc.mul_left
      rw [← integrableOn_univ] at hi
      refine (hi.mono_set (Set.subset_univ Ω)).congr_fun (fun z hz => by simp [hz]) hΩ.measurableSet
    have hlhs : (∫ z in Ω, g_cut J z * ψ z) =
        (∫ z in Ω, g J z * (χ z * ψ z)) + ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in Ω, v (J.erase k.1 k.2) z * (dbarPartial k.1 χ z * ψ z) := by
      have i1 : ∀ k ∈ J.1.attach, IntegrableOn (fun z => wedgeSign J.1 k.1 *
          (v (J.erase k.1 k.2) z * (dbarPartial k.1 χ z * ψ z))) Ω volume :=
        fun k _ => (ia k).const_mul _
      have heq_f : Set.EqOn (fun z => g_cut J z * ψ z) (fun z => g J z * (χ z * ψ z) +
          ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            (v (J.erase k.1 k.2) z * (dbarPartial k.1 χ z * ψ z))) Ω := by
        intro z hz
        simp only [g_cut, Set.indicator_of_mem hz, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun k _ => by ring
      rw [setIntegral_congr_fun hΩ.measurableSet heq_f, integral_add i0 (integrable_finsetSum _ i1),
        integral_finsetSum _ i1]
      congr 1
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hrhs_eq : ∀ k : {i // i ∈ J.1},
        (∫ z in Ω, v_cut (J.erase k.1 k.2) z * dbarPartial k.1 ψ z) =
          ∫ z in Ω, v (J.erase k.1 k.2) z * (χ z * dbarPartial k.1 ψ z) := by
      intro k
      refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
      simp [v_cut, hz]; ring
    simp_rw [hrhs_eq]
    rw [hlhs, key, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsplit]
    ring
  refine ⟨⟨hv_cut_ind, hg_cut_ind, fun J ψ hψ => ?_⟩, fun hts => ?_⟩
  · have hT : IsTestFn Ω (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right).trans hψ.2.2⟩
    exact hw_eq J ψ hT (hψ.1.of_le (by simp)) hψ.2.1
  · intro J ψ hψ
    have hT : IsTestFn Ω (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_left).trans hts⟩
    have hl : (∫ z, g_cut J z * ψ z) = ∫ z in Ω, g_cut J z * ψ z := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Ω <;> simp [g_cut, hz]
    have hr : ∀ k : {i // i ∈ J.1},
        (∫ z, v_cut (J.erase k.1 k.2) z * dbarPartial k.1 ψ z) =
          ∫ z in Ω, v_cut (J.erase k.1 k.2) z * dbarPartial k.1 ψ z := by
      intro k
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Ω <;> simp [v_cut, hz]
    rw [hl]
    simp_rw [hr]
    exact hw_eq J ψ hT (hψ.1.of_le (by simp)) hψ.2.1

end WeakDbarOn

/-! ## Section 2: Localized Friedrichs Commutator Lemma -/

section FriedrichsCommutator

variable {n : ℕ}

/-- The Friedrichs commutator of multiplication by `a` and directional mollification `∂_e(η_φ * ·)`:
`friedrichsComm e φ a h y = ∫ z, h z * (a z - a y) * fderiv ℝ (bumpAt φ y) z e`. -/
noncomputable def friedrichsComm (e : Cn n) (φ : ContDiffBump (0 : Cn n)) (a h : Cn n → ℂ)
    (y : Cn n) : ℂ :=
  ∫ z, h z * (a z - a y) * fderiv ℝ (bumpAt φ y) z e

/-- Change of variables `z = y - τ` rewriting `friedrichsComm` as a Schur kernel operator. -/
theorem friedrichsComm_eq_kernel (e : Cn n) (φ : ContDiffBump (0 : Cn n)) (a h : Cn n → ℂ)
    (y : Cn n) :
    friedrichsComm e φ a h y =
      ∫ τ, ((fderiv ℝ (φ.normed volume) τ e : ℝ) : ℂ) * (a y - a (y - τ)) * h (y - τ) := by
  unfold friedrichsComm
  rw [← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [fderiv_bumpAt, sub_sub_cancel]
  ring

/-- Uniform `L²` Schur bound for `friedrichsComm`:
`‖friedrichsComm e φ a h‖₂ ≤ Λ * friedrichsConst φ * ‖h‖₂`. -/
theorem friedrichsComm_bound {e : Cn n} (he : ‖e‖ = 1) (φ : ContDiffBump (0 : Cn n))
    {a h : Cn n → ℂ} {Λ : ℝ} (ha : ContDiff ℝ ∞ a)
    (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ) (hh : MemLp h 2 volume) :
    MemLp (friedrichsComm e φ a h) 2 volume ∧
      eLpNorm (friedrichsComm e φ a h) 2 volume ≤
        ENNReal.ofReal (Λ * friedrichsConst φ) * eLpNorm h 2 volume := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  have ha1' : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hadiff : Differentiable ℝ a := ha1'.differentiable one_ne_zero
  have haL : ∀ y z, ‖a y - a z‖ ≤ Λ * ‖y - z‖ := fun y z =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun x _ => hadiff x)
      (fun x _ => ha1 x) convex_univ (Set.mem_univ z) (Set.mem_univ y)
  let K : Cn n → Cn n → ℂ := fun y τ =>
    ((fderiv ℝ (φ.normed volume) τ e : ℝ) : ℂ) * (a y - a (y - τ))
  let κ : Cn n → ℝ := fun τ => Λ * ‖τ‖ * ‖fderiv ℝ (φ.normed volume) τ‖
  have hdηc : Continuous (fun τ : Cn n => fderiv ℝ (φ.normed (volume : Measure (Cn n))) τ) :=
    (φ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
  have hKc : Continuous (uncurry K) := by
    have h1 : Continuous (fun p : Cn n × Cn n =>
        ((fderiv ℝ (φ.normed (volume : Measure (Cn n))) p.2 e : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hdηc.clm_apply continuous_const).comp continuous_snd)
    have h2 : Continuous (fun p : Cn n × Cn n => a p.1 - a (p.1 - p.2)) :=
      (ha.continuous.comp continuous_fst).sub
        (ha.continuous.comp (continuous_fst.sub continuous_snd))
    exact h1.mul h2
  have hκc : Continuous κ := (continuous_const.mul continuous_norm).mul hdηc.norm
  have hκs : HasCompactSupport κ := by
    refine ((φ.hasCompactSupport_normed (μ := (volume : Measure (Cn n)))).fderiv ℝ).mono'
      fun τ hτ => subset_tsupport _ ?_
    intro h0
    apply hτ
    have : fderiv ℝ (φ.normed (volume : Measure (Cn n))) τ = 0 := h0
    simp [κ, this]
  have hκ : Integrable κ volume := hκc.integrable_of_hasCompactSupport hκs
  have hKκ : ∀ y τ, ‖K y τ‖ ≤ κ τ := by
    intro y τ
    have hLip : ‖a y - a (y - τ)‖ ≤ Λ * ‖τ‖ := by
      refine (haL y (y - τ)).trans ?_
      rw [sub_sub_cancel]
    have hd_le : |fderiv ℝ (φ.normed (volume : Measure (Cn n))) τ e| ≤
        ‖fderiv ℝ (φ.normed (volume : Measure (Cn n))) τ‖ := by
      simpa [he] using (fderiv ℝ (φ.normed (volume : Measure (Cn n))) τ).le_opNorm e
    simp only [K, κ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |fderiv ℝ (φ.normed volume) τ e| * ‖a y - a (y - τ)‖
        ≤ ‖fderiv ℝ (φ.normed volume) τ‖ * (Λ * ‖τ‖) :=
          mul_le_mul hd_le hLip (norm_nonneg _) (norm_nonneg _)
      _ = Λ * ‖τ‖ * ‖fderiv ℝ (φ.normed volume) τ‖ := by ring
  have hschur := schur_bound (ContinuousLinearMap.id ℝ (Cn n)) hKc.measurable hκ hKκ hh
  have heq : friedrichsComm e φ a h = fun y => ∫ τ, K y τ * h (y - τ) := by
    funext y
    exact friedrichsComm_eq_kernel e φ a h y
  rw [heq]
  have hint_eq : ∫ τ, κ τ = Λ * friedrichsConst φ := by
    unfold friedrichsConst
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp [κ, mul_assoc]
  rwa [hint_eq] at hschur

/-- `friedrichsComm` is linear in `h` (subtraction form). -/
theorem friedrichsComm_sub (e : Cn n) (φ : ContDiffBump (0 : Cn n)) {a h₁ h₂ : Cn n → ℂ}
    (ha : Continuous a) (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) (y : Cn n) :
    friedrichsComm e φ a (h₁ - h₂) y = friedrichsComm e φ a h₁ y - friedrichsComm e φ a h₂ y := by
  have hint : ∀ h : Cn n → ℂ, MemLp h 2 volume →
      Integrable (fun z => h z * (a z - a y) * fderiv ℝ (bumpAt φ y) z e) volume := by
    intro h hh
    have hcs : HasCompactSupport (fun z => (a z - a y) * fderiv ℝ (bumpAt φ y) z e) :=
      ((hasCompactSupport_bumpAt φ y).fderiv_apply ℝ e).mul_left
    have hcont : Continuous (fun z => (a z - a y) * fderiv ℝ (bumpAt φ y) z e) :=
      (ha.sub continuous_const).mul
        ((((contDiff_bumpAt φ y).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    have hmul := integrable_l2_mul_cs hh hcont hcs
    refine hmul.congr (ae_of_all _ fun z => ?_)
    ring
  unfold friedrichsComm
  rw [← integral_sub (hint h₁ hh₁) (hint h₂ hh₂)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]
  ring

/-- For `ψ ∈ C_c¹(ℂⁿ)` and `e`-invariant `a`, `friedrichsComm e φ a ψ → 0` in `L²` as
`φ.rOut → 0`. -/
theorem friedrichsComm_tendsto_zero_of_smooth (e : Cn n) {a ψ : Cn n → ℂ} {Ma : ℝ}
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha_inv : ∀ y (t : ℝ), a (y + t • e) = a y)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ φ : ContDiffBump (0 : Cn n), φ.rOut < η₀ →
      eLpNorm (friedrichsComm e φ a ψ) 2 volume ≤ ENNReal.ofReal ε := by
  have hMa0 : 0 ≤ Ma := (norm_nonneg (a 0)).trans (ha0 0)
  have hha_e : ∀ z, fderiv ℝ a z e = 0 := fun z =>
    k11_fderiv_apply_eq_zero_of_invariant ha_inv ((ha.differentiable (by simp)) z)
  have hψa : ContDiff ℝ 1 (fun z => ψ z * a z) := hψ.mul (ha.of_le (by simp))
  have hψac : HasCompactSupport (fun z => ψ z * a z) := hψc.mul_right
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hψa2 : MemLp (fun z => ψ z * a z) 2 volume := hψa.continuous.memLp_of_hasCompactSupport hψac
  let dψ : Cn n → ℂ := fun z => fderiv ℝ ψ z e
  have hdψ_cont : Continuous dψ :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_cs : HasCompactSupport dψ := hψc.fderiv_apply ℝ e
  have hdψ2 : MemLp dψ 2 volume := hdψ_cont.memLp_of_hasCompactSupport hdψ_cs
  let adψ : Cn n → ℂ := fun z => a z * dψ z
  have hadψ_cont : Continuous adψ := ha.continuous.mul hdψ_cont
  have hadψ_cs : HasCompactSupport adψ := hdψ_cs.mul_left
  have hadψ2 : MemLp adψ 2 volume := hadψ_cont.memLp_of_hasCompactSupport hadψ_cs
  have heq : ∀ (φ : ContDiffBump (0 : Cn n)) y, friedrichsComm e φ a ψ y =
      a y * mollify φ dψ y - mollify φ adψ y := by
    intro φ y
    have hwd1 : HasWeakDeriv e ψ dψ := hasWeakDeriv_of_contDiff hψ hψc e
    have hwd2 : HasWeakDeriv e (fun z => ψ z * a z) adψ := by
      have hwd := hasWeakDeriv_of_contDiff hψa hψac e
      have hfd : (fun z => fderiv ℝ (fun w => ψ w * a w) z e) = adψ := by
        funext z
        have hd1 := ((hψ.differentiable one_ne_zero) z).hasFDerivAt
        have hd2 := ((ha.differentiable (by simp)) z).hasFDerivAt
        have hmul := (hd1.mul hd2).fderiv
        change (fderiv ℝ (ψ * a) z) e = adψ z
        rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hha_e z]
        simp [adψ, dψ]
      rwa [hfd] at hwd
    have hm1 : -∫ z, ψ z * fderiv ℝ (bumpAt φ y) z e = mollify φ dψ y := by
      rw [← fderiv_mollify_eq φ (hψ2.locallyIntegrable one_le_two) y e]
      exact (lem_18_23_8 ψ hψ2).1 φ |>.2.2.2.1 e dψ hwd1 y
    have hm2 : -∫ z, (ψ z * a z) * fderiv ℝ (bumpAt φ y) z e = mollify φ adψ y := by
      rw [← fderiv_mollify_eq φ (hψa2.locallyIntegrable one_le_two) y e]
      exact (lem_18_23_8 _ hψa2).1 φ |>.2.2.2.1 e adψ hwd2 y
    have hi1 : Integrable (fun z => (ψ z * a z) * fderiv ℝ (bumpAt φ y) z e) volume :=
      integrable_mul_fderiv_bumpAt φ hψa2 y e
    have hi2 : Integrable (fun z => a y * (ψ z * fderiv ℝ (bumpAt φ y) z e)) volume :=
      (integrable_mul_fderiv_bumpAt φ hψ2 y e).const_mul (a y)
    unfold friedrichsComm
    have hsub : (fun z => ψ z * (a z - a y) * fderiv ℝ (bumpAt φ y) z e) =
        (fun z => (ψ z * a z) * fderiv ℝ (bumpAt φ y) z e -
          a y * (ψ z * fderiv ℝ (bumpAt φ y) z e)) := by
      funext z; ring
    rw [hsub, integral_sub hi1 hi2]
    have he1 : ∫ z, a y * (ψ z * fderiv ℝ (bumpAt φ y) z e) =
        a y * ∫ z, ψ z * fderiv ℝ (bumpAt φ y) z e := integral_const_mul _ _
    rw [he1]
    linear_combination -hm2 + a y * hm1
  let M₁ : ℝ := Ma + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := (lem_18_23_8 dψ hdψ2).2 (ε / (2 * M₁)) (by positivity)
  obtain ⟨δ₂, hδ₂, H₂⟩ := (lem_18_23_8 adψ hadψ2).2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ hφ => ?_⟩
  have h1 := H₁ φ (hφ.trans_le (min_le_left _ _))
  have h2 := H₂ φ (hφ.trans_le (min_le_right _ _))
  have hle1 : eLpNorm (fun y => a y * (mollify φ dψ y - dψ y)) 2 volume ≤
      ENNReal.ofReal (ε / 2) := by
    have hm_lp := ((lem_18_23_8 dψ hdψ2).1 φ).2.1
    have hmul : eLpNorm (fun y => a y * (mollify φ dψ y - dψ y)) 2 volume ≤
        ENNReal.ofReal Ma * eLpNorm (mollify φ dψ - dψ) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (ha.continuous.aestronglyMeasurable.mul (hm_lp.sub hdψ2).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_) 2
      simp only [Pi.mul_apply, Pi.sub_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (ha0 y) (norm_nonneg _)
    refine hmul.trans ?_
    calc ENNReal.ofReal Ma * eLpNorm (mollify φ dψ - dψ) 2 volume
        ≤ ENNReal.ofReal Ma * ENNReal.ofReal (ε / (2 * M₁)) := by gcongr
      _ = ENNReal.ofReal (Ma * (ε / (2 * M₁))) := by rw [← ENNReal.ofReal_mul hMa0]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMa_le : Ma ≤ M₁ := by linarith
          calc Ma * (ε / (2 * M₁)) ≤ M₁ * (ε / (2 * M₁)) :=
                mul_le_mul_of_nonneg_right hMa_le (by positivity)
            _ = ε / 2 := by field_simp
  have hsplit : friedrichsComm e φ a ψ =
      (fun y => a y * (mollify φ dψ y - dψ y)) - (mollify φ adψ - adψ) := by
    funext y
    rw [heq φ y]
    simp only [Pi.sub_apply, adψ]
    ring
  rw [hsplit]
  calc eLpNorm ((fun y => a y * (mollify φ dψ y - dψ y)) - (mollify φ adψ - adψ)) 2 volume
      ≤ eLpNorm (fun y => a y * (mollify φ dψ y - dψ y)) 2 volume +
          eLpNorm (mollify φ adψ - adψ) 2 volume := eLpNorm_sub_le (p := 2) (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hle1 h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Every `h ∈ MemLp _ 2 volume` can be approximated in `L²` by `C_c^∞(ℂⁿ)` functions. -/
theorem exists_smooth_compact_approx_memLp {h : Cn n → ℂ} (hh : MemLp h 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (h - ψ) 2 volume ≤ ENNReal.ofReal ε := by
  have hcut : Tendsto (fun k : ℕ =>
      eLpNorm (h - (Metric.ball (0 : Cn n) k).indicator h) 2 volume) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ =>
        ∫ x, ‖h x - (Metric.ball (0 : Cn n) k).indicator h x‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun x => ‖h x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
      have hpt : ∀ x, Tendsto (fun k : ℕ =>
          ‖h x - (Metric.ball (0 : Cn n) k).indicator h x‖ ^ 2) atTop (𝓝 0) := by
        intro x
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
        have hev : (fun k : ℕ => ‖h x - (Metric.ball (0 : Cn n) k).indicator h x‖ ^ 2) =ᶠ[atTop]
            fun _ => 0 := by
          filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
          have hx_ball : x ∈ Metric.ball (0 : Cn n) k := by
            rw [Metric.mem_ball, dist_zero_right]
            exact hk₀.trans_le (Nat.cast_le.mpr hk)
          simp [hx_ball]
        exact tendsto_const_nhds.congr' hev.symm
      have ht := tendsto_integral_of_dominated_convergence (fun x => ‖h x‖ ^ 2)
        (fun k => ?_) hdom (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ hpt)
      · simpa using ht
      · exact (hh.aestronglyMeasurable.sub
          (hh.aestronglyMeasurable.indicator measurableSet_ball)).norm.pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ Metric.ball (0 : Cn n) k
        · simp [hx]
        · simp [hx]
    have h2 : Tendsto (fun k : ℕ =>
        eLpNorm (h - (Metric.ball (0 : Cn n) k).indicator h) 2 volume) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro δ hδ
      by_cases hδ_top : δ = ⊤
      · exact Eventually.of_forall fun k => hδ_top ▸ le_top
      have hδ_pos : 0 < δ.toReal ^ 2 := sq_pos_of_pos (ENNReal.toReal_pos hδ.ne' hδ_top)
      filter_upwards [(tendsto_order.1 hsq).2 (δ.toReal ^ 2) hδ_pos] with k hk
      have hsub_lp : MemLp (h - (Metric.ball (0 : Cn n) k).indicator h) 2 volume :=
        hh.sub (hh.indicator measurableSet_ball)
      have hk' : ∫ y, ‖(h - (Metric.ball (0 : Cn n) k).indicator h) y‖ ^ 2 < δ.toReal ^ 2 := hk
      rw [integral_norm_sq_eq_eLpNorm hsub_lp] at hk'
      have hle : (eLpNorm (h - (Metric.ball (0 : Cn n) k).indicator h) 2 volume).toReal ≤ δ.toReal := by
        by_contra hlt
        push Not at hlt
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (h - (Metric.ball (0 : Cn n) k).indicator h) 2 volume),
          ENNReal.toReal_nonneg (a := δ)]
      rw [← ENNReal.ofReal_toReal hsub_lp.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hδ_top]
      exact ENNReal.ofReal_le_ofReal hle
    exact h2
  have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hcut _ hhalf_pos).exists
  let h_cut := (Metric.ball (0 : Cn n) k).indicator h
  have hh_cut : MemLp h_cut 2 volume := hh.indicator measurableSet_ball
  obtain ⟨δ, hδ, H⟩ := (lem_18_23_8 h_cut hh_cut).2 (ε / 2) (half_pos hε)
  let φ : ContDiffBump (0 : Cn n) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hφ_lt : φ.rOut < δ := by show δ / 2 < δ; linarith
  have hsm := (lem_18_23_8 h_cut hh_cut).1 φ
  have hcs : HasCompactSupport (mollify φ h_cut) := by
    refine HasCompactSupport.intro (K := Metric.closedBall (0 : Cn n) (k + φ.rOut))
      (isCompact_closedBall 0 _) fun x hx => ?_
    refine hsm.2.2.2.2 (Metric.closedBall (0 : Cn n) k) (ae_of_all _ fun y hy => ?_) x
      fun y hy => ?_
    · show (Metric.ball (0 : Cn n) k).indicator h y = 0
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hy (Metric.ball_subset_closedBall hmem)
    · rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      by_contra hlt
      push Not at hlt
      have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        have := norm_add_le (x - y) y
        simpa [sub_add_cancel] using this
      rw [← dist_eq_norm] at h1
      linarith
  refine ⟨mollify φ h_cut, hsm.1, hcs, ?_⟩
  have htri : eLpNorm (h - mollify φ h_cut) 2 volume ≤
      eLpNorm (h - h_cut) 2 volume + eLpNorm (h_cut - mollify φ h_cut) 2 volume := by
    have heq : h - mollify φ h_cut = (h - h_cut) + (h_cut - mollify φ h_cut) := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    exact eLpNorm_add_le (p := 2) (by norm_num)
  have h2 : eLpNorm (h_cut - mollify φ h_cut) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_sub_comm]
    exact H φ hφ_lt
  calc eLpNorm (h - mollify φ h_cut) 2 volume
      ≤ eLpNorm (h - h_cut) 2 volume + eLpNorm (h_cut - mollify φ h_cut) 2 volume := htri
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hk h2
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Translation continuity in `L²` along `s • e`: `h (· - s • e) → h` in `eLpNorm · 2 volume` as `s → 0`. -/
theorem tendsto_eLpNorm_sub_smul (e : Cn n) {h : Cn n → ℂ} (hh : MemLp h 2 volume) :
    Tendsto (fun s : ℝ => eLpNorm ((fun y => h (y - s • e)) - h) 2 volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · exact Eventually.of_forall fun _ => hε_top ▸ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨ψ, hψ, hψc, hψ_err⟩ :=
    exists_smooth_compact_approx_memLp hh (ε := ε.toReal / 3) (by positivity)
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  obtain ⟨R, hR⟩ := hψc.isBounded.subset_closedBall (0 : Cn n)
  let K : Set (Cn n) := Metric.closedBall 0 (R + ‖e‖ + 1)
  let K₁ : Set (Cn n) := Metric.closedBall 0 (R + 2 * ‖e‖ + 2)
  have hK : IsCompact K := isCompact_closedBall 0 _
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hvol_ne_top : volume K ≠ ⊤ := hK.measure_lt_top.ne
  let V : ℝ := (volume K).toReal + 1
  have hV_pos : 0 < V := by positivity
  let η : ℝ := (ε.toReal / 3) / Real.sqrt V
  have hη_pos : 0 < η := by positivity
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hψ_uc : UniformContinuous (fun x : K₁ => ψ x) :=
    CompactSpace.uniformContinuous_of_continuous (hψ.continuous.comp continuous_subtype_val)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp hψ_uc η hη_pos
  let δ : ℝ := min 1 (if ‖e‖ = 0 then 1 else δ₁ / ‖e‖)
  have hδ : 0 < δ := by
    by_cases he : ‖e‖ = 0
    · simp [δ, he]
    · simp only [δ, he, ↓reduceIte, lt_min_iff]
      exact ⟨one_pos, div_pos hδ₁ (norm_pos_iff.mpr (by simpa using he))⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [Real.dist_eq, sub_zero] at hs
  have hs1 : |s| ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have hse_lt : ‖s • e‖ < δ₁ := by
    by_cases he : ‖e‖ = 0
    · have he0 : e = 0 := norm_eq_zero.mp he
      simpa [he0] using hδ₁
    · have hs_lt : |s| < δ₁ / ‖e‖ := by
        have := hs.trans_le (min_le_right _ _)
        simpa [he] using this
      rw [norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ (norm_pos_iff.mpr (by simpa using he))).mp hs_lt
  have hψ_supp : ∀ y ∉ K, ψ (y - s • e) - ψ y = 0 := by
    intro y hyK
    have hy_gt : R + ‖e‖ + 1 < ‖y‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hyK
    have h1 : y ∉ tsupport ψ := fun hm => by
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      linarith [norm_nonneg e]
    have h2 : y - s • e ∉ tsupport ψ := fun hm => by
      have hyR : ‖y - s • e‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      have hse_le : ‖s • e‖ ≤ ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      have : ‖y‖ ≤ ‖y - s • e‖ + ‖s • e‖ := by
        have := norm_add_le (y - s • e) (s • e)
        simpa [sub_add_cancel] using this
      linarith
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero]
  have hψ_bd : ∀ y, ‖ψ (y - s • e) - ψ y‖ ≤ η := fun y => by
    by_cases hy : y ∈ K
    · have hyR : ‖y‖ ≤ R + ‖e‖ + 1 := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
      have hyK₁ : y ∈ K₁ := by
        simp only [K₁, Metric.mem_closedBall, dist_zero_right]
        linarith [norm_nonneg e]
      have hyseK₁ : y - s • e ∈ K₁ := by
        simp only [K₁, Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖y - s • e‖ ≤ ‖y‖ + ‖s • e‖ := norm_sub_le y (s • e)
        have h2 : ‖s • e‖ ≤ ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) hs1
        linarith
      have hd : dist (⟨y - s • e, hyseK₁⟩ : K₁) ⟨y, hyK₁⟩ < δ₁ := by
        change dist (y - s • e) y < δ₁
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hse_lt
      rw [← dist_eq_norm]
      exact (huc hd).le
    · rw [hψ_supp y hy, norm_zero]
      exact hη_pos.le
  have hψ_shift_lp : MemLp ((fun y => ψ (y - s • e)) - ψ) 2 volume :=
    (hψ2.comp_measurePreserving (measurePreserving_sub_right volume (s • e))).sub hψ2
  have hψ_eLp : eLpNorm ((fun y => ψ (y - s • e)) - ψ) 2 volume ≤ ENNReal.ofReal (ε.toReal / 3) := by
    have hle_ind : ((fun y => ‖ψ (y - s • e) - ψ y‖ ^ 2) : Cn n → ℝ) ≤
        K.indicator (fun _ => η ^ 2) := by
      intro y
      by_cases hy : y ∈ K
      · simp only [Set.indicator_of_mem hy]
        exact pow_le_pow_left₀ (norm_nonneg _) (hψ_bd y) 2
      · simp only [Set.indicator_of_notMem hy, hψ_supp y hy, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, le_refl]
    have hint_le : ∫ y, ‖((fun z => ψ (z - s • e)) - ψ) y‖ ^ 2 ≤ η ^ 2 * V := by
      have hi1 : Integrable (fun y => ‖((fun z => ψ (z - s • e)) - ψ) y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hψ_shift_lp.aestronglyMeasurable).mp hψ_shift_lp
      have hi2 : Integrable (K.indicator fun _ : Cn n => η ^ 2) volume :=
        (integrable_indicator_iff hK_meas).mpr (integrableOn_const (C := η ^ 2) hvol_ne_top)
      calc ∫ y, ‖((fun z => ψ (z - s • e)) - ψ) y‖ ^ 2
          ≤ ∫ y, K.indicator (fun _ => η ^ 2) y := integral_mono hi1 hi2 hle_ind
        _ = (volume K).toReal * η ^ 2 := by
            rw [integral_indicator_const _ hK_meas, smul_eq_mul]; rfl
        _ ≤ V * η ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = η ^ 2 * V := mul_comm _ _
    rw [integral_norm_sq_eq_eLpNorm hψ_shift_lp] at hint_le
    have hsq_eq : η ^ 2 * V = (ε.toReal / 3) ^ 2 := by
      dsimp [η]
      rw [div_pow, Real.sq_sqrt hV_pos.le]
      field_simp
    rw [hsq_eq] at hint_le
    have hle_real : (eLpNorm ((fun z => ψ (z - s • e)) - ψ) 2 volume).toReal ≤ ε.toReal / 3 := by
      by_contra hlt
      push Not at hlt
      have hnn := ENNReal.toReal_nonneg (a := eLpNorm ((fun z => ψ (z - s • e)) - ψ) 2 volume)
      nlinarith
    rw [← ENNReal.ofReal_toReal hψ_shift_lp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hle_real
  have h_shift_err : eLpNorm ((fun y => h (y - s • e)) - fun y => ψ (y - s • e)) 2 volume =
      eLpNorm (h - ψ) 2 volume := by
    have mp := measurePreserving_sub_right (volume : Measure (Cn n)) (s • e)
    exact eLpNorm_comp_measurePreserving (hh.sub hψ2).aestronglyMeasurable mp
  have htri : (fun y => h (y - s • e)) - h =
      ((fun y => h (y - s • e)) - fun y => ψ (y - s • e)) +
        ((fun y => ψ (y - s • e)) - ψ) + (ψ - h) := by
    funext y; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [htri]
  have h1 := eLpNorm_add_le (f := ((fun y => h (y - s • e)) - fun y => ψ (y - s • e)) +
      ((fun y => ψ (y - s • e)) - ψ)) (g := ψ - h) (p := 2) (μ := volume) (by norm_num)
  have h2 := eLpNorm_add_le (f := (fun y => h (y - s • e)) - fun y => ψ (y - s • e))
      (g := (fun y => ψ (y - s • e)) - ψ) (p := 2) (μ := volume) (by norm_num)
  calc eLpNorm (((fun y => h (y - s • e)) - fun y => ψ (y - s • e)) +
          ((fun y => ψ (y - s • e)) - ψ) + (ψ - h)) 2 volume
      ≤ eLpNorm ((fun y => h (y - s • e)) - fun y => ψ (y - s • e)) 2 volume +
          eLpNorm ((fun y => ψ (y - s • e)) - ψ) 2 volume + eLpNorm (ψ - h) 2 volume :=
        h1.trans (add_le_add h2 le_rfl)
    _ = eLpNorm (h - ψ) 2 volume + eLpNorm ((fun y => ψ (y - s • e)) - ψ) 2 volume +
          eLpNorm (h - ψ) 2 volume := by
        rw [h_shift_err, eLpNorm_sub_comm]
    _ ≤ ENNReal.ofReal (ε.toReal / 3) + ENNReal.ofReal (ε.toReal / 3) +
          ENNReal.ofReal (ε.toReal / 3) := by gcongr
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Combined Friedrichs commutator vanishing for translates `h (· - s • e)` and bumps of bounded
Friedrichs constant as `s → 0` and `φ.rOut → 0`. -/
theorem friedrichsComm_tendsto_zero_of_translate {e : Cn n} (he : ‖e‖ = 1)
    {a h : Cn n → ℂ} {Ma Λ CF : ℝ} (ha : ContDiff ℝ ∞ a)
    (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ)
    (ha_inv : ∀ y (t : ℝ), a (y + t • e) = a y) (hh : MemLp h 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η₀ > 0, ∀ (s : ℝ) (φ : ContDiffBump (0 : Cn n)),
      |s| < δ₀ → φ.rOut < η₀ → friedrichsConst φ ≤ CF →
        eLpNorm (friedrichsComm e φ a (fun y => h (y - s • e))) 2 volume ≤ ENNReal.ofReal ε := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  let M : ℝ := max (Λ * max CF 0) 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : Λ * max CF 0 ≤ M := by linarith [le_max_left (Λ * max CF 0) 0]
  let ε₁ : ℝ := ε / (3 * M)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨ψ, hψ, hψc, hψ_err⟩ := exists_smooth_compact_approx_memLp hh hε₁
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  have htr : ∀ᶠ s : ℝ in 𝓝 0, eLpNorm ((fun y => h (y - s • e)) - h) 2 volume ≤ ENNReal.ofReal ε₁ :=
    (ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_sub_smul e hh))
      (ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁)
  rw [Metric.eventually_nhds_iff] at htr
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := htr
  obtain ⟨η₀, hη₀, hη₀_prop⟩ := friedrichsComm_tendsto_zero_of_smooth e ha ha0 ha_inv
    (hψ.of_le (by simp)) hψc (by positivity : 0 < ε / 3)
  refine ⟨δ₀, hδ₀, η₀, hη₀, fun s φ hs hφ hCF => ?_⟩
  let hs_fn : Cn n → ℂ := fun y => h (y - s • e)
  have hhs_lp : MemLp hs_fn 2 volume :=
    hh.comp_measurePreserving (measurePreserving_sub_right volume (s • e))
  have htr_le : eLpNorm (hs_fn - h) 2 volume ≤ ENNReal.ofReal ε₁ :=
    hδ₀_prop (by simpa [Real.dist_eq] using hs)
  have hsub_lp : MemLp (hs_fn - ψ) 2 volume := hhs_lp.sub hψ2
  have htri_lp : eLpNorm (hs_fn - ψ) 2 volume ≤ ENNReal.ofReal (2 * ε₁) := by
    have heq : hs_fn - ψ = (hs_fn - h) + (h - ψ) := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    calc eLpNorm ((hs_fn - h) + (h - ψ)) 2 volume
        ≤ eLpNorm (hs_fn - h) 2 volume + eLpNorm (h - ψ) 2 volume := eLpNorm_add_le (p := 2) (by norm_num)
      _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal ε₁ := add_le_add htr_le hψ_err
      _ = ENNReal.ofReal (2 * ε₁) := by rw [← ENNReal.ofReal_add hε₁.le hε₁.le]; ring_nf
  have hsplit : friedrichsComm e φ a hs_fn =
      friedrichsComm e φ a (hs_fn - ψ) + friedrichsComm e φ a ψ := by
    funext y
    simp only [Pi.add_apply]
    rw [friedrichsComm_sub e φ ha.continuous hhs_lp hψ2 y]
    ring
  have hbd := (friedrichsComm_bound he φ ha ha1 hsub_lp).2
  have hCF0 : friedrichsConst φ ≤ max CF 0 := hCF.trans (le_max_left CF 0)
  have hbd' : eLpNorm (friedrichsComm e φ a (hs_fn - ψ)) 2 volume ≤ ENNReal.ofReal (2 * ε / 3) := by
    calc eLpNorm (friedrichsComm e φ a (hs_fn - ψ)) 2 volume
        ≤ ENNReal.ofReal (Λ * friedrichsConst φ) * eLpNorm (hs_fn - ψ) 2 volume := hbd
      _ ≤ ENNReal.ofReal (Λ * max CF 0) * ENNReal.ofReal (2 * ε₁) := by gcongr
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * ε₁) := by gcongr
      _ = ENNReal.ofReal (M * (2 * ε₁)) := by rw [← ENNReal.ofReal_mul hM_pos.le]
      _ = ENNReal.ofReal (2 * ε / 3) := by
          dsimp [ε₁]
          field_simp
  have hsm := hη₀_prop φ hφ
  rw [hsplit]
  calc eLpNorm (friedrichsComm e φ a (hs_fn - ψ) + friedrichsComm e φ a ψ) 2 volume
      ≤ eLpNorm (friedrichsComm e φ a (hs_fn - ψ)) 2 volume +
          eLpNorm (friedrichsComm e φ a ψ) 2 volume := eLpNorm_add_le (p := 2) (by norm_num)
    _ ≤ ENNReal.ofReal (2 * ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add hbd' hsm
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end FriedrichsCommutator

/-! ## Section 3: Localized Interior and Boundary-Chart Approximations -/

section LocalApprox

variable {n q : ℕ}

private theorem exists_pos_forall_finite {ι : Type*} [Fintype ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i r₁ r₂, r₁ ≤ r₂ → P i r₂ → P i r₁)
    (h : ∀ i, ∃ r > 0, P i r) : ∃ r > 0, ∀ i, P i r := by
  classical
  have hfin : ∀ s : Finset ι, ∃ r > 0, ∀ i ∈ s, P i r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a s _ ih =>
        obtain ⟨r₁, hr₁, hP₁⟩ := h a
        obtain ⟨r₂, hr₂, hP₂⟩ := ih
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hmono i (min r₁ r₂) r₁ (min_le_left _ _) hP₁
        · exact hmono i (min r₁ r₂) r₂ (min_le_right _ _) (hP₂ i his)
  obtain ⟨r, hr, hP⟩ := hfin Finset.univ
  exact ⟨r, hr, fun i => hP i (Finset.mem_univ i)⟩

private theorem eLpNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Cn n → ℂ) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) 2 volume ≤ ∑ i ∈ s, eLpNorm (f i) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) =
          f a + fun x => ∑ i ∈ s, f i x := by
        funext x
        simp [Finset.sum_insert ha]
      rw [heq, Finset.sum_insert ha]
      calc eLpNorm (f a + fun x => ∑ i ∈ s, f i x) 2 volume
          ≤ eLpNorm (f a) 2 volume + eLpNorm (fun x => ∑ i ∈ s, f i x) 2 volume :=
            eLpNorm_add_le (p := 2) (by norm_num)
        _ ≤ eLpNorm (f a) 2 volume + ∑ i ∈ s, eLpNorm (f i) 2 volume :=
            add_le_add le_rfl ih

private theorem compact_subset_open_exists_delta {K U : Set (Cn n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ z₀ ∈ K, ∀ z, dist z z₀ < δ → z ∈ U := by
  have hc : ∀ x : K, ∃ r > 0, Metric.ball x.1 r ⊆ U := fun x =>
    Metric.isOpen_iff.mp hU x.1 (hKU x.2)
  choose r hr_pos hr_sub using hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
    (fun _ => Metric.isOpen_ball) fun y hy => by
      simp only [Set.mem_iUnion]
      exact ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  by_cases hte : t = ∅
  · refine ⟨1, one_pos, fun z₀ hz₀ _ _ => ?_⟩
    exfalso
    have hz₀' := ht hz₀
    simp [hte] at hz₀'
  · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hte
    let δ : ℝ := (t.image fun x => r x / 2).inf' (htne.image _) id
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact half_pos (hr_pos x)
    refine ⟨δ, hδ_pos, fun z₀ hz₀ z hzz₀ => ?_⟩
    have hz₀' := ht hz₀
    simp only [Set.mem_iUnion] at hz₀'
    obtain ⟨x, hxt, hzx⟩ := hz₀'
    have hδ_le : δ ≤ r x / 2 :=
      Finset.inf'_le (f := id) (Finset.mem_image_of_mem _ hxt)
    have hball : dist z x.1 < r x := by
      calc dist z x.1 ≤ dist z z₀ + dist z₀ x.1 := dist_triangle z z₀ x.1
        _ < δ + r x / 2 := add_lt_add hzz₀ (Metric.mem_ball.mp hzx)
        _ ≤ r x / 2 + r x / 2 := add_le_add hδ_le le_rfl
        _ = r x := add_halves (r x)
    exact hr_sub x (Metric.mem_ball.mpr hball)

private theorem mollify_eq_integral_bumpAt (φ : ContDiffBump (0 : Cn n)) (h : Cn n → ℂ)
    (y : Cn n) :
    mollify φ h y = ∫ z, h z * bumpAt φ y z := by
  unfold mollify bumpAt
  rw [MeasureTheory.convolution_def, ← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [ContinuousLinearMap.lsmul_apply, Complex.real_smul, sub_sub_cancel, mul_comm]

private theorem bumpAt_eq_zero_of_le_dist (φ : ContDiffBump (0 : Cn n)) {y z : Cn n}
    (h : φ.rOut ≤ dist y z) : bumpAt φ y z = 0 := by
  unfold bumpAt
  have hnot : y - z ∉ Metric.ball (0 : Cn n) φ.rOut := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, not_lt]
    exact h
  rw [← φ.support_normed_eq (μ := (volume : Measure (Cn n)))] at hnot
  have h0 : φ.normed (volume : Measure (Cn n)) (y - z) = 0 :=
    Function.notMem_support.mp hnot
  simp [h0]

private theorem tsupport_bumpAt_subset (φ : ContDiffBump (0 : Cn n)) (y : Cn n) :
    tsupport (bumpAt φ y) ⊆ Metric.closedBall y φ.rOut := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  by_contra hnot
  rw [Metric.mem_closedBall, not_le, dist_comm] at hnot
  exact hz (bumpAt_eq_zero_of_le_dist φ hnot.le)

private theorem bumpAt_sub_right (φ : ContDiffBump (0 : Cn n)) (y v w : Cn n) :
    bumpAt φ (y - v) (w - v) = bumpAt φ y w := by
  unfold bumpAt
  rw [sub_sub_sub_cancel_right]

private theorem fderiv_bumpAt_sub_right (φ : ContDiffBump (0 : Cn n)) (y v w d : Cn n) :
    fderiv ℝ (bumpAt φ (y - v)) (w - v) d = fderiv ℝ (bumpAt φ y) w d := by
  rw [fderiv_bumpAt, fderiv_bumpAt, sub_sub_sub_cancel_right]

/-- Tangential derivative `tanDbar` commutes with mollification against `bumpAt`. -/
theorem tanDbar_mollify (e : Cn n) (φ : ContDiffBump (0 : Cn n)) {u : Cn n → ℂ}
    (hu : MemLp u 2 volume) (k : Fin n) (y : Cn n) :
    tanDbar e k (mollify φ u) y = -∫ z, u z * tanDbar e k (bumpAt φ y) z := by
  let v₁ : Cn n := tanPart e (EuclideanSpace.single k 1)
  let v₂ : Cn n := tanPart e (EuclideanSpace.single k Complex.I)
  have hloc : LocallyIntegrable u volume := hu.locallyIntegrable one_le_two
  have hm1 : fderiv ℝ (mollify φ u) y v₁ = -∫ z, u z * fderiv ℝ (bumpAt φ y) z v₁ :=
    fderiv_mollify_eq φ hloc y v₁
  have hm2 : fderiv ℝ (mollify φ u) y v₂ = -∫ z, u z * fderiv ℝ (bumpAt φ y) z v₂ :=
    fderiv_mollify_eq φ hloc y v₂
  have hi1 : Integrable (fun z => u z * fderiv ℝ (bumpAt φ y) z v₁) volume :=
    integrable_mul_fderiv_bumpAt φ hu y v₁
  have hi2 : Integrable (fun z => u z * fderiv ℝ (bumpAt φ y) z v₂) volume :=
    integrable_mul_fderiv_bumpAt φ hu y v₂
  have hi2' : Integrable (fun z => Complex.I * (u z * fderiv ℝ (bumpAt φ y) z v₂)) volume :=
    hi2.const_mul Complex.I
  have hcomb : (fun z => u z * tanDbar e k (bumpAt φ y) z) =
      fun z => (1 / 2 : ℂ) * ((u z * fderiv ℝ (bumpAt φ y) z v₁) +
        Complex.I * (u z * fderiv ℝ (bumpAt φ y) z v₂)) := by
    funext z
    simp only [tanDbar, v₁, v₂]
    ring
  rw [hcomb, integral_const_mul, integral_add hi1 hi2', integral_const_mul]
  simp only [tanDbar, v₁, v₂, hm1, hm2]
  ring

/-- Interior `L²` approximation of a globally weakly-`∂̄` form `(v₀, g₀)` by smooth
mollified forms `u I = mollify φ (v₀ I)`. -/
theorem interior_mollify_approx {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v₀ : MultiIdx n q → Cn n → ℂ} {g₀ : MultiIdx n (q + 1) → Cn n → ℂ}
    (hv₀ : ∀ I, MemLp (v₀ I) 2 volume) (hg₀ : ∀ J, MemLp (g₀ J) 2 volume)
    (hw : WeakDbar Set.univ v₀ g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u I - v₀ I)) 2 volume ≤ ENNReal.ofReal ε) ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u J - g₀ J)) 2 volume ≤ ENNReal.ofReal ε) := by
  obtain ⟨δ₁, hδ₁, hV⟩ := exists_pos_forall_finite (ι := MultiIdx n q)
    (P := fun I r => ∀ φ : ContDiffBump (0 : Cn n), φ.rOut < r →
      eLpNorm (mollify φ (v₀ I) - v₀ I) 2 volume ≤ ENNReal.ofReal ε)
    (fun I _ _ hle hP φ hφ => hP φ (hφ.trans_le hle))
    (fun I => (lem_18_23_8 (v₀ I) (hv₀ I)).2 ε hε)
  obtain ⟨δ₂, hδ₂, hG⟩ := exists_pos_forall_finite (ι := MultiIdx n (q + 1))
    (P := fun J r => ∀ φ : ContDiffBump (0 : Cn n), φ.rOut < r →
      eLpNorm (mollify φ (g₀ J) - g₀ J) 2 volume ≤ ENNReal.ofReal ε)
    (fun J _ _ hle hP φ hφ => hP φ (hφ.trans_le hle))
    (fun J => (lem_18_23_8 (g₀ J) (hg₀ J)).2 ε hε)
  obtain ⟨_, hbump⟩ := exists_bump_friedrichsConst_le (E := Cn n)
  let r := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  obtain ⟨φ, hφ_r, _⟩ := hbump r hr
  have hφ1 : φ.rOut < δ₁ := by rw [hφ_r]; dsimp [r]; linarith [min_le_left δ₁ δ₂]
  have hφ2 : φ.rOut < δ₂ := by rw [hφ_r]; dsimp [r]; linarith [min_le_right δ₁ δ₂]
  refine ⟨fun I => mollify φ (v₀ I), ?_, ?_, ?_⟩
  · intro I
    exact ((lem_18_23_8 (v₀ I) (hv₀ I)).1 φ).1
  · intro I
    have hm_lp : MemLp (mollify φ (v₀ I)) 2 volume := ((lem_18_23_8 (v₀ I) (hv₀ I)).1 φ).2.1
    calc eLpNorm (Ω.indicator (mollify φ (v₀ I) - v₀ I)) 2 volume
        ≤ eLpNorm (mollify φ (v₀ I) - v₀ I) 2 volume := by
          refine eLpNorm_mono_ae ((hm_lp.sub (hv₀ I)).aestronglyMeasurable.indicator hΩ.measurableSet)
            (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ω <;> simp [hx]
      _ ≤ ENNReal.ofReal ε := hV I φ hφ1
  · intro J
    have hdb : classicalDbarCoeff (fun I => mollify φ (v₀ I)) J = mollify φ (g₀ J) := by
      funext x
      exact mollify_form_dbar φ v₀ g₀ hv₀ hw J x
    rw [hdb]
    have hm_lp : MemLp (mollify φ (g₀ J)) 2 volume := ((lem_18_23_8 (g₀ J) (hg₀ J)).1 φ).2.1
    calc eLpNorm (Ω.indicator (mollify φ (g₀ J) - g₀ J)) 2 volume
        ≤ eLpNorm (mollify φ (g₀ J) - g₀ J) 2 volume := by
          refine eLpNorm_mono_ae ((hm_lp.sub (hg₀ J)).aestronglyMeasurable.indicator hΩ.measurableSet)
            (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ω <;> simp [hx]
      _ ≤ ENNReal.ofReal ε := hG J φ hφ2

/-- Global uniform `C¹` bounds for `S.coeffC k` on `ℂⁿ`, derived from `e`-invariance and
constancy outside a cylinder `‖tanPart S.e x‖ ≥ R`. -/
theorem shear_coeffC_bounds (S : ShearData n) (k : Fin n) :
    ∃ Ma Λ : ℝ, (∀ y, ‖S.coeffC k y‖ ≤ Ma) ∧ (∀ y, ‖fderiv ℝ (S.coeffC k) y‖ ≤ Λ) := by
  obtain ⟨R, hR⟩ := S.k11_coeffC_far
  have hg_cd : ContDiff ℝ ∞ (S.coeffC k) := S.k11_contDiff_coeffC k
  have hg_diff : Differentiable ℝ (S.coeffC k) := hg_cd.differentiable (by simp)
  have hfd_cont : Continuous (fderiv ℝ (S.coeffC k)) :=
    (hg_cd.of_le (by simp)).continuous_fderiv one_ne_zero
  have hg_tan : ∀ y, S.coeffC k (tanPart S.e y) = S.coeffC k y := fun y => by
    rw [tanPart, sub_eq_add_neg, ← neg_smul, S.k11_coeffC_add k y]
  have hfd_tan : ∀ y, fderiv ℝ (S.coeffC k) (tanPart S.e y) = fderiv ℝ (S.coeffC k) y := by
    intro y
    let t : ℝ := -inner ℝ y S.e
    have hfun : (fun z : Cn n => S.coeffC k (z + t • S.e)) = S.coeffC k :=
      funext fun z => S.k11_coeffC_add k z t
    have hcomp : fderiv ℝ (fun z : Cn n => S.coeffC k (z + t • S.e)) y =
        fderiv ℝ (S.coeffC k) (y + t • S.e) := by
      have hd1 := (hg_diff (y + t • S.e)).hasFDerivAt
      have hd2 := (hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • S.e)
      change fderiv ℝ (S.coeffC k ∘ fun z : Cn n => z + t • S.e) y = fderiv ℝ (S.coeffC k) (y + t • S.e)
      simpa using (hd1.comp y hd2).fderiv
    have heq_y : y + t • S.e = tanPart S.e y := by
      rw [tanPart, sub_eq_add_neg, ← neg_smul]
    rw [← heq_y, ← hcomp, hfun]
  let R₀ : ℝ := max R 0 + 1
  have hR_lt : R < R₀ := by linarith [le_max_left R 0]
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : Cn n) R₀).exists_bound_of_continuousOn hg_cd.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall (0 : Cn n) R₀).exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨max C₀ ‖dbarNormalCoeff S.e k‖, max C₁ 0, fun y => ?_, fun y => ?_⟩
  · by_cases hy : R ≤ ‖tanPart S.e y‖
    · rw [hR k y hy]; exact le_max_right _ _
    · rw [← hg_tan y]
      refine (hC₀ _ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((not_le.mp hy).le).trans (by linarith [le_max_left R 0])
  · by_cases hy : R₀ ≤ ‖tanPart S.e y‖
    · have hgt : R < ‖tanPart S.e y‖ := hR_lt.trans_le hy
      have hop : IsOpen {z : Cn n | R < ‖tanPart S.e z‖} :=
        isOpen_lt continuous_const (continuous_tanPart S.e).norm
      have hev : S.coeffC k =ᶠ[𝓝 y] fun _ => dbarNormalCoeff S.e k :=
        Filter.eventually_of_mem (hop.mem_nhds hgt) fun z hz => hR k z (le_of_lt hz)
      have hf0 : fderiv ℝ (S.coeffC k) y = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (dbarNormalCoeff S.e k) y).fderiv
      rw [hf0, norm_zero]
      exact le_max_right _ _
    · rw [← hfd_tan y]
      refine (hC₁ _ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (not_le.mp hy).le

/-- Boundary-chart `L²` approximation of a localized `(0,q)` form `(v₀, g₀)` via outward shear
translation and mollification (`mollify φ (V₀(· - s e)) ∘ S.shear`), using `friedrichsComm`
for the resulting commutator error. -/
theorem graphChart_approx {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {p : Cn n} (G : GraphChart Ω p)
    {v : MultiIdx n q → Cn n → ℂ} {g : MultiIdx n (q + 1) → Cn n → ℂ}
    (h : IsWeakDbarOn Ω v g) {χ : Cn n → ℂ} (hχ : IsTestFn (Metric.ball p G.r) χ)
    {ε : ℝ} (hε : 0 < ε) :
    let v₀ : MultiIdx n q → Cn n → ℂ := fun I x => Ω.indicator (fun y => χ y * v I y) x
    let g₀ : MultiIdx n (q + 1) → Cn n → ℂ := fun J x =>
      Ω.indicator (fun y => χ y * g J y + ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dbarPartial k.1 χ y * v (J.erase k.1 k.2) y) x
    ∃ u : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u I - v₀ I)) 2 volume ≤ ENNReal.ofReal ε) ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u J - g₀ J)) 2 volume ≤ ENNReal.ofReal ε) := by
  intro v₀ g₀
  let S : ShearData n := G.toShearData
  have hcut : IsWeakDbarOn Ω v₀ g₀ := (isWeakDbarOn_cutoff hΩ h χ hχ.1 hχ.2.1).1
  have hv₀_supp : ∀ I x, x ∉ tsupport χ → v₀ I x = 0 := by
    intro I x hx
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxΩ : x ∈ Ω <;> simp [v₀, hxΩ, hχ0]
  have hg₀_supp : ∀ J x, x ∉ tsupport χ → g₀ J x = 0 := by
    intro J x hx
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hd0 : ∀ k : {i // i ∈ J.1}, dbarPartial k.1 χ x = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun hm => hx (tsupport_dbarPartial_subset k.1 χ hm)
    by_cases hxΩ : x ∈ Ω
    · simp only [g₀, Set.indicator_of_mem hxΩ, hχ0, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun k _ => by simp [hd0 k]
    · simp [g₀, hxΩ]
  let V₀ : MultiIdx n q → Cn n → ℂ := fun I y => v₀ I (S.shear.symm y)
  let G₀ : MultiIdx n (q + 1) → Cn n → ℂ := fun J y => g₀ J (S.shear.symm y)
  have hv₀_eq : ∀ I, Ω.indicator (v₀ I) = v₀ I := fun I => by
    funext x; by_cases hx : x ∈ Ω <;> simp [v₀, hx]
  have hg₀_eq : ∀ J, Ω.indicator (g₀ J) = g₀ J := fun J => by
    funext x; by_cases hx : x ∈ Ω <;> simp [g₀, hx]
  have hV₀_lp : ∀ I, MemLp (V₀ I) 2 volume := fun I =>
    (hv₀_eq I ▸ hcut.1 I).comp_measurePreserving S.k11_measurePreserving_shear_symm
  have hG₀_lp : ∀ J, MemLp (G₀ J) 2 volume := fun J =>
    (hg₀_eq J ▸ hcut.2.1 J).comp_measurePreserving S.k11_measurePreserving_shear_symm
  let K_x : Set (Cn n) := tsupport χ
  let K_y : Set (Cn n) := S.shear '' K_x
  let B_y : Set (Cn n) := S.shear.symm ⁻¹' Metric.ball p G.r
  have hKx : IsCompact K_x := hχ.2.1.isCompact
  have hKy : IsCompact K_y := hKx.image S.shear.continuous
  have hBy : IsOpen B_y := Metric.isOpen_ball.preimage S.shear.symm.continuous
  have hKy_sub : K_y ⊆ B_y := by
    rintro y ⟨x, hx, rfl⟩
    show S.shear.symm (S.shear x) ∈ Metric.ball p G.r
    rw [S.shear.symm_apply_apply]
    exact hχ.2.2 hx
  obtain ⟨δ_by, hδ_by, hBy_ball⟩ := compact_subset_open_exists_delta hKy hBy hKy_sub
  obtain ⟨CF, hbump⟩ := exists_bump_friedrichsConst_le (E := Cn n)
  let errG : ℝ := ε / ((q : ℝ) + 3)
  have herrG_pos : 0 < errG := by positivity
  obtain ⟨δ_v, hδ_v, hV_shift⟩ := exists_pos_forall_finite (ι := MultiIdx n q)
    (P := fun I r => ∀ s : ℝ, |s| < r →
      eLpNorm ((fun y => V₀ I (y - s • S.e)) - V₀ I) 2 volume ≤ ENNReal.ofReal (ε / 2))
    (fun I _ _ hle hP s hs => hP s (hs.trans_le hle))
    (fun I => by
      have htr := (ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_sub_smul S.e (hV₀_lp I)))
        (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
      rw [Metric.eventually_nhds_iff] at htr
      obtain ⟨r, hr, hP⟩ := htr
      exact ⟨r, hr, fun s hs => hP (by simpa [Real.dist_eq] using hs)⟩)
  obtain ⟨δ_g, hδ_g, hG_shift⟩ := exists_pos_forall_finite (ι := MultiIdx n (q + 1))
    (P := fun J r => ∀ s : ℝ, |s| < r →
      eLpNorm ((fun y => G₀ J (y - s • S.e)) - G₀ J) 2 volume ≤ ENNReal.ofReal errG)
    (fun J _ _ hle hP s hs => hP s (hs.trans_le hle))
    (fun J => by
      have htr := (ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_sub_smul S.e (hG₀_lp J)))
        (ENNReal.ofReal errG) (ENNReal.ofReal_pos.mpr herrG_pos)
      rw [Metric.eventually_nhds_iff] at htr
      obtain ⟨r, hr, hP⟩ := htr
      exact ⟨r, hr, fun s hs => hP (by simpa [Real.dist_eq] using hs)⟩)
  have hcomm_pair : ∀ p_pair : Fin n × MultiIdx n q,
      ∃ r > 0, ∃ η > 0, ∀ (s : ℝ) (φ : ContDiffBump (0 : Cn n)),
        |s| < r → φ.rOut < η → friedrichsConst φ ≤ CF →
          eLpNorm (friedrichsComm S.e φ (S.coeffC p_pair.1)
            (fun y => V₀ p_pair.2 (y - s • S.e))) 2 volume ≤ ENNReal.ofReal errG := by
    intro ⟨k, I⟩
    obtain ⟨Ma, Λ, ha0, ha1⟩ := shear_coeffC_bounds S k
    exact friedrichsComm_tendsto_zero_of_translate S.norm_e (S.k11_contDiff_coeffC k)
      ha0 ha1 (S.k11_coeffC_add k) (hV₀_lp I) herrG_pos
  choose r_c hr_c η_c hη_c hcomm_bd using hcomm_pair
  obtain ⟨δ_c, hδ_c, hδ_c_prop⟩ := exists_pos_forall_finite (ι := Fin n × MultiIdx n q)
    (P := fun p_pair r => r ≤ r_c p_pair)
    (fun _ _ _ hle hp => hle.trans hp)
    (fun p_pair => ⟨r_c p_pair, hr_c p_pair, le_rfl⟩)
  obtain ⟨η_c0, hη_c0, hη_c0_prop⟩ := exists_pos_forall_finite (ι := Fin n × MultiIdx n q)
    (P := fun p_pair r => r ≤ η_c p_pair)
    (fun _ _ _ hle hp => hle.trans hp)
    (fun p_pair => ⟨η_c p_pair, hη_c p_pair, le_rfl⟩)
  let s : ℝ := min (min δ_v δ_g) (min δ_c δ_by) / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < min (min δ_v δ_g) (min δ_c δ_by) := by
    dsimp [s]
    exact half_lt_self (by positivity)
  have hs_dv : |s| < δ_v := by
    rw [abs_of_pos hs_pos]
    exact hs_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_dg : |s| < δ_g := by
    rw [abs_of_pos hs_pos]
    exact hs_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs_dc : |s| < δ_c := by
    rw [abs_of_pos hs_pos]
    exact hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_dby : s ≤ δ_by / 2 := by
    have h2 : min (min δ_v δ_g) (min δ_c δ_by) ≤ δ_by :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [s]
    linarith
  let V₀_s : MultiIdx n q → Cn n → ℂ := fun I y => V₀ I (y - s • S.e)
  let G₀_s : MultiIdx n (q + 1) → Cn n → ℂ := fun J y => G₀ J (y - s • S.e)
  have hV₀_s_lp : ∀ I, MemLp (V₀_s I) 2 volume := fun I =>
    (hV₀_lp I).comp_measurePreserving (measurePreserving_sub_right volume (s • S.e))
  have hG₀_s_lp : ∀ J, MemLp (G₀_s J) 2 volume := fun J =>
    (hG₀_lp J).comp_measurePreserving (measurePreserving_sub_right volume (s • S.e))
  obtain ⟨η_v, hη_v, hV_mol⟩ := exists_pos_forall_finite (ι := MultiIdx n q)
    (P := fun I r => ∀ φ : ContDiffBump (0 : Cn n), φ.rOut < r →
      eLpNorm (mollify φ (V₀_s I) - V₀_s I) 2 volume ≤ ENNReal.ofReal (ε / 2))
    (fun I _ _ hle hP φ hφ => hP φ (hφ.trans_le hle))
    (fun I => (lem_18_23_8 (V₀_s I) (hV₀_s_lp I)).2 (ε / 2) (half_pos hε))
  obtain ⟨η_g, hη_g, hG_mol⟩ := exists_pos_forall_finite (ι := MultiIdx n (q + 1))
    (P := fun J r => ∀ φ : ContDiffBump (0 : Cn n), φ.rOut < r →
      eLpNorm (mollify φ (G₀_s J) - G₀_s J) 2 volume ≤ ENNReal.ofReal errG)
    (fun J _ _ hle hP φ hφ => hP φ (hφ.trans_le hle))
    (fun J => (lem_18_23_8 (G₀_s J) (hG₀_s_lp J)).2 errG herrG_pos)
  let r_φ : ℝ := min (min s η_c0) (min η_v (min η_g (δ_by / 4))) / 2
  have hr_φ : 0 < r_φ := by positivity
  obtain ⟨φ, hφ_r, hφ_CF⟩ := hbump r_φ hr_φ
  have hrφ_lt : φ.rOut < min (min s η_c0) (min η_v (min η_g (δ_by / 4))) := by
    rw [hφ_r]
    dsimp [r_φ]
    exact half_lt_self (by positivity)
  have hφ_s : φ.rOut < s := hrφ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hφ_c : φ.rOut < η_c0 := hrφ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hφ_v : φ.rOut < η_v := hrφ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hφ_g : φ.rOut < η_g :=
    hrφ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hφ_dby : 2 * φ.rOut < δ_by := by
    have h4 : φ.rOut < δ_by / 4 :=
      hrφ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hs_φ_dby : s + φ.rOut < δ_by := by linarith
  let U : MultiIdx n q → Cn n → ℂ := fun I w => mollify φ (V₀_s I) w
  let u : MultiIdx n q → Cn n → ℂ := fun I x => U I (S.shear x)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro I
    exact (((lem_18_23_8 (V₀_s I) (hV₀_s_lp I)).1 φ).1).comp S.k11_contDiff_shear
  · intro I
    have hu_lp : MemLp (U I) 2 volume := ((lem_18_23_8 (V₀_s I) (hV₀_s_lp I)).1 φ).2.1
    have hUV : eLpNorm (U I - V₀ I) 2 volume ≤ ENNReal.ofReal ε := by
      have htri : U I - V₀ I = (U I - V₀_s I) + (V₀_s I - V₀ I) := by
        funext y; simp [Pi.sub_apply, Pi.add_apply]
      rw [htri]
      calc eLpNorm ((U I - V₀_s I) + (V₀_s I - V₀ I)) 2 volume
          ≤ eLpNorm (U I - V₀_s I) 2 volume + eLpNorm (V₀_s I - V₀ I) 2 volume :=
            eLpNorm_add_le (p := 2) (by norm_num)
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            add_le_add (hV_mol I φ hφ_v) (hV_shift I s hs_dv)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    have hae_ind : AEStronglyMeasurable (Ω.indicator (u I - v₀ I)) volume := by
      refine AEStronglyMeasurable.indicator ?_ hΩ.measurableSet
      have hcomp_m : AEStronglyMeasurable (fun x => (U I - V₀ I) (S.shear x)) volume :=
        (hu_lp.sub (hV₀_lp I)).aestronglyMeasurable.comp_quasiMeasurePreserving
          S.k11_measurePreserving_shear.quasiMeasurePreserving
      refine hcomp_m.congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.sub_apply, u, V₀]
      rw [S.shear.symm_apply_apply]
    calc eLpNorm (Ω.indicator (u I - v₀ I)) 2 volume
        ≤ eLpNorm (fun x => (U I - V₀ I) (S.shear x)) 2 volume := by
          refine eLpNorm_mono_ae hae_ind (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ω
          · simp only [Set.indicator_of_mem hx, Pi.sub_apply, u, V₀]
            rw [S.shear.symm_apply_apply]
          · simp [hx]
      _ = eLpNorm (U I - V₀ I) 2 volume :=
          eLpNorm_comp_measurePreserving (hu_lp.sub (hV₀_lp I)).aestronglyMeasurable
            S.k11_measurePreserving_shear
      _ ≤ ENNReal.ofReal ε := hUV
  · intro J
    have hpde : ∀ x ∈ Ω, classicalDbarCoeff u J x - mollify φ (G₀_s J) (S.shear x) =
        ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x) := by
      intro x hxΩ
      let y : Cn n := S.shear x
      by_cases hnear : ∃ z₀ ∈ K_y, dist (y - s • S.e) z₀ ≤ φ.rOut
      · obtain ⟨z₀, hz₀_Ky, hz₀_dist⟩ := hnear
        have hy_By : y ∈ B_y := by
          refine hBy_ball z₀ hz₀_Ky y ?_
          calc dist y z₀ ≤ dist y (y - s • S.e) + dist (y - s • S.e) z₀ := dist_triangle _ _ _
            _ = ‖s • S.e‖ + dist (y - s • S.e) z₀ := by
                rw [dist_eq_norm, sub_sub_cancel]
            _ = s + dist (y - s • S.e) z₀ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, S.norm_e, mul_one]
            _ ≤ s + φ.rOut := add_le_add le_rfl hz₀_dist
            _ < δ_by := hs_φ_dby
        have hx_ball : x ∈ Metric.ball p G.r := by
          have hmem : S.shear.symm y ∈ Metric.ball p G.r := hy_By
          dsimp only [y] at hmem
          rwa [S.shear.symm_apply_apply] at hmem
        have hy_neg : inner ℝ (y - p) S.e < 0 :=
          (k11_graphChart_mem_iff S Ω p G rfl x hx_ball).mp hxΩ
        let ψ_y : Cn n → ℂ := bumpAt φ (y - s • S.e)
        let ψ : Cn n → ℂ := fun x' => ψ_y (S.shear x')
        have hψ_comp : IsCompact (tsupport ψ_y) :=
          (hasCompactSupport_bumpAt φ (y - s • S.e)).isCompact
        have hψ_test : IsTestFn Ω ψ := by
          refine ⟨(contDiff_bumpAt φ (y - s • S.e)).comp S.k11_contDiff_shear, ?_, ?_⟩
          · refine HasCompactSupport.of_support_subset_isCompact
              (hψ_comp.image S.shear.symm.continuous) fun x' hx' => ?_
            refine ⟨S.shear x', subset_tsupport _ (by simpa [ψ] using hx'), ?_⟩
            exact S.shear.symm_apply_apply x'
          · refine (closure_minimal (fun x' hx' => ?_)
              (hψ_comp.image S.shear.symm.continuous).isClosed).trans ?_
            · refine ⟨S.shear x', subset_tsupport _ (by simpa [ψ] using hx'), ?_⟩
              exact S.shear.symm_apply_apply x'
            · rintro x' ⟨z', hz', rfl⟩
              have hz'_ball : z' ∈ Metric.closedBall (y - s • S.e) φ.rOut :=
                tsupport_bumpAt_subset φ (y - s • S.e) hz'
              have hz'_By : z' ∈ B_y := by
                refine hBy_ball z₀ hz₀_Ky z' ?_
                calc dist z' z₀ ≤ dist z' (y - s • S.e) + dist (y - s • S.e) z₀ :=
                    dist_triangle _ _ _
                  _ ≤ φ.rOut + φ.rOut := add_le_add (Metric.mem_closedBall.mp hz'_ball) hz₀_dist
                  _ = 2 * φ.rOut := by ring
                  _ < δ_by := hφ_dby
              have hx'_ball : S.shear.symm z' ∈ Metric.ball p G.r := by
                simpa [B_y] using hz'_By
              have hz'_neg : inner ℝ (S.shear (S.shear.symm z') - p) S.e < 0 := by
                rw [S.shear.apply_symm_apply]
                have hdec : z' - p = (y - p) + (-(s • S.e)) + (z' - (y - s • S.e)) := by
                  abel
                rw [hdec, inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left,
                  real_inner_self_eq_norm_sq, S.norm_e]
                have hle : inner ℝ (z' - (y - s • S.e)) S.e ≤ ‖z' - (y - s • S.e)‖ * ‖S.e‖ :=
                  real_inner_le_norm _ _
                rw [S.norm_e, mul_one, ← dist_eq_norm] at hle
                have hz'_le : dist z' (y - s • S.e) ≤ φ.rOut := hz'_ball
                linarith
              exact (k11_graphChart_mem_iff S Ω p G rfl (S.shear.symm z') hx'_ball).mpr hz'_neg
        have hweak := hcut.2.2 J ψ hψ_test
        have hmp_symm : MeasurePreserving S.shear.symm volume volume :=
          S.k11_measurePreserving_shear_symm
        have hlhs : (∫ x' in Ω, g₀ J x' * ψ x') = mollify φ (G₀_s J) y := by
          have hind : (∫ x' in Ω, g₀ J x' * ψ x') = ∫ x', g₀ J x' * ψ x' := by
            rw [← integral_indicator hΩ.measurableSet]
            refine integral_congr_ae (ae_of_all _ fun x' => ?_)
            by_cases hx' : x' ∈ Ω <;> simp [g₀, hx']
          rw [hind, ← hmp_symm.integral_comp S.shear.symm.toMeasurableEquiv.measurableEmbedding]
          have heq1 : (fun z' => g₀ J (S.shear.symm z') * ψ (S.shear.symm z')) =
              fun z' => G₀ J z' * ψ_y z' := by
            funext z'
            dsimp only [G₀, ψ]
            rw [S.shear.apply_symm_apply]
          rw [heq1, ← integral_sub_right_eq_self _ (s • S.e)]
          rw [mollify_eq_integral_bumpAt]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only
          rw [show ψ_y (w - s • S.e) = bumpAt φ y w from bumpAt_sub_right φ y (s • S.e) w]
        have hrhs : ∀ k : {i // i ∈ J.1},
            -(∫ x' in Ω, v₀ (J.erase k.1 k.2) x' * dbarPartial k.1 ψ x') =
              dbarPartial k.1 (u (J.erase k.1 k.2)) x -
                friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) y := by
          intro k
          let I := J.erase k.1 k.2
          have hind : (∫ x' in Ω, v₀ I x' * dbarPartial k.1 ψ x') =
              ∫ x', v₀ I x' * dbarPartial k.1 ψ x' := by
            rw [← integral_indicator hΩ.measurableSet]
            refine integral_congr_ae (ae_of_all _ fun x' => ?_)
            by_cases hx' : x' ∈ Ω <;> simp [v₀, hx']
          have hdψ : ∀ x', dbarPartial k.1 ψ x' =
              tanDbar S.e k.1 ψ_y (S.shear x') +
                S.coeffC k.1 (S.shear x') * fderiv ℝ ψ_y (S.shear x') S.e := by
            intro x'
            have hcomp := S.k11_dbar_comp ψ_y
              ((contDiff_bumpAt φ (y - s • S.e)).differentiable (by simp)) k.1 x'
            have hcc : S.coeffC k.1 x' = S.coeffC k.1 (S.shear x') := by
              rw [S.shear_apply, sub_eq_add_neg, ← neg_smul, S.k11_coeffC_add]
            change dbarPartial k.1 ψ x' =
              tanDbar S.e k.1 ψ_y (S.shear x') + S.coeffC k.1 (S.shear x') * fderiv ℝ ψ_y (S.shear x') S.e
            rw [← hcc]
            exact hcomp
          rw [hind]
          have hcomp_int : (∫ x', v₀ I x' * dbarPartial k.1 ψ x') =
              ∫ z', V₀ I z' * (tanDbar S.e k.1 ψ_y z' +
                S.coeffC k.1 z' * fderiv ℝ ψ_y z' S.e) := by
            rw [← hmp_symm.integral_comp S.shear.symm.toMeasurableEquiv.measurableEmbedding]
            refine integral_congr_ae (ae_of_all _ fun z' => ?_)
            dsimp only
            rw [hdψ (S.shear.symm z'), S.shear.apply_symm_apply]
          rw [hcomp_int, ← integral_sub_right_eq_self _ (s • S.e)]
          have hshift_fn : (fun w => V₀ I (w - s • S.e) *
              (tanDbar S.e k.1 ψ_y (w - s • S.e) +
                S.coeffC k.1 (w - s • S.e) * fderiv ℝ ψ_y (w - s • S.e) S.e)) =
              fun w => V₀_s I w * tanDbar S.e k.1 (bumpAt φ y) w +
                ((S.coeffC k.1 y * (V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e)) +
                  (V₀_s I w * (S.coeffC k.1 w - S.coeffC k.1 y) *
                    fderiv ℝ (bumpAt φ y) w S.e)) := by
            funext w
            have hcc : S.coeffC k.1 (w - s • S.e) = S.coeffC k.1 w := by
              rw [sub_eq_add_neg, ← neg_smul, S.k11_coeffC_add]
            have hfd_eq : ∀ v : Cn n, fderiv ℝ ψ_y (w - s • S.e) v =
                fderiv ℝ (bumpAt φ y) w v := fun v =>
              fderiv_bumpAt_sub_right φ y (s • S.e) w v
            have htan_eq : tanDbar S.e k.1 ψ_y (w - s • S.e) =
                tanDbar S.e k.1 (bumpAt φ y) w := by
              simp only [tanDbar, hfd_eq]
            rw [hcc, htan_eq, hfd_eq S.e]
            dsimp only [V₀_s]
            ring
          have hi_tan : Integrable (fun w => V₀_s I w * tanDbar S.e k.1 (bumpAt φ y) w) volume := by
            refine integrable_l2_mul_cs (hV₀_s_lp I) ?_ ?_
            · unfold tanDbar
              have hc := ((contDiff_bumpAt φ y).of_le (by simp)).continuous_fderiv one_ne_zero
              exact (continuous_const.mul ((hc.clm_apply continuous_const).add
                (continuous_const.mul (hc.clm_apply continuous_const))))
            · exact (((hasCompactSupport_bumpAt φ y).fderiv_apply ℝ _).add
                (((hasCompactSupport_bumpAt φ y).fderiv_apply ℝ _).mul_left)).mul_left
          have hi_fd : Integrable (fun w => V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e) volume :=
            integrable_mul_fderiv_bumpAt φ (hV₀_s_lp I) y S.e
          have hi_fd_c : Integrable (fun w => S.coeffC k.1 y * (V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e))
              volume := hi_fd.const_mul _
          have hi_comm : Integrable (fun w => V₀_s I w * (S.coeffC k.1 w - S.coeffC k.1 y) *
              fderiv ℝ (bumpAt φ y) w S.e) volume := by
            have hc_diff : Continuous (fun w => (S.coeffC k.1 w - S.coeffC k.1 y) *
                fderiv ℝ (bumpAt φ y) w S.e) :=
              ((S.k11_contDiff_coeffC k.1).continuous.sub continuous_const).mul
                ((((contDiff_bumpAt φ y).of_le (by simp)).continuous_fderiv
                  one_ne_zero).clm_apply continuous_const)
            have hcs_diff : HasCompactSupport (fun w => (S.coeffC k.1 w - S.coeffC k.1 y) *
                fderiv ℝ (bumpAt φ y) w S.e) :=
              ((hasCompactSupport_bumpAt φ y).fderiv_apply ℝ S.e).mul_left
            exact (integrable_l2_mul_cs (hV₀_s_lp I) hc_diff hcs_diff).congr
              (ae_of_all _ fun w => by ring)
          have hi_sum_fd : Integrable (fun w =>
              S.coeffC k.1 y * (V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e) +
                V₀_s I w * (S.coeffC k.1 w - S.coeffC k.1 y) *
                  fderiv ℝ (bumpAt φ y) w S.e) volume := hi_fd_c.add hi_comm
          rw [hshift_fn, integral_add hi_tan hi_sum_fd, integral_add hi_fd_c hi_comm,
            integral_const_mul]
          have htan_id := tanDbar_mollify S.e φ (hV₀_s_lp I) k.1 y
          have hfd_id := fderiv_mollify_eq φ ((hV₀_s_lp I).locallyIntegrable one_le_two) y S.e
          have hd_comp := S.k11_dbar_comp (U I)
            ((((lem_18_23_8 (V₀_s I) (hV₀_s_lp I)).1 φ).1).differentiable (by simp)) k.1 x
          have hcc_xy : S.coeffC k.1 y = S.coeffC k.1 x := by
            dsimp only [y]
            rw [S.shear_apply, sub_eq_add_neg, ← neg_smul, S.k11_coeffC_add]
          change -((∫ w, V₀_s I w * tanDbar S.e k.1 (bumpAt φ y) w) +
              (S.coeffC k.1 y * (∫ w, V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e) +
                friedrichsComm S.e φ (S.coeffC k.1) (V₀_s I) y)) =
            dbarPartial k.1 (u I) x - friedrichsComm S.e φ (S.coeffC k.1) (V₀_s I) y
          rw [hcc_xy]
          have h1 : -∫ w, V₀_s I w * tanDbar S.e k.1 (bumpAt φ y) w = tanDbar S.e k.1 (U I) y :=
            htan_id.symm
          have h2 : -∫ w, V₀_s I w * fderiv ℝ (bumpAt φ y) w S.e = fderiv ℝ (U I) y S.e :=
            hfd_id.symm
          have h3 : dbarPartial k.1 (u I) x =
              tanDbar S.e k.1 (U I) y + S.coeffC k.1 x * fderiv ℝ (U I) y S.e := hd_comp
          linear_combination h1 + S.coeffC k.1 x * h2 - h3
        rw [hlhs] at hweak
        have hweak' : mollify φ (G₀_s J) y =
            ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              -(∫ x' in Ω, v₀ (J.erase k.1 k.2) x' * dbarPartial k.1 ψ x') := by
          rw [hweak, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hweak']
        unfold classicalDbarCoeff
        have hrhs_eq : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              -(∫ x' in Ω, v₀ (J.erase k.1 k.2) x' * dbarPartial k.1 ψ x')) =
            ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              (dbarPartial k.1 (u (J.erase k.1 k.2)) x -
                friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) y) :=
          Finset.sum_congr rfl fun k _ => by rw [hrhs k]
        rw [hrhs_eq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · push Not at hnear
        have hU0 : ∀ I, ∃ r₀ > 0, ∀ w ∈ Metric.ball y r₀, U I w = 0 := by
          intro I
          by_cases hKne : K_y.Nonempty
          · have hcont : ContinuousOn (fun z₀ => dist (y - s • S.e) z₀) K_y :=
              (continuous_const.dist continuous_id).continuousOn
            obtain ⟨z_min, hz_min, hmin⟩ := hKy.exists_isMinOn hKne hcont
            have hm_gt : φ.rOut < dist (y - s • S.e) z_min := hnear z_min hz_min
            let r₀ : ℝ := (dist (y - s • S.e) z_min - φ.rOut) / 2
            refine ⟨r₀, by dsimp [r₀]; linarith, fun w hw => ?_⟩
            dsimp only [U]
            rw [mollify_eq_integral_bumpAt]
            refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
            dsimp only
            rw [Pi.zero_apply]
            by_cases hz : z - s • S.e ∈ K_y
            · have hdist : φ.rOut < dist w z := by
                have h1 : dist (y - s • S.e) z_min ≤ dist (y - s • S.e) (z - s • S.e) :=
                  hmin hz
                have h2 : dist (y - s • S.e) (z - s • S.e) = dist y z := by
                  simp [dist_eq_norm, sub_sub_sub_cancel_right]
                have h3 : dist y z ≤ dist y w + dist w z := dist_triangle y w z
                have h4 : dist y w < r₀ := by simpa [dist_comm] using Metric.mem_ball.mp hw
                dsimp [r₀] at h4
                linarith
              rw [bumpAt_eq_zero_of_le_dist φ hdist.le, mul_zero]
            · have hx_not : S.shear.symm (z - s • S.e) ∉ K_x := fun hm =>
                hz ⟨S.shear.symm (z - s • S.e), hm, S.shear.apply_symm_apply _⟩
              have hv0 : V₀_s I z = 0 := hv₀_supp I _ hx_not
              rw [hv0, zero_mul]
          · refine ⟨1, one_pos, fun w _ => ?_⟩
            dsimp only [U]
            rw [mollify_eq_integral_bumpAt]
            refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
            dsimp only
            rw [Pi.zero_apply]
            have hx_not : S.shear.symm (z - s • S.e) ∉ K_x := fun hm =>
              hKne ⟨z - s • S.e, S.shear.symm (z - s • S.e), hm, S.shear.apply_symm_apply _⟩
            have hv0 : V₀_s I z = 0 := hv₀_supp I _ hx_not
            rw [hv0, zero_mul]
        have hG0_zero : mollify φ (G₀_s J) y = 0 := by
          rw [mollify_eq_integral_bumpAt]
          refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [Pi.zero_apply]
          by_cases hz : z - s • S.e ∈ K_y
          · have hdist : φ.rOut < dist y z := by
              have h1 := hnear (z - s • S.e) hz
              simpa [dist_eq_norm, sub_sub_sub_cancel_right] using h1
            rw [bumpAt_eq_zero_of_le_dist φ hdist.le, mul_zero]
          · have hx_not : S.shear.symm (z - s • S.e) ∉ K_x := fun hm =>
              hz ⟨S.shear.symm (z - s • S.e), hm, S.shear.apply_symm_apply _⟩
            have hg0 : G₀_s J z = 0 := hg₀_supp J _ hx_not
            rw [hg0, zero_mul]
        have hdbar0 : classicalDbarCoeff u J x = 0 := by
          unfold classicalDbarCoeff
          refine Finset.sum_eq_zero fun k _ => ?_
          let I := J.erase k.1 k.2
          obtain ⟨r₀, hr₀, hU_loc⟩ := hU0 I
          have hev : U I =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds y hr₀) hU_loc
          have hfd0 : fderiv ℝ (U I) y = 0 := by
            rw [hev.fderiv_eq]
            exact (hasFDerivAt_const (0 : ℂ) y).fderiv
          have hd_comp := S.k11_dbar_comp (U I)
            ((((lem_18_23_8 (V₀_s I) (hV₀_s_lp I)).1 φ).1).differentiable (by simp)) k.1 x
          have htan0 : tanDbar S.e k.1 (U I) y = 0 := by
            simp [tanDbar, hfd0]
          have h0 : dbarPartial k.1 (u I) x = 0 := by
            change dbarPartial k.1 (U I ∘ S.shear) x = 0
            rw [hd_comp, htan0, hfd0]
            simp
          simp [I, h0]
        have hcomm0 : ∀ k : {i // i ∈ J.1},
            friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) y = 0 := by
          intro k
          let I := J.erase k.1 k.2
          unfold friedrichsComm
          refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [Pi.zero_apply]
          by_cases hz : z - s • S.e ∈ K_y
          · have hdist : φ.rOut < dist y z := by
              have h1 := hnear (z - s • S.e) hz
              simpa [dist_eq_norm, sub_sub_sub_cancel_right] using h1
            let ρ := (dist y z - φ.rOut) / 2
            have hρ : 0 < ρ := by dsimp [ρ]; linarith
            have hev : bumpAt φ y =ᶠ[𝓝 z] 0 := by
              refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hρ) fun w hw => ?_
              have hdw : φ.rOut < dist y w := by
                have htri := dist_triangle y w z
                have hw' : dist w z < ρ := Metric.mem_ball.mp hw
                have hcomm_dw : dist z w = dist w z := dist_comm z w
                dsimp [ρ] at hw'
                linarith
              exact bumpAt_eq_zero_of_le_dist φ hdw.le
            have hfd0 : fderiv ℝ (bumpAt φ y) z = 0 := by
              rw [hev.fderiv_eq]
              exact (hasFDerivAt_const (0 : ℂ) z).fderiv
            rw [hfd0]
            simp
          · have hx_not : S.shear.symm (z - s • S.e) ∉ K_x := fun hm =>
              hz ⟨S.shear.symm (z - s • S.e), hm, S.shear.apply_symm_apply _⟩
            have hv0 : V₀_s I z = 0 := hv₀_supp I _ hx_not
            rw [hv0, zero_mul, zero_mul]
        rw [hdbar0, hG0_zero, sub_zero]
        symm
        exact Finset.sum_eq_zero fun k _ => by rw [hcomm0 k, mul_zero]
    have hmG_lp : MemLp (mollify φ (G₀_s J)) 2 volume :=
      ((lem_18_23_8 (G₀_s J) (hG₀_s_lp J)).1 φ).2.1
    have hcomm_lp : ∀ k : {i // i ∈ J.1},
        MemLp (fun w => wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume := by
      intro k
      obtain ⟨_, Λ, _, ha1⟩ := shear_coeffC_bounds S k.1
      have hcb := (friedrichsComm_bound S.norm_e φ (S.k11_contDiff_coeffC k.1) ha1
        (hV₀_s_lp (J.erase k.1 k.2))).1
      exact hcb.const_mul _
    have hcomm_sum_lp : eLpNorm (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume ≤
        ENNReal.ofReal ((q + 1 : ℝ) * errG) := by
      have hsum_le := eLpNorm_sum_le J.1.attach
        (fun k w => wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w)
      have hterm_le : ∀ k ∈ J.1.attach,
          eLpNorm (fun w => wedgeSign J.1 k.1 *
            friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume ≤
            ENNReal.ofReal errG := by
        intro k _
        have hwsign : ‖wedgeSign J.1 k.1‖ = 1 := by unfold wedgeSign; simp
        obtain ⟨_, Λ, _, ha1⟩ := shear_coeffC_bounds S k.1
        have hcb := (friedrichsComm_bound S.norm_e φ (S.k11_contDiff_coeffC k.1) ha1
          (hV₀_s_lp (J.erase k.1 k.2))).1
        have heq_norm : eLpNorm (fun w => wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume =
            eLpNorm (friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2))) 2 volume := by
          refine eLpNorm_congr_norm_ae (hcomm_lp k).aestronglyMeasurable hcb.aestronglyMeasurable
            (ae_of_all _ fun w => ?_)
          simp [hwsign]
        rw [heq_norm]
        exact hcomm_bd (k.1, J.erase k.1 k.2) s φ
          (hs_dc.trans_le (hδ_c_prop (k.1, J.erase k.1 k.2)))
          (hφ_c.trans_le (hη_c0_prop (k.1, J.erase k.1 k.2))) hφ_CF
      calc eLpNorm (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume
          ≤ ∑ k ∈ J.1.attach, eLpNorm (fun w => wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume :=
            hsum_le
        _ ≤ ∑ _k ∈ J.1.attach, ENNReal.ofReal errG := Finset.sum_le_sum hterm_le
        _ = (J.1.attach.card : ℝ≥0∞) * ENNReal.ofReal errG := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((q + 1 : ℝ) * errG) := by
            have hcard : J.1.attach.card = q + 1 := by
              rw [Finset.card_attach]
              exact J.2
            rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            simp
    have hsplit_ind : Ω.indicator (classicalDbarCoeff u J - g₀ J) = fun x =>
        Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x')) x +
        Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x')) x := by
      funext x
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx, Pi.sub_apply]
        have hG_eq : G₀ J (S.shear x) = g₀ J x := by
          dsimp only [G₀]; rw [S.shear.symm_apply_apply]
        rw [hG_eq, ← hpde x hx]
        ring
      · simp [hx]
    have hae_m1 : AEStronglyMeasurable (Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x'))) volume := by
      refine AEStronglyMeasurable.indicator ?_ hΩ.measurableSet
      have hm_sum : AEStronglyMeasurable (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hcomm_lp k).aestronglyMeasurable
      exact hm_sum.comp_quasiMeasurePreserving S.k11_measurePreserving_shear.quasiMeasurePreserving
    have hae_m2 : AEStronglyMeasurable
        (Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x'))) volume := by
      refine AEStronglyMeasurable.indicator ?_ hΩ.measurableSet
      exact (hmG_lp.sub (hG₀_lp J)).aestronglyMeasurable.comp_quasiMeasurePreserving
        S.k11_measurePreserving_shear.quasiMeasurePreserving
    have hterm1 : eLpNorm (Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x'))) 2 volume ≤
        ENNReal.ofReal ((q + 1 : ℝ) * errG) := by
      have hm_sum : AEStronglyMeasurable (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hcomm_lp k).aestronglyMeasurable
      calc eLpNorm (Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x'))) 2 volume
          ≤ eLpNorm (fun x' => (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) (S.shear x')) 2 volume := by
            refine eLpNorm_mono_ae hae_m1 (ae_of_all _ fun x' => ?_)
            by_cases hx' : x' ∈ Ω <;> simp [hx']
        _ = eLpNorm (fun w => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) w) 2 volume :=
            eLpNorm_comp_measurePreserving hm_sum S.k11_measurePreserving_shear
        _ ≤ ENNReal.ofReal ((q + 1 : ℝ) * errG) := hcomm_sum_lp
    have hterm2 : eLpNorm (Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x'))) 2 volume ≤
        ENNReal.ofReal (2 * errG) := by
      have htri : mollify φ (G₀_s J) - G₀ J =
          (mollify φ (G₀_s J) - G₀_s J) + (G₀_s J - G₀ J) := by
        funext w; simp [Pi.sub_apply, Pi.add_apply]
      calc eLpNorm (Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x'))) 2 volume
          ≤ eLpNorm (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x')) 2 volume := by
            refine eLpNorm_mono_ae hae_m2 (ae_of_all _ fun x' => ?_)
            by_cases hx' : x' ∈ Ω <;> simp [hx']
        _ = eLpNorm (mollify φ (G₀_s J) - G₀ J) 2 volume :=
            eLpNorm_comp_measurePreserving (hmG_lp.sub (hG₀_lp J)).aestronglyMeasurable
              S.k11_measurePreserving_shear
        _ ≤ eLpNorm (mollify φ (G₀_s J) - G₀_s J) 2 volume +
              eLpNorm (G₀_s J - G₀ J) 2 volume := by
            rw [htri]
            exact eLpNorm_add_le (p := 2) (by norm_num)
        _ ≤ ENNReal.ofReal errG + ENNReal.ofReal errG :=
            add_le_add (hG_mol J φ hφ_g) (hG_shift J s hs_dg)
        _ = ENNReal.ofReal (2 * errG) := by
            rw [← ENNReal.ofReal_add herrG_pos.le herrG_pos.le]
            ring_nf
    rw [hsplit_ind]
    calc eLpNorm (Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x')) +
            Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x'))) 2 volume
        ≤ eLpNorm (Ω.indicator (fun x' => ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
              friedrichsComm S.e φ (S.coeffC k.1) (V₀_s (J.erase k.1 k.2)) (S.shear x'))) 2 volume +
            eLpNorm (Ω.indicator (fun x' => (mollify φ (G₀_s J) - G₀ J) (S.shear x'))) 2 volume :=
          eLpNorm_add_le (p := 2) (by norm_num)
      _ ≤ ENNReal.ofReal ((q + 1 : ℝ) * errG) + ENNReal.ofReal (2 * errG) :=
          add_le_add hterm1 hterm2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [errG]
          field_simp
          ring

end LocalApprox

/-! ## Section 4: Global Friedrichs Density on Smoothly Bounded Domains -/

section GlobalFriedrichs

variable {n p q : ℕ}

private theorem dbarPartial_const (k : Fin n) (c : ℂ) (x : Cn n) :
    dbarPartial k (fun _ : Cn n => c) x = 0 := by
  unfold dbarPartial
  have h0 : fderiv ℝ (fun _ : Cn n => c) x = 0 := (hasFDerivAt_const c x).fderiv
  simp [h0]

private theorem dbarPartial_add (k : Fin n) {f₁ f₂ : Cn n → ℂ} {x : Cn n}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    dbarPartial k (fun y => f₁ y + f₂ y) x = dbarPartial k f₁ x + dbarPartial k f₂ x := by
  unfold dbarPartial
  rw [fderiv_fun_add hf₁ hf₂]
  simp only [add_apply]
  ring

private theorem dbarPartial_fun_sum {ι : Type*} (s : Finset ι) (k : Fin n) (f : ι → Cn n → ℂ)
    {x : Cn n} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    dbarPartial k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dbarPartial k (f i) x := by
  unfold dbarPartial
  rw [fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

private theorem classicalDbarCoeff_add {u₁ u₂ : MultiIdx n q → Cn n → ℂ}
    {J : MultiIdx n (q + 1)} {x : Cn n}
    (hu₁ : ∀ I, DifferentiableAt ℝ (u₁ I) x) (hu₂ : ∀ I, DifferentiableAt ℝ (u₂ I) x) :
    classicalDbarCoeff (fun I y => u₁ I y + u₂ I y) J x =
      classicalDbarCoeff u₁ J x + classicalDbarCoeff u₂ J x := by
  unfold classicalDbarCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dbarPartial_add k.1 (hu₁ _) (hu₂ _)]
  ring

private theorem classicalDbarCoeff_fun_sum {ι : Type*} (s : Finset ι)
    (u : ι → MultiIdx n q → Cn n → ℂ) {J : MultiIdx n (q + 1)} {x : Cn n}
    (hu : ∀ i ∈ s, ∀ I, DifferentiableAt ℝ (u i I) x) :
    classicalDbarCoeff (fun I y => ∑ i ∈ s, u i I y) J x =
      ∑ i ∈ s, classicalDbarCoeff (u i) J x := by
  unfold classicalDbarCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dbarPartial_fun_sum s k.1 (fun i y => u i (J.erase k.1 k.2) y) (fun i hi => hu i hi _)]
  rw [Finset.mul_sum]

/-- Global `ε`-form Friedrichs approximation on a bounded open set `Ω ⊆ ℂⁿ` with smooth boundary
for `(0,q)` scalar coefficient families `(v, g)` satisfying `IsWeakDbarOn Ω v g`. -/
theorem friedrichs_cform_eps {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : HasSmoothBoundary Ω) {v : MultiIdx n q → Cn n → ℂ} {g : MultiIdx n (q + 1) → Cn n → ℂ}
    (h : IsWeakDbarOn Ω v g) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u I - v I)) 2 volume ≤ ENNReal.ofReal ε) ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u J - g J)) 2 volume ≤ ENNReal.ofReal ε) := by
  classical
  let r : Cn n → ℝ := fun p =>
    if hp : p ∈ frontier Ω then (Classical.choice (lem_18_27_10 hs hp)).r else 1
  have hr : ∀ p ∈ frontier Ω, 0 < r p := fun p hp => by
    simp only [r, hp, ↓reduceDIte]
    exact (Classical.choice (lem_18_27_10 hs hp)).r_pos
  obtain ⟨χ₀, s, χ, hχ₀, hχ_s, hsum⟩ := lem_18_27_6 Ω hΩ hb r hr
  let N : ℝ := (s.card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let ε' : ℝ := ε / N
  have hε' : 0 < ε' := div_pos hε hN_pos
  let v₀ : MultiIdx n q → Cn n → ℂ := fun I x => Ω.indicator (fun y => χ₀ y * v I y) x
  let g₀ : MultiIdx n (q + 1) → Cn n → ℂ := fun J x =>
    Ω.indicator (fun y => χ₀ y * g J y + ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dbarPartial k.1 χ₀ y * v (J.erase k.1 k.2) y) x
  have hcut₀ := isWeakDbarOn_cutoff hΩ h χ₀ hχ₀.1 hχ₀.2.1
  have hv₀_eq : ∀ I, Ω.indicator (v₀ I) = v₀ I := fun I => by
    funext x; by_cases hx : x ∈ Ω <;> simp [v₀, hx]
  have hg₀_eq : ∀ J, Ω.indicator (g₀ J) = g₀ J := fun J => by
    funext x; by_cases hx : x ∈ Ω <;> simp [g₀, hx]
  have hv₀_lp : ∀ I, MemLp (v₀ I) 2 volume := fun I => hv₀_eq I ▸ hcut₀.1.1 I
  have hg₀_lp : ∀ J, MemLp (g₀ J) 2 volume := fun J => hg₀_eq J ▸ hcut₀.1.2.1 J
  obtain ⟨u₀, hu₀_cd, hu₀_v, hu₀_g⟩ :=
    interior_mollify_approx hΩ hv₀_lp hg₀_lp (hcut₀.2 hχ₀.2.2) hε'
  let v_p : Cn n → MultiIdx n q → Cn n → ℂ := fun p I x =>
    Ω.indicator (fun y => χ p y * v I y) x
  let g_p : Cn n → MultiIdx n (q + 1) → Cn n → ℂ := fun p J x =>
    Ω.indicator (fun y => χ p y * g J y + ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dbarPartial k.1 (χ p) y * v (J.erase k.1 k.2) y) x
  have hchart_approx : ∀ p_pt : {p // p ∈ s}, ∃ u_p : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u_p I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u_p I - v_p p_pt.1 I)) 2 volume ≤ ENNReal.ofReal ε') ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u_p J - g_p p_pt.1 J)) 2 volume ≤
        ENNReal.ofReal ε') := by
    rintro ⟨p_pt, hp_s⟩
    obtain ⟨hp_fr, hp_test⟩ := hχ_s p_pt hp_s
    let G_p : GraphChart Ω p_pt := Classical.choice (lem_18_27_10 hs hp_fr)
    have hr_eq : r p_pt = G_p.r := by simp only [r, G_p, hp_fr, ↓reduceDIte]
    have hp_test' : IsTestFn (Metric.ball p_pt G_p.r) (χ p_pt) := hr_eq ▸ hp_test
    exact graphChart_approx hΩ G_p h hp_test' hε'
  choose u_fn hu_cd hu_v hu_g using hchart_approx
  let u : MultiIdx n q → Cn n → ℂ := fun I x =>
    u₀ I x + ∑ p_pt ∈ s.attach, u_fn p_pt I x
  have hu_cd' : ∀ I, ContDiff ℝ ∞ (u I) := fun I =>
    (hu₀_cd I).add (ContDiff.sum fun p_pt _ => hu_cd p_pt I)
  refine ⟨u, hu_cd', ?_, ?_⟩
  · intro I
    have hsplit_v : Ω.indicator (u I - v I) =
        Ω.indicator (u₀ I - v₀ I) +
          fun x => ∑ p_pt ∈ s.attach, Ω.indicator (u_fn p_pt I - v_p p_pt.1 I) x := by
      funext x
      by_cases hx : x ∈ Ω
      · have hsum_x : χ₀ x + ∑ p_pt ∈ s, χ p_pt x = 1 := hsum x hx
        have hv_sum : v₀ I x + ∑ p_pt ∈ s.attach, v_p p_pt.1 I x = v I x := by
          simp only [v₀, v_p, Set.indicator_of_mem hx, Finset.sum_attach s (fun q => χ q x * v I x),
            ← Finset.sum_mul, ← add_mul, hsum_x, one_mul]
        simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem hx, u, Finset.sum_sub_distrib]
        linear_combination hv_sum
      · simp [hx]
    rw [hsplit_v]
    calc eLpNorm (Ω.indicator (u₀ I - v₀ I) +
            fun x => ∑ p_pt ∈ s.attach, Ω.indicator (u_fn p_pt I - v_p p_pt.1 I) x) 2 volume
        ≤ eLpNorm (Ω.indicator (u₀ I - v₀ I)) 2 volume +
            eLpNorm (fun x => ∑ p_pt ∈ s.attach, Ω.indicator (u_fn p_pt I - v_p p_pt.1 I) x) 2 volume :=
          eLpNorm_add_le (p := 2) (by norm_num)
      _ ≤ eLpNorm (Ω.indicator (u₀ I - v₀ I)) 2 volume +
            ∑ p_pt ∈ s.attach, eLpNorm (Ω.indicator (u_fn p_pt I - v_p p_pt.1 I)) 2 volume :=
          add_le_add le_rfl (eLpNorm_sum_le s.attach _)
      _ ≤ ENNReal.ofReal ε' + ∑ _p_pt ∈ s.attach, ENNReal.ofReal ε' :=
          add_le_add (hu₀_v I) (Finset.sum_le_sum fun p_pt _ => hu_v p_pt I)
      _ = ENNReal.ofReal ε' + (s.card : ℝ≥0∞) * ENNReal.ofReal ε' := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add hε'.le (by positivity)]
          congr 1
          dsimp [ε', N]
          field_simp
          ring
  · intro J
    have hsplit_g : Ω.indicator (classicalDbarCoeff u J - g J) =
        Ω.indicator (classicalDbarCoeff u₀ J - g₀ J) +
          fun x => ∑ p_pt ∈ s.attach,
            Ω.indicator (classicalDbarCoeff (u_fn p_pt) J - g_p p_pt.1 J) x := by
      funext x
      by_cases hx : x ∈ Ω
      · have hsum_x : χ₀ x + ∑ p_pt ∈ s, χ p_pt x = 1 := hsum x hx
        have hsum_dbar : ∀ k : Fin n,
            dbarPartial k χ₀ x + ∑ p_pt ∈ s, dbarPartial k (χ p_pt) x = 0 := by
          intro k
          have hev : (fun y => χ₀ y + ∑ p_pt ∈ s, χ p_pt y) =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
            Filter.eventually_of_mem (hΩ.mem_nhds hx) hsum
          have hfd0 : fderiv ℝ (fun y => χ₀ y + ∑ p_pt ∈ s, χ p_pt y) x = 0 := by
            rw [hev.fderiv_eq]
            exact (hasFDerivAt_const (1 : ℂ) x).fderiv
          have hd0 : dbarPartial k (fun y => χ₀ y + ∑ p_pt ∈ s, χ p_pt y) x = 0 := by
            unfold dbarPartial
            simp [hfd0]
          have hd_χ₀ : DifferentiableAt ℝ χ₀ x := (hχ₀.1.differentiable (by simp)) x
          have hd_χp : ∀ p_pt ∈ s, DifferentiableAt ℝ (χ p_pt) x := fun p_pt hp =>
            ((hχ_s p_pt hp).2.1.differentiable (by simp)) x
          have hd_sum : DifferentiableAt ℝ (fun y => ∑ p_pt ∈ s, χ p_pt y) x :=
            DifferentiableAt.fun_sum hd_χp
          rw [dbarPartial_add k hd_χ₀ hd_sum,
            dbarPartial_fun_sum s k χ hd_χp] at hd0
          exact hd0
        have hg_sum : g₀ J x + ∑ p_pt ∈ s.attach, g_p p_pt.1 J x = g J x := by
          simp only [g₀, g_p, Set.indicator_of_mem hx,
            Finset.sum_attach s (fun q => χ q x * g J x + ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dbarPartial k.1 (χ q) x * v (J.erase k.1 k.2) x),
            Finset.sum_add_distrib]
          have h1 : χ₀ x * g J x + ∑ q ∈ s, χ q x * g J x = g J x := by
            rw [← Finset.sum_mul, ← add_mul, hsum_x, one_mul]
          have h2 : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * dbarPartial k.1 χ₀ x *
                v (J.erase k.1 k.2) x) +
              ∑ q ∈ s, ∑ k ∈ J.1.attach,
                wedgeSign J.1 k.1 * dbarPartial k.1 (χ q) x * v (J.erase k.1 k.2) x = 0 := by
            rw [Finset.sum_comm (s := s), ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk_eq : wedgeSign J.1 k.1 * dbarPartial k.1 χ₀ x * v (J.erase k.1 k.2) x +
                ∑ q ∈ s, wedgeSign J.1 k.1 * dbarPartial k.1 (χ q) x * v (J.erase k.1 k.2) x =
                wedgeSign J.1 k.1 * (dbarPartial k.1 χ₀ x + ∑ q ∈ s, dbarPartial k.1 (χ q) x) *
                  v (J.erase k.1 k.2) x := by
              simp only [← Finset.sum_mul, ← Finset.mul_sum]
              ring
            rw [hk_eq, hsum_dbar k.1, mul_zero, zero_mul]
          linear_combination h1 + h2
        have hdu_sum : classicalDbarCoeff u J x =
            classicalDbarCoeff u₀ J x + ∑ p_pt ∈ s.attach, classicalDbarCoeff (u_fn p_pt) J x := by
          have hd₀ : ∀ I, DifferentiableAt ℝ (u₀ I) x := fun I =>
            ((hu₀_cd I).differentiable (by simp)) x
          have hdp : ∀ p_pt ∈ s.attach, ∀ I, DifferentiableAt ℝ (u_fn p_pt I) x :=
            fun p_pt _ I => ((hu_cd p_pt I).differentiable (by simp)) x
          have hds : ∀ I, DifferentiableAt ℝ (fun y => ∑ p_pt ∈ s.attach, u_fn p_pt I y) x :=
            fun I => DifferentiableAt.fun_sum fun p_pt hp => hdp p_pt hp I
          dsimp only [u]
          rw [classicalDbarCoeff_add hd₀ hds, classicalDbarCoeff_fun_sum s.attach u_fn hdp]
        simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem hx, hdu_sum,
          Finset.sum_sub_distrib]
        linear_combination hg_sum
      · simp [hx]
    rw [hsplit_g]
    calc eLpNorm (Ω.indicator (classicalDbarCoeff u₀ J - g₀ J) +
            fun x => ∑ p_pt ∈ s.attach,
              Ω.indicator (classicalDbarCoeff (u_fn p_pt) J - g_p p_pt.1 J) x) 2 volume
        ≤ eLpNorm (Ω.indicator (classicalDbarCoeff u₀ J - g₀ J)) 2 volume +
            eLpNorm (fun x => ∑ p_pt ∈ s.attach,
              Ω.indicator (classicalDbarCoeff (u_fn p_pt) J - g_p p_pt.1 J) x) 2 volume :=
          eLpNorm_add_le (p := 2) (by norm_num)
      _ ≤ eLpNorm (Ω.indicator (classicalDbarCoeff u₀ J - g₀ J)) 2 volume +
            ∑ p_pt ∈ s.attach,
              eLpNorm (Ω.indicator (classicalDbarCoeff (u_fn p_pt) J - g_p p_pt.1 J)) 2 volume :=
          add_le_add le_rfl (eLpNorm_sum_le s.attach _)
      _ ≤ ENNReal.ofReal ε' + ∑ _p_pt ∈ s.attach, ENNReal.ofReal ε' :=
          add_le_add (hu₀_g J) (Finset.sum_le_sum fun p_pt _ => hu_g p_pt J)
      _ = ENNReal.ofReal ε' + (s.card : ℝ≥0∞) * ENNReal.ofReal ε' := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add hε'.le (by positivity)]
          congr 1
          dsimp [ε', N]
          field_simp
          ring

/-- Sequence version of `friedrichs_cform_eps`. -/
theorem friedrichs_cform {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : HasSmoothBoundary Ω) {v : MultiIdx n q → Cn n → ℂ} {g : MultiIdx n (q + 1) → Cn n → ℂ}
    (h : IsWeakDbarOn Ω v g) :
    ∃ u_m : ℕ → MultiIdx n q → Cn n → ℂ,
      (∀ m I, ContDiff ℝ ∞ (u_m m I)) ∧
      (∀ I, Tendsto (fun m => eLpNorm (Ω.indicator (u_m m I - v I)) 2 volume) atTop (𝓝 0)) ∧
      (∀ J, Tendsto (fun m => eLpNorm (Ω.indicator (classicalDbarCoeff (u_m m) J - g J)) 2 volume)
        atTop (𝓝 0)) := by
  have hex : ∀ m : ℕ, ∃ u : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u I - v I)) 2 volume ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))) ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u J - g J)) 2 volume ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1))) :=
    fun m => friedrichs_cform_eps hΩ hb hs h (by positivity)
  choose u_m hu_cd hu_v hu_g using hex
  refine ⟨u_m, hu_cd, fun I => ?_, fun J => ?_⟩
  · have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => by positivity) (fun m => hu_v m I)
  · have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => by positivity) (fun m => hu_g m J)

private theorem memLp_indicator_of_continuous_bounded {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Cn n → ℂ} (hf : Continuous f) :
    MemLp (Ω.indicator f) 2 volume := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Cn n)
  have hint_ball : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.closedBall 0 R) volume :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hint_Ω : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume := hint_ball.mono_set hR
  exact (memLp_indicator_two_iff hΩ.measurableSet).mpr ⟨hf.aestronglyMeasurable.restrict, hint_Ω⟩

private theorem continuous_classicalDbarCoeff {u : MultiIdx n q → Cn n → ℂ}
    (hu : ∀ I, ContDiff ℝ 1 (u I)) (J : MultiIdx n (q + 1)) :
    Continuous (classicalDbarCoeff u J) := by
  unfold classicalDbarCoeff
  refine continuous_finsetSum _ fun k _ => ?_
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  exact continuous_const.mul ((contDiff_dbarPartial (hu _) h01 k.1).continuous)

/-- Global Euclidean `L²(Ω)` approximation of a `(p, 0)`-form `v` (no weak `∂̄` needed, used for
the `q = 0` degree case of `dbarPred`) by `ContDiff ℝ ∞` forms. -/
theorem memLp_pqform_smooth_approx_eps {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v : PQForm n p q} (hv : ∀ I₀ I, MemLp (Ω.indicator (PQForm.coeff v I₀ I)) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : PQForm n p q, ContDiff ℝ ∞ u ∧
      (∫ z in Ω, ‖u z - v z‖ ^ 2) ≤ ε := by
  classical
  let K : ℝ := (Fintype.card (FormIdx n p q) : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let η : ℝ := Real.sqrt (ε / K)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  have hex : ∀ IJ : FormIdx n p q, ∃ ψ : Cn n → ℂ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        eLpNorm (Ω.indicator ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2)) 2 volume ≤
          ENNReal.ofReal η := by
    intro IJ
    obtain ⟨ψ, hψ, hψc, herr⟩ := exists_smooth_compact_approx_memLp (hv IJ.1 IJ.2) hη
    refine ⟨ψ, hψ, hψc, ?_⟩
    have hdiff : Ω.indicator ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2) =
        Ω.indicator (ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2)) := by
      funext z; by_cases hz : z ∈ Ω <;> simp [hz]
    have hm_lp : MemLp (ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2)) 2 volume :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).sub (hv IJ.1 IJ.2)
    calc eLpNorm (Ω.indicator ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2)) 2 volume
        ≤ eLpNorm (ψ - Ω.indicator (PQForm.coeff v IJ.1 IJ.2)) 2 volume := by
          rw [hdiff]
          refine eLpNorm_mono_ae (hm_lp.aestronglyMeasurable.indicator hΩ.measurableSet)
            (ae_of_all _ fun z => by by_cases hz : z ∈ Ω <;> simp [hz])
      _ = eLpNorm (Ω.indicator (PQForm.coeff v IJ.1 IJ.2) - ψ) 2 volume := by
          rw [eLpNorm_sub_comm]
      _ ≤ ENNReal.ofReal η := herr
  choose ψ_fn hψ_cd hψ_cs hψ_err using hex
  let u : PQForm n p q := PQForm.ofCoeff fun I₀ I z => ψ_fn (I₀, I) z
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [← contDiffOn_univ,
      show ContDiffOn ℝ ∞ u Set.univ ↔
        ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff u IJ.1 IJ.2) Set.univ from
        contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I₀, I⟩
    have heq : PQForm.coeff u I₀ I = ψ_fn (I₀, I) := PQForm.coeff_ofCoeff _ I₀ I
    rw [heq, contDiffOn_univ]
    exact hψ_cd (I₀, I)
  refine ⟨u, hu_cd, ?_⟩
  have hnorm_sum : (fun z => ‖u z - v z‖ ^ 2) =
      fun z => ∑ IJ : FormIdx n p q, ‖ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2 := by
    funext z
    rw [FormFiber.norm_sq_eq,
      ← Fintype.sum_prod_type' (fun I₀ I => ‖FormFiber.coeff (u z - v z) I₀ I‖ ^ 2)]
    refine Finset.sum_congr rfl fun ⟨I₀, I⟩ _ => ?_
    change ‖FormFiber.coeff (u z - v z) I₀ I‖ ^ 2 = ‖ψ_fn (I₀, I) z - PQForm.coeff v I₀ I z‖ ^ 2
    rw [FormFiber.coeff_sub]
    change ‖PQForm.coeff u I₀ I z - PQForm.coeff v I₀ I z‖ ^ 2 = _
    rw [PQForm.coeff_ofCoeff]
  have hint_term : ∀ IJ : FormIdx n p q,
      IntegrableOn (fun z => ‖ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) Ω volume ∧
      (∫ z in Ω, ‖ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) ≤ ε / K := by
    intro IJ
    have hmem : MemLp (Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z)) 2 volume := by
      have heq : Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z) =
          Ω.indicator (ψ_fn IJ) - Ω.indicator (PQForm.coeff v IJ.1 IJ.2) := by
        funext z; by_cases hz : z ∈ Ω <;> simp [hz]
      rw [heq]
      exact ((hψ_cd IJ).continuous.memLp_of_hasCompactSupport (hψ_cs IJ)).indicator
        hΩ.measurableSet |>.sub (hv IJ.1 IJ.2)
    have hi : IntegrableOn (fun z => ‖ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) Ω volume :=
      (memLp_indicator_two_iff hΩ.measurableSet).mp hmem |>.2
    refine ⟨hi, ?_⟩
    rw [setIntegral_norm_sq_eq_eLpNorm hΩ.measurableSet hmem]
    have herr' : eLpNorm (Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z)) 2 volume ≤
        ENNReal.ofReal η := by
      have heq : Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z) =
          Ω.indicator (ψ_fn IJ) - Ω.indicator (PQForm.coeff v IJ.1 IJ.2) := by
        funext z; by_cases hz : z ∈ Ω <;> simp [hz]
      rw [heq]
      exact hψ_err IJ
    have htoReal : (eLpNorm (Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z)) 2 volume).toReal ≤
        η := by
      calc (eLpNorm _ 2 volume).toReal
          ≤ (ENNReal.ofReal η).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top herr'
        _ = η := ENNReal.toReal_ofReal hη.le
    have hsq_le : (eLpNorm (Ω.indicator (fun z => ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z)) 2 volume).toReal ^ 2 ≤
        η ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
    have hη_sq : η ^ 2 = ε / K := Real.sq_sqrt (div_pos hε hK_pos).le
    linarith
  rw [hnorm_sum, integral_finsetSum Finset.univ fun IJ _ => (hint_term IJ).1]
  calc ∑ IJ : FormIdx n p q, ∫ z in Ω, ‖ψ_fn IJ z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2
      ≤ ∑ _IJ : FormIdx n p q, (ε / K) := Finset.sum_le_sum fun IJ _ => (hint_term IJ).2
    _ = (Fintype.card (FormIdx n p q) : ℝ) * (ε / K) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (ε / K) := by
        apply mul_le_mul_of_nonneg_right _ (div_pos hε hK_pos).le
        dsimp [K]
        linarith
    _ = ε := by field_simp

/-- Sequence version of `memLp_pqform_smooth_approx_eps`. -/
theorem memLp_pqform_smooth_approx {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v : PQForm n p q} (hv : ∀ I₀ I, MemLp (Ω.indicator (PQForm.coeff v I₀ I)) 2 volume) :
    ∃ u_m : ℕ → PQForm n p q,
      (∀ m, ContDiff ℝ ∞ (u_m m)) ∧
      Tendsto (fun m => ∫ z in Ω, ‖u_m m z - v z‖ ^ 2) atTop (𝓝 0) := by
  have hex : ∀ m : ℕ, ∃ u : PQForm n p q,
      ContDiff ℝ ∞ u ∧ (∫ z in Ω, ‖u z - v z‖ ^ 2) ≤ 1 / ((m : ℝ) + 1) :=
    fun m => memLp_pqform_smooth_approx_eps hΩ hv (by positivity)
  choose u_m hu_cd hu_le using hex
  refine ⟨u_m, hu_cd, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun m => integral_nonneg fun _ => sq_nonneg _) hu_le

/-- Global Friedrichs approximation for `(p, q)`-forms on a bounded open set `Ω ⊆ ℂⁿ` with
smooth boundary, returning `ContDiff ℝ ∞` forms approximating both `v` and its `∂̄` image `g`
in Euclidean `L²(Ω)`. -/
theorem friedrichs_pqform_eps {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : HasSmoothBoundary Ω) {v : PQForm n p q} {g : PQForm n p (q + 1)}
    (h : ∀ I₀ : MultiIdx n p,
      IsWeakDbarOn Ω (fun I => PQForm.coeff v I₀ I)
        (fun J z => koszulSign p * PQForm.coeff g I₀ J z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : PQForm n p q, ContDiff ℝ ∞ u ∧
      (∫ z in Ω, ‖u z - v z‖ ^ 2) ≤ ε ∧
      (∫ z in Ω, ‖PQForm.ofCoeff (fun I₀ J z =>
        koszulSign p * classicalDbarCoeff (PQForm.coeff u I₀) J z) z - g z‖ ^ 2) ≤ ε := by
  classical
  let K₁ : ℝ := (Fintype.card (FormIdx n p q) : ℝ) + 1
  let K₂ : ℝ := (Fintype.card (FormIdx n p (q + 1)) : ℝ) + 1
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := by positivity
  let η : ℝ := Real.sqrt (ε / K)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  have hex : ∀ I₀ : MultiIdx n p, ∃ u_I₀ : MultiIdx n q → Cn n → ℂ,
      (∀ I, ContDiff ℝ ∞ (u_I₀ I)) ∧
      (∀ I, eLpNorm (Ω.indicator (u_I₀ I - PQForm.coeff v I₀ I)) 2 volume ≤ ENNReal.ofReal η) ∧
      (∀ J, eLpNorm (Ω.indicator (classicalDbarCoeff u_I₀ J -
          fun z => koszulSign p * PQForm.coeff g I₀ J z)) 2 volume ≤ ENNReal.ofReal η) :=
    fun I₀ => friedrichs_cform_eps hΩ hb hs (h I₀) hη
  choose u_fn hu_cd hu_v hu_g using hex
  let u : PQForm n p q := PQForm.ofCoeff fun I₀ I z => u_fn I₀ I z
  let du : PQForm n p (q + 1) := PQForm.ofCoeff fun I₀ J z =>
    koszulSign p * classicalDbarCoeff (PQForm.coeff u I₀) J z
  have hu_cd' : ContDiff ℝ ∞ u := by
    rw [← contDiffOn_univ,
      show ContDiffOn ℝ ∞ u Set.univ ↔
        ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff u IJ.1 IJ.2) Set.univ from
        contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I₀, I⟩
    have heq : PQForm.coeff u I₀ I = u_fn I₀ I := PQForm.coeff_ofCoeff _ I₀ I
    rw [heq, contDiffOn_univ]
    exact hu_cd I₀ I
  refine ⟨u, hu_cd', ?_, ?_⟩
  · have hnorm_sum : (fun z => ‖u z - v z‖ ^ 2) =
        fun z => ∑ IJ : FormIdx n p q, ‖u_fn IJ.1 IJ.2 z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2 := by
      funext z
      rw [FormFiber.norm_sq_eq,
        ← Fintype.sum_prod_type' (fun I₀ I => ‖FormFiber.coeff (u z - v z) I₀ I‖ ^ 2)]
      refine Finset.sum_congr rfl fun ⟨I₀, I⟩ _ => ?_
      change ‖FormFiber.coeff (u z - v z) I₀ I‖ ^ 2 = ‖u_fn I₀ I z - PQForm.coeff v I₀ I z‖ ^ 2
      rw [FormFiber.coeff_sub]
      change ‖PQForm.coeff u I₀ I z - PQForm.coeff v I₀ I z‖ ^ 2 = _
      rw [PQForm.coeff_ofCoeff]
    have hint_term : ∀ IJ : FormIdx n p q,
        IntegrableOn (fun z => ‖u_fn IJ.1 IJ.2 z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) Ω volume ∧
        (∫ z in Ω, ‖u_fn IJ.1 IJ.2 z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) ≤ ε / K := by
      rintro ⟨I₀, I⟩
      dsimp only
      have hu_lp : MemLp (Ω.indicator (u_fn I₀ I)) 2 volume :=
        memLp_indicator_of_continuous_bounded hΩ hb (hu_cd I₀ I).continuous
      have hmem : MemLp (Ω.indicator (u_fn I₀ I - PQForm.coeff v I₀ I)) 2 volume := by
        have heq : Ω.indicator (u_fn I₀ I - PQForm.coeff v I₀ I) =
            Ω.indicator (u_fn I₀ I) - Ω.indicator (PQForm.coeff v I₀ I) := by
          funext z; by_cases hz : z ∈ Ω <;> simp [hz]
        rw [heq]
        exact hu_lp.sub ((h I₀).1 I)
      have hi : IntegrableOn (fun z => ‖u_fn I₀ I z - PQForm.coeff v I₀ I z‖ ^ 2) Ω volume :=
        (memLp_indicator_two_iff hΩ.measurableSet).mp hmem |>.2
      refine ⟨hi, ?_⟩
      change (∫ z in Ω, ‖(u_fn I₀ I - PQForm.coeff v I₀ I) z‖ ^ 2) ≤ ε / K
      rw [setIntegral_norm_sq_eq_eLpNorm hΩ.measurableSet hmem]
      have htoReal : (eLpNorm (Ω.indicator (u_fn I₀ I - PQForm.coeff v I₀ I)) 2 volume).toReal ≤ η :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_v I₀ I)).trans_eq (ENNReal.toReal_ofReal hη.le)
      have hsq_le : (eLpNorm (Ω.indicator (u_fn I₀ I - PQForm.coeff v I₀ I)) 2 volume).toReal ^ 2 ≤
          η ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      have hη_sq : η ^ 2 = ε / K := Real.sq_sqrt (div_pos hε hK_pos).le
      linarith
    rw [hnorm_sum, integral_finsetSum Finset.univ fun IJ _ => (hint_term IJ).1]
    calc ∑ IJ : FormIdx n p q, ∫ z in Ω, ‖u_fn IJ.1 IJ.2 z - PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2
        ≤ ∑ _IJ : FormIdx n p q, (ε / K) := Finset.sum_le_sum fun IJ _ => (hint_term IJ).2
      _ = (Fintype.card (FormIdx n p q) : ℝ) * (ε / K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (ε / K) := by
          apply mul_le_mul_of_nonneg_right _ (div_pos hε hK_pos).le
          have h1 : (Fintype.card (FormIdx n p q) : ℝ) ≤ K₁ := by dsimp [K₁]; linarith
          exact h1.trans (le_max_left K₁ K₂)
      _ = ε := by field_simp
  · have hks : ‖koszulSign p‖ = 1 := by unfold koszulSign; simp
    have hks2 : koszulSign p ^ 2 = 1 := by
      unfold koszulSign; simp [sq, ← pow_add]
    have hu_coeff : ∀ I₀, PQForm.coeff u I₀ = u_fn I₀ := fun I₀ => by
      funext I; exact PQForm.coeff_ofCoeff _ I₀ I
    have hnorm_sum : (fun z => ‖du z - g z‖ ^ 2) =
        fun z => ∑ IJ : FormIdx n p (q + 1),
          ‖classicalDbarCoeff (u_fn IJ.1) IJ.2 z - koszulSign p * PQForm.coeff g IJ.1 IJ.2 z‖ ^ 2 := by
      funext z
      rw [FormFiber.norm_sq_eq,
        ← Fintype.sum_prod_type' (fun I₀ J => ‖FormFiber.coeff (du z - g z) I₀ J‖ ^ 2)]
      refine Finset.sum_congr rfl fun ⟨I₀, J⟩ _ => ?_
      have hc : FormFiber.coeff (du z - g z) I₀ J =
          koszulSign p * (classicalDbarCoeff (u_fn I₀) J z -
            koszulSign p * PQForm.coeff g I₀ J z) := by
        rw [FormFiber.coeff_sub]
        change PQForm.coeff du I₀ J z - PQForm.coeff g I₀ J z = _
        rw [PQForm.coeff_ofCoeff, hu_coeff, mul_sub, ← mul_assoc, ← sq, hks2, one_mul]
      rw [hc, norm_mul, hks, one_mul]
    have hint_term : ∀ IJ : FormIdx n p (q + 1),
        IntegrableOn (fun z => ‖classicalDbarCoeff (u_fn IJ.1) IJ.2 z -
            koszulSign p * PQForm.coeff g IJ.1 IJ.2 z‖ ^ 2) Ω volume ∧
        (∫ z in Ω, ‖classicalDbarCoeff (u_fn IJ.1) IJ.2 z -
            koszulSign p * PQForm.coeff g IJ.1 IJ.2 z‖ ^ 2) ≤ ε / K := by
      rintro ⟨I₀, J⟩
      dsimp only
      have hdc_cont : Continuous (classicalDbarCoeff (u_fn I₀) J) :=
        continuous_classicalDbarCoeff (fun I => (hu_cd I₀ I).of_le (by simp)) J
      have hdc_lp : MemLp (Ω.indicator (classicalDbarCoeff (u_fn I₀) J)) 2 volume :=
        memLp_indicator_of_continuous_bounded hΩ hb hdc_cont
      have hmem : MemLp (Ω.indicator (classicalDbarCoeff (u_fn I₀) J -
          fun z => koszulSign p * PQForm.coeff g I₀ J z)) 2 volume := by
        have heq : Ω.indicator (classicalDbarCoeff (u_fn I₀) J -
              fun z => koszulSign p * PQForm.coeff g I₀ J z) =
            Ω.indicator (classicalDbarCoeff (u_fn I₀) J) -
              Ω.indicator (fun z => koszulSign p * PQForm.coeff g I₀ J z) := by
          funext z; by_cases hz : z ∈ Ω <;> simp [hz]
        rw [heq]
        exact hdc_lp.sub ((h I₀).2.1 J)
      have hi : IntegrableOn (fun z => ‖classicalDbarCoeff (u_fn I₀) J z -
            koszulSign p * PQForm.coeff g I₀ J z‖ ^ 2) Ω volume :=
        (memLp_indicator_two_iff hΩ.measurableSet).mp hmem |>.2
      refine ⟨hi, ?_⟩
      change (∫ z in Ω, ‖(classicalDbarCoeff (u_fn I₀) J -
          fun z => koszulSign p * PQForm.coeff g I₀ J z) z‖ ^ 2) ≤ ε / K
      rw [setIntegral_norm_sq_eq_eLpNorm hΩ.measurableSet hmem]
      have htoReal : (eLpNorm (Ω.indicator (classicalDbarCoeff (u_fn I₀) J -
            fun z => koszulSign p * PQForm.coeff g I₀ J z)) 2 volume).toReal ≤ η :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_g I₀ J)).trans_eq (ENNReal.toReal_ofReal hη.le)
      have hsq_le : (eLpNorm (Ω.indicator (classicalDbarCoeff (u_fn I₀) J -
            fun z => koszulSign p * PQForm.coeff g I₀ J z)) 2 volume).toReal ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      have hη_sq : η ^ 2 = ε / K := Real.sq_sqrt (div_pos hε hK_pos).le
      linarith
    change (∫ z in Ω, ‖du z - g z‖ ^ 2) ≤ ε
    rw [hnorm_sum, integral_finsetSum Finset.univ fun IJ _ => (hint_term IJ).1]
    calc ∑ IJ : FormIdx n p (q + 1), ∫ z in Ω, ‖classicalDbarCoeff (u_fn IJ.1) IJ.2 z -
            koszulSign p * PQForm.coeff g IJ.1 IJ.2 z‖ ^ 2
        ≤ ∑ _IJ : FormIdx n p (q + 1), (ε / K) := Finset.sum_le_sum fun IJ _ => (hint_term IJ).2
      _ = (Fintype.card (FormIdx n p (q + 1)) : ℝ) * (ε / K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (ε / K) := by
          apply mul_le_mul_of_nonneg_right _ (div_pos hε hK_pos).le
          have h2 : (Fintype.card (FormIdx n p (q + 1)) : ℝ) ≤ K₂ := by dsimp [K₂]; linarith
          exact h2.trans (le_max_right K₁ K₂)
      _ = ε := by field_simp

/-- Sequence version of `friedrichs_pqform_eps`. -/
theorem friedrichs_pqform {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : HasSmoothBoundary Ω) {v : PQForm n p q} {g : PQForm n p (q + 1)}
    (h : ∀ I₀ : MultiIdx n p,
      IsWeakDbarOn Ω (fun I => PQForm.coeff v I₀ I)
        (fun J z => koszulSign p * PQForm.coeff g I₀ J z)) :
    ∃ u_m : ℕ → PQForm n p q,
      (∀ m, ContDiff ℝ ∞ (u_m m)) ∧
      Tendsto (fun m => ∫ z in Ω, ‖u_m m z - v z‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ z in Ω, ‖PQForm.ofCoeff (fun I₀ J z =>
        koszulSign p * classicalDbarCoeff (PQForm.coeff (u_m m) I₀) J z) z - g z‖ ^ 2)
        atTop (𝓝 0) := by
  have hex : ∀ m : ℕ, ∃ u : PQForm n p q, ContDiff ℝ ∞ u ∧
      (∫ z in Ω, ‖u z - v z‖ ^ 2) ≤ 1 / ((m : ℝ) + 1) ∧
      (∫ z in Ω, ‖PQForm.ofCoeff (fun I₀ J z =>
        koszulSign p * classicalDbarCoeff (PQForm.coeff u I₀) J z) z - g z‖ ^ 2) ≤
        1 / ((m : ℝ) + 1) :=
    fun m => friedrichs_pqform_eps hΩ hb hs h (by positivity)
  choose u_m hu_cd hu_v hu_g using hex
  refine ⟨u_m, hu_cd, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun m => integral_nonneg fun _ => sq_nonneg _) hu_v
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun m => integral_nonneg fun _ => sq_nonneg _) hu_g

end GlobalFriedrichs

end Catlin.Standard.DbarTheory

import Mathlib
import Catlin.Standard.AnalyticGeometry.Germs.KrullBridge
import Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv

/-!
# Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

Cohen–Macaulayness and unmixedness of one-dimensional complete intersections `O_m / J` (`m ≥ 2`),
regular coordinate sequences on `HoloGerm m`, Matsumura Thm. 17.2 depth bound on associated
primes, and finite freeness of `O_m / J` over `O_1` along an isolated parameter `f ∈ maxIdeal m`.

Supporting infrastructure for `pf-p10-length-cm`, `PidFreeDetLength`, and `BranchNormOrder`.

## Main declarations

* `zCoord1_ne_zero`, `isDiscreteValuationRing_holoGerm_one`, `isRegularLocalRing_holoGerm`,
  `regularSeq_coordGerm`, `ext_subsingleton_residue_holoGerm`.
* `ringKrullDim_quotient_ge_length_of_isRegular`, `minimalPrimes_dim_one_and_pure_of_complete_inter`,
  `complete_inter_cm_unmixed`, `isSMulRegular_quotient_of_isolated_zero`.
* `evalHolo1AlgHom` (`0 sorry` / `Std3`), `evalHolo1AlgHom_zCoord1`,
  `module_finite_quotient_over_holo1_of_isolated_zero`.
* `complete_inter_cm_free_over_holo1` (target of `pf-p10-length-cm`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators Polynomial nonZeroDivisors Pointwise
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv
open Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.KrullBridge

namespace Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

/-! ### 1. DVR, regular local ring, and maximal regular sequence on `HoloGerm m` -/

private theorem repFn_const_eventuallyEq_cm' {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq]
  exact (algebraMap ℂ (HoloGerm n) c).coe_repFn

private theorem repFn_add_eventuallyEq_cm' {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_sub_eventuallyEq_cm' {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a - b).coe_repFn]
  change a.1 - b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) - ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_mul_eventuallyEq_cm' {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private noncomputable def joinLastZeroCLM_cm (q : ℕ) : Cn q →L[ℂ] Cn (q + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z' => joinLast z' 0
      map_add' := fun u v => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      map_smul' := fun c u => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast] }

private theorem tendsto_joinLastZero_cm (q : ℕ) :
    Filter.Tendsto (joinLastZeroCLM_cm q) (𝓝 (0 : Cn q)) (𝓝 (0 : Cn (q + 1))) := by
  simpa using (joinLastZeroCLM_cm q).continuous.continuousAt (x := (0 : Cn q)) |>.tendsto

private noncomputable def evalLastZeroAlgHom_cm (q : ℕ) : HoloGerm (q + 1) →ₐ[ℂ] HoloGerm q where
  toFun g := HoloGerm.ofHoloOn (fun z' => g.repFn (joinLastZeroCLM_cm q z'))
    (g.isOpen_repDom.preimage (joinLastZeroCLM_cm q).continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp (joinLastZeroCLM_cm q).differentiable.differentiableOn
      (fun _ hz => hz))
  map_one' := by
    ext1
    change (↑(fun z' : Cn q => (1 : HoloGerm (q + 1)).repFn (joinLastZeroCLM_cm q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_cm q).eventually (repFn_const_eventuallyEq_cm' (n := q + 1) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z' : Cn q => (g₁ * g₂).repFn (joinLastZeroCLM_cm q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) =
      ↑(fun z' : Cn q => g₁.repFn (joinLastZeroCLM_cm q z')) *
        ↑(fun z' : Cn q => g₂.repFn (joinLastZeroCLM_cm q z'))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_cm q).eventually (repFn_mul_eventuallyEq_cm' g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z' : Cn q => (0 : HoloGerm (q + 1)).repFn (joinLastZeroCLM_cm q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_cm q).eventually (repFn_const_eventuallyEq_cm' (n := q + 1) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z' : Cn q => (g₁ + g₂).repFn (joinLastZeroCLM_cm q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) =
      ↑(fun z' : Cn q => g₁.repFn (joinLastZeroCLM_cm q z')) +
        ↑(fun z' : Cn q => g₂.repFn (joinLastZeroCLM_cm q z'))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_cm q).eventually (repFn_add_eventuallyEq_cm' g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z' : Cn q => (algebraMap ℂ (HoloGerm (q + 1)) c).repFn (joinLastZeroCLM_cm q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_cm q).eventually (repFn_const_eventuallyEq_cm' (n := q + 1) c)

private theorem evalLastZeroAlgHom_cm_embed (q : ℕ) (h : HoloGerm q) :
    evalLastZeroAlgHom_cm q (embedHoloGerm q h) = h := by
  ext1
  rw [← h.coe_repFn]
  change (↑(fun z' => (embedHoloGerm q h).repFn (joinLastZeroCLM_cm q z')) :
      Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑h.repFn
  rw [Filter.Germ.coe_eq]
  have hev : (embedHoloGerm q h).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => h.repFn (splitLeft q 1 z) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm q h).coe_repFn
  refine ((tendsto_joinLastZero_cm q).eventually hev).mono fun z' hz' => ?_
  dsimp only at hz'
  change (embedHoloGerm q h).repFn (joinLast z' 0) = h.repFn z'
  rw [show (embedHoloGerm q h).repFn (joinLast z' 0) = h.repFn (splitLeft q 1 (joinLast z' 0)) from hz',
    splitLeft_joinLast]

private theorem evalLastZeroAlgHom_cm_lastVar (q : ℕ) :
    evalLastZeroAlgHom_cm q (lastVarGerm q) = 0 := by
  ext1
  change (↑(fun z' => (lastVarGerm q).repFn (joinLastZeroCLM_cm q z')) :
      Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
  rw [Filter.Germ.coe_eq]
  have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
    Filter.Germ.coe_eq.mp (lastVarGerm q).coe_repFn
  refine ((tendsto_joinLastZero_cm q).eventually hev).mono fun z' hz' => ?_
  dsimp only at hz' ⊢
  rw [hz']
  simp [joinLastZeroCLM_cm]

private theorem evalLastZeroAlgHom_cm_surjective (q : ℕ) :
    Function.Surjective (evalLastZeroAlgHom_cm q).toRingHom :=
  fun h => ⟨embedHoloGerm q h, evalLastZeroAlgHom_cm_embed q h⟩

private theorem tendsto_joinLast_zero_cm (q : ℕ) :
    Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
  have h0 : joinLast (0 : Cn q) 0 = 0 := by
    apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
  have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
    have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
      funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
        simp [joinLast, Cn.e]
    rw [hlin]
    exact continuous_id.smul continuous_const
  simpa [h0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto

private theorem isRegularInLast_lastVarGerm (q : ℕ) : IsRegularInLast (lastVarGerm q) 1 := by
  have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
    Filter.Germ.coe_eq.mp (lastVarGerm q).coe_repFn
  have hw : (fun w : ℂ => (lastVarGerm q).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)] fun w => w :=
    ((tendsto_joinLast_zero_cm q).eventually hev).mono fun w h => by simpa using h
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [hw.iteratedDeriv_eq 0]
    simp
  · rw [hw.iteratedDeriv_eq 1]
    simp

private theorem ker_evalLastZeroAlgHom_cm (q : ℕ) :
    RingHom.ker (evalLastZeroAlgHom_cm q).toRingHom = Ideal.span {lastVarGerm q} := by
  apply le_antisymm
  · intro g hg
    obtain ⟨⟨p, r⟩, ⟨hr_deg, hdiv⟩, _⟩ :=
      weierstrass_division (g := g) (isRegularInLast_lastVarGerm q)
    dsimp only at hr_deg hdiv
    have hr_const : r = Polynomial.C (r.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
        have hk : (1 : ℕ) ≤ k + 1 := by omega
        have h0 := (Polynomial.degree_lt_iff_coeff_zero r 1).mp hr_deg (k + 1) hk
        simp [h0]
    have hpoly : polyToHoloGerm q r = embedHoloGerm q (r.coeff 0) := by
      change Polynomial.eval₂ (embedHoloGerm q).toRingHom (lastVarGerm q) r =
        embedHoloGerm q (r.coeff 0)
      conv_lhs => rw [hr_const, Polynomial.eval₂_C]
      rfl
    have h0 : evalLastZeroAlgHom_cm q g = 0 := hg
    rw [hdiv, hpoly, map_add, map_mul, evalLastZeroAlgHom_cm_lastVar, mul_zero, zero_add,
      evalLastZeroAlgHom_cm_embed] at h0
    rw [hdiv, hpoly, h0, map_zero, add_zero]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact evalLastZeroAlgHom_cm_lastVar q

private theorem lastVarGerm_ne_zero (q : ℕ) : lastVarGerm q ≠ 0 := by
  intro h0
  have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
    Filter.Germ.coe_eq.mp (lastVarGerm q).coe_repFn
  have hev0 : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] 0 := by
    rw [← Filter.Germ.coe_eq, (lastVarGerm q).coe_repFn, h0]; rfl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev.symm.trans hev0)
  have hnorm_e : ‖(Cn.e (Fin.last q) : Cn (q + 1))‖ = 1 := by simp [Cn.e, PiLp.norm_single]
  have hz_mem : ((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q) ∈ Metric.ball (0 : Cn (q + 1)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le, hnorm_e, mul_one]
    exact half_lt_self hr
  have hval : lastCoord q (((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q)) = 0 := hball hz_mem
  have hlast_val : lastCoord q (((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q)) = ((r / 2 : ℝ) : ℂ) := by
    simp [lastCoord, Cn.e]
  rw [hlast_val] at hval
  exact Complex.ofReal_ne_zero.mpr (half_pos hr).ne' hval

private theorem eval0_embedHoloGerm_cm {q : ℕ} (h : HoloGerm q) :
    (embedHoloGerm q h).eval0 = h.eval0 := by
  have hev : (embedHoloGerm q h).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => h.repFn (splitLeft q 1 z) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm q h).coe_repFn
  have hval := hev.self_of_nhds
  dsimp only at hval
  rw [map_zero] at hval
  rw [h.eval0_eq_repFn_zero, (embedHoloGerm q h).eval0_eq_repFn_zero, hval]

theorem zCoord1_ne_zero : zCoord1 ≠ 0 := by
  intro h0
  exact one_ne_zero (zCoord1_mul_left_cancel (by simp [h0]))

theorem isDiscreteValuationRing_holoGerm_one : IsDiscreteValuationRing (HoloGerm 1) := by
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  have : IsPrincipalIdealRing (HoloGerm 1) := isPrincipalIdealRing_holoGerm_one
  have : IsLocalRing (HoloGerm 1) := instIsLocalRingHoloGerm 1
  refine { not_a_field' := ?_ }
  intro hbot
  have hz_mem : zCoord1 ∈ IsLocalRing.maximalIdeal (HoloGerm 1) := by
    rw [maximalIdeal_holoGerm_eq_maxIdeal 1, mem_maxIdeal_iff]
    exact zCoord1_eval0
  rw [hbot, Ideal.mem_bot] at hz_mem
  exact zCoord1_ne_zero hz_mem

theorem isRegularLocalRing_holoGerm (m : ℕ) : IsRegularLocalRing (HoloGerm m) := by
  classical
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [maximalIdeal_holoGerm_eq_maxIdeal m, maxIdeal_eq_span_coordGerm m, ringKrullDim_holoGerm m]
  let s : Finset (HoloGerm m) := Finset.univ.image (coordGerm m)
  have hs : (s : Set (HoloGerm m)) = Set.range (coordGerm m) := by
    ext x; simp [s]
  rw [← hs]
  have h1 : (Ideal.span (s : Set (HoloGerm m))).spanFinrank ≤ (s : Set (HoloGerm m)).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet
  have h2 : (s : Set (HoloGerm m)).ncard ≤ m := by
    rw [Set.ncard_coe_finset]
    exact (Finset.card_image_le (f := coordGerm m) (s := Finset.univ)).trans_eq (Finset.card_fin m)
  exact_mod_cast h1.trans h2

theorem regularSeq_coordGerm (m : ℕ) :
    ∃ rs : List (HoloGerm m),
      rs.length = m ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (HoloGerm m)) ∧
      RingTheory.Sequence.IsRegular (HoloGerm m) rs := by
  induction m with
  | zero =>
    have : Nontrivial (HoloGerm 0) := (HoloGerm.eval0AlgHom 0).toRingHom.domain_nontrivial
    refine ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil), ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact top_ne_bot
  | succ q ih =>
    obtain ⟨rs, hlen, hmem, hreg⟩ := ih
    refine ⟨lastVarGerm q :: rs.map (embedHoloGerm q), by simp [hlen], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [maximalIdeal_holoGerm_eq_maxIdeal]
        exact ofLinear_mem_maxIdeal _
      · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
        rw [maximalIdeal_holoGerm_eq_maxIdeal, mem_maxIdeal_iff, eval0_embedHoloGerm_cm]
        have hr₀' := hmem r₀ hr₀
        rwa [maximalIdeal_holoGerm_eq_maxIdeal, mem_maxIdeal_iff] at hr₀'
    · rw [RingTheory.Sequence.isRegular_cons_iff]
      refine ⟨?_, ?_⟩
      · have : IsDomain (HoloGerm (q + 1)) := instIsDomainHoloGerm (q + 1)
        exact IsSMulRegular.of_right_eq_zero_of_smul fun x hx =>
          (mul_eq_zero.mp hx).resolve_left (lastVarGerm_ne_zero q)
      · let e₀ : (HoloGerm (q + 1) ⧸ Ideal.span {lastVarGerm q}) ≃+* HoloGerm q :=
          (Ideal.quotEquivOfEq (ker_evalLastZeroAlgHom_cm q).symm).trans
            (RingHom.quotientKerEquivOfSurjective (evalLastZeroAlgHom_cm_surjective q))
        have h_smul_eq : (lastVarGerm q • (⊤ : Submodule (HoloGerm (q + 1)) (HoloGerm (q + 1)))) =
            Ideal.span {lastVarGerm q} := by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
        let e₁ : QuotSMulTop (lastVarGerm q) (HoloGerm (q + 1)) ≃+*
            (HoloGerm (q + 1) ⧸ Ideal.span {lastVarGerm q}) :=
          Ideal.quotEquivOfEq h_smul_eq
        let e_add : HoloGerm q ≃+ QuotSMulTop (lastVarGerm q) (HoloGerm (q + 1)) :=
          (e₀.symm.trans e₁.symm).toAddEquiv
        have h_compat : ∀ r x, e_add (r • x) = (embedHoloGerm q r) • e_add x := by
          intro r x
          obtain ⟨y, rfl⟩ := e₀.surjective x
          have h1 : e₀.symm (e₀ y) = y := e₀.symm_apply_apply y
          have he₀_mk : ∀ a : HoloGerm q,
              e₀ (Ideal.Quotient.mk (Ideal.span {lastVarGerm q}) (embedHoloGerm q a)) = a := by
            intro a
            exact evalLastZeroAlgHom_cm_embed q a
          have h_symm_r : e₀.symm r =
              Ideal.Quotient.mk (Ideal.span {lastVarGerm q}) (embedHoloGerm q r) := by
            apply e₀.injective
            rw [e₀.apply_symm_apply, he₀_mk]
          change e₁.symm (e₀.symm (r * e₀ y)) =
            embedHoloGerm q r • e₁.symm (e₀.symm (e₀ y))
          rw [map_mul, h_symm_r, h1, map_mul]
          rfl
        exact (AddEquiv.isRegular_congr (e := e_add)
          (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ => h_compat r))).mp hreg

theorem ext_subsingleton_residue_holoGerm (m : ℕ) :
    ∀ i < m, Subsingleton
      (CategoryTheory.Abelian.Ext
        (ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ IsLocalRing.maximalIdeal (HoloGerm m)))
        (ModuleCat.of (HoloGerm m) (HoloGerm m)) i) := by
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  let I := IsLocalRing.maximalIdeal (HoloGerm m)
  let N := ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ I)
  let M := ModuleCat.of (HoloGerm m) (HoloGerm m)
  have hN_fin : Module.Finite (HoloGerm m) N := Module.Finite.quotient _ _
  have hN_supp : Module.support (HoloGerm m) N ⊆ PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hM_lt : I • (⊤ : Submodule (HoloGerm m) M) < ⊤ := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  obtain ⟨rs, hlen, hmem, hreg⟩ := regularSeq_coordGerm m
  have h_ext := ModuleCat.subsingleton_ext_of_exists_isRegular I N hN_supp M hM_lt rs hmem hreg
  intro i hi
  exact h_ext i (hi.trans_eq hlen.symm)

/-! ### 2. Depth bound on associated primes and complete-intersection unmixedness -/

private theorem ringKrullDim_quotient_add_one_le_of_lt {A : Type*} [CommRing A]
    {p q : Ideal A} [hp : p.IsPrime] [hq : q.IsPrime] (hpq : p < q) :
    ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p) := by
  let f : A ⧸ p →+* A ⧸ q := Ideal.Quotient.factor hpq.le
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hpq.le
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : Nontrivial (A ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hq.ne_top
  have : Nonempty (PrimeSpectrum (A ⧸ q)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have : Nonempty (PrimeSpectrum (A ⧸ p)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨x, hxq, hxp⟩ := SetLike.exists_of_lt hpq
  have hx_ne : Ideal.Quotient.mk p x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hxp
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  have h_le : (⨆ l : LTSeries (PrimeSpectrum (A ⧸ q)), (l.length : ℕ∞)) + 1 ≤
      ⨆ l : LTSeries (PrimeSpectrum (A ⧸ p)), (l.length : ℕ∞) := by
    rw [ENat.iSup_add]
    refine iSup_le fun l => ?_
    let l' : LTSeries (PrimeSpectrum (A ⧸ p)) :=
      l.map (PrimeSpectrum.comap f) (RingHom.strictMono_comap_of_surjective hf_surj)
    have hbot_lt : (⟨⊥, inferInstance⟩ : PrimeSpectrum (A ⧸ p)) < l'.head := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hmem_head : Ideal.Quotient.mk p x ∈ l'.head.asIdeal := by
        change f (Ideal.Quotient.mk p x) ∈ l.head.asIdeal
        have hfx : f (Ideal.Quotient.mk p x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxq
        rw [hfx]
        exact l.head.asIdeal.zero_mem
      rw [← heq] at hmem_head
      exact hx_ne hmem_head
    let l'' := l'.cons ⟨⊥, inferInstance⟩ hbot_lt
    have hlen : (l''.length : ℕ∞) = (l.length : ℕ∞) + 1 := by
      rw [show l''.length = l'.length + 1 from RelSeries.cons_length _ _ _]
      have h2 : l'.length = l.length := rfl
      rw [h2]
      norm_cast
    rw [← hlen]
    exact le_iSup (fun L : LTSeries (PrimeSpectrum (A ⧸ p)) => (L.length : ℕ∞)) l''
  exact_mod_cast h_le

private def annSubmodule {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (p : Ideal A) : Submodule A M :=
  ⨅ r ∈ p, LinearMap.ker (LinearMap.lsmul A M r)

private theorem mem_annSubmodule_iff {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] (p : Ideal A) (m : M) :
    m ∈ (annSubmodule p : Submodule A M) ↔ ∀ r ∈ p, r • m = 0 := by
  simp only [annSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.lsmul_apply]

private theorem nontrivial_annSubmodule_of_mem_associatedPrimes {A : Type*} [CommRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]
    {p : Ideal A} (hp : p ∈ associatedPrimes A M) :
    Nontrivial (annSubmodule p : Submodule A M) := by
  have hp_prime : p.IsPrime := hp.isPrime
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
  obtain ⟨_, m, hm⟩ := hp
  have hm0 : m ≠ 0 := by
    intro h0
    apply hp_prime.ne_top
    rw [hm, h0]
    ext r; simp [Submodule.mem_colon_singleton]
  have hmN : m ∈ (annSubmodule p : Submodule A M) := by
    rw [mem_annSubmodule_iff]
    intro r hr
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
    exact hr
  exact ⟨⟨⟨m, hmN⟩, 0, fun h => hm0 (congrArg Subtype.val h)⟩⟩

theorem ringKrullDim_quotient_ge_length_of_isRegular {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (rs : List A) (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A)
    (hreg : RingTheory.Sequence.IsRegular M rs) {p : Ideal A} (hp : p ∈ associatedPrimes A M) :
    ((rs.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
  induction rs generalizing M p with
  | nil =>
    have hp_prime : p.IsPrime := hp.isPrime
    have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    simpa using ringKrullDim_nonneg_of_nontrivial (R := A ⧸ p)
  | cons x rs' ih =>
    have hp_prime : p.IsPrime := hp.isPrime
    rw [RingTheory.Sequence.isRegular_cons_iff] at hreg
    have hx_mem : x ∈ IsLocalRing.maximalIdeal A := hmem x List.mem_cons_self
    have hrs'_mem : ∀ r ∈ rs', r ∈ IsLocalRing.maximalIdeal A := fun r hr =>
      hmem r (List.mem_cons_of_mem x hr)
    have hx_not_mem : x ∉ p := by
      intro hxp
      have h_zero_div : x ∈ ⋃ q ∈ associatedPrimes A M, q := Set.mem_biUnion hp hxp
      rw [biUnion_associatedPrimes_eq_zero_divisors] at h_zero_div
      obtain ⟨m, hm0, hxm⟩ := h_zero_div
      exact hm0 (hreg.1.right_eq_zero_of_smul hxm)
    let N : Submodule A M := annSubmodule p
    have : Nontrivial N := nontrivial_annSubmodule_of_mem_associatedPrimes hp
    have : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
    have : Module.Finite A N := inferInstance
    have hQN_nontriv : Nontrivial (QuotSMulTop x N) :=
      nontrivial_quotSMulTop_of_mem_maximalIdeal N hx_mem
    let ι : QuotSMulTop x N →ₗ[A] QuotSMulTop x M :=
      Submodule.mapQ (x • ⊤) (x • ⊤) N.subtype <| fun n hn => by
        rw [Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
        rw [Submodule.mem_smul_pointwise_iff_exists] at hn
        obtain ⟨m, _, rfl⟩ := hn
        exact ⟨m.1, trivial, rfl⟩
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      have hmem_M : n ∈ x • (⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp hz
      rw [Submodule.mem_smul_pointwise_iff_exists] at hmem_M
      obtain ⟨m, _, hm_eq⟩ := hmem_M
      have hmN : m ∈ N := by
        rw [mem_annSubmodule_iff] at hn ⊢
        intro r hr
        apply hreg.1.right_eq_zero_of_smul
        rw [smul_comm, hm_eq]
        exact hn r hr
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨⟨m, hmN⟩, trivial, Subtype.ext hm_eq⟩
    obtain ⟨q, hq_N⟩ := associatedPrimes.nonempty A (QuotSMulTop x N)
    have hq_M : q ∈ associatedPrimes A (QuotSMulTop x M) :=
      associatedPrimes.subset_of_injective hι_inj hq_N
    have hq_prime : q.IsPrime := hq_N.isPrime
    have hp_le_q : p ≤ q := by
      intro r hr
      apply IsAssociatedPrime.annihilator_le hq_N
      rw [Submodule.mem_annihilator]
      intro z _
      obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [← map_smul]
      have hrn : r • (⟨n, hn⟩ : N) = 0 := by
        ext
        exact (mem_annSubmodule_iff p n).mp hn r hr
      rw [hrn, map_zero]
    have hx_mem_q : x ∈ q := by
      apply IsAssociatedPrime.annihilator_le hq_N
      rw [Submodule.mem_annihilator]
      intro z _
      obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul (⟨n, hn⟩ : N) x ⊤ trivial
    have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q fun heq => hx_not_mem (heq ▸ hx_mem_q)
    have hih := ih hrs'_mem hreg.2 hq_M
    have hdim_lt := ringKrullDim_quotient_add_one_le_of_lt hp_lt_q
    calc ((List.length (x :: rs') : ℕ) : WithBot ℕ∞)
        = ((rs'.length : ℕ) : WithBot ℕ∞) + 1 := by simp
      _ ≤ ringKrullDim (A ⧸ q) + 1 := add_le_add hih le_rfl
      _ ≤ ringKrullDim (A ⧸ p) := hdim_lt

theorem minimalPrimes_dim_one_and_pure_of_complete_inter {m : ℕ} (hm : 2 ≤ m)
    {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1) :
    J ≤ maxIdeal m ∧
    ringKrullDim (HoloGerm m ⧸ J) = (1 : WithBot ℕ∞) ∧
    (∀ p ∈ J.minimalPrimes,
      p.height ≤ m - 1 ∧ ringKrullDim (HoloGerm m ⧸ p) = (1 : WithBot ℕ∞) ∧
      (idealZeroGerm p).dimWithBot = (1 : WithBot ℕ)) ∧
    (idealZeroGerm J).IsPureVarietyGerm 1 := by
  classical
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  have hZ_ne : idealZeroGerm J ≠ ⊥ := by
    intro hbot
    have h2 := hdim.2
    rw [hbot, SetGerm.dimWithBot_bot] at h2
    exact WithBot.coe_ne_bot h2.symm
  have hJ_ne : J ≠ ⊤ := mt (idealZeroGerm_eq_bot_iff J).mpr hZ_ne
  have hJ_le : J ≤ maxIdeal m := by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal m]
    exact IsLocalRing.le_maximalIdeal hJ_ne
  have hdim_J : (idealZeroGerm J).dim = 1 := by
    have hne : (idealZeroGerm J).dimWithBot ≠ ⊥ := by
      rw [hdim.2]; exact WithBot.coe_ne_bot
    have hcoe := dimWithBot_eq_coe_dim_of_ne_bot hne
    rw [hdim.2] at hcoe
    exact WithBot.coe_injective hcoe.symm
  have hkrull_J : ringKrullDim (HoloGerm m ⧸ J) = (1 : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_eq_dim_idealZeroGerm hJ_ne, hdim_J]
    rfl
  have hp_props : ∀ p ∈ J.minimalPrimes,
      p.height ≤ m - 1 ∧ ringKrullDim (HoloGerm m ⧸ p) = (1 : WithBot ℕ∞) ∧
      (idealZeroGerm p).dimWithBot = (1 : WithBot ℕ) := by
    intro p hp
    have hp_prime : p.IsPrime := hp.1.1
    have hJp : J ≤ p := hp.1.2
    have hp_ht : p.height ≤ m - 1 := by
      obtain ⟨g, rfl⟩ := hgen
      let s : Finset (HoloGerm m) := Finset.univ.image g
      have hs : (s : Set (HoloGerm m)) = Set.range g := by
        ext x; simp [s]
      have hp' : p ∈ (Ideal.span (s : Set (HoloGerm m))).minimalPrimes := by rwa [hs]
      have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp'
      have h2 : s.card ≤ m - 1 :=
        (Finset.card_image_le (f := g) (s := Finset.univ)).trans_eq (Finset.card_fin (m - 1))
      exact h1.trans (by exact_mod_cast h2)
    have hp_ne_max : p ≠ IsLocalRing.maximalIdeal (HoloGerm m) := by
      intro hmax
      have h_max_ht : ((IsLocalRing.maximalIdeal (HoloGerm m)).height : WithBot ℕ∞) =
          ringKrullDim (HoloGerm m) :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      rw [ringKrullDim_holoGerm m, ← hmax] at h_max_ht
      have h_lt : (p.height : WithBot ℕ∞) < (m : WithBot ℕ∞) := by
        have hle : (p.height : WithBot ℕ∞) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.mpr hp_ht
        refine hle.trans_lt ?_
        exact_mod_cast (by omega : m - 1 < m)
      rw [h_max_ht] at h_lt
      exact lt_irrefl _ h_lt
    have hp_not_max : ¬ p.IsMaximal := fun hmax =>
      hp_ne_max (IsLocalRing.eq_maximalIdeal hmax)
    have hnot_field : ¬ IsField (HoloGerm m ⧸ p) := fun hf =>
      hp_not_max ((Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mpr hf)
    have : IsDomain (HoloGerm m ⧸ p) := Ideal.Quotient.isDomain p
    have hdim_pos : (0 : WithBot ℕ∞) < ringKrullDim (HoloGerm m ⧸ p) := by
      refine lt_of_not_ge fun hle => hnot_field ?_
      have : Ring.KrullDimLE 0 (HoloGerm m ⧸ p) := Ring.krullDimLE_iff.mpr hle
      exact Ring.KrullDimLE.isField_of_isDomain
    have hdim_le : ringKrullDim (HoloGerm m ⧸ p) ≤ (1 : WithBot ℕ∞) := by
      rw [← hkrull_J]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJp)
    rw [ringKrullDim_quotient_of_isPrime hp_prime] at hdim_pos hdim_le
    have hZp_dim : (idealZeroGerm p).dim = 1 := by
      have h1 : 0 < (idealZeroGerm p).dim := by exact_mod_cast hdim_pos
      have h2 : (idealZeroGerm p).dim ≤ 1 := by exact_mod_cast hdim_le
      omega
    have hkrull_p : ringKrullDim (HoloGerm m ⧸ p) = (1 : WithBot ℕ∞) := by
      rw [ringKrullDim_quotient_of_isPrime hp_prime, hZp_dim]
      rfl
    have hZp_irr := isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hp_prime
    have hZp_ne : (idealZeroGerm p).dimWithBot ≠ ⊥ :=
      (Germs.SmoothLocus.isComplexManifoldAt_dense_of_isIrreducible hZp_irr).1
    have hZp_wb : (idealZeroGerm p).dimWithBot = (1 : WithBot ℕ) := by
      rw [dimWithBot_eq_coe_dim_of_ne_bot hZp_ne, hZp_dim]
      norm_cast
    exact ⟨hp_ht, hkrull_p, hZp_wb⟩
  refine ⟨hJ_le, hkrull_J, hp_props, ⟨hdim, fun W hW => ?_⟩⟩
  rw [Germs.IrredDecomp.irredComponents_idealZeroGerm_eq_image_minimalPrimes] at hW
  obtain ⟨p, hp, rfl⟩ := hW
  exact (hp_props p hp).2.2

private theorem list_take_add_one {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      congr 1
      exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem ringKrullDim_quotient_le_add_ofList {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (K : Ideal A) (hK : K ≤ IsLocalRing.maximalIdeal A) (rs : List A)
    (hrs : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A) :
    ringKrullDim (A ⧸ K) ≤ ringKrullDim (A ⧸ (K ⊔ Ideal.ofList rs)) + (rs.length : WithBot ℕ∞) := by
  induction rs generalizing K with
  | nil =>
    rw [Ideal.ofList_nil, sup_bot_eq]
    simp
  | cons r rs' ih =>
    have hr : r ∈ IsLocalRing.maximalIdeal A := hrs r List.mem_cons_self
    have hrs' : ∀ r' ∈ rs', r' ∈ IsLocalRing.maximalIdeal A := fun r' hr' =>
      hrs r' (List.mem_cons_of_mem r hr')
    have hK' : K ⊔ Ideal.span {r} ≤ IsLocalRing.maximalIdeal A :=
      sup_le hK (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr))
    have : Nontrivial (A ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hK)
    have : IsLocalRing (A ⧸ K) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (A ⧸ K) := Ideal.Quotient.isNoetherianRing K
    have hr_mk : Ideal.Quotient.mk K r ∈ IsLocalRing.maximalIdeal (A ⧸ K) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑hu.unit⁻¹ : A ⧸ K)
      have h1 : Ideal.Quotient.mk K (r * v) = Ideal.Quotient.mk K 1 := by
        rw [map_mul, map_one, hv, IsUnit.mul_val_inv]
      have hmem : r * v - 1 ∈ K := Ideal.Quotient.eq.mp h1
      have hmem_max : r * v - 1 ∈ IsLocalRing.maximalIdeal A := hK hmem
      have hrv : r * v ∈ IsLocalRing.maximalIdeal A := Ideal.mul_mem_right v _ hr
      have h1_max : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        simpa using Ideal.sub_mem _ hrv hmem_max
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
    have hstep := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hr_mk
    have hsmul_eq : (Ideal.Quotient.mk K r • (⊤ : Ideal (A ⧸ K))) =
        (Ideal.span {r}).map (Ideal.Quotient.mk K) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
        Ideal.map_span, Set.image_singleton]
    have heq : ((A ⧸ K) ⧸ (Ideal.Quotient.mk K r • (⊤ : Ideal (A ⧸ K)))) ≃+*
        (A ⧸ (K ⊔ Ideal.span {r})) :=
      (Ideal.quotEquivOfEq hsmul_eq).trans (DoubleQuot.quotQuotEquivQuotSup K (Ideal.span {r}))
    rw [ringKrullDim_eq_of_ringEquiv heq] at hstep
    have hih := ih (K ⊔ Ideal.span {r}) hK' hrs'
    have hsup_eq : (K ⊔ Ideal.span {r}) ⊔ Ideal.ofList rs' = K ⊔ Ideal.ofList (r :: rs') := by
      rw [Ideal.ofList_cons, sup_assoc]
    rw [hsup_eq] at hih
    calc ringKrullDim (A ⧸ K)
        ≤ ringKrullDim (A ⧸ (K ⊔ Ideal.span {r})) + 1 := hstep
      _ ≤ (ringKrullDim (A ⧸ (K ⊔ Ideal.ofList (r :: rs'))) + (rs'.length : WithBot ℕ∞)) + 1 :=
          add_le_add hih le_rfl
      _ = ringKrullDim (A ⧸ (K ⊔ Ideal.ofList (r :: rs'))) +
            ((List.length (r :: rs') : ℕ) : WithBot ℕ∞) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [add_assoc, add_comm (rs'.length : WithBot ℕ∞) 1]

private theorem subsingleton_ext_of_linearEquiv {R N X Y : Type} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) (i : ℕ)
    (h : Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R X) i)) :
    Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of R N) (ModuleCat.of R Y) i) := by
  let iso : ModuleCat.of R X ≅ ModuleCat.of R Y := e.toModuleIso
  refine ⟨fun α β => ?_⟩
  have h1 : α.comp (CategoryTheory.Abelian.Ext.mk₀ iso.inv) (add_zero i) =
      β.comp (CategoryTheory.Abelian.Ext.mk₀ iso.inv) (add_zero i) := Subsingleton.elim _ _
  have h2 := congrArg (fun γ => γ.comp (CategoryTheory.Abelian.Ext.mk₀ iso.hom) (add_zero i)) h1
  simpa [CategoryTheory.Abelian.Ext.comp_assoc, CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,
    iso.inv_hom_id, CategoryTheory.Abelian.Ext.comp_mk₀_id] using h2

theorem complete_inter_cm_unmixed {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1) :
    ∃ g : Fin (m - 1) → HoloGerm m,
      J = Ideal.span (Set.range g) ∧
      RingTheory.Sequence.IsRegular (HoloGerm m) (List.ofFn g) ∧
      associatedPrimes (HoloGerm m) (HoloGerm m ⧸ J) = J.minimalPrimes := by
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  obtain ⟨g, hgJ⟩ := hgen
  obtain ⟨hJ_le, hkrull_J, _⟩ := minimalPrimes_dim_one_and_pure_of_complete_inter hm ⟨g, hgJ⟩ hdim
  let m_max := IsLocalRing.maximalIdeal (HoloGerm m)
  have hJ_le_max : J ≤ m_max := by
    dsimp only [m_max]
    rwa [maximalIdeal_holoGerm_eq_maxIdeal m]
  have hg_mem_max : ∀ i : Fin (m - 1), g i ∈ m_max := fun i =>
    hJ_le_max (hgJ ▸ Ideal.subset_span ⟨i, rfl⟩)
  let kMod := ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ m_max)
  have hkMod_fin : Module.Finite (HoloGerm m) kMod := Module.Finite.quotient _ _
  have hkMod_supp : Module.support (HoloGerm m) kMod = PrimeSpectrum.zeroLocus m_max := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  let I_k : ℕ → Ideal (HoloGerm m) := fun k => Ideal.ofList ((List.ofFn g).take k)
  have hI_k_le_J : ∀ k, I_k k ≤ J := fun k => by
    rw [hgJ, Ideal.span_le]
    intro r hr
    have hmem : r ∈ List.ofFn g := List.mem_of_mem_take hr
    rw [List.mem_ofFn] at hmem
    obtain ⟨i, rfl⟩ := hmem
    exact Ideal.subset_span ⟨i, rfl⟩
  have hI_top : I_k (m - 1) = J := by
    apply le_antisymm (hI_k_le_J (m - 1))
    rw [hgJ, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp [I_k]
    have hlen : (List.ofFn g).length = m - 1 := List.length_ofFn
    rw [List.take_of_length_le hlen.le]
    exact Ideal.subset_span (by simp [List.mem_ofFn])
  have h_ind : ∀ k ≤ m - 1,
      RingTheory.Sequence.IsRegular (HoloGerm m) ((List.ofFn g).take k) ∧
      ∀ i < m - k, Subsingleton
        (CategoryTheory.Abelian.Ext kMod (ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ I_k k)) i) := by
    intro k hk_le
    induction k with
    | zero =>
      have hI0 : I_k 0 = ⊥ := by dsimp [I_k]; simp
      have : Nontrivial (HoloGerm m) := (HoloGerm.eval0AlgHom m).toRingHom.domain_nontrivial
      refine ⟨?_, ?_⟩
      · rw [List.take_zero, RingTheory.Sequence.isRegular_iff]
        refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
        rw [Ideal.ofList_nil, Submodule.bot_smul]
        exact top_ne_bot
      · intro i hi
        have heq0 : HoloGerm m ≃ₗ[HoloGerm m] (HoloGerm m ⧸ I_k 0) :=
          (Submodule.quotEquivOfEqBot (I_k 0 : Submodule (HoloGerm m) (HoloGerm m)) hI0).symm
        exact subsingleton_ext_of_linearEquiv heq0 i (ext_subsingleton_residue_holoGerm m i (by simpa using hi))
    | succ k ih =>
      have hk_lt : k < m - 1 := by omega
      obtain ⟨hreg_k, hext_k⟩ := ih (Nat.le_of_lt hk_lt)
      let x : HoloGerm m := g ⟨k, hk_lt⟩
      have htake_eq : (List.ofFn g).take (k + 1) = (List.ofFn g).take k ++ [x] := by
        rw [list_take_add_one (List.ofFn g) k (by simp [hk_lt])]
        simp [x]
      have hI_succ : I_k (k + 1) = I_k k ⊔ Ideal.span {x} := by
        dsimp [I_k]
        rw [htake_eq, Ideal.ofList_append, Ideal.ofList_singleton]
      let M_k := HoloGerm m ⧸ I_k k
      have hx_reg : IsSMulRegular M_k x := by
        have hM_fin : Module.Finite (HoloGerm m) M_k := Module.Finite.quotient _ _
        have hM_lt : m_max • (⊤ : Submodule (HoloGerm m) M_k) < ⊤ := by
          refine lt_of_le_of_ne le_top ?_
          intro htop
          have h1 : (1 : M_k) ∈ m_max • (⊤ : Submodule (HoloGerm m) M_k) := by rw [htop]; trivial
          have hcomap : (1 : HoloGerm m) ∈ (m_max • (⊤ : Submodule (HoloGerm m) M_k)).comap
              (I_k k : Submodule (HoloGerm m) (HoloGerm m)).mkQ := h1
          rw [Submodule.comap_smul_top_of_surjective _ _ (Submodule.mkQ_surjective _),
            Submodule.ker_mkQ] at hcomap
          have hle_max : m_max • (⊤ : Submodule (HoloGerm m) (HoloGerm m)) ⊔ I_k k ≤ m_max := by
            refine sup_le ?_ ((hI_k_le_J k).trans hJ_le_max)
            rw [Ideal.smul_eq_mul, Ideal.mul_top]
          exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
            (Ideal.eq_top_of_isUnit_mem _ (hle_max hcomap) isUnit_one)
        obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ :=
          ModuleCat.exists_isRegular_of_exists_subsingleton_ext m_max (m - k)
            (ModuleCat.of (HoloGerm m) M_k) hM_lt kMod hkMod_supp hext_k
        refine IsSMulRegular.of_right_eq_zero_of_smul fun y hy => ?_
        by_contra hy0
        have hx_div : x ∈ ⋃ p ∈ associatedPrimes (HoloGerm m) M_k, p := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨y, hy0, hy⟩
        rw [Set.mem_iUnion₂] at hx_div
        obtain ⟨p, hp_ass, hxp⟩ := hx_div
        have hp_prime : p.IsPrime := hp_ass.isPrime
        have hdim_ge : ((m - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (HoloGerm m ⧸ p) := by
          rw [← hrs_len]
          exact ringKrullDim_quotient_ge_length_of_isRegular rs hrs_mem hrs_reg hp_ass
        have hIk_le_p : I_k k ≤ p := by
          calc I_k k = Module.annihilator (HoloGerm m) M_k := (Ideal.annihilator_quotient).symm
            _ = (⊤ : Submodule (HoloGerm m) M_k).annihilator := Submodule.annihilator_top.symm
            _ ≤ p := IsAssociatedPrime.annihilator_le hp_ass
        let rem : List (HoloGerm m) :=
          List.ofFn fun j : Fin (m - 1 - (k + 1)) => g ⟨k + 1 + j.1, by omega⟩
        have hrem_mem : ∀ r ∈ rem, r ∈ m_max := by
          intro r hr
          rw [List.mem_ofFn] at hr
          obtain ⟨j, rfl⟩ := hr
          exact hg_mem_max _
        have hJ_le_prem : J ≤ p ⊔ Ideal.ofList rem := by
          rw [hgJ, Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          have hi_lt : i.1 < m - 1 := i.isLt
          by_cases hik : i.1 < k
          · refine Ideal.mem_sup_left (hIk_le_p ?_)
            dsimp [I_k]
            apply Ideal.subset_span
            change g i ∈ (List.ofFn g).take k
            rw [List.mem_take_iff_getElem]
            refine ⟨i.1, by simp [hik, hi_lt], by simp⟩
          · by_cases hieq : i.1 = k
            · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hieq
              rw [hi_eq]
              exact Ideal.mem_sup_left hxp
            · have hgt : k + 1 ≤ i.1 := by omega
              refine Ideal.mem_sup_right ?_
              apply Ideal.subset_span
              change g i ∈ rem
              rw [List.mem_ofFn]
              refine ⟨⟨i.1 - (k + 1), by omega⟩, ?_⟩
              congr 1; ext; dsimp only; omega
        have hp_le_max : p ≤ m_max := IsLocalRing.le_maximalIdeal hp_prime.ne_top
        have hdim_le1 := ringKrullDim_quotient_le_add_ofList p hp_le_max rem hrem_mem
        have hdim_le2 : ringKrullDim (HoloGerm m ⧸ (p ⊔ Ideal.ofList rem)) ≤
            ringKrullDim (HoloGerm m ⧸ J) :=
          ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJ_le_prem)
        have hrem_len : rem.length = m - 1 - (k + 1) := List.length_ofFn
        have hdim_le : ringKrullDim (HoloGerm m ⧸ p) ≤ ((m - k - 1 : ℕ) : WithBot ℕ∞) := by
          calc ringKrullDim (HoloGerm m ⧸ p)
              ≤ ringKrullDim (HoloGerm m ⧸ (p ⊔ Ideal.ofList rem)) + (rem.length : WithBot ℕ∞) := hdim_le1
            _ ≤ ringKrullDim (HoloGerm m ⧸ J) + (rem.length : WithBot ℕ∞) :=
                add_le_add hdim_le2 le_rfl
            _ = (1 : WithBot ℕ∞) + ((m - 1 - (k + 1) : ℕ) : WithBot ℕ∞) := by
                rw [hkrull_J, hrem_len]
            _ = ((m - k - 1 : ℕ) : WithBot ℕ∞) := by
                norm_cast; omega
        have hcontra := hdim_ge.trans hdim_le
        have hnat : m - k ≤ m - k - 1 := by exact_mod_cast hcontra
        omega
      have hreg_succ : RingTheory.Sequence.IsRegular (HoloGerm m) ((List.ofFn g).take (k + 1)) := by
        refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (HoloGerm m)
          (fun r hr => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
            exact hg_mem_max i) ?_
        rw [RingTheory.Sequence.isWeaklyRegular_iff]
        intro j hj
        rw [htake_eq, List.length_append, List.length_singleton] at hj
        by_cases hjk : j < ((List.ofFn g).take k).length
        · have htake_j : ((List.ofFn g).take (k + 1)).take j = ((List.ofFn g).take k).take j := by
            rw [htake_eq, List.take_append_of_le_length hjk.le]
          have hget_j : ((List.ofFn g).take (k + 1))[j] = ((List.ofFn g).take k)[j] := by
            simp [htake_eq, List.getElem_append_left hjk]
          rw [htake_j, hget_j]
          exact hreg_k.1.regular_mod_prev j hjk
        · have hlen_k : ((List.ofFn g).take k).length = k := List.length_take_of_le (by simp; omega)
          have hjk_eq : j = k := by omega
          have htake_j : ((List.ofFn g).take (k + 1)).take j = (List.ofFn g).take k := by
            rw [hjk_eq, htake_eq, List.take_append_of_le_length hlen_k.symm.le,
              List.take_of_length_le hlen_k.le]
          have hget_j : ((List.ofFn g).take (k + 1))[j] = x := by
            simp only [htake_eq]
            rw [List.getElem_append_right (by rw [hlen_k, hjk_eq])]
            simp only [hlen_k, hjk_eq, Nat.sub_self, List.getElem_singleton]
          rw [htake_j, hget_j]
          have heq_sub : (I_k k • (⊤ : Submodule (HoloGerm m) (HoloGerm m))) =
              (I_k k : Submodule (HoloGerm m) (HoloGerm m)) := by
            rw [Ideal.smul_eq_mul, Ideal.mul_top]
          exact ((Submodule.quotEquivOfEq _ _ heq_sub).isSMulRegular_congr x).mpr hx_reg
      have hext_succ : ∀ i < m - (k + 1), Subsingleton
          (CategoryTheory.Abelian.Ext kMod
            (ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ I_k (k + 1))) i) := by
        intro i hi
        have hS := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of (HoloGerm m) M_k) hx_reg
        have hzero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k i (by omega))
        have hzero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k (i + 1) (by omega))
        have hsub_quot : Subsingleton
            (CategoryTheory.Abelian.Ext kMod (ModuleCat.of (HoloGerm m) (QuotSMulTop x M_k)) i) :=
          AddCommGrpCat.subsingleton_of_isZero <|
            CategoryTheory.ShortComplex.Exact.isZero_of_both_isZero
              ((CategoryTheory.Abelian.Ext.covariant_sequence_exact₃' kMod hS) i (i + 1) rfl)
              hzero1 hzero2
        have hsmul_map : (x • (⊤ : Submodule (HoloGerm m) M_k)) =
            Submodule.map (I_k k : Submodule (HoloGerm m) (HoloGerm m)).mkQ (Ideal.span {x}) := by
          ext y
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
          rw [Submodule.mem_smul_pointwise_iff_exists]
          simp only [Submodule.mem_map, Submodule.mkQ_apply, Ideal.mem_span_singleton]
          constructor
          · rintro ⟨z, _, hz⟩
            obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ z
            rw [← map_smul] at hz
            exact ⟨x * b, ⟨b, rfl⟩, hz⟩
          · rintro ⟨c, ⟨b, hc⟩, hc_eq⟩
            refine ⟨(I_k k : Submodule (HoloGerm m) (HoloGerm m)).mkQ b, trivial, ?_⟩
            rw [← map_smul, ← hc_eq, Submodule.mkQ_apply]
            congr 1
            change x * b = c
            rw [hc]
        let e_succ : QuotSMulTop x M_k ≃ₗ[HoloGerm m] (HoloGerm m ⧸ I_k (k + 1)) :=
          (Submodule.quotEquivOfEq _ _ hsmul_map).trans
            ((Submodule.quotientQuotientEquivQuotientSup (I_k k : Submodule (HoloGerm m) (HoloGerm m))
              (Ideal.span {x})).trans
              (Submodule.quotEquivOfEq _ _ (congrArg (fun K : Ideal (HoloGerm m) =>
                (K : Submodule (HoloGerm m) (HoloGerm m))) hI_succ.symm)))
        exact subsingleton_ext_of_linearEquiv e_succ i hsub_quot
      exact ⟨hreg_succ, hext_succ⟩
  obtain ⟨hreg_top, hext_top⟩ := h_ind (m - 1) le_rfl
  have htake_top : (List.ofFn g).take (m - 1) = List.ofFn g :=
    List.take_of_length_le (List.length_ofFn.le)
  rw [htake_top] at hreg_top
  rw [hI_top] at hext_top
  have hM_fin : Module.Finite (HoloGerm m) (HoloGerm m ⧸ J) := Module.Finite.quotient _ _
  have hM_lt : m_max • (⊤ : Submodule (HoloGerm m) (HoloGerm m ⧸ J)) < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    have h1 : (1 : HoloGerm m ⧸ J) ∈ m_max • (⊤ : Submodule (HoloGerm m) (HoloGerm m ⧸ J)) := by
      rw [htop]; trivial
    have hcomap : (1 : HoloGerm m) ∈ (m_max • (⊤ : Submodule (HoloGerm m) (HoloGerm m ⧸ J))).comap
        (J : Submodule (HoloGerm m) (HoloGerm m)).mkQ := h1
    rw [Submodule.comap_smul_top_of_surjective _ _ (Submodule.mkQ_surjective _),
      Submodule.ker_mkQ] at hcomap
    have hle_max : m_max • (⊤ : Submodule (HoloGerm m) (HoloGerm m)) ⊔ J ≤ m_max := by
      refine sup_le ?_ hJ_le_max
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hle_max hcomap) isUnit_one)
  have hext_one : ∀ i < 1, Subsingleton
      (CategoryTheory.Abelian.Ext kMod (ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ J)) i) :=
    fun i hi => hext_top i (by omega)
  obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ :=
    ModuleCat.exists_isRegular_of_exists_subsingleton_ext m_max 1
      (ModuleCat.of (HoloGerm m) (HoloGerm m ⧸ J)) hM_lt kMod hkMod_supp hext_one
  refine ⟨g, hgJ, hreg_top, ?_⟩
  apply le_antisymm
  · intro p hp
    have hp_prime : p.IsPrime := hp.isPrime
    have hJp : J ≤ p := by
      calc J = Module.annihilator (HoloGerm m) (HoloGerm m ⧸ J) := (Ideal.annihilator_quotient).symm
        _ = (⊤ : Submodule (HoloGerm m) (HoloGerm m ⧸ J)).annihilator := Submodule.annihilator_top.symm
        _ ≤ p := IsAssociatedPrime.annihilator_le hp
    obtain ⟨q, hq_min, hqp⟩ := Ideal.exists_minimalPrimes_le hJp
    by_cases hqp_eq : q = p
    · rwa [← hqp_eq]
    · exfalso
      have hq_prime : q.IsPrime := hq_min.1.1
      have hq_lt_p : q < p := lt_of_le_of_ne hqp hqp_eq
      have hdim_p : (1 : WithBot ℕ∞) ≤ ringKrullDim (HoloGerm m ⧸ p) := by
        have h1 := ringKrullDim_quotient_ge_length_of_isRegular rs hrs_mem hrs_reg hp
        simpa [hrs_len] using h1
      have hdim_q_ge := ringKrullDim_quotient_add_one_le_of_lt hq_lt_p
      have hdim_q_le : ringKrullDim (HoloGerm m ⧸ q) ≤ ringKrullDim (HoloGerm m ⧸ J) :=
        ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hq_min.1.2)
      rw [hkrull_J] at hdim_q_le
      have hcontra : (2 : WithBot ℕ∞) ≤ 1 := by
        calc (2 : WithBot ℕ∞) = 1 + 1 := by norm_num
          _ ≤ ringKrullDim (HoloGerm m ⧸ p) + 1 := add_le_add hdim_p le_rfl
          _ ≤ ringKrullDim (HoloGerm m ⧸ q) := hdim_q_ge
          _ ≤ 1 := hdim_q_le
      norm_num at hcontra
  · have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      (HoloGerm m) (HoloGerm m ⧸ J)
    rwa [Ideal.annihilator_quotient] at hsub

theorem isSMulRegular_quotient_of_isolated_zero {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hiso : idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    f ∈ maxIdeal m ∧
    (∀ p ∈ J.minimalPrimes, f ∉ p) ∧
    IsSMulRegular (HoloGerm m ⧸ J) f ∧
    Ideal.Quotient.mk J f ∈ nonZeroDivisors (HoloGerm m ⧸ J) := by
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  obtain ⟨_, _, hp_props, _⟩ :=
    minimalPrimes_dim_one_and_pure_of_complete_inter hm hgen hdim
  obtain ⟨_, _, _, hass_eq⟩ := complete_inter_cm_unmixed hm hgen hdim
  have hf_max : f ∈ maxIdeal m := mem_maxIdeal_of_singleton_le_inter_zeroGerm hiso.symm.le
  have hf_not_min : ∀ p ∈ J.minimalPrimes, f ∉ p := by
    intro p hp hfp
    have hp_prime : p.IsPrime := hp.1.1
    have hJp : J ≤ p := hp.1.2
    have hsup : J ⊔ Ideal.span {f} ≤ p :=
      sup_le hJp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp))
    have hZ_le : idealZeroGerm p ≤ SetGerm.ofSet {(0 : Cn m)} := by
      calc idealZeroGerm p ≤ idealZeroGerm (J ⊔ Ideal.span {f}) := idealZeroGerm_anti hsup
        _ = idealZeroGerm J ⊓ f.zeroGerm := by
            rw [idealZeroGerm_sup (Ideal.fg_of_isNoetherianRing J) (Ideal.fg_of_isNoetherianRing _),
              idealZeroGerm_span_singleton]
        _ = SetGerm.ofSet {(0 : Cn m)} := hiso
    have hZ_ne : idealZeroGerm p ≠ ⊥ := mt (idealZeroGerm_eq_bot_iff p).mp hp_prime.ne_top
    have h0_le : SetGerm.ofSet {(0 : Cn m)} ≤ idealZeroGerm p :=
      mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p) hZ_ne
    have hZ_eq : idealZeroGerm p = SetGerm.ofSet {(0 : Cn m)} := le_antisymm hZ_le h0_le
    have hvan_zero : vanishingIdeal (SetGerm.ofSet {(0 : Cn m)}) = maxIdeal m := by
      ext g
      rw [mem_vanishingIdeal_iff, ← g.memBase_zeroGerm_iff]
      constructor
      · intro hg; exact SetGerm.le_memBase hg (by simp)
      · intro hm
        rw [g.memBase_zeroGerm_iff, mem_maxIdeal_iff, g.eval0_eq_repFn_zero] at hm
        rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
        exact Filter.Eventually.of_forall fun z hz => by rw [hz]; exact hm
    have hp_max : p = maxIdeal m := by
      rw [← vanishingIdeal_idealZeroGerm_of_isPrime hp_prime, hZ_eq, hvan_zero]
    have hkrull0 : ringKrullDim (HoloGerm m ⧸ p) = 0 := by
      rw [hp_max, ← maximalIdeal_holoGerm_eq_maxIdeal m]
      exact ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          (IsLocalRing.maximalIdeal.isMaximal _))
    have hkrull1 : ringKrullDim (HoloGerm m ⧸ p) = 1 := (hp_props p hp).2.1
    rw [hkrull1] at hkrull0
    simp at hkrull0
  have hf_reg : IsSMulRegular (HoloGerm m ⧸ J) f := by
    refine IsSMulRegular.of_right_eq_zero_of_smul fun x hx => ?_
    by_contra hx0
    have hf_div : f ∈ ⋃ p ∈ associatedPrimes (HoloGerm m) (HoloGerm m ⧸ J), p := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨x, hx0, hx⟩
    rw [hass_eq, Set.mem_iUnion₂] at hf_div
    obtain ⟨p, hp, hfp⟩ := hf_div
    exact hf_not_min p hp hfp
  have hf_nzd : Ideal.Quotient.mk J f ∈ nonZeroDivisors (HoloGerm m ⧸ J) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => hf_reg.right_eq_zero_of_smul hx, fun x hx => hf_reg.right_eq_zero_of_smul ?_⟩
    change Ideal.Quotient.mk J f * x = 0
    rw [mul_comm]
    exact hx
  exact ⟨hf_max, hf_not_min, hf_reg, hf_nzd⟩

/-! ### 3. Holomorphic pullback `HoloGerm 1 →ₐ[ℂ] HoloGerm m` and finite freeness over `O_1` -/

private noncomputable def toCn1CLM : ℂ →L[ℂ] Cn 1 :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1) : Cn 1)

private theorem repFn_const_eventuallyEq_cm {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq, (algebraMap ℂ (HoloGerm n) c).coe_repFn]
  rfl

private theorem repFn_add_eventuallyEq_cm {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_mul_eventuallyEq_cm {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem tendsto_toCn1_repFn {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    Filter.Tendsto (fun z : Cn m => toCn1CLM (f.repFn z)) (𝓝 (0 : Cn m)) (𝓝 (0 : Cn 1)) := by
  have hf0 : f.repFn 0 = 0 := by
    rw [← f.eval0_eq_repFn_zero]
    exact hf
  have hf_cont : ContinuousAt f.repFn (0 : Cn m) :=
    f.differentiableOn_repFn.continuousOn.continuousAt (f.isOpen_repDom.mem_nhds f.zero_mem_repDom)
  have hcomp : ContinuousAt (fun z : Cn m => toCn1CLM (f.repFn z)) (0 : Cn m) :=
    toCn1CLM.continuous.continuousAt.comp hf_cont
  simpa [hf0] using hcomp.tendsto

/-- Holomorphic substitution `g ↦ g ∘ f : HoloGerm 1 →ₐ[ℂ] HoloGerm m` for `f ∈ maxIdeal m`
(`0 sorry` / `Std3`). -/
noncomputable def evalHolo1AlgHom {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    HoloGerm 1 →ₐ[ℂ] HoloGerm m where
  toFun g := HoloGerm.ofHoloOn (fun z => g.repFn (toCn1CLM (f.repFn z)))
    (ContinuousOn.isOpen_inter_preimage
      (toCn1CLM.continuous.continuousOn.comp f.differentiableOn_repFn.continuousOn
        (Set.mapsTo_univ _ _))
      f.isOpen_repDom g.isOpen_repDom)
    ⟨f.zero_mem_repDom, by
      show toCn1CLM (f.repFn 0) ∈ g.repDom
      have hf0 : f.repFn 0 = 0 := by rw [← f.eval0_eq_repFn_zero]; exact hf
      rw [hf0, map_zero]
      exact g.zero_mem_repDom⟩
    (g.differentiableOn_repFn.comp
      (toCn1CLM.differentiable.comp_differentiableOn
        (f.differentiableOn_repFn.mono Set.inter_subset_left))
      fun _ hz => hz.2)
  map_one' := by
    ext1
    change (↑(fun z : Cn m => (1 : HoloGerm 1).repFn (toCn1CLM (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_toCn1_repFn f hf).eventually (repFn_const_eventuallyEq_cm (n := 1) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn m => (g₁ * g₂).repFn (toCn1CLM (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      ↑(fun z : Cn m => g₁.repFn (toCn1CLM (f.repFn z))) *
        ↑(fun z : Cn m => g₂.repFn (toCn1CLM (f.repFn z)))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_toCn1_repFn f hf).eventually (repFn_mul_eventuallyEq_cm g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn m => (0 : HoloGerm 1).repFn (toCn1CLM (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_toCn1_repFn f hf).eventually (repFn_const_eventuallyEq_cm (n := 1) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn m => (g₁ + g₂).repFn (toCn1CLM (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      ↑(fun z : Cn m => g₁.repFn (toCn1CLM (f.repFn z))) +
        ↑(fun z : Cn m => g₂.repFn (toCn1CLM (f.repFn z)))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_toCn1_repFn f hf).eventually (repFn_add_eventuallyEq_cm g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn m => (algebraMap ℂ (HoloGerm 1) c).repFn (toCn1CLM (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_toCn1_repFn f hf).eventually (repFn_const_eventuallyEq_cm (n := 1) c)

theorem evalHolo1AlgHom_zCoord1 {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    evalHolo1AlgHom f hf zCoord1 = f := by
  ext1
  rw [← f.coe_repFn]
  change (↑(fun z : Cn m => zCoord1.repFn (toCn1CLM (f.repFn z))) :
      Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑f.repFn
  rw [Filter.Germ.coe_eq]
  have hz_ev := (tendsto_toCn1_repFn f hf).eventually zCoord1_repFn_eventuallyEq
  refine hz_ev.mono fun z hz => ?_
  change zCoord1.repFn (toCn1CLM (f.repFn z)) = f.repFn z
  change zCoord1.repFn (toCn1CLM (f.repFn z)) = (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1))
    (toCn1CLM (f.repFn z)) at hz
  rw [hz]
  simp [toCn1CLM, Cn.e]

private noncomputable def joinLastCLM_full_cm (m : ℕ) : Cn m × ℂ →L[ℂ] Cn (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => joinLast p.1 p.2
      map_add' := fun p q => by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      map_smul' := fun c p => by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast] }

private theorem tendsto_joinLastGraph {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    Filter.Tendsto (fun z : Cn m => joinLast z (f.repFn z)) (𝓝 (0 : Cn m)) (𝓝 (0 : Cn (m + 1))) := by
  have hf0 : f.repFn 0 = 0 := by rw [← f.eval0_eq_repFn_zero]; exact hf
  have h0 : joinLast (0 : Cn m) (f.repFn 0) = 0 := by
    rw [hf0]
    apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
  have hf_cont : ContinuousAt f.repFn (0 : Cn m) :=
    f.differentiableOn_repFn.continuousOn.continuousAt (f.isOpen_repDom.mem_nhds f.zero_mem_repDom)
  have hcomp : ContinuousAt (fun z : Cn m => joinLastCLM_full_cm m (z, f.repFn z)) (0 : Cn m) :=
    (joinLastCLM_full_cm m).continuous.continuousAt.comp (continuousAt_id.prodMk hf_cont)
  simpa [joinLastCLM_full_cm, h0] using hcomp.tendsto

private noncomputable def graphSubAlgHom {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    HoloGerm (m + 1) →ₐ[ℂ] HoloGerm m where
  toFun g := HoloGerm.ofHoloOn (fun z => g.repFn (joinLast z (f.repFn z)))
    (ContinuousOn.isOpen_inter_preimage
      ((joinLastCLM_full_cm m).continuous.continuousOn.comp
        (continuousOn_id.prodMk f.differentiableOn_repFn.continuousOn) (Set.mapsTo_univ _ _))
      f.isOpen_repDom g.isOpen_repDom)
    ⟨f.zero_mem_repDom, by
      show joinLast (0 : Cn m) (f.repFn 0) ∈ g.repDom
      have hf0 : f.repFn 0 = 0 := by rw [← f.eval0_eq_repFn_zero]; exact hf
      have hj0 : joinLast (0 : Cn m) (0 : ℂ) = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      rw [hf0, hj0]
      exact g.zero_mem_repDom⟩
    (g.differentiableOn_repFn.comp
      ((joinLastCLM_full_cm m).differentiable.comp_differentiableOn
        (differentiableOn_id.prodMk (f.differentiableOn_repFn.mono Set.inter_subset_left)))
      fun _ hz => hz.2)
  map_one' := by
    ext1
    change (↑(fun z : Cn m => (1 : HoloGerm (m + 1)).repFn (joinLast z (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastGraph f hf).eventually (repFn_const_eventuallyEq_cm' (n := m + 1) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn m => (g₁ * g₂).repFn (joinLast z (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      ↑(fun z : Cn m => g₁.repFn (joinLast z (f.repFn z))) *
        ↑(fun z : Cn m => g₂.repFn (joinLast z (f.repFn z)))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_joinLastGraph f hf).eventually (repFn_mul_eventuallyEq_cm' g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn m => (0 : HoloGerm (m + 1)).repFn (joinLast z (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastGraph f hf).eventually (repFn_const_eventuallyEq_cm' (n := m + 1) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn m => (g₁ + g₂).repFn (joinLast z (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
      ↑(fun z : Cn m => g₁.repFn (joinLast z (f.repFn z))) +
        ↑(fun z : Cn m => g₂.repFn (joinLast z (f.repFn z)))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_joinLastGraph f hf).eventually (repFn_add_eventuallyEq_cm' g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn m => (algebraMap ℂ (HoloGerm (m + 1)) c).repFn (joinLast z (f.repFn z))) :
        Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(fun _ : Cn m => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastGraph f hf).eventually (repFn_const_eventuallyEq_cm' (n := m + 1) c)

private theorem graphSubAlgHom_embed {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) (h : HoloGerm m) :
    graphSubAlgHom f hf (embedHoloGerm m h) = h := by
  ext1
  rw [← h.coe_repFn]
  change (↑(fun z : Cn m => (embedHoloGerm m h).repFn (joinLast z (f.repFn z))) :
      Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑h.repFn
  rw [Filter.Germ.coe_eq]
  have hev : (embedHoloGerm m h).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun w => h.repFn (splitLeft m 1 w) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm m h).coe_repFn
  refine ((tendsto_joinLastGraph f hf).eventually hev).mono fun z hz => ?_
  change (embedHoloGerm m h).repFn (joinLast z (f.repFn z)) = h.repFn z
  change (embedHoloGerm m h).repFn (joinLast z (f.repFn z)) =
    h.repFn (splitLeft m 1 (joinLast z (f.repFn z))) at hz
  rw [hz, splitLeft_joinLast]

private theorem graphSubAlgHom_lastVar {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    graphSubAlgHom f hf (lastVarGerm m) = f := by
  ext1
  rw [← f.coe_repFn]
  change (↑(fun z : Cn m => (lastVarGerm m).repFn (joinLast z (f.repFn z))) :
      Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑f.repFn
  rw [Filter.Germ.coe_eq]
  have hev : (lastVarGerm m).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun w => lastCoord m w :=
    Filter.Germ.coe_eq.mp (lastVarGerm m).coe_repFn
  refine ((tendsto_joinLastGraph f hf).eventually hev).mono fun z hz => ?_
  change (lastVarGerm m).repFn (joinLast z (f.repFn z)) = f.repFn z
  change (lastVarGerm m).repFn (joinLast z (f.repFn z)) =
    lastCoord m (joinLast z (f.repFn z)) at hz
  rw [hz, lastCoord_joinLast]

private theorem isRegularInLast_sub_embed {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m) :
    IsRegularInLast (lastVarGerm m - embedHoloGerm m f) 1 := by
  have hsub := repFn_sub_eventuallyEq_cm' (lastVarGerm m) (embedHoloGerm m f)
  have hlv : (lastVarGerm m).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun w => lastCoord m w :=
    Filter.Germ.coe_eq.mp (lastVarGerm m).coe_repFn
  have hemb : (embedHoloGerm m f).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun w => f.repFn (splitLeft m 1 w) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm m f).coe_repFn
  have hf0 : f.repFn 0 = 0 := by rw [← f.eval0_eq_repFn_zero]; exact hf
  have hw : (fun w : ℂ => (lastVarGerm m - embedHoloGerm m f).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w => w := by
    filter_upwards [(tendsto_joinLast_zero_cm m).eventually hsub,
      (tendsto_joinLast_zero_cm m).eventually hlv,
      (tendsto_joinLast_zero_cm m).eventually hemb] with w hs hl he
    rw [hs, hl, he, lastCoord_joinLast, splitLeft_joinLast, hf0, sub_zero]
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [hw.iteratedDeriv_eq 0]
    simp
  · rw [hw.iteratedDeriv_eq 1]
    simp

private noncomputable def swap0LastCLE (m : ℕ) : Cn (m + 1) ≃L[ℂ] Cn (m + 1) :=
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap (0 : Fin (m + 1)) (Fin.last m)
  let toLin : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun z => Cn.mk fun i => z (τ i)
      map_add' := fun x y => by apply Cn.ext; intro i; simp
      map_smul' := fun c x => by apply Cn.ext; intro i; simp }
  (LinearEquiv.ofLinearMap toLin toLin
    (LinearMap.ext fun z => by apply Cn.ext; intro i; simp [toLin, τ])
    (LinearMap.ext fun z => by apply Cn.ext; intro i; simp [toLin, τ])).toContinuousLinearEquiv

private theorem swap0LastCLE_apply (m : ℕ) (z : Cn (m + 1)) (i : Fin (m + 1)) :
    swap0LastCLE m z i = z (Equiv.swap (0 : Fin (m + 1)) (Fin.last m) i) := rfl

private theorem swap0LastCLE_symm_eq (m : ℕ) (z : Cn (m + 1)) :
    (swap0LastCLE m).symm z = swap0LastCLE m z := rfl

private theorem graphSub_swap_embedUp {m : ℕ} (f : HoloGerm m) (hf : f ∈ maxIdeal m)
    (g : HoloGerm 1) :
    graphSubAlgHom f hf (comapCLEHoloGerm (swap0LastCLE m) (embedHoloGermUp (by omega : 1 ≤ m + 1) g)) =
      evalHolo1AlgHom f hf g := by
  ext1
  have hev1 : (embedHoloGermUp (by omega : 1 ≤ m + 1) g).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
      fun w => g.repFn (projFirst 1 w) :=
    Filter.Germ.coe_eq.mp (embedHoloGermUp (by omega : 1 ≤ m + 1) g).coe_repFn
  have hev2 : (comapCLEHoloGerm (swap0LastCLE m) (embedHoloGermUp (by omega : 1 ≤ m + 1) g)).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
      fun w => (embedHoloGermUp (by omega : 1 ≤ m + 1) g).repFn (swap0LastCLE m w) :=
    Filter.Germ.coe_eq.mp (comapCLEHoloGerm (swap0LastCLE m) (embedHoloGermUp (by omega : 1 ≤ m + 1) g)).coe_repFn
  have ht_swap : Filter.Tendsto (swap0LastCLE m) (𝓝 (0 : Cn (m + 1))) (𝓝 (0 : Cn (m + 1))) := by
    simpa using (swap0LastCLE m).continuous.continuousAt (x := (0 : Cn (m + 1))) |>.tendsto
  have ht_full : Filter.Tendsto (fun z : Cn m => swap0LastCLE m (joinLast z (f.repFn z)))
      (𝓝 (0 : Cn m)) (𝓝 (0 : Cn (m + 1))) :=
    ht_swap.comp (tendsto_joinLastGraph f hf)
  change (↑(fun z : Cn m =>
        (comapCLEHoloGerm (swap0LastCLE m) (embedHoloGermUp (by omega : 1 ≤ m + 1) g)).repFn
          (joinLast z (f.repFn z))) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) =
    ↑(fun z : Cn m => g.repFn (toCn1CLM (f.repFn z)))
  rw [Filter.Germ.coe_eq]
  filter_upwards [(tendsto_joinLastGraph f hf).eventually hev2, ht_full.eventually hev1] with
    z h2 h1
  have hproj_eq : projFirst 1 (swap0LastCLE m (joinLast z (f.repFn z))) = toCn1CLM (f.repFn z) := by
    apply Cn.ext
    intro i
    fin_cases i
    change (swap0LastCLE m (joinLast z (f.repFn z))) 0 = (toCn1CLM (f.repFn z)) 0
    rw [swap0LastCLE_apply, Equiv.swap_apply_left]
    simp [joinLast, toCn1CLM, Cn.e]
  rw [h2, h1, hproj_eq]

private def restrictLinearMapCm (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (f : M →ₗ[S] N) :
    RestrictScalars R S M →ₗ[R] RestrictScalars R S N where
  toFun x := (RestrictScalars.addEquiv R S N).symm (f (RestrictScalars.addEquiv R S M x))
  map_add' x y := by
    rw [(RestrictScalars.addEquiv R S M).map_add, f.map_add,
      (RestrictScalars.addEquiv R S N).symm.map_add]
  map_smul' r x := by
    rw [RestrictScalars.addEquiv_map_smul, f.map_smul]
    rfl

private theorem finite_of_prime_quotient_finite_cm
    {A C : Type} [CommRing A] [CommRing C] (ψ : A →+* C) (K : Ideal C)
    [IsNoetherianRing (C ⧸ K)]
    (hprime : ∀ p_up : Ideal C, p_up.IsPrime → K ≤ p_up →
      let _ : Algebra A (C ⧸ p_up) := ((Ideal.Quotient.mk p_up).comp ψ).toAlgebra
      Module.Finite A (C ⧸ p_up)) :
    letI : Algebra A (C ⧸ K) := ((Ideal.Quotient.mk K).comp ψ).toAlgebra
    Module.Finite A (C ⧸ K) := by
  let algK : Algebra A (C ⧸ K) := ((Ideal.Quotient.mk K).comp ψ).toAlgebra
  let motive : (N : Type) → [AddCommGroup N] → [Module (C ⧸ K) N] →
      [Module.Finite (C ⧸ K) N] → Prop :=
    fun N _ _ _ => Module.Finite A (RestrictScalars A (C ⧸ K) N)
  have hfin_R : Module.Finite A (RestrictScalars A (C ⧸ K) (C ⧸ K)) := by
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (C ⧸ K) (M := C ⧸ K)
      (inferInstance : Module.Finite (C ⧸ K) (C ⧸ K)) (motive := motive) ?_ ?_ ?_
    · intro N _ _ _ _
      refine ⟨⟨{0}, ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      have hx : x = 0 := (RestrictScalars.addEquiv A (C ⧸ K) N).injective
        ((Subsingleton.elim (RestrictScalars.addEquiv A (C ⧸ K) N x) 0).trans
          ((RestrictScalars.addEquiv A (C ⧸ K) N).map_zero).symm)
      rw [hx]
      exact Submodule.zero_mem _
    · intro N _ _ _ p e
      let p_up : Ideal C := p.1.comap (Ideal.Quotient.mk K)
      have hp_up_prime : p_up.IsPrime := p.2.comap _
      have hKp : K ≤ p_up := fun x hx => by
        change Ideal.Quotient.mk K x ∈ p.1
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact p.1.zero_mem
      let alg_pup : Algebra A (C ⧸ p_up) := ((Ideal.Quotient.mk p_up).comp ψ).toAlgebra
      have hfin_up : Module.Finite A (C ⧸ p_up) := hprime p_up hp_up_prime hKp
      let e_quot : ((C ⧸ K) ⧸ p.1) ≃+* (C ⧸ p_up) :=
        (Ideal.quotEquivOfEq
          (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective p.1).symm).trans
          (DoubleQuot.quotQuotEquivQuotOfLE hKp)
      let e_lin : RestrictScalars A (C ⧸ K) N ≃ₗ[A] (C ⧸ p_up) :=
        { toFun := fun x => e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N x))
          invFun := fun y => (RestrictScalars.addEquiv A (C ⧸ K) N).symm (e.symm (e_quot.symm y))
          left_inv := fun x => by
            change (RestrictScalars.addEquiv A (C ⧸ K) N).symm
              (e.symm (e_quot.symm (e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N x))))) = x
            rw [e_quot.symm_apply_apply, e.symm_apply_apply,
              (RestrictScalars.addEquiv A (C ⧸ K) N).symm_apply_apply]
          right_inv := fun y => by
            change e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N
              ((RestrictScalars.addEquiv A (C ⧸ K) N).symm (e.symm (e_quot.symm y))))) = y
            rw [(RestrictScalars.addEquiv A (C ⧸ K) N).apply_symm_apply,
              e.apply_symm_apply, e_quot.apply_symm_apply]
          map_add' := fun x y => by
            change e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N (x + y))) =
              e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N x)) +
                e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N y))
            rw [(RestrictScalars.addEquiv A (C ⧸ K) N).map_add, e.map_add, e_quot.map_add]
          map_smul' := fun r x => by
            change e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N (r • x))) =
              r • e_quot (e (RestrictScalars.addEquiv A (C ⧸ K) N x))
            rw [RestrictScalars.addEquiv_map_smul, e.map_smul]
            have hsmul : ∀ (u : C ⧸ K) (z : (C ⧸ K) ⧸ p.1),
                u • z = Ideal.Quotient.mk p.1 u * z := fun _ _ => rfl
            have halg : algebraMap A (C ⧸ K) r = Ideal.Quotient.mk K (ψ r) := rfl
            rw [halg, hsmul, e_quot.map_mul]
            have heq : e_quot (Ideal.Quotient.mk p.1 (Ideal.Quotient.mk K (ψ r))) =
                Ideal.Quotient.mk p_up (ψ r) := rfl
            rw [heq]
            rfl }
      exact Module.Finite.equiv e_lin.symm
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g _ hg hfg h₁ h₃
      let f' := restrictLinearMapCm A (C ⧸ K) f
      let g' := restrictLinearMapCm A (C ⧸ K) g
      have hfg' : Function.Exact f' g' := fun y => by
        have h := hfg (RestrictScalars.addEquiv A (C ⧸ K) N₂ y)
        constructor
        · intro hy
          have hy' : g (RestrictScalars.addEquiv A (C ⧸ K) N₂ y) = 0 :=
            (RestrictScalars.addEquiv A (C ⧸ K) N₃).symm.injective
              (hy.trans ((RestrictScalars.addEquiv A (C ⧸ K) N₃).symm.map_zero).symm)
          obtain ⟨x, hx⟩ := h.mp hy'
          refine ⟨(RestrictScalars.addEquiv A (C ⧸ K) N₁).symm x, ?_⟩
          change (RestrictScalars.addEquiv A (C ⧸ K) N₂).symm
            (f (RestrictScalars.addEquiv A (C ⧸ K) N₁
              ((RestrictScalars.addEquiv A (C ⧸ K) N₁).symm x))) = y
          rw [(RestrictScalars.addEquiv A (C ⧸ K) N₁).apply_symm_apply, hx,
            (RestrictScalars.addEquiv A (C ⧸ K) N₂).symm_apply_apply]
        · rintro ⟨x, rfl⟩
          have h2 : g (f (RestrictScalars.addEquiv A (C ⧸ K) N₁ x)) = 0 :=
            (hfg (f (RestrictScalars.addEquiv A (C ⧸ K) N₁ x))).mpr
              ⟨RestrictScalars.addEquiv A (C ⧸ K) N₁ x, rfl⟩
          change (RestrictScalars.addEquiv A (C ⧸ K) N₃).symm
            (g (RestrictScalars.addEquiv A (C ⧸ K) N₂ ((RestrictScalars.addEquiv A (C ⧸ K) N₂).symm
              (f (RestrictScalars.addEquiv A (C ⧸ K) N₁ x))))) = 0
          rw [(RestrictScalars.addEquiv A (C ⧸ K) N₂).apply_symm_apply, h2,
            (RestrictScalars.addEquiv A (C ⧸ K) N₃).symm.map_zero]
      have hg' : Function.Surjective g' := fun z => by
        obtain ⟨y, hy⟩ := hg (RestrictScalars.addEquiv A (C ⧸ K) N₃ z)
        refine ⟨(RestrictScalars.addEquiv A (C ⧸ K) N₂).symm y, ?_⟩
        change (RestrictScalars.addEquiv A (C ⧸ K) N₃).symm
          (g (RestrictScalars.addEquiv A (C ⧸ K) N₂ ((RestrictScalars.addEquiv A (C ⧸ K) N₂).symm y))) = z
        rw [(RestrictScalars.addEquiv A (C ⧸ K) N₂).apply_symm_apply, hy,
          (RestrictScalars.addEquiv A (C ⧸ K) N₃).symm_apply_apply]
      classical
      obtain ⟨⟨s₁, hs₁⟩⟩ := h₁
      obtain ⟨⟨s₃, hs₃⟩⟩ := h₃
      let lift : RestrictScalars A (C ⧸ K) N₃ → RestrictScalars A (C ⧸ K) N₂ :=
        fun z => (hg' z).choose
      refine ⟨⟨s₁.image f' ∪ s₃.image lift, ?_⟩⟩
      rw [eq_top_iff]
      intro y _
      have hy_img : g' y ∈ Submodule.span A (s₃ : Set (RestrictScalars A (C ⧸ K) N₃)) := by
        rw [hs₃]; exact Submodule.mem_top
      have hmap : Submodule.map g' (Submodule.span A
          ((s₃.image lift : Finset (RestrictScalars A (C ⧸ K) N₂)) :
            Set (RestrictScalars A (C ⧸ K) N₂))) =
          Submodule.span A (s₃ : Set (RestrictScalars A (C ⧸ K) N₃)) := by
        rw [Submodule.map_span, Finset.coe_image, Set.image_image]
        congr 1
        ext z
        simp only [Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' := (hg' w).choose_spec
          change g' (lift w) = w at hw'
          rwa [hw']
        · intro hz
          exact ⟨z, hz, (hg' z).choose_spec⟩
      rw [← hmap, Submodule.mem_map] at hy_img
      obtain ⟨y₂, hy₂_span, hy₂_eq⟩ := hy_img
      have hy_ker : g' (y - y₂) = 0 := by rw [map_sub, hy₂_eq, sub_self]
      obtain ⟨x, hx⟩ := (hfg' (y - y₂)).mp hy_ker
      have hx_span : x ∈ Submodule.span A (s₁ : Set (RestrictScalars A (C ⧸ K) N₁)) := by
        rw [hs₁]; exact Submodule.mem_top
      have hfx_span : f' x ∈ Submodule.span A
          ((s₁.image f' : Finset (RestrictScalars A (C ⧸ K) N₂)) :
            Set (RestrictScalars A (C ⧸ K) N₂)) := by
        rw [Finset.coe_image, ← Submodule.map_span]
        exact Submodule.mem_map_of_mem hx_span
      have hy_eq : y = f' x + y₂ := by
        rw [hx, sub_add_cancel]
      rw [hy_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hfx_span
      · exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hy₂_span
  let e_self : RestrictScalars A (C ⧸ K) (C ⧸ K) ≃ₗ[A] (C ⧸ K) :=
    { toFun := fun x => RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K) x
      invFun := fun y => (RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K)).symm y
      left_inv := fun x => (RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K)).symm_apply_apply x
      right_inv := fun y => (RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K)).apply_symm_apply y
      map_add' := fun x y => (RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K)).map_add x y
      map_smul' := fun r x => by
        change RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K) (r • x) =
          r • RestrictScalars.addEquiv A (C ⧸ K) (C ⧸ K) x
        rw [RestrictScalars.addEquiv_map_smul, smul_eq_mul, ← Algebra.smul_def] }
  exact Module.Finite.equiv e_self

private theorem module_finite_quotient_over_holo1_of_coordKernel_isolated_zero
    {n : ℕ} (h1 : 1 ≤ n) (K : Ideal (HoloGerm n))
    (hK_iso : idealZeroGerm K ⊓ SetGerm.ofSet (coordKernelLq n 1 : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)}) :
    letI : Algebra (HoloGerm 1) (HoloGerm n ⧸ K) :=
      ((Ideal.Quotient.mk K).comp (embedHoloGermUp h1).toRingHom).toAlgebra
    Module.Finite (HoloGerm 1) (HoloGerm n ⧸ K) := by
  have : IsNoetherianRing (HoloGerm n) := isNoetherianRing_holoGerm n
  have hR_noeth : IsNoetherianRing (HoloGerm n ⧸ K) := Ideal.Quotient.isNoetherianRing K
  refine finite_of_prime_quotient_finite_cm (embedHoloGermUp h1).toRingHom K ?_
  intro p_up hp_up_prime hKp
  have hp_up_iso : idealZeroGerm p_up ⊓
      SetGerm.ofSet (coordKernelLq n 1 : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    apply le_antisymm
    · exact (inf_le_inf_right _ (idealZeroGerm_anti hKp)).trans hK_iso.le
    · refine le_inf ?_ ?_
      · exact mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p_up)
          (mt (idealZeroGerm_eq_bot_iff p_up).mp hp_up_prime.ne_top)
      · refine SetGerm.ofSet_mono ?_
        rintro w rfl
        rw [SetLike.mem_coe, mem_coordKernelLq_iff]
        intro k _; simp
  exact finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton h1 hp_up_prime hp_up_iso

theorem module_finite_quotient_over_holo1_of_isolated_zero {m : ℕ} (I : Ideal (HoloGerm m))
    (hI : I ≠ ⊤) {f : HoloGerm m} (hf : f ∈ maxIdeal m)
    (hiso : idealZeroGerm I ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    letI : Algebra (HoloGerm 1) (HoloGerm m ⧸ I) :=
      ((Ideal.Quotient.mk I).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
    Module.Finite (HoloGerm 1) (HoloGerm m ⧸ I) := by
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  have : IsLocalRing (HoloGerm (m + 1)) := instIsLocalRingHoloGerm (m + 1)
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  have : IsNoetherianRing (HoloGerm (m + 1)) := isNoetherianRing_holoGerm (m + 1)
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  let ψ := graphSubAlgHom f hf
  let K₀ : Ideal (HoloGerm (m + 1)) :=
    I.map (embedHoloGerm m).toRingHom ⊔ Ideal.span {lastVarGerm m - embedHoloGerm m f}
  let π₀ : HoloGerm (m + 1) →+* HoloGerm m ⧸ I := (Ideal.Quotient.mk I).comp ψ.toRingHom
  have hπ₀_surj : Function.Surjective π₀ := fun y => by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨embedHoloGerm m h, congrArg (Ideal.Quotient.mk I) (graphSubAlgHom_embed f hf h)⟩
  have hπ₀_ker : RingHom.ker π₀ = K₀ := by
    apply le_antisymm
    · intro g hg
      obtain ⟨⟨q, r⟩, ⟨hr_deg, hdiv⟩, _⟩ :=
        weierstrass_division (g := g) (isRegularInLast_sub_embed f hf)
      dsimp only at hr_deg hdiv
      have hr_const : r = Polynomial.C (r.coeff 0) := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          have hk : (1 : ℕ) ≤ k + 1 := by omega
          have h0 := (Polynomial.degree_lt_iff_coeff_zero r 1).mp hr_deg (k + 1) hk
          simp [h0]
      have hpoly : polyToHoloGerm m r = embedHoloGerm m (r.coeff 0) := by
        change Polynomial.eval₂ (embedHoloGerm m).toRingHom (lastVarGerm m) r =
          embedHoloGerm m (r.coeff 0)
        conv_lhs => rw [hr_const, Polynomial.eval₂_C]
        rfl
      have hψ_sub : ψ (lastVarGerm m - embedHoloGerm m f) = 0 := by
        rw [map_sub, graphSubAlgHom_lastVar, graphSubAlgHom_embed, sub_self]
      have hψ_g : ψ g = r.coeff 0 := by
        conv_lhs => rw [hdiv, hpoly]
        rw [map_add, map_mul, hψ_sub, mul_zero, zero_add, graphSubAlgHom_embed]
      have hmem_I : r.coeff 0 ∈ I := by
        rw [← hψ_g]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hg
      rw [hdiv, hpoly]
      refine Ideal.add_mem _ (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ?_)
      · exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mem_map_of_mem (embedHoloGerm m).toRingHom hmem_I
    · refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change Ideal.Quotient.mk I (ψ (embedHoloGerm m a)) = 0
        rw [graphSubAlgHom_embed, Ideal.Quotient.eq_zero_iff_mem]
        exact ha
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Ideal.Quotient.mk I (ψ (lastVarGerm m - embedHoloGerm m f)) = 0
        rw [map_sub, graphSubAlgHom_lastVar, graphSubAlgHom_embed, sub_self, map_zero]
  let e₀ : (HoloGerm (m + 1) ⧸ K₀) ≃+* (HoloGerm m ⧸ I) :=
    (Ideal.quotEquivOfEq hπ₀_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ₀_surj)
  have he₀_mk : ∀ g : HoloGerm (m + 1), e₀ (Ideal.Quotient.mk K₀ g) = Ideal.Quotient.mk I (ψ g) :=
    fun _ => rfl
  let σ := swap0LastCLE m
  let e_swap : HoloGerm (m + 1) ≃+* HoloGerm (m + 1) := (comapCLEHoloGerm σ).toRingEquiv
  let K : Ideal (HoloGerm (m + 1)) := K₀.comap e_swap.toRingHom
  let E : (HoloGerm (m + 1) ⧸ K) ≃+* (HoloGerm m ⧸ I) :=
    (Ideal.quotientEquiv K K₀ e_swap (Ideal.map_comap_of_surjective _ e_swap.surjective K₀).symm).trans e₀
  have hE_mk : ∀ g : HoloGerm (m + 1),
      E (Ideal.Quotient.mk K g) = Ideal.Quotient.mk I (ψ (comapCLEHoloGerm σ g)) := fun _ => rfl
  have h1_le : 1 ≤ m + 1 := by omega
  let alg_K : Algebra (HoloGerm 1) (HoloGerm (m + 1) ⧸ K) :=
    ((Ideal.Quotient.mk K).comp (embedHoloGermUp h1_le).toRingHom).toAlgebra
  let E_lin : (HoloGerm (m + 1) ⧸ K) ≃ₗ[HoloGerm 1] (HoloGerm m ⧸ I) :=
    { toFun := E
      invFun := E.symm
      left_inv := E.left_inv
      right_inv := E.right_inv
      map_add' := E.map_add
      map_smul' := fun a y => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
        change E (Ideal.Quotient.mk K (embedHoloGermUp h1_le a) * Ideal.Quotient.mk K g) =
          Ideal.Quotient.mk I (evalHolo1AlgHom f hf a) * E (Ideal.Quotient.mk K g)
        rw [map_mul, hE_mk]
        dsimp only [ψ]
        rw [graphSub_swap_embedUp] }
  have hI_le_max : I ≤ maxIdeal m := by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal m]
    exact IsLocalRing.le_maximalIdeal hI
  have hK₀_le_max : K₀ ≤ maxIdeal (m + 1) := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, mem_maxIdeal_iff]
      change (embedHoloGerm m a).eval0 = 0
      rw [eval0_embedHoloGerm_cm]
      exact hI_le_max ha
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_maxIdeal_iff]
      have hsub : (lastVarGerm m - embedHoloGerm m f).eval0 =
          (lastVarGerm m).eval0 - (embedHoloGerm m f).eval0 :=
        map_sub (HoloGerm.eval0AlgHom (m + 1)) _ _
      rw [hsub, eval0_embedHoloGerm_cm, (mem_maxIdeal_iff f).mp hf]
      change (lastCoord m).toLinearMap 0 - 0 = 0
      simp
  have hK_le_max : K ≤ maxIdeal (m + 1) := by
    intro g hg
    have hg0 : (comapCLEHoloGerm σ g).eval0 = 0 := (mem_maxIdeal_iff _).mp (hK₀_le_max hg)
    have hev : (comapCLEHoloGerm σ g).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun z => g.repFn (σ z) :=
      Filter.Germ.coe_eq.mp (comapCLEHoloGerm σ g).coe_repFn
    have hval := hev.self_of_nhds
    dsimp only at hval
    rw [map_zero] at hval
    rw [mem_maxIdeal_iff, g.eval0_eq_repFn_zero, ← hval, ← (comapCLEHoloGerm σ g).eval0_eq_repFn_zero]
    exact hg0
  have hK_iso : idealZeroGerm K ⊓ SetGerm.ofSet (coordKernelLq (m + 1) 1 : Set (Cn (m + 1))) =
      SetGerm.ofSet {(0 : Cn (m + 1))} := by
    apply le_antisymm
    · obtain ⟨k, g_I, hg_I⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing I)
      have hmap_eq : I.map (embedHoloGerm m).toRingHom =
          Ideal.span (Set.range fun i => embedHoloGerm m (g_I i)) := by
        rw [hg_I, Ideal.map_span]
        congr 1
        ext y; simp [Set.mem_image]
      have hZ_K₀ : idealZeroGerm K₀ ≤
          genZeroGerm (fun i => embedHoloGerm m (g_I i)) ⊓
            (lastVarGerm m - embedHoloGerm m f).zeroGerm := by
        dsimp only [K₀]
        rw [idealZeroGerm_sup (Ideal.fg_of_isNoetherianRing _) (Ideal.fg_of_isNoetherianRing _),
          hmap_eq, idealZeroGerm_span, idealZeroGerm_span_singleton]
      have hZ_K : idealZeroGerm K = SetGerm.mapCLE σ (idealZeroGerm K₀) := by
        change idealZeroGerm (K₀.comap (comapCLEHoloGerm σ).toRingHom) = _
        exact idealZeroGerm_comap_comapCLE σ K₀
      have hZ_le_map : idealZeroGerm K ≤ SetGerm.mapCLE σ
          (genZeroGerm (fun i => embedHoloGerm m (g_I i)) ⊓
            (lastVarGerm m - embedHoloGerm m f).zeroGerm) := by
        rw [hZ_K]
        exact SetGerm.mapCLE_mono σ hZ_K₀
      refine (inf_le_inf_right _ hZ_le_map).trans ?_
      rw [genZeroGerm, HoloGerm.zeroGerm, ← SetGerm.ofSet_inter, SetGerm.mapCLE_ofSet,
        ← SetGerm.ofSet_inter, SetGerm.ofSet_le_iff]
      have hiso_ev : (fun z' : Cn m =>
            (∀ i : Fin k, (g_I i).repFn z' = 0) ∧ f.repFn z' = 0) =ᶠ[𝓝 (0 : Cn m)]
          fun z' => z' = (0 : Cn m) := by
        have hset_eq : ({z' : Cn m | (∀ i : Fin k, (g_I i).repFn z' = 0) ∧ f.repFn z' = 0} : Set (Cn m)) =
            {z' : Cn m | ∀ i : Fin k, (g_I i).repFn z' = 0} ∩ {z' : Cn m | f.repFn z' = 0} := rfl
        have h1 : (SetGerm.ofSet {z' : Cn m |
              (∀ i : Fin k, (g_I i).repFn z' = 0) ∧ f.repFn z' = 0} : SetGerm0 m) =
            SetGerm.ofSet {(0 : Cn m)} := by
          rw [hset_eq, SetGerm.ofSet_inter]
          change genZeroGerm g_I ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}
          rwa [← idealZeroGerm_span, ← hg_I]
        rw [SetGerm.ofSet_eq_iff] at h1
        exact h1
      have hev_emb : ∀ i : Fin k,
          (embedHoloGerm m (g_I i)).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
            fun z => (g_I i).repFn (splitLeft m 1 z) := fun i =>
        Filter.Germ.coe_eq.mp (embedHoloGerm m (g_I i)).coe_repFn
      have hev_sub := repFn_sub_eventuallyEq_cm' (lastVarGerm m) (embedHoloGerm m f)
      have hev_lv : (lastVarGerm m).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun z => lastCoord m z :=
        Filter.Germ.coe_eq.mp (lastVarGerm m).coe_repFn
      have hev_f : (embedHoloGerm m f).repFn =ᶠ[𝓝 (0 : Cn (m + 1))] fun z => f.repFn (splitLeft m 1 z) :=
        Filter.Germ.coe_eq.mp (embedHoloGerm m f).coe_repFn
      have ht_σ : Filter.Tendsto σ (𝓝 (0 : Cn (m + 1))) (𝓝 (0 : Cn (m + 1))) := by
        simpa using σ.continuous.continuousAt (x := (0 : Cn (m + 1))) |>.tendsto
      have ht_left : Filter.Tendsto (fun w : Cn (m + 1) => splitLeft m 1 (σ w))
          (𝓝 (0 : Cn (m + 1))) (𝓝 (0 : Cn m)) :=
        (by simpa using ((splitLeft m 1).continuous.continuousAt (x := (0 : Cn (m + 1)))).tendsto :
          Filter.Tendsto (splitLeft m 1) (𝓝 (0 : Cn (m + 1))) (𝓝 (0 : Cn m))).comp ht_σ
      filter_upwards [ht_σ.eventually (Filter.eventually_all.mpr hev_emb),
        ht_σ.eventually hev_sub, ht_σ.eventually hev_lv, ht_σ.eventually hev_f,
        ht_left.eventually hiso_ev] with w h_emb h_sub h_lv h_f h_iso ⟨⟨z, ⟨hz1, hz2⟩, hzw⟩, hwLq⟩
      have hz_eq : z = σ w := by
        rw [← hzw]
        calc z = (swap0LastCLE m).symm (swap0LastCLE m z) :=
              ((swap0LastCLE m).symm_apply_apply z).symm
          _ = σ (σ z) := swap0LastCLE_symm_eq m (σ z)
      subst hz_eq
      have hw0 : w 0 = 0 := (mem_coordKernelLq_iff w).mp hwLq 0 (by simp)
      have hσ_last : (σ w) (Fin.last m) = 0 := by
        change swap0LastCLE m w (Fin.last m) = 0
        rw [swap0LastCLE_apply, Equiv.swap_apply_right]
        exact hw0
      have h_gI : ∀ i : Fin k, (g_I i).repFn (splitLeft m 1 (σ w)) = 0 := fun i => by
        rw [← h_emb i]; exact hz1 i
      have h_fval : f.repFn (splitLeft m 1 (σ w)) = 0 := by
        have hsub0 : (lastVarGerm m - embedHoloGerm m f).repFn (σ w) = 0 := hz2
        rw [h_sub, h_lv, h_f] at hsub0
        change (σ w) (Fin.last m) - f.repFn (splitLeft m 1 (σ w)) = 0 at hsub0
        rw [hσ_last, zero_sub, neg_eq_zero] at hsub0
        exact hsub0
      have hsplit0 : splitLeft m 1 (σ w) = 0 := h_iso.mp ⟨h_gI, h_fval⟩
      have hσw0 : σ w = 0 := by
        rw [← joinLast_splitLeft_lastCoord (σ w), hsplit0]
        change joinLast (0 : Cn m) ((σ w) (Fin.last m)) = 0
        rw [hσ_last]
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      change w = 0
      calc w = (swap0LastCLE m).symm (swap0LastCLE m w) :=
            ((swap0LastCLE m).symm_apply_apply w).symm
        _ = σ (σ w) := swap0LastCLE_symm_eq m (σ w)
        _ = σ 0 := by rw [hσw0]
        _ = 0 := map_zero σ
    · refine le_inf ?_ ?_
      · exact mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all K)
          (mt (idealZeroGerm_eq_bot_iff K).mp (ne_top_of_le_ne_top (by
            rw [← maximalIdeal_holoGerm_eq_maxIdeal (m + 1)]
            exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top) hK_le_max))
      · refine SetGerm.ofSet_mono ?_
        rintro w rfl
        rw [SetLike.mem_coe, mem_coordKernelLq_iff]
        intro k _; simp
  have hfin_K : Module.Finite (HoloGerm 1) (HoloGerm (m + 1) ⧸ K) :=
    module_finite_quotient_over_holo1_of_coordKernel_isolated_zero h1_le K hK_iso
  exact Module.Finite.equiv E_lin

/-- Main Cohen–Macaulay / complete-intersection freeness theorem (`pf-p10-length-cm` target). -/
theorem complete_inter_cm_free_over_holo1 {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {f : HoloGerm m} (hiso : idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    ∃ g : Fin (m - 1) → HoloGerm m,
      J = Ideal.span (Set.range g) ∧
      RingTheory.Sequence.IsRegular (HoloGerm m) (List.ofFn g) ∧
      associatedPrimes (HoloGerm m) (HoloGerm m ⧸ J) = J.minimalPrimes ∧
      (idealZeroGerm J).IsPureVarietyGerm 1 ∧
      ∃ hf : f ∈ maxIdeal m,
        IsSMulRegular (HoloGerm m ⧸ J) f ∧
        letI : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
          ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
        Module.Finite (HoloGerm 1) (HoloGerm m ⧸ J) ∧
        Module.IsTorsionFree (HoloGerm 1) (HoloGerm m ⧸ J) ∧
        Module.Free (HoloGerm 1) (HoloGerm m ⧸ J) := by
  have : IsLocalRing (HoloGerm m) := instIsLocalRingHoloGerm m
  obtain ⟨hJ_le, _, _, hpure⟩ := minimalPrimes_dim_one_and_pure_of_complete_inter hm hgen hdim
  obtain ⟨g, hgJ, hreg, hass⟩ := complete_inter_cm_unmixed hm hgen hdim
  obtain ⟨hf, _, hf_reg, _⟩ := isSMulRegular_quotient_of_isolated_zero hm hgen hdim hiso
  have hJ_ne : J ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal m]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top) hJ_le
  let : Algebra (HoloGerm 1) (HoloGerm m ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (evalHolo1AlgHom f hf).toRingHom).toAlgebra
  have hfin : Module.Finite (HoloGerm 1) (HoloGerm m ⧸ J) :=
    module_finite_quotient_over_holo1_of_isolated_zero J hJ_ne hf hiso
  have : IsDomain (HoloGerm 1) := instIsDomainHoloGerm 1
  have htf : Module.IsTorsionFree (HoloGerm 1) (HoloGerm m ⧸ J) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      obtain ⟨r, u, ha_eq, _⟩ := holoGerm_one_factorization ha0
      have hcoeff : evalHolo1AlgHom f hf a = evalHolo1AlgHom f hf (u : HoloGerm 1) * f ^ r := by
        rw [ha_eq, map_mul, map_pow, evalHolo1AlgHom_zCoord1, mul_comm]
      have hmul : (Ideal.Quotient.mk J (evalHolo1AlgHom f hf (u : HoloGerm 1))) * (f ^ r • x) = 0 := by
        calc (Ideal.Quotient.mk J (evalHolo1AlgHom f hf (u : HoloGerm 1))) * (f ^ r • x)
            = Ideal.Quotient.mk J (evalHolo1AlgHom f hf (u : HoloGerm 1)) *
                (Ideal.Quotient.mk J (f ^ r) * x) := rfl
          _ = Ideal.Quotient.mk J (evalHolo1AlgHom f hf (u : HoloGerm 1) * f ^ r) * x := by
              rw [← mul_assoc, ← map_mul]
          _ = a • x := by rw [← hcoeff]; rfl
          _ = 0 := hax
      have hu_unit : IsUnit (Ideal.Quotient.mk J (evalHolo1AlgHom f hf (u : HoloGerm 1))) :=
        (u.isUnit.map (evalHolo1AlgHom f hf).toRingHom).map (Ideal.Quotient.mk J)
      have hfr : f ^ r • x = 0 := hu_unit.mul_right_eq_zero.mp hmul
      exact (hf_reg.pow r).right_eq_zero_of_smul hfr
  have : IsPrincipalIdealRing (HoloGerm 1) := isPrincipalIdealRing_holoGerm_one
  have hfree : Module.Free (HoloGerm 1) (HoloGerm m ⧸ J) :=
    Module.free_of_finite_type_torsion_free'
  exact ⟨g, hgJ, hreg, hass, hpure, hf, hf_reg, hfin, htf, hfree⟩

end Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

import Mathlib
import Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM
import Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm

/-!
# Catlin.Standard.AnalyticGeometry.Length.BranchNormOrder

Equivalence between `IsCurveGermParam` and `IsCurveNormalization`, bijection between minimal
primes of `O_m / J` and irreducible components of `Z(J)`, curve pullback `branchPullback`,
cokernel finiteness via `PrimeParamData`, and the single-branch colength identity
`idealMult (p ⊔ Ideal.span {f}) = ord (f.repFn ∘ β)`.

Supporting infrastructure for `pf-p10-length-branchNorm` and `LengthFormulaGeTwo`.

## Main declarations

* `isCurveGermParam_iff_isCurveNormalization`, `isCurveGermParam_of_irred_curve`.
* `minimalPrimesQuotEquivIrredComponents`, `branchPrimeEquiv` (literal-`sorry`-free `Equiv`s),
  `branch_length_prime_local_pos`.
* `comapCurve` (`0 sorry` / `Std3`), `branchPullback` (`0 sorry` / `Std3`),
  `branchPullback_injective`, `holoGerm_one_finrank_via_power`, `finite_coker_branchPullback`.
* `branch_colength_eq_ord_comp_beta` (target of `pf-p10-length-branchNorm`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators Polynomial nonZeroDivisors
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.CurveGerm
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm
open Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM

namespace Catlin.Standard.AnalyticGeometry.Length.BranchNormOrder

/-! ### 1. `IsCurveGermParam ↔ IsCurveNormalization` and prime–component bijection -/

theorem isCurveGermParam_iff_isCurveNormalization {m : ℕ} {C : SetGerm0 m} {β : ℂ → Cn m} :
    IsCurveGermParam C β ↔ IsCurveNormalization C β := by
  constructor
  · rintro ⟨hdiff, h0, hinj, X, hXC, hsub, ⟨W, hWo, h0W, hWsub⟩, inv, hinv_cont, hinv_left⟩
    refine ⟨hdiff, h0, X, hXC,
      { injOn := hinj
        continuousOn := hdiff.continuousOn
        continuousOn_inv := hinv_cont.congr fun z hz => by
          obtain ⟨t, ht, rfl⟩ := hz
          exact (hinj.bijOn_image.invOn_invFunOn.1 ht).trans (hinv_left t ht).symm
        image_subset := hsub
        exists_nhd_subset := ⟨W, hWo, h0W, hWsub⟩ }⟩
  · rintro ⟨hdiff, h0, R, hRC, hhomeo⟩
    exact ⟨hdiff, h0, hhomeo.injOn, R, hRC, hhomeo.image_subset, hhomeo.exists_nhd_subset,
      Function.invFunOn β (disc 1), hhomeo.continuousOn_inv,
      fun t ht => hhomeo.injOn.bijOn_image.invOn_invFunOn.1 ht⟩

theorem isCurveGermParam_of_irred_curve {m : ℕ} {C : SetGerm0 m}
    (hC : C.IsIrreducibleAnalyticGerm) (hCdim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ β : ℂ → Cn m, IsCurveGermParam C β := by
  obtain ⟨β, hβ⟩ := isCurveNormalization_of_irred_curve hC hCdim
  exact ⟨β, isCurveGermParam_iff_isCurveNormalization.mpr hβ⟩

/-- Canonical bijection between `minimalPrimes (HoloGerm m ⧸ J)` and `(idealZeroGerm J).irredComponents`
(literal-`sorry`-free; delegates via `IrredDecomp.minimalPrimesEquivIrredComponents`). -/
noncomputable def minimalPrimesQuotEquivIrredComponents {m : ℕ} (J : Ideal (HoloGerm m)) :
    minimalPrimes (HoloGerm m ⧸ J) ≃ (idealZeroGerm J).irredComponents :=
  let e₁ : minimalPrimes (HoloGerm m ⧸ J) ≃ J.minimalPrimes :=
    { toFun := fun P => ⟨P.1.comap (Ideal.Quotient.mk J),
        by rw [Ideal.minimalPrimes_eq_comap]; exact ⟨P.1, P.2, rfl⟩⟩
      invFun := fun p => ⟨p.1.map (Ideal.Quotient.mk J), by
        have hp : p.1 ∈ Ideal.comap (Ideal.Quotient.mk J) '' minimalPrimes (HoloGerm m ⧸ J) :=
          Ideal.minimalPrimes_eq_comap (I := J) ▸ p.2
        obtain ⟨P, hP, hPeq⟩ := hp
        have hmap : p.1.map (Ideal.Quotient.mk J) = P := by
          rw [← hPeq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
        rwa [hmap]⟩
      left_inv := fun P =>
        Subtype.ext (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P.1)
      right_inv := fun p => Subtype.ext <| by
        dsimp only
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker]
        exact sup_eq_left.mpr p.2.le }
  e₁.trans (minimalPrimesEquivIrredComponents J)

/-- Canonical bijection `Fin P ≃ minimalPrimes (HoloGerm m ⧸ J)` induced by an irredundant
enumeration `C : Fin P → SetGerm0 m` of `(idealZeroGerm J).irredComponents`. -/
noncomputable def branchPrimeEquiv {m P : ℕ} (J : Ideal (HoloGerm m))
    (C : Fin P → SetGerm0 m) (hC_inj : Function.Injective C)
    (hC_range : Set.range C = (idealZeroGerm J).irredComponents) :
    Fin P ≃ minimalPrimes (HoloGerm m ⧸ J) :=
  ((Equiv.ofInjective C hC_inj).trans (Set.equivOfEq hC_range)).trans
    (minimalPrimesQuotEquivIrredComponents J).symm

private theorem length_self_pos_ne_top_of_krullDim_zero (A : Type*)
    [CommRing A] [IsNoetherianRing A] [Nontrivial A]
    (hdim : ringKrullDim A ≤ 0) :
    Module.length A A ≠ ⊤ ∧ 1 ≤ (Module.length A A).toNat := by
  have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  have : Ring.KrullDimLE 0 A := hle
  have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr hle
  have hne : Module.length A A ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length A A := Module.length_pos
  have htoNat : 0 < (Module.length A A).toNat := by
    by_contra h0
    have h0' : (Module.length A A).toNat = 0 := Nat.eq_zero_of_not_pos h0
    have hlen0 : Module.length A A = 0 := by
      rw [← ENat.natCast_toNat hne, h0', Nat.cast_zero]
    exact hpos.ne' hlen0
  exact ⟨hne, Nat.succ_le_of_lt htoNat⟩

theorem branch_length_prime_local_pos {m : ℕ} (J : Ideal (HoloGerm m))
    (P : Ideal (HoloGerm m ⧸ J)) [P.IsPrime] (hP : P ∈ minimalPrimes (HoloGerm m ⧸ J)) :
    let localLen : ∀ {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime], ℕ∞ :=
      fun {R} [CommRing R] Q [Q.IsPrime] => Module.length (Localization.AtPrime Q) (Localization.AtPrime Q)
    localLen P ≠ ⊤ ∧ 1 ≤ (localLen P).toNat := by
  have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
  have : IsNoetherianRing (HoloGerm m ⧸ J) := Ideal.Quotient.isNoetherianRing J
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have : IsLocalRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isLocalRing (Localization.AtPrime P) P
  have hdim : ringKrullDim (Localization.AtPrime P) ≤ 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
      Ideal.height_eq_zero_iff.mpr hP]
    rfl
  exact length_self_pos_ne_top_of_krullDim_zero (Localization.AtPrime P) hdim

/-! ### 2. Curve pullback `comapCurve`, Weierstrass rank, and cokernel finiteness -/

private noncomputable def proj0Cn1 : Cn 1 →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)

private theorem tendsto_beta_proj0 {m : ℕ} (β : ℂ → Cn m)
    (hdiff : DifferentiableOn ℂ β (disc 1)) (h0 : β 0 = 0) :
    Filter.Tendsto (fun z : Cn 1 => β (proj0Cn1 z)) (𝓝 (0 : Cn 1)) (𝓝 (0 : Cn m)) := by
  have hβ_cont : ContinuousAt β (0 : ℂ) :=
    hdiff.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
  have hproj_cont : ContinuousAt proj0Cn1 (0 : Cn 1) := proj0Cn1.continuous.continuousAt
  have hval : proj0Cn1 0 = 0 := map_zero proj0Cn1
  have hcomp : ContinuousAt (fun z : Cn 1 => β (proj0Cn1 z)) (0 : Cn 1) :=
    ContinuousAt.comp (hval ▸ hβ_cont) hproj_cont
  exact (by rw [hval, h0] : β (proj0Cn1 0) = 0) ▸ hcomp.tendsto

private theorem repFn_const_eventuallyEq_bn {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq, (algebraMap ℂ (HoloGerm n) c).coe_repFn]
  rfl

private theorem repFn_add_eventuallyEq_bn {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_mul_eventuallyEq_bn {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

/-- Holomorphic pullback `g ↦ g ∘ β : HoloGerm m →ₐ[ℂ] HoloGerm 1` along a curve `β`
holomorphic on `disc 1` with `β 0 = 0` (`0 sorry` / `Std3`). -/
noncomputable def comapCurve {m : ℕ} (β : ℂ → Cn m)
    (hdiff : DifferentiableOn ℂ β (disc 1)) (h0 : β 0 = 0) :
    HoloGerm m →ₐ[ℂ] HoloGerm 1 where
  toFun g := HoloGerm.ofHoloOn (fun z : Cn 1 => g.repFn (β (proj0Cn1 z)))
    (ContinuousOn.isOpen_inter_preimage
      (hdiff.continuousOn.comp proj0Cn1.continuous.continuousOn fun _ hz => hz)
      ((isOpen_disc 1).preimage proj0Cn1.continuous) g.isOpen_repDom)
    ⟨by show proj0Cn1 0 ∈ disc 1; rw [map_zero]; exact zero_mem_disc.mpr one_pos, by
      show β (proj0Cn1 0) ∈ g.repDom
      rw [map_zero, h0]
      exact g.zero_mem_repDom⟩
    (g.differentiableOn_repFn.comp
      (hdiff.comp proj0Cn1.differentiable.differentiableOn fun _ hz => hz.1)
      fun _ hz => hz.2)
  map_one' := by
    ext1
    change (↑(fun z : Cn 1 => (1 : HoloGerm m).repFn (β (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_beta_proj0 β hdiff h0).eventually (repFn_const_eventuallyEq_bn (n := m) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn 1 => (g₁ * g₂).repFn (β (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => g₁.repFn (β (proj0Cn1 z))) *
        ↑(fun z : Cn 1 => g₂.repFn (β (proj0Cn1 z)))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_beta_proj0 β hdiff h0).eventually (repFn_mul_eventuallyEq_bn g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn 1 => (0 : HoloGerm m).repFn (β (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_beta_proj0 β hdiff h0).eventually (repFn_const_eventuallyEq_bn (n := m) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn 1 => (g₁ + g₂).repFn (β (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => g₁.repFn (β (proj0Cn1 z))) +
        ↑(fun z : Cn 1 => g₂.repFn (β (proj0Cn1 z)))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_beta_proj0 β hdiff h0).eventually (repFn_add_eventuallyEq_bn g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn 1 => (algebraMap ℂ (HoloGerm m) c).repFn (β (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_beta_proj0 β hdiff h0).eventually (repFn_const_eventuallyEq_bn (n := m) c)

/-- Induced `ℂ`-algebra pullback `(HoloGerm m ⧸ p) →ₐ[ℂ] HoloGerm 1` along a curve-germ
parametrization `β` of `idealZeroGerm p` (`0 sorry` / `Std3`). -/
noncomputable def branchPullback {m : ℕ} {p : Ideal (HoloGerm m)} (hp : p.IsPrime)
    {β : ℂ → Cn m} (hβ : IsCurveGermParam (idealZeroGerm p) β) :
    (HoloGerm m ⧸ p) →ₐ[ℂ] HoloGerm 1 :=
  let _ := hp
  Ideal.Quotient.liftₐ p (comapCurve β hβ.1 hβ.2.1) fun a ha => by
    have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
    obtain ⟨k, g, hpg⟩ := exists_fin_span_of_fg (IsNoetherian.noetherian p)
    have ha_span : a ∈ Ideal.span (Set.range g) := hpg ▸ ha
    have hle : idealZeroGerm p ≤ a.zeroGerm := by
      rw [hpg, idealZeroGerm_span]
      exact genZeroGerm_le_zeroGerm_of_mem_span g ha_span
    have hgerm : SetGerm.ofSet (β '' disc 1) ≤ a.zeroGerm :=
      hβ.germ_eq.symm ▸ hle
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hgerm
    have h_ev : (fun z : Cn 1 => a.repFn (β (proj0Cn1 z))) =ᶠ[𝓝 (0 : Cn 1)] fun _ => (0 : ℂ) := by
      have ht := (tendsto_beta_proj0 β hβ.1 hβ.2.1).eventually hgerm
      have hdisc : ∀ᶠ z : Cn 1 in 𝓝 (0 : Cn 1), proj0Cn1 z ∈ disc 1 := by
        have hproj : ContinuousAt proj0Cn1 (0 : Cn 1) := proj0Cn1.continuous.continuousAt
        exact hproj.preimage_mem_nhds
          ((isOpen_disc 1).mem_nhds (by rw [map_zero]; exact zero_mem_disc.mpr one_pos))
      exact (ht.and hdisc).mono fun z ⟨hz1, hz2⟩ => hz1 ⟨proj0Cn1 z, hz2, rfl⟩
    ext1
    change (↑(fun z : Cn 1 => a.repFn (β (proj0Cn1 z))) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun _ : Cn 1 => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact h_ev

theorem branchPullback_injective {m : ℕ} {p : Ideal (HoloGerm m)} (hp : p.IsPrime)
    {β : ℂ → Cn m} (hβ : IsCurveGermParam (idealZeroGerm p) β) :
    Function.Injective (branchPullback hp hβ) := by
  intro x y hxy
  rw [← sub_eq_zero]
  have hzero : branchPullback hp hβ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨g, hg_eq⟩ := Ideal.Quotient.mk_surjective (x - y)
  rw [← hg_eq] at hzero ⊢
  have hcomap : comapCurve β hβ.1 hβ.2.1 g = 0 := hzero
  have hrep_cn1 : (fun z : Cn 1 => g.repFn (β (proj0Cn1 z))) =ᶠ[𝓝 (0 : Cn 1)] fun _ => (0 : ℂ) := by
    rw [← Filter.Germ.coe_eq]
    have h0 : (comapCurve β hβ.1 hβ.2.1 g).1 = (0 : HoloGerm 1).1 :=
      congrArg (fun u : HoloGerm 1 => u.1) hcomap
    exact h0
  have ht_cn1 : Filter.Tendsto (fun t : ℂ => t • (Cn.e (0 : Fin 1) : Cn 1)) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn 1)) := by
    have hcont : Continuous fun t : ℂ => t • (Cn.e (0 : Fin 1) : Cn 1) :=
      continuous_id.smul continuous_const
    simpa only [zero_smul] using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hrep_c : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g.repFn (β t) = 0 := by
    refine (ht_cn1.eventually hrep_cn1).mono fun t ht => ?_
    have hproj : proj0Cn1 (t • (Cn.e (0 : Fin 1) : Cn 1)) = t := by
      simp [proj0Cn1, Cn.e]
    simpa [hproj] using ht
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hrep_c
  set η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) one_pos
  have hη_le : η ≤ 1 := min_le_right _ _
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hgerm_η : SetGerm.ofSet (β '' disc η) ≤ g.zeroGerm := by
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
    refine Filter.Eventually.of_forall ?_
    rintro z ⟨t, ht, rfl⟩
    exact hε (Metric.ball_subset_ball hη_lt.le ht)
  obtain ⟨_, _, R, hRC, hhomeo⟩ := isCurveGermParam_iff_isCurveNormalization.mp hβ
  have hgerm_eq : (SetGerm.ofSet (β '' disc η) : SetGerm0 m) = idealZeroGerm p :=
    (hhomeo.ofSet_image_disc hβ.2.1 hη_pos hη_le).trans hRC
  have hg_van : g ∈ Germs.RuckertNullstellensatz.vanishingIdeal (idealZeroGerm p) := by
    rw [Germs.RuckertNullstellensatz.mem_vanishingIdeal_iff, ← hgerm_eq]
    exact hgerm_η
  have hg_p : g ∈ p := by
    rwa [Germs.RuckertNullstellensatz.vanishingIdeal_idealZeroGerm_of_isPrime hp] at hg_van
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hg_p

private noncomputable def toCn1CLM_bn : ℂ →L[ℂ] Cn 1 :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1) : Cn 1)

private theorem proj0_toCn1_bn (t : ℂ) : proj0Cn1 (toCn1CLM_bn t) = t := by
  simp [proj0Cn1, toCn1CLM_bn, Cn.e]

private theorem toCn1_proj0_bn (z : Cn 1) : toCn1CLM_bn (proj0Cn1 z) = z := by
  apply Cn.ext
  intro i
  fin_cases i
  simp [toCn1CLM_bn, proj0Cn1, Cn.e]

private theorem tendsto_toCn1_bn :
    Filter.Tendsto toCn1CLM_bn (𝓝 (0 : ℂ)) (𝓝 (0 : Cn 1)) := by
  simpa only [map_zero] using (toCn1CLM_bn.continuous.continuousAt (x := (0 : ℂ))).tendsto

private theorem repFn_sub_eventuallyEq_bn {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a - b).coe_repFn]
  change a.1 - b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) - ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_pow_eventuallyEq_bn {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_const_eventuallyEq_bn (n := n) 1
  | k + 1 => by
      have ih := repFn_pow_eventuallyEq_bn a k
      filter_upwards [repFn_mul_eventuallyEq_bn (a ^ k) a, ih] with z hz hzk
      rw [pow_succ, hz, hzk, pow_succ]

private theorem iteratedDeriv_zero_and_ne_of_ord {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) {μ : ℕ}
    (hord : ord f = (μ : ℕ∞)) :
    (∀ j < μ, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv μ f 0 ≠ 0 := by
  have hS := ord_of_differentiableOn_complex hU h0U hf
  rw [hS] at hord
  set S : Set ℕ∞ := {k : ℕ∞ | ∃ u : ℕ, deriv^[u] f 0 ≠ 0 ∧ k = (u : ℕ∞)}
  constructor
  · intro j hj
    rw [iteratedDeriv_eq_iterate]
    by_contra hne
    have hjS : (j : ℕ∞) ∈ S := ⟨j, hne, rfl⟩
    have hle : sInf S ≤ (j : ℕ∞) := sInf_le hjS
    rw [hord] at hle
    exact absurd (Nat.cast_le.mp hle) (not_le_of_gt hj)
  · rw [iteratedDeriv_eq_iterate]
    by_contra h0
    have hle : ((μ + 1 : ℕ) : ℕ∞) ≤ sInf S := by
      refine le_sInf ?_
      rintro _ ⟨u, hu_ne, rfl⟩
      have huS : (u : ℕ∞) ∈ S := ⟨u, hu_ne, rfl⟩
      have hle' : sInf S ≤ (u : ℕ∞) := sInf_le huS
      rw [hord] at hle'
      have hmu_le_u : μ ≤ u := Nat.cast_le.mp hle'
      have hmu_ne_u : μ ≠ u := fun h => hu_ne (h ▸ h0)
      exact Nat.cast_le.mpr (Nat.lt_of_le_of_ne hmu_le_u hmu_ne_u)
    rw [hord] at hle
    exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self μ)

private noncomputable def swap01CLM : Cn 2 →L[ℂ] Cn 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun k => z (Equiv.swap (0 : Fin 2) (1 : Fin 2) k)
      map_add' := fun _ _ => by apply Cn.ext; intro k; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro k; simp }

private noncomputable def swap01 : Cn 2 ≃L[ℂ] Cn 2 where
  toLinearEquiv :=
    { toFun := swap01CLM
      invFun := swap01CLM
      map_add' := swap01CLM.map_add
      map_smul' := swap01CLM.map_smul
      left_inv := fun z => by apply Cn.ext; intro k; simp [swap01CLM]
      right_inv := fun z => by apply Cn.ext; intro k; simp [swap01CLM] }
  continuous_toFun := swap01CLM.continuous
  continuous_invFun := swap01CLM.continuous

@[simp]
private theorem swap01_apply (z : Cn 2) (k : Fin 2) :
    swap01 z k = z (Equiv.swap (0 : Fin 2) (1 : Fin 2) k) := rfl

private noncomputable def joinLastCLM_bn (m : ℕ) : Cn m × ℂ →L[ℂ] Cn (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Weierstrass.WeierstrassPrep.joinLast p.1 p.2
      map_add' := fun p q => by
        apply Cn.ext; intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [Weierstrass.WeierstrassPrep.joinLast]
      map_smul' := fun c p => by
        apply Cn.ext; intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [Weierstrass.WeierstrassPrep.joinLast] }

private theorem joinLast_zero_zero (m : ℕ) :
    Weierstrass.WeierstrassPrep.joinLast (0 : Cn m) (0 : ℂ) = 0 := by
  apply Cn.ext; intro idx
  refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [Weierstrass.WeierstrassPrep.joinLast]

private theorem tendsto_evSwap12 {h : HoloGerm 1} (hh : h ∈ maxIdeal 1) :
    Filter.Tendsto
      (fun z : Cn 1 => Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))
      (𝓝 (0 : Cn 1)) (𝓝 (0 : Cn 2)) := by
  have hh0 : h.repFn 0 = 0 := by rw [← h.eval0_eq_repFn_zero]; exact hh
  have h0 : joinLastCLM_bn 1 (toCn1CLM_bn (h.repFn 0), proj0Cn1 0) = 0 := by
    change Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn 0)) (proj0Cn1 0) = 0
    rw [hh0, map_zero, map_zero, joinLast_zero_zero]
  have hh_cont : ContinuousAt h.repFn (0 : Cn 1) :=
    h.differentiableOn_repFn.continuousOn.continuousAt (h.isOpen_repDom.mem_nhds h.zero_mem_repDom)
  have hcomp : ContinuousAt
      (fun z : Cn 1 => joinLastCLM_bn 1 (toCn1CLM_bn (h.repFn z), proj0Cn1 z)) (0 : Cn 1) :=
    (joinLastCLM_bn 1).continuous.continuousAt.comp
      ((toCn1CLM_bn.continuous.continuousAt.comp hh_cont).prodMk
        (proj0Cn1.continuous.continuousAt (x := (0 : Cn 1))))
  have hres := hcomp.tendsto
  rw [h0] at hres
  exact hres

private noncomputable def evSwap12 (h : HoloGerm 1) (hh : h ∈ maxIdeal 1) :
    HoloGerm 2 →ₐ[ℂ] HoloGerm 1 where
  toFun G := HoloGerm.ofHoloOn
    (fun z : Cn 1 => G.repFn
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z)))
    (ContinuousOn.isOpen_inter_preimage
      ((joinLastCLM_bn 1).continuous.continuousOn.comp
        ((toCn1CLM_bn.continuous.continuousOn.comp h.differentiableOn_repFn.continuousOn
            (Set.mapsTo_univ _ _)).prodMk
          proj0Cn1.continuous.continuousOn) (Set.mapsTo_univ _ _))
      h.isOpen_repDom G.isOpen_repDom)
    ⟨h.zero_mem_repDom, by
      show Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn 0)) (proj0Cn1 0) ∈ G.repDom
      have hh0 : h.repFn 0 = 0 := by rw [← h.eval0_eq_repFn_zero]; exact hh
      rw [hh0, map_zero, map_zero, joinLast_zero_zero]
      exact G.zero_mem_repDom⟩
    (G.differentiableOn_repFn.comp
      ((joinLastCLM_bn 1).differentiable.comp_differentiableOn
        ((toCn1CLM_bn.differentiable.comp_differentiableOn
          (h.differentiableOn_repFn.mono Set.inter_subset_left)).prodMk
          proj0Cn1.differentiable.differentiableOn))
      fun _ hz => hz.2)
  map_one' := by
    ext1
    change (↑(fun z : Cn 1 => (1 : HoloGerm 2).repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_evSwap12 hh).eventually (repFn_const_eventuallyEq_bn (n := 2) 1)
  map_mul' G₁ G₂ := by
    ext1
    change (↑(fun z : Cn 1 => (G₁ * G₂).repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => G₁.repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) *
      ↑(fun z : Cn 1 => G₂.repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z)))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_evSwap12 hh).eventually (repFn_mul_eventuallyEq_bn G₁ G₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn 1 => (0 : HoloGerm 2).repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_evSwap12 hh).eventually (repFn_const_eventuallyEq_bn (n := 2) 0)
  map_add' G₁ G₂ := by
    ext1
    change (↑(fun z : Cn 1 => (G₁ + G₂).repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => G₁.repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) +
      ↑(fun z : Cn 1 => G₂.repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z)))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_evSwap12 hh).eventually (repFn_add_eventuallyEq_bn G₁ G₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn 1 => (algebraMap ℂ (HoloGerm 2) c).repFn
        (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_evSwap12 hh).eventually (repFn_const_eventuallyEq_bn (n := 2) c)

private theorem evSwap12_embed {h : HoloGerm 1} (hh : h ∈ maxIdeal 1) (c : HoloGerm 1) :
    evSwap12 h hh (Weierstrass.WeierstrassPrep.embedHoloGerm 1 c) = evalHolo1AlgHom h hh c := by
  ext1
  change (↑(fun z : Cn 1 => (Weierstrass.WeierstrassPrep.embedHoloGerm 1 c).repFn
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
      Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = (evalHolo1AlgHom h hh c).1
  rw [← (evalHolo1AlgHom h hh c).coe_repFn, Filter.Germ.coe_eq]
  have h1 : (Weierstrass.WeierstrassPrep.embedHoloGerm 1 c).repFn =ᶠ[𝓝 (0 : Cn 2)]
      fun w => c.repFn (splitLeft 1 1 w) := by
    rw [← Filter.Germ.coe_eq]
    exact (Weierstrass.WeierstrassPrep.embedHoloGerm 1 c).coe_repFn
  have h2 : (evalHolo1AlgHom h hh c).repFn =ᶠ[𝓝 (0 : Cn 1)]
      fun z => c.repFn (toCn1CLM_bn (h.repFn z)) := by
    rw [← Filter.Germ.coe_eq]
    exact (evalHolo1AlgHom h hh c).coe_repFn
  filter_upwards [(tendsto_evSwap12 hh).eventually h1, h2] with z hz1 hz2
  have hsplit : splitLeft 1 1
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z)) =
      toCn1CLM_bn (h.repFn z) := by
    apply Cn.ext; intro i; fin_cases i
    simp [splitLeft, Weierstrass.WeierstrassPrep.joinLast]
  rw [hz1, hsplit, hz2]

private theorem evSwap12_lastVar {h : HoloGerm 1} (hh : h ∈ maxIdeal 1) :
    evSwap12 h hh (Weierstrass.WeierstrassPrep.lastVarGerm 1) = zCoord1 := by
  ext1
  change (↑(fun z : Cn 1 => (Weierstrass.WeierstrassPrep.lastVarGerm 1).repFn
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
      Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = zCoord1.1
  rw [← zCoord1.coe_repFn, Filter.Germ.coe_eq]
  have h1 : (Weierstrass.WeierstrassPrep.lastVarGerm 1).repFn =ᶠ[𝓝 (0 : Cn 2)]
      fun w => Weierstrass.WeierstrassPrep.lastCoord 1 w := by
    rw [Weierstrass.WeierstrassPrep.lastVarGerm]
    exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
  filter_upwards [(tendsto_evSwap12 hh).eventually h1, zCoord1_repFn_eventuallyEq] with z hz1 hz2
  have hlast : Weierstrass.WeierstrassPrep.lastCoord 1
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z)) =
      proj0Cn1 z := by
    simp [Weierstrass.WeierstrassPrep.lastCoord, Weierstrass.WeierstrassPrep.joinLast]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  rw [hz1, hlast, hz2]
  rfl

private theorem evSwap12_swap_embed {h : HoloGerm 1} (hh : h ∈ maxIdeal 1) (a : HoloGerm 1) :
    evSwap12 h hh (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
      (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a)) = a := by
  ext1
  rw [← a.coe_repFn]
  change (↑(fun z : Cn 1 =>
      (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
        (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a)).repFn
      (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) :
      Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑a.repFn
  rw [Filter.Germ.coe_eq]
  have h1 : (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
      (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a)).repFn =ᶠ[𝓝 (0 : Cn 2)]
      fun w => (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a).repFn (swap01 w) := by
    rw [← Filter.Germ.coe_eq]
    exact (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
      (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a)).coe_repFn
  have h2 : (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a).repFn =ᶠ[𝓝 (0 : Cn 2)]
      fun w => a.repFn (splitLeft 1 1 w) := by
    rw [← Filter.Germ.coe_eq]
    exact (Weierstrass.WeierstrassPrep.embedHoloGerm 1 a).coe_repFn
  have hswap_tend : Filter.Tendsto swap01 (𝓝 (0 : Cn 2)) (𝓝 (0 : Cn 2)) := by
    simpa only [map_zero] using (swap01.continuous.continuousAt (x := (0 : Cn 2))).tendsto
  have hcomp := (tendsto_evSwap12 hh).eventually (h1.and (hswap_tend.eventually h2))
  refine hcomp.mono fun z ⟨hz1, hz2⟩ => ?_
  dsimp only [Function.comp_apply] at hz1 hz2 ⊢
  have hcoord : splitLeft 1 1
      (swap01 (Weierstrass.WeierstrassPrep.joinLast (toCn1CLM_bn (h.repFn z)) (proj0Cn1 z))) = z := by
    apply Cn.ext; intro i; fin_cases i
    simp [splitLeft, Weierstrass.WeierstrassPrep.joinLast, proj0Cn1]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  rw [hz1, hz2, hcoord]

private def Holo1Wrap : Type := HoloGerm 1

private noncomputable instance : AddCommGroup Holo1Wrap := inferInstanceAs (AddCommGroup (HoloGerm 1))
private noncomputable instance : CommRing Holo1Wrap := inferInstanceAs (CommRing (HoloGerm 1))
private noncomputable instance : Nontrivial Holo1Wrap := inferInstanceAs (Nontrivial (HoloGerm 1))

theorem holoGerm_one_finrank_via_power {h : HoloGerm 1} (hh : h ∈ maxIdeal 1) (hh0 : h ≠ 0) :
    letI : Algebra (HoloGerm 1) (HoloGerm 1) := (evalHolo1AlgHom h hh).toRingHom.toAlgebra
    letI : Module (HoloGerm 1) (HoloGerm 1) := Algebra.toModule
    let μ := (ord (fun t : ℂ => h.repFn (t • (Cn.e (0 : Fin 1) : Cn 1)))).toNat
    1 ≤ μ ∧
    Module.Finite (HoloGerm 1) (HoloGerm 1) ∧
    Module.Free (HoloGerm 1) (HoloGerm 1) ∧
    Module.finrank (HoloGerm 1) (HoloGerm 1) = μ := by
  obtain ⟨r, u, hr_eq, hr_mem⟩ := holoGerm_one_factorization hh0
  have hr1 : 1 ≤ r := hr_mem.mpr hh
  have hu_eval0 : (u : HoloGerm 1).eval0 ≠ 0 := by
    have hu_unit : IsUnit (HoloGerm.eval0AlgHom 1 (u : HoloGerm 1)) :=
      u.isUnit.map (HoloGerm.eval0AlgHom 1).toRingHom
    exact hu_unit.ne_zero
  have hu_rep0 : (u : HoloGerm 1).repFn 0 ≠ 0 := by
    rwa [← (u : HoloGerm 1).eval0_eq_repFn_zero]
  have hh_rep_cn1 : h.repFn =ᶠ[𝓝 (0 : Cn 1)]
      fun z => (proj0Cn1 z) ^ r * (u : HoloGerm 1).repFn z := by
    have heq_mul := repFn_mul_eventuallyEq_bn (zCoord1 ^ r) (u : HoloGerm 1)
    have heq_pow := repFn_pow_eventuallyEq_bn zCoord1 r
    have hrep_h : h.repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ r * (u : HoloGerm 1)).repFn := by
      rw [hr_eq]
    filter_upwards [hrep_h, heq_mul, heq_pow, zCoord1_repFn_eventuallyEq] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    rfl
  have hh_rep_c : (fun t : ℂ => h.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => t ^ r * (u : HoloGerm 1).repFn (toCn1CLM_bn t) := by
    refine (tendsto_toCn1_bn.eventually hh_rep_cn1).mono fun t ht => ?_
    simpa [proj0_toCn1_bn] using ht
  let U_u : Set ℂ := toCn1CLM_bn ⁻¹' (u : HoloGerm 1).repDom
  have hU_u_open : IsOpen U_u := (u : HoloGerm 1).isOpen_repDom.preimage toCn1CLM_bn.continuous
  have h0U_u : (0 : ℂ) ∈ U_u := by
    show toCn1CLM_bn 0 ∈ (u : HoloGerm 1).repDom
    rw [map_zero]
    exact (u : HoloGerm 1).zero_mem_repDom
  have hu_diff_c : DifferentiableOn ℂ (fun t : ℂ => (u : HoloGerm 1).repFn (toCn1CLM_bn t)) U_u :=
    (u : HoloGerm 1).differentiableOn_repFn.comp toCn1CLM_bn.differentiable.differentiableOn
      fun _ ht => ht
  have hu_c0 : (u : HoloGerm 1).repFn (toCn1CLM_bn 0) ≠ 0 := by
    simpa [map_zero] using hu_rep0
  have hord_c : ord (fun t : ℂ => h.repFn (t • (Cn.e (0 : Fin 1) : Cn 1))) = (r : ℕ∞) := by
    have heq_congr : (fun t : ℂ => h.repFn (t • (Cn.e (0 : Fin 1) : Cn 1))) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => t ^ r * (u : HoloGerm 1).repFn (toCn1CLM_bn t) := hh_rep_c
    rw [ord_congr_complex heq_congr]
    exact ord_pow_mul_of_ne_zero hU_u_open h0U_u hu_diff_c hu_c0 r
  have hμ_eq : (ord (fun t : ℂ => h.repFn (t • (Cn.e (0 : Fin 1) : Cn 1)))).toNat = r := by
    rw [hord_c, ENat.toNat_natCast]
  let algW : Algebra (HoloGerm 1) Holo1Wrap := (evalHolo1AlgHom h hh).toRingHom.toAlgebra
  let v : Fin r → Holo1Wrap := fun j => (zCoord1 : HoloGerm 1) ^ (j : ℕ)
  have hv_li : LinearIndependent (HoloGerm 1) v := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne_all
    push Not at hne_all
    let S : Finset (Fin r) := Finset.univ.filter fun j => c j ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hne_all
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hfac : ∀ j : Fin r, ∃ k : ℕ, ∃ w : (HoloGerm 1)ˣ,
        (c j = 0 → k = 0 ∧ w = 1) ∧
        (c j ≠ 0 → c j = zCoord1 ^ k * (w : HoloGerm 1)) := by
      intro j
      by_cases hcj : c j = 0
      · exact ⟨0, 1, fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hcj h0⟩
      · obtain ⟨k, w, hw_eq, _⟩ := holoGerm_one_factorization hcj
        exact ⟨k, w, fun h0 => absurd h0 hcj, fun _ => hw_eq⟩
    choose k u_c _ hcu_eq using hfac
    let deg : Fin r → ℕ := fun j => r * k j + (j : ℕ)
    obtain ⟨j₀, hj₀_S, hj₀_min⟩ := Finset.exists_min_image S deg hS_ne
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_S).2
    let m₀ : ℕ := deg j₀
    have hstrict : ∀ j ∈ S, j ≠ j₀ → m₀ < deg j := by
      intro j hj hjj0
      have hle : m₀ ≤ deg j := hj₀_min j hj
      refine lt_of_le_of_ne hle fun heq => hjj0 ?_
      have hmod : deg j₀ % r = deg j % r := congrArg (· % r) heq
      dsimp [deg] at hmod
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt j₀.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact Fin.ext hmod.symm
    let factor : Fin r → HoloGerm 1 := fun j =>
      if hcj : c j = 0 then 0 else
        (u : HoloGerm 1) ^ k j * evalHolo1AlgHom h hh (u_c j : HoloGerm 1)
    have hterm_eq : ∀ j : Fin r,
        evalHolo1AlgHom h hh (c j) * zCoord1 ^ (j : ℕ) =
          zCoord1 ^ deg j * factor j := by
      intro j
      by_cases hcj : c j = 0
      · simp [hcj, factor]
      · have hcj_eq := hcu_eq j hcj
        calc
          evalHolo1AlgHom h hh (c j) * zCoord1 ^ (j : ℕ)
              = evalHolo1AlgHom h hh (zCoord1 ^ k j * (u_c j : HoloGerm 1)) * zCoord1 ^ (j : ℕ) := by
                  rw [hcj_eq]
          _ = ((evalHolo1AlgHom h hh zCoord1) ^ k j *
                evalHolo1AlgHom h hh (u_c j : HoloGerm 1)) * zCoord1 ^ (j : ℕ) := by
                  rw [map_mul, map_pow]
          _ = ((zCoord1 ^ r * (u : HoloGerm 1)) ^ k j *
                evalHolo1AlgHom h hh (u_c j : HoloGerm 1)) * zCoord1 ^ (j : ℕ) := by
                  have hpow_h : h ^ k j = (zCoord1 ^ r * (u : HoloGerm 1)) ^ k j := by rw [hr_eq]
                  rw [evalHolo1AlgHom_zCoord1, hpow_h]
          _ = zCoord1 ^ (r * k j + (j : ℕ)) *
                ((u : HoloGerm 1) ^ k j * evalHolo1AlgHom h hh (u_c j : HoloGerm 1)) := by
                  rw [mul_pow, ← pow_mul, pow_add]
                  ring
          _ = zCoord1 ^ deg j * factor j := by simp [factor, hcj, deg]
    have hsum_0 : ∑ j : Fin r, evalHolo1AlgHom h hh (c j) * zCoord1 ^ (j : ℕ) = 0 := by
      have hc' : (∑ j : Fin r, c j • v j : Holo1Wrap) = 0 := hc
      change ∑ j : Fin r, evalHolo1AlgHom h hh (c j) * zCoord1 ^ (j : ℕ) = 0 at hc'
      exact hc'
    have hsum_z : zCoord1 ^ m₀ *
        (factor j₀ + ∑ j ∈ S.erase j₀, zCoord1 ^ (deg j - m₀) * factor j) = 0 := by
      have hsplit : ∑ j : Fin r, zCoord1 ^ deg j * factor j =
          ∑ j ∈ S, zCoord1 ^ deg j * factor j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        have hcj : c j = 0 := by
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [factor, hcj]
      have hsub_sum : ∑ j ∈ S, zCoord1 ^ deg j * factor j =
          zCoord1 ^ m₀ * factor j₀ + ∑ j ∈ S.erase j₀, zCoord1 ^ deg j * factor j := by
        rw [← Finset.add_sum_erase S (fun j => zCoord1 ^ deg j * factor j) hj₀_S]
      have hsub_erase : ∑ j ∈ S.erase j₀, zCoord1 ^ deg j * factor j =
          zCoord1 ^ m₀ * ∑ j ∈ S.erase j₀, zCoord1 ^ (deg j - m₀) * factor j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjS := (Finset.mem_erase.mp hj).2
        have hjj0 := (Finset.mem_erase.mp hj).1
        have hlt := hstrict j hjS hjj0
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      calc
        zCoord1 ^ m₀ * (factor j₀ + ∑ j ∈ S.erase j₀, zCoord1 ^ (deg j - m₀) * factor j)
            = zCoord1 ^ m₀ * factor j₀ +
                zCoord1 ^ m₀ * ∑ j ∈ S.erase j₀, zCoord1 ^ (deg j - m₀) * factor j := by rw [mul_add]
        _ = zCoord1 ^ m₀ * factor j₀ + ∑ j ∈ S.erase j₀, zCoord1 ^ deg j * factor j := by
              rw [hsub_erase]
        _ = ∑ j ∈ S, zCoord1 ^ deg j * factor j := hsub_sum.symm
        _ = ∑ j : Fin r, zCoord1 ^ deg j * factor j := hsplit.symm
        _ = ∑ j : Fin r, evalHolo1AlgHom h hh (c j) * zCoord1 ^ (j : ℕ) := by
              refine Finset.sum_congr rfl fun j _ => (hterm_eq j).symm
        _ = 0 := hsum_0
    have hcancel : ∀ n : ℕ, ∀ A : HoloGerm 1, zCoord1 ^ n * A = 0 → A = 0 := by
      intro n
      induction n with
      | zero => intro A hA; simpa using hA
      | succ n ih =>
          intro A hA
          apply ih
          apply zCoord1_mul_left_cancel
          calc
            zCoord1 * (zCoord1 ^ n * A) = zCoord1 ^ (n + 1) * A := by
              rw [pow_succ]; ring
            _ = 0 := hA
            _ = zCoord1 * 0 := (mul_zero _).symm
    have hrem_zero := hcancel m₀ _ hsum_z
    have heval_sum : HoloGerm.eval0AlgHom 1
        (factor j₀ + ∑ j ∈ S.erase j₀, zCoord1 ^ (deg j - m₀) * factor j) = 0 := by
      rw [hrem_zero, map_zero]
    have hterm0 : ∀ j ∈ S.erase j₀,
        HoloGerm.eval0AlgHom 1 (zCoord1 ^ (deg j - m₀) * factor j) = 0 := by
      intro j hj
      have hlt := hstrict j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      have hpos : 0 < deg j - m₀ := Nat.sub_pos_of_lt hlt
      rw [map_mul, map_pow]
      have hz0 : HoloGerm.eval0AlgHom 1 zCoord1 = 0 := zCoord1_eval0
      rw [hz0, zero_pow hpos.ne', zero_mul]
    rw [map_add, map_sum, Finset.sum_eq_zero hterm0, add_zero] at heval_sum
    have hunit_j0 : IsUnit (factor j₀) := by
      dsimp only [factor]
      split_ifs with h_eq
      · exact absurd h_eq hj₀_ne
      · exact (u.isUnit.pow _).mul ((u_c j₀).isUnit.map (evalHolo1AlgHom h hh).toRingHom)
    exact (hunit_j0.map (HoloGerm.eval0AlgHom 1).toRingHom).ne_zero heval_sum
  have hv_sp : ⊤ ≤ Submodule.span (HoloGerm 1) (Set.range v) := by
    intro g _
    let g₀ : HoloGerm 1 := g
    let F : HoloGerm 2 :=
      Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
          (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h) -
        Weierstrass.WeierstrassPrep.embedHoloGerm 1 zCoord1
    have hF_tend : Filter.Tendsto (fun w : ℂ => Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)
        (𝓝 (0 : ℂ)) (𝓝 (0 : Cn 2)) := by
      have hcont : Continuous fun w : ℂ => joinLastCLM_bn 1 ((0 : Cn 1), w) :=
        (joinLastCLM_bn 1).continuous.comp (continuous_const.prodMk continuous_id)
      have hres := (hcont.continuousAt (x := (0 : ℂ))).tendsto
      change Filter.Tendsto (fun w : ℂ => Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)
        (𝓝 (0 : ℂ)) (𝓝 (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) (0 : ℂ))) at hres
      rwa [joinLast_zero_zero] at hres
    have hF_ev : (fun w : ℂ => F.repFn (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ => h.repFn (toCn1CLM_bn w) := by
      have h1 : F.repFn =ᶠ[𝓝 (0 : Cn 2)]
          fun z => (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
              (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h)).repFn z -
            (Weierstrass.WeierstrassPrep.embedHoloGerm 1 zCoord1).repFn z :=
        repFn_sub_eventuallyEq_bn _ _
      have h2 : (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
          (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h)).repFn =ᶠ[𝓝 (0 : Cn 2)]
          fun z => (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h).repFn (swap01 z) := by
        rw [← Filter.Germ.coe_eq]
        exact (Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
          (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h)).coe_repFn
      have h3 : (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h).repFn =ᶠ[𝓝 (0 : Cn 2)]
          fun z => h.repFn (splitLeft 1 1 z) := by
        rw [← Filter.Germ.coe_eq]
        exact (Weierstrass.WeierstrassPrep.embedHoloGerm 1 h).coe_repFn
      have h4 : (Weierstrass.WeierstrassPrep.embedHoloGerm 1 zCoord1).repFn =ᶠ[𝓝 (0 : Cn 2)]
          fun z => zCoord1.repFn (splitLeft 1 1 z) := by
        rw [← Filter.Germ.coe_eq]
        exact (Weierstrass.WeierstrassPrep.embedHoloGerm 1 zCoord1).coe_repFn
      have hswap_tend : Filter.Tendsto swap01 (𝓝 (0 : Cn 2)) (𝓝 (0 : Cn 2)) := by
        simpa only [map_zero] using (swap01.continuous.continuousAt (x := (0 : Cn 2))).tendsto
      have hz0 : zCoord1.repFn (0 : Cn 1) = 0 := by
        rw [← zCoord1.eval0_eq_repFn_zero]
        exact zCoord1_eval0
      filter_upwards [hF_tend.eventually (h1.and (h2.and h4)),
          (hswap_tend.comp hF_tend).eventually h3] with w ⟨hw1, hw2, hw4⟩ hw3
      dsimp only [Function.comp_apply] at hw3
      have hs1 : splitLeft 1 1 (swap01 (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)) =
          toCn1CLM_bn w := by
        apply Cn.ext; intro i; fin_cases i
        simp [splitLeft, Weierstrass.WeierstrassPrep.joinLast, toCn1CLM_bn, Cn.e]
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
      have hs0 : splitLeft 1 1 (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w) = 0 := by
        apply Cn.ext; intro i; fin_cases i
        simp [splitLeft, Weierstrass.WeierstrassPrep.joinLast]
      rw [hw1, hw2, hw3, hs1, hw4, hs0, hz0, sub_zero]
    let U_F : Set ℂ := (fun w : ℂ => Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w) ⁻¹' F.repDom
    have hU_F_open : IsOpen U_F := by
      have hc : Continuous fun w : ℂ => joinLastCLM_bn 1 ((0 : Cn 1), w) :=
        (joinLastCLM_bn 1).continuous.comp (continuous_const.prodMk continuous_id)
      exact F.isOpen_repDom.preimage hc
    have h0U_F : (0 : ℂ) ∈ U_F := by
      show Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) (0 : ℂ) ∈ F.repDom
      rw [joinLast_zero_zero]
      exact F.zero_mem_repDom
    have hF_diff : DifferentiableOn ℂ
        (fun w : ℂ => F.repFn (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)) U_F := by
      have hd : Differentiable ℂ fun w : ℂ => joinLastCLM_bn 1 ((0 : Cn 1), w) :=
        (joinLastCLM_bn 1).differentiable.comp ((differentiable_const (0 : Cn 1)).prodMk differentiable_id)
      exact F.differentiableOn_repFn.comp hd.differentiableOn fun _ hw => hw
    have hF_ord : ord (fun w : ℂ => F.repFn (Weierstrass.WeierstrassPrep.joinLast (0 : Cn 1) w)) =
        (r : ℕ∞) := by
      rw [ord_congr_complex hF_ev]
      exact hord_c
    have hF_reg : Weierstrass.WeierstrassPrep.IsRegularInLast F r :=
      iteratedDeriv_zero_and_ne_of_ord hU_F_open h0U_F hF_diff hF_ord
    obtain ⟨⟨q, rem⟩, ⟨hrem_deg, hdiv⟩, _⟩ :=
      Weierstrass.WeierstrassDiv.weierstrass_division
        (g := Weierstrass.WeierstrassPrep.comapCLEHoloGerm swap01
          (Weierstrass.WeierstrassPrep.embedHoloGerm 1 g₀)) hF_reg
    have hrem_nat : rem.natDegree < r := by
      by_cases hr0 : rem = 0
      · rw [hr0, Polynomial.natDegree_zero]
        omega
      · rw [Polynomial.degree_eq_natDegree hr0] at hrem_deg
        exact WithBot.coe_lt_coe.mp hrem_deg
    have hrem_sum : rem = ∑ j : Fin r, Polynomial.C (rem.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      conv_lhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow' rem hrem_nat, ← Fin.sum_univ_eq_sum_range]
    have hF_ev0 : evSwap12 h hh F = 0 := by
      dsimp [F]
      rw [map_sub, evSwap12_swap_embed, evSwap12_embed, evalHolo1AlgHom_zCoord1, sub_self]
    have hg_eq : g₀ = ∑ j : Fin r, evalHolo1AlgHom h hh (rem.coeff (j : ℕ)) * zCoord1 ^ (j : ℕ) := by
      have happ := congrArg (evSwap12 h hh) hdiv
      rw [evSwap12_swap_embed, map_add, map_mul, hF_ev0, mul_zero, zero_add] at happ
      rw [happ]
      conv_lhs => rw [hrem_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      have hC : Weierstrass.WeierstrassPrep.polyToHoloGerm 1 (Polynomial.C (rem.coeff (j : ℕ))) =
          Weierstrass.WeierstrassPrep.embedHoloGerm 1 (rem.coeff (j : ℕ)) :=
        Polynomial.eval₂_C _ _
      have hX : Weierstrass.WeierstrassPrep.polyToHoloGerm 1 Polynomial.X =
          Weierstrass.WeierstrassPrep.lastVarGerm 1 :=
        Polynomial.eval₂_X _ _
      rw [hC, hX, map_mul, map_pow, evSwap12_embed, evSwap12_lastVar]
    have hg_span : g ∈ Submodule.span (HoloGerm 1) (Set.range v) := by
      have hlin : (∑ j : Fin r, rem.coeff (j : ℕ) • v j : Holo1Wrap) = g := by
        change ∑ j : Fin r, evalHolo1AlgHom h hh (rem.coeff (j : ℕ)) * zCoord1 ^ (j : ℕ) = g₀
        exact hg_eq.symm
      rw [← hlin]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hg_span
  let b : Module.Basis (Fin r) (HoloGerm 1) Holo1Wrap := Module.Basis.mk hv_li hv_sp
  have hfinW : Module.Finite (HoloGerm 1) Holo1Wrap := Module.Finite.of_basis b
  have hfreeW : Module.Free (HoloGerm 1) Holo1Wrap := Module.Free.of_basis b
  have hrankW : Module.finrank (HoloGerm 1) Holo1Wrap = r := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let alg1 : Algebra (HoloGerm 1) (HoloGerm 1) := (evalHolo1AlgHom h hh).toRingHom.toAlgebra
  let mod1 : Module (HoloGerm 1) (HoloGerm 1) := Algebra.toModule
  let e_mod : Holo1Wrap ≃ₗ[HoloGerm 1] HoloGerm 1 :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin : Module.Finite (HoloGerm 1) (HoloGerm 1) := Module.Finite.equiv e_mod
  have hfree : Module.Free (HoloGerm 1) (HoloGerm 1) := Module.Free.of_equiv e_mod
  have hrank : Module.finrank (HoloGerm 1) (HoloGerm 1) = r := by
    rw [← e_mod.finrank_eq, hrankW]
  simpa only [hμ_eq] using And.intro hr1 (And.intro hfin (And.intro hfree hrank))

private noncomputable def eqDim1CLM_to (q : ℕ) (hq : q = 1) : Cn 1 →L[ℂ] Cn q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun j => z ⟨j.1, by omega⟩
      map_add' := fun _ _ => by apply Cn.ext; intro j; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro j; simp }

private noncomputable def eqDim1CLM_inv (q : ℕ) (hq : q = 1) : Cn q →L[ℂ] Cn 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Cn.mk fun i => w ⟨i.1, by omega⟩
      map_add' := fun _ _ => by apply Cn.ext; intro i; simp
      map_smul' := fun _ _ => by apply Cn.ext; intro i; simp }

private noncomputable def eqDim1CLE (q : ℕ) (hq : q = 1) : Cn 1 ≃L[ℂ] Cn q where
  toLinearEquiv :=
    { toFun := eqDim1CLM_to q hq
      invFun := eqDim1CLM_inv q hq
      map_add' := (eqDim1CLM_to q hq).map_add
      map_smul' := (eqDim1CLM_to q hq).map_smul
      left_inv := fun z => by
        apply Cn.ext; intro i; fin_cases i
        simp [eqDim1CLM_to, eqDim1CLM_inv]
      right_inv := fun w => by
        apply Cn.ext; intro j
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj0
        simp [eqDim1CLM_to, eqDim1CLM_inv] }
  continuous_toFun := (eqDim1CLM_to q hq).continuous
  continuous_invFun := (eqDim1CLM_inv q hq).continuous

private theorem projFirst_apply_lt {q n : ℕ} (z : Cn n) (i : Fin q) (hi : i.val < n) :
    projFirst q z i = z ⟨i.val, hi⟩ := by
  change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = z ⟨i.val, hi⟩
  dsimp only
  split_ifs
  rfl

private theorem eqDim1CLE_apply_zero (q : ℕ) (hq : q = 1) (z : Cn 1) :
    eqDim1CLE q hq z ⟨0, by omega⟩ = z 0 := rfl

private theorem eqDim1CLE_symm_apply_zero (q : ℕ) (hq : q = 1) (w : Cn q) :
    (eqDim1CLE q hq).symm w 0 = w ⟨0, by omega⟩ := rfl

private theorem tendsto_eqDim1_to (q : ℕ) (hq : q = 1) :
    Filter.Tendsto (eqDim1CLE q hq) (𝓝 (0 : Cn 1)) (𝓝 (0 : Cn q)) := by
  simpa only [map_zero] using ((eqDim1CLE q hq).continuous.continuousAt (x := (0 : Cn 1))).tendsto

private theorem tendsto_eqDim1_symm (q : ℕ) (hq : q = 1) :
    Filter.Tendsto (eqDim1CLE q hq).symm (𝓝 (0 : Cn q)) (𝓝 (0 : Cn 1)) := by
  simpa only [map_zero] using
    ((eqDim1CLE q hq).symm.continuous.continuousAt (x := (0 : Cn q))).tendsto

private noncomputable def eqDim1GermFun {q₁ q₂ : ℕ} (e : Cn q₁ ≃L[ℂ] Cn q₂) (g : HoloGerm q₂) : HoloGerm q₁ :=
  HoloGerm.ofHoloOn (fun z => g.repFn (e z))
    (g.isOpen_repDom.preimage e.continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp e.differentiable.differentiableOn fun _ hz => hz)

private theorem eqDim1GermFun_repFn {q₁ q₂ : ℕ} (e : Cn q₁ ≃L[ℂ] Cn q₂) (g : HoloGerm q₂) :
    (eqDim1GermFun e g).repFn =ᶠ[𝓝 (0 : Cn q₁)] fun z => g.repFn (e z) := by
  unfold eqDim1GermFun
  exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _

private noncomputable def eqDim1GermEquiv (q : ℕ) (hq : q = 1) : HoloGerm q ≃ₐ[ℂ] HoloGerm 1 where
  toFun := eqDim1GermFun (eqDim1CLE q hq)
  invFun := eqDim1GermFun (eqDim1CLE q hq).symm
  left_inv g := by
    ext1
    change (↑(fun w : Cn q => (eqDim1GermFun (eqDim1CLE q hq) g).repFn ((eqDim1CLE q hq).symm w)) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = g.1
    rw [← g.coe_repFn, Filter.Germ.coe_eq]
    have h1 := eqDim1GermFun_repFn (eqDim1CLE q hq) g
    refine ((tendsto_eqDim1_symm q hq).eventually h1).mono fun w hw => ?_
    dsimp only [Function.comp_apply] at hw ⊢
    rw [hw, (eqDim1CLE q hq).apply_symm_apply]
  right_inv f := by
    ext1
    change (↑(fun z : Cn 1 => (eqDim1GermFun (eqDim1CLE q hq).symm f).repFn (eqDim1CLE q hq z)) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = f.1
    rw [← f.coe_repFn, Filter.Germ.coe_eq]
    have h1 := eqDim1GermFun_repFn (eqDim1CLE q hq).symm f
    refine ((tendsto_eqDim1_to q hq).eventually h1).mono fun z hz => ?_
    dsimp only [Function.comp_apply] at hz ⊢
    rw [hz, (eqDim1CLE q hq).symm_apply_apply]
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn 1 => (g₁ * g₂).repFn (eqDim1CLE q hq z)) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => g₁.repFn (eqDim1CLE q hq z)) *
      ↑(fun z : Cn 1 => g₂.repFn (eqDim1CLE q hq z))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_eqDim1_to q hq).eventually (repFn_mul_eventuallyEq_bn g₁ g₂)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn 1 => (g₁ + g₂).repFn (eqDim1CLE q hq z)) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
      ↑(fun z : Cn 1 => g₁.repFn (eqDim1CLE q hq z)) +
      ↑(fun z : Cn 1 => g₂.repFn (eqDim1CLE q hq z))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_eqDim1_to q hq).eventually (repFn_add_eventuallyEq_bn g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn 1 => (algebraMap ℂ (HoloGerm q) c).repFn (eqDim1CLE q hq z)) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = ↑(fun _ : Cn 1 => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_eqDim1_to q hq).eventually (repFn_const_eventuallyEq_bn (n := q) c)

private theorem repFn_sum_eventuallyEq_bn {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using repFn_const_eventuallyEq_bn (n := n) 0
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      filter_upwards [repFn_add_eventuallyEq_bn (f a) (∑ i ∈ s, f i), ih] with z hz1 hz2
      rw [hz1, hz2, Finset.sum_insert has]

private theorem repFn_evalPolyHoloGerm_ev_bn {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n)
    (P : Polynomial (HoloGerm q)) :
    (Germs.PrimeParam.evalPolyHoloGerm hq ξ P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (Germs.PrimeParam.polyEvalAt P (projFirst q z)).eval (ξ.repFn z) := by
  change (Polynomial.eval₂ (Germs.PrimeParam.embedHoloGermUp hq).toRingHom ξ P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_sum_eventuallyEq_bn (Finset.range (P.natDegree + 1))
    (fun k => (Germs.PrimeParam.embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k)
  have hproj_tend : Filter.Tendsto (projFirst q : Cn n → Cn q) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
    simpa only [map_zero] using ((projFirst q).continuous.continuousAt (x := (0 : Cn n))).tendsto
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((Germs.PrimeParam.embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => ((P.coeff k).repFn (projFirst q z)) * (ξ.repFn z) ^ k := by
    intro k _
    have hmul := repFn_mul_eventuallyEq_bn (Germs.PrimeParam.embedHoloGermUp hq (P.coeff k)) (ξ ^ k)
    have hemb : (Germs.PrimeParam.embedHoloGermUp hq (P.coeff k)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) := by
      rw [← Filter.Germ.coe_eq]
      exact (Germs.PrimeParam.embedHoloGermUp hq (P.coeff k)).coe_repFn
    have hpow := repFn_pow_eventuallyEq_bn ξ k
    filter_upwards [hmul, hemb, hpow] with z hz1 hz2 hz3
    change (Germs.PrimeParam.embedHoloGermUp hq (P.coeff k) * ξ ^ k).repFn z = _
    rw [hz1, hz2, hz3]
  have hall : (∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ k ∈ Finset.range (P.natDegree + 1),
        ((Germs.PrimeParam.embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn z =
          (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k) := by
    have hind : ∀ s : Finset ℕ, (∀ k ∈ s,
        ((Germs.PrimeParam.embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => ((P.coeff k).repFn (projFirst q z)) * (ξ.repFn z) ^ k) →
        ∀ᶠ z in 𝓝 (0 : Cn n), ∀ k ∈ s,
          ((Germs.PrimeParam.embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn z =
            (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; exact Filter.Eventually.of_forall fun _ _ hk => by simp at hk
      | @insert a s has ih =>
          intro h_all
          have ha := h_all a (Finset.mem_insert_self a s)
          have hs := ih fun k hk => h_all k (Finset.mem_insert_of_mem hk)
          filter_upwards [ha, hs] with z hza hzs k hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hza
          · exact hzs k hk'
    exact hind _ hterm
  filter_upwards [hsum, hall] with z hzs hzk
  rw [hzs]
  dsimp only [Germs.PrimeParam.polyEvalAt]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hzk k hk, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem finite_of_algEquiv_base {R Q S : Type} [CommRing R] [CommRing Q] [CommRing S]
    (e : Q ≃+* R) (φQ : Q →+* S) (hfinQ : @Module.Finite Q S _ _ φQ.toAlgebra.toModule) :
    @Module.Finite R S _ _ (φQ.comp e.symm.toRingHom).toAlgebra.toModule := by
  let _ : Module Q S := φQ.toAlgebra.toModule
  let _ : Module R S := (φQ.comp e.symm.toRingHom).toAlgebra.toModule
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Q) (M := S)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hxQ : x ∈ Submodule.span Q (s : Set S) := by
    rw [hs]; trivial
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span R (s : Set S))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r y _ hy => ?_) hxQ
  have hr : (r • y : S) = (e r • y : S) := by
    change φQ r * y = φQ (e.symm (e r)) * y
    rw [e.symm_apply_apply]
  rw [hr]
  exact Submodule.smul_mem _ (e r) hy

private theorem ord_le_natDegree_of_primeParam {m : ℕ} {p : Ideal (HoloGerm m)}
    (hp : p.IsPrime) (D : Germs.PrimeParam.PrimeParamData p) (hDq_eq : D.q = 1) (hm1 : 1 ≤ m)
    {β' : ℂ → Cn m} (hβ' : IsCurveGermParam (idealZeroGerm D.p') β')
    {h₁ : HoloGerm 1} (hh₁ : h₁ ∈ maxIdeal 1) (hh₁_ne : h₁ ≠ 0)
    (hh₁_rep_c : (fun t : ℂ => h₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => (β' t) ⟨0, by omega⟩) :
    (ord (fun t : ℂ => h₁.repFn (t • (Cn.e (0 : Fin 1) : Cn 1)))).toNat ≤ D.P_prim.natDegree := by
  classical
  let p' : Ideal (HoloGerm m) := D.p'
  have hp' : p'.IsPrime := hp.comap _
  let e_q : HoloGerm D.q ≃ₐ[ℂ] HoloGerm 1 := eqDim1GermEquiv D.q hDq_eq
  let d : ℕ := D.P_prim.natDegree
  let μ : ℕ := (ord (fun t : ℂ => h₁.repFn (t • (Cn.e (0 : Fin 1) : Cn 1)))).toNat
  have hpow1 := holoGerm_one_finrank_via_power hh₁ hh₁_ne
  have hμ1 : 1 ≤ μ := hpow1.1
  obtain ⟨r₁, u₁, hr₁_eq, _⟩ := holoGerm_one_factorization hh₁_ne
  have hord₁ : ord (fun t : ℂ => h₁.repFn (toCn1CLM_bn t)) = (r₁ : ℕ∞) := by
    have hu₁_eval0 : (u₁ : HoloGerm 1).eval0 ≠ 0 :=
      (u₁.isUnit.map (HoloGerm.eval0AlgHom 1).toRingHom).ne_zero
    have hu₁_rep0 : (u₁ : HoloGerm 1).repFn 0 ≠ 0 := by
      rwa [← (u₁ : HoloGerm 1).eval0_eq_repFn_zero]
    have hh₁_rep_cn1 : h₁.repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => (proj0Cn1 z) ^ r₁ * (u₁ : HoloGerm 1).repFn z := by
      have hrep : h₁.repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ r₁ * (u₁ : HoloGerm 1)).repFn := by
        rw [hr₁_eq]
      filter_upwards [hrep, repFn_mul_eventuallyEq_bn (zCoord1 ^ r₁) (u₁ : HoloGerm 1),
        repFn_pow_eventuallyEq_bn zCoord1 r₁, zCoord1_repFn_eventuallyEq] with z h1 h2 h3 h4
      rw [h1, h2, h3, h4]; rfl
    have hh₁_rep_c' : (fun t : ℂ => h₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => t ^ r₁ * (u₁ : HoloGerm 1).repFn (toCn1CLM_bn t) := by
      refine (tendsto_toCn1_bn.eventually hh₁_rep_cn1).mono fun t ht => ?_
      simpa [proj0_toCn1_bn] using ht
    rw [ord_congr_complex hh₁_rep_c']
    let U_u₁ : Set ℂ := toCn1CLM_bn ⁻¹' (u₁ : HoloGerm 1).repDom
    have hU_u₁_open : IsOpen U_u₁ := (u₁ : HoloGerm 1).isOpen_repDom.preimage toCn1CLM_bn.continuous
    have h0U_u₁ : (0 : ℂ) ∈ U_u₁ := by
      show toCn1CLM_bn 0 ∈ (u₁ : HoloGerm 1).repDom
      rw [map_zero]; exact (u₁ : HoloGerm 1).zero_mem_repDom
    have hu₁_diff_c : DifferentiableOn ℂ (fun t => (u₁ : HoloGerm 1).repFn (toCn1CLM_bn t)) U_u₁ :=
      (u₁ : HoloGerm 1).differentiableOn_repFn.comp toCn1CLM_bn.differentiable.differentiableOn
        fun _ ht => ht
    have hu₁_c0 : (u₁ : HoloGerm 1).repFn (toCn1CLM_bn 0) ≠ 0 := by
      simpa [map_zero] using hu₁_rep0
    exact ord_pow_mul_of_ne_zero hU_u₁_open h0U_u₁ hu₁_diff_c hu₁_c0 r₁
  have hr₁_eq_μ : r₁ = μ := by
    have hμ' : μ = (ord (fun t : ℂ => h₁.repFn (toCn1CLM_bn t))).toNat := rfl
    rw [hμ', hord₁, ENat.toNat_natCast]
  subst hr₁_eq_μ
  let g_u : ℂ → ℂ := fun t => (u₁ : HoloGerm 1).repFn (toCn1CLM_bn t)
  have hg_u0 : g_u 0 ≠ 0 := by
    have hu₁_eval0 : (u₁ : HoloGerm 1).eval0 ≠ 0 :=
      (u₁.isUnit.map (HoloGerm.eval0AlgHom 1).toRingHom).ne_zero
    have hg0' : (u₁ : HoloGerm 1).repFn 0 ≠ 0 := by
      rwa [← (u₁ : HoloGerm 1).eval0_eq_repFn_zero]
    simpa [g_u, map_zero] using hg0'
  let U_u₁ : Set ℂ := toCn1CLM_bn ⁻¹' (u₁ : HoloGerm 1).repDom
  have hU_u₁_open : IsOpen U_u₁ := (u₁ : HoloGerm 1).isOpen_repDom.preimage toCn1CLM_bn.continuous
  have h0U_u₁ : (0 : ℂ) ∈ U_u₁ := by
    show toCn1CLM_bn 0 ∈ (u₁ : HoloGerm 1).repDom
    rw [map_zero]; exact (u₁ : HoloGerm 1).zero_mem_repDom
  have hg_u_diff : DifferentiableOn ℂ g_u U_u₁ :=
    (u₁ : HoloGerm 1).differentiableOn_repFn.comp toCn1CLM_bn.differentiable.differentiableOn
      fun _ ht => ht
  have hg_u_ana : AnalyticAt ℂ g_u 0 := hg_u_diff.analyticAt (hU_u₁_open.mem_nhds h0U_u₁)
  let c₀ : ℂ := Complex.exp (Complex.log (g_u 0) / (μ : ℂ))
  have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hμ_c_ne : (μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₀_pow : c₀ ^ μ = g_u 0 := by
    dsimp [c₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hμ_c_ne, Complex.exp_log hg_u0]
  let φ₀ : ℂ → ℂ := fun t => c₀ * Complex.exp (Complex.log (g_u t / g_u 0) / (μ : ℂ))
  let ψ : ℂ → ℂ := fun t => t * φ₀ t
  have hφ₀_ana : AnalyticAt ℂ φ₀ 0 := by
    have hdiv : AnalyticAt ℂ (fun t => g_u t / g_u 0) 0 :=
      hg_u_ana.div analyticAt_const hg_u0
    have hslit : g_u 0 / g_u 0 ∈ Complex.slitPlane := by
      rw [div_self hg_u0]; exact Complex.one_mem_slitPlane
    exact analyticAt_const.mul ((hdiv.clog hslit).div analyticAt_const hμ_c_ne).cexp
  have hψ_ana : AnalyticAt ℂ ψ 0 := analyticAt_id.mul hφ₀_ana
  have hφ₀_0 : φ₀ 0 = c₀ := by simp [φ₀, div_self hg_u0]
  have hψ_0 : ψ 0 = 0 := by simp [ψ]
  have hψ_deriv : HasDerivAt ψ c₀ 0 := by
    have hd := (hasDerivAt_id (0 : ℂ)).mul hφ₀_ana.differentiableAt.hasDerivAt
    change HasDerivAt (fun t : ℂ => t * φ₀ t) (1 * φ₀ 0 + 0 * deriv φ₀ 0) 0 at hd
    simpa [ψ, hφ₀_0] using hd
  let Lc₀ : ℂ ≃L[ℂ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z => c₀ * z
          invFun := fun z => c₀⁻¹ * z
          map_add' := fun x y => mul_add c₀ x y
          map_smul' := fun a x => by simp [smul_eq_mul]; ring
          left_inv := fun z => by simp [← mul_assoc, inv_mul_cancel₀ hc₀_ne]
          right_inv := fun z => by simp [← mul_assoc, mul_inv_cancel₀ hc₀_ne] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hψ_fderiv : HasFDerivAt ψ (Lc₀ : ℂ →L[ℂ] ℂ) 0 := by
    have hf := hψ_deriv.hasFDerivAt
    convert hf using 1
    ext
    simp [Lc₀, mul_comm]
  have hψ_cont : ContDiffAt ℂ 1 ψ 0 := hψ_ana.contDiffAt
  let eψ := hψ_cont.toOpenPartialHomeomorph ψ hψ_fderiv one_ne_zero
  have h0_src : (0 : ℂ) ∈ eψ.source :=
    hψ_cont.mem_toOpenPartialHomeomorph_source hψ_fderiv one_ne_zero
  obtain ⟨δ₁, hδ₁_pos, hδ₁_src⟩ := Metric.mem_nhds_iff.mp (eψ.open_source.mem_nhds h0_src)
  have hψ_pow_ev : (fun t : ℂ => ψ t ^ μ) =ᶠ[𝓝 (0 : ℂ)] fun t => t ^ μ * g_u t := by
    filter_upwards [hg_u_ana.continuousAt.eventually_ne hg_u0] with t hgt
    dsimp [ψ, φ₀]
    rw [mul_pow, mul_pow, hc₀_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hμ_c_ne,
      Complex.exp_log (div_ne_zero hgt hg_u0)]
    field_simp [hg_u0]
  have hγ_ev : (fun t : ℂ => (β' t) ⟨0, by omega⟩) =ᶠ[𝓝 (0 : ℂ)] fun t => ψ t ^ μ := by
    have hh₁_rep_cn1 : h₁.repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => (proj0Cn1 z) ^ μ * (u₁ : HoloGerm 1).repFn z := by
      have hrep : h₁.repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ μ * (u₁ : HoloGerm 1)).repFn := by
        rw [hr₁_eq]
      filter_upwards [hrep, repFn_mul_eventuallyEq_bn (zCoord1 ^ μ) (u₁ : HoloGerm 1),
        repFn_pow_eventuallyEq_bn zCoord1 μ, zCoord1_repFn_eventuallyEq] with z h1 h2 h3 h4
      rw [h1, h2, h3, h4]; rfl
    have hh₁_rep_c' : (fun t : ℂ => h₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => t ^ μ * g_u t := by
      refine (tendsto_toCn1_bn.eventually hh₁_rep_cn1).mono fun t ht => ?_
      simpa [proj0_toCn1_bn, g_u] using ht
    filter_upwards [hh₁_rep_c, hh₁_rep_c', hψ_pow_ev] with t ht1 ht2 ht3
    rw [← ht1, ht2, ht3]
  have hvan_beta : ∀ f : HoloGerm m, f ∈ p' →
      (fun t : ℂ => f.repFn (β' t)) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    intro f hf
    have h0 : comapCurve β' hβ'.1 hβ'.2.1 f =
        branchPullback hp' hβ' (Ideal.Quotient.mk p' f) := rfl
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero] at h0
    have hrep_cn1 : (fun z : Cn 1 => f.repFn (β' (proj0Cn1 z))) =ᶠ[𝓝 (0 : Cn 1)]
        fun _ => (0 : ℂ) := by
      rw [← Filter.Germ.coe_eq]
      exact congrArg (fun u : HoloGerm 1 => u.1) h0
    refine (tendsto_toCn1_bn.eventually hrep_cn1).mono fun t ht => ?_
    simpa [proj0_toCn1_bn] using ht
  have htβ' : Filter.Tendsto β' (𝓝 (0 : ℂ)) (𝓝 (0 : Cn m)) := by
    have hc := hβ'.1.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
    simpa only [hβ'.2.1] using hc.tendsto
  have hP_van : (fun t : ℂ =>
      (Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ D.P_prim).repFn (β' t)) =ᶠ[𝓝 (0 : ℂ)]
      fun _ => (0 : ℂ) :=
    hvan_beta _ D.hP_prim_mem
  have hP_ev : (fun t : ℂ =>
      (Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ D.P_prim).repFn (β' t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => (Germs.PrimeParam.polyEvalAt D.P_prim (projFirst D.q (β' t))).eval
        (D.ξ.repFn (β' t)) :=
    htβ'.eventually (repFn_evalPolyHoloGerm_ev_bn D.hq_le D.ξ D.P_prim)
  have hP_monic : (fun t : ℂ =>
      (D.P_prim.coeff d).repFn (projFirst D.q (β' t))) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℂ) := by
    have hP_coeff1 : D.P_prim.coeff d = (1 : HoloGerm D.q) := D.hP_prim_dist.monic
    have hproj_tend : Filter.Tendsto (projFirst D.q : Cn m → Cn D.q) (𝓝 (0 : Cn m)) (𝓝 (0 : Cn D.q)) := by
      simpa only [map_zero] using ((projFirst D.q).continuous.continuousAt (x := (0 : Cn m))).tendsto
    have h1 : (1 : HoloGerm D.q).repFn =ᶠ[𝓝 (0 : Cn D.q)] fun _ => (1 : ℂ) :=
      repFn_const_eventuallyEq_bn (n := D.q) 1
    rw [hP_coeff1]
    exact (hproj_tend.comp htβ').eventually h1
  have hQ_all : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ∀ j : Fin (m - D.q),
      D.δ.repFn (projFirst D.q (β' t)) * (β' t) ⟨D.q + j.1, by have := j.isLt; omega⟩ =
        (Germs.PrimeParam.polyEvalAt (D.Q_coord j) (projFirst D.q (β' t))).eval
          (D.ξ.repFn (β' t)) := by
    rw [Filter.eventually_all]
    intro j
    have hv : (fun t : ℂ =>
        (Germs.PrimeParam.embedHoloGermUp D.hq_le D.δ *
            Germs.PrimeParam.coordGerm m ⟨D.q + j.1, by have := j.isLt; omega⟩ -
          Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)).repFn (β' t)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => 0 := hvan_beta _ (D.hQ_coord_mem j)
    have hsub := htβ'.eventually (repFn_sub_eventuallyEq_bn
      (Germs.PrimeParam.embedHoloGermUp D.hq_le D.δ *
        Germs.PrimeParam.coordGerm m ⟨D.q + j.1, by have := j.isLt; omega⟩)
      (Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)))
    have hmul := htβ'.eventually (repFn_mul_eventuallyEq_bn
      (Germs.PrimeParam.embedHoloGermUp D.hq_le D.δ)
      (Germs.PrimeParam.coordGerm m ⟨D.q + j.1, by have := j.isLt; omega⟩))
    have hemb : (Germs.PrimeParam.embedHoloGermUp D.hq_le D.δ).repFn =ᶠ[𝓝 (0 : Cn m)]
        fun z => D.δ.repFn (projFirst D.q z) := by
      rw [← Filter.Germ.coe_eq]
      exact (Germs.PrimeParam.embedHoloGermUp D.hq_le D.δ).coe_repFn
    have hcoord : (Germs.PrimeParam.coordGerm m ⟨D.q + j.1, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 (0 : Cn m)]
        fun z : Cn m => z ⟨D.q + j.1, by have := j.isLt; omega⟩ := by
      rw [Germs.PrimeParam.coordGerm]
      exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
    have hevQ := htβ'.eventually (repFn_evalPolyHoloGerm_ev_bn D.hq_le D.ξ (D.Q_coord j))
    filter_upwards [hv, hsub, hmul, htβ'.eventually hemb, htβ'.eventually hcoord, hevQ] with
        t h1 h2 h3 h4 h5 h6
    rw [h2, h3, h4, h5, h6] at h1
    exact sub_eq_zero.mp h1
  have hdisc_ball : Metric.ball (0 : ℂ) (min δ₁ 1) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min hδ₁_pos one_pos)
  have hcomb_ev : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
      t ∈ Metric.ball (0 : ℂ) (min δ₁ 1) ∧
      (β' t) ⟨0, by omega⟩ = ψ t ^ μ ∧
      (Germs.PrimeParam.polyEvalAt D.P_prim (projFirst D.q (β' t))).eval (D.ξ.repFn (β' t)) = 0 ∧
      (D.P_prim.coeff d).repFn (projFirst D.q (β' t)) = 1 ∧
      ∀ j : Fin (m - D.q),
        D.δ.repFn (projFirst D.q (β' t)) * (β' t) ⟨D.q + j.1, by have := j.isLt; omega⟩ =
          (Germs.PrimeParam.polyEvalAt (D.Q_coord j) (projFirst D.q (β' t))).eval
            (D.ξ.repFn (β' t)) := by
    filter_upwards [hdisc_ball, hγ_ev, hP_van, hP_ev, hP_monic, hQ_all] with
        t ht_b ht_γ ht_Pv ht_Pe ht_m ht_Q
    exact ⟨ht_b, ht_γ, ht_Pe.symm.trans ht_Pv, ht_m, ht_Q⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hcomb_ev
  have hδ₂_src : Metric.ball (0 : ℂ) δ₂ ⊆ eψ.source := fun t ht =>
    hδ₁_src (Metric.ball_subset_ball (min_le_left _ _) (hδ₂ ht).1)
  have hδ₂_disc : Metric.ball (0 : ℂ) δ₂ ⊆ disc 1 := fun t ht =>
    Metric.ball_subset_ball (min_le_right _ _) (hδ₂ ht).1
  have himg_open : IsOpen (eψ '' Metric.ball (0 : ℂ) δ₂) :=
    eψ.isOpen_image_of_subset_source Metric.isOpen_ball hδ₂_src
  have h0_img : (0 : ℂ) ∈ eψ '' Metric.ball (0 : ℂ) δ₂ :=
    ⟨0, Metric.mem_ball_self hδ₂_pos, by change ψ 0 = 0; exact hψ_0⟩
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp (himg_open.mem_nhds h0_img)
  have hδ_ne1 : e_q D.δ ≠ 0 := fun h => D.hδ_ne (e_q.injective (h.trans (map_zero e_q).symm))
  obtain ⟨k_δ, u_δ, hδ_fac, _⟩ := holoGerm_one_factorization hδ_ne1
  have huδ_eval0 : (u_δ : HoloGerm 1).eval0 ≠ 0 :=
    (u_δ.isUnit.map (HoloGerm.eval0AlgHom 1).toRingHom).ne_zero
  have huδ_rep0 : (u_δ : HoloGerm 1).repFn 0 ≠ 0 := by
    rwa [← (u_δ : HoloGerm 1).eval0_eq_repFn_zero]
  let g_δ : ℂ → ℂ := fun t => (u_δ : HoloGerm 1).repFn (toCn1CLM_bn t)
  have hgδ_cont : ContinuousAt g_δ 0 :=
    ((u_δ : HoloGerm 1).differentiableOn_repFn.comp toCn1CLM_bn.differentiable.differentiableOn
      (fun _ ht => ht)).continuousOn.continuousAt
        (((u_δ : HoloGerm 1).isOpen_repDom.preimage toCn1CLM_bn.continuous).mem_nhds
          (by show toCn1CLM_bn 0 ∈ (u_δ : HoloGerm 1).repDom; rw [map_zero]; exact (u_δ : HoloGerm 1).zero_mem_repDom))
  have hgδ0 : g_δ 0 ≠ 0 := by simpa [g_δ, map_zero] using huδ_rep0
  have heq_δ_ev : (fun w : ℂ => D.δ.repFn (eqDim1CLE D.q hDq_eq (toCn1CLM_bn w))) =ᶠ[𝓝 (0 : ℂ)]
      fun w => w ^ k_δ * g_δ w := by
    have h1 : (e_q D.δ).repFn =ᶠ[𝓝 (0 : Cn 1)] fun z => D.δ.repFn (eqDim1CLE D.q hDq_eq z) :=
      eqDim1GermFun_repFn (eqDim1CLE D.q hDq_eq) D.δ
    have h2 : (e_q D.δ).repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ k_δ * (u_δ : HoloGerm 1)).repFn := by
      rw [hδ_fac]
    have h3 : (zCoord1 ^ k_δ * (u_δ : HoloGerm 1)).repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => (proj0Cn1 z) ^ k_δ * (u_δ : HoloGerm 1).repFn z := by
      filter_upwards [repFn_mul_eventuallyEq_bn (zCoord1 ^ k_δ) (u_δ : HoloGerm 1),
        repFn_pow_eventuallyEq_bn zCoord1 k_δ, zCoord1_repFn_eventuallyEq] with z ha hb hc
      rw [ha, hb, hc]; rfl
    refine (tendsto_toCn1_bn.eventually (h1.and (h2.and h3))).mono fun w ⟨hw1, hw2, hw3⟩ => ?_
    dsimp only [g_δ] at hw1 hw2 hw3 ⊢
    rw [← hw1, hw2, hw3, proj0_toCn1_bn]
  obtain ⟨ρ_δ, hρ_δ_pos, hρ_δ⟩ := Metric.mem_nhds_iff.mp
    (heq_δ_ev.and (hgδ_cont.eventually_ne hgδ0))
  let r₀ : ℝ := min (ε₁ / 2) (min (ρ_δ / 2) (1 / 2))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hε₁_pos) (lt_min (half_pos hρ_δ_pos) (by norm_num))
  have hr₀_lt_ε₁ : r₀ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
  have hr₀_lt_ρ : r₀ < ρ_δ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ_δ_pos)
  have hr₀_le_one : r₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let z'₀ : Cn D.q := eqDim1CLE D.q hDq_eq (toCn1CLM_bn ((r₀ : ℂ) ^ μ))
  have hδ_z'₀_ne : D.δ.repFn z'₀ ≠ 0 := by
    have hz0_ball : ((r₀ : ℂ) ^ μ) ∈ Metric.ball (0 : ℂ) ρ_δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact lt_of_le_of_lt (pow_le_of_le_one hr₀_pos.le hr₀_le_one (by omega : μ ≠ 0)) hr₀_lt_ρ
    obtain ⟨h_eq, h_ne⟩ := hρ_δ hz0_ball
    dsimp only at h_eq h_ne
    change D.δ.repFn (eqDim1CLE D.q hDq_eq (toCn1CLM_bn ((r₀ : ℂ) ^ μ))) ≠ 0
    rw [h_eq]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne'))) h_ne
  let ζ : Fin μ → ℂ := fun k =>
    (r₀ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (μ : ℂ))
  have hζ_mem : ∀ k : Fin μ, ζ k ∈ eψ '' Metric.ball (0 : ℂ) δ₂ := by
    intro k
    refine hε₁ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (μ : ℂ)) =
        ((2 * Real.pi * (k : ℝ) / (μ : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, harg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr₀_lt_ε₁
  choose t ht_mem ht_eq using hζ_mem
  have ht_ψ : ∀ k : Fin μ, ψ (t k) = ζ k := fun k => by
    simpa [eψ] using ht_eq k
  have ht_proj : ∀ k : Fin μ, projFirst D.q (β' (t k)) = z'₀ := by
    intro k
    have hβ_0 : (β' (t k)) ⟨0, by omega⟩ = (r₀ : ℂ) ^ μ := by
      rw [(hδ₂ (ht_mem k)).2.1, ht_ψ k]
      dsimp [ζ]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hmul_exp : (μ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (μ : ℂ)) =
          (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hμ_c_ne]
      rw [hmul_exp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    apply Cn.ext; intro j
    have hjlt : (j : ℕ) < D.q := j.isLt
    have hj_zero : (j : ℕ) = 0 := by omega
    have hj_eq : (⟨(j : ℕ), by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj_zero
    have hj_q : j = ⟨0, by omega⟩ := Fin.ext hj_zero
    rw [projFirst_apply_lt (β' (t k)) j (by omega), hj_eq, hβ_0, hj_q]
    dsimp [z'₀]
    rw [eqDim1CLE_apply_zero]
    simp [toCn1CLM_bn, Cn.e]
  let P_fiber : Polynomial ℂ := Germs.PrimeParam.polyEvalAt D.P_prim z'₀
  have hP_fiber_coeff : P_fiber.coeff d = 1 := by
    dsimp [P_fiber, Germs.PrimeParam.polyEvalAt, d]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single D.P_prim.natDegree]
    · simp only [↓reduceIte]
      have hm0 := (hδ₂ (ht_mem ⟨0, hμ1⟩)).2.2.2.1
      rwa [ht_proj ⟨0, hμ1⟩] at hm0
    · intro j _ hjd
      split_ifs with h_eq
      · exact absurd h_eq.symm hjd
      · rfl
    · intro h_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h_mem
  have hP_fiber_ne : P_fiber ≠ 0 := by
    intro h0
    have := congrArg (fun P : Polynomial ℂ => P.coeff d) h0
    rw [hP_fiber_coeff, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hP_fiber_deg : P_fiber.natDegree ≤ d := by
    dsimp [P_fiber, Germs.PrimeParam.polyEvalAt, d]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hroot : ∀ k : Fin μ, D.ξ.repFn (β' (t k)) ∈ P_fiber.roots.toFinset := by
    intro k
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_fiber_ne, Polynomial.IsRoot.def]
    have hp_k := (hδ₂ (ht_mem k)).2.2.1
    rwa [ht_proj k] at hp_k
  have hinj_root : Set.InjOn (fun k : Fin μ => D.ξ.repFn (β' (t k))) (Set.univ : Set (Fin μ)) := by
    intro k₁ _ k₂ _ heq_ξ
    have hβ_eq : β' (t k₁) = β' (t k₂) := by
      apply Cn.ext; intro i
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        have h1 : (β' (t k₁)) ⟨0, by omega⟩ = z'₀ ⟨0, by omega⟩ := by
          have h1' := congrArg (fun w : Cn D.q => w ⟨0, by omega⟩) (ht_proj k₁)
          rwa [projFirst_apply_lt (β' (t k₁)) ⟨0, by omega⟩ (by omega)] at h1'
        have h2 : (β' (t k₂)) ⟨0, by omega⟩ = z'₀ ⟨0, by omega⟩ := by
          have h2' := congrArg (fun w : Cn D.q => w ⟨0, by omega⟩) (ht_proj k₂)
          rwa [projFirst_apply_lt (β' (t k₂)) ⟨0, by omega⟩ (by omega)] at h2'
        exact h1.trans h2.symm
      · let j : Fin (m - D.q) := ⟨i.1 - D.q, by omega⟩
        have hi_j : i = ⟨D.q + j.1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hi_j]
        have hQ₁ := (hδ₂ (ht_mem k₁)).2.2.2.2 j
        have hQ₂ := (hδ₂ (ht_mem k₂)).2.2.2.2 j
        rw [ht_proj k₁] at hQ₁
        rw [ht_proj k₂] at hQ₂
        have hmul_eq : D.δ.repFn z'₀ * (β' (t k₁)) ⟨D.q + j.1, by have := j.isLt; omega⟩ =
            D.δ.repFn z'₀ * (β' (t k₂)) ⟨D.q + j.1, by have := j.isLt; omega⟩ := by
          dsimp only at heq_ξ
          rw [hQ₁, hQ₂, heq_ξ]
        exact mul_left_cancel₀ hδ_z'₀_ne hmul_eq
    have ht_eq' : t k₁ = t k₂ :=
      hβ'.2.2.1 (hδ₂_disc (ht_mem k₁)) (hδ₂_disc (ht_mem k₂)) hβ_eq
    have hζ_eq : ζ k₁ = ζ k₂ := by rw [← ht_ψ k₁, ← ht_ψ k₂, ht_eq']
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) / (μ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) / (μ : ℂ)) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne') hζ_eq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hdiff : ((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℂ) = (n * (μ : ℤ) : ℂ) := by
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((k₁.1 : ℂ) / (μ : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((k₂.1 : ℂ) / (μ : ℂ) + (n : ℂ)) := by
        calc
          _ = 2 * Real.pi * Complex.I * (k₁ : ℂ) / (μ : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * (k₂ : ℂ) / (μ : ℂ) + n * (2 * Real.pi * Complex.I) := hn
          _ = _ := by ring
      have h2 := mul_left_cancel₀ hpi h1
      have h3 : (k₁.1 : ℂ) = (k₂.1 : ℂ) + (n : ℂ) * (μ : ℂ) := by
        calc
          (k₁.1 : ℂ) = (μ : ℂ) * ((k₁.1 : ℂ) / (μ : ℂ)) := by field_simp [hμ_c_ne]
          _ = (μ : ℂ) * ((k₂.1 : ℂ) / (μ : ℂ) + (n : ℂ)) := by rw [h2]
          _ = (k₂.1 : ℂ) + (n : ℂ) * (μ : ℂ) := by field_simp [hμ_c_ne]
      push_cast
      rw [h3]
      ring
    have hdiff_z : (k₁.1 : ℤ) - (k₂.1 : ℤ) = n * (μ : ℤ) := by
      refine Int.cast_injective (α := ℂ) ?_
      push_cast
      exact hdiff
    have hn0 : n = 0 := by
      by_contra hne
      have hk₁_b : (0 : ℤ) ≤ k₁.1 ∧ (k₁.1 : ℤ) < μ := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr k₁.isLt⟩
      have hk₂_b : (0 : ℤ) ≤ k₂.1 ∧ (k₂.1 : ℤ) < μ := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr k₂.isLt⟩
      rcases lt_or_gt_of_ne hne with hn_neg | hn_pos
      · have : n ≤ -1 := by omega
        have : n * (μ : ℤ) ≤ -(μ : ℤ) := by nlinarith
        omega
      · have : 1 ≤ n := by omega
        have : (μ : ℤ) ≤ n * (μ : ℤ) := by nlinarith
        omega
    rw [hn0, zero_mul, sub_eq_zero] at hdiff_z
    exact Fin.ext (Int.ofNat.inj hdiff_z)
  have hcard_le : (Finset.univ : Finset (Fin μ)).card ≤ P_fiber.roots.toFinset.card :=
    Finset.card_le_card_of_injOn (fun k => D.ξ.repFn (β' (t k)))
      (fun k _ => hroot k) (by simpa using hinj_root)
  rw [Finset.card_fin] at hcard_le
  exact hcard_le.trans ((Multiset.toFinset_card_le _).trans (P_fiber.card_roots'.trans hP_fiber_deg))

private theorem length_coker_lt_top_of_finrank_eq
    {S' : Type} [CommRing S'] [Algebra ℂ S']
    (φ' : S' →ₐ[ℂ] HoloGerm 1) (hφ'_inj : Function.Injective φ')
    (ι₁ : HoloGerm 1 →ₐ[ℂ] S')
    {h₁ : HoloGerm 1} (hh₁ : h₁ ∈ maxIdeal 1) (hh₁_ne : h₁ ≠ 0)
    (hφ'_comp : ∀ g : HoloGerm 1, φ' (ι₁ g) = evalHolo1AlgHom h₁ hh₁ g)
    (hS'_fin : let _ : Algebra (HoloGerm 1) S' := ι₁.toRingHom.toAlgebra
      Module.Finite (HoloGerm 1) S')
    (hS'_free : let _ : Algebra (HoloGerm 1) S' := ι₁.toRingHom.toAlgebra
      Module.Free (HoloGerm 1) S')
    {μ : ℕ}
    (hfin_eq : let _ : Algebra (HoloGerm 1) S' := ι₁.toRingHom.toAlgebra
      Module.finrank (HoloGerm 1) S' = μ)
    (hT_all : let _ : Algebra (HoloGerm 1) Holo1Wrap := (evalHolo1AlgHom h₁ hh₁).toRingHom.toAlgebra
      Module.Finite (HoloGerm 1) Holo1Wrap ∧
      Module.Free (HoloGerm 1) Holo1Wrap ∧
      Module.finrank (HoloGerm 1) Holo1Wrap = μ)
    {A : Submodule ℂ (HoloGerm 1)} (hrange : A = φ'.toLinearMap.range) :
    Module.length ℂ (HoloGerm 1 ⧸ A) < ⊤ := by
  let algS : Algebra (HoloGerm 1) S' := ι₁.toRingHom.toAlgebra
  let modS : Module (HoloGerm 1) S' := Algebra.toModule
  let algT : Algebra (HoloGerm 1) Holo1Wrap := (evalHolo1AlgHom h₁ hh₁).toRingHom.toAlgebra
  let modT : Module (HoloGerm 1) Holo1Wrap := Algebra.toModule
  have hS_fin : Module.Finite (HoloGerm 1) S' := hS'_fin
  have hS_free : Module.Free (HoloGerm 1) S' := hS'_free
  have hT_fin : Module.Finite (HoloGerm 1) Holo1Wrap := hT_all.1
  have hT_free : Module.Free (HoloGerm 1) Holo1Wrap := hT_all.2.1
  let φ'_lin : S' →ₗ[HoloGerm 1] Holo1Wrap :=
    { toFun := fun x => φ' x
      map_add' := fun x y => map_add φ' x y
      map_smul' := fun c x => by
        change φ' (ι₁ c * x) = evalHolo1AlgHom h₁ hh₁ c * φ' x
        rw [map_mul, hφ'_comp] }
  let bS : Module.Basis (Fin μ) (HoloGerm 1) S' :=
    Module.finBasisOfFinrankEq (HoloGerm 1) S' hfin_eq
  let bT : Module.Basis (Fin μ) (HoloGerm 1) Holo1Wrap :=
    Module.finBasisOfFinrankEq (HoloGerm 1) Holo1Wrap hT_all.2.2
  let M : Matrix (Fin μ) (Fin μ) (HoloGerm 1) := LinearMap.toMatrix bS bT φ'_lin
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : S' := bS.repr.symm (Finsupp.equivFunOnFinite.symm v)
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv_ne
      have hx_eq : bS.repr x = 0 := by rw [hx0, map_zero]
      ext i
      have hi : (Finsupp.equivFunOnFinite (bS.repr x)) i = 0 := by
        rw [hx_eq]
        rfl
      simpa [x] using hi
    have hφx0 : φ'_lin x = 0 := by
      apply bT.repr.injective
      apply Finsupp.ext; intro i
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← LinearMap.toMatrix_mulVec_repr bS bT φ'_lin x]
      have hrepr : ⇑(bS.repr x) = v := by
        funext j
        dsimp [x]
        simp
      rw [hrepr, hMv, Pi.zero_apply]
    exact hx_ne (hφ'_inj (hφx0.trans (map_zero φ').symm))
  let Δ : HoloGerm 1 := M.det
  let Δ' : HoloGerm 1 := evalHolo1AlgHom h₁ hh₁ Δ
  have hΔ'_ne : Δ' ≠ 0 := by
    obtain ⟨k_Δ, u_Δ, hΔ_fac, _⟩ := holoGerm_one_factorization hdet_ne
    have hΔ_fac' : Δ = zCoord1 ^ k_Δ * (u_Δ : HoloGerm 1) := hΔ_fac
    have hΔ'_eq : Δ' = h₁ ^ k_Δ * evalHolo1AlgHom h₁ hh₁ (u_Δ : HoloGerm 1) := by
      dsimp [Δ']
      rw [hΔ_fac', map_mul, map_pow, evalHolo1AlgHom_zCoord1]
    rw [hΔ'_eq]
    exact mul_ne_zero (pow_ne_zero _ hh₁_ne)
      (u_Δ.isUnit.map (evalHolo1AlgHom h₁ hh₁).toRingHom).ne_zero
  obtain ⟨K, v_Δ, hv_fac, _⟩ := holoGerm_one_factorization hΔ'_ne
  have hspan_le : (Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1))).restrictScalars ℂ ≤ A := by
    rw [hrange]
    intro g hg
    have hg_span : g ∈ Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1)) := hg
    obtain ⟨q_g, rfl⟩ := Ideal.mem_span_singleton.mp hg_span
    let v_inv : HoloGerm 1 := ((v_Δ⁻¹ : (HoloGerm 1)ˣ) : HoloGerm 1)
    let y : Holo1Wrap := v_inv * q_g
    let w : Fin μ → HoloGerm 1 := Matrix.mulVec M.adjugate (fun i => bT.repr y i)
    let x : S' := ∑ j : Fin μ, w j • bS j
    have hφx_eq : φ'_lin x = Δ • y := by
      apply bT.repr.injective
      apply Finsupp.ext; intro i
      rw [← LinearMap.toMatrix_mulVec_repr bS bT φ'_lin x]
      have hrepr_x : ⇑(bS.repr x) = w := by
        funext j
        dsimp [x]
        rw [map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, bS.repr_self, Finsupp.single_apply]
        simp
      rw [hrepr_x]
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, map_smul, Finsupp.coe_smul]
      rfl
    refine ⟨x, ?_⟩
    have hmul_g : zCoord1 ^ K * q_g = Δ' * (v_inv * q_g) := by
      have hv_mul : (v_Δ : HoloGerm 1) * v_inv = 1 := v_Δ.mul_inv
      calc
        zCoord1 ^ K * q_g = zCoord1 ^ K * (1 * q_g) := by rw [one_mul]
        _ = zCoord1 ^ K * (((v_Δ : HoloGerm 1) * v_inv) * q_g) := by rw [hv_mul]
        _ = (zCoord1 ^ K * (v_Δ : HoloGerm 1)) * (v_inv * q_g) := by ring
        _ = Δ' * (v_inv * q_g) := by rw [← hv_fac]
    have hφx' : φ' x = Δ' * (v_inv * q_g) := by
      change φ'_lin x = Δ • y at hφx_eq
      exact hφx_eq
    exact hφx'.trans hmul_g.symm
  let J_K : Submodule ℂ (HoloGerm 1) :=
    (Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1))).restrictScalars ℂ
  let f_quot : (HoloGerm 1 ⧸ J_K) →ₗ[ℂ] (HoloGerm 1 ⧸ A) :=
    Submodule.liftQ J_K A.mkQ fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr (hspan_le hx)
  have hf_surj : Function.Surjective f_quot := by
    intro y
    obtain ⟨g, rfl⟩ := A.mkQ_surjective y
    exact ⟨J_K.mkQ g, rfl⟩
  have hlen_le : Module.length ℂ (HoloGerm 1 ⧸ A) ≤ Module.length ℂ (HoloGerm 1 ⧸ J_K) :=
    Module.length_le_of_surjective f_quot hf_surj
  let T_K : HoloGerm 1 →ₗ[ℂ] (HoloGerm 1 ⧸ Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1))) :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1)))).toLinearMap
  have hT_K_surj : Function.Surjective T_K := Ideal.Quotient.mk_surjective
  have hker_K : LinearMap.ker T_K = J_K := by
    ext g
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1))) g = 0 ↔ g ∈ J_K
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  let e_K : (HoloGerm 1 ⧸ J_K) ≃ₗ[ℂ]
      (HoloGerm 1 ⧸ Ideal.span ({zCoord1 ^ K} : Set (HoloGerm 1))) :=
    (Submodule.quotEquivOfEq J_K (LinearMap.ker T_K) hker_K.symm).trans
      (LinearMap.quotKerEquivOfSurjective T_K hT_K_surj)
  have hlen_K : Module.length ℂ (HoloGerm 1 ⧸ J_K) = (K : ℕ∞) := by
    rw [e_K.length_eq, Module.length_eq_rank ℂ]
    exact idealMult_span_zCoord_pow K
  exact lt_of_le_of_lt (hlen_le.trans_eq hlen_K) (ENat.natCast_lt_top K)

theorem finite_coker_branchPullback {m : ℕ} {p : Ideal (HoloGerm m)} (hp : p.IsPrime)
    (hpdim : (idealZeroGerm p).IsVarietyGerm 1)
    {β : ℂ → Cn m} (hβ : IsCurveGermParam (idealZeroGerm p) β) :
    Module.length ℂ (HoloGerm 1 ⧸ (branchPullback hp hβ).toLinearMap.range) < ⊤ := by
  classical
  have hm1 : 1 ≤ m := hpdim.le_ambient
  obtain ⟨D⟩ := Germs.PrimeParam.prime_ideal_parametrization hp
  have hDq_eq : D.q = 1 :=
    WithBot.coe_injective ((Germs.SmoothLocus.dimWithBot_idealZeroGerm_of_primeParam hp D).symm.trans hpdim.2)
  let p' : Ideal (HoloGerm m) := D.p'
  have hp' : p'.IsPrime := hp.comap _
  let β' : ℂ → Cn m := fun t => D.A (β t)
  have hβ' : IsCurveGermParam (idealZeroGerm p') β' := by
    obtain ⟨hdiff, h0, hinj, X, hXC, hsub, ⟨W, hWo, h0W, hWsub⟩, inv, hinv_cont, hinv_left⟩ := hβ
    refine ⟨D.A.differentiable.comp_differentiableOn hdiff, ?_, ?_,
      D.A '' X, ?_, ?_, ⟨D.A.symm ⁻¹' W, hWo.preimage D.A.symm.continuous, ?_, ?_⟩,
      fun z => inv (D.A.symm z), ?_, ?_⟩
    · simp [β', h0]
    · intro t₁ ht₁ t₂ ht₂ heq
      exact hinj ht₁ ht₂ (D.A.injective heq)
    · rw [← SetGerm.mapCLE_ofSet D.A X, hXC,
        ← Germs.RuckertNullstellensatz.idealZeroGerm_comap_comapCLE D.A p]
      rfl
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨β t, hsub ⟨t, ht, rfl⟩, rfl⟩
    · simpa [Set.mem_preimage] using h0W
    · rintro z ⟨⟨x, hx, rfl⟩, hzW⟩
      have hxW : x ∈ X ∩ W := ⟨hx, by simpa [Set.mem_preimage] using hzW⟩
      obtain ⟨t, ht, htx⟩ := hWsub hxW
      exact ⟨t, ht, by simp [β', htx]⟩
    · refine hinv_cont.comp D.A.symm.continuous.continuousOn ?_
      rintro z ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [β']⟩
    · intro t ht
      simpa [β'] using hinv_left t ht
  have hrange_eq : (branchPullback hp hβ).toLinearMap.range =
      (branchPullback hp' hβ').toLinearMap.range := by
    have hcomap_rel : ∀ g : HoloGerm m,
        comapCurve β' hβ'.1 hβ'.2.1 g =
          comapCurve β hβ.1 hβ.2.1 (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g) := by
      intro g
      ext1
      change (↑(fun z : Cn 1 => g.repFn (β' (proj0Cn1 z))) : Filter.Germ (𝓝 (0 : Cn 1)) ℂ) =
        ↑(fun z : Cn 1 => (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g).repFn (β (proj0Cn1 z)))
      rw [Filter.Germ.coe_eq]
      have hg_ev : (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g).repFn =ᶠ[𝓝 (0 : Cn m)]
          fun w => g.repFn (D.A w) := by
        rw [← Filter.Germ.coe_eq]
        exact (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g).coe_repFn
      refine ((tendsto_beta_proj0 β hβ.1 hβ.2.1).eventually hg_ev).mono fun z hz => ?_
      dsimp only [Function.comp_apply] at hz ⊢
      rw [hz]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk p' ((Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A).symm g), ?_⟩
      change comapCurve β' hβ'.1 hβ'.2.1 ((Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A).symm g) =
        comapCurve β hβ.1 hβ.2.1 g
      rw [hcomap_rel, AlgEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk p (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g), ?_⟩
      change comapCurve β hβ.1 hβ.2.1 (Weierstrass.WeierstrassPrep.comapCLEHoloGerm D.A g) =
        comapCurve β' hβ'.1 hβ'.2.1 g
      exact (hcomap_rel g).symm
  let e_q : HoloGerm D.q ≃ₐ[ℂ] HoloGerm 1 := eqDim1GermEquiv D.q hDq_eq
  let ι₁ : HoloGerm 1 →ₐ[ℂ] (HoloGerm m ⧸ p') :=
    (Ideal.Quotient.mkₐ ℂ p').comp
      ((Germs.PrimeParam.embedHoloGermUp D.hq_le).comp e_q.symm.toAlgHom)
  let φ' : (HoloGerm m ⧸ p') →ₐ[ℂ] HoloGerm 1 := branchPullback hp' hβ'
  have hφ'_inj : Function.Injective φ' := branchPullback_injective hp' hβ'
  let h₁ : HoloGerm 1 := φ' (ι₁ zCoord1)
  have hcomap_mem_max : ∀ g : HoloGerm m, g ∈ maxIdeal m →
      comapCurve β' hβ'.1 hβ'.2.1 g ∈ maxIdeal 1 := by
    intro g hg
    rw [mem_maxIdeal_iff] at hg ⊢
    rw [HoloGerm.eval0_eq_repFn_zero]
    have hrep : (comapCurve β' hβ'.1 hβ'.2.1 g).repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => g.repFn (β' (proj0Cn1 z)) := by
      rw [← Filter.Germ.coe_eq, (comapCurve β' hβ'.1 hβ'.2.1 g).coe_repFn]
      rfl
    rw [hrep.eq_of_nhds]
    simp only [map_zero, hβ'.2.1]
    rwa [← g.eval0_eq_repFn_zero]
  have hh₁ : h₁ ∈ maxIdeal 1 := by
    apply hcomap_mem_max
    rw [mem_maxIdeal_iff]
    change (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).eval0 = 0
    rw [HoloGerm.eval0_eq_repFn_zero]
    have h1 : (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).repFn =ᶠ[𝓝 (0 : Cn m)]
        fun z => (e_q.symm zCoord1).repFn (projFirst D.q z) := by
      rw [← Filter.Germ.coe_eq]
      exact (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).coe_repFn
    have h2 : (e_q.symm zCoord1).repFn =ᶠ[𝓝 (0 : Cn D.q)]
        fun w => zCoord1.repFn ((eqDim1CLE D.q hDq_eq).symm w) :=
      eqDim1GermFun_repFn (eqDim1CLE D.q hDq_eq).symm zCoord1
    rw [h1.eq_of_nhds, map_zero, h2.eq_of_nhds, map_zero, ← zCoord1.eval0_eq_repFn_zero]
    exact zCoord1_eval0
  have hι₁_inj : Function.Injective ι₁ := by
    have h1 : Function.Injective ((Ideal.Quotient.mk p').comp (Germs.PrimeParam.embedHoloGermUp D.hq_le).toRingHom) :=
      D.inj_base
    exact h1.comp e_q.symm.injective
  have hh₁_ne : h₁ ≠ 0 := by
    intro h0
    apply zCoord1_ne_zero
    exact hι₁_inj (hφ'_inj (by simpa [h₁] using h0))
  have hh₁_rep_c : (fun t : ℂ => h₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ => (β' t) ⟨0, by omega⟩ := by
    have h_ev1 : h₁.repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).repFn (β' (proj0Cn1 z)) := by
      have h₁_def : h₁ = comapCurve β' hβ'.1 hβ'.2.1
          (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)) := rfl
      rw [h₁_def, ← Filter.Germ.coe_eq,
        (comapCurve β' hβ'.1 hβ'.2.1 (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1))).coe_repFn]
      rfl
    have h_ev2 : (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).repFn =ᶠ[𝓝 (0 : Cn m)]
        fun w => (e_q.symm zCoord1).repFn (projFirst D.q w) := by
      rw [← Filter.Germ.coe_eq]
      exact (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm zCoord1)).coe_repFn
    have h_ev3 : (e_q.symm zCoord1).repFn =ᶠ[𝓝 (0 : Cn D.q)]
        fun u => zCoord1.repFn ((eqDim1CLE D.q hDq_eq).symm u) :=
      eqDim1GermFun_repFn (eqDim1CLE D.q hDq_eq).symm zCoord1
    have htβ' : Filter.Tendsto (fun t : ℂ => β' t) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn m)) := by
      have hc := hβ'.1.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
      simpa only [hβ'.2.1] using hc.tendsto
    have hproj_tend : Filter.Tendsto (projFirst D.q : Cn m → Cn D.q) (𝓝 (0 : Cn m)) (𝓝 (0 : Cn D.q)) := by
      simpa only [map_zero] using ((projFirst D.q).continuous.continuousAt (x := (0 : Cn m))).tendsto
    have hsymm_tend : Filter.Tendsto (eqDim1CLE D.q hDq_eq).symm (𝓝 (0 : Cn D.q)) (𝓝 (0 : Cn 1)) :=
      tendsto_eqDim1_symm D.q hDq_eq
    filter_upwards [tendsto_toCn1_bn.eventually h_ev1,
        htβ'.eventually h_ev2,
        (hproj_tend.comp htβ').eventually h_ev3,
        (hsymm_tend.comp (hproj_tend.comp htβ')).eventually zCoord1_repFn_eventuallyEq] with
        t ht1 ht2 ht3 ht4
    dsimp only [Function.comp_apply] at ht2 ht3 ht4
    rw [ht1, proj0_toCn1_bn, ht2, ht3, ht4]
    change (eqDim1CLE D.q hDq_eq).symm (projFirst D.q (β' t)) 0 = (β' t) ⟨0, by omega⟩
    rw [eqDim1CLE_symm_apply_zero, projFirst_apply_lt]
  have hφ'_comp : ∀ g : HoloGerm 1, φ' (ι₁ g) = evalHolo1AlgHom h₁ hh₁ g := by
    intro g
    ext1
    change (↑(fun z : Cn 1 =>
        (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm g)).repFn (β' (proj0Cn1 z))) :
        Filter.Germ (𝓝 (0 : Cn 1)) ℂ) = (evalHolo1AlgHom h₁ hh₁ g).1
    rw [← (evalHolo1AlgHom h₁ hh₁ g).coe_repFn, Filter.Germ.coe_eq]
    have h_ev2 : (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm g)).repFn =ᶠ[𝓝 (0 : Cn m)]
        fun w => (e_q.symm g).repFn (projFirst D.q w) := by
      rw [← Filter.Germ.coe_eq]
      exact (Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm g)).coe_repFn
    have h_ev3 : (e_q.symm g).repFn =ᶠ[𝓝 (0 : Cn D.q)]
        fun u => g.repFn ((eqDim1CLE D.q hDq_eq).symm u) :=
      eqDim1GermFun_repFn (eqDim1CLE D.q hDq_eq).symm g
    have h_ev4 : (evalHolo1AlgHom h₁ hh₁ g).repFn =ᶠ[𝓝 (0 : Cn 1)]
        fun z => g.repFn (toCn1CLM_bn (h₁.repFn z)) := by
      rw [← Filter.Germ.coe_eq]
      exact (evalHolo1AlgHom h₁ hh₁ g).coe_repFn
    have hproj_tend : Filter.Tendsto (projFirst D.q : Cn m → Cn D.q) (𝓝 (0 : Cn m)) (𝓝 (0 : Cn D.q)) := by
      simpa only [map_zero] using ((projFirst D.q).continuous.continuousAt (x := (0 : Cn m))).tendsto
    have hproj0_tend : Filter.Tendsto (proj0Cn1 : Cn 1 → ℂ) (𝓝 (0 : Cn 1)) (𝓝 (0 : ℂ)) := by
      simpa only [map_zero] using (proj0Cn1.continuous.continuousAt (x := (0 : Cn 1))).tendsto
    have h_ev5 : (fun z : Cn 1 => h₁.repFn z) =ᶠ[𝓝 (0 : Cn 1)]
        fun z => (β' (proj0Cn1 z)) ⟨0, by omega⟩ := by
      refine (hproj0_tend.eventually hh₁_rep_c).mono fun z hz => ?_
      dsimp only [Function.comp_apply] at hz ⊢
      rw [← hz, toCn1_proj0_bn]
    filter_upwards [(tendsto_beta_proj0 β' hβ'.1 hβ'.2.1).eventually h_ev2,
        (hproj_tend.comp (tendsto_beta_proj0 β' hβ'.1 hβ'.2.1)).eventually h_ev3,
        h_ev4, h_ev5] with z hz2 hz3 hz4 hz5
    dsimp only [Function.comp_apply] at hz2 hz3 ⊢
    have hcoord_eq : (eqDim1CLE D.q hDq_eq).symm (projFirst D.q (β' (proj0Cn1 z))) =
        toCn1CLM_bn (h₁.repFn z) := by
      apply Cn.ext; intro i; fin_cases i
      change ((eqDim1CLE D.q hDq_eq).symm (projFirst D.q (β' (proj0Cn1 z)))) 0 =
        (toCn1CLM_bn (h₁.repFn z)) 0
      rw [hz5, eqDim1CLE_symm_apply_zero, projFirst_apply_lt (hi := by omega)]
      simp [toCn1CLM_bn, Cn.e]
    rw [hz2, hz3, hcoord_eq, ← hz4]
  let S' : Type := HoloGerm m ⧸ p'
  let algS : Algebra (HoloGerm 1) S' := ι₁.toRingHom.toAlgebra
  let modS : Module (HoloGerm 1) S' := Algebra.toModule
  have hS'_dom : IsDomain S' := Ideal.Quotient.isDomain p'
  have hS'_fin : Module.Finite (HoloGerm 1) S' :=
    finite_of_algEquiv_base e_q.toRingEquiv
      ((Ideal.Quotient.mk p').comp (Germs.PrimeParam.embedHoloGermUp D.hq_le).toRingHom)
      D.finite_base
  have hS'_tf : Module.IsTorsionFree (HoloGerm 1) S' := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    have hmul : ι₁ a * x = 0 := hax
    rcases mul_eq_zero.mp hmul with ha | hx
    · left
      exact hι₁_inj (ha.trans (map_zero ι₁).symm)
    · exact Or.inr hx
  have : IsPrincipalIdealRing (HoloGerm 1) := isPrincipalIdealRing_holoGerm_one
  have hS'_free : Module.Free (HoloGerm 1) S' := Module.free_of_finite_type_torsion_free'
  let ν : ℕ := Module.finrank (HoloGerm 1) S'
  let algT : Algebra (HoloGerm 1) Holo1Wrap := (evalHolo1AlgHom h₁ hh₁).toRingHom.toAlgebra
  let modT : Module (HoloGerm 1) Holo1Wrap := Algebra.toModule
  let μ : ℕ := (ord (fun t : ℂ => h₁.repFn (t • (Cn.e (0 : Fin 1) : Cn 1)))).toNat
  have hpow1 := holoGerm_one_finrank_via_power hh₁ hh₁_ne
  have hμ1 : 1 ≤ μ := hpow1.1
  have hT_all : Module.Finite (HoloGerm 1) Holo1Wrap ∧
      Module.Free (HoloGerm 1) Holo1Wrap ∧
      Module.finrank (HoloGerm 1) Holo1Wrap = μ := by
    let alg1 : Algebra (HoloGerm 1) (HoloGerm 1) := (evalHolo1AlgHom h₁ hh₁).toRingHom.toAlgebra
    let mod1 : Module (HoloGerm 1) (HoloGerm 1) := Algebra.toModule
    have hfin1 : Module.Finite (HoloGerm 1) (HoloGerm 1) := hpow1.2.1
    have hfree1 : Module.Free (HoloGerm 1) (HoloGerm 1) := hpow1.2.2.1
    have hrank1 : Module.finrank (HoloGerm 1) (HoloGerm 1) = μ := hpow1.2.2.2
    let eT : HoloGerm 1 ≃ₗ[HoloGerm 1] Holo1Wrap :=
      { toFun := fun x => x
        invFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨Module.Finite.equiv eT, Module.Free.of_equiv eT, by rw [← eT.finrank_eq, hrank1]⟩
  have hT_fin : Module.Finite (HoloGerm 1) Holo1Wrap := hT_all.1
  have hT_free : Module.Free (HoloGerm 1) Holo1Wrap := hT_all.2.1
  have hT_rank : Module.finrank (HoloGerm 1) Holo1Wrap = μ := hT_all.2.2
  let φ'_lin : S' →ₗ[HoloGerm 1] Holo1Wrap :=
    { toFun := fun x => φ' x
      map_add' := fun x y => map_add φ' x y
      map_smul' := fun c x => by
        change φ' (ι₁ c * x) = evalHolo1AlgHom h₁ hh₁ c * φ' x
        rw [map_mul, hφ'_comp] }
  let d : ℕ := D.P_prim.natDegree
  have hd1 : 1 ≤ d := D.hP_prim_deg
  have hd_le_ν : d ≤ ν := by
    let w : Fin d → S' := fun k => (Ideal.Quotient.mk p' D.ξ) ^ (k : ℕ)
    have hw_li : LinearIndependent (HoloGerm 1) w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let H : Polynomial (HoloGerm D.q) :=
        ∑ k : Fin d, Polynomial.C (e_q.symm (c k)) * Polynomial.X ^ (k : ℕ)
      have hH_mem : Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ H ∈ p' := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hsum_q : Ideal.Quotient.mk p' (Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ H) =
            ∑ k : Fin d, c k • w k := by
          dsimp [H]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, map_mul, map_pow]
          have hC : Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ
              (Polynomial.C (e_q.symm (c k))) =
              Germs.PrimeParam.embedHoloGermUp D.hq_le (e_q.symm (c k)) :=
            Polynomial.eval₂_C _ _
          have hX : Germs.PrimeParam.evalPolyHoloGerm D.hq_le D.ξ Polynomial.X = D.ξ :=
            Polynomial.eval₂_X _ _
          rw [hC, hX]
          rfl
        rw [hsum_q, hc]
      have hdvd : D.P_prim ∣ H := D.dvd_P_prim_of_mem H hH_mem
      have hH_deg : H.degree < D.P_prim.degree := by
        have hP_monic : D.P_prim.Monic := D.hP_prim_dist.monic
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero]
        dsimp [H]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
        intro k _
        calc
          (Polynomial.C (e_q.symm (c k)) * Polynomial.X ^ (k : ℕ)).degree
              ≤ (Polynomial.C (e_q.symm (c k))).degree + (Polynomial.X ^ (k : ℕ)).degree :=
                Polynomial.degree_mul_le _ _
          _ ≤ 0 + (k : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
          _ = ((k : ℕ) : WithBot ℕ) := by simp
          _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.isLt
      have hH0 : H = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hH_deg
      intro k
      have hk_coeff : H.coeff (k : ℕ) = 0 := by rw [hH0, Polynomial.coeff_zero]
      have hk_eq : H.coeff (k : ℕ) = e_q.symm (c k) := by
        dsimp [H]
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          split_ifs with hkj
          · exact absurd (Fin.ext hkj.symm) hjk
          · rfl
        · intro hk_mem
          exact absurd (Finset.mem_univ k) hk_mem
      rw [hk_eq] at hk_coeff
      exact e_q.symm.injective (hk_coeff.trans (map_zero _).symm)
    simpa only [Fintype.card_fin] using hw_li.fintype_card_le_finrank
  have hν_le_μ : ν ≤ μ := by
    let bS : Module.Basis (Fin ν) (HoloGerm 1) S' := Module.finBasis (HoloGerm 1) S'
    have hli : LinearIndependent (HoloGerm 1) (φ'_lin ∘ bS) :=
      bS.linearIndependent.map' φ'_lin (LinearMap.ker_eq_bot.mpr hφ'_inj)
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, hT_rank] at hcard
  have hμ_le_d : μ ≤ d :=
    ord_le_natDegree_of_primeParam hp D hDq_eq hm1 hβ' hh₁ hh₁_ne hh₁_rep_c
  have hμν : ν = μ := le_antisymm hν_le_μ (hμ_le_d.trans hd_le_ν)
  exact length_coker_lt_top_of_finrank_eq φ' hφ'_inj ι₁ hh₁ hh₁_ne hφ'_comp
    hS'_fin hS'_free hμν hT_all hrange_eq

/-! ### 3. Main single-branch colength identity (`pf-p10-length-branchNorm` target) -/

private theorem length_quot_add_of_le {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S T : Submodule ℂ M} (hST : S ≤ T) :
    Module.length ℂ (M ⧸ S) =
      Module.length ℂ (T ⧸ S.submoduleOf T) + Module.length ℂ (M ⧸ T) := by
  let f : (T ⧸ S.submoduleOf T) →ₗ[ℂ] (M ⧸ S) :=
    (S.submoduleOf T).liftQ (S.mkQ.comp T.subtype) fun ⟨x, hxT⟩ hx => by
      change S.mkQ x = 0
      exact (Submodule.Quotient.mk_eq_zero S).mpr hx
  let g : (M ⧸ S) →ₗ[ℂ] (M ⧸ T) :=
    S.liftQ T.mkQ fun x hx => (Submodule.Quotient.mk_eq_zero T).mpr (hST hx)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨⟨x, hxT⟩, rfl⟩ := (S.submoduleOf T).mkQ_surjective q
    change S.mkQ x = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := T.mkQ_surjective y
    exact ⟨S.mkQ x, rfl⟩
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := S.mkQ_surjective y
      change T.mkQ x = 0 at hy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      exact ⟨(S.submoduleOf T).mkQ ⟨x, hy⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨⟨x, hxT⟩, rfl⟩ := (S.submoduleOf T).mkQ_surjective q
      change T.mkQ x = 0
      exact (Submodule.Quotient.mk_eq_zero T).mpr hxT
  exact Module.length_eq_add_of_exact f g hf_inj hg_surj hex

theorem branch_colength_eq_ord_comp_beta {m : ℕ} {p : Ideal (HoloGerm m)}
    (hp : p.IsPrime) (hpdim : (idealZeroGerm p).IsVarietyGerm 1)
    {β : ℂ → Cn m} (hβ : IsCurveGermParam (idealZeroGerm p) β)
    {f : HoloGerm m} (hiso : idealZeroGerm p ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)}) :
    idealMult (p ⊔ Ideal.span {f}) = ord (f.repFn ∘ β) := by
  have hf_not_mem : f ∉ p := by
    intro hf_mem
    have : IsNoetherianRing (HoloGerm m) := isNoetherianRing_holoGerm m
    obtain ⟨k0, g0, hpg0⟩ := exists_fin_span_of_fg (IsNoetherian.noetherian p)
    have hle : idealZeroGerm p ≤ f.zeroGerm := by
      rw [hpg0, idealZeroGerm_span]
      exact genZeroGerm_le_zeroGerm_of_mem_span g0 (hpg0 ▸ hf_mem)
    have heq0 : idealZeroGerm p = SetGerm.ofSet {(0 : Cn m)} := by
      rw [← hiso, inf_eq_left.mpr hle]
    have hdim0 := Curve.IrredCurveCover.dimWithBot_ofSet_singleton_zero m
    rw [← heq0, hpdim.2] at hdim0
    exact absurd hdim0 (by decide)
  let φ := branchPullback hp hβ
  let A : Submodule ℂ (HoloGerm 1) := φ.toLinearMap.range
  let f₁ : HoloGerm 1 := φ (Ideal.Quotient.mk p f)
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0
    apply hf_not_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact branchPullback_injective hp hβ (h0.trans (map_zero φ).symm)
  obtain ⟨k, u, hk_eq, _⟩ := holoGerm_one_factorization hf₁_ne
  have hu_eval0 : (u : HoloGerm 1).eval0 ≠ 0 :=
    (u.isUnit.map (HoloGerm.eval0AlgHom 1).toRingHom).ne_zero
  have hu_rep0 : (u : HoloGerm 1).repFn 0 ≠ 0 := by
    rwa [← (u : HoloGerm 1).eval0_eq_repFn_zero]
  have hord_rhs : ord (f.repFn ∘ β) = (k : ℕ∞) := by
    have h1 : f₁ = comapCurve β hβ.1 hβ.2.1 f := rfl
    have h2 : f₁.repFn =ᶠ[𝓝 (0 : Cn 1)] fun z => f.repFn (β (proj0Cn1 z)) := by
      rw [h1, ← Filter.Germ.coe_eq, (comapCurve β hβ.1 hβ.2.1 f).coe_repFn]
      rfl
    have h3 : (fun t : ℂ => f₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)] f.repFn ∘ β := by
      refine (tendsto_toCn1_bn.eventually h2).mono fun t ht => ?_
      dsimp only [Function.comp_apply] at ht ⊢
      rw [ht, proj0_toCn1_bn]
    have h4 : (fun t : ℂ => f₁.repFn (toCn1CLM_bn t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => t ^ k * (u : HoloGerm 1).repFn (toCn1CLM_bn t) := by
      have hf1_rep : f₁.repFn =ᶠ[𝓝 (0 : Cn 1)] (zCoord1 ^ k * (u : HoloGerm 1)).repFn := by
        rw [hk_eq]
      refine (tendsto_toCn1_bn.eventually
        (hf1_rep.and ((repFn_mul_eventuallyEq_bn (zCoord1 ^ k) (u : HoloGerm 1)).and
          ((repFn_pow_eventuallyEq_bn zCoord1 k).and zCoord1_repFn_eventuallyEq)))).mono
        fun t ⟨ht1, ht2, ht3, ht4⟩ => ?_
      dsimp only [Function.comp_apply] at ht1 ht2 ht3 ht4 ⊢
      rw [ht1, ht2, ht3, ht4]
      exact congrArg (· ^ k * (u : HoloGerm 1).repFn (toCn1CLM_bn t)) (proj0_toCn1_bn t)
    rw [ord_congr_complex (h3.symm.trans h4)]
    let U_u : Set ℂ := toCn1CLM_bn ⁻¹' (u : HoloGerm 1).repDom
    have hU_u_open : IsOpen U_u := (u : HoloGerm 1).isOpen_repDom.preimage toCn1CLM_bn.continuous
    have h0U_u : (0 : ℂ) ∈ U_u := by
      show toCn1CLM_bn 0 ∈ (u : HoloGerm 1).repDom
      rw [map_zero]; exact (u : HoloGerm 1).zero_mem_repDom
    have hu_diff : DifferentiableOn ℂ (fun t : ℂ => (u : HoloGerm 1).repFn (toCn1CLM_bn t)) U_u :=
      (u : HoloGerm 1).differentiableOn_repFn.comp toCn1CLM_bn.differentiable.differentiableOn
        fun _ ht => ht
    have hu_c0 : (u : HoloGerm 1).repFn (toCn1CLM_bn 0) ≠ 0 := by
      simpa [map_zero] using hu_rep0
    exact ord_pow_mul_of_ne_zero hU_u_open h0U_u hu_diff hu_c0 k
  let mulF₁ : HoloGerm 1 →ₗ[ℂ] HoloGerm 1 := LinearMap.mulLeft ℂ f₁
  have hmul_inj : Function.Injective mulF₁ := mul_right_injective₀ hf₁_ne
  let f₁O : Submodule ℂ (HoloGerm 1) := LinearMap.range mulF₁
  let f₁A : Submodule ℂ (HoloGerm 1) := Submodule.map mulF₁ A
  have hf₁A_le_A : f₁A ≤ A := by
    rintro _ ⟨a, ⟨x, rfl⟩, rfl⟩
    refine ⟨Ideal.Quotient.mk p f * x, ?_⟩
    change φ (Ideal.Quotient.mk p f * x) = f₁ * φ x
    exact map_mul φ _ _
  have hf₁A_le_f₁O : f₁A ≤ f₁O := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  let T_quot : HoloGerm m →ₗ[ℂ] (A ⧸ f₁A.submoduleOf A) :=
    ((f₁A.submoduleOf A).mkQ).comp
      (φ.toLinearMap.codRestrict A (fun x => ⟨x, rfl⟩) |>.comp
        (Ideal.Quotient.mkₐ ℂ p).toLinearMap)
  have hT_quot_surj : Function.Surjective T_quot := by
    intro q
    obtain ⟨⟨y, x, rfl⟩, rfl⟩ := (f₁A.submoduleOf A).mkQ_surjective q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨g, rfl⟩
  have hker_quot : LinearMap.ker T_quot = (p ⊔ Ideal.span {f}).restrictScalars ℂ := by
    ext g
    rw [LinearMap.mem_ker]
    change (f₁A.submoduleOf A).mkQ ⟨φ.toLinearMap (Ideal.Quotient.mk p g), ⟨Ideal.Quotient.mk p g, rfl⟩⟩ = 0 ↔
      g ∈ p ⊔ Ideal.span {f}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change φ (Ideal.Quotient.mk p g) ∈ f₁A ↔ g ∈ p ⊔ Ideal.span {f}
    constructor
    · rintro ⟨a, ⟨x, rfl⟩, ha⟩
      change f₁ * φ x = φ (Ideal.Quotient.mk p g) at ha
      rw [← map_mul φ (Ideal.Quotient.mk p f) x] at ha
      have hq_eq : Ideal.Quotient.mk p f * x = Ideal.Quotient.mk p g :=
        branchPullback_injective hp hβ ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem_p : g - r * f ∈ p := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, mul_comm (Ideal.Quotient.mk p r),
          hq_eq, sub_self]
      rw [show g = (g - r * f) + r * f by ring]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hmem_p)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, mul_comm r f⟩))
    · intro hg
      rw [Submodule.mem_sup] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨φ (Ideal.Quotient.mk p r), ⟨Ideal.Quotient.mk p r, rfl⟩, ?_⟩
      change f₁ * φ (Ideal.Quotient.mk p r) = φ (Ideal.Quotient.mk p (a + f * r))
      rw [← map_mul φ, (Ideal.Quotient.mk p).map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        zero_add, (Ideal.Quotient.mk p).map_mul, map_mul]
  let e_lhs : (HoloGerm m ⧸ (p ⊔ Ideal.span {f})) ≃ₗ[ℂ] (A ⧸ f₁A.submoduleOf A) :=
    (Submodule.quotEquivOfEq ((p ⊔ Ideal.span {f}).restrictScalars ℂ)
      (LinearMap.ker T_quot) hker_quot.symm).trans
      (LinearMap.quotKerEquivOfSurjective T_quot hT_quot_surj)
  have hlen_lhs : idealMult (p ⊔ Ideal.span {f}) = Module.length ℂ (A ⧸ f₁A.submoduleOf A) := by
    change Cardinal.toENat (Module.rank ℂ (HoloGerm m ⧸ (p ⊔ Ideal.span {f}))) = _
    rw [← Module.length_eq_rank ℂ, e_lhs.length_eq]
  let e_mul : HoloGerm 1 ≃ₗ[ℂ] f₁O := LinearEquiv.ofInjective mulF₁ hmul_inj
  have hmap_mul : Submodule.map (e_mul : HoloGerm 1 →ₗ[ℂ] f₁O) A = f₁A.submoduleOf f₁O := by
    ext ⟨y, hy⟩
    change (∃ a ∈ A, e_mul a = ⟨y, hy⟩) ↔ y ∈ f₁A
    constructor
    · rintro ⟨a, ha, hya⟩
      have h1 : mulF₁ a = y := congrArg Subtype.val hya
      rw [← h1]
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  let e_coker : (HoloGerm 1 ⧸ A) ≃ₗ[ℂ] (f₁O ⧸ f₁A.submoduleOf f₁O) :=
    Submodule.Quotient.equiv A (f₁A.submoduleOf f₁O) e_mul hmap_mul
  let T_f₁O : HoloGerm 1 →ₗ[ℂ] (HoloGerm 1 ⧸ Ideal.span ({zCoord1 ^ k} : Set (HoloGerm 1))) :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span ({zCoord1 ^ k} : Set (HoloGerm 1)))).toLinearMap
  have hT_f₁O_surj : Function.Surjective T_f₁O := Ideal.Quotient.mk_surjective
  have hker_f₁O : LinearMap.ker T_f₁O = f₁O := by
    ext g
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span ({zCoord1 ^ k} : Set (HoloGerm 1))) g = 0 ↔ g ∈ f₁O
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hspan_eq : Ideal.span ({zCoord1 ^ k} : Set (HoloGerm 1)) =
        Ideal.span ({f₁} : Set (HoloGerm 1)) := by
      rw [hk_eq, Ideal.span_singleton_mul_right_unit u.isUnit]
    rw [hspan_eq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  let e_f₁O : (HoloGerm 1 ⧸ f₁O) ≃ₗ[ℂ]
      (HoloGerm 1 ⧸ Ideal.span ({zCoord1 ^ k} : Set (HoloGerm 1))) :=
    (Submodule.quotEquivOfEq f₁O (LinearMap.ker T_f₁O) hker_f₁O.symm).trans
      (LinearMap.quotKerEquivOfSurjective T_f₁O hT_f₁O_surj)
  have hlen_f₁O : Module.length ℂ (HoloGerm 1 ⧸ f₁O) = (k : ℕ∞) := by
    rw [e_f₁O.length_eq, Module.length_eq_rank ℂ]
    exact idealMult_span_zCoord_pow k
  have hadd1 := length_quot_add_of_le hf₁A_le_A
  have hadd2 := length_quot_add_of_le hf₁A_le_f₁O
  have hcomb : Module.length ℂ (A ⧸ f₁A.submoduleOf A) + Module.length ℂ (HoloGerm 1 ⧸ A) =
      (k : ℕ∞) + Module.length ℂ (HoloGerm 1 ⧸ A) := by
    calc
      Module.length ℂ (A ⧸ f₁A.submoduleOf A) + Module.length ℂ (HoloGerm 1 ⧸ A)
          = Module.length ℂ (HoloGerm 1 ⧸ f₁A) := hadd1.symm
      _ = Module.length ℂ (f₁O ⧸ f₁A.submoduleOf f₁O) + Module.length ℂ (HoloGerm 1 ⧸ f₁O) := hadd2
      _ = Module.length ℂ (HoloGerm 1 ⧸ A) + (k : ℕ∞) := by rw [← e_coker.length_eq, hlen_f₁O]
      _ = (k : ℕ∞) + Module.length ℂ (HoloGerm 1 ⧸ A) := add_comm _ _
  have hcoker_ne_top : Module.length ℂ (HoloGerm 1 ⧸ A) ≠ ⊤ :=
    (finite_coker_branchPullback hp hpdim hβ).ne
  have hlen_eq_k : Module.length ℂ (A ⧸ f₁A.submoduleOf A) = (k : ℕ∞) :=
    WithTop.add_right_cancel hcoker_ne_top hcomb
  rw [hlen_lhs, hlen_eq_k, hord_rhs]

end Catlin.Standard.AnalyticGeometry.Length.BranchNormOrder

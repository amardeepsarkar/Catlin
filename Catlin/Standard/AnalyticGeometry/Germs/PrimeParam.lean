import Mathlib
import Catlin.C87.W6a.Setting
import Catlin.C87.W6a.PlaneChart
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian
import Catlin.Standard.Holomorphic.AnalyticZeroSets

/-!
# Catlin.Standard.AnalyticGeometry.Germs.PrimeParam

Integral domain, UFD, and normal local ring properties of `HoloGerm n` (`O_n`), Weierstrass
Noether normalization (`HoloGerm q ↪ HoloGerm n ⧸ p'` finite integral), distinguished minimal
polynomials, primitive-element parametrization (`PrimeParamData`), and polydisc zero-locus
representation.

Supporting infrastructure for `pf-p10-germs-primeParam` and `RuckertNullstellensatz`.

## Main declarations

* `instIsDomainHoloGerm`, `isUniqueFactorizationMonoid_holoGerm`, `instIsIntegrallyClosedHoloGerm`.
* `embedHoloGermUp`, `coordGerm`, `polyToHoloGermAt`, `evalMvPolyHoloGerm`, `evalPolyHoloGerm`,
  `polyEvalAt`.
* `exists_cle_finite_injective_of_isPrime`, `distinguished_minpoly_of_mem_maxIdeal`,
  `multivariable_weierstrass_reduction`, `poly_subst_clear_denom`.
* `PrimeParamData`, `exists_polydisc_primeParam_rep`.
* `prime_ideal_parametrization` (target of `pf-p10-germs-primeParam`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv
open Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian

namespace Catlin.Standard.AnalyticGeometry.Germs.PrimeParam

/-! ### 1. Domain, UFD, and integral closure of `HoloGerm n` -/

private theorem holoGerm_eq_zero_of_mul_eq_zero_of_ne_zero {m : ℕ}
    {a b : HoloGerm m} (hab : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have hmul : (fun z => a.repFn z * b.repFn z) =ᶠ[𝓝 (0 : Cn m)] 0 := by
    rw [← Filter.Germ.coe_eq, Filter.Germ.coe_zero]
    have h1 : (a * b).1 = (0 : Filter.Germ (𝓝 (0 : Cn m)) ℂ) := congrArg Subtype.val hab
    rw [← h1]
    change (↑(fun z => a.repFn z * b.repFn z) : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = a.1 * b.1
    rw [← a.coe_repFn, ← b.coe_repFn]
    exact (Filter.Germ.coe_mul a.repFn b.repFn).symm
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hmul
  have hV_mem : a.repDom ∩ b.repDom ∩ U ∈ 𝓝 (0 : Cn m) :=
    Filter.inter_mem (Filter.inter_mem (a.isOpen_repDom.mem_nhds a.zero_mem_repDom)
      (b.isOpen_repDom.mem_nhds b.zero_mem_repDom)) hU_nhds
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  have hb_diff : DifferentiableOn ℂ b.repFn (Metric.ball (0 : Cn m) R) :=
    b.differentiableOn_repFn.mono fun z hz => (hball hz).1.2
  have ha_zero_ball : ∀ z ∈ Metric.ball (0 : Cn m) R, a.repFn z = 0 := by
    intro z hz
    by_contra haz
    have ha_diff : DifferentiableOn ℂ a.repFn (Metric.ball (0 : Cn m) R) :=
      a.differentiableOn_repFn.mono fun w hw => (hball hw).1.1
    have ha_cont : ContinuousAt a.repFn z :=
      ha_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
    have hb_ev0 : b.repFn =ᶠ[𝓝 z] 0 := by
      refine Filter.eventually_of_mem
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) (ha_cont.eventually_ne haz)) ?_
      intro w ⟨hwB, haw⟩
      have hmul_w : a.repFn w * b.repFn w = 0 := hU_eq w (hball hwB).2
      exact (mul_eq_zero.mp hmul_w).resolve_left haw
    have hb_all0 := holo_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball (0 : Cn m) R)
      hb_diff hz hb_ev0
    apply hb
    ext1
    rw [← b.coe_repFn]
    change (↑b.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(0 : Cn m → ℂ)
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn m) hR) hb_all0
  ext1
  rw [← a.coe_repFn]
  change (↑a.repFn : Filter.Germ (𝓝 (0 : Cn m)) ℂ) = ↑(0 : Cn m → ℂ)
  rw [Filter.Germ.coe_eq]
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Cn m) hR) ha_zero_ball

noncomputable instance instIsDomainHoloGerm (n : ℕ) : IsDomain (HoloGerm n) := by
  have : Nontrivial (HoloGerm n) := (HoloGerm.eval0AlgHom n).toRingHom.domain_nontrivial
  have : NoZeroDivisors (HoloGerm n) :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab => by
        by_cases hb : b = 0
        · exact Or.inr hb
        · exact Or.inl (holoGerm_eq_zero_of_mul_eq_zero_of_ne_zero hab hb) }
  exact NoZeroDivisors.to_isDomain (HoloGerm n)

private theorem polyToHoloGerm_def {n : ℕ} (P : Polynomial (HoloGerm n)) :
    polyToHoloGerm n P = Polynomial.eval₂ (embedHoloGerm n).toRingHom (lastVarGerm n) P := rfl

theorem isRegularInLast_polyToHoloGerm_of_isDistinguished {n : ℕ}
    {W : Polynomial (HoloGerm n)} (hW : IsDistinguishedPoly W) :
    IsRegularInLast (polyToHoloGerm n W) W.natDegree := by
  have hev := polyToHoloGerm_eval_zero_left hW
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_pow_zero]
    simp [hj.ne]
  · rw [hev.iteratedDeriv_eq W.natDegree, iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]

private theorem isDistinguishedPoly_left_of_mul {n : ℕ} {A B W : Polynomial (HoloGerm n)}
    (hA : A.Monic) (hB : B.Monic) (hW : IsDistinguishedPoly W) (hAB : A * B = W) :
    IsDistinguishedPoly A := by
  let π : HoloGerm n →+* ℂ := (HoloGerm.eval0AlgHom n).toRingHom
  have hW_map : W.map π = Polynomial.X ^ W.natDegree := by
    ext i
    by_cases hi : i = W.natDegree
    · subst hi
      rw [Polynomial.coeff_map, hW.monic.coeff_natDegree, map_one, Polynomial.coeff_X_pow_self]
    · rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [Polynomial.coeff_map]
        change (W.coeff i).eval0 = _
        rw [(mem_maxIdeal_iff _).mp (hW.mem hlt), Polynomial.coeff_X_pow]
        simp [hi]
      · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero,
          Polynomial.coeff_X_pow]
        simp [hi]
  have hAB_map : (A.map π) * (B.map π) = Polynomial.X ^ W.natDegree := by
    rw [← Polynomial.map_mul, hAB, hW_map]
  have hA_map_monic : (A.map π).Monic := hA.map π
  have hA_deg : (A.map π).natDegree = A.natDegree := hA.natDegree_map π
  have hA_map_eq : A.map π = Polynomial.X ^ A.natDegree := by
    by_cases hW0 : W.natDegree = 0
    · have hW1 : W.map π = 1 := by rw [hW_map, hW0, pow_zero]
      have hAB1 : (A.map π) * (B.map π) = 1 := by rw [← Polynomial.map_mul, hAB, hW1]
      have hdeg0 : (A.map π).natDegree + (B.map π).natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hA_map_monic.ne_zero (hB.map π).ne_zero, hAB1,
          Polynomial.natDegree_one]
      have hA0 : A.natDegree = 0 := by omega
      rw [hA0, pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero hA_map_monic (by omega)
    · have hroots_sub : ∀ r ∈ (A.map π).roots, r = 0 := by
        intro r hr
        have hmul_ne : (A.map π) * (B.map π) ≠ 0 := by
          rw [hAB_map]
          exact pow_ne_zero _ Polynomial.X_ne_zero
        have hr_prod : r ∈ ((A.map π) * (B.map π)).roots := by
          rw [Polynomial.roots_mul hmul_ne]
          exact Multiset.mem_add.mpr (Or.inl hr)
        rw [hAB_map] at hr_prod
        have hev0 : (Polynomial.X ^ W.natDegree : Polynomial ℂ).eval r = 0 :=
          (Polynomial.mem_roots (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr_prod
        simp only [Polynomial.eval_pow, Polynomial.eval_X] at hev0
        exact eq_zero_of_pow_eq_zero hev0
      have hcard : (A.map π).roots.card = A.natDegree := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (A.map π)), hA_deg]
      have hroots_eq : (A.map π).roots = Multiset.replicate A.natDegree (0 : ℂ) :=
        Multiset.eq_replicate.mpr ⟨hcard, hroots_sub⟩
      calc A.map π
          = Polynomial.C (A.map π).leadingCoeff *
              ((A.map π).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
            (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
              (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (A.map π)))).symm
        _ = Polynomial.X ^ A.natDegree := by
            rw [hA_map_monic.leadingCoeff, map_one, one_mul, hroots_eq]
            simp
  refine ⟨⟨fun {i} hi => ?_⟩, hA⟩
  rw [mem_maxIdeal_iff]
  change π (A.coeff i) = 0
  rw [← Polynomial.coeff_map, hA_map_eq, Polynomial.coeff_X_pow]
  simp [hi.ne]

private theorem eq_one_of_isDistinguishedPoly_of_isUnit_polyToHoloGerm {n : ℕ}
    {P : Polynomial (HoloGerm n)} (hP : IsDistinguishedPoly P)
    (hu : IsUnit (polyToHoloGerm n P)) : P = 1 := by
  have hev0 : (polyToHoloGerm n P).eval0 ≠ 0 := (isUnit_iff_eval0_ne_zero _).mp hu
  have hev := polyToHoloGerm_eval_zero_left hP
  have h0 : (polyToHoloGerm n P).repFn (joinLast 0 0) = (0 : ℂ) ^ P.natDegree := hev.self_of_nhds
  have hj0 : joinLast (0 : Cn n) 0 = 0 := by
    apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
  rw [hj0] at h0
  have hval : (polyToHoloGerm n P).repFn 0 = (polyToHoloGerm n P).eval0 :=
    congrArg Filter.Germ.value (polyToHoloGerm n P).coe_repFn
  rw [hval] at h0
  have hdeg0 : P.natDegree = 0 := by
    by_contra hne
    exact hev0 (by rw [h0, zero_pow hne])
  exact Polynomial.eq_one_of_monic_natDegree_zero hP.monic hdeg0

private theorem polyToHoloGerm_ne_zero_of_distinguished {n : ℕ} {W : Polynomial (HoloGerm n)}
    (hW : IsDistinguishedPoly W) : polyToHoloGerm n W ≠ 0 := by
  intro h0
  have hev := polyToHoloGerm_eval_zero_left hW
  have h0ev : (fun w : ℂ => (polyToHoloGerm n W).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hrep : (polyToHoloGerm n W).repFn =ᶠ[𝓝 (0 : Cn (n + 1))] 0 := by
      rw [← Filter.Germ.coe_eq, (polyToHoloGerm n W).coe_repFn, h0]; rfl
    have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn n) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (n + 1))) := by
      have hjoin0 : joinLast (0 : Cn n) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      have hc : Continuous (fun w : ℂ => joinLast (0 : Cn n) w) := by
        have hlin : (fun w : ℂ => joinLast (0 : Cn n) w) = fun w => w • Cn.e (Fin.last n) := by
          funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
            simp [joinLast, Cn.e]
        rw [hlin]
        exact continuous_id.smul continuous_const
      simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    exact ht.eventually hrep
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev.symm.trans h0ev)
  have hw_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hpow0 : (((r / 2 : ℝ) : ℂ)) ^ W.natDegree = 0 := hball hw_mem
  exact pow_ne_zero W.natDegree (Complex.ofReal_ne_zero.mpr (half_pos hr).ne') hpow0

theorem irreducible_poly_of_irreducible_polyToHoloGerm {n : ℕ}
    {W : Polynomial (HoloGerm n)} (hW : IsDistinguishedPoly W)
    (hirr : Irreducible (polyToHoloGerm n W)) : Irreducible W := by
  refine ⟨fun hu => hirr.not_isUnit (hu.map (polyToHoloGerm n).toRingHom), fun {A B} hAB => ?_⟩
  have hlead : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hW.monic.leadingCoeff]
  have hunitA : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one _ hlead
  let u := hunitA.unit
  let A₁ : Polynomial (HoloGerm n) := Polynomial.C (u⁻¹ : (HoloGerm n)ˣ).1 * A
  let B₁ : Polynomial (HoloGerm n) := Polynomial.C (u : (HoloGerm n)ˣ).1 * B
  have hA₁_monic : A₁.Monic := by
    dsimp only [A₁, Polynomial.Monic]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      show A.leadingCoeff = u.1 from rfl, Units.inv_mul]
  have hB₁_monic : B₁.Monic := by
    dsimp only [B₁, Polynomial.Monic]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      show (u : HoloGerm n) = A.leadingCoeff from rfl, hlead]
  have hA₁B₁ : A₁ * B₁ = W := by
    calc A₁ * B₁ = (Polynomial.C (u⁻¹ : (HoloGerm n)ˣ).1 * Polynomial.C (u : (HoloGerm n)ˣ).1) *
          (A * B) := by dsimp only [A₁, B₁]; ring
      _ = 1 * W := by rw [← map_mul, Units.inv_mul, map_one, ← hAB]
      _ = W := one_mul W
  have hA₁_dist : IsDistinguishedPoly A₁ :=
    isDistinguishedPoly_left_of_mul hA₁_monic hB₁_monic hW hA₁B₁
  have hB₁_dist : IsDistinguishedPoly B₁ :=
    isDistinguishedPoly_left_of_mul hB₁_monic hA₁_monic hW (by rw [mul_comm, hA₁B₁])
  have hprod_poly : polyToHoloGerm n W = polyToHoloGerm n A * polyToHoloGerm n B := by
    rw [hAB, map_mul]
  rcases hirr.isUnit_or_isUnit hprod_poly with hAu | hBu
  · left
    have hA₁_unit : IsUnit (polyToHoloGerm n A₁) := by
      dsimp only [A₁]
      rw [map_mul, show polyToHoloGerm n (Polynomial.C (u⁻¹ : (HoloGerm n)ˣ).1) =
        (embedHoloGerm n).toRingHom (u⁻¹ : (HoloGerm n)ˣ).1 from by
          rw [polyToHoloGerm_def, Polynomial.eval₂_C]]
      exact ((u⁻¹).isUnit.map (embedHoloGerm n).toRingHom).mul hAu
    have hA₁_one := eq_one_of_isDistinguishedPoly_of_isUnit_polyToHoloGerm hA₁_dist hA₁_unit
    have hA_eq : A = Polynomial.C (u : HoloGerm n) := by
      calc A = Polynomial.C (u : HoloGerm n) * A₁ := by
            dsimp only [A₁]
            rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
        _ = Polynomial.C (u : HoloGerm n) := by rw [hA₁_one, mul_one]
    rw [hA_eq]
    exact u.isUnit.map Polynomial.C
  · right
    have hB₁_unit : IsUnit (polyToHoloGerm n B₁) := by
      dsimp only [B₁]
      rw [map_mul, show polyToHoloGerm n (Polynomial.C (u : (HoloGerm n)ˣ).1) =
        (embedHoloGerm n).toRingHom (u : (HoloGerm n)ˣ).1 from by
          rw [polyToHoloGerm_def, Polynomial.eval₂_C]]
      exact (u.isUnit.map (embedHoloGerm n).toRingHom).mul hBu
    have hB₁_one := eq_one_of_isDistinguishedPoly_of_isUnit_polyToHoloGerm hB₁_dist hB₁_unit
    have hB_eq : B = Polynomial.C ((u⁻¹ : (HoloGerm n)ˣ).1) := by
      calc B = Polynomial.C ((u⁻¹ : (HoloGerm n)ˣ).1) * B₁ := by
            dsimp only [B₁]
            rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        _ = Polynomial.C ((u⁻¹ : (HoloGerm n)ˣ).1) := by rw [hB₁_one, mul_one]
    rw [hB_eq]
    exact (u⁻¹).isUnit.map Polynomial.C

theorem prime_polyToHoloGerm_of_prime_distinguished {n : ℕ}
    {W : Polynomial (HoloGerm n)} (hW : IsDistinguishedPoly W) (hprime : Prime W) :
    Prime (polyToHoloGerm n W) := by
  refine ⟨polyToHoloGerm_ne_zero_of_distinguished hW, fun hu => ?_, fun f g hfg => ?_⟩
  · have hW1 := eq_one_of_isDistinguishedPoly_of_isUnit_polyToHoloGerm hW hu
    exact hprime.not_isUnit (hW1 ▸ isUnit_one)
  · rcases hfg with ⟨q, hfg_eq⟩
    obtain ⟨⟨q₁, r₁⟩, ⟨hr₁_deg, hf_eq⟩, _⟩ := weierstrass_division_distinguished hW f
    obtain ⟨⟨q₂, r₂⟩, ⟨hr₂_deg, hg_eq⟩, _⟩ := weierstrass_division_distinguished hW g
    dsimp only at hr₁_deg hf_eq hr₂_deg hg_eq
    let Q := (r₁ * r₂) /ₘ W
    let R := (r₁ * r₂) %ₘ W
    have hR_deg : R.degree < (W.natDegree : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree hW.monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt (r₁ * r₂) hW.monic
    have hr₁₂ : r₁ * r₂ = Q * W + R := by
      dsimp only [Q, R]
      rw [Polynomial.modByMonic_eq_sub_mul_div]
      ring
    have hfg_1 : f * g = q * polyToHoloGerm n W + polyToHoloGerm n 0 := by
      rw [hfg_eq, map_zero, add_zero, mul_comm]
    have hfg_2 : f * g =
        (q₁ * q₂ * polyToHoloGerm n W + q₁ * polyToHoloGerm n r₂ + q₂ * polyToHoloGerm n r₁ +
          polyToHoloGerm n Q) * polyToHoloGerm n W + polyToHoloGerm n R := by
      conv_lhs => rw [hf_eq, hg_eq]
      have hmul : polyToHoloGerm n r₁ * polyToHoloGerm n r₂ =
          polyToHoloGerm n Q * polyToHoloGerm n W + polyToHoloGerm n R := by
        rw [← map_mul, hr₁₂, map_add, map_mul]
      linear_combination hmul
    have hdeg0 : (0 : Polynomial (HoloGerm n)).degree < (W.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe W.natDegree
    have hp1 : (q, (0 : Polynomial (HoloGerm n))) =
        (q₁ * q₂ * polyToHoloGerm n W + q₁ * polyToHoloGerm n r₂ + q₂ * polyToHoloGerm n r₁ +
          polyToHoloGerm n Q, R) :=
      (weierstrass_division_distinguished hW (f * g)).unique ⟨hdeg0, hfg_1⟩ ⟨hR_deg, hfg_2⟩
    have hR0 : R = 0 := (congrArg Prod.snd hp1).symm
    have hWdvd : W ∣ r₁ * r₂ := ⟨Q, by rw [hr₁₂, hR0, add_zero, mul_comm]⟩
    rcases hprime.dvd_or_dvd hWdvd with ⟨a, ha⟩ | ⟨b, hb⟩
    · left
      refine ⟨q₁ + polyToHoloGerm n a, ?_⟩
      rw [hf_eq, ha, map_mul]
      ring
    · right
      refine ⟨q₂ + polyToHoloGerm n b, ?_⟩
      rw [hg_eq, hb, map_mul]
      ring

private noncomputable def holoGermZeroRingEquiv : HoloGerm 0 ≃+* ℂ := by
  have hbij : Function.Bijective (HoloGerm.eval0AlgHom 0).toRingHom := by
    refine ⟨?_, HoloGerm.eval0AlgHom_surjective 0⟩
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro g hg
    ext1
    rw [← g.coe_repFn]
    have h0 : g.repFn 0 = 0 := by
      have hg' : g.1.value = 0 := hg
      rw [← g.coe_repFn] at hg'
      exact hg'
    have hfn0 : g.repFn = 0 := by
      funext z
      rw [Subsingleton.elim z 0, h0]
      rfl
    rw [hfn0]
    rfl
  exact RingEquiv.ofBijective (HoloGerm.eval0AlgHom 0).toRingHom hbij

theorem isUniqueFactorizationMonoid_holoGerm (n : ℕ) :
    UniqueFactorizationMonoid (HoloGerm n) := by
  induction n with
  | zero =>
    exact holoGermZeroRingEquiv.toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | succ m ih =>
    have : IsNoetherianRing (HoloGerm (m + 1)) := isNoetherianRing_holoGerm (m + 1)
    have : WfDvdMonoid (HoloGerm (m + 1)) := IsNoetherianRing.wfDvdMonoid
    refine
      { toWellFounded := inferInstance
        irreducible_iff_prime := fun {π} => ⟨fun hirr => ?_, Prime.irreducible⟩ }
    obtain ⟨A, s, u, W, _, hu, hW, _, heq, _⟩ := weierstrass_preparation hirr.ne_zero
    let e : HoloGerm (m + 1) ≃+* HoloGerm (m + 1) := (comapCLEHoloGerm A).toRingEquiv
    have hirr_e : Irreducible (e π) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirr
    have hassoc : Associated (e π) (polyToHoloGerm m W) := by
      obtain ⟨u_unit, rfl⟩ := hu
      refine ⟨u_unit⁻¹, ?_⟩
      change (comapCLEHoloGerm A) π * (↑u_unit⁻¹ : HoloGerm (m + 1)) = polyToHoloGerm m W
      rw [heq, mul_assoc, mul_comm (polyToHoloGerm m W), ← mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul]
    have hirr_Wpoly : Irreducible (polyToHoloGerm m W) := hassoc.irreducible_iff.mp hirr_e
    have hirr_W : Irreducible W := irreducible_poly_of_irreducible_polyToHoloGerm hW hirr_Wpoly
    have : UniqueFactorizationMonoid (HoloGerm m) := ih
    have hprime_W : Prime W := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr_W
    have hprime_Wpoly : Prime (polyToHoloGerm m W) :=
      prime_polyToHoloGerm_of_prime_distinguished hW hprime_W
    have hprime_e : Prime (e π) := hassoc.prime_iff.mpr hprime_Wpoly
    exact (MulEquiv.prime_iff e.toMulEquiv).mp hprime_e

noncomputable instance instIsIntegrallyClosedHoloGerm (n : ℕ) :
    IsIntegrallyClosed (HoloGerm n) := by
  let _ := isUniqueFactorizationMonoid_holoGerm n
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

/-! ### 2. Coordinate embeddings and polynomial evaluators -/

private theorem tendsto_projFirst_zero (q n : ℕ) :
    Filter.Tendsto (projFirst q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
  simpa using (projFirst q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto

private theorem repFn_add_eventuallyEq {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z + g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ + g₂).coe_repFn]
  change g₁.1 + g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_mul_eventuallyEq {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z * g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ * g₂).coe_repFn]
  change g₁.1 * g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_const_eventuallyEq {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq]
  exact (algebraMap ℂ (HoloGerm n) c).coe_repFn

/-- Canonical `ℂ`-algebra embedding `O_q →ₐ[ℂ] O_n` (`q ≤ n`) pulling back along `projFirst q`. -/
noncomputable def embedHoloGermUp {q n : ℕ} (_hq : q ≤ n) : HoloGerm q →ₐ[ℂ] HoloGerm n where
  toFun g := HoloGerm.ofHoloOn (fun z => g.repFn (projFirst q z))
    (g.isOpen_repDom.preimage (projFirst q).continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp (projFirst q).differentiable.differentiableOn (fun _ hz => hz))
  map_one' := by
    ext1
    change (↑(fun z : Cn n => (1 : HoloGerm q).repFn (projFirst q z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(fun _ : Cn n => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_projFirst_zero q n).eventually (repFn_const_eventuallyEq (n := q) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn n => (g₁ * g₂).repFn (projFirst q z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z : Cn n => g₁.repFn (projFirst q z)) *
        ↑(fun z : Cn n => g₂.repFn (projFirst q z))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_projFirst_zero q n).eventually (repFn_mul_eventuallyEq g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z : Cn n => (0 : HoloGerm q).repFn (projFirst q z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(fun _ : Cn n => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_projFirst_zero q n).eventually (repFn_const_eventuallyEq (n := q) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z : Cn n => (g₁ + g₂).repFn (projFirst q z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
      ↑(fun z : Cn n => g₁.repFn (projFirst q z)) +
        ↑(fun z : Cn n => g₂.repFn (projFirst q z))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_projFirst_zero q n).eventually (repFn_add_eventuallyEq g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z : Cn n => (algebraMap ℂ (HoloGerm q) c).repFn (projFirst q z)) :
        Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑(fun _ : Cn n => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_projFirst_zero q n).eventually (repFn_const_eventuallyEq (n := q) c)

theorem embedHoloGermUp_injective {q n : ℕ} (hq : q ≤ n) :
    Function.Injective (embedHoloGermUp hq) := by
  intro g₁ g₂ h
  have h1 : (embedHoloGermUp hq g₁).1 = (embedHoloGermUp hq g₂).1 := congrArg Subtype.val h
  change (↑(fun z : Cn n => g₁.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => g₂.repFn (projFirst q z)) at h1
  rw [Filter.Germ.coe_eq] at h1
  have ht : Filter.Tendsto (combineCoordsLeftCLM n q) (𝓝 (0 : Cn q)) (𝓝 (0 : Cn n)) := by
    simpa using (combineCoordsLeftCLM n q).continuous.continuousAt (x := (0 : Cn q)) |>.tendsto
  have hev : g₁.repFn =ᶠ[𝓝 (0 : Cn q)] g₂.repFn := by
    refine (ht.eventually h1).mono fun u hu => ?_
    dsimp only at hu
    change g₁.repFn (projFirst q (combineCoords u 0)) = g₂.repFn (projFirst q (combineCoords u 0)) at hu
    simpa [projFirst_combineCoords hq] using hu
  ext1
  rw [← g₁.coe_repFn, ← g₂.coe_repFn, Filter.Germ.coe_eq]
  exact hev

theorem embedHoloGermUp_succ (q : ℕ) :
    embedHoloGermUp (Nat.le_succ q) = embedHoloGerm q := by
  ext1 g
  ext1
  have hproj : ∀ z : Cn (q + 1), projFirst q z = splitLeft q 1 z := fun z => by
    apply Cn.ext
    intro i
    simp [projFirst, splitLeft]
    exact congrArg z (Fin.ext rfl)
  change (↑(fun z : Cn (q + 1) => g.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn (q + 1))) ℂ) =
    ↑(fun z : Cn (q + 1) => g.repFn (splitLeft q 1 z))
  simp_rw [hproj]

theorem embedHoloGermUp_comp {q k n : ℕ} (hqk : q ≤ k) (hkn : k ≤ n) (g : HoloGerm q) :
    embedHoloGermUp hkn (embedHoloGermUp hqk g) = embedHoloGermUp (hqk.trans hkn) g := by
  ext1
  have hev_inner : (embedHoloGermUp hqk g).repFn =ᶠ[𝓝 (0 : Cn k)]
      fun w => g.repFn (projFirst q w) :=
    Filter.Germ.coe_eq.mp (embedHoloGermUp hqk g).coe_repFn
  have hproj_comp : ∀ z : Cn n, projFirst q (projFirst k z) = projFirst q z := fun z => by
    apply Cn.ext
    intro i
    have hik : i.val < k := lt_of_lt_of_le i.isLt hqk
    have hin : i.val < n := lt_of_lt_of_le hik hkn
    simp [projFirst, hik, hin]
  change (↑(fun z : Cn n => (embedHoloGermUp hqk g).repFn (projFirst k z)) :
      Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => g.repFn (projFirst q z))
  rw [Filter.Germ.coe_eq]
  refine ((tendsto_projFirst_zero k n).eventually hev_inner).mono fun z hz => ?_
  dsimp only at hz
  rwa [hproj_comp] at hz

private theorem embedHoloGermUp_self (q : ℕ) (g : HoloGerm q) :
    embedHoloGermUp (le_refl q) g = g := by
  ext1
  rw [← g.coe_repFn]
  change (↑(fun z : Cn q => g.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑g.repFn
  simp_rw [projFirst_self]

/-- Coordinate germ `z_k ∈ O_n` (`k : Fin n`). -/
noncomputable def coordGerm (n : ℕ) (k : Fin n) : HoloGerm n :=
  HoloGerm.ofLinear (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap

theorem coordGerm_mem_maxIdeal (n : ℕ) (k : Fin n) : coordGerm n k ∈ maxIdeal n :=
  ofLinear_mem_maxIdeal _

/-- Evaluation `O_q[X] →ₐ[ℂ] O_n` sending `X ↦ z_{q+j}`. -/
noncomputable def polyToHoloGermAt {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q)) :
    Polynomial (HoloGerm q) →ₐ[ℂ] HoloGerm n :=
  Polynomial.eval₂AlgHom (embedHoloGermUp hq)
    (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (fun _ => mul_comm _ _)

private theorem polyToHoloGermAt_def {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q))
    (P : Polynomial (HoloGerm q)) :
    polyToHoloGermAt hq j P =
      Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
        (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P := rfl

/-- Multivariable polynomial evaluation `O_q[X_0, …, X_{n-q-1}] →ₐ[ℂ] O_n` sending
`X_j ↦ z_{q+j}`. -/
noncomputable def evalMvPolyHoloGerm {q n : ℕ} (hq : q ≤ n) :
    MvPolynomial (Fin (n - q)) (HoloGerm q) →ₐ[ℂ] HoloGerm n where
  toRingHom := MvPolynomial.eval₂Hom (embedHoloGermUp hq).toRingHom
    (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  commutes' c := by
    change MvPolynomial.eval₂Hom (embedHoloGermUp hq).toRingHom
      (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
      (MvPolynomial.C (algebraMap ℂ (HoloGerm q) c)) = algebraMap ℂ (HoloGerm n) c
    simp [(embedHoloGermUp hq).commutes]

private theorem eval0_embedHoloGermUp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).eval0 = a.eval0 := by
  have h1 : (embedHoloGermUp hq a).1 =
      (↑(fun z : Cn n => a.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := rfl
  change (embedHoloGermUp hq a).1.value = a.1.value
  rw [h1]
  change a.repFn (projFirst q (0 : Cn n)) = a.1.value
  rw [map_zero, ← a.coe_repFn]
  rfl

private theorem embedHoloGerm_coordGerm {m : ℕ} (k : Fin m) :
    embedHoloGerm m (coordGerm m k) = coordGerm (m + 1) k.castSucc := by
  ext1
  have hev1 : (embedHoloGerm m (coordGerm m k)).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
      fun z => (coordGerm m k).repFn (splitLeft m 1 z) :=
    Filter.Germ.coe_eq.mp (embedHoloGerm m (coordGerm m k)).coe_repFn
  have hev2 : (coordGerm m k).repFn =ᶠ[𝓝 (0 : Cn m)] fun w => w k :=
    Filter.Germ.coe_eq.mp (coordGerm m k).coe_repFn
  have hev3 : (coordGerm (m + 1) k.castSucc).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
      fun z => z k.castSucc :=
    Filter.Germ.coe_eq.mp (coordGerm (m + 1) k.castSucc).coe_repFn
  have ht : Filter.Tendsto (splitLeft m 1) (𝓝 (0 : Cn (m + 1))) (𝓝 (0 : Cn m)) := by
    simpa using (splitLeft m 1).continuous.continuousAt (x := (0 : Cn (m + 1))) |>.tendsto
  rw [← (embedHoloGerm m (coordGerm m k)).coe_repFn,
    ← (coordGerm (m + 1) k.castSucc).coe_repFn, Filter.Germ.coe_eq]
  filter_upwards [hev1, hev3, ht.eventually hev2] with z hz1 hz3 hz2
  rw [hz1, hz2, hz3]
  simp [splitLeft]
  exact congrArg z (Fin.ext rfl)

/-- Single-variable polynomial evaluation `O_q[X] →ₐ[ℂ] O_n` sending `X ↦ ξ`. -/
noncomputable def evalPolyHoloGerm {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n) :
    Polynomial (HoloGerm q) →ₐ[ℂ] HoloGerm n :=
  Polynomial.eval₂AlgHom (embedHoloGermUp hq) ξ (fun _ => mul_comm _ _)

private theorem evalPolyHoloGerm_def {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n)
    (P : Polynomial (HoloGerm q)) :
    evalPolyHoloGerm hq ξ P = Polynomial.eval₂ (embedHoloGermUp hq).toRingHom ξ P := rfl

private theorem evalPolyHoloGerm_C {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n) (a : HoloGerm q) :
    evalPolyHoloGerm hq ξ (Polynomial.C a) = embedHoloGermUp hq a := by
  rw [evalPolyHoloGerm_def, Polynomial.eval₂_C]
  rfl

private theorem evalPolyHoloGerm_X {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n) :
    evalPolyHoloGerm hq ξ Polynomial.X = ξ := by
  rw [evalPolyHoloGerm_def, Polynomial.eval₂_X]

/-- Specialize a polynomial `P ∈ O_q[X]` pointwise at `z' ∈ ℂ^q` using chosen representatives. -/
noncomputable def polyEvalAt {q : ℕ} (P : Polynomial (HoloGerm q)) (z' : Cn q) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff j).repFn z') * Polynomial.X ^ j

/-! ### 3. Noether normalization, minimal polynomials, and Weierstrass reduction -/

private noncomputable def liftCLE {k n : ℕ} (hk : k ≤ n) (A₁ : Cn k ≃L[ℂ] Cn k) :
    Cn n ≃L[ℂ] Cn n :=
  let toLin : Cn n →ₗ[ℂ] Cn n :=
    (combineCoordsLeftCLM n k).toLinearMap.comp
        (A₁.toLinearMap.comp (projFirst k).toLinearMap) +
      (combineCoordsRightCLM n k).toLinearMap.comp (projRest k).toLinearMap
  let invLin : Cn n →ₗ[ℂ] Cn n :=
    (combineCoordsLeftCLM n k).toLinearMap.comp
        (A₁.symm.toLinearMap.comp (projFirst k).toLinearMap) +
      (combineCoordsRightCLM n k).toLinearMap.comp (projRest k).toLinearMap
  have hto : ∀ w, toLin w = combineCoords (A₁ (projFirst k w)) (projRest k w) := fun w => by
    change combineCoords (A₁ (projFirst k w)) 0 + combineCoords 0 (projRest k w) =
      combineCoords (A₁ (projFirst k w)) (projRest k w)
    exact (combineCoords_eq_left_add_right _ _).symm
  have hinv : ∀ w, invLin w = combineCoords (A₁.symm (projFirst k w)) (projRest k w) := fun w => by
    change combineCoords (A₁.symm (projFirst k w)) 0 + combineCoords 0 (projRest k w) =
      combineCoords (A₁.symm (projFirst k w)) (projRest k w)
    exact (combineCoords_eq_left_add_right _ _).symm
  have hleft : invLin.comp toLin = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, hto, hinv, projFirst_combineCoords hk, projRest_combineCoords,
      A₁.symm_apply_apply, combineCoords_proj, LinearMap.id_apply]
  have hright : toLin.comp invLin = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, hinv, hto, projFirst_combineCoords hk, projRest_combineCoords,
      A₁.apply_symm_apply, combineCoords_proj, LinearMap.id_apply]
  (LinearEquiv.ofLinearMap toLin invLin hright hleft).toContinuousLinearEquiv

private theorem liftCLE_symm_apply {k n : ℕ} (hk : k ≤ n) (A₁ : Cn k ≃L[ℂ] Cn k) (z : Cn n) :
    (liftCLE hk A₁).symm z = combineCoords (A₁.symm (projFirst k z)) (projRest k z) := by
  change combineCoords (A₁.symm (projFirst k z)) 0 + combineCoords 0 (projRest k z) =
    combineCoords (A₁.symm (projFirst k z)) (projRest k z)
  exact (combineCoords_eq_left_add_right _ _).symm

private theorem comapCLEHoloGerm_trans {n : ℕ} (A B : Cn n ≃L[ℂ] Cn n) (g : HoloGerm n) :
    comapCLEHoloGerm (A.trans B) g = comapCLEHoloGerm A (comapCLEHoloGerm B g) := by
  ext1
  have hevB : (comapCLEHoloGerm B g).repFn =ᶠ[𝓝 (0 : Cn n)] fun w => g.repFn (B w) :=
    Filter.Germ.coe_eq.mp (comapCLEHoloGerm B g).coe_repFn
  have htA : Filter.Tendsto A (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
    simpa using A.continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  change (↑(fun z : Cn n => g.repFn (B (A z))) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => (comapCLEHoloGerm B g).repFn (A z))
  rw [Filter.Germ.coe_eq]
  exact (htA.eventually hevB).mono fun z hz => hz.symm

private theorem comapCLEHoloGerm_liftCLE_symm_embed {k n : ℕ} (hk : k ≤ n)
    (A₁ : Cn k ≃L[ℂ] Cn k) (g : HoloGerm k) :
    comapCLEHoloGerm (liftCLE hk A₁).symm (embedHoloGermUp hk g) =
      embedHoloGermUp hk (comapCLEHoloGerm A₁.symm g) := by
  ext1
  have hev1 : (embedHoloGermUp hk g).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => g.repFn (projFirst k z) :=
    Filter.Germ.coe_eq.mp (embedHoloGermUp hk g).coe_repFn
  have hev2 : (comapCLEHoloGerm A₁.symm g).repFn =ᶠ[𝓝 (0 : Cn k)]
      fun w => g.repFn (A₁.symm w) :=
    Filter.Germ.coe_eq.mp (comapCLEHoloGerm A₁.symm g).coe_repFn
  have ht_lift : Filter.Tendsto (liftCLE hk A₁).symm (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
    simpa using (liftCLE hk A₁).symm.continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  change (↑(fun z : Cn n => (embedHoloGermUp hk g).repFn ((liftCLE hk A₁).symm z)) :
      Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => (comapCLEHoloGerm A₁.symm g).repFn (projFirst k z))
  rw [Filter.Germ.coe_eq]
  filter_upwards [ht_lift.eventually hev1, (tendsto_projFirst_zero k n).eventually hev2] with z hz1 hz2
  rw [hz1, hz2, liftCLE_symm_apply hk A₁ z, projFirst_combineCoords hk]

private theorem span_induction_of_ringHom_top {R M : Type*} [CommRing R] [CommRing M]
    (f : R →+* M) {s : Set M}
    (h : @Submodule.span R M _ _ f.toAlgebra.toModule s = ⊤) (P : M → Prop)
    (hmem : ∀ x ∈ s, P x) (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (x : M), P x → P (f r * x)) (y : M) : P y := by
  let _ : Algebra R M := f.toAlgebra
  have hy : y ∈ Submodule.span R s := by rw [h]; trivial
  refine Submodule.span_induction (fun x hx => hmem x hx) hzero (fun _ _ _ _ => hadd _ _)
    (fun r x _ hx => ?_) hy
  rw [Algebra.smul_def]
  exact hsmul r x hx

private theorem finite_step_of_quotient {k n : ℕ} (hk : k + 1 ≤ n)
    (p' p'' : Ideal (HoloGerm n)) (A₁ : Cn (k + 1) ≃L[ℂ] Cn (k + 1)) (B₁ : Cn n ≃L[ℂ] Cn n)
    (f₁ : HoloGerm (k + 1)) (s : ℕ) (hreg : IsRegularInLast f₁ s)
    (hf₁_mem : embedHoloGermUp hk f₁ ∈ p'')
    (hp''_eq : p'' = p'.comap (comapCLEHoloGerm B₁.symm).toRingHom)
    (hfin : @Module.Finite (HoloGerm (k + 1)) (HoloGerm n ⧸ p') _ _
      (((Ideal.Quotient.mk p').comp (embedHoloGermUp hk).toRingHom).toAlgebra.toModule))
    (hcomp_lift : ∀ c : HoloGerm (k + 1),
      comapCLEHoloGerm B₁.symm (embedHoloGermUp hk (comapCLEHoloGerm A₁ c)) =
        embedHoloGermUp hk c) :
    let hk' : k ≤ n := Nat.le_of_succ_le hk
    let _ : Algebra (HoloGerm k) (HoloGerm n ⧸ p'') :=
      ((Ideal.Quotient.mk p'').comp (embedHoloGermUp hk').toRingHom).toAlgebra
    Module.Finite (HoloGerm k) (HoloGerm n ⧸ p'') := by
  obtain ⟨⟨T, hT⟩⟩ := hfin
  let φ : HoloGerm (k + 1) →+* HoloGerm n ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp hk).toRingHom
  let e_B : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm B₁.symm).toRingEquiv
  have he_map : p' = p''.map e_B.toRingHom := by
    ext x
    constructor
    · intro hx
      have hx' : e_B.symm x ∈ p'' := by
        rw [hp''_eq, Ideal.mem_comap]
        have hinv : e_B (e_B.symm x) = x := e_B.apply_symm_apply x
        change comapCLEHoloGerm B₁.symm (e_B.symm x) ∈ p'
        rw [show comapCLEHoloGerm B₁.symm (e_B.symm x) = e_B (e_B.symm x) from rfl, hinv]
        exact hx
      simpa [e_B.apply_symm_apply] using Ideal.mem_map_of_mem e_B.toRingHom hx'
    · intro hx
      rw [Ideal.mem_map_iff_of_surjective e_B.toRingHom e_B.surjective] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [hp''_eq, Ideal.mem_comap] at hy
      exact hy
  let qEquiv : (HoloGerm n ⧸ p'') ≃+* (HoloGerm n ⧸ p') :=
    Ideal.quotientEquiv p'' p' e_B he_map
  have hqEquiv_mk : ∀ x : HoloGerm n, qEquiv (Ideal.Quotient.mk p'' x) =
      Ideal.Quotient.mk p' (comapCLEHoloGerm B₁.symm x) := fun _ => rfl
  have hqEquiv_symm_mul : ∀ (c : HoloGerm (k + 1)) (z : HoloGerm n ⧸ p'),
      qEquiv.symm (Ideal.Quotient.mk p' (embedHoloGermUp hk c) * z) =
        Ideal.Quotient.mk p'' (embedHoloGermUp hk (comapCLEHoloGerm A₁ c)) * qEquiv.symm z := by
    intro c z
    rw [map_mul]
    congr 1
    apply qEquiv.injective
    rw [qEquiv.apply_symm_apply, hqEquiv_mk, hcomp_lift]
  let hk' : k ≤ n := Nat.le_of_succ_le hk
  let _ : Algebra (HoloGerm k) (HoloGerm n ⧸ p'') :=
    ((Ideal.Quotient.mk p'').comp (embedHoloGermUp hk').toRingHom).toAlgebra
  let gens : T × Fin s → HoloGerm n ⧸ p'' := fun q =>
    Ideal.Quotient.mk p'' (embedHoloGermUp hk (lastVarGerm k ^ (q.2 : ℕ))) * qEquiv.symm q.1.1
  let S_span : Submodule (HoloGerm k) (HoloGerm n ⧸ p'') :=
    Submodule.span (HoloGerm k) (Set.range gens)
  have hmul_gen : ∀ (t : T) (d : HoloGerm (k + 1)),
      Ideal.Quotient.mk p'' (embedHoloGermUp hk d) * qEquiv.symm t.1 ∈ S_span := by
    intro t d
    obtain ⟨a, ha⟩ := weierstrass_quotient_span_range hreg d
    have hdiff_mem : d - ∑ j : Fin s, embedHoloGerm k (a j) * lastVarGerm k ^ (j : ℕ) ∈
        Ideal.span {f₁} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, map_sum, sub_self]
    have hdiff_p'' : embedHoloGermUp hk
        (d - ∑ j : Fin s, embedHoloGerm k (a j) * lastVarGerm k ^ (j : ℕ)) ∈ p'' := by
      rw [Ideal.mem_span_singleton] at hdiff_mem
      rcases hdiff_mem with ⟨q, hq_eq⟩
      rw [hq_eq, map_mul]
      exact p''.mul_mem_right _ hf₁_mem
    have hmk_d : Ideal.Quotient.mk p'' (embedHoloGermUp hk d) =
        ∑ j : Fin s, (a j) • Ideal.Quotient.mk p''
          (embedHoloGermUp hk (lastVarGerm k ^ (j : ℕ))) := by
      rw [← sub_eq_zero]
      have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_p''
      rw [map_sub, map_sub, map_sum, map_sum] at hzero
      rw [← hzero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, ← embedHoloGermUp_succ k, embedHoloGermUp_comp (Nat.le_succ k) hk]
      rfl
    rw [hmk_d, Finset.sum_mul]
    refine Submodule.sum_mem S_span fun j _ => ?_
    rw [smul_mul_assoc]
    exact S_span.smul_mem (a j) (Submodule.subset_span ⟨(t, j), rfl⟩)
  have hmul_span : ∀ (c : HoloGerm (k + 1)) {w : HoloGerm n ⧸ p''},
      w ∈ S_span → Ideal.Quotient.mk p'' (embedHoloGermUp hk c) * w ∈ S_span := by
    intro c w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨⟨t, j⟩, rfl⟩
      dsimp only [gens]
      rw [← mul_assoc, ← map_mul, ← map_mul]
      exact hmul_gen t (c * lastVarGerm k ^ (j : ℕ))
    | zero =>
      rw [mul_zero]
      exact S_span.zero_mem
    | add _ _ _ _ h1 h2 =>
      rw [mul_add]
      exact S_span.add_mem h1 h2
    | smul r x _ hx =>
      change Ideal.Quotient.mk p'' (embedHoloGermUp hk c) *
        (Ideal.Quotient.mk p'' (embedHoloGermUp hk' r) * x) ∈ S_span
      rw [mul_left_comm]
      exact S_span.smul_mem r hx
  have hspan_top : S_span = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hmain : qEquiv.symm (qEquiv y) ∈ S_span := by
      refine span_induction_of_ringHom_top φ hT (fun z => qEquiv.symm z ∈ S_span)
        (fun t ht => ?_) ?_ (fun _ _ h1 h2 => ?_) (fun c w hw => ?_) (qEquiv y)
      · have h1 : qEquiv.symm t =
            Ideal.Quotient.mk p'' (embedHoloGermUp hk 1) * qEquiv.symm t := by
          rw [map_one, map_one, one_mul]
        rw [h1]
        exact hmul_gen ⟨t, ht⟩ 1
      · rw [map_zero]
        exact S_span.zero_mem
      · rw [map_add]
        exact S_span.add_mem h1 h2
      · change qEquiv.symm (Ideal.Quotient.mk p' (embedHoloGermUp hk c) * w) ∈ S_span
        rw [hqEquiv_symm_mul]
        exact hmul_span (comapCLEHoloGerm A₁ c) hw
    simpa [qEquiv.symm_apply_apply] using hmain
  classical
  let gensFinset : Finset (HoloGerm n ⧸ p'') := Finset.univ.image gens
  have hgens_eq : (gensFinset : Set (HoloGerm n ⧸ p'')) = Set.range gens := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨⟨gensFinset, by rw [hgens_eq]; exact hspan_top⟩⟩

private theorem exists_cle_finite_injective_aux {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime) :
    ∀ (k : ℕ) (hk : k ≤ n) (A : Cn n ≃L[ℂ] Cn n),
      let p' := p.comap (comapCLEHoloGerm A).toRingHom
      let _ : Algebra (HoloGerm k) (HoloGerm n ⧸ p') :=
        ((Ideal.Quotient.mk p').comp (embedHoloGermUp hk).toRingHom).toAlgebra
      Module.Finite (HoloGerm k) (HoloGerm n ⧸ p') →
      ∃ (q : ℕ) (hq : q ≤ n) (B : Cn n ≃L[ℂ] Cn n),
        let p'' := p.comap (comapCLEHoloGerm B).toRingHom
        let φ : HoloGerm q →+* HoloGerm n ⧸ p'' :=
          (Ideal.Quotient.mk p'').comp (embedHoloGermUp hq).toRingHom
        Function.Injective φ ∧
        let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p'') := φ.toAlgebra
        Module.Finite (HoloGerm q) (HoloGerm n ⧸ p'')
  | 0, hk, A, hfin => by
    refine ⟨0, hk, A, ?_, hfin⟩
    let p' := p.comap (comapCLEHoloGerm A).toRingHom
    have hp' : p'.IsPrime := hp.comap _
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro g hg
    have hg_mem : embedHoloGermUp hk g ∈ p' := Ideal.Quotient.eq_zero_iff_mem.mp hg
    by_contra hg_ne
    have hg_eval0 : g.eval0 ≠ 0 := by
      intro h0
      apply hg_ne
      ext1
      rw [← g.coe_repFn]
      have hrep0 : g.repFn 0 = 0 := (congrArg Filter.Germ.value g.coe_repFn).trans h0
      have hfn0 : g.repFn = 0 := by
        funext z
        rw [Subsingleton.elim z 0, hrep0]
        rfl
      rw [hfn0]
      rfl
    have hg_unit : IsUnit (embedHoloGermUp hk g) :=
      ((isUnit_iff_eval0_ne_zero g).mpr hg_eval0).map (embedHoloGermUp hk).toRingHom
    exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem p' hg_mem hg_unit)
  | k + 1, hk, A, hfin => by
    let p' := p.comap (comapCLEHoloGerm A).toRingHom
    let φ := (Ideal.Quotient.mk p').comp (embedHoloGermUp hk).toRingHom
    by_cases hinj : Function.Injective φ
    · exact ⟨k + 1, hk, A, hinj, hfin⟩
    · have hex : ∃ f : HoloGerm (k + 1), f ≠ 0 ∧ embedHoloGermUp hk f ∈ p' := by
        by_contra hall
        push Not at hall
        apply hinj
        rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
        intro f hf
        by_contra hf_ne
        exact hall f hf_ne (Ideal.Quotient.eq_zero_iff_mem.mp hf)
      obtain ⟨f, hf_ne, hf_mem⟩ := hex
      obtain ⟨A₁, s, _, _, hreg, _⟩ := weierstrass_preparation hf_ne
      let B₁ := liftCLE hk A₁
      let A' := A.trans B₁.symm
      let p'' := p.comap (comapCLEHoloGerm A').toRingHom
      have hp''_eq : p'' = p'.comap (comapCLEHoloGerm B₁.symm).toRingHom := by
        ext g
        change comapCLEHoloGerm (A.trans B₁.symm) g ∈ p ↔
          comapCLEHoloGerm A (comapCLEHoloGerm B₁.symm g) ∈ p
        rw [comapCLEHoloGerm_trans]
      let f₁ : HoloGerm (k + 1) := comapCLEHoloGerm A₁ f
      have hf₁_mem : embedHoloGermUp hk f₁ ∈ p'' := by
        rw [hp''_eq, Ideal.mem_comap]
        change comapCLEHoloGerm B₁.symm (embedHoloGermUp hk (comapCLEHoloGerm A₁ f)) ∈ p'
        rw [comapCLEHoloGerm_liftCLE_symm_embed hk A₁]
        have hcomp : comapCLEHoloGerm A₁.symm (comapCLEHoloGerm A₁ f) = f :=
          (comapCLEHoloGerm A₁).symm_apply_apply f
        simpa [hcomp] using hf_mem
      have hcomp_lift : ∀ c : HoloGerm (k + 1),
          comapCLEHoloGerm B₁.symm (embedHoloGermUp hk (comapCLEHoloGerm A₁ c)) =
            embedHoloGermUp hk c := fun c => by
        rw [comapCLEHoloGerm_liftCLE_symm_embed hk A₁]
        have hcomp : comapCLEHoloGerm A₁.symm (comapCLEHoloGerm A₁ c) = c :=
          (comapCLEHoloGerm A₁).symm_apply_apply c
        simp [hcomp]
      have hfin_k := finite_step_of_quotient hk p' p'' A₁ B₁ f₁ s hreg hf₁_mem hp''_eq hfin
        hcomp_lift
      exact exists_cle_finite_injective_aux hp k (Nat.le_of_succ_le hk) A' hfin_k

theorem exists_cle_finite_injective_of_isPrime {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime) :
    ∃ (q : ℕ) (hq : q ≤ n) (A : Cn n ≃L[ℂ] Cn n),
      let p' := p.comap (comapCLEHoloGerm A).toRingHom
      let φ : HoloGerm q →+* HoloGerm n ⧸ p' :=
        (Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom
      Function.Injective φ ∧
      let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') := φ.toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p') := by
  let A₀ := ContinuousLinearEquiv.refl ℂ (Cn n)
  let p₀ := p.comap (comapCLEHoloGerm A₀).toRingHom
  let φ₀ : HoloGerm n →+* HoloGerm n ⧸ p₀ :=
    (Ideal.Quotient.mk p₀).comp (embedHoloGermUp (le_refl n)).toRingHom
  have hsurj : Function.Surjective φ₀ := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨g, ?_⟩
    change Ideal.Quotient.mk p₀ (embedHoloGermUp (le_refl n) g) = Ideal.Quotient.mk p₀ g
    rw [embedHoloGermUp_self]
  have hfin₀ : φ₀.Finite := RingHom.Finite.of_surjective φ₀ hsurj
  exact exists_cle_finite_injective_aux hp n (le_refl n) A₀ hfin₀

private noncomputable def slice0RingHomPP (q : ℕ) :
    HoloGerm (q + 1) →+* Filter.Germ (𝓝 (0 : ℂ)) ℂ where
  toFun h := ↑(fun w : ℂ => h.repFn (joinLast 0 w))
  map_one' := by
    change (↑(fun w : ℂ => (1 : HoloGerm (q + 1)).repFn (joinLast 0 w)) :
      Filter.Germ (𝓝 (0 : ℂ)) ℂ) = ↑(1 : ℂ → ℂ)
    rw [Filter.Germ.coe_eq]
    have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
      have hjoin0 : joinLast (0 : Cn q) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
        have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
          funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
            simp [joinLast, Cn.e]
        rw [hlin]
        exact continuous_id.smul continuous_const
      simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    exact ht.eventually (repFn_const_eventuallyEq (n := q + 1) 1)
  map_mul' h₁ h₂ := by
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
      have hjoin0 : joinLast (0 : Cn q) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
        have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
          funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
            simp [joinLast, Cn.e]
        rw [hlin]
        exact continuous_id.smul continuous_const
      simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    exact ht.eventually (repFn_mul_eventuallyEq h₁ h₂)
  map_zero' := by
    change (↑(fun w : ℂ => (0 : HoloGerm (q + 1)).repFn (joinLast 0 w)) :
      Filter.Germ (𝓝 (0 : ℂ)) ℂ) = ↑(0 : ℂ → ℂ)
    rw [Filter.Germ.coe_eq]
    have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
      have hjoin0 : joinLast (0 : Cn q) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
        have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
          funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
            simp [joinLast, Cn.e]
        rw [hlin]
        exact continuous_id.smul continuous_const
      simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    exact ht.eventually (repFn_const_eventuallyEq (n := q + 1) 0)
  map_add' h₁ h₂ := by
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
      have hjoin0 : joinLast (0 : Cn q) 0 = 0 := by
        apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
        have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
          funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
            simp [joinLast, Cn.e]
        rw [hlin]
        exact continuous_id.smul continuous_const
      simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    exact ht.eventually (repFn_add_eventuallyEq h₁ h₂)

private theorem polyToHoloGerm_eval_zero_left_poly {q : ℕ} (P : Polynomial (HoloGerm q)) :
    (fun w : ℂ => (polyToHoloGerm q P).repFn (joinLast 0 w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ => (P.map (HoloGerm.eval0AlgHom q).toRingHom).eval w := by
  have ht : Filter.Tendsto (fun w : ℂ => joinLast (0 : Cn q) w) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (q + 1))) := by
    have hjoin0 : joinLast (0 : Cn q) 0 = 0 := by
      apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
    have hc : Continuous (fun w : ℂ => joinLast (0 : Cn q) w) := by
      have hlin : (fun w : ℂ => joinLast (0 : Cn q) w) = fun w => w • Cn.e (Fin.last q) := by
        funext w; apply Cn.ext; intro idx; refine Fin.lastCases ?_ (fun i => ?_) idx <;>
          simp [joinLast, Cn.e]
      rw [hlin]
      exact continuous_id.smul continuous_const
    simpa [hjoin0] using hc.continuousAt (x := (0 : ℂ)) |>.tendsto
  have hslice_emb : ∀ a : HoloGerm q,
      slice0RingHomPP q (embedHoloGerm q a) = ↑(fun _ : ℂ => a.eval0) := fun a => by
    change (↑(fun w : ℂ => (embedHoloGerm q a).repFn (joinLast 0 w)) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) =
      ↑(fun _ : ℂ => a.eval0)
    rw [Filter.Germ.coe_eq]
    have hev : (embedHoloGerm q a).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => a.repFn (splitLeft q 1 z) :=
      Filter.Germ.coe_eq.mp (embedHoloGerm q a).coe_repFn
    refine (ht.eventually hev).mono fun w hw => ?_
    dsimp only at hw ⊢
    rw [hw, splitLeft_joinLast]
    exact congrArg Filter.Germ.value a.coe_repFn
  have hslice_last : slice0RingHomPP q (lastVarGerm q) = ↑(fun w : ℂ => w) := by
    change (↑(fun w : ℂ => (lastVarGerm q).repFn (joinLast 0 w)) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) =
      ↑(fun w : ℂ => w)
    rw [Filter.Germ.coe_eq]
    have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
      Filter.Germ.coe_eq.mp (lastVarGerm q).coe_repFn
    refine (ht.eventually hev).mono fun w hw => ?_
    dsimp only at hw ⊢
    rw [hw, lastCoord_joinLast]
  rw [← Filter.Germ.coe_eq]
  change slice0RingHomPP q (polyToHoloGerm q P) =
    ↑(fun w : ℂ => (P.map (HoloGerm.eval0AlgHom q).toRingHom).eval w)
  unfold polyToHoloGerm
  change slice0RingHomPP q (Polynomial.eval₂ (embedHoloGerm q).toRingHom (lastVarGerm q) P) = _
  rw [Polynomial.eval₂_eq_sum_range, map_sum]
  have hsum_germ :
      (∑ i ∈ Finset.range (P.natDegree + 1),
        slice0RingHomPP q ((embedHoloGerm q).toRingHom (P.coeff i) * lastVarGerm q ^ i)) =
      ↑(fun w : ℂ => ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval0 * w ^ i) := by
    induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, map_mul, map_pow]
      change slice0RingHomPP q (embedHoloGerm q (P.coeff i)) *
          slice0RingHomPP q (lastVarGerm q) ^ i + _ = _
      rw [hslice_emb, hslice_last]
      change (↑(fun _ : ℂ => (P.coeff i).eval0) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) *
          (↑(fun w : ℂ => w) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) ^ i +
          ↑(fun w : ℂ => ∑ j ∈ s, (P.coeff j).eval0 * w ^ j) = _
      have hpow : (↑(fun w : ℂ => w) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) ^ i =
          ↑(fun w : ℂ => w ^ i) := rfl
      rw [hpow, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
      exact Filter.Eventually.of_forall fun w => by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [Finset.sum_insert hi]
  rw [hsum_germ, Filter.Germ.coe_eq]
  refine Filter.Eventually.of_forall fun w => ?_
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rfl

private theorem iteratedDeriv_eval_poly_zero (Q : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => Q.eval w) 0 = (k.factorial : ℂ) * Q.coeff k := by
  have heq : (fun w : ℂ => Q.eval w) =
      ∑ i ∈ Finset.range (max Q.natDegree k + 1), fun w => Q.coeff i * w ^ i := by
    funext w
    rw [Finset.sum_apply, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _))]
  rw [heq]
  have hcont : ∀ i ∈ Finset.range (max Q.natDegree k + 1),
      ContDiffAt ℂ k (fun w : ℂ => Q.coeff i * w ^ i) 0 := fun i _ =>
    ((differentiable_const _).mul (differentiable_id.pow i)).contDiff.contDiffAt
  rw [iteratedDeriv_sum hcont]
  have hk_mem : k ∈ Finset.range (max Q.natDegree k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  rw [Finset.sum_eq_single k]
  · rw [iteratedDeriv_const_mul_field (Q.coeff k) (fun w : ℂ => w ^ k),
      iteratedDeriv_fun_pow_zero]
    simp [mul_comm]
  · intro i _ hik
    rw [iteratedDeriv_const_mul_field (Q.coeff i) (fun w : ℂ => w ^ i),
      iteratedDeriv_fun_pow_zero]
    simp [hik.symm]
  · intro hnot; exact absurd hk_mem hnot

theorem distinguished_minpoly_of_mem_maxIdeal {q n : ℕ} {hq : q ≤ n}
    {p' : Ideal (HoloGerm n)} (hp' : p'.IsPrime)
    (hinj : Function.Injective ((Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom))
    (hfin : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p'))
    {g : HoloGerm n} (hg : g ∈ maxIdeal n) :
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom).toAlgebra
    let P := minpoly (HoloGerm q) (Ideal.Quotient.mk p' g)
    IsDistinguishedPoly P ∧ 1 ≤ P.natDegree ∧
      Irreducible (P.map (algebraMap (HoloGerm q) (FractionRing (HoloGerm q)))) := by
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
    ((Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom).toAlgebra
  have _ := hinj
  have : p'.IsPrime := hp'
  have : IsDomain (HoloGerm n ⧸ p') := Ideal.Quotient.isDomain p'
  let s : HoloGerm n ⧸ p' := Ideal.Quotient.mk p' g
  have hs : IsIntegral (HoloGerm q) s := Algebra.IsIntegral.isIntegral s
  let P := minpoly (HoloGerm q) s
  have hP_monic : P.Monic := minpoly.monic hs
  have hP_deg_pos : 1 ≤ P.natDegree := minpoly.natDegree_pos hs
  have hP_irr : Irreducible P := minpoly.irreducible hs
  have hP_irr_K : Irreducible (P.map (algebraMap (HoloGerm q) (FractionRing (HoloGerm q)))) :=
    (hP_monic.irreducible_iff_irreducible_map_fraction_map).1 hP_irr
  have hp'_le_max : p' ≤ maxIdeal n := by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal n]
    exact IsLocalRing.le_maximalIdeal hp'.ne_top
  let πS : (HoloGerm n ⧸ p') →+* ℂ :=
    Ideal.Quotient.lift p' (HoloGerm.eval0AlgHom n).toRingHom fun x hx => by
      change (HoloGerm.eval0AlgHom n) x = 0
      exact (mem_maxIdeal_iff x).mp (hp'_le_max hx)
  have hπS_alg : ∀ a : HoloGerm q, πS (algebraMap (HoloGerm q) (HoloGerm n ⧸ p') a) = a.eval0 :=
    fun a => eval0_embedHoloGermUp hq a
  have hπS_s : πS s = 0 := (mem_maxIdeal_iff g).mp hg
  have haev0 := congrArg πS (minpoly.aeval (HoloGerm q) s)
  rw [map_zero] at haev0
  change πS (Polynomial.aeval s P) = 0 at haev0
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at haev0
  have hcomp_π : πS.comp (algebraMap (HoloGerm q) (HoloGerm n ⧸ p')) =
      (HoloGerm.eval0AlgHom q).toRingHom := RingHom.ext hπS_alg
  rw [hcomp_π, hπS_s, Polynomial.eval₂_at_zero] at haev0
  let Q₀ : Polynomial ℂ := P.map (HoloGerm.eval0AlgHom q).toRingHom
  have hQ₀_monic : Q₀.Monic := hP_monic.map _
  have hQ₀_deg : Q₀.natDegree = P.natDegree := hP_monic.natDegree_map _
  have hQ₀_coeff0 : Q₀.coeff 0 = 0 := by
    rw [Polynomial.coeff_map]
    exact haev0
  let S_nz : Set ℕ := {j : ℕ | Q₀.coeff j ≠ 0}
  have hdeg_mem : P.natDegree ∈ S_nz := by
    change Q₀.coeff P.natDegree ≠ 0
    rw [← hQ₀_deg, hQ₀_monic.coeff_natDegree]
    exact one_ne_zero
  have hS_ne : S_nz.Nonempty := ⟨P.natDegree, hdeg_mem⟩
  classical
  let r : ℕ := Nat.find hS_ne
  have hr_spec : Q₀.coeff r ≠ 0 := Nat.find_spec hS_ne
  have hr_le : r ≤ P.natDegree := Nat.find_min' hS_ne hdeg_mem
  have hr_lt : ∀ j < r, Q₀.coeff j = 0 := fun j hj => by
    by_contra hne
    exact (Nat.lt_find_iff hS_ne j).mp hj j le_rfl hne
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_spec
    exact hr_spec hQ₀_coeff0
  have hev_slice := polyToHoloGerm_eval_zero_left_poly P
  have hreg : IsRegularInLast (polyToHoloGerm q P) r := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hev_slice.iteratedDeriv_eq j, iteratedDeriv_eval_poly_zero, hr_lt j hj, mul_zero]
    · rw [hev_slice.iteratedDeriv_eq r, iteratedDeriv_eval_poly_zero]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr r.factorial_ne_zero) hr_spec
  obtain ⟨⟨u, W⟩, ⟨hu, hW, heq_P⟩, _⟩ := weierstrass_preparation_of_regular hreg
  dsimp only at hu hW heq_P
  have hW_deg : W.natDegree = r := weierstrass_preparation_natDegree_eq hreg hu hW heq_P
  let Q := P /ₘ W
  let R := P %ₘ W
  have hR_deg : R.degree < (W.natDegree : WithBot ℕ) := by
    rw [← Polynomial.degree_eq_natDegree hW.monic.ne_zero]
    exact Polynomial.degree_modByMonic_lt P hW.monic
  have hPR : P = Q * W + R := by
    dsimp only [Q, R]
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    ring
  have h1 : polyToHoloGerm q P = polyToHoloGerm q Q * polyToHoloGerm q W + polyToHoloGerm q R := by
    conv_lhs => rw [hPR]
    rw [map_add, map_mul]
  have h2 : polyToHoloGerm q P = u * polyToHoloGerm q W + polyToHoloGerm q 0 := by
    rw [heq_P, map_zero, add_zero]
  have hdeg0 : (0 : Polynomial (HoloGerm q)).degree < (W.natDegree : WithBot ℕ) := by
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe W.natDegree
  have huniq : (polyToHoloGerm q Q, R) = (u, (0 : Polynomial (HoloGerm q))) :=
    (weierstrass_division_distinguished hW (polyToHoloGerm q P)).unique ⟨hR_deg, h1⟩ ⟨hdeg0, h2⟩
  have hR0 : R = 0 := congrArg Prod.snd huniq
  have hPWQ : P = Q * W := by rw [hPR, hR0, add_zero]
  let ιK := algebraMap (HoloGerm q) (FractionRing (HoloGerm q))
  have hPK_fac : P.map ιK = (Q.map ιK) * (W.map ιK) := by rw [hPWQ, Polynomial.map_mul]
  have hW_K_not_unit : ¬ IsUnit (W.map ιK) := by
    intro hWu
    have hdeg_zero := Polynomial.natDegree_eq_zero_of_isUnit hWu
    rw [hW.monic.natDegree_map ιK, hW_deg] at hdeg_zero
    omega
  have hQ_K_unit : IsUnit (Q.map ιK) :=
    (hP_irr_K.isUnit_or_isUnit hPK_fac).resolve_right hW_K_not_unit
  have hQ_monic : Q.Monic := by
    rw [hPWQ] at hP_monic
    exact hW.monic.of_mul_monic_right hP_monic
  have hQ_deg0 : Q.natDegree = 0 := by
    rw [← hQ_monic.natDegree_map ιK]
    exact Polynomial.natDegree_eq_zero_of_isUnit hQ_K_unit
  have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg0
  have hP_eq_W : P = W := by rw [hPWQ, hQ_one, one_mul]
  have hP_dist : IsDistinguishedPoly P := by
    rw [hP_eq_W]
    exact hW
  exact ⟨hP_dist, hP_deg_pos, hP_irr_K⟩

private theorem multivariable_weierstrass_reduction_aux (q : ℕ) :
    ∀ (m : ℕ) (P_coord : Fin m → Polynomial (HoloGerm q)),
      (∀ j, IsDistinguishedPoly (P_coord j)) → ∀ g : HoloGerm (q + m),
      ∃ gtilde : MvPolynomial (Fin m) (HoloGerm q),
        g - MvPolynomial.eval₂Hom (embedHoloGermUp (Nat.le_add_right q m)).toRingHom
            (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) gtilde ∈
          Ideal.span (Set.range fun j : Fin m =>
            Polynomial.eval₂ (embedHoloGermUp (Nat.le_add_right q m)).toRingHom
              (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_coord j))
  | 0, _, _, g => by
    refine ⟨MvPolynomial.C g, ?_⟩
    have heq : MvPolynomial.eval₂Hom (embedHoloGermUp (Nat.le_add_right q 0)).toRingHom
        (fun j : Fin 0 => coordGerm (q + 0) ⟨q + j.val, by omega⟩) (MvPolynomial.C g) = g := by
      simp only [MvPolynomial.eval₂Hom_C]
      exact embedHoloGermUp_self q g
    rw [heq, sub_self]
    exact Ideal.zero_mem _
  | m + 1, P_coord, hP, g => by
    let hqm : q ≤ q + m := Nat.le_add_right q m
    let hqm1 : q ≤ q + (m + 1) := Nat.le_add_right q (m + 1)
    let W : Polynomial (HoloGerm (q + m)) :=
      (P_coord (Fin.last m)).map (embedHoloGermUp hqm).toRingHom
    have hW_dist : IsDistinguishedPoly W := by
      refine ⟨⟨fun {i} hi => ?_⟩, (hP (Fin.last m)).monic.map _⟩
      rw [(hP (Fin.last m)).monic.natDegree_map] at hi
      rw [Polynomial.coeff_map, mem_maxIdeal_iff]
      change (embedHoloGermUp hqm ((P_coord (Fin.last m)).coeff i)).eval0 = 0
      rw [eval0_embedHoloGermUp, ← mem_maxIdeal_iff]
      exact (hP (Fin.last m)).mem hi
    obtain ⟨⟨q₀, r⟩, ⟨_, hg_eq⟩, _⟩ := weierstrass_division_distinguished hW_dist g
    dsimp only at hg_eq
    let P_prev : Fin m → Polynomial (HoloGerm q) := fun j => P_coord j.castSucc
    have hP_prev : ∀ j, IsDistinguishedPoly (P_prev j) := fun j => hP j.castSucc
    have hih : ∀ i : ℕ, ∃ rtilde : MvPolynomial (Fin m) (HoloGerm q),
        r.coeff i - MvPolynomial.eval₂Hom (embedHoloGermUp hqm).toRingHom
            (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) rtilde ∈
          Ideal.span (Set.range fun j : Fin m =>
            Polynomial.eval₂ (embedHoloGermUp hqm).toRingHom
              (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_prev j)) :=
      fun i => multivariable_weierstrass_reduction_aux q m P_prev hP_prev (r.coeff i)
    choose rt hrt using hih
    let gtilde : MvPolynomial (Fin (m + 1)) (HoloGerm q) :=
      ∑ i ∈ Finset.range (r.natDegree + 1),
        MvPolynomial.rename Fin.castSucc (rt i) * MvPolynomial.X (Fin.last m) ^ i
    refine ⟨gtilde, ?_⟩
    let I_curr := Ideal.span (Set.range fun j : Fin (m + 1) =>
      Polynomial.eval₂ (embedHoloGermUp hqm1).toRingHom
        (coordGerm (q + (m + 1)) ⟨q + j.val, by omega⟩) (P_coord j))
    have hlast_var : lastVarGerm (q + m) = coordGerm (q + (m + 1)) ⟨q + m, by omega⟩ := by
      ext1
      change (↑(lastCoord (q + m)) : Filter.Germ (𝓝 (0 : Cn (q + m + 1))) ℂ) =
        (↑(fun z : Cn (q + m + 1) => z ⟨q + m, by omega⟩) :
          Filter.Germ (𝓝 (0 : Cn (q + m + 1))) ℂ)
      congr 1
    have hlast_var' :
        coordGerm (q + (m + 1)) ⟨q + (Fin.last m).val, by omega⟩ = lastVarGerm (q + m) := by
      rw [hlast_var]
      exact congrArg (coordGerm (q + (m + 1))) (Fin.ext rfl)
    have hcomp_emb : ∀ a : HoloGerm q,
        embedHoloGerm (q + m) (embedHoloGermUp hqm a) = embedHoloGermUp hqm1 a := fun a => by
      rw [← embedHoloGermUp_succ (q + m), embedHoloGermUp_comp hqm (Nat.le_succ (q + m))]
    have hcomp_coord : ∀ j : Fin m,
        embedHoloGerm (q + m) (coordGerm (q + m) ⟨q + j.val, by omega⟩) =
          coordGerm (q + (m + 1)) ⟨q + j.castSucc.val, by omega⟩ := fun j => by
      rw [embedHoloGerm_coordGerm]
      exact congrArg (coordGerm (q + (m + 1))) (Fin.ext rfl)
    have hW_gen : polyToHoloGerm (q + m) W ∈ I_curr := by
      have hW_eq : polyToHoloGerm (q + m) W =
          Polynomial.eval₂ (embedHoloGermUp hqm1).toRingHom
            (coordGerm (q + (m + 1)) ⟨q + m, by omega⟩) (P_coord (Fin.last m)) := by
        have h_f : (embedHoloGerm (q + m)).toRingHom.comp (embedHoloGermUp hqm).toRingHom =
            (embedHoloGermUp hqm1).toRingHom := RingHom.ext fun a => hcomp_emb a
        rw [polyToHoloGerm_def]
        dsimp only [W]
        rw [Polynomial.eval₂_map, hlast_var, h_f]
      rw [hW_eq]
      exact Ideal.subset_span ⟨Fin.last m, rfl⟩
    have hdiff_r : polyToHoloGerm (q + m) r -
        MvPolynomial.eval₂Hom (embedHoloGermUp hqm1).toRingHom
          (fun j : Fin (m + 1) => coordGerm (q + (m + 1)) ⟨q + j.val, by omega⟩) gtilde ∈ I_curr := by
      have hpoly_r : polyToHoloGerm (q + m) r =
          ∑ i ∈ Finset.range (r.natDegree + 1),
            embedHoloGerm (q + m) (r.coeff i) * lastVarGerm (q + m) ^ i := by
        rw [polyToHoloGerm_def, Polynomial.eval₂_eq_sum_range]
        rfl
      have heval_gtilde : MvPolynomial.eval₂Hom (embedHoloGermUp hqm1).toRingHom
            (fun j : Fin (m + 1) => coordGerm (q + (m + 1)) ⟨q + j.val, by omega⟩) gtilde =
          ∑ i ∈ Finset.range (r.natDegree + 1),
            embedHoloGerm (q + m) (MvPolynomial.eval₂Hom (embedHoloGermUp hqm).toRingHom
              (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) (rt i)) *
              lastVarGerm (q + m) ^ i := by
        dsimp only [gtilde]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h_right : coordGerm (q + (m + 1)) ⟨q + (Fin.last m).val, by omega⟩ =
            lastVarGerm (q + m) := by
          rw [hlast_var]
          exact congrArg (coordGerm (q + (m + 1))) (Fin.ext (by simp))
        have h_left : MvPolynomial.eval₂Hom (embedHoloGermUp hqm1).toRingHom
              ((fun j : Fin (m + 1) => coordGerm (q + (m + 1)) ⟨q + j.val, by omega⟩) ∘
                Fin.castSucc) (rt i) =
            embedHoloGerm (q + m) (MvPolynomial.eval₂Hom (embedHoloGermUp hqm).toRingHom
              (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) (rt i)) := by
          have h_f : (embedHoloGermUp hqm1).toRingHom =
              (embedHoloGerm (q + m)).toRingHom.comp (embedHoloGermUp hqm).toRingHom :=
            RingHom.ext fun a => (hcomp_emb a).symm
          have h_x : ((fun j : Fin (m + 1) => coordGerm (q + (m + 1)) ⟨q + j.val, by omega⟩) ∘
                Fin.castSucc) =
              (embedHoloGerm (q + m)).toRingHom ∘
                fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩ :=
            funext fun j => (hcomp_coord j).symm
          change _ = (embedHoloGerm (q + m)).toRingHom
            (MvPolynomial.eval₂Hom (embedHoloGermUp hqm).toRingHom
              (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) (rt i))
          rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, h_f, h_x]
          rfl
        rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', h_right, MvPolynomial.eval₂Hom_rename,
          h_left]
      rw [hpoly_r, heval_gtilde, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem I_curr fun i _ => ?_
      rw [← sub_mul, ← map_sub]
      refine Ideal.mul_mem_right _ I_curr ?_
      have hi_mem := hrt i
      let φ_step : HoloGerm (q + m) →+* HoloGerm (q + (m + 1)) :=
        (embedHoloGerm (q + m)).toRingHom
      have himg : φ_step (r.coeff i - MvPolynomial.eval₂Hom (embedHoloGermUp hqm).toRingHom
            (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) (rt i)) ∈
          Ideal.map φ_step (Ideal.span (Set.range fun j : Fin m =>
            Polynomial.eval₂ (embedHoloGermUp hqm).toRingHom
              (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_prev j))) :=
        Ideal.mem_map_of_mem φ_step hi_mem
      have hmap_le : Ideal.map φ_step (Ideal.span (Set.range fun j : Fin m =>
            Polynomial.eval₂ (embedHoloGermUp hqm).toRingHom
              (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_prev j))) ≤ I_curr := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        have hgen : φ_step (Polynomial.eval₂ (embedHoloGermUp hqm).toRingHom
              (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_prev j)) =
            Polynomial.eval₂ (embedHoloGermUp hqm1).toRingHom
              (coordGerm (q + (m + 1)) ⟨q + j.castSucc.val, by omega⟩) (P_coord j.castSucc) := by
          dsimp only [φ_step, P_prev]
          rw [Polynomial.hom_eval₂]
          congr 1
          · exact RingHom.ext fun a => hcomp_emb a
          · exact hcomp_coord j
        rw [hgen]
        exact Ideal.subset_span ⟨j.castSucc, rfl⟩
      exact hmap_le himg
    have hg_diff : g - polyToHoloGerm (q + m) r ∈ I_curr := by
      rw [hg_eq, add_sub_cancel_right]
      exact Ideal.mul_mem_left I_curr q₀ hW_gen
    have hsum := I_curr.add_mem hg_diff hdiff_r
    simpa only [sub_add_sub_cancel] using hsum

theorem multivariable_weierstrass_reduction {q n : ℕ} (hq : q ≤ n)
    (P_coord : Fin (n - q) → Polynomial (HoloGerm q))
    (hP : ∀ j, IsDistinguishedPoly (P_coord j)) (g : HoloGerm n) :
    ∃ gtilde : MvPolynomial (Fin (n - q)) (HoloGerm q),
      g - evalMvPolyHoloGerm hq gtilde ∈
        Ideal.span (Set.range fun j : Fin (n - q) => polyToHoloGermAt hq j (P_coord j)) := by
  revert hq P_coord hP g
  intro hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  intro P_coord hP g
  let e : Fin m ≃ Fin ((q + m) - q) := finCongr (Nat.add_sub_cancel_left q m).symm
  obtain ⟨gtilde₀, hgtilde₀⟩ := multivariable_weierstrass_reduction_aux q m
    (fun j => P_coord (e j)) (fun j => hP (e j)) g
  refine ⟨MvPolynomial.rename e gtilde₀, ?_⟩
  have heval : evalMvPolyHoloGerm (Nat.le_add_right q m) (MvPolynomial.rename e gtilde₀) =
      MvPolynomial.eval₂Hom (embedHoloGermUp (Nat.le_add_right q m)).toRingHom
        (fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩) gtilde₀ := by
    change MvPolynomial.eval₂Hom (embedHoloGermUp (Nat.le_add_right q m)).toRingHom _
        (MvPolynomial.rename e gtilde₀) = _
    have h_x : ((fun j : Fin ((q + m) - q) =>
          coordGerm (q + m) ⟨q + j.val, by have := j.isLt; omega⟩) ∘ ⇑e) =
        fun j : Fin m => coordGerm (q + m) ⟨q + j.val, by omega⟩ :=
      funext fun j => congrArg (coordGerm (q + m)) (Fin.ext (by simp [e]))
    rw [MvPolynomial.eval₂Hom_rename, h_x]
  have hspan_eq : Ideal.span (Set.range fun j : Fin ((q + m) - q) =>
        polyToHoloGermAt (Nat.le_add_right q m) j (P_coord j)) =
      Ideal.span (Set.range fun j : Fin m =>
        Polynomial.eval₂ (embedHoloGermUp (Nat.le_add_right q m)).toRingHom
          (coordGerm (q + m) ⟨q + j.val, by omega⟩) (P_coord (e j))) := by
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨e.symm j, ?_⟩
      change Polynomial.eval₂ (embedHoloGermUp (Nat.le_add_right q m)).toRingHom
          (coordGerm (q + m) ⟨q + (e (e.symm j)).val, by omega⟩) (P_coord (e (e.symm j))) =
        polyToHoloGermAt (Nat.le_add_right q m) j (P_coord j)
      have hj_eq : (⟨q + (e (e.symm j)).val, by omega⟩ : Fin (q + m)) =
          ⟨q + j.val, by have := j.isLt; omega⟩ := Fin.ext (by simp)
      rw [hj_eq, Equiv.apply_symm_apply, polyToHoloGermAt_def]
    · rintro ⟨j, rfl⟩
      refine ⟨e j, ?_⟩
      have hj_eq : (⟨q + (e j).val, by have := (e j).isLt; omega⟩ : Fin (q + m)) =
          ⟨q + j.val, by omega⟩ := Fin.ext (by simp [e])
      change polyToHoloGermAt (Nat.le_add_right q m) (e j) (P_coord (e j)) = _
      rw [polyToHoloGermAt_def, hj_eq]
  rw [heval, hspan_eq]
  exact hgtilde₀

theorem poly_subst_clear_denom {q n : ℕ} (hq : q ≤ n) (δ : HoloGerm q) (ξ : HoloGerm n)
    (Q_coord : Fin (n - q) → Polynomial (HoloGerm q))
    (gtilde : MvPolynomial (Fin (n - q)) (HoloGerm q)) :
    ∃ (N : ℕ) (H : Polynomial (HoloGerm q)),
      (embedHoloGermUp hq δ) ^ N * evalMvPolyHoloGerm hq gtilde - evalPolyHoloGerm hq ξ H ∈
        Ideal.span (Set.range fun j : Fin (n - q) =>
          embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm hq ξ (Q_coord j)) := by
  let I := Ideal.span (Set.range fun j : Fin (n - q) =>
    embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
      evalPolyHoloGerm hq ξ (Q_coord j))
  induction gtilde using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C a, ?_⟩
    have heval_C : evalMvPolyHoloGerm hq (MvPolynomial.C a) = embedHoloGermUp hq a := by
      dsimp only [evalMvPolyHoloGerm]
      simp
    rw [pow_zero, one_mul, heval_C, evalPolyHoloGerm_C, sub_self]
    exact I.zero_mem
  | add p₁ p₂ hp₁ hp₂ =>
    rcases hp₁ with ⟨N₁, H₁, hH₁⟩
    rcases hp₂ with ⟨N₂, H₂, hH₂⟩
    refine ⟨N₁ + N₂, Polynomial.C (δ ^ N₂) * H₁ + Polynomial.C (δ ^ N₁) * H₂, ?_⟩
    have h1 : (embedHoloGermUp hq δ) ^ (N₁ + N₂) * evalMvPolyHoloGerm hq (p₁ + p₂) -
        evalPolyHoloGerm hq ξ (Polynomial.C (δ ^ N₂) * H₁ + Polynomial.C (δ ^ N₁) * H₂) =
        (embedHoloGermUp hq δ) ^ N₂ *
          ((embedHoloGermUp hq δ) ^ N₁ * evalMvPolyHoloGerm hq p₁ - evalPolyHoloGerm hq ξ H₁) +
        (embedHoloGermUp hq δ) ^ N₁ *
          ((embedHoloGermUp hq δ) ^ N₂ * evalMvPolyHoloGerm hq p₂ - evalPolyHoloGerm hq ξ H₂) := by
      rw [map_add, map_add, map_mul, map_mul, evalPolyHoloGerm_C, evalPolyHoloGerm_C, map_pow,
        map_pow, pow_add]
      ring
    rw [h1]
    exact I.add_mem (I.mul_mem_left _ hH₁) (I.mul_mem_left _ hH₂)
  | mul_X p j hp =>
    rcases hp with ⟨N₁, H₁, hH₁⟩
    refine ⟨N₁ + 1, H₁ * Q_coord j, ?_⟩
    have hX : evalMvPolyHoloGerm hq (p * MvPolynomial.X j) =
        evalMvPolyHoloGerm hq p * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ := by
      simp [evalMvPolyHoloGerm]
    have hmem_j : embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
        evalPolyHoloGerm hq ξ (Q_coord j) ∈ I :=
      Ideal.subset_span ⟨j, rfl⟩
    have h1 : (embedHoloGermUp hq δ) ^ (N₁ + 1) * evalMvPolyHoloGerm hq (p * MvPolynomial.X j) -
        evalPolyHoloGerm hq ξ (H₁ * Q_coord j) =
        ((embedHoloGermUp hq δ) ^ N₁ * evalMvPolyHoloGerm hq p - evalPolyHoloGerm hq ξ H₁) *
          (embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) +
        evalPolyHoloGerm hq ξ H₁ *
          (embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm hq ξ (Q_coord j)) := by
      rw [hX, map_mul]
      ring
    rw [h1]
    exact I.add_mem (I.mul_mem_right _ hH₁) (I.mul_mem_left _ hmem_j)

/-! ### 4. Bundled `PrimeParamData` and polydisc local parametrization -/

/-- Rückert local parametrization data for a prime ideal `p` of `O_n`. -/
structure PrimeParamData {n : ℕ} (p : Ideal (HoloGerm n)) where
  q : ℕ
  hq_le : q ≤ n
  A : Cn n ≃L[ℂ] Cn n
  inj_base :
    Function.Injective
      ((Ideal.Quotient.mk (p.comap (comapCLEHoloGerm A).toRingHom)).comp
        (embedHoloGermUp hq_le).toRingHom)
  finite_base :
    let p' := p.comap (comapCLEHoloGerm A).toRingHom
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hq_le).toRingHom).toAlgebra
    Module.Finite (HoloGerm q) (HoloGerm n ⧸ p')
  P_coord : Fin (n - q) → Polynomial (HoloGerm q)
  hP_coord_dist : ∀ j : Fin (n - q), IsDistinguishedPoly (P_coord j)
  hP_coord_mem : ∀ j : Fin (n - q),
    polyToHoloGermAt hq_le j (P_coord j) ∈ p.comap (comapCLEHoloGerm A).toRingHom
  c_prim : Fin (n - q) → ℂ
  P_prim : Polynomial (HoloGerm q)
  hP_prim_dist : IsDistinguishedPoly P_prim
  hP_prim_deg : 1 ≤ P_prim.natDegree
  hP_prim_mem :
    evalPolyHoloGerm hq_le
        (∑ j : Fin (n - q), c_prim j • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P_prim ∈
      p.comap (comapCLEHoloGerm A).toRingHom
  δ : HoloGerm q
  discRes : HoloGerm q
  hδ_ne : δ ≠ 0
  hdiscRes_ne : discRes ≠ 0
  Q_coord : Fin (n - q) → Polynomial (HoloGerm q)
  hQ_coord_deg : ∀ j : Fin (n - q), (Q_coord j).degree < (P_prim.natDegree : WithBot ℕ)
  hQ_coord_mem : ∀ j : Fin (n - q),
    embedHoloGermUp hq_le δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
      evalPolyHoloGerm hq_le
        (∑ i : Fin (n - q), c_prim i • coordGerm n ⟨q + i.val, by have := i.isLt; omega⟩) (Q_coord j) ∈
      p.comap (comapCLEHoloGerm A).toRingHom
  U_bez : Polynomial (HoloGerm q)
  V_bez : Polynomial (HoloGerm q)
  hbez : U_bez * P_prim + V_bez * P_prim.derivative = Polynomial.C discRes
  dvd_P_prim_of_mem : ∀ H : Polynomial (HoloGerm q),
    evalPolyHoloGerm hq_le
        (∑ j : Fin (n - q), c_prim j • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) H ∈
      p.comap (comapCLEHoloGerm A).toRingHom → P_prim ∣ H

/-- Pullback prime ideal `p'` in the rotated coordinates `D.A`. -/
noncomputable def PrimeParamData.p' {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p) :
    Ideal (HoloGerm n) :=
  p.comap (comapCLEHoloGerm D.A).toRingHom

/-- Primitive linear combination `ξ = ∑ c_j z_{q+j}` of the fibre coordinates. -/
noncomputable def PrimeParamData.ξ {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p) :
    HoloGerm n :=
  ∑ j : Fin (n - D.q), D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩

/-- Combined discriminant germ `d = δ * discRes ∈ O_q \ {0}`. -/
noncomputable def PrimeParamData.d {n : ℕ} {p : Ideal (HoloGerm n)} (D : PrimeParamData p) :
    HoloGerm D.q :=
  D.δ * D.discRes

private theorem repFn_eventually_zero {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (0 : HoloGerm n).coe_repFn

private theorem repFn_eventually_one {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (1 : HoloGerm n).coe_repFn

private theorem repFn_eventually_sub {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  have heq : a - b = a + algebraMap ℂ (HoloGerm n) (-1) * b := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hadd := repFn_add_eventuallyEq a (algebraMap ℂ (HoloGerm n) (-1) * b)
  have hmul := repFn_mul_eventuallyEq (algebraMap ℂ (HoloGerm n) (-1)) b
  have hc := repFn_const_eventuallyEq (n := n) (-1)
  filter_upwards [hadd, hmul, hc] with z hza hzm hzc
  rw [heq, hza, hzm, hzc]
  ring

private theorem repFn_eventually_pow {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_eventually_one
  | k + 1 => by
    have hmul := repFn_mul_eventuallyEq (a ^ k) a
    have ih := repFn_eventually_pow a k
    filter_upwards [hmul, ih] with z hz hzk
    rw [pow_succ, pow_succ, hz, hzk]

private theorem repFn_eventually_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_eventually_zero
  | @insert i s hi ih =>
    have hadd := repFn_add_eventuallyEq (f i) (∑ j ∈ s, f j)
    filter_upwards [hadd, ih] with z hza hzs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hza, hzs]

private theorem repFn_eventually_smul_complex {n : ℕ} (c : ℂ) (a : HoloGerm n) :
    (c • a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => c * a.repFn z := by
  rw [Algebra.smul_def]
  have hmul := repFn_mul_eventuallyEq (algebraMap ℂ (HoloGerm n) c) a
  have hc := repFn_const_eventuallyEq (n := n) c
  filter_upwards [hmul, hc] with z hzm hzc
  rw [hzm, hzc]

private theorem repFn_eventually_embedUp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_eventually_coord {n : ℕ} (k : Fin n) :
    (coordGerm n k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z k :=
  Filter.Germ.coe_eq.mp (coordGerm n k).coe_repFn

private theorem repFn_eventually_evalPolyHoloGerm {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n)
    (P : Polynomial (HoloGerm q)) :
    (evalPolyHoloGerm hq ξ P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (ξ.repFn z) := by
  rw [evalPolyHoloGerm_def, Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_eventually_sum (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k := fun k _ => by
    have hmul := repFn_mul_eventuallyEq (embedHoloGermUp hq (P.coeff k)) (ξ ^ k)
    have hemb := repFn_eventually_embedUp hq (P.coeff k)
    have hpow := repFn_eventually_pow ξ k
    filter_upwards [hmul, hemb, hpow] with z hzm hze hzp
    change (embedHoloGermUp hq (P.coeff k) * ξ ^ k).repFn z = _
    rw [hzm, hze, hzp]
  have hall : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn z =
        (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k :=
    (Filter.eventually_all_finset _).mpr hterm
  filter_upwards [hsum, hall] with z hzs hzt
  rw [hzs]
  simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl hzt

private theorem repFn_eventually_polyToHoloGermAt {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q))
    (P : Polynomial (HoloGerm q)) :
    (polyToHoloGermAt hq j P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (z ⟨q + j.val, by have := j.isLt; omega⟩) := by
  have heq : polyToHoloGermAt hq j P =
      evalPolyHoloGerm hq (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P := by
    rw [polyToHoloGermAt_def, evalPolyHoloGerm_def]
  rw [heq]
  have hev := repFn_eventually_evalPolyHoloGerm hq
    (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P
  have hc := repFn_eventually_coord (n := n) ⟨q + j.val, by have := j.isLt; omega⟩
  filter_upwards [hev, hc] with z hze hzc
  rw [hze, hzc]

private theorem polyEvalAt_coeff_of_zero {q : ℕ} {z' : Cn q}
    (h0 : (0 : HoloGerm q).repFn z' = 0) (P : Polynomial (HoloGerm q)) (k : ℕ) :
    (polyEvalAt P z').coeff k = (P.coeff k).repFn z' := by
  rw [polyEvalAt, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · have hgt : P.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, h0]

private theorem polyEvalAt_zero_eventually {q : ℕ} :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (0 : Polynomial (HoloGerm q)) z' = 0 := by
  filter_upwards [repFn_eventually_zero] with z' hz0
  ext k
  rw [polyEvalAt_coeff_of_zero hz0, Polynomial.coeff_zero, Polynomial.coeff_zero, hz0]

private theorem polyEvalAt_C_eventually {q : ℕ} (c : HoloGerm q) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.C c) z' = Polynomial.C (c.repFn z') := by
  filter_upwards [repFn_eventually_zero] with z' hz0
  ext k
  rw [polyEvalAt_coeff_of_zero hz0]
  cases k with
  | zero => simp
  | succ k => simp [hz0]

private theorem polyEvalAt_X_eventually (q : ℕ) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.X : Polynomial (HoloGerm q)) z' = Polynomial.X := by
  filter_upwards [repFn_eventually_zero, repFn_eventually_one] with z' hz0 hz1
  ext k
  rw [polyEvalAt_coeff_of_zero hz0, Polynomial.coeff_X, Polynomial.coeff_X]
  split_ifs
  · exact hz1
  · exact hz0

private theorem polyEvalAt_add_eventually {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A + B) z' = polyEvalAt A z' + polyEvalAt B z' := by
  let N := max (A + B).natDegree (max A.natDegree B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A + B).coeff k).repFn z' = (A.coeff k).repFn z' + (B.coeff k).repFn z' := fun k _ => by
    rw [Polynomial.coeff_add]
    exact repFn_add_eventuallyEq (A.coeff k) (B.coeff k)
  filter_upwards [repFn_eventually_zero, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
  ext k
  rw [Polynomial.coeff_add, polyEvalAt_coeff_of_zero hz0, polyEvalAt_coeff_of_zero hz0,
    polyEvalAt_coeff_of_zero hz0]
  by_cases hkn : k < N
  · exact hk k (Finset.mem_range.mpr hkn)
  · have h1 : (A + B).natDegree < k := by omega
    have h2 : A.natDegree < k := by omega
    have h3 : B.natDegree < k := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2,
      Polynomial.coeff_eq_zero_of_natDegree_lt h3, hz0]

private theorem polyEvalAt_sub_eventually {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A - B) z' = polyEvalAt A z' - polyEvalAt B z' := by
  let N := max (A - B).natDegree (max A.natDegree B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A - B).coeff k).repFn z' = (A.coeff k).repFn z' - (B.coeff k).repFn z' := fun k _ => by
    rw [Polynomial.coeff_sub]
    exact repFn_eventually_sub (A.coeff k) (B.coeff k)
  filter_upwards [repFn_eventually_zero, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
  ext k
  rw [Polynomial.coeff_sub, polyEvalAt_coeff_of_zero hz0, polyEvalAt_coeff_of_zero hz0,
    polyEvalAt_coeff_of_zero hz0]
  by_cases hkn : k < N
  · exact hk k (Finset.mem_range.mpr hkn)
  · have h1 : (A - B).natDegree < k := by omega
    have h2 : A.natDegree < k := by omega
    have h3 : B.natDegree < k := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2,
      Polynomial.coeff_eq_zero_of_natDegree_lt h3, hz0]

private theorem polyEvalAt_mul_eventually {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A * B) z' = polyEvalAt A z' * polyEvalAt B z' := by
  let N := max (A * B).natDegree (A.natDegree + B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A * B).coeff k).repFn z' =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (A.coeff p.1).repFn z' * (B.coeff p.2).repFn z' := by
    intro k _
    rw [Polynomial.coeff_mul]
    have hsum := repFn_eventually_sum (Finset.HasAntidiagonal.antidiagonal k)
      (fun p => A.coeff p.1 * B.coeff p.2)
    have hp : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (A.coeff p.1 * B.coeff p.2).repFn =ᶠ[𝓝 (0 : Cn q)]
          fun z' => (A.coeff p.1).repFn z' * (B.coeff p.2).repFn z' := fun p _ =>
      repFn_mul_eventuallyEq (A.coeff p.1) (B.coeff p.2)
    filter_upwards [hsum, (Filter.eventually_all_finset _).mpr hp] with z' hzs hzp
    rw [hzs]
    exact Finset.sum_congr rfl hzp
  filter_upwards [repFn_eventually_zero, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
  ext k
  rw [polyEvalAt_coeff_of_zero hz0]
  by_cases hkn : k < N
  · rw [hk k (Finset.mem_range.mpr hkn), Polynomial.coeff_mul]
    simp_rw [polyEvalAt_coeff_of_zero hz0]
  · have hAB : (A * B).natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hAB, hz0, Polynomial.coeff_mul]
    simp_rw [polyEvalAt_coeff_of_zero hz0]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : A.natDegree < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, hz0, zero_mul]
    · have h2 : B.natDegree < p.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, hz0, mul_zero]

private theorem polyEvalAt_sum_eventually {q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (∑ i ∈ s, f i) z' = ∑ i ∈ s, polyEvalAt (f i) z' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyEvalAt_zero_eventually
  | @insert i s hi ih =>
    have hadd := polyEvalAt_add_eventually (f i) (∑ j ∈ s, f j)
    filter_upwards [hadd, ih] with z' hza hzs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hza, hzs]

private theorem polyEvalAt_pow_eventually {q : ℕ} (A : Polynomial (HoloGerm q)) :
    ∀ k : ℕ, ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A ^ k) z' = polyEvalAt A z' ^ k
  | 0 => by
    have hC := polyEvalAt_C_eventually (1 : HoloGerm q)
    filter_upwards [hC, repFn_eventually_one] with z' hzc hz1
    rw [pow_zero, pow_zero, ← Polynomial.C_1, hzc, hz1, Polynomial.C_1]
  | k + 1 => by
    have hmul := polyEvalAt_mul_eventually (A ^ k) A
    have ih := polyEvalAt_pow_eventually A k
    filter_upwards [hmul, ih] with z' hzm hzp
    rw [pow_succ, pow_succ, hzm, hzp]

private theorem polydisc_subset_ball {m : ℕ} {R : ℝ} (hR : 0 < R) :
    polydisc (fun _ : Fin m => R / (2 * (m + 1))) ⊆ Metric.ball (0 : Cn m) R := by
  intro z hz
  have hsub : combineCoords z (0 : Cn (m - m)) ∈
      cylinderSet (polydisc fun _ : Fin m => R / (2 * (m + 1)))
        (polydisc fun _ : Fin (m - m) => R / (2 * (m + 1))) := by
    change projFirst m (combineCoords z (0 : Cn (m - m))) ∈ _ ∧
      projRest m (combineCoords z (0 : Cn (m - m))) ∈ _
    rw [projFirst_combineCoords (le_refl m), projRest_combineCoords]
    exact ⟨hz, fun j => absurd j.isLt (by omega)⟩
  have hball := cylinderSet_polydisc_subset_ball (le_refl m) hR hsub
  have heq : combineCoords z (0 : Cn (m - m)) = z := by
    ext i
    simp [combineCoords]
  rwa [heq] at hball

private theorem polydisc_mono {m : ℕ} {r₁ r₂ : Fin m → ℝ} (hle : ∀ i, r₁ i ≤ r₂ i) :
    polydisc r₁ ⊆ polydisc r₂ := fun _ hz i => lt_of_lt_of_le (hz i) (hle i)

private theorem combineCoords_right {q n : ℕ} (hq : q ≤ n) (u : Cn q) (v : Cn (n - q))
    (j : Fin (n - q)) : combineCoords u v ⟨q + j.val, by have := j.isLt; omega⟩ = v j := by
  have _ := hq
  exact congrFun (congrArg (fun w => w.ofLp) (projRest_combineCoords (q := q) u v)) j

theorem exists_polydisc_primeParam_rep {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (D : PrimeParamData p) :
    ∃ (ρ' : Fin D.q → ℝ) (ρ'' : Fin (n - D.q) → ℝ) (M : ℕ) (g : Fin M → HoloGerm n),
      (∀ i, 0 < ρ' i) ∧ (∀ j, 0 < ρ'' j) ∧
      D.p' = Ideal.span (Set.range g) ∧
      cylinderSet (polydisc ρ') (polydisc ρ'') ⊆ D.d.repDom.preimage (projFirst D.q) ∧
      (∀ l : Fin M, cylinderSet (polydisc ρ') (polydisc ρ'') ⊆ (g l).repDom) ∧
      (∀ z' ∈ polydisc ρ', ∀ j : Fin (n - D.q), ∀ w : ℂ,
        (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < ρ'' j / 2) ∧
      (∀ z' ∈ polydisc ρ', D.d.repFn z' ≠ 0 →
        ∀ w : ℂ, (polyEvalAt D.P_prim z').eval w = 0 →
          let z'' : Cn (n - D.q) := Cn.mk fun j =>
            (polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z'
          z'' ∈ polydisc ρ'' ∧
          (∀ j : Fin (n - D.q), (polyEvalAt (D.P_coord j) z').eval (z'' j) = 0) ∧
          (∀ l : Fin M, (g l).repFn (combineCoords z' z'') = 0) ∧
          D.ξ.repFn (combineCoords z' z'') = w) := by
  classical
  have hp' : D.p'.IsPrime := hp.comap _
  obtain ⟨M, g, ρ_I, hρ_I, hI_span, hg_dom, _⟩ :=
    partG_of_noetherian (isNoetherianRing_holoGerm n) D.p'
  have hP_coord_deg_pos : ∀ j : Fin (n - D.q), 1 ≤ (D.P_coord j).natDegree := by
    intro j
    by_contra h0
    have hdeg0 : (D.P_coord j).natDegree = 0 := by omega
    have hP1 : D.P_coord j = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (D.hP_coord_dist j).monic hdeg0
    have h1_mem : (1 : HoloGerm n) ∈ D.p' := by
      have hm := D.hP_coord_mem j
      rw [hP1, map_one] at hm
      exact hm
    exact hp'.ne_top (Ideal.eq_top_of_isUnit_mem D.p' h1_mem isUnit_one)
  let H_xi : Polynomial (HoloGerm D.q) :=
    Polynomial.C D.δ * Polynomial.X -
      ∑ j : Fin (n - D.q), Polynomial.C (algebraMap ℂ (HoloGerm D.q) (D.c_prim j)) * D.Q_coord j
  have hH_xi_mem : evalPolyHoloGerm D.hq_le D.ξ H_xi ∈ D.p' := by
    have heq : evalPolyHoloGerm D.hq_le D.ξ H_xi =
        ∑ j : Fin (n - D.q), D.c_prim j •
          (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)) := by
      dsimp only [H_xi]
      rw [map_sub, map_mul, evalPolyHoloGerm_C, evalPolyHoloGerm_X, map_sum]
      have hξ_mul : embedHoloGermUp D.hq_le D.δ * D.ξ =
          ∑ j : Fin (n - D.q), D.c_prim j •
            (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩) := by
        change embedHoloGermUp D.hq_le D.δ *
            ∑ j : Fin (n - D.q), D.c_prim j •
              coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      rw [hξ_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_sub]
      congr 1
      rw [map_mul, evalPolyHoloGerm_C, AlgHom.commutes, ← Algebra.smul_def]
    rw [heq]
    exact D.p'.sum_mem fun j _ => D.p'.smul_mem _ (D.hQ_coord_mem j)
  obtain ⟨S_ξ, hS_ξ⟩ := D.dvd_P_prim_of_mem H_xi hH_xi_mem
  let H_coord : Fin (n - D.q) → Polynomial (HoloGerm D.q) := fun j =>
    ∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
      Polynomial.C ((D.P_coord j).coeff k * D.δ ^ ((D.P_coord j).natDegree - k)) *
        D.Q_coord j ^ k
  have hH_coord_mem : ∀ j : Fin (n - D.q), evalPolyHoloGerm D.hq_le D.ξ (H_coord j) ∈ D.p' := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let π := Ideal.Quotient.mk D.p'
    have hq_rel : π (embedHoloGermUp D.hq_le D.δ) *
        π (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩) =
        π (evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)) := by
      rw [← sub_eq_zero, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact D.hQ_coord_mem j
    have hP_zero : π (polyToHoloGermAt D.hq_le j (D.P_coord j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (D.hP_coord_mem j)
    have hlhs : π (evalPolyHoloGerm D.hq_le D.ξ (H_coord j)) =
        ∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
          π (embedHoloGermUp D.hq_le ((D.P_coord j).coeff k)) *
            (π (embedHoloGermUp D.hq_le D.δ) ^ ((D.P_coord j).natDegree - k) *
              (π (embedHoloGermUp D.hq_le D.δ) *
                π (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)) ^ k) := by
      simp only [H_coord, map_sum, map_mul, map_pow, evalPolyHoloGerm_C, ← hq_rel, mul_assoc]
    rw [hlhs]
    have hpow_fac : ∀ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
        π (embedHoloGermUp D.hq_le D.δ) ^ ((D.P_coord j).natDegree - k) *
          (π (embedHoloGermUp D.hq_le D.δ) *
            π (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)) ^ k =
        π (embedHoloGermUp D.hq_le D.δ) ^ (D.P_coord j).natDegree *
          π (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    have hsum_fac :
        (∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
          π (embedHoloGermUp D.hq_le ((D.P_coord j).coeff k)) *
            (π (embedHoloGermUp D.hq_le D.δ) ^ ((D.P_coord j).natDegree - k) *
              (π (embedHoloGermUp D.hq_le D.δ) *
                π (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)) ^ k)) =
        π (embedHoloGermUp D.hq_le D.δ) ^ (D.P_coord j).natDegree *
          π (polyToHoloGermAt D.hq_le j (D.P_coord j)) := by
      rw [polyToHoloGermAt_def, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hpow_fac k hk, map_mul, map_pow]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [hsum_fac, hP_zero, mul_zero]
  have hK_coord : ∀ j : Fin (n - D.q), ∃ K_j : Polynomial (HoloGerm D.q),
      H_coord j = D.P_prim * K_j := fun j => D.dvd_P_prim_of_mem (H_coord j) (hH_coord_mem j)
  choose K_coord hK_coord_eq using hK_coord
  have hg_red : ∀ l : Fin M, ∃ (N_l : ℕ) (K_l : Polynomial (HoloGerm D.q))
      (c_l : Fin (n - D.q) → HoloGerm n) (b_l : Fin (n - D.q) → HoloGerm n),
      (embedHoloGermUp D.hq_le D.δ) ^ N_l * g l =
        evalPolyHoloGerm D.hq_le D.ξ (D.P_prim * K_l) +
          ∑ j : Fin (n - D.q), c_l j * polyToHoloGermAt D.hq_le j (D.P_coord j) +
          ∑ j : Fin (n - D.q), b_l j *
            (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
              evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)) := by
    intro l
    obtain ⟨gtilde, hgtilde⟩ :=
      multivariable_weierstrass_reduction D.hq_le D.P_coord D.hP_coord_dist (g l)
    rw [Submodule.mem_span_range_iff_exists_fun] at hgtilde
    rcases hgtilde with ⟨c₀, hc₀⟩
    obtain ⟨N_l, H_l, hH_l⟩ :=
      poly_subst_clear_denom D.hq_le D.δ D.ξ D.Q_coord gtilde
    rw [Submodule.mem_span_range_iff_exists_fun] at hH_l
    rcases hH_l with ⟨b₀, hb₀⟩
    have hH_l_mem : evalPolyHoloGerm D.hq_le D.ξ H_l ∈ D.p' := by
      have hg_mem : g l ∈ D.p' := by rw [hI_span]; exact Ideal.subset_span ⟨l, rfl⟩
      have hdiff1 : (embedHoloGermUp D.hq_le D.δ) ^ N_l * g l -
          (embedHoloGermUp D.hq_le D.δ) ^ N_l * evalMvPolyHoloGerm D.hq_le gtilde ∈ D.p' := by
        rw [← mul_sub, ← hc₀]
        exact D.p'.mul_mem_left _ (D.p'.sum_mem fun j _ =>
          D.p'.smul_mem _ (D.hP_coord_mem j))
      have hdiff2 : (embedHoloGermUp D.hq_le D.δ) ^ N_l * evalMvPolyHoloGerm D.hq_le gtilde -
          evalPolyHoloGerm D.hq_le D.ξ H_l ∈ D.p' := by
        rw [← hb₀]
        exact D.p'.sum_mem fun j _ => D.p'.smul_mem _ (D.hQ_coord_mem j)
      have htot := D.p'.add_mem hdiff1 hdiff2
      have hmul_g : (embedHoloGermUp D.hq_le D.δ) ^ N_l * g l ∈ D.p' := D.p'.mul_mem_left _ hg_mem
      have heq_H : evalPolyHoloGerm D.hq_le D.ξ H_l =
          (embedHoloGermUp D.hq_le D.δ) ^ N_l * g l -
            (((embedHoloGermUp D.hq_le D.δ) ^ N_l * g l -
                (embedHoloGermUp D.hq_le D.δ) ^ N_l * evalMvPolyHoloGerm D.hq_le gtilde) +
              ((embedHoloGermUp D.hq_le D.δ) ^ N_l * evalMvPolyHoloGerm D.hq_le gtilde -
                evalPolyHoloGerm D.hq_le D.ξ H_l)) := by ring
      rw [heq_H]
      exact D.p'.sub_mem hmul_g htot
    obtain ⟨K_l, hK_l⟩ := D.dvd_P_prim_of_mem H_l hH_l_mem
    refine ⟨N_l, K_l, fun j => (embedHoloGermUp D.hq_le D.δ) ^ N_l * c₀ j, b₀, ?_⟩
    have heq_alg : (embedHoloGermUp D.hq_le D.δ) ^ N_l * g l =
        ((embedHoloGermUp D.hq_le D.δ) ^ N_l * evalMvPolyHoloGerm D.hq_le gtilde -
          evalPolyHoloGerm D.hq_le D.ξ H_l) +
        evalPolyHoloGerm D.hq_le D.ξ H_l +
        (embedHoloGermUp D.hq_le D.δ) ^ N_l * (g l - evalMvPolyHoloGerm D.hq_le gtilde) := by ring
    rw [heq_alg, ← hc₀, ← hb₀, hK_l, Finset.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
    ring
  choose N_g K_g c_g b_g hg_id using hg_red
  have hev_dom_d : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ D.d.repDom.preimage (projFirst D.q) :=
    (D.d.isOpen_repDom.preimage (projFirst D.q).continuous).mem_nhds
      (by simpa [map_zero] using D.d.zero_mem_repDom)
  have hev_dom_g : ∀ l : Fin M, ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ (g l).repDom := fun l =>
    (g l).isOpen_repDom.mem_nhds (g l).zero_mem_repDom
  have hev_xi : D.ξ.repFn =ᶠ[𝓝 (0 : Cn n)] fun z =>
      ∑ j : Fin (n - D.q), D.c_prim j * z ⟨D.q + j.val, by have := j.isLt; omega⟩ := by
    dsimp only [PrimeParamData.ξ]
    have hsum := repFn_eventually_sum Finset.univ
      (fun j : Fin (n - D.q) => D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
    have hterm : ∀ j : Fin (n - D.q),
        (D.c_prim j • coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => D.c_prim j * z ⟨D.q + j.val, by have := j.isLt; omega⟩ := fun j => by
      have hs := repFn_eventually_smul_complex (D.c_prim j)
        (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
      have hc := repFn_eventually_coord (n := n) ⟨D.q + j.val, by have := j.isLt; omega⟩
      filter_upwards [hs, hc] with z hzs hzc
      rw [hzs, hzc]
    filter_upwards [hsum, Filter.eventually_all.mpr hterm] with z hzs hzt
    rw [hzs]
    exact Finset.sum_congr rfl fun j _ => hzt j
  have hev_g_eq : ∀ l : Fin M, ∀ᶠ z in 𝓝 (0 : Cn n),
      (D.δ.repFn (projFirst D.q z)) ^ N_g l * (g l).repFn z =
        (polyEvalAt (D.P_prim * K_g l) (projFirst D.q z)).eval (D.ξ.repFn z) +
          ∑ j : Fin (n - D.q), (c_g l j).repFn z *
            (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
              (z ⟨D.q + j.val, by have := j.isLt; omega⟩) +
          ∑ j : Fin (n - D.q), (b_g l j).repFn z *
            (D.δ.repFn (projFirst D.q z) * z ⟨D.q + j.val, by have := j.isLt; omega⟩ -
              (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z)) := by
    intro l
    have hlhs : ((embedHoloGermUp D.hq_le D.δ) ^ N_g l * g l).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (D.δ.repFn (projFirst D.q z)) ^ N_g l * (g l).repFn z := by
      have hm := repFn_mul_eventuallyEq ((embedHoloGermUp D.hq_le D.δ) ^ N_g l) (g l)
      have hp := repFn_eventually_pow (embedHoloGermUp D.hq_le D.δ) (N_g l)
      have he := repFn_eventually_embedUp D.hq_le D.δ
      filter_upwards [hm, hp, he] with z hzm hzp hze
      rw [hzm, hzp, hze]
    have hP : (evalPolyHoloGerm D.hq_le D.ξ (D.P_prim * K_g l)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (polyEvalAt (D.P_prim * K_g l) (projFirst D.q z)).eval (D.ξ.repFn z) :=
      repFn_eventually_evalPolyHoloGerm D.hq_le D.ξ (D.P_prim * K_g l)
    have hsum1 : (∑ j : Fin (n - D.q), c_g l j * polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn
        =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ j : Fin (n - D.q), (c_g l j).repFn z *
          (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
            (z ⟨D.q + j.val, by have := j.isLt; omega⟩) := by
      have hs := repFn_eventually_sum Finset.univ
        (fun j : Fin (n - D.q) => c_g l j * polyToHoloGermAt D.hq_le j (D.P_coord j))
      have ht : ∀ j : Fin (n - D.q),
          (c_g l j * polyToHoloGermAt D.hq_le j (D.P_coord j)).repFn =ᶠ[𝓝 (0 : Cn n)]
            fun z => (c_g l j).repFn z * (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
              (z ⟨D.q + j.val, by have := j.isLt; omega⟩) := fun j => by
        have hm := repFn_mul_eventuallyEq (c_g l j) (polyToHoloGermAt D.hq_le j (D.P_coord j))
        have hp := repFn_eventually_polyToHoloGermAt D.hq_le j (D.P_coord j)
        filter_upwards [hm, hp] with z hzm hzp
        rw [hzm, hzp]
      filter_upwards [hs, Filter.eventually_all.mpr ht] with z hzs hzt
      rw [hzs]
      exact Finset.sum_congr rfl fun j _ => hzt j
    have hsum2 : (∑ j : Fin (n - D.q), b_g l j *
          (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j))).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => ∑ j : Fin (n - D.q), (b_g l j).repFn z *
          (D.δ.repFn (projFirst D.q z) * z ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z)) := by
      have hs := repFn_eventually_sum Finset.univ (fun j : Fin (n - D.q) => b_g l j *
        (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
          evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)))
      have ht : ∀ j : Fin (n - D.q), (b_g l j *
          (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j))).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => (b_g l j).repFn z * (D.δ.repFn (projFirst D.q z) *
            z ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z)) := fun j => by
        have hm := repFn_mul_eventuallyEq (b_g l j)
          (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j))
        have hsub := repFn_eventually_sub
          (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
          (evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j))
        have hm2 := repFn_mul_eventuallyEq (embedHoloGermUp D.hq_le D.δ)
          (coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩)
        have he := repFn_eventually_embedUp D.hq_le D.δ
        have hc := repFn_eventually_coord (n := n) ⟨D.q + j.val, by have := j.isLt; omega⟩
        have hQ := repFn_eventually_evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)
        filter_upwards [hm, hsub, hm2, he, hc, hQ] with z h1 h2 h3 h4 h5 h6
        rw [h1, h2, h3, h4, h5, h6]
      filter_upwards [hs, Filter.eventually_all.mpr ht] with z hzs hzt
      rw [hzs]
      exact Finset.sum_congr rfl fun j _ => hzt j
    have hrhs_add1 := repFn_add_eventuallyEq (evalPolyHoloGerm D.hq_le D.ξ (D.P_prim * K_g l))
      (∑ j : Fin (n - D.q), c_g l j * polyToHoloGermAt D.hq_le j (D.P_coord j))
    have hrhs_add2 := repFn_add_eventuallyEq
      (evalPolyHoloGerm D.hq_le D.ξ (D.P_prim * K_g l) +
        ∑ j : Fin (n - D.q), c_g l j * polyToHoloGermAt D.hq_le j (D.P_coord j))
      (∑ j : Fin (n - D.q), b_g l j *
        (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
          evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)))
    filter_upwards [hlhs, hrhs_add1, hrhs_add2, hP, hsum1, hsum2] with z hl ha1 ha2 hp hs1 hs2
    rw [← hl, hg_id l, ha2, ha1, hp, hs1, hs2]
  have hev_ball_n : ∀ᶠ z in 𝓝 (0 : Cn n),
      z ∈ D.d.repDom.preimage (projFirst D.q) ∧
      (∀ l : Fin M, z ∈ (g l).repDom) ∧
      D.ξ.repFn z = ∑ j : Fin (n - D.q), D.c_prim j * z ⟨D.q + j.val, by have := j.isLt; omega⟩ ∧
      (∀ l : Fin M, (D.δ.repFn (projFirst D.q z)) ^ N_g l * (g l).repFn z =
        (polyEvalAt (D.P_prim * K_g l) (projFirst D.q z)).eval (D.ξ.repFn z) +
          ∑ j : Fin (n - D.q), (c_g l j).repFn z *
            (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
              (z ⟨D.q + j.val, by have := j.isLt; omega⟩) +
          ∑ j : Fin (n - D.q), (b_g l j).repFn z *
            (D.δ.repFn (projFirst D.q z) * z ⟨D.q + j.val, by have := j.isLt; omega⟩ -
              (polyEvalAt (D.Q_coord j) (projFirst D.q z)).eval (D.ξ.repFn z))) := by
    filter_upwards [hev_dom_d, Filter.eventually_all.mpr hev_dom_g, hev_xi,
      Filter.eventually_all.mpr hev_g_eq] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨R_n, hR_n, hball_n⟩ := Metric.mem_nhds_iff.mp hev_ball_n
  let r_n : ℝ := R_n / (2 * (n + 1))
  have hr_n : 0 < r_n := div_pos hR_n (by positivity)
  let ρ'' : Fin (n - D.q) → ℝ := fun _ => r_n
  have hev_d_mul : D.d.repFn =ᶠ[𝓝 (0 : Cn D.q)] fun z' => D.δ.repFn z' * D.discRes.repFn z' :=
    repFn_mul_eventuallyEq D.δ D.discRes
  have hev_H_xi : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      Polynomial.C (D.δ.repFn z') * Polynomial.X -
        ∑ j : Fin (n - D.q), Polynomial.C (D.c_prim j) * polyEvalAt (D.Q_coord j) z' =
        polyEvalAt D.P_prim z' * polyEvalAt S_ξ z' := by
    have hsub := polyEvalAt_sub_eventually (Polynomial.C D.δ * Polynomial.X)
      (∑ j : Fin (n - D.q), Polynomial.C (algebraMap ℂ (HoloGerm D.q) (D.c_prim j)) * D.Q_coord j)
    have hm1 := polyEvalAt_mul_eventually (Polynomial.C D.δ) Polynomial.X
    have hc1 := polyEvalAt_C_eventually D.δ
    have hx := polyEvalAt_X_eventually D.q
    have hs := polyEvalAt_sum_eventually Finset.univ (fun j : Fin (n - D.q) =>
      Polynomial.C (algebraMap ℂ (HoloGerm D.q) (D.c_prim j)) * D.Q_coord j)
    have hm_j : ∀ j : Fin (n - D.q), ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        polyEvalAt (Polynomial.C (algebraMap ℂ (HoloGerm D.q) (D.c_prim j)) * D.Q_coord j) z' =
          Polynomial.C (D.c_prim j) * polyEvalAt (D.Q_coord j) z' := fun j => by
      have hm := polyEvalAt_mul_eventually (Polynomial.C (algebraMap ℂ (HoloGerm D.q) (D.c_prim j)))
        (D.Q_coord j)
      have hc := polyEvalAt_C_eventually (algebraMap ℂ (HoloGerm D.q) (D.c_prim j))
      have hcc := repFn_const_eventuallyEq (n := D.q) (D.c_prim j)
      filter_upwards [hm, hc, hcc] with z' h1 h2 h3
      rw [h1, h2, h3]
    have hmul_S := polyEvalAt_mul_eventually D.P_prim S_ξ
    filter_upwards [hsub, hm1, hc1, hx, hs, Filter.eventually_all.mpr hm_j, hmul_S] with
      z' h1 h2 h3 h4 h5 h6 h7
    have heq_lhs : polyEvalAt H_xi z' = Polynomial.C (D.δ.repFn z') * Polynomial.X -
        ∑ j : Fin (n - D.q), Polynomial.C (D.c_prim j) * polyEvalAt (D.Q_coord j) z' := by
      dsimp only [H_xi]
      rw [h1, h2, h3, h4, h5]
      congr 1
      exact Finset.sum_congr rfl fun j _ => h6 j
    rw [← heq_lhs, hS_ξ, h7]
  have hev_H_coord : ∀ j : Fin (n - D.q), ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      ∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
        Polynomial.C (((D.P_coord j).coeff k).repFn z' *
          (D.δ.repFn z') ^ ((D.P_coord j).natDegree - k)) * (polyEvalAt (D.Q_coord j) z') ^ k =
        polyEvalAt D.P_prim z' * polyEvalAt (K_coord j) z' := by
    intro j
    have hs := polyEvalAt_sum_eventually (Finset.range ((D.P_coord j).natDegree + 1))
      (fun k => Polynomial.C ((D.P_coord j).coeff k * D.δ ^ ((D.P_coord j).natDegree - k)) *
        D.Q_coord j ^ k)
    have hterm : ∀ k ∈ Finset.range ((D.P_coord j).natDegree + 1), ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        polyEvalAt (Polynomial.C ((D.P_coord j).coeff k * D.δ ^ ((D.P_coord j).natDegree - k)) *
            D.Q_coord j ^ k) z' =
          Polynomial.C (((D.P_coord j).coeff k).repFn z' *
            (D.δ.repFn z') ^ ((D.P_coord j).natDegree - k)) * (polyEvalAt (D.Q_coord j) z') ^ k := by
      intro k _
      have hm := polyEvalAt_mul_eventually
        (Polynomial.C ((D.P_coord j).coeff k * D.δ ^ ((D.P_coord j).natDegree - k)))
        (D.Q_coord j ^ k)
      have hc := polyEvalAt_C_eventually
        ((D.P_coord j).coeff k * D.δ ^ ((D.P_coord j).natDegree - k))
      have hm2 := repFn_mul_eventuallyEq ((D.P_coord j).coeff k)
        (D.δ ^ ((D.P_coord j).natDegree - k))
      have hp1 := repFn_eventually_pow D.δ ((D.P_coord j).natDegree - k)
      have hp2 := polyEvalAt_pow_eventually (D.Q_coord j) k
      filter_upwards [hm, hc, hm2, hp1, hp2] with z' h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
    have hmul_K := polyEvalAt_mul_eventually D.P_prim (K_coord j)
    filter_upwards [hs, (Filter.eventually_all_finset _).mpr hterm, hmul_K] with z' h1 h2 h3
    have heq_lhs : polyEvalAt (H_coord j) z' = ∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
        Polynomial.C (((D.P_coord j).coeff k).repFn z' *
          (D.δ.repFn z') ^ ((D.P_coord j).natDegree - k)) * (polyEvalAt (D.Q_coord j) z') ^ k := by
      dsimp only [H_coord]
      rw [h1]
      exact Finset.sum_congr rfl h2
    rw [← heq_lhs, hK_coord_eq j, h3]
  have hev_PK_g : ∀ l : Fin M, ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      polyEvalAt (D.P_prim * K_g l) z' = polyEvalAt D.P_prim z' * polyEvalAt (K_g l) z' := fun l =>
    polyEvalAt_mul_eventually D.P_prim (K_g l)
  have hev_root_bnd : ∀ j : Fin (n - D.q), ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn z' = 1 ∧
      ∀ k ∈ Finset.range (D.P_coord j).natDegree,
        ‖((D.P_coord j).coeff k).repFn z'‖ <
          (r_n / 2) ^ ((D.P_coord j).natDegree - k) / (2 * ((D.P_coord j).natDegree : ℝ)) := by
    intro j
    have hlead : ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn =ᶠ[𝓝 (0 : Cn D.q)]
        fun _ => (1 : ℂ) := by
      rw [(D.hP_coord_dist j).monic.coeff_natDegree]
      exact repFn_eventually_one
    have hk_ev : ∀ k ∈ Finset.range (D.P_coord j).natDegree, ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        ‖((D.P_coord j).coeff k).repFn z'‖ <
          (r_n / 2) ^ ((D.P_coord j).natDegree - k) / (2 * ((D.P_coord j).natDegree : ℝ)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      let hc := (D.P_coord j).coeff k
      have hcont : ContinuousAt hc.repFn (0 : Cn D.q) :=
        hc.differentiableOn_repFn.continuousOn.continuousAt (hc.isOpen_repDom.mem_nhds hc.zero_mem_repDom)
      have h0 : hc.repFn (0 : Cn D.q) = 0 := by
        have hv : hc.repFn 0 = hc.eval0 := congrArg Filter.Germ.value hc.coe_repFn
        rw [hv, ← mem_maxIdeal_iff]
        exact (D.hP_coord_dist j).mem hk
      have hpos : (0 : ℝ) <
          (r_n / 2) ^ ((D.P_coord j).natDegree - k) / (2 * ((D.P_coord j).natDegree : ℝ)) := by
        have hdeg_pos : (0 : ℝ) < ((D.P_coord j).natDegree : ℝ) :=
          Nat.cast_pos.mpr (hP_coord_deg_pos j)
        have hr2 : 0 < r_n / 2 := half_pos hr_n
        positivity
      have htend : Filter.Tendsto (fun z' => ‖hc.repFn z'‖) (𝓝 (0 : Cn D.q)) (𝓝 0) := by
        simpa [h0] using hcont.norm.tendsto
      exact htend.eventually (gt_mem_nhds hpos)
    filter_upwards [hlead, (Filter.eventually_all_finset _).mpr hk_ev] with z' hl hk
    exact ⟨hl, hk⟩
  have hev_ball_q : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
      D.d.repFn z' = D.δ.repFn z' * D.discRes.repFn z' ∧
      (Polynomial.C (D.δ.repFn z') * Polynomial.X -
        ∑ j : Fin (n - D.q), Polynomial.C (D.c_prim j) * polyEvalAt (D.Q_coord j) z' =
        polyEvalAt D.P_prim z' * polyEvalAt S_ξ z') ∧
      (∀ j : Fin (n - D.q),
        ∑ k ∈ Finset.range ((D.P_coord j).natDegree + 1),
          Polynomial.C (((D.P_coord j).coeff k).repFn z' *
            (D.δ.repFn z') ^ ((D.P_coord j).natDegree - k)) * (polyEvalAt (D.Q_coord j) z') ^ k =
          polyEvalAt D.P_prim z' * polyEvalAt (K_coord j) z') ∧
      (∀ l : Fin M, polyEvalAt (D.P_prim * K_g l) z' =
        polyEvalAt D.P_prim z' * polyEvalAt (K_g l) z') ∧
      (∀ j : Fin (n - D.q),
        ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn z' = 1 ∧
        ∀ k ∈ Finset.range (D.P_coord j).natDegree,
          ‖((D.P_coord j).coeff k).repFn z'‖ <
            (r_n / 2) ^ ((D.P_coord j).natDegree - k) / (2 * ((D.P_coord j).natDegree : ℝ))) := by
    filter_upwards [hev_d_mul, hev_H_xi, Filter.eventually_all.mpr hev_H_coord,
      Filter.eventually_all.mpr hev_PK_g, Filter.eventually_all.mpr hev_root_bnd] with
      z' h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨R_q, hR_q, hball_q⟩ := Metric.mem_nhds_iff.mp hev_ball_q
  let r_q : ℝ := min r_n (R_q / (2 * (D.q + 1)))
  have hr_q : 0 < r_q := lt_min hr_n (div_pos hR_q (by positivity))
  let ρ' : Fin D.q → ℝ := fun _ => r_q
  have hpoly_q : ∀ z' ∈ polydisc ρ', z' ∈ Metric.ball (0 : Cn D.q) R_q := fun z' hz' =>
    polydisc_subset_ball hR_q (polydisc_mono (fun _ => min_le_right _ _) hz')
  have hcyl_n : cylinderSet (polydisc ρ') (polydisc ρ'') ⊆ Metric.ball (0 : Cn n) R_n := by
    intro z ⟨hz1, hz2⟩
    exact cylinderSet_polydisc_subset_ball D.hq_le hR_n
      ⟨polydisc_mono (fun _ => min_le_left _ _) hz1, hz2⟩
  have hroot_fn : ∀ z' ∈ polydisc ρ', ∀ j : Fin (n - D.q), ∀ w : ℂ,
      (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < ρ'' j / 2 := by
    intro z' hz' j w hw
    by_contra hge
    push Not at hge
    have hr'' : 0 < r_n / 2 := half_pos hr_n
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr'' hge
    have hq_prop := (hball_q (hpoly_q z' hz')).2.2.2.2 j
    let s := (D.P_coord j).natDegree
    have hs_pos : 1 ≤ s := hP_coord_deg_pos j
    have hev_poly : (polyEvalAt (D.P_coord j) z').eval w =
        w ^ s + ∑ k ∈ Finset.range s, ((D.P_coord j).coeff k).repFn z' * w ^ k := by
      simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_range_succ, hq_prop.1, one_mul, add_comm]
    have hw_pow : w ^ s = - ∑ k ∈ Finset.range s, ((D.P_coord j).coeff k).repFn z' * w ^ k := by
      rw [hev_poly] at hw
      exact eq_neg_of_add_eq_zero_left hw
    have hnorm_le : ‖w‖ ^ s ≤
        ∑ k ∈ Finset.range s, ‖((D.P_coord j).coeff k).repFn z'‖ * ‖w‖ ^ k := by
      calc ‖w‖ ^ s = ‖w ^ s‖ := (norm_pow w s).symm
        _ = ‖∑ k ∈ Finset.range s, ((D.P_coord j).coeff k).repFn z' * w ^ k‖ := by
            rw [hw_pow, norm_neg]
        _ ≤ ∑ k ∈ Finset.range s, ‖((D.P_coord j).coeff k).repFn z' * w ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range s, ‖((D.P_coord j).coeff k).repFn z'‖ * ‖w‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
    have hterm_lt : ∀ k ∈ Finset.range s,
        ‖((D.P_coord j).coeff k).repFn z'‖ * ‖w‖ ^ k < ‖w‖ ^ s / (2 * (s : ℝ)) := by
      intro k hk
      have hk_lt : k < s := Finset.mem_range.mp hk
      have hcoeff_lt := hq_prop.2 k hk
      have hpow_le : (r_n / 2) ^ (s - k) ≤ ‖w‖ ^ (s - k) := pow_le_pow_left₀ hr''.le hge _
      have hw_k_pos : 0 < ‖w‖ ^ k := pow_pos hw_pos k
      calc ‖((D.P_coord j).coeff k).repFn z'‖ * ‖w‖ ^ k
          < ((r_n / 2) ^ (s - k) / (2 * (s : ℝ))) * ‖w‖ ^ k :=
            mul_lt_mul_of_pos_right hcoeff_lt hw_k_pos
        _ ≤ (‖w‖ ^ (s - k) / (2 * (s : ℝ))) * ‖w‖ ^ k := by
            gcongr
        _ = (‖w‖ ^ (s - k) * ‖w‖ ^ k) / (2 * (s : ℝ)) := by ring
        _ = ‖w‖ ^ s / (2 * (s : ℝ)) := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
    have hsum_lt : (∑ k ∈ Finset.range s, ‖((D.P_coord j).coeff k).repFn z'‖ * ‖w‖ ^ k) <
        ‖w‖ ^ s := by
      have hne : (Finset.range s).Nonempty := ⟨0, Finset.mem_range.mpr hs_pos⟩
      have h1 := Finset.sum_lt_sum_of_nonempty hne hterm_lt
      have h2 : (∑ _ ∈ Finset.range s, ‖w‖ ^ s / (2 * (s : ℝ))) = ‖w‖ ^ s / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hsR]
      have h3 : ‖w‖ ^ s / 2 < ‖w‖ ^ s := half_lt_self (pow_pos hw_pos s)
      linarith [h1, h2, h3]
    linarith
  refine ⟨ρ', ρ'', M, g, fun _ => hr_q, fun _ => hr_n, hI_span, ?_, ?_, hroot_fn, ?_⟩
  · exact fun z hz => (hball_n (hcyl_n hz)).1
  · exact fun l z hz => (hball_n (hcyl_n hz)).2.1 l
  · intro z' hz' hd_ne w hw_prim
    have hq_all := hball_q (hpoly_q z' hz')
    have hδ_ne : D.δ.repFn z' ≠ 0 := by
      intro h0
      apply hd_ne
      rw [hq_all.1, h0, zero_mul]
    let z'' : Cn (n - D.q) := Cn.mk fun j =>
      (polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z'
    have hP_coord_zero : ∀ j : Fin (n - D.q),
        (polyEvalAt (D.P_coord j) z').eval (z'' j) = 0 := by
      intro j
      have hpoly_j := congrArg (fun P => Polynomial.eval w P) (hq_all.2.2.1 j)
      rw [Polynomial.eval_mul, hw_prim, zero_mul, Polynomial.eval_finsetSum] at hpoly_j
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hpoly_j
      let d_j := (D.P_coord j).natDegree
      have hδd_ne : (D.δ.repFn z') ^ d_j ≠ 0 := pow_ne_zero _ hδ_ne
      have hev_z'' : (polyEvalAt (D.P_coord j) z').eval (z'' j) =
          (∑ k ∈ Finset.range (d_j + 1),
            ((D.P_coord j).coeff k).repFn z' * (D.δ.repFn z') ^ (d_j - k) *
              ((polyEvalAt (D.Q_coord j) z').eval w) ^ k) / (D.δ.repFn z') ^ d_j := by
        rw [polyEvalAt, Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hsub : d_j - k + k = d_j := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
        change ((D.P_coord j).coeff k).repFn z' *
            ((polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z') ^ k = _
        rw [div_pow]
        have hpow_split : (D.δ.repFn z') ^ d_j =
            (D.δ.repFn z') ^ (d_j - k) * (D.δ.repFn z') ^ k := by
          rw [← pow_add, hsub]
        field_simp [hδ_ne, pow_ne_zero k hδ_ne]
        rw [hpow_split]
        ring
      rw [hev_z'', hpoly_j, zero_div]
    have hz''_mem : z'' ∈ polydisc ρ'' := fun j =>
      lt_trans (hroot_fn z' hz' j (z'' j) (hP_coord_zero j)) (half_lt_self hr_n)
    have hcomb_ball : combineCoords z' z'' ∈ Metric.ball (0 : Cn n) R_n :=
      hcyl_n ⟨by simpa [projFirst_combineCoords D.hq_le] using hz',
        by simpa [projRest_combineCoords] using hz''_mem⟩
    have hn_all := hball_n hcomb_ball
    have hξ_sum : ∑ j : Fin (n - D.q), D.c_prim j * z'' j = w := by
      have hev_xi := congrArg (fun P => Polynomial.eval w P) hq_all.2.1
      rw [Polynomial.eval_mul, hw_prim, zero_mul, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum] at hev_xi
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev_xi
      have hlin : D.δ.repFn z' * w =
          ∑ j : Fin (n - D.q), D.c_prim j * (polyEvalAt (D.Q_coord j) z').eval w :=
        sub_eq_zero.mp hev_xi
      have hmul : D.δ.repFn z' * ∑ j : Fin (n - D.q), D.c_prim j * z'' j = D.δ.repFn z' * w := by
        rw [hlin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change D.δ.repFn z' * (D.c_prim j * ((polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z')) =
          D.c_prim j * (polyEvalAt (D.Q_coord j) z').eval w
        field_simp [hδ_ne]
      exact mul_left_cancel₀ hδ_ne hmul
    have hξ_val : D.ξ.repFn (combineCoords z' z'') = w := by
      rw [hn_all.2.2.1, ← hξ_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [combineCoords_right D.hq_le z' z'' j]
    have hg_zero : ∀ l : Fin M, (g l).repFn (combineCoords z' z'') = 0 := by
      intro l
      have hid := (hn_all.2.2.2 l)
      rw [projFirst_combineCoords D.hq_le, hξ_val, hq_all.2.2.2.1 l, Polynomial.eval_mul, hw_prim,
        zero_mul, zero_add] at hid
      have hsum1_0 : (∑ j : Fin (n - D.q), (c_g l j).repFn (combineCoords z' z'') *
          (polyEvalAt (D.P_coord j) z').eval
            ((combineCoords z' z'') ⟨D.q + j.val, by have := j.isLt; omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [combineCoords_right D.hq_le z' z'' j, hP_coord_zero j, mul_zero]
      have hsum2_0 : (∑ j : Fin (n - D.q), (b_g l j).repFn (combineCoords z' z'') *
          (D.δ.repFn z' *
              (combineCoords z' z'') ⟨D.q + j.val, by have := j.isLt; omega⟩ -
            (polyEvalAt (D.Q_coord j) z').eval w)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [combineCoords_right D.hq_le z' z'' j]
        change (b_g l j).repFn (combineCoords z' z'') *
          (D.δ.repFn z' * ((polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z') -
            (polyEvalAt (D.Q_coord j) z').eval w) = 0
        field_simp [hδ_ne]
        ring
      rw [hsum1_0, hsum2_0, zero_add] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ hδ_ne)
    exact ⟨hz''_mem, hP_coord_zero, hg_zero, hξ_val⟩

private theorem primitive_param_of_finite_injective
    (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] (hinjC : Function.Injective (algebraMap ℂ R))
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (m : ℕ) (z_S : Fin m → S)
    (hsurj : ∀ s : S, ∃ gtilde : MvPolynomial (Fin m) R,
      s = MvPolynomial.eval₂Hom (algebraMap R S) z_S gtilde) :
    ∃ (c_prim : Fin m → ℂ) (δ : R) (Q_coord : Fin m → Polynomial R)
      (U_bez V_bez : Polynomial R),
      let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (c_prim j)) * z_S j
      let P_prim : Polynomial R := minpoly R ξ_S
      let discRes : R := P_prim.resultant P_prim.derivative
      δ ≠ 0 ∧ discRes ≠ 0 ∧
      (∀ j : Fin m, (Q_coord j).degree < (P_prim.natDegree : WithBot ℕ)) ∧
      (∀ j : Fin m, algebraMap R S δ * z_S j - Polynomial.aeval ξ_S (Q_coord j) = 0) ∧
      U_bez * P_prim + V_bez * P_prim.derivative = Polynomial.C discRes := by
  classical
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  let K := FractionRing R
  let L := FractionRing S
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hcharR : CharZero R := charZero_of_injective_algebraMap hinjC
  have hcharK : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) L := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, r, hr, rfl⟩
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      have hsr0 : algebraMap R S r ≠ 0 := fun h => hr0 (hinj (h.trans (map_zero _).symm))
      exact Ne.isUnit (fun h => hsr0 (IsFractionRing.injective S L (h.trans (map_zero _).symm)))
    · intro z
      obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors S) z
      have hb0 : (b : S) ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hbint : IsIntegral R (b : S) := Algebra.IsIntegral.isIntegral _
      let Pb := minpoly R (b : S)
      have hPb_irr : Irreducible Pb := minpoly.irreducible hbint
      have hPb_monic : Pb.Monic := minpoly.monic hbint
      have hc0 : Pb.coeff 0 ≠ 0 := by
        intro h0
        obtain ⟨Qb, hQb⟩ := Polynomial.X_dvd_iff.mpr h0
        rcases hPb_irr.isUnit_or_isUnit hQb with hXu | hQu
        · exact Polynomial.not_isUnit_X hXu
        · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hQu
          have hPb_eq : Pb = Polynomial.X := by
            have hC1 : Polynomial.C u = 1 := by
              have := congrArg Polynomial.leadingCoeff hQb
              rw [hPb_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
                one_mul, ← hu, Polynomial.leadingCoeff_C] at this
              rw [← this, map_one]
            rw [hQb, ← hu, hC1, mul_one]
          have haev := minpoly.aeval R (b : S)
          change Polynomial.aeval (b : S) Pb = 0 at haev
          rw [hPb_eq, Polynomial.aeval_X] at haev
          exact hb0 haev
      obtain ⟨Q₁, hQ₁⟩ := Polynomial.X_dvd_sub_C (p := Pb)
      have hba : (b : S) * (-Polynomial.aeval (b : S) Q₁) = algebraMap R S (Pb.coeff 0) := by
        have haev := minpoly.aeval R (b : S)
        have hsub := congrArg (Polynomial.aeval (b : S)) hQ₁
        rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, haev, zero_sub] at hsub
        rw [mul_neg, ← hsub, neg_neg]
      refine ⟨(a * (-Polynomial.aeval (b : S) Q₁), ⟨algebraMap R S (Pb.coeff 0), Pb.coeff 0,
        mem_nonZeroDivisors_of_ne_zero hc0, rfl⟩), ?_⟩
      change z * algebraMap S L (algebraMap R S (Pb.coeff 0)) =
        algebraMap S L (a * (-Polynomial.aeval (b : S) Q₁))
      rw [← hba, map_mul, ← mul_assoc, hz, map_mul]
    · intro x y hxy
      obtain rfl := IsFractionRing.injective S L hxy
      exact ⟨1, rfl⟩
  have hfinKL : FiniteDimensional K L :=
    Module.Finite.of_isLocalization R S (nonZeroDivisors R)
  have hsepKL : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  let F' := AlgebraicClosure K
  let _ : Fintype (L →ₐ[K] F') := inferInstance
  let z_L : Fin m → L := fun j => algebraMap S L (z_S j)
  have h_sep_pts : ∀ (φ₁ φ₂ : L →ₐ[K] F'), (∀ j, φ₁ (z_L j) = φ₂ (z_L j)) → φ₁ = φ₂ := by
    intro φ₁ φ₂ hagree
    have hagree_S : ∀ s : S, φ₁ (algebraMap S L s) = φ₂ (algebraMap S L s) := by
      intro s
      obtain ⟨gtilde, hs_eq⟩ := hsurj s
      have heq_L : algebraMap S L s = MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde := by
        rw [hs_eq, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
        congr 1
      rw [heq_L]
      change φ₁.toRingHom (MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde) =
        φ₂.toRingHom (MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde)
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, ← RingHom.comp_apply,
        MvPolynomial.comp_eval₂Hom]
      have hcomp1 : φ₁.toRingHom.comp (algebraMap R L) =
          (algebraMap K F').comp (algebraMap R K) := by
        ext a
        change φ₁ (algebraMap R L a) = algebraMap K F' (algebraMap R K a)
        rw [IsScalarTower.algebraMap_apply R K L, φ₁.commutes]
      have hcomp2 : φ₂.toRingHom.comp (algebraMap R L) =
          (algebraMap K F').comp (algebraMap R K) := by
        ext a
        change φ₂ (algebraMap R L a) = algebraMap K F' (algebraMap R K a)
        rw [IsScalarTower.algebraMap_apply R K L, φ₂.commutes]
      have hagree' : (fun j => φ₁.toRingHom (z_L j)) = (fun j => φ₂.toRingHom (z_L j)) :=
        funext hagree
      rw [hcomp1, hcomp2, hagree']
    ext x
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors S) x
    have hb0 : algebraMap S L (b : S) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective S L (h0.trans (map_zero _).symm))
    have hφ1b : φ₁ (algebraMap S L (b : S)) ≠ 0 := by
      intro h0
      exact hb0 (φ₁.injective (h0.trans (map_zero _).symm))
    have hmul : φ₁ x * φ₁ (algebraMap S L (b : S)) = φ₂ x * φ₁ (algebraMap S L (b : S)) := by
      calc φ₁ x * φ₁ (algebraMap S L (b : S))
          = φ₁ (x * algebraMap S L (b : S)) := (map_mul _ _ _).symm
        _ = φ₁ (algebraMap S L a) := by rw [hx]
        _ = φ₂ (algebraMap S L a) := hagree_S a
        _ = φ₂ (x * algebraMap S L (b : S)) := by rw [hx]
        _ = φ₂ x * φ₂ (algebraMap S L (b : S)) := map_mul _ _ _
        _ = φ₂ x * φ₁ (algebraMap S L (b : S)) := by rw [hagree_S b]
    exact mul_right_cancel₀ hφ1b hmul
  let ιCF' : ℂ →+* F' := (algebraMap K F').comp ((algebraMap R K).comp (algebraMap ℂ R))
  have hιCF'_inj : Function.Injective ιCF' :=
    (RingHom.injective (algebraMap K F')).comp ((IsFractionRing.injective R K).comp hinjC)
  let P_diff : (L →ₐ[K] F') × (L →ₐ[K] F') → Polynomial F' := fun e =>
    ∑ j : Fin m, Polynomial.C (e.1 (z_L j) - e.2 (z_L j)) * Polynomial.X ^ (j : ℕ)
  have hP_diff_ne : ∀ e : (L →ₐ[K] F') × (L →ₐ[K] F'), e.1 ≠ e.2 → P_diff e ≠ 0 := by
    intro e hne h0
    apply hne
    apply h_sep_pts
    intro j
    have hc := congrArg (fun P => Polynomial.coeff P (j : ℕ)) h0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using sub_eq_zero.mp (by simpa using hc)
    · intro i _ hij
      simp [Fin.val_ne_of_ne hij.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  let badRoots : Finset F' :=
    (Finset.univ.filter fun e : (L →ₐ[K] F') × (L →ₐ[K] F') => e.1 ≠ e.2).biUnion
      fun e => (P_diff e).roots.toFinset
  have hbad_fin : (ιCF' ⁻¹' (badRoots : Set F')).Finite :=
    badRoots.finite_toSet.preimage hιCF'_inj.injOn
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht_not : ιCF' t ∉ badRoots := fun hm => ht.2 hm
  let c_prim : Fin m → ℂ := fun j => t ^ (j : ℕ)
  let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (c_prim j)) * z_S j
  let ξ_L : L := algebraMap S L ξ_S
  have hξ_L_eq : ξ_L = ∑ j : Fin m, algebraMap R L (algebraMap ℂ R (c_prim j)) * z_L j := by
    dsimp only [ξ_L, ξ_S, z_L]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, IsScalarTower.algebraMap_apply R S L]
  have hξ_inj : Function.Injective fun φ₁ : L →ₐ[K] F' => φ₁ ξ_L := by
    intro φ₁ φ₂ hagree
    by_contra hne
    have hconst : ∀ (φ : L →ₐ[K] F') (j : Fin m),
        φ (algebraMap R L (algebraMap ℂ R (c_prim j))) = (ιCF' t) ^ (j : ℕ) := by
      intro φ j
      have h1 : algebraMap R L (algebraMap ℂ R (c_prim j)) =
          algebraMap K L (algebraMap R K (algebraMap ℂ R (c_prim j))) :=
        IsScalarTower.algebraMap_apply R K L _
      rw [h1, φ.commutes]
      change (algebraMap K F') (algebraMap R K (algebraMap ℂ R (t ^ (j : ℕ)))) = _
      rw [map_pow, map_pow, map_pow]
      rfl
    have heval_diff : (P_diff (φ₁, φ₂)).eval (ιCF' t) = 0 := by
      have hsub : φ₁ ξ_L - φ₂ ξ_L = 0 := sub_eq_zero.mpr hagree
      rw [hξ_L_eq, map_sum, map_sum, ← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      simp only [P_diff, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, hconst φ₁ j, hconst φ₂ j]
      ring
    apply ht_not
    rw [Finset.mem_biUnion]
    refine ⟨(φ₁, φ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_diff_ne (φ₁, φ₂) hne),
      Polynomial.IsRoot.def]
    exact heval_diff
  have hprim : IntermediateField.adjoin K {ξ_L} = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval' K F' (fun _ => IsAlgClosed.splits _) ξ_L).mpr
      hξ_inj
  let pb0 := IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral ξ_L : IsIntegral K ξ_L)
  let pb : PowerBasis K L :=
    pb0.map ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv)
  have hpb_gen : pb.gen = ξ_L := by simp [pb, pb0]
  have hξ_S_int : IsIntegral R ξ_S := Algebra.IsIntegral.isIntegral ξ_S
  have hξ_L_int : IsIntegral R ξ_L := hξ_S_int.algebraMap
  have hpb_int : IsIntegral R pb.gen := by rw [hpb_gen]; exact hξ_L_int
  have hdiscr_int : IsIntegral R (Algebra.discr K pb.basis) := by
    refine Algebra.discr_isIntegral K fun i => ?_
    rw [pb.basis_eq_pow, hpb_gen]
    exact hξ_L_int.pow i
  obtain ⟨δ, hδ_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdiscr_int
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hu : IsUnit (algebraMap R K δ) := by
      rw [hδ_eq]
      exact Algebra.discr_isUnit_of_basis K pb.basis
    rw [h0, map_zero] at hu
    exact not_isUnit_zero hu
  let P_prim : Polynomial R := minpoly R ξ_S
  have hP_prim_monic : P_prim.Monic := minpoly.monic hξ_S_int
  have hP_prim_deg : 1 ≤ P_prim.natDegree := by
    by_contra h0
    have hdeg0 : P_prim.natDegree = 0 := by omega
    have hP1 : P_prim = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_prim_monic hdeg0
    have haev := minpoly.aeval R ξ_S
    change Polynomial.aeval ξ_S P_prim = 0 at haev
    rw [hP1, map_one] at haev
    exact one_ne_zero haev
  have hP_prim_irrK : Irreducible (P_prim.map (algebraMap R K)) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L hξ_S_int]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral ξ_L)
  have hQ_ex : ∀ j : Fin m, ∃ Q : Polynomial R,
      Q.degree < (P_prim.natDegree : WithBot ℕ) ∧
        algebraMap R S δ * z_S j - Polynomial.aeval ξ_S Q = 0 := by
    intro j
    have hz_int : IsIntegral R (z_L j) := (Algebra.IsIntegral.isIntegral (z_S j)).algebraMap
    have hmem_adj : Algebra.discr K pb.basis • z_L j ∈ Algebra.adjoin R ({pb.gen} : Set L) :=
      Algebra.discr_mul_isIntegral_mem_adjoin K hpb_int hz_int
    rw [hpb_gen, Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
    obtain ⟨Q₀, hQ₀⟩ := hmem_adj
    let Q := Q₀ %ₘ P_prim
    refine ⟨Q, ?_, ?_⟩
    · rw [← Polynomial.degree_eq_natDegree hP_prim_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt Q₀ hP_prim_monic
    · apply IsFractionRing.injective S L
      rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply R S L]
      have hLHS_L : algebraMap S L (Polynomial.aeval ξ_S Q) = Polynomial.aeval ξ_L Q := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
      rw [hLHS_L]
      have hQ_aeval : Polynomial.aeval ξ_L Q = Polynomial.aeval ξ_L Q₀ := by
        have hdiv := Polynomial.modByMonic_eq_sub_mul_div Q₀ P_prim
        change Polynomial.aeval ξ_L (Q₀ %ₘ P_prim) = _
        rw [hdiv, map_sub, map_mul]
        have hP_L : Polynomial.aeval ξ_L P_prim = 0 := by
          have haevS : Polynomial.aeval ξ_S P_prim = 0 := minpoly.aeval R ξ_S
          have h := congrArg (algebraMap S L) haevS
          rw [map_zero] at h
          rw [← h, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
          congr 1
        rw [hP_L, zero_mul, sub_zero]
      have hQ₀' : Polynomial.aeval ξ_L Q₀ = Algebra.discr K pb.basis • z_L j := hQ₀
      rw [hQ_aeval, hQ₀']
      have hsmul : Algebra.discr K pb.basis • z_L j = algebraMap R L δ * z_L j := by
        rw [Algebra.smul_def, ← hδ_eq, IsScalarTower.algebraMap_apply R K L]
      rw [hsmul]
      exact sub_self _
  choose Q_coord hQ_coord_deg hQ_coord_mem using hQ_ex
  let discRes : R := P_prim.resultant P_prim.derivative
  have hmap_res : algebraMap R K discRes =
      (P_prim.map (algebraMap R K)).resultant (P_prim.map (algebraMap R K)).derivative := by
    have hm : (P_prim.map (algebraMap R K)).natDegree = P_prim.natDegree :=
      hP_prim_monic.natDegree_map (algebraMap R K)
    have hn : ((P_prim.map (algebraMap R K)).derivative).natDegree =
        P_prim.derivative.natDegree := by
      rw [Polynomial.derivative_map]
      exact Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) P_prim.derivative
    have h_eq : (P_prim.map (algebraMap R K)).resultant
        (P_prim.map (algebraMap R K)).derivative =
        (P_prim.map (algebraMap R K)).resultant (P_prim.derivative.map (algebraMap R K))
          P_prim.natDegree P_prim.derivative.natDegree := by
      conv_lhs => rw [Polynomial.resultant, hm, hn, Polynomial.derivative_map]
      rfl
    rw [h_eq, Polynomial.resultant_map_map P_prim P_prim.derivative P_prim.natDegree
      P_prim.derivative.natDegree (algebraMap R K)]
  have hsep : (P_prim.map (algebraMap R K)).Separable := hP_prim_irrK.separable
  have hdiscRes_ne : discRes ≠ 0 := fun h0 => by
    have hresK : (P_prim.map (algebraMap R K)).resultant
        (P_prim.map (algebraMap R K)).derivative = 0 := by
      rw [← hmap_res, h0, map_zero]
    rw [Polynomial.resultant_eq_zero_iff] at hresK
    exact hresK.2 hsep
  obtain ⟨U_bez, V_bez, _, _, hbez0⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant P_prim P_prim.derivative le_rfl le_rfl
      (Or.inl (by omega))
  have hbez : U_bez * P_prim + V_bez * P_prim.derivative = Polynomial.C discRes := by
    rw [← hbez0]
    ring
  exact ⟨c_prim, δ, Q_coord, U_bez, V_bez, hδ_ne, hdiscRes_ne, hQ_coord_deg, hQ_coord_mem, hbez⟩

/-- Rückert prime parametrization theorem (`pf-p10-germs-primeParam` target): every prime ideal
`p` of `O_n` admits local Weierstrass integral parametrization data after a linear coordinate
change. -/
theorem prime_ideal_parametrization {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime) :
    Nonempty (PrimeParamData p) := by
  classical
  obtain ⟨q, hq, A, hinj, hfin⟩ := exists_cle_finite_injective_of_isPrime hp
  let p' := p.comap (comapCLEHoloGerm A).toRingHom
  have hp' : p'.IsPrime := hp.comap _
  let φ_base : HoloGerm q →+* HoloGerm n ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp hq).toRingHom
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') := φ_base.toAlgebra
  have : IsDomain (HoloGerm n ⧸ p') := Ideal.Quotient.isDomain p'
  let z_coord : Fin (n - q) → HoloGerm n ⧸ p' := fun j =>
    Ideal.Quotient.mk p' (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  let P_coord : Fin (n - q) → Polynomial (HoloGerm q) := fun j =>
    minpoly (HoloGerm q) (z_coord j)
  have hP_coord_spec : ∀ j : Fin (n - q),
      IsDistinguishedPoly (P_coord j) ∧ 1 ≤ (P_coord j).natDegree ∧
        Irreducible ((P_coord j).map (algebraMap (HoloGerm q) (FractionRing (HoloGerm q)))) :=
    fun j => distinguished_minpoly_of_mem_maxIdeal hp' hinj hfin
      (coordGerm_mem_maxIdeal n ⟨q + j.val, by have := j.isLt; omega⟩)
  have hP_coord_dist : ∀ j : Fin (n - q), IsDistinguishedPoly (P_coord j) :=
    fun j => (hP_coord_spec j).1
  have hP_coord_mem : ∀ j : Fin (n - q), polyToHoloGermAt hq j (P_coord j) ∈ p' := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt_def]
    have haev := minpoly.aeval (HoloGerm q) (z_coord j)
    rw [Polynomial.aeval_def] at haev
    rw [Polynomial.hom_eval₂]
    exact haev
  by_cases hqn : q = n
  · have : IsEmpty (Fin (n - q)) := ⟨fun j => by have := j.isLt; omega⟩
    have hX_dist : IsDistinguishedPoly (Polynomial.X : Polynomial (HoloGerm q)) := by
      refine ⟨⟨fun {i} hi => ?_⟩, Polynomial.monic_X⟩
      rw [Polynomial.natDegree_X] at hi
      obtain rfl : i = 0 := by omega
      rw [Polynomial.coeff_X_zero]
      exact (maxIdeal q).zero_mem
    refine ⟨{
      q := q
      hq_le := hq
      A := A
      inj_base := hinj
      finite_base := hfin
      P_coord := P_coord
      hP_coord_dist := hP_coord_dist
      hP_coord_mem := hP_coord_mem
      c_prim := 0
      P_prim := Polynomial.X
      hP_prim_dist := hX_dist
      hP_prim_deg := by simp
      hP_prim_mem := by
        dsimp [PrimeParamData.ξ]
        rw [evalPolyHoloGerm_X, Finset.sum_eq_zero (fun j _ => isEmptyElim j)]
        exact p'.zero_mem
      δ := 1
      discRes := 1
      hδ_ne := one_ne_zero
      hdiscRes_ne := one_ne_zero
      Q_coord := 0
      hQ_coord_deg := fun j => isEmptyElim j
      hQ_coord_mem := fun j => isEmptyElim j
      U_bez := 0
      V_bez := 1
      hbez := by simp
      dvd_P_prim_of_mem := fun H hH => by
        dsimp [PrimeParamData.ξ] at hH
        rw [Finset.sum_eq_zero (fun j _ => isEmptyElim j), evalPolyHoloGerm_def,
          Polynomial.eval₂_at_zero] at hH
        have h0 : φ_base (H.coeff 0) = φ_base 0 :=
          (Ideal.Quotient.eq_zero_iff_mem.mpr hH).trans (map_zero φ_base).symm
        exact Polynomial.X_dvd_iff.mpr (hinj h0)
    }⟩
  · have hinjC : Function.Injective (algebraMap ℂ (HoloGerm q)) := fun c₁ c₂ h => by
      have := congrArg (HoloGerm.eval0AlgHom q) h
      simpa using this
    have hsurj_poly : ∀ s : HoloGerm n ⧸ p', ∃ gtilde : MvPolynomial (Fin (n - q)) (HoloGerm q),
        s = MvPolynomial.eval₂Hom φ_base z_coord gtilde := by
      intro s
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨gtilde, hgtilde⟩ :=
        multivariable_weierstrass_reduction hq P_coord hP_coord_dist g
      refine ⟨gtilde, ?_⟩
      have hspan_le : Ideal.span (Set.range fun j : Fin (n - q) =>
          polyToHoloGermAt hq j (P_coord j)) ≤ p' := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hP_coord_mem j
      have hmem := hspan_le hgtilde
      have hev_eq : Ideal.Quotient.mk p' (evalMvPolyHoloGerm hq gtilde) =
          MvPolynomial.eval₂Hom φ_base z_coord gtilde := by
        change (Ideal.Quotient.mk p')
            (MvPolynomial.eval₂Hom (embedHoloGermUp hq).toRingHom
              (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
              gtilde) = _
        rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      have hdiff : Ideal.Quotient.mk p' (g - evalMvPolyHoloGerm hq gtilde) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub, hev_eq, sub_eq_zero] at hdiff
      exact hdiff
    obtain ⟨c_prim, δ, Q_coord, U_bez, V_bez, hδ_ne, hdiscRes_ne,
        hQ_coord_deg, hQ_coord_mem_S, hbez⟩ :=
      primitive_param_of_finite_injective (HoloGerm q) (HoloGerm n ⧸ p')
        hinjC hinj (n - q) z_coord hsurj_poly
    let ξ : HoloGerm n := ∑ j : Fin (n - q),
      c_prim j • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩
    let ξ_S : HoloGerm n ⧸ p' := Ideal.Quotient.mk p' ξ
    have hξ_eq : ξ_S =
        ∑ j : Fin (n - q), algebraMap (HoloGerm q) (HoloGerm n ⧸ p')
          (algebraMap ℂ (HoloGerm q) (c_prim j)) * z_coord j := by
      dsimp only [ξ_S, ξ, z_coord]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul]
      congr 1
      change Ideal.Quotient.mk p' (algebraMap ℂ (HoloGerm n) (c_prim j)) =
        φ_base (algebraMap ℂ (HoloGerm q) (c_prim j))
      simp [φ_base, AlgHom.commutes]
    rw [← hξ_eq] at hdiscRes_ne hQ_coord_deg hQ_coord_mem_S hbez
    let P_prim : Polynomial (HoloGerm q) := minpoly (HoloGerm q) ξ_S
    have hξ_max : ξ ∈ maxIdeal n :=
      (maxIdeal n).sum_mem fun j _ =>
        (maxIdeal n).smul_mem _ (coordGerm_mem_maxIdeal n _)
    have hP_prim_spec := distinguished_minpoly_of_mem_maxIdeal hp' hinj hfin hξ_max
    have hP_prim_dist : IsDistinguishedPoly P_prim := hP_prim_spec.1
    have hP_prim_deg : 1 ≤ P_prim.natDegree := hP_prim_spec.2.1
    have hP_prim_mem : evalPolyHoloGerm hq ξ P_prim ∈ p' := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, evalPolyHoloGerm_def]
      have haev := minpoly.aeval (HoloGerm q) ξ_S
      rw [Polynomial.aeval_def] at haev
      rw [Polynomial.hom_eval₂]
      exact haev
    have hfaithful : FaithfulSMul (HoloGerm q) (HoloGerm n ⧸ p') :=
      (faithfulSMul_iff_algebraMap_injective (HoloGerm q) (HoloGerm n ⧸ p')).mpr hinj
    have : Module.IsTorsionFree (HoloGerm q) (HoloGerm n ⧸ p') :=
      @FaithfulSMul.to_isTorsionFree (HoloGerm q) (HoloGerm n ⧸ p') _ _ _ hfaithful _ _
    have hdvd : ∀ H : Polynomial (HoloGerm q), evalPolyHoloGerm hq ξ H ∈ p' → P_prim ∣ H := by
      intro H hH
      have haev : Polynomial.aeval ξ_S H = 0 := by
        rw [Polynomial.aeval_def]
        have hmk : Ideal.Quotient.mk p' (evalPolyHoloGerm hq ξ H) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hH
        rw [evalPolyHoloGerm_def, Polynomial.hom_eval₂] at hmk
        exact hmk
      exact minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral ξ_S) haev
    have hQ_coord_mem : ∀ j : Fin (n - q),
        embedHoloGermUp hq δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
          evalPolyHoloGerm hq ξ (Q_coord j) ∈ p' := by
      intro j
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, evalPolyHoloGerm_def,
        Polynomial.hom_eval₂]
      exact hQ_coord_mem_S j
    exact ⟨{
      q := q
      hq_le := hq
      A := A
      inj_base := hinj
      finite_base := hfin
      P_coord := P_coord
      hP_coord_dist := hP_coord_dist
      hP_coord_mem := hP_coord_mem
      c_prim := c_prim
      P_prim := P_prim
      hP_prim_dist := hP_prim_dist
      hP_prim_deg := hP_prim_deg
      hP_prim_mem := hP_prim_mem
      δ := δ
      discRes := P_prim.resultant P_prim.derivative
      hδ_ne := hδ_ne
      hdiscRes_ne := hdiscRes_ne
      Q_coord := Q_coord
      hQ_coord_deg := hQ_coord_deg
      hQ_coord_mem := hQ_coord_mem
      U_bez := U_bez
      V_bez := V_bez
      hbez := hbez
      dvd_P_prim_of_mem := hdvd
    }⟩

end Catlin.Standard.AnalyticGeometry.Germs.PrimeParam

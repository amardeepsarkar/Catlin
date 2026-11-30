import Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
import Catlin.Standard.AnalyticGeometry.LengthFormula

/-!
# Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz

Vanishing ideal `I(V)` (`vanishingIdeal`) and zero-locus germ `Z(J)` (`idealZeroGerm`) Galois
correspondence, Rückert's Nullstellensatz `I(Z(J)) = √J` in `HoloGerm n`, irreducible germ vs.
prime ideal equivalence, and fixed-`z'` finiteness under isolated intersection with `L_q`.

Supporting infrastructure for `pf-p10-germs-nullstellensatz`, `SmoothLocus`, `IrredDecomp`, and
`Cover.PrimeCover`.

## Main declarations

* `vanishingIdeal` (`0 sorry`).
* `idealZeroGerm_*` Galois properties (`idealZeroGerm_mul`, `idealZeroGerm_inf`,
  `idealZeroGerm_finset_inf`, `idealZeroGerm_vanishingIdeal`, `isPrime_vanishingIdeal`).
* `vanishingIdeal_idealZeroGerm_of_isPrime`.
* `ruckert_nullstellensatz` (target of `pf-p10-germs-nullstellensatz`).
* `isIrreducibleAnalyticGerm_iff_isPrime_vanishingIdeal`,
  `finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam

namespace Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz

/-! ### 1. Vanishing ideal `vanishingIdeal V` and `idealZeroGerm` Galois properties -/

/-- Vanishing ideal `I(V) = {f ∈ O_n : V ≤ Z(f)}` of a set germ `V` at `0 ∈ ℂⁿ`. -/
noncomputable def vanishingIdeal {n : ℕ} (V : SetGerm0 n) : Ideal (HoloGerm n) where
  carrier := {f : HoloGerm n | V ≤ f.zeroGerm}
  zero_mem' := by
    induction V using Quotient.inductionOn' with
    | h X =>
      change (SetGerm.ofSet X : SetGerm0 n) ≤ (0 : HoloGerm n).zeroGerm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      have h0 : (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] (0 : Cn n → ℂ) :=
        Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn
      exact h0.mono fun z hz _ => hz
  add_mem' {f g} hf hg := by
    induction V using Quotient.inductionOn' with
    | h X =>
      change (SetGerm.ofSet X : SetGerm0 n) ≤ f.zeroGerm at hf
      change (SetGerm.ofSet X : SetGerm0 n) ≤ g.zeroGerm at hg
      change (SetGerm.ofSet X : SetGerm0 n) ≤ (f + g).zeroGerm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hf hg ⊢
      have hadd : (f + g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f.repFn z + g.repFn z := by
        rw [← Filter.Germ.coe_eq, (f + g).coe_repFn]
        change f.1 + g.1 = (↑f.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑g.repFn
        rw [f.coe_repFn, g.coe_repFn]
      exact (hf.and (hg.and hadd)).mono fun z ⟨hfz, hgz, haddz⟩ hzX => by
        change (f + g).repFn z = 0
        rw [haddz]
        dsimp only
        rw [hfz hzX, hgz hzX, add_zero]
  smul_mem' c {f} hf := by
    induction V using Quotient.inductionOn' with
    | h X =>
      change (SetGerm.ofSet X : SetGerm0 n) ≤ f.zeroGerm at hf
      change (SetGerm.ofSet X : SetGerm0 n) ≤ (c • f).zeroGerm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hf ⊢
      have hmul : (c * f).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => c.repFn z * f.repFn z := by
        rw [← Filter.Germ.coe_eq, (c * f).coe_repFn]
        change c.1 * f.1 = (↑c.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑f.repFn
        rw [c.coe_repFn, f.coe_repFn]
      exact (hf.and hmul).mono fun z ⟨hfz, hmulz⟩ hzX => by
        change (c * f).repFn z = 0
        rw [hmulz]
        dsimp only
        rw [hfz hzX, mul_zero]

theorem mem_vanishingIdeal_iff {n : ℕ} {V : SetGerm0 n} {f : HoloGerm n} :
    f ∈ vanishingIdeal V ↔ V ≤ f.zeroGerm :=
  Iff.rfl

private theorem repFn_zero_ev {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn

private theorem repFn_one_ev {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) :=
  Filter.Germ.coe_eq.mp (1 : HoloGerm n).coe_repFn

private theorem repFn_add_ev {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_mul_ev {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_pow_ev {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_one_ev
  | k + 1 => by
    have hmul := repFn_mul_ev (a ^ k) a
    have ih := repFn_pow_ev a k
    filter_upwards [hmul, ih] with z hzm hzk
    rw [pow_succ, pow_succ, hzm, hzk]

private theorem zeroGerm_zero (n : ℕ) : (0 : HoloGerm n).zeroGerm = ⊤ := by
  rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_univ, SetGerm.ofSet_eq_iff]
  exact repFn_zero_ev.mono fun z hz => propext ⟨fun _ => trivial, fun _ => hz⟩

private theorem zeroGerm_one (n : ℕ) : (1 : HoloGerm n).zeroGerm = ⊥ := by
  rw [HoloGerm.zeroGerm, ← SetGerm.ofSet_empty, SetGerm.ofSet_eq_iff]
  exact repFn_one_ev.mono fun z hz =>
    propext ⟨fun h => one_ne_zero (hz.symm.trans h), False.elim⟩

private theorem zeroGerm_mul {n : ℕ} (a b : HoloGerm n) :
    (a * b).zeroGerm = a.zeroGerm ⊔ b.zeroGerm := by
  rw [HoloGerm.zeroGerm, HoloGerm.zeroGerm, HoloGerm.zeroGerm, ← SetGerm.ofSet_union,
    SetGerm.ofSet_eq_iff]
  exact (repFn_mul_ev a b).mono fun z hz => propext <| by
    change (a * b).repFn z = 0 ↔ a.repFn z = 0 ∨ b.repFn z = 0
    rw [hz, mul_eq_zero]

private theorem zeroGerm_pow {n : ℕ} (a : HoloGerm n) {k : ℕ} (hk : 1 ≤ k) :
    (a ^ k).zeroGerm = a.zeroGerm := by
  rw [HoloGerm.zeroGerm, HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff]
  exact (repFn_pow_ev a k).mono fun z hz => propext <| by
    change (a ^ k).repFn z = 0 ↔ a.repFn z = 0
    rw [hz, pow_eq_zero_iff (by omega)]

theorem isRadical_vanishingIdeal {n : ℕ} (V : SetGerm0 n) : (vanishingIdeal V).IsRadical := by
  rintro f ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero, mem_vanishingIdeal_iff, zeroGerm_one] at hk
    rw [mem_vanishingIdeal_iff]
    exact hk.trans bot_le
  · rw [mem_vanishingIdeal_iff] at hk ⊢
    rwa [zeroGerm_pow f hk_pos] at hk

theorem vanishingIdeal_anti {n : ℕ} {V₁ V₂ : SetGerm0 n} (h : V₁ ≤ V₂) :
    vanishingIdeal V₂ ≤ vanishingIdeal V₁ :=
  fun _ hf => h.trans hf

@[simp] theorem vanishingIdeal_bot (n : ℕ) : vanishingIdeal (⊥ : SetGerm0 n) = ⊤ :=
  eq_top_iff.mpr fun _ _ => by
    rw [mem_vanishingIdeal_iff]
    exact bot_le

@[simp] theorem vanishingIdeal_top (n : ℕ) : vanishingIdeal (⊤ : SetGerm0 n) = ⊥ :=
  eq_bot_iff.mpr fun f hf => by
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, ← SetGerm.ofSet_univ,
      SetGerm.ofSet_le_iff] at hf
    have hev : f.repFn =ᶠ[𝓝 (0 : Cn n)] (0 : HoloGerm n).repFn := by
      filter_upwards [hf, repFn_zero_ev] with z hfz hz0
      rw [hfz (Set.mem_univ z), hz0]
    ext1
    rw [← f.coe_repFn, ← (0 : HoloGerm n).coe_repFn, Filter.Germ.coe_eq]
    exact hev

theorem vanishingIdeal_sup {n : ℕ} (V₁ V₂ : SetGerm0 n) :
    vanishingIdeal (V₁ ⊔ V₂) = vanishingIdeal V₁ ⊓ vanishingIdeal V₂ := by
  ext f
  simp only [Ideal.mem_inf, mem_vanishingIdeal_iff, sup_le_iff]

theorem vanishingIdeal_le_maxIdeal {n : ℕ} {V : SetGerm0 n} (hV : V.IsAnalyticGerm)
    (hne : V ≠ ⊥) : vanishingIdeal V ≤ maxIdeal n := by
  intro f hf
  have h0 : SetGerm.ofSet {(0 : Cn n)} ≤ V := mem_base_ofSet_singleton_le hV hne
  have hf0 : SetGerm.ofSet {(0 : Cn n)} ≤ f.zeroGerm := h0.trans hf
  have hm : f.zeroGerm.MemBase := SetGerm.le_memBase hf0 (by simp)
  exact f.memBase_zeroGerm_iff.mp hm

theorem idealZeroGerm_anti {n : ℕ} {J₁ J₂ : Ideal (HoloGerm n)} (h : J₁ ≤ J₂) :
    idealZeroGerm J₂ ≤ idealZeroGerm J₁ := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  obtain ⟨k₁, g₁, rfl⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J₁)
  obtain ⟨k₂, g₂, rfl⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J₂)
  rw [idealZeroGerm_span, idealZeroGerm_span, genZeroGerm_eq_finset_inf g₁]
  refine Finset.le_inf fun i _ => genZeroGerm_le_zeroGerm_of_mem_span g₂ ?_
  exact h (Ideal.subset_span ⟨i, rfl⟩)

theorem idealZeroGerm_mul {n : ℕ} (J₁ J₂ : Ideal (HoloGerm n)) :
    idealZeroGerm (J₁ * J₂) = idealZeroGerm J₁ ⊔ idealZeroGerm J₂ := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  obtain ⟨k₁, g₁, rfl⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J₁)
  obtain ⟨k₂, g₂, rfl⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J₂)
  let e := Fintype.equivFin (Fin k₁ × Fin k₂)
  let g : Fin (Fintype.card (Fin k₁ × Fin k₂)) → HoloGerm n :=
    fun p => g₁ (e.symm p).1 * g₂ (e.symm p).2
  have hspan : Ideal.span (Set.range g₁) * Ideal.span (Set.range g₂) =
      Ideal.span (Set.range g) := by
    rw [Ideal.span_mul_span]
    congr 1
    ext x
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      exact ⟨e (i, j), by simp⟩
    · rintro ⟨p, rfl⟩
      exact ⟨g₁ (e.symm p).1, ⟨_, rfl⟩, g₂ (e.symm p).2, ⟨_, rfl⟩, rfl⟩
  rw [hspan, idealZeroGerm_span, idealZeroGerm_span, idealZeroGerm_span]
  rw [genZeroGerm, genZeroGerm, genZeroGerm, ← SetGerm.ofSet_union, SetGerm.ofSet_eq_iff]
  have hev : ∀ p : Fin (Fintype.card (Fin k₁ × Fin k₂)),
      (g p).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (g₁ (e.symm p).1).repFn z * (g₂ (e.symm p).2).repFn z :=
    fun p => repFn_mul_ev _ _
  refine (Filter.eventually_all.mpr hev).mono fun z hz => propext ?_
  constructor
  · intro h
    by_cases h1 : ∀ i : Fin k₁, (g₁ i).repFn z = 0
    · exact Or.inl h1
    · right
      obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp h1
      intro j
      have h0 : (g (e (i₀, j))).repFn z = 0 := h (e (i₀, j))
      have hgz := hz (e (i₀, j))
      dsimp only at hgz
      rw [hgz, Equiv.symm_apply_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left hi₀
  · rintro (h1 | h2) p
    · have hgz := hz p
      dsimp only at hgz
      change (g p).repFn z = 0
      rw [hgz, h1 (e.symm p).1, zero_mul]
    · have hgz := hz p
      dsimp only at hgz
      change (g p).repFn z = 0
      rw [hgz, h2 (e.symm p).2, mul_zero]

theorem idealZeroGerm_inf {n : ℕ} (J₁ J₂ : Ideal (HoloGerm n)) :
    idealZeroGerm (J₁ ⊓ J₂) = idealZeroGerm J₁ ⊔ idealZeroGerm J₂ := by
  apply le_antisymm
  · calc
      idealZeroGerm (J₁ ⊓ J₂) ≤ idealZeroGerm (J₁ * J₂) :=
        idealZeroGerm_anti Ideal.mul_le_inf
      _ = idealZeroGerm J₁ ⊔ idealZeroGerm J₂ := idealZeroGerm_mul J₁ J₂
  · exact sup_le (idealZeroGerm_anti inf_le_left) (idealZeroGerm_anti inf_le_right)

theorem idealZeroGerm_finset_inf {n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → Ideal (HoloGerm n)) :
    idealZeroGerm (S.inf F) = S.sup (fun i => idealZeroGerm (F i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.inf_insert, Finset.sup_insert, idealZeroGerm_inf, ih]

theorem isAnalyticGerm_idealZeroGerm_all {n : ℕ} (J : Ideal (HoloGerm n)) :
    (idealZeroGerm J).IsAnalyticGerm := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  exact isAnalyticGerm_idealZeroGerm (Ideal.fg_of_isNoetherianRing J)

theorem idealZeroGerm_vanishingIdeal {n : ℕ} {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    idealZeroGerm (vanishingIdeal V) = V := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  apply le_antisymm
  · obtain ⟨U, X, h0U, ha, rfl⟩ := hV
    obtain ⟨W, hWo, h0W, _, k, f, hf, hXW⟩ := ha.2.2 0 h0U
    let g : Fin k → HoloGerm n := fun i => HoloGerm.ofHoloOn (f i) hWo h0W (hf i)
    have hg_mem : ∀ i : Fin k, g i ∈ vanishingIdeal (SetGerm.ofSet X) := by
      intro i
      change SetGerm.ofSet X ≤ (g i).zeroGerm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      have hev := HoloGerm.repFn_eventuallyEq_ofHoloOn (f i) hWo h0W (hf i)
      filter_upwards [hWo.mem_nhds h0W, hev] with z hzW hfg hzX
      rw [hfg]
      have hmem : z ∈ X ∩ W := ⟨hzX, hzW⟩
      rw [hXW] at hmem
      exact hmem.2 i
    have hspan_le : Ideal.span (Set.range g) ≤ vanishingIdeal (SetGerm.ofSet X) :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg_mem i)
    refine (idealZeroGerm_anti hspan_le).trans ?_
    rw [idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_le_iff]
    have hev : ∀ i : Fin k, (g i).repFn =ᶠ[𝓝 (0 : Cn n)] f i := fun i =>
      HoloGerm.repFn_eventuallyEq_ofHoloOn (f i) hWo h0W (hf i)
    filter_upwards [hWo.mem_nhds h0W, Filter.eventually_all.mpr hev] with z hzW hfg hz0
    have hmem : z ∈ {w ∈ W | ∀ i : Fin k, f i w = 0} :=
      ⟨hzW, fun i => by rw [← hfg i]; exact hz0 i⟩
    rw [← hXW] at hmem
    exact hmem.1
  · obtain ⟨k, g, hg⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing (vanishingIdeal V))
    rw [hg, idealZeroGerm_span, genZeroGerm_eq_finset_inf]
    refine Finset.le_inf fun i _ => ?_
    rw [← mem_vanishingIdeal_iff, hg]
    exact Ideal.subset_span ⟨i, rfl⟩

theorem isPrime_vanishingIdeal {n : ℕ} {V : SetGerm0 n} (hV : V.IsIrreducibleAnalyticGerm) :
    (vanishingIdeal V).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : HoloGerm n) ∈ vanishingIdeal V := by rw [htop]; trivial
    rw [mem_vanishingIdeal_iff, zeroGerm_one, le_bot_iff] at h1
    exact hV.2.1 h1
  · intro f g hfg
    rw [mem_vanishingIdeal_iff, zeroGerm_mul] at hfg
    have hVeq : V = (V ⊓ f.zeroGerm) ⊔ (V ⊓ g.zeroGerm) := by
      rw [← inf_sup_left]
      exact (inf_eq_left.mpr hfg).symm
    rcases hV.2.2 (V ⊓ f.zeroGerm) (V ⊓ g.zeroGerm)
        (hV.1.inf f.isAnalyticGerm_zeroGerm) (hV.1.inf g.isAnalyticGerm_zeroGerm) hVeq with
      h1 | h2
    · left; exact le_of_inf_eq h1.symm
    · right; exact le_of_inf_eq h2.symm

theorem vanishingIdeal_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    vanishingIdeal (SetGerm.mapCLE A V) =
      (vanishingIdeal V).comap (comapCLEHoloGerm A).toRingHom := by
  induction V using Quotient.inductionOn' with
  | h X =>
    ext f
    simp only [Ideal.mem_comap, mem_vanishingIdeal_iff]
    change SetGerm.ofSet (A '' X) ≤ f.zeroGerm ↔
      SetGerm.ofSet X ≤ (comapCLEHoloGerm A f).zeroGerm
    rw [HoloGerm.zeroGerm, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff, SetGerm.ofSet_le_iff]
    have hev : (comapCLEHoloGerm A f).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => f.repFn (A z) :=
      Filter.Germ.coe_eq.mp (comapCLEHoloGerm A f).coe_repFn
    have htA : Filter.Tendsto A (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
      simpa using A.continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    have htAs : Filter.Tendsto A.symm (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
      simpa using A.symm.continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    constructor
    · intro h
      filter_upwards [htA.eventually h, hev] with z hz hrep hx
      rw [hrep]
      exact hz ⟨z, hx, rfl⟩
    · intro h
      filter_upwards [htAs.eventually h, htAs.eventually hev] with w hw hrep hwA
      rcases hwA with ⟨x, hx, rfl⟩
      have hx' : A.symm (A x) ∈ X := by simpa using hx
      have hw' := hw hx'
      simp only [A.symm_apply_apply] at hw' hrep
      rwa [hrep] at hw'

theorem idealZeroGerm_comap_comapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (J : Ideal (HoloGerm n)) :
    idealZeroGerm (J.comap (comapCLEHoloGerm A).toRingHom) = SetGerm.mapCLE A (idealZeroGerm J) := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  obtain ⟨k, g, rfl⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J)
  let e : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm A).toRingEquiv
  let g' : Fin k → HoloGerm n := fun i => e.symm (g i)
  have hcomap : (Ideal.span (Set.range g)).comap e.toRingHom = Ideal.span (Set.range g') := by
    apply le_antisymm
    · intro x hx
      have hx' : e x ∈ Ideal.span (Set.range g) := hx
      have hmap := Ideal.mem_map_of_mem e.symm.toRingHom hx'
      rw [Ideal.map_span] at hmap
      have hinv : e.symm (e x) = x := e.symm_apply_apply x
      have hrange : e.symm.toRingHom '' Set.range g = Set.range g' := by
        ext y
        simp [g', Set.mem_image]
      rw [hrange] at hmap
      simpa [hinv] using hmap
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change e (e.symm (g i)) ∈ Ideal.span (Set.range g)
      rw [e.apply_symm_apply]
      exact Ideal.subset_span ⟨i, rfl⟩
  change idealZeroGerm ((Ideal.span (Set.range g)).comap e.toRingHom) = _
  rw [hcomap, idealZeroGerm_span, idealZeroGerm_span, genZeroGerm, genZeroGerm]
  change SetGerm.ofSet {z : Cn n | ∀ i : Fin k, (g' i).repFn z = 0} =
    SetGerm.ofSet (A '' {w : Cn n | ∀ i : Fin k, (g i).repFn w = 0})
  rw [SetGerm.ofSet_eq_iff]
  have hev : ∀ i : Fin k,
      (g' i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (g i).repFn (A.symm z) := fun i =>
    Filter.Germ.coe_eq.mp (comapCLEHoloGerm A.symm (g i)).coe_repFn
  refine (Filter.eventually_all.mpr hev).mono fun z hz => propext ?_
  constructor
  · intro h
    refine ⟨A.symm z, fun i => ?_, A.apply_symm_apply z⟩
    have hzi : (g' i).repFn z = (g i).repFn (A.symm z) := hz i
    rw [← hzi]
    exact h i
  · rintro ⟨w, hw, rfl⟩ i
    have hzi : (g' i).repFn (A w) = (g i).repFn (A.symm (A w)) := hz i
    rw [hzi, A.symm_apply_apply]
    exact hw i

/-! ### 2. Rückert's Nullstellensatz and corollaries -/

private theorem repFn_const_ev {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c :=
  Filter.Germ.coe_eq.mp (algebraMap ℂ (HoloGerm n) c).coe_repFn

private theorem repFn_sub_ev {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  have heq : a - b = a + algebraMap ℂ (HoloGerm n) (-1) * b := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hadd := repFn_add_ev a (algebraMap ℂ (HoloGerm n) (-1) * b)
  have hmul := repFn_mul_ev (algebraMap ℂ (HoloGerm n) (-1)) b
  have hc := repFn_const_ev (n := n) (-1)
  filter_upwards [hadd, hmul, hc] with z hza hzm hzc
  rw [heq, hza, hzm, hzc]
  ring

private theorem repFn_sum_ev {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_zero_ev
  | @insert i s hi ih =>
    have hadd := repFn_add_ev (f i) (∑ j ∈ s, f j)
    filter_upwards [hadd, ih] with z hza hzs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hza, hzs]

private theorem repFn_embedUp_ev {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_evalPolyHoloGerm_ev {q n : ℕ} (hq : q ≤ n) (ξ : HoloGerm n)
    (P : Polynomial (HoloGerm q)) :
    (evalPolyHoloGerm hq ξ P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (ξ.repFn z) := by
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom ξ P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_sum_ev (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k := fun k _ => by
    have hmul := repFn_mul_ev (embedHoloGermUp hq (P.coeff k)) (ξ ^ k)
    have hemb := repFn_embedUp_ev hq (P.coeff k)
    have hpow := repFn_pow_ev ξ k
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

private theorem polyEvalAt_coeff_of_zero {q : ℕ} {z' : Cn q}
    (h0 : (0 : HoloGerm q).repFn z' = 0) (P : Polynomial (HoloGerm q)) (k : ℕ) :
    (polyEvalAt P z').coeff k = (P.coeff k).repFn z' := by
  rw [polyEvalAt, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · have hgt : P.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, h0]

private theorem polyEvalAt_C_ev {q : ℕ} (c : HoloGerm q) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.C c) z' = Polynomial.C (c.repFn z') := by
  filter_upwards [repFn_zero_ev] with z' hz0
  ext k
  rw [polyEvalAt_coeff_of_zero hz0]
  cases k with
  | zero => simp
  | succ k => simp [hz0]

private theorem polyEvalAt_add_ev {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A + B) z' = polyEvalAt A z' + polyEvalAt B z' := by
  let N := max (A + B).natDegree (max A.natDegree B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A + B).coeff k).repFn z' = (A.coeff k).repFn z' + (B.coeff k).repFn z' := fun k _ => by
    rw [Polynomial.coeff_add]
    exact repFn_add_ev (A.coeff k) (B.coeff k)
  filter_upwards [repFn_zero_ev, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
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

private theorem polyEvalAt_mul_ev {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A * B) z' = polyEvalAt A z' * polyEvalAt B z' := by
  let N := max (A * B).natDegree (A.natDegree + B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A * B).coeff k).repFn z' =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (A.coeff p.1).repFn z' * (B.coeff p.2).repFn z' := by
    intro k _
    rw [Polynomial.coeff_mul]
    have hsum := repFn_sum_ev (Finset.HasAntidiagonal.antidiagonal k)
      (fun p => A.coeff p.1 * B.coeff p.2)
    have hp : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (A.coeff p.1 * B.coeff p.2).repFn =ᶠ[𝓝 (0 : Cn q)]
          fun z' => (A.coeff p.1).repFn z' * (B.coeff p.2).repFn z' := fun p _ =>
      repFn_mul_ev (A.coeff p.1) (B.coeff p.2)
    filter_upwards [hsum, (Filter.eventually_all_finset _).mpr hp] with z' hzs hzp
    rw [hzs]
    exact Finset.sum_congr rfl hzp
  filter_upwards [repFn_zero_ev, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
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

private theorem polyEvalAt_derivative_ev {q : ℕ} (P : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P.derivative z' = (polyEvalAt P z').derivative := by
  let N := max P.derivative.natDegree P.natDegree + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      (P.derivative.coeff k).repFn z' = (P.coeff (k + 1)).repFn z' * ((k : ℂ) + 1) := by
    intro k _
    rw [Polynomial.coeff_derivative]
    have hc : ((k : HoloGerm q) + 1).repFn =ᶠ[𝓝 (0 : Cn q)] fun _ => ((k : ℂ) + 1) := by
      have heq : (k : HoloGerm q) + 1 = algebraMap ℂ (HoloGerm q) ((k : ℂ) + 1) := by simp
      rw [heq]
      exact repFn_const_ev (n := q) ((k : ℂ) + 1)
    have hmul := repFn_mul_ev (P.coeff (k + 1)) ((k : HoloGerm q) + 1)
    filter_upwards [hmul, hc] with z' hzm hzc
    rw [hzm, hzc]
  filter_upwards [repFn_zero_ev, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
  ext k
  conv_lhs => rw [polyEvalAt_coeff_of_zero hz0, Polynomial.coeff_derivative]
  conv_rhs => rw [Polynomial.coeff_derivative, polyEvalAt_coeff_of_zero hz0]
  by_cases hkn : k < N
  · have hkk := hk k (Finset.mem_range.mpr hkn)
    rw [Polynomial.coeff_derivative] at hkk
    exact hkk
  · have h1 : P.derivative.natDegree < k := by omega
    have h2 : P.natDegree < k + 1 := by omega
    have hz_lhs : (P.coeff (k + 1) * ((k : HoloGerm q) + 1)).repFn z' = 0 := by
      rw [← Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt h1, hz0]
    rw [hz_lhs, Polynomial.coeff_eq_zero_of_natDegree_lt h2, hz0, zero_mul]

private theorem polyEvalAt_monic_ev {q : ℕ} {P : Polynomial (HoloGerm q)} (hP : P.Monic) :
    ∀ᶠ z' in 𝓝 (0 : Cn q),
      (polyEvalAt P z').Monic ∧ (polyEvalAt P z').natDegree = P.natDegree := by
  have hlead : (P.coeff P.natDegree).repFn =ᶠ[𝓝 (0 : Cn q)] fun _ => (1 : ℂ) := by
    rw [hP.coeff_natDegree]
    exact repFn_one_ev
  filter_upwards [repFn_zero_ev, hlead] with z' hz0 h1
  have hdeg : (polyEvalAt P z').natDegree = P.natDegree := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [polyEvalAt_coeff_of_zero hz0, Polynomial.coeff_eq_zero_of_natDegree_lt hk, hz0]
    · rw [polyEvalAt_coeff_of_zero hz0, h1]
      exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, polyEvalAt_coeff_of_zero hz0, h1]

private theorem distinguished_roots_lt_ev {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : IsDistinguishedPoly P) (hdeg : 1 ≤ P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ w : ℂ, (polyEvalAt P z').eval w = 0 → ‖w‖ < ε := by
  let s := P.natDegree
  have hlead : (P.coeff s).repFn =ᶠ[𝓝 (0 : Cn q)] fun _ => (1 : ℂ) := by
    rw [hP.monic.coeff_natDegree]
    exact repFn_one_ev
  have hk_ev : ∀ k ∈ Finset.range s, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ‖(P.coeff k).repFn z'‖ < ε ^ (s - k) / (2 * (s : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    let hc := P.coeff k
    have hcont : ContinuousAt hc.repFn (0 : Cn q) :=
      hc.differentiableOn_repFn.continuousOn.continuousAt (hc.isOpen_repDom.mem_nhds hc.zero_mem_repDom)
    have h0 : hc.repFn (0 : Cn q) = 0 := by
      have hv : hc.repFn 0 = hc.eval0 := congrArg Filter.Germ.value hc.coe_repFn
      rw [hv, ← mem_maxIdeal_iff]
      exact hP.mem hk
    have hpos : (0 : ℝ) < ε ^ (s - k) / (2 * (s : ℝ)) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hdeg
      positivity
    have htend : Filter.Tendsto (fun z' => ‖hc.repFn z'‖) (𝓝 (0 : Cn q)) (𝓝 0) := by
      simpa [h0] using hcont.norm.tendsto
    exact htend.eventually (gt_mem_nhds hpos)
  filter_upwards [hlead, (Filter.eventually_all_finset _).mpr hk_ev] with z' h1 hk w hw
  by_contra hge
  push Not at hge
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hε hge
  have hev_poly : (polyEvalAt P z').eval w =
      w ^ s + ∑ k ∈ Finset.range s, (P.coeff k).repFn z' * w ^ k := by
    simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_range_succ, h1, one_mul, add_comm]
  have hw_pow : w ^ s = - ∑ k ∈ Finset.range s, (P.coeff k).repFn z' * w ^ k := by
    rw [hev_poly] at hw
    exact eq_neg_of_add_eq_zero_left hw
  have hnorm_le : ‖w‖ ^ s ≤ ∑ k ∈ Finset.range s, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k := by
    calc
      ‖w‖ ^ s = ‖w ^ s‖ := (norm_pow w s).symm
      _ = ‖∑ k ∈ Finset.range s, (P.coeff k).repFn z' * w ^ k‖ := by
          rw [hw_pow, norm_neg]
      _ ≤ ∑ k ∈ Finset.range s, ‖(P.coeff k).repFn z' * w ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range s, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
  have hterm_lt : ∀ k ∈ Finset.range s,
      ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k < ‖w‖ ^ s / (2 * (s : ℝ)) := by
    intro k hk_mem
    have hk_lt : k < s := Finset.mem_range.mp hk_mem
    have hcoeff_lt := hk k hk_mem
    have hpow_le : ε ^ (s - k) ≤ ‖w‖ ^ (s - k) := pow_le_pow_left₀ hε.le hge _
    have hw_k_pos : 0 < ‖w‖ ^ k := pow_pos hw_pos k
    calc
      ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k
          < (ε ^ (s - k) / (2 * (s : ℝ))) * ‖w‖ ^ k := mul_lt_mul_of_pos_right hcoeff_lt hw_k_pos
      _ ≤ (‖w‖ ^ (s - k) / (2 * (s : ℝ))) * ‖w‖ ^ k := by gcongr
      _ = (‖w‖ ^ (s - k) * ‖w‖ ^ k) / (2 * (s : ℝ)) := by ring
      _ = ‖w‖ ^ s / (2 * (s : ℝ)) := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
  have hsum_lt : (∑ k ∈ Finset.range s, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k) < ‖w‖ ^ s := by
    have hne : (Finset.range s).Nonempty := ⟨0, Finset.mem_range.mpr hdeg⟩
    have hsum1 := Finset.sum_lt_sum_of_nonempty hne hterm_lt
    have hsum2 : (∑ _ ∈ Finset.range s, ‖w‖ ^ s / (2 * (s : ℝ))) = ‖w‖ ^ s / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hsR]
    have hsum3 : ‖w‖ ^ s / 2 < ‖w‖ ^ s := half_lt_self (pow_pos hw_pos s)
    linarith [hsum1, hsum2, hsum3]
  linarith

section PrimeNullstellensatzHelpers

open Catlin.Standard.AnalyticGeometry.AnalyticCover

private theorem polydisc_subset_ball {m : ℕ} {R : ℝ} (hR : 0 < R) :
    polydisc (fun _ : Fin m => R / (2 * (m + 1 : ℝ))) ⊆ Metric.ball (0 : Cn m) R := by
  intro z hz
  have hsub : combineCoords z (0 : Cn (m - m)) ∈
      cylinderSet
        (polydisc fun _ : Fin m => R / (2 * (m + 1 : ℝ)))
        (polydisc fun _ : Fin (m - m) => R / (2 * (m + 1 : ℝ))) := by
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
    polydisc r₁ ⊆ polydisc r₂ := fun _ hz i =>
  lt_of_lt_of_le (hz i) (hle i)

private theorem ideal_le_vanishingIdeal_idealZeroGerm {n : ℕ} (J : Ideal (HoloGerm n)) :
    J ≤ vanishingIdeal (idealZeroGerm J) := by
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  obtain ⟨k, g, hg⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing J)
  intro f hf
  rw [mem_vanishingIdeal_iff, hg, idealZeroGerm_span]
  exact genZeroGerm_le_zeroGerm_of_mem_span g (hg ▸ hf)

private theorem vanishingIdeal_idealZeroGerm_of_isPrime_param {n : ℕ} {p : Ideal (HoloGerm n)}
    (hp : p.IsPrime) (D : PrimeParamData p) :
    vanishingIdeal (idealZeroGerm D.p') ≤ D.p' := by
  have hp' : D.p'.IsPrime := hp.comap _
  intro f hf
  obtain ⟨gtilde, hgtilde⟩ :=
    multivariable_weierstrass_reduction D.hq_le D.P_coord D.hP_coord_dist f
  have hspanP : Ideal.span (Set.range fun j : Fin (n - D.q) =>
      polyToHoloGermAt D.hq_le j (D.P_coord j)) ≤ D.p' :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact D.hP_coord_mem j)
  have hf_red : f - evalMvPolyHoloGerm D.hq_le gtilde ∈ D.p' := hspanP hgtilde
  obtain ⟨N, H, hH⟩ := poly_subst_clear_denom D.hq_le D.δ D.ξ D.Q_coord gtilde
  have hspanQ : Ideal.span (Set.range fun j : Fin (n - D.q) =>
      embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨D.q + j.val, by have := j.isLt; omega⟩ -
        evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)) ≤ D.p' :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact D.hQ_coord_mem j)
  have hH_red : (embedHoloGermUp D.hq_le D.δ) ^ N * evalMvPolyHoloGerm D.hq_le gtilde -
      evalPolyHoloGerm D.hq_le D.ξ H ∈ D.p' := hspanQ hH
  have hcomb : (embedHoloGermUp D.hq_le D.δ) ^ N * f - evalPolyHoloGerm D.hq_le D.ξ H ∈ D.p' := by
    have heq : (embedHoloGermUp D.hq_le D.δ) ^ N * f - evalPolyHoloGerm D.hq_le D.ξ H =
        (embedHoloGermUp D.hq_le D.δ) ^ N * (f - evalMvPolyHoloGerm D.hq_le gtilde) +
        ((embedHoloGermUp D.hq_le D.δ) ^ N * evalMvPolyHoloGerm D.hq_le gtilde -
          evalPolyHoloGerm D.hq_le D.ξ H) := by ring
    rw [heq]
    exact D.p'.add_mem (D.p'.mul_mem_left _ hf_red) hH_red
  let S : Polynomial (HoloGerm D.q) := H /ₘ D.P_prim
  let R : Polynomial (HoloGerm D.q) := H %ₘ D.P_prim
  have hdiv : R + D.P_prim * S = H := Polynomial.modByMonic_add_div H D.P_prim
  have hR_deg : R.degree < (D.P_prim.natDegree : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt H D.hP_prim_dist.monic
    rwa [Polynomial.degree_eq_natDegree D.hP_prim_dist.monic.ne_zero] at hlt
  let f₀ : HoloGerm n := evalPolyHoloGerm D.hq_le D.ξ R
  have hf₀_diff : (embedHoloGermUp D.hq_le D.δ) ^ N * f - f₀ ∈ D.p' := by
    have heq : (embedHoloGermUp D.hq_le D.δ) ^ N * f - f₀ =
        ((embedHoloGermUp D.hq_le D.δ) ^ N * f - evalPolyHoloGerm D.hq_le D.ξ H) +
          evalPolyHoloGerm D.hq_le D.ξ D.P_prim * evalPolyHoloGerm D.hq_le D.ξ S := by
      have hH_eval : evalPolyHoloGerm D.hq_le D.ξ H =
          f₀ + evalPolyHoloGerm D.hq_le D.ξ D.P_prim * evalPolyHoloGerm D.hq_le D.ξ S := by
        dsimp only [f₀]
        rw [← hdiv, map_add, map_mul]
      rw [hH_eval]
      ring
    rw [heq]
    exact D.p'.add_mem hcomb (D.p'.mul_mem_right _ D.hP_prim_mem)
  have hf₀_van : f₀ ∈ vanishingIdeal (idealZeroGerm D.p') := by
    have hdiff_van := ideal_le_vanishingIdeal_idealZeroGerm D.p' hf₀_diff
    have hmul_van := (vanishingIdeal (idealZeroGerm D.p')).mul_mem_left
      ((embedHoloGermUp D.hq_le D.δ) ^ N) hf
    have heq : f₀ = (embedHoloGermUp D.hq_le D.δ) ^ N * f -
        ((embedHoloGermUp D.hq_le D.δ) ^ N * f - f₀) := by ring
    rw [heq]
    exact (vanishingIdeal (idealZeroGerm D.p')).sub_mem hmul_van hdiff_van
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_natDeg : R.natDegree < D.P_prim.natDegree := by
      have hdeg_eq : R.degree = (R.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hR_ne
      rw [hdeg_eq] at hR_deg
      exact WithBot.coe_lt_coe.mp hR_deg
    obtain ⟨ρ', ρ'', M, g, hρ', hρ'', hspan, hd_dom, _, _, hlift⟩ :=
      exists_polydisc_primeParam_rep hp D
    have hf₀_le : genZeroGerm g ≤ f₀.zeroGerm := by
      rw [mem_vanishingIdeal_iff, hspan, idealZeroGerm_span] at hf₀_van
      exact hf₀_van
    have hev_van : ∀ᶠ z in 𝓝 (0 : Cn n), (∀ l : Fin M, (g l).repFn z = 0) → f₀.repFn z = 0 := by
      rw [genZeroGerm, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hf₀_le
      exact hf₀_le
    have hev_f₀ : f₀.repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (polyEvalAt R (projFirst D.q z)).eval (D.ξ.repFn z) :=
      repFn_evalPolyHoloGerm_ev D.hq_le D.ξ R
    obtain ⟨R_n, hR_n, hball_n⟩ := Metric.mem_nhds_iff.mp (hev_van.and hev_f₀)
    let r₀ : ℝ := R_n / (2 * (n + 1 : ℝ))
    have hr₀ : 0 < r₀ := div_pos hR_n (by positivity)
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
    have hev_d_mul : D.d.repFn =ᶠ[𝓝 (0 : Cn D.q)] fun z' => D.δ.repFn z' * D.discRes.repFn z' :=
      repFn_mul_ev D.δ D.discRes
    have hev_bez : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
          polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
          Polynomial.C (D.discRes.repFn z') := by
      have ha := polyEvalAt_add_ev (D.U_bez * D.P_prim) (D.V_bez * D.P_prim.derivative)
      have hm1 := polyEvalAt_mul_ev D.U_bez D.P_prim
      have hm2 := polyEvalAt_mul_ev D.V_bez D.P_prim.derivative
      have hd := polyEvalAt_derivative_ev D.P_prim
      have hc := polyEvalAt_C_ev D.discRes
      filter_upwards [ha, hm1, hm2, hd, hc] with z' h1 h2 h3 h4 h5
      rw [← h4, ← h3, ← h2, ← h1, D.hbez, h5]
    have hev_R_dom : ∀ k ∈ Finset.range (R.natDegree + 1),
        ∀ᶠ z' in 𝓝 (0 : Cn D.q), z' ∈ (R.coeff k).repDom := fun k _ =>
      (R.coeff k).isOpen_repDom.mem_nhds (R.coeff k).zero_mem_repDom
    have hev_roots_bnd : ∀ j : Fin (n - D.q), ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        ∀ w : ℂ, (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < r₀ := fun j =>
      distinguished_roots_lt_ev (D.hP_coord_dist j) (hP_coord_deg_pos j) hr₀
    have hev_ball_q : ∀ᶠ z' in 𝓝 (0 : Cn D.q),
        (0 : HoloGerm D.q).repFn z' = 0 ∧
        D.d.repFn z' = D.δ.repFn z' * D.discRes.repFn z' ∧
        ((polyEvalAt D.P_prim z').Monic ∧ (polyEvalAt D.P_prim z').natDegree = D.P_prim.natDegree) ∧
        (polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
          polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
          Polynomial.C (D.discRes.repFn z')) ∧
        (∀ k ∈ Finset.range (R.natDegree + 1), z' ∈ (R.coeff k).repDom) ∧
        (∀ j : Fin (n - D.q), ∀ w : ℂ, (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < r₀) := by
      filter_upwards [repFn_zero_ev, hev_d_mul, polyEvalAt_monic_ev D.hP_prim_dist.monic,
        hev_bez, (Filter.eventually_all_finset _).mpr hev_R_dom,
        Filter.eventually_all.mpr hev_roots_bnd] with z' h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨R_q, hR_q, hball_q⟩ := Metric.mem_nhds_iff.mp hev_ball_q
    let r_q : Fin D.q → ℝ := fun i => min (ρ' i) (min r₀ (R_q / (2 * (D.q + 1 : ℝ))))
    have hr_q : ∀ i, 0 < r_q i := fun i =>
      lt_min (hρ' i) (lt_min hr₀ (div_pos hR_q (by positivity)))
    have hpoly_sub_ρ' : polydisc r_q ⊆ polydisc ρ' :=
      polydisc_mono fun i => min_le_left _ _
    have hpoly_sub_r₀ : polydisc r_q ⊆ polydisc (fun _ => r₀) :=
      polydisc_mono fun _ => (min_le_right _ _).trans (min_le_left _ _)
    have hpoly_sub_Rq : polydisc r_q ⊆ Metric.ball (0 : Cn D.q) R_q := fun z' hz' =>
      polydisc_subset_ball hR_q
        (polydisc_mono (fun _ => (min_le_right _ _).trans (min_le_right _ _)) hz')
    have hd_dom_q : polydisc r_q ⊆ D.d.repDom := by
      intro z' hz'
      have hz_comb : combineCoords z' (0 : Cn (n - D.q)) ∈
          cylinderSet (polydisc ρ') (polydisc ρ'') := by
        change projFirst D.q (combineCoords z' (0 : Cn (n - D.q))) ∈ _ ∧
          projRest D.q (combineCoords z' (0 : Cn (n - D.q))) ∈ _
        rw [projFirst_combineCoords D.hq_le, projRest_combineCoords]
        exact ⟨hpoly_sub_ρ' hz', zero_mem_polydisc hρ''⟩
      have hmem := hd_dom hz_comb
      rwa [Set.mem_preimage, projFirst_combineCoords D.hq_le] at hmem
    have hd_ne : D.d ≠ 0 := mul_ne_zero D.hδ_ne D.hdiscRes_ne
    have hd_ex : ∃ z' ∈ polydisc r_q, D.d.repFn z' ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hd_ne
      ext1
      rw [← D.d.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
      filter_upwards [(isOpen_polydisc r_q).mem_nhds
        (zero_mem_polydisc hr_q), repFn_zero_ev] with z' hz' hz0
      rw [hzero z' hz', hz0]
    let U'_reg : Set (Cn D.q) := {z' ∈ polydisc r_q | D.d.repFn z' ≠ 0}
    have hdense : polydisc r_q ⊆ closure U'_reg :=
      (polydisc_nonvanishing_open_dense_connected hr_q
        (D.d.differentiableOn_repFn.mono hd_dom_q) hd_ex).2.1
    have hR_eval_zero : ∀ z' ∈ U'_reg, polyEvalAt R z' = 0 := by
      rintro z' ⟨hz', hd_z'⟩
      have hq := hball_q (hpoly_sub_Rq hz')
      have hdisc_ne : D.discRes.repFn z' ≠ 0 := by
        intro h0
        apply hd_z'
        rw [hq.2.1, h0, mul_zero]
      have hsep : (polyEvalAt D.P_prim z').Separable := by
        rw [Polynomial.separable_def']
        refine ⟨Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.U_bez z',
          Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.V_bez z', ?_⟩
        calc
          Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
              Polynomial.C (D.discRes.repFn z')⁻¹ * polyEvalAt D.V_bez z' *
                (polyEvalAt D.P_prim z').derivative
              = Polynomial.C (D.discRes.repFn z')⁻¹ *
                (polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
                  polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative) := by ring
          _ = Polynomial.C (D.discRes.repFn z')⁻¹ * Polynomial.C (D.discRes.repFn z') := by
              rw [hq.2.2.2.1]
          _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hdisc_ne, Polynomial.C_1]
      have hnodup : (polyEvalAt D.P_prim z').roots.Nodup := Polynomial.nodup_roots hsep
      have hcard_prim : (polyEvalAt D.P_prim z').roots.card = D.P_prim.natDegree := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hq.2.2.1.2]
      have hroot_R : ∀ w ∈ (polyEvalAt D.P_prim z').roots, (polyEvalAt R z').IsRoot w := by
        intro w hw
        have hw_eval : (polyEvalAt D.P_prim z').eval w = 0 :=
          (Polynomial.mem_roots hsep.ne_zero).mp hw
        obtain ⟨_, hP_coord_z'', hg_z'', hξ_z''⟩ :=
          hlift z' (hpoly_sub_ρ' hz') hd_z' w hw_eval
        let z'' : Cn (n - D.q) := Cn.mk fun j =>
          (polyEvalAt (D.Q_coord j) z').eval w / D.δ.repFn z'
        have hz''_r₀ : z'' ∈ polydisc (fun _ => r₀) := fun j =>
          hq.2.2.2.2.2 j (z'' j) (hP_coord_z'' j)
        have hcomb_ball : combineCoords z' z'' ∈ Metric.ball (0 : Cn n) R_n := by
          refine cylinderSet_polydisc_subset_ball D.hq_le hR_n ⟨?_, ?_⟩
          · simpa [projFirst_combineCoords D.hq_le] using hpoly_sub_r₀ hz'
          · simpa [projRest_combineCoords] using hz''_r₀
        have hn := hball_n hcomb_ball
        have hf₀_0 : f₀.repFn (combineCoords z' z'') = 0 := hn.1 hg_z''
        have hf₀_ev : f₀.repFn (combineCoords z' z'') =
            (polyEvalAt R (projFirst D.q (combineCoords z' z''))).eval
              (D.ξ.repFn (combineCoords z' z'')) := hn.2
        rw [hf₀_ev, projFirst_combineCoords D.hq_le, hξ_z''] at hf₀_0
        exact hf₀_0
      by_contra hRz'_ne
      have hsub : (polyEvalAt D.P_prim z').roots ≤ (polyEvalAt R z').roots :=
        (Multiset.le_iff_subset hnodup).mpr fun w hw =>
          (Polynomial.mem_roots hRz'_ne).mpr (hroot_R w hw)
      have hcard_le : (polyEvalAt D.P_prim z').roots.card ≤ (polyEvalAt R z').roots.card :=
        Multiset.card_le_card hsub
      have hnatDeg_R : (polyEvalAt R z').natDegree ≤ R.natDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [polyEvalAt_coeff_of_zero hq.1, Polynomial.coeff_eq_zero_of_natDegree_lt hk, hq.1]
      have hbound := hcard_le.trans (Polynomial.card_roots' (polyEvalAt R z'))
      omega
    have hR_coeff_zero : ∀ k ∈ Finset.range (R.natDegree + 1),
        ∀ z' ∈ polydisc r_q, (R.coeff k).repFn z' = 0 := by
      intro k hk z' hz'
      have hq := hball_q (hpoly_sub_Rq hz')
      have hcont : ContinuousAt (R.coeff k).repFn z' :=
        (R.coeff k).differentiableOn_repFn.continuousOn.continuousAt
          ((R.coeff k).isOpen_repDom.mem_nhds (hq.2.2.2.2.1 k hk))
      by_contra hne
      obtain ⟨U_nb, hU_nb, hne_nb⟩ := Filter.eventually_iff_exists_mem.mp (hcont.eventually_ne hne)
      obtain ⟨w', hw'_nb, hw'_reg⟩ := mem_closure_iff_nhds.mp (hdense hz') U_nb hU_nb
      have hw'_mem : w' ∈ polydisc r_q := hw'_reg.1
      have hw'_0 : (R.coeff k).repFn w' = 0 := by
        have hqw := hball_q (hpoly_sub_Rq hw'_mem)
        rw [← polyEvalAt_coeff_of_zero hqw.1, hR_eval_zero w' hw'_reg, Polynomial.coeff_zero]
      exact hne_nb w' hw'_nb hw'_0
    have hlead_zero : R.leadingCoeff = 0 := by
      change R.coeff R.natDegree = 0
      ext1
      rw [← (R.coeff R.natDegree).coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
      filter_upwards [(isOpen_polydisc r_q).mem_nhds
        (zero_mem_polydisc hr_q), repFn_zero_ev] with z' hz' hz0
      rw [hR_coeff_zero R.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _)) z' hz', hz0]
    exact hR_ne (Polynomial.leadingCoeff_eq_zero.mp hlead_zero)
  have hf₀_zero : f₀ = 0 := by
    dsimp only [f₀]
    rw [hR_zero, map_zero]
  have hmul_mem : (embedHoloGermUp D.hq_le D.δ) ^ N * f ∈ D.p' := by
    simpa [hf₀_zero] using hf₀_diff
  have hδ_not_mem : embedHoloGermUp D.hq_le D.δ ∉ D.p' := by
    intro hmem
    apply D.hδ_ne
    apply D.inj_base
    change Ideal.Quotient.mk D.p' (embedHoloGermUp D.hq_le D.δ) =
      Ideal.Quotient.mk D.p' (embedHoloGermUp D.hq_le 0)
    rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hpow_not_mem : (embedHoloGermUp D.hq_le D.δ) ^ N ∉ D.p' := by
    intro hmem
    exact hδ_not_mem (hp'.mem_of_pow_mem N hmem)
  exact (hp'.mem_or_mem hmul_mem).resolve_left hpow_not_mem

end PrimeNullstellensatzHelpers

theorem vanishingIdeal_idealZeroGerm_of_isPrime {n : ℕ} {p : Ideal (HoloGerm n)}
    (hp : p.IsPrime) : vanishingIdeal (idealZeroGerm p) = p := by
  apply le_antisymm
  · obtain ⟨D⟩ := prime_ideal_parametrization hp
    have hle' := vanishingIdeal_idealZeroGerm_of_isPrime_param hp D
    intro f hf
    let e : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm D.A).toRingEquiv
    have hf_comap : e.symm f ∈ (vanishingIdeal (idealZeroGerm p)).comap e.toRingHom := by
      change e (e.symm f) ∈ vanishingIdeal (idealZeroGerm p)
      rwa [e.apply_symm_apply]
    rw [← vanishingIdeal_mapCLE D.A (idealZeroGerm p),
      ← idealZeroGerm_comap_comapCLE D.A p] at hf_comap
    have hf_p' : e.symm f ∈ D.p' := hle' hf_comap
    change e (e.symm f) ∈ p at hf_p'
    rwa [e.apply_symm_apply] at hf_p'
  · exact ideal_le_vanishingIdeal_idealZeroGerm p

/-- Rückert's Nullstellensatz in `HoloGerm n` (`pf-p10-germs-nullstellensatz` target):
`I(Z(J)) = √J` for every ideal `J` of `O_n`. -/
theorem ruckert_nullstellensatz {n : ℕ} (J : Ideal (HoloGerm n)) :
    vanishingIdeal (idealZeroGerm J) = J.radical := by
  apply le_antisymm
  · rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun p hp => ?_
    calc
      vanishingIdeal (idealZeroGerm J) ≤ vanishingIdeal (idealZeroGerm p) :=
        vanishingIdeal_anti (idealZeroGerm_anti hp.1.2)
      _ = p := vanishingIdeal_idealZeroGerm_of_isPrime hp.1.1
  · rw [(isRadical_vanishingIdeal (idealZeroGerm J)).radical_le_iff]
    exact ideal_le_vanishingIdeal_idealZeroGerm J

theorem isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime {n : ℕ} {p : Ideal (HoloGerm n)}
    (hp : p.IsPrime) : (idealZeroGerm p).IsIrreducibleAnalyticGerm := by
  refine ⟨isAnalyticGerm_idealZeroGerm_all p, ?_, ?_⟩
  · intro hbot
    apply hp.ne_top
    rw [← vanishingIdeal_idealZeroGerm_of_isPrime hp, hbot, vanishingIdeal_bot]
  · intro V₁ V₂ hV₁ hV₂ hsup
    have hinf : p = vanishingIdeal V₁ ⊓ vanishingIdeal V₂ := by
      rw [← vanishingIdeal_idealZeroGerm_of_isPrime hp, hsup, vanishingIdeal_sup]
    have hle : vanishingIdeal V₁ ⊓ vanishingIdeal V₂ ≤ p := hinf.ge
    rcases hp.inf_le.mp hle with h1 | h2
    · left
      apply le_antisymm
      · calc
          idealZeroGerm p ≤ idealZeroGerm (vanishingIdeal V₁) := idealZeroGerm_anti h1
          _ = V₁ := idealZeroGerm_vanishingIdeal hV₁
      · calc
          V₁ ≤ V₁ ⊔ V₂ := le_sup_left
          _ = idealZeroGerm p := hsup.symm
    · right
      apply le_antisymm
      · calc
          idealZeroGerm p ≤ idealZeroGerm (vanishingIdeal V₂) := idealZeroGerm_anti h2
          _ = V₂ := idealZeroGerm_vanishingIdeal hV₂
      · calc
          V₂ ≤ V₁ ⊔ V₂ := le_sup_right
          _ = idealZeroGerm p := hsup.symm

theorem isIrreducibleAnalyticGerm_iff_isPrime_vanishingIdeal {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsAnalyticGerm) : V.IsIrreducibleAnalyticGerm ↔ (vanishingIdeal V).IsPrime := by
  refine ⟨isPrime_vanishingIdeal, fun hp => ?_⟩
  have hirr := isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hp
  rwa [idealZeroGerm_vanishingIdeal hV] at hirr

theorem idealZeroGerm_eq_idealZeroGerm_iff_radical {n : ℕ} (J₁ J₂ : Ideal (HoloGerm n)) :
    idealZeroGerm J₁ = idealZeroGerm J₂ ↔ J₁.radical = J₂.radical := by
  constructor
  · intro h
    rw [← ruckert_nullstellensatz J₁, ← ruckert_nullstellensatz J₂, h]
  · intro h
    rw [← idealZeroGerm_vanishingIdeal (isAnalyticGerm_idealZeroGerm_all J₁),
      ← idealZeroGerm_vanishingIdeal (isAnalyticGerm_idealZeroGerm_all J₂),
      ruckert_nullstellensatz J₁, ruckert_nullstellensatz J₂, h]

theorem vanishingIdeal_idealZeroGerm_eq_of_isRadical {n : ℕ} {J : Ideal (HoloGerm n)}
    (hJ : J.IsRadical) : vanishingIdeal (idealZeroGerm J) = J := by
  rw [ruckert_nullstellensatz, Ideal.radical_eq_iff.mpr hJ]

theorem idealZeroGerm_eq_bot_iff {n : ℕ} (J : Ideal (HoloGerm n)) :
    idealZeroGerm J = ⊥ ↔ J = ⊤ := by
  constructor
  · intro h
    have hrad : J.radical = ⊤ := by
      rw [← ruckert_nullstellensatz J, h, vanishingIdeal_bot]
    exact Ideal.radical_eq_top.mp hrad
  · rintro rfl
    exact idealZeroGerm_top n

section FiniteEmbedHelpers

open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv

private noncomputable def joinLastCLM_full (k : ℕ) : Cn k × ℂ →L[ℂ] Cn (k + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => joinLast p.1 p.2
      map_add' := fun p q => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast]
      map_smul' := fun c p => by
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx <;> simp [joinLast] }

private theorem splitLeft_joinLast {k : ℕ} (z' : Cn k) (w : ℂ) :
    splitLeft k 1 (joinLast z' w) = z' := by
  apply Cn.ext
  intro i
  simp [splitLeft, joinLast, Fin.snoc]

private theorem lastCoord_joinLast {k : ℕ} (z' : Cn k) (w : ℂ) :
    lastCoord k (joinLast z' w) = w := by
  simp [lastCoord, joinLast]

private theorem isRegularInLast_of_joinLast_pow_ev {k N : ℕ} {f : HoloGerm (k + 1)}
    (h : (fun w : ℂ => f.repFn (joinLast (0 : Cn k) w)) =ᶠ[𝓝 (0 : ℂ)] fun w => w ^ N) :
    IsRegularInLast f N := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h.iteratedDeriv_eq j, iteratedDeriv_fun_pow_zero]
    simp [Nat.ne_of_lt hj]
  · rw [h.iteratedDeriv_eq N, iteratedDeriv_fun_pow_zero]
    simp only [↓reduceIte]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)

private theorem repFn_prod_ev {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∏ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∏ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_one_ev
  | @insert i s hi ih =>
    have hmul := repFn_mul_ev (f i) (∏ j ∈ s, f j)
    filter_upwards [hmul, ih] with z hzm hzp
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hzm, hzp]

private theorem repFn_matrix_det_ev {k s : ℕ} (A : Matrix (Fin s) (Fin s) (HoloGerm k)) :
    A.det.repFn =ᶠ[𝓝 (0 : Cn k)]
      fun z' => (Matrix.of fun row col => (A row col).repFn z').det := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin s),
      (((Equiv.Perm.sign σ : ℤ) : HoloGerm k) * ∏ i : Fin s, A (σ i) i).repFn =ᶠ[𝓝 (0 : Cn k)]
        fun z' => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin s, (A (σ i) i).repFn z' := by
    intro σ
    have hc : (((Equiv.Perm.sign σ : ℤ) : HoloGerm k)).repFn =ᶠ[𝓝 (0 : Cn k)]
        fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      have heq : ((Equiv.Perm.sign σ : ℤ) : HoloGerm k) =
          algebraMap ℂ (HoloGerm k) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
      rw [heq]
      exact repFn_const_ev ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hp := repFn_prod_ev Finset.univ (fun i : Fin s => A (σ i) i)
    have hm := repFn_mul_ev ((Equiv.Perm.sign σ : ℤ) : HoloGerm k) (∏ i : Fin s, A (σ i) i)
    filter_upwards [hm, hc, hp] with z' hzm hzc hzp
    rw [hzm, hzc, hzp]
  have hsum := repFn_sum_ev (Finset.univ : Finset (Equiv.Perm (Fin s)))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : HoloGerm k) * ∏ i : Fin s, A (σ i) i)
  filter_upwards [hsum, Filter.eventually_all.mpr hterm] with z' hzs hzt
  rw [Matrix.det_apply', Matrix.det_apply']
  rw [hzs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa using hzt σ

private theorem repFn_lastVarGerm_ev (k : ℕ) :
    (lastVarGerm k).repFn =ᶠ[𝓝 (0 : Cn (k + 1))] fun z => z (Fin.last k) :=
  Filter.Germ.coe_eq.mp (lastVarGerm k).coe_repFn

private theorem repFn_embedHoloGerm_ev (k : ℕ) (g : HoloGerm k) :
    (embedHoloGerm k g).repFn =ᶠ[𝓝 (0 : Cn (k + 1))] fun z => g.repFn (splitLeft k 1 z) :=
  Filter.Germ.coe_eq.mp (embedHoloGerm k g).coe_repFn

private theorem poly_eq_sum_range_of_degree_lt {R : Type*} [Semiring R] {r : Polynomial R} {s : ℕ}
    (hr : r.degree < (s : WithBot ℕ)) :
    r = ∑ j ∈ Finset.range s, Polynomial.C (r.coeff j) * Polynomial.X ^ j := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (Polynomial.degree_lt_iff_coeff_zero r s).mp hr k (Nat.le_of_not_lt hk)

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

private theorem projRest_apply (q n : ℕ) (z : Cn n) (j : Fin (n - q)) :
    projRest q z j = z ⟨q + j.val, by omega⟩ := rfl

private theorem joinLast_castSucc {k : ℕ} (z' : Cn k) (w : ℂ) (i : Fin k) :
    joinLast z' w i.castSucc = z' i := by
  simp [joinLast, Fin.snoc_castSucc]

private theorem joinLast_last {k : ℕ} (z' : Cn k) (w : ℂ) :
    joinLast z' w (Fin.last k) = w := by
  simp [joinLast, Fin.snoc_last]

private noncomputable def castCnCLM {m n : ℕ} (h : m = n) : Cn m →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk fun k => z ⟨k.val, h ▸ k.isLt⟩
      map_add' := fun x y => by apply Cn.ext; intro k; simp
      map_smul' := fun c x => by apply Cn.ext; intro k; simp }

private theorem castCnCLM_apply {m n : ℕ} (h : m = n) (z : Cn m) (k : Fin n) :
    castCnCLM h z k = z ⟨k.val, h ▸ k.isLt⟩ := rfl

private theorem finite_step_down {n k s : ℕ} (hk_n : k + 1 ≤ n) {p : Ideal (HoloGerm n)}
    {f_last : HoloGerm (k + 1)} (hf_reg : IsRegularInLast f_last s)
    (hf_mem : embedHoloGermUp hk_n f_last ∈ p)
    (hfin : @Module.Finite (HoloGerm (k + 1)) (HoloGerm n ⧸ p) _ _
      (((Ideal.Quotient.mk p).comp (embedHoloGermUp hk_n).toRingHom).toAlgebra.toModule)) :
    let hk_n' : k ≤ n := Nat.le_of_succ_le hk_n
    @Module.Finite (HoloGerm k) (HoloGerm n ⧸ p) _ _
      (((Ideal.Quotient.mk p).comp (embedHoloGermUp hk_n').toRingHom).toAlgebra.toModule) := by
  obtain ⟨⟨T, hT⟩⟩ := hfin
  let hk_n' : k ≤ n := Nat.le_of_succ_le hk_n
  let φ : HoloGerm (k + 1) →+* HoloGerm n ⧸ p :=
    (Ideal.Quotient.mk p).comp (embedHoloGermUp hk_n).toRingHom
  let _ : Algebra (HoloGerm k) (HoloGerm n ⧸ p) :=
    ((Ideal.Quotient.mk p).comp (embedHoloGermUp hk_n').toRingHom).toAlgebra
  let π : HoloGerm n →+* HoloGerm n ⧸ p := Ideal.Quotient.mk p
  let gens : T × Fin s → HoloGerm n ⧸ p := fun q =>
    π (embedHoloGermUp hk_n (lastVarGerm k ^ (q.2 : ℕ))) * q.1.1
  let S_span : Submodule (HoloGerm k) (HoloGerm n ⧸ p) :=
    Submodule.span (HoloGerm k) (Set.range gens)
  have hmul_gen : ∀ (t : T) (d : HoloGerm (k + 1)),
      π (embedHoloGermUp hk_n d) * t.1 ∈ S_span := by
    intro t d
    obtain ⟨c, hc⟩ := weierstrass_quotient_span_range hf_reg d
    have hdiff_mem : d - ∑ j : Fin s, embedHoloGerm k (c j) * lastVarGerm k ^ (j : ℕ) ∈
        Ideal.span {f_last} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, map_sum, sub_self]
    have hdiff_p : embedHoloGermUp hk_n
        (d - ∑ j : Fin s, embedHoloGerm k (c j) * lastVarGerm k ^ (j : ℕ)) ∈ p := by
      rw [Ideal.mem_span_singleton] at hdiff_mem
      rcases hdiff_mem with ⟨q₀, hq₀⟩
      rw [hq₀, map_mul]
      exact p.mul_mem_right _ hf_mem
    have hmk_d : π (embedHoloGermUp hk_n d) =
        ∑ j : Fin s, (c j) • π (embedHoloGermUp hk_n (lastVarGerm k ^ (j : ℕ))) := by
      have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_p
      change π (embedHoloGermUp hk_n _) = 0 at hzero
      rw [map_sub, map_sub, map_sum, map_sum] at hzero
      rw [sub_eq_zero.mp hzero]
      refine Finset.sum_congr rfl fun j _ => ?_
      change π (embedHoloGermUp hk_n (embedHoloGerm k (c j) * lastVarGerm k ^ (j : ℕ))) =
        π (embedHoloGermUp hk_n' (c j)) * π (embedHoloGermUp hk_n (lastVarGerm k ^ (j : ℕ)))
      rw [map_mul, map_mul, ← embedHoloGermUp_succ k, embedHoloGermUp_comp (Nat.le_succ k) hk_n]
    rw [hmk_d, Finset.sum_mul]
    refine Submodule.sum_mem S_span fun j _ => ?_
    rw [smul_mul_assoc]
    exact S_span.smul_mem (c j) (Submodule.subset_span ⟨(t, j), rfl⟩)
  have hmul_span : ∀ (c : HoloGerm (k + 1)) {w : HoloGerm n ⧸ p},
      w ∈ S_span → π (embedHoloGermUp hk_n c) * w ∈ S_span := by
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
      change π (embedHoloGermUp hk_n c) * (π (embedHoloGermUp hk_n' r) * x) ∈ S_span
      rw [mul_left_comm]
      exact S_span.smul_mem r hx
  have hspan_top : S_span = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine span_induction_of_ringHom_top φ hT (fun z => z ∈ S_span)
      (fun t ht => ?_) S_span.zero_mem (fun _ _ h1 h2 => S_span.add_mem h1 h2)
      (fun c w hw => ?_) y
    · have h1 : t = π (embedHoloGermUp hk_n 1) * t := by rw [map_one, map_one, one_mul]
      rw [h1]
      exact hmul_gen ⟨t, ht⟩ 1
    · change π (embedHoloGermUp hk_n c) * w ∈ S_span
      exact hmul_span c hw
  classical
  let gensFinset : Finset (HoloGerm n ⧸ p) := Finset.univ.image gens
  have hgens_eq : (gensFinset : Set (HoloGerm n ⧸ p)) = Set.range gens := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨⟨gensFinset, by rw [hgens_eq]; exact hspan_top⟩⟩

private theorem det_step_down {n q k s : ℕ} (hqk : q ≤ k) (hk_n : k + 1 ≤ n)
    {p : Ideal (HoloGerm n)} {f_last : HoloGerm (k + 1)} (hs_pos : 1 ≤ s)
    (hf_reg : IsRegularInLast f_last s) (hf_mem : embedHoloGermUp hk_n f_last ∈ p)
    (hf_ev : ∀ᶠ u in 𝓝 (0 : Cn (k + 1 - q)),
      f_last.repFn (combineCoords (0 : Cn q) u) = (u ⟨k - q, by omega⟩) ^ s)
    {j : ℕ} (hqj : q ≤ j) (hjk : j < k) {h : HoloGerm (k + 1)} {M_j : ℕ}
    (hh_mem : embedHoloGermUp hk_n h ∈ p)
    (hh_ev : ∀ᶠ u in 𝓝 (0 : Cn (k + 1 - q)),
      h.repFn (combineCoords (0 : Cn q) u) = (u ⟨j - q, by omega⟩) ^ M_j) :
    ∃ d : HoloGerm k, embedHoloGermUp (Nat.le_of_succ_le hk_n) d ∈ p ∧
      ∀ᶠ u' in 𝓝 (0 : Cn (k - q)),
        d.repFn (combineCoords (0 : Cn q) u') = (u' ⟨j - q, by omega⟩) ^ (M_j * s) := by
  have hdiv : ∀ col : Fin s, ∃ (q_col : HoloGerm (k + 1)) (r_col : Polynomial (HoloGerm k)),
      r_col.degree < (s : WithBot ℕ) ∧
      h * lastVarGerm k ^ (col : ℕ) = q_col * f_last + polyToHoloGerm k r_col := by
    intro col
    obtain ⟨⟨q₀, r₀⟩, ⟨hd, he⟩, _⟩ :=
      weierstrass_division (g := h * lastVarGerm k ^ (col : ℕ)) hf_reg
    exact ⟨q₀, r₀, hd, he⟩
  choose q_col r_col hr_deg hr_eq using hdiv
  let A : Matrix (Fin s) (Fin s) (HoloGerm k) := fun row col => (r_col col).coeff (row : ℕ)
  let d : HoloGerm k := A.det
  have hcol_sum : ∀ col : Fin s,
      polyToHoloGerm k (r_col col) =
        ∑ row : Fin s, embedHoloGerm k (A row col) * lastVarGerm k ^ (row : ℕ) := by
    intro col
    have hr_sum : r_col col =
        ∑ row ∈ Finset.range s, Polynomial.C ((r_col col).coeff row) * Polynomial.X ^ row :=
      poly_eq_sum_range_of_degree_lt (hr_deg col)
    conv_lhs => rw [hr_sum]
    change Polynomial.eval₂ (embedHoloGerm k).toRingHom (lastVarGerm k)
        (∑ row ∈ Finset.range s, Polynomial.C ((r_col col).coeff row) * Polynomial.X ^ row) = _
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [Fin.sum_univ_eq_sum_range fun row =>
      embedHoloGerm k ((r_col col).coeff row) * lastVarGerm k ^ row]
    rfl
  let adj0 : Fin s → HoloGerm k := fun col => (A.adjugate) col ⟨0, hs_pos⟩
  have hdet_id : embedHoloGerm k d =
      h * (∑ col : Fin s, embedHoloGerm k (adj0 col) * lastVarGerm k ^ (col : ℕ)) -
        (∑ col : Fin s, embedHoloGerm k (adj0 col) * q_col col) * f_last := by
    have hrow_sum : ∀ col : Fin s,
        embedHoloGerm k (adj0 col) * (h * lastVarGerm k ^ (col : ℕ)) -
          embedHoloGerm k (adj0 col) * (q_col col * f_last) =
          ∑ row : Fin s,
            embedHoloGerm k (A row col * adj0 col) * lastVarGerm k ^ (row : ℕ) := by
      intro col
      rw [hr_eq col, hcol_sum col, mul_add, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [← mul_assoc, ← map_mul, mul_comm (adj0 col) (A row col)]
    have hsum_all :
        (∑ col : Fin s,
          (embedHoloGerm k (adj0 col) * (h * lastVarGerm k ^ (col : ℕ)) -
            embedHoloGerm k (adj0 col) * (q_col col * f_last))) =
          ∑ row : Fin s,
            embedHoloGerm k (∑ col : Fin s, A row col * adj0 col) * lastVarGerm k ^ (row : ℕ) := by
      calc
        _ = ∑ col : Fin s, ∑ row : Fin s,
              embedHoloGerm k (A row col * adj0 col) * lastVarGerm k ^ (row : ℕ) :=
            Finset.sum_congr rfl fun col _ => hrow_sum col
        _ = ∑ row : Fin s, ∑ col : Fin s,
              embedHoloGerm k (A row col * adj0 col) * lastVarGerm k ^ (row : ℕ) :=
            Finset.sum_comm
        _ = ∑ row : Fin s,
              embedHoloGerm k (∑ col : Fin s, A row col * adj0 col) * lastVarGerm k ^ (row : ℕ) := by
            refine Finset.sum_congr rfl fun row _ => ?_
            rw [← Finset.sum_mul, ← map_sum]
    have hlhs :
        (∑ col : Fin s,
          (embedHoloGerm k (adj0 col) * (h * lastVarGerm k ^ (col : ℕ)) -
            embedHoloGerm k (adj0 col) * (q_col col * f_last))) =
          h * (∑ col : Fin s, embedHoloGerm k (adj0 col) * lastVarGerm k ^ (col : ℕ)) -
            (∑ col : Fin s, embedHoloGerm k (adj0 col) * q_col col) * f_last := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun col _ => by ring
      · refine Finset.sum_congr rfl fun col _ => by ring
    have hrhs :
        (∑ row : Fin s,
          embedHoloGerm k (∑ col : Fin s, A row col * adj0 col) * lastVarGerm k ^ (row : ℕ)) =
          embedHoloGerm k d := by
      have hmul_adj : ∀ row : Fin s,
          (∑ col : Fin s, A row col * adj0 col) = if row = ⟨0, hs_pos⟩ then d else 0 := by
        intro row
        have hadj := congrArg (fun M : Matrix (Fin s) (Fin s) (HoloGerm k) => M row ⟨0, hs_pos⟩)
          (Matrix.mul_adjugate A)
        rw [Matrix.mul_apply] at hadj
        simpa [adj0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hadj
      simp_rw [hmul_adj]
      rw [Finset.sum_eq_single ⟨0, hs_pos⟩]
      · simp
      · intro row _ hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [← hrhs, ← hsum_all, hlhs]
  have hd_mem : embedHoloGermUp (Nat.le_of_succ_le hk_n) d ∈ p := by
    have hemb : embedHoloGermUp (Nat.le_of_succ_le hk_n) d =
        embedHoloGermUp hk_n (embedHoloGerm k d) := by
      rw [← embedHoloGermUp_succ k, embedHoloGermUp_comp (Nat.le_succ k) hk_n]
    rw [hemb, hdet_id, map_sub, map_mul, map_mul]
    exact p.sub_mem (p.mul_mem_right _ hh_mem) (p.mul_mem_left _ hf_mem)
  let liftBase : Cn (k - q) × ℂ → Cn (k + 1) :=
    fun p => joinLast (combineCoords (0 : Cn q) p.1) p.2
  have hlift_cont : Continuous liftBase := by
    have heq : liftBase = fun p => joinLastCLM_full k (combineCoordsRightCLM k q p.1, p.2) := by
      ext1 p; rfl
    rw [heq]
    exact (joinLastCLM_full k).continuous.comp
      (((combineCoordsRightCLM k q).continuous.comp continuous_fst).prodMk continuous_snd)
  have hlift_zero : liftBase (0, 0) = 0 := by
    apply Cn.ext
    intro idx
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · simp [liftBase, joinLast]
    · simp [liftBase, joinLast, combineCoords]
  have hlift_tend : Filter.Tendsto liftBase (𝓝 ((0 : Cn (k - q)), (0 : ℂ))) (𝓝 (0 : Cn (k + 1))) := by
    simpa [hlift_zero] using hlift_cont.continuousAt (x := ((0 : Cn (k - q)), (0 : ℂ))) |>.tendsto
  let uLift : Cn (k - q) × ℂ → Cn (k + 1 - q) := fun p => projRest q (liftBase p)
  have huLift_comb : ∀ p : Cn (k - q) × ℂ,
      combineCoords (0 : Cn q) (uLift p) = liftBase p := by
    intro p
    apply Cn.ext
    intro idx
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · have hnot : ¬ k < q := Nat.not_lt.mpr hqk
      change (combineCoords (0 : Cn q) (uLift p)) (Fin.last k) = liftBase p (Fin.last k)
      simp only [combineCoords, Cn.mk_apply, Fin.val_last, hnot, ↓reduceDIte]
      dsimp only [uLift, liftBase]
      rw [projRest_apply, joinLast_last]
      have hlast_eq : (⟨q + (k - q), by omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by simp [Nat.add_sub_cancel' hqk])
      rw [hlast_eq, joinLast_last]
    · simp only [Fin.val_castSucc, combineCoords, Cn.mk_apply]
      dsimp only [uLift, liftBase]
      rw [joinLast_castSucc]
      split_ifs with hi
      · simp [combineCoords, hi]
      · have hge : q ≤ i.val := Nat.le_of_not_lt hi
        rw [projRest_apply]
        have hi_eq : (⟨q + (i.val - q), by omega⟩ : Fin (k + 1)) = i.castSucc :=
          Fin.ext (Nat.add_sub_cancel' hge)
        rw [hi_eq, joinLast_castSucc]
  have huLift_j : ∀ p : Cn (k - q) × ℂ,
      uLift p ⟨j - q, by omega⟩ = p.1 ⟨j - q, by omega⟩ := by
    intro p
    have hlt_k : q + (j - q) < k := by omega
    have hge : ¬ q + (j - q) < q := by omega
    dsimp only [uLift, liftBase]
    rw [projRest_apply,
      show (⟨q + (j - q), by omega⟩ : Fin (k + 1)) =
        (⟨q + (j - q), hlt_k⟩ : Fin k).castSucc from Fin.ext rfl,
      joinLast_castSucc]
    simp [combineCoords, hge]
  have huLift_k : ∀ p : Cn (k - q) × ℂ, uLift p ⟨k - q, by omega⟩ = p.2 := by
    intro p
    dsimp only [uLift, liftBase]
    rw [projRest_apply,
      show (⟨q + (k - q), by omega⟩ : Fin (k + 1)) = Fin.last k from
        Fin.ext (by simp [Nat.add_sub_cancel' hqk]),
      joinLast_last]
  have huLift_cont : Continuous uLift := (projRest q).continuous.comp hlift_cont
  have huLift_zero : uLift (0, 0) = 0 := by simp [uLift, hlift_zero]
  have huLift_tend : Filter.Tendsto uLift (𝓝 ((0 : Cn (k - q)), (0 : ℂ)))
      (𝓝 (0 : Cn (k + 1 - q))) := by
    simpa [huLift_zero] using huLift_cont.continuousAt (x := ((0 : Cn (k - q)), (0 : ℂ))) |>.tendsto
  have hev_col : ∀ col : Fin s, ∀ᶠ z in 𝓝 (0 : Cn (k + 1)),
      z ∈ (q_col col).repDom ∧
      h.repFn z * (z (Fin.last k)) ^ (col : ℕ) =
        (q_col col).repFn z * f_last.repFn z +
          ∑ row : Fin s, (A row col).repFn (splitLeft k 1 z) * (z (Fin.last k)) ^ (row : ℕ) := by
    intro col
    have hdom := (q_col col).isOpen_repDom.mem_nhds (q_col col).zero_mem_repDom
    have hlhs_mul := repFn_mul_ev h (lastVarGerm k ^ (col : ℕ))
    have hlhs_pow := repFn_pow_ev (lastVarGerm k) (col : ℕ)
    have hlv := repFn_lastVarGerm_ev k
    have hrhs_add := repFn_add_ev (q_col col * f_last) (polyToHoloGerm k (r_col col))
    have hrhs_mul := repFn_mul_ev (q_col col) f_last
    have hsum_ev := repFn_sum_ev (Finset.univ : Finset (Fin s))
      (fun row => embedHoloGerm k (A row col) * lastVarGerm k ^ (row : ℕ))
    have hterm_ev : ∀ row : Fin s,
        (embedHoloGerm k (A row col) * lastVarGerm k ^ (row : ℕ)).repFn =ᶠ[𝓝 (0 : Cn (k + 1))]
          fun z => (A row col).repFn (splitLeft k 1 z) * (z (Fin.last k)) ^ (row : ℕ) := by
      intro row
      have hm := repFn_mul_ev (embedHoloGerm k (A row col)) (lastVarGerm k ^ (row : ℕ))
      have he := repFn_embedHoloGerm_ev k (A row col)
      have hp := repFn_pow_ev (lastVarGerm k) (row : ℕ)
      filter_upwards [hm, he, hp, hlv] with z hzm hze hzp hzlv
      rw [hzm, hze, hzp, hzlv]
    filter_upwards [hdom, hlhs_mul, hlhs_pow, hlv, hrhs_add, hrhs_mul, hsum_ev,
      Filter.eventually_all.mpr hterm_ev] with z hzdom hlm hlp hzlv hra hrm hse hte
    refine ⟨hzdom, ?_⟩
    have hid := congrArg (fun g : HoloGerm (k + 1) => g.repFn z) (hr_eq col)
    rw [hlm, hlp, hzlv] at hid
    rw [hra, hrm, hcol_sum col, hse] at hid
    rw [hid]
    congr 1
    exact Finset.sum_congr rfl fun row _ => hte row
  have hev_prod : ∀ᶠ p : Cn (k - q) × ℂ in 𝓝 (0, 0),
      f_last.repFn (liftBase p) = (p.2) ^ s ∧
      h.repFn (liftBase p) = (p.1 ⟨j - q, by omega⟩) ^ M_j ∧
      ∀ col : Fin s,
        liftBase p ∈ (q_col col).repDom ∧
        h.repFn (liftBase p) * (p.2) ^ (col : ℕ) =
          (q_col col).repFn (liftBase p) * f_last.repFn (liftBase p) +
            ∑ row : Fin s,
              (A row col).repFn (combineCoords (0 : Cn q) p.1) * (p.2) ^ (row : ℕ) := by
    have hf_p := huLift_tend.eventually hf_ev
    have hh_p := huLift_tend.eventually hh_ev
    have hcol_p := hlift_tend.eventually (Filter.eventually_all.mpr hev_col)
    filter_upwards [hf_p, hh_p, hcol_p] with p hfp hhp hcp
    rw [huLift_comb p, huLift_k p] at hfp
    rw [huLift_comb p, huLift_j p] at hhp
    refine ⟨hfp, hhp, fun col => ?_⟩
    have hcp' := hcp col
    have hlast_p : liftBase p (Fin.last k) = p.2 := by simp [liftBase, joinLast]
    have hsplit_p : splitLeft k 1 (liftBase p) = combineCoords (0 : Cn q) p.1 := by
      simp [liftBase]
    rw [hlast_p, hsplit_p] at hcp'
    exact hcp'
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.mem_nhds_iff.mp hev_prod
  have hA_eq : ∀ u' ∈ Metric.ball (0 : Cn (k - q)) R, ∀ row col : Fin s,
      (A row col).repFn (combineCoords (0 : Cn q) u') =
        if row = col then (u' ⟨j - q, by omega⟩) ^ M_j else 0 := by
    intro u' hu' row col
    have hp_mem : ∀ w ∈ Metric.ball (0 : ℂ) R, ((u', w) : Cn (k - q) × ℂ) ∈ Metric.ball (0, 0) R :=
      fun w hw => by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hu') (Metric.mem_ball.mp hw)
    let φ : ℂ → ℂ := fun w => (q_col col).repFn (liftBase (u', w))
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R) := by
      have hmap : Differentiable ℂ (fun w : ℂ => liftBase (u', w)) := by
        have heq : (fun w : ℂ => liftBase (u', w)) =
            fun w => joinLastCLM_full k (combineCoords (0 : Cn q) u', w) := rfl
        rw [heq]
        exact (joinLastCLM_full k).differentiable.comp
          ((differentiable_const _).prodMk differentiable_id)
      exact (q_col col).differentiableOn_repFn.comp hmap.differentiableOn fun w hw =>
        ((hR_ball (hp_mem w hw)).2.2 col).1
    have hφ_cont : ContDiffAt ℂ (row : ℕ) φ 0 :=
      (hφ_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hR_pos)
    have heq_w : (fun w : ℂ => (u' ⟨j - q, by omega⟩) ^ M_j * w ^ (col : ℕ)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ => w ^ s * φ w +
          ∑ r₀ : Fin s, (A r₀ col).repFn (combineCoords (0 : Cn q) u') * w ^ (r₀ : ℕ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR_pos) fun w hw => ?_
      have hall := hR_ball (hp_mem w hw)
      have hcol := (hall.2.2 col).2
      dsimp only at hcol
      rw [hall.1, hall.2.1] at hcol
      dsimp only [φ]
      rw [hcol]
      ring
    have hderiv := heq_w.iteratedDeriv_eq (row : ℕ)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at hderiv
    have hrhs_deriv :
        iteratedDeriv (row : ℕ) (fun w : ℂ => w ^ s * φ w +
            ∑ r₀ : Fin s, (A r₀ col).repFn (combineCoords (0 : Cn q) u') * w ^ (r₀ : ℕ)) 0 =
          (A row col).repFn (combineCoords (0 : Cn q) u') * ((row : ℕ).factorial : ℂ) := by
      have hmul_cont : ContDiffAt ℂ (row : ℕ) (fun w : ℂ => w ^ s * φ w) 0 :=
        (by fun_prop : ContDiffAt ℂ (row : ℕ) (fun w : ℂ => w ^ s) 0).mul hφ_cont
      have hsum_cont : ContDiffAt ℂ (row : ℕ)
          (fun w : ℂ => ∑ r₀ : Fin s,
            (A r₀ col).repFn (combineCoords (0 : Cn q) u') * w ^ (r₀ : ℕ)) 0 := by
        fun_prop
      rw [iteratedDeriv_fun_add hmul_cont hsum_cont]
      have hzero_mul : iteratedDeriv (row : ℕ) (fun w : ℂ => w ^ s * φ w) 0 = 0 := by
        rw [iteratedDeriv_fun_mul (by fun_prop) hφ_cont]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ (row : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt_s : i < s := lt_of_le_of_lt hi_le row.isLt
        rw [iteratedDeriv_fun_pow_zero]
        simp [Nat.ne_of_lt hlt_s]
      have hsum_d :
          iteratedDeriv (row : ℕ) (fun w : ℂ =>
            ∑ r₀ : Fin s, (A r₀ col).repFn (combineCoords (0 : Cn q) u') * w ^ (r₀ : ℕ)) 0 =
            (A row col).repFn (combineCoords (0 : Cn q) u') * ((row : ℕ).factorial : ℂ) := by
        rw [iteratedDeriv_fun_sum (fun r₀ _ => by fun_prop)]
        simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        rw [Finset.sum_eq_single row]
        · simp
        · intro r₀ _ hne
          have hne' : (row : ℕ) ≠ (r₀ : ℕ) := fun heq => hne (Fin.ext heq.symm)
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hzero_mul, zero_add, hsum_d]
    rw [hrhs_deriv] at hderiv
    have hfac : ((row : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hrc : row = col
    · subst hrc
      simp only [↓reduceIte] at hderiv ⊢
      exact mul_right_cancel₀ hfac hderiv.symm
    · have hne' : (row : ℕ) ≠ (col : ℕ) := fun heq => hrc (Fin.ext heq)
      simp only [hne', ↓reduceIte, Nat.cast_zero, mul_zero] at hderiv
      simp only [hrc, ↓reduceIte]
      exact mul_right_cancel₀ hfac (hderiv.symm.trans (zero_mul _).symm)
  have htend_comb : Filter.Tendsto (fun u' : Cn (k - q) => combineCoords (0 : Cn q) u')
      (𝓝 (0 : Cn (k - q))) (𝓝 (0 : Cn k)) := by
    have heq : (fun u' : Cn (k - q) => combineCoords (0 : Cn q) u') =
        fun u' => combineCoordsRightCLM k q u' := by
      ext1 u'; rfl
    rw [heq]
    simpa using (combineCoordsRightCLM k q).continuous.continuousAt (x := (0 : Cn (k - q))) |>.tendsto
  refine ⟨d, hd_mem, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Cn (k - q)) hR_pos,
    htend_comb.eventually (repFn_matrix_det_ev A)] with u' hu' hdet_ev
  rw [hdet_ev]
  have hmat : (Matrix.of fun row col => (A row col).repFn (combineCoords (0 : Cn q) u')) =
      Matrix.diagonal (fun _ : Fin s => (u' ⟨j - q, by omega⟩) ^ M_j) := by
    ext row col
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    exact hA_eq u' hu' row col
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private theorem finite_down_aux {n q : ℕ} (hq : q ≤ n) {p : Ideal (HoloGerm n)} :
    ∀ (d : ℕ) (hd : q + d ≤ n),
      (∀ (j : ℕ) (_ : q ≤ j) (_ : j < q + d),
        ∃ (f : HoloGerm (q + d)) (N : ℕ), 1 ≤ N ∧ embedHoloGermUp hd f ∈ p ∧
          ∀ᶠ u in 𝓝 (0 : Cn (q + d - q)),
            f.repFn (combineCoords (0 : Cn q) u) = (u ⟨j - q, by omega⟩) ^ N) →
      @Module.Finite (HoloGerm (q + d)) (HoloGerm n ⧸ p) _ _
        (((Ideal.Quotient.mk p).comp (embedHoloGermUp hd).toRingHom).toAlgebra.toModule) →
      @Module.Finite (HoloGerm q) (HoloGerm n ⧸ p) _ _
        (((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra.toModule)
  | 0, hd, _, hfin => hfin
  | d + 1, hd, hf, hfin => by
    let k := q + d
    have hqk : q ≤ k := Nat.le_add_right q d
    have hk_n : k + 1 ≤ n := hd
    have hk_n' : k ≤ n := Nat.le_of_succ_le hk_n
    obtain ⟨f_last, s, hs_pos, hf_mem, hf_ev⟩ := hf k hqk (Nat.lt_succ_self k)
    have hf_join : (fun w : ℂ => f_last.repFn (joinLast (0 : Cn k) w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w => w ^ s := by
      let u_w : ℂ →L[ℂ] Cn (k + 1 - q) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w => w • Cn.e ⟨k - q, by omega⟩
            map_add' := fun a b => add_smul a b _
            map_smul' := fun c a => smul_assoc c a _ }
      have hu_tend : Filter.Tendsto u_w (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (k + 1 - q))) := by
        simpa using u_w.continuous.continuousAt (x := (0 : ℂ)) |>.tendsto
      have hcomb_eq : ∀ w : ℂ, combineCoords (0 : Cn q) (u_w w) = joinLast (0 : Cn k) w := by
        intro w
        apply Cn.ext
        intro idx
        refine Fin.lastCases ?_ (fun i => ?_) idx
        · have hnot : ¬ k < q := Nat.not_lt.mpr hqk
          simp only [combineCoords, Fin.val_last, hnot, ↓reduceDIte, Cn.mk_apply,
            joinLast, Fin.snoc_last]
          simp [u_w, Cn.e]
        · simp only [Fin.val_castSucc, combineCoords, Cn.mk_apply, joinLast, Fin.snoc_castSucc]
          split_ifs with hi
          · rfl
          · have hne : (⟨i.val - q, by omega⟩ : Fin (k + 1 - q)) ≠ ⟨k - q, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [u_w, Cn.e, hne]
      refine (hu_tend.eventually hf_ev).mono fun w hw => ?_
      rw [hcomb_eq w] at hw
      dsimp only
      rw [hw]
      simp [u_w, Cn.e]
    have hf_reg : IsRegularInLast f_last s := isRegularInLast_of_joinLast_pow_ev hf_join
    have hfin_k := finite_step_down hk_n hf_reg hf_mem hfin
    have hf_k : ∀ (j : ℕ) (_ : q ≤ j) (_ : j < k),
        ∃ (f : HoloGerm k) (N : ℕ), 1 ≤ N ∧ embedHoloGermUp hk_n' f ∈ p ∧
          ∀ᶠ u in 𝓝 (0 : Cn (k - q)),
            f.repFn (combineCoords (0 : Cn q) u) = (u ⟨j - q, by omega⟩) ^ N := by
      intro j hqj hjk
      obtain ⟨h, M_j, hM_pos, hh_mem, hh_ev⟩ := hf j hqj (lt_trans hjk (Nat.lt_succ_self k))
      obtain ⟨d_j, hd_mem, hd_ev⟩ :=
        det_step_down hqk hk_n hs_pos hf_reg hf_mem hf_ev hqj hjk hh_mem hh_ev
      exact ⟨d_j, M_j * s, Nat.mul_pos hM_pos hs_pos, hd_mem, hd_ev⟩
    exact finite_down_aux hq d hk_n' hf_k hfin_k

end FiniteEmbedHelpers

theorem finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton {n q : ℕ} (hq : q ≤ n)
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (hiso : idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)}) :
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra
    Module.Finite (HoloGerm q) (HoloGerm n ⧸ p) := by
  have _ := hp
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  let I_q : Ideal (HoloGerm n) :=
    Ideal.span (Set.range fun i : Fin q => coordGerm n ⟨i.val, lt_of_lt_of_le i.isLt hq⟩)
  have hI_q_zero : idealZeroGerm I_q = SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) := by
    dsimp only [I_q]
    rw [idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff]
    have hev : ∀ i : Fin q,
        (coordGerm n ⟨i.val, lt_of_lt_of_le i.isLt hq⟩).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => z ⟨i.val, lt_of_lt_of_le i.isLt hq⟩ := fun i =>
      Filter.Germ.coe_eq.mp (coordGerm n ⟨i.val, lt_of_lt_of_le i.isLt hq⟩).coe_repFn
    refine (Filter.eventually_all.mpr hev).mono fun z hz => propext ?_
    dsimp only
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_coordKernelLq_iff]
    constructor
    · intro h k hk
      have := hz ⟨k.val, hk⟩
      have h0 := h ⟨k.val, hk⟩
      rw [this] at h0
      exact h0
    · intro h i
      rw [hz i]
      exact h ⟨i.val, lt_of_lt_of_le i.isLt hq⟩ i.isLt
  have hvan_zero : vanishingIdeal (SetGerm.ofSet {(0 : Cn n)}) = maxIdeal n := by
    ext f
    rw [mem_vanishingIdeal_iff, ← f.memBase_zeroGerm_iff]
    constructor
    · intro hf
      exact SetGerm.le_memBase hf (by simp)
    · intro hm
      rw [f.memBase_zeroGerm_iff, mem_maxIdeal_iff, f.eval0_eq_repFn_zero] at hm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      refine Filter.Eventually.of_forall ?_
      rintro z rfl
      exact hm
  have hrad : (p ⊔ I_q).radical = maxIdeal n := by
    rw [← ruckert_nullstellensatz (p ⊔ I_q),
      idealZeroGerm_sup (Ideal.fg_of_isNoetherianRing p) (Ideal.fg_of_isNoetherianRing I_q),
      hI_q_zero, hiso, hvan_zero]
  have hsup_le : p ⊔ I_q ≤ maxIdeal n := by
    refine sup_le ?_ ?_
    · calc
        p ≤ vanishingIdeal (idealZeroGerm p) := ideal_le_vanishingIdeal_idealZeroGerm p
        _ ≤ vanishingIdeal (SetGerm.ofSet {(0 : Cn n)}) :=
          vanishingIdeal_anti (hiso ▸ inf_le_left)
        _ = maxIdeal n := hvan_zero
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact coordGerm_mem_maxIdeal n _
  have hf_n : ∀ (j : ℕ) (_ : q ≤ j) (_ : j < q + (n - q)),
      ∃ (f : HoloGerm (q + (n - q))) (N : ℕ), 1 ≤ N ∧
        embedHoloGermUp (by omega : q + (n - q) ≤ n) f ∈ p ∧
        ∀ᶠ u in 𝓝 (0 : Cn (q + (n - q) - q)),
          f.repFn (combineCoords (0 : Cn q) u) = (u ⟨j - q, by omega⟩) ^ N := by
    intro j hqj hjn
    have hjn' : j < n := by omega
    have hmem_rad : coordGerm n ⟨j, hjn'⟩ ∈ (p ⊔ I_q).radical := by
      rw [hrad]
      exact coordGerm_mem_maxIdeal n ⟨j, hjn'⟩
    obtain ⟨N, hN⟩ := hmem_rad
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      rw [pow_zero] at hN
      have h1_max : (1 : HoloGerm n) ∈ maxIdeal n := hsup_le hN
      rw [mem_maxIdeal_iff] at h1_max
      exact one_ne_zero h1_max
    rw [Submodule.mem_sup] at hN
    obtain ⟨f₀, hf₀_p, h₀, hh₀_Iq, hsum⟩ := hN
    have hd_eq : q + (n - q) = n := Nat.add_sub_cancel' hq
    let A_eq : Cn (q + (n - q)) →L[ℂ] Cn n := castCnCLM hd_eq
    let f : HoloGerm (q + (n - q)) :=
      HoloGerm.ofHoloOn (fun z => f₀.repFn (A_eq z))
        (f₀.isOpen_repDom.preimage A_eq.continuous)
        (by simpa [map_zero] using f₀.zero_mem_repDom)
        (f₀.differentiableOn_repFn.comp A_eq.differentiable.differentiableOn fun _ hz => hz)
    have hf_emb : embedHoloGermUp (by omega : q + (n - q) ≤ n) f = f₀ := by
      ext1
      rw [← f₀.coe_repFn]
      have hev1 : (embedHoloGermUp (by omega : q + (n - q) ≤ n) f).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => f.repFn (projFirst (q + (n - q)) z) :=
        repFn_embedUp_ev (by omega) f
      have hev2 : f.repFn =ᶠ[𝓝 (0 : Cn (q + (n - q)))] fun z => f₀.repFn (A_eq z) :=
        Filter.Germ.coe_eq.mp f.coe_repFn
      have ht : Filter.Tendsto (projFirst (q + (n - q)) (n := n))
          (𝓝 (0 : Cn n)) (𝓝 (0 : Cn (q + (n - q)))) := by
        simpa using (projFirst (q + (n - q)) (n := n)).continuous.continuousAt
          (x := (0 : Cn n)) |>.tendsto
      rw [← (embedHoloGermUp (by omega : q + (n - q) ≤ n) f).coe_repFn, Filter.Germ.coe_eq]
      filter_upwards [hev1, ht.eventually hev2] with z h1 h2
      have hAe : A_eq (projFirst (q + (n - q)) z) = z := by
        apply Cn.ext; intro k
        dsimp only [A_eq]
        rw [castCnCLM_apply]
        simp [projFirst]
      rw [h1, h2, hAe]
    refine ⟨f, N, hN_pos, hf_emb.symm ▸ hf₀_p, ?_⟩
    have hh₀_van : SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) ≤ h₀.zeroGerm := by
      rw [← hI_q_zero, ← mem_vanishingIdeal_iff]
      exact ideal_le_vanishingIdeal_idealZeroGerm I_q hh₀_Iq
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hh₀_van
    let comb₀ : Cn (q + (n - q) - q) →L[ℂ] Cn n :=
      A_eq.comp (Standard.AnalyticGeometry.AnalyticCover.combineCoordsRightCLM (q + (n - q)) q)
    have hcomb_tend : Filter.Tendsto comb₀ (𝓝 (0 : Cn (q + (n - q) - q))) (𝓝 (0 : Cn n)) := by
      simpa using comb₀.continuous.continuousAt (x := (0 : Cn (q + (n - q) - q))) |>.tendsto
    have hcomb_Lq : ∀ u, comb₀ u ∈ coordKernelLq n q := by
      intro u
      rw [mem_coordKernelLq_iff]
      intro k hk
      change A_eq (combineCoords (0 : Cn q) u) k = 0
      dsimp only [A_eq]
      rw [castCnCLM_apply]
      simp [combineCoords, hk]
    have htend_u : Filter.Tendsto (fun u : Cn (q + (n - q) - q) => combineCoords (0 : Cn q) u)
        (𝓝 (0 : Cn (q + (n - q) - q))) (𝓝 (0 : Cn (q + (n - q)))) := by
      have heq : (fun u : Cn (q + (n - q) - q) => combineCoords (0 : Cn q) u) =
          fun u => Standard.AnalyticGeometry.AnalyticCover.combineCoordsRightCLM (q + (n - q)) q u := by
        ext1 u; rfl
      rw [heq]
      simpa using (Standard.AnalyticGeometry.AnalyticCover.combineCoordsRightCLM
        (q + (n - q)) q).continuous.continuousAt (x := 0) |>.tendsto
    have hev_f : f.repFn =ᶠ[𝓝 (0 : Cn (q + (n - q)))] fun z => f₀.repFn (A_eq z) :=
      Filter.Germ.coe_eq.mp f.coe_repFn
    have hev_eq : (f₀ + h₀).repFn =ᶠ[𝓝 (0 : Cn n)] ((coordGerm n ⟨j, hjn'⟩) ^ N).repFn := by
      rw [hsum]
    have hev_add := repFn_add_ev f₀ h₀
    have hev_pow := repFn_pow_ev (coordGerm n ⟨j, hjn'⟩) N
    have hev_coord : (coordGerm n ⟨j, hjn'⟩).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z ⟨j, hjn'⟩ :=
      Filter.Germ.coe_eq.mp (coordGerm n ⟨j, hjn'⟩).coe_repFn
    filter_upwards [htend_u.eventually hev_f, hcomb_tend.eventually hh₀_van,
      hcomb_tend.eventually hev_eq, hcomb_tend.eventually hev_add,
      hcomb_tend.eventually hev_pow, hcomb_tend.eventually hev_coord] with
      u hu_f hu_h hu_eq hu_add hu_pow hu_coord
    have hu_h0 : h₀.repFn (comb₀ u) = 0 := hu_h (hcomb_Lq u)
    have hcomb_j : comb₀ u ⟨j, hjn'⟩ = u ⟨j - q, by omega⟩ := by
      have hge : ¬ j < q := by omega
      change A_eq (combineCoords (0 : Cn q) u) ⟨j, hjn'⟩ = _
      dsimp only [A_eq]
      rw [castCnCLM_apply]
      simp [combineCoords, hge]
    have hu_f0 : f₀.repFn (comb₀ u) = (u ⟨j - q, by omega⟩) ^ N := by
      calc
        f₀.repFn (comb₀ u) = f₀.repFn (comb₀ u) + h₀.repFn (comb₀ u) := by rw [hu_h0, add_zero]
        _ = (f₀ + h₀).repFn (comb₀ u) := hu_add.symm
        _ = ((coordGerm n ⟨j, hjn'⟩) ^ N).repFn (comb₀ u) := hu_eq
        _ = ((coordGerm n ⟨j, hjn'⟩).repFn (comb₀ u)) ^ N := hu_pow
        _ = (comb₀ u ⟨j, hjn'⟩) ^ N := by rw [hu_coord]
        _ = (u ⟨j - q, by omega⟩) ^ N := by rw [hcomb_j]
    exact hu_f.trans hu_f0
  have hd_top : q + (n - q) ≤ n := by omega
  have hd_eq : q + (n - q) = n := Nat.add_sub_cancel' hq
  have hfin_top :
      @Module.Finite (HoloGerm (q + (n - q))) (HoloGerm n ⧸ p) _ _
        (((Ideal.Quotient.mk p).comp (embedHoloGermUp hd_top).toRingHom).toAlgebra.toModule) := by
    let _ : Algebra (HoloGerm (q + (n - q))) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hd_top).toRingHom).toAlgebra
    refine ⟨⟨{(1 : HoloGerm n ⧸ p)}, ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    let A_eq : Cn (q + (n - q)) →L[ℂ] Cn n := castCnCLM hd_eq
    let g' : HoloGerm (q + (n - q)) :=
      HoloGerm.ofHoloOn (fun z => g.repFn (A_eq z))
        (g.isOpen_repDom.preimage A_eq.continuous)
        (by simpa [map_zero] using g.zero_mem_repDom)
        (g.differentiableOn_repFn.comp A_eq.differentiable.differentiableOn fun _ hz => hz)
    have hg'_emb : embedHoloGermUp hd_top g' = g := by
      ext1
      rw [← g.coe_repFn]
      have hev1 : (embedHoloGermUp hd_top g').repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => g'.repFn (projFirst (q + (n - q)) z) :=
        repFn_embedUp_ev hd_top g'
      have hev2 : g'.repFn =ᶠ[𝓝 (0 : Cn (q + (n - q)))] fun z => g.repFn (A_eq z) :=
        Filter.Germ.coe_eq.mp g'.coe_repFn
      have ht : Filter.Tendsto (projFirst (q + (n - q)) (n := n))
          (𝓝 (0 : Cn n)) (𝓝 (0 : Cn (q + (n - q)))) := by
        simpa using (projFirst (q + (n - q)) (n := n)).continuous.continuousAt
          (x := (0 : Cn n)) |>.tendsto
      rw [← (embedHoloGermUp hd_top g').coe_repFn, Filter.Germ.coe_eq]
      filter_upwards [hev1, ht.eventually hev2] with z h1 h2
      have hze : A_eq (projFirst (q + (n - q)) z) = z := by
        apply Cn.ext; intro k
        dsimp only [A_eq]
        rw [castCnCLM_apply]
        simp [projFirst]
      rw [h1, h2, hze]
    have heq_smul : Ideal.Quotient.mk p g = g' • (1 : HoloGerm n ⧸ p) := by
      change Ideal.Quotient.mk p g =
        Ideal.Quotient.mk p (embedHoloGermUp hd_top g') * 1
      rw [hg'_emb, mul_one]
    rw [heq_smul]
    exact Submodule.smul_mem _ g' (Submodule.subset_span (by simp))
  exact finite_down_aux hq (n - q) hd_top hf_n hfin_top

end Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz

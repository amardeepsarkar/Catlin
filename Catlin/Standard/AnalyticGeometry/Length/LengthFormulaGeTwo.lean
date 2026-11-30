import Mathlib
import Catlin.Standard.AnalyticGeometry.Length.PidFreeDetLength
import Catlin.Standard.AnalyticGeometry.Length.BranchNormOrder

/-!
# Catlin.Standard.AnalyticGeometry.Length.LengthFormulaGeTwo

Full assembly of the length formula on one-dimensional complete intersections `O_m / J` in
ambient dimension `m ≥ 2` (`Catlin.Cited.lengthFormula_core_ge_two`), combining the associativity
formula (`PidFreeDetLength.idealMult_eq_sum_prime_lengths`) with single-branch normalization order
(`BranchNormOrder.branch_colength_eq_ord_comp_beta`).

Target module for `pf-p10-length-geTwo` and `rm-lengthFormula_core_ge_two`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators Polynomial nonZeroDivisors
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Length.PidFreeDetLength
open Catlin.Standard.AnalyticGeometry.Length.BranchNormOrder

namespace Catlin.Standard.AnalyticGeometry.Length.LengthFormulaGeTwo

/-- Length formula on one-dimensional complete intersections in ambient dimension `m ≥ 2`
(`pf-p10-length-geTwo` & `rm-lengthFormula_core_ge_two` target, matching
`Catlin.Cited.lengthFormula_core_ge_two`). -/
theorem lengthFormula_core_ge_two_std {m : ℕ} (hm : 2 ≤ m) {J : Ideal (HoloGerm m)}
    (hgen : ∃ g : Fin (m - 1) → HoloGerm m, J = Ideal.span (Set.range g))
    (hdim : (idealZeroGerm J).IsVarietyGerm 1)
    {P : ℕ} (C : Fin P → SetGerm0 m) (β : Fin P → ℂ → Cn m)
    (hC_inj : Function.Injective C)
    (hC_range : Set.range C = (idealZeroGerm J).irredComponents)
    (hβ : ∀ j : Fin P, IsCurveGermParam (C j) (β j)) :
    ∃ ℓ : Fin P → ℕ,
      (∀ j : Fin P, 1 ≤ ℓ j) ∧
      ∀ f : HoloGerm m,
        idealZeroGerm J ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)} →
        idealMult (J ⊔ Ideal.span {f}) =
          ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (f.repFn ∘ β j)) := by
  have : IsNoetherianRing (HoloGerm m) :=
    Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm m
  have : IsNoetherianRing (HoloGerm m ⧸ J) := Ideal.Quotient.isNoetherianRing J
  let hfin := minimalPrimes.finite_of_isNoetherianRing (HoloGerm m ⧸ J)
  let e : Fin P ≃ minimalPrimes (HoloGerm m ⧸ J) := branchPrimeEquiv J C hC_inj hC_range
  let ℓ : Fin P → ℕ := fun j =>
    haveI : (e j).1.IsPrime := (e j).2.isPrime
    (primeLocalLength (e j).1).toNat
  have hℓ_pos : ∀ j : Fin P,
      haveI : (e j).1.IsPrime := (e j).2.isPrime
      primeLocalLength (e j).1 ≠ ⊤ ∧ 1 ≤ ℓ j := fun j => by
    have : (e j).1.IsPrime := (e j).2.isPrime
    exact branch_length_prime_local_pos J (e j).1 (e j).2
  refine ⟨ℓ, fun j => (hℓ_pos j).2, fun f hiso => ?_⟩
  obtain ⟨_, hsum⟩ := idealMult_eq_sum_prime_lengths hm hgen hdim hiso
  rw [hsum]
  let eAttach : Fin P ≃ {Q : Ideal (HoloGerm m ⧸ J) // Q ∈ hfin.toFinset} :=
    e.trans (Equiv.subtypeEquivRight fun Q => hfin.mem_toFinset.symm)
  symm
  refine Finset.sum_equiv eAttach (by intro j; simp) (fun j _ => ?_)
  have : (e j).1.IsPrime := (e j).2.isPrime
  have hlen_eq : (ℓ j : ℕ∞) = primeLocalLength (e j).1 :=
    ENat.natCast_toNat (hℓ_pos j).1
  let p : Ideal (HoloGerm m) := (e j).1.comap (Ideal.Quotient.mk J)
  have hp_prime : p.IsPrime := (e j).2.isPrime.comap _
  have hp_min : p ∈ J.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨(e j).1, (e j).2, rfl⟩
  have hdim_p_bot : (idealZeroGerm p).dimWithBot = (1 : WithBot ℕ) :=
    ((Catlin.Standard.AnalyticGeometry.Length.CompleteInterCM.minimalPrimes_dim_one_and_pure_of_complete_inter
      hm hgen hdim).2.2.1 p hp_min).2.2
  have hp_dim : (idealZeroGerm p).IsVarietyGerm 1 :=
    ⟨Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz.isAnalyticGerm_idealZeroGerm_all p,
      hdim_p_bot⟩
  have hp_zero : idealZeroGerm p = C j :=
    congrArg Subtype.val ((minimalPrimesQuotEquivIrredComponents J).apply_symm_apply
      (((Equiv.ofInjective C hC_inj).trans (Set.equivOfEq hC_range)) j))
  have hβj : IsCurveGermParam (idealZeroGerm p) (β j) := hp_zero.symm ▸ hβ j
  have hJp : J ≤ p := fun x hx => by
    change Ideal.Quotient.mk J x ∈ (e j).1
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (e j).1.zero_mem
  have hp_hiso : idealZeroGerm p ⊓ f.zeroGerm = SetGerm.ofSet {(0 : Cn m)} :=
    le_antisymm
      ((inf_le_inf_right f.zeroGerm
        (Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz.idealZeroGerm_anti hJp)).trans
        hiso.le)
      (le_inf (mem_base_ofSet_singleton_le hp_dim.1 hp_dim.ne_bot) (hiso.symm.trans_le inf_le_right))
  have hord : idealMult (p ⊔ Ideal.span {f}) = ord (f.repFn ∘ β j) :=
    branch_colength_eq_ord_comp_beta hp_prime hp_dim hβj hp_hiso
  rw [hlen_eq, ← hord]
  rfl

end Catlin.Standard.AnalyticGeometry.Length.LengthFormulaGeTwo

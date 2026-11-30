import Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv
import Catlin.Standard.AnalyticGeometry.AnalyticGerms

/-!
# Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian

Noetherianity of `HoloGerm n` (`O_n`) by induction on dimension via Weierstrass Preparation and
Division, discharging `Catlin.Cited.analyticGerms_core_noetherian`.

Supporting infrastructure for `pf-p10-holoGermNoetherian` and `rm-analyticGerms_core_noetherian`.

## Main declarations

* `isNoetherianRing_holoGerm_succ`: inductive step `IsNoetherianRing (HoloGerm m) → IsNoetherianRing (HoloGerm (m + 1))`.
* `isNoetherianRing_holoGerm`: `IsNoetherianRing (HoloGerm n)` for all `n : ℕ`.
* `isNoetherianRing_holoGerm_succ_succ`: `IsNoetherianRing (HoloGerm (n + 2))` for all `n : ℕ`
  (target of `pf-p10-holoGermNoetherian`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6

namespace Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian

private theorem ideal_fg_of_isRegularInLast {m s : ℕ}
    (hm : IsNoetherianRing (HoloGerm m))
    {J : Ideal (HoloGerm (m + 1))} {f : HoloGerm (m + 1)}
    (hfJ : f ∈ J) (hf_reg : WeierstrassPrep.IsRegularInLast f s) :
    J.FG := by
  let Q := HoloGerm (m + 1) ⧸ Ideal.span {f}
  let π : HoloGerm (m + 1) →+* Q := Ideal.Quotient.mk (Ideal.span {f})
  let : Algebra (HoloGerm m) Q := (π.comp (WeierstrassPrep.embedHoloGerm m).toRingHom).toAlgebra
  let gen : Fin s → Q := fun j => π (WeierstrassPrep.lastVarGerm m ^ (j : ℕ))
  have hspan : Submodule.span (HoloGerm m) (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := WeierstrassDiv.weierstrass_quotient_span_range hf_reg g
    change π g ∈ Submodule.span (HoloGerm m) (Set.range gen)
    have hc' : π g = ∑ j : Fin s, c j • gen j := by
      refine hc.trans (Finset.sum_congr rfl fun j _ => ?_)
      change π (WeierstrassPrep.embedHoloGerm m (c j) * WeierstrassPrep.lastVarGerm m ^ (j : ℕ)) =
        c j • gen j
      rw [map_mul, Algebra.smul_def]
      rfl
    rw [hc']
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_range_self j))
  have htop_fg : (⊤ : Submodule (HoloGerm m) Q).FG :=
    hspan ▸ Submodule.fg_span (Set.finite_range gen)
  have : Module.Finite (HoloGerm m) Q := Module.Finite.of_fg_top htop_fg
  have : IsNoetherianRing Q := IsNoetherianRing.of_finite (HoloGerm m) Q
  have hJ_map : (J.map π).FG := Ideal.fg_of_isNoetherianRing (J.map π)
  have hker : RingHom.ker π = Ideal.span {f} := Ideal.mk_ker
  have hker_fg : (J ⊓ RingHom.ker π).FG := by
    rw [hker, inf_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfJ))]
    exact Submodule.fg_span (Set.finite_singleton f)
  exact Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective hJ_map hker_fg Ideal.Quotient.mk_surjective

theorem isNoetherianRing_holoGerm_succ {m : ℕ} (hm : IsNoetherianRing (HoloGerm m)) :
    IsNoetherianRing (HoloGerm (m + 1)) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · subst hI
    exact Submodule.fg_bot
  · have hex : ∃ f₀ ∈ I, f₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
    obtain ⟨f₀, hf₀I, hf₀_ne⟩ := hex
    obtain ⟨A, s, hs⟩ := WeierstrassPrep.exists_linear_equiv_regularInLast hf₀_ne
    let e : HoloGerm (m + 1) ≃+* HoloGerm (m + 1) :=
      (WeierstrassPrep.comapCLEHoloGerm A).toRingEquiv
    have hJ_fg : (I.map e.toRingHom).FG :=
      ideal_fg_of_isRegularInLast hm (Ideal.mem_map_of_mem e.toRingHom hf₀I) hs
    have hI_eq : (I.map e.toRingHom).map e.symm.toRingHom = I := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => e.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    rw [← hI_eq]
    exact hJ_fg.map e.symm.toRingHom

theorem isNoetherianRing_holoGerm (n : ℕ) : IsNoetherianRing (HoloGerm n) := by
  match n with
  | 0 => exact AnalyticGerms.isNoetherianRing_holoGerm_zero
  | 1 => exact AnalyticGerms.isNoetherianRing_holoGerm_one
  | m + 2 => exact isNoetherianRing_holoGerm_succ (isNoetherianRing_holoGerm (m + 1))

/-- `HoloGerm (n + 2)` (`O_{n+2}`) is a Noetherian ring for every `n : ℕ`. -/
theorem isNoetherianRing_holoGerm_succ_succ (n : ℕ) :
    IsNoetherianRing (HoloGerm (n + 2)) :=
  isNoetherianRing_holoGerm (n + 2)

end Catlin.Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian

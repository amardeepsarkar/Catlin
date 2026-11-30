import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
import Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination

/-!
# Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq

Krull height-dimension identity for finitely generated `ℂ`-domains, generic fibre dimension
theorem for dominant morphisms of affine `ℂ`-varieties (Harris Cor. 11.13), and proof of
`found:projective-generic` part (d): linear projection from an external point `p₀ ∉ Y` does not
increase projective dimension.

Supporting infrastructure for `pf-p10-proj-fibreDim`, `IncidenceVariety`, and
`rm-projectiveGeneric_core_d`.

## Main declarations

* `height_add_dim_quotient_eq_dim_mvPoly`, `height_add_dim_quotient_eq_dim`.
* `fibreDim_ge_of_dominant`, `fibreDim_le_generic_of_dominant`.
* `projectiveGeneric_core_d_std` (target of `pf-p10-proj-fibreDim` / `rm-projectiveGeneric_core_d`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
open Catlin.Standard.AnalyticGeometry.Projective.ProjectiveElimination

namespace Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq

/-! ### Private Helpers: Krull dimension, polynomial degrees, and linear Noether lift -/

private lemma ringKrullDim_mvPoly_fin (d : ℕ) :
    ringKrullDim (MvPolynomial (Fin d) ℂ) = (d : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add]

private lemma poly_coeff_mul_natDegree_le {R : Type*} [CommSemiring R]
    {p q : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hx' : x.1 + x.2 = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hgt : m < x.1 ∨ n < x.2 := by
      by_contra hle
      rw [not_or, not_lt, not_lt] at hle
      exact hne (Prod.ext (by omega) (by omega))
    rcases hgt with hm | hn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hm), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn), mul_zero]
  · simp

private lemma poly_pow_natDegree_le_one {R : Type*} [CommSemiring R]
    {p : R[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (p ^ n).natDegree ≤ n ∧ (p ^ n).coeff n = (p.coeff 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact poly_coeff_mul_natDegree_le ih.1 hp |>.imp id (fun h => by rw [h, ih.2])

private lemma poly_prod_natDegree_le {R ι : Type*} [CommSemiring R]
    (t : Finset ι) (p : ι → R[X]) (d : ι → ℕ)
    (hp : ∀ i ∈ t, (p i).natDegree ≤ d i) :
    (∏ i ∈ t, p i).natDegree ≤ ∑ i ∈ t, d i ∧
      (∏ i ∈ t, p i).coeff (∑ i ∈ t, d i) = ∏ i ∈ t, (p i).coeff (d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_le : (p a).natDegree ≤ d a := hp a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    exact poly_coeff_mul_natDegree_le ha_le hs.1 |>.imp id (fun h => by rw [h, hs.2])

private lemma exists_prime_mem_of_ne_bot_mvPoly {d : ℕ}
    (r : Ideal (MvPolynomial (Fin d) ℂ)) [r.IsPrime] (hr : r ≠ ⊥) :
    ∃ g : MvPolynomial (Fin d) ℂ, Prime g ∧ g ∈ r := by
  obtain ⟨f, hfr, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  obtain ⟨s, hs_prime, hsf⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf0
  have hprod_mem : s.prod ∈ r := by
    obtain ⟨u, hu⟩ := hsf
    have h1 : s.prod = f * (↑u⁻¹ : MvPolynomial (Fin d) ℂ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1]
    exact r.mul_mem_right _ hfr
  obtain ⟨g, hgs, hgr⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance s).mp hprod_mem
  exact ⟨g, hs_prime g hgs, hgr⟩

private lemma linear_noether_mvPoly_singleton_prime {d : ℕ}
    (g : MvPolynomial (Fin (d + 1)) ℂ) (hg : Prime g) :
    ∃ ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ ⧸ Ideal.span {g},
      Function.Injective ψ ∧ ψ.toRingHom.IsIntegral := by
  let k := g.totalDegree
  have hg0 : g ≠ 0 := hg.ne_zero
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    have hsupp0 : ∀ s ∈ g.support, s = 0 := fun s hs => by
      have hdeg : s.degree = 0 := by
        have hle := Finset.le_sup (f := Finsupp.degree) hs
        change s.degree ≤ k at hle
        omega
      ext j
      by_cases hj0 : s j = 0
      · exact hj0
      · have hle : s j ≤ s.degree :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj0)
        exact absurd (Nat.eq_zero_of_le_zero (hle.trans hdeg.le)) hj0
    have hg_eq : g = MvPolynomial.C (g.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp
      · have hnot : s ∉ g.support := fun hmem => hs (hsupp0 s hmem)
        rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C]
        simp [Ne.symm hs]
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hg_eq, hc, map_zero])
    exact hg.not_isUnit (by rw [hg_eq]; exact (IsUnit.mk0 (g.coeff 0) hc0).map MvPolynomial.C)
  have hGsupp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  obtain ⟨c₀, hc₀_mem, hc₀_deg⟩ := Finset.exists_mem_eq_sup g.support hGsupp Finsupp.degree
  let Gtop := MvPolynomial.homogeneousComponent k g
  have hGtop0 : Gtop ≠ 0 := by
    intro h0
    have hcoeff : Gtop.coeff c₀ = 0 := by rw [h0]; simp
    have hc_deg : c₀.degree = k := hc₀_deg.symm
    simp [Gtop, MvPolynomial.coeff_homogeneousComponent, hc_deg] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hc₀_mem) hcoeff
  obtain ⟨v, hv⟩ := Catlin.Standard.Holomorphic.mvPolynomial_exists_eval_ne_zero_cn hGtop0
  have hv0 : ∃ j₀ : Fin (d + 1), v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hhom : Gtop.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k g
    have hsm := isHomogeneous_eval_smul hhom 0 (0 : Cn (d + 1))
    rw [smul_zero, zero_pow (Nat.pos_iff_ne_zero.mp hk_pos), zero_mul] at hsm
    apply hv
    have heq0 : (fun j => v j) = (fun j => ((0 : Cn (d + 1)) j)) :=
      funext fun j => by simpa using hall j
    rw [heq0]
    exact hsm
  obtain ⟨j₀, hvj₀⟩ := hv0
  let w : Fin (d + 1) → ℂ := fun j => v j / v j₀
  have hwj₀ : w j₀ = 1 := div_self hvj₀
  have hcLead0 : MvPolynomial.eval w Gtop ≠ 0 := by
    have hsm := isHomogeneous_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k g)
      ((v j₀)⁻¹) v
    have hsm' : MvPolynomial.eval w Gtop =
        (v j₀)⁻¹ ^ k * MvPolynomial.eval (fun j => v j) Gtop := by
      simpa [w, div_eq_inv_mul] using hsm
    rw [hsm']
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hvj₀)) hv
  let a : Fin (d + 1) → MvPolynomial (Fin d) ℂ := j₀.insertNth 0 MvPolynomial.X
  let g_var : Fin (d + 1) → (MvPolynomial (Fin d) ℂ)[X] := fun j =>
    Polynomial.C (a j) + Polynomial.C (MvPolynomial.C (w j)) * Polynomial.X
  let Φ : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin d) ℂ)[X] :=
    MvPolynomial.aeval g_var
  let Ψ_base : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
    MvPolynomial.aeval fun r =>
      MvPolynomial.X (j₀.succAbove r) - MvPolynomial.C (w (j₀.succAbove r)) * MvPolynomial.X j₀
  let Ψ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
    Polynomial.eval₂AlgHom Ψ_base (MvPolynomial.X j₀) fun _ => Commute.all _ _
  have hΨΦ : Ψ.comp Φ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Φ, MvPolynomial.aeval_X,
      g_var, map_add, map_mul, Ψ, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rcases eq_or_ne j j₀ with rfl | hne
    · simp [a, Fin.insertNth_apply_same, hwj₀]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [a, Fin.insertNth_apply_succAbove, Ψ_base]
  have hΦ_base : Φ.comp Ψ_base = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.coe_comp, Function.comp_apply, Ψ_base, MvPolynomial.aeval_X, map_sub,
      map_mul, Φ, Polynomial.CAlgHom_apply]
    have hC_w : (MvPolynomial.aeval g_var) (MvPolynomial.C (w (j₀.succAbove r))) =
        Polynomial.C (MvPolynomial.C (w (j₀.succAbove r))) := by
      change MvPolynomial.aeval g_var (algebraMap ℂ _ (w (j₀.succAbove r))) = _
      rw [AlgHom.commutes]
      rfl
    rw [hC_w]
    dsimp only [g_var, a]
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hwj₀,
      map_one, map_zero]
    ring
  have hΦΨ : Φ.comp Ψ = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext fun r => by
        simpa [AlgHom.coe_comp, Function.comp_apply, Ψ, Polynomial.CAlgHom_apply] using
          AlgHom.congr_fun hΦ_base r
    · simp [Ψ, Φ, g_var, a, Fin.insertNth_apply_same, hwj₀]
  let E : MvPolynomial (Fin (d + 1)) ℂ ≃ₐ[ℂ] (MvPolynomial (Fin d) ℂ)[X] :=
    AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ
  let H : (MvPolynomial (Fin d) ℂ)[X] := E g
  have hg_deg : ∀ j, (g_var j).natDegree ≤ 1 := fun j =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hg_c1 : ∀ j, (g_var j).coeff 1 = MvPolynomial.C (w j) := fun j => by
    simp [g_var]
  have hmon_deg : ∀ (s : Fin (d + 1) →₀ ℕ) (c : ℂ),
      (Φ (MvPolynomial.monomial s c)).natDegree ≤ s.degree ∧
        (Φ (MvPolynomial.monomial s c)).coeff s.degree =
          MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.monomial s c)) := by
    intro s c
    have hΦm : Φ (MvPolynomial.monomial s c) =
        Polynomial.C (MvPolynomial.C c) * ∏ j ∈ s.support, (g_var j) ^ s j := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd, Finsupp.prod]
      have halgC : algebraMap ℂ (MvPolynomial (Fin d) ℂ)[X] c = Polynomial.C (MvPolynomial.C c) :=
        rfl
      rw [halgC]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, MvPolynomial.aeval_X]
    rw [hΦm]
    have hprod := poly_prod_natDegree_le s.support (fun j => (g_var j) ^ s j) (fun j => s j)
      fun j _ => (poly_pow_natDegree_le_one (hg_deg j) (s j)).1
    have hsum : ∑ j ∈ s.support, s j = s.degree := rfl
    rw [hsum] at hprod
    have hmul := poly_coeff_mul_natDegree_le (p := Polynomial.C (MvPolynomial.C c)) (m := 0)
      (by simp) hprod.1
    rw [zero_add] at hmul
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, Polynomial.coeff_C_zero, hprod.2]
    have hpowc : ∏ j ∈ s.support, ((g_var j) ^ s j).coeff (s j) =
        ∏ j ∈ s.support, MvPolynomial.C (w j ^ s j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(poly_pow_natDegree_le_one (hg_deg j) (s j)).2, hg_c1 j, ← map_pow]
    rw [hpowc, ← map_prod, ← map_mul, MvPolynomial.eval_monomial]
    rfl
  have hH_sum : H = ∑ s ∈ g.support, Φ (MvPolynomial.monomial s (g.coeff s)) := by
    conv_lhs => dsimp [H]; rw [show E g = Φ g from rfl, MvPolynomial.as_sum g, map_sum]
  have hH_deg : H.natDegree ≤ k := by
    rw [hH_sum]
    have hsub_deg : ∀ t : Finset (Fin (d + 1) →₀ ℕ), t ⊆ g.support →
        (∑ s ∈ t, Φ (MvPolynomial.monomial s (g.coeff s))).natDegree ≤ k := by
      classical
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih =>
        rw [Finset.sum_insert hx]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (hmon_deg x (g.coeff x)).1.trans
            (Finset.le_sup (f := Finsupp.degree) (ht (Finset.mem_insert_self x t)))
        · exact ih (fun y hy => ht (Finset.mem_insert_of_mem hy))
    exact hsub_deg g.support Finset.Subset.rfl
  have hH_ck : H.coeff k = MvPolynomial.C (MvPolynomial.eval w Gtop) := by
    rw [hH_sum, Polynomial.finsetSum_coeff]
    have hGtop_eq : (MvPolynomial.C (MvPolynomial.eval w Gtop) : MvPolynomial (Fin d) ℂ) =
        ∑ s ∈ g.support, if s.degree = k then
          (MvPolynomial.C (MvPolynomial.eval w (MvPolynomial.monomial s (g.coeff s))) :
            MvPolynomial (Fin d) ℂ)
        else 0 := by
      dsimp [Gtop]
      rw [MvPolynomial.homogeneousComponent_apply k g, map_sum, map_sum, Finset.sum_filter]
    rw [hGtop_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg_le : s.degree ≤ k := Finset.le_sup (f := Finsupp.degree) hs
    by_cases hsk : s.degree = k
    · simp only [hsk, ↓reduceIte]
      rw [← hsk]
      exact (hmon_deg s (g.coeff s)).2
    · simp only [hsk, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hmon_deg s (g.coeff s)).1.trans_lt (lt_of_le_of_ne hdeg_le hsk))
  let cLead : ℂ := MvPolynomial.eval w Gtop
  have hH_nat : H.natDegree = k :=
    le_antisymm hH_deg (Polynomial.le_natDegree_of_ne_zero (by
      rw [hH_ck, ne_eq, MvPolynomial.C_eq_zero]; exact hcLead0))
  have hH_lead : H.leadingCoeff = MvPolynomial.C cLead := by
    rw [Polynomial.leadingCoeff, hH_nat, hH_ck]
  have hH_unit : IsUnit H.leadingCoeff := by
    rw [hH_lead]
    exact (IsUnit.mk0 cLead hcLead0).map MvPolynomial.C
  let I : Ideal (MvPolynomial (Fin (d + 1)) ℂ) := Ideal.span {g}
  let I' : Ideal (MvPolynomial (Fin d) ℂ)[X] := Ideal.span {H}
  have hmap_I : I' = Ideal.map (E : MvPolynomial (Fin (d + 1)) ℂ →+* (MvPolynomial (Fin d) ℂ)[X]) I := by
    dsimp [I, I']
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let Equot : (MvPolynomial (Fin (d + 1)) ℂ ⧸ I) ≃ₐ[ℂ] ((MvPolynomial (Fin d) ℂ)[X] ⧸ I') :=
    Ideal.quotientEquivAlg I I' E hmap_I
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).comp Ψ_base
  refine ⟨ψ, ?_, ?_⟩
  · intro p q hpq
    rw [← sub_eq_zero]
    by_contra hpq0
    have h0 : ψ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have h1 : Equot (ψ (p - q)) = 0 := by rw [h0, map_zero]
    have hEq_ψ : ∀ u : MvPolynomial (Fin d) ℂ,
        Equot (ψ u) = Ideal.Quotient.mkₐ ℂ I' (Polynomial.C u) := by
      intro u
      change Equot (Ideal.Quotient.mk I (Ψ_base u)) = Ideal.Quotient.mk I' (Polynomial.C u)
      have hΨ_C : Ψ_base u = Ψ (Polynomial.C u) := by
        change Ψ_base u = Polynomial.eval₂ Ψ_base.toRingHom (MvPolynomial.X j₀) (Polynomial.C u)
        rw [Polynomial.eval₂_C]
        rfl
      rw [hΨ_C]
      change Ideal.Quotient.mk I' (E (E.symm (Polynomial.C u))) = Ideal.Quotient.mk I' (Polynomial.C u)
      rw [E.apply_symm_apply]
    rw [hEq_ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp h1
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hQ
      exact hpq0 (Polynomial.C_eq_zero.mp hQ)
    have hlead_ne : H.leadingCoeff * Q.leadingCoeff ≠ 0 :=
      mul_ne_zero hH_unit.ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    have hdeg_eq : (Polynomial.C (p - q)).natDegree = Q.natDegree + H.natDegree := by
      rw [hQ, Polynomial.natDegree_mul' hlead_ne, add_comm]
    rw [Polynomial.natDegree_C, hH_nat] at hdeg_eq
    omega
  · let i' : MvPolynomial (Fin d) ℂ →ₐ[ℂ] (MvPolynomial (Fin d) ℂ)[X] ⧸ I' :=
      (Ideal.Quotient.mkₐ ℂ I').comp (Polynomial.CAlgHom :
        MvPolynomial (Fin d) ℂ →ₐ[ℂ] (MvPolynomial (Fin d) ℂ)[X])
    let H_monic : (MvPolynomial (Fin d) ℂ)[X] := Polynomial.C (MvPolynomial.C cLead⁻¹) * H
    have hH_monic : H_monic.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' (by
        rw [Polynomial.leadingCoeff_C, hH_lead, ← map_mul, inv_mul_cancel₀ hcLead0, map_one]
        exact one_ne_zero)]
      rw [Polynomial.leadingCoeff_C, hH_lead, ← map_mul, inv_mul_cancel₀ hcLead0, map_one]
    have hH_mem : H_monic ∈ I' := Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton H))
    have hint_i' : i'.toRingHom.IsIntegral := by
      change (Ideal.Quotient.mkₐ (MvPolynomial (Fin d) ℂ) I' |>.comp
        (Algebra.ofId (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin d) ℂ)[X])).toRingHom.IsIntegral
      exact hH_monic.quotient_isIntegral hH_mem
    have hcomp : ψ = Equot.symm.toAlgHom.comp i' := by
      apply AlgHom.ext
      intro u
      have hEq_ψ : Equot (ψ u) = i' u := by
        change Equot (Ideal.Quotient.mk I (Ψ_base u)) = Ideal.Quotient.mk I' (Polynomial.C u)
        have hΨ_C : Ψ_base u = Ψ (Polynomial.C u) := by
          change Ψ_base u = Polynomial.eval₂ Ψ_base.toRingHom (MvPolynomial.X j₀) (Polynomial.C u)
          rw [Polynomial.eval₂_C]
          rfl
        rw [hΨ_C]
        change Ideal.Quotient.mk I' (E (E.symm (Polynomial.C u))) =
          Ideal.Quotient.mk I' (Polynomial.C u)
        rw [E.apply_symm_apply]
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, ← hEq_ψ,
        AlgEquiv.symm_apply_apply]
    intro z
    obtain ⟨P, hP_monic, hP_ev⟩ := hint_i' (Equot z)
    refine ⟨P, hP_monic, ?_⟩
    let e_ring : ((MvPolynomial (Fin d) ℂ)[X] ⧸ I') →+*
        (MvPolynomial (Fin (d + 1)) ℂ ⧸ I) := Equot.symm.toRingEquiv.toRingHom
    have hcomp_ring : e_ring.comp i'.toRingHom = ψ.toRingHom := by
      rw [hcomp]
      rfl
    have he_apply : e_ring (Equot z) = z := Equot.symm_apply_apply z
    conv_lhs => rw [← hcomp_ring, ← he_apply]
    rw [← Polynomial.hom_eval₂ P i'.toRingHom e_ring, hP_ev, map_zero]

private lemma height_quotient_eq_zero_of_isIntegral {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p] :
    (P.map (Ideal.Quotient.mk (p.map (algebraMap R S)))).height = 0 := by
  let I := p.map (algebraMap R S)
  have hIP : I ≤ P := Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (p := p) (P := P)).le
  let P' := P.map (Ideal.Quotient.mk I)
  have hP' : P'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIP
  have hmem_iff : ∀ x : S, Ideal.Quotient.mk I x ∈ P' ↔ x ∈ P := fun x => by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change x ∈ P ⊔ RingHom.ker (Ideal.Quotient.mk I) ↔ x ∈ P
    rw [Ideal.mk_ker, sup_eq_left.mpr hIP]
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨hP', bot_le⟩, fun Q' hQ' hle => ?_⟩
  have hQ'_prime : Q'.IsPrime := hQ'.1
  let Q := Q'.comap (Ideal.Quotient.mk I)
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hIQ : I ≤ Q := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ Q'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q'.zero_mem
  have hQP : Q ≤ P := by
    intro x hx
    exact (hmem_iff x).mp (hle hx)
  have hpQ : Q.under R = p := by
    apply le_antisymm
    · rw [Ideal.LiesOver.over (p := p) (P := P)]
      exact Ideal.comap_mono hQP
    · exact Ideal.map_le_iff_le_comap.mp hIQ
  have hQP_eq : Q = P := by
    by_contra hne
    have hlt : Q < P := lt_of_le_of_ne hQP hne
    have hlt_under := Ideal.IsIntegral.under_lt_under (R := R) hlt
    rw [hpQ, ← Ideal.LiesOver.over (p := p) (P := P)] at hlt_under
    exact lt_irrefl _ hlt_under
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxP : x ∈ P := (hmem_iff x).mp hy
  rw [← hQP_eq] at hxP
  exact hxP

private lemma height_add_one_le_of_quotient_prime {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {P₀ r : Ideal R} [P₀.IsPrime] [r.IsPrime]
    (hP₀_ne : P₀ ≠ ⊥) (hle : P₀ ≤ r) :
    (r.map (Ideal.Quotient.mk P₀)).height + 1 ≤ r.height := by
  let rbar := r.map (Ideal.Quotient.mk P₀)
  have hrbar : rbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  obtain ⟨L, hL_last, hL_len⟩ := rbar.exists_ltSeries_length_eq_height
  let L' : LTSeries (PrimeSpectrum R) :=
    L.map (PrimeSpectrum.comap (Ideal.Quotient.mk P₀))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < L'.head := by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hP₀_ne) ?_
    intro x hx
    change Ideal.Quotient.mk P₀ x ∈ L.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact L.head.asIdeal.zero_mem
  let L'' := L'.cons ⟨⊥, Ideal.isPrime_bot⟩ hbot_lt
  have hL''_last : L''.last = ⟨r, inferInstance⟩ := by
    rw [RelSeries.last_cons]
    ext : 1
    change (L.last.asIdeal).comap (Ideal.Quotient.mk P₀) = r
    rw [hL_last]
    change (r.map (Ideal.Quotient.mk P₀)).comap (Ideal.Quotient.mk P₀) = r
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change r ⊔ RingHom.ker (Ideal.Quotient.mk P₀) = r
    rw [Ideal.mk_ker, sup_eq_left.mpr hle]
  have hlen_le : (L''.length : ℕ∞) ≤ r.height := by
    rw [PrimeSpectrum.height_eq_orderHeight ⟨r, inferInstance⟩]
    exact Order.length_le_height hL''_last.le
  have hlen_eq : (L''.length : ℕ∞) = rbar.height + 1 := by
    rw [RelSeries.cons_length]
    change ((L.length + 1 : ℕ) : ℕ∞) = rbar.height + 1
    rw [Nat.cast_add, Nat.cast_one, hL_len]
  exact hlen_eq ▸ hlen_le

private lemma height_mvPoly_step {d : ℕ} {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [IsNoetherianRing B]
    (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B) (hinj : Function.Injective ψ)
    (hint : ψ.toRingHom.IsIntegral) (rbar : Ideal B) [rbar.IsPrime]
    (ih : ∀ (r' : Ideal (MvPolynomial (Fin d) ℂ)) [r'.IsPrime],
      ∃ h q : ℕ, r'.height = (h : ℕ∞) ∧
        ringKrullDim (MvPolynomial (Fin d) ℂ ⧸ r') = (q : WithBot ℕ∞) ∧ h + q = d) :
    ∃ h' q : ℕ, rbar.height = (h' : ℕ∞) ∧ ringKrullDim (B ⧸ rbar) = (q : WithBot ℕ∞) ∧
      h' + q = d := by
  have : IsIntegrallyClosed (MvPolynomial (Fin d) ℂ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  algebraize [ψ.toRingHom]
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin d) ℂ) B).mpr hinj
  let r' : Ideal (MvPolynomial (Fin d) ℂ) := rbar.under (MvPolynomial (Fin d) ℂ)
  have hr'_prime : r'.IsPrime := Ideal.IsPrime.under _ rbar
  have hrbar_over : rbar.LiesOver r' := ⟨rfl⟩
  obtain ⟨h', q, hh', hq, hsum⟩ := ih r'
  have hrbar_height : rbar.height = (h' : ℕ∞) := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown r' rbar,
      height_quotient_eq_zero_of_isIntegral r' rbar, add_zero, hh']
  have hdim_eq : ringKrullDim (B ⧸ rbar) = (q : WithBot ℕ∞) := by
    let ψbar : MvPolynomial (Fin d) ℂ ⧸ r' →+* B ⧸ rbar := Ideal.quotientMap rbar ψ.toRingHom le_rfl
    have hψbar_inj : Function.Injective ψbar := Ideal.quotientMap_injective
    have hψbar_int : ψbar.IsIntegral := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨P, hP_monic, hP_ev⟩ := hint b
      refine ⟨P.map (Ideal.Quotient.mk r'), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : ψbar.comp (Ideal.Quotient.mk r') = (Ideal.Quotient.mk rbar).comp ψ.toRingHom :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.hom_eval₂ P ψ.toRingHom (Ideal.Quotient.mk rbar), hP_ev, map_zero]
    have : IsDomain (B ⧸ rbar) := Ideal.Quotient.isDomain rbar
    rw [← ringKrullDim_eq_of_injective_isIntegral ψbar hψbar_inj hψbar_int, hq]
  exact ⟨h', q, hrbar_height, hdim_eq, hsum⟩

/-! ### 1. Height + quotient Krull dimension in finitely generated `ℂ`-domains -/

theorem height_add_dim_quotient_eq_dim_mvPoly {d : ℕ}
    (r : Ideal (MvPolynomial (Fin d) ℂ)) [r.IsPrime] :
    ∃ h q : ℕ, r.height = (h : ℕ∞) ∧
      ringKrullDim (MvPolynomial (Fin d) ℂ ⧸ r) = (q : WithBot ℕ∞) ∧ h + q = d := by
  induction d with
  | zero =>
    have hr_bot : r = ⊥ := by
      by_contra hr_ne
      obtain ⟨f, hfr, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_ne
      have hf_eq : f = MvPolynomial.C (f.coeff 0) :=
        ((MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm_apply_apply f).symm
      have hc0 : f.coeff 0 ≠ 0 := fun hc => hf0 (by rw [hf_eq, hc, map_zero])
      have h1 : MvPolynomial.C (f.coeff 0)⁻¹ * f = 1 := by
        conv_lhs => arg 2; rw [hf_eq]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one r).mpr (h1 ▸ r.mul_mem_left _ hfr))
    subst hr_bot
    refine ⟨0, 0, Ideal.height_bot, ?_, rfl⟩
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mvPoly_fin 0]
  | succ d ih =>
    by_cases hr_bot : r = ⊥
    · subst hr_bot
      refine ⟨0, d + 1, Ideal.height_bot, ?_, zero_add (d + 1)⟩
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
        ringKrullDim_mvPoly_fin (d + 1)]
    · obtain ⟨g, hg_prime, hg_mem⟩ := exists_prime_mem_of_ne_bot_mvPoly r hr_bot
      let P₀ : Ideal (MvPolynomial (Fin (d + 1)) ℂ) := Ideal.span {g}
      have hP₀_prime : P₀.IsPrime := (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
      have hP₀_ne : P₀ ≠ ⊥ := by
        intro h0
        apply hg_prime.ne_zero
        have hmem : g ∈ (⊥ : Ideal _) := h0 ▸ Ideal.subset_span (Set.mem_singleton g)
        simpa using hmem
      have hP₀_le : P₀ ≤ r := (r.span_singleton_le_iff_mem).mpr hg_mem
      have : IsDomain (MvPolynomial (Fin (d + 1)) ℂ ⧸ P₀) := Ideal.Quotient.isDomain P₀
      have : IsNoetherianRing (MvPolynomial (Fin (d + 1)) ℂ ⧸ P₀) :=
        Ideal.Quotient.isNoetherianRing P₀
      obtain ⟨ψ, hinj, hint⟩ := linear_noether_mvPoly_singleton_prime g hg_prime
      let rbar : Ideal (MvPolynomial (Fin (d + 1)) ℂ ⧸ P₀) := r.map (Ideal.Quotient.mk P₀)
      have hrbar_prime : rbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hP₀_le
      obtain ⟨h', q, hrbar_height, hdim_bar, hsum⟩ :=
        height_mvPoly_step ψ hinj hint rbar (fun r' => ih r')
      have hdim_eq : ringKrullDim (MvPolynomial (Fin (d + 1)) ℂ ⧸ r) = (q : WithBot ℕ∞) := by
        rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hP₀_le), hdim_bar]
      have hr_le : r.height ≤ (h' + 1 : ℕ∞) := by
        have h1 := Ideal.height_le_height_add_one_of_mem (r := g) (p := r) hg_mem
        change r.height ≤ rbar.height + 1 at h1
        rwa [hrbar_height] at h1
      have hle_r : (h' + 1 : ℕ∞) ≤ r.height := by
        have h1 := height_add_one_le_of_quotient_prime hP₀_ne hP₀_le
        change rbar.height + 1 ≤ r.height at h1
        rwa [hrbar_height] at h1
      have hr_height : r.height = ((h' + 1 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact le_antisymm hr_le hle_r
      exact ⟨h' + 1, q, hr_height, hdim_eq, by omega⟩

theorem height_add_dim_quotient_eq_dim {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (R : Ideal A) [R.IsPrime]
    {d : ℕ} (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    ∃ h q : ℕ, R.height = (h : ℕ∞) ∧ ringKrullDim (A ⧸ R) = (q : WithBot ℕ∞) ∧ h + q = d := by
  obtain ⟨ψ, hinj, hint⟩ := noether_normalization_fg_domain hd
  have : IsIntegrallyClosed (MvPolynomial (Fin d) ℂ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  algebraize [ψ.toRingHom]
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let r : Ideal (MvPolynomial (Fin d) ℂ) := R.under (MvPolynomial (Fin d) ℂ)
  have hr_prime : r.IsPrime := Ideal.IsPrime.under _ R
  have hR_over : R.LiesOver r := ⟨rfl⟩
  obtain ⟨h, q, hh, hq, hsum⟩ := height_add_dim_quotient_eq_dim_mvPoly r
  have hR_height : R.height = (h : ℕ∞) := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown r R,
      height_quotient_eq_zero_of_isIntegral r R, add_zero, hh]
  have hdim_eq : ringKrullDim (A ⧸ R) = (q : WithBot ℕ∞) := by
    let ψbar : MvPolynomial (Fin d) ℂ ⧸ r →+* A ⧸ R := Ideal.quotientMap R ψ.toRingHom le_rfl
    have hψbar_inj : Function.Injective ψbar := Ideal.quotientMap_injective
    have hψbar_int : ψbar.IsIntegral := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨P, hP_monic, hP_ev⟩ := hint a
      refine ⟨P.map (Ideal.Quotient.mk r), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : ψbar.comp (Ideal.Quotient.mk r) = (Ideal.Quotient.mk R).comp ψ.toRingHom :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.hom_eval₂ P ψ.toRingHom (Ideal.Quotient.mk R), hP_ev, map_zero]
    have : IsDomain (A ⧸ R) := Ideal.Quotient.isDomain R
    rw [← ringKrullDim_eq_of_injective_isIntegral ψbar hψbar_inj hψbar_int, hq]
  exact ⟨h, q, hR_height, hdim_eq, hsum⟩

/-! ### 2. Fibre dimension bounds for dominant morphisms -/

theorem fibreDim_ge_of_dominant {B A : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (φ : B →ₐ[ℂ] A)
    (hinj : Function.Injective φ) {dB dA : ℕ}
    (hdB : ringKrullDim B = (dB : WithBot ℕ∞))
    (hdA : ringKrullDim A = (dA : WithBot ℕ∞))
    (𝔭 : Ideal B) [𝔭.IsMaximal]
    {R : Ideal A} (hR : R ∈ (𝔭.map φ.toRingHom).minimalPrimes) :
    ((dA - dB : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ R) := by
  classical
  let _ := hinj
  obtain ⟨ψ, _, hintψ⟩ := noether_normalization_fg_domain hdB
  let 𝔭₀ : Ideal (MvPolynomial (Fin dB) ℂ) := 𝔭.comap ψ.toRingHom
  have h𝔭₀_prime : 𝔭₀.IsPrime := Ideal.IsMaximal.isPrime ‹𝔭.IsMaximal› |>.comap _
  have h𝔭₀_max : 𝔭₀.IsMaximal := by
    let ψbar : MvPolynomial (Fin dB) ℂ ⧸ 𝔭₀ →+* B ⧸ 𝔭 := Ideal.quotientMap 𝔭 ψ.toRingHom le_rfl
    have hψbar_inj : Function.Injective ψbar := Ideal.quotientMap_injective
    have hψbar_int : ψbar.IsIntegral := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨P, hP_monic, hP_ev⟩ := hintψ b
      refine ⟨P.map (Ideal.Quotient.mk 𝔭₀), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : ψbar.comp (Ideal.Quotient.mk 𝔭₀) = (Ideal.Quotient.mk 𝔭).comp ψ.toRingHom :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.hom_eval₂ P ψ.toRingHom (Ideal.Quotient.mk 𝔭), hP_ev, map_zero]
    have hFieldB : IsField (B ⧸ 𝔭) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔭).mp ‹𝔭.IsMaximal›
    let : Algebra (MvPolynomial (Fin dB) ℂ ⧸ 𝔭₀) (B ⧸ 𝔭) := ψbar.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin dB) ℂ ⧸ 𝔭₀) (B ⧸ 𝔭) := ⟨hψbar_int⟩
    have hField₀ : IsField (MvPolynomial (Fin dB) ℂ ⧸ 𝔭₀) :=
      isField_of_isIntegral_of_isField (R := MvPolynomial (Fin dB) ℂ ⧸ 𝔭₀) (S := B ⧸ 𝔭)
        hψbar_inj hFieldB
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔭₀).mpr hField₀
  obtain ⟨a, ha⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ h𝔭₀_max
  have h𝔭₀_eq : 𝔭₀ = Ideal.span (Set.range fun i : Fin dB =>
      MvPolynomial.X i - MvPolynomial.C (a i)) := by
    let J : Ideal (MvPolynomial (Fin dB) ℂ) :=
      Ideal.span (Set.range fun i : Fin dB => MvPolynomial.X i - MvPolynomial.C (a i))
    apply le_antisymm
    · have hsub : ∀ f : MvPolynomial (Fin dB) ℂ,
          f - MvPolynomial.C (MvPolynomial.eval a f) ∈ J := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ hf₁ hf₂ =>
          have heq : f₁ + f₂ - MvPolynomial.C (MvPolynomial.eval a (f₁ + f₂)) =
              (f₁ - MvPolynomial.C (MvPolynomial.eval a f₁)) +
                (f₂ - MvPolynomial.C (MvPolynomial.eval a f₂)) := by
            simp only [map_add]; ring
          rw [heq]
          exact J.add_mem hf₁ hf₂
        | mul_X f i ihf =>
          have heq : f * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (f * MvPolynomial.X i)) =
              (f - MvPolynomial.C (MvPolynomial.eval a f)) * MvPolynomial.X i +
                MvPolynomial.C (MvPolynomial.eval a f) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
            simp only [map_mul, MvPolynomial.eval_X]; ring
          rw [heq]
          exact J.add_mem (J.mul_mem_right _ ihf)
            (J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))
      intro f hf
      rw [ha, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
      have hev : MvPolynomial.eval a f = 0 := by
        simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] using hf
      simpa [hev] using hsub f
    · rw [ha, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
  let u : Fin dB → B := fun i => ψ (MvPolynomial.X i - MvPolynomial.C (a i))
  let I_B : Ideal B := Ideal.span (Set.range u)
  have hIB_eq : I_B = 𝔭₀.map ψ.toRingHom := by
    dsimp [I_B]
    rw [h𝔭₀_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  have hIB_le : I_B ≤ 𝔭 := by
    rw [hIB_eq]
    exact Ideal.map_le_iff_le_comap.mpr le_rfl
  have h𝔭_min : 𝔭 ∈ I_B.minimalPrimes := by
    refine ⟨⟨Ideal.IsMaximal.isPrime ‹𝔭.IsMaximal›, hIB_le⟩, fun Q hQ hQ_le => ?_⟩
    have hQ_prime : Q.IsPrime := hQ.1
    have h𝔭₀_le_Q : 𝔭₀ ≤ Q.comap ψ.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, ← hIB_eq]
      exact hQ.2
    have hQ_under : Q.comap ψ.toRingHom = 𝔭₀ :=
      le_antisymm (Ideal.comap_mono hQ_le) h𝔭₀_le_Q
    by_contra hnot
    have hlt : Q < 𝔭 := lt_of_le_of_ne hQ_le (fun heq => hnot (heq ▸ le_rfl))
    let : Algebra (MvPolynomial (Fin dB) ℂ) B := ψ.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin dB) ℂ) B := ⟨hintψ⟩
    have hlt_under := Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin dB) ℂ) hlt
    have h1 : Q.under (MvPolynomial (Fin dB) ℂ) = 𝔭₀ := hQ_under
    have h2 : 𝔭.under (MvPolynomial (Fin dB) ℂ) = 𝔭₀ := rfl
    rw [h1, h2] at hlt_under
    exact lt_irrefl _ hlt_under
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have hmin_fin : I_B.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  let T : Finset (Ideal B) := hmin_fin.toFinset.erase 𝔭
  have hex : ∀ Q ∈ T, ∃ x : B, x ∈ Q ∧ x ∉ 𝔭 := by
    intro Q hQ
    have hQ_mem := hmin_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
    have hQ_ne : Q ≠ 𝔭 := Finset.ne_of_mem_erase hQ
    by_contra hsub
    push Not at hsub
    exact hQ_ne (le_antisymm hsub (h𝔭_min.2 hQ_mem.1 hsub))
  let s : B := ∏ Q ∈ T.attach, (hex Q.1 Q.2).choose
  have hs_not_mem : s ∉ 𝔭 := by
    intro hs_mem
    have h𝔭_prime : 𝔭.IsPrime := Ideal.IsMaximal.isPrime ‹𝔭.IsMaximal›
    obtain ⟨Q, _, hQ_mem⟩ := (h𝔭_prime.prod_mem_iff).mp hs_mem
    exact (hex Q.1 Q.2).choose_spec.2 hQ_mem
  have hs_mem_other : ∀ Q ∈ I_B.minimalPrimes, Q ≠ 𝔭 → s ∈ Q := by
    intro Q hQ hQ_ne
    have hQT : Q ∈ T := Finset.mem_erase.mpr ⟨hQ_ne, hmin_fin.mem_toFinset.mpr hQ⟩
    have hQ_choose : (hex Q hQT).choose ∈ Q := (hex Q hQT).choose_spec.1
    have hdvd : (hex Q hQT).choose ∣ s :=
      Finset.dvd_prod_of_mem (fun Q' : {x // x ∈ T} => (hex Q'.1 Q'.2).choose)
        (Finset.mem_attach T ⟨Q, hQT⟩)
    obtain ⟨y, hy⟩ := hdvd
    rw [hy]
    exact Q.mul_mem_right y hQ_choose
  have hR_prime : R.IsPrime := hR.1.1
  have hR_comap : R.comap φ.toRingHom = 𝔭 := by
    have hle : 𝔭 ≤ R.comap φ.toRingHom := Ideal.map_le_iff_le_comap.mp hR.1.2
    have hprime : (R.comap φ.toRingHom).IsPrime := hR_prime.comap _
    exact (Ideal.IsMaximal.eq_of_le ‹𝔭.IsMaximal› hprime.ne_top hle).symm
  have hφs_not_mem : φ s ∉ R := fun hmem => hs_not_mem (by rw [← hR_comap]; exact hmem)
  let A_s := Localization.Away (φ s)
  let M : Submonoid A := Submonoid.powers (φ s)
  have : IsLocalization M A_s :=
    inferInstanceAs (IsLocalization (Submonoid.powers (φ s)) (Localization.Away (φ s)))
  have hdisj_R : Disjoint (M : Set A) (R : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    dsimp only at hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero] at hmem
      exact hR_prime.ne_top (Ideal.eq_top_of_isUnit_mem R hmem isUnit_one)
    · exact hφs_not_mem (hR_prime.mem_of_pow_mem k hmem)
  let R_s : Ideal A_s := R.map (algebraMap A A_s)
  let I_A : Ideal A := Ideal.span (Set.range (fun i : Fin dB => φ (u i)))
  have hIA_eq : I_A = I_B.map φ.toRingHom := by
    dsimp [I_A, I_B]
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hRs_min : R_s ∈ (I_A.map (algebraMap A A_s)).minimalPrimes := by
    refine ⟨⟨IsLocalization.isPrime_of_isPrime_disjoint M A_s R hR_prime hdisj_R, ?_⟩, ?_⟩
    · apply Ideal.map_mono
      rw [hIA_eq]
      exact (Ideal.map_mono hIB_le).trans hR.1.2
    · intro P_s hP_s hPR
      have hP_s_prime : P_s.IsPrime := hP_s.1
      let P : Ideal A := P_s.under A
      have hP_prime : P.IsPrime := Ideal.IsPrime.under A P_s
      have hdisj_P : Disjoint (M : Set A) (P : Set A) :=
        ((IsLocalization.isPrime_iff_isPrime_disjoint M A_s P_s).mp hP_s_prime).2
      have hφs_not_P : φ s ∉ P := fun hmem =>
        (Set.disjoint_left.mp hdisj_P) ⟨1, pow_one (φ s)⟩ hmem
      have hIA_le_P : I_A ≤ P := Ideal.map_le_iff_le_comap.mp hP_s.2
      have hPR_le : P ≤ R := by
        have hunder := IsLocalization.under_map_of_isPrime_disjoint M A_s hR_prime hdisj_R
        change P_s.comap (algebraMap A A_s) ≤ R
        rw [← hunder]
        exact Ideal.comap_mono hPR
      have hIB_le_P : I_B ≤ P.comap φ.toRingHom := by
        rw [← Ideal.map_le_iff_le_comap, ← hIA_eq]
        exact hIA_le_P
      have hP_comap_le : P.comap φ.toRingHom ≤ 𝔭 := by
        rw [← hR_comap]
        exact Ideal.comap_mono hPR_le
      have hP_comap_prime : (P.comap φ.toRingHom).IsPrime := hP_prime.comap _
      obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le hIB_le_P
      have hQ_eq : Q = 𝔭 := by
        by_contra hQ_ne
        exact hφs_not_P (hQ_le (hs_mem_other Q hQ_min hQ_ne))
      have h𝔭_le_P : 𝔭.map φ.toRingHom ≤ P := by
        rw [Ideal.map_le_iff_le_comap, ← hQ_eq]
        exact hQ_le
      have hRP : R ≤ P := hR.2 ⟨hP_prime, h𝔭_le_P⟩ hPR_le
      rw [← IsLocalization.map_under M A_s P_s]
      exact Ideal.map_mono hRP
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing A_s := IsLocalization.isNoetherianRing M A_s ‹_›
  let s_gen : Finset A_s := Finset.univ.image (fun i : Fin dB => algebraMap A A_s (φ (u i)))
  have hIAs_eq : I_A.map (algebraMap A A_s) = Ideal.span (s_gen : Set A_s) := by
    dsimp [I_A, s_gen]
    rw [Ideal.map_span, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  rw [hIAs_eq] at hRs_min
  have hRs_ht : R_s.height ≤ (s_gen.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hRs_min
  have hcard : s_gen.card ≤ dB := (Finset.card_image_le).trans_eq (Fintype.card_fin dB)
  have hR_ht : R.height ≤ (dB : ℕ∞) := by
    rw [← IsLocalization.height_map_of_disjoint (S := A_s) M R hdisj_R]
    exact hRs_ht.trans (Nat.cast_le.mpr hcard)
  obtain ⟨h, q, hh, hq, hsum⟩ := height_add_dim_quotient_eq_dim R hdA
  rw [hh] at hR_ht
  have h_le : h ≤ dB := Nat.cast_le.mp hR_ht
  rw [hq]
  exact_mod_cast (by omega : dA - dB ≤ q)

private lemma trdeg_frac_eq_of_alg_frac_field {F : Type*} [Field F] {d : ℕ}
    {A : Type*} [CommRing A] [IsDomain A] [Algebra F A]
    (ψ : MvPolynomial (Fin d) F →ₐ[F] A)
    (hinj : Function.Injective ψ) (hint : ψ.toRingHom.IsIntegral) :
    Algebra.trdeg F (FractionRing A) = (d : Cardinal) := by
  let P := MvPolynomial (Fin d) F
  let K := FractionRing P
  let L := FractionRing A
  let g : P →ₐ[F] L := (IsScalarTower.toAlgHom F A L).comp ψ
  have hginj : Function.Injective g :=
    (IsFractionRing.injective A L).comp hinj
  let Φ : K →ₐ[F] L := IsFractionRing.liftAlgHom hginj
  let : Algebra K L := Φ.toRingHom.toAlgebra
  have hcomp : Φ.toRingHom.comp (algebraMap P K) = (algebraMap A L).comp ψ.toRingHom := by
    apply RingHom.ext
    intro p
    change Φ (algebraMap P K p) = algebraMap A L (ψ p)
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hginj p
  have : IsScalarTower F K L :=
    ⟨fun c k l => by
      have hk1 : c • k = algebraMap F K c * k := Algebra.smul_def c k
      have hkl : ∀ (x : K) (y : L), x • y = Φ x * y := fun _ _ => rfl
      have hcl : ∀ (y : L), c • y = algebraMap F L c * y := fun y => Algebra.smul_def c y
      rw [hkl, hkl, hk1, hcl, map_mul, Φ.commutes, mul_assoc]⟩
  have hKL_alg : Algebra.IsAlgebraic K L := by
    refine ⟨fun z => IsIntegral.isAlgebraic ?_⟩
    rw [← mem_integralClosure_iff]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    have hint_elt : ∀ x : A, (algebraMap A L x) ∈ integralClosure K L := by
      intro x
      rw [mem_integralClosure_iff]
      obtain ⟨Q, hQ_monic, hQ_ev⟩ := hint x
      refine ⟨Q.map (algebraMap P K), hQ_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ (Φ.toRingHom.comp (algebraMap P K)) (algebraMap A L x) Q = 0
      rw [hcomp, ← Polynomial.hom_eval₂ Q ψ.toRingHom (algebraMap A L), hQ_ev, map_zero]
    rw [div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (hint_elt a) ?_
    have hb_int : IsIntegral K (algebraMap A L b) :=
      (mem_integralClosure_iff (R := K) (A := L)).mp (hint_elt b)
    exact (integralClosure K L).inv_mem_of_algebraic
      (x := ⟨algebraMap A L b, hint_elt b⟩) hb_int.isAlgebraic
  have hPK_alg : Algebra.IsAlgebraic P K := by
    refine ⟨fun x => ?_⟩
    rw [IsFractionRing.isAlgebraic_iff P K K]
    exact Algebra.IsAlgebraic.isAlgebraic x
  have : FaithfulSMul F P :=
    (faithfulSMul_iff_algebraMap_injective F P).mpr (RingHom.injective (algebraMap F P))
  have : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).mpr (IsFractionRing.injective P K)
  have : FaithfulSMul F K :=
    (faithfulSMul_iff_algebraMap_injective F K).mpr (RingHom.injective (algebraMap F K))
  have : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective K L).mpr (RingHom.injective (algebraMap K L))
  have htrd : Algebra.trdeg F P = (d : Cardinal) := by
    simp [P, MvPolynomial.trdeg_of_isDomain]
  have hK : Algebra.trdeg F K = (d : Cardinal) := by
    have h := trdeg_add_eq F P (A := K)
    rw [trdeg_eq_zero_iff.mpr hPK_alg, add_zero, htrd] at h
    exact h.symm
  have hKL := lift_trdeg_add_eq F K L
  rw [trdeg_eq_zero_iff.mpr hKL_alg, Cardinal.lift_zero, add_zero, hK, Cardinal.lift_natCast] at hKL
  exact Cardinal.lift_eq_nat_iff.mp hKL.symm

private lemma mvPoly_quotient_map_C_equiv {R : Type*} [CommRing R] (e : ℕ) (I : Ideal R) :
    Nonempty ((MvPolynomial (Fin e) R ⧸ I.map MvPolynomial.C) ≃+*
      MvPolynomial (Fin e) (R ⧸ I)) := by
  let f : MvPolynomial (Fin e) R →+* MvPolynomial (Fin e) (R ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hsurj : Function.Surjective f :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = I.map MvPolynomial.C := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun m _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have hcoeff0 : Ideal.Quotient.mk I (p.coeff m) = 0 := by
        have hc := congrArg (fun q => q.coeff m) hp
        simpa [f, MvPolynomial.coeff_map] using hc
      have hmem : p.coeff m ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hcoeff0
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem MvPolynomial.C hmem)
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C r) = 0
      rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma ringEquiv_quotient_away_of_isUnit {R : Type*} [CommRing R] (b : R)
    (I : Ideal R) (h_unit : IsUnit (Ideal.Quotient.mk I b)) :
    Nonempty (Localization.Away b ⧸ I.map (algebraMap R (Localization.Away b)) ≃+* R ⧸ I) := by
  let R_b := Localization.Away b
  let g : R_b →+* R ⧸ I := IsLocalization.Away.lift b h_unit
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨algebraMap R R_b r, ?_⟩
    exact IsLocalization.Away.lift_eq b h_unit r
  have hker : RingHom.ker g = I.map (algebraMap R R_b) := by
    apply le_antisymm
    · intro y hy
      rw [RingHom.mem_ker] at hy
      let r := (IsLocalization.Away.sec b y).1
      let k := (IsLocalization.Away.sec b y).2
      have hmul : y * algebraMap R R_b (b ^ k) = algebraMap R R_b r :=
        IsLocalization.Away.sec_spec b y
      have hgr : Ideal.Quotient.mk I r = 0 := by
        calc Ideal.Quotient.mk I r
            = g (algebraMap R R_b r) := (IsLocalization.Away.lift_eq b h_unit r).symm
          _ = g (y * algebraMap R R_b (b ^ k)) := by rw [hmul]
          _ = g y * g (algebraMap R R_b (b ^ k)) := map_mul _ _ _
          _ = 0 * g (algebraMap R R_b (b ^ k)) := by rw [hy]
          _ = 0 := zero_mul _
      have hrI : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hgr
      have hy_eq : y = algebraMap R R_b r * (IsLocalization.Away.invSelf b) ^ k := by
        calc y = y * (algebraMap R R_b b * IsLocalization.Away.invSelf b) ^ k := by
              rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
          _ = (y * algebraMap R R_b (b ^ k)) * (IsLocalization.Away.invSelf b) ^ k := by
              rw [mul_pow, ← map_pow, mul_assoc]
          _ = algebraMap R R_b r * (IsLocalization.Away.invSelf b) ^ k := by rw [hmul]
      rw [hy_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hrI)
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.Away.lift_eq b h_unit r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma ringKrullDim_eq_zero_of_isField {R : Type*} [CommRing R] (hR : IsField R) :
    ringKrullDim R = 0 := by
  have : Nontrivial R := hR.nontrivial
  have : IsDomain R := hR.isDomain
  rw [ringKrullDim]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    have hsub : ∀ I : Ideal R, I.IsPrime → I = ⊥ := fun I hI => by
      by_contra hne
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨y, hy⟩ := hR.mul_inv_cancel hx0
      exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (hy ▸ I.mul_mem_right y hxI))
    have hlen0 : p.length = 0 := by
      by_contra hpos
      have h0lt : 0 < p.length := Nat.pos_of_ne_zero hpos
      have hstep := p.step ⟨0, h0lt⟩
      have h0 : p ⟨0, Nat.succ_pos _⟩ = p ⟨1, Nat.succ_lt_succ h0lt⟩ := by
        ext : 1
        rw [hsub _ (p ⟨0, Nat.succ_pos _⟩).2, hsub _ (p ⟨1, Nat.succ_lt_succ h0lt⟩).2]
      exact ne_of_lt hstep h0
    rw [hlen0]
    simp
  · exact le_iSup (fun p : LTSeries (PrimeSpectrum R) => (p.length : WithBot ℕ∞))
      (RelSeries.singleton _ ⟨⊥, Ideal.isPrime_bot⟩)

private noncomputable def liftAwayAlgHom {B A : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing A] [Algebra ℂ A] (φ : B →ₐ[ℂ] A) (b : B) :
    Localization.Away b →ₐ[ℂ] Localization.Away (φ b) :=
  IsLocalization.Away.liftAlgHom b
    (show IsUnit (((IsScalarTower.toAlgHom ℂ A (Localization.Away (φ b))).comp φ) b) from
      IsLocalization.Away.algebraMap_isUnit (φ b))

private lemma exists_away_noether_norm {B A : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (φ : B →ₐ[ℂ] A)
    (hinj : Function.Injective φ) {dB dA : ℕ}
    (hdB : ringKrullDim B = (dB : WithBot ℕ∞))
    (hdA : ringKrullDim A = (dA : WithBot ℕ∞)) :
    ∃ (b : B) (z : Fin (dA - dB) → Localization.Away (φ b)),
      b ≠ 0 ∧
      Function.Injective (MvPolynomial.eval₂Hom (liftAwayAlgHom φ b).toRingHom z) ∧
      (MvPolynomial.eval₂Hom (liftAwayAlgHom φ b).toRingHom z).IsIntegral := by
  classical
  let K := FractionRing B
  let L := FractionRing A
  obtain ⟨dB', hdB', htrB⟩ := dim_eq_trdeg_of_fg_domain (A := B)
  obtain ⟨dA', hdA', htrA⟩ := dim_eq_trdeg_of_fg_domain (A := A)
  have hdB_eq : dB' = dB := by rw [hdB'] at hdB; exact_mod_cast hdB
  have hdA_eq : dA' = dA := by rw [hdA'] at hdA; exact_mod_cast hdA
  rw [hdB_eq] at htrB
  rw [hdA_eq] at htrA
  let gBL : B →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A L).comp φ
  have hgBL_inj : Function.Injective gBL := (IsFractionRing.injective A L).comp hinj
  let Ψ_KL : K →ₐ[ℂ] L := IsFractionRing.liftAlgHom hgBL_inj
  let M_B : Submonoid B := nonZeroDivisors B
  let M_A : Submonoid A := M_B.map φ.toMonoidHom
  have hMA_le : M_A ≤ nonZeroDivisors A := by
    rintro _ ⟨s, hs, rfl⟩
    change s ∈ nonZeroDivisors B at hs
    rw [mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
    intro h0
    exact hs (hinj (h0.trans (map_zero φ).symm))
  let A_K := Localization M_A
  have hAAK_inj : Function.Injective (algebraMap A A_K) :=
    IsLocalization.injective A_K hMA_le
  have : IsDomain A_K := IsLocalization.isDomain_localization hMA_le
  let f_K_base : B →ₐ[ℂ] A_K := (IsScalarTower.toAlgHom ℂ A A_K).comp φ
  have hfK_units : ∀ y : M_B, IsUnit (f_K_base y) := by
    rintro ⟨s, hs⟩
    change IsUnit (algebraMap A A_K (φ s))
    let m : M_A := ⟨φ s, Submonoid.mem_map.mpr ⟨s, hs, rfl⟩⟩
    exact IsLocalization.map_units A_K m
  let f_K : K →ₐ[ℂ] A_K := IsLocalization.liftAlgHom hfK_units
  let : Algebra K A_K := f_K.toRingHom.toAlgebra
  have : IsScalarTower ℂ K A_K :=
    ⟨fun c k y => by
      change f_K (c • k) * y = c • (f_K k * y)
      rw [map_smul, smul_mul_assoc]⟩
  let : Algebra K L := Ψ_KL.toRingHom.toAlgebra
  have : IsScalarTower ℂ K L :=
    ⟨fun c k l => by
      change Ψ_KL (c • k) * l = c • (Ψ_KL k * l)
      rw [map_smul, smul_mul_assoc]⟩
  let i_AKL_base : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hiAKL_units : ∀ y : M_A, IsUnit (i_AKL_base y) := by
    rintro ⟨_, ⟨s, hs, rfl⟩⟩
    change IsUnit (algebraMap A L (φ s))
    refine Ne.isUnit ?_
    intro h0
    have hs0 : φ s = 0 := (IsFractionRing.injective A L) (h0.trans (map_zero _).symm)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hs) (hinj (hs0.trans (map_zero φ).symm))
  let i_AKL_C : A_K →ₐ[ℂ] L := IsLocalization.liftAlgHom hiAKL_units
  have hi_AKL_compat : ∀ k : K, i_AKL_C (f_K k) = Ψ_KL k := by
    intro k
    have hring : i_AKL_C.toRingHom.comp f_K.toRingHom = Ψ_KL.toRingHom := by
      apply IsLocalization.ringHom_ext M_B
      ext b
      change i_AKL_C (f_K (algebraMap B K b)) = Ψ_KL (algebraMap B K b)
      have hfKb : f_K (algebraMap B K b) = algebraMap A A_K (φ b) := by
        change IsLocalization.lift hfK_units (algebraMap B K b) = algebraMap A A_K (φ b)
        rw [IsLocalization.lift_eq]
        rfl
      rw [hfKb, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
        IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl
    exact RingHom.congr_fun hring k
  let i_AKL : A_K →ₐ[K] L :=
    { toRingHom := i_AKL_C.toRingHom
      commutes' := fun k => hi_AKL_compat k }
  have hi_AKL_inj : Function.Injective i_AKL := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hsub : i_AKL (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨⟨a, m⟩, hmk⟩ := IsLocalization.surj M_A (x - y)
    have ha0 : i_AKL (algebraMap A A_K a) = 0 := by
      have h2 := congrArg i_AKL hmk
      rw [map_mul, hsub, zero_mul] at h2
      exact h2.symm
    have ha_A : algebraMap A L a = 0 := by
      change i_AKL_C (algebraMap A A_K a) = 0 at ha0
      rwa [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] at ha0
    have ha0' : a = 0 := (IsFractionRing.injective A L) (ha_A.trans (map_zero _).symm)
    rw [ha0', map_zero] at hmk
    have hm_unit : IsUnit (algebraMap A A_K (m : A)) := IsLocalization.map_units A_K m
    exact hm_unit.mul_left_eq_zero.mp hmk
  let Ψ_AKL : FractionRing A_K →ₐ[K] L :=
    IsFractionRing.liftAlgHom (A := A_K) (g := i_AKL) hi_AKL_inj
  have hΨ_AKL_surj : Function.Surjective Ψ_AKL := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hAK_b : algebraMap A_K (FractionRing A_K) (algebraMap A A_K b) ≠ 0 := by
      intro h0
      have hb0' := (IsFractionRing.injective A_K (FractionRing A_K)) (h0.trans (map_zero _).symm)
      exact hb0 (hAAK_inj (hb0'.trans (map_zero _).symm))
    refine ⟨algebraMap A_K (FractionRing A_K) (algebraMap A A_K a) /
        algebraMap A_K (FractionRing A_K) (algebraMap A A_K b), ?_⟩
    rw [map_div₀]
    have hval : ∀ r : A, Ψ_AKL (algebraMap A_K (FractionRing A_K) (algebraMap A A_K r)) =
        algebraMap A L r := fun r => by
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      change i_AKL_C (algebraMap A A_K r) = algebraMap A L r
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      rfl
    rw [hval a, hval b]
  let e_AKL : FractionRing A_K ≃ₐ[K] L :=
    AlgEquiv.ofBijective Ψ_AKL ⟨Ψ_AKL.toRingHom.injective, hΨ_AKL_surj⟩
  obtain ⟨T, hT⟩ := (‹Algebra.FiniteType ℂ A›).out
  let T_K : Finset A_K := T.image (algebraMap A A_K)
  have hAK_ft : Algebra.FiniteType K A_K := by
    refine ⟨⟨T_K, eq_top_iff.mpr fun y _ => ?_⟩⟩
    obtain ⟨⟨a, _, s, hs, rfl⟩, hmk⟩ := IsLocalization.surj M_A y
    have ha_adj : a ∈ Algebra.adjoin ℂ (T : Set A) := by simp [hT]
    have ha_K : algebraMap A A_K a ∈ Algebra.adjoin K (T_K : Set A_K) := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_adj
      · intro t ht
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
      · intro c
        have hc : algebraMap A A_K (algebraMap ℂ A c) = algebraMap K A_K (algebraMap ℂ K c) := by
          rw [← IsScalarTower.algebraMap_apply ℂ K A_K, ← IsScalarTower.algebraMap_apply ℂ A A_K]
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    have hy_eq : y = algebraMap K A_K ((algebraMap B K s)⁻¹) * algebraMap A A_K a := by
      have hsK : algebraMap B K s ≠ 0 := by
        intro h0
        exact (mem_nonZeroDivisors_iff_ne_zero.mp hs)
          ((IsFractionRing.injective B K) (h0.trans (map_zero _).symm))
      have hmul_s : algebraMap K A_K (algebraMap B K s) = algebraMap A A_K (φ s) := by
        change f_K (algebraMap B K s) = algebraMap A A_K (φ s)
        rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
        rfl
      let ms : M_A := ⟨φ s, s, hs, rfl⟩
      have hunit_s : IsUnit (algebraMap A A_K (φ s)) := IsLocalization.map_units A_K ms
      apply hunit_s.mul_right_cancel
      calc y * algebraMap A A_K (φ s) = algebraMap A A_K a := hmk
        _ = algebraMap K A_K (1 : K) * algebraMap A A_K a := by rw [map_one, one_mul]
        _ = algebraMap K A_K ((algebraMap B K s)⁻¹ * algebraMap B K s) * algebraMap A A_K a := by
              rw [inv_mul_cancel₀ hsK]
        _ = (algebraMap K A_K (algebraMap B K s)⁻¹ * algebraMap A A_K a) *
              algebraMap A A_K (φ s) := by
              rw [map_mul, hmul_s]; ring
    rw [hy_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ha_K
  obtain ⟨e', g', hing', hintg'⟩ := exists_integral_inj_algHom_of_fg K A_K
  have he' : e' = dA - dB := by
    have htr_AK : Algebra.trdeg K (FractionRing A_K) = (e' : Cardinal) :=
      trdeg_frac_eq_of_alg_frac_field g' hing' hintg'
    have htr_KL : Algebra.trdeg K L = (e' : Cardinal) := by
      rw [← htr_AK]
      exact le_antisymm
        (trdeg_le_of_injective e_AKL.symm.toAlgHom e_AKL.symm.injective)
        (trdeg_le_of_injective e_AKL.toAlgHom e_AKL.injective)
    have : FaithfulSMul ℂ K :=
      (faithfulSMul_iff_algebraMap_injective ℂ K).mpr (RingHom.injective (algebraMap ℂ K))
    have : FaithfulSMul K L :=
      (faithfulSMul_iff_algebraMap_injective K L).mpr Ψ_KL.toRingHom.injective
    have hadd := lift_trdeg_add_eq ℂ K L
    rw [htrB, htr_KL, htrA] at hadd
    simp only [Cardinal.lift_natCast] at hadd
    have hsum : dB + e' = dA := by
      exact_mod_cast (by simpa [← Nat.cast_add] using hadd)
    omega
  let e := dA - dB
  have hg_ex : ∃ g : MvPolynomial (Fin e) K →ₐ[K] A_K,
      Function.Injective g ∧ g.toRingHom.IsIntegral := by
    refine ⟨g'.comp (MvPolynomial.renameEquiv K (finCongr he'.symm)).toAlgHom,
      hing'.comp (MvPolynomial.renameEquiv K (finCongr he'.symm)).injective, fun y => ?_⟩
    obtain ⟨P, hP_monic, hP_ev⟩ := hintg' y
    let re := MvPolynomial.renameEquiv K (finCongr he')
    refine ⟨P.map re.toRingEquiv.toRingHom, hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (g'.comp (MvPolynomial.renameEquiv K (finCongr he'.symm)).toAlgHom).toRingHom.comp
        re.toRingEquiv.toRingHom = g'.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [re]
      · intro x
        change g' (MvPolynomial.rename (finCongr he'.symm)
          (MvPolynomial.rename (finCongr he') (MvPolynomial.X x))) = g' (MvPolynomial.X x)
        rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
        congr 2
    rwa [hcomp]
  obtain ⟨g, hing, hintg⟩ := hg_ex
  have hX_surj : ∀ i : Fin e,
      ∃ (a : A) (s : B), s ∈ M_B ∧ g (MvPolynomial.X i) * algebraMap A A_K (φ s) =
        algebraMap A A_K a := fun i => by
    obtain ⟨⟨a, _, s, hs, rfl⟩, hmk⟩ := IsLocalization.surj M_A (g (MvPolynomial.X i))
    exact ⟨a, s, hs, hmk⟩
  have hP_int : ∀ t : A, ∃ P : (MvPolynomial (Fin e) K)[X],
      P.Monic ∧ Polynomial.eval₂ g.toRingHom (algebraMap A A_K t) P = 0 :=
    fun t => hintg (algebraMap A A_K t)
  let K_coeffs : Finset K :=
    T.biUnion fun t => (hP_int t).choose.support.biUnion fun n =>
      ((hP_int t).choose.coeff n).support.image fun m => ((hP_int t).choose.coeff n).coeff m
  have hK_frac : ∀ c : K, ∃ (num den : B), den ≠ 0 ∧
      c * algebraMap B K den = algebraMap B K num := fun c => by
    obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective B c
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    have hdenK : algebraMap B K den ≠ 0 := fun h0 =>
      hden0 ((IsFractionRing.injective B K) (h0.trans (map_zero _).symm))
    refine ⟨num, den, hden0, ?_⟩
    rw [← hdiv, div_mul_cancel₀ _ hdenK]
  have hb_spec : ∃ b : B, b ≠ 0 ∧
      (∀ i : Fin e, (hX_surj i).choose_spec.choose ∣ b) ∧
      (∀ c ∈ K_coeffs, (hK_frac c).choose_spec.choose ∣ b) := by
    refine ⟨(∏ i : Fin e, (hX_surj i).choose_spec.choose) *
      (∏ c ∈ K_coeffs.attach, (hK_frac c.1).choose_spec.choose), ?_, ?_, ?_⟩
    · apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro i _
        exact mem_nonZeroDivisors_iff_ne_zero.mp (hX_surj i).choose_spec.choose_spec.1
      · rw [Finset.prod_ne_zero_iff]
        intro c _
        exact (hK_frac c.1).choose_spec.choose_spec.1
    · intro i
      exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun j : Fin e => (hX_surj j).choose_spec.choose)
          (Finset.mem_univ i)) _
    · intro c hc
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun x : {y // y ∈ K_coeffs} =>
          (hK_frac x.1).choose_spec.choose) (Finset.mem_attach K_coeffs ⟨c, hc⟩)) _
  obtain ⟨b, hb0, hX_dvd, hK_dvd⟩ := hb_spec
  let B_b := Localization.Away b
  let A_b := Localization.Away (φ b)
  let φ_b : B_b →ₐ[ℂ] A_b := liftAwayAlgHom φ b
  have hb_unit_K : IsUnit (IsScalarTower.toAlgHom ℂ B K b) := by
    change IsUnit (algebraMap B K b)
    exact Ne.isUnit (fun h0 => hb0 ((IsFractionRing.injective B K) (h0.trans (map_zero _).symm)))
  let ι_B : B_b →ₐ[ℂ] K := IsLocalization.Away.liftAlgHom b hb_unit_K
  have hιB_inj : Function.Injective ι_B := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hsub : ι_B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let r := (IsLocalization.Away.sec b (x - y)).1
    let k := (IsLocalization.Away.sec b (x - y)).2
    have hsec : (x - y) * algebraMap B B_b (b ^ k) = algebraMap B B_b r :=
      IsLocalization.Away.sec_spec b (x - y)
    have hrK : algebraMap B K r = 0 := by
      have h1 := congrArg ι_B hsec
      rw [map_mul, hsub, zero_mul] at h1
      change 0 = ι_B (algebraMap B B_b r) at h1
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    have hr0 : r = 0 := (IsFractionRing.injective B K) (hrK.trans (map_zero _).symm)
    rw [hr0, map_zero] at hsec
    exact (IsLocalization.Away.algebraMap_pow_isUnit (S := B_b) b k).mul_left_eq_zero.mp
      (by simpa [map_pow] using hsec)
  let mb_AK : M_A := ⟨φ b, Submonoid.mem_map.mpr ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb0, rfl⟩⟩
  have hφb_unit_AK : IsUnit (IsScalarTower.toAlgHom ℂ A A_K (φ b)) :=
    IsLocalization.map_units A_K mb_AK
  let ι_A : A_b →ₐ[ℂ] A_K := IsLocalization.Away.liftAlgHom (φ b) hφb_unit_AK
  have hιA_inj : Function.Injective ι_A := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hsub : ι_A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let r := (IsLocalization.Away.sec (φ b) (x - y)).1
    let k := (IsLocalization.Away.sec (φ b) (x - y)).2
    have hsec : (x - y) * algebraMap A A_b ((φ b) ^ k) = algebraMap A A_b r :=
      IsLocalization.Away.sec_spec (φ b) (x - y)
    have hrAK : algebraMap A A_K r = 0 := by
      have h1 := congrArg ι_A hsec
      rw [map_mul, hsub, zero_mul] at h1
      change 0 = ι_A (algebraMap A A_b r) at h1
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    have hr0 : r = 0 := hAAK_inj (hrAK.trans (map_zero _).symm)
    rw [hr0, map_zero] at hsec
    exact (IsLocalization.Away.algebraMap_pow_isUnit (S := A_b) (φ b) k).mul_left_eq_zero.mp
      (by simpa [map_pow] using hsec)
  have hι_compat : ∀ x : B_b, ι_A (φ_b x) = f_K (ι_B x) := by
    intro x
    have hring : ι_A.toRingHom.comp φ_b.toRingHom = f_K.toRingHom.comp ι_B.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers b)
      ext r
      change ι_A (φ_b (algebraMap B B_b r)) = f_K (ι_B (algebraMap B B_b r))
      have hφb_eq : φ_b (algebraMap B B_b r) = algebraMap A A_b (φ r) := by
        dsimp only [φ_b, liftAwayAlgHom]
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        rfl
      have hιB_eq : ι_B (algebraMap B B_b r) = algebraMap B K r := by
        change IsLocalization.Away.lift b hb_unit_K (algebraMap B B_b r) = _
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [hφb_eq, hιB_eq]
      change IsLocalization.Away.lift (φ b) hφb_unit_AK (algebraMap A A_b (φ r)) =
        IsLocalization.lift hfK_units (algebraMap B K r)
      rw [IsLocalization.Away.lift_eq, IsLocalization.lift_eq]
      rfl
    exact RingHom.congr_fun hring x
  have hιB_inv : ι_B (IsLocalization.Away.invSelf b) = (algebraMap B K b)⁻¹ := by
    have h1 := congrArg ι_B (IsLocalization.Away.mul_invSelf (S := B_b) b)
    rw [map_mul, map_one] at h1
    have h2 : ι_B (algebraMap B B_b b) = algebraMap B K b := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have h_coeff_lift : ∀ c ∈ K_coeffs, ∃ c_b : B_b, ι_B c_b = c := by
    intro c hc
    let num := (hK_frac c).choose
    let den := (hK_frac c).choose_spec.choose
    have hden0 : den ≠ 0 := (hK_frac c).choose_spec.choose_spec.1
    have hmul : c * algebraMap B K den = algebraMap B K num :=
      (hK_frac c).choose_spec.choose_spec.2
    obtain ⟨q, hq⟩ := hK_dvd c hc
    refine ⟨algebraMap B B_b num * algebraMap B B_b q * IsLocalization.Away.invSelf b, ?_⟩
    rw [map_mul, map_mul, hιB_inv]
    have hval : ∀ x : B, ι_B (algebraMap B B_b x) = algebraMap B K x := fun x => by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    rw [hval num, hval q]
    have hbK : algebraMap B K b ≠ 0 := fun h0 =>
      hb0 ((IsFractionRing.injective B K) (h0.trans (map_zero _).symm))
    have hdenK : algebraMap B K den ≠ 0 := fun h0 =>
      hden0 ((IsFractionRing.injective B K) (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hdenK
    calc (algebraMap B K num * algebraMap B K q * (algebraMap B K b)⁻¹) * algebraMap B K den
        = algebraMap B K num * ((algebraMap B K den * algebraMap B K q) *
            (algebraMap B K b)⁻¹) := by ring
      _ = algebraMap B K num * (algebraMap B K b * (algebraMap B K b)⁻¹) := by
          rw [← map_mul, ← hq]
      _ = algebraMap B K num := by rw [mul_inv_cancel₀ hbK, mul_one]
      _ = c * algebraMap B K den := hmul.symm
  have hz_ex : ∃ z : Fin e → A_b, ∀ i : Fin e, ι_A (z i) = g (MvPolynomial.X i) := by
    refine ⟨fun i =>
      let a := (hX_surj i).choose
      let q := (hX_dvd i).choose
      algebraMap A A_b a * algebraMap A A_b (φ q) * IsLocalization.Away.invSelf (φ b),
      fun i => ?_⟩
    dsimp only
    let a := (hX_surj i).choose
    have hspec := (hX_surj i).choose_spec.choose_spec.2
    let q := (hX_dvd i).choose
    have hq : b = (hX_surj i).choose_spec.choose * q := (hX_dvd i).choose_spec
    have hval : ∀ r : A, ι_A (algebraMap A A_b r) = algebraMap A A_K r := fun r => by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
    have hunit_φb : IsUnit (algebraMap A A_K (φ b)) := hφb_unit_AK
    apply hunit_φb.mul_right_cancel
    rw [map_mul, map_mul, hval a, hval (φ q)]
    have hmul_inv : ι_A (IsLocalization.Away.invSelf (φ b)) * algebraMap A A_K (φ b) = 1 := by
      have h1 := congrArg ι_A (IsLocalization.Away.mul_invSelf (S := A_b) (φ b))
      rw [map_mul, map_one, hval (φ b), mul_comm] at h1
      exact h1
    calc (algebraMap A A_K a * algebraMap A A_K (φ q) *
            ι_A (IsLocalization.Away.invSelf (φ b))) * algebraMap A A_K (φ b)
        = algebraMap A A_K a * algebraMap A A_K (φ q) *
            (ι_A (IsLocalization.Away.invSelf (φ b)) * algebraMap A A_K (φ b)) := by ring
      _ = algebraMap A A_K a * algebraMap A A_K (φ q) := by rw [hmul_inv, mul_one]
      _ = (g (MvPolynomial.X i) * algebraMap A A_K (φ (hX_surj i).choose_spec.choose)) *
            algebraMap A A_K (φ q) :=
          congrArg (· * algebraMap A A_K (φ q)) hspec.symm
      _ = g (MvPolynomial.X i) * algebraMap A A_K (φ ((hX_surj i).choose_spec.choose * q)) := by
          rw [map_mul φ, map_mul, mul_assoc]
      _ = g (MvPolynomial.X i) * algebraMap A A_K (φ b) := by rw [← hq]
  obtain ⟨z, hz_compat⟩ := hz_ex
  let g_b : MvPolynomial (Fin e) B_b →+* A_b := MvPolynomial.eval₂Hom φ_b.toRingHom z
  have hg_compat : ι_A.toRingHom.comp g_b = g.toRingHom.comp (MvPolynomial.map ι_B.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g_b,
        MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      change ι_A (φ_b x) = g (algebraMap K (MvPolynomial (Fin e) K) (ι_B x))
      rw [g.commutes]
      exact hι_compat x
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g_b,
        MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
      exact hz_compat i
  have hgb_inj : Function.Injective g_b := by
    intro p q hpq
    have h1 : (ι_A.toRingHom.comp g_b) p = (ι_A.toRingHom.comp g_b) q :=
      congrArg ι_A hpq
    rw [hg_compat] at h1
    have h2 : MvPolynomial.map ι_B.toRingHom p = MvPolynomial.map ι_B.toRingHom q := hing h1
    exact MvPolynomial.map_injective _ hιB_inj h2
  have hgb_int : g_b.IsIntegral := by
    let : Algebra (MvPolynomial (Fin e) B_b) A_b := g_b.toAlgebra
    let S_int := integralClosure (MvPolynomial (Fin e) B_b) A_b
    have ht_int : ∀ t ∈ T, algebraMap A A_b t ∈ S_int := by
      intro t ht
      rw [mem_integralClosure_iff]
      let Pt := (hP_int t).choose
      have hPt_monic : Pt.Monic := (hP_int t).choose_spec.1
      have hPt_ev : Polynomial.eval₂ g.toRingHom (algebraMap A A_K t) Pt = 0 :=
        (hP_int t).choose_spec.2
      let liftPoly : MvPolynomial (Fin e) K → MvPolynomial (Fin e) B_b := fun Q =>
        ∑ m ∈ Q.support, MvPolynomial.monomial m
          (if h : Q.coeff m ∈ K_coeffs then (h_coeff_lift _ h).choose else 0)
      have hliftPoly : ∀ n ∈ Pt.support,
          MvPolynomial.map ι_B.toRingHom (liftPoly (Pt.coeff n)) = Pt.coeff n := by
        intro n hn
        dsimp [liftPoly]
        rw [map_sum]
        conv_rhs => rw [MvPolynomial.as_sum (Pt.coeff n)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.map_monomial]
        have hmK : (Pt.coeff n).coeff m ∈ K_coeffs := by
          refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨n, hn, ?_⟩⟩
          exact Finset.mem_image_of_mem _ hm
        split_ifs
        exact congrArg (MvPolynomial.monomial m) (h_coeff_lift _ hmK).choose_spec
      let N := Pt.natDegree
      let Pt_b : (MvPolynomial (Fin e) B_b)[X] :=
        (∑ n ∈ Pt.support.erase N, Polynomial.monomial n (liftPoly (Pt.coeff n))) +
          Polynomial.X ^ N
      have hdeg_lt : (∑ n ∈ Pt.support.erase N,
          Polynomial.monomial n (liftPoly (Pt.coeff n))).degree < (N : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun n hn => ?_
        have hn_mem : n ∈ Pt.support := Finset.mem_of_mem_erase hn
        have hn_ne : n ≠ N := Finset.ne_of_mem_erase hn
        have hn_le : n ≤ N := Polynomial.le_natDegree_of_mem_supp _ hn_mem
        have hn_lt : n < N := lt_of_le_of_ne hn_le hn_ne
        exact (Polynomial.degree_monomial_le n _).trans_lt (WithBot.coe_lt_coe.mpr hn_lt)
      have hPt_b_monic : Pt_b.Monic := by
        dsimp [Pt_b]
        rw [add_comm]
        exact Polynomial.monic_X_pow_add hdeg_lt
      have hPt_b_map : Pt_b.map (MvPolynomial.map ι_B.toRingHom) = Pt := by
        dsimp [Pt_b]
        rw [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
        trans (∑ n ∈ Pt.support.erase N, Polynomial.monomial n (Pt.coeff n)) + Polynomial.X ^ N
        · congr 1
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Polynomial.map_monomial]
          exact congrArg (Polynomial.monomial n) (hliftPoly n (Finset.mem_of_mem_erase hn))
        · by_cases hN : N ∈ Pt.support
          · have hlead : Polynomial.X ^ N = Polynomial.monomial N (Pt.coeff N) := by
              rw [show Pt.coeff N = 1 from hPt_monic.coeff_natDegree,
                ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
            rw [hlead, Finset.sum_erase_add _ _ hN]
            exact Pt.as_sum_support.symm
          · have hN0 : Pt.coeff N = 0 := Polynomial.notMem_support_iff.mp hN
            have h10 : (1 : MvPolynomial (Fin e) K) = 0 := by rw [← hPt_monic.coeff_natDegree, hN0]
            exact absurd h10 one_ne_zero
      refine ⟨Pt_b, hPt_b_monic, ?_⟩
      apply hιA_inj
      rw [map_zero]
      have hval_eval : ι_A (Polynomial.eval₂ g_b (algebraMap A A_b t) Pt_b) =
          Polynomial.eval₂ g.toRingHom (algebraMap A A_K t) Pt := by
        have hhom := Polynomial.hom_eval₂ Pt_b g_b ι_A.toRingHom (algebraMap A A_b t)
        change ι_A.toRingHom (Polynomial.eval₂ g_b (algebraMap A A_b t) Pt_b) = _
        rw [hhom, hg_compat, ← Polynomial.eval₂_map, hPt_b_map]
        have ht_AK : ι_A.toRingHom (algebraMap A A_b t) = algebraMap A A_K t := by
          change ι_A (algebraMap A A_b t) = algebraMap A A_K t
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
        rw [ht_AK]
      change ι_A (Polynomial.eval₂ g_b (algebraMap A A_b t) Pt_b) = 0
      rw [hval_eval, hPt_ev]
    have ha_int : ∀ a : A, algebraMap A A_b a ∈ S_int := by
      intro a
      have ha_adj : a ∈ Algebra.adjoin ℂ (T : Set A) := by simp [hT]
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_adj
      · intro t ht; exact ht_int t ht
      · intro c
        have hc_eq : algebraMap A A_b (algebraMap ℂ A c) =
            algebraMap (MvPolynomial (Fin e) B_b) A_b (MvPolynomial.C (algebraMap ℂ B_b c)) := by
          change algebraMap A A_b (algebraMap ℂ A c) = g_b (MvPolynomial.C (algebraMap ℂ B_b c))
          rw [MvPolynomial.eval₂Hom_C]
          change _ = φ_b (algebraMap ℂ B_b c)
          rw [φ_b.commutes, ← IsScalarTower.algebraMap_apply ℂ A A_b]
        rw [hc_eq]
        exact algebraMap_mem _ _
      · intro x y _ _ hx hy; rw [map_add]; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy; rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    have hinv_int : IsLocalization.Away.invSelf (φ b) ∈ S_int := by
      have hinv_eq : IsLocalization.Away.invSelf (φ b) =
          algebraMap (MvPolynomial (Fin e) B_b) A_b
            (MvPolynomial.C (IsLocalization.Away.invSelf b)) := by
        change IsLocalization.Away.invSelf (φ b) =
          g_b (MvPolynomial.C (IsLocalization.Away.invSelf b))
        rw [MvPolynomial.eval₂Hom_C]
        have hunit_φb : IsUnit (algebraMap A A_b (φ b)) :=
          IsLocalization.Away.algebraMap_isUnit (φ b)
        apply hunit_φb.mul_left_cancel
        rw [IsLocalization.Away.mul_invSelf]
        have h1 : algebraMap A A_b (φ b) = φ_b.toRingHom (algebraMap B B_b b) := by
          change algebraMap A A_b (φ b) = liftAwayAlgHom φ b (algebraMap B B_b b)
          rw [liftAwayAlgHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          rfl
        rw [h1, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [hinv_eq]
      exact algebraMap_mem _ _
    intro y
    change y ∈ S_int
    let a := (IsLocalization.Away.sec (φ b) y).1
    let k := (IsLocalization.Away.sec (φ b) y).2
    have hy_eq : y = algebraMap A A_b a * (IsLocalization.Away.invSelf (φ b)) ^ k := by
      calc y = y * (algebraMap A A_b (φ b) * IsLocalization.Away.invSelf (φ b)) ^ k := by
            rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        _ = (y * algebraMap A A_b ((φ b) ^ k)) * (IsLocalization.Away.invSelf (φ b)) ^ k := by
            rw [mul_pow, ← map_pow, mul_assoc]
        _ = algebraMap A A_b a * (IsLocalization.Away.invSelf (φ b)) ^ k := by
            rw [IsLocalization.Away.sec_spec (φ b) y]
    rw [hy_eq]
    exact Subalgebra.mul_mem _ (ha_int a) (Subalgebra.pow_mem _ hinv_int k)
  exact ⟨b, z, hb0, hgb_inj, hgb_int⟩

private lemma fibreDim_le_of_generic_integral {B A : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (φ : B →ₐ[ℂ] A)
    (hinj : Function.Injective φ) {dB dA : ℕ}
    (hdB : ringKrullDim B = (dB : WithBot ℕ∞))
    (hdA : ringKrullDim A = (dA : WithBot ℕ∞))
    (b : B) (hb0 : b ≠ 0) (z : Fin (dA - dB) → Localization.Away (φ b))
    (hgb_inj : Function.Injective (MvPolynomial.eval₂Hom (liftAwayAlgHom φ b).toRingHom z))
    (hgb_int : (MvPolynomial.eval₂Hom (liftAwayAlgHom φ b).toRingHom z).IsIntegral) :
    ∀ 𝔭 : Ideal B, 𝔭.IsMaximal → b ∉ 𝔭 →
      𝔭.map φ.toRingHom ≠ ⊤ ∧
      ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) = ((dA - dB : ℕ) : WithBot ℕ∞) := by
  intro 𝔭 h𝔭 hbp
  have : 𝔭.IsMaximal := h𝔭
  let e := dA - dB
  let B_b := Localization.Away b
  let A_b := Localization.Away (φ b)
  let φ_b : B_b →ₐ[ℂ] A_b := liftAwayAlgHom φ b
  let g_b : MvPolynomial (Fin e) B_b →+* A_b := MvPolynomial.eval₂Hom φ_b.toRingHom z
  let 𝔭_b : Ideal B_b := 𝔭.map (algebraMap B B_b)
  have hdisj_B : Disjoint (Submonoid.powers b : Set B) (𝔭 : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    dsimp only at hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero] at hmem
      exact h𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
    · exact hbp (h𝔭.isPrime.mem_of_pow_mem k hmem)
  have h𝔭b_prime : 𝔭_b.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b) B_b 𝔭 h𝔭.isPrime hdisj_B
  have hFieldB : IsField (B ⧸ 𝔭) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔭).mp h𝔭
  have hmk_b_ne : Ideal.Quotient.mk 𝔭 b ≠ 0 := fun h0 =>
    hbp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨c, hc⟩ := hFieldB.mul_inv_cancel hmk_b_ne
  obtain ⟨cB, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hunit_B : IsUnit (Ideal.Quotient.mk 𝔭 b) :=
    ⟨⟨Ideal.Quotient.mk 𝔭 b, Ideal.Quotient.mk 𝔭 cB, hc, mul_comm _ _ |>.trans hc⟩, rfl⟩
  obtain ⟨e_B⟩ := ringEquiv_quotient_away_of_isUnit b 𝔭 hunit_B
  have hFieldBb : IsField (B_b ⧸ 𝔭_b) :=
    { exists_pair_ne :=
        let ⟨x, y, hxy⟩ := hFieldB.exists_pair_ne
        ⟨e_B.symm x, e_B.symm y, fun h => hxy (e_B.symm.injective h)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        obtain ⟨y, hy⟩ := hFieldB.mul_inv_cancel
          (fun h0 => hx (e_B.injective (h0.trans (map_zero e_B).symm)))
        exact ⟨e_B.symm y, e_B.injective (by simp [hy])⟩ }
  have h1cb : 1 - cB * b ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, mul_comm, hc, sub_self]
  have h1_map : 1 - φ cB * φ b ∈ 𝔭.map φ.toRingHom := by
    have h1 := Ideal.mem_map_of_mem φ.toRingHom h1cb
    rwa [map_sub, map_one, map_mul] at h1
  have hunit_A : IsUnit (Ideal.Quotient.mk (𝔭.map φ.toRingHom) (φ b)) := by
    refine ⟨⟨Ideal.Quotient.mk (𝔭.map φ.toRingHom) (φ b),
      Ideal.Quotient.mk (𝔭.map φ.toRingHom) (φ cB), ?_, ?_⟩, rfl⟩
    · rw [← map_mul, mul_comm (φ b), ← sub_eq_zero,
        ← map_one (Ideal.Quotient.mk (𝔭.map φ.toRingHom)),
        ← map_sub, ← neg_sub (1 : A), map_neg, neg_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h1_map
    · rw [← map_mul, ← sub_eq_zero,
        ← map_one (Ideal.Quotient.mk (𝔭.map φ.toRingHom)),
        ← map_sub, ← neg_sub (1 : A), map_neg, neg_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h1_map
  obtain ⟨e_A⟩ := ringEquiv_quotient_away_of_isUnit (φ b) (𝔭.map φ.toRingHom) hunit_A
  have hmap_Ab_eq : (𝔭.map φ.toRingHom).map (algebraMap A A_b) = 𝔭_b.map φ_b.toRingHom := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    change algebraMap A A_b (φ x) = liftAwayAlgHom φ b (algebraMap B B_b x)
    rw [liftAwayAlgHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  let I_Ab := 𝔭_b.map φ_b.toRingHom
  let 𝔭_e : Ideal (MvPolynomial (Fin e) B_b) := 𝔭_b.map MvPolynomial.C
  obtain ⟨e_mv⟩ := mvPoly_quotient_map_C_equiv e 𝔭_b
  have : IsDomain (B_b ⧸ 𝔭_b) := Ideal.Quotient.isDomain 𝔭_b
  have h𝔭e_prime : 𝔭_e.IsPrime := by
    have : IsDomain (MvPolynomial (Fin e) (B_b ⧸ 𝔭_b)) := inferInstance
    have : IsDomain (MvPolynomial (Fin e) B_b ⧸ 𝔭_e) :=
      Function.Injective.isDomain e_mv.toRingHom e_mv.injective
    exact (Ideal.Quotient.isDomain_iff_prime 𝔭_e).mp this
  let : Algebra (MvPolynomial (Fin e) B_b) A_b := g_b.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin e) B_b) A_b := ⟨hgb_int⟩
  have hAb_sub_le : Submonoid.powers (φ b) ≤ nonZeroDivisors A := by
    rintro _ ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero k fun h0 => hb0 (hinj (h0.trans (map_zero φ).symm))
  have : IsDomain A_b := IsLocalization.isDomain_localization hAb_sub_le
  have hbot_under : (⊥ : Ideal A_b).under (MvPolynomial (Fin e) B_b) ≤ 𝔭_e := by
    intro f hf
    have hf0 : g_b f = 0 := hf
    exact (hgb_inj (hf0.trans (map_zero g_b).symm)) ▸ 𝔭_e.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔭_e (⊥ : Ideal A_b) hbot_under
  have hIAb_le_Q : I_Ab ≤ Q := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : MvPolynomial.C x ∈ 𝔭_e := Ideal.mem_map_of_mem MvPolynomial.C hx
    rw [← hQ_over] at hx'
    change g_b (MvPolynomial.C x) ∈ Q at hx'
    rwa [MvPolynomial.eval₂Hom_C] at hx'
  have hIAb_ne_top : I_Ab ≠ ⊤ := fun htop =>
    hQ_prime.ne_top (top_unique (htop ▸ hIAb_le_Q))
  have h𝔭_ne_top : 𝔭.map φ.toRingHom ≠ ⊤ := fun htop =>
    hIAb_ne_top (by
      change 𝔭_b.map φ_b.toRingHom = ⊤
      rw [← hmap_Ab_eq, htop, Ideal.map_top])
  have h𝔭e_le_IAb : 𝔭_e ≤ I_Ab.comap g_b := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change g_b (MvPolynomial.C x) ∈ I_Ab
    rw [MvPolynomial.eval₂Hom_C]
    exact Ideal.mem_map_of_mem _ hx
  let g_bar : MvPolynomial (Fin e) B_b ⧸ 𝔭_e →+* A_b ⧸ I_Ab :=
    Ideal.quotientMap I_Ab g_b h𝔭e_le_IAb
  have hg_bar_int : ∀ y : A_b ⧸ I_Ab, ∃ P : (MvPolynomial (Fin e) B_b ⧸ 𝔭_e)[X],
      P.Monic ∧ Polynomial.eval₂ g_bar y P = 0 := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP_monic, hP_ev⟩ := hgb_int a
    refine ⟨P.map (Ideal.Quotient.mk 𝔭_e), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g_bar.comp (Ideal.Quotient.mk 𝔭_e) = (Ideal.Quotient.mk I_Ab).comp g_b :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂ P g_b (Ideal.Quotient.mk I_Ab), hP_ev, map_zero]
  let : Algebra (MvPolynomial (Fin e) B_b ⧸ 𝔭_e) (A_b ⧸ I_Ab) := g_bar.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin e) B_b ⧸ 𝔭_e) (A_b ⧸ I_Ab) := ⟨hg_bar_int⟩
  have hdim_le1 : ringKrullDim (A_b ⧸ I_Ab) ≤ ringKrullDim (MvPolynomial (Fin e) B_b ⧸ 𝔭_e) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g_bar)
      (fun P Q h => Ideal.IsIntegral.under_lt_under
        (R := MvPolynomial (Fin e) B_b ⧸ 𝔭_e) (I := P.asIdeal) (J := Q.asIdeal) h)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have : IsNoetherianRing (B ⧸ 𝔭) := Ideal.Quotient.isNoetherianRing 𝔭
  have : IsNoetherianRing (B_b ⧸ 𝔭_b) := isNoetherianRing_of_ringEquiv (B ⧸ 𝔭) e_B.symm
  have hdim_mv : ringKrullDim (MvPolynomial (Fin e) B_b ⧸ 𝔭_e) = (e : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e_mv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField hFieldBb, Nat.card_fin, zero_add]
  have hdim_A_eq : ringKrullDim (A_b ⧸ I_Ab) = ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) := by
    have h1 : ringKrullDim (A_b ⧸ (𝔭.map φ.toRingHom).map (algebraMap A A_b)) =
        ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) :=
      ringKrullDim_eq_of_ringEquiv e_A
    rwa [hmap_Ab_eq] at h1
  have hdim_upper : ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) ≤ ((e : ℕ) : WithBot ℕ∞) := by
    rw [← hdim_A_eq]
    exact hdim_le1.trans_eq hdim_mv
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (𝔭.map φ.toRingHom) h𝔭_ne_top
  have : M.IsPrime := hM_max.isPrime
  obtain ⟨R₀, hR₀_min, _⟩ := Ideal.exists_minimalPrimes_le hM_le
  have hdim_ge_R₀ : ((e : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ R₀) :=
    fibreDim_ge_of_dominant φ hinj hdB hdA 𝔭 hR₀_min
  let q_surj : A ⧸ 𝔭.map φ.toRingHom →+* A ⧸ R₀ :=
    Ideal.quotientMap R₀ (RingHom.id A) (by simpa using hR₀_min.1.2)
  have hq_surj : Function.Surjective q_surj :=
    Ideal.quotientMap_surjective Function.surjective_id
  have hdim_R₀_le : ringKrullDim (A ⧸ R₀) ≤ ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap q_surj)
      (RingHom.strictMono_comap_of_surjective hq_surj)
  have hdim_lower : ((e : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) :=
    hdim_ge_R₀.trans hdim_R₀_le
  exact ⟨h𝔭_ne_top, le_antisymm hdim_upper hdim_lower⟩

theorem fibreDim_le_generic_of_dominant {B A : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (φ : B →ₐ[ℂ] A)
    (hinj : Function.Injective φ) {dB dA : ℕ}
    (hdB : ringKrullDim B = (dB : WithBot ℕ∞))
    (hdA : ringKrullDim A = (dA : WithBot ℕ∞)) :
    ∃ b : B, b ≠ 0 ∧ ∀ 𝔭 : Ideal B, 𝔭.IsMaximal → b ∉ 𝔭 →
      𝔭.map φ.toRingHom ≠ ⊤ ∧
      ringKrullDim (A ⧸ 𝔭.map φ.toRingHom) = ((dA - dB : ℕ) : WithBot ℕ∞) := by
  obtain ⟨b, z, hb0, hgb_inj, hgb_int⟩ := exists_away_noether_norm φ hinj hdB hdA
  exact ⟨b, hb0, fibreDim_le_of_generic_integral φ hinj hdB hdA b hb0 z hgb_inj hgb_int⟩

/-! ### 3. Core (d): linear projection from an external point -/

/-- Standard-library theorem discharging `Catlin.Cited.projectiveGeneric_core_d`:
for `p₀ ∉ Y` and `π : ℂⁿ →ₗ[ℂ] ℂ^{n-1}` with `ker π = p₀.submodule`, `projOfSet (pi '' affineCone Y)`
is a projective algebraic set of projective dimension `≤ projDimWithBot Y`. -/
theorem projectiveGeneric_core_d_std {n : ℕ} {Y : Set (ProjCn n)}
    (hY : IsProjectiveAlgebraicSet Y) {p₀ : ProjCn n} (hp₀ : p₀ ∉ Y)
    (π : Cn n →ₗ[ℂ] Cn (n - 1)) (hker : LinearMap.ker π = p₀.submodule) :
    IsProjectiveAlgebraicSet (projOfSet (π '' affineCone Y)) ∧
      projDimWithBot (projOfSet (π '' affineCone Y)) ≤ projDimWithBot Y := by
  have hW_alg : IsProjectiveAlgebraicSet (projOfSet (π '' affineCone Y)) :=
    isProjectiveAlgebraicSet_projFromPoint hY hp₀ π hker
  refine ⟨hW_alg, ?_⟩
  let W := projOfSet (π '' affineCone Y)
  by_cases hY_ne : Y.Nonempty
  · rw [projDimWithBot_eq_algebraic_dim hW_alg, projDimWithBot_eq_algebraic_dim hY]
    let S_W := {k : WithBot ℕ | ∃ Q ∈ (coneVanishingIdeal W).minimalPrimes,
      ∃ d : ℕ, 1 ≤ d ∧ ringKrullDim (MvPolynomial (Fin (n - 1)) ℂ ⧸ Q) = (d : WithBot ℕ∞) ∧
        k = ((d - 1 : ℕ) : WithBot ℕ)}
    let S_Y := {k : WithBot ℕ | ∃ P ∈ (coneVanishingIdeal Y).minimalPrimes,
      ∃ d : ℕ, 1 ≤ d ∧ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) = (d : WithBot ℕ∞) ∧
        k = ((d - 1 : ℕ) : WithBot ℕ)}
    change sSup S_W ≤ sSup S_Y
    by_cases hSW_ne : S_W.Nonempty
    · have hSY_bdd : BddAbove S_Y := ⟨(n : WithBot ℕ), by
        rintro _ ⟨P, hP, d, _, hd, rfl⟩
        have : P.IsPrime := hP.1.1
        have hdim_le : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) ≤
            ringKrullDim (MvPolynomial (Fin n) ℂ) :=
          Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P))
            (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
        rw [hd, ringKrullDim_mvPoly_fin n] at hdim_le
        have hdn : d ≤ n := by exact_mod_cast hdim_le
        exact_mod_cast (by omega : d - 1 ≤ n)⟩
      refine csSup_le' ?_
      rintro k ⟨Q, hQ, dQ, hdQ1, hdQ, rfl⟩
      have hQ_prime : Q.IsPrime := hQ.1.1
      have hpi_cone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ π '' affineCone Y, c • z ∈ π '' affineCone Y := by
        rintro c hc0 _ ⟨v, hv, rfl⟩
        exact ⟨c • v, (affineCone_smul_iff Y hc0 v).mpr hv, map_smul π c v⟩
      have h0_not_mem : (0 : Cn (n - 1)) ∉ π '' affineCone Y := by
        rintro ⟨v, ⟨hv0, hvY⟩, hpi_v⟩
        have hv_ker : v ∈ p₀.submodule := by
          rw [← hker, LinearMap.mem_ker]
          exact hpi_v
        have hv_eq : ProjCn.mk v hv0 = p₀ := (ProjCn.mem_submodule_iff hv0).mpr hv_ker
        exact hp₀ (hv_eq ▸ (by simpa using hvY))
      have hXW_eq : insert (0 : Cn (n - 1)) (affineCone W) =
          π '' insert (0 : Cn n) (affineCone Y) := by
        have hcone_W : affineCone W = (π '' affineCone Y) \ {(0 : Cn (n - 1))} :=
          affineCone_projOfSet_of_cone hpi_cone
        have hsdiff : (π '' affineCone Y) \ {(0 : Cn (n - 1))} = π '' affineCone Y :=
          Set.sdiff_singleton_eq_self h0_not_mem
        rw [hcone_W, hsdiff, Set.image_insert_eq, map_zero]
      let L : Fin (n - 1) → MvPolynomial (Fin n) ℂ := fun j =>
        ∑ i : Fin n, MvPolynomial.C ((π (Cn.e i)) j) * MvPolynomial.X i
      let πStar : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
        MvPolynomial.aeval L
      have hL_eval : ∀ (z : Cn n) (j : Fin (n - 1)),
          MvPolynomial.eval (fun i => z i) (L j) = (π z) j := by
        intro z j
        have hz : z = ∑ i : Fin n, z i • Cn.e i := by
          apply Cn.ext
          intro k
          simp [Cn.e]
          rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb.symm]) (by simp)]
          simp
        have hpiz : (π z) j = ∑ i : Fin n, z i * (π (Cn.e i)) j := by
          conv_lhs => rw [hz, map_sum]
          simp
        rw [hpiz]
        simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hπStar_eval : ∀ (z : Cn n) (f : MvPolynomial (Fin (n - 1)) ℂ),
          MvPolynomial.eval (fun i => z i) (πStar f) = MvPolynomial.eval (fun j => (π z) j) f := by
        intro z f
        induction f using MvPolynomial.induction_on with
        | C c =>
          change MvPolynomial.eval (fun i => z i) (πStar (algebraMap ℂ _ c)) = _
          rw [πStar.commutes]
          simp
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f j ihf =>
          simp only [map_mul, ihf, πStar, MvPolynomial.aeval_X, MvPolynomial.eval_X]
          rw [hL_eval z j]
      have hcomap_eq : coneVanishingIdeal W = (coneVanishingIdeal Y).comap πStar.toRingHom := by
        ext f
        unfold coneVanishingIdeal affineVanishingIdeal
        rw [Ideal.mem_comap]
        change f ∈ MvPolynomial.vanishingIdeal ℂ _ ↔
          πStar f ∈ MvPolynomial.vanishingIdeal ℂ _
        rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
        constructor
        · intro hf x hx
          have hmem : π (Cn.mk x) ∈ insert (0 : Cn (n - 1)) (affineCone W) := by
            rw [hXW_eq]
            exact Set.mem_image_of_mem π hx
          have hfx := hf (fun j => (π (Cn.mk x)) j) (by simpa using hmem)
          simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
            hπStar_eval] using hfx
        · intro hf w hw
          have hw' : Cn.mk w ∈ insert (0 : Cn (n - 1)) (affineCone W) := hw
          rw [hXW_eq] at hw'
          obtain ⟨z, hz, hpi_z⟩ := hw'
          have hfz := hf (fun i => z i) (by simpa using hz)
          have hweq : w = fun j => (π z) j := by
            ext j
            have := congrArg (fun u : Cn (n - 1) => u j) hpi_z
            exact this.symm
          rw [hweq]
          simpa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
            hπStar_eval] using hfz
      have hIY_rad : coneVanishingIdeal Y = sInf (coneVanishingIdeal Y).minimalPrimes := by
        rw [Ideal.sInf_minimalPrimes]
        symm
        apply le_antisymm _ Ideal.le_radical
        intro f ⟨m, hm⟩
        unfold coneVanishingIdeal affineVanishingIdeal at hm ⊢
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hm ⊢
        intro x hx
        have hxm := hm x hx
        rw [map_pow, pow_eq_zero_iff'] at hxm
        exact hxm.1
      let minY := (coneVanishingIdeal Y).minimalPrimes
      have hminY_fin : minY.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
      have hinf_le : hminY_fin.toFinset.inf (fun P => P.comap πStar.toRingHom) ≤ Q := by
        refine le_trans (fun f hf => ?_) hQ.1.2
        rw [hcomap_eq, Ideal.mem_comap]
        change πStar f ∈ coneVanishingIdeal Y
        rw [hIY_rad, Ideal.mem_sInf]
        intro P hP
        have hP_fin : P ∈ hminY_fin.toFinset := hminY_fin.mem_toFinset.mpr hP
        exact (Finset.inf_le hP_fin : _ ≤ P.comap πStar.toRingHom) hf
      obtain ⟨P, hP_fin, hP_le⟩ := hQ_prime.inf_le'.mp hinf_le
      have hP : P ∈ (coneVanishingIdeal Y).minimalPrimes := hminY_fin.mem_toFinset.mp hP_fin
      have hP_prime : P.IsPrime := hP.1.1
      have hP_comap_prime : (P.comap πStar.toRingHom).IsPrime := hP_prime.comap _
      have hW_le_comap : coneVanishingIdeal W ≤ P.comap πStar.toRingHom := by
        rw [hcomap_eq]
        exact Ideal.comap_mono hP.1.2
      have hQ_eq : Q = P.comap πStar.toRingHom :=
        le_antisymm (hQ.2 ⟨hP_comap_prime, hW_le_comap⟩ hP_le) hP_le
      let ψ : MvPolynomial (Fin (n - 1)) ℂ ⧸ Q →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ P :=
        Ideal.quotientMapₐ P πStar (le_of_eq hQ_eq)
      have hψ_inj : Function.Injective ψ :=
        Ideal.quotientMap_injective' (H := le_of_eq hQ_eq) (le_of_eq hQ_eq.symm)
      have : IsDomain (MvPolynomial (Fin (n - 1)) ℂ ⧸ Q) := Ideal.Quotient.isDomain Q
      have : IsDomain (MvPolynomial (Fin n) ℂ ⧸ P) := Ideal.Quotient.isDomain P
      obtain ⟨dQ', hdQ', htrQ⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin (n - 1)) ℂ ⧸ Q)
      obtain ⟨dP, hdP, htrP⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P)
      have hdQ_eq : dQ' = dQ := by
        rw [hdQ'] at hdQ
        exact_mod_cast hdQ
      rw [hdQ_eq] at htrQ
      let g : (MvPolynomial (Fin (n - 1)) ℂ ⧸ Q) →ₐ[ℂ]
          FractionRing (MvPolynomial (Fin n) ℂ ⧸ P) :=
        (IsScalarTower.toAlgHom ℂ _ _).comp ψ
      have hg_inj : Function.Injective g :=
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ ⧸ P) _).comp hψ_inj
      let Ψ : FractionRing (MvPolynomial (Fin (n - 1)) ℂ ⧸ Q) →ₐ[ℂ]
          FractionRing (MvPolynomial (Fin n) ℂ ⧸ P) :=
        IsFractionRing.liftAlgHom hg_inj
      have htr_le : (dQ : Cardinal) ≤ (dP : Cardinal) := by
        rw [← htrQ, ← htrP]
        exact trdeg_le_of_injective Ψ Ψ.toRingHom.injective
      have hd_le : dQ ≤ dP := Nat.cast_le.mp htr_le
      have hdP1 : 1 ≤ dP := le_trans hdQ1 hd_le
      have hk_le : ((dQ - 1 : ℕ) : WithBot ℕ) ≤ ((dP - 1 : ℕ) : WithBot ℕ) := by
        exact_mod_cast (by omega : dQ - 1 ≤ dP - 1)
      exact le_trans hk_le (le_csSup hSY_bdd ⟨P, hP, dP, hdP1, hdP, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hSW_ne, csSup_empty]
      exact bot_le
  · rw [Set.not_nonempty_iff_eq_empty] at hY_ne
    subst hY_ne
    have hemp : projOfSet (π '' affineCone (∅ : Set (ProjCn n))) = ∅ := by
      ext y
      simp [projOfSet, affineCone]
    change projDimWithBot (projOfSet (π '' affineCone (∅ : Set (ProjCn n)))) ≤
      projDimWithBot (∅ : Set (ProjCn n))
    rw [hemp, projDimWithBot_empty]
    exact bot_le

end Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq

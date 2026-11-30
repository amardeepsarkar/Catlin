import Catlin.Standard.AnalyticGeometry.Remmert.RemmertImageAnalytic
import Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
import Catlin.Standard.AnalyticGeometry.Germs.DimDrop

/-!
# Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity

Dimension and pure-dimension preservation under proper finite projections `projFirst q : X → U'`,
assembling the full analytic core `Catlin.Cited.finiteMapImage_core_remmert`.

Supporting infrastructure for `pf-p10-remmert-dimPurity` and `rm-finiteMapImage_core_remmert`.

## Main declarations

* `dimWithBot_finset_sup`: dimension of a finite union of analytic germs equals the supremum of
  their dimensions.
* `dimWithBot_comap_embedHoloGermUp_eq`: dimension preservation for contraction of a prime ideal
  `p` along `embedHoloGermUp hqn` when `Z(p) ⊓ L_q = {0}`.
* `remmert_germ_dim_eq_sup_fibre`: local fibre supremum formula
  `dim_{w₀} (π '' X) = sup_{x ∈ X ∩ π⁻¹(w₀)} dim_x X`.
* `remmert_setDimWithBot_eq`, `remmert_isPureDimSet`: global set-dimension and pure-dimension
  preservation.
* `finiteMapImage_core_remmert_std` (target of `pf-p10-remmert-dimPurity` and
  `rm-finiteMapImage_core_remmert`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.FiniteMapImage
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Germs.DimDrop
open Catlin.Standard.AnalyticGeometry.Cover.PrimeCover
open Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit
open Catlin.Standard.AnalyticGeometry.Remmert.RemmertImageAnalytic

namespace Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity

/-! ### Private germ, CLE, and finite-module helpers -/

private theorem repFn_eventually_zero {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn

private theorem repFn_eventually_embedUp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_eventually_coord {n : ℕ} (k : Fin n) :
    (coordGerm n k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z k :=
  Filter.Germ.coe_eq.mp (coordGerm n k).coe_repFn

private theorem embedHoloGermUp_self (q : ℕ) (g : HoloGerm q) :
    embedHoloGermUp (le_refl q) g = g := by
  ext1
  rw [← g.coe_repFn]
  change (↑(fun z : Cn q => g.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑g.repFn
  simp_rw [projFirst_self]

private theorem embedHoloGermUp_coordGerm {n q : ℕ} (hqn : q ≤ n) (j : Fin q) :
    embedHoloGermUp hqn (coordGerm q j) = coordGerm n ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ := by
  ext1
  have h1 := repFn_eventually_embedUp hqn (coordGerm q j)
  have h2 := repFn_eventually_coord (n := q) j
  have h3 := repFn_eventually_coord (n := n) ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
  have ht : Filter.Tendsto (projFirst q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
    simpa using (projFirst q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  rw [← (embedHoloGermUp hqn (coordGerm q j)).coe_repFn,
    ← (coordGerm n ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩).coe_repFn, Filter.Germ.coe_eq]
  filter_upwards [h1, ht.eventually h2, h3] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3]
  simp [projFirst, lt_of_lt_of_le j.isLt hqn]

private theorem mapCLE_inf {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V₁ V₂ : SetGerm0 n) :
    SetGerm.mapCLE A (V₁ ⊓ V₂) = SetGerm.mapCLE A V₁ ⊓ SetGerm.mapCLE A V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.ofSet (A '' (X₁ ∩ X₂)) =
        SetGerm.ofSet (A '' X₁) ⊓ SetGerm.ofSet (A '' X₂)
      rw [← SetGerm.ofSet_inter, Set.image_inter A.injective]

private theorem image_blockCLE_coordKernelLq {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q) :
    (blockCLE hqn A) '' (coordKernelLq n q : Set (Cn n)) = (coordKernelLq n q : Set (Cn n)) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change projFirst q (blockCLE hqn A z) = 0
    rw [projFirst_blockCLE hqn A z]
    have hz0 : projFirst q z = 0 := hz
    rw [hz0, map_zero]
  · intro hw
    refine ⟨(blockCLE hqn A).symm w, ?_, (blockCLE hqn A).apply_symm_apply w⟩
    change projFirst q ((blockCLE hqn A).symm w) = 0
    rw [blockCLE_symm hqn A, projFirst_blockCLE hqn A.symm w]
    have hw0 : projFirst q w = 0 := hw
    rw [hw0, map_zero]

private theorem dimWithBot_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).dimWithBot = V.dimWithBot := by
  have hLB : IsLocalBiholo n Set.univ Set.univ 0 0 (A : Cn n → Cn n) (A.symm : Cn n → Cn n) :=
    { isOpen_left := isOpen_univ
      isOpen_right := isOpen_univ
      mem_left := Set.mem_univ 0
      mem_right := Set.mem_univ 0
      holo_fwd := A.differentiable.differentiableOn
      holo_bwd := A.symm.differentiable.differentiableOn
      map_pt := map_zero A
      inv_pt := map_zero A.symm
      left_inv := Filter.Eventually.of_forall fun z => A.symm_apply_apply z
      right_inv := Filter.Eventually.of_forall fun z => A.apply_symm_apply z }
  induction V using Quotient.inductionOn' with
  | h X =>
    have hcomap_eq : comapGerm (A.symm : Cn n → Cn n) hLB.continuousAt_bwd hLB.inv_pt
        (SetGerm.ofSet X) = SetGerm.mapCLE A (SetGerm.ofSet X) := by
      rw [comapGerm_ofSet]
      change SetGerm.ofSet (A.symm ⁻¹' X) = SetGerm.ofSet (A '' X)
      congr 1
      ext w
      exact ⟨fun hw => ⟨A.symm w, hw, A.apply_symm_apply w⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    change (SetGerm.mapCLE A (SetGerm.ofSet X)).dimWithBot = (SetGerm.ofSet X).dimWithBot
    rw [← hcomap_eq, dimWithBot_comapGerm hLB]

private theorem module_finite_trans_embedHoloGermUp {d q n : ℕ} (hdq : d ≤ q) (hqn : q ≤ n)
    {p' : Ideal (HoloGerm n)} {q_p' : Ideal (HoloGerm q)}
    (hq_p'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom)
    (hfin_dq : let _ : Algebra (HoloGerm d) (HoloGerm q ⧸ q_p') :=
      ((Ideal.Quotient.mk q_p').comp (embedHoloGermUp hdq).toRingHom).toAlgebra
      Module.Finite (HoloGerm d) (HoloGerm q ⧸ q_p'))
    (hfin_qn : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p')) :
    let _ : Algebra (HoloGerm d) (HoloGerm n ⧸ p') :=
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp (hdq.trans hqn)).toRingHom).toAlgebra
    Module.Finite (HoloGerm d) (HoloGerm n ⧸ p') := by
  classical
  let φ_dq : HoloGerm d →+* HoloGerm q ⧸ q_p' :=
    (Ideal.Quotient.mk q_p').comp (embedHoloGermUp hdq).toRingHom
  let φ_qn : HoloGerm q →+* HoloGerm n ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom
  let φ_dn : HoloGerm d →+* HoloGerm n ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp (hdq.trans hqn)).toRingHom
  let _ : Algebra (HoloGerm d) (HoloGerm n ⧸ p') := φ_dn.toAlgebra
  obtain ⟨k₁, f₁, hf₁⟩ := @Module.Finite.exists_fin' (HoloGerm d) (HoloGerm q ⧸ q_p') _ _
    φ_dq.toAlgebra.toModule hfin_dq
  obtain ⟨k₂, f₂, hf₂⟩ := @Module.Finite.exists_fin' (HoloGerm q) (HoloGerm n ⧸ p') _ _
    φ_qn.toAlgebra.toModule hfin_qn
  have hu₁_ex : ∀ i : Fin k₁, ∃ u : HoloGerm q,
      Ideal.Quotient.mk q_p' u = f₁ (Pi.single i (1 : HoloGerm d)) := fun i =>
    Ideal.Quotient.mk_surjective _
  choose u₁ hu₁ using hu₁_ex
  let v₂ : Fin k₂ → HoloGerm n ⧸ p' := fun j => f₂ (Pi.single j (1 : HoloGerm q))
  let gen : Fin k₁ × Fin k₂ → HoloGerm n ⧸ p' := fun pr => φ_qn (u₁ pr.1) * v₂ pr.2
  have hspan_top : Submodule.span (HoloGerm d) (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨c₂, rfl⟩ := hf₂ y
    have hc₂_eq : c₂ = ∑ j : Fin k₂, c₂ j • Pi.single j (1 : HoloGerm q) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hy_sum : f₂ c₂ = ∑ j : Fin k₂, φ_qn (c₂ j) * v₂ j := by
      let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') := φ_qn.toAlgebra
      conv_lhs => rw [hc₂_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [f₂.map_smul]
      rfl
    have hcoeff_eq : ∀ j : Fin k₂, ∃ c₁ : Fin k₁ → HoloGerm d,
        φ_qn (c₂ j) = ∑ i : Fin k₁, φ_dn (c₁ i) * φ_qn (u₁ i) := by
      intro j
      obtain ⟨c₁, hc₁⟩ := hf₁ (Ideal.Quotient.mk q_p' (c₂ j))
      refine ⟨c₁, ?_⟩
      have hc₁_eq : c₁ = ∑ i : Fin k₁, c₁ i • Pi.single i (1 : HoloGerm d) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hq_sum : Ideal.Quotient.mk q_p' (c₂ j) =
          ∑ i : Fin k₁, Ideal.Quotient.mk q_p' (embedHoloGermUp hdq (c₁ i) * u₁ i) := by
        let _ : Algebra (HoloGerm d) (HoloGerm q ⧸ q_p') := φ_dq.toAlgebra
        rw [← hc₁]
        conv_lhs => rw [hc₁_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [f₁.map_smul]
        change φ_dq (c₁ i) * f₁ (Pi.single i (1 : HoloGerm d)) = _
        rw [← hu₁ i]
        change Ideal.Quotient.mk q_p' (embedHoloGermUp hdq (c₁ i)) * Ideal.Quotient.mk q_p' (u₁ i) = _
        rw [← map_mul]
      have hq_diff : c₂ j - ∑ i : Fin k₁, embedHoloGermUp hdq (c₁ i) * u₁ i ∈ q_p' := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
        exact hq_sum
      rw [hq_p'_eq, Ideal.mem_comap] at hq_diff
      have hker : φ_qn (c₂ j - ∑ i : Fin k₁, embedHoloGermUp hdq (c₁ i) * u₁ i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hq_diff
      rw [map_sub, sub_eq_zero, map_sum] at hker
      rw [hker]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      congr 1
      change (Ideal.Quotient.mk p') (embedHoloGermUp hqn (embedHoloGermUp hdq (c₁ i))) =
        (Ideal.Quotient.mk p') (embedHoloGermUp (hdq.trans hqn) (c₁ i))
      rw [embedHoloGermUp_comp hdq hqn]
    choose c₁ hc₁ using hcoeff_eq
    rw [hy_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hc₁ j, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    change c₁ j i • gen (i, j) ∈ Submodule.span (HoloGerm d) (Set.range gen)
    exact Submodule.smul_mem _ (c₁ j i) (Submodule.subset_span ⟨(i, j), rfl⟩)
  refine Module.Finite.of_fg_top ⟨Finset.univ.image gen, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact hspan_top

private theorem setGerm_ofSet_biUnion {n : ℕ} {z₀ : Cn n} {ι : Type*} (s : Finset ι)
    (Z : ι → Set (Cn n)) :
    (SetGerm.ofSet (⋃ p ∈ s, Z p) : SetGerm n z₀) = s.sup (fun p => SetGerm.ofSet (Z p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (⋃ p ∈ insert a s, Z p) = Z a ∪ ⋃ p ∈ s, Z p := by
      ext z
      simp [Finset.mem_insert]
    rw [heq, SetGerm.ofSet_union, Finset.sup_insert, ih]

private theorem setGerm_ofSet_iUnion_fin {n m : ℕ} {z₀ : Cn n} (F : Fin m → Set (Cn n)) :
    (SetGerm.ofSet (⋃ a : Fin m, F a) : SetGerm n z₀) =
      Finset.univ.sup (fun a : Fin m => SetGerm.ofSet (F a)) := by
  have heq : (⋃ a : Fin m, F a) = ⋃ a ∈ (Finset.univ : Finset (Fin m)), F a := by
    ext z; simp
  rw [heq]
  exact setGerm_ofSet_biUnion Finset.univ F

private theorem subBase_bot {n : ℕ} {z₀ : Cn n} :
    (⊥ : SetGerm n z₀).subBase = ⊥ := by
  change (SetGerm.ofSet (∅ : Set (Cn n)) : SetGerm n z₀).subBase = SetGerm.ofSet ∅
  rw [SetGerm.subBase_ofSet]
  simp

private theorem subBase_sup {n : ℕ} {z₀ : Cn n} (V₁ V₂ : SetGerm n z₀) :
    (V₁ ⊔ V₂).subBase = V₁.subBase ⊔ V₂.subBase := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ => rfl

private theorem subBase_finset_sup {n : ℕ} {z₀ : Cn n} {ι : Type*} (s : Finset ι)
    (F : ι → SetGerm n z₀) :
    (s.sup F).subBase = s.sup (fun i => (F i).subBase) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subBase_bot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, subBase_sup, ih]

/-! ### 1. Finite-supremum and prime-contraction germ dimension identities -/

/-- The dimension of a finite union (supremum) of analytic germs equals the supremum of their
dimensions. -/
theorem dimWithBot_finset_sup {n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → SetGerm0 n)
    (hF : ∀ i ∈ S, (F i).IsAnalyticGerm) :
    (S.sup F).dimWithBot = S.sup (fun i => (F i).dimWithBot) := by
  apply le_antisymm
  · by_cases hbot : (S.sup F).dimWithBot = ⊥
    · rw [hbot]
      exact bot_le
    · have hcoe : (S.sup F).dimWithBot = ((S.sup F).dim : WithBot ℕ) :=
        dimWithBot_eq_coe_dim_of_ne_bot hbot
      have hd : (S.sup F).HasDimNear (S.sup F).dim := hasDimNear_of_dimWithBot_eq hcoe
      obtain ⟨i, hiS, hi_dim⟩ := hasDimNear_finset_sup_closed_cover S F hF hd
      have hle_i : ((S.sup F).dim : WithBot ℕ) ≤ (F i).dimWithBot := by
        unfold SetGerm.dimWithBot
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨(S.sup F).dim, hi_dim, rfl⟩
        rintro _ ⟨k, hk, rfl⟩
        exact WithBot.coe_le_coe.mpr hk.le_ambient
      rw [hcoe]
      exact hle_i.trans (Finset.le_sup (f := fun j => (F j).dimWithBot) hiS)
  · exact Finset.sup_le fun i hi =>
      dimWithBot_mono_of_isAnalyticGerm (hF i hi) (isAnalyticGerm_finset_sup S F hF)
        (Finset.le_sup hi)

/-- Contraction along `embedHoloGermUp hqn` preserves the dimension of a prime ideal `p` whose
zero germ meets `coordKernelLq n q` only at `0`. -/
theorem dimWithBot_comap_embedHoloGermUp_eq {n q : ℕ} (hqn : q ≤ n)
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (hIso : idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)}) :
    (idealZeroGerm (p.comap (embedHoloGermUp hqn).toRingHom)).dimWithBot =
      (idealZeroGerm p).dimWithBot := by
  classical
  by_cases hqn_eq : q = n
  · subst hqn_eq
    have hqp : p.comap (embedHoloGermUp (le_refl q)).toRingHom = p := by
      ext g
      simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, embedHoloGermUp_self]
    rw [hqp]
  · have hq_lt : q < n := lt_of_le_of_ne hqn hqn_eq
    let q_p : Ideal (HoloGerm q) := p.comap (embedHoloGermUp hqn).toRingHom
    have hpq : q_p.IsPrime := hp.comap _
    obtain ⟨D_q⟩ := prime_ideal_parametrization hpq
    have hdim_q : (idealZeroGerm q_p).dimWithBot = (D_q.q : WithBot ℕ) :=
      dimWithBot_idealZeroGerm_of_primeParam hpq D_q
    let A_q : Cn q ≃L[ℂ] Cn q := D_q.A
    let A_n : Cn n ≃L[ℂ] Cn n := blockCLE hqn A_q
    let p' : Ideal (HoloGerm n) :=
      p.comap (Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep.comapCLEHoloGerm A_n).toRingHom
    let q_p' : Ideal (HoloGerm q) := D_q.p'
    have hp' : p'.IsPrime := hp.comap _
    have hqp'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom :=
      (comap_blockCLE_embedHoloGermUp hqn A_q p).symm
    have hqp'_prime : q_p'.IsPrime := hpq.comap _
    have hIso' : idealZeroGerm p' ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
        SetGerm.ofSet {(0 : Cn n)} := by
      rw [idealZeroGerm_comap_comapCLE A_n p]
      have hL_eq : SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
          SetGerm.mapCLE A_n (SetGerm.ofSet (coordKernelLq n q : Set (Cn n))) := by
        change SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
          SetGerm.ofSet (A_n '' (coordKernelLq n q : Set (Cn n)))
        rw [image_blockCLE_coordKernelLq hqn A_q]
      rw [hL_eq, ← mapCLE_inf A_n, hIso]
      change SetGerm.ofSet (A_n '' {(0 : Cn n)}) = SetGerm.ofSet {(0 : Cn n)}
      simp [map_zero]
    have hdim_p : (idealZeroGerm p').dimWithBot = (idealZeroGerm p).dimWithBot := by
      rw [idealZeroGerm_comap_comapCLE A_n p, dimWithBot_mapCLE A_n]
    by_cases hd0 : D_q.q = 0
    · have hq_p'_max : ∀ j : Fin q, coordGerm q j ∈ q_p' := by
        intro j
        let j' : Fin (q - D_q.q) := ⟨j.val, by omega⟩
        have hP_dist := D_q.hP_coord_dist j'
        let P := D_q.P_coord j'
        have hP_deg_pos : 1 ≤ P.natDegree := by
          by_contra hlt0
          have hdeg0 : P.natDegree = 0 := by omega
          have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_dist.monic hdeg0
          have h1_mem : (1 : HoloGerm q) ∈ q_p' := by
            have hm := D_q.hP_coord_mem j'
            change polyToHoloGermAt D_q.hq_le j' P ∈ q_p' at hm
            rwa [hP1, map_one] at hm
          exact hqp'_prime.ne_top (Ideal.eq_top_of_isUnit_mem q_p' h1_mem isUnit_one)
        have hcoeff0 : ∀ k < P.natDegree, P.coeff k = 0 := by
          intro k hk
          have hm : P.coeff k ∈ maxIdeal D_q.q := hP_dist.mem hk
          rw [mem_maxIdeal_iff] at hm
          have hev0 : (P.coeff k).repFn =ᶠ[𝓝 (0 : Cn D_q.q)] 0 := by
            have hv : (P.coeff k).repFn 0 = (P.coeff k).eval0 :=
              congrArg Filter.Germ.value (P.coeff k).coe_repFn
            refine Filter.Eventually.of_forall fun x => ?_
            have hx0 : x = 0 := by
              apply Cn.ext
              intro i
              have hlt : i.val < 0 := hd0 ▸ i.isLt
              exact absurd hlt (Nat.not_lt_zero _)
            rw [hx0, hv, hm]
            rfl
          ext1
          rw [← (P.coeff k).coe_repFn, ← (0 : HoloGerm D_q.q).coe_repFn, Filter.Germ.coe_eq]
          filter_upwards [hev0, repFn_eventually_zero] with x hx1 hx2
          rw [hx1, hx2, Pi.zero_apply]
        have hP_eq : P = Polynomial.X ^ P.natDegree := by
          ext k
          rcases lt_trichotomy k P.natDegree with hlt | heq | hgt
          · rw [hcoeff0 k hlt, Polynomial.coeff_X_pow]
            simp only [hlt.ne, ↓reduceIte]
          · rw [heq, hP_dist.monic.coeff_natDegree, Polynomial.coeff_X_pow_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow]
            simp only [hgt.ne', ↓reduceIte]
        have hpow_mem : (coordGerm q j) ^ P.natDegree ∈ q_p' := by
          have hm := D_q.hP_coord_mem j'
          change polyToHoloGermAt D_q.hq_le j' P ∈ q_p' at hm
          rw [hP_eq, map_pow] at hm
          have hidx : (⟨D_q.q + j'.val, by have := j'.isLt; omega⟩ : Fin q) = j := by
            apply Fin.ext; dsimp only [j']; omega
          simpa [polyToHoloGermAt, hidx] using hm
        exact hqp'_prime.mem_of_pow_mem P.natDegree hpow_mem
      let Z' : Set (Cn n) := (idealZeroGerm p').rep
      have hZ' : SetGerm.ofSet Z' = idealZeroGerm p' := SetGerm.ofSet_rep _
      have hvan_p' : p' = vanishingIdeal (SetGerm.ofSet Z') := by
        rw [hZ', vanishingIdeal_idealZeroGerm_of_isPrime hp']
      have hev_coord : ∀ᶠ z in 𝓝 (0 : Cn n),
          ∀ k : Fin q, z ∈ Z' → z ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ = 0 := by
        rw [Filter.eventually_all]
        intro k
        have hk_p' : coordGerm n ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ ∈ p' := by
          rw [← embedHoloGermUp_coordGerm hqn k]
          exact (congrArg (coordGerm q k ∈ ·) hqp'_eq).mp (hq_p'_max k)
        have hmem : coordGerm n ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ ∈
            vanishingIdeal (SetGerm.ofSet Z') :=
          (congrArg (coordGerm n ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ ∈ ·) hvan_p').mp hk_p'
        rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
        have hc := repFn_eventually_coord (n := n) ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩
        filter_upwards [hmem, hc] with z hzmem hzc hzZ
        rw [← hzc]
        exact hzmem hzZ
      have hle_lq : idealZeroGerm p' ≤ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) := by
        rw [← hZ', SetGerm.ofSet_le_iff]
        filter_upwards [hev_coord] with z hz hzZ
        change z ∈ coordKernelLq n q
        rw [mem_coordKernelLq_iff]
        intro k hk
        exact hz ⟨k.val, hk⟩ hzZ
      have hp'_zero : idealZeroGerm p' = SetGerm.ofSet {(0 : Cn n)} := by
        rw [← hIso']
        exact le_antisymm (le_inf le_rfl hle_lq) inf_le_left
      have hbot_set : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
        ext z; simp
      have hdim_p' : (idealZeroGerm p').dimWithBot = (0 : WithBot ℕ) := by
        rw [hp'_zero, hbot_set, SetGerm.dimWithBot_submodule ⊥]
        simp
      rw [hdim_q, hd0, ← hdim_p, hdim_p']
      rfl
    · have hd_pos : 1 ≤ D_q.q := Nat.pos_of_ne_zero hd0
      have hdn : D_q.q ≤ n := D_q.hq_le.trans hqn
      have hdn_lt : D_q.q < n := lt_of_le_of_lt D_q.hq_le hq_lt
      have hinj_dn : Function.Injective
          ((Ideal.Quotient.mk p').comp (embedHoloGermUp hdn).toRingHom) := by
        rw [injective_iff_map_eq_zero]
        intro g hg
        have hm : embedHoloGermUp hdn g ∈ p' := Ideal.Quotient.eq_zero_iff_mem.mp hg
        rw [← embedHoloGermUp_comp D_q.hq_le hqn g] at hm
        have hmq : embedHoloGermUp D_q.hq_le g ∈ q_p' :=
          (congrArg (embedHoloGermUp D_q.hq_le g ∈ ·) hqp'_eq.symm).mp hm
        have h0 : ((Ideal.Quotient.mk q_p').comp (embedHoloGermUp D_q.hq_le).toRingHom) g = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmq
        apply D_q.inj_base
        rw [map_zero]
        exact h0
      have hfin_qn :
          let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
            ((Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom).toAlgebra
          Module.Finite (HoloGerm q) (HoloGerm n ⧸ p') :=
        finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton hqn hp' hIso'
      have hfin_dn :
          let _ : Algebra (HoloGerm D_q.q) (HoloGerm n ⧸ p') :=
            ((Ideal.Quotient.mk p').comp (embedHoloGermUp hdn).toRingHom).toAlgebra
          Module.Finite (HoloGerm D_q.q) (HoloGerm n ⧸ p') :=
        module_finite_trans_embedHoloGermUp D_q.hq_le hqn hqp'_eq D_q.finite_base hfin_qn
      obtain ⟨D_n, hDn_q, _⟩ :=
        exists_fixedProj_primeParamData hd_pos hdn_lt hp' hinj_dn hfin_dn
      have hdim_p' : (idealZeroGerm p').dimWithBot = (D_q.q : WithBot ℕ) := by
        rw [dimWithBot_idealZeroGerm_of_primeParam hp' D_n, hDn_q]
      rw [hdim_q, ← hdim_p, hdim_p']

/-! ### 2. Fibre supremum formula, set dimension, and purity -/

/-- Local fibre supremum formula: at every `w₀ ∈ projFirst q '' X`, the germ dimension of the
projected image equals the supremum of `dim_x X` over the finite fibre `X ∩ projFirst q ⁻¹' {w₀}`. -/
theorem remmert_germ_dim_eq_sup_fibre {n q : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)}
    (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hFin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    {w₀ : Cn q} (hw₀ : w₀ ∈ projFirst q '' X) :
    (SetGerm.ofSet (projFirst q '' X) : SetGerm q w₀).dimWithBot =
      (hFin w₀).toFinset.sup (fun x => (SetGerm.ofSet X : SetGerm n x).dimWithBot) := by
  classical
  have hw₀_U' : w₀ ∈ U' := by
    obtain ⟨x₀, hx₀X, rfl⟩ := hw₀
    exact (hX.2.1 hx₀X).1
  obtain ⟨r', m, x, r'', hr'_pos, hr''_pos, _, hx_range, _, _, _, _, hsplit_img, hloc⟩ :=
    proper_finite_local_split hqn hU' hU'' hX hProp hFin hw₀_U'
  let B : Set (Cn q) := (fun w => w - w₀) ⁻¹' polydisc r'
  let V'' : Fin m → Set (Cn (n - q)) :=
    fun a => (fun v => v - projRest q (x a)) ⁻¹' polydisc (r'' a)
  let W : Fin m → Set (Cn n) := fun a => cylinderSet B (V'' a)
  let Xloc : Fin m → Set (Cn n) := fun a => X ∩ W a
  have hB_open : IsOpen B := (isOpen_polydisc r').preimage (continuous_id.sub continuous_const)
  have hw₀_B : w₀ ∈ B := by
    change w₀ - w₀ ∈ polydisc r'
    rw [sub_self]
    exact zero_mem_polydisc hr'_pos
  have hgerm_img : (SetGerm.ofSet (projFirst q '' X) : SetGerm q w₀) =
      Finset.univ.sup (fun a : Fin m => SetGerm.ofSet (projFirst q '' Xloc a)) := by
    have h1 : (SetGerm.ofSet (projFirst q '' X) : SetGerm q w₀) =
        SetGerm.ofSet ((projFirst q '' X) ∩ B) := by
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨B, hB_open, hw₀_B, ?_⟩
      ext w; simp only [Set.mem_inter_iff]; tauto
    rw [h1, hsplit_img]
    exact setGerm_ofSet_iUnion_fin (fun a => projFirst q '' Xloc a)
  have hpiece : ∀ a : Fin m,
      ((SetGerm.ofSet (projFirst q '' Xloc a) : SetGerm q w₀).subBase).IsAnalyticGerm ∧
      ((SetGerm.ofSet (projFirst q '' Xloc a) : SetGerm q w₀).subBase).dimWithBot =
        (SetGerm.ofSet X : SetGerm n (x a)).dimWithBot := by
    intro a
    have hx_mem : x a ∈ X ∩ projFirst q ⁻¹' {w₀} := by
      rw [← hx_range]; exact ⟨a, rfl⟩
    have hx_pf : projFirst q (x a) = w₀ := hx_mem.2
    have hx_Xloc : x a ∈ Xloc a := by
      refine ⟨hx_mem.1, ?_, ?_⟩
      · show projFirst q (x a) - w₀ ∈ polydisc r'
        rw [hx_pf, sub_self]; exact zero_mem_polydisc hr'_pos
      · show projRest q (x a) - projRest q (x a) ∈ polydisc (r'' a)
        rw [sub_self]; exact zero_mem_polydisc (hr''_pos a)
    have hloc_a := hloc a
    have hXloc_ana' : IsAnalyticSet
        (cylinderSet ((fun w => w - projFirst q (x a)) ⁻¹' polydisc r') (V'' a)) (Xloc a) := by
      rw [hx_pf]; exact hloc_a.1
    have hXloc_prop' : ∀ K ⊆ (fun w => w - projFirst q (x a)) ⁻¹' polydisc r',
        IsCompact K → IsCompact (Xloc a ∩ projFirst q ⁻¹' K) := by
      rw [hx_pf]; exact hloc_a.2.2.1
    have hXloc_fib' : Xloc a ∩ projFirst q ⁻¹' {projFirst q (x a)} = {x a} := by
      rw [hx_pf]; exact hloc_a.2.1
    obtain ⟨h0Y, hY_ana, hY_prop, hY_fin, hY_fib0, hY_lq, hY_subBase, hY_img_eq, _⟩ :=
      analytic_proper_translate_zero hqn hx_Xloc hXloc_ana' hXloc_prop' hloc_a.2.2.2 hXloc_fib'
    let Y_a : Set (Cn n) := {z : Cn n | x a + z ∈ Xloc a}
    have hsb_img : (SetGerm.ofSet (projFirst q '' Xloc a) : SetGerm q w₀).subBase =
        SetGerm.ofSet (projFirst q '' Y_a) := by
      rw [SetGerm.subBase_ofSet, hY_img_eq, hx_pf]
      rfl
    obtain ⟨⟨s_a, hs_a_mem, _, hY_sup, hY_img_sup⟩, _⟩ :=
      local_remmert_image_analytic hqn hr'_pos (hr''_pos a) h0Y hY_ana hY_prop hY_fin hY_fib0
    have hana_img : (SetGerm.ofSet (projFirst q '' Y_a) : SetGerm0 q).IsAnalyticGerm := by
      rw [hY_img_sup]
      exact isAnalyticGerm_finset_sup s_a _ fun p _ => isAnalyticGerm_idealZeroGerm_all _
    have hdim_eq_Y : (SetGerm.ofSet (projFirst q '' Y_a) : SetGerm0 q).dimWithBot =
        (SetGerm.ofSet Y_a : SetGerm0 n).dimWithBot := by
      rw [hY_img_sup, hY_sup,
        dimWithBot_finset_sup s_a _ (fun p _ => isAnalyticGerm_idealZeroGerm_all _),
        dimWithBot_finset_sup s_a _ (fun p _ => isAnalyticGerm_idealZeroGerm_all _)]
      refine Finset.sup_congr rfl fun p hps => ?_
      have hp_prime : p.IsPrime := (hs_a_mem p hps).1.1
      have hle_Y : idealZeroGerm p ≤ SetGerm.ofSet Y_a := by
        rw [hY_sup]; exact Finset.le_sup (f := idealZeroGerm) hps
      have hIso_p : idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
          SetGerm.ofSet {(0 : Cn n)} := by
        apply le_antisymm
        · rw [← hY_lq]; exact inf_le_inf_right _ hle_Y
        · have hne : idealZeroGerm p ≠ ⊥ := (idealZeroGerm_eq_bot_iff p).not.mpr hp_prime.ne_top
          refine le_inf (mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p) hne) ?_
          exact SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr (coordKernelLq n q).zero_mem)
      exact dimWithBot_comap_embedHoloGermUp_eq hqn hp_prime hIso_p
    have hW_open : IsOpen (W a) :=
      isOpen_cylinderSet hB_open ((isOpen_polydisc (r'' a)).preimage (continuous_id.sub continuous_const))
    have hx_W : x a ∈ W a := hx_Xloc.2
    have hXloc_germ : (SetGerm.ofSet (Xloc a) : SetGerm n (x a)) = SetGerm.ofSet X := by
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨W a, hW_open, hx_W, ?_⟩
      ext z; simp only [Xloc, Set.mem_inter_iff]; tauto
    refine ⟨hsb_img ▸ hana_img, ?_⟩
    rw [hsb_img, hdim_eq_Y, hY_subBase, SetGerm.dimWithBot_subBase, hXloc_germ]
  have hLHS : (SetGerm.ofSet (projFirst q '' X) : SetGerm q w₀).dimWithBot =
      Finset.univ.sup (fun a : Fin m => (SetGerm.ofSet X : SetGerm n (x a)).dimWithBot) := by
    rw [← SetGerm.dimWithBot_subBase, hgerm_img, subBase_finset_sup,
      dimWithBot_finset_sup Finset.univ _ (fun a _ => (hpiece a).1)]
    exact Finset.sup_congr rfl fun a _ => (hpiece a).2
  rw [hLHS]
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    have hmem : x a ∈ (hFin w₀).toFinset := by
      rw [(hFin w₀).mem_toFinset, ← hx_range]
      exact ⟨a, rfl⟩
    exact Finset.le_sup (f := fun z => (SetGerm.ofSet X : SetGerm n z).dimWithBot) hmem
  · refine Finset.sup_le fun z hz => ?_
    have hz_fib : z ∈ Set.range x := by
      rw [hx_range]
      exact (hFin w₀).mem_toFinset.mp hz
    obtain ⟨a, rfl⟩ := hz_fib
    exact Finset.le_sup (f := fun b : Fin m => (SetGerm.ofSet X : SetGerm n (x b)).dimWithBot)
      (Finset.mem_univ a)

/-- Dimension preservation `setDimWithBot (projFirst q '' A) = setDimWithBot A` for every
analytic subset `A ⊆ X`. -/
theorem remmert_setDimWithBot_eq {n q : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)}
    (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hFin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    {A : Set (Cn n)}
    (hA : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A)
    (hAX : A ⊆ X) :
    setDimWithBot (projFirst q '' A) = setDimWithBot A := by
  have hPropA : ∀ K ⊆ U', IsCompact K → IsCompact (A ∩ projFirst q ⁻¹' K) :=
    isCompact_inter_preimage_of_subset hA hAX hX.2.1 hProp
  have hFinA : ∀ w : Cn q, (A ∩ projFirst q ⁻¹' {w}).Finite :=
    finite_fibre_of_subset hAX hFin
  apply le_antisymm
  · refine setDimWithBot_le_of_forall fun w hw => ?_
    rw [remmert_germ_dim_eq_sup_fibre hqn hU' hU'' hA hPropA hFinA hw]
    refine Finset.sup_le fun z hz => ?_
    exact dimWithBot_le_setDimWithBot ((hFinA w).mem_toFinset.mp hz).1
  · refine setDimWithBot_le_of_forall fun z hz => ?_
    let w := projFirst q z
    have hw : w ∈ projFirst q '' A := ⟨z, hz, rfl⟩
    have hsup := remmert_germ_dim_eq_sup_fibre hqn hU' hU'' hA hPropA hFinA hw
    have hz_fib : z ∈ (hFinA w).toFinset := (hFinA w).mem_toFinset.mpr ⟨hz, rfl⟩
    have hle : (SetGerm.ofSet A : SetGerm n z).dimWithBot ≤
        (SetGerm.ofSet (projFirst q '' A) : SetGerm q w).dimWithBot := by
      rw [hsup]
      exact Finset.le_sup (f := fun y => (SetGerm.ofSet A : SetGerm n y).dimWithBot) hz_fib
    exact hle.trans (dimWithBot_le_setDimWithBot hw)

/-- Pure-dimension preservation: if `X` is pure `p`-dimensional, then so is `projFirst q '' X`. -/
theorem remmert_isPureDimSet {n q : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)}
    (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hFin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    (p : ℕ) (hPure : IsPureDimSet p X) :
    IsPureDimSet p (projFirst q '' X) := by
  intro w hw
  rw [remmert_germ_dim_eq_sup_fibre hqn hU' hU'' hX hProp hFin hw]
  obtain ⟨x₀, hx₀, rfl⟩ := hw
  apply le_antisymm
  · refine Finset.sup_le fun z hz => (hPure z ((hFin (projFirst q x₀)).mem_toFinset.mp hz).1).le
  · have hx₀_fib : x₀ ∈ (hFin (projFirst q x₀)).toFinset :=
      (hFin (projFirst q x₀)).mem_toFinset.mpr ⟨hx₀, rfl⟩
    calc (p : WithBot ℕ)
        = (SetGerm.ofSet X : SetGerm n x₀).dimWithBot := (hPure x₀ hx₀).symm
      _ ≤ (hFin (projFirst q x₀)).toFinset.sup
          (fun z => (SetGerm.ofSet X : SetGerm n z).dimWithBot) :=
        Finset.le_sup (f := fun z => (SetGerm.ofSet X : SetGerm n z).dimWithBot) hx₀_fib

/-- Analytic core of Remmert's finite mapping theorem (`pf-p10-remmert-dimPurity` target,
matching `Catlin.Cited.finiteMapImage_core_remmert`). -/
theorem finiteMapImage_core_remmert_std :
    ∀ {n q : ℕ}, q ≤ n → ∀ {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
      {X : Set (Cn n)}, IsOpen U' → IsOpen U'' →
      IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X →
      (∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) →
      (∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) →
      IsAnalyticSet U' (projFirst q '' X) ∧
      (∀ A : Set (Cn n), IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} A →
        A ⊆ X → setDimWithBot (projFirst q '' A) = setDimWithBot A) ∧
      (∀ p : ℕ, IsPureDimSet p X → IsPureDimSet p (projFirst q '' X)) := by
  intro n q hqn U' U'' X hU' hU'' hX hProp hFin
  exact ⟨remmert_image_isAnalyticSet hqn hU' hU'' hX hProp hFin,
    fun A hA hAX => remmert_setDimWithBot_eq hqn hU' hU'' hX hProp hFin hA hAX,
    fun p hPure => remmert_isPureDimSet hqn hU' hU'' hX hProp hFin p hPure⟩

end Catlin.Standard.AnalyticGeometry.Remmert.RemmertDimPurity

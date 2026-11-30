import Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

/-!
# Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

Finite irredundant irreducible decomposition of analytic germs via minimal primes of `I(V)` and
dimension formula `V.dimWithBot = sup dimWithBot`, proving `Catlin.Cited.analyticGerms_core_decomp`.

Supporting infrastructure for `pf-p10-germs-decomp`, `DimDrop`, `Length.BranchNormOrder`, and
`rm-analyticGerms_core_decomp`.

## Main declarations

* `irredComponents_idealZeroGerm_eq_image_minimalPrimes`.
* `minimalPrimesEquivIrredComponents` (`0 sorry` token; delegates membership/inverse proofs to
  `irredComponents_idealZeroGerm_eq_image_minimalPrimes` and `vanishingIdeal_idealZeroGerm_of_isPrime`).
* `hasDimNear_of_irredComp`, `hasDimNear_finset_sup_closed_cover`.
* `analyticGerms_core_decomp_std` (target of `pf-p10-germs-decomp` & `rm-analyticGerms_core_decomp`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

namespace Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

private theorem idealZeroGerm_eq_sup_minimalPrimes {n : ℕ} [DecidableEq (SetGerm0 n)]
    (J : Ideal (HoloGerm n)) (hfin : J.minimalPrimes.Finite) :
    idealZeroGerm J = (hfin.toFinset.image idealZeroGerm).sup id := by
  classical
  have hrad_eq : idealZeroGerm J = idealZeroGerm J.radical :=
    (idealZeroGerm_eq_idealZeroGerm_iff_radical J J.radical).mpr (Ideal.radical_idem J).symm
  have hinf_eq : J.radical = hfin.toFinset.inf id := by
    rw [← Ideal.sInf_minimalPrimes]
    apply le_antisymm
    · exact Finset.le_inf fun p hp => sInf_le (hfin.mem_toFinset.mp hp)
    · exact le_sInf fun p hp => Finset.inf_le (f := id) (hfin.mem_toFinset.mpr hp)
  rw [hrad_eq, hinf_eq, idealZeroGerm_finset_inf, Finset.sup_image]
  rfl

theorem irredComponents_idealZeroGerm_eq_image_minimalPrimes {n : ℕ} (J : Ideal (HoloGerm n)) :
    (idealZeroGerm J).irredComponents = idealZeroGerm '' J.minimalPrimes := by
  classical
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing (HoloGerm n) J
  let S : Finset (SetGerm0 n) := hfin.toFinset.image idealZeroGerm
  have hSirr : ∀ W ∈ S, W.IsIrreducibleAnalyticGerm := by
    intro W hW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW
    exact isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime (hfin.mem_toFinset.mp hp).1.1
  have hV : idealZeroGerm J = S.sup id := idealZeroGerm_eq_sup_minimalPrimes J hfin
  have hirred : ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≤ W₂ → W₁ = W₂ := by
    intro W₁ hW₁ W₂ hW₂ hle
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hW₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hW₂
    have hp₁m : p₁ ∈ J.minimalPrimes := hfin.mem_toFinset.mp hp₁
    have hp₂m : p₂ ∈ J.minimalPrimes := hfin.mem_toFinset.mp hp₂
    have hp_le : p₂ ≤ p₁ := by
      have hvan := vanishingIdeal_anti hle
      rwa [vanishingIdeal_idealZeroGerm_of_isPrime hp₁m.1.1,
        vanishingIdeal_idealZeroGerm_of_isPrime hp₂m.1.1] at hvan
    have hpeq : p₁ = p₂ := le_antisymm (hp₁m.2 hp₂m.1 hp_le) hp_le
    rw [hpeq]
  rw [irredComponents_eq_of_irredundant_sup S hSirr hV hirred]
  ext W
  simp only [S, Finset.coe_image, hfin.coe_toFinset]

/-- Canonical bijection between minimal primes of `J ≤ O_n` and irreducible components of
`idealZeroGerm J`. -/
noncomputable def minimalPrimesEquivIrredComponents {n : ℕ} (J : Ideal (HoloGerm n)) :
    J.minimalPrimes ≃ (idealZeroGerm J).irredComponents where
  toFun p := ⟨idealZeroGerm p.1,
    (Set.ext_iff.mp (irredComponents_idealZeroGerm_eq_image_minimalPrimes J) (idealZeroGerm p.1)).mpr
      ⟨p.1, p.2, rfl⟩⟩
  invFun W := ⟨vanishingIdeal W.1, by
    obtain ⟨p, hp, hWp⟩ :=
      (Set.ext_iff.mp (irredComponents_idealZeroGerm_eq_image_minimalPrimes J) W.1).mp W.2
    rwa [← hWp, vanishingIdeal_idealZeroGerm_of_isPrime hp.1.1]⟩
  left_inv p := Subtype.ext (vanishingIdeal_idealZeroGerm_of_isPrime p.2.1.1)
  right_inv W := Subtype.ext <| by
    change idealZeroGerm (vanishingIdeal W.1) = W.1
    obtain ⟨p, hp, hWp⟩ :=
      (Set.ext_iff.mp (irredComponents_idealZeroGerm_eq_image_minimalPrimes J) W.1).mp W.2
    rw [← hWp, vanishingIdeal_idealZeroGerm_of_isPrime hp.1.1]

theorem hasDimNear_of_irredComp {n : ℕ} {V W : SetGerm0 n} (hV : V.IsAnalyticGerm)
    (hW : W ∈ V.irredComponents) : V.HasDimNear W.dim := by
  classical
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  let J : Ideal (HoloGerm n) := vanishingIdeal V
  have hVJ : idealZeroGerm J = V := idealZeroGerm_vanishingIdeal hV
  have hW_img : W ∈ idealZeroGerm '' J.minimalPrimes := by
    rw [← irredComponents_idealZeroGerm_eq_image_minimalPrimes J, hVJ]
    exact hW
  obtain ⟨p, hp_min, hWp⟩ := hW_img
  have hp_prime : p.IsPrime := hp_min.1.1
  have : p.IsPrime := hp_prime
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing (HoloGerm n) J
  let M_other : Finset (Ideal (HoloGerm n)) := hfin.toFinset.erase p
  have hnotle : ∀ p' ∈ M_other, ∃ g : HoloGerm n, g ∈ p' ∧ g ∉ p := by
    intro p' hp'
    have hp'_min : p' ∈ J.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hp')
    have hp'_ne : p' ≠ p := Finset.ne_of_mem_erase hp'
    by_contra hall
    push Not at hall
    have hle : p' ≤ p := fun x hx => hall x hx
    exact hp'_ne (le_antisymm hle (hp_min.2 hp'_min.1 hle))
  let g : HoloGerm n := ∏ x ∈ M_other.attach, Classical.choose (hnotle x.1 x.2)
  have hg_not_p : g ∉ p := by
    intro hgp
    rw [hp_prime.prod_mem_iff] at hgp
    obtain ⟨x, _, hxp⟩ := hgp
    exact (Classical.choose_spec (hnotle x.1 x.2)).2 hxp
  have hg_in_other : ∀ p' ∈ M_other, g ∈ p' := by
    intro p' hp'
    change (∏ x ∈ M_other.attach, Classical.choose (hnotle x.1 x.2)) ∈ p'
    rw [← Finset.mul_prod_erase M_other.attach
      (fun x => Classical.choose (hnotle x.1 x.2)) (Finset.mem_attach _ ⟨p', hp'⟩)]
    exact p'.mul_mem_right _ (Classical.choose_spec (hnotle p' hp')).1
  have hV_le : V ≤ W ⊔ g.zeroGerm := by
    have hV_sup : V = (hfin.toFinset.image idealZeroGerm).sup id := by
      rw [← hVJ]
      exact idealZeroGerm_eq_sup_minimalPrimes J hfin
    rw [hV_sup]
    refine Finset.sup_le fun W' hW' => ?_
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hW'
    by_cases hp'p : p' = p
    · subst hp'p
      rw [hWp]
      exact le_sup_left
    · have hp'_other : p' ∈ M_other := Finset.mem_erase.mpr ⟨hp'p, hp'⟩
      have hspan_le : Ideal.span ({g} : Set (HoloGerm n)) ≤ p' :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hg_in_other p' hp'_other))
      have hzero_le : idealZeroGerm p' ≤ g.zeroGerm :=
        (idealZeroGerm_anti hspan_le).trans_eq (idealZeroGerm_span_singleton g)
      exact hzero_le.trans le_sup_right
  rw [← SetGerm.ofSet_rep V, SetGerm.hasDimNear_ofSet]
  intro U hUo h0U
  obtain ⟨U₀, hU₀o, h0U₀, hW_dense⟩ :=
    (isComplexManifoldAt_dense_of_isIrreducible hW.1).2 W.rep (SetGerm.ofSet_rep W)
  have hWV_ev : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ W.rep → z ∈ V.rep := by
    have hWV : W ≤ V := hW.2.1
    rwa [← SetGerm.ofSet_rep W, ← SetGerm.ofSet_rep V, SetGerm.ofSet_le_iff] at hWV
  have hVWg_ev : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ V.rep → z ∈ W.rep ∨ g.repFn z = 0 := by
    have hle' := hV_le
    rw [← SetGerm.ofSet_rep V, ← SetGerm.ofSet_rep W, HoloGerm.zeroGerm,
      ← SetGerm.ofSet_union, SetGerm.ofSet_le_iff] at hle'
    exact hle'
  obtain ⟨V_eq, hV_eq_mem, hV_eq_prop⟩ := Filter.eventually_iff_exists_mem.mp (hWV_ev.and hVWg_ev)
  obtain ⟨U_eq, hU_eq_sub, hU_eq_o, h0U_eq⟩ := mem_nhds_iff.mp hV_eq_mem
  let U₁ : Set (Cn n) := U ∩ U₀ ∩ U_eq ∩ g.repDom
  have hU₁o : IsOpen U₁ := ((hUo.inter hU₀o).inter hU_eq_o).inter g.isOpen_repDom
  have h0U₁ : (0 : Cn n) ∈ U₁ := ⟨⟨⟨h0U, h0U₀⟩, h0U_eq⟩, g.zero_mem_repDom⟩
  have hU₁_sub_U₀ : U₁ ⊆ U₀ := fun _ hz => hz.1.1.2
  have hU₁_sub_dom : U₁ ⊆ g.repDom := fun _ hz => hz.2
  have hex_nz : ∃ z₀ ∈ W.rep ∩ U₁, g.repFn z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hWg : W ≤ g.zeroGerm := by
      rw [← SetGerm.ofSet_rep W, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      refine Filter.eventually_of_mem (hU₁o.mem_nhds h0U₁) fun z hzU hzW => hall z ⟨hzW, hzU⟩
    have hg_van : g ∈ vanishingIdeal W := hWg
    rw [← hWp, vanishingIdeal_idealZeroGerm_of_isPrime hp_prime] at hg_van
    exact hg_not_p hg_van
  obtain ⟨z₀, ⟨hz₀W, hz₀U₁⟩, hz₀_nz⟩ := hex_nz
  let U_nz : Set (Cn n) := {z ∈ U₁ | g.repFn z ≠ 0}
  have hU_nz_o : IsOpen U_nz :=
    (g.differentiableOn_repFn.continuousOn.mono hU₁_sub_dom).isOpen_inter_preimage hU₁o isOpen_ne
  have hz₀_mem_nz : z₀ ∈ U_nz := ⟨hz₀U₁, hz₀_nz⟩
  have hz₀_cl : z₀ ∈ closure {z ∈ W.rep ∩ U₁ | IsComplexManifoldAt W.dim W.rep z} :=
    hW_dense U₁ hU₁o h0U₁ hU₁_sub_U₀ ⟨hz₀W, hz₀U₁⟩
  obtain ⟨z₁, hz₁_nz, ⟨hz₁W, hz₁U₁⟩, hz₁_man⟩ :=
    mem_closure_iff.mp hz₀_cl U_nz hU_nz_o hz₀_mem_nz
  have hz₁_eq : z₁ ∈ U_eq := hz₁U₁.1.2
  have hz₁_V : z₁ ∈ V.rep := (hV_eq_prop z₁ (hU_eq_sub hz₁_eq)).1 hz₁W
  have heq_nz : W.rep ∩ U_nz = V.rep ∩ U_nz := by
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hzW, hz_nz⟩
      have hz_eq : z ∈ U_eq := hz_nz.1.1.2
      exact ⟨(hV_eq_prop z (hU_eq_sub hz_eq)).1 hzW, hz_nz⟩
    · rintro ⟨hzV, hz_nz⟩
      have hz_eq : z ∈ U_eq := hz_nz.1.1.2
      have hdisj := (hV_eq_prop z (hU_eq_sub hz_eq)).2 hzV
      exact ⟨hdisj.resolve_right hz_nz.2, hz_nz⟩
  exact ⟨z₁, ⟨hz₁_V, hz₁U₁.1.1.1⟩, hz₁_man.congr_nhd hU_nz_o hz₁_nz heq_nz⟩

private theorem exists_open_subset_of_finite_relClosed_cover {d : ℕ} {ι : Type*}
    (S : Finset ι) (O : Set (Cn d)) (hOo : IsOpen O) (hOne : O.Nonempty)
    (A : ι → Set (Cn d)) (hA_open_compl : ∀ i ∈ S, IsOpen (O \ A i))
    (hcov : O ⊆ ⋃ i ∈ S, A i) :
    ∃ i ∈ S, ∃ O' : Set (Cn d), IsOpen O' ∧ O'.Nonempty ∧ O' ⊆ O ∧ O' ⊆ A i := by
  classical
  induction S using Finset.induction_on generalizing O with
  | empty =>
    exfalso
    obtain ⟨u, hu⟩ := hOne
    have hmem := hcov hu
    simp at hmem
  | @insert a s has ih =>
    by_cases hsub : O ⊆ A a
    · exact ⟨a, Finset.mem_insert_self a s, O, hOo, hOne, Set.Subset.rfl, hsub⟩
    · have hne : (O \ A a).Nonempty := Set.not_subset.mp hsub
      have hOo' : IsOpen (O \ A a) := hA_open_compl a (Finset.mem_insert_self a s)
      have hA'_open : ∀ i ∈ s, IsOpen ((O \ A a) \ A i) := by
        intro i hi
        have heq : (O \ A a) \ A i = (O \ A a) ∩ (O \ A i) := by
          ext u
          simp only [Set.mem_sdiff, Set.mem_inter_iff]
          tauto
        rw [heq]
        exact hOo'.inter (hA_open_compl i (Finset.mem_insert_of_mem hi))
      have hcov' : O \ A a ⊆ ⋃ i ∈ s, A i := by
        intro u ⟨huO, huAa⟩
        have hmem := hcov huO
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hmem ⊢
        rcases hmem with ⟨i, rfl | his, hui⟩
        · exact absurd hui huAa
        · exact ⟨i, his, hui⟩
      obtain ⟨i, his, O', hO'o, hO'ne, hO'sub, hO'A⟩ := ih (O \ A a) hOo' hne hA'_open hcov'
      exact ⟨i, Finset.mem_insert_of_mem his, O', hO'o, hO'ne, hO'sub.trans Set.sdiff_subset, hO'A⟩

private theorem ofSet_biUnion_finset {n : ℕ} {ι : Type*} (S : Finset ι)
    (Y : ι → Set (Cn n)) :
    (SetGerm.ofSet (⋃ i ∈ S, Y i) : SetGerm0 n) = S.sup (fun i => SetGerm.ofSet (Y i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s has ih =>
    have hunion : (⋃ i ∈ insert a s, Y i) = Y a ∪ ⋃ i ∈ s, Y i := by
      ext z
      simp
    rw [Finset.sup_insert, hunion, SetGerm.ofSet_union, ih]

theorem hasDimNear_finset_sup_closed_cover {n d : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SetGerm0 n) (hF : ∀ i ∈ S, (F i).IsAnalyticGerm)
    (hd : (S.sup F).HasDimNear d) : ∃ i ∈ S, (F i).HasDimNear d := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sup_empty] at hd
    exact False.elim (SetGerm.not_hasDimNear_bot d hd)
  let U_rep : ι → Set (Cn n) := fun i =>
    if hi : i ∈ S then Classical.choose (hF i hi) else Set.univ
  let X_rep : ι → Set (Cn n) := fun i =>
    if hi : i ∈ S then Classical.choose (Classical.choose_spec (hF i hi)) else ∅
  have h0_i : ∀ i ∈ S, (0 : Cn n) ∈ U_rep i := fun i hi => by
    simp only [U_rep, hi, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hF i hi))).1
  have hAna_i : ∀ i ∈ S, IsAnalyticSet (U_rep i) (X_rep i) := fun i hi => by
    simp only [U_rep, X_rep, hi, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hF i hi))).2.1
  have hEq_i : ∀ i ∈ S, SetGerm.ofSet (X_rep i) = F i := fun i hi => by
    simp only [X_rep, hi, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hF i hi))).2.2
  let U₀ : Set (Cn n) := ⋂ i ∈ S, U_rep i
  have hU₀o : IsOpen U₀ := isOpen_biInter_finset fun i hi => (hAna_i i hi).1
  have h0U₀ : (0 : Cn n) ∈ U₀ := Set.mem_iInter₂.mpr h0_i
  have hU₀_sub : ∀ i ∈ S, U₀ ⊆ U_rep i := fun i hi _ hz => Set.mem_iInter₂.mp hz i hi
  let X_sup : Set (Cn n) := ⋃ i ∈ S, X_rep i ∩ U₀
  have hX_sup_eq : SetGerm.ofSet X_sup = S.sup F := by
    rw [ofSet_biUnion_finset]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← hEq_i i hi, SetGerm.ofSet_eq_iff_nhd]
    exact ⟨U₀, hU₀o, h0U₀, by ext z; simp only [Set.mem_inter_iff]; tauto⟩
  have hd_set : HasDimNearSet d X_sup 0 := by
    rwa [← hX_sup_eq, SetGerm.hasDimNear_ofSet] at hd
  let U_k : ℕ → Set (Cn n) := fun k => U₀ ∩ Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1))
  have hstep : ∀ k : ℕ, ∃ i : S, ∃ p₁ ∈ X_rep i.1 ∩ U_k k,
      IsComplexManifoldAt d (X_rep i.1) p₁ := by
    intro k
    have hUk_o : IsOpen (U_k k) := hU₀o.inter Metric.isOpen_ball
    have hUk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h0Uk : (0 : Cn n) ∈ U_k k := ⟨h0U₀, Metric.mem_ball_self hUk_pos⟩
    obtain ⟨p, ⟨hp_Xsup, hp_Uk⟩, hp_man⟩ := hd_set (U_k k) hUk_o h0Uk
    obtain ⟨_, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := hp_man
    let W₁ : Set (Cn n) := W ∩ U_k k
    have hW₁o : IsOpen W₁ := hWo.inter hUk_o
    have hpW₁ : p ∈ W₁ := ⟨hpW, hp_Uk⟩
    let O₁ : Set (Cn d) := {u ∈ O | φ u ∈ W₁}
    have hO₁o : IsOpen O₁ := hφ.continuousOn.isOpen_inter_preimage hOo hW₁o
    have hO₁ne : O₁.Nonempty := by
      have hp_im : p ∈ φ '' O := himg.symm ▸ ⟨hp_Xsup, hpW⟩
      obtain ⟨u₀, hu₀O, rfl⟩ := hp_im
      exact ⟨u₀, hu₀O, hpW₁⟩
    have hO₁_sub_O : O₁ ⊆ O := fun _ hu => hu.1
    have hφ_sub_U₀ : ∀ u ∈ O₁, φ u ∈ U₀ := fun _ hu => hu.2.2.1
    let A : ι → Set (Cn d) := fun i => {u : Cn d | φ u ∈ X_rep i}
    have hA_open_compl : ∀ i ∈ S, IsOpen (O₁ \ A i) := by
      intro i hi
      have hcl_inter : closure (X_rep i) ∩ U_rep i = X_rep i :=
        Standard.AnalyticGeometry.AnalyticCover.isAnalyticSet_closure_inter (hAna_i i hi)
      have heq_diff : O₁ \ A i = {u ∈ O₁ | φ u ∈ (closure (X_rep i))ᶜ} := by
        ext u
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff, A]
        constructor
        · rintro ⟨huO₁, hu_not_X⟩
          refine ⟨huO₁, fun hu_cl => hu_not_X ?_⟩
          have hu_Urep : φ u ∈ U_rep i := hU₀_sub i hi (hφ_sub_U₀ u huO₁)
          rw [← hcl_inter]
          exact ⟨hu_cl, hu_Urep⟩
        · rintro ⟨huO₁, hu_not_cl⟩
          exact ⟨huO₁, fun hu_X => hu_not_cl (subset_closure hu_X)⟩
      rw [heq_diff]
      exact (hφ.continuousOn.mono hO₁_sub_O).isOpen_inter_preimage hO₁o
        isClosed_closure.isOpen_compl
    have hcov : O₁ ⊆ ⋃ i ∈ S, A i := by
      intro u huO₁
      have hφ_Xsup : φ u ∈ X_sup := (himg.subset ⟨u, huO₁.1, rfl⟩).1
      simp only [X_sup, Set.mem_iUnion, Set.mem_inter_iff] at hφ_Xsup
      obtain ⟨i, hi, hiX, _⟩ := hφ_Xsup
      exact Set.mem_biUnion hi hiX
    obtain ⟨i, hi, O', hO'o, ⟨u₁, hu₁O'⟩, hO'_sub, hO'_A⟩ :=
      exists_open_subset_of_finite_relClosed_cover S O₁ hO₁o hO₁ne A hA_open_compl hcov
    let p₁ : Cn n := φ u₁
    let W' : Set (Cn n) := {z ∈ W₁ | ψ z ∈ O'}
    have hW'o : IsOpen W' :=
      (hψ.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hW₁o hO'o
    have hu₁O₁ : u₁ ∈ O₁ := hO'_sub hu₁O'
    have hp₁W₁ : p₁ ∈ W₁ := hu₁O₁.2
    have hp₁W' : p₁ ∈ W' := by
      refine ⟨hp₁W₁, ?_⟩
      change ψ (φ u₁) ∈ O'
      rw [hleft u₁ hu₁O₁.1]
      exact hu₁O'
    have hp₁_man : IsComplexManifoldAt d (X_rep i) p₁ := by
      refine ⟨hO'_A hu₁O', W', O', φ, ψ, hW'o, hp₁W', hO'o,
        hφ.mono (hO'_sub.trans hO₁_sub_O),
        hψ.mono (Set.inter_subset_left.trans Set.inter_subset_left), ?_,
        fun u hu => hleft u (hO₁_sub_O (hO'_sub hu))⟩
      ext z
      constructor
      · rintro ⟨u, huO', rfl⟩
        have huO₁ : u ∈ O₁ := hO'_sub huO'
        refine ⟨hO'_A huO', huO₁.2, ?_⟩
        rw [show ψ (φ u) = u from hleft u huO₁.1]
        exact huO'
      · rintro ⟨hzX, hzW₁, hzψ⟩
        have hz_Xsup : z ∈ X_sup := Set.mem_biUnion hi ⟨hzX, hzW₁.2.1⟩
        have hz_im : z ∈ φ '' O := himg.symm ▸ ⟨hz_Xsup, hzW₁.1⟩
        obtain ⟨u, huO, rfl⟩ := hz_im
        refine ⟨u, ?_, rfl⟩
        rwa [hleft u huO] at hzψ
    exact ⟨⟨i, hi⟩, p₁, ⟨hO'_A hu₁O', hp₁W₁.2⟩, hp₁_man⟩
  let idx : ℕ → S := fun k => Classical.choose (hstep k)
  let pt : ℕ → Cn n := fun k => Classical.choose (Classical.choose_spec (hstep k))
  have hpt_spec : ∀ k : ℕ, pt k ∈ X_rep (idx k).1 ∩ U_k k ∧
      IsComplexManifoldAt d (X_rep (idx k).1) (pt k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hstep k))
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  refine ⟨i₀.1, i₀.2, ?_⟩
  rw [← hEq_i i₀.1 i₀.2, SetGerm.hasDimNear_ofSet]
  intro U hUo h0U
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
  have hi₀_set : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀_inf
  obtain ⟨k, hk_idx, hk_not_lt⟩ := (hi₀_set.sdiff (Set.finite_lt_nat N)).nonempty
  have hk_eq : idx k = i₀ := hk_idx
  have hNk : N ≤ k := Nat.not_lt.mp hk_not_lt
  have hk_lt_r : 1 / ((k : ℝ) + 1) < r := by
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hNk 1
    exact lt_of_le_of_lt hle hN
  have hUk_sub : U_k k ⊆ U := fun z hz =>
    hr_sub (lt_trans (Metric.mem_ball.mp hz.2) hk_lt_r)
  have hspec_k := hpt_spec k
  rw [hk_eq] at hspec_k
  exact ⟨pt k, ⟨hspec_k.1.1, hUk_sub hspec_k.1.2⟩, hspec_k.2⟩

/-- Finite irreducible decomposition and dimension formula for any analytic germ `V` at `0 ∈ ℂⁿ`
(`pf-p10-germs-decomp` target, matching `Catlin.Cited.analyticGerms_core_decomp`). -/
theorem analyticGerms_core_decomp_std :
    ∀ {n : ℕ} (V : SetGerm0 n), V.IsAnalyticGerm →
      ∃ hfin : V.irredComponents.Finite,
        V = hfin.toFinset.sup id ∧
        V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot ∧
        (V ≠ ⊥ → V.dimWithBot ≠ ⊥) := by
  classical
  intro n V hV
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  let J : Ideal (HoloGerm n) := vanishingIdeal V
  have hVJ : idealZeroGerm J = V := idealZeroGerm_vanishingIdeal hV
  have hfin_min : J.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (HoloGerm n) J
  have hirr_eq : V.irredComponents = idealZeroGerm '' J.minimalPrimes := by
    rw [← hVJ]
    exact irredComponents_idealZeroGerm_eq_image_minimalPrimes J
  have hfin : V.irredComponents.Finite := by
    rw [hirr_eq]
    exact hfin_min.image idealZeroGerm
  have hfin_set : hfin.toFinset = hfin_min.toFinset.image idealZeroGerm := by
    ext W
    simp [hirr_eq]
  have hsup : V = hfin.toFinset.sup id := by
    rw [hfin_set, ← hVJ]
    exact idealZeroGerm_eq_sup_minimalPrimes J hfin_min
  have hdim_eq : V.dimWithBot = hfin.toFinset.sup SetGerm.dimWithBot := by
    apply le_antisymm
    · unfold SetGerm.dimWithBot
      refine csSup_le' ?_
      rintro _ ⟨d, hd, rfl⟩
      have hd_sup : (hfin.toFinset.sup id).HasDimNear d := by
        rwa [← hsup]
      obtain ⟨W, hW, hWd⟩ := hasDimNear_finset_sup_closed_cover hfin.toFinset id
        (fun W hW => (hfin.mem_toFinset.mp hW).1.1) hd_sup
      have hd_le_W : (d : WithBot ℕ) ≤ W.dimWithBot := by
        unfold SetGerm.dimWithBot
        refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨d, hWd, rfl⟩
        rintro _ ⟨d', hd', rfl⟩
        exact WithBot.coe_le_coe.mpr hd'.le_ambient
      exact le_trans hd_le_W (Finset.le_sup (f := SetGerm.dimWithBot) hW)
    · refine Finset.sup_le fun W hW => ?_
      have hWcomp : W ∈ V.irredComponents := hfin.mem_toFinset.mp hW
      have hW_ne : W.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hWcomp.1).1
      rw [dimWithBot_eq_coe_dim_of_ne_bot hW_ne]
      have hV_has : V.HasDimNear W.dim := hasDimNear_of_irredComp hV hWcomp
      unfold SetGerm.dimWithBot
      refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨W.dim, hV_has, rfl⟩
      rintro _ ⟨d', hd', rfl⟩
      exact WithBot.coe_le_coe.mpr hd'.le_ambient
  have hne_dim : V ≠ ⊥ → V.dimWithBot ≠ ⊥ := by
    intro hVne
    have hFne : hfin.toFinset.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      rw [hEmp, Finset.sup_empty] at hsup
      exact hVne hsup
    obtain ⟨W, hW⟩ := hFne
    have hWcomp : W ∈ V.irredComponents := hfin.mem_toFinset.mp hW
    have hW_ne : W.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hWcomp.1).1
    have hW_le : W.dimWithBot ≤ V.dimWithBot := by
      rw [hdim_eq]
      exact Finset.le_sup (f := SetGerm.dimWithBot) hW
    intro hbot
    rw [hbot, le_bot_iff] at hW_le
    exact hW_ne hW_le
  exact ⟨hfin, hsup, hdim_eq, hne_dim⟩

end Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

import Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

/-!
# Catlin.Standard.AnalyticGeometry.Germs.DimDrop

Strict dimension drop `A.dimWithBot < V.dimWithBot` for proper analytic subgerms `A < V` of an
irreducible analytic germ `V`, proving `Catlin.Cited.analyticGerms_core_dimDrop`.

Supporting infrastructure for `pf-p10-germs-dimDrop`, `KrullBridge`, and `rm-analyticGerms_core_dimDrop`.

## Main declarations

* `dimWithBot_lt_of_irred_lt`.
* `analyticGerms_core_dimDrop_std` (target of `pf-p10-germs-dimDrop` & `rm-analyticGerms_core_dimDrop`).
* `dimWithBot_mono_of_isAnalyticGerm`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

namespace Catlin.Standard.AnalyticGeometry.Germs.DimDrop

private theorem repFn_ev_zero_dd {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (0 : HoloGerm n).coe_repFn

private theorem repFn_ev_one_dd {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) := by
  rw [← Filter.Germ.coe_eq]
  exact (1 : HoloGerm n).coe_repFn

private theorem repFn_ev_add_dd {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq]
  calc (↑(a + b).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      = (a + b).1 := (a + b).coe_repFn
    _ = a.1 + b.1 := rfl
    _ = ↑a.repFn + ↑b.repFn := by rw [← a.coe_repFn, ← b.coe_repFn]
    _ = ↑(fun z => a.repFn z + b.repFn z) := rfl

private theorem repFn_ev_mul_dd {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq]
  calc (↑(a * b).repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      = (a * b).1 := (a * b).coe_repFn
    _ = a.1 * b.1 := rfl
    _ = ↑a.repFn * ↑b.repFn := by rw [← a.coe_repFn, ← b.coe_repFn]
    _ = ↑(fun z => a.repFn z * b.repFn z) := rfl

private theorem repFn_ev_pow_dd {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_ev_one_dd
  | k + 1 => by
    filter_upwards [repFn_ev_mul_dd (a ^ k) a, repFn_ev_pow_dd a k] with z hm ih
    rw [pow_succ, pow_succ, hm, ih]

private theorem repFn_ev_sum_dd {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_ev_zero_dd
  | @insert i s hi ih =>
    filter_upwards [repFn_ev_add_dd (f i) (∑ j ∈ s, f j), ih] with z ha hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hs]

private theorem repFn_ev_embedUp_dd {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_ev_coord_dd {n : ℕ} (k : Fin n) :
    (coordGerm n k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z k :=
  Filter.Germ.coe_eq.mp (coordGerm n k).coe_repFn

private theorem repFn_ev_polyToHoloGermAt_dd {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q))
    (P : Polynomial (HoloGerm q)) :
    (polyToHoloGermAt hq j P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (projRest q z j) := by
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
    (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_ev_sum_dd (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) *
      (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) *
        (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k := fun k _ => by
    have hm := repFn_ev_mul_dd ((embedHoloGermUp hq).toRingHom (P.coeff k))
      ((coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
    have he : ((embedHoloGermUp hq).toRingHom (P.coeff k)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) := repFn_ev_embedUp_dd hq (P.coeff k)
    have hp := repFn_ev_pow_dd (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) k
    have hc := repFn_ev_coord_dd (n := n) ⟨q + j.val, by have := j.isLt; omega⟩
    filter_upwards [hm, he, hp, hc] with z hzm hze hzp hzc
    rw [hzm, hze, hzp, hzc]
    rfl
  have hfin : ∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) *
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn z =
          (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k :=
    (Filter.eventually_all_finset _).mpr hterm
  filter_upwards [hsum, hfin] with z hzs hzk
  rw [hzs]
  calc ∑ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) *
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn z
      = ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k :=
        Finset.sum_congr rfl fun k hk => hzk k hk
    _ = (polyEvalAt P (projFirst q z)).eval (projRest q z j) := by
        simp [polyEvalAt, Polynomial.eval_finsetSum]

private theorem polyEvalAt_ne_zero_of_monic_ev {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : P.Monic) : ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P z' ≠ 0 := by
  have hlead : P.coeff P.natDegree = 1 := hP.leadingCoeff
  filter_upwards [repFn_ev_one_dd (n := q)] with z' h1 h0
  have hcoeff : (polyEvalAt P z').coeff P.natDegree = 1 := by
    rw [polyEvalAt, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_self, ↓reduceIte]
    rw [hlead, h1]
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff.symm

private theorem hasDimNear_dim_of_ne_bot {n : ℕ} {V : SetGerm0 n}
    (hne : V.dimWithBot ≠ ⊥) : V.HasDimNear V.dim := by
  let S : Set ℕ := {d : ℕ | V.HasDimNear d}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have himg : ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]
      exact hEmp
    have hbot : V.dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ⊥
      rw [himg, csSup_empty]
    exact hne hbot
  have hS_bdd : BddAbove S := ⟨n, fun _ hd => hd.le_ambient⟩
  exact Nat.sSup_mem hS_ne hS_bdd

theorem dimWithBot_lt_of_irred_lt {n : ℕ} {V C : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) (hC : C.IsIrreducibleAnalyticGerm) (hCV : C < V) :
    C.dimWithBot < V.dimWithBot := by
  classical
  let p : Ideal (HoloGerm n) := vanishingIdeal V
  let p_C : Ideal (HoloGerm n) := vanishingIdeal C
  have hp : p.IsPrime := isPrime_vanishingIdeal hV
  have hpC : p_C.IsPrime := isPrime_vanishingIdeal hC
  have hp_le : p ≤ p_C := vanishingIdeal_anti hCV.le
  have hp_lt : p < p_C := lt_of_le_of_ne hp_le fun heq => hCV.not_ge <| by
    have hZ := congrArg idealZeroGerm heq
    rw [idealZeroGerm_vanishingIdeal hV.1, idealZeroGerm_vanishingIdeal hC.1] at hZ
    exact hZ.le
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  have hV_dim : V.dimWithBot = (D.q : WithBot ℕ) := by
    rw [← idealZeroGerm_vanishingIdeal hV.1]
    exact dimWithBot_idealZeroGerm_of_primeParam hp D
  have hC_ne : C.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hC).1
  have hC_dim : C.dimWithBot = (C.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hC_ne
  have hC_hasDim : C.HasDimNear C.dim := hasDimNear_dim_of_ne_bot hC_ne
  rw [hC_dim, hV_dim]
  refine WithBot.coe_lt_coe.mpr ?_
  by_contra hnot
  have hqr : D.q ≤ C.dim := Nat.le_of_not_lt hnot
  let p' : Ideal (HoloGerm n) := D.p'
  let p_C' : Ideal (HoloGerm n) := p_C.comap (comapCLEHoloGerm D.A).toRingHom
  have hp'_le : p' ≤ p_C' := Ideal.comap_mono hp_le
  have hp'_lt : p' < p_C' := lt_of_le_of_ne hp'_le fun heq => by
    obtain ⟨x, hxC, hxnot⟩ := SetLike.exists_of_lt hp_lt
    let e : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm D.A).toRingEquiv
    have hxC' : e.symm x ∈ p_C' := by
      change e (e.symm x) ∈ p_C
      rwa [e.apply_symm_apply]
    rw [← heq] at hxC'
    have hxp : e (e.symm x) ∈ p := hxC'
    rw [e.apply_symm_apply] at hxp
    exact hxnot hxp
  let φ : HoloGerm D.q →+* HoloGerm n ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp D.hq_le).toRingHom
  let _ : Algebra (HoloGerm D.q) (HoloGerm n ⧸ p') := φ.toAlgebra
  have _ : IsDomain (HoloGerm D.q) := instIsDomainHoloGerm D.q
  have hp' : p'.IsPrime := hp.comap _
  have _ : IsDomain (HoloGerm n ⧸ p') := Ideal.Quotient.isDomain p'
  have _ : Module.Finite (HoloGerm D.q) (HoloGerm n ⧸ p') := D.finite_base
  let Q : Ideal (HoloGerm n ⧸ p') := p_C'.map (Ideal.Quotient.mk p')
  obtain ⟨f, hfC, hfn⟩ := SetLike.exists_of_lt hp'_lt
  have hx_ne : Ideal.Quotient.mk p' f ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hfn
  have hx_mem : Ideal.Quotient.mk p' f ∈ Q := Ideal.mem_map_of_mem _ hfC
  have h_under_ne : Q.under (HoloGerm D.q) ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem (R := HoloGerm D.q) hx_ne hx_mem
      (Algebra.IsIntegral.isIntegral _)
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_under_ne
  have hh_in_pC' : embedHoloGermUp D.hq_le h ∈ p_C' := by
    change Ideal.Quotient.mk p' (embedHoloGermUp D.hq_le h) ∈
      p_C'.map (Ideal.Quotient.mk p') at hh_mem
    obtain ⟨y, hyC, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hh_mem
    have hsub : embedHoloGermUp D.hq_le h - y ∈ p' := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hy_eq, sub_self]
    have hadd := p_C'.add_mem (hp'_le hsub) hyC
    simpa only [sub_add_cancel] using hadd
  have hLB : IsLocalBiholo n Set.univ Set.univ 0 0 (D.A : Cn n → Cn n) (D.A.symm : Cn n → Cn n) :=
    { isOpen_left := isOpen_univ
      isOpen_right := isOpen_univ
      mem_left := Set.mem_univ 0
      mem_right := Set.mem_univ 0
      holo_fwd := D.A.differentiable.differentiableOn
      holo_bwd := D.A.symm.differentiable.differentiableOn
      map_pt := map_zero D.A
      inv_pt := map_zero D.A.symm
      left_inv := Filter.Eventually.of_forall fun z => D.A.symm_apply_apply z
      right_inv := Filter.Eventually.of_forall fun z => D.A.apply_symm_apply z }
  have hC'_hasDim : (idealZeroGerm p_C').HasDimNear C.dim := by
    have hC'_eq : SetGerm.mapCLE D.A C = idealZeroGerm p_C' := by
      rw [← idealZeroGerm_vanishingIdeal hC.1]
      exact (idealZeroGerm_comap_comapCLE D.A p_C).symm
    obtain ⟨Y₀, hY₀⟩ := Quotient.exists_rep C
    have hY₀_eq : SetGerm.ofSet Y₀ = C := hY₀
    have hcomap_eq : comapGerm (D.A.symm : Cn n → Cn n) hLB.continuousAt_bwd hLB.inv_pt C =
        SetGerm.mapCLE D.A C := by
      rw [← hY₀_eq, comapGerm_ofSet, SetGerm.mapCLE_ofSet]
      congr 1
      ext w
      exact ⟨fun hw => ⟨D.A.symm w, hw, D.A.apply_symm_apply w⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [← hC'_eq, ← hcomap_eq, hasDimNear_comapGerm_iff hLB C]
    exact hC_hasDim
  let Y' : Set (Cn n) := (idealZeroGerm p_C').rep
  have hY'_eq : SetGerm.ofSet Y' = idealZeroGerm p_C' := SetGerm.ofSet_rep (idealZeroGerm p_C')
  have hY'_dim : HasDimNearSet C.dim Y' 0 := by
    rwa [← hY'_eq, SetGerm.hasDimNear_ofSet] at hC'_hasDim
  have hC'_le_h : idealZeroGerm p_C' ≤ (embedHoloGermUp D.hq_le h).zeroGerm := by
    rw [← idealZeroGerm_span_singleton]
    exact idealZeroGerm_anti (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh_in_pC'))
  have hC'_le_P : ∀ j : Fin (n - D.q),
      idealZeroGerm p_C' ≤ (polyToHoloGermAt D.hq_le j (D.P_coord j)).zeroGerm := fun j => by
    rw [← idealZeroGerm_span_singleton]
    exact idealZeroGerm_anti
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hp'_le (D.hP_coord_mem j))))
  have hev_h : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Y' → h.repFn (projFirst D.q z) = 0 := by
    have hle := hC'_le_h
    rw [← hY'_eq, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
    filter_upwards [hle, repFn_ev_embedUp_dd D.hq_le h] with z hz hrep hzY
    exact hrep ▸ hz hzY
  have hev_P : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
      z ∈ Y' → (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval (projRest D.q z j) = 0 :=
    Filter.eventually_all.mpr fun j => by
      have hle := hC'_le_P j
      rw [← hY'_eq, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
      filter_upwards [hle, repFn_ev_polyToHoloGermAt_dd D.hq_le j (D.P_coord j)] with z hz hrep hzY
      exact hrep ▸ hz hzY
  have hq_nhds : {z' : Cn D.q | z' ∈ h.repDom ∧
      ∀ j : Fin (n - D.q), polyEvalAt (D.P_coord j) z' ≠ 0} ∈ 𝓝 (0 : Cn D.q) :=
    Filter.inter_mem (h.isOpen_repDom.mem_nhds h.zero_mem_repDom)
      (Filter.eventually_all.mpr fun j => polyEvalAt_ne_zero_of_monic_ev (D.hP_coord_dist j).monic)
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.mem_nhds_iff.mp hq_nhds
  let U' : Set (Cn D.q) := Metric.ball (0 : Cn D.q) ρ'
  have hU'_open : IsOpen U' := Metric.isOpen_ball
  have hU'_conv : Convex ℝ U' := convex_ball (0 : Cn D.q) ρ'
  have h0_U' : (0 : Cn D.q) ∈ U' := Metric.mem_ball_self hρ'_pos
  have hU'_dom : U' ⊆ h.repDom := fun z' hz' => (hρ'_sub hz').1
  have hU'_ne : ∀ z' ∈ U', ∀ j : Fin (n - D.q), polyEvalAt (D.P_coord j) z' ≠ 0 :=
    fun z' hz' => (hρ'_sub hz').2
  have hproj_nhds : projFirst D.q ⁻¹' U' ∈ 𝓝 (0 : Cn n) := by
    have ht : Filter.Tendsto (projFirst D.q : Cn n → Cn D.q) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn D.q)) := by
      simpa using (projFirst D.q).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    exact ht (hU'_open.mem_nhds h0_U')
  have hU0_nhds : {z : Cn n | projFirst D.q z ∈ U' ∧
      (z ∈ Y' → h.repFn (projFirst D.q z) = 0) ∧
      (∀ j : Fin (n - D.q), z ∈ Y' →
        (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval (projRest D.q z j) = 0)} ∈
      𝓝 (0 : Cn n) :=
    Filter.inter_mem hproj_nhds (Filter.inter_mem hev_h hev_P)
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hU0_nhds
  obtain ⟨p₀, hp₀, hp₀_man⟩ := hY'_dim U₀ hU₀_open h0_U₀
  obtain ⟨_, W, O, φ, ψ, hWo, hp₀W, hOo, hφ, hψ, himg, hleft⟩ := hp₀_man
  let W₁ : Set (Cn n) := W ∩ U₀
  have hW₁o : IsOpen W₁ := hWo.inter hU₀_open
  let O₁ : Set (Cn C.dim) := {u ∈ O | φ u ∈ W₁}
  have hO₁o : IsOpen O₁ := hφ.continuousOn.isOpen_inter_preimage hOo hW₁o
  have hO₁ne : O₁.Nonempty := by
    have hp₀_im : p₀ ∈ φ '' O := himg.symm ▸ ⟨hp₀.1, hp₀W⟩
    obtain ⟨u₁, hu₁O, rfl⟩ := hp₀_im
    exact ⟨u₁, hu₁O, hp₀W, hp₀.2⟩
  have hO₁_sub_O : O₁ ⊆ O := fun _ hu => hu.1
  have hmap₁ : Set.MapsTo φ O₁ W₁ := fun _ hu => hu.2
  have hφ₁ : DifferentiableOn ℂ φ O₁ := hφ.mono hO₁_sub_O
  have hψ₁ : DifferentiableOn ℂ ψ W₁ := hψ.mono Set.inter_subset_left
  have hleft₁ : ∀ u ∈ O₁, ψ (φ u) = u := fun u hu => hleft u hu.1
  have hφ_Y'U₀ : ∀ u ∈ O₁, φ u ∈ Y' ∩ U₀ := fun u hu =>
    ⟨(himg.subset ⟨u, hu.1, rfl⟩).1, hu.2.2⟩
  have hfin₁ : ∀ z' : Cn D.q, ({u ∈ O₁ | projFirst D.q (φ u) = z'}).Finite := by
    intro z'
    by_cases hz'U' : z' ∈ U'
    · let rootSet : ∀ j : Fin (n - D.q), Set ℂ := fun j =>
        {w : ℂ | (polyEvalAt (D.P_coord j) z').eval w = 0}
      have hfin_j : ∀ j : Fin (n - D.q), (rootSet j).Finite := fun j =>
        (hU'_ne z' hz'U' j) |> fun hne =>
          ((polyEvalAt (D.P_coord j) z').roots.finite_toSet).subset fun w hw => by
            simpa [rootSet, Polynomial.mem_roots hne] using hw
      let prodSet : Set (Fin (n - D.q) → ℂ) := Set.univ.pi rootSet
      have hfin_prod : prodSet.Finite := Set.Finite.pi hfin_j
      let F_fib : Cn C.dim → (Fin (n - D.q) → ℂ) := fun u j => projRest D.q (φ u) j
      have hF_inj : Set.InjOn F_fib {u ∈ O₁ | projFirst D.q (φ u) = z'} := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hrest : projRest D.q (φ u₁) = projRest D.q (φ u₂) := Cn.ext fun j => congrFun heq j
        have hfirst : projFirst D.q (φ u₁) = projFirst D.q (φ u₂) := hu₁.2.trans hu₂.2.symm
        have hφ_eq : φ u₁ = φ u₂ := by
          rw [← combineCoords_proj (q := D.q) (φ u₁), ← combineCoords_proj (q := D.q) (φ u₂),
            hfirst, hrest]
        rw [← hleft₁ u₁ hu₁.1, ← hleft₁ u₂ hu₂.1, hφ_eq]
      have hF_maps : Set.MapsTo F_fib {u ∈ O₁ | projFirst D.q (φ u) = z'} prodSet := by
        intro u hu j _
        have hφu := hφ_Y'U₀ u hu.1
        have hP := (hU₀_sub hφu.2).2.2 j hφu.1
        rwa [hu.2] at hP
      exact Set.Finite.of_finite_image (hfin_prod.subset hF_maps.image_subset) hF_inj
    · have hemp : {u ∈ O₁ | projFirst D.q (φ u) = z'} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hu heq
        exact hz'U' (heq ▸ (hU₀_sub (hφ_Y'U₀ u hu).2).1)
      rw [hemp]
      exact Set.finite_empty
  obtain ⟨_, u₀, _, B, hB_sub, hBo, hB_mem⟩ :=
    exists_open_image_or_infinite_fibre_of_holo hqr hO₁o hO₁ne hW₁o hφ₁ hψ₁ hmap₁ hleft₁ hfin₁
  let z'₀ : Cn D.q := projFirst D.q (φ u₀)
  have hz'₀_B : z'₀ ∈ B := hB_mem
  have hB_U' : B ⊆ U' := by
    intro z' hz'B
    obtain ⟨u, huO₁, rfl⟩ := hB_sub hz'B
    exact (hU₀_sub (hφ_Y'U₀ u huO₁).2).1
  have hB_zero : ∀ z' ∈ B, h.repFn z' = 0 := by
    intro z' hz'B
    obtain ⟨u, huO₁, rfl⟩ := hB_sub hz'B
    have hφu := hφ_Y'U₀ u huO₁
    exact (hU₀_sub hφu.2).2.1 hφu.1
  have hz'₀_U' : z'₀ ∈ U' := hB_U' hz'₀_B
  have hev_z'₀ : h.repFn =ᶠ[𝓝 z'₀] 0 :=
    Filter.eventually_of_mem (hBo.mem_nhds hz'₀_B) fun z' hz' => hB_zero z' hz'
  have hU'_zero : Set.EqOn h.repFn 0 U' :=
    holo_eqOn_zero_of_convex hU'_open hU'_conv (h.differentiableOn_repFn.mono hU'_dom)
      hz'₀_U' hev_z'₀
  have hh_zero : h = 0 := by
    ext1
    rw [← h.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
    filter_upwards [hU'_open.mem_nhds h0_U', repFn_ev_zero_dd (n := D.q)] with z' hz'U' hz0
    rw [hz0]
    exact hU'_zero hz'U'
  exact hh_ne hh_zero

/-- Strict dimension drop for proper analytic subgerms of an irreducible analytic germ
(`pf-p10-germs-dimDrop` target, matching `Catlin.Cited.analyticGerms_core_dimDrop`). -/
theorem analyticGerms_core_dimDrop_std :
    ∀ {n : ℕ} {V A : SetGerm0 n}, V.IsIrreducibleAnalyticGerm → A.IsAnalyticGerm →
      A < V → A.dimWithBot < V.dimWithBot := by
  classical
  intro n V A hV hA hAV
  have hV_ne : V.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hV).1
  have hbot_lt : (⊥ : WithBot ℕ) < V.dimWithBot := bot_lt_iff_ne_bot.mpr hV_ne
  obtain ⟨hfin, _, hdim, _⟩ := analyticGerms_core_decomp_std A hA
  rw [hdim, Finset.sup_lt_iff hbot_lt]
  intro C hC
  have hCcomp : C ∈ A.irredComponents := hfin.mem_toFinset.mp hC
  exact dimWithBot_lt_of_irred_lt hV hCcomp.1 (lt_of_le_of_lt hCcomp.2.1 hAV)

theorem dimWithBot_mono_of_isAnalyticGerm {n : ℕ} {A B : SetGerm0 n}
    (hA : A.IsAnalyticGerm) (hB : B.IsAnalyticGerm) (hAB : A ≤ B) :
    A.dimWithBot ≤ B.dimWithBot :=
  dimWithBot_le_of_le_of_decomp_drop
    (fun W hW => let ⟨hf, hs, hd, _⟩ := analyticGerms_core_decomp_std W hW; ⟨hf, hs, hd⟩)
    (fun _ _ => analyticGerms_core_dimDrop_std) hA hB hAB

end Catlin.Standard.AnalyticGeometry.Germs.DimDrop

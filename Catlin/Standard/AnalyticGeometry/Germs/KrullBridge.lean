import Catlin.Standard.AnalyticGeometry.Germs.DimDrop

/-!
# Catlin.Standard.AnalyticGeometry.Germs.KrullBridge

Krull dimension of `HoloGerm q` (`ringKrullDim (HoloGerm q) = q`), Going-Up / Going-Down
height preservation along finite integral extensions `O_q ↪ O_n / p'`, bridge between geometric
germ dimension `V.dim` and `ringKrullDim (O_n / I(V))`, and Krull principal-ideal lower bound
`W.dim - 1 ≤ C.dimWithBot`, proving `Catlin.Cited.analyticGerms_core_krull`.

Supporting infrastructure for `pf-p10-germs-krull`, `Length.CompleteInterCM`, and
`rm-analyticGerms_core_krull`.

## Main declarations

* `maxIdeal_eq_span_coordGerm`, `quotient_span_lastVarGerm_ringEquiv` (`0 sorry` / `Std3`).
* `ringKrullDim_holoGerm`, `ringKrullDim_eq_of_isIntegral_of_injective`,
  `ringKrullDim_quotient_of_isPrime`, `ringKrullDim_quotient_eq_dim_idealZeroGerm`,
  `ringKrullDim_quotient_vanishingIdeal`.
* `height_under_eq_one_of_height_eq_one_of_isIntegral`, `ringKrullDim_quotient_principal_prime_holoGerm`.
* `analyticGerms_core_krull_std` (target of `pf-p10-germs-krull` & `rm-analyticGerms_core_krull`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz

namespace Catlin.Standard.AnalyticGeometry.Germs.KrullBridge

/-! ### 1. Private `Std3` helpers for `quotient_span_lastVarGerm_ringEquiv` -/

private noncomputable def joinLastZeroCLM (q : ℕ) : Cn q →L[ℂ] Cn (q + 1) :=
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

private theorem splitLeft_joinLast_zero {q : ℕ} (z' : Cn q) :
    splitLeft q 1 (joinLastZeroCLM q z') = z' := by
  apply Cn.ext
  intro i
  change Fin.snoc (α := fun _ => ℂ) (fun j => z' j) (0 : ℂ) i.castSucc = z' i
  simp

private theorem lastCoord_joinLast_zero {q : ℕ} (z' : Cn q) :
    lastCoord q (joinLastZeroCLM q z') = 0 := by
  simp [lastCoord, joinLastZeroCLM, joinLast]

private theorem tendsto_joinLastZero_zero (q : ℕ) :
    Filter.Tendsto (joinLastZeroCLM q) (𝓝 (0 : Cn q)) (𝓝 (0 : Cn (q + 1))) := by
  simpa using (joinLastZeroCLM q).continuous.continuousAt (x := (0 : Cn q)) |>.tendsto

private theorem repFn_add_eventuallyEq_kb {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z + g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ + g₂).coe_repFn]
  change g₁.1 + g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_mul_eventuallyEq_kb {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z * g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ * g₂).coe_repFn]
  change g₁.1 * g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_const_eventuallyEq_kb {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c := by
  rw [← Filter.Germ.coe_eq]
  exact (algebraMap ℂ (HoloGerm n) c).coe_repFn

private noncomputable def evalLastZeroAlgHom (q : ℕ) : HoloGerm (q + 1) →ₐ[ℂ] HoloGerm q where
  toFun g := HoloGerm.ofHoloOn (fun z' => g.repFn (joinLastZeroCLM q z'))
    (g.isOpen_repDom.preimage (joinLastZeroCLM q).continuous)
    (by simpa [map_zero] using g.zero_mem_repDom)
    (g.differentiableOn_repFn.comp (joinLastZeroCLM q).differentiable.differentiableOn
      (fun _ hz => hz))
  map_one' := by
    ext1
    change (↑(fun z' : Cn q => (1 : HoloGerm (q + 1)).repFn (joinLastZeroCLM q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => (1 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_zero q).eventually (repFn_const_eventuallyEq_kb (n := q + 1) 1)
  map_mul' g₁ g₂ := by
    ext1
    change (↑(fun z' : Cn q => (g₁ * g₂).repFn (joinLastZeroCLM q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) =
      ↑(fun z' : Cn q => g₁.repFn (joinLastZeroCLM q z')) *
        ↑(fun z' : Cn q => g₂.repFn (joinLastZeroCLM q z'))
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_zero q).eventually (repFn_mul_eventuallyEq_kb g₁ g₂)
  map_zero' := by
    ext1
    change (↑(fun z' : Cn q => (0 : HoloGerm (q + 1)).repFn (joinLastZeroCLM q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => (0 : ℂ))
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_zero q).eventually (repFn_const_eventuallyEq_kb (n := q + 1) 0)
  map_add' g₁ g₂ := by
    ext1
    change (↑(fun z' : Cn q => (g₁ + g₂).repFn (joinLastZeroCLM q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) =
      ↑(fun z' : Cn q => g₁.repFn (joinLastZeroCLM q z')) +
        ↑(fun z' : Cn q => g₂.repFn (joinLastZeroCLM q z'))
    rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_zero q).eventually (repFn_add_eventuallyEq_kb g₁ g₂)
  commutes' c := by
    ext1
    change (↑(fun z' : Cn q => (algebraMap ℂ (HoloGerm (q + 1)) c).repFn (joinLastZeroCLM q z')) :
        Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(fun _ : Cn q => c)
    rw [Filter.Germ.coe_eq]
    exact (tendsto_joinLastZero_zero q).eventually (repFn_const_eventuallyEq_kb (n := q + 1) c)

private theorem evalLastZeroAlgHom_embedHoloGerm (q : ℕ) (h : HoloGerm q) :
    evalLastZeroAlgHom q (embedHoloGerm q h) = h := by
  ext1
  rw [← h.coe_repFn]
  change (↑(fun z' => (embedHoloGerm q h).repFn (joinLastZeroCLM q z')) :
      Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑h.repFn
  rw [Filter.Germ.coe_eq]
  have hev : (embedHoloGerm q h).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => h.repFn (splitLeft q 1 z) :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => h.repFn (splitLeft q 1 z))
      (h.isOpen_repDom.preimage (splitLeft q 1).continuous)
      (by simpa [map_zero] using h.zero_mem_repDom)
      (h.differentiableOn_repFn.comp (splitLeft q 1).differentiable.differentiableOn (fun _ hz => hz))
  refine ((tendsto_joinLastZero_zero q).eventually hev).mono fun z' hz' => ?_
  dsimp only at hz'
  rwa [splitLeft_joinLast_zero] at hz'

private theorem evalLastZeroAlgHom_surjective (q : ℕ) :
    Function.Surjective (evalLastZeroAlgHom q).toRingHom :=
  fun h => ⟨embedHoloGerm q h, evalLastZeroAlgHom_embedHoloGerm q h⟩

private theorem evalLastZeroAlgHom_lastVarGerm (q : ℕ) :
    evalLastZeroAlgHom q (lastVarGerm q) = 0 := by
  ext1
  change (↑(fun z' => (lastVarGerm q).repFn (joinLastZeroCLM q z')) :
      Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
  rw [Filter.Germ.coe_eq]
  have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => lastCoord q z) isOpen_univ (Set.mem_univ 0)
      (lastCoord q).differentiable.differentiableOn
  refine ((tendsto_joinLastZero_zero q).eventually hev).mono fun z' hz' => ?_
  dsimp only at hz' ⊢
  rw [hz', lastCoord_joinLast_zero]
  rfl

private theorem ker_evalLastZeroAlgHom (q : ℕ) :
    RingHom.ker (evalLastZeroAlgHom q).toRingHom = Ideal.span {lastVarGerm q} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨ρ, A, hρ, hA0, _, _, _, hbd, hsum⟩ := holoGerm_polydisc_series_repr f
    let c : (Fin (q + 1) → ℕ) → ℂ := germTaylorCoeff f
    have hcoeff_zero : ∀ α' : Fin q → ℕ, c (Fin.snoc α' 0) = 0 := by
      let ρ' : Fin q → ℝ := fun i => ρ (Fin.castSucc i) / 2
      have hρ' : ∀ i, 0 < ρ' i := fun i => half_pos (hρ (Fin.castSucc i))
      let c' : (Fin q → ℕ) → ℂ := fun α' => c (Fin.snoc α' 0)
      have hc'_le : ∀ α' : Fin q → ℕ,
          ‖c' α'‖ ≤ A / ∏ i : Fin q, (ρ (Fin.castSucc i)) ^ (α' i) := by
        intro α'
        have h1 := hbd (Fin.snoc α' 0)
        have hprod : (∏ k : Fin (q + 1), (ρ k) ^ ((Fin.snoc α' 0) k)) =
            ∏ i : Fin q, (ρ (Fin.castSucc i)) ^ (α' i) := by
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        simpa [c', c, hprod] using h1
      have hc'_sum : SeriesSummableAt ρ' c' := by
        have hgeom : Summable (fun α' : Fin q → ℕ => A * ∏ i : Fin q, (1 / 2 : ℝ) ^ (α' i)) :=
          (geomSeriesProd_summable (fun _ => by norm_num) (fun _ => by norm_num)).mul_left A
        refine Summable.of_nonneg_of_le (fun α' => mul_nonneg (norm_nonneg _)
          (Finset.prod_nonneg fun i _ => pow_nonneg (hρ' i).le _)) (fun α' => ?_) hgeom
        have hnn : 0 ≤ ∏ i : Fin q, (ρ' i) ^ (α' i) :=
          Finset.prod_nonneg fun i _ => pow_nonneg (hρ' i).le _
        calc ‖c' α'‖ * ∏ i : Fin q, (ρ' i) ^ (α' i)
            ≤ (A / ∏ i : Fin q, (ρ (Fin.castSucc i)) ^ (α' i)) * ∏ i : Fin q, (ρ' i) ^ (α' i) :=
              mul_le_mul_of_nonneg_right (hc'_le α') hnn
          _ = A * ((∏ i : Fin q, (ρ' i) ^ (α' i)) /
                ∏ i : Fin q, (ρ (Fin.castSucc i)) ^ (α' i)) := by ring
          _ = A * ∏ i : Fin q, (1 / 2 : ℝ) ^ (α' i) := by
              rw [← Finset.prod_div_distrib]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← div_pow]
              have hne : ρ (Fin.castSucc i) ≠ 0 := (hρ (Fin.castSucc i)).ne'
              congr 1
              dsimp [ρ']
              field_simp [hne]
      have hse_eq : ∀ z' ∈ openPolydisc (0 : Cn q) ρ',
          seriesEval c' z' = f.repFn (joinLastZeroCLM q z') := by
        intro z' hz'
        have hz_in : joinLastZeroCLM q z' ∈ openPolydisc (0 : Cn (q + 1)) ρ := by
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [joinLastZeroCLM, joinLast, hρ (Fin.last q)]
          · have hi : ‖z' i‖ < ρ' i := by simpa [openPolydisc] using hz' i
            have hlt : ρ' i < ρ (Fin.castSucc i) := half_lt_self (hρ (Fin.castSucc i))
            simpa [joinLastZeroCLM, joinLast] using hi.trans hlt
        have hsum_z := hsum (joinLastZeroCLM q z') hz_in
        let e : (Fin q → ℕ) × ℕ ≃ (Fin (q + 1) → ℕ) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun α => (Fin.init α, α (Fin.last q))
            left_inv := fun p => by dsimp only; rw [Fin.init_snoc, Fin.snoc_last]
            right_inv := fun α => Fin.snoc_init_self α }
        have hsum_e : HasSum ((fun α => c α * monomCn α (joinLastZeroCLM q z')) ∘ e)
            (f.repFn (joinLastZeroCLM q z')) :=
          (e.hasSum_iff).mpr hsum_z
        have htsum_e : (∑' p : (Fin q → ℕ) × ℕ,
            c (Fin.snoc p.1 p.2) * monomCn (Fin.snoc p.1 p.2) (joinLastZeroCLM q z')) =
            f.repFn (joinLastZeroCLM q z') :=
          hsum_e.tsum_eq
        have hmon_zero : ∀ α' : Fin q → ℕ, ∀ m : ℕ, m ≠ 0 →
            monomCn (Fin.snoc α' m) (joinLastZeroCLM q z') = 0 := by
          intro α' m hm
          unfold monomCn
          rw [Fin.prod_univ_castSucc]
          simp [joinLastZeroCLM, joinLast, zero_pow hm]
        have hmon_snoc0 : ∀ α' : Fin q → ℕ,
            monomCn (Fin.snoc α' 0) (joinLastZeroCLM q z') = monomCn α' z' := by
          intro α'
          unfold monomCn
          rw [Fin.prod_univ_castSucc]
          simp [joinLastZeroCLM, joinLast, Fin.snoc_castSucc, Fin.snoc_last]
        have hsum_prod : Summable (fun p : (Fin q → ℕ) × ℕ =>
            c (Fin.snoc p.1 p.2) * monomCn (Fin.snoc p.1 p.2) (joinLastZeroCLM q z')) :=
          hsum_e.summable
        have htsum_split := hsum_prod.tsum_prod' fun α' =>
          summable_of_ne_finset_zero (s := {0}) fun m hm => by
            simp [hmon_zero α' m (by simpa using hm)]
        have houter : (∑' α' : Fin q → ℕ, ∑' m : ℕ,
            c (Fin.snoc α' m) * monomCn (Fin.snoc α' m) (joinLastZeroCLM q z')) =
            seriesEval c' z' := by
          unfold seriesEval
          refine tsum_congr fun α' => ?_
          rw [tsum_eq_single 0]
          · simp [c', hmon_snoc0]
          · intro m hm
            simp [hmon_zero α' m hm]
        rw [← houter, ← htsum_split, htsum_e]
      have hf0_ev : (fun z' => f.repFn (joinLastZeroCLM q z')) =ᶠ[𝓝 (0 : Cn q)] 0 := by
        have hrep : (evalLastZeroAlgHom q f).repFn =ᶠ[𝓝 (0 : Cn q)]
            fun z' => f.repFn (joinLastZeroCLM q z') :=
          HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z' => f.repFn (joinLastZeroCLM q z'))
            (f.isOpen_repDom.preimage (joinLastZeroCLM q).continuous)
            (by simpa [map_zero] using f.zero_mem_repDom)
            (f.differentiableOn_repFn.comp (joinLastZeroCLM q).differentiable.differentiableOn
              (fun _ hz => hz))
        have hf0' : (evalLastZeroAlgHom q f).repFn =ᶠ[𝓝 (0 : Cn q)] 0 := by
          rw [← Filter.Germ.coe_eq, (evalLastZeroAlgHom q f).coe_repFn]
          rw [show evalLastZeroAlgHom q f = 0 from hf]
          rfl
        exact hrep.symm.trans hf0'
      have hse_f_ev : seriesEval c' =ᶠ[𝓝 (0 : Cn q)] fun z' => f.repFn (joinLastZeroCLM q z') :=
        Filter.eventually_of_mem
          ((isOpen_openPolydisc (0 : Cn q) ρ').mem_nhds (self_mem_openPolydisc 0 hρ'))
          fun z' hz' => hse_eq z' hz'
      have hse_ev : seriesEval c' =ᶠ[𝓝 (0 : Cn q)] 0 := hse_f_ev.trans hf0_ev
      have h0_sum : SeriesSummableAt ρ' (fun _ => (0 : ℂ)) := by
        simp [SeriesSummableAt]
      have h0_eq : (0 : Cn q → ℂ) = seriesEval (fun _ => 0) := by
        funext _; simp [seriesEval]
      intro α'
      change c' α' = 0
      rw [← taylorCoeff_seriesEval_of_seriesSummableAt hρ' hc'_sum α',
        taylorCoeff_congr_eventuallyEq hse_ev α', h0_eq,
        taylorCoeff_seriesEval_of_seriesSummableAt hρ' h0_sum α']
    let d : (Fin (q + 1) → ℕ) → ℂ := fun α => c (Function.update α (Fin.last q) (α (Fin.last q) + 1))
    let r : Fin (q + 1) → ℝ := fun k => ρ k / 2
    have hr : ∀ k, 0 < r k := fun k => half_pos (hρ k)
    have hd_sum : SeriesSummableAt r d := by
      have hgeom : Summable (fun α : Fin (q + 1) → ℕ =>
          (A / ρ (Fin.last q)) * ∏ k : Fin (q + 1), (1 / 2 : ℝ) ^ (α k)) :=
        (geomSeriesProd_summable (fun _ => by norm_num) (fun _ => by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun α => mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun k _ => pow_nonneg (hr k).le _)) (fun α => ?_) hgeom
      let α' := Function.update α (Fin.last q) (α (Fin.last q) + 1)
      have hprod_upd : (∏ k : Fin (q + 1), (ρ k) ^ (α' k)) =
          ρ (Fin.last q) * ∏ k : Fin (q + 1), (ρ k) ^ (α k) := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hcast : (∏ i : Fin q, (ρ i.castSucc) ^ (α' i.castSucc)) =
            ∏ i : Fin q, (ρ i.castSucc) ^ (α i.castSucc) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [α']
        rw [hcast]
        simp [α', pow_succ]
        ring
      have hbd' : ‖d α‖ ≤ (A / ρ (Fin.last q)) / ∏ k : Fin (q + 1), (ρ k) ^ (α k) := by
        have h1 := hbd α'
        change ‖c α'‖ ≤ A / ∏ k : Fin (q + 1), (ρ k) ^ (α' k) at h1
        rw [hprod_upd] at h1
        calc ‖d α‖ = ‖c α'‖ := rfl
          _ ≤ A / (ρ (Fin.last q) * ∏ k : Fin (q + 1), (ρ k) ^ (α k)) := h1
          _ = (A / ρ (Fin.last q)) / ∏ k : Fin (q + 1), (ρ k) ^ (α k) := by rw [div_div]
      have hnn : 0 ≤ ∏ k : Fin (q + 1), (r k) ^ (α k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (hr k).le _
      calc ‖d α‖ * ∏ k : Fin (q + 1), (r k) ^ (α k)
          ≤ ((A / ρ (Fin.last q)) / ∏ k : Fin (q + 1), (ρ k) ^ (α k)) *
              ∏ k : Fin (q + 1), (r k) ^ (α k) := mul_le_mul_of_nonneg_right hbd' hnn
        _ = (A / ρ (Fin.last q)) * ((∏ k : Fin (q + 1), (r k) ^ (α k)) /
              ∏ k : Fin (q + 1), (ρ k) ^ (α k)) := by ring
        _ = (A / ρ (Fin.last q)) * ∏ k : Fin (q + 1), (1 / 2 : ℝ) ^ (α k) := by
            rw [← Finset.prod_div_distrib]
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [← div_pow]
            have hne : ρ k ≠ 0 := (hρ k).ne'
            congr 1
            dsimp [r]
            field_simp [hne]
    let g : HoloGerm (q + 1) :=
      HoloGerm.ofHoloOn (seriesEval d) (isOpen_openPolydisc (0 : Cn (q + 1)) r)
        (self_mem_openPolydisc 0 hr) (differentiableOn_seriesEval_of_seriesSummableAt hr hd_sum)
    have hcoeff_g : ∀ β : Fin (q + 1) → ℕ, germTaylorCoeff g β = d β := by
      intro β
      rw [germTaylorCoeff_ofHoloOn, taylorCoeff_seriesEval_of_seriesSummableAt hr hd_sum β]
    let s_last : (Fin (q + 1) → ℕ) → ℂ := fun γ => if γ = Pi.single (Fin.last q) 1 then 1 else 0
    have hs_last_sum : SeriesSummableAt r s_last := by
      refine summable_of_ne_finset_zero (s := {Pi.single (Fin.last q) 1}) fun γ hγ => ?_
      have hne : γ ≠ Pi.single (Fin.last q) 1 := by simpa using hγ
      simp [s_last, hne]
    have hs_last_eval : ∀ z : Cn (q + 1), seriesEval s_last z = lastCoord q z := by
      intro z
      unfold seriesEval
      rw [tsum_eq_single (Pi.single (Fin.last q) 1)]
      · simp [s_last, monomCn, lastCoord, Pi.single_apply]
      · intro γ hγ
        simp [s_last, hγ]
    have hcoeff_last : ∀ γ : Fin (q + 1) → ℕ, germTaylorCoeff (lastVarGerm q) γ = s_last γ := by
      intro γ
      have hev1 : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
        HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => lastCoord q z) isOpen_univ (Set.mem_univ 0)
          (lastCoord q).differentiable.differentiableOn
      have hev2 : (fun z : Cn (q + 1) => lastCoord q z) = seriesEval s_last :=
        funext fun z => (hs_last_eval z).symm
      change taylorCoeff (lastVarGerm q).repFn γ = s_last γ
      rw [taylorCoeff_congr_eventuallyEq hev1 γ, hev2,
        taylorCoeff_seriesEval_of_seriesSummableAt hr hs_last_sum γ]
    have hmul_eq : f = g * lastVarGerm q := by
      rw [← sub_eq_zero]
      refine eq_zero_of_germTaylorCoeff_eq_zero fun α => ?_
      have hsub_coeff : germTaylorCoeff (f - g * lastVarGerm q) α =
          germTaylorCoeff f α - germTaylorCoeff (g * lastVarGerm q) α := by
        have hadd := germTaylorCoeff_add (f - g * lastVarGerm q) (g * lastVarGerm q) α
        rw [sub_add_cancel] at hadd
        rw [hadd]
        ring
      rw [hsub_coeff, germTaylorCoeff_mul, seriesMul]
      simp_rw [hcoeff_g, hcoeff_last]
      by_cases hα0 : α (Fin.last q) = 0
      · have hc_zero : germTaylorCoeff f α = 0 := by
          have hsnoc : α = Fin.snoc (Fin.init α) 0 := by
            rw [← hα0]
            exact (Fin.snoc_init_self α).symm
          rw [hsnoc]
          exact hcoeff_zero (Fin.init α)
        have hsum0 : (∑ β ∈ Finset.Iic α, d β * s_last (α - β)) = 0 := by
          refine Finset.sum_eq_zero fun β hβ => ?_
          have hle : β (Fin.last q) ≤ α (Fin.last q) := Finset.mem_Iic.mp hβ (Fin.last q)
          have hsub0 : (α - β) (Fin.last q) = 0 := by simp [Pi.sub_apply]; omega
          have hne : α - β ≠ Pi.single (Fin.last q) 1 := by
            intro heq
            have := congrArg (fun u => u (Fin.last q)) heq
            simp [hsub0] at this
          simp [s_last, hne]
        rw [hc_zero, hsum0, sub_zero]
      · let β₀ : Fin (q + 1) → ℕ := Function.update α (Fin.last q) (α (Fin.last q) - 1)
        have hβ₀_mem : β₀ ∈ Finset.Iic α := by
          rw [Finset.mem_Iic]
          intro k
          by_cases hk : k = Fin.last q
          · subst hk; simp [β₀]
          · simp [β₀, hk]
        have hsub_β₀ : α - β₀ = Pi.single (Fin.last q) 1 := by
          ext k
          by_cases hk : k = Fin.last q
          · subst hk; simp [β₀, Pi.sub_apply]; omega
          · simp [β₀, hk, Pi.sub_apply]
        have hsum_val : (∑ β ∈ Finset.Iic α, d β * s_last (α - β)) = d β₀ := by
          rw [Finset.sum_eq_single β₀]
          · simp [s_last, hsub_β₀]
          · intro β hβ hne_β₀
            by_cases hsub1 : α - β = Pi.single (Fin.last q) 1
            · exfalso
              apply hne_β₀
              ext k
              have hle : β k ≤ α k := Finset.mem_Iic.mp hβ k
              have hk1 := congrArg (fun u => u k) hsub1
              simp only [Pi.sub_apply] at hk1
              by_cases hk : k = Fin.last q
              · subst hk
                rw [Pi.single_eq_same] at hk1
                simp [β₀]
                omega
              · simp [β₀, hk] at hk1 ⊢; omega
            · simp [s_last, hsub1]
          · intro hnot; exact absurd hβ₀_mem hnot
        have hd_β₀ : d β₀ = germTaylorCoeff f α := by
          have hupd : Function.update β₀ (Fin.last q) (β₀ (Fin.last q) + 1) = α := by
            ext k
            by_cases hk : k = Fin.last q
            · subst hk; simp [β₀]; omega
            · simp [β₀, hk]
          change c (Function.update β₀ (Fin.last q) (β₀ (Fin.last q) + 1)) = c α
          rw [hupd]
        rw [hsum_val, hd_β₀, sub_self]
    rw [hmul_eq]
    exact Ideal.mul_mem_left _ g (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact evalLastZeroAlgHom_lastVarGerm q

/-! ### 2. Krull dimension of `HoloGerm q`, integral bridges, and principal-ideal bound -/

private theorem embedHoloGerm_coordGerm_kb {m : ℕ} (k : Fin m) :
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

theorem maxIdeal_eq_span_coordGerm (q : ℕ) :
    maxIdeal q = Ideal.span (Set.range (coordGerm q)) := by
  apply le_antisymm
  · induction q with
    | zero =>
      intro f hf
      have hf0 : f = 0 := by
        ext1
        rw [← f.coe_repFn]
        have hev0 : f.eval0 = 0 := (mem_maxIdeal_iff f).mp hf
        have hrep0 : f.repFn 0 = 0 := (congrArg Filter.Germ.value f.coe_repFn).trans hev0
        have hfn0 : f.repFn = 0 := by
          funext z
          rw [Subsingleton.elim z 0, hrep0]
          rfl
        rw [hfn0]
        rfl
      rw [hf0]
      exact Ideal.zero_mem _
    | succ q ih =>
      intro f hf
      let g : HoloGerm q := evalLastZeroAlgHom q f
      have hg_ev : g.repFn =ᶠ[𝓝 (0 : Cn q)] fun z' => f.repFn (joinLastZeroCLM q z') :=
        HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z' => f.repFn (joinLastZeroCLM q z'))
          (f.isOpen_repDom.preimage (joinLastZeroCLM q).continuous)
          (by simpa [map_zero] using f.zero_mem_repDom)
          (f.differentiableOn_repFn.comp (joinLastZeroCLM q).differentiable.differentiableOn
            (fun _ hz => hz))
      have hf0 : f.repFn 0 = 0 :=
        (congrArg Filter.Germ.value f.coe_repFn).trans ((mem_maxIdeal_iff f).mp hf)
      have hg0 : g.repFn 0 = 0 := by
        rw [hg_ev.self_of_nhds]
        change f.repFn (joinLastZeroCLM q 0) = 0
        rw [map_zero, hf0]
      have hg_max : g ∈ maxIdeal q := by
        rw [mem_maxIdeal_iff]
        exact (congrArg Filter.Germ.value g.coe_repFn).symm.trans hg0
      have hg_span : g ∈ Ideal.span (Set.range (coordGerm q)) := ih hg_max
      have hemb_span : embedHoloGerm q g ∈ Ideal.span (Set.range (coordGerm (q + 1))) := by
        have hmap := Ideal.mem_map_of_mem (embedHoloGerm q).toRingHom hg_span
        rw [Ideal.map_span] at hmap
        refine Ideal.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        change embedHoloGerm q (coordGerm q k) ∈ Ideal.span (Set.range (coordGerm (q + 1)))
        rw [embedHoloGerm_coordGerm_kb]
        exact Ideal.subset_span ⟨k.castSucc, rfl⟩
      have hsub_ker : f - embedHoloGerm q g ∈ RingHom.ker (evalLastZeroAlgHom q).toRingHom := by
        rw [RingHom.mem_ker, map_sub]
        change evalLastZeroAlgHom q f - evalLastZeroAlgHom q (embedHoloGerm q g) = 0
        rw [evalLastZeroAlgHom_embedHoloGerm, sub_self]
      rw [ker_evalLastZeroAlgHom] at hsub_ker
      have hsub_span : f - embedHoloGerm q g ∈ Ideal.span (Set.range (coordGerm (q + 1))) := by
        refine Ideal.span_le.mpr ?_ hsub_ker
        rw [Set.singleton_subset_iff]
        exact Ideal.subset_span ⟨Fin.last q, rfl⟩
      have hadd := Ideal.add_mem _ hsub_span hemb_span
      simpa only [sub_add_cancel] using hadd
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact coordGerm_mem_maxIdeal q k

/-- Canonical ring isomorphism `(O_{q+1} / (z_q)) ≃+* O_q` (`0 sorry` / `Std3`). -/
noncomputable def quotient_span_lastVarGerm_ringEquiv (q : ℕ) :
    (HoloGerm (q + 1) ⧸ Ideal.span {lastVarGerm q}) ≃+* HoloGerm q :=
  (Ideal.quotEquivOfEq (ker_evalLastZeroAlgHom q).symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalLastZeroAlgHom_surjective q))

theorem ringKrullDim_holoGerm (q : ℕ) :
    ringKrullDim (HoloGerm q) = (q : WithBot ℕ∞) := by
  classical
  apply le_antisymm
  · have : IsLocalRing (HoloGerm q) := instIsLocalRingHoloGerm q
    have : IsNoetherianRing (HoloGerm q) :=
      Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm q
    let s : Finset (HoloGerm q) := Finset.univ.image (coordGerm q)
    have hspan : Ideal.span (s : Set (HoloGerm q)) = IsLocalRing.maximalIdeal (HoloGerm q) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← maxIdeal_eq_span_coordGerm q,
        maximalIdeal_holoGerm_eq_maxIdeal q]
    have hs_jac : (s : Set (HoloGerm q)) ⊆ Ring.jacobson (HoloGerm q) := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← hspan]
      exact Ideal.subset_span
    have hle := ringKrullDim_le_ringKrullDim_quotient_add_card s hs_jac
    rw [hspan] at hle
    have hfield : ringKrullDim (HoloGerm q ⧸ IsLocalRing.maximalIdeal (HoloGerm q)) = 0 :=
      ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          (IsLocalRing.maximalIdeal.isMaximal _))
    rw [hfield, zero_add] at hle
    have hc : s.card ≤ q := Finset.card_image_le.trans_eq (Finset.card_fin q)
    have hcard : (s.card : WithBot ℕ∞) ≤ (q : WithBot ℕ∞) := by exact_mod_cast hc
    exact hle.trans hcard
  · induction q with
    | zero =>
      have : Nontrivial (HoloGerm 0) := (HoloGerm.eval0AlgHom 0).toRingHom.domain_nontrivial
      simpa using ringKrullDim_nonneg_of_nontrivial (R := HoloGerm 0)
    | succ q ih =>
      have : IsDomain (HoloGerm (q + 1)) := instIsDomainHoloGerm (q + 1)
      have hlast_ne : lastVarGerm q ≠ 0 := by
        intro h0
        have hev : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] fun z => lastCoord q z :=
          HoloGerm.repFn_eventuallyEq_ofHoloOn _ isOpen_univ (Set.mem_univ 0)
            (lastCoord q).differentiable.differentiableOn
        have hev0 : (lastVarGerm q).repFn =ᶠ[𝓝 (0 : Cn (q + 1))] 0 := by
          rw [← Filter.Germ.coe_eq, (lastVarGerm q).coe_repFn, h0]
          rfl
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev.symm.trans hev0)
        have hnorm_e : ‖(Cn.e (Fin.last q) : Cn (q + 1))‖ = 1 := by
          simp [Cn.e, PiLp.norm_single]
        have hz_mem : ((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q) ∈ Metric.ball (0 : Cn (q + 1)) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hr).le, hnorm_e, mul_one]
          exact half_lt_self hr
        have hval : lastCoord q (((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q)) = 0 := hball hz_mem
        have hlast_val : lastCoord q (((r / 2 : ℝ) : ℂ) • Cn.e (Fin.last q)) =
            ((r / 2 : ℝ) : ℂ) := by
          simp [lastCoord, Cn.e]
        rw [hlast_val] at hval
        exact Complex.ofReal_ne_zero.mpr (half_pos hr).ne' hval
      have hnz : lastVarGerm q ∈ nonZeroDivisors (HoloGerm (q + 1)) :=
        mem_nonZeroDivisors_of_ne_zero hlast_ne
      have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
      rw [ringKrullDim_eq_of_ringEquiv (quotient_span_lastVarGerm_ringEquiv q)] at hsucc
      have hadd : (q : WithBot ℕ∞) + 1 = ((q + 1 : ℕ) : WithBot ℕ∞) := by norm_cast
      rw [← hadd]
      exact le_trans (add_le_add ih le_rfl) hsucc

theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  by_cases hnt : Nontrivial R
  · have hntS : Nontrivial S := hinj.nontrivial
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    apply le_antisymm
    · rw [ringKrullDim, ringKrullDim]
      refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
      intro P Q hPQ
      exact Ideal.IsIntegral.under_lt_under hPQ
    · have : Nonempty (PrimeSpectrum R) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
      have : Nonempty (PrimeSpectrum S) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hntS
      rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length,
        WithBot.coe_le_coe]
      refine iSup_le fun l => ?_
      have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le
      obtain ⟨P, _, hP_prime, hP_under⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ hker
      have : P.IsPrime := hP_prime
      have : P.LiesOver l.head.asIdeal := ⟨hP_under.symm⟩
      obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
      rw [← hlen]
      exact le_iSup (fun L' : LTSeries (PrimeSpectrum S) => (L'.length : ℕ∞)) L
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsubS : Subsingleton S := ⟨fun x y => by
      have h01 : (0 : S) = 1 := by
        rw [← map_zero (algebraMap R S), ← map_one (algebraMap R S), Subsingleton.elim (0 : R) 1]
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [← h01]
        _ = 0 := mul_zero x
        _ = y * 0 := (mul_zero y).symm
        _ = y * 1 := by rw [← h01]
        _ = y := mul_one y⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]

theorem ringKrullDim_quotient_of_isPrime {n : ℕ} {p : Ideal (HoloGerm n)} (hp : p.IsPrime) :
    ringKrullDim (HoloGerm n ⧸ p) = ((idealZeroGerm p).dim : WithBot ℕ∞) := by
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  let e : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm D.A).toRingEquiv
  have he_map : p = D.p'.map e.toRingHom := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e (e.symm x) ∈ p
      rwa [e.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact hy
  let qEquiv : (HoloGerm n ⧸ D.p') ≃+* (HoloGerm n ⧸ p) :=
    Ideal.quotientEquiv D.p' p e he_map
  have hdim_q : ringKrullDim (HoloGerm n ⧸ p) = ringKrullDim (HoloGerm D.q) := by
    rw [← ringKrullDim_eq_of_ringEquiv qEquiv]
    let φ : HoloGerm D.q →+* HoloGerm n ⧸ D.p' :=
      (Ideal.Quotient.mk D.p').comp (embedHoloGermUp D.hq_le).toRingHom
    let _ : Algebra (HoloGerm D.q) (HoloGerm n ⧸ D.p') := φ.toAlgebra
    have _ : Module.Finite (HoloGerm D.q) (HoloGerm n ⧸ D.p') := D.finite_base
    exact ringKrullDim_eq_of_isIntegral_of_injective D.inj_base
  rw [hdim_q, ringKrullDim_holoGerm D.q]
  have hZ_dim : (idealZeroGerm p).dimWithBot = (D.q : WithBot ℕ) :=
    SmoothLocus.dimWithBot_idealZeroGerm_of_primeParam hp D
  have hZ_ne : (idealZeroGerm p).dimWithBot ≠ ⊥ := by
    rw [hZ_dim]
    exact WithBot.coe_ne_bot
  have hZ_eq : (idealZeroGerm p).dim = D.q := by
    have h1 := dimWithBot_eq_coe_dim_of_ne_bot hZ_ne
    rw [hZ_dim] at h1
    exact (WithBot.coe_injective h1).symm
  rw [hZ_eq]

theorem ringKrullDim_quotient_eq_dim_idealZeroGerm {n : ℕ} {J : Ideal (HoloGerm n)} (hJ : J ≠ ⊤) :
    ringKrullDim (HoloGerm n ⧸ J) = ((idealZeroGerm J).dim : WithBot ℕ∞) := by
  classical
  have : IsNoetherianRing (HoloGerm n) :=
    Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  have hfin_min : J.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (HoloGerm n) J
  have hne_min : J.minimalPrimes.Nonempty := Set.nonempty_coe_sort.mp (Ideal.nonempty_minimalPrimes hJ)
  have hF_ne : hfin_min.toFinset.Nonempty := by
    obtain ⟨p, hp⟩ := hne_min
    exact ⟨p, hfin_min.mem_toFinset.mpr hp⟩
  have hV_ana : (idealZeroGerm J).IsAnalyticGerm := isAnalyticGerm_idealZeroGerm_all J
  obtain ⟨hfin_V, _, hV_dim_sup, hV_ne_bot⟩ :=
    IrredDecomp.analyticGerms_core_decomp_std (idealZeroGerm J) hV_ana
  have hV_ne : idealZeroGerm J ≠ ⊥ := mt (idealZeroGerm_eq_bot_iff J).mp hJ
  have hV_dim_ne : (idealZeroGerm J).dimWithBot ≠ ⊥ := hV_ne_bot hV_ne
  have hV_dim_coe : (idealZeroGerm J).dimWithBot = ((idealZeroGerm J).dim : WithBot ℕ) :=
    dimWithBot_eq_coe_dim_of_ne_bot hV_dim_ne
  have hirr_eq : (idealZeroGerm J).irredComponents = idealZeroGerm '' J.minimalPrimes :=
    IrredDecomp.irredComponents_idealZeroGerm_eq_image_minimalPrimes J
  have hfin_eq : hfin_V.toFinset = hfin_min.toFinset.image idealZeroGerm := by
    ext W
    simp [hirr_eq]
  have hdim_sup_min :
      ((idealZeroGerm J).dim : WithBot ℕ) =
        hfin_min.toFinset.sup (fun p => ((idealZeroGerm p).dim : WithBot ℕ)) := by
    rw [← hV_dim_coe, hV_dim_sup, hfin_eq, Finset.sup_image]
    refine Finset.sup_congr rfl fun p hp => ?_
    have hp_prime : p.IsPrime := (hfin_min.mem_toFinset.mp hp).1.1
    have hZp_irr := isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hp_prime
    have hZp_ne := (SmoothLocus.isComplexManifoldAt_dense_of_isIrreducible hZp_irr).1
    exact dimWithBot_eq_coe_dim_of_ne_bot hZp_ne
  have hle_dim : ∀ p ∈ J.minimalPrimes, (idealZeroGerm p).dim ≤ (idealZeroGerm J).dim := by
    intro p hp
    have hle : ((idealZeroGerm p).dim : WithBot ℕ) ≤ ((idealZeroGerm J).dim : WithBot ℕ) := by
      rw [hdim_sup_min]
      exact Finset.le_sup (f := fun p => ((idealZeroGerm p).dim : WithBot ℕ))
        (hfin_min.mem_toFinset.mpr hp)
    exact WithBot.coe_le_coe.mp hle
  apply le_antisymm
  · have : Nontrivial (HoloGerm n ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    have : Nonempty (PrimeSpectrum (HoloGerm n ⧸ J)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr this
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    change ((⨆ p : LTSeries (PrimeSpectrum (HoloGerm n ⧸ J)), (p.length : ℕ∞) : ℕ∞) :
        WithBot ℕ∞) ≤ (((idealZeroGerm J).dim : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun l => ?_
    let L' : LTSeries (PrimeSpectrum (HoloGerm n)) :=
      l.map (PrimeSpectrum.comap (Ideal.Quotient.mk J))
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
    have hJL' : J ≤ L'.head.asIdeal := by
      intro x hx
      change Ideal.Quotient.mk J x ∈ l.head.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact l.head.asIdeal.zero_mem
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hJL'
    have hp_prime : p.IsPrime := hp_min.1.1
    let L'' : LTSeries (PrimeSpectrum.zeroLocus (R := HoloGerm n) (p : Set (HoloGerm n))) :=
      ⟨L'.length,
       fun i => ⟨L' i, SetLike.coe_subset_coe.mpr (le_trans hp_le (L'.monotone (Fin.zero_le i)))⟩,
       fun i => L'.step i⟩
    have hL''_krull : (L''.length : WithBot ℕ∞) ≤
        Order.krullDim (PrimeSpectrum.zeroLocus (R := HoloGerm n) (p : Set (HoloGerm n))) := by
      unfold Order.krullDim
      exact le_iSup (fun q : LTSeries (PrimeSpectrum.zeroLocus (R := HoloGerm n) (p : Set (HoloGerm n))) =>
        (q.length : WithBot ℕ∞)) L''
    rw [← ringKrullDim_quotient p, ringKrullDim_quotient_of_isPrime hp_prime] at hL''_krull
    have hlen_eq : l.length = L''.length := by simp [L'', L']
    have h_nat : (l.length : ℕ∞) ≤ ((idealZeroGerm p).dim : ℕ∞) := by
      rw [hlen_eq]
      exact WithBot.coe_le_coe.mp hL''_krull
    exact h_nat.trans (Nat.cast_le.mpr (hle_dim p hp_min))
  · obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ :=
      Finset.exists_mem_eq_sup hfin_min.toFinset hF_ne
        (fun p => ((idealZeroGerm p).dim : WithBot ℕ))
    have hp₀_min : p₀ ∈ J.minimalPrimes := hfin_min.mem_toFinset.mp hp₀_mem
    have hp₀_prime : p₀.IsPrime := hp₀_min.1.1
    have hdim_eq : (idealZeroGerm J).dim = (idealZeroGerm p₀).dim := by
      apply WithBot.coe_injective
      change ((idealZeroGerm J).dim : WithBot ℕ) = ((idealZeroGerm p₀).dim : WithBot ℕ)
      rw [hdim_sup_min, hp₀_eq]
    rw [hdim_eq, ← ringKrullDim_quotient_of_isPrime hp₀_prime]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp₀_min.1.2)

theorem ringKrullDim_quotient_vanishingIdeal {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsAnalyticGerm) (hne : V ≠ ⊥) :
    ringKrullDim (HoloGerm n ⧸ vanishingIdeal V) = (V.dim : WithBot ℕ∞) := by
  have htop : vanishingIdeal V ≠ ⊤ := by
    intro h
    have hZ := congrArg idealZeroGerm h
    rw [idealZeroGerm_vanishingIdeal hV, idealZeroGerm_top] at hZ
    exact hne hZ
  rw [ringKrullDim_quotient_eq_dim_idealZeroGerm htop, idealZeroGerm_vanishingIdeal hV]

theorem height_under_eq_one_of_height_eq_one_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    [IsIntegrallyClosed R] {P : Ideal S} [P.IsPrime] (hP : P.height = 1) :
    (P.under R).height = 1 := by
  have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hP
  have h_under_ne : P.under R ≠ ⊥ := Ideal.IsIntegral.under_ne_bot R hP_ne
  have h_under_pos : 1 ≤ (P.under R).height := by
    rw [Order.one_le_iff_ne_zero]
    intro h0
    rw [Ideal.height_eq_zero_iff] at h0
    have hmin_bot : minimalPrimes R = {(⊥ : Ideal R)} :=
      Ideal.minimalPrimes_eq_subsingleton_self
    have : P.under R ∈ minimalPrimes R := h0
    rw [hmin_bot, Set.mem_singleton_iff] at this
    exact h_under_ne this
  have h_under_le : (P.under R).height ≤ 1 := by
    rw [PrimeSpectrum.height_eq_orderHeight ⟨P.under R, inferInstance⟩, Order.height_le_iff']
    intro l hl
    by_contra hlt
    have hlen : 2 ≤ l.length := by
      have : ¬ (l.length : ℕ∞) ≤ 1 := hlt
      have h1 : 1 < l.length := by exact_mod_cast lt_of_not_ge this
      omega
    let p₁ : Ideal R := (l ⟨1, by omega⟩).asIdeal
    have hp₁_prime : p₁.IsPrime := (l ⟨1, by omega⟩).isPrime
    have hp₀_lt_p₁ : (l ⟨0, by omega⟩).asIdeal < p₁ :=
      l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1, by omega⟩ from by
        simp [Fin.lt_def])
    have hp₁_ne_bot : p₁ ≠ ⊥ := fun hbot => by
      have hlt0 := hp₀_lt_p₁
      rw [hbot] at hlt0
      exact not_lt_bot hlt0
    have hp₁_lt_last : p₁ < P.under R := by
      have h1_lt : (⟨1, by omega⟩ : Fin (l.length + 1)) < Fin.last l.length := by
        simp [Fin.lt_def]
        omega
      have hstep := l.strictMono h1_lt
      change p₁ < l.last.asIdeal at hstep
      rwa [hl] at hstep
    obtain ⟨P₁, hP₁_lt, hP₁_prime, hP₁_over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (S := S) P hp₁_lt_last
    have hP₁_ne_bot : P₁ ≠ ⊥ := by
      intro hbot
      have h_over : p₁ = P₁.under R := hP₁_over.over
      rw [hbot] at h_over
      have hker : (⊥ : Ideal S).under R = ⊥ := by
        rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
      exact hp₁_ne_bot (h_over.trans hker)
    let L : LTSeries (PrimeSpectrum S) :=
      { length := 2
        toFun := fun i => match i with
          | ⟨0, _⟩ => ⟨⊥, inferInstance⟩
          | ⟨1, _⟩ => ⟨P₁, hP₁_prime⟩
          | ⟨2, _⟩ => ⟨P, inferInstance⟩
        step := fun i => by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hP₁_ne_bot
          · exact hP₁_lt }
    have hL_le : (2 : ℕ∞) ≤ P.height := by
      rw [PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩]
      exact Order.length_le_height (p := L) (x := ⟨P, inferInstance⟩) le_rfl
    rw [hP] at hL_le
    norm_num at hL_le
  exact le_antisymm h_under_le h_under_pos

theorem ringKrullDim_quotient_principal_prime_holoGerm {q : ℕ} (hq : 1 ≤ q)
    {π : HoloGerm q} (hπ : Prime π) :
    ringKrullDim (HoloGerm q ⧸ Ideal.span {π}) = ((q - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one]
  obtain ⟨A, s, u, W, _, hu, hW, _, heq, _⟩ := weierstrass_preparation hπ.ne_zero
  let e : HoloGerm (m + 1) ≃+* HoloGerm (m + 1) := (comapCLEHoloGerm A).toRingEquiv
  let π' : HoloGerm (m + 1) := e π
  have hπ'_eq : π' = u * polyToHoloGerm m W := heq
  have hspan_eq : Ideal.span {π'} = Ideal.span {polyToHoloGerm m W} := by
    obtain ⟨u_u, rfl⟩ := hu
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, hπ'_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hW_eq : polyToHoloGerm m W = (↑u_u⁻¹ : HoloGerm (m + 1)) * π' := by
        rw [hπ'_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [hW_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have he_map : Ideal.span {π'} = (Ideal.span {π}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let qEquiv : (HoloGerm (m + 1) ⧸ Ideal.span {π}) ≃+*
      (HoloGerm (m + 1) ⧸ Ideal.span {polyToHoloGerm m W}) :=
    (Ideal.quotientEquiv (Ideal.span {π}) (Ideal.span {π'}) e he_map).trans
      (Ideal.quotEquivOfEq hspan_eq)
  rw [ringKrullDim_eq_of_ringEquiv qEquiv]
  have hW_pos : 1 ≤ W.natDegree := by
    by_contra h0
    have hdeg0 : W.natDegree = 0 := by omega
    have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW.monic hdeg0
    have hunit_π' : IsUnit π' := by
      rw [hπ'_eq, hW1, map_one, mul_one]
      exact hu
    have hunit_π : IsUnit π := by
      simpa [π', e] using hunit_π'.map e.symm.toRingHom
    exact hπ.not_isUnit hunit_π
  let J : Ideal (HoloGerm (m + 1)) := Ideal.span {polyToHoloGerm m W}
  let φ : HoloGerm m →+* HoloGerm (m + 1) ⧸ J :=
    (Ideal.Quotient.mk J).comp (embedHoloGerm m).toRingHom
  let _ : Algebra (HoloGerm m) (HoloGerm (m + 1) ⧸ J) := φ.toAlgebra
  have hreg_W : IsRegularInLast (polyToHoloGerm m W) W.natDegree :=
    isRegularInLast_polyToHoloGerm_of_isDistinguished hW
  have _ : Module.Finite (HoloGerm m) (HoloGerm (m + 1) ⧸ J) := by
    let gen : Fin W.natDegree → HoloGerm (m + 1) ⧸ J := fun j =>
      Ideal.Quotient.mk J (lastVarGerm m ^ (j : ℕ))
    have hspan : Submodule.span (HoloGerm m) (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := Weierstrass.WeierstrassDiv.weierstrass_quotient_span_range hreg_W g
      have hc' : Ideal.Quotient.mk J g = ∑ j : Fin W.natDegree, c j • gen j := by
        refine hc.trans (Finset.sum_congr rfl fun j _ => ?_)
        change Ideal.Quotient.mk J (embedHoloGerm m (c j) * lastVarGerm m ^ (j : ℕ)) =
          c j • gen j
        rw [map_mul, Algebra.smul_def]
        rfl
      rw [hc']
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_range_self j))
    exact Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range gen))
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro g hg
    have hg_mem : embedHoloGerm m g ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hg
    rw [Ideal.mem_span_singleton] at hg_mem
    obtain ⟨q₀, hq₀⟩ := hg_mem
    let p₁ : HoloGerm (m + 1) × Polynomial (HoloGerm m) := (q₀, 0)
    let p₂ : HoloGerm (m + 1) × Polynomial (HoloGerm m) := (0, Polynomial.C g)
    have h0_deg : p₁.2.degree < (W.natDegree : WithBot ℕ) := by
      dsimp only [p₁]
      rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe W.natDegree
    have hC_deg : p₂.2.degree < (W.natDegree : WithBot ℕ) := by
      dsimp only [p₂]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      exact WithBot.coe_lt_coe.mpr hW_pos
    have h1 : embedHoloGerm m g = p₁.1 * polyToHoloGerm m W + polyToHoloGerm m p₁.2 := by
      dsimp only [p₁]
      rw [hq₀, mul_comm, map_zero, add_zero]
    have h2 : embedHoloGerm m g = p₂.1 * polyToHoloGerm m W + polyToHoloGerm m p₂.2 := by
      dsimp only [p₂]
      rw [zero_mul, zero_add]
      change embedHoloGerm m g =
        Polynomial.eval₂ (embedHoloGerm m).toRingHom (lastVarGerm m) (Polynomial.C g)
      rw [Polynomial.eval₂_C]
      rfl
    have huniq := (Weierstrass.WeierstrassDiv.weierstrass_division_distinguished hW
      (embedHoloGerm m g)).unique ⟨h0_deg, h1⟩ ⟨hC_deg, h2⟩
    have hCg : Polynomial.C g = 0 := (congrArg Prod.snd huniq).symm
    exact Polynomial.C_eq_zero.mp hCg
  rw [ringKrullDim_eq_of_isIntegral_of_injective hinj, ringKrullDim_holoGerm m]

private theorem ringKrullDim_quotient_comap_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal B) :
    ringKrullDim (A ⧸ I.comap e.toRingHom) = ringKrullDim (B ⧸ I) :=
  ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv (I.comap e.toRingHom) I e
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm)

private theorem ringKrullDim_doubleQuot_of_le {A : Type*} [CommRing A] {I J : Ideal A}
    (hIJ : I ≤ J) :
    ringKrullDim ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) = ringKrullDim (A ⧸ J) :=
  ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)

private theorem ringKrullDim_quotient_under_eq_of_isIntegral {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) :
    ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.under R) := by
  rw [Ideal.under_def]
  exact ringKrullDim_eq_of_isIntegral_of_injective
    (R := R ⧸ P.comap (algebraMap R S)) (S := S ⧸ P) Ideal.quotientMap_injective

/-- Krull principal-ideal dimension lower bound (`pf-p10-germs-krull` target, matching
`Catlin.Cited.analyticGerms_core_krull`). -/
theorem analyticGerms_core_krull_std :
    ∀ {n : ℕ} {V : SetGerm0 n}, V.IsAnalyticGerm → ∀ {f : HoloGerm n},
      f ∈ maxIdeal n → ∀ C ∈ (V ⊓ f.zeroGerm).irredComponents, ∀ W ∈ V.irredComponents, C ≤ W →
        ((W.dim - 1 : ℕ) : WithBot ℕ) ≤ C.dimWithBot := by
  classical
  intro n V _ f _ C hC W hW hCW
  have hC_ne : C.dimWithBot ≠ ⊥ := (SmoothLocus.isComplexManifoldAt_dense_of_isIrreducible hC.1).1
  have hC_coe : C.dimWithBot = (C.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hC_ne
  rw [hC_coe]
  by_cases hW0 : W.dim = 0
  · rw [hW0]
    exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
  · have hW_pos : 1 ≤ W.dim := Nat.one_le_iff_ne_zero.mpr hW0
    have : IsNoetherianRing (HoloGerm n) :=
      Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
    let p_W : Ideal (HoloGerm n) := vanishingIdeal W
    let p_C : Ideal (HoloGerm n) := vanishingIdeal C
    have hp_W : p_W.IsPrime := isPrime_vanishingIdeal hW.1
    have hp_C : p_C.IsPrime := isPrime_vanishingIdeal hC.1
    have hWf_eq : W ⊓ f.zeroGerm = idealZeroGerm (p_W ⊔ Ideal.span {f}) := by
      rw [idealZeroGerm_sup (Ideal.fg_of_isNoetherianRing p_W) (Ideal.fg_of_isNoetherianRing _),
        idealZeroGerm_vanishingIdeal hW.1.1, idealZeroGerm_span_singleton]
    have hC_comp_Wf : C ∈ (W ⊓ f.zeroGerm).irredComponents := by
      refine ⟨hC.1, le_inf hCW (le_trans hC.2.1 inf_le_right), fun U hU hCU hUWf => ?_⟩
      exact hC.2.2 U hU hCU (le_trans hUWf (inf_le_inf_right _ hW.2.1))
    rw [hWf_eq, IrredDecomp.irredComponents_idealZeroGerm_eq_image_minimalPrimes] at hC_comp_Wf
    obtain ⟨q, hq_min, hq_eq⟩ := hC_comp_Wf
    have hp_C_min : p_C ∈ (p_W ⊔ Ideal.span {f}).minimalPrimes := by
      have hq_van : q = p_C := by
        rw [← vanishingIdeal_idealZeroGerm_of_isPrime hq_min.1.1, hq_eq]
      rwa [← hq_van]
    by_cases hfW : f ∈ p_W
    · have hsup_eq : p_W ⊔ Ideal.span {f} = p_W :=
        sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfW))
      rw [hsup_eq, Ideal.minimalPrimes_eq_subsingleton_self] at hp_C_min
      have hp_eq : p_C = p_W := hp_C_min
      have hCW_eq : C = W := by
        rw [← idealZeroGerm_vanishingIdeal hC.1.1, ← idealZeroGerm_vanishingIdeal hW.1.1]
        exact congrArg idealZeroGerm hp_eq
      rw [hCW_eq]
      exact WithBot.coe_le_coe.mpr (Nat.sub_le W.dim 1)
    · let R_W := HoloGerm n ⧸ p_W
      have : IsDomain R_W := Ideal.Quotient.isDomain p_W
      let π_W : HoloGerm n →+* R_W := Ideal.Quotient.mk p_W
      let P : Ideal R_W := p_C.map π_W
      have hPW_le : p_W ≤ p_C := le_sup_left.trans hp_C_min.1.2
      have hP_prime : P.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hP_min : P ∈ (Ideal.span {π_W f}).minimalPrimes := by
        have hspan_map : Ideal.span {π_W f} = (Ideal.span {f}).map π_W := by
          rw [Ideal.map_span, Set.image_singleton]
        rw [hspan_map, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective]
        refine ⟨p_C, ?_, rfl⟩
        rwa [Ideal.mk_ker, sup_comm]
      have hP_le1 : P.height ≤ 1 :=
        Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {π_W f}) P hP_min
      have hπf_ne : π_W f ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hfW
      have hP_ne_bot : P ≠ ⊥ := by
        intro hbot
        have hmem : π_W f ∈ P := hP_min.1.2 (Ideal.subset_span (Set.mem_singleton _))
        rw [hbot, Ideal.mem_bot] at hmem
        exact hπf_ne hmem
      have hP_pos : 1 ≤ P.height := by
        rw [Order.one_le_iff_ne_zero, ne_eq, Ideal.height_eq_zero_iff]
        intro hmin
        have hmin_bot : minimalPrimes R_W = {(⊥ : Ideal R_W)} :=
          Ideal.minimalPrimes_eq_subsingleton_self
        have : P ∈ minimalPrimes R_W := hmin
        rw [hmin_bot, Set.mem_singleton_iff] at this
        exact hP_ne_bot this
      have hP_height : P.height = 1 := le_antisymm hP_le1 hP_pos
      obtain ⟨D⟩ := prime_ideal_parametrization hp_W
      have hDq_eq : D.q = W.dim := by
        have h1 := SmoothLocus.dimWithBot_idealZeroGerm_of_primeParam hp_W D
        rw [idealZeroGerm_vanishingIdeal hW.1.1] at h1
        have hW_ne : W.dimWithBot ≠ ⊥ := by rw [h1]; exact WithBot.coe_ne_bot
        have h2 := dimWithBot_eq_coe_dim_of_ne_bot hW_ne
        rw [h1] at h2
        exact WithBot.coe_injective h2
      have hDq_pos : 1 ≤ D.q := hDq_eq ▸ hW_pos
      let e : HoloGerm n ≃+* HoloGerm n := (comapCLEHoloGerm D.A).toRingEquiv
      have he_map : p_W = D.p'.map e.toRingHom := by
        ext x
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        constructor
        · intro hx
          refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
          change e (e.symm x) ∈ p_W
          rwa [e.apply_symm_apply]
        · rintro ⟨y, hy, rfl⟩
          exact hy
      let qEquiv : (HoloGerm n ⧸ D.p') ≃+* R_W :=
        Ideal.quotientEquiv D.p' p_W e he_map
      let P' : Ideal (HoloGerm n ⧸ D.p') := P.comap qEquiv.toRingHom
      have hp'_prime : D.p'.IsPrime := hp_W.comap _
      have hP'_prime : P'.IsPrime := hP_prime.comap _
      have hP'_height : P'.height = 1 :=
        (RingEquiv.height_comap (R := HoloGerm n ⧸ D.p') (S := R_W) qEquiv P).trans hP_height
      let R := HoloGerm D.q
      let S' := HoloGerm n ⧸ D.p'
      let φ_base : R →+* S' :=
        (Ideal.Quotient.mk D.p').comp (embedHoloGermUp D.hq_le).toRingHom
      let _ : Algebra R S' := φ_base.toAlgebra
      have _ : IsDomain R := instIsDomainHoloGerm D.q
      have _ : IsDomain S' := Ideal.Quotient.isDomain D.p'
      have _ : FaithfulSMul R S' := (faithfulSMul_iff_algebraMap_injective R S').mpr D.inj_base
      have _ : Module.Finite R S' := D.finite_base
      have _ : IsIntegrallyClosed R := instIsIntegrallyClosedHoloGerm D.q
      have h_under_height : (P'.under R).height = 1 :=
        height_under_eq_one_of_height_eq_one_of_isIntegral hP'_height
      have _ : UniqueFactorizationMonoid R := isUniqueFactorizationMonoid_holoGerm D.q
      have h_princ : (P'.under R).IsPrincipal :=
        UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h_under_height
      obtain ⟨π₀, hπ₀_span⟩ := h_princ.principal
      have h_under_ne : P'.under R ≠ ⊥ := Ideal.ne_bot_of_height_eq_one h_under_height
      have hπ₀_ne : π₀ ≠ 0 := by
        intro h0
        apply h_under_ne
        rw [hπ₀_span, h0, Submodule.span_zero_singleton]
      have hπ₀_prime : Prime π₀ := by
        have hsp : (Ideal.span {π₀}).IsPrime := by
          rw [show (Ideal.span {π₀} : Ideal R) = P'.under R from hπ₀_span.symm]
          infer_instance
        exact (Ideal.span_singleton_prime hπ₀_ne).mp hsp
      have hdim_quot : ringKrullDim (HoloGerm n ⧸ p_C) = ((W.dim - 1 : ℕ) : WithBot ℕ∞) := by
        calc
          ringKrullDim (HoloGerm n ⧸ p_C)
              = ringKrullDim (S' ⧸ P') :=
                ((ringKrullDim_quotient_comap_equiv qEquiv P).trans
                  (ringKrullDim_doubleQuot_of_le hPW_le)).symm
          _ = ringKrullDim (R ⧸ P'.under R) :=
                ringKrullDim_quotient_under_eq_of_isIntegral P'
          _ = ringKrullDim (HoloGerm D.q ⧸ Ideal.span {π₀}) := by
                rw [show P'.under R = Ideal.span {π₀} from hπ₀_span]
          _ = ((W.dim - 1 : ℕ) : WithBot ℕ∞) := by
                rw [ringKrullDim_quotient_principal_prime_holoGerm hDq_pos hπ₀_prime, hDq_eq]
      rw [ringKrullDim_quotient_of_isPrime hp_C, idealZeroGerm_vanishingIdeal hC.1.1] at hdim_quot
      have hC_eq : C.dim = W.dim - 1 := by
        exact_mod_cast hdim_quot
      exact WithBot.coe_le_coe.mpr (le_of_eq hC_eq.symm)

end Catlin.Standard.AnalyticGeometry.Germs.KrullBridge

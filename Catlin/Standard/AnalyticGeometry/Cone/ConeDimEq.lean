import Mathlib
import Catlin.C87.W6a.ConeEstimate
import Catlin.Standard.AnalyticGeometry.TangentCone
import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.Cone.InitialFormIdeal
import Catlin.Standard.AnalyticGeometry.Germs.DimDrop
import Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly

/-!
# Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq

Dimension preservation `dim C₀ V = dim V` for analytic germs `V : SetGerm0 n` (Whitney Ch. 7 /
Chirka §8.5), together with the `dim V ≤ 0 → C₀ V ⊆ {0}` bound.

Supporting infrastructure for `pf-p10-cone-dimEq`, `ConePure`, and `TangentConeCore`.

## Main declarations

* `kerTrunc`, `embedHoloGermUp_kerTrunc_le`, `mem_inStarIdeal_homogeneous_iff`,
  `finrank_quot_p_sup_kerTrunc_eq_sum`: Taylor truncation ideal filtration and graded
  Hilbert-function equality comparing `O_n / (I(V) + 𝔪_K)` with `ℂ[z] / in*(I(V))`.
* `finrank_quot_p_sup_kerTrunc_le_of_finite`, `exists_coord_injective_subpoly_of_isComplexManifoldAt`,
  `dimWithBot_tangentCone_le_of_irred`: upper bound `dim (C₀ V) ≤ dim V` for irreducible `V`.
* `exists_cle_cone_inter_coordKernelLq_eq_zero`, `dim_le_of_tangentCone_inter_coordKernelLq_eq_zero`,
  `idealZeroGerm_eq_singleton_zero_of_irred_dim_zero`, `tangentCone_dim_eq_of_isIrreducible`:
  admissible subspace selection, `dim V ≤ dim (C₀ V)`, and `dim = 0` classification.
* `dimWithBot_finset_sup_of_isAnalyticGerm`, `tangentCone_dim_eq` (target of `pf-p10-cone-dimEq`),
  `tangentCone_subset_singleton_zero_of_dim_le_zero`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.TangentCone
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Germs.DimDrop
open Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
open Catlin.Standard.AnalyticGeometry.Cone.InitialFormIdeal

namespace Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq

/-! ### 1. Taylor truncation ideal filtration and graded Hilbert-function identity -/

/-- Ideal `kerTrunc n K = {f ∈ HoloGerm n | ∀ α, |α| < K → germTaylorCoeff f α = 0}`. -/
noncomputable def kerTrunc (n K : ℕ) : Ideal (HoloGerm n) where
  carrier := {f : HoloGerm n | ∀ α : Fin n → ℕ, midxAbs α < K → germTaylorCoeff f α = 0}
  zero_mem' α _ := by
    have h0 : (0 : HoloGerm n) = (0 : ℂ) • (0 : HoloGerm n) := by simp
    conv_lhs => rw [h0]
    rw [germTaylorCoeff_smul, zero_mul]
  add_mem' {f g} hf hg α hα := by
    rw [germTaylorCoeff_add, hf α hα, hg α hα, add_zero]
  smul_mem' c {f} hf α hα := by
    change germTaylorCoeff (c * f) α = 0
    rw [germTaylorCoeff_mul, seriesMul]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [Finset.mem_Iic] at hβ
    have hsub : midxAbs (α - β) < K := by
      have hle : midxAbs (α - β) ≤ midxAbs α :=
        Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (β i)
      exact lt_of_le_of_lt hle hα
    rw [hf (α - β) hsub, mul_zero]

private theorem prod_X_pow_eq_monomial {n : ℕ} (α : Fin n → ℕ) :
    (∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) ℂ) ^ (α k)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℂ) := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rfl

private theorem finsupp_degree_eq_midxAbs {n : ℕ} (d : Fin n →₀ ℕ) :
    d.degree = midxAbs (d : Fin n → ℕ) := by
  change ∑ i ∈ d.support, d i = ∑ i : Fin n, d i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

private theorem coeff_homogForm {n : ℕ} (m : ℕ) (f : HoloGerm n) (d : Fin n →₀ ℕ) :
    (homogForm m f).coeff d = if midxAbs (d : Fin n → ℕ) = m then germTaylorCoeff f d else 0 := by
  classical
  unfold homogForm
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ α : Fin n → ℕ,
      (MvPolynomial.C (germTaylorCoeff f α) *
        ∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) ℂ) ^ (α k)).coeff d =
        if α = ⇑d then germTaylorCoeff f ⇑d else 0 := by
    intro α
    rw [prod_X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases hα : α = ⇑d
    · subst hα
      have h1 : Finsupp.equivFunOnFinite.symm (d : Fin n → ℕ) = d :=
        Finsupp.equivFunOnFinite.symm_apply_apply d
      simp [h1]
    · have h1 : Finsupp.equivFunOnFinite.symm α ≠ d := fun h =>
        hα (by rw [← Finsupp.equivFunOnFinite.apply_symm_apply α, h]; rfl)
      simp [h1, hα]
  simp_rw [hterm]
  by_cases hm : midxAbs (d : Fin n → ℕ) = m
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single (⇑d)]
    · simp
    · intro α _ hα
      simp [hα]
    · intro hnot
      exact False.elim (hnot (mem_homogMidxFinset.mpr hm))
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hαm : midxAbs α = m := mem_homogMidxFinset.mp hα
    have hne : α ≠ ⇑d := fun heq => hm (heq ▸ hαm)
    simp [hne]

private theorem homogForm_eq_zero_iff {n : ℕ} (m : ℕ) (f : HoloGerm n) :
    homogForm m f = 0 ↔ ∀ α : Fin n → ℕ, midxAbs α = m → germTaylorCoeff f α = 0 := by
  constructor
  · intro h α hα
    have hc := congrArg (fun P : MvPolynomial (Fin n) ℂ =>
      P.coeff (Finsupp.equivFunOnFinite.symm α)) h
    rw [coeff_homogForm] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    change (if midxAbs α = m then germTaylorCoeff f α else 0) = 0 at hc
    simpa [hα] using hc
  · intro h
    ext d
    rw [coeff_homogForm]
    simp only [AddMonoidAlgebra.coeff_zero]
    split_ifs with hd
    · exact h d hd
    · rfl

private theorem mem_kerTrunc_iff_homogForm {n K : ℕ} (f : HoloGerm n) :
    f ∈ kerTrunc n K ↔ ∀ m < K, homogForm m f = 0 := by
  constructor
  · intro hf m hm
    rw [homogForm_eq_zero_iff]
    intro α hα
    exact hf α (hα ▸ hm)
  · intro hf α hα
    exact (homogForm_eq_zero_iff (midxAbs α) f).mp (hf (midxAbs α) hα) α rfl

private theorem homogForm_zero {n : ℕ} (m : ℕ) : homogForm m (0 : HoloGerm n) = 0 := by
  rw [homogForm_eq_zero_iff]
  intro α _
  exact (kerTrunc n (midxAbs α + 1)).zero_mem α (Nat.lt_succ_self _)

private theorem homogForm_add {n : ℕ} (m : ℕ) (f g : HoloGerm n) :
    homogForm m (f + g) = homogForm m f + homogForm m g := by
  ext d
  change (homogForm m (f + g)).coeff d = (homogForm m f).coeff d + (homogForm m g).coeff d
  rw [coeff_homogForm, coeff_homogForm, coeff_homogForm]
  split_ifs with hd
  · exact germTaylorCoeff_add f g d
  · ring

private theorem homogForm_smul {n : ℕ} (m : ℕ) (c : ℂ) (f : HoloGerm n) :
    homogForm m (c • f) = c • homogForm m f := by
  ext d
  change (homogForm m (c • f)).coeff d = c * (homogForm m f).coeff d
  rw [coeff_homogForm, coeff_homogForm]
  split_ifs with hd
  · exact germTaylorCoeff_smul c f d
  · ring

private theorem homogForm_sub {n : ℕ} (m : ℕ) (f g : HoloGerm n) :
    homogForm m (f - g) = homogForm m f - homogForm m g := by
  have heq : f - g = f + (-1 : ℂ) • g := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [heq, homogForm_add, homogForm_smul]
  simp [sub_eq_add_neg]

private theorem homogForm_finsetSum {n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → HoloGerm n)
    (m : ℕ) : homogForm m (∑ i ∈ S, F i) = ∑ i ∈ S, homogForm m (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [homogForm_zero]
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, homogForm_add, ih]

private theorem germTaylorCoeff_embedHoloGermUp {q n : ℕ} (hq : q ≤ n) (g : HoloGerm q)
    (α : Fin n → ℕ) :
    germTaylorCoeff (embedHoloGermUp hq g) α =
      if _ : ∀ i : Fin n, q ≤ i.val → α i = 0 then
        germTaylorCoeff g (fun k : Fin q => α ⟨k.val, lt_of_lt_of_le k.isLt hq⟩)
      else 0 := by
  classical
  obtain ⟨ρ, A, hρ_pos, _, _, hf_diff, hA, _, hhasSum⟩ := holoGerm_polydisc_series_repr g
  let r₀ : Fin q → ℝ := fun k => ρ k / 2
  have hr₀_pos : ∀ k : Fin q, 0 < r₀ k := fun k => half_pos (hρ_pos k)
  have hr₀_lt : ∀ k : Fin q, r₀ k < ρ k := fun k => half_lt_self (hρ_pos k)
  have hg_sum : SeriesSummableAt r₀ (germTaylorCoeff g) :=
    seriesSummableAt_taylorCoeff_of_openPolydisc hρ_pos (fun k => (hr₀_pos k).le) hr₀_lt hf_diff hA
  let r : Fin n → ℝ := fun i => if hi : i.val < q then r₀ ⟨i.val, hi⟩ else 1
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i => by
    dsimp [r]; split_ifs with hi
    · exact hr₀_pos _
    · exact one_pos
  let S : Set (Fin n → ℕ) := {α | ∀ i : Fin n, q ≤ i.val → α i = 0}
  let c : (Fin n → ℕ) → ℂ := fun α =>
    if _ : α ∈ S then
      germTaylorCoeff g (fun k : Fin q => α ⟨k.val, lt_of_lt_of_le k.isLt hq⟩)
    else 0
  let eFin : Fin q ⊕ Fin (n - q) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hq))
  have heFin_inl : ∀ k : Fin q, eFin (Sum.inl k) = ⟨k.val, lt_of_lt_of_le k.isLt hq⟩ := fun k =>
    Fin.ext (by simp [eFin])
  have heFin_inr : ∀ j : Fin (n - q), eFin (Sum.inr j) = ⟨q + j.val, by omega⟩ := fun j =>
    Fin.ext (by simp [eFin])
  let φ_idx : (Fin q → ℕ) ≃ S :=
    { toFun := fun β => ⟨fun i => if hi : i.val < q then β ⟨i.val, hi⟩ else 0, fun i hi => by
        dsimp only; split_ifs with hlt
        · omega
        · rfl⟩
      invFun := fun p k => p.1 ⟨k.val, lt_of_lt_of_le k.isLt hq⟩
      left_inv := fun β => by
        ext k; dsimp only; split_ifs with hlt
        · rfl
        · exact absurd k.isLt hlt
      right_inv := fun p => by
        ext i; dsimp only; split_ifs with hi
        · rfl
        · exact (p.2 i (not_lt.mp hi)).symm }
  have hprod_r : ∀ p : S,
      (∏ i : Fin n, (r i) ^ (p.1 i)) = ∏ k : Fin q, (r₀ k) ^ ((φ_idx.symm p) k) := by
    intro p
    rw [← Fintype.prod_equiv eFin
      (fun idx => (r (eFin idx)) ^ (p.1 (eFin idx)))
      (fun i => (r i) ^ (p.1 i)) (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    have h1 : (∏ k : Fin q, (r (eFin (Sum.inl k))) ^ (p.1 (eFin (Sum.inl k)))) =
        ∏ k : Fin q, (r₀ k) ^ ((φ_idx.symm p) k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [heFin_inl k]
      dsimp only [r, φ_idx]
      split_ifs with hlt
      · rfl
      · exact absurd k.isLt hlt
    have h2 : (∏ j : Fin (n - q), (r (eFin (Sum.inr j))) ^ (p.1 (eFin (Sum.inr j)))) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      rw [heFin_inr j]
      have hp0 : p.1 ⟨q + j.val, by omega⟩ = 0 := p.2 ⟨q + j.val, by omega⟩ (Nat.le_add_right q j.val)
      rw [hp0, pow_zero]
    rw [h1, h2, mul_one]
  have hc_sum : SeriesSummableAt r c := by
    rw [SeriesSummableAt, ← summable_subtype_and_compl (s := S)]
    constructor
    · have hsum_sub : Summable (fun p : S =>
          ‖germTaylorCoeff g (φ_idx.symm p)‖ * ∏ k : Fin q, (r₀ k) ^ ((φ_idx.symm p) k)) :=
        hg_sum.comp_injective (φ_idx.symm).injective
      refine hsum_sub.congr fun p => ?_
      rw [hprod_r p]
      dsimp only [c]
      split_ifs with hp
      · rfl
      · exact absurd p.2 hp
    · refine summable_zero.congr fun p => ?_
      have hc0 : c p.1 = 0 := dite_eq_right_iff.mpr fun h => absurd h p.2
      rw [hc0, norm_zero, zero_mul]
  have hptwise : ∀ z ∈ openPolydisc (0 : Cn n) r,
      g.repFn (projFirst q z) = seriesEval c z := by
    intro z hz
    have hz_q : projFirst q z ∈ openPolydisc (0 : Cn q) ρ := by
      intro k
      have hzk : ‖z ⟨k.val, lt_of_lt_of_le k.isLt hq⟩‖ < r ⟨k.val, lt_of_lt_of_le k.isLt hq⟩ := by
        simpa [openPolydisc] using hz ⟨k.val, lt_of_lt_of_le k.isLt hq⟩
      have hrl : r ⟨k.val, lt_of_lt_of_le k.isLt hq⟩ = r₀ k := by
        dsimp only [r]; split_ifs with hlt
        · rfl
        · exact absurd k.isLt hlt
      have hlt_ρ : ‖z ⟨k.val, lt_of_lt_of_le k.isLt hq⟩‖ < ρ k :=
        lt_trans hzk (hrl ▸ hr₀_lt k)
      simpa [openPolydisc, projFirst, k.isLt, lt_of_lt_of_le k.isLt hq] using hlt_ρ
    have hsum_g := hhasSum (projFirst q z) hz_q
    have hz_r : ∀ i : Fin n, ‖z i‖ ≤ r i := fun i => by simpa [openPolydisc] using (hz i).le
    have hsum_c : Summable (fun α : Fin n → ℕ => c α * monomCn α z) := by
      refine hc_sum.of_norm_bounded fun α => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold monomCn
      rw [norm_prod]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (hr_pos a).le _)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz_r a) _
    have htsum_c : seriesEval c z = ∑' p : S, c p.1 * monomCn p.1 z := by
      unfold seriesEval
      rw [← hsum_c.tsum_subtype_add_tsum_subtype_compl S]
      have hzero : (∑' p : ↥Sᶜ, c p.1 * monomCn p.1 z) = 0 := by
        have hf0 : ∀ p : ↥Sᶜ, c p.1 * monomCn p.1 z = 0 := fun p => by
          have hc0 : c p.1 = 0 := dite_eq_right_iff.mpr fun h => absurd h p.2
          rw [hc0, zero_mul]
        simp [hf0]
      rw [hzero, add_zero]
    have hmon : ∀ p : S, monomCn p.1 z = monomCn (φ_idx.symm p) (projFirst q z) := by
      intro p
      unfold monomCn
      rw [← Fintype.prod_equiv eFin
        (fun idx => (z (eFin idx)) ^ (p.1 (eFin idx)))
        (fun i => (z i) ^ (p.1 i)) (fun _ => rfl)]
      rw [Fintype.prod_sum_type]
      have h1 : (∏ k : Fin q, (z (eFin (Sum.inl k))) ^ (p.1 (eFin (Sum.inl k)))) =
          ∏ k : Fin q, (projFirst q z k) ^ ((φ_idx.symm p) k) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [heFin_inl k]
        simp [projFirst, lt_of_lt_of_le k.isLt hq, φ_idx]
      have h2 : (∏ j : Fin (n - q), (z (eFin (Sum.inr j))) ^ (p.1 (eFin (Sum.inr j)))) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [heFin_inr j]
        have hp0 : p.1 ⟨q + j.val, by omega⟩ = 0 := p.2 ⟨q + j.val, by omega⟩ (Nat.le_add_right q j.val)
        rw [hp0, pow_zero]
      rw [h1, h2, mul_one]
    rw [← hsum_g.tsum_eq, htsum_c, ← (φ_idx.symm).tsum_eq]
    refine tsum_congr fun p => ?_
    rw [hmon p]
    dsimp only [c, φ_idx]
    split_ifs with hp
    · rfl
    · exact absurd p.2 hp
  have hev_rep : (embedHoloGermUp hq g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g.repFn (projFirst q z) :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => g.repFn (projFirst q z))
      (g.isOpen_repDom.preimage (projFirst q).continuous)
      (by simpa [map_zero] using g.zero_mem_repDom)
      (g.differentiableOn_repFn.comp (projFirst q).differentiable.differentiableOn (fun _ hz => hz))
  have hev_se : (fun z => g.repFn (projFirst q z)) =ᶠ[𝓝 (0 : Cn n)] seriesEval c :=
    Filter.eventually_of_mem ((isOpen_openPolydisc 0 r).mem_nhds (self_mem_openPolydisc 0 hr_pos))
      hptwise
  exact (taylorCoeff_congr_eventuallyEq (hev_rep.trans hev_se) α).trans
    (taylorCoeff_seriesEval_of_seriesSummableAt hr_pos hc_sum α)

theorem embedHoloGermUp_kerTrunc_le {q n K : ℕ} (hq : q ≤ n) :
    Ideal.map (embedHoloGermUp hq).toRingHom (kerTrunc q K) ≤ kerTrunc n K := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg α hα
  change germTaylorCoeff (embedHoloGermUp hq g) α = 0
  rw [germTaylorCoeff_embedHoloGermUp hq g α]
  split_ifs with hzero
  · let eFin : Fin q ⊕ Fin (n - q) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hq))
    have hmidx : midxAbs (fun k : Fin q => α ⟨k.val, lt_of_lt_of_le k.isLt hq⟩) = midxAbs α := by
      unfold midxAbs
      rw [← Fintype.sum_equiv eFin (fun idx => α (eFin idx)) α (fun _ => rfl), Fintype.sum_sum_type]
      have h1 : (∑ k : Fin q, α (eFin (Sum.inl k))) =
          ∑ k : Fin q, α ⟨k.val, lt_of_lt_of_le k.isLt hq⟩ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show eFin (Sum.inl k) = ⟨k.val, lt_of_lt_of_le k.isLt hq⟩ from Fin.ext (by simp [eFin])]
      have h2 : (∑ j : Fin (n - q), α (eFin (Sum.inr j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [show eFin (Sum.inr j) = ⟨q + j.val, by omega⟩ from Fin.ext (by simp [eFin])]
        exact hzero ⟨q + j.val, by omega⟩ (Nat.le_add_right q j.val)
      rw [h1, h2, add_zero]
    exact hg _ (hmidx.symm ▸ hα)
  · rfl

private theorem homogeneousComponent_mul_homogeneous {n : ℕ} (k d : ℕ)
    (H Q : MvPolynomial (Fin n) ℂ) (hQ : Q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent k (H * Q) =
      if d ≤ k then MvPolynomial.homogeneousComponent (k - d) H * Q else 0 := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hsk : s.degree = k
  · simp only [hsk, ↓reduceIte]
    split_ifs with hdk
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_eq : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp_deg : p.1.degree + p.2.degree = s.degree := by
        rw [finsupp_degree_eq_midxAbs, finsupp_degree_eq_midxAbs, finsupp_degree_eq_midxAbs]
        unfold midxAbs
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun x : Fin n →₀ ℕ => x i) hp_eq
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hQ0 : Q.coeff p.2 = 0
      · simp [hQ0]
      · have hp2 : p.2.degree = d := by
          by_contra hne
          exact hQ0 (hQ.coeff_eq_zero hne)
        have hp1 : p.1.degree = k - d := by omega
        simp [hp1]
    · simp only [AddMonoidAlgebra.coeff_zero]
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_eq : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp_deg : p.1.degree + p.2.degree = s.degree := by
        rw [finsupp_degree_eq_midxAbs, finsupp_degree_eq_midxAbs, finsupp_degree_eq_midxAbs]
        unfold midxAbs
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun x : Fin n →₀ ℕ => x i) hp_eq
      have hQ0 : Q.coeff p.2 = 0 := by
        apply hQ.coeff_eq_zero
        omega
      simp [hQ0]
  · simp only [hsk, ↓reduceIte]
    split_ifs with hdk
    · symm
      have hhom : (MvPolynomial.homogeneousComponent (k - d) H * Q).IsHomogeneous ((k - d) + d) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous (k - d) H).mul hQ
      rw [Nat.sub_add_cancel hdk] at hhom
      exact hhom.coeff_eq_zero hsk
    · simp

theorem mem_inStarIdeal_homogeneous_iff {n : ℕ} (V : SetGerm0 n) (k : ℕ)
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous k) :
    P ∈ inStarIdeal V ↔ ∃ g ∈ vanishingIdeal V ⊓ kerTrunc n k, homogForm k g = P := by
  classical
  constructor
  · intro hPin
    unfold inStarIdeal at hPin
    change P ∈ Submodule.span (MvPolynomial (Fin n) ℂ)
      (initialForm '' (vanishingIdeal V : Set (HoloGerm n))) at hPin
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hPin
    have hmem_f : ∀ m : c.support, ∃ f ∈ vanishingIdeal V, initialForm f = m.1 := fun m => by
      obtain ⟨f, hf, hfm⟩ := hc_supp m.2
      exact ⟨f, hf, hfm⟩
    choose f hf_van hf_eq using hmem_f
    have hP_sum : P = ∑ m ∈ c.support.attach,
        MvPolynomial.homogeneousComponent k (c m.1 * initialForm (f m)) := by
      have hP_eq : P = ∑ m ∈ c.support.attach, c m.1 * initialForm (f m) := by
        rw [← hc_sum, Finsupp.sum]
        simp_rw [smul_eq_mul]
        rw [← Finset.sum_attach (s := c.support) (f := fun m => c m * m)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hf_eq m]
      conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hP, hP_eq, map_sum]
    let g_term : c.support → HoloGerm n := fun m =>
      if initialOrder (f m) ≤ k then
        mvPolyToHoloGermAlgHom n
          (MvPolynomial.homogeneousComponent (k - initialOrder (f m)) (c m.1)) * f m
      else 0
    have hg_term_van : ∀ m : c.support, g_term m ∈ vanishingIdeal V := fun m => by
      dsimp only [g_term]
      split_ifs
      · exact Ideal.mul_mem_left _ _ (hf_van m)
      · exact Ideal.zero_mem _
    have hg_term_lt : ∀ m : c.support, ∀ r < k, homogForm r (g_term m) = 0 := by
      intro m r hr
      dsimp only [g_term]
      split_ifs with hle
      · let H := MvPolynomial.homogeneousComponent (k - initialOrder (f m)) (c m.1)
        have hH_hom : H.IsHomogeneous (k - initialOrder (f m)) :=
          MvPolynomial.homogeneousComponent_isHomogeneous _ _
        have h1 : ∀ s < k - initialOrder (f m), homogForm s (mvPolyToHoloGermAlgHom n H) = 0 := by
          intro s hs
          rw [homogForm_mvPolyToHoloGerm, MvPolynomial.homogeneousComponent_of_mem hH_hom]
          simp [hs.ne]
        have h2 : ∀ s < initialOrder (f m), homogForm s (f m) = 0 := fun s hs =>
          homogForm_eq_zero_of_lt_initialOrder hs
        have hmul := (homogForm_mul_of_lt h1 h2).1
        rw [show (k - initialOrder (f m)) + initialOrder (f m) = k from Nat.sub_add_cancel hle] at hmul
        exact hmul r hr
      · exact homogForm_zero r
    have hg_term_k : ∀ m : c.support,
        homogForm k (g_term m) = MvPolynomial.homogeneousComponent k (c m.1 * initialForm (f m)) := by
      intro m
      rw [homogeneousComponent_mul_homogeneous k (initialOrder (f m)) (c m.1) (initialForm (f m))
        (initialForm_isHomogeneous (f m))]
      dsimp only [g_term]
      split_ifs with hle
      · let H := MvPolynomial.homogeneousComponent (k - initialOrder (f m)) (c m.1)
        have hH_hom : H.IsHomogeneous (k - initialOrder (f m)) :=
          MvPolynomial.homogeneousComponent_isHomogeneous _ _
        have h1 : ∀ s < k - initialOrder (f m), homogForm s (mvPolyToHoloGermAlgHom n H) = 0 := by
          intro s hs
          rw [homogForm_mvPolyToHoloGerm, MvPolynomial.homogeneousComponent_of_mem hH_hom]
          simp [hs.ne]
        have h2 : ∀ s < initialOrder (f m), homogForm s (f m) = 0 := fun s hs =>
          homogForm_eq_zero_of_lt_initialOrder hs
        have hmul := (homogForm_mul_of_lt h1 h2).2
        rw [show (k - initialOrder (f m)) + initialOrder (f m) = k from Nat.sub_add_cancel hle] at hmul
        rw [hmul, homogForm_mvPolyToHoloGerm, MvPolynomial.homogeneousComponent_eq_self hH_hom]
        rfl
      · exact homogForm_zero k
    let g : HoloGerm n := ∑ m ∈ c.support.attach, g_term m
    refine ⟨g, Ideal.mem_inf.mpr ⟨Ideal.sum_mem _ fun m _ => hg_term_van m, ?_⟩, ?_⟩
    · rw [mem_kerTrunc_iff_homogForm]
      intro r hr
      rw [homogForm_finsetSum]
      exact Finset.sum_eq_zero fun m _ => hg_term_lt m r hr
    · rw [homogForm_finsetSum, hP_sum]
      exact Finset.sum_congr rfl fun m _ => hg_term_k m
  · rintro ⟨g, ⟨hg_van, hg_ker⟩, rfl⟩
    by_cases h0 : homogForm k g = 0
    · rw [h0]; exact Ideal.zero_mem _
    · have hk_mem : k ∈ {m : ℕ | homogForm m g ≠ 0} := h0
      have hord_le : initialOrder g ≤ k := Nat.sInf_le hk_mem
      have hord_mem : initialOrder g ∈ {m : ℕ | homogForm m g ≠ 0} := Nat.sInf_mem ⟨k, hk_mem⟩
      have hord_ge : k ≤ initialOrder g := by
        by_contra hlt
        exact hord_mem ((mem_kerTrunc_iff_homogForm g).mp hg_ker (initialOrder g) (not_le.mp hlt))
      have hord_eq : initialOrder g = k := le_antisymm hord_le hord_ge
      rw [← hord_eq]
      exact Ideal.subset_span ⟨g, hg_van, rfl⟩

private theorem module_finite_homogeneousSubmodule (n k : ℕ) :
    Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin n) ℂ k
  let b : homogMidxFinset n k → H := fun α =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1,
      MvPolynomial.isHomogeneous_monomial 1
        (by rw [finsupp_degree_eq_midxAbs]; exact mem_homogMidxFinset.mp α.2)⟩
  let φ : (homogMidxFinset n k → ℂ) →ₗ[ℂ] H :=
    { toFun := fun a => ∑ α : homogMidxFinset n k, a α • b α
      map_add' := fun a b' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective φ ?_
  rintro ⟨P, hP⟩
  refine ⟨fun α => P.coeff (Finsupp.equivFunOnFinite.symm α.1), Subtype.ext ?_⟩
  have hsum : (∑ α : homogMidxFinset n k,
      P.coeff (Finsupp.equivFunOnFinite.symm α.1) •
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : ℂ)) = P := by
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one,
      mul_zero]
    by_cases hd : midxAbs (d : Fin n → ℕ) = k
    · have hd_mem : (d : Fin n → ℕ) ∈ homogMidxFinset n k := mem_homogMidxFinset.mpr hd
      rw [Finset.sum_eq_single ⟨d, hd_mem⟩]
      · simp
      · intro α _ hα
        have hne : Finsupp.equivFunOnFinite.symm α.1 ≠ d := fun h =>
          hα (Subtype.ext (by rw [← Finsupp.equivFunOnFinite.apply_symm_apply α.1, h]; rfl))
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · have hP0 : P.coeff d = 0 := hP.coeff_eq_zero (by rw [finsupp_degree_eq_midxAbs]; exact hd)
      rw [hP0]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hne : Finsupp.equivFunOnFinite.symm α.1 ≠ d := fun h => by
        have h1 : α.1 = d := by rw [← Finsupp.equivFunOnFinite.apply_symm_apply α.1, h]; rfl
        exact hd (h1 ▸ mem_homogMidxFinset.mp α.2)
      simp [hne]
  simpa [φ] using hsum

theorem finrank_quot_p_sup_kerTrunc_eq_sum {n : ℕ} {V : SetGerm0 n} (K : ℕ) :
    Module.Finite ℂ (HoloGerm n ⧸ ((vanishingIdeal V ⊔ kerTrunc n K).restrictScalars ℂ)) ∧
    Module.finrank ℂ (HoloGerm n ⧸ ((vanishingIdeal V ⊔ kerTrunc n K).restrictScalars ℂ)) =
      ∑ k ∈ Finset.range K,
        Module.finrank ℂ
          (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸
            (((inStarIdeal V).restrictScalars ℂ).comap
              (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).subtype)) := by
  let I : ℕ → Submodule ℂ (HoloGerm n) := fun K =>
    (vanishingIdeal V ⊔ kerTrunc n K).restrictScalars ℂ
  change Module.Finite ℂ (HoloGerm n ⧸ I K) ∧ Module.finrank ℂ (HoloGerm n ⧸ I K) = _
  induction K with
  | zero =>
    have htop : kerTrunc n 0 = ⊤ := eq_top_iff.mpr fun _ _ α hα =>
      absurd hα (Nat.not_lt_zero _)
    have hI0 : I 0 = ⊤ := by
      simp [I, htop]
    have hsub : Subsingleton (HoloGerm n ⧸ I 0) :=
      Submodule.Quotient.subsingleton_iff.mpr hI0
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ k ih =>
    have hker_le : kerTrunc n (k + 1) ≤ kerTrunc n k := fun g hg α hα =>
      hg α (lt_trans hα (Nat.lt_succ_self k))
    have hIle : I (k + 1) ≤ I k := fun x hx => sup_le_sup_left hker_le (vanishingIdeal V) hx
    let φ : HoloGerm n ⧸ I (k + 1) →ₗ[ℂ] HoloGerm n ⧸ I k :=
      Submodule.liftQ (I (k + 1)) (I k).mkQ fun x hx => by
        change (I k).mkQ x = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hIle hx
    have hφ_surj : Function.Surjective φ := fun x => by
      obtain ⟨g, rfl⟩ := (I k).mkQ_surjective x
      exact ⟨(I (k + 1)).mkQ g, rfl⟩
    let K_mod : Submodule ℂ (HoloGerm n) := (kerTrunc n k).restrictScalars ℂ
    let K_sub : Submodule ℂ K_mod := (I (k + 1)).comap K_mod.subtype
    let H := MvPolynomial.homogeneousSubmodule (Fin n) ℂ k
    let J : Submodule ℂ H := ((inStarIdeal V).restrictScalars ℂ).comap H.subtype
    let toKer : K_mod →ₗ[ℂ] LinearMap.ker φ :=
      { toFun := fun g => ⟨(I (k + 1)).mkQ g.1, by
          change φ ((I (k + 1)).mkQ g.1) = 0
          change (I k).mkQ g.1 = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Ideal.mem_sup_right g.2⟩
        map_add' := fun g₁ g₂ => Subtype.ext (by simp)
        map_smul' := fun c g => Subtype.ext (by simp) }
    have htoKer_surj : Function.Surjective toKer := by
      rintro ⟨x, hx⟩
      obtain ⟨f, rfl⟩ := (I (k + 1)).mkQ_surjective x
      have hf_Ik : f ∈ vanishingIdeal V ⊔ kerTrunc n k := by
        change φ ((I (k + 1)).mkQ f) = 0 at hx
        change (I k).mkQ f = 0 at hx
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨p₀, hp₀, g, hg, hfg⟩ := Submodule.mem_sup.mp hf_Ik
      refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
      change (I (k + 1)).mkQ g = (I (k + 1)).mkQ f
      rw [← hfg, map_add]
      have hp₀_0 : (I (k + 1)).mkQ p₀ = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_sup_left hp₀
      rw [hp₀_0, zero_add]
    have htoKer_ker : LinearMap.ker toKer = K_sub := by
      ext ⟨g, hg⟩
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change (I (k + 1)).mkQ g = 0 ↔ g ∈ I (k + 1)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let toHomog : K_mod →ₗ[ℂ] (H ⧸ J) :=
      { toFun := fun g => J.mkQ ⟨homogForm k g.1, homogForm_isHomogeneous k g.1⟩
        map_add' := fun g₁ g₂ => by
          rw [← map_add]
          exact congrArg J.mkQ (Subtype.ext (homogForm_add k g₁.1 g₂.1))
        map_smul' := fun c g => by
          rw [← map_smul]
          exact congrArg J.mkQ (Subtype.ext (homogForm_smul k c g.1)) }
    have htoHomog_surj : Function.Surjective toHomog := by
      intro y
      obtain ⟨⟨P, hP⟩, rfl⟩ := J.mkQ_surjective y
      let g := mvPolyToHoloGermAlgHom n P
      have hg_ker : g ∈ kerTrunc n k := by
        rw [mem_kerTrunc_iff_homogForm]
        intro m hm
        rw [homogForm_mvPolyToHoloGerm, MvPolynomial.homogeneousComponent_of_mem hP]
        simp [hm.ne]
      refine ⟨⟨g, hg_ker⟩, ?_⟩
      change J.mkQ ⟨homogForm k g, homogForm_isHomogeneous k g⟩ = J.mkQ ⟨P, hP⟩
      exact congrArg J.mkQ (Subtype.ext (by
        change homogForm k g = P
        rw [homogForm_mvPolyToHoloGerm, MvPolynomial.homogeneousComponent_eq_self hP]))
    have htoHomog_ker : LinearMap.ker toHomog = K_sub := by
      ext ⟨g, hg⟩
      change J.mkQ ⟨homogForm k g, homogForm_isHomogeneous k g⟩ = 0 ↔ g ∈ I (k + 1)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change homogForm k g ∈ inStarIdeal V ↔ g ∈ vanishingIdeal V ⊔ kerTrunc n (k + 1)
      rw [mem_inStarIdeal_homogeneous_iff V k (homogForm_isHomogeneous k g)]
      constructor
      · rintro ⟨h, ⟨hh_van, hh_ker⟩, hh_eq⟩
        have hsub_ker : g - h ∈ kerTrunc n (k + 1) := by
          rw [mem_kerTrunc_iff_homogForm]
          intro m hm
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · rw [homogForm_sub, (mem_kerTrunc_iff_homogForm g).mp hg m hlt,
              (mem_kerTrunc_iff_homogForm h).mp hh_ker m hlt, sub_zero]
          · rw [homogForm_sub, hh_eq, sub_self]
        have hsum : g = h + (g - h) := by ring
        rw [hsum]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hh_van) (Ideal.mem_sup_right hsub_ker)
      · intro hg_sup
        obtain ⟨h, hh_van, r, hr_ker, hgr⟩ := Submodule.mem_sup.mp hg_sup
        have hh_ker : h ∈ kerTrunc n k := by
          have heq : h = g - r := by rw [← hgr]; ring
          rw [heq]
          exact (kerTrunc n k).sub_mem hg (hker_le hr_ker)
        refine ⟨h, Ideal.mem_inf.mpr ⟨hh_van, hh_ker⟩, ?_⟩
        rw [← hgr, homogForm_add, (mem_kerTrunc_iff_homogForm r).mp hr_ker k (Nat.lt_succ_self k),
          add_zero]
    let e_ker : LinearMap.ker φ ≃ₗ[ℂ] (H ⧸ J) :=
      (toKer.quotKerEquivOfSurjective htoKer_surj).symm.trans
        ((Submodule.quotEquivOfEq _ _ (htoKer_ker.trans htoHomog_ker.symm)).trans
          (toHomog.quotKerEquivOfSurjective htoHomog_surj))
    have hfin_H : Module.Finite ℂ H := module_finite_homogeneousSubmodule n k
    have hfin_HJ : Module.Finite ℂ (H ⧸ J) := inferInstance
    have hfin_ker : Module.Finite ℂ (LinearMap.ker φ) := Module.Finite.equiv e_ker.symm
    have hfin_Ik : Module.Finite ℂ (HoloGerm n ⧸ I k) := ih.1
    have hfin_quot : Module.Finite ℂ ((HoloGerm n ⧸ I (k + 1)) ⧸ LinearMap.ker φ) :=
      Module.Finite.equiv (φ.quotKerEquivOfSurjective hφ_surj).symm
    have hfin_succ : Module.Finite ℂ (HoloGerm n ⧸ I (k + 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker φ)
    refine ⟨hfin_succ, ?_⟩
    have hrank_add := LinearMap.finrank_range_add_finrank_ker φ
    let e_range : LinearMap.range φ ≃ₗ[ℂ] (HoloGerm n ⧸ I k) :=
      LinearEquiv.ofTop (LinearMap.range φ) (LinearMap.range_eq_top.mpr hφ_surj)
    rw [← hrank_add, e_range.finrank_eq, e_ker.finrank_eq, ih.2, Finset.sum_range_succ]

/-! ### 2. Polynomial growth bounds and `dim (C₀ V) ≤ dim V` for irreducible `V` -/

private theorem germTaylorCoeff_prod_coordGerm {q : ℕ} (α β : Fin q → ℕ) :
    germTaylorCoeff (∏ i : Fin q, coordGerm q i ^ (α i)) β = if β = α then 1 else 0 := by
  let P : MvPolynomial (Fin q) ℂ := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1
  have hP_eq : mvPolyToHoloGermAlgHom q P = ∏ i : Fin q, coordGerm q i ^ (α i) := by
    dsimp only [P]
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
    simp [mvPolyToHoloGermAlgHom]
  let m : ℕ := midxAbs β
  have hhm := congrArg (fun Q : MvPolynomial (Fin q) ℂ =>
      Q.coeff (Finsupp.equivFunOnFinite.symm β))
    (homogForm_mvPolyToHoloGerm m P)
  rw [hP_eq, coeff_homogForm, MvPolynomial.coeff_homogeneousComponent] at hhm
  have hdeg : (Finsupp.equivFunOnFinite.symm β).degree = m := by
    rw [finsupp_degree_eq_midxAbs]
    rfl
  change (if midxAbs β = m then germTaylorCoeff (∏ i : Fin q, coordGerm q i ^ (α i)) β else 0) =
    if (Finsupp.equivFunOnFinite.symm β).degree = m then
      P.coeff (Finsupp.equivFunOnFinite.symm β)
    else 0 at hhm
  simp only [m, hdeg, ↓reduceIte] at hhm
  rw [hhm, MvPolynomial.coeff_monomial]
  by_cases hba : β = α
  · subst hba; simp
  · have hne : Finsupp.equivFunOnFinite.symm α ≠ Finsupp.equivFunOnFinite.symm β := fun h =>
      hba (Equiv.injective Finsupp.equivFunOnFinite.symm h).symm
    simp [hba, hne]

theorem finrank_quot_p_sup_kerTrunc_le_of_finite {q n : ℕ} (hq : q ≤ n)
    {p : Ideal (HoloGerm n)}
    (hfin : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p)) :
    ∃ M : ℕ, ∀ K : ℕ, 1 ≤ K →
      Module.finrank ℂ (HoloGerm n ⧸ ((p ⊔ kerTrunc n K).restrictScalars ℂ)) ≤ M * K ^ q := by
  classical
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
    ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra
  have hfin' : Module.Finite (HoloGerm q) (HoloGerm n ⧸ p) := hfin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := HoloGerm q) (M := HoloGerm n ⧸ p)
  let M : ℕ := S.card
  let eS : Fin M ≃ S := S.equivFin.symm
  have hrep : ∀ m : Fin M, ∃ e : HoloGerm n, Ideal.Quotient.mk p e = (eS m).1 :=
    fun m => Ideal.Quotient.mk_surjective (eS m).1
  choose e he_eq using hrep
  refine ⟨M, fun K _ => ?_⟩
  let I_K : Submodule ℂ (HoloGerm n) := (p ⊔ kerTrunc n K).restrictScalars ℂ
  let v : Fin M × (Fin q → Fin K) → HoloGerm n ⧸ I_K := fun ⟨m, f⟩ =>
    I_K.mkQ (embedHoloGermUp hq (∏ i : Fin q, coordGerm q i ^ (f i).val) * e m)
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := I_K.mkQ_surjective x
    have hy_mem : Ideal.Quotient.mk p y ∈ Submodule.span (HoloGerm q) (S : Set (HoloGerm n ⧸ p)) := by
      rw [hS]; trivial
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hy_mem
    let a : Fin M → HoloGerm q := fun m => c (eS m).1
    have hy_mod_p : y - ∑ m : Fin M, embedHoloGermUp hq (a m) * e m ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
      have hsum_eq : (∑ m : Fin M, Ideal.Quotient.mk p (embedHoloGermUp hq (a m) * e m)) =
          c.sum fun s r => r • s := by
        have h1 : ∀ m : Fin M, Ideal.Quotient.mk p (embedHoloGermUp hq (a m) * e m) =
            a m • (eS m).1 := fun m => by
          rw [map_mul, ← he_eq m]
          rfl
        simp_rw [h1]
        have hc_sub : c.support ⊆ S := Finset.coe_subset.mp hc_supp
        have hsum_S : ∑ x : Fin M, a x • (eS x).1 = ∑ s ∈ S, c s • s := by
          rw [← Finset.sum_attach (s := S) (f := fun s => c s • s)]
          exact (Fintype.sum_equiv eS.symm (fun s => c s.1 • s.1)
            (fun m => c (eS m).1 • (eS m).1) (fun s => by simp)).symm
        rw [hsum_S, Finsupp.sum]
        exact (Finset.sum_subset hc_sub (fun s _ hs => by
          simp [Finsupp.notMem_support_iff.mp hs])).symm
      rw [hsum_eq, hc_sum]
    let truncPoly : HoloGerm q → HoloGerm q := fun g =>
      ∑ f : Fin q → Fin K,
        germTaylorCoeff g (fun i => (f i).val) • ∏ i : Fin q, coordGerm q i ^ (f i).val
    have htrunc_ker : ∀ g : HoloGerm q, g - truncPoly g ∈ kerTrunc q K := by
      intro g β hβ
      have hsub_eq : g - truncPoly g = g + (-1 : ℂ) • truncPoly g := by
        rw [neg_one_smul, sub_eq_add_neg]
      rw [hsub_eq, germTaylorCoeff_add, germTaylorCoeff_smul]
      have hβ_lt : ∀ i : Fin q, β i < K := fun i =>
        lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hβ
      let f₀ : Fin q → Fin K := fun i => ⟨β i, hβ_lt i⟩
      have hcoeff_trunc : germTaylorCoeff (truncPoly g) β = germTaylorCoeff g β := by
        dsimp only [truncPoly]
        have hlin : ∀ (F : Finset (Fin q → Fin K)) (T : (Fin q → Fin K) → HoloGerm q),
            germTaylorCoeff (∑ f ∈ F, T f) β = ∑ f ∈ F, germTaylorCoeff (T f) β := by
          intro F T
          induction F using Finset.induction_on with
          | empty => exact (kerTrunc q (midxAbs β + 1)).zero_mem β (Nat.lt_succ_self _)
          | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, germTaylorCoeff_add, ih]
        rw [hlin]
        rw [Finset.sum_eq_single f₀]
        · rw [germTaylorCoeff_smul, germTaylorCoeff_prod_coordGerm]
          have hfeq : (fun i : Fin q => (f₀ i).val) = β := rfl
          simp [hfeq]
        · intro f _ hf
          rw [germTaylorCoeff_smul, germTaylorCoeff_prod_coordGerm]
          have hne : β ≠ fun i : Fin q => (f i).val := fun heq => by
            apply hf
            ext i
            exact (congrFun heq i).symm
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ f₀))
      rw [hcoeff_trunc]
      ring
    have hy_mod_ker : (∑ m : Fin M, embedHoloGermUp hq (a m) * e m) -
        ∑ m : Fin M, embedHoloGermUp hq (truncPoly (a m)) * e m ∈ kerTrunc n K := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun m _ => ?_
      have hdiff : embedHoloGermUp hq (a m) * e m - embedHoloGermUp hq (truncPoly (a m)) * e m =
          embedHoloGermUp hq (a m - truncPoly (a m)) * e m := by
        rw [map_sub, sub_mul]
      rw [hdiff]
      exact (kerTrunc n K).mul_mem_right _
        (embedHoloGermUp_kerTrunc_le hq (Ideal.mem_map_of_mem _ (htrunc_ker (a m))))
    have hy_in : y - ∑ m : Fin M, embedHoloGermUp hq (truncPoly (a m)) * e m ∈ I_K := by
      have hsplit : y - ∑ m : Fin M, embedHoloGermUp hq (truncPoly (a m)) * e m =
          (y - ∑ m : Fin M, embedHoloGermUp hq (a m) * e m) +
            ((∑ m : Fin M, embedHoloGermUp hq (a m) * e m) -
              ∑ m : Fin M, embedHoloGermUp hq (truncPoly (a m)) * e m) := by ring
      rw [hsplit]
      change _ ∈ p ⊔ kerTrunc n K
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy_mod_p) (Ideal.mem_sup_right hy_mod_ker)
    have hmk_eq : I_K.mkQ y =
        ∑ m : Fin M, ∑ f : Fin q → Fin K,
          germTaylorCoeff (a m) (fun i => (f i).val) • v (m, f) := by
      have heq1 : I_K.mkQ y = I_K.mkQ (∑ m : Fin M, embedHoloGermUp hq (truncPoly (a m)) * e m) := by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hy_in
      rw [heq1, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [truncPoly]
      rw [map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hsm : embedHoloGermUp hq
          (germTaylorCoeff (a m) (fun i => (f i).val) • ∏ i : Fin q, coordGerm q i ^ (f i).val) *
            e m =
          germTaylorCoeff (a m) (fun i => (f i).val) •
            (embedHoloGermUp hq (∏ i : Fin q, coordGerm q i ^ (f i).val) * e m) := by
        rw [map_smul, smul_mul_assoc]
      rw [hsm, map_smul]
    rw [hmk_eq]
    exact Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun f _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, f), rfl⟩)
  have hle := finrank_span_le_card (R := ℂ) (M := HoloGerm n ⧸ I_K) (Set.range v)
  rw [hspan, finrank_top] at hle
  have hcard : (Set.range v).toFinset.card ≤ M * K ^ q := by
    calc (Set.range v).toFinset.card
        ≤ Fintype.card (Fin M × (Fin q → Fin K)) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by rw [Finset.card_univ])
      _ = M * K ^ q := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change Module.finrank ℂ (HoloGerm n ⧸ I_K) ≤ M * K ^ q
  exact hle.trans hcard

private theorem exists_equiv_fin_of_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} (b : Module.Basis ι K V) (hfin : Finite ι) {d : ℕ}
    (hd : Module.finrank K V = d) : Nonempty (Fin d ≃ ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis b, hd]
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

theorem exists_coord_injective_subpoly_of_isComplexManifoldAt {n d : ℕ} {X : Set (Cn n)}
    {I : Ideal (MvPolynomial (Fin n) ℂ)} (hXI : X = {w | ∀ P ∈ I, polyEvalCn P w = 0})
    {w₀ : Cn n} (hman : IsComplexManifoldAt d X w₀) :
    ∃ ι : Fin d ↪ Fin n, I.comap (MvPolynomial.rename ι).toRingHom = ⊥ := by
  classical
  cases d with
  | zero =>
    let ι : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
    refine ⟨ι, eq_bot_iff.mpr fun P hP => ?_⟩
    have hPI : MvPolynomial.rename ι P ∈ I := hP
    have hw₀I : polyEvalCn (MvPolynomial.rename ι P) w₀ = 0 := by
      have hw₀X : w₀ ∈ X := hman.1
      rw [hXI] at hw₀X
      exact hw₀X _ hPI
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext s
      have hs0 : s = 0 := Subsingleton.elim s 0
      subst hs0
      simp
    rw [hP_const, MvPolynomial.rename_C, polyEvalCn_C] at hw₀I
    rw [Ideal.mem_bot, hP_const, hw₀I, map_zero]
  | succ d' =>
    let d := d' + 1
    obtain ⟨hw₀X, W, O, φ, ψ, hWo, hw₀W, hOo, hφ, hψ, himg, hleft⟩ := hman
    have hw₀_im : w₀ ∈ φ '' O := himg.symm ▸ ⟨hw₀X, hw₀W⟩
    obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hw₀_im
    have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
    have hψ_at : DifferentiableAt ℂ ψ w₀ := hψ.differentiableAt (hWo.mem_nhds hw₀W)
    have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 u₀] id :=
      Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => hleft u hu
    have hfderiv_comp : (fderiv ℂ ψ w₀).comp (fderiv ℂ φ u₀) = ContinuousLinearMap.id ℂ (Cn d) := by
      have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ w₀).comp (fderiv ℂ φ u₀)) u₀ := by
        have hψ' : HasFDerivAt ψ (fderiv ℂ ψ w₀) (φ u₀) := by rw [hu₀_eq]; exact hψ_at.hasFDerivAt
        exact hψ'.comp u₀ hφ_at.hasFDerivAt
      have h2 : HasFDerivAt (id : Cn d → Cn d) (ContinuousLinearMap.id ℂ (Cn d)) u₀ :=
        (ContinuousLinearMap.id ℂ (Cn d)).hasFDerivAt
      exact (hcomp_eq.hasFDerivAt_iff.mp h1).unique h2
    let T : Cn d →L[ℂ] Cn n := fderiv ℂ φ u₀
    have hinjT : Function.Injective T := by
      intro u₁ u₂ hu
      have := congrArg (fderiv ℂ ψ w₀) hu
      simpa [T, ← ContinuousLinearMap.comp_apply, hfderiv_comp] using this
    let eval_k : Fin n → Module.Dual ℂ (Cn d) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap.comp T.toLinearMap
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range eval_k) := by
      rw [top_le_iff]
      by_contra hne
      let S_span := Submodule.span ℂ (Set.range eval_k)
      have hfin_lt : Module.finrank ℂ S_span < Module.finrank ℂ (Module.Dual ℂ (Cn d)) :=
        Submodule.finrank_lt hne
      have hfin_dual : Module.finrank ℂ (Module.Dual ℂ (Cn d)) = Module.finrank ℂ (Cn d) :=
        Subspace.dual_finrank_eq
      let ev : Cn d →ₗ[ℂ] Module.Dual ℂ S_span :=
        { toFun := fun u =>
            { toFun := fun ℓ => ℓ.1 u
              map_add' := fun ℓ₁ ℓ₂ => by simp
              map_smul' := fun c ℓ => by simp }
          map_add' := fun u₁ u₂ => by ext ℓ; simp
          map_smul' := fun c u => by ext ℓ; simp }
      have hev_inj : ¬ Function.Injective ev := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Subspace.dual_finrank_eq] at hle
        omega
      rw [Function.Injective] at hev_inj
      push Not at hev_inj
      obtain ⟨u₁, u₂, hev_eq, hu_ne⟩ := hev_inj
      let u := u₁ - u₂
      have hu0 : u ≠ 0 := sub_ne_zero.mpr hu_ne
      have hTu : T u = 0 := by
        apply Cn.ext
        intro k
        have hk1 := congrArg (fun φ_d : Module.Dual ℂ S_span =>
          φ_d ⟨eval_k k, Submodule.subset_span ⟨k, rfl⟩⟩) hev_eq
        change eval_k k u₁ = eval_k k u₂ at hk1
        change (T (u₁ - u₂)) k = 0
        rw [map_sub, PiLp.sub_apply, sub_eq_zero]
        exact hk1
      exact hu0 (hinjT (hTu.trans (map_zero T).symm))
    let b := Module.Basis.ofSpan hspan
    have hb_sub := Module.Basis.ofSpan_subset hspan
    have hmem_f : ∀ x, ∃ k : Fin n, eval_k k = b x := fun x => by
      obtain ⟨k, hk⟩ := hb_sub ⟨x, rfl⟩
      exact ⟨k, hk⟩
    choose f hf_eq using hmem_f
    have hf_inj : Function.Injective f := fun x₁ x₂ h => by
      apply b.injective
      rw [← hf_eq x₁, ← hf_eq x₂, h]
    have hd_dual : Module.finrank ℂ (Module.Dual ℂ (Cn d)) = d := by
      rw [Subspace.dual_finrank_eq]
      simp [Cn, d]
    obtain ⟨eIdx⟩ := exists_equiv_fin_of_basis b (Finite.of_injective f hf_inj) hd_dual
    let ι : Fin d ↪ Fin n := ⟨fun j => f (eIdx j), fun j₁ j₂ h => eIdx.injective (hf_inj h)⟩
    refine ⟨ι, eq_bot_iff.mpr fun P hP => ?_⟩
    let b' := b.reindex eIdx.symm
    have hb'_eq : ∀ j : Fin d, b' j = eval_k (ι j) := fun j => by
      change (b.reindex eIdx.symm) j = eval_k (f (eIdx j))
      rw [Module.Basis.coe_reindex, Equiv.symm_symm, Function.comp_apply, hf_eq]
    let proj_ι : Cn n →L[ℂ] Cn d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => Cn.mk fun j => w (ι j)
          map_add' := fun _ _ => by apply Cn.ext; intro j; simp
          map_smul' := fun _ _ => by apply Cn.ext; intro j; simp }
    have hinj_comp : Function.Injective (proj_ι.comp T) := by
      intro u₁ u₂ hu
      rw [← sub_eq_zero]
      by_contra hu0
      let u := u₁ - u₂
      have hproj_u : proj_ι (T u) = 0 := by
        change proj_ι (T (u₁ - u₂)) = 0
        rw [map_sub, map_sub, sub_eq_zero]
        exact hu
      have hb'_u : ∀ j : Fin d, b' j u = 0 := fun j => by
        rw [hb'_eq j]
        exact congrArg (fun v : Cn d => v j) hproj_u
      have hdual_u : ∀ ℓ : Module.Dual ℂ (Cn d), ℓ u = 0 := fun ℓ => by
        rw [← b'.sum_repr ℓ]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun j _ => by rw [hb'_u j, mul_zero]
      apply hu0
      apply Cn.ext
      intro j
      exact hdual_u (EuclideanSpace.proj (𝕜 := ℂ) j).toLinearMap
    have hbij : Function.Bijective (proj_ι.comp T) :=
      ⟨hinj_comp,
        (LinearMap.injective_iff_surjective (f := (proj_ι.comp T).toLinearMap)).mp hinj_comp⟩
    let F : Cn d × Cn d → Cn d := fun p => proj_ι (φ p.1) - p.2
    let Ω : Set (Cn d × Cn d) := O ×ˢ Set.univ
    have hΩo : IsOpen Ω := hOo.prod isOpen_univ
    have hmemΩ : (u₀, proj_ι w₀) ∈ Ω := ⟨hu₀O, Set.mem_univ _⟩
    have hF_diff : DifferentiableOn ℂ F Ω :=
      ((proj_ι.differentiable.comp_differentiableOn hφ).comp differentiableOn_fst
        (fun _ hp => hp.1)).sub differentiableOn_snd
    have hF0 : F (u₀, proj_ι w₀) = 0 := by
      simp [F, hu₀_eq]
    have hF_fderiv : fderiv ℂ (fun u => F (u, proj_ι w₀)) u₀ = proj_ι.comp T := by
      have hasF : HasFDerivAt (fun u => F (u, proj_ι w₀)) (proj_ι.comp T) u₀ := by
        have h1 : HasFDerivAt (fun u => proj_ι (φ u)) (proj_ι.comp T) u₀ :=
          proj_ι.hasFDerivAt.comp u₀ hφ_at.hasFDerivAt
        simpa [F] using h1.sub_const (proj_ι w₀)
      exact hasF.fderiv
    have hBij' : Function.Bijective (fderiv ℂ (fun u => F (u, proj_ι w₀)) u₀) := by
      rwa [hF_fderiv]
    obtain ⟨_, σ, t_star, _, hσ, hsubΩ, _, _, hmaps, _, hiff, _⟩ :=
      Standard.Holomorphic.holomorphic_implicit_function_cn hΩo hmemΩ hF_diff hF0 hBij'
    have hP_ball : ∀ y ∈ Metric.ball (proj_ι w₀) σ, polyEvalCn P y = 0 := by
      intro y hy
      have hy_t : (t_star y, y) ∈ Ω := hsubΩ ⟨hmaps hy, hy⟩
      have hFt : F (t_star y, y) = 0 := (hiff y hy (t_star y) (hmaps hy)).mpr rfl
      have hproj_eq : proj_ι (φ (t_star y)) = y := sub_eq_zero.mp hFt
      have hφX : φ (t_star y) ∈ X := (himg.subset ⟨t_star y, hy_t.1, rfl⟩).1
      rw [hXI] at hφX
      have hren : polyEvalCn (MvPolynomial.rename ι P) (φ (t_star y)) = 0 := hφX _ hP
      have heval_ren : polyEvalCn (MvPolynomial.rename ι P) (φ (t_star y)) = polyEvalCn P y := by
        unfold polyEvalCn
        rw [MvPolynomial.eval_rename]
        exact congrArg (fun f => MvPolynomial.eval f P)
          (funext fun j => congrArg (fun v : Cn d => v j) hproj_eq)
      rwa [heval_ren] at hren
    by_contra hPne
    have hD_conn : IsConnected (Metric.ball (proj_ι w₀) σ) :=
      ⟨⟨proj_ι w₀, Metric.mem_ball_self hσ⟩, (convex_ball (proj_ι w₀) σ).isPreconnected⟩
    have hnz := Standard.Holomorphic.mvPolynomial_zero_set_compl_open_dense_connected
      Metric.isOpen_ball hD_conn hPne
    have hnonempty : ({a ∈ Metric.ball (proj_ι w₀) σ |
        MvPolynomial.eval (fun k => a k) P ≠ 0}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hmem := hnz.2.1 (Metric.mem_ball_self hσ)
      rw [hemp, closure_empty] at hmem
      exact hmem
    obtain ⟨y, hyB, hyne⟩ := hnonempty
    exact hyne (hP_ball y hyB)

private theorem isLocalBiholo_cle {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    IsLocalBiholo n Set.univ Set.univ 0 0 (A : Cn n → Cn n) (A.symm : Cn n → Cn n) :=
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

private theorem mapCLE_eq_comapGerm {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    SetGerm.mapCLE A V =
      comapGerm (A.symm : Cn n → Cn n) (isLocalBiholo_cle A).continuousAt_bwd
        (isLocalBiholo_cle A).inv_pt V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (A '' X) = SetGerm.ofSet (A.symm ⁻¹' X)
    congr 1
    ext w
    exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa using hx,
      fun hw => ⟨A.symm w, hw, A.apply_symm_apply w⟩⟩

private theorem isAnalyticGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).IsAnalyticGerm ↔ V.IsAnalyticGerm := by
  rw [mapCLE_eq_comapGerm]
  exact isAnalyticGerm_comapGerm_iff (isLocalBiholo_cle A) V

private theorem isIrreducibleAnalyticGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n)
    (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  rw [mapCLE_eq_comapGerm]
  exact isIrreducibleAnalyticGerm_comapGerm_iff (isLocalBiholo_cle A) V

private theorem dimWithBot_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).dimWithBot = V.dimWithBot := by
  rw [mapCLE_eq_comapGerm]
  exact dimWithBot_comapGerm (isLocalBiholo_cle A) V

private theorem hasDimNear_dim_of_ne_bot {n : ℕ} {V : SetGerm0 n} (hne : V.dimWithBot ≠ ⊥) :
    V.HasDimNear V.dim := by
  let S : Set ℕ := {d : ℕ | V.HasDimNear d}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have himg : ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]; exact hEmp
    have hbot : V.dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ⊥
      rw [himg, csSup_empty]
    exact hne hbot
  have hS_bdd : BddAbove S := ⟨n, fun _ hd => hd.le_ambient⟩
  exact Nat.sSup_mem hS_ne hS_bdd

theorem dimWithBot_tangentCone_le_of_irred {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) :
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot ≤ V.dimWithBot := by
  classical
  let p := vanishingIdeal V
  have hp : p.IsPrime := isPrime_vanishingIdeal hV
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  let q := D.q
  have hq : q ≤ n := D.hq_le
  have hV_dim : V.dimWithBot = (q : WithBot ℕ) := by
    rw [← idealZeroGerm_vanishingIdeal hV.1]
    exact dimWithBot_idealZeroGerm_of_primeParam hp D
  rw [hV_dim]
  let V' := SetGerm.mapCLE D.A V
  have hV'_ana : V'.IsAnalyticGerm := (isAnalyticGerm_mapCLE_iff D.A V).mpr hV.1
  have hp'_eq : D.p' = vanishingIdeal V' := (vanishingIdeal_mapCLE D.A V).symm
  obtain ⟨M, hM⟩ := finrank_quot_p_sup_kerTrunc_le_of_finite hq D.finite_base
  have hM_sum : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.range K,
        Module.finrank ℂ
          (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸
            (((inStarIdeal V').restrictScalars ℂ).comap
              (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).subtype)) ≤
        M * K ^ q := by
    intro K hK
    have heq := (finrank_quot_p_sup_kerTrunc_eq_sum (V := V') K).2
    rw [← hp'_eq] at heq
    rw [← heq]
    exact hM K hK
  let X' := C87.W6.tangentCone V'
  have hX'_dim : (SetGerm.ofSet X' : SetGerm0 n).dimWithBot =
      (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot := by
    have hcone : X' = D.A '' C87.W6.tangentCone V := tangentCone_mapCLE D.A V
    change (SetGerm.ofSet X' : SetGerm0 n).dimWithBot = _
    rw [hcone]
    exact dimWithBot_mapCLE D.A (SetGerm.ofSet (C87.W6.tangentCone V))
  rw [← hX'_dim]
  by_contra hnot
  have hX'_ne : (SetGerm.ofSet X' : SetGerm0 n).dimWithBot ≠ ⊥ := by
    intro hbot
    rw [hbot] at hnot
    exact hnot bot_le
  let d : ℕ := (SetGerm.ofSet X' : SetGerm0 n).dim
  have hX'_eq : (SetGerm.ofSet X' : SetGerm0 n).dimWithBot = (d : WithBot ℕ) :=
    dimWithBot_eq_coe_dim_of_ne_bot hX'_ne
  rw [hX'_eq] at hnot
  have hqd : q < d := WithBot.coe_lt_coe.mp (lt_of_not_ge hnot)
  have hd_pos : 1 ≤ d := by omega
  have hX'_has : (SetGerm.ofSet X' : SetGerm0 n).HasDimNear d :=
    hasDimNear_dim_of_ne_bot hX'_ne
  obtain ⟨w₀, _, hw₀_man⟩ := hX'_has Set.univ isOpen_univ (Set.mem_univ 0)
  have hX'_zero : X' = {w : Cn n | ∀ P ∈ inStarIdeal V', polyEvalCn P w = 0} :=
    tangentCone_eq_zeroLocus_inStarIdeal hV'_ana
  obtain ⟨ι, hι_bot⟩ := exists_coord_injective_subpoly_of_isComplexManifoldAt hX'_zero hw₀_man
  let m : ℕ := M * d ^ q + 1
  have hm_pos : 1 ≤ m := by omega
  let K : ℕ := d * m
  have hK_pos : 1 ≤ K := Nat.mul_pos hd_pos hm_pos
  have hcard_le : ∀ k ∈ Finset.range K,
      (Finset.univ.filter (fun f : Fin d → Fin m => ∑ j : Fin d, (f j).val = k)).card ≤
        Module.finrank ℂ
          (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸
            (((inStarIdeal V').restrictScalars ℂ).comap
              (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).subtype)) := by
    intro k _
    let H_d := MvPolynomial.homogeneousSubmodule (Fin d) ℂ k
    let H_n := MvPolynomial.homogeneousSubmodule (Fin n) ℂ k
    let J_n : Submodule ℂ H_n := ((inStarIdeal V').restrictScalars ℂ).comap H_n.subtype
    let S_k := Finset.univ.filter (fun f : Fin d → Fin m => ∑ j : Fin d, (f j).val = k)
    let v : S_k → H_d := fun f =>
      ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (f.1 j).val) 1,
        MvPolynomial.isHomogeneous_monomial 1 (by
          rw [finsupp_degree_eq_midxAbs]
          exact (Finset.mem_filter.mp f.2).2)⟩
    have hv_lin : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc f
      have hc_val := congrArg (fun P : MvPolynomial (Fin d) ℂ =>
        P.coeff (Finsupp.equivFunOnFinite.symm fun j => (f.1 j).val)) (congrArg Subtype.val hc)
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        AddMonoidAlgebra.coeff_zero] at hc_val
      rw [Finset.sum_eq_single f] at hc_val
      · dsimp only [v] at hc_val
        rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one] at hc_val
        exact hc_val
      · intro g _ hg
        rw [MvPolynomial.coeff_monomial]
        have hne : (Finsupp.equivFunOnFinite.symm fun j => (g.1 j).val) ≠
            Finsupp.equivFunOnFinite.symm fun j => (f.1 j).val := fun heq => by
          apply hg
          apply Subtype.ext
          ext j
          exact congrFun (Equiv.injective Finsupp.equivFunOnFinite.symm heq) j
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ f))
    have hcard_Hd : S_k.card ≤ Module.finrank ℂ H_d := by
      have hfin_Hd : Module.Finite ℂ H_d := module_finite_homogeneousSubmodule d k
      simpa using hv_lin.fintype_card_le_finrank
    let φ_ren : H_d →ₗ[ℂ] (H_n ⧸ J_n) :=
      { toFun := fun Q => J_n.mkQ ⟨MvPolynomial.rename ι Q.1, Q.2.rename_isHomogeneous⟩
        map_add' := fun Q₁ Q₂ => by
          rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
        map_smul' := fun c Q => by
          rw [← map_smul]; congr 1
          exact Subtype.ext (by simp [Algebra.smul_def]) }
    have hφ_inj : Function.Injective φ_ren := by
      rw [injective_iff_map_eq_zero]
      intro Q hQ
      change J_n.mkQ ⟨MvPolynomial.rename ι Q.1, _⟩ = 0 at hQ
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hQ
      have hmem : Q.1 ∈ (inStarIdeal V').comap (MvPolynomial.rename ι).toRingHom := hQ
      rw [hι_bot, Ideal.mem_bot] at hmem
      exact Subtype.ext hmem
    have hfin_Hn : Module.Finite ℂ H_n := module_finite_homogeneousSubmodule n k
    have hfin_HnJn : Module.Finite ℂ (H_n ⧸ J_n) := inferInstance
    have hle_fin : Module.finrank ℂ H_d ≤ Module.finrank ℂ (H_n ⧸ J_n) :=
      LinearMap.finrank_le_finrank_of_injective hφ_inj
    exact hcard_Hd.trans hle_fin
  have hsum_range : m ^ d = ∑ k ∈ Finset.range K,
      (Finset.univ.filter (fun f : Fin d → Fin m => ∑ j : Fin d, (f j).val = k)).card := by
    have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin d → Fin m)),
        (∑ j : Fin d, (f j).val) ∈ Finset.range K := by
      intro f _
      rw [Finset.mem_range]
      calc ∑ j : Fin d, (f j).val
          < ∑ _j : Fin d, m := by
            refine Finset.sum_lt_sum (fun j _ => (f j).isLt.le) ⟨⟨0, hd_pos⟩, Finset.mem_univ _,
              (f ⟨0, hd_pos⟩).isLt⟩
        _ = d * m := by simp
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin d → Fin m => ∑ j, (f j).val)
      (s := Finset.univ) (t := Finset.range K) hmaps
    simpa [Fintype.card_fun, Fintype.card_fin] using hfib
  have hpow_le : m ^ d ≤ M * K ^ q := by
    calc m ^ d
        = ∑ k ∈ Finset.range K,
            (Finset.univ.filter (fun f : Fin d → Fin m => ∑ j : Fin d, (f j).val = k)).card :=
          hsum_range
      _ ≤ ∑ k ∈ Finset.range K,
            Module.finrank ℂ
              (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸
                (((inStarIdeal V').restrictScalars ℂ).comap
                  (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).subtype)) :=
          Finset.sum_le_sum hcard_le
      _ ≤ M * K ^ q := hM_sum K hK_pos
  have hpow_lt : M * K ^ q < m ^ d := by
    calc M * K ^ q
        = (M * d ^ q) * m ^ q := by
          dsimp only [K]
          rw [mul_pow]
          ring
      _ < m * m ^ q := Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (pow_pos hm_pos q)
      _ = m ^ (q + 1) := by rw [pow_succ']
      _ ≤ m ^ d := Nat.pow_le_pow_right hm_pos hqd
  omega

/-! ### 3. Admissible subspace selection, `dim V ≤ dim (C₀ V)`, and `dim = 0` classification -/

private theorem exists_notMem_biUnion_submodules {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ι : Type*} (S : Finset ι) (W : ι → Submodule ℂ E) (hW : ∀ i ∈ S, W i ≠ ⊤) :
    ∃ x : E, ∀ i ∈ S, x ∉ W i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s has ih =>
    obtain ⟨y, hy⟩ := ih fun i hi => hW i (Finset.mem_insert_of_mem hi)
    by_cases hya : y ∈ W a
    · have hz_ex : ∃ z : E, z ∉ W a := by
        by_contra hall
        push Not at hall
        exact hW a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun z _ => hall z)
      obtain ⟨z, hza⟩ := hz_ex
      let bad_i : s → Finset ℂ := fun i =>
        if h : ∃ t : ℂ, y + t • z ∈ W i.1 then {Classical.choose h} else ∅
      let bad : Finset ℂ := insert (0 : ℂ) (s.attach.biUnion bad_i)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨y + t • z, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        apply hza
        have htz : t • z ∈ W i := by
          have hsub := (W i).sub_mem hmem hya
          simpa using hsub
        have hzmem := (W i).smul_mem t⁻¹ htz
        rwa [inv_smul_smul₀ ht0] at hzmem
      · intro hmem
        have hex : ∃ t' : ℂ, y + t' • z ∈ W i := ⟨t, hmem⟩
        let t' := Classical.choose hex
        have ht'_mem : y + t' • z ∈ W i := Classical.choose_spec hex
        by_cases htt' : t = t'
        · apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨i, his⟩, Finset.mem_attach _ _, ?_⟩)
          dsimp only [bad_i]
          split_ifs
          exact Finset.mem_singleton.mpr htt'
        · have hsub_mem : (t - t') • z ∈ W i := by
            have heq : (t - t') • z = (y + t • z) - (y + t' • z) := by
              rw [sub_smul]; abel
            rw [heq]
            exact (W i).sub_mem hmem ht'_mem
          have hz_mem : z ∈ W i := by
            have hz1 := (W i).smul_mem (t - t')⁻¹ hsub_mem
            rwa [inv_smul_smul₀ (sub_ne_zero.mpr htt')] at hz1
          have hy_mem : y ∈ W i := by
            have heq : y = (y + t • z) - t • z := by abel
            rw [heq]
            exact (W i).sub_mem hmem ((W i).smul_mem t hz_mem)
          exact hy i his hy_mem
    · refine ⟨y, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hya
      · exact hy i his

private theorem ofLinear_add {n : ℕ} (ℓ₁ ℓ₂ : Cn n →ₗ[ℂ] ℂ) :
    HoloGerm.ofLinear (ℓ₁ + ℓ₂) = HoloGerm.ofLinear ℓ₁ + HoloGerm.ofLinear ℓ₂ := by
  ext1
  change (↑(fun z : Cn n => ℓ₁ z + ℓ₂ z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => ℓ₁ z) + ↑(fun z : Cn n => ℓ₂ z)
  rw [← Filter.Germ.coe_add]
  rfl

private theorem ofLinear_smul {n : ℕ} (c : ℂ) (ℓ : Cn n →ₗ[ℂ] ℂ) :
    HoloGerm.ofLinear (c • ℓ) = c • HoloGerm.ofLinear ℓ := by
  ext1
  change (↑(fun z : Cn n => c * ℓ z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    (HoloGerm.constRingHom n c).1 * ↑(fun z : Cn n => ℓ z)
  change (↑(fun z : Cn n => c * ℓ z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun _ : Cn n => c) * ↑(fun z : Cn n => ℓ z)
  rw [← Filter.Germ.coe_mul]
  rfl

private theorem dimWithBot_singleton_zero (n : ℕ) :
    (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).dimWithBot = (0 : WithBot ℕ) := by
  have heq : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
    ext z; simp
  rw [heq, SetGerm.dimWithBot_submodule, finrank_bot]
  rfl

private theorem isAnalyticGerm_singleton_zero (n : ℕ) :
    (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).IsAnalyticGerm := by
  have heq : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by
    ext z; simp
  rw [heq]
  exact SetGerm.isAnalyticGerm_submodule ⊥

theorem exists_cle_cone_inter_coordKernelLq_eq_zero {n d : ℕ} {X : Set (Cn n)}
    (hX : IsHomogAlgSet X) (hne : X.Nonempty) (hdn : d ≤ n)
    (hdim : (SetGerm.ofSet X : SetGerm0 n).dimWithBot ≤ (d : WithBot ℕ)) :
    ∃ A : Cn n ≃L[ℂ] Cn n, (A '' X) ∩ (coordKernelLq n d : Set (Cn n)) = {(0 : Cn n)} := by
  classical
  have hind : ∀ k : ℕ, k ≤ d → ∃ ℓ : Fin k → (Cn n →ₗ[ℂ] ℂ),
      LinearIndependent ℂ ℓ ∧
      (SetGerm.ofSet (X ∩ {z : Cn n | ∀ i : Fin k, ℓ i z = 0}) : SetGerm0 n).dimWithBot ≤
        ((d - k : ℕ) : WithBot ℕ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, linearIndependent_empty_type, ?_⟩
      have huniv : {z : Cn n | ∀ i : Fin 0, (Fin.elim0 i : Cn n →ₗ[ℂ] ℂ) z = 0} = Set.univ := by
        ext z; simp
      rw [huniv, Set.inter_univ, Nat.sub_zero]
      exact hdim
    | succ k ih =>
      intro hkd
      obtain ⟨ℓ, hlin, hdim_k⟩ := ih (Nat.le_of_succ_le hkd)
      let L_k : Submodule ℂ (Cn n) :=
        { carrier := {z : Cn n | ∀ i : Fin k, ℓ i z = 0}
          add_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
          zero_mem' := fun i => by simp
          smul_mem' := fun c {x} hx i => by simp [hx i] }
      let V_k : SetGerm0 n := SetGerm.ofSet (X ∩ (L_k : Set (Cn n)))
      have hX_Lk : IsHomogAlgSet (X ∩ (L_k : Set (Cn n))) :=
        hX.inter (isHomogAlgSet_submodule L_k)
      have hV_k_ana : V_k.IsAnalyticGerm := hX_Lk.isAlgSet.isAnalyticGerm 0
      obtain ⟨hfin, hsup, hdim_sup, _⟩ := analyticGerms_core_decomp_std V_k hV_k_ana
      let S₁ : Finset (SetGerm0 n) :=
        hfin.toFinset.filter (fun C : SetGerm0 n => (1 : WithBot ℕ) ≤ C.dimWithBot)
      let U_prev : Submodule ℂ (Cn n →ₗ[ℂ] ℂ) := Submodule.span ℂ (Set.range ℓ)
      have hU_prev_ne : U_prev ≠ ⊤ := by
        intro htop
        have hle := finrank_span_le_card (R := ℂ) (M := Cn n →ₗ[ℂ] ℂ) (Set.range ℓ)
        change Module.finrank ℂ U_prev ≤ _ at hle
        rw [htop, finrank_top, Subspace.dual_finrank_eq] at hle
        have hcard : (Set.range ℓ).toFinset.card ≤ k := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)
        have hn_cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
        omega
      let W_C : SetGerm0 n → Submodule ℂ (Cn n →ₗ[ℂ] ℂ) := fun C =>
        { carrier := {η : Cn n →ₗ[ℂ] ℂ | HoloGerm.ofLinear η ∈ vanishingIdeal C}
          add_mem' := fun {η₁ η₂} h₁ h₂ => by
            change HoloGerm.ofLinear (η₁ + η₂) ∈ vanishingIdeal C
            rw [ofLinear_add]
            exact (vanishingIdeal C).add_mem h₁ h₂
          zero_mem' := by
            change HoloGerm.ofLinear 0 ∈ vanishingIdeal C
            have h0 : HoloGerm.ofLinear (0 : Cn n →ₗ[ℂ] ℂ) = 0 := by ext1; rfl
            rw [h0]
            exact (vanishingIdeal C).zero_mem
          smul_mem' := fun c {η} hη => by
            change HoloGerm.ofLinear (c • η) ∈ vanishingIdeal C
            rw [ofLinear_smul]
            exact (vanishingIdeal C).smul_mem (algebraMap ℂ (HoloGerm n) c) hη }
      have hWC_ne : ∀ C ∈ S₁, W_C C ≠ ⊤ := by
        intro C hC htop
        have hC_comp : C ∈ V_k.irredComponents := hfin.mem_toFinset.mp (Finset.mem_filter.mp hC).1
        have hC_1 : (1 : WithBot ℕ) ≤ C.dimWithBot := (Finset.mem_filter.mp hC).2
        have hcoord_mem : ∀ r : Fin n, coordGerm n r ∈ vanishingIdeal C := fun r => by
          have hmem : (EuclideanSpace.proj (𝕜 := ℂ) r).toLinearMap ∈ W_C C := by
            rw [htop]; trivial
          exact hmem
        have hC_le_zero : C ≤ SetGerm.ofSet {(0 : Cn n)} := by
          rw [← SetGerm.ofSet_rep C, SetGerm.ofSet_le_iff]
          have hle_r : ∀ r : Fin n, ∀ᶠ z in 𝓝 (0 : Cn n),
              z ∈ C.rep → (coordGerm n r).repFn z = 0 := fun r => by
            have hle := hcoord_mem r
            rw [mem_vanishingIdeal_iff, ← SetGerm.ofSet_rep C, HoloGerm.zeroGerm,
              SetGerm.ofSet_le_iff] at hle
            exact hle
          have hev_r : ∀ r : Fin n, (coordGerm n r).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z r :=
            fun r => Filter.Germ.coe_eq.mp (coordGerm n r).coe_repFn
          filter_upwards [Filter.eventually_all.mpr hle_r, Filter.eventually_all.mpr hev_r] with
            z hz1 hz2 hzC
          rw [Set.mem_singleton_iff]
          apply Cn.ext
          intro r
          rw [← hz2 r]
          exact hz1 r hzC
        have hdim_le := dimWithBot_mono_of_isAnalyticGerm hC_comp.1.1
          (isAnalyticGerm_singleton_zero n) hC_le_zero
        rw [dimWithBot_singleton_zero] at hdim_le
        have h10 : (1 : WithBot ℕ) ≤ 0 := le_trans hC_1 hdim_le
        exact absurd h10 (by decide)
      let ι_opt := Option (SetGerm0 n)
      let S_opt : Finset ι_opt := insert none (S₁.image some)
      let W_opt : ι_opt → Submodule ℂ (Cn n →ₗ[ℂ] ℂ) := fun o =>
        match o with
        | none => U_prev
        | some C => W_C C
      have hW_opt : ∀ o ∈ S_opt, W_opt o ≠ ⊤ := by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl | hsome
        · exact hU_prev_ne
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hsome
          exact hWC_ne C hC
      obtain ⟨ℓ_new, hℓ_new⟩ := exists_notMem_biUnion_submodules S_opt W_opt hW_opt
      have hnot_prev : ℓ_new ∉ U_prev := hℓ_new none (Finset.mem_insert_self _ _)
      have hnot_WC : ∀ C ∈ S₁, ℓ_new ∉ W_C C := fun C hC =>
        hℓ_new (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hC))
      let ℓ' : Fin (k + 1) → (Cn n →ₗ[ℂ] ℂ) := Fin.snoc ℓ ℓ_new
      have hlin' : LinearIndependent ℂ ℓ' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        have hlast0 : c (Fin.last k) = 0 := by
          by_contra hne
          apply hnot_prev
          have heq : ℓ_new = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c i.castSucc • ℓ i := by
            have h1 : c (Fin.last k) • ℓ_new = -∑ i : Fin k, c i.castSucc • ℓ i := by
              have h2 : ∑ i : Fin k, c i.castSucc • ℓ' i.castSucc =
                  ∑ i : Fin k, c i.castSucc • ℓ i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [ℓ']
              rw [h2, show ℓ' (Fin.last k) = ℓ_new from Fin.snoc_last _ _] at hc
              exact eq_neg_of_add_eq_zero_right hc
            calc ℓ_new = (c (Fin.last k))⁻¹ • (c (Fin.last k) • ℓ_new) := by
                  rw [inv_smul_smul₀ hne]
              _ = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c i.castSucc • ℓ i := by
                  rw [h1, smul_neg, neg_smul]
          rw [heq]
          exact U_prev.smul_mem _ (U_prev.sum_mem fun i _ =>
            U_prev.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
        have hsum0 : ∑ i : Fin k, c i.castSucc • ℓ i = 0 := by
          have h2 : ∑ i : Fin k, c i.castSucc • ℓ' i.castSucc =
              ∑ i : Fin k, c i.castSucc • ℓ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [ℓ']
          rwa [h2, show ℓ' (Fin.last k) = ℓ_new from Fin.snoc_last _ _, hlast0, zero_smul,
            add_zero] at hc
        have hcast0 : ∀ i : Fin k, c i.castSucc = 0 := (Fintype.linearIndependent_iff.mp hlin) _ hsum0
        intro i
        refine Fin.lastCases hlast0 hcast0 i
      refine ⟨ℓ', hlin', ?_⟩
      let L_next : Submodule ℂ (Cn n) :=
        { carrier := {z : Cn n | ∀ i : Fin (k + 1), ℓ' i z = 0}
          add_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
          zero_mem' := fun i => by simp
          smul_mem' := fun c {x} hx i => by simp [hx i] }
      let V_next : SetGerm0 n := SetGerm.ofSet (X ∩ (L_next : Set (Cn n)))
      change V_next.dimWithBot ≤ ((d - (k + 1) : ℕ) : WithBot ℕ)
      have hX_Lnext : IsHomogAlgSet (X ∩ (L_next : Set (Cn n))) :=
        hX.inter (isHomogAlgSet_submodule L_next)
      have hV_next_ana : V_next.IsAnalyticGerm := hX_Lnext.isAlgSet.isAnalyticGerm 0
      have hLnext_eq : (L_next : Set (Cn n)) = (L_k : Set (Cn n)) ∩ {z : Cn n | ℓ_new z = 0} := by
        ext z
        change (∀ i : Fin (k + 1), ℓ' i z = 0) ↔ (∀ i : Fin k, ℓ i z = 0) ∧ ℓ_new z = 0
        rw [Fin.forall_fin_succ']
        simp [ℓ']
      have hzero_new : (SetGerm.ofSet {z : Cn n | ℓ_new z = 0} : SetGerm0 n) =
          (HoloGerm.ofLinear ℓ_new).zeroGerm := by
        rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff]
        have hev := HoloGerm.repFn_eventuallyEq_ofHoloOn (fun z => ℓ_new z)
          isOpen_univ (Set.mem_univ 0) ℓ_new.toContinuousLinearMap.differentiable.differentiableOn
        exact hev.mono fun z hz => propext <| by
          change ℓ_new z = 0 ↔ (HoloGerm.ofHoloOn (fun z => ℓ_new z)
            isOpen_univ (Set.mem_univ 0)
            ℓ_new.toContinuousLinearMap.differentiable.differentiableOn).repFn z = 0
          rw [hz]
      have hVnext_eq : V_next = V_k ⊓ (HoloGerm.ofLinear ℓ_new).zeroGerm := by
        dsimp only [V_next, V_k]
        rw [hLnext_eq, ← Set.inter_assoc, SetGerm.ofSet_inter, hzero_new]
      by_cases hbot : V_next = ⊥
      · rw [hbot, SetGerm.dimWithBot_bot]
        exact bot_le
      · obtain ⟨hfin', _, hdim_sup', _⟩ := analyticGerms_core_decomp_std V_next hV_next_ana
        rw [hdim_sup']
        refine Finset.sup_le fun K hK => ?_
        have hK_comp : K ∈ V_next.irredComponents := hfin'.mem_toFinset.mp hK
        have hK_le_Vk : K ≤ V_k := le_trans hK_comp.2.1 (by rw [hVnext_eq]; exact inf_le_left)
        rw [hsup] at hK_le_Vk
        obtain ⟨C, hC_mem, hKC⟩ := irred_le_of_le_finset_sup hK_comp.1 hfin.toFinset id
          (fun W hW => (hfin.mem_toFinset.mp hW).1.1) hK_le_Vk
        have hC_comp : C ∈ V_k.irredComponents := hfin.mem_toFinset.mp hC_mem
        by_cases hC0 : C.dimWithBot ≤ (0 : WithBot ℕ)
        · have hKC_dim := dimWithBot_mono_of_isAnalyticGerm hK_comp.1.1 hC_comp.1.1 hKC
          exact hKC_dim.trans (hC0.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
        · have hC_ne : C.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hC_comp.1).1
          have hC_coe : C.dimWithBot = (C.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hC_ne
          have hC_1 : (1 : WithBot ℕ) ≤ C.dimWithBot := by
            rw [hC_coe] at hC0 ⊢
            have h1 : 1 ≤ C.dim := by
              by_contra h0
              have : C.dim = 0 := by omega
              exact hC0 (by rw [this]; rfl)
            exact WithBot.coe_le_coe.mpr h1
          have hCS₁ : C ∈ S₁ := Finset.mem_filter.mpr ⟨hC_mem, hC_1⟩
          have hnot_mem := hnot_WC C hCS₁
          have hC_nle : ¬ (C ≤ (HoloGerm.ofLinear ℓ_new).zeroGerm) := hnot_mem
          have hK_le_zero : K ≤ (HoloGerm.ofLinear ℓ_new).zeroGerm :=
            le_trans hK_comp.2.1 (by rw [hVnext_eq]; exact inf_le_right)
          have hK_ne_C : K ≠ C := fun h => hC_nle (h ▸ hK_le_zero)
          have hKC_lt : K < C := lt_of_le_of_ne hKC hK_ne_C
          have hdrop := analyticGerms_core_dimDrop_std hC_comp.1 hK_comp.1.1 hKC_lt
          have hC_le_Vk : C.dimWithBot ≤ ((d - k : ℕ) : WithBot ℕ) := by
            have h1 : C.dimWithBot ≤ V_k.dimWithBot := by
              rw [hdim_sup]
              exact Finset.le_sup (f := SetGerm.dimWithBot) hC_mem
            exact h1.trans hdim_k
          have hK_lt_dk : K.dimWithBot < ((d - k : ℕ) : WithBot ℕ) := lt_of_lt_of_le hdrop hC_le_Vk
          have hK_ne : K.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hK_comp.1).1
          rw [dimWithBot_eq_coe_dim_of_ne_bot hK_ne] at hK_lt_dk ⊢
          have hK_nat := WithBot.coe_lt_coe.mp hK_lt_dk
          have hK_le_dk1 : K.dim ≤ d - k - 1 := Nat.le_sub_one_of_lt hK_nat
          rw [Nat.sub_sub] at hK_le_dk1
          exact WithBot.coe_le_coe.mpr hK_le_dk1
  obtain ⟨ℓ, hlin, hdim_d⟩ := hind d le_rfl
  let L_d : Submodule ℂ (Cn n) :=
    { carrier := {z : Cn n | ∀ i : Fin d, ℓ i z = 0}
      add_mem' := fun {x y} hx hy i => by simp [hx i, hy i]
      zero_mem' := fun i => by simp
      smul_mem' := fun c {x} hx i => by simp [hx i] }
  have hXL_eq : X ∩ (L_d : Set (Cn n)) = {(0 : Cn n)} := by
    apply Set.Subset.antisymm
    · intro w hw
      rw [Set.mem_singleton_iff]
      by_contra hw0
      let S_w : Submodule ℂ (Cn n) := Submodule.span ℂ {w}
      have hSw_sub : (S_w : Set (Cn n)) ⊆ X ∩ (L_d : Set (Cn n)) := by
        rintro z hz
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz
        obtain ⟨c, rfl⟩ := hz
        exact ⟨hX.smul_mem c hw.1, L_d.smul_mem c hw.2⟩
      have hSw_ana : (SetGerm.ofSet (S_w : Set (Cn n)) : SetGerm0 n).IsAnalyticGerm :=
        SetGerm.isAnalyticGerm_submodule S_w
      have hXL_ana : (SetGerm.ofSet (X ∩ (L_d : Set (Cn n))) : SetGerm0 n).IsAnalyticGerm :=
        (hX.inter (isHomogAlgSet_submodule L_d)).isAlgSet.isAnalyticGerm 0
      have hmono := dimWithBot_mono_of_isAnalyticGerm hSw_ana hXL_ana (SetGerm.ofSet_mono hSw_sub)
      rw [SetGerm.dimWithBot_submodule, finrank_span_singleton hw0] at hmono
      have hle0 : (1 : WithBot ℕ) ≤ 0 := by
        refine hmono.trans ?_
        rw [Nat.sub_self] at hdim_d
        exact hdim_d
      exact absurd hle0 (by decide)
    · rintro z rfl
      exact ⟨hX.zero_mem_of_nonempty hne, L_d.zero_mem⟩
  let V_ℓ : Submodule ℂ (Cn n →ₗ[ℂ] ℂ) := Submodule.span ℂ (Set.range ℓ)
  obtain ⟨C, hCompl⟩ := V_ℓ.exists_isCompl
  have hfin_Vℓ : Module.finrank ℂ V_ℓ = d := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hfin_sum := Submodule.finrank_add_eq_of_isCompl hCompl
  rw [hfin_Vℓ, Subspace.dual_finrank_eq] at hfin_sum
  have hn_cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [hn_cn] at hfin_sum
  have hfin_C : Module.finrank ℂ C = n - d := by omega
  let b_C := Module.finBasisOfFinrankEq ℂ C hfin_C
  let eSum : Fin d ⊕ Fin (n - d) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hdn))
  have heSum_inl : ∀ i : Fin d, eSum (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ := fun i =>
    Fin.ext (by simp [eSum])
  let b : Fin n → (Cn n →ₗ[ℂ] ℂ) := fun k =>
    match eSum.symm k with
    | Sum.inl i => ℓ i
    | Sum.inr j => (b_C j).1
  have hb_inl : ∀ i : Fin d, b ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ = ℓ i := fun i => by
    dsimp only [b]
    rw [← heSum_inl i, eSum.symm_apply_apply]
  have hb_span : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro η _
    have hη_mem : η ∈ V_ℓ ⊔ C := by rw [hCompl.sup_eq_top]; trivial
    obtain ⟨η₁, hη₁, η₂, hη₂, rfl⟩ := Submodule.mem_sup.mp hη_mem
    refine Submodule.add_mem _ ?_ ?_
    · have hsub : Set.range ℓ ⊆ Set.range b := by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hdn⟩, hb_inl i⟩
      exact Submodule.span_mono hsub hη₁
    · have hrep : (⟨η₂, hη₂⟩ : C) = ∑ j : Fin (n - d), b_C.repr ⟨η₂, hη₂⟩ j • b_C j :=
        (b_C.sum_repr ⟨η₂, hη₂⟩).symm
      have hη₂_eq : η₂ = ∑ j : Fin (n - d), b_C.repr ⟨η₂, hη₂⟩ j • (b_C j).1 := by
        have := congrArg Subtype.val hrep
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [hη₂_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨eSum (Sum.inr j), ?_⟩
      dsimp only [b]
      rw [eSum.symm_apply_apply]
  let A_lin : Cn n →ₗ[ℂ] Cn n :=
    { toFun := fun z => Cn.mk fun k => b k z
      map_add' := fun z₁ z₂ => by apply Cn.ext; intro k; simp
      map_smul' := fun c z => by apply Cn.ext; intro k; simp }
  have hA_inj : Function.Injective A_lin := by
    intro z₁ z₂ heq
    rw [← sub_eq_zero]
    by_contra hz0
    let z := z₁ - z₂
    have hAz : A_lin z = 0 := by
      change A_lin (z₁ - z₂) = 0
      rw [map_sub, heq, sub_self]
    let K_z : Submodule ℂ (Cn n →ₗ[ℂ] ℂ) :=
      { carrier := {η | η z = 0}
        add_mem' := fun {η₁ η₂} h₁ h₂ => by
          change (η₁ + η₂) z = 0
          rw [LinearMap.add_apply, h₁, h₂, add_zero]
        zero_mem' := by
          change (0 : Cn n →ₗ[ℂ] ℂ) z = 0
          simp
        smul_mem' := fun c {η} hη => by
          change (c • η) z = 0
          rw [LinearMap.smul_apply, hη, smul_zero] }
    have htop_Kz : K_z = ⊤ := by
      rw [eq_top_iff, ← hb_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact congrArg (fun v : Cn n => v k) hAz
    apply hz0
    apply Cn.ext
    intro k
    have hmem : (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap ∈ K_z := by rw [htop_Kz]; trivial
    exact hmem
  have hA_bij : Function.Bijective A_lin :=
    ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let A : Cn n ≃L[ℂ] Cn n := (LinearEquiv.ofBijective A_lin hA_bij).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, mem_coordKernelLq_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hzX, rfl⟩, hwL⟩
    have hzL : z ∈ (L_d : Set (Cn n)) := fun i => by
      have hi := hwL ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ i.isLt
      change b ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ z = 0 at hi
      rwa [hb_inl i] at hi
    have hz0 : z ∈ ({(0 : Cn n)} : Set (Cn n)) := by
      rw [← hXL_eq]
      exact ⟨hzX, hzL⟩
    rw [Set.mem_singleton_iff] at hz0
    rw [hz0, map_zero]
  · rintro rfl
    exact ⟨⟨0, hX.zero_mem_of_nonempty hne, map_zero A⟩, fun k _ => by simp⟩

private theorem repFn_ev_one_cd {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) :=
  Filter.Germ.coe_eq.mp (1 : HoloGerm n).coe_repFn

private theorem repFn_ev_zero_cd {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn

private theorem repFn_ev_add_cd {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = ↑a.repFn + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_ev_mul_cd {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = ↑a.repFn * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_ev_pow_cd {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_ev_one_cd
  | k + 1 => by
    filter_upwards [repFn_ev_mul_cd (a ^ k) a, repFn_ev_pow_cd a k] with z hm ih
    rw [pow_succ, pow_succ, hm, ih]

private theorem repFn_ev_sum_cd {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_ev_zero_cd
  | @insert i s hi ih =>
    filter_upwards [repFn_ev_add_cd (f i) (∑ j ∈ s, f j), ih] with z ha hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hs]

private theorem repFn_ev_polyToHoloGermAt_cd {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q))
    (P : Polynomial (HoloGerm q)) :
    (polyToHoloGermAt hq j P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (projRest q z j) := by
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
    (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_ev_sum_cd (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) *
      (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) *
        (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k := fun k _ => by
    have hm := repFn_ev_mul_cd ((embedHoloGermUp hq).toRingHom (P.coeff k))
      ((coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
    have he : ((embedHoloGermUp hq).toRingHom (P.coeff k)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) :=
      Filter.Germ.coe_eq.mp (embedHoloGermUp hq (P.coeff k)).coe_repFn
    have hp := repFn_ev_pow_cd (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) k
    have hc : (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => z ⟨q + j.val, by have := j.isLt; omega⟩ :=
      Filter.Germ.coe_eq.mp (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩).coe_repFn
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

private theorem polyEvalAt_ne_zero_of_monic_ev_cd {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : P.Monic) : ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P z' ≠ 0 := by
  have hlead : P.coeff P.natDegree = 1 := hP.leadingCoeff
  filter_upwards [repFn_ev_one_cd (n := q)] with z' h1 h0
  have hcoeff : (polyEvalAt P z').coeff P.natDegree = 1 := by
    rw [polyEvalAt, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_self, ↓reduceIte]
    rw [hlead, h1]
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff.symm

theorem dim_le_of_tangentCone_inter_coordKernelLq_eq_zero {n d : ℕ} (hdn : d ≤ n)
    {V : SetGerm0 n} (hV : V.IsIrreducibleAnalyticGerm)
    (hL : C87.W6.tangentCone V ∩ (coordKernelLq n d : Set (Cn n)) ⊆ {(0 : Cn n)}) :
    V.dimWithBot ≤ (d : WithBot ℕ) := by
  classical
  let p := vanishingIdeal V
  have hp : p.IsPrime := isPrime_vanishingIdeal hV
  have hV_eq : LengthFormula.idealZeroGerm p = V := idealZeroGerm_vanishingIdeal hV.1
  have h0_rep : (0 : Cn n) ∈ V.rep := by
    have hm := hV.1.memBase_of_ne_bot hV.2.1
    rw [← SetGerm.ofSet_rep V, SetGerm.memBase_ofSet] at hm
    exact hm
  have hcone_inter : (coordKernelLq n d : Set (Cn n)) ∩ C87.W6.tangentCone V ⊆ {(0 : Cn n)} := by
    rwa [Set.inter_comm]
  obtain ⟨_, ρ, _, hρ_pos, _, _, hIso⟩ :=
    (C87.W6.coneEstimate.{0} (n := n)).2.2.2.1 (SetGerm.ofSet_rep V) (coordKernelLq n d)
      (projFirst d).toLinearMap rfl hcone_inter
  have hiso_V : V ⊓ SetGerm.ofSet (coordKernelLq n d : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)} :=
    isolated_zero_inter_lq_of_nhd (SetGerm.ofSet_rep V) Metric.isOpen_ball
      (Metric.mem_ball_self hρ_pos) (hIso h0_rep)
  have hiso : LengthFormula.idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n d : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    rwa [hV_eq]
  let _ : Algebra (HoloGerm d) (HoloGerm n ⧸ p) :=
    ((Ideal.Quotient.mk p).comp (embedHoloGermUp hdn).toRingHom).toAlgebra
  have hfin : Module.Finite (HoloGerm d) (HoloGerm n ⧸ p) :=
    finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton hdn hp hiso
  have hint : ∀ j : Fin (n - d), ∃ P : Polynomial (HoloGerm d),
      P.Monic ∧ polyToHoloGermAt hdn j P ∈ p := by
    intro j
    have hi := Algebra.IsIntegral.isIntegral (R := HoloGerm d)
      (Ideal.Quotient.mk p (coordGerm n ⟨d + j.val, by have := j.isLt; omega⟩))
    obtain ⟨P, hP_mon, hP_aeval⟩ := hi
    refine ⟨P, hP_mon, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mk p)
      (Polynomial.eval₂ (embedHoloGermUp hdn).toRingHom
        (coordGerm n ⟨d + j.val, by have := j.isLt; omega⟩) P) = 0
    rw [Polynomial.hom_eval₂]
    exact hP_aeval
  choose P_coord hP_mon hP_mem using hint
  by_contra hnot
  have hV_ne : V.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hV).1
  have hV_coe : V.dimWithBot = (V.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hV_ne
  rw [hV_coe] at hnot
  have hlt : d < V.dim := WithBot.coe_lt_coe.mp (lt_of_not_ge hnot)
  have hqr : d ≤ V.dim := hlt.le
  let Y := V.rep
  have hY_eq : SetGerm.ofSet Y = V := SetGerm.ofSet_rep V
  have hY_dim : HasDimNearSet V.dim Y 0 := by
    rw [← SetGerm.hasDimNear_ofSet, hY_eq]
    exact hasDimNear_dim_of_ne_bot hV_ne
  have hev_P : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - d),
      z ∈ Y → (polyEvalAt (P_coord j) (projFirst d z)).eval (projRest d z j) = 0 :=
    Filter.eventually_all.mpr fun j => by
      have hle : V ≤ (polyToHoloGermAt hdn j (P_coord j)).zeroGerm := hP_mem j
      rw [← hY_eq, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
      filter_upwards [hle, repFn_ev_polyToHoloGermAt_cd hdn j (P_coord j)] with z hz hrep hzY
      exact hrep ▸ hz hzY
  have hq_nhds : {z' : Cn d | ∀ j : Fin (n - d), polyEvalAt (P_coord j) z' ≠ 0} ∈ 𝓝 (0 : Cn d) :=
    Filter.eventually_all.mpr fun j => polyEvalAt_ne_zero_of_monic_ev_cd (hP_mon j)
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.mem_nhds_iff.mp hq_nhds
  let U' : Set (Cn d) := Metric.ball (0 : Cn d) ρ'
  have hU'_open : IsOpen U' := Metric.isOpen_ball
  have h0_U' : (0 : Cn d) ∈ U' := Metric.mem_ball_self hρ'_pos
  have hU'_ne : ∀ z' ∈ U', ∀ j : Fin (n - d), polyEvalAt (P_coord j) z' ≠ 0 := hρ'_sub
  have hproj_nhds : projFirst d ⁻¹' U' ∈ 𝓝 (0 : Cn n) := by
    have ht : Filter.Tendsto (projFirst d : Cn n → Cn d) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn d)) := by
      simpa using (projFirst d).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    exact ht (hU'_open.mem_nhds h0_U')
  have hU0_nhds : {z : Cn n | projFirst d z ∈ U' ∧
      ∀ j : Fin (n - d), z ∈ Y →
        (polyEvalAt (P_coord j) (projFirst d z)).eval (projRest d z j) = 0} ∈ 𝓝 (0 : Cn n) :=
    Filter.inter_mem hproj_nhds hev_P
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hU0_nhds
  obtain ⟨p₀, hp₀, hp₀_man⟩ := hY_dim U₀ hU₀_open h0_U₀
  obtain ⟨_, W, O, φ, ψ, hWo, hp₀W, hOo, hφ, hψ, himg, hleft⟩ := hp₀_man
  let W₁ : Set (Cn n) := W ∩ U₀
  have hW₁o : IsOpen W₁ := hWo.inter hU₀_open
  let O₁ : Set (Cn V.dim) := {u ∈ O | φ u ∈ W₁}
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
  have hφ_YU₀ : ∀ u ∈ O₁, φ u ∈ Y ∩ U₀ := fun u hu =>
    ⟨(himg.subset ⟨u, hu.1, rfl⟩).1, hu.2.2⟩
  have hfin₁ : ∀ z' : Cn d, ({u ∈ O₁ | projFirst d (φ u) = z'}).Finite := by
    intro z'
    by_cases hz'U' : z' ∈ U'
    · let rootSet : ∀ j : Fin (n - d), Set ℂ := fun j =>
        {w : ℂ | (polyEvalAt (P_coord j) z').eval w = 0}
      have hfin_j : ∀ j : Fin (n - d), (rootSet j).Finite := fun j =>
        (hU'_ne z' hz'U' j) |> fun hne =>
          ((polyEvalAt (P_coord j) z').roots.finite_toSet).subset fun w hw => by
            simpa [rootSet, Polynomial.mem_roots hne] using hw
      let prodSet : Set (Fin (n - d) → ℂ) := Set.univ.pi rootSet
      have hfin_prod : prodSet.Finite := Set.Finite.pi hfin_j
      let F_fib : Cn V.dim → (Fin (n - d) → ℂ) := fun u j => projRest d (φ u) j
      have hF_inj : Set.InjOn F_fib {u ∈ O₁ | projFirst d (φ u) = z'} := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hrest : projRest d (φ u₁) = projRest d (φ u₂) := Cn.ext fun j => congrFun heq j
        have hfirst : projFirst d (φ u₁) = projFirst d (φ u₂) := hu₁.2.trans hu₂.2.symm
        have hφ_eq : φ u₁ = φ u₂ := by
          rw [← combineCoords_proj (q := d) (φ u₁), ← combineCoords_proj (q := d) (φ u₂),
            hfirst, hrest]
        rw [← hleft₁ u₁ hu₁.1, ← hleft₁ u₂ hu₂.1, hφ_eq]
      have hF_maps : Set.MapsTo F_fib {u ∈ O₁ | projFirst d (φ u) = z'} prodSet := by
        intro u hu j _
        have hφu := hφ_YU₀ u hu.1
        have hP := (hU₀_sub hφu.2).2 j hφu.1
        rwa [hu.2] at hP
      exact Set.Finite.of_finite_image (hfin_prod.subset hF_maps.image_subset) hF_inj
    · have hemp : {u ∈ O₁ | projFirst d (φ u) = z'} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hu heq
        exact hz'U' (heq ▸ (hU₀_sub (hφ_YU₀ u hu).2).1)
      rw [hemp]
      exact Set.finite_empty
  obtain ⟨hrd, _⟩ :=
    exists_open_image_or_infinite_fibre_of_holo hqr hO₁o hO₁ne hW₁o hφ₁ hψ₁ hmap₁ hleft₁ hfin₁
  omega

theorem idealZeroGerm_eq_singleton_zero_of_irred_dim_zero {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) (hdim : V.dimWithBot = (0 : WithBot ℕ)) :
    V = SetGerm.ofSet {(0 : Cn n)} := by
  let p := vanishingIdeal V
  have hp : p.IsPrime := isPrime_vanishingIdeal hV
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  have hDq0 : D.q = 0 := by
    have h1 : (D.q : WithBot ℕ) = V.dimWithBot := by
      rw [← idealZeroGerm_vanishingIdeal hV.1]
      exact (dimWithBot_idealZeroGerm_of_primeParam hp D).symm
    rw [hdim] at h1
    exact WithBot.coe_injective h1
  let p' := D.p'
  have hp' : p'.IsPrime := hp.comap _
  let _ : Algebra (HoloGerm D.q) (HoloGerm n ⧸ p') :=
    ((Ideal.Quotient.mk p').comp (embedHoloGermUp D.hq_le).toRingHom).toAlgebra
  have hfin : Module.Finite (HoloGerm D.q) (HoloGerm n ⧸ p') := D.finite_base
  have _ : IsDomain (HoloGerm D.q) := instIsDomainHoloGerm D.q
  have _ : IsDomain (HoloGerm n ⧸ p') := Ideal.Quotient.isDomain p'
  have hinj : Function.Injective (algebraMap (HoloGerm D.q) (HoloGerm n ⧸ p')) := D.inj_base
  have hsub_cn : Subsingleton (Cn D.q) := by
    refine ⟨fun x y => Cn.ext fun i => ?_⟩
    exact Fin.elim0 (Fin.cast hDq0 i)
  have hbij_eval0 : Function.Bijective (HoloGerm.eval0AlgHom D.q).toRingHom := by
    refine ⟨?_, HoloGerm.eval0AlgHom_surjective D.q⟩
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
      have hz : z = 0 := Subsingleton.elim z 0
      rw [hz, h0]
      rfl
    rw [hfn0]
    rfl
  let eC : HoloGerm D.q ≃+* ℂ :=
    RingEquiv.ofBijective (HoloGerm.eval0AlgHom D.q).toRingHom hbij_eval0
  have hfield_q : IsField (HoloGerm D.q) := eC.toMulEquiv.isField (Field.toIsField ℂ)
  have hfield_quot : IsField (HoloGerm n ⧸ p') :=
    (Algebra.IsIntegral.isField_iff_isField hinj).mp hfield_q
  have hp'_max : p'.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient p').mpr hfield_quot
  have hp'_eq_max : p' = maxIdeal n := by
    rw [← maximalIdeal_holoGerm_eq_maxIdeal n]
    exact IsLocalRing.eq_maximalIdeal hp'_max
  have hvan_zero : vanishingIdeal (SetGerm.ofSet {(0 : Cn n)}) = maxIdeal n := by
    ext f
    rw [mem_vanishingIdeal_iff, ← f.memBase_zeroGerm_iff]
    constructor
    · intro hf
      exact SetGerm.le_memBase hf (by simp)
    · intro hm
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      exact Filter.Eventually.of_forall fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact hm
  have hzero_max : LengthFormula.idealZeroGerm (maxIdeal n) = SetGerm.ofSet {(0 : Cn n)} := by
    rw [← hvan_zero]
    exact idealZeroGerm_vanishingIdeal (isAnalyticGerm_singleton_zero n)
  have hmap_eq : SetGerm.mapCLE D.A V = SetGerm.ofSet {(0 : Cn n)} := by
    rw [← idealZeroGerm_vanishingIdeal hV.1, ← idealZeroGerm_comap_comapCLE D.A p]
    change LengthFormula.idealZeroGerm p' = _
    rw [hp'_eq_max, hzero_max]
  have hV_eq : V = SetGerm.mapCLE D.A.symm (SetGerm.mapCLE D.A V) := by
    induction V using Quotient.inductionOn' with
    | h X =>
      change SetGerm.ofSet X = SetGerm.ofSet (D.A.symm '' (D.A '' X))
      congr 1
      ext z
      exact ⟨fun hz => ⟨D.A z, ⟨z, hz, rfl⟩, D.A.symm_apply_apply z⟩,
        by rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx⟩
  rw [hV_eq, hmap_eq]
  change SetGerm.ofSet (D.A.symm '' {(0 : Cn n)}) = SetGerm.ofSet {(0 : Cn n)}
  congr 1
  ext z
  simp

theorem tangentCone_dim_eq_of_isIrreducible {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) :
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot := by
  apply le_antisymm (dimWithBot_tangentCone_le_of_irred hV)
  let X := C87.W6.tangentCone V
  have hX : IsHomogAlgSet X := tangentCone_isHomogAlgSet hV.1
  have h0X : (0 : Cn n) ∈ X := zero_mem_tangentCone_of_memBase (hV.1.memBase_of_ne_bot hV.2.1)
  have hne : X.Nonempty := ⟨0, h0X⟩
  by_cases hbot : (SetGerm.ofSet X : SetGerm0 n).dimWithBot = ⊥
  · obtain ⟨A, hA⟩ := exists_cle_cone_inter_coordKernelLq_eq_zero hX hne (Nat.zero_le n)
      (by rw [hbot]; exact bot_le)
    let V' := SetGerm.mapCLE A V
    have hV' : V'.IsIrreducibleAnalyticGerm := (isIrreducibleAnalyticGerm_mapCLE_iff A V).mpr hV
    have hcone' : C87.W6.tangentCone V' = A '' X := tangentCone_mapCLE A V
    have hdim'_le := dim_le_of_tangentCone_inter_coordKernelLq_eq_zero (Nat.zero_le n) hV'
      (by rw [hcone', hA])
    rw [dimWithBot_mapCLE A V] at hdim'_le
    have hV_ne : V.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hV).1
    have hV_coe : V.dimWithBot = (V.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hV_ne
    have hV_zero : V.dimWithBot = (0 : WithBot ℕ) := by
      rw [hV_coe] at hdim'_le ⊢
      have h0 : V.dim = 0 := Nat.eq_zero_of_le_zero (WithBot.coe_le_coe.mp hdim'_le)
      rw [h0]; rfl
    have hV_sing := idealZeroGerm_eq_singleton_zero_of_irred_dim_zero hV hV_zero
    have hX_sing : X = {(0 : Cn n)} := by
      change C87.W6.tangentCone V = {(0 : Cn n)}
      rw [hV_sing, tangentCone_singleton_zero]
    rw [hX_sing, dimWithBot_singleton_zero] at hbot
    exact absurd hbot (by simp)
  · let d := (SetGerm.ofSet X : SetGerm0 n).dim
    have hdim_X : (SetGerm.ofSet X : SetGerm0 n).dimWithBot = (d : WithBot ℕ) :=
      dimWithBot_eq_coe_dim_of_ne_bot hbot
    have hdn : d ≤ n := (hasDimNear_dim_of_ne_bot hbot).le_ambient
    obtain ⟨A, hA⟩ := exists_cle_cone_inter_coordKernelLq_eq_zero hX hne hdn
      (by rw [hdim_X])
    let V' := SetGerm.mapCLE A V
    have hV' : V'.IsIrreducibleAnalyticGerm := (isIrreducibleAnalyticGerm_mapCLE_iff A V).mpr hV
    have hcone' : C87.W6.tangentCone V' = A '' X := tangentCone_mapCLE A V
    have hdim'_le := dim_le_of_tangentCone_inter_coordKernelLq_eq_zero hdn hV'
      (by rw [hcone', hA])
    rw [dimWithBot_mapCLE A V] at hdim'_le
    rw [hdim_X]
    exact hdim'_le

/-! ### 4. General analytic germs and `dim ≤ 0` bound -/

theorem dimWithBot_finset_sup_of_isAnalyticGerm {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SetGerm0 n) (hF : ∀ i ∈ S, (F i).IsAnalyticGerm) :
    (S.sup F).dimWithBot = S.sup (fun i => (F i).dimWithBot) := by
  have hSupAna : (S.sup F).IsAnalyticGerm := isAnalyticGerm_finset_sup S F hF
  apply le_antisymm
  · obtain ⟨hfin, _, hdim_sup, _⟩ := analyticGerms_core_decomp_std (S.sup F) hSupAna
    rw [hdim_sup]
    refine Finset.sup_le fun W hW => ?_
    have hW_comp : W ∈ (S.sup F).irredComponents := hfin.mem_toFinset.mp hW
    obtain ⟨i, hi, hWi⟩ := irred_le_of_le_finset_sup hW_comp.1 S F hF hW_comp.2.1
    exact (dimWithBot_mono_of_isAnalyticGerm hW_comp.1.1 (hF i hi) hWi).trans
      (Finset.le_sup (f := fun j => (F j).dimWithBot) hi)
  · refine Finset.sup_le fun i hi => ?_
    exact dimWithBot_mono_of_isAnalyticGerm (hF i hi) hSupAna (Finset.le_sup (f := F) hi)

private theorem tangentCone_finset_sup {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SetGerm0 n) :
    (SetGerm.ofSet (C87.W6.tangentCone (S.sup F)) : SetGerm0 n) =
      S.sup (fun i => SetGerm.ofSet (C87.W6.tangentCone (F i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tangentCone_bot]
  | @insert a s has ih =>
    rw [Finset.sup_insert, Finset.sup_insert, tangentCone_sup, SetGerm.ofSet_union, ih]

/-- Target of `pf-p10-cone-dimEq`: `dim C₀ V = dim V`. -/
theorem tangentCone_dim_eq {n : ℕ} {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot := by
  obtain ⟨hfin, hsup, hdim, _⟩ := analyticGerms_core_decomp_std V hV
  have hcone_sup : (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n) =
      hfin.toFinset.sup (fun C => SetGerm.ofSet (C87.W6.tangentCone C)) := by
    conv_lhs => rw [hsup]
    exact tangentCone_finset_sup hfin.toFinset id
  rw [hcone_sup, dimWithBot_finset_sup_of_isAnalyticGerm]
  · rw [hdim]
    refine Finset.sup_congr rfl fun C hC => ?_
    exact tangentCone_dim_eq_of_isIrreducible (hfin.mem_toFinset.mp hC).1
  · intro C hC
    have hC_ana : C.IsAnalyticGerm := (hfin.mem_toFinset.mp hC).1.1
    exact (tangentCone_isHomogAlgSet hC_ana).isAlgSet.isAnalyticGerm 0

theorem tangentCone_subset_singleton_zero_of_dim_le_zero {n : ℕ} {V : SetGerm0 n}
    (hV : V.IsAnalyticGerm) (hdim : V.dimWithBot ≤ 0) :
    C87.W6.tangentCone V ⊆ {(0 : Cn n)} := by
  intro w hw
  rw [Set.mem_singleton_iff]
  by_contra hw0
  let S_w : Submodule ℂ (Cn n) := Submodule.span ℂ {w}
  have hSw_sub : (S_w : Set (Cn n)) ⊆ C87.W6.tangentCone V := by
    rintro z hz
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    exact smul_mem_tangentCone c hw
  have hSw_ana : (SetGerm.ofSet (S_w : Set (Cn n)) : SetGerm0 n).IsAnalyticGerm :=
    SetGerm.isAnalyticGerm_submodule S_w
  have hcone_ana : (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).IsAnalyticGerm :=
    (tangentCone_isHomogAlgSet hV).isAlgSet.isAnalyticGerm 0
  have hmono := dimWithBot_mono_of_isAnalyticGerm hSw_ana hcone_ana (SetGerm.ofSet_mono hSw_sub)
  rw [SetGerm.dimWithBot_submodule, finrank_span_singleton hw0, tangentCone_dim_eq hV] at hmono
  have h10 : (1 : WithBot ℕ) ≤ 0 := hmono.trans hdim
  exact absurd h10 (by decide)

end Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq

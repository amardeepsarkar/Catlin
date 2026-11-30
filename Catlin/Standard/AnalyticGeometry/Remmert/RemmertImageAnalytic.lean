import Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit
import Catlin.Standard.AnalyticGeometry.Cover.PrimeCover

/-!
# Catlin.Standard.AnalyticGeometry.Remmert.RemmertImageAnalytic

Local analyticity of the projected image `projFirst q '' X` for proper finite analytic projections
(Chirka §3.7; Grauert–Remmert Ch. 2).

Supporting infrastructure for `pf-p10-remmert-analytic` and `RemmertDimPurity`.

## Main declarations

* `blockCLE`: block continuous linear equivalence lifting `Cn q ≃L[ℂ] Cn q` to `Cn n ≃L[ℂ] Cn n`.
* `projFirst_blockCLE`, `projRest_blockCLE`, `blockCLE_symm`, `comap_blockCLE_embedHoloGermUp`:
  coordinate and germ-comap compatibility of `blockCLE`.
* `dense_nonvanishing_pullback_on_irred_rep`, `symmetric_charpoly_lifts_roots_of_cover`:
  density of nonvanishing base-discriminant loci on irreducible representatives and lifting of
  distinguished minimal-polynomial roots via Riemann extension of symmetric fibre polynomials.
* `prime_projFirst_image_eq_zeroLocus`, `local_remmert_image_analytic`: local zero-locus
  realization of `projFirst q '' Y` for prime and general `0`-centered pieces.
* `remmert_image_isAnalyticSet` (target of `pf-p10-remmert-analytic`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.FiniteMapImage
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Cover.PrimeCover
open Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit

namespace Catlin.Standard.AnalyticGeometry.Remmert.RemmertImageAnalytic

/-! ### Private germ and polynomial evaluation helpers -/

private theorem repFn_eventually_zero {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn

private theorem repFn_eventually_one {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) :=
  Filter.Germ.coe_eq.mp (1 : HoloGerm n).coe_repFn

private theorem repFn_eventually_const {n : ℕ} (c : ℂ) :
    (algebraMap ℂ (HoloGerm n) c).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => c :=
  Filter.Germ.coe_eq.mp (algebraMap ℂ (HoloGerm n) c).coe_repFn

private theorem repFn_eventually_add {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ + g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z + g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ + g₂).coe_repFn]
  change g₁.1 + g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_eventually_mul {n : ℕ} (g₁ g₂ : HoloGerm n) :
    (g₁ * g₂).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g₁.repFn z * g₂.repFn z := by
  rw [← Filter.Germ.coe_eq, (g₁ * g₂).coe_repFn]
  change g₁.1 * g₂.1 = (↑g₁.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑g₂.repFn
  rw [g₁.coe_repFn, g₂.coe_repFn]

private theorem repFn_eventually_sub {n : ℕ} (a b : HoloGerm n) :
    (a - b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z - b.repFn z := by
  have heq : a - b = a + algebraMap ℂ (HoloGerm n) (-1) * b := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hadd := repFn_eventually_add a (algebraMap ℂ (HoloGerm n) (-1) * b)
  have hmul := repFn_eventually_mul (algebraMap ℂ (HoloGerm n) (-1)) b
  have hc := repFn_eventually_const (n := n) (-1)
  filter_upwards [hadd, hmul, hc] with z hza hzm hzc
  rw [heq, hza, hzm, hzc]
  ring

private theorem repFn_eventually_pow {n : ℕ} (a : HoloGerm n) :
    ∀ k : ℕ, (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k
  | 0 => by simpa using repFn_eventually_one
  | k + 1 => by
    have hmul := repFn_eventually_mul (a ^ k) a
    have ih := repFn_eventually_pow a k
    filter_upwards [hmul, ih] with z hz hzk
    rw [pow_succ, pow_succ, hz, hzk]

private theorem repFn_eventually_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_eventually_zero
  | @insert i s hi ih =>
    have hadd := repFn_eventually_add (f i) (∑ j ∈ s, f j)
    filter_upwards [hadd, ih] with z hza hzs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hza, hzs]

private theorem repFn_eventually_smul_complex {n : ℕ} (c : ℂ) (a : HoloGerm n) :
    (c • a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => c * a.repFn z := by
  rw [Algebra.smul_def]
  have hmul := repFn_eventually_mul (algebraMap ℂ (HoloGerm n) c) a
  have hc := repFn_eventually_const (n := n) c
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
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom ξ P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_eventually_sum (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) * ξ ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (ξ.repFn z) ^ k := fun k _ => by
    have hmul := repFn_eventually_mul (embedHoloGermUp hq (P.coeff k)) (ξ ^ k)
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
      evalPolyHoloGerm hq (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P := rfl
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
      repFn_eventually_mul (A.coeff p.1) (B.coeff p.2)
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

private theorem polydisc_mono {m : ℕ} {r₁ r₂ : Fin m → ℝ} (hle : ∀ i, r₁ i ≤ r₂ i) :
    polydisc r₁ ⊆ polydisc r₂ := fun _ hz i => lt_of_lt_of_le (hz i) (hle i)

private theorem embedHoloGermUp_self (q : ℕ) (g : HoloGerm q) :
    embedHoloGermUp (le_refl q) g = g := by
  ext1
  rw [← g.coe_repFn]
  change (↑(fun z : Cn q => g.repFn (projFirst q z)) : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑g.repFn
  simp_rw [projFirst_self]

/-! ### 1. Block coordinate linear equivalences and polydisc helpers -/

/-- Block continuous linear equivalence lifting `A : Cn q ≃L[ℂ] Cn q` to `Cn n ≃L[ℂ] Cn n`
fixing the fibre coordinates `ℂ^{n-q}`. -/
noncomputable def blockCLE {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q) :
    Cn n ≃L[ℂ] Cn n where
  toFun z := combineCoords (A (projFirst q z)) (projRest q z)
  invFun z := combineCoords (A.symm (projFirst q z)) (projRest q z)
  map_add' x y := by
    simp only [map_add, combineCoords_eq_left_add_right]
    abel
  map_smul' c x := by
    simp only [map_smul, combineCoords_eq_left_add_right, smul_add]
    rfl
  left_inv z := by
    simp [projFirst_combineCoords hqn, projRest_combineCoords, combineCoords_proj]
  right_inv z := by
    simp [projFirst_combineCoords hqn, projRest_combineCoords, combineCoords_proj]
  continuous_toFun :=
    continuous_combineCoords.comp
      ((A.continuous.comp (projFirst q).continuous).prodMk (projRest q).continuous)
  continuous_invFun :=
    continuous_combineCoords.comp
      ((A.symm.continuous.comp (projFirst q).continuous).prodMk (projRest q).continuous)

/-- First `q` coordinates of `blockCLE hqn A z` equal `A (projFirst q z)`. -/
theorem projFirst_blockCLE {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q) (z : Cn n) :
    projFirst q (blockCLE hqn A z) = A (projFirst q z) := by
  simp [blockCLE, projFirst_combineCoords hqn]

/-- Remaining `n - q` coordinates of `blockCLE hqn A z` equal `projRest q z`. -/
theorem projRest_blockCLE {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q) (z : Cn n) :
    projRest q (blockCLE hqn A z) = projRest q z := by
  simp [blockCLE, projRest_combineCoords]

/-- Inverse of `blockCLE hqn A` is `blockCLE hqn A.symm`. -/
theorem blockCLE_symm {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q) :
    (blockCLE hqn A).symm = blockCLE hqn A.symm := by
  ext z
  rfl

/-- Contraction of a `blockCLE`-pulled ideal along `embedHoloGermUp hqn` commutes with `A`. -/
theorem comap_blockCLE_embedHoloGermUp {n q : ℕ} (hqn : q ≤ n) (A : Cn q ≃L[ℂ] Cn q)
    (p : Ideal (HoloGerm n)) :
    (p.comap (comapCLEHoloGerm (blockCLE hqn A)).toRingHom).comap (embedHoloGermUp hqn).toRingHom =
      (p.comap (embedHoloGermUp hqn).toRingHom).comap (comapCLEHoloGerm A).toRingHom := by
  ext g
  suffices h : comapCLEHoloGerm (blockCLE hqn A) (embedHoloGermUp hqn g) =
      embedHoloGermUp hqn (comapCLEHoloGerm A g) by
    change comapCLEHoloGerm (blockCLE hqn A) (embedHoloGermUp hqn g) ∈ p ↔
      embedHoloGermUp hqn (comapCLEHoloGerm A g) ∈ p
    rw [h]
  ext1
  have hev_emb : (embedHoloGermUp hqn g).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => g.repFn (projFirst q z) :=
    repFn_eventually_embedUp hqn g
  have hev_A : (comapCLEHoloGerm A g).repFn =ᶠ[𝓝 (0 : Cn q)] fun w => g.repFn (A w) :=
    Filter.Germ.coe_eq.mp (comapCLEHoloGerm A g).coe_repFn
  have ht_block : Filter.Tendsto (blockCLE hqn A) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn n)) := by
    simpa using (blockCLE hqn A).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  have ht_pf : Filter.Tendsto (projFirst q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
    simpa using (projFirst q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  change (↑(fun z : Cn n => (embedHoloGermUp hqn g).repFn (blockCLE hqn A z)) :
      Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
    ↑(fun z : Cn n => (comapCLEHoloGerm A g).repFn (projFirst q z))
  rw [Filter.Germ.coe_eq]
  filter_upwards [ht_block.eventually hev_emb, ht_pf.eventually hev_A] with z hz1 hz2
  rw [hz1, hz2, projFirst_blockCLE hqn A z]

/-- Nested coordinate projection `projFirst d (projFirst q z) = projFirst d z` for `d ≤ q`. -/
theorem projFirst_projFirst_of_le {n d q : ℕ} (hdq : d ≤ q) (z : Cn n) :
    projFirst d (projFirst q z) = projFirst d z := by
  apply Cn.ext
  intro i
  change (if h1 : i.val < q then (if h2 : i.val < n then z ⟨i.val, h2⟩ else 0) else 0) =
    if h2 : i.val < n then z ⟨i.val, h2⟩ else 0
  simp [lt_of_lt_of_le i.isLt hdq]

/-- Cylinder of two polydiscs `polydisc r'` and `polydisc r''` equals a single polydisc in `ℂ^q`. -/
theorem cylinderSet_polydisc_eq_polydisc {d q : ℕ} (hdq : d ≤ q)
    (r' : Fin d → ℝ) (r'' : Fin (q - d) → ℝ) :
    cylinderSet (polydisc r') (polydisc r'') =
      polydisc (fun k : Fin q =>
        if hk : k.val < d then r' ⟨k.val, hk⟩ else r'' ⟨k.val - d, by omega⟩) := by
  ext w
  simp only [cylinderSet, Set.mem_ofPred_eq, polydisc]
  constructor
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k.val < d
    · simp only [hk, ↓reduceDIte]
      have h1k := h1 ⟨k.val, hk⟩
      have heq : projFirst d w ⟨k.val, hk⟩ = w k := by
        simp [projFirst, k.isLt]
      rwa [heq] at h1k
    · simp only [hk, ↓reduceDIte]
      have h2k := h2 ⟨k.val - d, by omega⟩
      have heq : projRest d w ⟨k.val - d, by omega⟩ = w k := by
        change w ⟨d + (k.val - d), by omega⟩ = w k
        have hidx : (⟨d + (k.val - d), by omega⟩ : Fin q) = k := Fin.ext (by dsimp only; omega)
        rw [hidx]
      rwa [heq] at h2k
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := h ⟨i.val, lt_of_lt_of_le i.isLt hdq⟩
      have hlt : i.val < d := i.isLt
      simp only [hlt, ↓reduceDIte] at hi
      have heq : projFirst d w i = w ⟨i.val, lt_of_lt_of_le i.isLt hdq⟩ := by
        simp [projFirst, lt_of_lt_of_le i.isLt hdq]
      rwa [heq]
    · have hj := h ⟨d + j.val, by omega⟩
      have hnlt : ¬ (d + j.val < d) := by omega
      simp only [hnlt, ↓reduceDIte] at hj
      have heq : projRest d w j = w ⟨d + j.val, by omega⟩ := rfl
      rw [heq]
      have hk_eq : (⟨d + j.val - d, by omega⟩ : Fin (q - d)) = j := Fin.ext (by dsimp only; omega)
      rwa [hk_eq] at hj

/-- Every open neighbourhood `W` of `0 ∈ ℂ^m` contains a positive polydisc `polydisc r`. -/
theorem exists_polydisc_subset_open_zero {m : ℕ} {W : Set (Cn m)}
    (hW : IsOpen W) (h0 : (0 : Cn m) ∈ W) :
    ∃ r : Fin m → ℝ, (∀ i : Fin m, 0 < r i) ∧ polydisc r ⊆ W := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  refine ⟨fun _ => R / (m + 1 : ℝ), fun _ => by positivity, ?_⟩
  exact (polydisc_subset_ball_uniform hR).trans hball

/-! ### 2. Density on prime representatives and symmetric characteristic polynomials -/

/-- On a representative `repC` of a prime ideal `p` with fixed-projection `PrimeParamData`,
the pullback of a nonzero base germ `g ≠ 0` is nonvanishing on a dense subset near `0`. -/
theorem dense_nonvanishing_pullback_on_irred_rep {m : ℕ}
    {p : Ideal (HoloGerm m)} (hp : p.IsPrime) (D : PrimeParamData p)
    (hd_pos : 1 ≤ D.q) (hdm : D.q < m)
    (hDA : D.A = ContinuousLinearEquiv.refl ℂ (Cn m))
    {repC : Set (Cn m)} (hrep : SetGerm.ofSet repC = idealZeroGerm p)
    {g : HoloGerm D.q} (hg_ne : g ≠ 0) :
    ∃ U₀ : Set (Cn m), IsOpen U₀ ∧ (0 : Cn m) ∈ U₀ ∧
      ∀ U : Set (Cn m), IsOpen U → (0 : Cn m) ∈ U → U ⊆ U₀ →
        repC ∩ U ⊆ closure
          {z ∈ repC ∩ U | projFirst D.q z ∈ g.repDom ∧ g.repFn (projFirst D.q z) ≠ 0} := by
  classical
  have _ := hd_pos
  have _ := hdm
  have hp'_eq : D.p' = p := by
    rw [PrimeParamData.p', hDA, comap_comapCLEHoloGerm_refl]
  have hvan_p : p = vanishingIdeal (SetGerm.ofSet repC) := by
    rw [hrep, vanishingIdeal_idealZeroGerm_of_isPrime hp]
  have hev_P_coord : ∀ᶠ z in 𝓝 (0 : Cn m), ∀ j : Fin (m - D.q),
      z ∈ repC →
        (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval (projRest D.q z j) = 0 := by
    rw [Filter.eventually_all]
    intro j
    have hmem : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ vanishingIdeal (SetGerm.ofSet repC) := by
      have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ p :=
        (congrArg (polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ ·) hp'_eq).mp (D.hP_coord_mem j)
      exact (congrArg (polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ ·) hvan_p).mp hm
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_polyToHoloGermAt D.hq_le j (D.P_coord j)
    filter_upwards [hmem, hev] with z hzmem hzev hzrep
    change (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
        (z ⟨D.q + j.val, by have := j.isLt; omega⟩) = 0
    rw [← hzev]
    exact hzmem hzrep
  have hev_q : ∀ᶠ w' in 𝓝 (0 : Cn D.q),
      w' ∈ g.repDom ∧ (0 : HoloGerm D.q).repFn w' = 0 ∧
      ∀ j : Fin (m - D.q),
        ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn w' = 1 := by
    have hlead : ∀ j : Fin (m - D.q), ∀ᶠ w' in 𝓝 (0 : Cn D.q),
        ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn w' = 1 := fun j => by
      rw [(D.hP_coord_dist j).monic.coeff_natDegree]
      exact repFn_eventually_one
    filter_upwards [g.isOpen_repDom.mem_nhds g.zero_mem_repDom, repFn_eventually_zero,
      Filter.eventually_all.mpr hlead] with w' hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨W_q, hW_q_sub, hW_qo, h0W_q⟩ := mem_nhds_iff.mp hev_q
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := exists_polydisc_subset_open_zero hW_qo h0W_q
  have hg_poly_ne : ∃ w' ∈ polydisc ρ', g.repFn w' ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hg_ne
    ext1
    rw [← g.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
    filter_upwards [(isOpen_polydisc ρ').mem_nhds (zero_mem_polydisc hρ'_pos),
      repFn_eventually_zero] with w' hw' hw0
    rw [hzero w' hw', hw0]
  obtain ⟨U_sm, hU_smo, h0U_sm, hSmooth⟩ :=
    (prime_germ_smooth_locus_dim hp D).2.2 repC hrep
  obtain ⟨W_pc, hW_pc_sub, hW_pco, h0W_pc⟩ := mem_nhds_iff.mp hev_P_coord
  let U₀ : Set (Cn m) := U_sm ∩ (projFirst D.q ⁻¹' polydisc ρ') ∩ W_pc
  have hU₀o : IsOpen U₀ :=
    (hU_smo.inter ((isOpen_polydisc ρ').preimage (projFirst D.q).continuous)).inter hW_pco
  have h0U₀ : (0 : Cn m) ∈ U₀ :=
    ⟨⟨h0U_sm, by simpa [map_zero] using zero_mem_polydisc hρ'_pos⟩, h0W_pc⟩
  refine ⟨U₀, hU₀o, h0U₀, fun U hUo h0U hUU₀ z₀ hz₀ => ?_⟩
  rw [mem_closure_iff]
  intro V hVo hz₀V
  have hcl_sm := hSmooth U hUo h0U (hUU₀.trans Set.inter_subset_left |>.trans Set.inter_subset_left) hz₀
  obtain ⟨z₁, hz₁VU, ⟨hz₁rep, hz₁U⟩, hman⟩ :=
    mem_closure_iff.mp hcl_sm (V ∩ U) (hVo.inter hUo) ⟨hz₀V, hz₀.2⟩
  obtain ⟨_, W, O, φ, ψ, hWo, hz₁W, hOo, hφ, hψ, himg, hleft⟩ := hman
  let W' : Set (Cn m) := W ∩ (V ∩ U)
  let O' : Set (Cn D.q) := {u ∈ O | φ u ∈ V ∩ U}
  have hW'o : IsOpen W' := hWo.inter (hVo.inter hUo)
  have hO'o : IsOpen O' := hφ.continuousOn.isOpen_inter_preimage hOo (hVo.inter hUo)
  have hO'ne : O'.Nonempty := by
    have hz₁_im : z₁ ∈ φ '' O := by rw [himg]; exact ⟨hz₁rep, hz₁W⟩
    obtain ⟨u₁, hu₁O, hu₁_eq⟩ := hz₁_im
    exact ⟨u₁, hu₁O, hu₁_eq ▸ hz₁VU⟩
  have hmap' : Set.MapsTo φ O' W' := fun u ⟨huO, huVU⟩ => by
    have huW : φ u ∈ repC ∩ W := by rw [← himg]; exact ⟨u, huO, rfl⟩
    exact ⟨huW.2, huVU⟩
  have hleft' : ∀ u ∈ O', ψ (φ u) = u := fun u hu => hleft u hu.1
  have hfin_fib : ∀ z' : Cn D.q, ({u ∈ O' | projFirst D.q (φ u) = z'}).Finite := by
    intro z'
    let F : Set (Cn D.q) := {u ∈ O' | projFirst D.q (φ u) = z'}
    change F.Finite
    by_cases hFne : F.Nonempty
    · obtain ⟨u₀, hu₀O', hu₀pf⟩ := hFne
      have hz'_poly : z' ∈ polydisc ρ' := by
        rw [← hu₀pf]
        exact (hUU₀ hu₀O'.2.2).1.2
      have hq_z' := hW_q_sub (hρ'_sub hz'_poly)
      let rootsSet : Fin (m - D.q) → Finset ℂ := fun j => (polyEvalAt (D.P_coord j) z').roots.toFinset
      let target : Set (Cn m) :=
        Set.range fun v : (j : Fin (m - D.q)) → ↥(rootsSet j) =>
          combineCoords z' (Cn.mk fun j => (v j).1)
      have hTarget_fin : target.Finite := Set.finite_range _
      have hImg_sub : φ '' F ⊆ target := by
        rintro _ ⟨u, ⟨huO', hupf⟩, rfl⟩
        have huU₀ := hUU₀ huO'.2.2
        have hu_rep : φ u ∈ repC := (by rw [← himg]; exact ⟨u, huO'.1, rfl⟩ : φ u ∈ repC ∩ W).1
        have hroot_j : ∀ j : Fin (m - D.q),
            projRest D.q (φ u) j ∈ rootsSet j := by
          intro j
          have hP_ne : polyEvalAt (D.P_coord j) z' ≠ 0 := by
            intro h0
            have hc := congrArg (fun P => Polynomial.coeff P (D.P_coord j).natDegree) h0
            rw [polyEvalAt_coeff_of_zero hq_z'.2.1, hq_z'.2.2 j, Polynomial.coeff_zero] at hc
            exact one_ne_zero hc
          change projRest D.q (φ u) j ∈ (polyEvalAt (D.P_coord j) z').roots.toFinset
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          have hev := hW_pc_sub huU₀.2 j hu_rep
          rwa [hupf] at hev
        refine ⟨fun j => ⟨projRest D.q (φ u) j, hroot_j j⟩, ?_⟩
        dsimp only
        have hmk_eq : (Cn.mk fun j : Fin (m - D.q) => projRest D.q (φ u) j) = projRest D.q (φ u) := by
          apply Cn.ext; intro j; rfl
        rw [hmk_eq, ← hupf, combineCoords_proj]
      refine Set.Finite.of_finite_image (hTarget_fin.subset hImg_sub) ?_
      intro u₁ hu₁ u₂ hu₂ heq
      rw [← hleft' u₁ hu₁.1, ← hleft' u₂ hu₂.1, heq]
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      rw [hFne]
      exact Set.finite_empty
  obtain ⟨_, u_ex, _, B_d, hB_sub, hB_open, hu_ex_B⟩ :=
    exists_open_image_or_infinite_fibre_of_holo (le_refl D.q) hO'o hO'ne hW'o
      (hφ.mono fun _ hu => hu.1) (hψ.mono Set.inter_subset_left) hmap' hleft' hfin_fib
  have hB_poly : B_d ⊆ polydisc ρ' := by
    rintro w' hw'
    obtain ⟨u, huO', rfl⟩ := hB_sub hw'
    exact (hUU₀ huO'.2.2).1.2
  have hg_diff : DifferentiableOn ℂ g.repFn (polydisc ρ') :=
    g.differentiableOn_repFn.mono fun w' hw' => (hW_q_sub (hρ'_sub hw')).1
  obtain ⟨w_d, hw_dB, hgw_ne⟩ :=
    Catlin.Standard.Holomorphic.differentiableOn_exists_ne_zero_of_open_subset (isOpen_polydisc ρ')
      (convex_polydisc ρ').isPreconnected hg_diff hg_poly_ne hB_open ⟨_, hu_ex_B⟩ hB_poly
  obtain ⟨u, huO', hu_pf⟩ := hB_sub hw_dB
  dsimp only at hu_pf
  have hu_rep : φ u ∈ repC := (by rw [← himg]; exact ⟨u, huO'.1, rfl⟩ : φ u ∈ repC ∩ W).1
  refine ⟨φ u, huO'.2.1, ⟨⟨hu_rep, huO'.2.2⟩, ?_, ?_⟩⟩
  · rw [hu_pf]
    exact (hW_q_sub (hρ'_sub (hB_poly hw_dB))).1
  · rwa [hu_pf]

private theorem diffOn_prod_X_sub_C_coeff {d : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → Cn d → ℂ) {N : Set (Cn d)} (ha : ∀ i ∈ s, DifferentiableOn ℂ (a i) N) :
    ∀ k : ℕ, DifferentiableOn ℂ (fun u => (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i u))).coeff k) N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> exact differentiableOn_const _
  | @insert i s hi ih =>
    intro k
    have hi_diff := ha i (Finset.mem_insert_self i s)
    have ih_k := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hcoeff : (fun u => (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j u))).coeff k) =
        match k with
        | 0 => fun u => -(a i u * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j u))).coeff 0)
        | k' + 1 => fun u => (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j u))).coeff k' -
            a i u * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j u))).coeff (k' + 1) := by
      ext u
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    cases k with
    | zero => exact (hi_diff.mul (ih_k 0)).neg
    | succ k' => exact (ih_k k').sub (hi_diff.mul (ih_k (k' + 1)))

private theorem norm_prod_X_sub_C_coeff_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (k : ℕ) :
    ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k‖ ≤ (1 + M) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hi_le : ‖f i‖ ≤ M := hf i (Finset.mem_insert_self i s)
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hpow_nn : 0 ≤ (1 + M) ^ s.card := pow_nonneg (by linarith) _
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc ‖f i‖ * ‖(∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff 0‖
          ≤ M * (1 + M) ^ s.card := mul_le_mul hi_le (ih' 0) (norm_nonneg _) hM
        _ ≤ (1 + M) * (1 + M) ^ s.card := mul_le_mul_of_nonneg_right (by linarith) hpow_nn
        _ = (1 + M) ^ (s.card + 1) := (pow_succ' _ _).symm
    | succ k' =>
      rw [Polynomial.coeff_X_mul]
      calc ‖(∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff k' -
              f i * (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (k' + 1)‖
          ≤ ‖(∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff k'‖ +
              ‖f i‖ * ‖(∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (k' + 1)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (1 + M) ^ s.card + M * (1 + M) ^ s.card :=
            add_le_add (ih' k') (mul_le_mul hi_le (ih' (k' + 1)) (norm_nonneg _) hM)
        _ = (1 + M) ^ (s.card + 1) := by ring

private theorem monic_and_natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).Monic ∧
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hmon := (Polynomial.monic_X_sub_C (f i)).mul ih.1
    have hdeg := (Polynomial.monic_X_sub_C (f i)).natDegree_mul' ih.1.ne_zero
    rw [Polynomial.natDegree_X_sub_C, ih.2, add_comm] at hdeg
    exact ⟨hmon, hdeg⟩

/-- Forming the monic symmetric characteristic polynomial of `D_q.ξ ∘ projFirst q` over the
`μ_n`-sheeted analytic cover `repC_n` and extending coefficients across `{disc_n = 0}` yields
`D_q.P_prim ∣ F_germ`, lifting every regular root of `D_q.P_prim` to `repC_n`. -/
theorem symmetric_charpoly_lifts_roots_of_cover {n q : ℕ} (hqn : q ≤ n)
    {p' : Ideal (HoloGerm n)} (hp' : p'.IsPrime)
    (q_p' : Ideal (HoloGerm q)) (hq_p'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom)
    (hq_p'_prime : q_p'.IsPrime)
    (D_q : PrimeParamData q_p') (hd_pos : 1 ≤ D_q.q) (hdq_lt : D_q.q < q)
    (hDq_A : D_q.A = ContinuousLinearEquiv.refl ℂ (Cn q))
    (D_n : PrimeParamData p') (hDn_q : D_n.q = D_q.q)
    (hDn_A : D_n.A = ContinuousLinearEquiv.refl ℂ (Cn n))
    {r'_n : Fin D_q.q → ℝ} {r''_n : Fin (n - D_q.q) → ℝ}
    {repC_n : Set (Cn n)} {μ_n : ℕ} {disc_n : Cn D_q.q → ℂ}
    (hr'_n : ∀ i, 0 < r'_n i) (hr''_n : ∀ j, 0 < r''_n j)
    (hrep_n : SetGerm.ofSet repC_n = idealZeroGerm p')
    (hμ_n : 1 ≤ μ_n)
    (hd_holo : DifferentiableOn ℂ disc_n (polydisc r'_n))
    (hd_ne : ∃ w' ∈ polydisc r'_n, disc_n w' ≠ 0)
    (hBdy_n : ∀ z ∈ repC_n, ∀ j : Fin (n - D_q.q), ‖projRest D_q.q z j‖ < r''_n j / 2)
    (hProper_n : IsProperMap
      (fun x : {z ∈ repC_n | projFirst D_q.q z ∈ polydisc r'_n} =>
        (⟨projFirst D_q.q x.1, x.2.2⟩ : polydisc r'_n)))
    (hFiber0_n : repC_n ∩ {z : Cn n | projFirst D_q.q z = 0} = {(0 : Cn n)})
    (hGraphs_n :
      ∀ w' ∈ polydisc r'_n, disc_n w' ≠ 0 →
        ∃ N : Set (Cn D_q.q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'_n \ {u : Cn D_q.q | disc_n u = 0} ∧
          ∃ g : Fin μ_n → Cn D_q.q → Cn (n - D_q.q),
            (∀ l : Fin μ_n, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ_n, ∀ u ∈ N, g l u ∈ polydisc r''_n) ∧
            (∀ l₁ l₂ : Fin μ_n, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repC_n ∩ cylinderSet N (polydisc r''_n) =
              ⋃ l : Fin μ_n, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) :
    ∃ (ρ' : Fin D_q.q → ℝ), (∀ i, 0 < ρ' i) ∧ (∀ i, ρ' i ≤ r'_n i) ∧
      ∀ w_d ∈ polydisc ρ', disc_n w_d ≠ 0 →
        ∀ w : ℂ, (polyEvalAt D_q.P_prim w_d).eval w = 0 →
          ∃ z ∈ repC_n, projFirst D_q.q z = w_d ∧ D_q.ξ.repFn (projFirst q z) = w := by
  classical
  have _ := hq_p'_prime
  have _ := hμ_n
  have hdn : D_q.q ≤ n := D_q.hq_le.trans hqn
  let ξ_lin : Cn q →L[ℂ] ℂ :=
    ∑ j : Fin (q - D_q.q),
      D_q.c_prim j • (EuclideanSpace.proj (𝕜 := ℂ) ⟨D_q.q + j.val, by have := j.isLt; omega⟩)
  have hev_xi : D_q.ξ.repFn =ᶠ[𝓝 (0 : Cn q)] fun u => ξ_lin u := by
    dsimp only [PrimeParamData.ξ]
    have hsum := repFn_eventually_sum Finset.univ
      (fun j : Fin (q - D_q.q) =>
        D_q.c_prim j • coordGerm q ⟨D_q.q + j.val, by have := j.isLt; omega⟩)
    have hterm : ∀ j : Fin (q - D_q.q),
        (D_q.c_prim j • coordGerm q ⟨D_q.q + j.val, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 (0 : Cn q)]
          fun u => D_q.c_prim j * u ⟨D_q.q + j.val, by have := j.isLt; omega⟩ := fun j => by
      have hs := repFn_eventually_smul_complex (D_q.c_prim j)
        (coordGerm q ⟨D_q.q + j.val, by have := j.isLt; omega⟩)
      have hc := repFn_eventually_coord (n := q) ⟨D_q.q + j.val, by have := j.isLt; omega⟩
      filter_upwards [hs, hc] with u hus huc
      rw [hus, huc]
    filter_upwards [hsum, Filter.eventually_all.mpr hterm] with u hus hut
    rw [hus]
    simp only [ξ_lin, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
    exact Finset.sum_congr rfl fun j _ => hut j
  let S_fib : Cn D_q.q → Set (Cn n) := fun u => {z ∈ repC_n | projFirst D_q.q z = u}
  let U'_reg : Set (Cn D_q.q) := {u ∈ polydisc r'_n | disc_n u ≠ 0}
  have hS_rep : ∀ w' ∈ polydisc r'_n, disc_n w' ≠ 0 →
      ∃ N : Set (Cn D_q.q), IsOpen N ∧ w' ∈ N ∧ N ⊆ U'_reg ∧
        ∃ g : Fin μ_n → Cn D_q.q → Cn (n - D_q.q),
          (∀ l : Fin μ_n, DifferentiableOn ℂ (g l) N) ∧
          (∀ l₁ l₂ : Fin μ_n, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
          ∀ u ∈ N,
            Function.Injective (fun l : Fin μ_n => combineCoords u (g l u)) ∧
            S_fib u = Set.range (fun l : Fin μ_n => combineCoords u (g l u)) := by
    intro w' hw' hdw'
    obtain ⟨N, hNo, hw'N, hN_sub, g, hg_diff, _, hg_inj, hrep_eq⟩ := hGraphs_n w' hw' hdw'
    refine ⟨N, hNo, hw'N, hN_sub, g, hg_diff, hg_inj, fun u huN => ?_⟩
    have hinj : Function.Injective (fun l : Fin μ_n => combineCoords u (g l u)) := by
      intro l₁ l₂ heq
      by_contra hne
      exact hg_inj l₁ l₂ hne u huN ((combineCoords_eq_iff hdn).mp heq).2
    refine ⟨hinj, ?_⟩
    ext z
    constructor
    · rintro ⟨hzrep, hzpf⟩
      have hzr'' : projRest D_q.q z ∈ polydisc r''_n := fun j =>
        lt_trans (hBdy_n z hzrep j) (half_lt_self (hr''_n j))
      have hz_cyl : z ∈ repC_n ∩ cylinderSet N (polydisc r''_n) :=
        ⟨hzrep, hzpf ▸ huN, hzr''⟩
      rw [hrep_eq] at hz_cyl
      obtain ⟨_, ⟨l, rfl⟩, u', hu', rfl⟩ := hz_cyl
      have hu'_eq : u' = u := by
        rw [← hzpf, projFirst_combineCoords hdn]
      subst hu'_eq
      exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩
      have hz_in : combineCoords u (g l u) ∈ ⋃ l' : Fin μ_n,
          {z : Cn n | ∃ v ∈ N, combineCoords v (g l' v) = z} :=
        Set.mem_iUnion.mpr ⟨l, u, huN, rfl⟩
      rw [← hrep_eq] at hz_in
      exact ⟨hz_in.1, projFirst_combineCoords hdn u (g l u)⟩
  let fibPoly : Cn D_q.q → Polynomial ℂ := fun u =>
    if h : (S_fib u).Finite then
      ∏ z ∈ h.toFinset, (Polynomial.X - Polynomial.C (ξ_lin (projFirst q z)))
    else 1
  have hfibPoly_eq_on : ∀ (w' : Cn D_q.q) (hw' : w' ∈ polydisc r'_n) (hdw' : disc_n w' ≠ 0),
      ∀ {N : Set (Cn D_q.q)} {g : Fin μ_n → Cn D_q.q → Cn (n - D_q.q)},
      (∀ l₁ l₂ : Fin μ_n, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) →
      (∀ u ∈ N,
        Function.Injective (fun l : Fin μ_n => combineCoords u (g l u)) ∧
        S_fib u = Set.range (fun l : Fin μ_n => combineCoords u (g l u))) →
      ∀ u ∈ N,
        fibPoly u = ∏ l : Fin μ_n, (Polynomial.X - Polynomial.C (ξ_lin (projFirst q (combineCoords u (g l u))))) := by
    intro w' hw' hdw' N g _ hS_u u huN
    have _ := hw'
    have _ := hdw'
    obtain ⟨hinj_u, hrange_u⟩ := hS_u u huN
    have hfin_u : (S_fib u).Finite := by
      rw [hrange_u]
      exact Set.finite_range _
    dsimp only [fibPoly]
    simp only [hfin_u, ↓reduceDIte]
    have hfs : hfin_u.toFinset = Finset.univ.image (fun l : Fin μ_n => combineCoords u (g l u)) := by
      ext z
      rw [hfin_u.mem_toFinset, hrange_u, Finset.mem_image]
      simp [Set.mem_range, eq_comm]
    rw [hfs, Finset.prod_image (fun l₁ _ l₂ _ h => hinj_u h)]
  have hfibPoly_monic : ∀ u ∈ U'_reg, (fibPoly u).Monic ∧ (fibPoly u).natDegree = μ_n := by
    rintro u ⟨hu, hdu⟩
    obtain ⟨N, _, huN, _, g, _, hg_inj, hS_u⟩ := hS_rep u hu hdu
    rw [hfibPoly_eq_on u hu hdu hg_inj hS_u u huN]
    have hm := monic_and_natDegree_prod_X_sub_C Finset.univ
      (fun l : Fin μ_n => ξ_lin (projFirst q (combineCoords u (g l u))))
    simpa using hm
  have hc_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun u => (fibPoly u).coeff k) U'_reg := by
    intro k w' hw'
    obtain ⟨N, hNo, hw'N, _, g, hg_diff, hg_inj, hS_u⟩ := hS_rep w' hw'.1 hw'.2
    have hα_diff : ∀ l ∈ (Finset.univ : Finset (Fin μ_n)),
        DifferentiableOn ℂ (fun u => ξ_lin (projFirst q (combineCoords u (g l u)))) N := fun l _ =>
      (ξ_lin.comp (projFirst q)).differentiable.comp_differentiableOn
        (differentiableOn_combineCoords (hg_diff l))
    have hprod_diff := diffOn_prod_X_sub_C_coeff Finset.univ
      (fun l u => ξ_lin (projFirst q (combineCoords u (g l u)))) hα_diff k
    have hcongr : DifferentiableOn ℂ (fun u => (fibPoly u).coeff k) N := by
      refine hprod_diff.congr fun u huN => ?_
      rw [hfibPoly_eq_on w' hw'.1 hw'.2 hg_inj hS_u u huN]
    exact (hcongr.differentiableAt (hNo.mem_nhds hw'N)).differentiableWithinAt
  let L_xi : Cn n →L[ℂ] ℂ := ξ_lin.comp (projFirst q)
  let R_bnd : ℝ := √((∑ i : Fin D_q.q, (r'_n i) ^ 2) + ∑ j : Fin (n - D_q.q), (r''_n j / 2) ^ 2)
  let M_xi : ℝ := ‖L_xi‖ * R_bnd
  have hM_xi_nn : 0 ≤ M_xi := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hS_norm_le : ∀ u ∈ polydisc r'_n, ∀ z ∈ S_fib u, ‖ξ_lin (projFirst q z)‖ ≤ M_xi := by
    intro u hu z ⟨hzrep, hzpf⟩
    have hsq_le : ‖z‖ ^ 2 ≤ R_bnd ^ 2 := by
      rw [norm_sq_eq_projFirst_add_projRest hdn z]
      have h1 : ‖projFirst D_q.q z‖ ^ 2 ≤ ∑ i : Fin D_q.q, (r'_n i) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, hzpf]
        exact Finset.sum_le_sum fun i _ => by
          have hi : ‖u i‖ < r'_n i := hu i
          nlinarith [norm_nonneg (u i)]
      have h2 : ‖projRest D_q.q z‖ ^ 2 ≤ ∑ j : Fin (n - D_q.q), (r''_n j / 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_le_sum fun j _ => by
          have hj : ‖projRest D_q.q z j‖ < r''_n j / 2 := hBdy_n z hzrep j
          nlinarith [norm_nonneg (projRest D_q.q z j)]
      have hsum_nn : 0 ≤ (∑ i : Fin D_q.q, (r'_n i) ^ 2) + ∑ j : Fin (n - D_q.q), (r''_n j / 2) ^ 2 :=
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsqrt_sq : R_bnd ^ 2 = (∑ i : Fin D_q.q, (r'_n i) ^ 2) +
          ∑ j : Fin (n - D_q.q), (r''_n j / 2) ^ 2 := Real.sq_sqrt hsum_nn
      linarith
    have hz_le : ‖z‖ ≤ R_bnd := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq_le
    calc ‖ξ_lin (projFirst q z)‖ = ‖L_xi z‖ := rfl
      _ ≤ ‖L_xi‖ * ‖z‖ := L_xi.le_opNorm z
      _ ≤ ‖L_xi‖ * R_bnd := mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
  have hc_bdd : ∀ k : ℕ, ∀ a ∈ polydisc r'_n, ∃ V ∈ 𝓝 a, ∃ C : ℝ,
      ∀ u ∈ V ∩ U'_reg, ‖(fibPoly u).coeff k‖ ≤ C := by
    intro k a ha
    refine ⟨polydisc r'_n, (isOpen_polydisc r'_n).mem_nhds ha, (1 + M_xi) ^ μ_n, ?_⟩
    rintro u ⟨_, hu, hdu⟩
    obtain ⟨N, _, huN, _, g, _, hg_inj, hS_u⟩ := hS_rep u hu hdu
    rw [hfibPoly_eq_on u hu hdu hg_inj hS_u u huN]
    have hf_le : ∀ l ∈ (Finset.univ : Finset (Fin μ_n)),
        ‖ξ_lin (projFirst q (combineCoords u (g l u)))‖ ≤ M_xi := fun l _ => by
      have hz_mem : combineCoords u (g l u) ∈ S_fib u := by
        rw [(hS_u u huN).2]
        exact ⟨l, rfl⟩
      exact hS_norm_le u hu (combineCoords u (g l u)) hz_mem
    have hbd := norm_prod_X_sub_C_coeff_le Finset.univ
      (fun l => ξ_lin (projFirst q (combineCoords u (g l u)))) hM_xi_nn hf_le k
    simpa using hbd
  have hExt : ∀ k : ℕ, ∃ C_k : Cn D_q.q → ℂ,
      DifferentiableOn ℂ C_k (polydisc r'_n) ∧
      Set.EqOn C_k (fun u => (fibPoly u).coeff k) U'_reg := fun k =>
    exists_holo_extension_of_bdd_compl_zero_set (isOpen_polydisc r'_n)
      (convex_polydisc r'_n).isPreconnected hd_holo hd_ne (hc_diff k) (hc_bdd k)
  choose C_ext hC_diff hC_eq using hExt
  let C_germ : ℕ → HoloGerm D_q.q := fun k =>
    HoloGerm.ofHoloOn (C_ext k) (isOpen_polydisc r'_n) (zero_mem_polydisc hr'_n) (hC_diff k)
  let F_germ : Polynomial (HoloGerm D_q.q) :=
    Polynomial.X ^ μ_n + ∑ k ∈ Finset.range μ_n, Polynomial.C (C_germ k) * Polynomial.X ^ k
  have hF_coeff_lt : ∀ k < μ_n, F_germ.coeff k = C_germ k := by
    intro k hk
    dsimp only [F_germ]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    simp only [hk.ne, ↓reduceIte, zero_add]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
  have hF_coeff_mu : F_germ.coeff μ_n = 1 := by
    dsimp only [F_germ]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
    have h0 : ∑ k ∈ Finset.range μ_n, (Polynomial.C (C_germ k) * Polynomial.X ^ k).coeff μ_n = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [hk.ne', ↓reduceIte]
    rw [h0, add_zero]
  have hF_coeff_gt : ∀ k, μ_n < k → F_germ.coeff k = 0 := by
    intro k hk
    dsimp only [F_germ]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    simp only [hk.ne', ↓reduceIte, zero_add]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul_X_pow]
    have hkj : k ≠ j := by omega
    simp only [hkj, ↓reduceIte]
  have hF_natDeg : F_germ.natDegree = μ_n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hF_coeff_gt) ?_
    rw [hF_coeff_mu]
    exact one_ne_zero
  have hev_F_agree : ∀ᶠ w_d in 𝓝 (0 : Cn D_q.q),
      w_d ∈ polydisc r'_n ∧ (0 : HoloGerm D_q.q).repFn w_d = 0 ∧
      (1 : HoloGerm D_q.q).repFn w_d = 1 ∧
      ∀ k ∈ Finset.range μ_n, (C_germ k).repFn w_d = C_ext k w_d := by
    have hCk : ∀ k ∈ Finset.range μ_n, (C_germ k).repFn =ᶠ[𝓝 (0 : Cn D_q.q)] C_ext k := fun k _ =>
      HoloGerm.repFn_eventuallyEq_ofHoloOn (C_ext k) (isOpen_polydisc r'_n)
        (zero_mem_polydisc hr'_n) (hC_diff k)
    filter_upwards [(isOpen_polydisc r'_n).mem_nhds (zero_mem_polydisc hr'_n),
      repFn_eventually_zero, repFn_eventually_one,
      (Filter.eventually_all_finset _).mpr hCk] with w_d h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hF_eq_fib : ∀ w_d : Cn D_q.q,
      (w_d ∈ polydisc r'_n ∧ (0 : HoloGerm D_q.q).repFn w_d = 0 ∧
        (1 : HoloGerm D_q.q).repFn w_d = 1 ∧
        ∀ k ∈ Finset.range μ_n, (C_germ k).repFn w_d = C_ext k w_d) →
      disc_n w_d ≠ 0 → polyEvalAt F_germ w_d = fibPoly w_d := by
    intro w_d hagree hdw
    have hu_reg : w_d ∈ U'_reg := ⟨hagree.1, hdw⟩
    obtain ⟨hmon, hdeg⟩ := hfibPoly_monic w_d hu_reg
    ext k
    rw [polyEvalAt_coeff_of_zero hagree.2.1]
    rcases lt_trichotomy k μ_n with hlt | heq | hgt
    · rw [hF_coeff_lt k hlt, hagree.2.2.2 k (Finset.mem_range.mpr hlt)]
      exact hC_eq k hu_reg
    · rw [heq, hF_coeff_mu, hagree.2.2.1]
      have hlead : (fibPoly w_d).coeff μ_n = 1 := by
        rw [← hdeg]
        exact hmon.leadingCoeff
      exact hlead.symm
    · rw [hF_coeff_gt k hgt, hagree.2.1]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)
  let H : HoloGerm n := evalPolyHoloGerm hdn (embedHoloGermUp hqn D_q.ξ) F_germ
  have hev_H_rep : H.repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt F_germ (projFirst D_q.q z)).eval (ξ_lin (projFirst q z)) := by
    have hev1 := repFn_eventually_evalPolyHoloGerm hdn (embedHoloGermUp hqn D_q.ξ) F_germ
    have hev2 := repFn_eventually_embedUp hqn D_q.ξ
    have ht_q : Filter.Tendsto (projFirst q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
      simpa using (projFirst q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    filter_upwards [hev1, hev2, ht_q.eventually hev_xi] with z h1 h2 h3
    rw [h1, h2, h3]
  let disc_n_germ : HoloGerm D_q.q :=
    HoloGerm.ofHoloOn disc_n (isOpen_polydisc r'_n) (zero_mem_polydisc hr'_n) hd_holo
  have hdisc_ne : disc_n_germ ≠ 0 := by
    intro h0
    have hev0 : disc_n =ᶠ[𝓝 (0 : Cn D_q.q)] 0 := by
      have h1 := (HoloGerm.repFn_eventuallyEq_ofHoloOn disc_n (isOpen_polydisc r'_n)
        (zero_mem_polydisc hr'_n) hd_holo).symm
      have h2 : disc_n_germ.repFn =ᶠ[𝓝 (0 : Cn D_q.q)] 0 := by
        rw [← Filter.Germ.coe_eq, disc_n_germ.coe_repFn, h0]; rfl
      exact h1.trans h2
    have hzero := holo_eqOn_zero_of_convex (isOpen_polydisc r'_n) (convex_polydisc r'_n)
      hd_holo (zero_mem_polydisc hr'_n) hev0
    obtain ⟨w', hw', hne⟩ := hd_ne
    exact hne (hzero hw')
  rcases D_n with ⟨dn_q, dn_hq_le, dn_A, dn_inj, dn_fin, dn_Pc, dn_hPc_d, dn_hPc_m,
    dn_c, dn_Pp, dn_hPp_d, dn_hPp_deg, dn_hPp_m, dn_δ, dn_dR, dn_hδ, dn_hdR,
    dn_Qc, dn_hQc_d, dn_hQc_m, dn_Ub, dn_Vb, dn_hb, dn_dvd⟩
  dsimp only at hDn_q hDn_A
  subst hDn_q
  subst hDn_A
  let D_n' : PrimeParamData p' :=
    { q := D_q.q
      hq_le := dn_hq_le
      A := ContinuousLinearEquiv.refl ℂ (Cn n)
      inj_base := dn_inj
      finite_base := dn_fin
      P_coord := dn_Pc
      hP_coord_dist := dn_hPc_d
      hP_coord_mem := dn_hPc_m
      c_prim := dn_c
      P_prim := dn_Pp
      hP_prim_dist := dn_hPp_d
      hP_prim_deg := dn_hPp_deg
      hP_prim_mem := dn_hPp_m
      δ := dn_δ
      discRes := dn_dR
      hδ_ne := dn_hδ
      hdiscRes_ne := dn_hdR
      Q_coord := dn_Qc
      hQ_coord_deg := dn_hQc_d
      hQ_coord_mem := dn_hQc_m
      U_bez := dn_Ub
      V_bez := dn_Vb
      hbez := dn_hb
      dvd_P_prim_of_mem := dn_dvd }
  have hdnm : D_n'.q < n := lt_of_lt_of_le hdq_lt hqn
  obtain ⟨U₀_dense, hU₀_o, h0U₀_d, hDense_pull⟩ :=
    dense_nonvanishing_pullback_on_irred_rep hp' D_n' hd_pos hdnm rfl hrep_n hdisc_ne
  have hev_disc_agree : disc_n_germ.repFn =ᶠ[𝓝 (0 : Cn D_q.q)] disc_n :=
    HoloGerm.repFn_eventuallyEq_ofHoloOn disc_n (isOpen_polydisc r'_n) (zero_mem_polydisc hr'_n) hd_holo
  have ht_d : Filter.Tendsto (projFirst D_q.q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn D_q.q)) := by
    simpa using (projFirst D_q.q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
  have hev_U : ∀ᶠ z in 𝓝 (0 : Cn n),
      z ∈ U₀_dense ∧ z ∈ H.repDom ∧
      (H.repFn z = (polyEvalAt F_germ (projFirst D_q.q z)).eval (ξ_lin (projFirst q z))) ∧
      (projFirst D_q.q z ∈ polydisc r'_n ∧ (0 : HoloGerm D_q.q).repFn (projFirst D_q.q z) = 0 ∧
        (1 : HoloGerm D_q.q).repFn (projFirst D_q.q z) = 1 ∧
        ∀ k ∈ Finset.range μ_n, (C_germ k).repFn (projFirst D_q.q z) = C_ext k (projFirst D_q.q z)) ∧
      disc_n_germ.repFn (projFirst D_q.q z) = disc_n (projFirst D_q.q z) := by
    filter_upwards [hU₀_o.mem_nhds h0U₀_d, H.isOpen_repDom.mem_nhds H.zero_mem_repDom,
      hev_H_rep, ht_d.eventually hev_F_agree, ht_d.eventually hev_disc_agree] with
      z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U_H, hU_H_sub, hU_Ho, h0U_H⟩ := mem_nhds_iff.mp hev_U
  have hH_van : H ∈ p' := by
    rw [← vanishingIdeal_idealZeroGerm_of_isPrime hp', ← hrep_n, mem_vanishingIdeal_iff,
      HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
    refine Filter.eventually_of_mem (hU_Ho.mem_nhds h0U_H) fun z hzU hzrep => ?_
    have hcl := hDense_pull U_H hU_Ho h0U_H (fun w hw => (hU_H_sub hw).1) ⟨hzrep, hzU⟩
    have hcont : ContinuousAt H.repFn z :=
      H.differentiableOn_repFn.continuousOn.continuousAt
        (H.isOpen_repDom.mem_nhds (hU_H_sub hzU).2.1)
    by_contra hHz_ne
    obtain ⟨V_nb, hV_nb, hne_nb⟩ := Filter.eventually_iff_exists_mem.mp (hcont.eventually_ne hHz_ne)
    obtain ⟨w, hw_nb, ⟨⟨hw_rep, hw_U⟩, _, hdisc_w⟩⟩ := mem_closure_iff_nhds.mp hcl V_nb hV_nb
    have hw_sub := hU_H_sub hw_U
    have hdisc_nz : disc_n (projFirst D_q.q w) ≠ 0 := by
      rwa [← hw_sub.2.2.2.2]
    have hw_fib : w ∈ S_fib (projFirst D_q.q w) := ⟨hw_rep, rfl⟩
    have hfin_w : (S_fib (projFirst D_q.q w)).Finite := by
      obtain ⟨N, _, huN, _, g, _, _, hS_u⟩ := hS_rep (projFirst D_q.q w) hw_sub.2.2.2.1.1 hdisc_nz
      rw [(hS_u (projFirst D_q.q w) huN).2]
      exact Set.finite_range _
    have hF_eval0 : (fibPoly (projFirst D_q.q w)).eval (ξ_lin (projFirst q w)) = 0 := by
      dsimp only [fibPoly]
      simp only [hfin_w, ↓reduceDIte, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (hfin_w.mem_toFinset.mpr hw_fib) (by simp)
    have hHw_0 : H.repFn w = 0 := by
      rw [hw_sub.2.2.1, hF_eq_fib (projFirst D_q.q w) hw_sub.2.2.2.1 hdisc_nz, hF_eval0]
    exact hne_nb w hw_nb hHw_0
  have hH_factor : H = embedHoloGermUp hqn (evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ) := by
    dsimp only [H]
    change Polynomial.eval₂ (embedHoloGermUp hdn).toRingHom (embedHoloGermUp hqn D_q.ξ) F_germ =
      (embedHoloGermUp hqn).toRingHom
        (Polynomial.eval₂ (embedHoloGermUp D_q.hq_le).toRingHom D_q.ξ F_germ)
    rw [Polynomial.hom_eval₂]
    congr 1
    ext1 g
    exact (embedHoloGermUp_comp D_q.hq_le hqn g).symm
  have hDq_p' : D_q.p' = q_p' := by
    rw [PrimeParamData.p', hDq_A, comap_comapCLEHoloGerm_refl]
  have hF_q_mem : evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ ∈ D_q.p' := by
    have hmq : evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ ∈ q_p' := by
      refine (congrArg (evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ ∈ ·) hq_p'_eq.symm).mp ?_
      change embedHoloGermUp hqn (evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ) ∈ p'
      rwa [← hH_factor]
    exact (congrArg (evalPolyHoloGerm D_q.hq_le D_q.ξ F_germ ∈ ·) hDq_p'.symm).mp hmq
  obtain ⟨Q, hQ⟩ := D_q.dvd_P_prim_of_mem F_germ hF_q_mem
  obtain ⟨W_xi, hW_xi_sub, hW_xio, h0W_xi⟩ :=
    mem_nhds_iff.mp (hev_xi.and (D_q.ξ.isOpen_repDom.mem_nhds D_q.ξ.zero_mem_repDom))
  let S_lift : Set (Cn n) := projFirst q ⁻¹' W_xi
  have hS_lift_open : IsOpen S_lift := hW_xio.preimage (projFirst q).continuous
  have hProp_r'_n : ∀ K ⊆ polydisc r'_n, IsCompact K → IsCompact (repC_n ∩ projFirst D_q.q ⁻¹' K) := by
    intro K hKU hK
    let K_sub : Set (polydisc r'_n) := Subtype.val ⁻¹' K
    have hK_sub_cpt : IsCompact K_sub := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' K_sub = K := by
        ext u
        simp only [K_sub, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hKU hu, hu⟩⟩
      rwa [himg]
    have hpre_cpt := hProper_n.isCompact_preimage hK_sub_cpt
    have himg_cpt : IsCompact (Subtype.val ''
        ((fun x : {z ∈ repC_n | projFirst D_q.q z ∈ polydisc r'_n} =>
          (⟨projFirst D_q.q x.1, x.2.2⟩ : polydisc r'_n)) ⁻¹' K_sub)) :=
      hpre_cpt.image continuous_subtype_val
    have heq_img : Subtype.val ''
        ((fun x : {z ∈ repC_n | projFirst D_q.q z ∈ polydisc r'_n} =>
          (⟨projFirst D_q.q x.1, x.2.2⟩ : polydisc r'_n)) ⁻¹' K_sub) =
        repC_n ∩ projFirst D_q.q ⁻¹' K := by
      ext z
      simp only [K_sub, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hz, _⟩, hzK⟩ => ⟨hz, hzK⟩, fun ⟨hz, hzK⟩ => ⟨⟨hz, hKU hzK⟩, hzK⟩⟩
    rwa [heq_img] at himg_cpt
  have hFib_S_lift : repC_n ∩ projFirst D_q.q ⁻¹' {(0 : Cn D_q.q)} ⊆ S_lift := by
    have h1 : repC_n ∩ projFirst D_q.q ⁻¹' {(0 : Cn D_q.q)} = {(0 : Cn n)} := hFiber0_n
    rw [h1, Set.singleton_subset_iff]
    change projFirst q (0 : Cn n) ∈ W_xi
    simpa [map_zero] using h0W_xi
  obtain ⟨r'₁, hr'₁_pos, hr'₁_le, hpre_lift⟩ :=
    exists_polydisc_zero_preimage_subset_of_proper hr'_n hProp_r'_n hS_lift_open hFib_S_lift
  have hev_mul := polyEvalAt_mul_eventually D_q.P_prim Q
  obtain ⟨W_poly, hW_poly_sub, hW_polyo, h0W_poly⟩ :=
    mem_nhds_iff.mp (hev_F_agree.and hev_mul)
  obtain ⟨r'₂, hr'₂_pos, hr'₂_sub⟩ := exists_polydisc_subset_open_zero hW_polyo h0W_poly
  let ρ' : Fin D_q.q → ℝ := fun i => min (r'₁ i) (r'₂ i)
  refine ⟨ρ', fun i => lt_min (hr'₁_pos i) (hr'₂_pos i),
    fun i => (min_le_left _ _).trans (hr'₁_le i), fun w_d hw_d hdw w hw_root => ?_⟩
  have hw_d1 : w_d ∈ polydisc r'₁ := polydisc_mono (fun i => min_le_left _ _) hw_d
  have hw_d2 : w_d ∈ polydisc r'₂ := polydisc_mono (fun i => min_le_right _ _) hw_d
  have hwp := hW_poly_sub (hr'₂_sub hw_d2)
  have hF_root : (fibPoly w_d).eval w = 0 := by
    rw [← hF_eq_fib w_d hwp.1 hdw, hQ, hwp.2, Polynomial.eval_mul, hw_root, zero_mul]
  have hfin_w : (S_fib w_d).Finite := by
    obtain ⟨N, _, huN, _, g, _, _, hS_u⟩ := hS_rep w_d hwp.1.1 hdw
    rw [(hS_u w_d huN).2]
    exact Set.finite_range _
  dsimp only [fibPoly] at hF_root
  simp only [hfin_w, ↓reduceDIte, Polynomial.eval_prod] at hF_root
  obtain ⟨z, hz_mem, hz_eq⟩ := Finset.prod_eq_zero_iff.mp hF_root
  rw [hfin_w.mem_toFinset] at hz_mem
  have hz_S : z ∈ S_lift := hpre_lift ⟨hz_mem.1, by simpa [hz_mem.2] using hw_d1⟩
  have hz_xi : D_q.ξ.repFn (projFirst q z) = ξ_lin (projFirst q z) := (hW_xi_sub hz_S).1
  refine ⟨z, hz_mem.1, hz_mem.2, ?_⟩
  rw [hz_xi]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz_eq
  exact hz_eq.symm

/-! ### 3. Local and global analyticity of `projFirst q '' X` -/

private theorem idealZeroGerm_inter_coordKernelLq_of_primeParam_refl {n : ℕ}
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime) (D : PrimeParamData p)
    (hDA : D.A = ContinuousLinearEquiv.refl ℂ (Cn n)) :
    idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n D.q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
  apply le_antisymm
  · let Z : Set (Cn n) := (idealZeroGerm p).rep
    have hZ : SetGerm.ofSet Z = idealZeroGerm p := SetGerm.ofSet_rep _
    rw [← hZ, ← SetGerm.ofSet_inter, SetGerm.ofSet_le_iff]
    have hp'_eq : D.p' = p := by
      rw [PrimeParamData.p', hDA, comap_comapCLEHoloGerm_refl]
    have hvan_p : p = vanishingIdeal (SetGerm.ofSet Z) := by
      rw [hZ, vanishingIdeal_idealZeroGerm_of_isPrime hp]
    have hev_P_coord : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - D.q),
        z ∈ Z →
          (polyEvalAt (D.P_coord j) (projFirst D.q z)).eval
            (z ⟨D.q + j.val, by have := j.isLt; omega⟩) = 0 := by
      rw [Filter.eventually_all]
      intro j
      have hmem : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ vanishingIdeal (SetGerm.ofSet Z) := by
        have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ p :=
          (congrArg (polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ ·) hp'_eq).mp (D.hP_coord_mem j)
        exact (congrArg (polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ ·) hvan_p).mp hm
      rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
      have hev := repFn_eventually_polyToHoloGermAt D.hq_le j (D.P_coord j)
      filter_upwards [hmem, hev] with z hzmem hzev hzZ
      rw [← hzev]
      exact hzmem hzZ
    have hP_deg_pos : ∀ j : Fin (n - D.q), 1 ≤ (D.P_coord j).natDegree := by
      intro j
      by_contra h0
      have hdeg0 : (D.P_coord j).natDegree = 0 := by omega
      have hP1 : D.P_coord j = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (D.hP_coord_dist j).monic hdeg0
      have h1_mem : (1 : HoloGerm n) ∈ p := by
        have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ p :=
          (congrArg (polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ ·) hp'_eq).mp (D.hP_coord_mem j)
        rw [hP1, map_one] at hm
        exact hm
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1_mem isUnit_one)
    have hP_zero_eval : ∀ j : Fin (n - D.q), ∀ w : ℂ,
        (polyEvalAt (D.P_coord j) 0).eval w = w ^ (D.P_coord j).natDegree := by
      intro j w
      have h0_rep : (0 : HoloGerm D.q).repFn 0 = 0 := repFn_eventually_zero.self_of_nhds
      have hlead_rep : ((D.P_coord j).coeff (D.P_coord j).natDegree).repFn 0 = 1 := by
        rw [(D.hP_coord_dist j).monic.coeff_natDegree]
        exact repFn_eventually_one.self_of_nhds
      have hlow_rep : ∀ k < (D.P_coord j).natDegree,
          ((D.P_coord j).coeff k).repFn 0 = 0 := fun k hk => by
        have hv : ((D.P_coord j).coeff k).repFn 0 = ((D.P_coord j).coeff k).eval0 :=
          congrArg Filter.Germ.value ((D.P_coord j).coeff k).coe_repFn
        rw [hv, ← mem_maxIdeal_iff]
        exact (D.hP_coord_dist j).mem hk
      simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_range_succ, hlead_rep, one_mul, Finset.sum_eq_zero, zero_add]
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hlow_rep k hk, zero_mul]
    filter_upwards [hev_P_coord] with z hzP ⟨hzZ, hzL⟩
    have hz_lt : ∀ k : Fin n, k.val < D.q → z k = 0 := (mem_coordKernelLq_iff z).mp hzL
    have hpf0 : projFirst D.q z = 0 := by
      apply Cn.ext
      intro i
      change (if h : i.val < n then z ⟨i.val, h⟩ else 0) = 0
      split_ifs with hi
      · exact hz_lt ⟨i.val, hi⟩ i.isLt
      · rfl
    apply Cn.ext
    intro k
    by_cases hk : k.val < D.q
    · exact hz_lt k hk
    · let j : Fin (n - D.q) := ⟨k.val - D.q, by omega⟩
      have hev_j := hzP j hzZ
      rw [hpf0, hP_zero_eval j] at hev_j
      have hpow0 := eq_zero_of_pow_eq_zero hev_j
      have hidx : (⟨D.q + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp only [j]; omega
      rwa [hidx] at hpow0
  · have hne : idealZeroGerm p ≠ ⊥ := by
      rw [ne_eq, idealZeroGerm_eq_bot_iff]
      exact hp.ne_top
    refine le_inf (mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p) hne) ?_
    exact SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr (coordKernelLq n D.q).zero_mem)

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
    rw [blockCLE_symm, projFirst_blockCLE hqn A.symm w]
    have hw0 : projFirst q w = 0 := hw
    rw [hw0, map_zero]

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

private theorem prime_projFirst_eq_zeroLocus_hdq {n q : ℕ} (hqn : q ≤ n)
    (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {p' : Ideal (HoloGerm n)} (hp' : p'.IsPrime)
    {q_p' : Ideal (HoloGerm q)} (hqp'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom)
    (D_q' : PrimeParamData q_p') (hDq'_A : D_q'.A = ContinuousLinearEquiv.refl ℂ (Cn q))
    (hdq : D_q'.q = q)
    {Z_p' : Set (Cn n)} (hZp' : SetGerm.ofSet Z_p' = idealZeroGerm p')
    (hIso' : idealZeroGerm p' ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)})
    (Z_q_rot : Set (Cn q))
    {W_rot : Set (Cn n)} (hW_rot_o : IsOpen W_rot) (h0W_rot : (0 : Cn n) ∈ W_rot)
    {W_hdom : Set (Cn q)} (hW_hdom_o : IsOpen W_hdom) (h0W_hdom : (0 : Cn q) ∈ W_hdom) :
    ∃ (s_q : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ),
      (∀ i : Fin q, 0 < s_q i) ∧
      (∀ j : Fin (n - q), 0 < r''_p j) ∧
      cylinderSet (polydisc s_q) (polydisc r''_p) ⊆ W_rot ∧
      polydisc s_q ⊆ W_hdom ∧
      Z_q_rot ∩ polydisc s_q ⊆
        projFirst q '' (Z_p' ∩ cylinderSet (polydisc s_q) (polydisc r''_p)) := by
  classical
  have hqp'_bot : q_p' = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    let g₀ : HoloGerm D_q'.q := embedHoloGermUp (le_of_eq hdq.symm) g
    have hg₀_eq : embedHoloGermUp D_q'.hq_le g₀ = g := by
      dsimp only [g₀]
      rw [embedHoloGermUp_comp (le_of_eq hdq.symm) D_q'.hq_le g, embedHoloGermUp_self q g]
    have hg₀_zero : g₀ = 0 := by
      apply D_q'.inj_base
      rw [map_zero]
      change Ideal.Quotient.mk D_q'.p' (embedHoloGermUp D_q'.hq_le g₀) = 0
      rw [hg₀_eq, PrimeParamData.p', hDq'_A, comap_comapCLEHoloGerm_refl,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hg
    rw [← hg₀_eq, hg₀_zero, map_zero]
    exact Ideal.zero_mem ⊥
  have hinj_qn : Function.Injective
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hm' : embedHoloGermUp hqn g ∈ p' := by
      change Ideal.Quotient.mk p' (embedHoloGermUp hqn g) = 0 at hg
      exact Ideal.Quotient.eq_zero_iff_mem.mp hg
    have hm : g ∈ p'.comap (embedHoloGermUp hqn).toRingHom := hm'
    rw [← hqp'_eq, hqp'_bot] at hm
    exact hm
  have hfin_qn :
      let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
        ((Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p') :=
    finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton hqn hp' hIso'
  obtain ⟨D_n, hDn_q, _⟩ := exists_fixedProj_primeParamData hq_pos hq_lt hp' hinj_qn hfin_qn
  have hC_irred : (idealZeroGerm p').IsIrreducibleAnalyticGerm :=
    isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hp'
  have hC_dim : (idealZeroGerm p').dimWithBot = (q : WithBot ℕ) := by
    rw [dimWithBot_idealZeroGerm_of_primeParam hp' D_n, hDn_q]
  obtain ⟨r'_cov, r''_cov, repC, μ, disc, hr'_cov, hr''_cov, _, hrepC_germ, hμ_pos,
      hd_holo, hd_ne, _, hProper_cov, hFiber0_cov, hGraphs_cov⟩ :=
    prime_pure_cover_fixed_proj hq_pos hq_lt hC_irred hC_dim hIso'
  have hrepC_Zp' : (SetGerm.ofSet repC : SetGerm0 n) = SetGerm.ofSet Z_p' := by
    rw [hrepC_germ, hZp']
  rw [SetGerm.ofSet_eq_iff_nhd] at hrepC_Zp'
  obtain ⟨W_agree, hW_agree_o, h0W_agree, hW_agree_eq⟩ := hrepC_Zp'
  have hW_n_o : IsOpen (W_agree ∩ W_rot) := hW_agree_o.inter hW_rot_o
  have h0W_n : (0 : Cn n) ∈ W_agree ∩ W_rot := ⟨h0W_agree, h0W_rot⟩
  obtain ⟨t_n, ht_n_pos, ht_n_sub⟩ := exists_polydisc_subset_open_zero hW_n_o h0W_n
  let t_q : Fin q → ℝ := fun i => t_n ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
  let r''_p : Fin (n - q) → ℝ := fun j => t_n ⟨q + j.val, by have := j.isLt; omega⟩
  have hcyl_tn : cylinderSet (polydisc t_q) (polydisc r''_p) = polydisc t_n := by
    rw [cylinderSet_polydisc_eq_polydisc hqn t_q r''_p]
    congr 1; ext k; split_ifs with hk
    · rfl
    · change t_n ⟨q + (k.val - q), _⟩ = t_n k
      have hidx : (⟨q + (k.val - q), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
      rw [hidx]
  obtain ⟨u_q, hu_q_pos, hu_q_sub⟩ := exists_polydisc_subset_open_zero hW_hdom_o h0W_hdom
  let s_q0 : Fin q → ℝ := fun i => min (r'_cov i) (min (t_q i) (u_q i))
  have hs_q0_pos : ∀ i : Fin q, 0 < s_q0 i := fun i =>
    lt_min (hr'_cov i) (lt_min (ht_n_pos _) (hu_q_pos i))
  let S_cyl : Set (Cn n) := cylinderSet (polydisc s_q0) (polydisc r''_p)
  have hS_cyl_o : IsOpen S_cyl :=
    isOpen_cylinderSet (isOpen_polydisc s_q0) (isOpen_polydisc r''_p)
  have hProp_s0 : ∀ K ⊆ polydisc s_q0, IsCompact K →
      IsCompact (repC ∩ projFirst q ⁻¹' K) := by
    intro K hKs0 hK
    have hK_cov : K ⊆ polydisc r'_cov :=
      hKs0.trans (polydisc_mono fun i => min_le_left _ _)
    let K_sub : Set (polydisc r'_cov) := Subtype.val ⁻¹' K
    have hK_sub_cpt : IsCompact K_sub := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' K_sub = K := by
        ext u
        simp only [K_sub, Set.mem_image, Set.mem_preimage, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hK_cov hu, hu⟩⟩
      rwa [himg]
    have hpre_cpt := hProper_cov.isCompact_preimage hK_sub_cpt
    have himg_cpt : IsCompact (Subtype.val ''
        ((fun x : {z ∈ repC | projFirst q z ∈ polydisc r'_cov} =>
          (⟨projFirst q x.1, x.2.2⟩ : polydisc r'_cov)) ⁻¹' K_sub)) :=
      hpre_cpt.image continuous_subtype_val
    have heq_img : Subtype.val ''
        ((fun x : {z ∈ repC | projFirst q z ∈ polydisc r'_cov} =>
          (⟨projFirst q x.1, x.2.2⟩ : polydisc r'_cov)) ⁻¹' K_sub) =
        repC ∩ projFirst q ⁻¹' K := by
      ext z
      simp only [K_sub, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hz, _⟩, hzK⟩ => ⟨hz, hzK⟩, fun ⟨hz, hzK⟩ => ⟨⟨hz, hK_cov hzK⟩, hzK⟩⟩
    rwa [heq_img] at himg_cpt
  have hFib0_S : repC ∩ projFirst q ⁻¹' {(0 : Cn q)} ⊆ S_cyl := by
    have h1 : repC ∩ projFirst q ⁻¹' {(0 : Cn q)} = {(0 : Cn n)} := hFiber0_cov
    rw [h1, Set.singleton_subset_iff]
    exact ⟨by simpa [map_zero] using zero_mem_polydisc hs_q0_pos,
      by simpa [map_zero] using zero_mem_polydisc (fun j => ht_n_pos _)⟩
  obtain ⟨s_q, hs_q_pos, hs_q_le, hpre_cov⟩ :=
    exists_polydisc_zero_preimage_subset_of_proper hs_q0_pos hProp_s0 hS_cyl_o hFib0_S
  let W'_p : Set (Cn n) := cylinderSet (polydisc s_q) (polydisc r''_p)
  have hW'_p_sub_cyl : W'_p ⊆ cylinderSet (polydisc t_q) (polydisc r''_p) := fun z ⟨hz1, hz2⟩ =>
    ⟨polydisc_mono (fun i => (hs_q_le i).trans ((min_le_right _ _).trans (min_le_left _ _))) hz1, hz2⟩
  have hW'_p_sub_n : W'_p ⊆ W_agree ∩ W_rot := hW'_p_sub_cyl.trans (hcyl_tn ▸ ht_n_sub)
  have hsq_dom : polydisc s_q ⊆ W_hdom := fun w hw =>
    hu_q_sub (polydisc_mono (fun i => (hs_q_le i).trans
      ((min_le_right _ _).trans (min_le_right _ _))) hw)
  have hrep_W'_eq : repC ∩ projFirst q ⁻¹' polydisc s_q = Z_p' ∩ W'_p := by
    ext z
    constructor
    · rintro ⟨hzrep, hzpf⟩
      have hz_cyl : z ∈ S_cyl := hpre_cov ⟨hzrep, hzpf⟩
      have hz_W' : z ∈ W'_p := ⟨hzpf, hz_cyl.2⟩
      have hm : z ∈ repC ∩ W_agree := ⟨hzrep, (hW'_p_sub_n hz_W').1⟩
      rw [hW_agree_eq] at hm
      exact ⟨hm.1, hz_W'⟩
    · rintro ⟨hzZp', hzW'⟩
      have hm : z ∈ Z_p' ∩ W_agree := ⟨hzZp', (hW'_p_sub_n hzW').1⟩
      rw [← hW_agree_eq] at hm
      exact ⟨hm.1, hzW'.1⟩
  have hProp_Zp' : ∀ K ⊆ polydisc s_q, IsCompact K →
      IsCompact ((Z_p' ∩ W'_p) ∩ projFirst q ⁻¹' K) := by
    intro K hK_sq hK
    have heq : (Z_p' ∩ W'_p) ∩ projFirst q ⁻¹' K = repC ∩ projFirst q ⁻¹' K := by
      rw [← hrep_W'_eq]
      ext z
      exact ⟨fun ⟨⟨hz1, _⟩, hz2⟩ => ⟨hz1, hz2⟩, fun ⟨hz1, hz2⟩ => ⟨⟨hz1, hK_sq hz2⟩, hz2⟩⟩
    rw [heq]
    exact hProp_s0 K (hK_sq.trans (polydisc_mono hs_q_le)) hK
  have hDiff_open : IsOpen (polydisc s_q \ projFirst q '' (Z_p' ∩ W'_p)) :=
    isOpen_diff_projFirst_image_of_proper (isOpen_polydisc s_q) hProp_Zp'
  have hsq_sub_cov : polydisc s_q ⊆ polydisc r'_cov :=
    polydisc_mono fun i => (hs_q_le i).trans (min_le_left _ _)
  have hd_ne_sq : ∃ w' ∈ polydisc s_q, disc w' ≠ 0 :=
    Catlin.Standard.Holomorphic.differentiableOn_exists_ne_zero_of_open_subset
      (isOpen_polydisc r'_cov) (convex_polydisc r'_cov).isPreconnected hd_holo hd_ne
      (isOpen_polydisc s_q) ⟨0, zero_mem_polydisc hs_q_pos⟩ hsq_sub_cov
  have hdense_sq : polydisc s_q ⊆ closure {w' ∈ polydisc s_q | disc w' ≠ 0} :=
    (polydisc_nonvanishing_open_dense_connected hs_q_pos
      (hd_holo.mono hsq_sub_cov) hd_ne_sq).2.1
  have hreg_sub_img : {w' ∈ polydisc s_q | disc w' ≠ 0} ⊆ projFirst q '' (Z_p' ∩ W'_p) := by
    rintro w' ⟨hw'_sq, hdw'⟩
    obtain ⟨N, _, hw'N, _, g_cov, _, _, _, hrep_N⟩ :=
      hGraphs_cov w' (hsq_sub_cov hw'_sq) hdw'
    let l₀ : Fin μ := ⟨0, hμ_pos⟩
    let z := combineCoords w' (g_cov l₀ w')
    have hz_in : z ∈ repC ∩ cylinderSet N (polydisc r''_cov) := by
      rw [hrep_N]
      exact Set.mem_iUnion.mpr ⟨l₀, w', hw'N, rfl⟩
    have hz_pf : projFirst q z = w' := projFirst_combineCoords hqn w' (g_cov l₀ w')
    have hz_mem : z ∈ Z_p' ∩ W'_p := by
      rw [← hrep_W'_eq]
      exact ⟨hz_in.1, show projFirst q z ∈ polydisc s_q from hz_pf ▸ hw'_sq⟩
    exact ⟨z, hz_mem, hz_pf⟩
  have hcov_rot : Z_q_rot ∩ polydisc s_q ⊆ projFirst q '' (Z_p' ∩ W'_p) := by
    intro u ⟨_, hu_sq⟩
    by_contra hu_not
    have hu_diff : u ∈ polydisc s_q \ projFirst q '' (Z_p' ∩ W'_p) := ⟨hu_sq, hu_not⟩
    obtain ⟨w', hw'_diff, hw'_reg⟩ :=
      mem_closure_iff.mp (hdense_sq hu_sq) _ hDiff_open hu_diff
    exact hw'_diff.2 (hreg_sub_img hw'_reg)
  exact ⟨s_q, r''_p, hs_q_pos, fun j => ht_n_pos _,
    hW'_p_sub_n.trans Set.inter_subset_right, hsq_dom, hcov_rot⟩

private theorem prime_projFirst_eq_zeroLocus_middle {n q : ℕ} (hqn : q ≤ n) (hq_lt : q < n)
    {p' : Ideal (HoloGerm n)} (hp' : p'.IsPrime)
    {q_p' : Ideal (HoloGerm q)} (hqp'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom)
    (hqp'_prime : q_p'.IsPrime)
    (D_q' : PrimeParamData q_p') (hDq'_A : D_q'.A = ContinuousLinearEquiv.refl ℂ (Cn q))
    (hd0 : D_q'.q ≠ 0) (hdq : D_q'.q ≠ q)
    (hfin_dq :
      let _ : Algebra (HoloGerm D_q'.q) (HoloGerm q ⧸ q_p') :=
        ((Ideal.Quotient.mk q_p').comp (embedHoloGermUp D_q'.hq_le).toRingHom).toAlgebra
      Module.Finite (HoloGerm D_q'.q) (HoloGerm q ⧸ q_p'))
    {Z_p' : Set (Cn n)} (hZp' : SetGerm.ofSet Z_p' = idealZeroGerm p')
    (hIso' : idealZeroGerm p' ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)})
    {Z_q_rot : Set (Cn q)} (hZq_rot : SetGerm.ofSet Z_q_rot = idealZeroGerm q_p')
    {W_rot : Set (Cn n)} (hW_rot_o : IsOpen W_rot) (h0W_rot : (0 : Cn n) ∈ W_rot)
    {W_hdom : Set (Cn q)} (hW_hdom_o : IsOpen W_hdom) (h0W_hdom : (0 : Cn q) ∈ W_hdom) :
    ∃ (s_q : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ),
      (∀ i : Fin q, 0 < s_q i) ∧
      (∀ j : Fin (n - q), 0 < r''_p j) ∧
      cylinderSet (polydisc s_q) (polydisc r''_p) ⊆ W_rot ∧
      polydisc s_q ⊆ W_hdom ∧
      Z_q_rot ∩ polydisc s_q ⊆
        projFirst q '' (Z_p' ∩ cylinderSet (polydisc s_q) (polydisc r''_p)) := by
  classical
  have hDq'_p' : D_q'.p' = q_p' := by
    rw [PrimeParamData.p', hDq'_A, comap_comapCLEHoloGerm_refl]
  have hd_pos : 1 ≤ D_q'.q := Nat.pos_of_ne_zero hd0
  have hdq_lt : D_q'.q < q := lt_of_le_of_ne D_q'.hq_le hdq
  have hdn : D_q'.q ≤ n := D_q'.hq_le.trans hqn
  have hdn_lt : D_q'.q < n := lt_of_lt_of_le hdq_lt hqn
  have hinj_dn : Function.Injective
      ((Ideal.Quotient.mk p').comp (embedHoloGermUp hdn).toRingHom) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hm : embedHoloGermUp hdn g ∈ p' := Ideal.Quotient.eq_zero_iff_mem.mp hg
    rw [← embedHoloGermUp_comp D_q'.hq_le hqn g] at hm
    have hmq : embedHoloGermUp D_q'.hq_le g ∈ q_p' :=
      (congrArg (embedHoloGermUp D_q'.hq_le g ∈ ·) hqp'_eq.symm).mp hm
    have h0 : ((Ideal.Quotient.mk q_p').comp (embedHoloGermUp D_q'.hq_le).toRingHom) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmq
    apply D_q'.inj_base
    rw [map_zero]
    change Ideal.Quotient.mk D_q'.p' (embedHoloGermUp D_q'.hq_le g) = 0
    rwa [hDq'_p']
  have hfin_qn :
      let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p') :=
        ((Ideal.Quotient.mk p').comp (embedHoloGermUp hqn).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p') :=
    finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton hqn hp' hIso'
  have hfin_dn :
      let _ : Algebra (HoloGerm D_q'.q) (HoloGerm n ⧸ p') :=
        ((Ideal.Quotient.mk p').comp (embedHoloGermUp hdn).toRingHom).toAlgebra
      Module.Finite (HoloGerm D_q'.q) (HoloGerm n ⧸ p') :=
    module_finite_trans_embedHoloGermUp D_q'.hq_le hqn hqp'_eq hfin_dq hfin_qn
  obtain ⟨D_n, hDn_q, hDn_A⟩ :=
    exists_fixedProj_primeParamData hd_pos hdn_lt hp' hinj_dn hfin_dn
  have hCn_irred : (idealZeroGerm p').IsIrreducibleAnalyticGerm :=
    isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hp'
  have hCn_dim : (idealZeroGerm p').dimWithBot = (D_q'.q : WithBot ℕ) := by
    rw [dimWithBot_idealZeroGerm_of_primeParam hp' D_n, hDn_q]
  have hIso_n : idealZeroGerm p' ⊓ SetGerm.ofSet (coordKernelLq n D_q'.q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    rw [← hDn_q]
    exact idealZeroGerm_inter_coordKernelLq_of_primeParam_refl hp' D_n hDn_A
  obtain ⟨r'_n, r''_n, repC_n, μ_n, disc_n, hr'_n, hr''_n, _, hrep_n, hμ_n, hd_n_holo,
      hd_n_ne, hBdy_n, hProper_n, hFiber0_n, hGraphs_n⟩ :=
    prime_pure_cover_fixed_proj hd_pos hdn_lt hCn_irred hCn_dim
      (by simpa [hDn_q] using hIso_n)
  have hCq_irred : (idealZeroGerm q_p').IsIrreducibleAnalyticGerm :=
    isIrreducibleAnalyticGerm_idealZeroGerm_of_isPrime hqp'_prime
  have hCq_dim : (idealZeroGerm q_p').dimWithBot = (D_q'.q : WithBot ℕ) :=
    dimWithBot_idealZeroGerm_of_primeParam hqp'_prime D_q'
  have hIso_q : idealZeroGerm q_p' ⊓ SetGerm.ofSet (coordKernelLq q D_q'.q : Set (Cn q)) =
      SetGerm.ofSet {(0 : Cn q)} :=
    idealZeroGerm_inter_coordKernelLq_of_primeParam_refl hqp'_prime D_q' hDq'_A
  obtain ⟨_, _, repC_q, _, _, _, _, _, hrep_q, _, _, _, _, _, _, _⟩ :=
    prime_pure_cover_fixed_proj hd_pos hdq_lt hCq_irred hCq_dim hIso_q
  obtain ⟨ρ', hρ'_pos, hρ'_le, hLift⟩ :=
    symmetric_charpoly_lifts_roots_of_cover hqn hp' q_p' hqp'_eq hqp'_prime
      D_q' hd_pos hdq_lt hDq'_A D_n hDn_q hDn_A hr'_n hr''_n hrep_n hμ_n
      hd_n_holo hd_n_ne hBdy_n hProper_n hFiber0_n hGraphs_n
  let disc_n_germ : HoloGerm D_q'.q :=
    HoloGerm.ofHoloOn disc_n (isOpen_polydisc r'_n) (zero_mem_polydisc hr'_n) hd_n_holo
  have hdisc_ne : disc_n_germ ≠ 0 := by
    intro h0
    have hev0 : disc_n =ᶠ[𝓝 (0 : Cn D_q'.q)] 0 := by
      have h1 := (HoloGerm.repFn_eventuallyEq_ofHoloOn disc_n (isOpen_polydisc r'_n)
        (zero_mem_polydisc hr'_n) hd_n_holo).symm
      have h2 : disc_n_germ.repFn =ᶠ[𝓝 (0 : Cn D_q'.q)] 0 := by
        rw [← Filter.Germ.coe_eq, disc_n_germ.coe_repFn, h0]; rfl
      exact h1.trans h2
    have hzero := holo_eqOn_zero_of_convex (isOpen_polydisc r'_n) (convex_polydisc r'_n)
      hd_n_holo (zero_mem_polydisc hr'_n) hev0
    obtain ⟨w', hw', hne⟩ := hd_n_ne
    exact hne (hzero hw')
  let g_tot : HoloGerm D_q'.q := disc_n_germ * D_q'.δ
  have hg_tot_ne : g_tot ≠ 0 := mul_ne_zero hdisc_ne D_q'.hδ_ne
  obtain ⟨U₀_q, hU₀_qo, h0U₀_q, hDense_q⟩ :=
    dense_nonvanishing_pullback_on_irred_rep hqp'_prime D_q' hd_pos hdq_lt hDq'_A hrep_q hg_tot_ne
  have hrepC_q_Zq : (SetGerm.ofSet repC_q : SetGerm0 q) = SetGerm.ofSet Z_q_rot := by
    rw [hrep_q, hZq_rot]
  rw [SetGerm.ofSet_eq_iff_nhd] at hrepC_q_Zq
  obtain ⟨W_agree_q, hW_agree_qo, h0W_agree_q, hW_agree_q_eq⟩ := hrepC_q_Zq
  have hrepC_n_Zp' : (SetGerm.ofSet repC_n : SetGerm0 n) = SetGerm.ofSet Z_p' := by
    rw [hrep_n, hZp']
  rw [SetGerm.ofSet_eq_iff_nhd] at hrepC_n_Zp'
  obtain ⟨W_agree_n, hW_agree_no, h0W_agree_n, hW_agree_n_eq⟩ := hrepC_n_Zp'
  have hNoeth_q : IsNoetherianRing (HoloGerm q) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm q
  obtain ⟨M_q, g_q, hg_q_span⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing q_p')
  have hrepq_gen : (SetGerm.ofSet repC_q : SetGerm0 q) =
      SetGerm.ofSet {u : Cn q | ∀ i : Fin M_q, (g_q i).repFn u = 0} := by
    rw [hrep_q, hg_q_span, idealZeroGerm_span, genZeroGerm]
  rw [SetGerm.ofSet_eq_iff_nhd] at hrepq_gen
  obtain ⟨W_repq, hW_repqo, h0W_repq, hW_repq_eq⟩ := hrepq_gen
  have hev_map_q : ∀ᶠ z in 𝓝 (0 : Cn n),
      projFirst q z ∈ W_repq ∧
      ∀ i : Fin M_q, z ∈ Z_p' → (g_q i).repFn (projFirst q z) = 0 := by
    have hvan_p' : p' = vanishingIdeal (SetGerm.ofSet Z_p') := by
      rw [hZp', vanishingIdeal_idealZeroGerm_of_isPrime hp']
    have hi_ev : ∀ i ∈ Finset.univ, ∀ᶠ z in 𝓝 (0 : Cn n),
        z ∈ Z_p' → (g_q i).repFn (projFirst q z) = 0 := fun i _ => by
      have hmem : embedHoloGermUp hqn (g_q i) ∈ vanishingIdeal (SetGerm.ofSet Z_p') := by
        have hm : g_q i ∈ p'.comap (embedHoloGermUp hqn).toRingHom := by
          rw [← hqp'_eq, hg_q_span]
          exact Ideal.subset_span ⟨i, rfl⟩
        have hm' : embedHoloGermUp hqn (g_q i) ∈ p' := hm
        rwa [hvan_p'] at hm'
      rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
      have hemb := repFn_eventually_embedUp hqn (g_q i)
      filter_upwards [hmem, hemb] with z hzmem hze hzZ
      rw [← hze]
      exact hzmem hzZ
    have ht_q : Filter.Tendsto (projFirst q (n := n)) (𝓝 (0 : Cn n)) (𝓝 (0 : Cn q)) := by
      simpa using (projFirst q (n := n)).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto
    filter_upwards [ht_q.eventually (hW_repqo.mem_nhds h0W_repq),
      (Filter.eventually_all_finset _).mpr hi_ev] with z hz1 hz2
    exact ⟨hz1, fun i => hz2 i (Finset.mem_univ i)⟩
  obtain ⟨W_map_q, hW_map_q_sub, hW_map_qo, h0W_map_q⟩ := mem_nhds_iff.mp hev_map_q
  have hvan_qp' : q_p' = vanishingIdeal (SetGerm.ofSet repC_q) := by
    rw [hrep_q, vanishingIdeal_idealZeroGerm_of_isPrime hqp'_prime]
  have hev_prim_q : ∀ᶠ u in 𝓝 (0 : Cn q),
      u ∈ repC_q → (polyEvalAt D_q'.P_prim (projFirst D_q'.q u)).eval (D_q'.ξ.repFn u) = 0 := by
    have hmem : evalPolyHoloGerm D_q'.hq_le D_q'.ξ D_q'.P_prim ∈
        vanishingIdeal (SetGerm.ofSet repC_q) := by
      have hm : evalPolyHoloGerm D_q'.hq_le D_q'.ξ D_q'.P_prim ∈ q_p' :=
        (congrArg (evalPolyHoloGerm D_q'.hq_le D_q'.ξ D_q'.P_prim ∈ ·) hDq'_p').mp
          D_q'.hP_prim_mem
      exact (congrArg (evalPolyHoloGerm D_q'.hq_le D_q'.ξ D_q'.P_prim ∈ ·) hvan_qp').mp hm
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_evalPolyHoloGerm D_q'.hq_le D_q'.ξ D_q'.P_prim
    filter_upwards [hmem, hev] with u hzmem hzev hurep
    rw [← hzev]
    exact hzmem hurep
  have hev_Q_q : ∀ᶠ u in 𝓝 (0 : Cn q), ∀ j : Fin (q - D_q'.q),
      u ∈ repC_q →
        D_q'.δ.repFn (projFirst D_q'.q u) * projRest D_q'.q u j -
          (polyEvalAt (D_q'.Q_coord j) (projFirst D_q'.q u)).eval (D_q'.ξ.repFn u) = 0 := by
    rw [Filter.eventually_all]
    intro j
    let F_j : HoloGerm q := embedHoloGermUp D_q'.hq_le D_q'.δ *
        coordGerm q ⟨D_q'.q + j.val, by have := j.isLt; omega⟩ -
      evalPolyHoloGerm D_q'.hq_le D_q'.ξ (D_q'.Q_coord j)
    have hmem : F_j ∈ vanishingIdeal (SetGerm.ofSet repC_q) := by
      have hm : F_j ∈ q_p' :=
        (congrArg (F_j ∈ ·) hDq'_p').mp (D_q'.hQ_coord_mem j)
      exact (congrArg (F_j ∈ ·) hvan_qp').mp hm
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hsub := repFn_eventually_sub
      (embedHoloGermUp D_q'.hq_le D_q'.δ *
        coordGerm q ⟨D_q'.q + j.val, by have := j.isLt; omega⟩)
      (evalPolyHoloGerm D_q'.hq_le D_q'.ξ (D_q'.Q_coord j))
    have hmul := repFn_eventually_mul (embedHoloGermUp D_q'.hq_le D_q'.δ)
      (coordGerm q ⟨D_q'.q + j.val, by have := j.isLt; omega⟩)
    have hemb := repFn_eventually_embedUp D_q'.hq_le D_q'.δ
    have hc := repFn_eventually_coord (n := q) ⟨D_q'.q + j.val, by have := j.isLt; omega⟩
    have hev_Q := repFn_eventually_evalPolyHoloGerm D_q'.hq_le D_q'.ξ (D_q'.Q_coord j)
    filter_upwards [hmem, hsub, hmul, hemb, hc, hev_Q] with u h1 h2 h3 h4 h5 h6 hurep
    have hval := h1 hurep
    rw [h2, h3, h4, h5, h6] at hval
    exact hval
  obtain ⟨W_prim_q, hW_prim_q_sub, hW_prim_qo, h0W_prim_q⟩ := mem_nhds_iff.mp hev_prim_q
  obtain ⟨W_Q_q, hW_Q_q_sub, hW_Q_qo, h0W_Q_q⟩ := mem_nhds_iff.mp hev_Q_q
  let W_q_all : Set (Cn q) :=
    W_agree_q ∩ W_repq ∩ W_prim_q ∩ W_Q_q ∩ U₀_q ∩ W_hdom
  have hW_q_all_o : IsOpen W_q_all :=
    ((((hW_agree_qo.inter hW_repqo).inter hW_prim_qo).inter hW_Q_qo).inter hU₀_qo).inter
      hW_hdom_o
  have h0W_q_all : (0 : Cn q) ∈ W_q_all :=
    ⟨⟨⟨⟨⟨h0W_agree_q, h0W_repq⟩, h0W_prim_q⟩, h0W_Q_q⟩, h0U₀_q⟩, h0W_hdom⟩
  let W_n_all : Set (Cn n) := W_rot ∩ W_agree_n ∩ W_map_q
  have hW_n_all_o : IsOpen W_n_all := (hW_rot_o.inter hW_agree_no).inter hW_map_qo
  have h0W_n_all : (0 : Cn n) ∈ W_n_all := ⟨⟨h0W_rot, h0W_agree_n⟩, h0W_map_q⟩
  have hev_gtot : ∀ᶠ w_d in 𝓝 (0 : Cn D_q'.q),
      w_d ∈ g_tot.repDom ∧ w_d ∈ polydisc ρ' ∧
      g_tot.repFn w_d = disc_n w_d * D_q'.δ.repFn w_d := by
    have hmul := repFn_eventually_mul disc_n_germ D_q'.δ
    have hdisc := HoloGerm.repFn_eventuallyEq_ofHoloOn disc_n (isOpen_polydisc r'_n)
      (zero_mem_polydisc hr'_n) hd_n_holo
    filter_upwards [g_tot.isOpen_repDom.mem_nhds g_tot.zero_mem_repDom,
      (isOpen_polydisc ρ').mem_nhds (zero_mem_polydisc hρ'_pos), hmul, hdisc] with
      w_d h1 h2 h3 h4
    exact ⟨h1, h2, by rw [h3, h4]⟩
  obtain ⟨W_gtot, hW_gtot_sub, hW_gtoto, h0W_gtot⟩ := mem_nhds_iff.mp hev_gtot
  obtain ⟨r'_gtot, hr'_gtot_pos, hr'_gtot_sub⟩ :=
    exists_polydisc_subset_open_zero hW_gtoto h0W_gtot
  obtain ⟨t_n, ht_n_pos, ht_n_sub⟩ := exists_polydisc_subset_open_zero hW_n_all_o h0W_n_all
  let t_q : Fin q → ℝ := fun i => t_n ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
  let r''_p : Fin (n - q) → ℝ := fun j => t_n ⟨q + j.val, by have := j.isLt; omega⟩
  have hcyl_tn : cylinderSet (polydisc t_q) (polydisc r''_p) = polydisc t_n := by
    rw [cylinderSet_polydisc_eq_polydisc hqn t_q r''_p]
    congr 1; ext k; split_ifs with hk
    · rfl
    · change t_n ⟨q + (k.val - q), _⟩ = t_n k
      have hidx : (⟨q + (k.val - q), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
      rw [hidx]
  obtain ⟨u_q, hu_q_pos, hu_q_sub⟩ := exists_polydisc_subset_open_zero hW_q_all_o h0W_q_all
  let s_q0 : Fin q → ℝ := fun i => min (t_q i) (u_q i)
  have hs_q0_pos : ∀ i : Fin q, 0 < s_q0 i := fun i => lt_min (ht_n_pos _) (hu_q_pos i)
  let r'_s0 : Fin D_q'.q → ℝ := fun i =>
    min (s_q0 ⟨i.val, lt_of_lt_of_le i.isLt D_q'.hq_le⟩) (r'_gtot i)
  let r''_s : Fin (q - D_q'.q) → ℝ := fun j => s_q0 ⟨D_q'.q + j.val, by have := j.isLt; omega⟩
  have hr'_s0_pos : ∀ i : Fin D_q'.q, 0 < r'_s0 i := fun i =>
    lt_min (hs_q0_pos _) (hr'_gtot_pos i)
  have hr''_s_pos : ∀ j : Fin (q - D_q'.q), 0 < r''_s j := fun j => hs_q0_pos _
  have hProp_rn : ∀ K ⊆ polydisc r'_n, IsCompact K →
      IsCompact (repC_n ∩ projFirst D_q'.q ⁻¹' K) := by
    intro K hKU hK
    let K_sub : Set (polydisc r'_n) := Subtype.val ⁻¹' K
    have hK_sub_cpt : IsCompact K_sub := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' K_sub = K := by
        ext u
        simp only [K_sub, Set.mem_image, Set.mem_preimage, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hKU hu, hu⟩⟩
      rwa [himg]
    have hpre_cpt := hProper_n.isCompact_preimage hK_sub_cpt
    have himg_cpt : IsCompact (Subtype.val ''
        ((fun x : {z ∈ repC_n | projFirst D_q'.q z ∈ polydisc r'_n} =>
          (⟨projFirst D_q'.q x.1, x.2.2⟩ : polydisc r'_n)) ⁻¹' K_sub)) :=
      hpre_cpt.image continuous_subtype_val
    have heq_img : Subtype.val ''
        ((fun x : {z ∈ repC_n | projFirst D_q'.q z ∈ polydisc r'_n} =>
          (⟨projFirst D_q'.q x.1, x.2.2⟩ : polydisc r'_n)) ⁻¹' K_sub) =
        repC_n ∩ projFirst D_q'.q ⁻¹' K := by
      ext z
      simp only [K_sub, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hz, _⟩, hzK⟩ => ⟨hz, hzK⟩, fun ⟨hz, hzK⟩ => ⟨⟨hz, hKU hzK⟩, hzK⟩⟩
    rwa [heq_img] at himg_cpt
  have hr'_s0_sub_rn : polydisc r'_s0 ⊆ polydisc r'_n := fun w_d hw =>
    hρ'_le |> fun hle => (polydisc_mono hle)
      ((hW_gtot_sub (hr'_gtot_sub (polydisc_mono (fun i => min_le_right _ _) hw))).2.1)
  have hProp_rs0 : ∀ K ⊆ polydisc r'_s0, IsCompact K →
      IsCompact (repC_n ∩ projFirst D_q'.q ⁻¹' K) := fun K hK =>
    hProp_rn K (hK.trans hr'_s0_sub_rn)
  let S_cyl : Set (Cn n) := cylinderSet (polydisc s_q0) (polydisc r''_p)
  have hS_cyl_o : IsOpen S_cyl :=
    isOpen_cylinderSet (isOpen_polydisc s_q0) (isOpen_polydisc r''_p)
  have hFib0_S : repC_n ∩ projFirst D_q'.q ⁻¹' {(0 : Cn D_q'.q)} ⊆ S_cyl := by
    have h1 : repC_n ∩ projFirst D_q'.q ⁻¹' {(0 : Cn D_q'.q)} = {(0 : Cn n)} := hFiber0_n
    rw [h1, Set.singleton_subset_iff]
    exact ⟨by simpa [map_zero] using zero_mem_polydisc hs_q0_pos,
      by simpa [map_zero] using zero_mem_polydisc (fun j => ht_n_pos _)⟩
  obtain ⟨r'_s, hr'_s_pos, hr'_s_le, hpre_cov⟩ :=
    exists_polydisc_zero_preimage_subset_of_proper hr'_s0_pos hProp_rs0 hS_cyl_o hFib0_S
  let s_q : Fin q → ℝ := fun k =>
    if hk : k.val < D_q'.q then r'_s ⟨k.val, hk⟩ else r''_s ⟨k.val - D_q'.q, by omega⟩
  have hs_q_pos : ∀ k : Fin q, 0 < s_q k := fun k => by
    dsimp only [s_q]; split_ifs
    · exact hr'_s_pos _
    · exact hr''_s_pos _
  have hsq_eq : cylinderSet (polydisc r'_s) (polydisc r''_s) = polydisc s_q :=
    cylinderSet_polydisc_eq_polydisc D_q'.hq_le r'_s r''_s
  have hs_q_le_sq0 : ∀ k : Fin q, s_q k ≤ s_q0 k := fun k => by
    dsimp only [s_q]; split_ifs with hk
    · exact (hr'_s_le ⟨k.val, hk⟩).trans (min_le_left _ _)
    · dsimp only [r''_s]
      have hk_eq : (⟨D_q'.q + (k.val - D_q'.q), by omega⟩ : Fin q) = k :=
        Fin.ext (by dsimp only; omega)
      rw [hk_eq]
  have hsq_sub_Wall : polydisc s_q ⊆ W_q_all := fun w hw =>
    hu_q_sub (polydisc_mono (fun i => (hs_q_le_sq0 i).trans (min_le_right _ _)) hw)
  let W'_p : Set (Cn n) := cylinderSet (polydisc s_q) (polydisc r''_p)
  have hW'_p_sub_cyl : W'_p ⊆ cylinderSet (polydisc t_q) (polydisc r''_p) := fun z ⟨hz1, hz2⟩ =>
    ⟨polydisc_mono (fun i => (hs_q_le_sq0 i).trans (min_le_left _ _)) hz1, hz2⟩
  have hW'_p_sub_n : W'_p ⊆ W_n_all := hW'_p_sub_cyl.trans (hcyl_tn ▸ ht_n_sub)
  have hrep_W'_eq : repC_n ∩ projFirst D_q'.q ⁻¹' polydisc r'_s = Z_p' ∩ W'_p := by
    ext z
    constructor
    · rintro ⟨hzrep, hz_d⟩
      have hz_cyl : z ∈ S_cyl := hpre_cov ⟨hzrep, hz_d⟩
      have hz_sq : projFirst q z ∈ polydisc s_q := by
        rw [← hsq_eq]
        refine ⟨?_, fun j => ?_⟩
        · rw [projFirst_projFirst_of_le D_q'.hq_le z]
          exact hz_d
        · have heq_coord : projRest D_q'.q (projFirst q z) j =
              projFirst q z ⟨D_q'.q + j.val, by omega⟩ := rfl
          rw [heq_coord]
          exact hz_cyl.1 ⟨D_q'.q + j.val, by omega⟩
      have hz_W' : z ∈ W'_p := ⟨hz_sq, hz_cyl.2⟩
      have hm : z ∈ repC_n ∩ W_agree_n := ⟨hzrep, (hW'_p_sub_n hz_W').1.2⟩
      rw [hW_agree_n_eq] at hm
      exact ⟨hm.1, hz_W'⟩
    · rintro ⟨hzZp', hzW'⟩
      have hm : z ∈ Z_p' ∩ W_agree_n := ⟨hzZp', (hW'_p_sub_n hzW').1.2⟩
      rw [← hW_agree_n_eq] at hm
      have hz_sq : projFirst q z ∈ cylinderSet (polydisc r'_s) (polydisc r''_s) := by
        rw [hsq_eq]; exact hzW'.1
      refine ⟨hm.1, ?_⟩
      change projFirst D_q'.q z ∈ polydisc r'_s
      rw [← projFirst_projFirst_of_le D_q'.hq_le z]
      exact hz_sq.1
  have hProp_Zp' : ∀ K ⊆ polydisc s_q, IsCompact K →
      IsCompact ((Z_p' ∩ W'_p) ∩ projFirst q ⁻¹' K) := by
    intro K hK_sq hK
    let K_d : Set (Cn D_q'.q) := projFirst D_q'.q '' K
    have hK_d_cpt : IsCompact K_d := hK.image (projFirst D_q'.q).continuous
    have hK_d_sub : K_d ⊆ polydisc r'_s := by
      rintro _ ⟨u, huK, rfl⟩
      have hu_cyl : u ∈ cylinderSet (polydisc r'_s) (polydisc r''_s) := by
        rw [hsq_eq]; exact hK_sq huK
      exact hu_cyl.1
    have hK_d_rn : K_d ⊆ polydisc r'_n :=
      hK_d_sub.trans ((polydisc_mono fun i => (hr'_s_le i).trans (min_le_right _ _)).trans
        (fun _ hw => (polydisc_mono hρ'_le) ((hW_gtot_sub (hr'_gtot_sub hw)).2.1)))
    have hcpt_d : IsCompact (repC_n ∩ projFirst D_q'.q ⁻¹' K_d) :=
      hProp_rn K_d hK_d_rn hK_d_cpt
    have hcl_pre : IsClosed (projFirst q (n := n) ⁻¹' K) :=
      hK.isClosed.preimage (projFirst q (n := n)).continuous
    have heq_set : (Z_p' ∩ W'_p) ∩ projFirst q ⁻¹' K =
        (repC_n ∩ projFirst D_q'.q ⁻¹' K_d) ∩ projFirst q ⁻¹' K := by
      ext z
      constructor
      · rintro ⟨hz_mem, hzK⟩
        have hz_rep : z ∈ repC_n ∩ projFirst D_q'.q ⁻¹' polydisc r'_s := by
          rw [hrep_W'_eq]; exact hz_mem
        refine ⟨⟨hz_rep.1, ?_⟩, hzK⟩
        change projFirst D_q'.q z ∈ projFirst D_q'.q '' K
        rw [← projFirst_projFirst_of_le D_q'.hq_le z]
        exact ⟨projFirst q z, hzK, rfl⟩
      · rintro ⟨⟨hzrep, hz_Kd⟩, hzK⟩
        refine ⟨?_, hzK⟩
        rw [← hrep_W'_eq]
        exact ⟨hzrep, hK_d_sub hz_Kd⟩
    rw [heq_set]
    exact hcpt_d.inter_right hcl_pre
  have hDiff_open : IsOpen (polydisc s_q \ projFirst q '' (Z_p' ∩ W'_p)) :=
    isOpen_diff_projFirst_image_of_proper (isOpen_polydisc s_q) hProp_Zp'
  have hrs_sub_gtot : polydisc r'_s ⊆ polydisc r'_gtot :=
    polydisc_mono fun i => (hr'_s_le i).trans (min_le_right _ _)
  have hcov_rot : Z_q_rot ∩ polydisc s_q ⊆ projFirst q '' (Z_p' ∩ W'_p) := by
    intro u ⟨huZ, hu_sq⟩
    have hu_all := hsq_sub_Wall hu_sq
    have hu_repq : u ∈ repC_q := by
      have hm : u ∈ Z_q_rot ∩ W_agree_q := ⟨huZ, hu_all.1.1.1.1.1⟩
      rw [← hW_agree_q_eq] at hm
      exact hm.1
    have hcl := hDense_q (polydisc s_q) (isOpen_polydisc s_q)
      (zero_mem_polydisc hs_q_pos)
      (fun w hw => (hsq_sub_Wall hw).1.2) ⟨hu_repq, hu_sq⟩
    by_contra hu_not
    have hu_diff : u ∈ polydisc s_q \ projFirst q '' (Z_p' ∩ W'_p) := ⟨hu_sq, hu_not⟩
    obtain ⟨v, hv_diff, ⟨hv_repq, hv_sq⟩, _, hv_gtot_ne⟩ :=
      mem_closure_iff.mp hcl _ hDiff_open hu_diff
    have hv_all := hsq_sub_Wall hv_sq
    let w_d : Cn D_q'.q := projFirst D_q'.q v
    have hw_d_rs : w_d ∈ polydisc r'_s := by
      have hv_cyl : v ∈ cylinderSet (polydisc r'_s) (polydisc r''_s) := by
        rw [hsq_eq]; exact hv_sq
      exact hv_cyl.1
    have hw_d_gtot := hW_gtot_sub (hr'_gtot_sub (hrs_sub_gtot hw_d_rs))
    have hgtot_eq : g_tot.repFn w_d = disc_n w_d * D_q'.δ.repFn w_d := hw_d_gtot.2.2
    rw [hgtot_eq] at hv_gtot_ne
    have hdisc_w_ne : disc_n w_d ≠ 0 := left_ne_zero_of_mul hv_gtot_ne
    have hδ_w_ne : D_q'.δ.repFn w_d ≠ 0 := right_ne_zero_of_mul hv_gtot_ne
    have hv_prim : (polyEvalAt D_q'.P_prim w_d).eval (D_q'.ξ.repFn v) = 0 :=
      hW_prim_q_sub hv_all.1.1.1.2 hv_repq
    obtain ⟨z, hz_repn, hz_d, hz_xi⟩ :=
      hLift w_d hw_d_gtot.2.1 hdisc_w_ne (D_q'.ξ.repFn v) hv_prim
    have hz_W' : z ∈ Z_p' ∩ W'_p := by
      rw [← hrep_W'_eq]
      exact ⟨hz_repn, show projFirst D_q'.q z ∈ polydisc r'_s from hz_d ▸ hw_d_rs⟩
    have hz_n_all := hW'_p_sub_n hz_W'.2
    let u' : Cn q := projFirst q z
    have hu'_sq : u' ∈ polydisc s_q := hz_W'.2.1
    have hu'_all := hsq_sub_Wall hu'_sq
    have hu'_repq : u' ∈ repC_q := by
      have hmap := hW_map_q_sub hz_n_all.2
      have hm : u' ∈ {w : Cn q | ∀ i : Fin M_q, (g_q i).repFn w = 0} ∩ W_repq :=
        ⟨fun i => hmap.2 i hz_W'.1, hmap.1⟩
      rw [← hW_repq_eq] at hm
      exact hm.1
    have hu'_d : projFirst D_q'.q u' = w_d := by
      dsimp only [u']
      rw [projFirst_projFirst_of_le D_q'.hq_le z, hz_d]
    have hu'_eq_v : u' = v := by
      rw [← combineCoords_proj (q := D_q'.q) u', ← combineCoords_proj (q := D_q'.q) v, hu'_d]
      congr 1
      apply Cn.ext
      intro j
      have hQu' := hW_Q_q_sub hu'_all.1.1.2 j hu'_repq
      have hQv := hW_Q_q_sub hv_all.1.1.2 j hv_repq
      rw [hu'_d, hz_xi] at hQu'
      change D_q'.δ.repFn w_d * projRest D_q'.q u' j -
          (polyEvalAt (D_q'.Q_coord j) w_d).eval (D_q'.ξ.repFn v) = 0 at hQu'
      change D_q'.δ.repFn w_d * projRest D_q'.q v j -
          (polyEvalAt (D_q'.Q_coord j) w_d).eval (D_q'.ξ.repFn v) = 0 at hQv
      exact mul_left_cancel₀ hδ_w_ne (by linear_combination hQu' - hQv)
    exact hv_diff.2 ⟨z, hz_W', hu'_eq_v⟩
  have hsq_dom : polydisc s_q ⊆ W_hdom := fun w hw => (hsq_sub_Wall hw).2
  exact ⟨s_q, r''_p, hs_q_pos, fun j => ht_n_pos _,
    hW'_p_sub_n.trans (fun z hz => hz.1.1), hsq_dom, hcov_rot⟩

/-- For a prime ideal `p` with `Z(p) ⊓ L_q = {0}`, a small polydisc cylinder neighbourhood in
`W₀` projects onto the exact zero locus of finite generators `h` of `q_p = p ∩ O_q`. -/
theorem prime_projFirst_image_eq_zeroLocus {n q : ℕ} (hqn : q ≤ n)
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (hIso : idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)})
    {W₀ Z_p : Set (Cn n)} (hW₀ : IsOpen W₀) (h0W₀ : (0 : Cn n) ∈ W₀)
    (hZp : SetGerm.ofSet Z_p = idealZeroGerm p) :
    let q_p : Ideal (HoloGerm q) := p.comap (embedHoloGermUp hqn).toRingHom
    ∃ (r'_p : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ)
      (k_q : ℕ) (h : Fin k_q → HoloGerm q),
      (∀ i : Fin q, 0 < r'_p i) ∧
      (∀ j : Fin (n - q), 0 < r''_p j) ∧
      cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W₀ ∧
      q_p = Ideal.span (Set.range h) ∧
      (∀ l : Fin k_q, polydisc r'_p ⊆ (h l).repDom) ∧
      projFirst q '' (Z_p ∩ cylinderSet (polydisc r'_p) (polydisc r''_p)) =
        {w ∈ polydisc r'_p | ∀ l : Fin k_q, (h l).repFn w = 0} := by
  classical
  dsimp only
  let q_p : Ideal (HoloGerm q) := p.comap (embedHoloGermUp hqn).toRingHom
  have hNoeth_q : IsNoetherianRing (HoloGerm q) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm q
  obtain ⟨k_q, h, hh_span⟩ := exists_fin_span_of_fg (Ideal.fg_of_isNoetherianRing q_p)
  have hvan_p : p = vanishingIdeal (SetGerm.ofSet Z_p) := by
    rw [hZp, vanishingIdeal_idealZeroGerm_of_isPrime hp]
  have hev_sub : ∀ᶠ z in 𝓝 (0 : Cn n),
      z ∈ W₀ ∧
      ∀ l : Fin k_q, z ∈ Z_p → (h l).repFn (projFirst q z) = 0 := by
    have hl_ev : ∀ l ∈ Finset.univ, ∀ᶠ z in 𝓝 (0 : Cn n),
        z ∈ Z_p → (h l).repFn (projFirst q z) = 0 := fun l _ => by
      have hmem : embedHoloGermUp hqn (h l) ∈ vanishingIdeal (SetGerm.ofSet Z_p) := by
        rw [← hvan_p]
        have hhl : h l ∈ q_p := by rw [hh_span]; exact Ideal.subset_span ⟨l, rfl⟩
        exact hhl
      rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
      have hemb := repFn_eventually_embedUp hqn (h l)
      filter_upwards [hmem, hemb] with z hzmem hze hzZ
      rw [← hze]
      exact hzmem hzZ
    filter_upwards [hW₀.mem_nhds h0W₀, (Filter.eventually_all_finset _).mpr hl_ev] with z hz1 hz2
    exact ⟨hz1, fun l => hz2 l (Finset.mem_univ l)⟩
  obtain ⟨W_sub, hW_sub_sub, hW_sub_o, h0W_sub⟩ := mem_nhds_iff.mp hev_sub
  have hsub_incl : ∀ (r'_p : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ),
      cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W_sub →
      projFirst q '' (Z_p ∩ cylinderSet (polydisc r'_p) (polydisc r''_p)) ⊆
        {w ∈ polydisc r'_p | ∀ l : Fin k_q, (h l).repFn w = 0} := by
    intro r'_p r''_p hcyl_sub
    rintro _ ⟨z, ⟨hzZ, hzw, hzr⟩, rfl⟩
    refine ⟨hzw, fun l => (hW_sub_sub (hcyl_sub ⟨hzw, hzr⟩)).2 l hzZ⟩
  have h0_Zp : (0 : Cn n) ∈ Z_p := by
    have hne : idealZeroGerm p ≠ ⊥ := (idealZeroGerm_eq_bot_iff p).not.mpr hp.ne_top
    have hm := mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p) hne
    rw [← hZp] at hm
    exact SetGerm.le_memBase hm (by simp)
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨r_n, hr_n, hr_n_sub⟩ := exists_polydisc_subset_open_zero hW_sub_o h0W_sub
    let r'_p : Fin 0 → ℝ := Fin.elim0
    let r''_p : Fin (n - 0) → ℝ := fun j => r_n ⟨j.val, by have := j.isLt; omega⟩
    have hcyl_eq : cylinderSet (polydisc r'_p) (polydisc r''_p) = polydisc r_n := by
      ext z
      simp only [cylinderSet, Set.mem_ofPred_eq, polydisc]
      constructor
      · rintro ⟨_, h2⟩ k
        have hk := h2 ⟨k.val, by omega⟩
        have hidx : (⟨0 + k.val, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
        change ‖z ⟨0 + k.val, _⟩‖ < r_n ⟨k.val, _⟩ at hk
        rwa [hidx] at hk
      · intro hz
        refine ⟨fun i => Fin.elim0 i, fun j => ?_⟩
        have hidx : (⟨0 + j.val, by omega⟩ : Fin n) = ⟨j.val, by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        change ‖z ⟨0 + j.val, _⟩‖ < r_n ⟨j.val, _⟩
        rw [hidx]
        exact hz ⟨j.val, by have := j.isLt; omega⟩
    have hcyl_sub : cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W_sub := by
      rw [hcyl_eq]; exact hr_n_sub
    have hdom_h : ∀ l : Fin k_q, polydisc r'_p ⊆ (h l).repDom := fun l w _ => by
      have hw0 : w = 0 := Subsingleton.elim w 0
      rw [hw0]
      exact (h l).zero_mem_repDom
    refine ⟨r'_p, r''_p, k_q, h, fun i => Fin.elim0 i, fun j => hr_n _,
      hcyl_sub.trans (fun z hz => (hW_sub_sub hz).1), hh_span, hdom_h, ?_⟩
    apply Set.Subset.antisymm (hsub_incl r'_p r''_p hcyl_sub)
    intro w _
    have hw0 : w = 0 := Subsingleton.elim w 0
    subst hw0
    refine ⟨0, ⟨h0_Zp, ?_⟩, map_zero _⟩
    simp only [cylinderSet, Set.mem_ofPred_eq, map_zero]
    exact ⟨zero_mem_polydisc (fun i => Fin.elim0 i), zero_mem_polydisc (fun j => hr_n _)⟩
  · by_cases hqn_eq : q = n
    · subst hqn_eq
      have hqp_eq_p : q_p = p := by
        ext g
        simp only [q_p, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          embedHoloGermUp_self]
      have hZ_eq_gen : (SetGerm.ofSet Z_p : SetGerm0 q) =
          SetGerm.ofSet {w : Cn q | ∀ l : Fin k_q, (h l).repFn w = 0} := by
        rw [hZp, ← hqp_eq_p, hh_span, idealZeroGerm_span, genZeroGerm]
      rw [SetGerm.ofSet_eq_iff_nhd] at hZ_eq_gen
      obtain ⟨W_eq, hW_eqo, h0W_eq, hW_eq⟩ := hZ_eq_gen
      have hev_all : (W_sub ∩ W_eq ∩ ⋂ l : Fin k_q, (h l).repDom) ∈ 𝓝 (0 : Cn q) :=
        Filter.inter_mem (Filter.inter_mem (hW_sub_o.mem_nhds h0W_sub) (hW_eqo.mem_nhds h0W_eq))
          (Filter.iInter_mem.mpr fun l => (h l).isOpen_repDom.mem_nhds (h l).zero_mem_repDom)
      obtain ⟨W_all, hW_all_sub, hW_allo, h0W_all⟩ := mem_nhds_iff.mp hev_all
      obtain ⟨r'_p, hr'_pos, hr'_sub⟩ := exists_polydisc_subset_open_zero hW_allo h0W_all
      let r''_p : Fin (q - q) → ℝ := fun _ => 1
      have hcyl_eq : cylinderSet (polydisc r'_p) (polydisc r''_p) = polydisc r'_p :=
        cylinderSet_eq_polydisc_of_eq r'_p r''_p
      have hcyl_sub : cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W_sub := by
        rw [hcyl_eq]
        exact hr'_sub.trans fun z hz => (hW_all_sub hz).1.1
      refine ⟨r'_p, r''_p, k_q, h, hr'_pos, fun j => zero_lt_one,
        hcyl_sub.trans (fun z hz => (hW_sub_sub hz).1), hh_span,
        fun l w hw => Set.mem_iInter.mp (hW_all_sub (hr'_sub hw)).2 l, ?_⟩
      apply Set.Subset.antisymm (hsub_incl r'_p r''_p hcyl_sub)
      intro w ⟨hw_poly, hw_h⟩
      have hw_all := hW_all_sub (hr'_sub hw_poly)
      have hw_Z : w ∈ Z_p := by
        have hm : w ∈ {z : Cn q | ∀ l : Fin k_q, (h l).repFn z = 0} ∩ W_eq := ⟨hw_h, hw_all.1.2⟩
        rw [← hW_eq] at hm
        exact hm.1
      refine ⟨w, ⟨hw_Z, ?_⟩, projFirst_self w⟩
      rw [hcyl_eq]
      exact hw_poly
    · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hq_lt : q < n := lt_of_le_of_ne hqn hqn_eq
      have hq_p_prime : q_p.IsPrime := hp.comap _
      obtain ⟨D_q⟩ := prime_ideal_parametrization hq_p_prime
      let A_q : Cn q ≃L[ℂ] Cn q := D_q.A
      let A_n : Cn n ≃L[ℂ] Cn n := blockCLE hqn A_q
      let p' : Ideal (HoloGerm n) := p.comap (comapCLEHoloGerm A_n).toRingHom
      let q_p' : Ideal (HoloGerm q) := D_q.p'
      have hp' : p'.IsPrime := hp.comap _
      have hqp'_eq : q_p' = p'.comap (embedHoloGermUp hqn).toRingHom :=
        (comap_blockCLE_embedHoloGermUp hqn A_q p).symm
      have hqp'_prime : q_p'.IsPrime := hq_p_prime.comap _
      let D_q' : PrimeParamData q_p' :=
        { q := D_q.q
          hq_le := D_q.hq_le
          A := ContinuousLinearEquiv.refl ℂ (Cn q)
          inj_base := by rw [comap_comapCLEHoloGerm_refl]; exact D_q.inj_base
          finite_base := by dsimp only; rw [comap_comapCLEHoloGerm_refl]; exact D_q.finite_base
          P_coord := D_q.P_coord
          hP_coord_dist := D_q.hP_coord_dist
          hP_coord_mem := fun j => by rw [comap_comapCLEHoloGerm_refl]; exact D_q.hP_coord_mem j
          c_prim := D_q.c_prim
          P_prim := D_q.P_prim
          hP_prim_dist := D_q.hP_prim_dist
          hP_prim_deg := D_q.hP_prim_deg
          hP_prim_mem := by rw [comap_comapCLEHoloGerm_refl]; exact D_q.hP_prim_mem
          δ := D_q.δ
          discRes := D_q.discRes
          hδ_ne := D_q.hδ_ne
          hdiscRes_ne := D_q.hdiscRes_ne
          Q_coord := D_q.Q_coord
          hQ_coord_deg := D_q.hQ_coord_deg
          hQ_coord_mem := fun j => by rw [comap_comapCLEHoloGerm_refl]; exact D_q.hQ_coord_mem j
          U_bez := D_q.U_bez
          V_bez := D_q.V_bez
          hbez := D_q.hbez
          dvd_P_prim_of_mem := fun H hH => by
            rw [comap_comapCLEHoloGerm_refl] at hH
            exact D_q.dvd_P_prim_of_mem H hH }
      let Z_p' : Set (Cn n) := A_n '' Z_p
      have hZp' : SetGerm.ofSet Z_p' = idealZeroGerm p' := by
        change SetGerm.mapCLE A_n (SetGerm.ofSet Z_p) = idealZeroGerm p'
        rw [hZp, idealZeroGerm_comap_comapCLE A_n p]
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
      let Z_q_rot : Set (Cn q) := A_q '' {w : Cn q | ∀ l : Fin k_q, (h l).repFn w = 0}
      have hZq_rot : SetGerm.ofSet Z_q_rot = idealZeroGerm q_p' := by
        change SetGerm.mapCLE A_q (genZeroGerm h) =
          idealZeroGerm (q_p.comap (comapCLEHoloGerm A_q).toRingHom)
        rw [← idealZeroGerm_span, ← hh_span, idealZeroGerm_comap_comapCLE A_q q_p]
      let W_rot : Set (Cn n) := A_n '' W_sub
      have hW_rot_o : IsOpen W_rot := A_n.toHomeomorph.isOpenMap W_sub hW_sub_o
      have h0W_rot : (0 : Cn n) ∈ W_rot := ⟨0, h0W_sub, map_zero _⟩
      let W_hdom : Set (Cn q) := ⋂ l : Fin k_q, A_q.symm ⁻¹' (h l).repDom
      have hW_hdom_o : IsOpen W_hdom := isOpen_iInter_of_finite fun l =>
        (h l).isOpen_repDom.preimage A_q.symm.continuous
      have h0W_hdom : (0 : Cn q) ∈ W_hdom := Set.mem_iInter.mpr fun l => by
        simpa [map_zero] using (h l).zero_mem_repDom
      -- Helper to conclude from rotated polydiscs `s_q` and `r''_p`
      have finish_from_rot :
          ∀ (s_q : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ),
            (∀ i, 0 < s_q i) → (∀ j, 0 < r''_p j) →
            cylinderSet (polydisc s_q) (polydisc r''_p) ⊆ W_rot →
            polydisc s_q ⊆ W_hdom →
            (Z_q_rot ∩ polydisc s_q ⊆
              projFirst q '' (Z_p' ∩ cylinderSet (polydisc s_q) (polydisc r''_p))) →
            ∃ (r'_p : Fin q → ℝ) (r''_p' : Fin (n - q) → ℝ)
              (k_q' : ℕ) (h' : Fin k_q' → HoloGerm q),
              (∀ i : Fin q, 0 < r'_p i) ∧
              (∀ j : Fin (n - q), 0 < r''_p' j) ∧
              cylinderSet (polydisc r'_p) (polydisc r''_p') ⊆ W₀ ∧
              q_p = Ideal.span (Set.range h') ∧
              (∀ l : Fin k_q', polydisc r'_p ⊆ (h' l).repDom) ∧
              projFirst q '' (Z_p ∩ cylinderSet (polydisc r'_p) (polydisc r''_p')) =
                {w ∈ polydisc r'_p | ∀ l : Fin k_q', (h' l).repFn w = 0} := by
        intro s_q r''_p hs_q hr''_p hcyl_Wrot hsq_dom hcov_rot
        let U_unrot : Set (Cn q) := A_q ⁻¹' polydisc s_q
        have hU_unrot_o : IsOpen U_unrot := (isOpen_polydisc s_q).preimage A_q.continuous
        have h0U_unrot : (0 : Cn q) ∈ U_unrot := by
          simpa [U_unrot, map_zero] using zero_mem_polydisc hs_q
        obtain ⟨r'_p, hr'_p_pos, hr'_p_sub⟩ := exists_polydisc_subset_open_zero hU_unrot_o h0U_unrot
        have hcyl_sub : cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W_sub := by
          intro z ⟨hz1, hz2⟩
          have hz_rot : A_n z ∈ cylinderSet (polydisc s_q) (polydisc r''_p) := by
            refine ⟨?_, ?_⟩
            · rw [projFirst_blockCLE hqn A_q z]
              exact hr'_p_sub hz1
            · rw [projRest_blockCLE hqn A_q z]
              exact hz2
          obtain ⟨z₀, hz₀_sub, hz₀_eq⟩ := hcyl_Wrot hz_rot
          rwa [← A_n.injective hz₀_eq]
        have hdom_h : ∀ l : Fin k_q, polydisc r'_p ⊆ (h l).repDom := by
          intro l w hw
          have hw_dom : A_q w ∈ W_hdom := hsq_dom (hr'_p_sub hw)
          have hmem := Set.mem_iInter.mp hw_dom l
          simpa using hmem
        refine ⟨r'_p, r''_p, k_q, h, hr'_p_pos, hr''_p,
          hcyl_sub.trans (fun z hz => (hW_sub_sub hz).1), hh_span, hdom_h, ?_⟩
        apply Set.Subset.antisymm (hsub_incl r'_p r''_p hcyl_sub)
        intro w ⟨hw_poly, hw_h⟩
        have hu_mem : A_q w ∈ Z_q_rot ∩ polydisc s_q :=
          ⟨⟨w, hw_h, rfl⟩, hr'_p_sub hw_poly⟩
        obtain ⟨z', ⟨hz'_Zp', _, hz'_pr⟩, hz'_u⟩ := hcov_rot hu_mem
        obtain ⟨z, hz_Zp, rfl⟩ := hz'_Zp'
        have hz_pf : projFirst q z = w := by
          apply A_q.injective
          rw [← projFirst_blockCLE hqn A_q z]
          exact hz'_u
        refine ⟨z, ⟨hz_Zp, hz_pf.symm ▸ hw_poly, ?_⟩, hz_pf⟩
        rwa [projRest_blockCLE hqn A_q z] at hz'_pr
      by_cases hd0 : D_q'.q = 0
      · have hq_p'_max : ∀ j : Fin q, coordGerm q j ∈ q_p' := by
          intro j
          let j' : Fin (q - D_q'.q) := ⟨j.val, by omega⟩
          have hP_dist := D_q'.hP_coord_dist j'
          let P := D_q'.P_coord j'
          have hP_ne0 : P ≠ 0 := hP_dist.monic.ne_zero
          have hP_deg_pos : 1 ≤ P.natDegree := by
            by_contra hlt0
            have hdeg0 : P.natDegree = 0 := by omega
            have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_dist.monic hdeg0
            have h1_mem : (1 : HoloGerm q) ∈ q_p' := by
              have hm := D_q'.hP_coord_mem j'
              rw [comap_comapCLEHoloGerm_refl] at hm
              change polyToHoloGermAt D_q'.hq_le j' P ∈ q_p' at hm
              rwa [hP1, map_one] at hm
            exact hqp'_prime.ne_top (Ideal.eq_top_of_isUnit_mem q_p' h1_mem isUnit_one)
          have hcoeff0 : ∀ k < P.natDegree, P.coeff k = 0 := by
            intro k hk
            have hm : P.coeff k ∈ maxIdeal D_q'.q := hP_dist.mem hk
            rw [mem_maxIdeal_iff] at hm
            have hev0 : (P.coeff k).repFn =ᶠ[𝓝 (0 : Cn D_q'.q)] 0 := by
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
            rw [← (P.coeff k).coe_repFn, ← (0 : HoloGerm D_q'.q).coe_repFn, Filter.Germ.coe_eq]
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
            have hm := D_q'.hP_coord_mem j'
            rw [comap_comapCLEHoloGerm_refl] at hm
            change polyToHoloGermAt D_q'.hq_le j' P ∈ q_p' at hm
            rw [hP_eq, map_pow] at hm
            have hidx : (⟨D_q'.q + j'.val, by have := j'.isLt; omega⟩ : Fin q) = j := by
              apply Fin.ext; dsimp only [j']; omega
            simpa [polyToHoloGermAt, hidx] using hm
          exact hqp'_prime.mem_of_pow_mem P.natDegree hpow_mem
        have hZq_le0 : (SetGerm.ofSet Z_q_rot : SetGerm0 q) ≤ SetGerm.ofSet {(0 : Cn q)} := by
          rw [hZq_rot]
          let I_coord : Ideal (HoloGerm q) := Ideal.span (Set.range (coordGerm q))
          have hI_le : I_coord ≤ q_p' := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hq_p'_max j)
          have hI_zero : idealZeroGerm I_coord = SetGerm.ofSet {(0 : Cn q)} := by
            dsimp only [I_coord]
            rw [idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff]
            have hc : ∀ j : Fin q, (coordGerm q j).repFn =ᶠ[𝓝 (0 : Cn q)] fun w => w j := fun j =>
              repFn_eventually_coord j
            refine (Filter.eventually_all.mpr hc).mono fun w hw => propext ?_
            constructor
            · intro h
              apply Cn.ext; intro j
              have hj := hw j; dsimp only at hj
              rw [← hj]; exact h j
            · rintro rfl j
              have hj := hw j; dsimp only at hj
              rw [hj]; rfl
          rw [← hI_zero]
          exact idealZeroGerm_anti hI_le
        rw [SetGerm.ofSet_le_iff] at hZq_le0
        obtain ⟨W_q0, hW_q0_sub, hW_q0_o, h0W_q0⟩ := mem_nhds_iff.mp hZq_le0
        obtain ⟨r_n, hr_n, hr_n_sub⟩ := exists_polydisc_subset_open_zero hW_rot_o h0W_rot
        let s_q0 : Fin q → ℝ := fun i => r_n ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
        let r''_p : Fin (n - q) → ℝ := fun j => r_n ⟨q + j.val, by have := j.isLt; omega⟩
        have hcyl_eq : cylinderSet (polydisc s_q0) (polydisc r''_p) = polydisc r_n := by
          rw [cylinderSet_polydisc_eq_polydisc hqn s_q0 r''_p]
          congr 1; ext k; split_ifs with hk
          · rfl
          · change r_n ⟨q + (k.val - q), _⟩ = r_n k
            have hidx : (⟨q + (k.val - q), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
            rw [hidx]
        obtain ⟨u_q, hu_q, hu_q_sub⟩ :=
          exists_polydisc_subset_open_zero (hW_q0_o.inter hW_hdom_o) ⟨h0W_q0, h0W_hdom⟩
        let s_q : Fin q → ℝ := fun i => min (s_q0 i) (u_q i)
        have hcyl_rot : cylinderSet (polydisc s_q) (polydisc r''_p) ⊆ W_rot := by
          intro z ⟨hz1, hz2⟩
          apply hr_n_sub
          rw [← hcyl_eq]
          exact ⟨polydisc_mono (fun i => min_le_left _ _) hz1, hz2⟩
        have hsq_dom : polydisc s_q ⊆ W_hdom := fun w hw =>
          (hu_q_sub (polydisc_mono (fun i => min_le_right _ _) hw)).2
        have hcov_rot : Z_q_rot ∩ polydisc s_q ⊆
            projFirst q '' (Z_p' ∩ cylinderSet (polydisc s_q) (polydisc r''_p)) := by
          intro u ⟨huZ, hu_poly⟩
          have hu_w0 : u ∈ W_q0 :=
            (hu_q_sub (polydisc_mono (fun i => min_le_right _ _) hu_poly)).1
          have hu0 : u = 0 := hW_q0_sub hu_w0 huZ
          subst hu0
          refine ⟨0, ⟨⟨0, h0_Zp, map_zero _⟩, ?_, ?_⟩, map_zero _⟩
          · simpa [map_zero] using zero_mem_polydisc (fun i => lt_min (hr_n _) (hu_q i))
          · simpa [map_zero] using zero_mem_polydisc (fun j => hr_n _)
        exact finish_from_rot s_q r''_p (fun i => lt_min (hr_n _) (hu_q i))
          (fun j => hr_n _) hcyl_rot hsq_dom hcov_rot
      · by_cases hdq : D_q'.q = q
        · obtain ⟨s_q, r''_p, hs_q, hr''_p, hcyl_rot, hsq_dom, hcov_rot⟩ :=
            prime_projFirst_eq_zeroLocus_hdq hqn hq_pos hq_lt hp' hqp'_eq D_q' rfl hdq
              hZp' hIso' Z_q_rot hW_rot_o h0W_rot hW_hdom_o h0W_hdom
          exact finish_from_rot s_q r''_p hs_q hr''_p hcyl_rot hsq_dom hcov_rot
        · obtain ⟨s_q, r''_p, hs_q, hr''_p, hcyl_rot, hsq_dom, hcov_rot⟩ :=
            prime_projFirst_eq_zeroLocus_middle hqn hq_lt hp' hqp'_eq hqp'_prime D_q' rfl
              hd0 hdq D_q.finite_base hZp' hIso' hZq_rot hW_rot_o h0W_rot hW_hdom_o h0W_hdom
          exact finish_from_rot s_q r''_p hs_q hr''_p hcyl_rot hsq_dom hcov_rot

private theorem exists_pos_polydisc_le_finset {ι : Type*} {q : ℕ} (s : Finset ι)
    (r₀ : Fin q → ℝ) (hr₀ : ∀ i, 0 < r₀ i) (f : ι → Fin q → ℝ)
    (hf : ∀ p ∈ s, ∀ i, 0 < f p i) :
    ∃ r : Fin q → ℝ, (∀ i, 0 < r i) ∧ (∀ i, r i ≤ r₀ i) ∧ (∀ p ∈ s, ∀ i, r i ≤ f p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, hr₀, fun _ => le_rfl, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_s⟩ := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    refine ⟨fun i => min (r₁ i) (f a i),
      fun i => lt_min (hr₁_pos i) (hf a (Finset.mem_insert_self a s) i),
      fun i => (min_le_left _ _).trans (hr₁_le i), fun p hp i => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hr₁_s p hps i)

private theorem setGerm_ofSet_biUnion {n : ℕ} {ι : Type*} (s : Finset ι) (Z : ι → Set (Cn n)) :
    (SetGerm.ofSet (⋃ p ∈ s, Z p) : SetGerm0 n) = s.sup (fun p => SetGerm.ofSet (Z p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (⋃ p ∈ insert a s, Z p) = Z a ∪ ⋃ p ∈ s, Z p := by
      ext z
      simp [Finset.mem_insert]
    rw [heq, SetGerm.ofSet_union, Finset.sup_insert, ih]

private theorem isAnalyticSet_biUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Cn n)} (hU : IsOpen U) (F : ι → Set (Cn n))
    (hF : ∀ p ∈ s, IsAnalyticSet U (F p)) :
    IsAnalyticSet U (⋃ p ∈ s, F p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isAnalyticSet_empty hU
  | @insert a s ha ih =>
    have heq : (⋃ p ∈ insert a s, F p) = F a ∪ ⋃ p ∈ s, F p := by
      ext z
      simp [Finset.mem_insert]
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih fun p hp => hF p (Finset.mem_insert_of_mem hp))

/-- Local Remmert image analyticity and minimal-prime germ decomposition for a `0`-centered
proper finite analytic piece `Y`. -/
theorem local_remmert_image_analytic {n q : ℕ} (hqn : q ≤ n)
    {r'₀ : Fin q → ℝ} {r''₀ : Fin (n - q) → ℝ}
    (hr'₀ : ∀ i : Fin q, 0 < r'₀ i) (hr''₀ : ∀ j : Fin (n - q), 0 < r''₀ j)
    {Y : Set (Cn n)} (h0Y : (0 : Cn n) ∈ Y)
    (hY : IsAnalyticSet (cylinderSet (polydisc r'₀) (polydisc r''₀)) Y)
    (hPropY : ∀ K ⊆ polydisc r'₀, IsCompact K → IsCompact (Y ∩ projFirst q ⁻¹' K))
    (hFinY : ∀ w : Cn q, (Y ∩ projFirst q ⁻¹' {w}).Finite)
    (hFib0 : Y ∩ projFirst q ⁻¹' {(0 : Cn q)} = {(0 : Cn n)}) :
    (∃ s : Finset (Ideal (HoloGerm n)),
      (∀ p ∈ s, p ∈ (vanishingIdeal (SetGerm.ofSet Y)).minimalPrimes) ∧
      (∀ p : Ideal (HoloGerm n), p ∈ (vanishingIdeal (SetGerm.ofSet Y)).minimalPrimes → p ∈ s) ∧
      (SetGerm.ofSet Y : SetGerm0 n) = s.sup (fun p => idealZeroGerm p) ∧
      (SetGerm.ofSet (projFirst q '' Y) : SetGerm0 q) =
        s.sup (fun p => idealZeroGerm (p.comap (embedHoloGermUp hqn).toRingHom))) ∧
    ∃ r' : Fin q → ℝ, (∀ i : Fin q, 0 < r' i) ∧ (∀ i : Fin q, r' i ≤ r'₀ i) ∧
      IsAnalyticSet (polydisc r') ((projFirst q '' Y) ∩ polydisc r') := by
  classical
  have _ := h0Y
  have _ := hFinY
  have hV_ana : (SetGerm.ofSet Y : SetGerm0 n).IsAnalyticGerm :=
    ⟨cylinderSet (polydisc r'₀) (polydisc r''₀), Y,
      ⟨by simpa [map_zero] using zero_mem_polydisc hr'₀,
       by simpa [map_zero] using zero_mem_polydisc hr''₀⟩, hY, rfl⟩
  let I : Ideal (HoloGerm n) := vanishingIdeal (SetGerm.ofSet Y)
  have : IsNoetherianRing (HoloGerm n) :=
    Standard.AnalyticGeometry.Weierstrass.HoloGermNoetherian.isNoetherianRing_holoGerm n
  have hmin_fin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (HoloGerm n) I
  let s : Finset (Ideal (HoloGerm n)) := hmin_fin.toFinset
  have hs_mem : ∀ p ∈ s, p ∈ I.minimalPrimes := fun p hp => hmin_fin.mem_toFinset.mp hp
  have hmem_s : ∀ p : Ideal (HoloGerm n), p ∈ I.minimalPrimes → p ∈ s := fun p hp =>
    hmin_fin.mem_toFinset.mpr hp
  have hI_inf : I = s.inf id := by
    have hrad : I.radical = I := (isRadical_vanishingIdeal (SetGerm.ofSet Y)).radical
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    apply le_antisymm
    · exact Finset.le_inf fun p hp => sInf_le (hs_mem p hp)
    · exact le_sInf fun p hp => Finset.inf_le (f := id) (hmem_s p hp)
  have hV_sup : (SetGerm.ofSet Y : SetGerm0 n) = s.sup (fun p => idealZeroGerm p) := by
    rw [← idealZeroGerm_vanishingIdeal hV_ana]
    change idealZeroGerm I = _
    rw [hI_inf, idealZeroGerm_finset_inf]
    rfl
  let Z_p : Ideal (HoloGerm n) → Set (Cn n) := fun p => (idealZeroGerm p).rep
  have hZ_p : ∀ p : Ideal (HoloGerm n), SetGerm.ofSet (Z_p p) = idealZeroGerm p := fun p =>
    SetGerm.ofSet_rep _
  have hY_eq_Z : (SetGerm.ofSet Y : SetGerm0 n) = SetGerm.ofSet (⋃ p ∈ s, Z_p p) := by
    rw [hV_sup, setGerm_ofSet_biUnion]
    refine Finset.sup_congr rfl fun p _ => (hZ_p p).symm
  rw [SetGerm.ofSet_eq_iff_nhd] at hY_eq_Z
  obtain ⟨W₀, hW₀o, h0W₀, hW₀_eq⟩ := hY_eq_Z
  let W_germ : Set (Cn n) := W₀ ∩ cylinderSet (polydisc r'₀) (polydisc r''₀)
  have hW_germo : IsOpen W_germ :=
    hW₀o.inter (isOpen_cylinderSet (isOpen_polydisc r'₀) (isOpen_polydisc r''₀))
  have h0W_germ : (0 : Cn n) ∈ W_germ :=
    ⟨h0W₀, by simpa [map_zero] using zero_mem_polydisc hr'₀,
      by simpa [map_zero] using zero_mem_polydisc hr''₀⟩
  have hW_germ_eq : Y ∩ W_germ = (⋃ p ∈ s, Z_p p) ∩ W_germ := by
    ext z
    simp only [W_germ, Set.mem_inter_iff]
    constructor
    · rintro ⟨hzY, hzW₀, hzC⟩
      have hm : z ∈ (⋃ p ∈ s, Z_p p) ∩ W₀ := hW₀_eq ▸ ⟨hzY, hzW₀⟩
      exact ⟨hm.1, hzW₀, hzC⟩
    · rintro ⟨hzU, hzW₀, hzC⟩
      have hm : z ∈ Y ∩ W₀ := hW₀_eq.symm ▸ ⟨hzU, hzW₀⟩
      exact ⟨hm.1, hzW₀, hzC⟩
  have hY_lq : (SetGerm.ofSet Y : SetGerm0 n) ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    have hker : (coordKernelLq n q : Set (Cn n)) = projFirst q ⁻¹' {(0 : Cn q)} := by
      ext z; rfl
    rw [← SetGerm.ofSet_inter, hker, hFib0]
  have hp_piece : ∀ p : Ideal (HoloGerm n),
      ∃ (r'_p : Fin q → ℝ) (r''_p : Fin (n - q) → ℝ) (k_p : ℕ) (h_p : Fin k_p → HoloGerm q),
        p ∈ s →
          (∀ i : Fin q, 0 < r'_p i) ∧
          (∀ j : Fin (n - q), 0 < r''_p j) ∧
          cylinderSet (polydisc r'_p) (polydisc r''_p) ⊆ W_germ ∧
          p.comap (embedHoloGermUp hqn).toRingHom = Ideal.span (Set.range h_p) ∧
          (∀ l : Fin k_p, polydisc r'_p ⊆ (h_p l).repDom) ∧
          projFirst q '' (Z_p p ∩ cylinderSet (polydisc r'_p) (polydisc r''_p)) =
            {w ∈ polydisc r'_p | ∀ l : Fin k_p, (h_p l).repFn w = 0} := by
    intro p
    by_cases hps : p ∈ s
    · have hp_min := hs_mem p hps
      have hp_prime : p.IsPrime := hp_min.1.1
      have hZp_le_Y : idealZeroGerm p ≤ SetGerm.ofSet Y := by
        rw [hV_sup]; exact Finset.le_sup (f := idealZeroGerm) hps
      have hIso_p : idealZeroGerm p ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
          SetGerm.ofSet {(0 : Cn n)} := by
        apply le_antisymm
        · rw [← hY_lq]
          exact inf_le_inf_right _ hZp_le_Y
        · have hne : idealZeroGerm p ≠ ⊥ := (idealZeroGerm_eq_bot_iff p).not.mpr hp_prime.ne_top
          refine le_inf (mem_base_ofSet_singleton_le (isAnalyticGerm_idealZeroGerm_all p) hne) ?_
          exact SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr (coordKernelLq n q).zero_mem)
      obtain ⟨r'_p, r''_p, k_p, h_p, hr'_p, hr''_p, hcyl, hspan, hdom, himg⟩ :=
        prime_projFirst_image_eq_zeroLocus hqn hp_prime hIso_p hW_germo h0W_germ (hZ_p p)
      exact ⟨r'_p, r''_p, k_p, h_p, fun _ => ⟨hr'_p, hr''_p, hcyl, hspan, hdom, himg⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, 0, Fin.elim0, fun h => absurd h hps⟩
  choose r'_p r''_p k_p h_p hp_spec using hp_piece
  let W_p : Ideal (HoloGerm n) → Set (Cn n) := fun p =>
    cylinderSet (polydisc (r'_p p)) (polydisc (r''_p p))
  let W_all : Set (Cn n) := W_germ ∩ ⋂ p ∈ s, W_p p
  have hW_all_o : IsOpen W_all := by
    refine hW_germo.inter (isOpen_biInter_finset fun p hp => ?_)
    exact isOpen_cylinderSet (isOpen_polydisc (r'_p p)) (isOpen_polydisc (r''_p p))
  have h0W_all : (0 : Cn n) ∈ W_all := by
    refine ⟨h0W_germ, Set.mem_iInter₂.mpr fun p hp => ?_⟩
    have hsp := hp_spec p hp
    exact ⟨by simpa [map_zero] using zero_mem_polydisc hsp.1,
      by simpa [map_zero] using zero_mem_polydisc hsp.2.1⟩
  have hFib0_all : Y ∩ projFirst q ⁻¹' {(0 : Cn q)} ⊆ W_all := by
    rw [hFib0, Set.singleton_subset_iff]
    exact h0W_all
  obtain ⟨r'₁, hr'₁_pos, hr'₁_le, hpre_all⟩ :=
    exists_polydisc_zero_preimage_subset_of_proper hr'₀ hPropY hW_all_o hFib0_all
  obtain ⟨r', hr'_pos, hr'_le_r'₁, hr'_le_s⟩ :=
    exists_pos_polydisc_le_finset s r'₁ hr'₁_pos r'_p (fun p hp => (hp_spec p hp).1)
  have hr'_le_r'₀ : ∀ i : Fin q, r' i ≤ r'₀ i := fun i => (hr'_le_r'₁ i).trans (hr'₁_le i)
  have himg_eq : (projFirst q '' Y) ∩ polydisc r' =
      ⋃ p ∈ s, {w ∈ polydisc r' | ∀ l : Fin (k_p p), (h_p p l).repFn w = 0} := by
    ext w
    constructor
    · rintro ⟨⟨z, hzY, rfl⟩, hzw⟩
      have hz_r'₁ : z ∈ Y ∩ projFirst q ⁻¹' polydisc r'₁ :=
        ⟨hzY, polydisc_mono hr'_le_r'₁ hzw⟩
      have hz_all : z ∈ W_all := hpre_all hz_r'₁
      have hz_germ : z ∈ Y ∩ W_germ := ⟨hzY, hz_all.1⟩
      rw [hW_germ_eq] at hz_germ
      obtain ⟨p, hps, hzZp⟩ := Set.mem_iUnion₂.mp hz_germ.1
      have hzWp : z ∈ W_p p := Set.mem_iInter₂.mp hz_all.2 p hps
      have himg_p := (hp_spec p hps).2.2.2.2.2
      have hw_mem : projFirst q z ∈ {w ∈ polydisc (r'_p p) |
          ∀ l : Fin (k_p p), (h_p p l).repFn w = 0} := by
        rw [← himg_p]
        exact ⟨z, ⟨hzZp, hzWp⟩, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨p, hps, hzw, hw_mem.2⟩
    · intro hw
      obtain ⟨p, hps, hw_r', hw_zero⟩ := Set.mem_iUnion₂.mp hw
      have hsp := hp_spec p hps
      have hw_rp : w ∈ polydisc (r'_p p) := polydisc_mono (hr'_le_s p hps) hw_r'
      have hw_mem : w ∈ {w ∈ polydisc (r'_p p) | ∀ l : Fin (k_p p), (h_p p l).repFn w = 0} :=
        ⟨hw_rp, hw_zero⟩
      rw [← hsp.2.2.2.2.2] at hw_mem
      obtain ⟨z, ⟨hzZp, hzWp⟩, rfl⟩ := hw_mem
      have hz_germ : z ∈ (⋃ p' ∈ s, Z_p p') ∩ W_germ :=
        ⟨Set.mem_iUnion₂.mpr ⟨p, hps, hzZp⟩, hsp.2.2.1 hzWp⟩
      rw [← hW_germ_eq] at hz_germ
      exact ⟨⟨z, hz_germ.1, rfl⟩, hw_r'⟩
  have himg_ana : IsAnalyticSet (polydisc r') ((projFirst q '' Y) ∩ polydisc r') := by
    rw [himg_eq]
    refine isAnalyticSet_biUnion_finset s (isOpen_polydisc r') _ fun p hps => ?_
    have hsp := hp_spec p hps
    refine ⟨isOpen_polydisc r', fun _ hw => hw.1, fun pt hpt => ?_⟩
    refine ⟨polydisc r', isOpen_polydisc r', hpt, Set.Subset.rfl, k_p p,
      fun l => (h_p p l).repFn, fun l => (h_p p l).differentiableOn_repFn.mono
        ((polydisc_mono (hr'_le_s p hps)).trans (hsp.2.2.2.2.1 l)), ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have himg_germ : (SetGerm.ofSet (projFirst q '' Y) : SetGerm0 q) =
      s.sup (fun p => idealZeroGerm (p.comap (embedHoloGermUp hqn).toRingHom)) := by
    have h1 : (SetGerm.ofSet (projFirst q '' Y) : SetGerm0 q) =
        SetGerm.ofSet ((projFirst q '' Y) ∩ polydisc r') := by
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨polydisc r', isOpen_polydisc r', zero_mem_polydisc hr'_pos, ?_⟩
      simp [Set.inter_assoc]
    rw [h1, himg_eq, setGerm_ofSet_biUnion]
    refine Finset.sup_congr rfl fun p hps => ?_
    have hsp := hp_spec p hps
    rw [hsp.2.2.2.1, idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff_nhd]
    refine ⟨polydisc r', isOpen_polydisc r', zero_mem_polydisc hr'_pos, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  exact ⟨⟨s, hs_mem, hmem_s, hV_sup, himg_germ⟩, r', hr'_pos, hr'_le_r'₀, himg_ana⟩

/-- Analyticity of `projFirst q '' X` in `U'` (`pf-p10-remmert-analytic` target). -/
theorem remmert_image_isAnalyticSet {n q : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)}
    (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hFin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite) :
    IsAnalyticSet U' (projFirst q '' X) := by
  classical
  have himg_sub : projFirst q '' X ⊆ U' := by
    rintro _ ⟨z, hzX, rfl⟩
    exact (hX.2.1 hzX).1
  refine ⟨hU', himg_sub, fun w₀ hw₀ => ?_⟩
  by_cases hw₀_mem : w₀ ∈ projFirst q '' X
  · obtain ⟨r', m, x, r'', hr'_pos, hr''_pos, _, hx_range, hB_sub, _, _, _, hsplit_img, hloc⟩ :=
      proper_finite_local_split hqn hU' hU'' hX hProp hFin hw₀
    let B : Set (Cn q) := (fun w => w - w₀) ⁻¹' polydisc r'
    let V'' : Fin m → Set (Cn (n - q)) :=
      fun a => (fun v => v - projRest q (x a)) ⁻¹' polydisc (r'' a)
    let W : Fin m → Set (Cn n) := fun a => cylinderSet B (V'' a)
    let Xloc : Fin m → Set (Cn n) := fun a => X ∩ W a
    have hm_pos : 0 < m := by
      obtain ⟨x₀, hx₀X, hx₀_pf⟩ := hw₀_mem
      have hx₀_mem : x₀ ∈ Set.range x := hx_range ▸ ⟨hx₀X, hx₀_pf⟩
      obtain ⟨a₀, _⟩ := hx₀_mem
      exact Fin.pos a₀
    have hpiece : ∀ a : Fin m,
        ∃ r'_a : Fin q → ℝ, (∀ i : Fin q, 0 < r'_a i) ∧ (∀ i : Fin q, r'_a i ≤ r' i) ∧
          IsAnalyticSet (polydisc r'_a)
            ((projFirst q '' {z : Cn n | x a + z ∈ Xloc a}) ∩ polydisc r'_a) := by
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
      obtain ⟨hXloc_ana, hXloc_fib, hXloc_prop, hXloc_fin⟩ := hloc a
      have hXloc_ana' : IsAnalyticSet (cylinderSet ((fun w => w - projFirst q (x a)) ⁻¹' polydisc r')
          ((fun v => v - projRest q (x a)) ⁻¹' polydisc (r'' a))) (Xloc a) := by
        simpa only [hx_pf] using hXloc_ana
      have hXloc_prop' : ∀ K ⊆ (fun w => w - projFirst q (x a)) ⁻¹' polydisc r',
          IsCompact K → IsCompact (Xloc a ∩ projFirst q ⁻¹' K) := by
        simpa only [hx_pf] using hXloc_prop
      have hXloc_fib' : Xloc a ∩ projFirst q ⁻¹' {projFirst q (x a)} = {x a} := by
        simpa only [hx_pf] using hXloc_fib
      obtain ⟨h0Y, hY_ana, hY_prop, hY_fin, hY_fib0, _, _, _, _⟩ :=
        analytic_proper_translate_zero hqn hx_Xloc hXloc_ana' hXloc_prop' hXloc_fin hXloc_fib'
      obtain ⟨_, r'_a, hr'_a_pos, hr'_a_le, hY_img_ana⟩ :=
        local_remmert_image_analytic hqn hr'_pos (hr''_pos a) h0Y hY_ana hY_prop hY_fin hY_fib0
      exact ⟨r'_a, hr'_a_pos, hr'_a_le, hY_img_ana⟩
    choose r'_a hr'_a_pos hr'_a_le hY_img_ana using hpiece
    obtain ⟨r'_min, hr'_min_pos, hr'_min_le_r', hr'_min_le_a⟩ :=
      exists_pos_polydisc_le_finset (Finset.univ : Finset (Fin m)) r' hr'_pos
        r'_a (fun a _ => hr'_a_pos a)
    let B_min : Set (Cn q) := (fun w => w - w₀) ⁻¹' polydisc r'_min
    have hB_min_o : IsOpen B_min :=
      (isOpen_polydisc r'_min).preimage (continuous_id.sub continuous_const)
    have h0B_min : w₀ ∈ B_min := by
      show w₀ - w₀ ∈ polydisc r'_min
      rw [sub_self]
      exact zero_mem_polydisc hr'_min_pos
    have hB_min_sub : B_min ⊆ B := fun w hw => polydisc_mono hr'_min_le_r' hw
    have hloc_ana : ∀ a : Fin m, IsAnalyticSet B_min ((projFirst q '' Xloc a) ∩ B_min) := by
      intro a
      let Y_a : Set (Cn n) := {z : Cn n | x a + z ∈ Xloc a}
      have hY_sub : IsAnalyticSet (polydisc r'_min) ((projFirst q '' Y_a) ∩ polydisc r'_min) := by
        have hm := (hY_img_ana a).mono_open (isOpen_polydisc r'_min)
          (polydisc_mono (hr'_min_le_a a (Finset.mem_univ a)))
        have heq_set : ((projFirst q '' Y_a) ∩ polydisc (r'_a a)) ∩ polydisc r'_min =
            (projFirst q '' Y_a) ∩ polydisc r'_min := by
          ext w
          exact ⟨fun ⟨⟨hw1, _⟩, hw3⟩ => ⟨hw1, hw3⟩,
            fun ⟨hw1, hw3⟩ => ⟨⟨hw1, polydisc_mono (hr'_min_le_a a (Finset.mem_univ a)) hw3⟩, hw3⟩⟩
        rwa [heq_set] at hm
      have hx_mem : x a ∈ X ∩ projFirst q ⁻¹' {w₀} := by
        rw [← hx_range]; exact ⟨a, rfl⟩
      have hx_pf : projFirst q (x a) = w₀ := hx_mem.2
      have himg_Y : projFirst q '' Y_a = (fun w : Cn q => w₀ + w) ⁻¹' (projFirst q '' Xloc a) := by
        ext w
        constructor
        · rintro ⟨z, hzY, rfl⟩
          exact ⟨x a + z, hzY, by rw [map_add, hx_pf]⟩
        · rintro ⟨z, hzX, hzw⟩
          refine ⟨z - x a, ?_, ?_⟩
          · show x a + (z - x a) ∈ Xloc a
            simpa using hzX
          · rw [map_sub, hzw, hx_pf, add_sub_cancel_left]
      have hpre_eq : (fun w : Cn q => w - w₀) ⁻¹' ((projFirst q '' Y_a) ∩ polydisc r'_min) =
          (projFirst q '' Xloc a) ∩ B_min := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, himg_Y, add_sub_cancel, B_min]
      rw [← hpre_eq]
      refine ⟨hB_min_o, fun w hw => hw.2, fun pt hpt => ?_⟩
      obtain ⟨W_y, hW_yo, hpt_W, hW_sub, k, f, hf, hYW⟩ := hY_sub.2.2 (pt - w₀) hpt
      have hshift_cont : Continuous (fun w : Cn q => w - w₀) := continuous_id.sub continuous_const
      have hshift_diff : Differentiable ℂ (fun w : Cn q => w - w₀) :=
        differentiable_id.sub (differentiable_const w₀)
      refine ⟨(fun w => w - w₀) ⁻¹' W_y, hW_yo.preimage hshift_cont, hpt_W,
        fun w hw => hW_sub hw, k, fun i w => f i (w - w₀),
        fun i => (hf i).comp hshift_diff.differentiableOn (fun _ hw => hw), ?_⟩
      ext w
      have hw_mem := Set.ext_iff.mp hYW (w - w₀)
      simpa [Set.mem_preimage] using hw_mem
    have hUnion_ana : IsAnalyticSet B_min (⋃ a ∈ (Finset.univ : Finset (Fin m)),
        (projFirst q '' Xloc a) ∩ B_min) :=
      isAnalyticSet_biUnion_finset Finset.univ hB_min_o _ fun a _ => hloc_ana a
    have heq_img : (projFirst q '' X) ∩ B_min =
        ⋃ a ∈ (Finset.univ : Finset (Fin m)), (projFirst q '' Xloc a) ∩ B_min := by
      ext w
      constructor
      · rintro ⟨hwX, hwBmin⟩
        have hwB : w ∈ (projFirst q '' X) ∩ B := ⟨hwX, hB_min_sub hwBmin⟩
        rw [hsplit_img] at hwB
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hwB
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_univ a, ha, hwBmin⟩
      · intro hw
        obtain ⟨a, _, ha, hwBmin⟩ := Set.mem_iUnion₂.mp hw
        have hwB : w ∈ ⋃ b : Fin m, projFirst q '' Xloc b := Set.mem_iUnion.mpr ⟨a, ha⟩
        rw [← hsplit_img] at hwB
        exact ⟨hwB.1, hwBmin⟩
    rw [← heq_img] at hUnion_ana
    obtain ⟨W₀, hW₀o, hw₀_W, hW₀_sub, k, f, hf, hXW⟩ := hUnion_ana.2.2 w₀ h0B_min
    refine ⟨W₀, hW₀o, hw₀_W, hW₀_sub.trans (hB_min_sub.trans hB_sub), k, f, hf, ?_⟩
    have heq_XW : ((projFirst q '' X) ∩ B_min) ∩ W₀ = (projFirst q '' X) ∩ W₀ := by
      ext w
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hW₀_sub h3⟩, h3⟩⟩
    rwa [← heq_XW]
  · refine ⟨U' \ projFirst q '' X, isOpen_diff_projFirst_image_of_proper hU' hProp,
      ⟨hw₀, hw₀_mem⟩, Set.sdiff_subset, 1, fun _ _ => 1, fun _ => differentiableOn_const 1, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, one_ne_zero]
    tauto

end Catlin.Standard.AnalyticGeometry.Remmert.RemmertImageAnalytic

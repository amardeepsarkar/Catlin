import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

/-!
# Catlin.Standard.AnalyticGeometry.Cover.PrimeCover

Fixed-projection local parametrization (analytic cover) for an irreducible pure `q`-dimensional
analytic germ `C` at `0 ∈ ℂⁿ` (`1 ≤ q < n`) with `C ⊓ L_q = {0}` (without rotating `z'`).

Supporting infrastructure for `pf-p10-cover-prime`, `MultiBranchDiscriminant`, and
`Remmert.RemmertImageAnalytic`.

## Main declarations

* `comap_comapCLEHoloGerm_refl`, `hasDimNear_of_dimWithBot_eq`.
* `injective_embedHoloGermUp_of_isIrred_inter_lq`: injectivity and finiteness of
  `O_q → O_n ⧸ I(C)`.
* `exists_simultaneous_primitive_coeffs`, `exists_fixedProj_primeParamData`: separating primitive
  linear combinations in `ℂ^{n-q}` and fixed-projection `PrimeParamData`.
* `cauchy_root_bound_of_distinguished`, `holo_roots_split_of_bezout_implicit`: root bounds and
  holomorphic implicit root splitting off the discriminant locus.
* `prime_pure_cover_fixed_proj` (target of `pf-p10-cover-prime`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus

namespace Catlin.Standard.AnalyticGeometry.Cover.PrimeCover

/-! ### Private helpers -/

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

private theorem polyEvalAt_C_eventually {q : ℕ} (c : HoloGerm q) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (Polynomial.C c) z' = Polynomial.C (c.repFn z') := by
  filter_upwards [repFn_eventually_zero] with z' hz0
  ext k
  rw [polyEvalAt_coeff_of_zero hz0]
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ, Polynomial.coeff_C_succ, hz0]

private theorem polyEvalAt_add_eventually {q : ℕ} (A B : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt (A + B) z' = polyEvalAt A z' + polyEvalAt B z' := by
  let N := max (A + B).natDegree (max A.natDegree B.natDegree) + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      ((A + B).coeff k).repFn z' = (A.coeff k).repFn z' + (B.coeff k).repFn z' := fun k _ => by
    rw [Polynomial.coeff_add]
    exact repFn_eventually_add (A.coeff k) (B.coeff k)
  filter_upwards [repFn_eventually_zero, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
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

private theorem polyEvalAt_derivative_eventually {q : ℕ} (P : Polynomial (HoloGerm q)) :
    ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P.derivative z' = (polyEvalAt P z').derivative := by
  let N := max P.derivative.natDegree P.natDegree + 1
  have hterm : ∀ k ∈ Finset.range N, ∀ᶠ z' in 𝓝 (0 : Cn q),
      (P.derivative.coeff k).repFn z' = (P.coeff (k + 1)).repFn z' * ((k : ℂ) + 1) := by
    intro k _
    rw [Polynomial.coeff_derivative]
    have hm := repFn_eventually_mul (P.coeff (k + 1)) (algebraMap ℂ (HoloGerm q) ((k : ℂ) + 1))
    have hc := repFn_eventually_const (n := q) ((k : ℂ) + 1)
    filter_upwards [hm, hc] with z' hzm hzc
    have hcast : ((k : HoloGerm q) + 1) = algebraMap ℂ (HoloGerm q) ((k : ℂ) + 1) := by
      simp
    rw [hcast, hzm, hzc]
  filter_upwards [repFn_eventually_zero, (Filter.eventually_all_finset _).mpr hterm] with z' hz0 hk
  ext k
  rw [polyEvalAt_coeff_of_zero hz0, Polynomial.coeff_derivative (polyEvalAt P z') k,
    polyEvalAt_coeff_of_zero hz0]
  by_cases hkn : k < N
  · exact hk k (Finset.mem_range.mpr hkn)
  · have h1 : P.derivative.natDegree < k := by omega
    have h2 : P.natDegree < k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2,
      hz0, zero_mul]

private theorem polydisc_mono {m : ℕ} {r₁ r₂ : Fin m → ℝ} (hle : ∀ i, r₁ i ≤ r₂ i) :
    polydisc r₁ ⊆ polydisc r₂ := fun _ hz i => lt_of_lt_of_le (hz i) (hle i)

private theorem diffOn_cn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {f : Fin m → E → ℂ} {U : Set E} (hf : ∀ j : Fin m, DifferentiableOn ℂ (f j) U) :
    DifferentiableOn ℂ (fun x => Cn.mk fun j => f j x) U := by
  have heq : (fun x => Cn.mk fun j => f j x) = fun x => ∑ j : Fin m, (f j x) • (Cn.e j : Cn m) := by
    ext x j
    simp [Finset.sum_apply, Cn.e, Pi.single_apply]
  rw [heq]
  exact DifferentiableOn.fun_sum fun j _ => (hf j).smul (differentiableOn_const (Cn.e j : Cn m))

/-! ### 1. Fixed-projection algebraic setup -/

/-- Pullback along the identity continuous linear equivalence leaves an ideal of `O_n` unchanged. -/
theorem comap_comapCLEHoloGerm_refl {n : ℕ} (p : Ideal (HoloGerm n)) :
    p.comap (comapCLEHoloGerm (ContinuousLinearEquiv.refl ℂ (Cn n))).toRingHom = p := by
  have hid : (comapCLEHoloGerm (ContinuousLinearEquiv.refl ℂ (Cn n))).toRingHom =
      RingHom.id (HoloGerm n) := by
    refine RingHom.ext fun g => ?_
    rw [RingHom.id_apply]
    ext1
    rw [← g.coe_repFn]
    change (↑(fun z : Cn n => g.repFn z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = ↑g.repFn
    rfl
  rw [hid, Ideal.comap_id]

/-- A set germ of dimension `q : WithBot ℕ` satisfies `V.HasDimNear q`. -/
theorem hasDimNear_of_dimWithBot_eq {n q : ℕ} {V : SetGerm0 n}
    (hdim : V.dimWithBot = (q : WithBot ℕ)) : V.HasDimNear q := by
  have hne : V.dimWithBot ≠ ⊥ := by
    rw [hdim]
    exact WithBot.coe_ne_bot
  have hcoe := dimWithBot_eq_coe_dim_of_ne_bot hne
  rw [hdim] at hcoe
  have hq_eq : V.dim = q := WithBot.coe_injective hcoe.symm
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
  have hmem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  change V.HasDimNear V.dim at hmem
  rwa [hq_eq] at hmem

/-- For an irreducible `q`-dimensional analytic germ `C` with `C ⊓ L_q = {0}`, the fixed
coordinate inclusion `O_q → O_n ⧸ I(C)` is injective and finite. -/
theorem injective_embedHoloGermUp_of_isIrred_inter_lq {n q : ℕ} (hq : q ≤ n)
    {C : SetGerm0 n} (hC : C.IsIrreducibleAnalyticGerm)
    (hCdim : C.dimWithBot = (q : WithBot ℕ))
    (hIso : C ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)}) :
    let p := vanishingIdeal C
    let φ : HoloGerm q →+* HoloGerm n ⧸ p :=
      (Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom
    Function.Injective φ ∧
    (let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) := φ.toAlgebra
     Module.Finite (HoloGerm q) (HoloGerm n ⧸ p)) := by
  classical
  let p : Ideal (HoloGerm n) := vanishingIdeal C
  have hp : p.IsPrime := isPrime_vanishingIdeal hC
  have hZp : idealZeroGerm p = C := idealZeroGerm_vanishingIdeal hC.1
  let φ : HoloGerm q →+* HoloGerm n ⧸ p :=
    (Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) := φ.toAlgebra
  have hfin : Module.Finite (HoloGerm q) (HoloGerm n ⧸ p) :=
    finite_embedHoloGermUp_of_inter_coordKernelLq_eq_singleton hq hp (by rw [hZp]; exact hIso)
  refine ⟨?_, hfin⟩
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hh_mem : embedHoloGermUp hq h ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hh
  let z_coord : Fin (n - q) → HoloGerm n ⧸ p := fun j =>
    Ideal.Quotient.mk p (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  let M : Fin (n - q) → Polynomial (HoloGerm q) := fun j =>
    minpoly (HoloGerm q) (z_coord j)
  have hM_monic : ∀ j : Fin (n - q), (M j).Monic := fun j =>
    minpoly.monic (Algebra.IsIntegral.isIntegral (z_coord j))
  have hM_mem : ∀ j : Fin (n - q), polyToHoloGermAt hq j (M j) ∈ p := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt]
    change (Ideal.Quotient.mk p)
        (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (M j)) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) (z_coord j)
  obtain ⟨U, X, h0U, hAna, hXC⟩ := hC.1
  have hev_h : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ X → h.repFn (projFirst q z) = 0 := by
    have hmem_X : embedHoloGermUp hq h ∈ vanishingIdeal (SetGerm.ofSet X) := by
      rw [hXC]; exact hh_mem
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem_X
    have hemb := repFn_eventually_embedUp hq h
    filter_upwards [hmem_X, hemb] with z hzX hze hzx
    rw [← hze]
    exact hzX hzx
  have hev_M : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - q),
      z ∈ X → (polyEvalAt (M j) (projFirst q z)).eval (z ⟨q + j.val, by have := j.isLt; omega⟩) = 0 := by
    rw [Filter.eventually_all]
    intro j
    have hmem_X : polyToHoloGermAt hq j (M j) ∈ vanishingIdeal (SetGerm.ofSet X) := by
      rw [hXC]; exact hM_mem j
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem_X
    have hrep := repFn_eventually_polyToHoloGermAt hq j (M j)
    filter_upwards [hmem_X, hrep] with z hzX hrz hzx
    rw [← hrz]
    exact hzX hzx
  have hev_q : ∀ᶠ z' in 𝓝 (0 : Cn q),
      z' ∈ h.repDom ∧ (0 : HoloGerm q).repFn z' = 0 ∧
      (∀ j : Fin (n - q), ∀ k ≤ (M j).natDegree, z' ∈ ((M j).coeff k).repDom) ∧
      (∀ j : Fin (n - q), ((M j).coeff (M j).natDegree).repFn z' = 1) := by
    have h_dom_h : ∀ᶠ z' in 𝓝 (0 : Cn q), z' ∈ h.repDom :=
      h.isOpen_repDom.mem_nhds h.zero_mem_repDom
    have h_dom_M : ∀ j : Fin (n - q), ∀ᶠ z' in 𝓝 (0 : Cn q),
        ∀ k ≤ (M j).natDegree, z' ∈ ((M j).coeff k).repDom := fun j => by
      have hfin_k : ∀ k ∈ Finset.range ((M j).natDegree + 1),
          ∀ᶠ z' in 𝓝 (0 : Cn q), z' ∈ ((M j).coeff k).repDom := fun k _ =>
        ((M j).coeff k).isOpen_repDom.mem_nhds ((M j).coeff k).zero_mem_repDom
      filter_upwards [(Filter.eventually_all_finset _).mpr hfin_k] with z' hz' k hk
      exact hz' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have h_lead : ∀ j : Fin (n - q), ∀ᶠ z' in 𝓝 (0 : Cn q),
        ((M j).coeff (M j).natDegree).repFn z' = 1 := fun j => by
      rw [(hM_monic j).coeff_natDegree]
      exact repFn_eventually_one
    filter_upwards [h_dom_h, repFn_eventually_zero, Filter.eventually_all.mpr h_dom_M,
      Filter.eventually_all.mpr h_lead] with z' hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  obtain ⟨R_q, hR_q, hball_q⟩ := Metric.mem_nhds_iff.mp hev_q
  let r' : Fin q → ℝ := fun _ => R_q / (q + 1 : ℝ)
  have hr'_pos : ∀ i : Fin q, 0 < r' i := fun _ => by positivity
  have hpoly_q : polydisc r' ⊆ Metric.ball (0 : Cn q) R_q := polydisc_subset_ball_uniform hR_q
  have hW₁_mem : (U ∩ (projFirst q ⁻¹' polydisc r') ∩
      {z : Cn n | z ∈ X → h.repFn (projFirst q z) = 0} ∩
      {z : Cn n | ∀ j : Fin (n - q), z ∈ X →
        (polyEvalAt (M j) (projFirst q z)).eval (z ⟨q + j.val, by have := j.isLt; omega⟩) = 0}) ∈
      𝓝 (0 : Cn n) := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) hev_h) hev_M
    · exact hAna.1.mem_nhds h0U
    · exact ((isOpen_polydisc r').preimage (projFirst q).continuous).mem_nhds
        (by simpa [map_zero] using zero_mem_polydisc hr'_pos)
  obtain ⟨W₁, hW₁_sub, hW₁o, h0W₁⟩ := mem_nhds_iff.mp hW₁_mem
  have hdim_X : HasDimNearSet q X 0 := by
    have hdim_C : C.HasDimNear q := hasDimNear_of_dimWithBot_eq hCdim
    rwa [← hXC, SetGerm.hasDimNear_ofSet] at hdim_C
  obtain ⟨pt, ⟨hptX, hptW₁⟩, hman⟩ := hdim_X W₁ hW₁o h0W₁
  obtain ⟨_, W, O, φ_m, ψ_m, hWo, hptW, hOo, hφ_m, hψ_m, himg, hleft⟩ := hman
  let O' : Set (Cn q) := {u ∈ O | φ_m u ∈ W₁}
  let W' : Set (Cn n) := W ∩ W₁
  have hO'o : IsOpen O' := hφ_m.continuousOn.isOpen_inter_preimage hOo hW₁o
  have hO'ne : O'.Nonempty := by
    have hpt_img : pt ∈ φ_m '' O := by rw [himg]; exact ⟨hptX, hptW⟩
    obtain ⟨u_pt, hu_ptO, hu_pt_eq⟩ := hpt_img
    exact ⟨u_pt, hu_ptO, hu_pt_eq ▸ hptW₁⟩
  have hW'o : IsOpen W' := hWo.inter hW₁o
  have hmap' : Set.MapsTo φ_m O' W' := fun u ⟨huO, huW₁⟩ => by
    have hXW : φ_m u ∈ X ∩ W := by rw [← himg]; exact ⟨u, huO, rfl⟩
    exact ⟨hXW.2, huW₁⟩
  have hleft' : ∀ u ∈ O', ψ_m (φ_m u) = u := fun u hu => hleft u hu.1
  have hfin_fib : ∀ z' : Cn q, ({u ∈ O' | projFirst q (φ_m u) = z'}).Finite := by
    intro z'
    let F : Set (Cn q) := {u ∈ O' | projFirst q (φ_m u) = z'}
    change F.Finite
    by_cases hFne : F.Nonempty
    · obtain ⟨u₁, hu₁O', hu₁pf⟩ := hFne
      have hz'_poly : z' ∈ polydisc r' := by
        rw [← hu₁pf]
        exact (hW₁_sub hu₁O'.2).1.1.2
      have hq_z' := hball_q (hpoly_q hz'_poly)
      let rootsSet : Fin (n - q) → Finset ℂ := fun j => (polyEvalAt (M j) z').roots.toFinset
      let target : Set (Cn n) :=
        Set.range fun v : (j : Fin (n - q)) → ↥(rootsSet j) =>
          combineCoords z' (Cn.mk fun j => (v j).1)
      have hTarget_fin : target.Finite := Set.finite_range _
      have hImg_sub : φ_m '' F ⊆ target := by
        rintro _ ⟨u, ⟨huO', hupf⟩, rfl⟩
        have huW₁ := hW₁_sub huO'.2
        have huX : φ_m u ∈ X := (by rw [← himg]; exact ⟨u, huO'.1, rfl⟩ : φ_m u ∈ X ∩ W).1
        have hroot_j : ∀ j : Fin (n - q),
            (φ_m u) ⟨q + j.val, by have := j.isLt; omega⟩ ∈ rootsSet j := by
          intro j
          have hP_ne : polyEvalAt (M j) z' ≠ 0 := by
            intro h0
            have hc := congrArg (fun P => Polynomial.coeff P (M j).natDegree) h0
            rw [polyEvalAt_coeff_of_zero hq_z'.2.1, hq_z'.2.2.2 j, Polynomial.coeff_zero] at hc
            exact one_ne_zero hc
          change (φ_m u) ⟨q + j.val, _⟩ ∈ (polyEvalAt (M j) z').roots.toFinset
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          have hev := huW₁.2 j huX
          rwa [hupf] at hev
        refine ⟨fun j => ⟨(φ_m u) ⟨q + j.val, by have := j.isLt; omega⟩, hroot_j j⟩, ?_⟩
        dsimp only
        rw [← hupf]
        have hpr : (Cn.mk fun j : Fin (n - q) =>
            (φ_m u) ⟨q + j.val, by have := j.isLt; omega⟩) = projRest q (φ_m u) := by
          apply Cn.ext; intro j; rfl
        rw [hpr, combineCoords_proj]
      refine Set.Finite.of_finite_image (hTarget_fin.subset hImg_sub) ?_
      intro u₁ hu₁ u₂ hu₂ heq
      rw [← hleft' u₁ hu₁.1, ← hleft' u₂ hu₂.1, heq]
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      rw [hFne]
      exact Set.finite_empty
  obtain ⟨_, u₀, hu₀O', B, hB_sub, hBo, hpf_u₀B⟩ :=
    exists_open_image_or_infinite_fibre_of_holo le_rfl hO'o hO'ne hW'o
      (hφ_m.mono fun _ hu => hu.1) (hψ_m.mono Set.inter_subset_left) hmap' hleft' hfin_fib
  have hB_poly : B ⊆ polydisc r' := by
    intro z' hz'B
    obtain ⟨u, huO', rfl⟩ := hB_sub hz'B
    exact (hW₁_sub huO'.2).1.1.2
  have hB_zero : ∀ z' ∈ B, h.repFn z' = 0 := by
    intro z' hz'B
    obtain ⟨u, huO', rfl⟩ := hB_sub hz'B
    have huX : φ_m u ∈ X := (by rw [← himg]; exact ⟨u, huO'.1, rfl⟩ : φ_m u ∈ X ∩ W).1
    exact (hW₁_sub huO'.2).1.2 huX
  let z₀' : Cn q := projFirst q (φ_m u₀)
  have hz₀'_poly : z₀' ∈ polydisc r' := hB_poly hpf_u₀B
  have hev_z₀' : h.repFn =ᶠ[𝓝 z₀'] 0 :=
    Filter.eventually_of_mem (hBo.mem_nhds hpf_u₀B) hB_zero
  have h_all_zero := holo_eqOn_zero_of_convex (isOpen_polydisc r') (convex_polydisc r')
    (h.differentiableOn_repFn.mono fun z' hz' => (hball_q (hpoly_q hz')).1) hz₀'_poly hev_z₀'
  have hev_h0 : h.repFn =ᶠ[𝓝 (0 : Cn q)] 0 :=
    Filter.eventually_of_mem ((isOpen_polydisc r').mem_nhds (zero_mem_polydisc hr'_pos)) h_all_zero
  ext1
  rw [← h.coe_repFn]
  change (↑h.repFn : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
  rw [Filter.Germ.coe_eq]
  exact hev_h0

/-! ### 2. Simultaneous primitive linear combinations and fixed-projection `PrimeParamData` -/

private theorem isLocalization_fractionRing_of_finite_injective
    (R S : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) (FractionRing S) := by
  let L := FractionRing S
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hsr0 : algebraMap R S r ≠ 0 := fun h => hr0 (hinj (h.trans (map_zero _).symm))
    exact Ne.isUnit (fun h => hsr0 (IsFractionRing.injective S L (h.trans (map_zero _).symm)))
  · intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors S) z
    have hb0 : (b : S) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hbint : IsIntegral R (b : S) := Algebra.IsIntegral.isIntegral _
    let Pb := minpoly R (b : S)
    have hPb_irr : Irreducible Pb := minpoly.irreducible hbint
    have hPb_monic : Pb.Monic := minpoly.monic hbint
    have hc0 : Pb.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨Qb, hQb⟩ := Polynomial.X_dvd_iff.mpr h0
      rcases hPb_irr.isUnit_or_isUnit hQb with hXu | hQu
      · exact Polynomial.not_isUnit_X hXu
      · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hQu
        have hPb_eq : Pb = Polynomial.X := by
          have hC1 : Polynomial.C u = 1 := by
            have := congrArg Polynomial.leadingCoeff hQb
            rw [hPb_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
              one_mul, ← hu, Polynomial.leadingCoeff_C] at this
            rw [← this, map_one]
          rw [hQb, ← hu, hC1, mul_one]
        have haev := minpoly.aeval R (b : S)
        change Polynomial.aeval (b : S) Pb = 0 at haev
        rw [hPb_eq, Polynomial.aeval_X] at haev
        exact hb0 haev
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.X_dvd_sub_C (p := Pb)
    have hba : (b : S) * (-Polynomial.aeval (b : S) Q₁) = algebraMap R S (Pb.coeff 0) := by
      have haev := minpoly.aeval R (b : S)
      have hsub := congrArg (Polynomial.aeval (b : S)) hQ₁
      rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, haev, zero_sub] at hsub
      rw [mul_neg, ← hsub, neg_neg]
    refine ⟨(a * (-Polynomial.aeval (b : S) Q₁), ⟨algebraMap R S (Pb.coeff 0), Pb.coeff 0,
      mem_nonZeroDivisors_of_ne_zero hc0, rfl⟩), ?_⟩
    change z * algebraMap S L (algebraMap R S (Pb.coeff 0)) =
      algebraMap S L (a * (-Polynomial.aeval (b : S) Q₁))
    rw [← hba, map_mul, ← mul_assoc, hz, map_mul]
  · intro x y hxy
    obtain rfl := IsFractionRing.injective S L hxy
    exact ⟨1, rfl⟩

private theorem primitive_badRoots_of_alg
    (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] (hinjC : Function.Injective (algebraMap ℂ R))
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (hFaith : FaithfulSMul R (FractionRing S))
    (m : ℕ) (z_S : Fin m → S)
    (hsurj : ∀ s : S, ∃ gtilde : MvPolynomial (Fin m) R,
      s = MvPolynomial.eval₂Hom (algebraMap R S) z_S gtilde) :
    ∃ badRoots : Finset (AlgebraicClosure (FractionRing R)),
      ∀ t : ℂ,
        algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))
          (algebraMap R (FractionRing R) (algebraMap ℂ R t)) ∉ badRoots →
        let _ : FaithfulSMul R (FractionRing S) := hFaith
        let _ : Algebra (FractionRing R) (FractionRing S) :=
          FractionRing.liftAlgebra R (FractionRing S)
        let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (t ^ (j : ℕ))) * z_S j
        IntermediateField.adjoin (FractionRing R)
          ({algebraMap S (FractionRing S) ξ_S} : Set (FractionRing S)) = ⊤ := by
  classical
  let K := FractionRing R
  let L := FractionRing S
  let _ : FaithfulSMul R L := hFaith
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hcharR : CharZero R := charZero_of_injective_algebraMap hinjC
  have hcharK : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hloc := isLocalization_fractionRing_of_finite_injective R S hinj
  have hfinKL : FiniteDimensional K L :=
    Module.Finite.of_isLocalization R S (nonZeroDivisors R)
  have hsepKL : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  let F' := AlgebraicClosure K
  let _ : Fintype (L →ₐ[K] F') := inferInstance
  let z_L : Fin m → L := fun j => algebraMap S L (z_S j)
  have h_sep_pts : ∀ (φ₁ φ₂ : L →ₐ[K] F'), (∀ j, φ₁ (z_L j) = φ₂ (z_L j)) → φ₁ = φ₂ := by
    intro φ₁ φ₂ hagree
    have hagree_S : ∀ s : S, φ₁ (algebraMap S L s) = φ₂ (algebraMap S L s) := by
      intro s
      obtain ⟨gtilde, hs_eq⟩ := hsurj s
      have heq_L : algebraMap S L s = MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde := by
        rw [hs_eq, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
        congr 1
      rw [heq_L]
      change φ₁.toRingHom (MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde) =
        φ₂.toRingHom (MvPolynomial.eval₂Hom (algebraMap R L) z_L gtilde)
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, ← RingHom.comp_apply,
        MvPolynomial.comp_eval₂Hom]
      have hcomp1 : φ₁.toRingHom.comp (algebraMap R L) =
          (algebraMap K F').comp (algebraMap R K) := by
        ext a
        change φ₁ (algebraMap R L a) = algebraMap K F' (algebraMap R K a)
        rw [IsScalarTower.algebraMap_apply R K L, φ₁.commutes]
      have hcomp2 : φ₂.toRingHom.comp (algebraMap R L) =
          (algebraMap K F').comp (algebraMap R K) := by
        ext a
        change φ₂ (algebraMap R L a) = algebraMap K F' (algebraMap R K a)
        rw [IsScalarTower.algebraMap_apply R K L, φ₂.commutes]
      have hagree' : (fun j => φ₁.toRingHom (z_L j)) = (fun j => φ₂.toRingHom (z_L j)) :=
        funext hagree
      rw [hcomp1, hcomp2, hagree']
    ext x
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors S) x
    have hb0 : algebraMap S L (b : S) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective S L (h0.trans (map_zero _).symm))
    have hφ1b : φ₁ (algebraMap S L (b : S)) ≠ 0 := by
      intro h0
      exact hb0 (φ₁.injective (h0.trans (map_zero _).symm))
    have hmul : φ₁ x * φ₁ (algebraMap S L (b : S)) = φ₂ x * φ₁ (algebraMap S L (b : S)) := by
      calc φ₁ x * φ₁ (algebraMap S L (b : S))
          = φ₁ (x * algebraMap S L (b : S)) := (map_mul _ _ _).symm
        _ = φ₁ (algebraMap S L a) := by rw [hx]
        _ = φ₂ (algebraMap S L a) := hagree_S a
        _ = φ₂ (x * algebraMap S L (b : S)) := by rw [hx]
        _ = φ₂ x * φ₂ (algebraMap S L (b : S)) := map_mul _ _ _
        _ = φ₂ x * φ₁ (algebraMap S L (b : S)) := by rw [hagree_S b]
    exact mul_right_cancel₀ hφ1b hmul
  let ιCF' : ℂ →+* F' := (algebraMap K F').comp ((algebraMap R K).comp (algebraMap ℂ R))
  let P_diff : (L →ₐ[K] F') × (L →ₐ[K] F') → Polynomial F' := fun e =>
    ∑ j : Fin m, Polynomial.C (e.1 (z_L j) - e.2 (z_L j)) * Polynomial.X ^ (j : ℕ)
  have hP_diff_ne : ∀ e : (L →ₐ[K] F') × (L →ₐ[K] F'), e.1 ≠ e.2 → P_diff e ≠ 0 := by
    intro e hne h0
    apply hne
    apply h_sep_pts
    intro j
    have hc := congrArg (fun P => Polynomial.coeff P (j : ℕ)) h0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using sub_eq_zero.mp (by simpa using hc)
    · intro i _ hij
      simp [Fin.val_ne_of_ne hij.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  let badRoots : Finset F' :=
    (Finset.univ.filter fun e : (L →ₐ[K] F') × (L →ₐ[K] F') => e.1 ≠ e.2).biUnion
      fun e => (P_diff e).roots.toFinset
  refine ⟨badRoots, fun t ht_not => ?_⟩
  let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (t ^ (j : ℕ))) * z_S j
  let ξ_L : L := algebraMap S L ξ_S
  have hξ_L_eq : ξ_L = ∑ j : Fin m, algebraMap R L (algebraMap ℂ R (t ^ (j : ℕ))) * z_L j := by
    dsimp only [ξ_L, ξ_S, z_L]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, IsScalarTower.algebraMap_apply R S L]
  have hξ_inj : Function.Injective fun φ₁ : L →ₐ[K] F' => φ₁ ξ_L := by
    intro φ₁ φ₂ hagree
    by_contra hne
    have hconst : ∀ (φ : L →ₐ[K] F') (j : Fin m),
        φ (algebraMap R L (algebraMap ℂ R (t ^ (j : ℕ)))) = (ιCF' t) ^ (j : ℕ) := by
      intro φ j
      have h1 : algebraMap R L (algebraMap ℂ R (t ^ (j : ℕ))) =
          algebraMap K L (algebraMap R K (algebraMap ℂ R (t ^ (j : ℕ)))) :=
        IsScalarTower.algebraMap_apply R K L _
      rw [h1, φ.commutes]
      change (algebraMap K F') (algebraMap R K (algebraMap ℂ R (t ^ (j : ℕ)))) = _
      rw [map_pow, map_pow, map_pow]
      rfl
    have heval_diff : (P_diff (φ₁, φ₂)).eval (ιCF' t) = 0 := by
      have hsub : φ₁ ξ_L - φ₂ ξ_L = 0 := sub_eq_zero.mpr hagree
      rw [hξ_L_eq, map_sum, map_sum, ← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      simp only [P_diff, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, hconst φ₁ j, hconst φ₂ j]
      ring
    apply ht_not
    rw [Finset.mem_biUnion]
    refine ⟨(φ₁, φ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_diff_ne (φ₁, φ₂) hne),
      Polynomial.IsRoot.def]
    exact heval_diff
  exact (Field.primitive_element_iff_algHom_eq_of_eval' K F' (fun _ => IsAlgClosed.splits _) ξ_L).mpr
    hξ_inj

private theorem primitive_param_of_alg
    (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] (hinjC : Function.Injective (algebraMap ℂ R))
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (m : ℕ) (z_S : Fin m → S)
    (hsurj : ∀ s : S, ∃ gtilde : MvPolynomial (Fin m) R,
      s = MvPolynomial.eval₂Hom (algebraMap R S) z_S gtilde) :
    ∃ (c_prim : Fin m → ℂ) (δ : R) (Q_coord : Fin m → Polynomial R)
      (U_bez V_bez : Polynomial R),
      let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (c_prim j)) * z_S j
      let P_prim : Polynomial R := minpoly R ξ_S
      let discRes : R := P_prim.resultant P_prim.derivative
      δ ≠ 0 ∧ discRes ≠ 0 ∧
      (∀ j : Fin m, (Q_coord j).degree < (P_prim.natDegree : WithBot ℕ)) ∧
      (∀ j : Fin m, algebraMap R S δ * z_S j - Polynomial.aeval ξ_S (Q_coord j) = 0) ∧
      U_bez * P_prim + V_bez * P_prim.derivative = Polynomial.C discRes := by
  classical
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  let K := FractionRing R
  let L := FractionRing S
  let hFaithL : FaithfulSMul R L := inferInstance
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hcharR : CharZero R := charZero_of_injective_algebraMap hinjC
  have hcharK : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hloc := isLocalization_fractionRing_of_finite_injective R S hinj
  have hfinKL : FiniteDimensional K L :=
    Module.Finite.of_isLocalization R S (nonZeroDivisors R)
  have hsepKL : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  obtain ⟨badRoots, hbad⟩ :=
    primitive_badRoots_of_alg R S hinjC hinj hFaithL m z_S hsurj
  let ιCF' : ℂ →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp ((algebraMap R K).comp (algebraMap ℂ R))
  have hιCF'_inj : Function.Injective ιCF' :=
    (RingHom.injective (algebraMap K (AlgebraicClosure K))).comp
      ((IsFractionRing.injective R K).comp hinjC)
  have hbad_fin : (ιCF' ⁻¹' (badRoots : Set (AlgebraicClosure K))).Finite :=
    badRoots.finite_toSet.preimage hιCF'_inj.injOn
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  let c_prim : Fin m → ℂ := fun j => t ^ (j : ℕ)
  let ξ_S : S := ∑ j : Fin m, algebraMap R S (algebraMap ℂ R (c_prim j)) * z_S j
  let ξ_L : L := algebraMap S L ξ_S
  have hprim : IntermediateField.adjoin K {ξ_L} = ⊤ := hbad t ht.2
  let pb0 := IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral ξ_L : IsIntegral K ξ_L)
  let pb : PowerBasis K L :=
    pb0.map ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv)
  have hpb_gen : pb.gen = ξ_L := by simp [pb, pb0]
  have hξ_S_int : IsIntegral R ξ_S := Algebra.IsIntegral.isIntegral ξ_S
  have hξ_L_int : IsIntegral R ξ_L := hξ_S_int.algebraMap
  have hpb_int : IsIntegral R pb.gen := by rw [hpb_gen]; exact hξ_L_int
  have hdiscr_int : IsIntegral R (Algebra.discr K pb.basis) := by
    refine Algebra.discr_isIntegral K fun i => ?_
    rw [pb.basis_eq_pow, hpb_gen]
    exact hξ_L_int.pow i
  obtain ⟨δ, hδ_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdiscr_int
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hu : IsUnit (algebraMap R K δ) := by
      rw [hδ_eq]
      exact Algebra.discr_isUnit_of_basis K pb.basis
    rw [h0, map_zero] at hu
    exact not_isUnit_zero hu
  let P_prim : Polynomial R := minpoly R ξ_S
  have hP_prim_monic : P_prim.Monic := minpoly.monic hξ_S_int
  have hP_prim_irrK : Irreducible (P_prim.map (algebraMap R K)) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L hξ_S_int]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral ξ_L)
  have hQ_ex : ∀ j : Fin m, ∃ Q : Polynomial R,
      Q.degree < (P_prim.natDegree : WithBot ℕ) ∧
        algebraMap R S δ * z_S j - Polynomial.aeval ξ_S Q = 0 := by
    intro j
    let z_L : L := algebraMap S L (z_S j)
    have hz_int : IsIntegral R z_L := (Algebra.IsIntegral.isIntegral (z_S j)).algebraMap
    have hmem_adj : Algebra.discr K pb.basis • z_L ∈ Algebra.adjoin R ({pb.gen} : Set L) :=
      Algebra.discr_mul_isIntegral_mem_adjoin K hpb_int hz_int
    rw [hpb_gen, Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
    obtain ⟨Q₀, hQ₀⟩ := hmem_adj
    let Q := Q₀ %ₘ P_prim
    refine ⟨Q, ?_, ?_⟩
    · rw [← Polynomial.degree_eq_natDegree hP_prim_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt Q₀ hP_prim_monic
    · apply IsFractionRing.injective S L
      rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply R S L]
      have hLHS_L : algebraMap S L (Polynomial.aeval ξ_S Q) = Polynomial.aeval ξ_L Q := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
      rw [hLHS_L]
      have hQ_aeval : Polynomial.aeval ξ_L Q = Polynomial.aeval ξ_L Q₀ := by
        have hdiv := Polynomial.modByMonic_eq_sub_mul_div Q₀ P_prim
        change Polynomial.aeval ξ_L (Q₀ %ₘ P_prim) = _
        rw [hdiv, map_sub, map_mul]
        have hP_L : Polynomial.aeval ξ_L P_prim = 0 := by
          have haevS : Polynomial.aeval ξ_S P_prim = 0 := minpoly.aeval R ξ_S
          have h := congrArg (algebraMap S L) haevS
          rw [map_zero] at h
          rw [← h, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
          congr 1
        rw [hP_L, zero_mul, sub_zero]
      have hQ₀' : Polynomial.aeval ξ_L Q₀ = Algebra.discr K pb.basis • z_L := hQ₀
      rw [hQ_aeval, hQ₀']
      have hsmul : Algebra.discr K pb.basis • z_L = algebraMap R L δ * z_L := by
        rw [Algebra.smul_def, ← hδ_eq, IsScalarTower.algebraMap_apply R K L]
      rw [hsmul]
      exact sub_self _
  choose Q_coord hQ_coord_deg hQ_coord_mem using hQ_ex
  let discRes : R := P_prim.resultant P_prim.derivative
  have hmap_res : algebraMap R K discRes =
      (P_prim.map (algebraMap R K)).resultant (P_prim.map (algebraMap R K)).derivative := by
    have hm : (P_prim.map (algebraMap R K)).natDegree = P_prim.natDegree :=
      hP_prim_monic.natDegree_map (algebraMap R K)
    have hn : ((P_prim.map (algebraMap R K)).derivative).natDegree =
        P_prim.derivative.natDegree := by
      rw [Polynomial.derivative_map]
      exact Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) P_prim.derivative
    have h_eq : (P_prim.map (algebraMap R K)).resultant
        (P_prim.map (algebraMap R K)).derivative =
        (P_prim.map (algebraMap R K)).resultant (P_prim.derivative.map (algebraMap R K))
          P_prim.natDegree P_prim.derivative.natDegree := by
      conv_lhs => rw [Polynomial.resultant, hm, hn, Polynomial.derivative_map]
      rfl
    rw [h_eq, Polynomial.resultant_map_map P_prim P_prim.derivative P_prim.natDegree
      P_prim.derivative.natDegree (algebraMap R K)]
  have hsep : (P_prim.map (algebraMap R K)).Separable := hP_prim_irrK.separable
  have hdiscRes_ne : discRes ≠ 0 := fun h0 => by
    have hresK : (P_prim.map (algebraMap R K)).resultant
        (P_prim.map (algebraMap R K)).derivative = 0 := by
      rw [← hmap_res, h0, map_zero]
    rw [Polynomial.resultant_eq_zero_iff] at hresK
    exact hresK.2 hsep
  have hP_prim_deg : 1 ≤ P_prim.natDegree := minpoly.natDegree_pos hξ_S_int
  obtain ⟨U_bez, V_bez, _, _, hbez0⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant P_prim P_prim.derivative le_rfl le_rfl
      (Or.inl (by omega))
  have hbez : U_bez * P_prim + V_bez * P_prim.derivative = Polynomial.C discRes := by
    rw [← hbez0]
    ring
  exact ⟨c_prim, δ, Q_coord, U_bez, V_bez, hδ_ne, hdiscRes_ne, hQ_coord_deg, hQ_coord_mem, hbez⟩

private theorem exists_badRoots_primitive_coeffs {n q : ℕ} (hq : q ≤ n)
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (hinj : Function.Injective ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom))
    (hfin : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p)) :
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom).toAlgebra
    let _ : IsDomain (HoloGerm n ⧸ p) := Ideal.Quotient.isDomain p
    let K := FractionRing (HoloGerm q)
    let L := FractionRing (HoloGerm n ⧸ p)
    let _ : FaithfulSMul (HoloGerm q) L :=
      (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L).mpr
        ((IsFractionRing.injective (HoloGerm n ⧸ p) L).comp hinj)
    let _ : Algebra K L := FractionRing.liftAlgebra (HoloGerm q) L
    ∃ badRoots : Finset (AlgebraicClosure K),
      ∀ t : ℂ,
        algebraMap K (AlgebraicClosure K) (algebraMap (HoloGerm q) K (algebraMap ℂ (HoloGerm q) t)) ∉
          badRoots →
        let ξ : HoloGerm n :=
          ∑ j : Fin (n - q), (t ^ (j : ℕ)) • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩
        IntermediateField.adjoin K
          ({algebraMap (HoloGerm n ⧸ p) L (Ideal.Quotient.mk p ξ)} : Set L) = ⊤ := by
  classical
  let φ_base : HoloGerm q →+* HoloGerm n ⧸ p :=
    (Ideal.Quotient.mk p).comp (embedHoloGermUp hq).toRingHom
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) := φ_base.toAlgebra
  let _ : IsDomain (HoloGerm n ⧸ p) := Ideal.Quotient.isDomain p
  have hinjC : Function.Injective (algebraMap ℂ (HoloGerm q)) := fun c₁ c₂ h => by
    have := congrArg (HoloGerm.eval0AlgHom q) h
    simpa using this
  let z_S : Fin (n - q) → HoloGerm n ⧸ p := fun j =>
    Ideal.Quotient.mk p (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  let P_coord : Fin (n - q) → Polynomial (HoloGerm q) := fun j => minpoly (HoloGerm q) (z_S j)
  have hP_coord_dist : ∀ j : Fin (n - q), IsDistinguishedPoly (P_coord j) := fun j =>
    (distinguished_minpoly_of_mem_maxIdeal hp hinj hfin
      (coordGerm_mem_maxIdeal n ⟨q + j.val, by have := j.isLt; omega⟩)).1
  have hP_coord_mem : ∀ j : Fin (n - q), polyToHoloGermAt hq j (P_coord j) ∈ p := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt]
    change (Ideal.Quotient.mk p)
        (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (P_coord j)) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) (z_S j)
  have hsurj : ∀ s : HoloGerm n ⧸ p, ∃ gtilde : MvPolynomial (Fin (n - q)) (HoloGerm q),
      s = MvPolynomial.eval₂Hom φ_base z_S gtilde := by
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨gtilde, hgtilde⟩ := multivariable_weierstrass_reduction hq P_coord hP_coord_dist g
    refine ⟨gtilde, ?_⟩
    have hspan_le : Ideal.span (Set.range fun j : Fin (n - q) =>
        polyToHoloGermAt hq j (P_coord j)) ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hP_coord_mem j
    have hev_eq : Ideal.Quotient.mk p (evalMvPolyHoloGerm hq gtilde) =
        MvPolynomial.eval₂Hom φ_base z_S gtilde := by
      change (Ideal.Quotient.mk p)
          (MvPolynomial.eval₂Hom (embedHoloGermUp hq).toRingHom
            (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) gtilde) = _
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    have hdiff : Ideal.Quotient.mk p (g - evalMvPolyHoloGerm hq gtilde) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hspan_le hgtilde)
    rw [map_sub, hev_eq, sub_eq_zero] at hdiff
    exact hdiff
  let L := FractionRing (HoloGerm n ⧸ p)
  let hFaith : FaithfulSMul (HoloGerm q) L :=
    (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L).mpr
      ((IsFractionRing.injective (HoloGerm n ⧸ p) L).comp hinj)
  obtain ⟨badRoots, hbad⟩ :=
    @primitive_badRoots_of_alg (HoloGerm q) (HoloGerm n ⧸ p) _ _ _ _ hinjC _
      (Ideal.Quotient.isDomain p) φ_base.toAlgebra hfin hinj hFaith (n - q) z_S hsurj
  refine ⟨badRoots, fun t ht_not => ?_⟩
  have hξ_eq : Ideal.Quotient.mk p
      (∑ j : Fin (n - q), (t ^ (j : ℕ)) • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) =
      ∑ j : Fin (n - q),
        algebraMap (HoloGerm q) (HoloGerm n ⧸ p) (algebraMap ℂ (HoloGerm q) (t ^ (j : ℕ))) *
          z_S j := by
    dsimp only [z_S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    congr 1
    change Ideal.Quotient.mk p (algebraMap ℂ (HoloGerm n) (t ^ (j : ℕ))) =
      φ_base (algebraMap ℂ (HoloGerm q) (t ^ (j : ℕ)))
    simp [φ_base, AlgHom.commutes]
  dsimp only
  rw [hξ_eq]
  exact hbad t ht_not

/-- Existence of a `ℂ`-linear combination `ξ = ∑ c_j z_{q+j}` generating both fraction field
extensions `Frac(O_n ⧸ p₁)` and `Frac(O_n ⧸ p₂)` over `Frac(O_q)`. -/
theorem exists_simultaneous_primitive_coeffs {n q : ℕ} (hq_lt : q < n)
    {p₁ p₂ : Ideal (HoloGerm n)} (hp₁ : p₁.IsPrime) (hp₂ : p₂.IsPrime)
    (hinj₁ : Function.Injective ((Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hinj₂ : Function.Injective ((Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hfin₁ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₁) :=
      ((Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p₁))
    (hfin₂ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₂) :=
      ((Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p₂)) :
    ∃ c : Fin (n - q) → ℂ,
      let ξ : HoloGerm n := ∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩
      (let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₁) :=
        ((Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
       let _ : IsDomain (HoloGerm n ⧸ p₁) := Ideal.Quotient.isDomain p₁
       let K := FractionRing (HoloGerm q)
       let L₁ := FractionRing (HoloGerm n ⧸ p₁)
       let _ : FaithfulSMul (HoloGerm q) L₁ :=
         (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₁).mpr
           ((IsFractionRing.injective (HoloGerm n ⧸ p₁) L₁).comp hinj₁)
       let _ : Algebra K L₁ := FractionRing.liftAlgebra (HoloGerm q) L₁
       IntermediateField.adjoin K
         ({algebraMap (HoloGerm n ⧸ p₁) L₁ (Ideal.Quotient.mk p₁ ξ)} : Set L₁) = ⊤) ∧
      (let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₂) :=
        ((Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
       let _ : IsDomain (HoloGerm n ⧸ p₂) := Ideal.Quotient.isDomain p₂
       let K := FractionRing (HoloGerm q)
       let L₂ := FractionRing (HoloGerm n ⧸ p₂)
       let _ : FaithfulSMul (HoloGerm q) L₂ :=
         (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₂).mpr
           ((IsFractionRing.injective (HoloGerm n ⧸ p₂) L₂).comp hinj₂)
       let _ : Algebra K L₂ := FractionRing.liftAlgebra (HoloGerm q) L₂
       IntermediateField.adjoin K
         ({algebraMap (HoloGerm n ⧸ p₂) L₂ (Ideal.Quotient.mk p₂ ξ)} : Set L₂) = ⊤) := by
  classical
  obtain ⟨bad₁, hbad₁⟩ := exists_badRoots_primitive_coeffs hq_lt.le hp₁ hinj₁ hfin₁
  obtain ⟨bad₂, hbad₂⟩ := exists_badRoots_primitive_coeffs hq_lt.le hp₂ hinj₂ hfin₂
  let K := FractionRing (HoloGerm q)
  let F' := AlgebraicClosure K
  let ιCF' : ℂ →+* F' :=
    (algebraMap K F').comp ((algebraMap (HoloGerm q) K).comp (algebraMap ℂ (HoloGerm q)))
  have hinjC : Function.Injective (algebraMap ℂ (HoloGerm q)) := fun c₁ c₂ h => by
    have := congrArg (HoloGerm.eval0AlgHom q) h
    simpa using this
  have hιCF'_inj : Function.Injective ιCF' :=
    (RingHom.injective (algebraMap K F')).comp
      ((IsFractionRing.injective (HoloGerm q) K).comp hinjC)
  let badAll : Finset F' := bad₁ ∪ bad₂
  have hbad_fin : (ιCF' ⁻¹' (badAll : Set F')).Finite :=
    badAll.finite_toSet.preimage hιCF'_inj.injOn
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht1 : ιCF' t ∉ bad₁ := fun hm => ht.2 (Finset.mem_union_left bad₂ hm)
  have ht2 : ιCF' t ∉ bad₂ := fun hm => ht.2 (Finset.mem_union_right bad₁ hm)
  exact ⟨fun j : Fin (n - q) => t ^ (j : ℕ), hbad₁ t ht1, hbad₂ t ht2⟩

/-- Construction of fixed-projection `PrimeParamData p` (`D.q = q`, `D.A = refl`) whenever
`O_q → O_n ⧸ p` is injective and finite. -/
theorem exists_fixedProj_primeParamData {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {p : Ideal (HoloGerm n)} (hp : p.IsPrime)
    (hinj : Function.Injective ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hfin : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) :=
      ((Ideal.Quotient.mk p).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p)) :
    ∃ D : PrimeParamData p, D.q = q ∧ D.A = ContinuousLinearEquiv.refl ℂ (Cn n) := by
  classical
  have _ := hq_pos
  let A : Cn n ≃L[ℂ] Cn n := ContinuousLinearEquiv.refl ℂ (Cn n)
  have hp'_eq : p.comap (comapCLEHoloGerm A).toRingHom = p := comap_comapCLEHoloGerm_refl p
  let φ_base : HoloGerm q →+* HoloGerm n ⧸ p :=
    (Ideal.Quotient.mk p).comp (embedHoloGermUp hq_lt.le).toRingHom
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p) := φ_base.toAlgebra
  let _ : IsDomain (HoloGerm n ⧸ p) := Ideal.Quotient.isDomain p
  let z_coord : Fin (n - q) → HoloGerm n ⧸ p := fun j =>
    Ideal.Quotient.mk p (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  let P_coord : Fin (n - q) → Polynomial (HoloGerm q) := fun j => minpoly (HoloGerm q) (z_coord j)
  have hP_coord_dist : ∀ j : Fin (n - q), IsDistinguishedPoly (P_coord j) := fun j =>
    (distinguished_minpoly_of_mem_maxIdeal hp hinj hfin
      (coordGerm_mem_maxIdeal n ⟨q + j.val, by have := j.isLt; omega⟩)).1
  have hP_coord_mem : ∀ j : Fin (n - q), polyToHoloGermAt hq_lt.le j (P_coord j) ∈ p := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt]
    change (Ideal.Quotient.mk p)
        (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (P_coord j)) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) (z_coord j)
  have hinjC : Function.Injective (algebraMap ℂ (HoloGerm q)) := fun c₁ c₂ h => by
    have := congrArg (HoloGerm.eval0AlgHom q) h
    simpa using this
  have hsurj : ∀ s : HoloGerm n ⧸ p, ∃ gtilde : MvPolynomial (Fin (n - q)) (HoloGerm q),
      s = MvPolynomial.eval₂Hom φ_base z_coord gtilde := by
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨gtilde, hgtilde⟩ := multivariable_weierstrass_reduction hq_lt.le P_coord hP_coord_dist g
    refine ⟨gtilde, ?_⟩
    have hspan_le : Ideal.span (Set.range fun j : Fin (n - q) =>
        polyToHoloGermAt hq_lt.le j (P_coord j)) ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hP_coord_mem j
    have hev_eq : Ideal.Quotient.mk p (evalMvPolyHoloGerm hq_lt.le gtilde) =
        MvPolynomial.eval₂Hom φ_base z_coord gtilde := by
      change (Ideal.Quotient.mk p)
          (MvPolynomial.eval₂Hom (embedHoloGermUp hq_lt.le).toRingHom
            (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) gtilde) = _
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    have hdiff : Ideal.Quotient.mk p (g - evalMvPolyHoloGerm hq_lt.le gtilde) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hspan_le hgtilde)
    rw [map_sub, hev_eq, sub_eq_zero] at hdiff
    exact hdiff
  obtain ⟨c_prim, δ, Q_coord, U_bez, V_bez, hδ_ne, hdiscRes_ne,
      hQ_coord_deg, hQ_coord_mem_S, hbez⟩ :=
    @primitive_param_of_alg (HoloGerm q) (HoloGerm n ⧸ p) _ _ _ _ hinjC _
      (Ideal.Quotient.isDomain p) φ_base.toAlgebra hfin hinj (n - q) z_coord hsurj
  let ξ : HoloGerm n := ∑ j : Fin (n - q), c_prim j • coordGerm n ⟨q + j.val, by omega⟩
  let ξ_S : HoloGerm n ⧸ p := Ideal.Quotient.mk p ξ
  have hξ_eq : ξ_S =
      ∑ j : Fin (n - q), algebraMap (HoloGerm q) (HoloGerm n ⧸ p)
        (algebraMap ℂ (HoloGerm q) (c_prim j)) * z_coord j := by
    dsimp only [ξ_S, ξ, z_coord]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    congr 1
    change Ideal.Quotient.mk p (algebraMap ℂ (HoloGerm n) (c_prim j)) =
      φ_base (algebraMap ℂ (HoloGerm q) (c_prim j))
    simp [φ_base, AlgHom.commutes]
  rw [← hξ_eq] at hdiscRes_ne hQ_coord_deg hQ_coord_mem_S hbez
  let P_prim : Polynomial (HoloGerm q) := minpoly (HoloGerm q) ξ_S
  have hξ_max : ξ ∈ maxIdeal n :=
    (maxIdeal n).sum_mem fun j _ =>
      (maxIdeal n).smul_mem _ (coordGerm_mem_maxIdeal n _)
  have hP_prim_spec := distinguished_minpoly_of_mem_maxIdeal hp hinj hfin hξ_max
  have hP_prim_dist : IsDistinguishedPoly P_prim := hP_prim_spec.1
  have hP_prim_deg : 1 ≤ P_prim.natDegree := hP_prim_spec.2.1
  have hP_prim_mem : evalPolyHoloGerm hq_lt.le ξ P_prim ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, evalPolyHoloGerm]
    change (Ideal.Quotient.mk p)
        (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom ξ P_prim) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) ξ_S
  have hfaithful : FaithfulSMul (HoloGerm q) (HoloGerm n ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective (HoloGerm q) (HoloGerm n ⧸ p)).mpr hinj
  have : Module.IsTorsionFree (HoloGerm q) (HoloGerm n ⧸ p) :=
    @FaithfulSMul.to_isTorsionFree (HoloGerm q) (HoloGerm n ⧸ p) _ _ _ hfaithful _ _
  have hdvd : ∀ H : Polynomial (HoloGerm q), evalPolyHoloGerm hq_lt.le ξ H ∈ p → P_prim ∣ H := by
    intro H hH
    have haev : Polynomial.aeval ξ_S H = 0 := by
      rw [Polynomial.aeval_def]
      have hmk : Ideal.Quotient.mk p (evalPolyHoloGerm hq_lt.le ξ H) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hH
      change Ideal.Quotient.mk p (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom ξ H) = 0
        at hmk
      rw [Polynomial.hom_eval₂] at hmk
      exact hmk
    exact minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral ξ_S) haev
  have hQ_coord_mem : ∀ j : Fin (n - q),
      embedHoloGermUp hq_lt.le δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
        evalPolyHoloGerm hq_lt.le ξ (Q_coord j) ∈ p := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
    change φ_base δ * z_coord j -
      (Ideal.Quotient.mk p) (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom ξ (Q_coord j)) = 0
    rw [Polynomial.hom_eval₂]
    exact hQ_coord_mem_S j
  refine ⟨{
    q := q
    hq_le := hq_lt.le
    A := A
    inj_base := by rw [hp'_eq]; exact hinj
    finite_base := by dsimp only; rw [hp'_eq]; exact hfin
    P_coord := P_coord
    hP_coord_dist := hP_coord_dist
    hP_coord_mem := fun j => by rw [hp'_eq]; exact hP_coord_mem j
    c_prim := c_prim
    P_prim := P_prim
    hP_prim_dist := hP_prim_dist
    hP_prim_deg := hP_prim_deg
    hP_prim_mem := by rw [hp'_eq]; exact hP_prim_mem
    δ := δ
    discRes := P_prim.resultant P_prim.derivative
    hδ_ne := hδ_ne
    hdiscRes_ne := hdiscRes_ne
    Q_coord := Q_coord
    hQ_coord_deg := hQ_coord_deg
    hQ_coord_mem := fun j => by rw [hp'_eq]; exact hQ_coord_mem j
    U_bez := U_bez
    V_bez := V_bez
    hbez := hbez
    dvd_P_prim_of_mem := fun H hH => by rw [hp'_eq] at hH; exact hdvd H hH
  }, rfl, rfl⟩

/-! ### 3. Cauchy root bound and holomorphic implicit root splitting -/

/-- Cauchy root bound on a small polydisc `polydisc r'` for a distinguished polynomial `P` of
positive degree. -/
theorem cauchy_root_bound_of_distinguished {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : IsDistinguishedPoly P) (hdeg : 1 ≤ P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∃ r' : Fin q → ℝ, (∀ i : Fin q, 0 < r' i) ∧
      (∀ j ≤ P.natDegree, polydisc r' ⊆ (P.coeff j).repDom) ∧
      (∀ z' ∈ polydisc r', (P.coeff P.natDegree).repFn z' = 1) ∧
      ∀ z' ∈ polydisc r', ∀ w : ℂ, (polyEvalAt P z').eval w = 0 → ‖w‖ < ε := by
  let m : ℕ := P.natDegree
  have h_dom : ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ j ≤ m, z' ∈ (P.coeff j).repDom := by
    have hk : ∀ j ∈ Finset.range (m + 1), ∀ᶠ z' in 𝓝 (0 : Cn q), z' ∈ (P.coeff j).repDom :=
      fun j _ => (P.coeff j).isOpen_repDom.mem_nhds (P.coeff j).zero_mem_repDom
    filter_upwards [(Filter.eventually_all_finset _).mpr hk] with z' hz' j hj
    exact hz' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h_lead : ∀ᶠ z' in 𝓝 (0 : Cn q), (P.coeff m).repFn z' = 1 := by
    rw [show P.coeff m = 1 from hP.monic.coeff_natDegree]
    exact repFn_eventually_one
  have h_low : ∀ᶠ z' in 𝓝 (0 : Cn q),
      ∀ k ∈ Finset.range m, ‖(P.coeff k).repFn z'‖ < ε ^ (m - k) / (m : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    rw [Finset.mem_range] at hk
    let hc := P.coeff k
    have hcont : ContinuousAt hc.repFn (0 : Cn q) :=
      hc.differentiableOn_repFn.continuousOn.continuousAt (hc.isOpen_repDom.mem_nhds hc.zero_mem_repDom)
    have h0 : hc.repFn (0 : Cn q) = 0 := by
      have hv : hc.repFn 0 = hc.eval0 := congrArg Filter.Germ.value hc.coe_repFn
      rw [hv, ← mem_maxIdeal_iff]
      exact hP.mem hk
    have hpos : (0 : ℝ) < ε ^ (m - k) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hdeg
      positivity
    have htend : Filter.Tendsto (fun z' => ‖hc.repFn z'‖) (𝓝 (0 : Cn q)) (𝓝 0) := by
      simpa [h0] using hcont.norm.tendsto
    exact htend.eventually (gt_mem_nhds hpos)
  have hev : ∀ᶠ z' in 𝓝 (0 : Cn q),
      (∀ j ≤ m, z' ∈ (P.coeff j).repDom) ∧ (P.coeff m).repFn z' = 1 ∧
      (∀ k ∈ Finset.range m, ‖(P.coeff k).repFn z'‖ < ε ^ (m - k) / (m : ℝ)) := by
    filter_upwards [h_dom, h_lead, h_low] with z' h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hev
  let r' : Fin q → ℝ := fun _ => R / (q + 1 : ℝ)
  have hr'_pos : ∀ i : Fin q, 0 < r' i := fun _ => by positivity
  have hpoly_ball : polydisc r' ⊆ Metric.ball (0 : Cn q) R := polydisc_subset_ball_uniform hR
  refine ⟨r', hr'_pos, fun j hj z' hz' => (hball (hpoly_ball hz')).1 j hj,
    fun z' hz' => (hball (hpoly_ball hz')).2.1, fun z' hz' w hw => ?_⟩
  by_contra hge
  push Not at hge
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hε hge
  have hprop := hball (hpoly_ball hz')
  have hev_poly : (polyEvalAt P z').eval w =
      w ^ m + ∑ k ∈ Finset.range m, (P.coeff k).repFn z' * w ^ k := by
    simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    change (∑ k ∈ Finset.range (m + 1), (P.coeff k).repFn z' * w ^ k) = _
    rw [Finset.sum_range_succ, hprop.2.1, one_mul, add_comm]
  have hw_pow : w ^ m = -∑ k ∈ Finset.range m, (P.coeff k).repFn z' * w ^ k := by
    rw [hev_poly] at hw
    exact eq_neg_of_add_eq_zero_left hw
  have hnorm_le : ‖w‖ ^ m ≤ ∑ k ∈ Finset.range m, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k := by
    calc ‖w‖ ^ m = ‖w ^ m‖ := (norm_pow w m).symm
      _ = ‖∑ k ∈ Finset.range m, (P.coeff k).repFn z' * w ^ k‖ := by rw [hw_pow, norm_neg]
      _ ≤ ∑ k ∈ Finset.range m, ‖(P.coeff k).repFn z' * w ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range m, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
  have hterm_lt : ∀ k ∈ Finset.range m,
      ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k < ‖w‖ ^ m / (m : ℝ) := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hcoeff_lt := hprop.2.2 k hk
    have hpow_le : ε ^ (m - k) ≤ ‖w‖ ^ (m - k) := pow_le_pow_left₀ hε.le hge _
    have hw_k_pos : 0 < ‖w‖ ^ k := pow_pos hw_pos k
    calc ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k
        < (ε ^ (m - k) / (m : ℝ)) * ‖w‖ ^ k := mul_lt_mul_of_pos_right hcoeff_lt hw_k_pos
      _ ≤ (‖w‖ ^ (m - k) / (m : ℝ)) * ‖w‖ ^ k := by gcongr
      _ = (‖w‖ ^ (m - k) * ‖w‖ ^ k) / (m : ℝ) := by ring
      _ = ‖w‖ ^ m / (m : ℝ) := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
  have hsum_lt : (∑ k ∈ Finset.range m, ‖(P.coeff k).repFn z'‖ * ‖w‖ ^ k) < ‖w‖ ^ m := by
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hdeg⟩
    have h1 := Finset.sum_lt_sum_of_nonempty hne hterm_lt
    have h2 : (∑ _ ∈ Finset.range m, ‖w‖ ^ m / (m : ℝ)) = ‖w‖ ^ m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmR]
    linarith [h1, h2]
  linarith

private theorem exists_min_dist_pos {μ : ℕ} (w₀ : Fin μ → ℂ) (hw₀ : Function.Injective w₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → 2 * ε ≤ dist (w₀ l₁) (w₀ l₂) := by
  by_cases hμ1 : μ ≤ 1
  · refine ⟨1, one_pos, fun l₁ l₂ hne => ?_⟩
    exact absurd (Fin.ext (by omega)) hne
  · let S_pairs := (Finset.univ : Finset (Fin μ × Fin μ)).filter (fun p => p.1 ≠ p.2)
    have hS_ne : S_pairs.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro h
      exact Nat.zero_ne_one (congrArg Fin.val h)
    let f_dist : Fin μ × Fin μ → ℝ := fun p => dist (w₀ p.1) (w₀ p.2)
    let D_set := S_pairs.image f_dist
    have hD_ne : D_set.Nonempty := hS_ne.image _
    let m_sep := D_set.min' hD_ne
    have hm_pos : 0 < m_sep := by
      have hm_mem : m_sep ∈ D_set := Finset.min'_mem D_set hD_ne
      rw [Finset.mem_image] at hm_mem
      rcases hm_mem with ⟨⟨l₁, l₂⟩, hmem, heq⟩
      rw [Finset.mem_filter] at hmem
      rw [← heq]
      exact dist_pos.mpr fun h => hmem.2 (hw₀ h)
    refine ⟨m_sep / 3, by positivity, fun l₁ l₂ hne => ?_⟩
    have hmem : f_dist (l₁, l₂) ∈ D_set :=
      Finset.mem_image_of_mem f_dist (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hle : m_sep ≤ f_dist (l₁, l₂) := Finset.min'_le D_set (f_dist (l₁, l₂)) hmem
    dsimp only [f_dist] at hle
    linarith

/-- Local holomorphic root-splitting off `{disc = 0}` via Bézout identity and the holomorphic
implicit function theorem. -/
theorem holo_roots_split_of_bezout_implicit {q : ℕ} {r' : Fin q → ℝ} (hr' : ∀ i, 0 < r' i)
    {P U V : Polynomial (HoloGerm q)} {disc : HoloGerm q}
    (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (hdom_P : ∀ j ≤ P.natDegree, polydisc r' ⊆ (P.coeff j).repDom)
    (hlead : ∀ z' ∈ polydisc r', (P.coeff P.natDegree).repFn z' = 1)
    (hdom_disc : polydisc r' ⊆ disc.repDom)
    (hbez : ∀ z' ∈ polydisc r',
      polyEvalAt U z' * polyEvalAt P z' +
        polyEvalAt V z' * (polyEvalAt P z').derivative = Polynomial.C (disc.repFn z'))
    (w'₀ : Cn q) (hw'₀ : w'₀ ∈ polydisc r') (hdw'₀ : disc.repFn w'₀ ≠ 0) :
    ∃ N : Set (Cn q), IsOpen N ∧ w'₀ ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | disc.repFn u = 0} ∧
      ∃ w_fn : Fin P.natDegree → Cn q → ℂ,
        (∀ l : Fin P.natDegree, DifferentiableOn ℂ (w_fn l) N) ∧
        (∀ l₁ l₂ : Fin P.natDegree, l₁ ≠ l₂ → ∀ u ∈ N, w_fn l₁ u ≠ w_fn l₂ u) ∧
        (∀ u ∈ N, ∀ w : ℂ, (polyEvalAt P u).eval w = 0 ↔ ∃ l : Fin P.natDegree, w = w_fn l u) := by
  classical
  have _ := hr'
  have _ := hP_monic
  let μ : ℕ := P.natDegree
  have hpoly_monic_deg : ∀ u ∈ polydisc r',
      (polyEvalAt P u).Monic ∧ (polyEvalAt P u).natDegree = μ := by
    intro u hu
    have hcoeff_mu : (polyEvalAt P u).coeff μ = 1 := by
      dsimp only [μ]
      rw [polyEvalAt, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
        Nat.lt_succ_self, ↓reduceIte]
      exact hlead u hu
    have hcoeff_gt : ∀ k, μ < k → (polyEvalAt P u).coeff k = 0 := by
      intro k hk
      rw [polyEvalAt, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hlt
      · omega
      · rfl
    have hdeg_le : (polyEvalAt P u).natDegree ≤ μ :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
    have hdeg_ge : μ ≤ (polyEvalAt P u).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_mu]; exact one_ne_zero)
    have hdeg_eq : (polyEvalAt P u).natDegree = μ := le_antisymm hdeg_le hdeg_ge
    refine ⟨?_, hdeg_eq⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_mu]
  let P₀ : Polynomial ℂ := polyEvalAt P w'₀
  obtain ⟨hP₀_monic, hP₀_deg⟩ := hpoly_monic_deg w'₀ hw'₀
  have hP₀_sep : P₀.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨polyEvalAt U w'₀ * Polynomial.C (disc.repFn w'₀)⁻¹,
      polyEvalAt V w'₀ * Polynomial.C (disc.repFn w'₀)⁻¹, ?_⟩
    calc (polyEvalAt U w'₀ * Polynomial.C (disc.repFn w'₀)⁻¹) * P₀ +
          (polyEvalAt V w'₀ * Polynomial.C (disc.repFn w'₀)⁻¹) * P₀.derivative
        = (polyEvalAt U w'₀ * P₀ + polyEvalAt V w'₀ * P₀.derivative) *
            Polynomial.C (disc.repFn w'₀)⁻¹ := by ring
      _ = Polynomial.C (disc.repFn w'₀) * Polynomial.C (disc.repFn w'₀)⁻¹ := by
          rw [hbez w'₀ hw'₀]
      _ = Polynomial.C (disc.repFn w'₀ * (disc.repFn w'₀)⁻¹) := (map_mul Polynomial.C _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ hdw'₀, map_one]
  have hP₀_nodup : P₀.roots.Nodup := Polynomial.nodup_roots hP₀_sep
  have hP₀_card : P₀.roots.toFinset.card = μ := by
    rw [Multiset.toFinset_card_of_nodup hP₀_nodup, IsAlgClosed.card_roots_eq_natDegree, hP₀_deg]
  let e_roots : P₀.roots.toFinset ≃ Fin μ := P₀.roots.toFinset.equivFinOfCardEq hP₀_card
  let w₀ : Fin μ → ℂ := fun l => (e_roots.symm l).1
  have hw₀_inj : Function.Injective w₀ := fun l₁ l₂ h =>
    e_roots.symm.injective (Subtype.ext h)
  have hw₀_root : ∀ l : Fin μ, P₀.eval (w₀ l) = 0 := fun l => by
    have hm : w₀ l ∈ P₀.roots.toFinset := (e_roots.symm l).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₀_monic.ne_zero, Polynomial.IsRoot.def] at hm
    exact hm
  have hw₀_deriv : ∀ l : Fin μ, P₀.derivative.eval (w₀ l) ≠ 0 := by
    intro l h0
    have hev := congrArg (fun Q => Polynomial.eval (w₀ l) Q) (hbez w'₀ hw'₀)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hw₀_root l, h0, mul_zero, mul_zero, add_zero] at hev
    exact hdw'₀ hev.symm
  let Ω : Set (ℂ × Cn q) := Set.univ ×ˢ polydisc r'
  have hΩ_open : IsOpen Ω := isOpen_univ.prod (isOpen_polydisc r')
  let F : ℂ × Cn q → ℂ := fun p => (polyEvalAt P p.2).eval p.1
  have hF_diff : DifferentiableOn ℂ F Ω := by
    have hF_eq : F = fun p : ℂ × Cn q =>
        ∑ j ∈ Finset.range (μ + 1), (P.coeff j).repFn p.2 * p.1 ^ j := by
      ext p
      simp only [F, polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rfl
    rw [hF_eq]
    refine DifferentiableOn.fun_sum fun j hj => ?_
    have hj_le : j ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc_diff : DifferentiableOn ℂ (fun p : ℂ × Cn q => (P.coeff j).repFn p.2) Ω :=
      ((P.coeff j).differentiableOn_repFn.mono (hdom_P j hj_le)).comp
        differentiable_snd.differentiableOn (fun _ hp => hp.2)
    have hp_diff : DifferentiableOn ℂ (fun p : ℂ × Cn q => p.1 ^ j) Ω :=
      (differentiable_fst.pow j).differentiableOn
    exact hc_diff.mul hp_diff
  obtain ⟨ε, hε_pos, hε_sep⟩ := exists_min_dist_pos w₀ hw₀_inj
  have hIFT : ∀ l : Fin μ, ∃ (ε_l σ_l : ℝ) (t_star_l : Cn q → ℂ),
      0 < ε_l ∧ 0 < σ_l ∧
      DifferentiableOn ℂ t_star_l (Metric.ball w'₀ σ_l) ∧
      Set.MapsTo t_star_l (Metric.ball w'₀ σ_l) (Metric.ball (w₀ l) ε_l) ∧
      Set.MapsTo t_star_l (Metric.ball w'₀ σ_l) (Metric.ball (w₀ l) ε) ∧
      t_star_l w'₀ = w₀ l ∧
      (∀ u ∈ Metric.ball w'₀ σ_l, ∀ w ∈ Metric.ball (w₀ l) ε_l, F (w, u) = 0 ↔ w = t_star_l u) := by
    intro l
    have h0_mem : (w₀ l, w'₀) ∈ Ω := ⟨trivial, hw'₀⟩
    have hF0 : F (w₀ l, w'₀) = 0 := hw₀_root l
    have hderiv_eq : fderiv ℂ (fun s : ℂ => F (s, w'₀)) (w₀ l) =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (P₀.derivative.eval (w₀ l)) := by
      have hd : HasDerivAt (fun s : ℂ => F (s, w'₀)) (P₀.derivative.eval (w₀ l)) (w₀ l) :=
        P₀.hasDerivAt (w₀ l)
      exact hd.hasFDerivAt.fderiv
    have hBij : Function.Bijective (fderiv ℂ (fun s : ℂ => F (s, w'₀)) (w₀ l)) := by
      rw [hderiv_eq]
      constructor
      · intro s₁ s₂ hs
        change s₁ * P₀.derivative.eval (w₀ l) = s₂ * P₀.derivative.eval (w₀ l) at hs
        exact mul_right_cancel₀ (hw₀_deriv l) hs
      · intro y
        refine ⟨y / P₀.derivative.eval (w₀ l), ?_⟩
        change (y / P₀.derivative.eval (w₀ l)) * P₀.derivative.eval (w₀ l) = y
        exact div_mul_cancel₀ y (hw₀_deriv l)
    obtain ⟨ε_l, σ₀_l, t_star_l, hε_l, hσ₀_l, _, hdiff_l, hmaps_l, hzero_l, hiff_l, _⟩ :=
      Catlin.Standard.Holomorphic.holomorphic_implicit_function_banach_bijective
        hΩ_open h0_mem hF_diff hF0 hBij
    have hcont_t : ContinuousAt t_star_l w'₀ :=
      hdiff_l.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ₀_l))
    have hpre_mem : t_star_l ⁻¹' Metric.ball (w₀ l) ε ∈ 𝓝 w'₀ :=
      hcont_t.preimage_mem_nhds (by simpa [hzero_l] using Metric.ball_mem_nhds (w₀ l) hε_pos)
    obtain ⟨σ₁_l, hσ₁_l, hball_pre⟩ := Metric.mem_nhds_iff.mp hpre_mem
    let σ_l := min σ₀_l σ₁_l
    have hσ_l : 0 < σ_l := lt_min hσ₀_l hσ₁_l
    have hsub_σ₀ : Metric.ball w'₀ σ_l ⊆ Metric.ball w'₀ σ₀_l :=
      Metric.ball_subset_ball (min_le_left _ _)
    refine ⟨ε_l, σ_l, t_star_l, hε_l, hσ_l, hdiff_l.mono hsub_σ₀,
      fun u hu => hmaps_l (hsub_σ₀ hu),
      fun u hu => hball_pre (Metric.ball_subset_ball (min_le_right _ _) hu),
      hzero_l, fun u hu => hiff_l u (hsub_σ₀ hu)⟩
  choose ε_fn σ_fn w_fn hε_fn hσ_fn hdiff_fn hmaps_l hmaps_ε _ hiff_fn using hIFT
  have hμ_ne : (Finset.univ : Finset (Fin μ)).Nonempty := ⟨⟨0, hP_deg⟩, Finset.mem_univ _⟩
  let σ : ℝ := (Finset.univ : Finset (Fin μ)).inf' hμ_ne σ_fn
  have hσ_pos : 0 < σ := (Finset.lt_inf'_iff hμ_ne).mpr fun l _ => hσ_fn l
  have hσ_le : ∀ l : Fin μ, σ ≤ σ_fn l := fun l => Finset.inf'_le σ_fn (Finset.mem_univ l)
  let U_reg : Set (Cn q) := {u ∈ polydisc r' | disc.repFn u ≠ 0}
  have hU_reg_open : IsOpen U_reg :=
    (disc.differentiableOn_repFn.mono hdom_disc).continuousOn.isOpen_inter_preimage
      (isOpen_polydisc r') isOpen_ne
  let N : Set (Cn q) := U_reg ∩ Metric.ball w'₀ σ
  have hNo : IsOpen N := hU_reg_open.inter Metric.isOpen_ball
  have hw'₀N : w'₀ ∈ N := ⟨⟨hw'₀, hdw'₀⟩, Metric.mem_ball_self hσ_pos⟩
  have hN_sub : N ⊆ polydisc r' \ {u : Cn q | disc.repFn u = 0} := fun u hu => hu.1
  have hN_ball : ∀ l : Fin μ, N ⊆ Metric.ball w'₀ (σ_fn l) := fun l u hu =>
    Metric.ball_subset_ball (hσ_le l) hu.2
  refine ⟨N, hNo, hw'₀N, hN_sub, w_fn, fun l => (hdiff_fn l).mono (hN_ball l), ?_, ?_⟩
  · intro l₁ l₂ hne u hu h_eq
    have h1 : w_fn l₁ u ∈ Metric.ball (w₀ l₁) ε := hmaps_ε l₁ (hN_ball l₁ hu)
    have h2 : w_fn l₂ u ∈ Metric.ball (w₀ l₂) ε := hmaps_ε l₂ (hN_ball l₂ hu)
    rw [h_eq] at h1
    have hdist_lt : dist (w₀ l₁) (w₀ l₂) < 2 * ε := by
      calc dist (w₀ l₁) (w₀ l₂)
          ≤ dist (w₀ l₁) (w_fn l₂ u) + dist (w_fn l₂ u) (w₀ l₂) := dist_triangle _ _ _
        _ = dist (w_fn l₂ u) (w₀ l₁) + dist (w_fn l₂ u) (w₀ l₂) := by rw [dist_comm (w₀ l₁)]
        _ < ε + ε := add_lt_add h1 h2
        _ = 2 * ε := by ring
    exact absurd hdist_lt (not_lt.mpr (hε_sep l₁ l₂ hne))
  · intro u hu w
    constructor
    · intro hw_root
      obtain ⟨hPu_monic, hPu_deg⟩ := hpoly_monic_deg u hu.1.1
      let S_roots : Finset ℂ := Finset.univ.image (fun l : Fin μ => w_fn l u)
      have hInj_u : Function.Injective (fun l : Fin μ => w_fn l u) := by
        intro l₁ l₂ h_eq
        by_contra hne
        have h1 : w_fn l₁ u ∈ Metric.ball (w₀ l₁) ε := hmaps_ε l₁ (hN_ball l₁ hu)
        have h2 : w_fn l₂ u ∈ Metric.ball (w₀ l₂) ε := hmaps_ε l₂ (hN_ball l₂ hu)
        dsimp only at h_eq
        rw [h_eq] at h1
        have hdist_lt : dist (w₀ l₁) (w₀ l₂) < 2 * ε := by
          calc dist (w₀ l₁) (w₀ l₂)
              ≤ dist (w₀ l₁) (w_fn l₂ u) + dist (w_fn l₂ u) (w₀ l₂) := dist_triangle _ _ _
            _ = dist (w_fn l₂ u) (w₀ l₁) + dist (w_fn l₂ u) (w₀ l₂) := by rw [dist_comm (w₀ l₁)]
            _ < ε + ε := add_lt_add h1 h2
            _ = 2 * ε := by ring
        exact absurd hdist_lt (not_lt.mpr (hε_sep l₁ l₂ hne))
      have hS_card : S_roots.card = μ := by
        rw [Finset.card_image_of_injective _ hInj_u, Finset.card_fin]
      have hS_sub : S_roots ⊆ (polyEvalAt P u).roots.toFinset := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨l, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPu_monic.ne_zero, Polynomial.IsRoot.def]
        exact (hiff_fn l u (hN_ball l hu) (w_fn l u) (hmaps_l l (hN_ball l hu))).mpr rfl
      have hcard_le : (polyEvalAt P u).roots.toFinset.card ≤ S_roots.card := by
        calc (polyEvalAt P u).roots.toFinset.card
            ≤ (polyEvalAt P u).roots.card := Multiset.toFinset_card_le _
          _ ≤ (polyEvalAt P u).natDegree := Polynomial.card_roots' _
          _ = μ := hPu_deg
          _ = S_roots.card := hS_card.symm
      have hS_eq : S_roots = (polyEvalAt P u).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub hcard_le
      have hw_mem : w ∈ S_roots := by
        rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hPu_monic.ne_zero,
          Polynomial.IsRoot.def]
        exact hw_root
      rw [Finset.mem_image] at hw_mem
      rcases hw_mem with ⟨l, _, rfl⟩
      exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩
      exact (hiff_fn l u (hN_ball l hu) (w_fn l u) (hmaps_l l (hN_ball l hu))).mpr rfl

/-! ### 4. Main prime fixed-projection cover theorem -/

/-- Local parametrization (`pf-p10-cover-prime` target) for an irreducible pure `q`-dimensional
analytic germ `C` (`1 ≤ q < n`) with `C ⊓ L_q = {0}`, over the fixed projection `projFirst q`. -/
theorem prime_pure_cover_fixed_proj {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {C : SetGerm0 n} (hC : C.IsIrreducibleAnalyticGerm)
    (hCdim : C.dimWithBot = (q : WithBot ℕ))
    (hIso : C ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)}) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repC : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ j : Fin (n - q), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repC ∧
      SetGerm.ofSet repC = C ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (∀ z ∈ repC, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2) ∧
      IsProperMap
        (fun x : {z ∈ repC | projFirst q z ∈ polydisc r'} =>
          (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) ∧
      repC ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
      (∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repC ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := by
  classical
  let p : Ideal (HoloGerm n) := vanishingIdeal C
  have hp : p.IsPrime := isPrime_vanishingIdeal hC
  obtain ⟨hinj, hfin⟩ := injective_embedHoloGermUp_of_isIrred_inter_lq hq_lt.le hC hCdim hIso
  obtain ⟨D, hDq, hDA⟩ := exists_fixedProj_primeParamData hq_pos hq_lt hp hinj hfin
  rcases D with ⟨q', hq_le, A, inj_base, finite_base, P_coord, hP_coord_dist, hP_coord_mem,
    c_prim, P_prim, hP_prim_dist, hP_prim_deg, hP_prim_mem, δ, discRes, hδ_ne, hdiscRes_ne,
    Q_coord, hQ_coord_deg, hQ_coord_mem, U_bez, V_bez, hbez, dvd_P_prim_of_mem⟩
  dsimp only at hDq hDA
  subst hDq
  subst hDA
  rename' q' => q
  let D : PrimeParamData p :=
    { q := q
      hq_le := hq_le
      A := ContinuousLinearEquiv.refl ℂ (Cn n)
      inj_base := inj_base
      finite_base := finite_base
      P_coord := P_coord
      hP_coord_dist := hP_coord_dist
      hP_coord_mem := hP_coord_mem
      c_prim := c_prim
      P_prim := P_prim
      hP_prim_dist := hP_prim_dist
      hP_prim_deg := hP_prim_deg
      hP_prim_mem := hP_prim_mem
      δ := δ
      discRes := discRes
      hδ_ne := hδ_ne
      hdiscRes_ne := hdiscRes_ne
      Q_coord := Q_coord
      hQ_coord_deg := hQ_coord_deg
      hQ_coord_mem := hQ_coord_mem
      U_bez := U_bez
      V_bez := V_bez
      hbez := hbez
      dvd_P_prim_of_mem := dvd_P_prim_of_mem }
  have hp'_eq : D.p' = p := comap_comapCLEHoloGerm_refl p
  obtain ⟨ρ', ρ'', M, g, hρ', hρ'', hp_span, _, hg_dom, _, hparam_lift⟩ :=
    exists_polydisc_primeParam_rep hp D
  rw [hp'_eq] at hp_span
  have hC_zero : SetGerm.ofSet {(0 : Cn n)} ≤ C := mem_base_ofSet_singleton_le hC.1 hC.2.1
  have hg_zero0 : ∀ l : Fin M, (g l).repFn 0 = 0 := by
    intro l
    have hmem : g l ∈ vanishingIdeal C := by
      change g l ∈ p
      rw [hp_span]
      exact Ideal.subset_span ⟨l, rfl⟩
    rw [mem_vanishingIdeal_iff] at hmem
    have h0_mem : SetGerm.ofSet {(0 : Cn n)} ≤ (g l).zeroGerm := hC_zero.trans hmem
    exact SetGerm.le_memBase h0_mem (by simp)
  have hC_gen : C = SetGerm.ofSet {z : Cn n | ∀ l : Fin M, (g l).repFn z = 0} := by
    rw [← idealZeroGerm_vanishingIdeal hC.1]
    change idealZeroGerm p = _
    rw [hp_span, idealZeroGerm_span, genZeroGerm]
  have hev_iso : ∀ᶠ z in 𝓝 (0 : Cn n),
      (∀ l : Fin M, (g l).repFn z = 0) → projFirst q z = 0 → z = 0 := by
    have h_eq : (SetGerm.ofSet ({z : Cn n | ∀ l : Fin M, (g l).repFn z = 0} ∩
        (coordKernelLq n q : Set (Cn n))) : SetGerm0 n) = SetGerm.ofSet {(0 : Cn n)} := by
      rw [SetGerm.ofSet_inter, ← hC_gen]
      exact hIso
    rw [SetGerm.ofSet_eq_iff] at h_eq
    filter_upwards [h_eq] with z hz hzg hzpf
    have hzL : z ∈ (coordKernelLq n q : Set (Cn n)) := by
      change projFirst q z = 0; exact hzpf
    exact (hz.mp ⟨hzg, hzL⟩ : z ∈ ({(0 : Cn n)} : Set (Cn n)))
  have hev_xi : D.ξ.repFn =ᶠ[𝓝 (0 : Cn n)] fun z =>
      ∑ j : Fin (n - q), D.c_prim j * projRest q z j := by
    dsimp only [PrimeParamData.ξ]
    have hsum := repFn_eventually_sum Finset.univ
      (fun j : Fin (n - q) => D.c_prim j • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
    have hterm : ∀ j : Fin (n - q),
        (D.c_prim j • coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩).repFn =ᶠ[𝓝 (0 : Cn n)]
          fun z => D.c_prim j * projRest q z j := fun j => by
      have hs := repFn_eventually_smul_complex (D.c_prim j)
        (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
      have hc := repFn_eventually_coord (n := n) ⟨q + j.val, by have := j.isLt; omega⟩
      filter_upwards [hs, hc] with z hzs hzc
      rw [hzs, hzc]
      rfl
    filter_upwards [hsum, Filter.eventually_all.mpr hterm] with z hzs hzt
    rw [hzs]
    exact Finset.sum_congr rfl fun j _ => hzt j
  have hev_P_prim : ∀ᶠ z in 𝓝 (0 : Cn n),
      (∀ l : Fin M, (g l).repFn z = 0) →
        (polyEvalAt D.P_prim (projFirst q z)).eval (D.ξ.repFn z) = 0 := by
    have hmem : evalPolyHoloGerm D.hq_le D.ξ D.P_prim ∈ vanishingIdeal C := by
      have hm : evalPolyHoloGerm D.hq_le D.ξ D.P_prim ∈ D.p' := D.hP_prim_mem
      change evalPolyHoloGerm D.hq_le D.ξ D.P_prim ∈ p
      rwa [hp'_eq] at hm
    rw [hC_gen, mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_evalPolyHoloGerm D.hq_le D.ξ D.P_prim
    filter_upwards [hmem, hev] with z hzmem hzev hzg
    rw [← hzev]
    exact hzmem hzg
  have hev_P_coord : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - q),
      (∀ l : Fin M, (g l).repFn z = 0) →
        (polyEvalAt (D.P_coord j) (projFirst q z)).eval (projRest q z j) = 0 := by
    rw [Filter.eventually_all]
    intro j
    have hmem : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ vanishingIdeal C := by
      have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ D.p' := D.hP_coord_mem j
      change polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ p
      rwa [hp'_eq] at hm
    rw [hC_gen, mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_polyToHoloGermAt D.hq_le j (D.P_coord j)
    filter_upwards [hmem, hev] with z hzmem hzev hzg
    change (polyEvalAt (D.P_coord j) (projFirst q z)).eval
        (z ⟨q + j.val, by have := j.isLt; omega⟩) = 0
    rw [← hzev]
    exact hzmem hzg
  have hev_Q_coord : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j : Fin (n - q),
      (∀ l : Fin M, (g l).repFn z = 0) →
        D.δ.repFn (projFirst q z) * projRest q z j -
          (polyEvalAt (D.Q_coord j) (projFirst q z)).eval (D.ξ.repFn z) = 0 := by
    rw [Filter.eventually_all]
    intro j
    let F_j := embedHoloGermUp D.hq_le D.δ *
        coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ -
      evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)
    have hmem : F_j ∈ vanishingIdeal C := by
      have hm : F_j ∈ D.p' := D.hQ_coord_mem j
      change F_j ∈ p
      rwa [hp'_eq] at hm
    rw [hC_gen, mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hsub := repFn_eventually_sub
      (embedHoloGermUp D.hq_le D.δ * coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
      (evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j))
    have hmul := repFn_eventually_mul (embedHoloGermUp D.hq_le D.δ)
      (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
    have hemb := repFn_eventually_embedUp D.hq_le D.δ
    have hc := repFn_eventually_coord (n := n) ⟨q + j.val, by have := j.isLt; omega⟩
    have hev_Q := repFn_eventually_evalPolyHoloGerm D.hq_le D.ξ (D.Q_coord j)
    filter_upwards [hmem, hsub, hmul, hemb, hc, hev_Q] with z hzmem hzs hzm hze hzc hzq hzg
    have hval := hzmem hzg
    rw [hzs, hzm, hze, hzc, hzq] at hval
    exact hval
  have hev_n : ∀ᶠ z in 𝓝 (0 : Cn n),
      ((∀ l : Fin M, (g l).repFn z = 0) → projFirst q z = 0 → z = 0) ∧
      ((∀ l : Fin M, (g l).repFn z = 0) →
        (polyEvalAt D.P_prim (projFirst q z)).eval (D.ξ.repFn z) = 0) ∧
      (∀ j : Fin (n - q), (∀ l : Fin M, (g l).repFn z = 0) →
        (polyEvalAt (D.P_coord j) (projFirst q z)).eval (projRest q z j) = 0) ∧
      (∀ j : Fin (n - q), (∀ l : Fin M, (g l).repFn z = 0) →
        D.δ.repFn (projFirst q z) * projRest q z j -
          (polyEvalAt (D.Q_coord j) (projFirst q z)).eval (D.ξ.repFn z) = 0) := by
    filter_upwards [hev_iso, hev_P_prim, hev_P_coord, hev_Q_coord] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨R_n, hR_n, hball_n⟩ := Metric.mem_nhds_iff.mp hev_n
  let r_amb : ℝ := R_n / (2 * (n + 1 : ℝ))
  have hr_amb : 0 < r_amb := by positivity
  have hev_q : ∀ᶠ z' in 𝓝 (0 : Cn q),
      z' ∈ D.d.repDom ∧ z' ∈ D.δ.repDom ∧ z' ∈ D.discRes.repDom ∧
      (∀ k ≤ D.P_prim.natDegree, z' ∈ (D.P_prim.coeff k).repDom) ∧
      (D.P_prim.coeff D.P_prim.natDegree).repFn z' = 1 ∧
      (∀ j : Fin (n - q), ∀ k ≤ (D.Q_coord j).natDegree, z' ∈ ((D.Q_coord j).coeff k).repDom) ∧
      D.d.repFn z' = D.δ.repFn z' * D.discRes.repFn z' ∧
      polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
        polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
          Polynomial.C (D.discRes.repFn z') := by
    have hdom_P : ∀ᶠ z' in 𝓝 (0 : Cn q), ∀ k ≤ D.P_prim.natDegree,
        z' ∈ (D.P_prim.coeff k).repDom := by
      have hk : ∀ k ∈ Finset.range (D.P_prim.natDegree + 1),
          ∀ᶠ z' in 𝓝 (0 : Cn q), z' ∈ (D.P_prim.coeff k).repDom := fun k _ =>
        (D.P_prim.coeff k).isOpen_repDom.mem_nhds (D.P_prim.coeff k).zero_mem_repDom
      filter_upwards [(Filter.eventually_all_finset _).mpr hk] with z' hz' k hk
      exact hz' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hlead_P : ∀ᶠ z' in 𝓝 (0 : Cn q),
        (D.P_prim.coeff D.P_prim.natDegree).repFn z' = 1 := by
      rw [D.hP_prim_dist.monic.coeff_natDegree]
      exact repFn_eventually_one
    have hdom_Q : ∀ j : Fin (n - q), ∀ᶠ z' in 𝓝 (0 : Cn q),
        ∀ k ≤ (D.Q_coord j).natDegree, z' ∈ ((D.Q_coord j).coeff k).repDom := fun j => by
      have hk : ∀ k ∈ Finset.range ((D.Q_coord j).natDegree + 1),
          ∀ᶠ z' in 𝓝 (0 : Cn q), z' ∈ ((D.Q_coord j).coeff k).repDom := fun k _ =>
        ((D.Q_coord j).coeff k).isOpen_repDom.mem_nhds ((D.Q_coord j).coeff k).zero_mem_repDom
      filter_upwards [(Filter.eventually_all_finset _).mpr hk] with z' hz' k hk
      exact hz' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hd_mul : ∀ᶠ z' in 𝓝 (0 : Cn q), D.d.repFn z' = D.δ.repFn z' * D.discRes.repFn z' :=
      repFn_eventually_mul D.δ D.discRes
    have hbez_ev : ∀ᶠ z' in 𝓝 (0 : Cn q),
        polyEvalAt D.U_bez z' * polyEvalAt D.P_prim z' +
          polyEvalAt D.V_bez z' * (polyEvalAt D.P_prim z').derivative =
            Polynomial.C (D.discRes.repFn z') := by
      have hadd := polyEvalAt_add_eventually (D.U_bez * D.P_prim) (D.V_bez * D.P_prim.derivative)
      have hm1 := polyEvalAt_mul_eventually D.U_bez D.P_prim
      have hm2 := polyEvalAt_mul_eventually D.V_bez D.P_prim.derivative
      have hder := polyEvalAt_derivative_eventually D.P_prim
      have hC := polyEvalAt_C_eventually D.discRes
      filter_upwards [hadd, hm1, hm2, hder, hC] with z' ha h1 h2 hd hc
      rw [← hc, ← D.hbez, ha, h1, h2, hd]
    filter_upwards [D.d.isOpen_repDom.mem_nhds D.d.zero_mem_repDom,
      D.δ.isOpen_repDom.mem_nhds D.δ.zero_mem_repDom,
      D.discRes.isOpen_repDom.mem_nhds D.discRes.zero_mem_repDom,
      hdom_P, hlead_P, Filter.eventually_all.mpr hdom_Q, hd_mul, hbez_ev] with
      z' h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨R_q, hR_q, hball_q⟩ := Metric.mem_nhds_iff.mp hev_q
  let r'' : Fin (n - q) → ℝ := fun j => min (ρ'' j) r_amb
  have hr''_pos : ∀ j : Fin (n - q), 0 < r'' j := fun j => lt_min (hρ'' j) hr_amb
  have hP_coord_deg_pos : ∀ j : Fin (n - q), 1 ≤ (D.P_coord j).natDegree := by
    intro j
    by_contra h0
    have hdeg0 : (D.P_coord j).natDegree = 0 := by omega
    have hP1 : D.P_coord j = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (D.hP_coord_dist j).monic hdeg0
    have h1_mem : (1 : HoloGerm n) ∈ p := by
      have hm : polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ D.p' := D.hP_coord_mem j
      rw [hp'_eq, hP1, map_one] at hm
      exact hm
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1_mem isUnit_one)
  have hCauchy : ∀ j : Fin (n - q), ∃ r'_j : Fin q → ℝ,
      (∀ i : Fin q, 0 < r'_j i) ∧
      ∀ z' ∈ polydisc r'_j, ∀ w : ℂ, (polyEvalAt (D.P_coord j) z').eval w = 0 → ‖w‖ < r'' j / 2 := by
    intro j
    obtain ⟨r'_j, hr'_j, _, _, hbound⟩ :=
      cauchy_root_bound_of_distinguished (D.hP_coord_dist j) (hP_coord_deg_pos j)
        (half_pos (hr''_pos j))
    exact ⟨r'_j, hr'_j, hbound⟩
  choose r'_coord hr'_coord_pos hr'_coord_bnd using hCauchy
  have hnq_ne : (Finset.univ : Finset (Fin (n - q))).Nonempty :=
    ⟨⟨0, Nat.sub_pos_of_lt hq_lt⟩, Finset.mem_univ _⟩
  let r' : Fin q → ℝ := fun i =>
    min (ρ' i) (min r_amb (min (R_q / (q + 1 : ℝ))
      ((Finset.univ : Finset (Fin (n - q))).inf' hnq_ne fun j => r'_coord j i)))
  have hr'_pos : ∀ i : Fin q, 0 < r' i := fun i => by
    have hinf_pos : 0 < (Finset.univ : Finset (Fin (n - q))).inf' hnq_ne fun j => r'_coord j i :=
      (Finset.lt_inf'_iff hnq_ne).mpr fun j _ => hr'_coord_pos j i
    exact lt_min (hρ' i) (lt_min hr_amb (lt_min (by positivity) hinf_pos))
  have hr'_le_ρ' : ∀ i : Fin q, r' i ≤ ρ' i := fun i => min_le_left _ _
  have hr'_le_amb : ∀ i : Fin q, r' i ≤ r_amb := fun i => (min_le_right _ _).trans (min_le_left _ _)
  have hr'_le_Rq : ∀ i : Fin q, r' i ≤ R_q / (q + 1 : ℝ) := fun i =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr'_le_coord : ∀ j : Fin (n - q), ∀ i : Fin q, r' i ≤ r'_coord j i := fun j i =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (fun k => r'_coord k i) (Finset.mem_univ j))))
  have hpoly_q_ball : polydisc r' ⊆ Metric.ball (0 : Cn q) R_q :=
    (polydisc_mono hr'_le_Rq).trans (polydisc_subset_ball_uniform hR_q)
  have hpoly_ρ' : polydisc r' ⊆ polydisc ρ' := polydisc_mono hr'_le_ρ'
  have hpoly_coord : ∀ j : Fin (n - q), polydisc r' ⊆ polydisc (r'_coord j) := fun j =>
    polydisc_mono (hr'_le_coord j)
  have hcyl_ρ : cylinderSet (polydisc r') (polydisc r'') ⊆
      cylinderSet (polydisc ρ') (polydisc ρ'') := fun z ⟨h1, h2⟩ =>
    ⟨hpoly_ρ' h1, polydisc_mono (fun j => min_le_left _ _) h2⟩
  have hcyl_ball : cylinderSet (polydisc r') (polydisc r'') ⊆ Metric.ball (0 : Cn n) R_n := by
    intro z ⟨h1, h2⟩
    exact cylinderSet_polydisc_subset_ball hq_lt.le hR_n
      ⟨polydisc_mono hr'_le_amb h1, polydisc_mono (fun j => min_le_right _ _) h2⟩
  let repC : Set (Cn n) := {z ∈ cylinderSet (polydisc r') (polydisc r'') | ∀ l : Fin M, (g l).repFn z = 0}
  let μ : ℕ := D.P_prim.natDegree
  let d : Cn q → ℂ := D.d.repFn
  have hCyl_open : IsOpen (cylinderSet (polydisc r') (polydisc r'')) :=
    isOpen_cylinderSet (isOpen_polydisc r') (isOpen_polydisc r'')
  have hAna_repC : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repC := by
    refine ⟨hCyl_open, fun _ hz => hz.1, fun pt hpt => ?_⟩
    refine ⟨cylinderSet (polydisc r') (polydisc r''), hCyl_open, hpt, Set.Subset.rfl, M,
      fun l => (g l).repFn, fun l => (g l).differentiableOn_repFn.mono (fun z hz => hg_dom l (hcyl_ρ hz)), ?_⟩
    ext z
    simp [repC]
    tauto
  have hGerm_repC : SetGerm.ofSet repC = C := by
    rw [hC_gen, SetGerm.ofSet_eq_iff_nhd]
    refine ⟨cylinderSet (polydisc r') (polydisc r''), hCyl_open,
      ⟨by simpa [map_zero] using zero_mem_polydisc hr'_pos,
       by simpa [map_zero] using zero_mem_polydisc hr''_pos⟩, ?_⟩
    ext z
    simp only [repC, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hd_holo : DifferentiableOn ℂ d (polydisc r') :=
    D.d.differentiableOn_repFn.mono fun z' hz' => (hball_q (hpoly_q_ball hz')).1
  have hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0 := by
    have hδ_nz : ∃ w' ∈ polydisc r', D.δ.repFn w' ≠ 0 := by
      by_contra h0
      push Not at h0
      apply D.hδ_ne
      ext1
      rw [← D.δ.coe_repFn]
      change (↑D.δ.repFn : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
      rw [Filter.Germ.coe_eq]
      exact Filter.eventually_of_mem ((isOpen_polydisc r').mem_nhds (zero_mem_polydisc hr'_pos)) h0
    have hdisc_nz : ∃ w' ∈ polydisc r', D.discRes.repFn w' ≠ 0 := by
      by_contra h0
      push Not at h0
      apply D.hdiscRes_ne
      ext1
      rw [← D.discRes.coe_repFn]
      change (↑D.discRes.repFn : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
      rw [Filter.Germ.coe_eq]
      exact Filter.eventually_of_mem ((isOpen_polydisc r').mem_nhds (zero_mem_polydisc hr'_pos)) h0
    have h1 := polydisc_nonvanishing_open_dense_connected hr'_pos
      (D.δ.differentiableOn_repFn.mono fun z' hz' => (hball_q (hpoly_q_ball hz')).2.1) hδ_nz
    have h2 := polydisc_nonvanishing_open_dense_connected hr'_pos
      (D.discRes.differentiableOn_repFn.mono fun z' hz' => (hball_q (hpoly_q_ball hz')).2.2.1) hdisc_nz
    obtain ⟨w₁, hw₁_pol, hw₁_disc⟩ := hdisc_nz
    have hw₁_cl : w₁ ∈ closure {w' ∈ polydisc r' | D.δ.repFn w' ≠ 0} := h1.2.1 hw₁_pol
    let V_open : Set (Cn q) := {w' ∈ polydisc r' | D.discRes.repFn w' ≠ 0}
    obtain ⟨w', ⟨hw'_pol, hw'_disc⟩, hw'_δ_mem⟩ :=
      mem_closure_iff.mp hw₁_cl V_open h2.1 ⟨hw₁_pol, hw₁_disc⟩
    refine ⟨w', hw'_pol, ?_⟩
    dsimp only [d]
    rw [(hball_q (hpoly_q_ball hw'_pol)).2.2.2.2.2.2.1]
    exact mul_ne_zero hw'_δ_mem.2 hw'_disc
  have hBnd_repC : ∀ z ∈ repC, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2 := by
    intro z hz j
    have hz_ball : z ∈ Metric.ball (0 : Cn n) R_n := hcyl_ball hz.1
    have hP_eval := (hball_n hz_ball).2.2.1 j hz.2
    exact hr'_coord_bnd j (projFirst q z) (hpoly_coord j hz.1.1) (projRest q z j) hP_eval
  have hProper : IsProperMap
      (fun x : {z ∈ repC | projFirst q z ∈ polydisc r'} =>
        (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) := by
    rw [isProperMap_rep_iff hAna_repC.2.1]
    let π : repC → polydisc r' := fun x => ⟨projFirst q x.1, (hAna_repC.2.1 x.2).1⟩
    change IsProperMap π
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨((projFirst q).continuous.comp continuous_subtype_val).subtype_mk _, fun K hK => ?_⟩
    let K₀ : Set (Cn q) := Subtype.val '' K
    have hK₀ : IsCompact K₀ := hK.image continuous_subtype_val
    have hK₀_sub : K₀ ⊆ polydisc r' := by
      rintro u ⟨⟨_, hu⟩, _, rfl⟩
      exact hu
    let S_box : Set (Cn (n - q)) := {v : Cn (n - q) | ∀ j : Fin (n - q), ‖v j‖ ≤ r'' j / 2}
    have hS_closed : IsClosed S_box := by
      have heq : S_box = ⋂ j : Fin (n - q), {v : Cn (n - q) | ‖v j‖ ≤ r'' j / 2} := by
        ext v; simp [S_box]
      rw [heq]
      refine isClosed_iInter fun j => ?_
      exact isClosed_le ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.norm) continuous_const
    let R'' : ℝ := √(∑ j : Fin (n - q), (r'' j / 2) ^ 2) + 1
    have hS_sub_ball : S_box ⊆ Metric.closedBall (0 : Cn (n - q)) R'' := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 ≤ R'' ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsum : ∑ j : Fin (n - q), ‖v j‖ ^ 2 ≤ ∑ j : Fin (n - q), (r'' j / 2) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            have := hv j
            nlinarith [norm_nonneg (v j)]
        have hnonneg : 0 ≤ ∑ j : Fin (n - q), (r'' j / 2) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hsqrt_sq : (√(∑ j : Fin (n - q), (r'' j / 2) ^ 2)) ^ 2 =
            ∑ j : Fin (n - q), (r'' j / 2) ^ 2 := Real.sq_sqrt hnonneg
        have hR_le : ∑ j : Fin (n - q), (r'' j / 2) ^ 2 ≤ R'' ^ 2 := by
          dsimp only [R'']
          nlinarith [Real.sqrt_nonneg (∑ j : Fin (n - q), (r'' j / 2) ^ 2)]
        exact hsum.trans hR_le
      have hR''_nonneg : 0 ≤ R'' := by
        dsimp only [R'']
        linarith [Real.sqrt_nonneg (∑ j : Fin (n - q), (r'' j / 2) ^ 2)]
      exact (sq_le_sq₀ (norm_nonneg v) hR''_nonneg).mp hsq
    have hS_compact : IsCompact S_box :=
      (isCompact_closedBall (0 : Cn (n - q)) R'').of_isClosed_subset hS_closed hS_sub_ball
    have hS_sub_poly : S_box ⊆ polydisc r'' := fun v hv j =>
      lt_of_le_of_lt (hv j) (half_lt_self (hr''_pos j))
    let Q : Set (Cn n) :=
      (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) '' (K₀ ×ˢ S_box)
    have hQ_compact : IsCompact Q := (hK₀.prod hS_compact).image continuous_combineCoords
    have hQ_sub_cyl : Q ⊆ cylinderSet (polydisc r') (polydisc r'') := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨by simpa [projFirst_combineCoords hq_lt.le] using hK₀_sub hu,
        by simpa [projRest_combineCoords] using hS_sub_poly hv⟩
    have hrepQ_eq : repC ∩ Q = closure repC ∩ Q := by
      apply Set.Subset.antisymm
      · exact Set.inter_subset_inter_left Q subset_closure
      · intro z ⟨hzcl, hzQ⟩
        have hzcyl : z ∈ cylinderSet (polydisc r') (polydisc r'') := hQ_sub_cyl hzQ
        have hzrep : z ∈ repC := by
          rw [← isAnalyticSet_closure_inter hAna_repC]
          exact ⟨hzcl, hzcyl⟩
        exact ⟨hzrep, hzQ⟩
    have hrepQ_compact : IsCompact (repC ∩ Q) := by
      rw [hrepQ_eq]
      exact hQ_compact.of_isClosed_subset (isClosed_closure.inter hQ_compact.isClosed)
        Set.inter_subset_right
    have himg_eq : Subtype.val '' (π ⁻¹' K) = repC ∩ Q := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hzK, rfl⟩
        refine ⟨hz, ⟨projFirst q z, projRest q z⟩, ⟨⟨⟨projFirst q z, _⟩, hzK, rfl⟩, ?_⟩,
          combineCoords_proj z⟩
        intro j
        exact (hBnd_repC z hz j).le
      · rintro ⟨hz, ⟨u, v⟩, ⟨huK₀, hvS⟩, rfl⟩
        have hu_pf : projFirst q (combineCoords u v) = u := projFirst_combineCoords hq_lt.le u v
        refine ⟨⟨combineCoords u v, hz⟩, ?_, rfl⟩
        rcases huK₀ with ⟨⟨u', hu'⟩, hu'K, hu'_eq⟩
        have hsub : (⟨projFirst q (combineCoords u v), (hAna_repC.2.1 hz).1⟩ : polydisc r') =
            ⟨u', hu'⟩ := by
          ext1
          exact hu_pf.trans hu'_eq.symm
        change (⟨projFirst q (combineCoords u v), (hAna_repC.2.1 hz).1⟩ : polydisc r') ∈ K
        rwa [hsub]
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg_eq]
    exact hrepQ_compact
  have hFiber0 : repC ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} := by
    apply Set.Subset.antisymm
    · intro z ⟨hzrep, hzpf⟩
      exact (hball_n (hcyl_ball hzrep.1)).1 hzrep.2 hzpf
    · rw [Set.singleton_subset_iff]
      refine ⟨⟨⟨by simpa [map_zero] using zero_mem_polydisc hr'_pos,
        by simpa [map_zero] using zero_mem_polydisc hr''_pos⟩, hg_zero0⟩, map_zero _⟩
  refine ⟨r', r'', repC, μ, d, hr'_pos, hr''_pos, hAna_repC, hGerm_repC, D.hP_prim_deg, hd_holo,
    hd_ne, hBnd_repC, hProper, hFiber0, ?_⟩
  intro w' hw' hdw'
  have hq_w' := hball_q (hpoly_q_ball hw')
  have hdiscRes_w' : D.discRes.repFn w' ≠ 0 := by
    intro h0
    apply hdw'
    dsimp only [d]
    rw [hq_w'.2.2.2.2.2.2.1, h0, mul_zero]
  obtain ⟨N₀, hN₀o, hw'N₀, _, w_fn, hw_diff, hw_inj, hw_roots⟩ :=
    holo_roots_split_of_bezout_implicit hr'_pos D.hP_prim_dist.monic D.hP_prim_deg
      (fun j hj z' hz' => (hball_q (hpoly_q_ball hz')).2.2.2.1 j hj)
      (fun z' hz' => (hball_q (hpoly_q_ball hz')).2.2.2.2.1)
      (fun z' hz' => (hball_q (hpoly_q_ball hz')).2.2.1)
      (fun z' hz' => (hball_q (hpoly_q_ball hz')).2.2.2.2.2.2.2)
      w' hw' hdiscRes_w'
  let N : Set (Cn q) := N₀ ∩ {u ∈ polydisc r' | d u ≠ 0}
  have hNo : IsOpen N :=
    hN₀o.inter (hd_holo.continuousOn.isOpen_inter_preimage (isOpen_polydisc r') isOpen_ne)
  have hw'N : w' ∈ N := ⟨hw'N₀, hw', hdw'⟩
  have hN_sub : N ⊆ polydisc r' \ {u : Cn q | d u = 0} := fun u hu => hu.2
  have hN_N₀ : N ⊆ N₀ := fun _ hu => hu.1
  have hN_poly : N ⊆ polydisc r' := fun u hu => hu.2.1
  have hδ_ne_N : ∀ u ∈ N, D.δ.repFn u ≠ 0 := fun u hu h0 => by
    apply hu.2.2
    dsimp only [d]
    rw [(hball_q (hpoly_q_ball (hN_poly hu))).2.2.2.2.2.2.1, h0, zero_mul]
  let g_fn : Fin μ → Cn q → Cn (n - q) := fun l u =>
    Cn.mk fun j => (polyEvalAt (D.Q_coord j) u).eval (w_fn l u) / D.δ.repFn u
  refine ⟨N, hNo, hw'N, hN_sub, g_fn, ?_, ?_, ?_, ?_⟩
  · intro l
    refine diffOn_cn_mk fun j => ?_
    have hnum : DifferentiableOn ℂ (fun u => (polyEvalAt (D.Q_coord j) u).eval (w_fn l u)) N := by
      have heq : (fun u => (polyEvalAt (D.Q_coord j) u).eval (w_fn l u)) =
          fun u => ∑ k ∈ Finset.range ((D.Q_coord j).natDegree + 1),
            ((D.Q_coord j).coeff k).repFn u * (w_fn l u) ^ k := by
        ext u
        simp only [polyEvalAt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [heq]
      refine DifferentiableOn.fun_sum fun k hk => ?_
      have hk_le : k ≤ (D.Q_coord j).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc_diff : DifferentiableOn ℂ (fun u => ((D.Q_coord j).coeff k).repFn u) N :=
        ((D.Q_coord j).coeff k).differentiableOn_repFn.mono
          fun u hu => (hball_q (hpoly_q_ball (hN_poly hu))).2.2.2.2.2.1 j k hk_le
      exact hc_diff.mul (((hw_diff l).mono hN_N₀).pow k)
    have hden : DifferentiableOn ℂ D.δ.repFn N :=
      D.δ.differentiableOn_repFn.mono fun u hu => (hball_q (hpoly_q_ball (hN_poly hu))).2.1
    simp_rw [div_eq_mul_inv]
    exact hnum.mul (hden.inv hδ_ne_N)
  · intro l u hu
    have hroot_w : (polyEvalAt D.P_prim u).eval (w_fn l u) = 0 :=
      (hw_roots u (hN_N₀ hu) (w_fn l u)).mpr ⟨l, rfl⟩
    have hP_j := (hparam_lift u (hpoly_ρ' (hN_poly hu)) hu.2.2 (w_fn l u) hroot_w).2.1
    intro j
    have hlt := hr'_coord_bnd j u (hpoly_coord j (hN_poly hu)) (g_fn l u j) (hP_j j)
    exact lt_trans hlt (half_lt_self (hr''_pos j))
  · intro l₁ l₂ hne u hu h_eq
    have hroot_1 : (polyEvalAt D.P_prim u).eval (w_fn l₁ u) = 0 :=
      (hw_roots u (hN_N₀ hu) (w_fn l₁ u)).mpr ⟨l₁, rfl⟩
    have hroot_2 : (polyEvalAt D.P_prim u).eval (w_fn l₂ u) = 0 :=
      (hw_roots u (hN_N₀ hu) (w_fn l₂ u)).mpr ⟨l₂, rfl⟩
    have hxi_1 : D.ξ.repFn (combineCoords u (g_fn l₁ u)) = w_fn l₁ u :=
      (hparam_lift u (hpoly_ρ' (hN_poly hu)) hu.2.2 (w_fn l₁ u) hroot_1).2.2.2
    have hxi_2 : D.ξ.repFn (combineCoords u (g_fn l₂ u)) = w_fn l₂ u :=
      (hparam_lift u (hpoly_ρ' (hN_poly hu)) hu.2.2 (w_fn l₂ u) hroot_2).2.2.2
    have h_w_eq : w_fn l₁ u = w_fn l₂ u := by
      rw [← hxi_1, ← hxi_2, h_eq]
    exact hw_inj l₁ l₂ hne u (hN_N₀ hu) h_w_eq
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, cylinderSet]
    constructor
    · rintro ⟨hzrep, hzN, hzr''⟩
      let u : Cn q := projFirst q z
      have hz_ball : z ∈ Metric.ball (0 : Cn n) R_n := hcyl_ball hzrep.1
      have hP_prim_0 : (polyEvalAt D.P_prim u).eval (D.ξ.repFn z) = 0 :=
        (hball_n hz_ball).2.1 hzrep.2
      obtain ⟨l, hxi_eq⟩ := (hw_roots u (hN_N₀ hzN) (D.ξ.repFn z)).mp hP_prim_0
      refine ⟨l, u, hzN, ?_⟩
      have hQ_eq : projRest q z = g_fn l u := by
        apply Cn.ext
        intro j
        have hsub0 := (hball_n hz_ball).2.2.2 j hzrep.2
        have hmul_eq : D.δ.repFn u * projRest q z j =
            (polyEvalAt (D.Q_coord j) u).eval (w_fn l u) := by
          rw [← hxi_eq]
          exact sub_eq_zero.mp hsub0
        change projRest q z j = (polyEvalAt (D.Q_coord j) u).eval (w_fn l u) / D.δ.repFn u
        exact (eq_div_iff (hδ_ne_N u hzN)).mpr (by rw [mul_comm]; exact hmul_eq)
      rw [← hQ_eq, combineCoords_proj]
    · rintro ⟨l, u, huN, rfl⟩
      have hroot_w : (polyEvalAt D.P_prim u).eval (w_fn l u) = 0 :=
        (hw_roots u (hN_N₀ huN) (w_fn l u)).mpr ⟨l, rfl⟩
      have hlift := hparam_lift u (hpoly_ρ' (hN_poly huN)) huN.2.2 (w_fn l u) hroot_w
      have hg_poly : g_fn l u ∈ polydisc r'' := fun j =>
        lt_trans (hr'_coord_bnd j u (hpoly_coord j (hN_poly huN)) (g_fn l u j) (hlift.2.1 j))
          (half_lt_self (hr''_pos j))
      refine ⟨⟨⟨?_, ?_⟩, hlift.2.2.1⟩, ?_, ?_⟩
      · simpa [projFirst_combineCoords hq_lt.le] using hN_poly huN
      · simpa [projRest_combineCoords] using hg_poly
      · simpa [projFirst_combineCoords hq_lt.le] using huN
      · simpa [projRest_combineCoords] using hg_poly

end Catlin.Standard.AnalyticGeometry.Cover.PrimeCover

import Catlin.Standard.AnalyticGeometry.Cover.PrimeCover
import Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp

/-!
# Catlin.Standard.AnalyticGeometry.Cover.MultiBranchDiscriminant

Cross-branch resultant separation along `z'' ∈ ℂ^{n-q}`, simultaneous polydisc restriction with
boundary isolation, and disjoint multi-branch local parametrization for a pure `q`-dimensional
analytic germ `V` at `0 ∈ ℂⁿ` (`1 ≤ q < n`) with `V ⊓ L_q = {0}`.

Supporting infrastructure for `pf-p10-cover-multiBranch` and `PureCoverAssembly`.

## Main declarations

* `exists_cross_resultant_of_ne_primes`, `exists_branch_disjoint_multiplier_of_ne`: separating
  `ℂ`-linear combination in `z''` and nonzero resultant discriminant vanishing on `repC₁ ∩ repC₂`.
* `restrict_cover_to_common_polydisc`, `isProperMap_of_polydisc_boundary_isolation`,
  `holo_finset_prod_ne_zero_on_polydisc`: common-polydisc shrinking, boundary-isolation properness,
  and nonvanishing of finite products on polydiscs.
* `multi_branch_cover_disjoint` (target of `pf-p10-cover-multiBranch`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Cover.PrimeCover

namespace Catlin.Standard.AnalyticGeometry.Cover.MultiBranchDiscriminant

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

private theorem repFn_eventually_embedUp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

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

private theorem polydisc_mono {m : ℕ} {r₁ r₂ : Fin m → ℝ} (hle : ∀ i, r₁ i ≤ r₂ i) :
    polydisc r₁ ⊆ polydisc r₂ := fun _ hz i => lt_of_lt_of_le (hz i) (hle i)

private theorem isAnalyticSet_biUnion_finset {n : ℕ} {ι : Type*} (S : Finset ι)
    {U : Set (Cn n)} (hUo : IsOpen U) (X : ι → Set (Cn n))
    (hX : ∀ i ∈ S, IsAnalyticSet U (X i)) :
    IsAnalyticSet U (⋃ i ∈ S, X i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using isAnalyticSet_empty hUo
  | @insert a s has ih =>
    have hunion : (⋃ i ∈ insert a s, X i) = X a ∪ ⋃ i ∈ s, X i := by
      ext z; simp
    rw [hunion]
    exact (hX a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

private theorem ofSet_biUnion_finset {n : ℕ} {ι : Type*} (S : Finset ι)
    (Y : ι → Set (Cn n)) :
    (SetGerm.ofSet (⋃ i ∈ S, Y i) : SetGerm0 n) = S.sup (fun i => SetGerm.ofSet (Y i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hunion : (⋃ i ∈ insert a s, Y i) = Y a ∪ ⋃ i ∈ s, Y i := by
      ext z; simp
    rw [Finset.sup_insert, hunion, SetGerm.ofSet_union, ih]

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

private theorem exists_field_iso_of_all_minpoly_eq_alg
    (R S₁ S₂ : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] (hinjC : Function.Injective (algebraMap ℂ R))
    [CommRing S₁] [IsDomain S₁] [Algebra R S₁] [Module.Finite R S₁]
    (hinj₁ : Function.Injective (algebraMap R S₁))
    (hFaith₁ : FaithfulSMul R (FractionRing S₁))
    [CommRing S₂] [IsDomain S₂] [Algebra R S₂] [Module.Finite R S₂]
    (hinj₂ : Function.Injective (algebraMap R S₂))
    (hFaith₂ : FaithfulSMul R (FractionRing S₂))
    (m : ℕ) (z₁_S : Fin m → S₁) (z₂_S : Fin m → S₂) (c₀ : Fin m → ℂ)
    (hprim₁ :
      let _ : FaithfulSMul R (FractionRing S₁) := hFaith₁
      let _ : Algebra (FractionRing R) (FractionRing S₁) :=
        FractionRing.liftAlgebra R (FractionRing S₁)
      IntermediateField.adjoin (FractionRing R)
        ({algebraMap S₁ (FractionRing S₁)
          (∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c₀ j)) * z₁_S j)} :
            Set (FractionRing S₁)) = ⊤)
    (hprim₂ :
      let _ : FaithfulSMul R (FractionRing S₂) := hFaith₂
      let _ : Algebra (FractionRing R) (FractionRing S₂) :=
        FractionRing.liftAlgebra R (FractionRing S₂)
      IntermediateField.adjoin (FractionRing R)
        ({algebraMap S₂ (FractionRing S₂)
          (∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c₀ j)) * z₂_S j)} :
            Set (FractionRing S₂)) = ⊤)
    (hmin_eq : ∀ c : Fin m → ℂ,
      minpoly R (∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c j)) * z₁_S j) =
        minpoly R (∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c j)) * z₂_S j)) :
    let _ : FaithfulSMul R (FractionRing S₁) := hFaith₁
    let _ : Algebra (FractionRing R) (FractionRing S₁) :=
      FractionRing.liftAlgebra R (FractionRing S₁)
    let _ : FaithfulSMul R (FractionRing S₂) := hFaith₂
    let _ : Algebra (FractionRing R) (FractionRing S₂) :=
      FractionRing.liftAlgebra R (FractionRing S₂)
    ∃ ψ : FractionRing S₁ →ₐ[FractionRing R] FractionRing S₂,
      ∀ k : Fin m,
        ψ (algebraMap S₁ (FractionRing S₁) (z₁_S k)) =
          algebraMap S₂ (FractionRing S₂) (z₂_S k) := by
  classical
  have : FaithfulSMul R S₁ := (faithfulSMul_iff_algebraMap_injective R S₁).mpr hinj₁
  have : FaithfulSMul R S₂ := (faithfulSMul_iff_algebraMap_injective R S₂).mpr hinj₂
  let K := FractionRing R
  let L₁ := FractionRing S₁
  let L₂ := FractionRing S₂
  let _ : FaithfulSMul R L₁ := hFaith₁
  let _ : Algebra K L₁ := FractionRing.liftAlgebra R L₁
  have : IsScalarTower R K L₁ := FractionRing.isScalarTower_liftAlgebra R L₁
  let _ : FaithfulSMul R L₂ := hFaith₂
  let _ : Algebra K L₂ := FractionRing.liftAlgebra R L₂
  have : IsScalarTower R K L₂ := FractionRing.isScalarTower_liftAlgebra R L₂
  have hcharR : CharZero R := charZero_of_injective_algebraMap hinjC
  have hcharK : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hloc₁ := isLocalization_fractionRing_of_finite_injective R S₁ hinj₁
  have hloc₂ := isLocalization_fractionRing_of_finite_injective R S₂ hinj₂
  have hfinKL₁ : FiniteDimensional K L₁ := Module.Finite.of_isLocalization R S₁ (nonZeroDivisors R)
  have hfinKL₂ : FiniteDimensional K L₂ := Module.Finite.of_isLocalization R S₂ (nonZeroDivisors R)
  have hsepKL₂ : Algebra.IsSeparable K L₂ := Algebra.IsSeparable.of_integral K L₂
  let F' := AlgebraicClosure K
  let _ : Fintype (L₂ →ₐ[K] F') := inferInstance
  let ξ₁_S : (Fin m → ℂ) → S₁ := fun c =>
    ∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c j)) * z₁_S j
  let ξ₂_S : (Fin m → ℂ) → S₂ := fun c =>
    ∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c j)) * z₂_S j
  let ξ₁_L : (Fin m → ℂ) → L₁ := fun c => algebraMap S₁ L₁ (ξ₁_S c)
  let ξ₂_L : (Fin m → ℂ) → L₂ := fun c => algebraMap S₂ L₂ (ξ₂_S c)
  let z₁_L : Fin m → L₁ := fun j => algebraMap S₁ L₁ (z₁_S j)
  let z₂_L : Fin m → L₂ := fun j => algebraMap S₂ L₂ (z₂_S j)
  have hminK_eq : ∀ c : Fin m → ℂ, minpoly K (ξ₁_L c) = minpoly K (ξ₂_L c) := by
    intro c
    have h1 : minpoly K (ξ₁_L c) = (minpoly R (ξ₁_S c)).map (algebraMap R K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L₁
        (Algebra.IsIntegral.isIntegral (ξ₁_S c) : IsIntegral R (ξ₁_S c))
    have h2 : minpoly K (ξ₂_L c) = (minpoly R (ξ₂_S c)).map (algebraMap R K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L₂
        (Algebra.IsIntegral.isIntegral (ξ₂_S c) : IsIntegral R (ξ₂_S c))
    rw [h1, h2, hmin_eq c]
  let pb₁₀ : PowerBasis K L₁ :=
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (ξ₁_L c₀) : IsIntegral K (ξ₁_L c₀))).map
        ((IntermediateField.equivOfEq hprim₁).trans IntermediateField.topEquiv)
  have hpb₁₀_gen : pb₁₀.gen = ξ₁_L c₀ := by
    simp [pb₁₀]
  let pb₂₀ : PowerBasis K L₂ :=
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (ξ₂_L c₀) : IsIntegral K (ξ₂_L c₀))).map
        ((IntermediateField.equivOfEq hprim₂).trans IntermediateField.topEquiv)
  have hpb₂₀_gen : pb₂₀.gen = ξ₂_L c₀ := by
    simp [pb₂₀]
  have haev_ψ : Polynomial.aeval (ξ₂_L c₀) (minpoly K pb₁₀.gen) = 0 := by
    rw [hpb₁₀_gen, hminK_eq c₀]
    exact minpoly.aeval K (ξ₂_L c₀)
  let ψ : L₁ →ₐ[K] L₂ := pb₁₀.lift (ξ₂_L c₀) haev_ψ
  have hψ_gen : ψ (ξ₁_L c₀) = ξ₂_L c₀ := by
    rw [← hpb₁₀_gen]
    exact pb₁₀.lift_gen (ξ₂_L c₀) haev_ψ
  have hdeg_pos : 0 < ((minpoly K (ξ₁_L c₀)).map (algebraMap K F')).degree := by
    rw [Polynomial.natDegree_pos_iff_degree_pos.symm,
      (minpoly.monic (Algebra.IsIntegral.isIntegral (ξ₁_L c₀) : IsIntegral K (ξ₁_L c₀))).natDegree_map]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (ξ₁_L c₀))
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg_pos.ne'
  have haev_τ : Polynomial.aeval α (minpoly K pb₁₀.gen) = 0 := by
    rw [hpb₁₀_gen, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hα
  let τ₀ : L₁ →ₐ[K] F' := pb₁₀.lift α haev_τ
  let ιCF' : ℂ →+* F' := (algebraMap K F').comp ((algebraMap R K).comp (algebraMap ℂ R))
  have hιCF'_inj : Function.Injective ιCF' :=
    (RingHom.injective (algebraMap K F')).comp ((IsFractionRing.injective R K).comp hinjC)
  refine ⟨ψ, fun k => ?_⟩
  let badSet : Finset F' := Finset.univ.image fun e : (L₂ →ₐ[K] F') × (L₂ →ₐ[K] F') =>
    -(e.1 (ξ₂_L c₀) - e.2 (ξ₂_L c₀)) / (e.1 (z₂_L k) - e.2 (z₂_L k))
  let good : Set ℂ := Set.univ \ (ιCF' ⁻¹' (badSet : Set F'))
  have hbad_fin : (ιCF' ⁻¹' (badSet : Set F')).Finite :=
    badSet.finite_toSet.preimage hιCF'_inj.injOn
  have hgood_inf : good.Infinite := Set.infinite_univ.sdiff hbad_fin
  have : Infinite good := Set.infinite_coe_iff.mpr hgood_inf
  let c_t : ℂ → Fin m → ℂ := fun t j => c₀ j + if j = k then t else 0
  have hξ₁_t : ∀ t : ℂ, ξ₁_L (c_t t) =
      ξ₁_L c₀ + algebraMap R L₁ (algebraMap ℂ R t) * z₁_L k := by
    intro t
    have hS : ξ₁_S (c_t t) = ξ₁_S c₀ + algebraMap R S₁ (algebraMap ℂ R t) * z₁_S k := by
      dsimp only [ξ₁_S, c_t]
      have hsplit : ∀ j : Fin m,
          algebraMap R S₁ (algebraMap ℂ R (c₀ j + if j = k then t else 0)) * z₁_S j =
            algebraMap R S₁ (algebraMap ℂ R (c₀ j)) * z₁_S j +
              if j = k then algebraMap R S₁ (algebraMap ℂ R t) * z₁_S j else 0 := by
        intro j
        split_ifs with hjk
        · rw [map_add, map_add, add_mul]
        · rw [add_zero]
          simp
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    dsimp only [ξ₁_L, z₁_L]
    rw [hS, map_add, map_mul, IsScalarTower.algebraMap_apply R S₁ L₁]
  have hξ₂_t : ∀ t : ℂ, ξ₂_L (c_t t) =
      ξ₂_L c₀ + algebraMap R L₂ (algebraMap ℂ R t) * z₂_L k := by
    intro t
    have hS : ξ₂_S (c_t t) = ξ₂_S c₀ + algebraMap R S₂ (algebraMap ℂ R t) * z₂_S k := by
      dsimp only [ξ₂_S, c_t]
      have hsplit : ∀ j : Fin m,
          algebraMap R S₂ (algebraMap ℂ R (c₀ j + if j = k then t else 0)) * z₂_S j =
            algebraMap R S₂ (algebraMap ℂ R (c₀ j)) * z₂_S j +
              if j = k then algebraMap R S₂ (algebraMap ℂ R t) * z₂_S j else 0 := by
        intro j
        split_ifs with hjk
        · rw [map_add, map_add, add_mul]
        · rw [add_zero]
          simp
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    dsimp only [ξ₂_L, z₂_L]
    rw [hS, map_add, map_mul, IsScalarTower.algebraMap_apply R S₂ L₂]
  have hφ_const₁ : ∀ (φ : L₁ →ₐ[K] F') (t : ℂ),
      φ (algebraMap R L₁ (algebraMap ℂ R t)) = ιCF' t := by
    intro φ t
    rw [IsScalarTower.algebraMap_apply R K L₁, φ.commutes]
    rfl
  have hφ_const₂ : ∀ (φ : L₂ →ₐ[K] F') (t : ℂ),
      φ (algebraMap R L₂ (algebraMap ℂ R t)) = ιCF' t := by
    intro φ t
    rw [IsScalarTower.algebraMap_apply R K L₂, φ.commutes]
    rfl
  have hprim_t : ∀ t : good, IntermediateField.adjoin K ({ξ₂_L (c_t t.1)} : Set L₂) = ⊤ := by
    intro t
    refine (Field.primitive_element_iff_algHom_eq_of_eval' K F' (fun _ => IsAlgClosed.splits _)
      (ξ₂_L (c_t t.1))).mpr ?_
    intro φ₁ φ₂ hagree
    by_contra hne_φ
    have hξ₂₀_ne : φ₁ (ξ₂_L c₀) ≠ φ₂ (ξ₂_L c₀) := by
      intro heq
      apply hne_φ
      apply pb₂₀.algHom_ext
      rw [hpb₂₀_gen]
      exact heq
    dsimp only at hagree
    rw [hξ₂_t t.1] at hagree
    simp only [map_add, map_mul, hφ_const₂] at hagree
    have hmul_eq : ιCF' t.1 * (φ₁ (z₂_L k) - φ₂ (z₂_L k)) = -(φ₁ (ξ₂_L c₀) - φ₂ (ξ₂_L c₀)) := by
      linear_combination hagree
    have hz_ne : φ₁ (z₂_L k) - φ₂ (z₂_L k) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul_eq
      exact hξ₂₀_ne (sub_eq_zero.mp (neg_eq_zero.mp hmul_eq.symm))
    have ht_eq : ιCF' t.1 = -(φ₁ (ξ₂_L c₀) - φ₂ (ξ₂_L c₀)) / (φ₁ (z₂_L k) - φ₂ (z₂_L k)) :=
      (eq_div_iff hz_ne).mpr hmul_eq
    apply t.2.2
    rw [Set.mem_preimage, Finset.mem_coe, ht_eq]
    dsimp only [badSet]
    rw [Finset.mem_image]
    exact ⟨(φ₁, φ₂), Finset.mem_univ _, rfl⟩
  have hσ_ex : ∀ t : good, ∃ φ : L₂ →ₐ[K] F', φ (ξ₂_L (c_t t.1)) = τ₀ (ξ₁_L (c_t t.1)) := by
    intro t
    let pb_t : PowerBasis K L₂ :=
      (IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (ξ₂_L (c_t t.1)) : IsIntegral K (ξ₂_L (c_t t.1)))).map
          ((IntermediateField.equivOfEq (hprim_t t)).trans IntermediateField.topEquiv)
    have hpb_t_gen : pb_t.gen = ξ₂_L (c_t t.1) := by simp [pb_t]
    have haev_t : Polynomial.aeval (τ₀ (ξ₁_L (c_t t.1))) (minpoly K pb_t.gen) = 0 := by
      rw [hpb_t_gen, ← hminK_eq (c_t t.1), Polynomial.aeval_algHom_apply,
        minpoly.aeval K (ξ₁_L (c_t t.1)), map_zero]
    exact ⟨pb_t.lift (τ₀ (ξ₁_L (c_t t.1))) haev_t, by rw [← hpb_t_gen]; exact pb_t.lift_gen _ _⟩
  let σ : good → (L₂ →ₐ[K] F') := fun t => Classical.choose (hσ_ex t)
  have hσ_spec : ∀ t : good, σ t (ξ₂_L (c_t t.1)) = τ₀ (ξ₁_L (c_t t.1)) := fun t =>
    Classical.choose_spec (hσ_ex t)
  obtain ⟨σ₀, hσ₀_inf⟩ := Finite.exists_infinite_fiber σ
  have hfib_inf : (σ ⁻¹' {σ₀}).Infinite := Set.infinite_coe_iff.mp hσ₀_inf
  obtain ⟨t₁, ht₁⟩ := hfib_inf.nonempty
  obtain ⟨t₂, ht₂⟩ := (hfib_inf.sdiff (Set.finite_singleton t₁)).nonempty
  have ht₁_eq : σ t₁ = σ₀ := ht₁
  have ht₂_eq : σ t₂ = σ₀ := ht₂.1
  have hne_t : t₂ ≠ t₁ := ht₂.2
  have hne_c : t₁.1 ≠ t₂.1 := fun h => hne_t (Subtype.ext h.symm)
  have h_eq₁ : σ₀ (ξ₂_L (c_t t₁.1)) = τ₀ (ξ₁_L (c_t t₁.1)) := ht₁_eq ▸ hσ_spec t₁
  have h_eq₂ : σ₀ (ξ₂_L (c_t t₂.1)) = τ₀ (ξ₁_L (c_t t₂.1)) := ht₂_eq ▸ hσ_spec t₂
  rw [hξ₂_t t₁.1, hξ₁_t t₁.1] at h_eq₁
  simp only [map_add, map_mul, hφ_const₂, hφ_const₁] at h_eq₁
  rw [hξ₂_t t₂.1, hξ₁_t t₂.1] at h_eq₂
  simp only [map_add, map_mul, hφ_const₂, hφ_const₁] at h_eq₂
  have hdiff : (ιCF' t₁.1 - ιCF' t₂.1) * σ₀ (z₂_L k) = (ιCF' t₁.1 - ιCF' t₂.1) * τ₀ (z₁_L k) := by
    linear_combination h_eq₁ - h_eq₂
  have hdiff_ne : ιCF' t₁.1 - ιCF' t₂.1 ≠ 0 :=
    sub_ne_zero.mpr fun h => hne_c (hιCF'_inj h)
  have hz_agree : σ₀ (z₂_L k) = τ₀ (z₁_L k) := mul_left_cancel₀ hdiff_ne hdiff
  have hgen_agree : σ₀ (ξ₂_L c₀) = τ₀ (ξ₁_L c₀) := by
    rw [hz_agree] at h_eq₁
    linear_combination h_eq₁
  have hτ_eq : τ₀ = σ₀.comp ψ := by
    apply pb₁₀.algHom_ext
    rw [hpb₁₀_gen]
    change τ₀ (ξ₁_L c₀) = σ₀ (ψ (ξ₁_L c₀))
    rw [hψ_gen, hgen_agree]
  have himg_eq : σ₀ (ψ (z₁_L k)) = σ₀ (z₂_L k) := by
    change (σ₀.comp ψ) (z₁_L k) = _
    rw [← hτ_eq, hz_agree]
  exact σ₀.injective himg_eq

private theorem transfer_mvPoly_zero_of_alg
    (R S₁ S₂ : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] (hinjC : Function.Injective (algebraMap ℂ R))
    [CommRing S₁] [IsDomain S₁] [Algebra R S₁] [Module.Finite R S₁]
    (hinj₁ : Function.Injective (algebraMap R S₁))
    (hFaith₁ : FaithfulSMul R (FractionRing S₁))
    [CommRing S₂] [IsDomain S₂] [Algebra R S₂] [Module.Finite R S₂]
    (hinj₂ : Function.Injective (algebraMap R S₂))
    (hFaith₂ : FaithfulSMul R (FractionRing S₂))
    (m : ℕ) (z₁_S : Fin m → S₁) (z₂_S : Fin m → S₂) (c₀ : Fin m → ℂ)
    (ξ₁₀_S : S₁) (ξ₂₀_S : S₂)
    (hξ₁₀_eq : ξ₁₀_S = ∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c₀ j)) * z₁_S j)
    (hξ₂₀_eq : ξ₂₀_S = ∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c₀ j)) * z₂_S j)
    (hprim₁ :
      let _ : FaithfulSMul R (FractionRing S₁) := hFaith₁
      let _ : Algebra (FractionRing R) (FractionRing S₁) :=
        FractionRing.liftAlgebra R (FractionRing S₁)
      IntermediateField.adjoin (FractionRing R)
        ({algebraMap S₁ (FractionRing S₁) ξ₁₀_S} : Set (FractionRing S₁)) = ⊤)
    (hprim₂ :
      let _ : FaithfulSMul R (FractionRing S₂) := hFaith₂
      let _ : Algebra (FractionRing R) (FractionRing S₂) :=
        FractionRing.liftAlgebra R (FractionRing S₂)
      IntermediateField.adjoin (FractionRing R)
        ({algebraMap S₂ (FractionRing S₂) ξ₂₀_S} : Set (FractionRing S₂)) = ⊤)
    (hmin_eq : ∀ c : Fin m → ℂ,
      minpoly R (∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c j)) * z₁_S j) =
        minpoly R (∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c j)) * z₂_S j))
    (gtilde : MvPolynomial (Fin m) R)
    (hzero₁ : MvPolynomial.eval₂Hom (algebraMap R S₁) z₁_S gtilde = 0) :
    MvPolynomial.eval₂Hom (algebraMap R S₂) z₂_S gtilde = 0 := by
  let K := FractionRing R
  let L₁ := FractionRing S₁
  let L₂ := FractionRing S₂
  let _ : FaithfulSMul R L₁ := hFaith₁
  let _ : Algebra K L₁ := FractionRing.liftAlgebra R L₁
  have htower₁ : IsScalarTower R K L₁ := FractionRing.isScalarTower_liftAlgebra R L₁
  let _ : FaithfulSMul R L₂ := hFaith₂
  let _ : Algebra K L₂ := FractionRing.liftAlgebra R L₂
  have htower₂ : IsScalarTower R K L₂ := FractionRing.isScalarTower_liftAlgebra R L₂
  have hprim₁' : IntermediateField.adjoin K
      ({algebraMap S₁ L₁ (∑ j : Fin m, algebraMap R S₁ (algebraMap ℂ R (c₀ j)) * z₁_S j)} :
        Set L₁) = ⊤ := by
    rw [← hξ₁₀_eq]
    exact hprim₁
  have hprim₂' : IntermediateField.adjoin K
      ({algebraMap S₂ L₂ (∑ j : Fin m, algebraMap R S₂ (algebraMap ℂ R (c₀ j)) * z₂_S j)} :
        Set L₂) = ⊤ := by
    rw [← hξ₂₀_eq]
    exact hprim₂
  obtain ⟨Ψ, hΨ⟩ := exists_field_iso_of_all_minpoly_eq_alg R S₁ S₂ hinjC hinj₁ hFaith₁
    hinj₂ hFaith₂ m z₁_S z₂_S c₀ hprim₁' hprim₂' hmin_eq
  have hL₁_zero : algebraMap S₁ L₁ (MvPolynomial.eval₂Hom (algebraMap R S₁) z₁_S gtilde) = 0 := by
    rw [hzero₁, map_zero]
  have hev_L₁ : algebraMap S₁ L₁ (MvPolynomial.eval₂Hom (algebraMap R S₁) z₁_S gtilde) =
      MvPolynomial.eval₂Hom (algebraMap R L₁) (fun j => algebraMap S₁ L₁ (z₁_S j)) gtilde := by
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    congr 1
  have hev_L₂ : algebraMap S₂ L₂ (MvPolynomial.eval₂Hom (algebraMap R S₂) z₂_S gtilde) =
      MvPolynomial.eval₂Hom (algebraMap R L₂) (fun j => algebraMap S₂ L₂ (z₂_S j)) gtilde := by
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    congr 1
  have hΨ_eval : MvPolynomial.eval₂Hom (algebraMap R L₂) (fun j => algebraMap S₂ L₂ (z₂_S j)) gtilde =
      Ψ (MvPolynomial.eval₂Hom (algebraMap R L₁) (fun j => algebraMap S₁ L₁ (z₁_S j)) gtilde) := by
    change _ = Ψ.toRingHom _
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    have hcomp : Ψ.toRingHom.comp (algebraMap R L₁) = algebraMap R L₂ := by
      ext r
      change Ψ (algebraMap R L₁ r) = algebraMap R L₂ r
      rw [htower₁.algebraMap_apply, Ψ.commutes, ← htower₂.algebraMap_apply]
    have hzx : (fun j => Ψ.toRingHom (algebraMap S₁ L₁ (z₁_S j))) =
        fun j => algebraMap S₂ L₂ (z₂_S j) :=
      funext hΨ
    rw [hcomp, hzx]
  have hL₂_zero : algebraMap S₂ L₂ (MvPolynomial.eval₂Hom (algebraMap R S₂) z₂_S gtilde) = 0 := by
    rw [hev_L₂, hΨ_eval, ← hev_L₁, hL₁_zero, map_zero]
  exact IsFractionRing.injective S₂ L₂ (hL₂_zero.trans (map_zero _).symm)

private theorem cross_resultant_ne_zero_of_ne_minpoly_alg
    (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {P₁ P₂ : Polynomial R} (hP₁_monic : P₁.Monic) (hP₂_monic : P₂.Monic)
    (hP₁_deg : 1 ≤ P₁.natDegree) (hP₂_deg : 1 ≤ P₂.natDegree)
    (hne : P₁ ≠ P₂)
    (hP₁_irr : Irreducible (P₁.map (algebraMap R (FractionRing R))))
    (hP₂_irr : Irreducible (P₂.map (algebraMap R (FractionRing R)))) :
    ∃ U V : Polynomial R,
      P₁.resultant P₂ ≠ 0 ∧ U * P₁ + V * P₂ = Polynomial.C (P₁.resultant P₂) := by
  let K := FractionRing R
  let P₁K := P₁.map (algebraMap R K)
  let P₂K := P₂.map (algebraMap R K)
  have hneK : P₁K ≠ P₂K := fun h =>
    hne (Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) h)
  have hP₁K_monic : P₁K.Monic := hP₁_monic.map (algebraMap R K)
  have hP₂K_monic : P₂K.Monic := hP₂_monic.map (algebraMap R K)
  have hnot_dvd : ¬ P₁K ∣ P₂K := by
    intro ⟨Q, hQ⟩
    rcases hP₂_irr.isUnit_or_isUnit hQ with h1 | hQ_unit
    · exact hP₁_irr.not_isUnit h1
    · obtain ⟨u, hu_unit, hu⟩ := Polynomial.isUnit_iff.mp hQ_unit
      have hlead : Polynomial.C u = 1 := by
        have hc := congrArg Polynomial.leadingCoeff hQ
        rw [hP₂K_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP₁K_monic.leadingCoeff,
          one_mul, ← hu, Polynomial.leadingCoeff_C] at hc
        rw [← hc, map_one]
      rw [← hu, hlead, mul_one] at hQ
      exact hneK hQ.symm
  have hcop : IsCoprime P₁K P₂K := hP₁_irr.coprime_iff_not_dvd.mpr hnot_dvd
  have hresK_ne : P₁K.resultant P₂K ≠ 0 := Polynomial.resultant_ne_zero P₁K P₂K hcop
  have hmap_res : algebraMap R K (P₁.resultant P₂) = P₁K.resultant P₂K := by
    have hm : P₁K.natDegree = P₁.natDegree := hP₁_monic.natDegree_map (algebraMap R K)
    have hn : P₂K.natDegree = P₂.natDegree := hP₂_monic.natDegree_map (algebraMap R K)
    have h_eq : P₁K.resultant P₂K = P₁K.resultant P₂K P₁.natDegree P₂.natDegree := by
      conv_lhs => rw [Polynomial.resultant, hm, hn]
      rfl
    rw [h_eq, Polynomial.resultant_map_map P₁ P₂ P₁.natDegree P₂.natDegree (algebraMap R K)]
  have hres_ne : P₁.resultant P₂ ≠ 0 := fun h0 => by
    apply hresK_ne
    rw [← hmap_res, h0, map_zero]
  obtain ⟨U, V, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant P₁ P₂ le_rfl le_rfl (Or.inl (by omega))
  have _ := hP₂_deg
  refine ⟨U, V, hres_ne, ?_⟩
  rw [← hbez]
  ring

/-! ### 1. Cross-branch resultant separation along `z''` -/

private theorem ideal_le_of_all_minpoly_eq {n q : ℕ} (hq_lt : q < n)
    {q₁ q₂ : Ideal (HoloGerm n)} (hq₁ : q₁.IsPrime) (hq₂ : q₂.IsPrime)
    (hinj_q₁ : Function.Injective
      ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hinj_q₂ : Function.Injective
      ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hfin_q₁ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₁) :=
      ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ q₁))
    (hfin_q₂ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₂) :=
      ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ q₂))
    (c₀ : Fin (n - q) → ℂ)
    (hc₀_q₁ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₁) :=
      ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      let _ : IsDomain (HoloGerm n ⧸ q₁) := Ideal.Quotient.isDomain q₁
      let K := FractionRing (HoloGerm q)
      let L₁ := FractionRing (HoloGerm n ⧸ q₁)
      let _ : FaithfulSMul (HoloGerm q) L₁ :=
        (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₁).mpr
          ((IsFractionRing.injective (HoloGerm n ⧸ q₁) L₁).comp hinj_q₁)
      let _ : Algebra K L₁ := FractionRing.liftAlgebra (HoloGerm q) L₁
      IntermediateField.adjoin K
        ({algebraMap (HoloGerm n ⧸ q₁) L₁
          (Ideal.Quotient.mk q₁
            (∑ j : Fin (n - q), c₀ j • coordGerm n ⟨q + j.val, by omega⟩))} : Set L₁) = ⊤)
    (hc₀_q₂ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₂) :=
      ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      let _ : IsDomain (HoloGerm n ⧸ q₂) := Ideal.Quotient.isDomain q₂
      let K := FractionRing (HoloGerm q)
      let L₂ := FractionRing (HoloGerm n ⧸ q₂)
      let _ : FaithfulSMul (HoloGerm q) L₂ :=
        (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₂).mpr
          ((IsFractionRing.injective (HoloGerm n ⧸ q₂) L₂).comp hinj_q₂)
      let _ : Algebra K L₂ := FractionRing.liftAlgebra (HoloGerm q) L₂
      IntermediateField.adjoin K
        ({algebraMap (HoloGerm n ⧸ q₂) L₂
          (Ideal.Quotient.mk q₂
            (∑ j : Fin (n - q), c₀ j • coordGerm n ⟨q + j.val, by omega⟩))} : Set L₂) = ⊤)
    (heq_min : ∀ c : Fin (n - q) → ℂ,
      (let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₁) :=
        ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
       minpoly (HoloGerm q)
         (Ideal.Quotient.mk q₁ (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩))) =
      (let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₂) :=
        ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
       minpoly (HoloGerm q)
         (Ideal.Quotient.mk q₂ (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩)))) :
    q₁ ≤ q₂ := by
  classical
  have _ := hq₂
  have hinjC : Function.Injective (algebraMap ℂ (HoloGerm q)) := fun a b h => by
    have := congrArg (HoloGerm.eval0AlgHom q) h
    simpa using this
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₁) :=
    ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
  let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ q₂) :=
    ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
  let _ : IsDomain (HoloGerm n ⧸ q₁) := Ideal.Quotient.isDomain q₁
  let _ : IsDomain (HoloGerm n ⧸ q₂) := Ideal.Quotient.isDomain q₂
  let L₁ := FractionRing (HoloGerm n ⧸ q₁)
  let L₂ := FractionRing (HoloGerm n ⧸ q₂)
  let hFaith₁ : FaithfulSMul (HoloGerm q) L₁ :=
    (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₁).mpr
      ((IsFractionRing.injective (HoloGerm n ⧸ q₁) L₁).comp hinj_q₁)
  let hFaith₂ : FaithfulSMul (HoloGerm q) L₂ :=
    (faithfulSMul_iff_algebraMap_injective (HoloGerm q) L₂).mpr
      ((IsFractionRing.injective (HoloGerm n ⧸ q₂) L₂).comp hinj_q₂)
  let z₁_S : Fin (n - q) → HoloGerm n ⧸ q₁ := fun j =>
    Ideal.Quotient.mk q₁ (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  let z₂_S : Fin (n - q) → HoloGerm n ⧸ q₂ := fun j =>
    Ideal.Quotient.mk q₂ (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩)
  have hξ₁_alg : ∀ c : Fin (n - q) → ℂ,
      Ideal.Quotient.mk q₁ (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩) =
        ∑ j : Fin (n - q),
          algebraMap (HoloGerm q) (HoloGerm n ⧸ q₁) (algebraMap ℂ (HoloGerm q) (c j)) * z₁_S j := by
    intro c
    dsimp only [z₁_S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [@Algebra.smul_def ℂ (HoloGerm n), map_mul]
    congr 1
    change Ideal.Quotient.mk q₁ (algebraMap ℂ (HoloGerm n) (c j)) =
      Ideal.Quotient.mk q₁ (embedHoloGermUp hq_lt.le (algebraMap ℂ (HoloGerm q) (c j)))
    simp [AlgHom.commutes]
  have hξ₂_alg : ∀ c : Fin (n - q) → ℂ,
      Ideal.Quotient.mk q₂ (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩) =
        ∑ j : Fin (n - q),
          algebraMap (HoloGerm q) (HoloGerm n ⧸ q₂) (algebraMap ℂ (HoloGerm q) (c j)) * z₂_S j := by
    intro c
    dsimp only [z₂_S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [@Algebra.smul_def ℂ (HoloGerm n), map_mul]
    congr 1
    change Ideal.Quotient.mk q₂ (algebraMap ℂ (HoloGerm n) (c j)) =
      Ideal.Quotient.mk q₂ (embedHoloGermUp hq_lt.le (algebraMap ℂ (HoloGerm q) (c j)))
    simp [AlgHom.commutes]
  have heq_min' : ∀ c : Fin (n - q) → ℂ,
      minpoly (HoloGerm q)
        (∑ j : Fin (n - q),
          algebraMap (HoloGerm q) (HoloGerm n ⧸ q₁) (algebraMap ℂ (HoloGerm q) (c j)) * z₁_S j) =
      minpoly (HoloGerm q)
        (∑ j : Fin (n - q),
          algebraMap (HoloGerm q) (HoloGerm n ⧸ q₂) (algebraMap ℂ (HoloGerm q) (c j)) * z₂_S j) := by
    intro c
    rw [← hξ₁_alg c, ← hξ₂_alg c]
    exact heq_min c
  let P_coord₁ : Fin (n - q) → Polynomial (HoloGerm q) := fun j =>
    minpoly (HoloGerm q) (z₁_S j)
  have hP_coord_eq : ∀ j : Fin (n - q), P_coord₁ j = minpoly (HoloGerm q) (z₂_S j) := by
    intro j
    let ej : Fin (n - q) → ℂ := Pi.single j 1
    have hej : (∑ i : Fin (n - q), ej i • coordGerm n ⟨q + i.val, by omega⟩) =
        coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩ := by
      dsimp only [ej]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, @one_smul ℂ (HoloGerm n)]
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij, @zero_smul ℂ (HoloGerm n)]
      · intro hj_not
        exact absurd (Finset.mem_univ j) hj_not
    have hminj := heq_min ej
    dsimp only [P_coord₁, z₁_S, z₂_S]
    rwa [hej] at hminj
  have hP_coord₁_dist : ∀ j : Fin (n - q), IsDistinguishedPoly (P_coord₁ j) := fun j =>
    (distinguished_minpoly_of_mem_maxIdeal hq₁ hinj_q₁ hfin_q₁
      (coordGerm_mem_maxIdeal n ⟨q + j.val, by have := j.isLt; omega⟩)).1
  have hP_coord₁_mem₂ : ∀ j : Fin (n - q), polyToHoloGermAt hq_lt.le j (P_coord₁ j) ∈ q₂ := by
    intro j
    rw [hP_coord_eq j, ← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt]
    change (Ideal.Quotient.mk q₂)
        (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (minpoly (HoloGerm q) (z₂_S j))) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) (z₂_S j)
  intro f hf_q₁
  obtain ⟨gtilde, hgtilde⟩ :=
    multivariable_weierstrass_reduction hq_lt.le P_coord₁ hP_coord₁_dist f
  have hspan_le_q₁ : Ideal.span (Set.range fun j : Fin (n - q) =>
      polyToHoloGermAt hq_lt.le j (P_coord₁ j)) ≤ q₁ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, polyToHoloGermAt]
    change (Ideal.Quotient.mk q₁)
        (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) (P_coord₁ j)) = 0
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval (HoloGerm q) (z₁_S j)
  have hspan_le_q₂ : Ideal.span (Set.range fun j : Fin (n - q) =>
      polyToHoloGermAt hq_lt.le j (P_coord₁ j)) ≤ q₂ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hP_coord₁_mem₂ j
  have hev_in_q₁ : evalMvPolyHoloGerm hq_lt.le gtilde ∈ q₁ := by
    have hdiff_q₁ : f - evalMvPolyHoloGerm hq_lt.le gtilde ∈ q₁ := hspan_le_q₁ hgtilde
    have hsub : f - (f - evalMvPolyHoloGerm hq_lt.le gtilde) ∈ q₁ :=
      q₁.sub_mem hf_q₁ hdiff_q₁
    rwa [sub_sub_cancel] at hsub
  have hzero₁ : MvPolynomial.eval₂Hom (algebraMap (HoloGerm q) (HoloGerm n ⧸ q₁)) z₁_S gtilde = 0 := by
    have hev_eq : MvPolynomial.eval₂Hom (algebraMap (HoloGerm q) (HoloGerm n ⧸ q₁)) z₁_S gtilde =
        Ideal.Quotient.mk q₁ (evalMvPolyHoloGerm hq_lt.le gtilde) := by
      change _ = Ideal.Quotient.mk q₁ (MvPolynomial.eval₂Hom (embedHoloGermUp hq_lt.le).toRingHom
        (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) gtilde)
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      rfl
    rw [hev_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hev_in_q₁
  have hzero₂ : MvPolynomial.eval₂Hom (algebraMap (HoloGerm q) (HoloGerm n ⧸ q₂)) z₂_S gtilde = 0 :=
    @transfer_mvPoly_zero_of_alg (HoloGerm q) (HoloGerm n ⧸ q₁) (HoloGerm n ⧸ q₂)
      _ _ _ _ hinjC _ (Ideal.Quotient.isDomain q₁)
      ((Ideal.Quotient.mk q₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      hfin_q₁ hinj_q₁ hFaith₁
      _ (Ideal.Quotient.isDomain q₂)
      ((Ideal.Quotient.mk q₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      hfin_q₂ hinj_q₂ hFaith₂
      (n - q) z₁_S z₂_S c₀
      (Ideal.Quotient.mk q₁ (∑ j : Fin (n - q), c₀ j • coordGerm n ⟨q + j.val, by omega⟩))
      (Ideal.Quotient.mk q₂ (∑ j : Fin (n - q), c₀ j • coordGerm n ⟨q + j.val, by omega⟩))
      (hξ₁_alg c₀) (hξ₂_alg c₀) hc₀_q₁ hc₀_q₂ heq_min' gtilde hzero₁
  have hev_in_q₂ : evalMvPolyHoloGerm hq_lt.le gtilde ∈ q₂ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hev_eq : Ideal.Quotient.mk q₂ (evalMvPolyHoloGerm hq_lt.le gtilde) =
        MvPolynomial.eval₂Hom (algebraMap (HoloGerm q) (HoloGerm n ⧸ q₂)) z₂_S gtilde := by
      change Ideal.Quotient.mk q₂ (MvPolynomial.eval₂Hom (embedHoloGermUp hq_lt.le).toRingHom
        (fun j : Fin (n - q) => coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) gtilde) = _
      rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      rfl
    rw [hev_eq]
    exact hzero₂
  have hdiff_q₂ : f - evalMvPolyHoloGerm hq_lt.le gtilde ∈ q₂ := hspan_le_q₂ hgtilde
  have hadd := q₂.add_mem hdiff_q₂ hev_in_q₂
  rwa [sub_add_cancel] at hadd

/-- Distinct prime ideals `p₁ ≠ p₂` admitting injective finite maps from `O_q` are separated by
the minimal polynomials over `O_q` of some `ℂ`-linear combination `ξ = ∑ c_j z_{q+j}`, yielding a
nonzero resultant `res ∈ O_q \ {0}` with Bézout identity `U * P₁ + V * P₂ = C res`. -/
theorem exists_cross_resultant_of_ne_primes {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {p₁ p₂ : Ideal (HoloGerm n)} (hp₁ : p₁.IsPrime) (hp₂ : p₂.IsPrime) (hne : p₁ ≠ p₂)
    (hinj₁ : Function.Injective ((Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hinj₂ : Function.Injective ((Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom))
    (hfin₁ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₁) :=
      ((Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p₁))
    (hfin₂ : let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₂) :=
      ((Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom).toAlgebra
      Module.Finite (HoloGerm q) (HoloGerm n ⧸ p₂)) :
    ∃ (c : Fin (n - q) → ℂ) (P₁ P₂ U V : Polynomial (HoloGerm q)) (res : HoloGerm q),
      IsDistinguishedPoly P₁ ∧ IsDistinguishedPoly P₂ ∧
      1 ≤ P₁.natDegree ∧ 1 ≤ P₂.natDegree ∧
      evalPolyHoloGerm hq_lt.le
          (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩) P₁ ∈ p₁ ∧
      evalPolyHoloGerm hq_lt.le
          (∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩) P₂ ∈ p₂ ∧
      res ≠ 0 ∧ U * P₁ + V * P₂ = Polynomial.C res := by
  classical
  have _ := hq_pos
  let φ₁ : HoloGerm q →+* HoloGerm n ⧸ p₁ :=
    (Ideal.Quotient.mk p₁).comp (embedHoloGermUp hq_lt.le).toRingHom
  let φ₂ : HoloGerm q →+* HoloGerm n ⧸ p₂ :=
    (Ideal.Quotient.mk p₂).comp (embedHoloGermUp hq_lt.le).toRingHom
  let ξ_of : (Fin (n - q) → ℂ) → HoloGerm n := fun c =>
    ∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩
  let P₁_of : (Fin (n - q) → ℂ) → Polynomial (HoloGerm q) := fun c =>
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₁) := φ₁.toAlgebra
    minpoly (HoloGerm q) (Ideal.Quotient.mk p₁ (ξ_of c))
  let P₂_of : (Fin (n - q) → ℂ) → Polynomial (HoloGerm q) := fun c =>
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₂) := φ₂.toAlgebra
    minpoly (HoloGerm q) (Ideal.Quotient.mk p₂ (ξ_of c))
  have hex_c : ∃ c : Fin (n - q) → ℂ, P₁_of c ≠ P₂_of c := by
    by_contra hall
    push Not at hall
    obtain ⟨c₀, hc₀₁, hc₀₂⟩ :=
      exists_simultaneous_primitive_coeffs hq_lt hp₁ hp₂ hinj₁ hinj₂ hfin₁ hfin₂
    have h12 : p₁ ≤ p₂ :=
      ideal_le_of_all_minpoly_eq hq_lt hp₁ hp₂ hinj₁ hinj₂ hfin₁ hfin₂ c₀ hc₀₁ hc₀₂ hall
    have h21 : p₂ ≤ p₁ :=
      ideal_le_of_all_minpoly_eq hq_lt hp₂ hp₁ hinj₂ hinj₁ hfin₂ hfin₁ c₀ hc₀₂ hc₀₁
        (fun c => (hall c).symm)
    exact hne (le_antisymm h12 h21)
  obtain ⟨c, hc_ne⟩ := hex_c
  let ξ : HoloGerm n := ξ_of c
  let P₁ : Polynomial (HoloGerm q) := P₁_of c
  let P₂ : Polynomial (HoloGerm q) := P₂_of c
  have hξ_max : ξ ∈ maxIdeal n :=
    (maxIdeal n).sum_mem fun j _ => (maxIdeal n).smul_mem _ (coordGerm_mem_maxIdeal n _)
  have hP₁_spec := distinguished_minpoly_of_mem_maxIdeal hp₁ hinj₁ hfin₁ hξ_max
  have hP₂_spec := distinguished_minpoly_of_mem_maxIdeal hp₂ hinj₂ hfin₂ hξ_max
  have hP₁_dist : IsDistinguishedPoly P₁ := hP₁_spec.1
  have hP₂_dist : IsDistinguishedPoly P₂ := hP₂_spec.1
  have hP₁_deg : 1 ≤ P₁.natDegree := hP₁_spec.2.1
  have hP₂_deg : 1 ≤ P₂.natDegree := hP₂_spec.2.1
  have hP₁_irr : Irreducible (P₁.map (algebraMap (HoloGerm q) (FractionRing (HoloGerm q)))) :=
    hP₁_spec.2.2
  have hP₂_irr : Irreducible (P₂.map (algebraMap (HoloGerm q) (FractionRing (HoloGerm q)))) :=
    hP₂_spec.2.2
  have hP₁_mem : evalPolyHoloGerm hq_lt.le ξ P₁ ∈ p₁ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, evalPolyHoloGerm]
    change (Ideal.Quotient.mk p₁) (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom ξ P₁) = 0
    rw [Polynomial.hom_eval₂]
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₁) := φ₁.toAlgebra
    exact minpoly.aeval (HoloGerm q) (Ideal.Quotient.mk p₁ ξ)
  have hP₂_mem : evalPolyHoloGerm hq_lt.le ξ P₂ ∈ p₂ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, evalPolyHoloGerm]
    change (Ideal.Quotient.mk p₂) (Polynomial.eval₂ (embedHoloGermUp hq_lt.le).toRingHom ξ P₂) = 0
    rw [Polynomial.hom_eval₂]
    let _ : Algebra (HoloGerm q) (HoloGerm n ⧸ p₂) := φ₂.toAlgebra
    exact minpoly.aeval (HoloGerm q) (Ideal.Quotient.mk p₂ ξ)
  obtain ⟨U, V, hres_ne, hbez⟩ := cross_resultant_ne_zero_of_ne_minpoly_alg (HoloGerm q)
    hP₁_dist.monic hP₂_dist.monic hP₁_deg hP₂_deg hc_ne hP₁_irr hP₂_irr
  exact ⟨c, P₁, P₂, U, V, P₁.resultant P₂, hP₁_dist, hP₂_dist, hP₁_deg, hP₂_deg,
    hP₁_mem, hP₂_mem, hres_ne, hbez⟩

/-- For distinct irreducible `q`-dimensional branches `C₁ ≠ C₂` isolated over `{z' = 0}`, there
exists a nonzero holomorphic germ `res ∈ O_q \ {0}` vanishing on `projFirst q (repC₁ ∩ repC₂ ∩ W₀)`
for an open neighbourhood `W₀ ∋ 0`. -/
theorem exists_branch_disjoint_multiplier_of_ne {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {C₁ C₂ : SetGerm0 n}
    (hC₁ : C₁.IsIrreducibleAnalyticGerm) (hC₂ : C₂.IsIrreducibleAnalyticGerm)
    (hC₁dim : C₁.dimWithBot = (q : WithBot ℕ)) (hC₂dim : C₂.dimWithBot = (q : WithBot ℕ))
    (hIso₁ : C₁ ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)})
    (hIso₂ : C₂ ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)})
    (hne : C₁ ≠ C₂) {repC₁ repC₂ : Set (Cn n)}
    (hrep₁ : SetGerm.ofSet repC₁ = C₁) (hrep₂ : SetGerm.ofSet repC₂ = C₂) :
    ∃ (W₀ : Set (Cn n)) (res : HoloGerm q),
      IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
      res ≠ 0 ∧
      (projFirst q '' W₀ ⊆ res.repDom) ∧
      ∀ z ∈ repC₁ ∩ repC₂ ∩ W₀, res.repFn (projFirst q z) = 0 := by
  let p₁ : Ideal (HoloGerm n) := vanishingIdeal C₁
  let p₂ : Ideal (HoloGerm n) := vanishingIdeal C₂
  have hp₁ : p₁.IsPrime := isPrime_vanishingIdeal hC₁
  have hp₂ : p₂.IsPrime := isPrime_vanishingIdeal hC₂
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    apply hne
    rw [← idealZeroGerm_vanishingIdeal hC₁.1, ← idealZeroGerm_vanishingIdeal hC₂.1]
    exact congrArg LengthFormula.idealZeroGerm h
  obtain ⟨hinj₁, hfin₁⟩ := injective_embedHoloGermUp_of_isIrred_inter_lq hq_lt.le hC₁ hC₁dim hIso₁
  obtain ⟨hinj₂, hfin₂⟩ := injective_embedHoloGermUp_of_isIrred_inter_lq hq_lt.le hC₂ hC₂dim hIso₂
  obtain ⟨c, P₁, P₂, U, V, res, _, _, _, _, hP₁_mem, hP₂_mem, hres_ne, hbez⟩ :=
    exists_cross_resultant_of_ne_primes hq_pos hq_lt hp₁ hp₂ hp_ne hinj₁ hinj₂ hfin₁ hfin₂
  let ξ : HoloGerm n := ∑ j : Fin (n - q), c j • coordGerm n ⟨q + j.val, by omega⟩
  have hev_P₁ : ∀ᶠ z in 𝓝 (0 : Cn n),
      z ∈ repC₁ → (polyEvalAt P₁ (projFirst q z)).eval (ξ.repFn z) = 0 := by
    have hmem : evalPolyHoloGerm hq_lt.le ξ P₁ ∈ vanishingIdeal (SetGerm.ofSet repC₁) := by
      rw [hrep₁]
      exact hP₁_mem
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_evalPolyHoloGerm hq_lt.le ξ P₁
    filter_upwards [hmem, hev] with z hzmem hzev hz1
    rw [← hzev]
    exact hzmem hz1
  have hev_P₂ : ∀ᶠ z in 𝓝 (0 : Cn n),
      z ∈ repC₂ → (polyEvalAt P₂ (projFirst q z)).eval (ξ.repFn z) = 0 := by
    have hmem : evalPolyHoloGerm hq_lt.le ξ P₂ ∈ vanishingIdeal (SetGerm.ofSet repC₂) := by
      rw [hrep₂]
      exact hP₂_mem
    rw [mem_vanishingIdeal_iff, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hmem
    have hev := repFn_eventually_evalPolyHoloGerm hq_lt.le ξ P₂
    filter_upwards [hmem, hev] with z hzmem hzev hz2
    rw [← hzev]
    exact hzmem hz2
  have hev_q : ∀ᶠ z' in 𝓝 (0 : Cn q),
      z' ∈ res.repDom ∧
      polyEvalAt U z' * polyEvalAt P₁ z' + polyEvalAt V z' * polyEvalAt P₂ z' =
        Polynomial.C (res.repFn z') := by
    have hadd := polyEvalAt_add_eventually (U * P₁) (V * P₂)
    have hm1 := polyEvalAt_mul_eventually U P₁
    have hm2 := polyEvalAt_mul_eventually V P₂
    have hC := polyEvalAt_C_eventually res
    filter_upwards [res.isOpen_repDom.mem_nhds res.zero_mem_repDom, hadd, hm1, hm2, hC] with
      z' hdom ha h1 h2 hc
    refine ⟨hdom, ?_⟩
    rw [← hc, ← hbez, ha, h1, h2]
  have hev_pf : ∀ᶠ z in 𝓝 (0 : Cn n),
      projFirst q z ∈ res.repDom ∧
      polyEvalAt U (projFirst q z) * polyEvalAt P₁ (projFirst q z) +
        polyEvalAt V (projFirst q z) * polyEvalAt P₂ (projFirst q z) =
          Polynomial.C (res.repFn (projFirst q z)) :=
    ((projFirst (n := n) q).continuous.continuousAt (x := (0 : Cn n)) |>.tendsto.eventually
      (by rw [map_zero]; exact hev_q))
  have hev_all : ∀ᶠ z in 𝓝 (0 : Cn n),
      (z ∈ repC₁ → (polyEvalAt P₁ (projFirst q z)).eval (ξ.repFn z) = 0) ∧
      (z ∈ repC₂ → (polyEvalAt P₂ (projFirst q z)).eval (ξ.repFn z) = 0) ∧
      projFirst q z ∈ res.repDom ∧
      polyEvalAt U (projFirst q z) * polyEvalAt P₁ (projFirst q z) +
        polyEvalAt V (projFirst q z) * polyEvalAt P₂ (projFirst q z) =
          Polynomial.C (res.repFn (projFirst q z)) := by
    filter_upwards [hev_P₁, hev_P₂, hev_pf] with z h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2⟩
  obtain ⟨W₀, hW₀_sub, hW₀o, h0W₀⟩ := mem_nhds_iff.mp hev_all
  refine ⟨W₀, res, hW₀o, h0W₀, hres_ne, ?_, ?_⟩
  · rintro _ ⟨z, hzW₀, rfl⟩
    exact (hW₀_sub hzW₀).2.2.1
  · rintro z ⟨⟨hz1, hz2⟩, hzW₀⟩
    have hz := hW₀_sub hzW₀
    have hev1 : (polyEvalAt P₁ (projFirst q z)).eval (ξ.repFn z) = 0 := hz.1 hz1
    have hev2 : (polyEvalAt P₂ (projFirst q z)).eval (ξ.repFn z) = 0 := hz.2.1 hz2
    have hpoly := congrArg (fun Q => Polynomial.eval (ξ.repFn z) Q) hz.2.2.2
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hev1, hev2, mul_zero, mul_zero, add_zero] at hpoly
    exact hpoly.symm

/-! ### 2. Common-polydisc branch restriction, boundary-isolation properness, and nonvanishing -/

/-- Given a prescribed smaller fibre polydisc `r''₁ ≤ r''`, there exists `δ > 0` such that any
base polydisc `r'₁ ≤ r'` with `r'₁ i ≤ δ / (q + 1)` preserves analyticity, germ, nonvanishing of
`d`, strong boundary isolation `‖projRest q z j‖ < r''₁ j / 2`, zero-fibre isolation, and local
graph decomposition. -/
theorem restrict_cover_to_common_polydisc {n q μ : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    (hr' : ∀ i : Fin q, 0 < r' i) (hr'' : ∀ j : Fin (n - q), 0 < r'' j)
    {repC : Set (Cn n)}
    (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repC)
    (h0repC : (0 : Cn n) ∈ repC)
    {d : Cn q → ℂ} (hd_holo : DifferentiableOn ℂ d (polydisc r'))
    (hd_ne : ∃ w' ∈ polydisc r', d w' ≠ 0)
    (hProper : IsProperMap
      (fun x : {z ∈ repC | projFirst q z ∈ polydisc r'} => (⟨projFirst q x.1, x.2.2⟩ : polydisc r')))
    (hFiber0 : repC ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)})
    (hGraphs :
      ∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repC ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z})
    {r''₁ : Fin (n - q) → ℝ}
    (hr''₁_pos : ∀ j : Fin (n - q), 0 < r''₁ j)
    (hr''₁_le : ∀ j : Fin (n - q), r''₁ j ≤ r'' j) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {r'₁ : Fin q → ℝ},
        (∀ i : Fin q, 0 < r'₁ i) →
        (∀ i : Fin q, r'₁ i ≤ r' i) →
        (∀ i : Fin q, r'₁ i ≤ δ / (q + 1 : ℝ)) →
        let repC₁ : Set (Cn n) := repC ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
        IsAnalyticSet (cylinderSet (polydisc r'₁) (polydisc r''₁)) repC₁ ∧
        (SetGerm.ofSet repC₁ : SetGerm0 n) = SetGerm.ofSet repC ∧
        (∃ w' ∈ polydisc r'₁, d w' ≠ 0) ∧
        (∀ z ∈ repC₁, ∀ j : Fin (n - q), ‖projRest q z j‖ < r''₁ j / 2) ∧
        repC₁ ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
        (∀ w' ∈ polydisc r'₁, d w' ≠ 0 →
          ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} ∧
            ∃ g : Fin μ → Cn q → Cn (n - q),
              (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
              (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r''₁) ∧
              (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
              repC₁ ∩ cylinderSet N (polydisc r''₁) =
                ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := by
  have _ := hr''
  have hProper' : IsProperMap (fun x : repC => (⟨projFirst q x.1, (hAna.2.1 x.2).1⟩ : polydisc r')) :=
    (isProperMap_rep_iff hAna.2.1).mp hProper
  let π : repC → polydisc r' := fun x => ⟨projFirst q x.1, (hAna.2.1 x.2).1⟩
  let F : Set repC := {x : repC | ∃ j : Fin (n - q), r''₁ j / 2 ≤ ‖projRest q x.1 j‖}
  have hF_closed : IsClosed F := by
    have hEq : F = ⋃ j : Fin (n - q), {x : repC | r''₁ j / 2 ≤ ‖projRest q x.1 j‖} := by
      ext x; simp [F]
    rw [hEq]
    refine isClosed_iUnion_of_finite fun j => ?_
    have hcont : Continuous (fun x : repC => ‖projRest q x.1 j‖) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
        ((projRest q).continuous.comp continuous_subtype_val)).norm
    exact isClosed_le continuous_const hcont
  have hπF_closed : IsClosed (π '' F) := hProper'.isClosedMap F hF_closed
  let zeroU' : polydisc r' := ⟨0, zero_mem_polydisc hr'⟩
  have hzero_not_mem : zeroU' ∉ π '' F := by
    rintro ⟨⟨x, hx_rep⟩, hxF, hx_eq⟩
    have hx_pf : projFirst q x = 0 := congrArg Subtype.val hx_eq
    have hx_mem : x ∈ repC ∩ {z : Cn n | projFirst q z = 0} := ⟨hx_rep, hx_pf⟩
    rw [hFiber0] at hx_mem
    have hx0 : x = 0 := hx_mem
    obtain ⟨j, hj⟩ := hxF
    have hj0 : r''₁ j / 2 ≤ ‖projRest q x j‖ := hj
    rw [hx0, map_zero] at hj0
    simp only [PiLp.zero_apply, norm_zero] at hj0
    linarith [hr''₁_pos j]
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp hπF_closed.isOpen_compl zeroU' hzero_not_mem
  refine ⟨δ, hδ_pos, ?_⟩
  intro r'₁ hr'₁_pos hr'₁_le hr'₁_le_δ
  let repC₁ : Set (Cn n) := repC ∩ cylinderSet (polydisc r'₁) (polydisc r''₁)
  have hU'₁_sub_U' : polydisc r'₁ ⊆ polydisc r' := polydisc_mono hr'₁_le
  have hU''₁_sub_U'' : polydisc r''₁ ⊆ polydisc r'' := polydisc_mono hr''₁_le
  have hCyl₁_open : IsOpen (cylinderSet (polydisc r'₁) (polydisc r''₁)) :=
    isOpen_cylinderSet (isOpen_polydisc r'₁) (isOpen_polydisc r''₁)
  have hCyl₁_sub_Cyl : cylinderSet (polydisc r'₁) (polydisc r''₁) ⊆
      cylinderSet (polydisc r') (polydisc r'') := fun z hz =>
    ⟨hU'₁_sub_U' hz.1, hU''₁_sub_U'' hz.2⟩
  have hU'₁_avoid : ∀ u (hu : u ∈ polydisc r'₁), (⟨u, hU'₁_sub_U' hu⟩ : polydisc r') ∉ π '' F := by
    intro u hu
    have hu_ball : u ∈ Metric.ball (0 : Cn q) δ :=
      polydisc_subset_ball_uniform hδ_pos (fun i => lt_of_lt_of_le (hu i) (hr'₁_le_δ i))
    have hu_sub_ball : (⟨u, hU'₁_sub_U' hu⟩ : polydisc r') ∈ Metric.ball zeroU' δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, zeroU'] using hu_ball
    exact hball_sub hu_sub_ball
  have hRep_bnd : ∀ z ∈ repC, projFirst q z ∈ polydisc r'₁ →
      ∀ j : Fin (n - q), ‖projRest q z j‖ < r''₁ j / 2 := by
    intro z hz_rep hz_pf j
    by_contra hnot
    have hle : r''₁ j / 2 ≤ ‖projRest q z j‖ := not_lt.mp hnot
    exact hU'₁_avoid (projFirst q z) hz_pf ⟨⟨z, hz_rep⟩, ⟨j, hle⟩, rfl⟩
  have hRep_pull : ∀ z ∈ repC, projFirst q z ∈ polydisc r'₁ → projRest q z ∈ polydisc r''₁ := by
    intro z hz_rep hz_pf j
    exact lt_trans (hRep_bnd z hz_rep hz_pf j) (half_lt_self (hr''₁_pos j))
  have hAna₁ : IsAnalyticSet (cylinderSet (polydisc r'₁) (polydisc r''₁)) repC₁ :=
    hAna.mono_open hCyl₁_open hCyl₁_sub_Cyl
  have hGerm₁ : (SetGerm.ofSet repC₁ : SetGerm0 n) = SetGerm.ofSet repC := by
    rw [SetGerm.ofSet_eq_iff_nhd]
    refine ⟨cylinderSet (polydisc r'₁) (polydisc r''₁), hCyl₁_open,
      ⟨by simpa [map_zero] using zero_mem_polydisc hr'₁_pos,
       by simpa [map_zero] using zero_mem_polydisc hr''₁_pos⟩, ?_⟩
    simp [repC₁, Set.inter_assoc]
  have hd_ne₁ : ∃ w' ∈ polydisc r'₁, d w' ≠ 0 := by
    have hDense := (polydisc_nonvanishing_open_dense_connected hr' hd_holo hd_ne).2.1
    have h0U'₁ : (0 : Cn q) ∈ polydisc r'₁ := zero_mem_polydisc hr'₁_pos
    obtain ⟨w', hw'U'₁, _, hdw'⟩ :=
      mem_closure_iff.mp (hDense (hU'₁_sub_U' h0U'₁)) (polydisc r'₁) (isOpen_polydisc r'₁) h0U'₁
    exact ⟨w', hw'U'₁, hdw'⟩
  have hBnd₁ : ∀ z ∈ repC₁, ∀ j : Fin (n - q), ‖projRest q z j‖ < r''₁ j / 2 :=
    fun z hz => hRep_bnd z hz.1 hz.2.1
  have hFiber0₁ : repC₁ ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} := by
    apply Set.Subset.antisymm
    · intro z ⟨hz₁, hpf⟩
      have hz : z ∈ repC ∩ {z : Cn n | projFirst q z = 0} := ⟨hz₁.1, hpf⟩
      rwa [hFiber0] at hz
    · rw [Set.singleton_subset_iff]
      exact ⟨⟨h0repC, by simpa [map_zero] using zero_mem_polydisc hr'₁_pos,
        by simpa [map_zero] using zero_mem_polydisc hr''₁_pos⟩, map_zero _⟩
  have hGraphs₁ :
      ∀ w' ∈ polydisc r'₁, d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r''₁) ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repC₁ ∩ cylinderSet N (polydisc r''₁) =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := by
    intro w' hw'U'₁ hdw'
    obtain ⟨N, hNo, hw'N, hNU', g, hg_diff, _, hg_inj, hrep_eq⟩ :=
      hGraphs w' (hU'₁_sub_U' hw'U'₁) hdw'
    let N₁ : Set (Cn q) := N ∩ polydisc r'₁
    have hN₁o : IsOpen N₁ := hNo.inter (isOpen_polydisc r'₁)
    have hw'N₁ : w' ∈ N₁ := ⟨hw'N, hw'U'₁⟩
    have hN₁_sub : N₁ ⊆ polydisc r'₁ \ {u : Cn q | d u = 0} := fun u ⟨huN, huU'₁⟩ =>
      ⟨huU'₁, (hNU' huN).2⟩
    have hg_diff₁ : ∀ l : Fin μ, DifferentiableOn ℂ (g l) N₁ := fun l =>
      (hg_diff l).mono Set.inter_subset_left
    have hg_mem₁ : ∀ l : Fin μ, ∀ u ∈ N₁, g l u ∈ polydisc r''₁ := by
      intro l u ⟨huN, huU'₁⟩
      let z := combineCoords u (g l u)
      have hz_in : z ∈ repC ∩ cylinderSet N (polydisc r'') := by
        rw [hrep_eq]
        exact Set.mem_iUnion.mpr ⟨l, u, huN, rfl⟩
      have hpf : projFirst q z = u := projFirst_combineCoords hqn u (g l u)
      have hpr : projRest q z = g l u := projRest_combineCoords u (g l u)
      rw [← hpr]
      exact hRep_pull z hz_in.1 (hpf ▸ huU'₁)
    have hg_inj₁ : ∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N₁, g l₁ u ≠ g l₂ u :=
      fun l₁ l₂ hl u hu => hg_inj l₁ l₂ hl u hu.1
    have hrep_eq₁ : repC₁ ∩ cylinderSet N₁ (polydisc r''₁) =
        ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N₁, combineCoords u (g l u) = z} := by
      ext z
      constructor
      · rintro ⟨⟨hz_rep, _⟩, hzN₁, _⟩
        have hz_in : z ∈ repC ∩ cylinderSet N (polydisc r'') :=
          ⟨hz_rep, hzN₁.1, (hAna.2.1 hz_rep).2⟩
        rw [hrep_eq] at hz_in
        obtain ⟨_, ⟨l, rfl⟩, u, _, rfl⟩ := hz_in
        have hpf : projFirst q (combineCoords u (g l u)) = u :=
          projFirst_combineCoords hqn u (g l u)
        rw [hpf] at hzN₁
        exact Set.mem_iUnion.mpr ⟨l, u, hzN₁, rfl⟩
      · intro hzU
        obtain ⟨l, u, huN₁, rfl⟩ := Set.mem_iUnion.mp hzU
        have hz_in : combineCoords u (g l u) ∈ repC ∩ cylinderSet N (polydisc r'') := by
          rw [hrep_eq]
          exact Set.mem_iUnion.mpr ⟨l, u, huN₁.1, rfl⟩
        have hpf : projFirst q (combineCoords u (g l u)) = u :=
          projFirst_combineCoords hqn u (g l u)
        have hpr : projRest q (combineCoords u (g l u)) = g l u :=
          projRest_combineCoords u (g l u)
        refine ⟨⟨hz_in.1, by rw [hpf]; exact huN₁.2, by rw [hpr]; exact hg_mem₁ l u huN₁⟩,
          by rw [hpf]; exact huN₁, by rw [hpr]; exact hg_mem₁ l u huN₁⟩
    exact ⟨N₁, hN₁o, hw'N₁, hN₁_sub, g, hg_diff₁, hg_mem₁, hg_inj₁, hrep_eq₁⟩
  exact ⟨hAna₁, hGerm₁, hd_ne₁, hBnd₁, hFiber0₁, hGraphs₁⟩

/-- An analytic subset `repV` of `cylinderSet (polydisc r') (polydisc r'')` isolated away from
the fibre boundary (`‖projRest q z j‖ < r'' j / 2`) projects properly onto `polydisc r'`. -/
theorem isProperMap_of_polydisc_boundary_isolation {n q : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    (hr' : ∀ i : Fin q, 0 < r' i) (hr'' : ∀ j : Fin (n - q), 0 < r'' j)
    {repV : Set (Cn n)}
    (hAna : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV)
    (hIsoBdy : ∀ z ∈ repV, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2) :
    IsProperMap
      (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
        (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) := by
  have _ := hr'
  rw [isProperMap_rep_iff hAna.2.1]
  let π : repV → polydisc r' := fun x => ⟨projFirst q x.1, (hAna.2.1 x.2).1⟩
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
    lt_of_le_of_lt (hv j) (half_lt_self (hr'' j))
  let Q : Set (Cn n) :=
    (fun p : Cn q × Cn (n - q) => combineCoords p.1 p.2) '' (K₀ ×ˢ S_box)
  have hQ_compact : IsCompact Q := (hK₀.prod hS_compact).image continuous_combineCoords
  have hQ_sub_cyl : Q ⊆ cylinderSet (polydisc r') (polydisc r'') := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨by simpa [projFirst_combineCoords hqn] using hK₀_sub hu,
      by simpa [projRest_combineCoords] using hS_sub_poly hv⟩
  have hrepQ_eq : repV ∩ Q = closure repV ∩ Q := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_left Q subset_closure
    · intro z ⟨hzcl, hzQ⟩
      have hzcyl : z ∈ cylinderSet (polydisc r') (polydisc r'') := hQ_sub_cyl hzQ
      have hzrep : z ∈ repV := by
        rw [← isAnalyticSet_closure_inter hAna]
        exact ⟨hzcl, hzcyl⟩
      exact ⟨hzrep, hzQ⟩
  have hrepQ_compact : IsCompact (repV ∩ Q) := by
    rw [hrepQ_eq]
    exact hQ_compact.of_isClosed_subset (isClosed_closure.inter hQ_compact.isClosed)
      Set.inter_subset_right
  have himg_eq : Subtype.val '' (π ⁻¹' K) = repV ∩ Q := by
    ext z
    constructor
    · rintro ⟨⟨z, hz⟩, hzK, rfl⟩
      refine ⟨hz, ⟨projFirst q z, projRest q z⟩, ⟨⟨⟨projFirst q z, _⟩, hzK, rfl⟩, ?_⟩,
        combineCoords_proj z⟩
      intro j
      exact (hIsoBdy z hz j).le
    · rintro ⟨hz, ⟨u, v⟩, ⟨huK₀, hvS⟩, rfl⟩
      have hu_pf : projFirst q (combineCoords u v) = u := projFirst_combineCoords hqn u v
      refine ⟨⟨combineCoords u v, hz⟩, ?_, rfl⟩
      rcases huK₀ with ⟨⟨u', hu'⟩, hu'K, hu'_eq⟩
      have hsub : (⟨projFirst q (combineCoords u v), (hAna.2.1 hz).1⟩ : polydisc r') =
          ⟨u', hu'⟩ := by
        ext1
        exact hu_pf.trans hu'_eq.symm
      change (⟨projFirst q (combineCoords u v), (hAna.2.1 hz).1⟩ : polydisc r') ∈ K
      rwa [hsub]
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg_eq]
  exact hrepQ_compact

/-- A finite product of holomorphic functions on `polydisc r'` that are each not identically zero
is holomorphic and not identically zero on `polydisc r'`. -/
theorem holo_finset_prod_ne_zero_on_polydisc {q : ℕ} {r' : Fin q → ℝ} (hr' : ∀ i, 0 < r' i)
    {ι : Type*} (S : Finset ι) (f : ι → Cn q → ℂ)
    (hf : ∀ a ∈ S, DifferentiableOn ℂ (f a) (polydisc r') ∧ ∃ w' ∈ polydisc r', f a w' ≠ 0) :
    DifferentiableOn ℂ (fun w' => ∏ a ∈ S, f a w') (polydisc r') ∧
      ∃ w' ∈ polydisc r', (∏ a ∈ S, f a w') ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, 0, zero_mem_polydisc hr', by simp⟩
    exact differentiableOn_const (1 : ℂ)
  | @insert a s has ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have ih_s := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨(hf_a.1.mul ih_s.1).congr (fun w' _ => Finset.prod_insert has), ?_⟩
    have ha_info := polydisc_nonvanishing_open_dense_connected hr' hf_a.1 hf_a.2
    have hs_info := polydisc_nonvanishing_open_dense_connected hr' ih_s.1 ih_s.2
    obtain ⟨w₁, hw₁_poly, hw₁_a⟩ := hf_a.2
    obtain ⟨w', ⟨hw'_poly, hw'_a⟩, hw'_s_mem⟩ :=
      mem_closure_iff.mp (hs_info.2.1 hw₁_poly)
        {w' ∈ polydisc r' | f a w' ≠ 0} ha_info.1 ⟨hw₁_poly, hw₁_a⟩
    exact ⟨w', hw'_poly, by rw [Finset.prod_insert has]; exact mul_ne_zero hw'_a hw'_s_mem.2⟩

/-! ### 3. Main multi-branch assembly -/

/-- Multi-branch local parametrization (`pf-p10-cover-multiBranch` target) for a pure
`q`-dimensional analytic germ `V` (`1 ≤ q < n`) with `V ⊓ L_q = {0}`, combining all irreducible
components into pointwise-disjoint holomorphic sheet graphs over `{d ≠ 0}`. -/
theorem multi_branch_cover_disjoint {n q : ℕ} (hq_pos : 1 ≤ q) (hq_lt : q < n)
    {V : SetGerm0 n} (hV : V.IsPureVarietyGerm q)
    (hIso : V ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)}) :
    ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repV : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ j : Fin (n - q), 0 < r'' j) ∧
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV ∧
      SetGerm.ofSet repV = V ∧
      1 ≤ μ ∧
      DifferentiableOn ℂ d (polydisc r') ∧
      (∃ w' ∈ polydisc r', d w' ≠ 0) ∧
      (∀ z ∈ repV, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2) ∧
      IsProperMap
        (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
          (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) ∧
      repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
      (∀ w' ∈ polydisc r', d w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
          ∃ g : Fin μ → Cn q → Cn (n - q),
            (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repV ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := by
  classical
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have hhas : V.HasDimNear q := hasDimNear_of_dimWithBot_eq hV.1.2
    rw [hbot] at hhas
    exact SetGerm.not_hasDimNear_bot q hhas
  obtain ⟨hfin, hsup, _, _⟩ := analyticGerms_core_decomp_std V hV.1.1
  let F : Finset (SetGerm0 n) := hfin.toFinset
  have hFne : F.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hsup' : V = F.sup id := hsup
    rw [hEmp, Finset.sup_empty] at hsup'
    exact hV_ne hsup'
  let P : ℕ := F.card
  have hP_pos : 0 < P := Finset.card_pos.mpr hFne
  have hP_ne : (Finset.univ : Finset (Fin P)).Nonempty := ⟨⟨0, hP_pos⟩, Finset.mem_univ _⟩
  let eF : F ≃ Fin P := F.equivFin
  let C : Fin P → SetGerm0 n := fun i => (eF.symm i).1
  have hC_comp : ∀ i : Fin P, C i ∈ V.irredComponents := fun i =>
    hfin.mem_toFinset.mp (eF.symm i).2
  have hC_irr : ∀ i : Fin P, (C i).IsIrreducibleAnalyticGerm := fun i => (hC_comp i).1
  have hC_dim : ∀ i : Fin P, (C i).dimWithBot = (q : WithBot ℕ) := fun i =>
    hV.2 (C i) (hC_comp i)
  have hC_le : ∀ i : Fin P, C i ≤ V := fun i => (hC_comp i).2.1
  have hC_ne : ∀ i₁ i₂ : Fin P, i₁ ≠ i₂ → C i₁ ≠ C i₂ := fun i₁ i₂ hne heq =>
    hne (eF.symm.injective (Subtype.ext heq))
  have hC_iso : ∀ i : Fin P,
      C i ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) = SetGerm.ofSet {(0 : Cn n)} := by
    intro i
    apply le_antisymm
    · exact (inf_le_inf_right _ (hC_le i)).trans_eq hIso
    · refine le_inf (mem_base_ofSet_singleton_le (hC_irr i).1 (hC_irr i).2.1) ?_
      exact SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr (coordKernelLq n q).zero_mem)
  have hV_supC : V = (Finset.univ : Finset (Fin P)).sup C := by
    apply le_antisymm
    · rw [hsup]
      refine Finset.sup_le fun W hW => ?_
      let i : Fin P := eF ⟨W, hW⟩
      have hi : C i = W := congrArg Subtype.val (eF.symm_apply_apply ⟨W, hW⟩)
      rw [← hi]
      exact Finset.le_sup (f := C) (Finset.mem_univ i)
    · exact Finset.sup_le fun i _ => hC_le i
  have hprime_i : ∀ i : Fin P,
      ∃ (r' : Fin q → ℝ) (r'' : Fin (n - q) → ℝ) (repC : Set (Cn n)) (μ : ℕ) (d : Cn q → ℂ),
        (∀ k : Fin q, 0 < r' k) ∧
        (∀ j : Fin (n - q), 0 < r'' j) ∧
        IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repC ∧
        SetGerm.ofSet repC = C i ∧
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
                ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := fun i =>
    prime_pure_cover_fixed_proj hq_pos hq_lt (hC_irr i) (hC_dim i) (hC_iso i)
  choose r'_i r''_i repC_i μ_i d_i hr'_i hr''_i hAna_i hGerm_i hμ_i hd_holo_i hd_ne_i _
    hProper_i hFiber0_i hGraphs_i using hprime_i
  have h0repC_i : ∀ i : Fin P, (0 : Cn n) ∈ repC_i i := fun i => by
    have h0 : (0 : Cn n) ∈ ({(0 : Cn n)} : Set (Cn n)) := Set.mem_singleton 0
    rw [← hFiber0_i i] at h0
    exact h0.1
  let S_pairs : Finset (Fin P × Fin P) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hmult_p : ∀ p : Fin P × Fin P, p ∈ S_pairs →
      ∃ (W₀ : Set (Cn n)) (res : HoloGerm q),
        IsOpen W₀ ∧ (0 : Cn n) ∈ W₀ ∧
        res ≠ 0 ∧
        (projFirst q '' W₀ ⊆ res.repDom) ∧
        ∀ z ∈ repC_i p.1 ∩ repC_i p.2 ∩ W₀, res.repFn (projFirst q z) = 0 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact exists_branch_disjoint_multiplier_of_ne hq_pos hq_lt
      (hC_irr p.1) (hC_irr p.2) (hC_dim p.1) (hC_dim p.2) (hC_iso p.1) (hC_iso p.2)
      (hC_ne p.1 p.2 hp_ne) (hGerm_i p.1) (hGerm_i p.2)
  let W_p : Fin P × Fin P → Set (Cn n) := fun p =>
    if hp : p ∈ S_pairs then Classical.choose (hmult_p p hp) else Set.univ
  let res_p : Fin P × Fin P → HoloGerm q := fun p =>
    if hp : p ∈ S_pairs then Classical.choose (Classical.choose_spec (hmult_p p hp)) else 1
  have hW_p_open : ∀ p ∈ S_pairs, IsOpen (W_p p) := fun p hp => by
    simp only [W_p, hp, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hmult_p p hp))).1
  have hW_p_zero : ∀ p ∈ S_pairs, (0 : Cn n) ∈ W_p p := fun p hp => by
    simp only [W_p, hp, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hmult_p p hp))).2.1
  have hres_p_ne : ∀ p ∈ S_pairs, res_p p ≠ 0 := fun p hp => by
    simp only [res_p, hp, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hmult_p p hp))).2.2.1
  have hres_p_dom : ∀ p ∈ S_pairs, projFirst q '' W_p p ⊆ (res_p p).repDom := fun p hp => by
    simp only [W_p, res_p, hp, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hmult_p p hp))).2.2.2.1
  have hres_p_van : ∀ p ∈ S_pairs,
      ∀ z ∈ repC_i p.1 ∩ repC_i p.2 ∩ W_p p, (res_p p).repFn (projFirst q z) = 0 := fun p hp => by
    simp only [W_p, res_p, hp, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hmult_p p hp))).2.2.2.2
  let W_amb : Set (Cn n) := ⋂ p ∈ S_pairs, W_p p
  have hW_amb_open : IsOpen W_amb := isOpen_biInter_finset hW_p_open
  have h0W_amb : (0 : Cn n) ∈ W_amb := Set.mem_iInter₂.mpr hW_p_zero
  obtain ⟨ρ, hρ_pos, hball_amb⟩ := Metric.isOpen_iff.mp hW_amb_open 0 h0W_amb
  let r_amb : ℝ := ρ / (2 * (n + 1 : ℝ))
  have hr_amb : 0 < r_amb := by positivity
  let r'' : Fin (n - q) → ℝ := fun j =>
    min r_amb ((Finset.univ : Finset (Fin P)).inf' hP_ne fun i => r''_i i j)
  have hr''_pos : ∀ j : Fin (n - q), 0 < r'' j := fun j =>
    lt_min hr_amb ((Finset.lt_inf'_iff hP_ne).mpr fun i _ => hr''_i i j)
  have hr''_le_amb : ∀ j : Fin (n - q), r'' j ≤ r_amb := fun j => min_le_left _ _
  have hr''_le_i : ∀ i : Fin P, ∀ j : Fin (n - q), r'' j ≤ r''_i i j := fun i j =>
    (min_le_right _ _).trans (Finset.inf'_le (fun l => r''_i l j) (Finset.mem_univ i))
  have hrestrict_i : ∀ i : Fin P, ∃ δ : ℝ, 0 < δ ∧
      ∀ {r'₁ : Fin q → ℝ},
        (∀ k : Fin q, 0 < r'₁ k) →
        (∀ k : Fin q, r'₁ k ≤ r'_i i k) →
        (∀ k : Fin q, r'₁ k ≤ δ / (q + 1 : ℝ)) →
        let repC₁ : Set (Cn n) := repC_i i ∩ cylinderSet (polydisc r'₁) (polydisc r'')
        IsAnalyticSet (cylinderSet (polydisc r'₁) (polydisc r'')) repC₁ ∧
        (SetGerm.ofSet repC₁ : SetGerm0 n) = SetGerm.ofSet (repC_i i) ∧
        (∃ w' ∈ polydisc r'₁, d_i i w' ≠ 0) ∧
        (∀ z ∈ repC₁, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2) ∧
        repC₁ ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
        (∀ w' ∈ polydisc r'₁, d_i i w' ≠ 0 →
          ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r'₁ \ {u : Cn q | d_i i u = 0} ∧
            ∃ g : Fin (μ_i i) → Cn q → Cn (n - q),
              (∀ l : Fin (μ_i i), DifferentiableOn ℂ (g l) N) ∧
              (∀ l : Fin (μ_i i), ∀ u ∈ N, g l u ∈ polydisc r'') ∧
              (∀ l₁ l₂ : Fin (μ_i i), l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
              repC₁ ∩ cylinderSet N (polydisc r'') =
                ⋃ l : Fin (μ_i i), {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := fun i =>
    restrict_cover_to_common_polydisc hq_lt.le (hr'_i i) (hr''_i i) (hAna_i i) (h0repC_i i)
      (hd_holo_i i) (hd_ne_i i) (hProper_i i) (hFiber0_i i) (hGraphs_i i) hr''_pos (hr''_i i |> fun _ => hr''_le_i i)
  choose δ_i hδ_pos_i hδ_spec_i using hrestrict_i
  let r' : Fin q → ℝ := fun k =>
    min r_amb ((Finset.univ : Finset (Fin P)).inf' hP_ne fun i => min (r'_i i k) (δ_i i / (q + 1 : ℝ)))
  have hr'_pos : ∀ k : Fin q, 0 < r' k := fun k => by
    refine lt_min hr_amb ((Finset.lt_inf'_iff hP_ne).mpr fun i _ => ?_)
    exact lt_min (hr'_i i k) (by have := hδ_pos_i i; positivity)
  have hr'_le_amb : ∀ k : Fin q, r' k ≤ r_amb := fun k => min_le_left _ _
  have hr'_le_i : ∀ i : Fin P, ∀ k : Fin q, r' k ≤ r'_i i k := fun i k =>
    (min_le_right _ _).trans
      ((Finset.inf'_le (fun l => min (r'_i l k) (δ_i l / (q + 1 : ℝ))) (Finset.mem_univ i)).trans
        (min_le_left _ _))
  have hr'_le_δ_i : ∀ i : Fin P, ∀ k : Fin q, r' k ≤ δ_i i / (q + 1 : ℝ) := fun i k =>
    (min_le_right _ _).trans
      ((Finset.inf'_le (fun l => min (r'_i l k) (δ_i l / (q + 1 : ℝ))) (Finset.mem_univ i)).trans
        (min_le_right _ _))
  have hcyl_sub_W_amb : cylinderSet (polydisc r') (polydisc r'') ⊆ W_amb := by
    intro z hz
    refine hball_amb (cylinderSet_polydisc_subset_ball hq_lt.le hρ_pos ?_)
    exact ⟨polydisc_mono hr'_le_amb hz.1, polydisc_mono hr''_le_amb hz.2⟩
  let repC_fin : Fin P → Set (Cn n) := fun i =>
    repC_i i ∩ cylinderSet (polydisc r') (polydisc r'')
  have hbranch_i : ∀ i : Fin P,
      IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) (repC_fin i) ∧
      (SetGerm.ofSet (repC_fin i) : SetGerm0 n) = SetGerm.ofSet (repC_i i) ∧
      (∃ w' ∈ polydisc r', d_i i w' ≠ 0) ∧
      (∀ z ∈ repC_fin i, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2) ∧
      repC_fin i ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} ∧
      (∀ w' ∈ polydisc r', d_i i w' ≠ 0 →
        ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d_i i u = 0} ∧
          ∃ g : Fin (μ_i i) → Cn q → Cn (n - q),
            (∀ l : Fin (μ_i i), DifferentiableOn ℂ (g l) N) ∧
            (∀ l : Fin (μ_i i), ∀ u ∈ N, g l u ∈ polydisc r'') ∧
            (∀ l₁ l₂ : Fin (μ_i i), l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
            repC_fin i ∩ cylinderSet N (polydisc r'') =
              ⋃ l : Fin (μ_i i), {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}) := fun i =>
    hδ_spec_i i hr'_pos (hr'_le_i i) (hr'_le_δ_i i)
  let repV : Set (Cn n) := ⋃ i : Fin P, repC_fin i
  let μ : ℕ := ∑ i : Fin P, μ_i i
  let d : Cn q → ℂ := fun w' =>
    (∏ i : Fin P, d_i i w') * ∏ p ∈ S_pairs, (res_p p).repFn w'
  have hCyl_open : IsOpen (cylinderSet (polydisc r') (polydisc r'')) :=
    isOpen_cylinderSet (isOpen_polydisc r') (isOpen_polydisc r'')
  have hAna_repV : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repV := by
    have heq : repV = ⋃ i ∈ (Finset.univ : Finset (Fin P)), repC_fin i := by
      ext z; simp [repV]
    rw [heq]
    exact isAnalyticSet_biUnion_finset Finset.univ hCyl_open repC_fin fun i _ => (hbranch_i i).1
  have hGerm_repV : SetGerm.ofSet repV = V := by
    have heq : repV = ⋃ i ∈ (Finset.univ : Finset (Fin P)), repC_fin i := by
      ext z; simp [repV]
    rw [heq, ofSet_biUnion_finset, hV_supC]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [(hbranch_i i).2.1, hGerm_i i]
  have hμ_pos : 1 ≤ μ := by
    have h0 : ⟨0, hP_pos⟩ ∈ (Finset.univ : Finset (Fin P)) := Finset.mem_univ _
    exact (hμ_i ⟨0, hP_pos⟩).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (μ_i i)) h0)
  have hprod_d : DifferentiableOn ℂ (fun w' => ∏ i : Fin P, d_i i w') (polydisc r') ∧
      ∃ w' ∈ polydisc r', (∏ i : Fin P, d_i i w') ≠ 0 :=
    holo_finset_prod_ne_zero_on_polydisc hr'_pos (Finset.univ : Finset (Fin P)) d_i
      fun i _ => ⟨(hd_holo_i i).mono (polydisc_mono (hr'_le_i i)), (hbranch_i i).2.2.1⟩
  have hpolydisc_sub_dom : ∀ p ∈ S_pairs, polydisc r' ⊆ (res_p p).repDom := by
    intro p hp u hu
    have hcomb_in : combineCoords u (0 : Cn (n - q)) ∈ cylinderSet (polydisc r') (polydisc r'') :=
      ⟨by simpa [projFirst_combineCoords hq_lt.le] using hu,
       by simpa [projRest_combineCoords] using zero_mem_polydisc hr''_pos⟩
    have hcomb_W : combineCoords u (0 : Cn (n - q)) ∈ W_p p :=
      Set.mem_iInter₂.mp (hcyl_sub_W_amb hcomb_in) p hp
    have hu_img : u ∈ projFirst q '' W_p p :=
      ⟨combineCoords u 0, hcomb_W, projFirst_combineCoords hq_lt.le u 0⟩
    exact hres_p_dom p hp hu_img
  have hres_ne_poly : ∀ p ∈ S_pairs, ∃ w' ∈ polydisc r', (res_p p).repFn w' ≠ 0 := by
    intro p hp
    by_contra h0
    push Not at h0
    apply hres_p_ne p hp
    ext1
    rw [← (res_p p).coe_repFn]
    change (↑(res_p p).repFn : Filter.Germ (𝓝 (0 : Cn q)) ℂ) = ↑(0 : Cn q → ℂ)
    rw [Filter.Germ.coe_eq]
    exact Filter.eventually_of_mem ((isOpen_polydisc r').mem_nhds (zero_mem_polydisc hr'_pos)) h0
  have hprod_res : DifferentiableOn ℂ (fun w' => ∏ p ∈ S_pairs, (res_p p).repFn w') (polydisc r') ∧
      ∃ w' ∈ polydisc r', (∏ p ∈ S_pairs, (res_p p).repFn w') ≠ 0 :=
    holo_finset_prod_ne_zero_on_polydisc hr'_pos S_pairs (fun p => (res_p p).repFn)
      fun p hp => ⟨(res_p p).differentiableOn_repFn.mono (hpolydisc_sub_dom p hp),
        hres_ne_poly p hp⟩
  have hd_holo_all : DifferentiableOn ℂ d (polydisc r') :=
    hprod_d.1.mul hprod_res.1
  have hd_ne_all : ∃ w' ∈ polydisc r', d w' ≠ 0 := by
    let pairF : Fin 2 → Cn q → ℂ := ![fun w' => ∏ i : Fin P, d_i i w',
      fun w' => ∏ p ∈ S_pairs, (res_p p).repFn w']
    have hpair := holo_finset_prod_ne_zero_on_polydisc hr'_pos (Finset.univ : Finset (Fin 2)) pairF
      fun k _ => by fin_cases k <;> [exact hprod_d; exact hprod_res]
    obtain ⟨w', hw', hne'⟩ := hpair.2
    refine ⟨w', hw', ?_⟩
    simpa [d, pairF, Fin.prod_univ_two] using hne'
  have hBnd_repV : ∀ z ∈ repV, ∀ j : Fin (n - q), ‖projRest q z j‖ < r'' j / 2 := by
    intro z hz j
    obtain ⟨_, ⟨i, rfl⟩, hzi⟩ := hz
    exact (hbranch_i i).2.2.2.1 z hzi j
  have hProper_repV : IsProperMap
      (fun x : {z ∈ repV | projFirst q z ∈ polydisc r'} =>
        (⟨projFirst q x.1, x.2.2⟩ : polydisc r')) :=
    isProperMap_of_polydisc_boundary_isolation hq_lt.le hr'_pos hr''_pos hAna_repV hBnd_repV
  have hFiber0_repV : repV ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz_repV, hz_pf⟩
      obtain ⟨_, ⟨i, rfl⟩, hzi⟩ := hz_repV
      have hz_mem : z ∈ repC_fin i ∩ {z : Cn n | projFirst q z = 0} := ⟨hzi, hz_pf⟩
      rwa [(hbranch_i i).2.2.2.2.1] at hz_mem
    · rw [Set.singleton_subset_iff]
      have h0_i : (0 : Cn n) ∈ repC_fin ⟨0, hP_pos⟩ ∩ {z : Cn n | projFirst q z = 0} := by
        rw [(hbranch_i ⟨0, hP_pos⟩).2.2.2.2.1]
        exact Set.mem_singleton 0
      exact ⟨Set.mem_iUnion.mpr ⟨⟨0, hP_pos⟩, h0_i.1⟩, h0_i.2⟩
  refine ⟨r', r'', repV, μ, d, hr'_pos, hr''_pos, hAna_repV, hGerm_repV, hμ_pos,
    hd_holo_all, hd_ne_all, hBnd_repV, hProper_repV, hFiber0_repV, ?_⟩
  intro w' hw' hdw'
  have hprod_ne : (∏ i : Fin P, d_i i w') ≠ 0 ∧ (∏ p ∈ S_pairs, (res_p p).repFn w') ≠ 0 :=
    mul_ne_zero_iff.mp hdw'
  have hdw'_i : ∀ i : Fin P, d_i i w' ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp hprod_ne.1) i (Finset.mem_univ i)
  have hloc_i : ∀ i : Fin P,
      ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d_i i u = 0} ∧
        ∃ g : Fin (μ_i i) → Cn q → Cn (n - q),
          (∀ l : Fin (μ_i i), DifferentiableOn ℂ (g l) N) ∧
          (∀ l : Fin (μ_i i), ∀ u ∈ N, g l u ∈ polydisc r'') ∧
          (∀ l₁ l₂ : Fin (μ_i i), l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
          repC_fin i ∩ cylinderSet N (polydisc r'') =
            ⋃ l : Fin (μ_i i), {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z} := fun i =>
    (hbranch_i i).2.2.2.2.2 w' hw' (hdw'_i i)
  choose N_i hN_i_open hw'_N_i hN_i_sub g_i hg_diff_i hg_mem_i hg_inj_i hrep_eq_i using hloc_i
  let N : Set (Cn q) := (⋂ i : Fin P, N_i i) ∩ {u ∈ polydisc r' | d u ≠ 0}
  have hNo : IsOpen N :=
    (isOpen_iInter_of_finite hN_i_open).inter
      (hd_holo_all.continuousOn.isOpen_inter_preimage (isOpen_polydisc r') isOpen_ne)
  have hw'N : w' ∈ N := ⟨Set.mem_iInter.mpr hw'_N_i, hw', hdw'⟩
  have hN_sub : N ⊆ polydisc r' \ {u : Cn q | d u = 0} := fun _ hu => hu.2
  have hN_sub_i : ∀ i : Fin P, N ⊆ N_i i := fun i _ hu => Set.mem_iInter.mp hu.1 i
  have hres_ne_N : ∀ u ∈ N, ∀ p ∈ S_pairs, (res_p p).repFn u ≠ 0 := by
    intro u hu p hp
    have hdu : d u ≠ 0 := hu.2.2
    have h2 : (∏ q ∈ S_pairs, (res_p q).repFn u) ≠ 0 := (mul_ne_zero_iff.mp hdu).2
    exact (Finset.prod_ne_zero_iff.mp h2) p hp
  let e_idx : (Σ i : Fin P, Fin (μ_i i)) ≃ Fin μ := finSigmaFinEquiv
  let g : Fin μ → Cn q → Cn (n - q) := fun l u =>
    g_i (e_idx.symm l).1 (e_idx.symm l).2 u
  refine ⟨N, hNo, hw'N, hN_sub, g, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (hg_diff_i (e_idx.symm l).1 (e_idx.symm l).2).mono (hN_sub_i _)
  · intro l u hu
    exact hg_mem_i (e_idx.symm l).1 (e_idx.symm l).2 u (hN_sub_i _ hu)
  · intro l₁ l₂ hne_l u hu heq_g
    rcases hp1 : e_idx.symm l₁ with ⟨i₁, k₁⟩
    rcases hp2 : e_idx.symm l₂ with ⟨i₂, k₂⟩
    have heq_g' : g_i i₁ k₁ u = g_i i₂ k₂ u := by
      dsimp only [g] at heq_g
      rw [hp1, hp2] at heq_g
      exact heq_g
    by_cases hi : i₁ = i₂
    · subst hi
      have hk_ne : k₁ ≠ k₂ := by
        intro hk
        apply hne_l
        apply e_idx.symm.injective
        rw [hp1, hp2, hk]
      exact hg_inj_i i₁ k₁ k₂ hk_ne u (hN_sub_i i₁ hu) heq_g'
    · let z : Cn n := combineCoords u (g_i i₁ k₁ u)
      have hz₁ : z ∈ repC_fin i₁ ∩ cylinderSet (N_i i₁) (polydisc r'') := by
        rw [hrep_eq_i i₁]
        exact Set.mem_iUnion.mpr ⟨k₁, u, hN_sub_i i₁ hu, rfl⟩
      have hz₂ : z ∈ repC_fin i₂ ∩ cylinderSet (N_i i₂) (polydisc r'') := by
        rw [hrep_eq_i i₂]
        exact Set.mem_iUnion.mpr ⟨k₂, u, hN_sub_i i₂ hu, by dsimp only [z]; rw [heq_g']⟩
      have hp_mem : (i₁, i₂) ∈ S_pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hz_W : z ∈ W_p (i₁, i₂) :=
        Set.mem_iInter₂.mp (hcyl_sub_W_amb hz₁.1.2) (i₁, i₂) hp_mem
      have hres_zero := hres_p_van (i₁, i₂) hp_mem z ⟨⟨hz₁.1.1, hz₂.1.1⟩, hz_W⟩
      have hpf : projFirst q z = u := projFirst_combineCoords hq_lt.le u (g_i i₁ k₁ u)
      rw [hpf] at hres_zero
      exact hres_ne_N u hu (i₁, i₂) hp_mem hres_zero
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, hzi⟩, hzN, hzr''⟩
      have hz_in : z ∈ repC_fin i ∩ cylinderSet (N_i i) (polydisc r'') :=
        ⟨hzi, hN_sub_i i hzN, hzr''⟩
      rw [hrep_eq_i i] at hz_in
      obtain ⟨_, ⟨k, rfl⟩, u, _, hcomb⟩ := hz_in
      have hu_eq : u = projFirst q z := by
        have := congrArg (projFirst q) hcomb
        simpa [projFirst_combineCoords hq_lt.le] using this
      subst hu_eq
      refine ⟨e_idx ⟨i, k⟩, projFirst q z, hzN, ?_⟩
      dsimp only [g]
      rw [Equiv.symm_apply_apply]
      exact hcomb
    · rintro ⟨l, u, huN, rfl⟩
      let i : Fin P := (e_idx.symm l).1
      let k : Fin (μ_i i) := (e_idx.symm l).2
      have hz_in : combineCoords u (g_i i k u) ∈ repC_fin i ∩ cylinderSet (N_i i) (polydisc r'') := by
        rw [hrep_eq_i i]
        exact Set.mem_iUnion.mpr ⟨k, u, hN_sub_i i huN, rfl⟩
      refine ⟨⟨_, ⟨i, rfl⟩, hz_in.1⟩, ?_, ?_⟩
      · simpa [projFirst_combineCoords hq_lt.le] using huN
      · simpa [projRest_combineCoords] using hg_mem_i i k u (hN_sub_i i huN)

end Catlin.Standard.AnalyticGeometry.Cover.MultiBranchDiscriminant

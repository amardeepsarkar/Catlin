import Mathlib
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W2a.ParamFamily
import Catlin.DF78.W3b.NullSpace
import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Algebra.CompactnessNorms
import Catlin.Standard.Psh.PshHessian
import Catlin.Standard.Psh.PshHolomorphicPullback

/-!
# Catlin.Standard.Psh.PshLimit

Closedness and convex/integral averaging of the Hermitian positive semidefinite cone
(`Matrix.PosSemidef`), preservation of `C²` plurisubharmonicity under pointwise complex Hessian
limits, and preservation of plurisubharmonicity under coefficientwise limits of bounded-degree real
polynomials on `ℂⁿ` (`Catlin.C84.IsPshOn Set.univ`, `CConvexGromov.IsContinuousPSH Set.univ`) and
on `ℂⁿ × ℂᴺ` (`Catlin.C84.IsPshParam`).

Also provides finite real-exponent polynomial sum limit lemmas and `ℕ`-weighted / coordinate
homogeneous lowest-degree component extraction (via `t⁻¹ ^ m * r (scaleByNatWeight w t z)` as
`t → 0⁺`), serving as the shared `Catlin/Standard/Psh/` engine for `found:psh-limit`
(`Catlin.Cited.PshLimit`) and downstream callers `c84:aux:W3-rank-R` and `c84:aux:W3-scaling`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Standard.Psh

/-! ## 1. Closedness and Averages of the Hermitian Positive Semidefinite Cone -/

section PosSemidefLimits

/-- The set of Hermitian positive semidefinite matrices `{H : Matrix ι ι ℂ | H.PosSemidef}` is
closed in the product (entrywise) topology. -/
theorem isClosed_posSemidef {ι : Type*} :
    IsClosed {H : Matrix ι ι ℂ | H.PosSemidef} :=
  Matrix.posSemidef_is_closed

/-- Closedness of `Matrix.PosSemidef` along any nontrivial filter `l`. -/
theorem posSemidef_of_tendsto {α ι : Type*} {l : Filter α} [l.NeBot]
    {H : α → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : Filter.Tendsto H l (nhds H₀))
    (hpsd : ∀ᶠ t in l, (H t).PosSemidef) :
    H₀.PosSemidef :=
  isClosed_posSemidef.mem_of_tendsto hlim hpsd

/-- Closedness of `Matrix.PosSemidef` under entrywise convergence along any nontrivial filter `l`. -/
theorem posSemidef_of_tendsto_entrywise {α ι : Type*} {l : Filter α} [l.NeBot]
    {H : α → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : ∀ i j : ι, Filter.Tendsto (fun t => H t i j) l (nhds (H₀ i j)))
    (hpsd : ∀ᶠ t in l, (H t).PosSemidef) :
    H₀.PosSemidef := by
  have hmat : Filter.Tendsto H l (nhds H₀) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  exact posSemidef_of_tendsto hmat hpsd

/-- Right-hand limit specialization (`t → 0⁺`) of `posSemidef_of_tendsto_entrywise` with eventual
positivity. -/
theorem posSemidef_of_tendsto_nhdsWithin_Ioi_zero_eventually {ι : Type*}
    {H : ℝ → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : ∀ i j : ι,
      Filter.Tendsto (fun t : ℝ => H t i j) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (H₀ i j)))
    (hpsd : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (H t).PosSemidef) :
    H₀.PosSemidef := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact posSemidef_of_tendsto_entrywise hlim hpsd

/-- Right-hand limit specialization (`t → 0⁺`) of `posSemidef_of_tendsto_entrywise` when `H t` is
positive semidefinite for every `t > 0`. -/
theorem posSemidef_of_tendsto_nhdsWithin_Ioi_zero {ι : Type*}
    {H : ℝ → Matrix ι ι ℂ} {H₀ : Matrix ι ι ℂ}
    (hlim : ∀ i j : ι,
      Filter.Tendsto (fun t : ℝ => H t i j) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (H₀ i j)))
    (hpsd : ∀ t : ℝ, 0 < t → (H t).PosSemidef) :
    H₀.PosSemidef :=
  posSemidef_of_tendsto_nhdsWithin_Ioi_zero_eventually hlim
    (eventually_nhdsWithin_of_forall fun t ht => hpsd t ht)

/-- Nonnegative linear / convex combinations of Hermitian positive semidefinite matrices are
positive semidefinite. -/
theorem posSemidef_finset_sum_smul {α ι : Type*} (s : Finset α)
    {w : α → ℝ} {H : α → Matrix ι ι ℂ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hH : ∀ a ∈ s, (H a).PosSemidef) :
    (∑ a ∈ s, w a • H a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      have ha : (w a • H a).PosSemidef := by
        have hw' : (0 : ℂ) ≤ (w a : ℂ) :=
          RCLike.nonneg_iff.mpr ⟨hw a (Finset.mem_insert_self a t), rfl⟩
        have hsmul : w a • H a = (w a : ℂ) • H a := by
          ext i j; simp [Complex.real_smul]
        rw [hsmul]
        exact (hH a (Finset.mem_insert_self a t)).smul hw'
      exact ha.add (ih (fun b hb => hw b (Finset.mem_insert_of_mem hb))
        (fun b hb => hH b (Finset.mem_insert_of_mem hb)))

private theorem intervalIntegrable_finsetSum {α : Type*} (s : Finset α) {a b : ℝ}
    {f : α → ℝ → ℂ} (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    IntervalIntegrable (fun t => ∑ x ∈ s, f x t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
      have hfn : (fun u => ∑ y ∈ insert x t, f y u) =
          fun u => f x u + ∑ y ∈ t, f y u := by
        funext u; exact Finset.sum_insert hxt
      rw [hfn]
      exact (hf x (Finset.mem_insert_self x t)).add
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private theorem dotProduct_star_mulVec_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    dotProduct (star x) (A.mulVec x) = ∑ i : ι, ∑ j : ι, star (x i) * (A i j * x j) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_def, Finset.mul_sum]

/-- Entrywise interval integral of a family of Hermitian positive semidefinite matrices over
`[a, b]` (`a ≤ b`) is Hermitian positive semidefinite. -/
theorem posSemidef_intervalIntegral {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → Matrix ι ι ℂ}
    (hInt : ∀ i j : ι, IntervalIntegrable (fun t => H t i j) volume a b)
    (hpsd : ∀ t ∈ Set.Icc a b, (H t).PosSemidef) :
    (Matrix.of fun i j : ι => ∫ t in a..b, H t i j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    have hconj_comm : conj (∫ t in a..b, H t j i) = ∫ t in a..b, conj (H t j i) := by
      simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hInt j i)).symm
    rw [hconj_comm]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
    have hHerm := (hpsd t ht').1
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hHerm i) j
  · have hterm_int : ∀ i j : ι,
        IntervalIntegrable (fun t => star (x i) * (H t i j * x j)) volume a b := by
      intro i j
      have hmul : (fun t => star (x i) * (H t i j * x j)) =
          fun t => (star (x i) * x j) * H t i j := by funext t; ring
      rw [hmul]
      exact (hInt i j).const_mul _
    have hq_eq : dotProduct (star x) ((Matrix.of fun i j : ι => ∫ t in a..b, H t i j).mulVec x) =
        ∫ t in a..b, dotProduct (star x) ((H t).mulVec x) := by
      rw [dotProduct_star_mulVec_eq]
      simp only [Matrix.of_apply]
      simp_rw [dotProduct_star_mulVec_eq]
      have h1 : ∀ i : ι,
          (∑ j : ι, star (x i) * ((∫ t in a..b, H t i j) * x j)) =
            ∫ t in a..b, ∑ j : ι, star (x i) * (H t i j * x j) := by
        intro i
        rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int i j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : (fun t => star (x i) * (H t i j * x j)) =
            fun t => (star (x i) * x j) * H t i j := by funext t; ring
        rw [hmul, intervalIntegral.integral_const_mul]
        ring
      simp_rw [h1]
      rw [intervalIntegral.integral_finsetSum
        (fun i _ => intervalIntegrable_finsetSum Finset.univ fun j _ => hterm_int i j)]
    have hq_int : IntervalIntegrable (fun t => dotProduct (star x) ((H t).mulVec x)) volume a b := by
      simp_rw [dotProduct_star_mulVec_eq]
      exact intervalIntegrable_finsetSum Finset.univ fun i _ =>
        intervalIntegrable_finsetSum Finset.univ fun j _ => hterm_int i j
    rw [hq_eq, RCLike.nonneg_iff]
    have hre_comm : RCLike.re (∫ t in a..b, dotProduct (star x) ((H t).mulVec x)) =
        ∫ t in a..b, RCLike.re (dotProduct (star x) ((H t).mulVec x)) := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hq_int).symm
    have him_comm : RCLike.im (∫ t in a..b, dotProduct (star x) ((H t).mulVec x)) =
        ∫ t in a..b, RCLike.im (dotProduct (star x) ((H t).mulVec x)) := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hq_int).symm
    refine ⟨?_, ?_⟩
    · rw [hre_comm]
      refine intervalIntegral.integral_nonneg hab fun t ht => ?_
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd t ht)).2 x
      exact (RCLike.nonneg_iff.mp hnn).1
    · rw [him_comm]
      have hzero : ∫ t in a..b, RCLike.im (dotProduct (star x) ((H t).mulVec x)) =
          ∫ _ in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht' : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
        have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd t ht')).2 x
        exact (RCLike.nonneg_iff.mp hnn).2
      rw [hzero, intervalIntegral.integral_zero]

end PosSemidefLimits

/-! ## 2. Pointwise Complex Hessian Limits Preserve `C²` Plurisubharmonicity -/

section C2HessianLimits

/-- If `r_t` is eventually `C²` plurisubharmonic on an open set `U ⊆ ℂⁿ` along a nontrivial filter
`l`, `r ∈ C²(U)`, and the complex Hessians `DF78.complexHessian (r_t t) z` converge entrywise to
`DF78.complexHessian r z` for every `z ∈ U`, then `r` is `C²` plurisubharmonic on `U`. -/
theorem isPshOn_of_tendsto_complexHessian {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r_t : α → Cn n → ℝ} {r : Cn n → ℝ} (hr : ContDiffOn ℝ 2 r U)
    (hlim : ∀ z ∈ U, ∀ a b : Fin n,
      Filter.Tendsto (fun t => DF78.complexHessian (r_t t) z a b) l
        (nhds (DF78.complexHessian r z a b)))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn U (r_t t)) :
    C84.IsPshOn U r := by
  rw [DF78.isPshOn_iff_complexHessian_posSemidef hU]
  refine ⟨hr, fun z hz => ?_⟩
  refine posSemidef_of_tendsto_entrywise (hlim z hz) ?_
  exact hpsh.mono fun t ht => ((DF78.isPshOn_iff_complexHessian_posSemidef hU).mp ht).2 z hz

/-- Closed-disc sub-mean-value counterpart (`CConvexGromov.IsContinuousPSH`) of
`isPshOn_of_tendsto_complexHessian`. -/
theorem isContinuousPSH_of_tendsto_complexHessian {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r_t : α → Cn n → ℝ} {r : Cn n → ℝ} (hr : ContDiffOn ℝ 2 r U)
    (hlim : ∀ z ∈ U, ∀ a b : Fin n,
      Filter.Tendsto (fun t => DF78.complexHessian (r_t t) z a b) l
        (nhds (DF78.complexHessian r z a b)))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn U (r_t t)) :
    CConvexGromov.IsContinuousPSH U r :=
  (isContinuousPSH_iff_isPshOn hU hr).mpr
    (isPshOn_of_tendsto_complexHessian hU hr hlim hpsh)

end C2HessianLimits

/-! ## 3. Coefficientwise Limits of Bounded-Degree Polynomials on `ℂⁿ` -/

section PolyCoeffLimits

/-- Formal partial differentiation `MvPolynomial.pderiv` never increases `totalDegree`. -/
theorem totalDegree_pderiv_le {σ : Type*} (s : σ) (p : MvPolynomial σ ℂ) :
    (MvPolynomial.pderiv s p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  have hne : (MvPolynomial.pderiv s p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hm' : m + Finsupp.single s 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle : (m.sum fun _ k => k) ≤ ((m + Finsupp.single s 1).sum fun _ k => k) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hle.trans (MvPolynomial.le_totalDegree hm')

/-- If `P_t` eventually has `totalDegree ≤ d` along a nontrivial filter `l` and converges
coefficientwise to `P`, then `P.totalDegree ≤ d`. -/
theorem totalDegree_le_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β'))) :
    P.totalDegree ≤ d := by
  apply Finset.sup_le
  intro m hm
  by_contra hlt
  have hlt' : d < (m.sum fun _ k => k) := not_le.mp hlt
  let α' : Fin n → ℕ := fun j => m (Sum.inl j)
  let β' : Fin n → ℕ := fun j => m (Sum.inr j)
  have hm_eq : Poly.biIdx α' β' = m := Poly.biIdx_surj m
  have hsum : midxAbs α' + midxAbs β' = (m.sum fun _ k => k) := by
    rw [← Standard.Algebra.sum_biIdx α' β', hm_eq]
  have hev0 : ∀ᶠ t in l, Poly.zcoeff (P_t t) α' β' = 0 := by
    refine hdeg.mono fun t ht => Standard.Algebra.zcoeff_eq_zero_of_totalDegree_lt ?_
    omega
  have hlim0 : Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds 0) :=
    tendsto_const_nhds.congr' (hev0.mono fun _ ht => ht.symm)
  have hc0 : Poly.zcoeff P α' β' = 0 := tendsto_nhds_unique (hcoeff α' β') hlim0
  have hp0 : P.coeff m = 0 := by simpa [Poly.zcoeff, hm_eq] using hc0
  exact (MvPolynomial.mem_support_iff.mp hm) hp0

/-- Coefficientwise convergence of polynomials `P_t → P` of bounded total degree `≤ d` implies
pointwise convergence `Poly.toFn (P_t t) z → Poly.toFn P z` at every `z ∈ ℂⁿ`. -/
theorem tendsto_toFn_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (z : Cn n) :
    Filter.Tendsto (fun t => Poly.toFn (P_t t) z) l (nhds (Poly.toFn P z)) := by
  have hP_deg : P.totalDegree ≤ d := totalDegree_le_of_tendsto_zcoeff hdeg hcoeff
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe hP_deg z]
  have hsum_lim :
      Filter.Tendsto
        (fun t => ∑ ab ∈ Standard.Calculus.biMidxLe n d,
          Poly.zcoeff (P_t t) ab.1 ab.2 *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i))
        l
        (nhds (∑ ab ∈ Standard.Calculus.biMidxLe n d,
          Poly.zcoeff P ab.1 ab.2 *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i))) :=
    tendsto_finsetSum _ fun ab _ => (hcoeff ab.1 ab.2).mul tendsto_const_nhds
  refine hsum_lim.congr' (hdeg.mono fun t ht => ?_)
  exact (Standard.Algebra.toFn_eq_sum_biMidxLe ht z).symm

/-- Formal `∂/∂z_j` preserves coefficientwise convergence of polynomials. -/
theorem tendsto_zcoeff_pderivZ {α : Type*} {l : Filter α}
    {n : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (j : Fin n) (α' β' : Fin n → ℕ) :
    Filter.Tendsto (fun t => Poly.zcoeff (Poly.pderivZ j (P_t t)) α' β') l
      (nhds (Poly.zcoeff (Poly.pderivZ j P) α' β')) := by
  simp_rw [Poly.zcoeff_pderivZ]
  exact (hcoeff (α' + Pi.single j 1) β').mul tendsto_const_nhds

/-- Formal `∂/∂z̄_k` preserves coefficientwise convergence of polynomials. -/
theorem tendsto_zcoeff_pderivZbar {α : Type*} {l : Filter α}
    {n : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (k : Fin n) (α' β' : Fin n → ℕ) :
    Filter.Tendsto (fun t => Poly.zcoeff (Poly.pderivZbar k (P_t t)) α' β') l
      (nhds (Poly.zcoeff (Poly.pderivZbar k P) α' β')) := by
  simp_rw [Poly.zcoeff_pderivZbar]
  exact (hcoeff α' (β' + Pi.single k 1)).mul tendsto_const_nhds

/-- Coefficientwise convergence of bounded-degree polynomials implies pointwise convergence of all
mixed second Wirtinger derivatives `∂_{z_a} ∂_{z̄_b} (Poly.toFn (P_t t)) z`. -/
theorem tendsto_dz_dzbar_toFn_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (a b : Fin n) (z : Cn n) :
    Filter.Tendsto (fun t => dz a (dzbar b (Poly.toFn (P_t t))) z) l
      (nhds (dz a (dzbar b (Poly.toFn P)) z)) := by
  simp_rw [Poly.dzbar_toFn, Poly.dz_toFn]
  have hdeg2 : ∀ᶠ t in l, (Poly.pderivZ a (Poly.pderivZbar b (P_t t))).totalDegree ≤ d :=
    hdeg.mono fun t ht =>
      (totalDegree_pderiv_le _ _).trans ((totalDegree_pderiv_le _ _).trans ht)
  have hcoeff2 : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto
        (fun t => Poly.zcoeff (Poly.pderivZ a (Poly.pderivZbar b (P_t t))) α' β')
        l
        (nhds (Poly.zcoeff (Poly.pderivZ a (Poly.pderivZbar b P)) α' β')) :=
    fun α' β' => tendsto_zcoeff_pderivZ (tendsto_zcoeff_pderivZbar hcoeff b) a α' β'
  exact tendsto_toFn_of_tendsto_zcoeff hdeg2 hcoeff2 z

/-- Entrywise convergence of `DF78.complexHessian (r_t t) z` to `DF78.complexHessian r z` when
`r_t t` and `r` are represented by bounded-degree polynomials `P_t t → P`. -/
theorem tendsto_complexHessian_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {r_t : α → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hr_t : ∀ᶠ t in l, cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (z : Cn n) (a b : Fin n) :
    Filter.Tendsto (fun t => DF78.complexHessian (r_t t) z a b) l
      (nhds (DF78.complexHessian r z a b)) := by
  simp only [DF78.complexHessian_apply, hr]
  refine (tendsto_dz_dzbar_toFn_of_tendsto_zcoeff hdeg hcoeff a b z).congr' ?_
  exact hr_t.mono fun t ht => by dsimp only; rw [ht]

/-- Any real function `r : Cn n → ℝ` with `cplx r = Poly.toFn P` is `C^∞` on `ℂⁿ`. -/
theorem contDiff_of_cplx_eq_toFn {n : ℕ} {k : WithTop ℕ∞}
    {r : Cn n → ℝ} {P : Poly (Fin n)} (hr : cplx r = Poly.toFn P) :
    ContDiff ℝ k r := by
  have hre : r = fun z => (Poly.toFn P z).re := by
    funext z
    simpa [cplx] using congrArg Complex.re (congrFun hr z)
  rw [hre]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn P)

/-- Reality of the coefficientwise limit polynomial: if `Poly.toFn (P_t t)` is eventually
real-valued along a nontrivial filter `l` and `P_t → P` coefficientwise, then `Poly.toFn P` is
real-valued (`cplx (fun z => (Poly.toFn P z).re) = Poly.toFn P`). -/
theorem cplx_re_toFn_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hreal : ∀ᶠ t in l, ∀ z : Cn n, (Poly.toFn (P_t t) z).im = 0)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β'))) :
    (∀ z : Cn n, (Poly.toFn P z).im = 0) ∧
      cplx (fun z : Cn n => (Poly.toFn P z).re) = Poly.toFn P := by
  have hsymm_t : ∀ᶠ t in l, ∀ α' β' : Fin n → ℕ,
      Poly.zcoeff (P_t t) β' α' = conj (Poly.zcoeff (P_t t) α' β') := by
    refine hreal.mono fun t ht => ?_
    refine (Poly.zcoeff_conj_symm_iff_toFn_real (P_t t) isOpen_univ Set.univ_nonempty).mp ?_
    intro z _
    exact Complex.conj_eq_iff_im.mpr (ht z)
  have hsymm_P : ∀ α' β' : Fin n → ℕ, Poly.zcoeff P β' α' = conj (Poly.zcoeff P α' β') := by
    intro α' β'
    have hconj : Filter.Tendsto (fun t => conj (Poly.zcoeff (P_t t) α' β')) l
        (nhds (conj (Poly.zcoeff P α' β'))) :=
      (Complex.continuous_conj.tendsto _).comp (hcoeff α' β')
    have hba : Filter.Tendsto (fun t => Poly.zcoeff (P_t t) β' α') l
        (nhds (conj (Poly.zcoeff P α' β'))) :=
      hconj.congr' (hsymm_t.mono fun _ ht => (ht α' β').symm)
    exact tendsto_nhds_unique (hcoeff β' α') hba
  have hreal_P : ∀ z ∈ (Set.univ : Set (Cn n)), conj (Poly.toFn P z) = Poly.toFn P z :=
    (Poly.zcoeff_conj_symm_iff_toFn_real P isOpen_univ Set.univ_nonempty).mpr hsymm_P
  have him : ∀ z : Cn n, (Poly.toFn P z).im = 0 := fun z =>
    Complex.conj_eq_iff_im.mp (hreal_P z (Set.mem_univ z))
  refine ⟨him, funext fun z => ?_⟩
  change ((Poly.toFn P z).re : ℂ) = Poly.toFn P z
  exact Complex.ext rfl (by simp [him z])

/-- General filter form of `found:psh-limit` on `ℂⁿ`: if real polynomials `P_t` of bounded total
degree `≤ d` converge coefficientwise to `P` along a nontrivial filter `l`, and `r_t t` is
eventually plurisubharmonic on `ℂⁿ`, then `r` is plurisubharmonic on `ℂⁿ`. -/
theorem isPshOn_univ_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {r_t : α → Cn n → ℝ} {r : Cn n → ℝ}
    {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hr_t : ∀ᶠ t in l, cplx (r_t t) = Poly.toFn (P_t t))
    (hr : cplx r = Poly.toFn P)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn Set.univ (r_t t)) :
    C84.IsPshOn Set.univ r := by
  have hr_cd : ContDiffOn ℝ 2 r Set.univ := (contDiff_of_cplx_eq_toFn hr).contDiffOn
  exact isPshOn_of_tendsto_complexHessian isOpen_univ hr_cd
    (fun z _ a b => tendsto_complexHessian_of_tendsto_zcoeff hdeg hr_t hr hcoeff z a b) hpsh

/-- Self-contained polynomial form of `isPshOn_univ_of_tendsto_zcoeff`: deduces `P.totalDegree ≤ d`,
reality `cplx (fun z => (Poly.toFn P z).re) = Poly.toFn P`, `IsPshOn Set.univ`, and
`IsContinuousPSH Set.univ` directly from `P_t` and `P`. -/
theorem isPshOn_univ_re_of_tendsto_zcoeff {α : Type*} {l : Filter α} [l.NeBot]
    {n d : ℕ} {P_t : α → Poly (Fin n)} {P : Poly (Fin n)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hreal : ∀ᶠ t in l, ∀ z : Cn n, (Poly.toFn (P_t t) z).im = 0)
    (hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (P_t t) α' β') l (nhds (Poly.zcoeff P α' β')))
    (hpsh : ∀ᶠ t in l, C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn (P_t t) z).re)) :
    P.totalDegree ≤ d ∧
      cplx (fun z : Cn n => (Poly.toFn P z).re) = Poly.toFn P ∧
      C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn P z).re) ∧
      CConvexGromov.IsContinuousPSH Set.univ (fun z : Cn n => (Poly.toFn P z).re) := by
  have hP_deg : P.totalDegree ≤ d := totalDegree_le_of_tendsto_zcoeff hdeg hcoeff
  have hr_P : cplx (fun z : Cn n => (Poly.toFn P z).re) = Poly.toFn P :=
    (cplx_re_toFn_of_tendsto_zcoeff hreal hcoeff).2
  have hr_t : ∀ᶠ t in l,
      cplx (fun z : Cn n => (Poly.toFn (P_t t) z).re) = Poly.toFn (P_t t) :=
    hreal.mono fun t ht => funext fun z => Complex.ext rfl (by simp [ht z])
  have hPsh : C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn P z).re) :=
    isPshOn_univ_of_tendsto_zcoeff hdeg hr_t hr_P hcoeff hpsh
  have hContPsh : CConvexGromov.IsContinuousPSH Set.univ (fun z : Cn n => (Poly.toFn P z).re) :=
    (isContinuousPSH_iff_isPshOn isOpen_univ hPsh.1).mpr hPsh
  exact ⟨hP_deg, hr_P, hPsh, hContPsh⟩

end PolyCoeffLimits

/-! ## 4. Parameter-Space (`ℂⁿ × ℂᴺ`) Polynomial Limits (`IsPshParam`) -/

section ParamPolyCoeffLimits

/-- `Poly.renameParam` preserves `totalDegree`. -/
theorem totalDegree_renameParam {n N : ℕ} (P : Poly (Fin n ⊕ Fin N)) :
    (Poly.renameParam P).totalDegree = P.totalDegree := by
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le _ P
  · have hsymm : P = (MvPolynomial.renameEquiv ℂ
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)).symm (Poly.renameParam P) :=
      (AlgEquiv.symm_apply_apply _ P).symm
    conv_lhs => rw [hsymm]
    exact MvPolynomial.totalDegree_rename_le _ _

/-- Coefficient formula for `Poly.renameParam P` in terms of `Poly.zcoeffParam P`. -/
theorem zcoeff_renameParam {n N : ℕ} (P : Poly (Fin n ⊕ Fin N))
    (α' β' : Fin (n + N) → ℕ) :
    Poly.zcoeff (Poly.renameParam P) α' β' =
      Poly.zcoeffParam P
        (fun j => α' (Fin.castAdd N j))
        (fun j => β' (Fin.castAdd N j))
        (fun m => α' (Fin.natAdd n m))
        (fun m => β' (Fin.natAdd n m)) := by
  let e : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) ≃ Fin (n + N) ⊕ Fin (n + N) :=
    Equiv.sumCongr finSumFinEquiv finSumFinEquiv
  change (MvPolynomial.rename e P).coeff (Poly.biIdx α' β') =
    P.coeff (Poly.biIdx
      (Sum.elim (fun j => α' (Fin.castAdd N j)) (fun m => α' (Fin.natAdd n m)))
      (Sum.elim (fun j => β' (Fin.castAdd N j)) (fun m => β' (Fin.natAdd n m))))
  have hmap : (Poly.biIdx
      (Sum.elim (fun j => α' (Fin.castAdd N j)) (fun m => α' (Fin.natAdd n m)))
      (Sum.elim (fun j => β' (Fin.castAdd N j)) (fun m => β' (Fin.natAdd n m)))).mapDomain e =
        Poly.biIdx α' β' := by
    ext s
    rw [Finsupp.mapDomain_equiv_apply]
    rcases s with k | k
    · rcases hk : finSumFinEquiv.symm k with j | m
      · have hk' : k = Fin.castAdd N j := by
          simpa using (finSumFinEquiv.eq_symm_apply.mp hk.symm).symm
        subst hk'
        simp [e, Poly.biIdx_inl]
      · have hk' : k = Fin.natAdd n m := by
          simpa using (finSumFinEquiv.eq_symm_apply.mp hk.symm).symm
        subst hk'
        simp [e, Poly.biIdx_inl]
    · rcases hk : finSumFinEquiv.symm k with j | m
      · have hk' : k = Fin.castAdd N j := by
          simpa using (finSumFinEquiv.eq_symm_apply.mp hk.symm).symm
        subst hk'
        simp [e, Poly.biIdx_inr]
      · have hk' : k = Fin.natAdd n m := by
          simpa using (finSumFinEquiv.eq_symm_apply.mp hk.symm).symm
        subst hk'
        simp [e, Poly.biIdx_inr]
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]

/-- Compatibility between `cplx r = Poly.toFnParam P` and `Poly.renameParam P` under
`paramEquiv.symm`. -/
theorem cplx_comp_paramEquiv_symm {n N : ℕ} {r : Cn n × Cn N → ℝ}
    {P : Poly (Fin n ⊕ Fin N)} (hr : cplx r = Poly.toFnParam P) :
    cplx (r ∘ paramEquiv.symm) = Poly.toFn (Poly.renameParam P) := by
  funext y
  change cplx r (paramEquiv.symm y) = Poly.toFn (Poly.renameParam P) y
  rw [hr, ← Poly.toFn_renameParam P (paramEquiv.symm y), paramEquiv.apply_symm_apply]

/-- General filter form of `found:psh-limit` on parameter space `ℂⁿ × ℂᴺ` (`IsPshParam`). -/
theorem isPshParam_of_tendsto_zcoeffParam {α : Type*} {l : Filter α} [l.NeBot]
    {n N d : ℕ} {r_t : α → Cn n × Cn N → ℝ} {r : Cn n × Cn N → ℝ}
    {P_t : α → Poly (Fin n ⊕ Fin N)} {P : Poly (Fin n ⊕ Fin N)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hr_t : ∀ᶠ t in l, cplx (r_t t) = Poly.toFnParam (P_t t))
    (hr : cplx r = Poly.toFnParam P)
    (hcoeff : ∀ (α' β' : Fin n → ℕ) (γ' δ' : Fin N → ℕ),
      Filter.Tendsto (fun t => Poly.zcoeffParam (P_t t) α' β' γ' δ') l
        (nhds (Poly.zcoeffParam P α' β' γ' δ')))
    (hpsh : ∀ᶠ t in l, C84.IsPshParam (r_t t)) :
    C84.IsPshParam r := by
  unfold C84.IsPshParam at hpsh ⊢
  refine isPshOn_univ_of_tendsto_zcoeff
    (P_t := fun t => Poly.renameParam (P_t t))
    (P := Poly.renameParam P)
    (hdeg.mono fun t ht => by rwa [totalDegree_renameParam])
    (hr_t.mono fun t ht => cplx_comp_paramEquiv_symm ht)
    (cplx_comp_paramEquiv_symm hr)
    (fun α' β' => ?_)
    hpsh
  simp_rw [zcoeff_renameParam]
  exact hcoeff _ _ _ _

/-- Pointwise evaluation convergence on `ℂⁿ × ℂᴺ` for bounded-degree parameter polynomials. -/
theorem tendsto_toFnParam_of_tendsto_zcoeffParam {α : Type*} {l : Filter α} [l.NeBot]
    {n N d : ℕ} {P_t : α → Poly (Fin n ⊕ Fin N)} {P : Poly (Fin n ⊕ Fin N)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hcoeff : ∀ (α' β' : Fin n → ℕ) (γ' δ' : Fin N → ℕ),
      Filter.Tendsto (fun t => Poly.zcoeffParam (P_t t) α' β' γ' δ') l
        (nhds (Poly.zcoeffParam P α' β' γ' δ')))
    (x : Cn n × Cn N) :
    Filter.Tendsto (fun t => Poly.toFnParam (P_t t) x) l (nhds (Poly.toFnParam P x)) := by
  simp_rw [← Poly.toFn_renameParam]
  refine tendsto_toFn_of_tendsto_zcoeff
    (hdeg.mono fun t ht => by rwa [totalDegree_renameParam])
    (fun α' β' => ?_)
    (paramEquiv x)
  simp_rw [zcoeff_renameParam]
  exact hcoeff _ _ _ _

/-- Self-contained parameter-space polynomial limit theorem deducing `P.totalDegree ≤ d`,
`cplx r = Poly.toFnParam P`, and `IsPshParam r` directly from `P_t` and `P`. -/
theorem isPshParam_re_of_tendsto_zcoeffParam {α : Type*} {l : Filter α} [l.NeBot]
    {n N d : ℕ} {P_t : α → Poly (Fin n ⊕ Fin N)} {P : Poly (Fin n ⊕ Fin N)}
    (hdeg : ∀ᶠ t in l, (P_t t).totalDegree ≤ d)
    (hreal : ∀ᶠ t in l, ∀ x : Cn n × Cn N, (Poly.toFnParam (P_t t) x).im = 0)
    (hcoeff : ∀ (α' β' : Fin n → ℕ) (γ' δ' : Fin N → ℕ),
      Filter.Tendsto (fun t => Poly.zcoeffParam (P_t t) α' β' γ' δ') l
        (nhds (Poly.zcoeffParam P α' β' γ' δ')))
    (hpsh : ∀ᶠ t in l, C84.IsPshParam (fun x : Cn n × Cn N => (Poly.toFnParam (P_t t) x).re)) :
    P.totalDegree ≤ d ∧
      cplx (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) = Poly.toFnParam P ∧
      C84.IsPshParam (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) := by
  have hdeg' : ∀ᶠ t in l, (Poly.renameParam (P_t t)).totalDegree ≤ d :=
    hdeg.mono fun t ht => by rwa [totalDegree_renameParam]
  have hreal' : ∀ᶠ t in l, ∀ y : Cn (n + N), (Poly.toFn (Poly.renameParam (P_t t)) y).im = 0 :=
    hreal.mono fun t ht y => by
      rw [← paramEquiv.apply_symm_apply y, Poly.toFn_renameParam]
      exact ht (paramEquiv.symm y)
  have hcoeff' : ∀ α' β' : Fin (n + N) → ℕ,
      Filter.Tendsto (fun t => Poly.zcoeff (Poly.renameParam (P_t t)) α' β') l
        (nhds (Poly.zcoeff (Poly.renameParam P) α' β')) := by
    intro α' β'
    simp_rw [zcoeff_renameParam]
    exact hcoeff _ _ _ _
  have hpsh' : ∀ᶠ t in l,
      C84.IsPshOn Set.univ (fun y : Cn (n + N) => (Poly.toFn (Poly.renameParam (P_t t)) y).re) := by
    refine hpsh.mono fun t ht => ?_
    unfold C84.IsPshParam at ht
    have hfn : (fun y : Cn (n + N) => (Poly.toFn (Poly.renameParam (P_t t)) y).re) =
        ((fun x : Cn n × Cn N => (Poly.toFnParam (P_t t) x).re) ∘ paramEquiv.symm) := by
      funext y
      simp only [Function.comp_apply]
      rw [← Poly.toFn_renameParam (P_t t) (paramEquiv.symm y), paramEquiv.apply_symm_apply]
    rwa [hfn]
  obtain ⟨hP_deg', hr_P', hPsh', _⟩ :=
    isPshOn_univ_re_of_tendsto_zcoeff hdeg' hreal' hcoeff' hpsh'
  rw [totalDegree_renameParam] at hP_deg'
  have hr_P : cplx (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) = Poly.toFnParam P := by
    funext x
    have hy := congrFun hr_P' (paramEquiv x)
    simpa [cplx, Poly.toFn_renameParam] using hy
  have hPshParam : C84.IsPshParam (fun x : Cn n × Cn N => (Poly.toFnParam P x).re) := by
    unfold C84.IsPshParam
    have hfn : ((fun x : Cn n × Cn N => (Poly.toFnParam P x).re) ∘ paramEquiv.symm) =
        fun y : Cn (n + N) => (Poly.toFn (Poly.renameParam P) y).re := by
      funext y
      simp only [Function.comp_apply]
      rw [← Poly.toFn_renameParam P (paramEquiv.symm y), paramEquiv.apply_symm_apply]
    rwa [hfn]
  exact ⟨hP_deg', hr_P, hPshParam⟩

end ParamPolyCoeffLimits

/-! ## 5. Finite `t`-Power Polynomial Sums and `ℕ`-Weighted / Coordinate Scaling Extraction -/

section PowerSumsAndScaling

private theorem tendsto_complex_rpow_zero_of_pos {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun t : ℝ => ((Real.rpow t e : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hreal : Filter.Tendsto (fun t : ℝ => Real.rpow t e) (nhds (0 : ℝ)) (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
    rwa [show (0 : ℝ) ^ e = 0 from Real.zero_rpow he.ne'] at h
  have hcplx : Filter.Tendsto (fun t : ℝ => ((Real.rpow t e : ℝ) : ℂ)) (nhds (0 : ℝ)) (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  exact hcplx.mono_left nhdsWithin_le_nhds

/-- Finite real-exponent polynomial sum limit on `ℂⁿ`: if `E ⊂ [0, ∞)` is finite, each `r_e`
(`e ∈ E`) is a real polynomial on `ℂⁿ`, and `z ↦ ∑_{e ∈ E} t^e r_e(z)` is eventually psh as
`t → 0⁺`, then the `e = 0` term (`r_0` if `0 ∈ E`, else `0`) is psh on `ℂⁿ`. -/
theorem isPshOn_of_finset_rpow_poly {n : ℕ} (E : Finset ℝ)
    {r_fam : ℝ → Cn n → ℝ} {r₀ : Cn n → ℝ}
    (hE_nn : ∀ e ∈ E, 0 ≤ e)
    (hpoly : ∀ e ∈ E, ∃ q : Poly (Fin n), cplx (r_fam e) = Poly.toFn q)
    (hr₀ : ((0 : ℝ) ∈ E → r₀ = r_fam 0) ∧ ((0 : ℝ) ∉ E → r₀ = 0))
    (hpsh : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C84.IsPshOn Set.univ (fun z : Cn n => ∑ e ∈ E, Real.rpow t e * r_fam e z)) :
    C84.IsPshOn Set.univ r₀ := by
  classical
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  let Q : ℝ → Poly (Fin n) := fun e =>
    if he : e ∈ E then Classical.choose (hpoly e he) else 0
  have hQ : ∀ e ∈ E, cplx (r_fam e) = Poly.toFn (Q e) := by
    intro e he
    simp only [Q, he, ↓reduceDIte]
    exact Classical.choose_spec (hpoly e he)
  let d : ℕ := E.sup fun e => (Q e).totalDegree
  let P_t : ℝ → Poly (Fin n) := fun t => ∑ e ∈ E, ((Real.rpow t e : ℝ) : ℂ) • Q e
  let P₀ : Poly (Fin n) := if (0 : ℝ) ∈ E then Q 0 else 0
  have hdeg : ∀ t : ℝ, (P_t t).totalDegree ≤ d := by
    intro t
    refine (MvPolynomial.totalDegree_finsetSum E _).trans ?_
    refine Finset.sup_le fun e he => ?_
    exact (MvPolynomial.totalDegree_smul_le _ (Q e)).trans
      (Finset.le_sup (f := fun x => (Q x).totalDegree) he)
  have hr_t : ∀ t : ℝ,
      cplx (fun z : Cn n => ∑ e ∈ E, Real.rpow t e * r_fam e z) = Poly.toFn (P_t t) := by
    intro t
    funext z
    simp only [cplx, Complex.ofReal_sum, Complex.ofReal_mul]
    have hval : Poly.toFn (P_t t) z =
        ∑ e ∈ E, ((Real.rpow t e : ℝ) : ℂ) * Poly.toFn (Q e) z := by
      change MvPolynomial.eval _ (∑ e ∈ E, ((Real.rpow t e : ℝ) : ℂ) • Q e) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rfl
    rw [hval]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← congrFun (hQ e he) z]
  have hr_0 : cplx r₀ = Poly.toFn P₀ := by
    by_cases h0 : (0 : ℝ) ∈ E
    · simp only [P₀, h0, ↓reduceIte, hr₀.1 h0]
      exact hQ 0 h0
    · simp only [P₀, h0, ↓reduceIte, hr₀.2 h0]
      funext z
      simp [cplx, Poly.toFn, Poly.zeval]
  have hcoeff : ∀ α' β' : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α' β')
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P₀ α' β')) := by
    intro α' β'
    have hsum_coeff : ∀ t : ℝ,
        Poly.zcoeff (P_t t) α' β' =
          ∑ e ∈ E, ((Real.rpow t e : ℝ) : ℂ) * Poly.zcoeff (Q e) α' β' := by
      intro t
      simp only [P_t, Poly.zcoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    simp_rw [hsum_coeff]
    have hlim_sum :
        Filter.Tendsto
          (fun t : ℝ => ∑ e ∈ E, ((Real.rpow t e : ℝ) : ℂ) * Poly.zcoeff (Q e) α' β')
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (∑ e ∈ E, (if e = 0 then (1 : ℂ) else 0) * Poly.zcoeff (Q e) α' β')) := by
      refine tendsto_finsetSum E fun e he => ?_
      by_cases he0 : e = 0
      · subst he0
        simp only [↓reduceIte]
        have hr0 : (fun t : ℝ => ((Real.rpow t 0 : ℝ) : ℂ) * Poly.zcoeff (Q 0) α' β') =
            fun _ => 1 * Poly.zcoeff (Q 0) α' β' := by
          funext t
          change ((t ^ (0 : ℝ) : ℝ) : ℂ) * _ = _
          rw [Real.rpow_zero, Complex.ofReal_one]
        rw [hr0]
        exact tendsto_const_nhds
      · simp only [he0, ↓reduceIte, zero_mul]
        have hpos : 0 < e := lt_of_le_of_ne (hE_nn e he) (Ne.symm he0)
        simpa using (tendsto_complex_rpow_zero_of_pos hpos).mul_const (Poly.zcoeff (Q e) α' β')
    have htarget :
        (∑ e ∈ E, (if e = 0 then (1 : ℂ) else 0) * Poly.zcoeff (Q e) α' β') =
          Poly.zcoeff P₀ α' β' := by
      by_cases h0 : (0 : ℝ) ∈ E
      · simp [P₀, h0]
      · simp only [P₀, h0, ↓reduceIte, Poly.zcoeff_zero]
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ 0 := fun h => h0 (h ▸ he)
        simp [hne]
    rwa [htarget] at hlim_sum
  exact isPshOn_univ_of_tendsto_zcoeff
    (Filter.Eventually.of_forall hdeg)
    (Filter.Eventually.of_forall hr_t)
    hr_0 hcoeff hpsh

/-- Parameter-space (`IsPshParam`) counterpart of `isPshOn_of_finset_rpow_poly` (directly serving
`c84:aux:W3-scaling` Step 4). -/
theorem isPshParam_of_finset_rpow_poly {n N : ℕ} (E : Finset ℝ)
    {r_fam : ℝ → Cn n × Cn N → ℝ} {r₀ : Cn n × Cn N → ℝ}
    (hE_nn : ∀ e ∈ E, 0 ≤ e)
    (hpoly : ∀ e ∈ E, ∃ q : Poly (Fin n ⊕ Fin N), cplx (r_fam e) = Poly.toFnParam q)
    (hr₀ : ((0 : ℝ) ∈ E → r₀ = r_fam 0) ∧ ((0 : ℝ) ∉ E → r₀ = 0))
    (hpsh : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C84.IsPshParam (fun x : Cn n × Cn N => ∑ e ∈ E, Real.rpow t e * r_fam e x)) :
    C84.IsPshParam r₀ := by
  unfold C84.IsPshParam at hpsh ⊢
  refine isPshOn_of_finset_rpow_poly E
    (r_fam := fun e => r_fam e ∘ paramEquiv.symm)
    (r₀ := r₀ ∘ paramEquiv.symm)
    hE_nn
    (fun e he => ?_)
    ⟨fun h0 => by rw [hr₀.1 h0], fun h0 => by rw [hr₀.2 h0]; rfl⟩
    hpsh
  obtain ⟨q, hq⟩ := hpoly e he
  exact ⟨Poly.renameParam q, cplx_comp_paramEquiv_symm hq⟩

/-- Natural-weight monomial degree `∑_j (α_j + β_j) * w_j` on `Fin n`. -/
def natWt {n : ℕ} (w : Fin n → ℕ) (α β : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, (α j + β j) * w j

theorem fins_weight_biIdx_nat {n : ℕ} (w : Fin n → ℕ) (α β : Fin n → ℕ) :
    Finsupp.weight (Sum.elim w w) (Poly.biIdx α β) = natWt w α β := by
  simp only [Finsupp.weight_apply, natWt]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Poly.biIdx_inl, Poly.biIdx_inr, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
  ring

/-- `ℂ`-linear diagonal coordinate scaling `z_j ↦ t^{w_j} z_j` on `ℂⁿ`. -/
noncomputable def scaleByNatWeight {n : ℕ} (w : Fin n → ℕ) (t : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun z := Cn.mk fun j => ((t : ℂ) ^ w j) * z j
  map_add' u v := by
    apply Cn.ext; intro j
    simp only [Cn.mk, PiLp.add_apply, mul_add]
  map_smul' c u := by
    apply Cn.ext; intro j
    simp only [Cn.mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem scaleByNatWeight_apply {n : ℕ} (w : Fin n → ℕ) (t : ℝ) (z : Cn n) (j : Fin n) :
    scaleByNatWeight w t z j = ((t : ℂ) ^ w j) * z j := rfl

private noncomputable def scalePolyNatWeight {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (t : ℝ)
    (P : Poly (Fin n)) : Poly (Fin n) :=
  ∑ d ∈ P.support,
    MvPolynomial.monomial d (((t : ℂ) ^ (Finsupp.weight (Sum.elim w w) d - m)) * P.coeff d)

private theorem coeff_scalePolyNatWeight {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (t : ℝ)
    (P : Poly (Fin n)) (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    (scalePolyNatWeight w m t P).coeff d =
      ((t : ℂ) ^ (Finsupp.weight (Sum.elim w w) d - m)) * P.coeff d := by
  classical
  simp only [scalePolyNatWeight, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : d ∈ P.support
  · simp [hd]
  · have hp0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hd, hp0]

private theorem totalDegree_scalePolyNatWeight_le {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (t : ℝ)
    (P : Poly (Fin n)) :
    (scalePolyNatWeight w m t P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  intro d hd
  have hne : (scalePolyNatWeight w m t P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_scalePolyNatWeight] at hne
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)

private theorem toFn_scalePolyNatWeight {n : ℕ} (w : Fin n → ℕ) (m : ℕ) {t : ℝ} (ht : 0 < t)
    {P : Poly (Fin n)} (hmin : ∀ α β : Fin n → ℕ, Poly.zcoeff P α β ≠ 0 → m ≤ natWt w α β)
    (z : Cn n) :
    Poly.toFn (scalePolyNatWeight w m t P) z =
      ((t⁻¹ ^ m : ℝ) : ℂ) * Poly.toFn P (scaleByNatWeight w t z) := by
  classical
  let dmax : ℕ := P.totalDegree
  have hdeg_s : (scalePolyNatWeight w m t P).totalDegree ≤ dmax :=
    totalDegree_scalePolyNatWeight_le w m t P
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe hdeg_s z,
    Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl dmax) (scaleByNatWeight w t z),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  change (scalePolyNatWeight w m t P).coeff (Poly.biIdx ab.1 ab.2) * _ =
    ((t⁻¹ ^ m : ℝ) : ℂ) * (Poly.zcoeff P ab.1 ab.2 * _)
  rw [coeff_scalePolyNatWeight, fins_weight_biIdx_nat]
  change ((t : ℂ) ^ (natWt w ab.1 ab.2 - m) * Poly.zcoeff P ab.1 ab.2) * _ = _
  by_cases hc : Poly.zcoeff P ab.1 ab.2 = 0
  · simp [hc]
  · have hle : m ≤ natWt w ab.1 ab.2 := hmin ab.1 ab.2 hc
    have hprod1 :
        (∏ i : Fin n, (scaleByNatWeight w t z i) ^ ab.1 i) =
          ((t : ℂ) ^ (∑ i : Fin n, ab.1 i * w i)) * ∏ i : Fin n, z i ^ ab.1 i := by
      simp only [scaleByNatWeight_apply, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
        ← Finset.prod_pow_eq_pow_sum]
      congr 2
      funext i
      congr 1
      exact Nat.mul_comm (w i) (ab.1 i)
    have hprod2 :
        (∏ i : Fin n, conj (scaleByNatWeight w t z i) ^ ab.2 i) =
          ((t : ℂ) ^ (∑ i : Fin n, ab.2 i * w i)) * ∏ i : Fin n, conj (z i) ^ ab.2 i := by
      have hconj_t : ∀ i : Fin n, conj (((t : ℂ) ^ w i) * z i) = ((t : ℂ) ^ w i) * conj (z i) := by
        intro i
        simp
      simp_rw [scaleByNatWeight_apply, hconj_t]
      simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]
      congr 2
      funext i
      congr 1
      exact Nat.mul_comm (w i) (ab.2 i)
    rw [hprod1, hprod2]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hwt_split :
        ((t : ℂ) ^ (∑ i : Fin n, ab.1 i * w i)) * ((t : ℂ) ^ (∑ i : Fin n, ab.2 i * w i)) =
          (t : ℂ) ^ natWt w ab.1 ab.2 := by
      rw [← pow_add]
      congr 1
      simp only [natWt, add_mul, Finset.sum_add_distrib]
    have hcancel :
        ((t⁻¹ ^ m : ℝ) : ℂ) * ((t : ℂ) ^ natWt w ab.1 ab.2) =
          (t : ℂ) ^ (natWt w ab.1 ab.2 - m) := by
      have hinv : ((t⁻¹ ^ m : ℝ) : ℂ) = ((t : ℂ) ^ m)⁻¹ := by
        push_cast
        rw [inv_pow]
      rw [hinv]
      have hsub : natWt w ab.1 ab.2 = (natWt w ab.1 ab.2 - m) + m := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hsub, pow_add]
      rw [mul_comm ((t : ℂ) ^ (natWt w ab.1 ab.2 - m)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero m ht_ne), one_mul]
    calc ((t : ℂ) ^ (natWt w ab.1 ab.2 - m) * Poly.zcoeff P ab.1 ab.2) *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i)
        = Poly.zcoeff P ab.1 ab.2 * ((t : ℂ) ^ (natWt w ab.1 ab.2 - m)) *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i) := by ring
      _ = Poly.zcoeff P ab.1 ab.2 * (((t⁻¹ ^ m : ℝ) : ℂ) * ((t : ℂ) ^ natWt w ab.1 ab.2)) *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i) := by
            rw [← hcancel]
      _ = Poly.zcoeff P ab.1 ab.2 * (((t⁻¹ ^ m : ℝ) : ℂ) *
            (((t : ℂ) ^ (∑ i : Fin n, ab.1 i * w i)) * ((t : ℂ) ^ (∑ i : Fin n, ab.2 i * w i)))) *
            ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i) := by
            rw [hwt_split]
      _ = ((t⁻¹ ^ m : ℝ) : ℂ) *
            (Poly.zcoeff P ab.1 ab.2 *
              ((((t : ℂ) ^ (∑ i : Fin n, ab.1 i * w i)) * ∏ i : Fin n, z i ^ ab.1 i) *
                (((t : ℂ) ^ (∑ i : Fin n, ab.2 i * w i)) * ∏ i : Fin n, conj (z i) ^ ab.2 i))) := by
            ring

/-- General `ℕ`-weighted lowest homogeneous component extraction via rescaling
`t⁻¹ ^ m * r (scaleByNatWeight w t z)` as `t → 0⁺`: if `r` is a psh real polynomial on `ℂⁿ`
represented by `P : Poly (Fin n)` whose occurring monomials all have `w`-weight `≥ m`, then the
`w`-homogeneous component `P_m = MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m P` has
`totalDegree ≤ P.totalDegree`, is weighted homogeneous of weight `m`, defines a real polynomial
`r_m(z) = (Poly.toFn P_m z).re` on `ℂⁿ`, is plurisubharmonic (`IsPshOn Set.univ r_m`), and is the
pointwise limit of `t⁻¹ ^ m * r (scaleByNatWeight w t z)` as `t → 0⁺`. -/
theorem isPshOn_weightedHomogeneousComponent_of_le {n : ℕ} (w : Fin n → ℕ) (m : ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r)
    (hmin : ∀ α β : Fin n → ℕ, Poly.zcoeff P α β ≠ 0 → m ≤ natWt w α β) :
    let P_m : Poly (Fin n) := MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m P
    let r_m : Cn n → ℝ := fun z => (Poly.toFn P_m z).re
    P_m.totalDegree ≤ P.totalDegree ∧
      P_m.IsHomog (fun j => (w j : ℝ)) (m : ℝ) ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff P_m α β = if natWt w α β = m then Poly.zcoeff P α β else 0) ∧
      cplx r_m = Poly.toFn P_m ∧
      C84.IsPshOn Set.univ r_m ∧
      (∀ z : Cn n,
        Filter.Tendsto (fun t : ℝ => t⁻¹ ^ m * r (scaleByNatWeight w t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z))) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  dsimp only
  let P_m : Poly (Fin n) := MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m P
  let r_m : Cn n → ℝ := fun z => (Poly.toFn P_m z).re
  let P_t : ℝ → Poly (Fin n) := fun t => scalePolyNatWeight w m t P
  let r_t : ℝ → Cn n → ℝ := fun t z => t⁻¹ ^ m * r (scaleByNatWeight w t z)
  have hzcoeff_Pm : ∀ α β : Fin n → ℕ,
      Poly.zcoeff P_m α β = if natWt w α β = m then Poly.zcoeff P α β else 0 := by
    intro α β
    simp only [P_m, Poly.zcoeff, MvPolynomial.coeff_weightedHomogeneousComponent,
      fins_weight_biIdx_nat]
  have hhom : P_m.IsHomog (fun j => (w j : ℝ)) (m : ℝ) := by
    rw [Poly.isHomog_iff]
    intro α β hc
    rw [hzcoeff_Pm] at hc
    by_cases hwm : natWt w α β = m
    · rw [← hwm]
      simp [wt, natWt, Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
    · simp [hwm] at hc
  have hdeg_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (P_t t).totalDegree ≤ P.totalDegree :=
    Filter.Eventually.of_forall fun t => totalDegree_scalePolyNatWeight_le w m t P
  have hr_t_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), cplx (r_t t) = Poly.toFn (P_t t) := by
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
    funext z
    rw [toFn_scalePolyNatWeight w m ht hmin z, ← congrFun hr (scaleByNatWeight w t z)]
    simp [r_t, cplx]
  have hpsh_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), C84.IsPshOn Set.univ (r_t t) := by
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
    have hcomp : C84.IsPshOn Set.univ (fun z => r (scaleByNatWeight w t z)) :=
      isPshOn_univ_comp_linearMap hpsh (scaleByNatWeight w t)
    exact isPshOn_const_mul_of_pos (pow_pos (inv_pos.mpr ht) m) hcomp
  have hcoeff : ∀ α β : Fin n → ℕ,
      Filter.Tendsto (fun t : ℝ => Poly.zcoeff (P_t t) α β)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Poly.zcoeff P_m α β)) := by
    intro α β
    rw [hzcoeff_Pm α β]
    have hform : ∀ t : ℝ,
        Poly.zcoeff (P_t t) α β =
          ((t : ℂ) ^ (natWt w α β - m)) * Poly.zcoeff P α β := by
      intro t
      simpa [P_t, Poly.zcoeff, fins_weight_biIdx_nat] using
        coeff_scalePolyNatWeight w m t P (Poly.biIdx α β)
    simp_rw [hform]
    by_cases hc : Poly.zcoeff P α β = 0
    · simp [hc]
    · have hle : m ≤ natWt w α β := hmin α β hc
      by_cases heq : natWt w α β = m
      · simp [heq]
      · have hpos : natWt w α β - m ≠ 0 := by omega
        simp only [heq, ↓reduceIte]
        have hpow0 : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (natWt w α β - m))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
          have hc0 : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (natWt w α β - m))
              (nhds (0 : ℝ)) (nhds ((0 : ℂ) ^ (natWt w α β - m))) :=
            (Complex.continuous_ofReal.pow _).tendsto 0
          rw [zero_pow hpos] at hc0
          exact hc0.mono_left nhdsWithin_le_nhds
        simpa using hpow0.mul_const (Poly.zcoeff P α β)
  have hreal_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ z : Cn n, (Poly.toFn (P_t t) z).im = 0 :=
    hr_t_ev.mono fun t ht z => by
      have hz := congrFun ht z
      rw [← hz]
      simp [cplx]
  have hpsh_re_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn (P_t t) z).re) :=
    (hr_t_ev.and hpsh_ev).mono fun t ⟨ht_eq, ht_psh⟩ => by
      have hfn : (fun z : Cn n => (Poly.toFn (P_t t) z).re) = r_t t := by
        funext z
        simpa [cplx] using (congrArg Complex.re (congrFun ht_eq z)).symm
      rwa [hfn]
  obtain ⟨hdeg_Pm, hcplx_rm, hpsh_rm, _⟩ :=
    isPshOn_univ_re_of_tendsto_zcoeff hdeg_ev hreal_ev hcoeff hpsh_re_ev
  have htend_rm : ∀ z : Cn n,
      Filter.Tendsto (fun t : ℝ => r_t t z)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z)) := by
    intro z
    have htoFn := tendsto_toFn_of_tendsto_zcoeff hdeg_ev hcoeff z
    have hre_lim : Filter.Tendsto (fun t : ℝ => (Poly.toFn (P_t t) z).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z)) :=
      (Complex.continuous_re.tendsto _).comp htoFn
    refine hre_lim.congr' (hr_t_ev.mono fun t ht => ?_)
    simpa [cplx] using (congrArg Complex.re (congrFun ht z)).symm
  exact ⟨hdeg_Pm, hhom, hzcoeff_Pm, hcplx_rm, hpsh_rm, htend_rm⟩

/-- Additive lowest-weight decomposition: if `G = f + E` is plurisubharmonic on `ℂⁿ`, where `f` is
a real polynomial homogeneous of `ℕ`-weight `m` for `w` and `E` is a real polynomial all of whose
occurring monomials have strictly larger `w`-weight `> m`, then `f` itself is plurisubharmonic on
`ℂⁿ`. -/
theorem isPshOn_of_add_higher_natWeight {n : ℕ} (w : Fin n → ℕ) (m : ℕ)
    {G f E : Cn n → ℝ} {P_f P_E : Poly (Fin n)}
    (hf : cplx f = Poly.toFn P_f)
    (hE : cplx E = Poly.toFn P_E)
    (hG_eq : ∀ z : Cn n, G z = f z + E z)
    (hG_psh : C84.IsPshOn Set.univ G)
    (hf_hom : ∀ α β : Fin n → ℕ, Poly.zcoeff P_f α β ≠ 0 → natWt w α β = m)
    (hE_gt : ∀ α β : Fin n → ℕ, Poly.zcoeff P_E α β ≠ 0 → m < natWt w α β) :
    C84.IsPshOn Set.univ f := by
  have hG_poly : cplx G = Poly.toFn (P_f + P_E) := by
    funext z
    simp only [cplx, hG_eq z, Complex.ofReal_add, Poly.toFn, Poly.zeval_add]
    exact congrArg₂ (· + ·) (congrFun hf z) (congrFun hE z)
  have hmin : ∀ α β : Fin n → ℕ, Poly.zcoeff (P_f + P_E) α β ≠ 0 → m ≤ natWt w α β := by
    intro α β hc
    rw [Poly.zcoeff_add] at hc
    by_cases h1 : Poly.zcoeff P_f α β = 0
    · rw [h1, zero_add] at hc
      exact (hE_gt α β hc).le
    · exact (hf_hom α β h1).ge
  have hextract := isPshOn_weightedHomogeneousComponent_of_le w m hG_poly hG_psh hmin
  have hPm_eq : MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m (P_f + P_E) = P_f := by
    apply Poly.ext_coeff
    intro α β
    rw [hextract.2.2.1 α β, Poly.zcoeff_add]
    by_cases hwm : natWt w α β = m
    · simp only [hwm, ↓reduceIte]
      have hE0 : Poly.zcoeff P_E α β = 0 := by
        by_contra hne
        exact (hE_gt α β hne).ne' hwm
      rw [hE0, add_zero]
    · simp only [hwm, ↓reduceIte]
      by_contra hne
      exact hwm (hf_hom α β (Ne.symm hne))
  have hf_eq : (fun z : Cn n =>
      (Poly.toFn (MvPolynomial.weightedHomogeneousComponent (Sum.elim w w) m (P_f + P_E)) z).re) =
        f := by
    rw [hPm_eq]
    funext z
    simpa [cplx] using (congrArg Complex.re (congrFun hf z)).symm
  have hpsh_Pm := hextract.2.2.2.2.1
  rwa [hf_eq] at hpsh_Pm

/-- Single-coordinate homogeneous component of degree `m` in `(z_i, z̄_i)`. -/
noncomputable abbrev coordHomogPart {n : ℕ} (i : Fin n) (m : ℕ) (P : Poly (Fin n)) :
    Poly (Fin n) :=
  MvPolynomial.weightedHomogeneousComponent
    (Sum.elim (Pi.single i (1 : ℕ)) (Pi.single i (1 : ℕ))) m P

theorem natWt_single {n : ℕ} (i : Fin n) (α β : Fin n → ℕ) :
    natWt (Pi.single i 1) α β = α i + β i := by
  unfold natWt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Single-coordinate scaling `z ↦ (…, t z_i, …)` on `ℂⁿ`. -/
noncomputable abbrev scaleCoordSingle {n : ℕ} (i : Fin n) (t : ℝ) : Cn n →ₗ[ℂ] Cn n :=
  scaleByNatWeight (Pi.single i 1) t

@[simp] theorem scaleCoordSingle_apply_self {n : ℕ} (i : Fin n) (t : ℝ) (z : Cn n) :
    scaleCoordSingle i t z i = (t : ℂ) * z i := by
  simp [scaleCoordSingle]

@[simp] theorem scaleCoordSingle_apply_ne {n : ℕ} (i : Fin n) (t : ℝ) (z : Cn n)
    {j : Fin n} (hji : j ≠ i) :
    scaleCoordSingle i t z j = z j := by
  simp [scaleCoordSingle, Pi.single_eq_of_ne hji]

/-- Shifted single-coordinate lowest homogeneous component (`c84:aux:W3-scaling` Step 5):
given `r` psh on `ℂⁿ` with `cplx r = Poly.toFn P`, coordinate `i : Fin n`, base scalar `z₀ : ℂ`,
and degree `m` such that `q := Poly.shiftPoly (Pi.single i z₀) P` has no occurring monomials with
`α i + β i < m`, the `(z_i, z̄_i)`-degree-`m` part `q_m = coordHomogPart i m q` defines a psh real
polynomial `r_m` on `ℂⁿ` with `t⁻¹ ^ m * r (z₀ • Cn.e i + scaleCoordSingle i t z) → r_m z` as
`t → 0⁺`. -/
theorem isPshOn_shift_coordHomogPart {n : ℕ} (i : Fin n) (z₀ : ℂ) (m : ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r)
    (hmin : ∀ α β : Fin n → ℕ,
      Poly.zcoeff (Poly.shiftPoly (Pi.single i z₀) P) α β ≠ 0 → m ≤ α i + β i) :
    let q : Poly (Fin n) := Poly.shiftPoly (Pi.single i z₀) P
    let q_m : Poly (Fin n) := coordHomogPart i m q
    let r_m : Cn n → ℝ := fun z => (Poly.toFn q_m z).re
    q_m.totalDegree ≤ q.totalDegree ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff q_m α β = if α i + β i = m then Poly.zcoeff q α β else 0) ∧
      cplx r_m = Poly.toFn q_m ∧
      C84.IsPshOn Set.univ r_m ∧
      (∀ z : Cn n,
        Filter.Tendsto (fun t : ℝ => t⁻¹ ^ m * r (z₀ • Cn.e i + scaleCoordSingle i t z))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (r_m z))) := by
  dsimp only
  let r_shift : Cn n → ℝ := fun w => r (w + z₀ • Cn.e i)
  have hshift_hol : Differentiable ℂ (fun w : Cn n => w + z₀ • Cn.e i) :=
    differentiable_id.add (differentiable_const _)
  have hpsh_shift : C84.IsPshOn Set.univ r_shift :=
    isPshOn_univ_comp_differentiable hshift_hol hpsh
  have hvec : ∀ j : Fin n, (z₀ • (Cn.e i : Cn n)) j = (Pi.single i z₀ : Fin n → ℂ) j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [Cn.e]
    · simp [Cn.e, hji]
  have hr_shift : cplx r_shift = Poly.toFn (Poly.shiftPoly (Pi.single i z₀) P) := by
    funext w
    have h1 := Poly.toFn_shiftPoly (z₀ • Cn.e i) w P
    have hfun : (fun j : Fin n => (z₀ • (Cn.e i : Cn n)) j) = (Pi.single i z₀ : Fin n → ℂ) :=
      funext hvec
    rw [hfun] at h1
    rw [h1]
    exact congrFun hr (w + z₀ • Cn.e i)
  have hmin' : ∀ α β : Fin n → ℕ,
      Poly.zcoeff (Poly.shiftPoly (Pi.single i z₀) P) α β ≠ 0 →
        m ≤ natWt (Pi.single i 1) α β := by
    intro α β hc
    rw [natWt_single]
    exact hmin α β hc
  obtain ⟨hdeg, _, hzcoeff, hcplx, hpsh_m, htend⟩ :=
    isPshOn_weightedHomogeneousComponent_of_le (Pi.single i 1) m hr_shift hpsh_shift hmin'
  refine ⟨hdeg, fun α β => by simpa [natWt_single] using hzcoeff α β, hcplx, hpsh_m, fun z => ?_⟩
  simpa [r_shift, add_comm] using htend z

/-- Quadratic `|u|² c(θ)` extraction on `ℂ²` (`c84:aux:W3-rank-R` Step 5 → `c84:aux:W3-Re-theta`):
if `G(u, θ) = c(θ) |u|² + E(u, θ)` (`z 0 = u`, `z 1 = θ`) is plurisubharmonic on `ℂ²`, where
`c : ℂ → ℝ` is a real polynomial in `(θ, θ̄)` and `E` is a real polynomial all of whose occurring
monomials have `(u, ū)`-degree `α 0 + β 0 ≥ 3`, then `(u, θ) ↦ c(θ) |u|²` is plurisubharmonic on
`ℂ²`. -/
theorem isPshOn_fin2_quad_of_higher_deg
    {G E : Cn 2 → ℝ} {c : ℂ → ℝ} {P_E : Poly (Fin 2)}
    (hc_poly : ∃ p : Poly (Fin 1), ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p (fun _ => θ))
    (hE_poly : cplx E = Poly.toFn P_E)
    (hE_deg : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E α β ≠ 0 → 3 ≤ α 0 + β 0)
    (hG_eq : ∀ z : Cn 2, G z = c (z 1) * ‖z 0‖ ^ 2 + E z)
    (hG_psh : C84.IsPshOn Set.univ G) :
    C84.IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) := by
  obtain ⟨p, hp⟩ := hc_poly
  let φ : Fin 1 ⊕ Fin 1 → Fin 2 ⊕ Fin 2 :=
    Sum.elim (fun _ => Sum.inl 1) (fun _ => Sum.inr 1)
  let p1 : Poly (Fin 2) := MvPolynomial.rename φ p
  let P_f : Poly (Fin 2) := p1 * Poly.z 0 * Poly.zbar 0
  have hp1_eval : ∀ z : Cn 2, Poly.toFn p1 z = (c (z 1) : ℂ) := by
    intro z
    rw [hp (z 1)]
    simp only [p1, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
    apply congrArg (fun f => MvPolynomial.eval f p)
    funext s
    cases s <;> rfl
  have hf_poly : cplx (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) = Poly.toFn P_f := by
    funext z
    have hnorm : ((‖z 0‖ ^ 2 : ℝ) : ℂ) = z 0 * conj (z 0) :=
      ((Complex.mul_conj (z 0)).trans (by rw [Complex.normSq_eq_norm_sq])).symm
    simp only [cplx, Complex.ofReal_mul, hnorm, P_f, Poly.toFn, Poly.zeval_mul,
      Poly.zeval_z, Poly.zeval_zbar]
    have h1 := hp1_eval z
    simp only [Poly.toFn] at h1
    rw [h1]
    ring
  have hp1_indep : ∀ (z : Cn 2) (w : ℂ), Poly.toFn p1 (z + w • Cn.e 0) = Poly.toFn p1 z := by
    intro z w
    rw [hp1_eval, hp1_eval]
    have h1 : (z + w • (Cn.e 0 : Cn 2)) 1 = z 1 := by simp [Cn.e]
    rw [h1]
  have hp1_deg0 : ∀ d ∈ p1.support, d (Sum.inl 0) = 0 ∧ d (Sum.inr 0) = 0 := by
    intro d hd
    let α' : Fin 2 → ℕ := fun j => d (Sum.inl j)
    let β' : Fin 2 → ℕ := fun j => d (Sum.inr j)
    have hd_eq : Poly.biIdx α' β' = d := Poly.biIdx_surj d
    have hne : Poly.zcoeff p1 α' β' ≠ 0 := by
      rw [Poly.zcoeff, hd_eq]
      exact MvPolynomial.mem_support_iff.mp hd
    exact Poly.zcoeff_eq_zero_of_toFn_indep hp1_indep hne
  have hf_hom : ∀ α β : Fin 2 → ℕ,
      Poly.zcoeff P_f α β ≠ 0 → natWt (Pi.single (0 : Fin 2) 1) α β = 2 := by
    intro α β hc
    rw [natWt_single]
    have hPf_eq : P_f = p1 * MvPolynomial.monomial
        (Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr (0 : Fin 2)) 1) 1 := by
      simp only [P_f, Poly.z, Poly.zbar, mul_assoc]
      congr 1
      have hX1 : (MvPolynomial.X (Sum.inl (0 : Fin 2)) : Poly (Fin 2)) =
          MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 1) 1 := by
        apply MvPolynomial.ext
        intro d
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]
      have hX2 : (MvPolynomial.X (Sum.inr (0 : Fin 2)) : Poly (Fin 2)) =
          MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1) 1 := by
        apply MvPolynomial.ext
        intro d
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]
      rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hPf_eq] at hc
    simp only [Poly.zcoeff, MvPolynomial.coeff_mul_monomial'] at hc
    split_ifs at hc with hle
    · have hc' : p1.coeff (Poly.biIdx α β -
          (Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr (0 : Fin 2)) 1)) ≠ 0 :=
        left_ne_zero_of_mul hc
      have hd_mem := MvPolynomial.mem_support_iff.mpr hc'
      obtain ⟨h0l, h0r⟩ := hp1_deg0 _ hd_mem
      have hl_le : 1 ≤ α 0 := by
        simpa [Poly.biIdx_inl] using hle (Sum.inl 0)
      have hr_le : 1 ≤ β 0 := by
        simpa [Poly.biIdx_inr] using hle (Sum.inr 0)
      have hl_sub : α 0 - 1 = 0 := by
        simpa [Poly.biIdx_inl] using h0l
      have hr_sub : β 0 - 1 = 0 := by
        simpa [Poly.biIdx_inr] using h0r
      omega
    · exact absurd rfl hc
  refine isPshOn_of_add_higher_natWeight (Pi.single (0 : Fin 2) 1) 2
    hf_poly hE_poly hG_eq hG_psh hf_hom fun α β hc => ?_
  rw [natWt_single]
  exact hE_deg α β hc

/-- Equivalence between `IsPshParam r` on `ℂ¹ × ℂ¹` and `IsPshOn Set.univ` on `ℂ²`
(bridging `c84:aux:W3-scaling` on `Cn 1 × Cn 1` with `c84:aux:W3-hessians` on `Cn 2`). -/
theorem isPshParam_fin1_iff_isPshOn_fin2 {r : Cn 1 × Cn 1 → ℝ} :
    C84.IsPshParam r ↔
      C84.IsPshOn Set.univ (fun z : Cn 2 => r (Cn.mk fun _ => z 0, Cn.mk fun _ => z 1)) := by
  unfold C84.IsPshParam
  have hfn : (r ∘ (paramEquiv (n := 1) (N := 1)).symm) =
      fun z : Cn 2 => r (Cn.mk fun _ => z 0, Cn.mk fun _ => z 1) := by
    funext z
    simp only [Function.comp_apply]
    congr 1
    ext i
    · rw [Subsingleton.elim i 0]; rfl
    · rw [Subsingleton.elim i 0]; rfl
  rw [hfn]

end PowerSumsAndScaling

end Catlin.Standard.Psh

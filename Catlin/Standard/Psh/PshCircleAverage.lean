import Mathlib
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W2a.ParamFamily
import Catlin.DF78.W3b.NullSpace
import Catlin.Standard.Polynomials.PolyIdentity
import Catlin.Standard.Polynomials.HarmonicHomogeneous
import Catlin.Standard.Algebra.CompactnessNorms
import Catlin.Standard.Psh.PshHessian
import Catlin.Standard.Psh.PshHolomorphicPullback
import Catlin.Standard.Psh.PshLimit

/-!
# Catlin.Standard.Psh.PshCircleAverage

Circle averaging of plurisubharmonic polynomials on `ℂⁿ` and on parameter spaces `ℂᵏ × ℂˡ`
(`found:psh-circle-average` shared engine):

* **Unit-circle Fourier orthogonality (`[0, 2π]`):**
  `(2π)⁻¹ ∫_{0..2π} exp(i m φ) dφ = 1` if `m = 0` and `0` otherwise (`circle_average_exp_int`).
* **Weighted circle action & polynomial circle averaging on `ℂⁿ` (`w : Fin n → ℕ`):**
  For `circleActByWeight w φ z_j = exp(i w_j φ) z_j`, `circleAvgByWeight w r` is represented by
  `circleAvgPolyByWeight w P`, which filters monomials of `P` by matching weighted holomorphic and
  antiholomorphic degrees (`holNatWt w α = holNatWt w β`), preserves `totalDegree ≤` and `IsHomog`,
  commutes complex Hessians with `(2π)⁻¹ ∫_{0..2π}`, and preserves `Catlin.C84.IsPshOn Set.univ`
  and `CConvexGromov.IsContinuousPSH Set.univ` via `posSemidef_intervalIntegral`.
* **Parameter-space (`ℂᵏ × ℂˡ`), full `ℂⁿ`, and single-coordinate specializations:**
  `isPshParam_circleAvgParam` (keeping `midxAbs α = midxAbs β`), `isPshOn_circleAvgCn`, and
  `isPshOn_circleAvgCoord` (keeping `α i = β i`).
* **Downstream `W3c` adapters:**
  * `isPshOn_fin2_quad_of_vanish_coord0`: circle averaging + quadratic extraction
    `(u, θ) ↦ c(θ)|u|²` on `ℂ²` for `c84:aux:W3-rank-R` Step 5.
  * `circle_average_homog_real`, `even_and_diag_zcoeff_pos_of_homog_laplacian_nonneg`, and
    `isPshOn_fin2_im_pow_mul_norm_pow_of_homog`: homogeneous planar circle averages, positivity of
    `c_{m/2, m/2}` under `Δg ≥ 0`, `Δg ≠ 0`, and Step 9 circle averaging of `(Im θ)^l g(ζ)` for
    `c84:aux:W3-scaling`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Standard.Psh

/-! ## 1. Unit-Circle Fourier Phase Integrals -/

section CircleFourier

/-- Standard unit-circle phase `φ ↦ exp(i φ)`. -/
noncomputable def circleExp (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ : ℂ))

theorem circleExp_eq_exp_mul_I (φ : ℝ) :
    circleExp φ = Complex.exp ((φ : ℂ) * Complex.I) := by
  simp [circleExp, mul_comm]

theorem continuous_circleExp : Continuous circleExp := by
  unfold circleExp
  fun_prop

@[simp] theorem circleExp_zero : circleExp 0 = 1 := by
  simp [circleExp]

@[simp] theorem circleExp_two_pi : circleExp (2 * Real.pi) = 1 := by
  rw [circleExp_eq_exp_mul_I]
  push_cast
  exact Complex.exp_two_pi_mul_I

@[simp] theorem norm_circleExp (φ : ℝ) : ‖circleExp φ‖ = 1 := by
  rw [circleExp_eq_exp_mul_I]
  exact Complex.norm_exp_ofReal_mul_I φ

theorem conj_circleExp (φ : ℝ) :
    conj (circleExp φ) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
  simp [circleExp, ← Complex.exp_conj]

/-- Product of holomorphic and antiholomorphic powers of `circleExp φ`. -/
theorem circleExp_pow_mul_conj_pow (a b : ℕ) (φ : ℝ) :
    circleExp φ ^ a * conj (circleExp φ) ^ b =
      Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
  rw [conj_circleExp, circleExp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Normalized `[0, 2π]` integral of an integer Fourier mode `φ ↦ exp(i m φ)`. -/
theorem circle_average_exp_int (m : ℤ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    exact inv_mul_cancel₀ h2pi
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun φ => c⁻¹ * Complex.exp (c * (φ : ℂ))
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (c * (φ : ℂ))) φ := by
      intro φ _
      have hd1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) φ :=
        (hasDerivAt_id φ).ofReal_comp.const_mul c
      have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (φ : ℂ)) * (c * 1)) φ := hd1.cexp
      have hd3 : HasDerivAt F (c⁻¹ * (Complex.exp (c * (φ : ℂ)) * (c * 1))) φ :=
        hd2.const_mul c⁻¹
      have hsimp : c⁻¹ * (Complex.exp (c * (φ : ℂ)) * (c * 1)) = Complex.exp (c * (φ : ℂ)) := by
        rw [mul_one, mul_comm (Complex.exp _), inv_mul_cancel_left₀ hc]
      rwa [hsimp] at hd3
    have hint : IntervalIntegrable (fun φ : ℝ => Complex.exp (c * (φ : ℂ)))
        volume (0 : ℝ) (2 * Real.pi) :=
      (by fun_prop : Continuous fun φ : ℝ => Complex.exp (c * (φ : ℂ))).intervalIntegrable _ _
    have hfn : (fun φ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
        fun φ : ℝ => Complex.exp (c * (φ : ℂ)) := rfl
    rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : c * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]
        ring
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    dsimp [F]
    push_cast
    rw [hexp2pi]
    simp

/-- Normalized `[0, 2π]` integral of `e^{i a φ} e^{-i b φ}`. -/
theorem circle_average_circleExp_pow_mul_conj_pow (a b : ℕ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), circleExp φ ^ a * conj (circleExp φ) ^ b) =
      if a = b then 1 else 0 := by
  simp_rw [circleExp_pow_mul_conj_pow]
  rw [circle_average_exp_int]
  have hiff : ((a : ℤ) - (b : ℤ) = 0) ↔ a = b := by omega
  simp [hiff]

end CircleFourier

/-! ## 2. Weighted Circle Action & Polynomial Circle Averaging on `ℂⁿ` -/

section WeightedCircleAverage

/-- Weighted holomorphic multi-index degree `∑_j w_j α_j`. -/
def holNatWt {n : ℕ} (w : Fin n → ℕ) (α : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, w j * α j

@[simp] theorem holNatWt_ones {n : ℕ} (α : Fin n → ℕ) :
    holNatWt (fun _ => 1) α = midxAbs α := by
  simp [holNatWt, midxAbs]

@[simp] theorem holNatWt_single {n : ℕ} (i : Fin n) (α : Fin n → ℕ) :
    holNatWt (Pi.single i 1) α = α i := by
  unfold holNatWt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem holNatWt_add_single {n : ℕ} (w : Fin n → ℕ) (α : Fin n → ℕ) (a : Fin n) :
    holNatWt w (α + Pi.single a 1) = holNatWt w α + w a := by
  simp only [holNatWt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    simp [Pi.single_eq_of_ne hja]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- `ℂ`-linear weighted circle rotation `z_j ↦ exp(i w_j φ) z_j` on `ℂⁿ`. -/
noncomputable def circleActByWeight {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun z := Cn.mk fun j => Complex.exp (Complex.I * (w j : ℂ) * (φ : ℂ)) * z j
  map_add' u v := by
    apply Cn.ext; intro j
    simp only [Cn.mk, PiLp.add_apply, mul_add]
  map_smul' c u := by
    apply Cn.ext; intro j
    simp only [Cn.mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem circleActByWeight_apply {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (z : Cn n) (j : Fin n) :
    circleActByWeight w φ z j = Complex.exp (Complex.I * (w j : ℂ) * (φ : ℂ)) * z j := rfl

theorem continuous_circleActByWeight {n : ℕ} (w : Fin n → ℕ) (z : Cn n) :
    Continuous (fun φ : ℝ => circleActByWeight w φ z) := by
  have hsum : (fun φ : ℝ => circleActByWeight w φ z) =
      fun φ : ℝ => ∑ j : Fin n,
        (Complex.exp (Complex.I * (w j : ℂ) * (φ : ℂ)) * z j) • (Cn.e j : Cn n) := by
    funext φ
    exact Cn.eq_sum_smul_e (circleActByWeight w φ z)
  rw [hsum]
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have hc : Continuous (fun φ : ℝ => Complex.exp (Complex.I * (w j : ℂ) * (φ : ℂ)) * z j) := by
    fun_prop
  exact hc.smul continuous_const

/-- Real circle average `(2π)⁻¹ ∫_{0..2π} r(circleActByWeight w φ z) dφ` on `ℂⁿ`. -/
noncomputable def circleAvgByWeight {n : ℕ} (w : Fin n → ℕ) (r : Cn n → ℝ) (z : Cn n) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), r (circleActByWeight w φ z)

/-- Formal circle-averaged polynomial keeping monomials with `holNatWt w α = holNatWt w β`. -/
noncomputable def circleAvgPolyByWeight {n : ℕ} (w : Fin n → ℕ) (P : Poly (Fin n)) :
    Poly (Fin n) :=
  ∑ d ∈ P.support,
    if holNatWt w (fun j => d (Sum.inl j)) = holNatWt w (fun j => d (Sum.inr j)) then
      MvPolynomial.monomial d (P.coeff d)
    else 0

theorem coeff_circleAvgPolyByWeight {n : ℕ} (w : Fin n → ℕ) (P : Poly (Fin n))
    (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    (circleAvgPolyByWeight w P).coeff d =
      if holNatWt w (fun j => d (Sum.inl j)) = holNatWt w (fun j => d (Sum.inr j)) then
        P.coeff d
      else 0 := by
  classical
  simp only [circleAvgPolyByWeight, MvPolynomial.coeff_sum]
  have hterm : ∀ x ∈ P.support,
      (if holNatWt w (fun j => x (Sum.inl j)) = holNatWt w (fun j => x (Sum.inr j)) then
        MvPolynomial.monomial x (P.coeff x) else 0).coeff d =
      if x = d then
        (if holNatWt w (fun j => d (Sum.inl j)) = holNatWt w (fun j => d (Sum.inr j)) then
          P.coeff d else 0)
      else 0 := by
    intro x _
    by_cases hx : x = d
    · subst hx
      by_cases hwt : holNatWt w (fun j => x (Sum.inl j)) = holNatWt w (fun j => x (Sum.inr j))
      · simp [hwt, MvPolynomial.coeff_monomial]
      · simp [hwt]
    · split_ifs with hwt
      · simp [MvPolynomial.coeff_monomial, hx]
      · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hd : d ∈ P.support
  · simp [hd]
  · have hp0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hd, hp0]

@[simp] theorem zcoeff_circleAvgPolyByWeight {n : ℕ} (w : Fin n → ℕ) (P : Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (circleAvgPolyByWeight w P) α β =
      if holNatWt w α = holNatWt w β then Poly.zcoeff P α β else 0 := by
  change (circleAvgPolyByWeight w P).coeff (Poly.biIdx α β) = _
  rw [coeff_circleAvgPolyByWeight]
  rfl

theorem totalDegree_circleAvgPolyByWeight_le {n : ℕ} (w : Fin n → ℕ) (P : Poly (Fin n)) :
    (circleAvgPolyByWeight w P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  intro d hd
  have hne : (circleAvgPolyByWeight w P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_circleAvgPolyByWeight] at hne
  split_ifs at hne with hwt
  · exact MvPolynomial.mem_support_iff.mpr hne
  · exact absurd rfl hne

theorem isHomog_circleAvgPolyByWeight {n : ℕ} (w : Fin n → ℕ) {μ : Fin n → ℝ} {t : ℝ}
    {P : Poly (Fin n)} (hP : P.IsHomog μ t) :
    (circleAvgPolyByWeight w P).IsHomog μ t := by
  rw [Poly.isHomog_iff] at hP ⊢
  intro α β hc
  rw [zcoeff_circleAvgPolyByWeight] at hc
  split_ifs at hc with hwt
  · exact hP α β hc
  · exact absurd rfl hc

private noncomputable def rotPolyByWeight {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (P : Poly (Fin n)) :
    Poly (Fin n) :=
  ∑ d ∈ P.support,
    MvPolynomial.monomial d
      (Complex.exp
        (Complex.I *
          (((holNatWt w (fun j => d (Sum.inl j)) : ℤ) -
            (holNatWt w (fun j => d (Sum.inr j)) : ℤ) : ℤ) : ℂ) *
          (φ : ℂ)) *
        P.coeff d)

private theorem coeff_rotPolyByWeight {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (P : Poly (Fin n))
    (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    (rotPolyByWeight w φ P).coeff d =
      Complex.exp
        (Complex.I *
          (((holNatWt w (fun j => d (Sum.inl j)) : ℤ) -
            (holNatWt w (fun j => d (Sum.inr j)) : ℤ) : ℤ) : ℂ) *
          (φ : ℂ)) *
        P.coeff d := by
  classical
  simp only [rotPolyByWeight, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : d ∈ P.support
  · simp [hd]
  · have hp0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hd, hp0]

private theorem zcoeff_rotPolyByWeight {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (P : Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (rotPolyByWeight w φ P) α β =
      Complex.exp (Complex.I * (((holNatWt w α : ℤ) - (holNatWt w β : ℤ) : ℤ) : ℂ) * (φ : ℂ)) *
        Poly.zcoeff P α β :=
  coeff_rotPolyByWeight w φ P (Poly.biIdx α β)

private theorem totalDegree_rotPolyByWeight_le {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (P : Poly (Fin n)) :
    (rotPolyByWeight w φ P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  intro d hd
  have hne : (rotPolyByWeight w φ P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_rotPolyByWeight] at hne
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)

private theorem toFn_rotPolyByWeight {n : ℕ} (w : Fin n → ℕ) (φ : ℝ) (P : Poly (Fin n))
    (z : Cn n) :
    Poly.toFn (rotPolyByWeight w φ P) z = Poly.toFn P (circleActByWeight w φ z) := by
  let dmax : ℕ := P.totalDegree
  have hdeg_rot : (rotPolyByWeight w φ P).totalDegree ≤ dmax :=
    totalDegree_rotPolyByWeight_le w φ P
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe hdeg_rot z,
    Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl dmax) (circleActByWeight w φ z)]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [zcoeff_rotPolyByWeight]
  have hprod1 :
      (∏ i : Fin n, (circleActByWeight w φ z i) ^ ab.1 i) =
        Complex.exp (Complex.I * (holNatWt w ab.1 : ℂ) * (φ : ℂ)) *
          ∏ i : Fin n, z i ^ ab.1 i := by
    simp only [circleActByWeight_apply, mul_pow, Finset.prod_mul_distrib]
    congr 1
    have hpow : ∀ i : Fin n,
        Complex.exp (Complex.I * (w i : ℂ) * (φ : ℂ)) ^ ab.1 i =
          Complex.exp (Complex.I * ((w i * ab.1 i : ℕ) : ℂ) * (φ : ℂ)) := by
      intro i
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow, ← Complex.exp_sum]
    congr 1
    simp only [holNatWt, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  have hprod2 :
      (∏ i : Fin n, conj (circleActByWeight w φ z i) ^ ab.2 i) =
        Complex.exp (-(Complex.I * (holNatWt w ab.2 : ℂ) * (φ : ℂ))) *
          ∏ i : Fin n, conj (z i) ^ ab.2 i := by
    have hconj : ∀ i : Fin n,
        conj (Complex.exp (Complex.I * (w i : ℂ) * (φ : ℂ)) * z i) =
          Complex.exp (-(Complex.I * (w i : ℂ) * (φ : ℂ))) * conj (z i) := by
      intro i
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp
    simp_rw [circleActByWeight_apply, hconj, mul_pow, Finset.prod_mul_distrib]
    congr 1
    have hpow : ∀ i : Fin n,
        Complex.exp (-(Complex.I * (w i : ℂ) * (φ : ℂ))) ^ ab.2 i =
          Complex.exp (-(Complex.I * ((w i * ab.2 i : ℕ) : ℂ) * (φ : ℂ))) := by
      intro i
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow, ← Complex.exp_sum]
    congr 1
    simp only [holNatWt, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hprod1, hprod2]
  have hexp :
      Complex.exp (Complex.I * (holNatWt w ab.1 : ℂ) * (φ : ℂ)) *
          Complex.exp (-(Complex.I * (holNatWt w ab.2 : ℂ) * (φ : ℂ))) =
        Complex.exp
          (Complex.I * (((holNatWt w ab.1 : ℤ) - (holNatWt w ab.2 : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Complex.exp
        (Complex.I * (((holNatWt w ab.1 : ℤ) - (holNatWt w ab.2 : ℤ) : ℤ) : ℂ) * (φ : ℂ)) *
        Poly.zcoeff P ab.1 ab.2) *
        ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i)
      = Poly.zcoeff P ab.1 ab.2 *
          (Complex.exp (Complex.I * (holNatWt w ab.1 : ℂ) * (φ : ℂ)) *
            Complex.exp (-(Complex.I * (holNatWt w ab.2 : ℂ) * (φ : ℂ)))) *
          ((∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i) := by
          rw [hexp]; ring
    _ = Poly.zcoeff P ab.1 ab.2 *
          ((Complex.exp (Complex.I * (holNatWt w ab.1 : ℂ) * (φ : ℂ)) *
              ∏ i : Fin n, z i ^ ab.1 i) *
            (Complex.exp (-(Complex.I * (holNatWt w ab.2 : ℂ) * (φ : ℂ))) *
              ∏ i : Fin n, conj (z i) ^ ab.2 i)) := by ring

/-- Shared finite-dimensional Fourier averaging lemma for any bounded-degree polynomial family
`Q_φ` whose `(α, β)`-coefficients evolve by integer Fourier modes `exp(i m(α, β) φ) * c(α, β)`. -/
private theorem circle_average_toFn_of_phase_family {n d : ℕ}
    {Q_fam : ℝ → Poly (Fin n)} {Q_avg : Poly (Fin n)}
    (m : (Fin n → ℕ) → (Fin n → ℕ) → ℤ)
    (c : (Fin n → ℕ) → (Fin n → ℕ) → ℂ)
    (hdeg_fam : ∀ φ : ℝ, (Q_fam φ).totalDegree ≤ d)
    (hdeg_avg : Q_avg.totalDegree ≤ d)
    (hcoeff_fam : ∀ (φ : ℝ) (α β : Fin n → ℕ),
      Poly.zcoeff (Q_fam φ) α β =
        Complex.exp (Complex.I * (m α β : ℂ) * (φ : ℂ)) * c α β)
    (hcoeff_avg : ∀ α β : Fin n → ℕ,
      Poly.zcoeff Q_avg α β = if m α β = 0 then c α β else 0)
    (z : Cn n) :
    IntervalIntegrable (fun φ : ℝ => Poly.toFn (Q_fam φ) z) volume (0 : ℝ) (2 * Real.pi) ∧
      ((2 * Real.pi)⁻¹ : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), Poly.toFn (Q_fam φ) z) =
        Poly.toFn Q_avg z := by
  let monoVal : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun ab =>
    (∏ i : Fin n, z i ^ ab.1 i) * ∏ i : Fin n, conj (z i) ^ ab.2 i
  have hexpand : ∀ φ : ℝ,
      Poly.toFn (Q_fam φ) z =
        ∑ ab ∈ Standard.Calculus.biMidxLe n d,
          (c ab.1 ab.2 * monoVal ab) *
            Complex.exp (Complex.I * (m ab.1 ab.2 : ℂ) * (φ : ℂ)) := by
    intro φ
    rw [Standard.Algebra.toFn_eq_sum_biMidxLe (hdeg_fam φ) z]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [hcoeff_fam φ ab.1 ab.2]
    dsimp [monoVal]
    ring
  have hcont : Continuous (fun φ : ℝ => Poly.toFn (Q_fam φ) z) := by
    simp_rw [hexpand]
    refine continuous_finsetSum _ fun ab _ => ?_
    fun_prop
  have hint : IntervalIntegrable (fun φ : ℝ => Poly.toFn (Q_fam φ) z)
      volume (0 : ℝ) (2 * Real.pi) := hcont.intervalIntegrable _ _
  refine ⟨hint, ?_⟩
  simp_rw [hexpand]
  have hterm_int : ∀ ab ∈ Standard.Calculus.biMidxLe n d,
      IntervalIntegrable
        (fun φ : ℝ =>
          (c ab.1 ab.2 * monoVal ab) *
            Complex.exp (Complex.I * (m ab.1 ab.2 : ℂ) * (φ : ℂ)))
        volume (0 : ℝ) (2 * Real.pi) := by
    intro ab _
    exact (by fun_prop : Continuous fun φ : ℝ =>
      (c ab.1 ab.2 * monoVal ab) *
        Complex.exp (Complex.I * (m ab.1 ab.2 : ℂ) * (φ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hterm_int, Finset.mul_sum,
    Standard.Algebra.toFn_eq_sum_biMidxLe hdeg_avg z]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [intervalIntegral.integral_const_mul, hcoeff_avg ab.1 ab.2]
  have hmul :
      ((2 * Real.pi)⁻¹ : ℂ) *
          ((c ab.1 ab.2 * monoVal ab) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (m ab.1 ab.2 : ℂ) * (φ : ℂ))) =
        (c ab.1 ab.2 * monoVal ab) *
          (((2 * Real.pi)⁻¹ : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (m ab.1 ab.2 : ℂ) * (φ : ℂ))) := by ring
  rw [hmul, circle_average_exp_int]
  split_ifs <;> simp [monoVal]

/-- Polynomial evaluation identity for weighted circle averages on `ℂⁿ`. -/
theorem circle_average_toFn_byWeight {n : ℕ} (w : Fin n → ℕ) (P : Poly (Fin n)) (z : Cn n) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Poly.toFn P (circleActByWeight w φ z)) =
      Poly.toFn (circleAvgPolyByWeight w P) z := by
  simp_rw [← toFn_rotPolyByWeight w _ P z]
  refine (circle_average_toFn_of_phase_family
    (Q_fam := fun φ => rotPolyByWeight w φ P)
    (Q_avg := circleAvgPolyByWeight w P)
    (fun α β => (holNatWt w α : ℤ) - (holNatWt w β : ℤ))
    (fun α β => Poly.zcoeff P α β)
    (fun φ => totalDegree_rotPolyByWeight_le w φ P)
    (totalDegree_circleAvgPolyByWeight_le w P)
    (fun φ α β => zcoeff_rotPolyByWeight w φ P α β)
    (fun α β => ?_)
    z).2
  rw [zcoeff_circleAvgPolyByWeight]
  have hiff : ((holNatWt w α : ℤ) - (holNatWt w β : ℤ) = 0) ↔ holNatWt w α = holNatWt w β := by
    omega
  simp [hiff]

/-- If `r : Cn n → ℝ` is represented by `P : Poly (Fin n)`, then `circleAvgByWeight w r` is
represented by `circleAvgPolyByWeight w P`. -/
theorem cplx_circleAvgByWeight_eq_toFn {n : ℕ} (w : Fin n → ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)} (hr : cplx r = Poly.toFn P) :
    cplx (circleAvgByWeight w r) = Poly.toFn (circleAvgPolyByWeight w P) ∧
      ∀ z : Cn n, circleAvgByWeight w r z = (Poly.toFn (circleAvgPolyByWeight w P) z).re := by
  have hr_cont : Continuous r := (contDiff_of_cplx_eq_toFn (k := ∞) hr).continuous
  have hcplx : cplx (circleAvgByWeight w r) = Poly.toFn (circleAvgPolyByWeight w P) := by
    funext z
    have hint_real : IntervalIntegrable (fun φ : ℝ => r (circleActByWeight w φ z))
        volume (0 : ℝ) (2 * Real.pi) :=
      (hr_cont.comp (continuous_circleActByWeight w z)).intervalIntegrable _ _
    have hcomm :
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), r (circleActByWeight w φ z) : ℝ) : ℂ) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (r (circleActByWeight w φ z) : ℂ) := by
      simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real).symm
    have hfn : (fun φ : ℝ => (r (circleActByWeight w φ z) : ℂ)) =
        fun φ : ℝ => Poly.toFn P (circleActByWeight w φ z) := by
      funext φ
      exact congrFun hr (circleActByWeight w φ z)
    change (((2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), r (circleActByWeight w φ z) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_inv, hcomm, hfn]
    simpa using circle_average_toFn_byWeight w P z
  refine ⟨hcplx, fun z => ?_⟩
  simpa [cplx] using congrArg Complex.re (congrFun hcplx z)

/-- Differentiation under the integral sign for complex Hessians of polynomials under weighted
circle averaging on `ℂⁿ`. -/
theorem complexHessian_circleAvgByWeight {n : ℕ} (w : Fin n → ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)} (hr : cplx r = Poly.toFn P)
    (z : Cn n) (a b : Fin n) :
    IntervalIntegrable
        (fun φ : ℝ => DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z a b)
        volume (0 : ℝ) (2 * Real.pi) ∧
      DF78.complexHessian (circleAvgByWeight w r) z a b =
        ((2 * Real.pi)⁻¹ : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z a b := by
  have hcplx_avg : cplx (circleAvgByWeight w r) = Poly.toFn (circleAvgPolyByWeight w P) :=
    (cplx_circleAvgByWeight_eq_toFn w hr).1
  have hcplx_rot : ∀ φ : ℝ,
      cplx (fun y : Cn n => r (circleActByWeight w φ y)) = Poly.toFn (rotPolyByWeight w φ P) := by
    intro φ
    funext y
    rw [toFn_rotPolyByWeight, ← congrFun hr (circleActByWeight w φ y)]
  let Q_fam : ℝ → Poly (Fin n) :=
    fun φ => Poly.pderivZ a (Poly.pderivZbar b (rotPolyByWeight w φ P))
  let Q_avg : Poly (Fin n) :=
    Poly.pderivZ a (Poly.pderivZbar b (circleAvgPolyByWeight w P))
  have hhess_fam : ∀ φ : ℝ,
      DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z a b =
        Poly.toFn (Q_fam φ) z := by
    intro φ
    rw [DF78.complexHessian_apply, hcplx_rot φ, Poly.dzbar_toFn, Poly.dz_toFn]
  have hhess_avg :
      DF78.complexHessian (circleAvgByWeight w r) z a b = Poly.toFn Q_avg z := by
    rw [DF78.complexHessian_apply, hcplx_avg, Poly.dzbar_toFn, Poly.dz_toFn]
  simp_rw [hhess_fam, hhess_avg]
  have hphase := circle_average_toFn_of_phase_family
    (Q_fam := Q_fam) (Q_avg := Q_avg) (d := P.totalDegree)
    (fun α β =>
      (holNatWt w (α + Pi.single a 1) : ℤ) - (holNatWt w (β + Pi.single b 1) : ℤ))
    (fun α β =>
      Poly.zcoeff P (α + Pi.single a 1) (β + Pi.single b 1) *
        ((β b : ℂ) + 1) * ((α a : ℂ) + 1))
    (fun φ => (totalDegree_pderiv_le _ _).trans
      ((totalDegree_pderiv_le _ _).trans (totalDegree_rotPolyByWeight_le w φ P)))
    ((totalDegree_pderiv_le _ _).trans
      ((totalDegree_pderiv_le _ _).trans (totalDegree_circleAvgPolyByWeight_le w P)))
    (fun φ α β => by
      simp only [Q_fam, Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, zcoeff_rotPolyByWeight]
      ring)
    (fun α β => by
      simp only [Q_avg, Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, zcoeff_circleAvgPolyByWeight]
      by_cases hnat : holNatWt w (α + Pi.single a 1) = holNatWt w (β + Pi.single b 1)
      · simp [hnat]
      · have hz : (holNatWt w (α + Pi.single a 1) : ℤ) -
            (holNatWt w (β + Pi.single b 1) : ℤ) ≠ 0 := by omega
        simp [hnat, hz])
    z
  exact ⟨hphase.1, hphase.2.symm⟩

/-- General weighted circle-averaging theorem on `ℂⁿ`: if `r : Cn n → ℝ` is a plurisubharmonic
real polynomial represented by `P : Poly (Fin n)`, then `circleAvgByWeight w r` is a
plurisubharmonic real polynomial represented by `circleAvgPolyByWeight w P`. -/
theorem isPshOn_circleAvgByWeight {n : ℕ} (w : Fin n → ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (circleAvgPolyByWeight w P).totalDegree ≤ P.totalDegree ∧
      cplx (circleAvgByWeight w r) = Poly.toFn (circleAvgPolyByWeight w P) ∧
      C84.IsPshOn Set.univ (circleAvgByWeight w r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (circleAvgByWeight w r) := by
  have hcplx : cplx (circleAvgByWeight w r) = Poly.toFn (circleAvgPolyByWeight w P) :=
    (cplx_circleAvgByWeight_eq_toFn w hr).1
  have hcd : ContDiffOn ℝ 2 (circleAvgByWeight w r) Set.univ :=
    (contDiff_of_cplx_eq_toFn hcplx).contDiffOn
  have hPsh : C84.IsPshOn Set.univ (circleAvgByWeight w r) := by
    rw [DF78.isPshOn_iff_complexHessian_posSemidef isOpen_univ]
    refine ⟨hcd, fun z _ => ?_⟩
    have hpsd_rot : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z).PosSemidef := by
      intro φ _
      have hrot_psh : C84.IsPshOn Set.univ (fun y => r (circleActByWeight w φ y)) :=
        isPshOn_univ_comp_linearMap hpsh (circleActByWeight w φ)
      exact ((DF78.isPshOn_iff_complexHessian_posSemidef isOpen_univ).mp hrot_psh).2 z
        (Set.mem_univ z)
    have hint : ∀ a b : Fin n,
        IntervalIntegrable
          (fun φ : ℝ => DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z a b)
          volume (0 : ℝ) (2 * Real.pi) :=
      fun a b => (complexHessian_circleAvgByWeight w hr z a b).1
    have hint_psd := posSemidef_intervalIntegral Real.two_pi_pos.le hint hpsd_rot
    have hc_nn : (0 : ℂ) ≤ ((2 * Real.pi)⁻¹ : ℂ) := by
      have hc_eq : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc_eq, RCLike.nonneg_iff]
      constructor
      · simp; positivity
      · simp
    have hsmul_psd := hint_psd.smul hc_nn
    have hmat_eq :
        (((2 * Real.pi)⁻¹ : ℂ) •
          Matrix.of fun a b : Fin n =>
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              DF78.complexHessian (fun y => r (circleActByWeight w φ y)) z a b) =
          DF78.complexHessian (circleAvgByWeight w r) z := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (complexHessian_circleAvgByWeight w hr z a b).2.symm
    rwa [hmat_eq] at hsmul_psd
  have hContPsh : CConvexGromov.IsContinuousPSH Set.univ (circleAvgByWeight w r) :=
    (isContinuousPSH_iff_isPshOn isOpen_univ hPsh.1).mpr hPsh
  exact ⟨totalDegree_circleAvgPolyByWeight_le w P, hcplx, hPsh, hContPsh⟩

/-- Self-contained formal-polynomial counterpart of `isPshOn_circleAvgByWeight`. -/
theorem isPshOn_re_circleAvgPolyByWeight {n : ℕ} (w : Fin n → ℕ) {P : Poly (Fin n)}
    (hreal : ∀ z : Cn n, (Poly.toFn P z).im = 0)
    (hpsh : C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn P z).re)) :
    let P_avg := circleAvgPolyByWeight w P
    let r_avg := fun z : Cn n => (Poly.toFn P_avg z).re
    P_avg.totalDegree ≤ P.totalDegree ∧
      cplx r_avg = Poly.toFn P_avg ∧
      (∀ z : Cn n, r_avg z = circleAvgByWeight w (fun y => (Poly.toFn P y).re) z) ∧
      C84.IsPshOn Set.univ r_avg ∧
      CConvexGromov.IsContinuousPSH Set.univ r_avg := by
  dsimp only
  have hr : cplx (fun z : Cn n => (Poly.toFn P z).re) = Poly.toFn P :=
    funext fun z => Complex.ext rfl (by simp [hreal z])
  obtain ⟨hdeg, hcplx, hPsh, hCont⟩ := isPshOn_circleAvgByWeight w hr hpsh
  have hre := (cplx_circleAvgByWeight_eq_toFn w hr).2
  have hfn : (fun z : Cn n => (Poly.toFn (circleAvgPolyByWeight w P) z).re) =
      circleAvgByWeight w (fun y => (Poly.toFn P y).re) :=
    funext fun z => (hre z).symm
  rw [hfn]
  exact ⟨hdeg, hcplx, fun z => (hre z).symm, hPsh, hCont⟩

end WeightedCircleAverage

/-! ## 3. Parameter-Space Circle Averages on `ℂᵏ × ℂˡ` (`found:psh-circle-average` Core) -/

section ParamCircleAverage

/-- Real circle average `(ζ, θ) ↦ (2π)⁻¹ ∫_{0..2π} r(e^{iφ} ζ, θ) dφ` on `ℂᵏ × ℂˡ`. -/
noncomputable def circleAvgParam {k l : ℕ} (r : Cn k × Cn l → ℝ) (x : Cn k × Cn l) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), r (Complex.exp (Complex.I * (φ : ℂ)) • x.1, x.2)

/-- Formal circle-averaged polynomial on `ℂᵏ × ℂˡ` keeping monomials `ζ^α ζ̄^β θ^γ θ̄^δ` with
`midxAbs α = midxAbs β`. -/
noncomputable def circleAvgPolyParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l)) :
    Poly (Fin k ⊕ Fin l) :=
  ∑ d ∈ P.support,
    if midxAbs (fun j : Fin k => d (Sum.inl (Sum.inl j))) =
        midxAbs (fun j : Fin k => d (Sum.inr (Sum.inl j))) then
      MvPolynomial.monomial d (P.coeff d)
    else 0

theorem coeff_circleAvgPolyParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l))
    (d : ((Fin k ⊕ Fin l) ⊕ (Fin k ⊕ Fin l)) →₀ ℕ) :
    (circleAvgPolyParam P).coeff d =
      if midxAbs (fun j : Fin k => d (Sum.inl (Sum.inl j))) =
          midxAbs (fun j : Fin k => d (Sum.inr (Sum.inl j))) then
        P.coeff d
      else 0 := by
  classical
  simp only [circleAvgPolyParam, MvPolynomial.coeff_sum]
  have hterm : ∀ x ∈ P.support,
      (if midxAbs (fun j : Fin k => x (Sum.inl (Sum.inl j))) =
          midxAbs (fun j : Fin k => x (Sum.inr (Sum.inl j))) then
        MvPolynomial.monomial x (P.coeff x) else 0).coeff d =
      if x = d then
        (if midxAbs (fun j : Fin k => d (Sum.inl (Sum.inl j))) =
            midxAbs (fun j : Fin k => d (Sum.inr (Sum.inl j))) then
          P.coeff d else 0)
      else 0 := by
    intro x _
    by_cases hx : x = d
    · subst hx
      by_cases hwt : midxAbs (fun j : Fin k => x (Sum.inl (Sum.inl j))) =
          midxAbs (fun j : Fin k => x (Sum.inr (Sum.inl j)))
      · simp [hwt, MvPolynomial.coeff_monomial]
      · simp [hwt]
    · split_ifs with hwt
      · simp [MvPolynomial.coeff_monomial, hx]
      · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hd : d ∈ P.support
  · simp [hd]
  · have hp0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hd, hp0]

@[simp] theorem zcoeffParam_circleAvgPolyParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l))
    (α β : Fin k → ℕ) (γ δ : Fin l → ℕ) :
    Poly.zcoeffParam (circleAvgPolyParam P) α β γ δ =
      if midxAbs α = midxAbs β then Poly.zcoeffParam P α β γ δ else 0 := by
  change (circleAvgPolyParam P).coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) = _
  rw [coeff_circleAvgPolyParam]
  rfl

theorem totalDegree_circleAvgPolyParam_le {k l : ℕ} (P : Poly (Fin k ⊕ Fin l)) :
    (circleAvgPolyParam P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  intro d hd
  have hne : (circleAvgPolyParam P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_circleAvgPolyParam] at hne
  split_ifs at hne with hwt
  · exact MvPolynomial.mem_support_iff.mpr hne
  · exact absurd rfl hne

theorem isHomog_circleAvgPolyParam {k l : ℕ} {μ : Fin k ⊕ Fin l → ℝ} {t : ℝ}
    {P : Poly (Fin k ⊕ Fin l)} (hP : P.IsHomog μ t) :
    (circleAvgPolyParam P).IsHomog μ t := by
  rw [Poly.isHomog_iff] at hP ⊢
  intro A B hc
  have hA : Sum.elim (fun j => A (Sum.inl j)) (fun m => A (Sum.inr m)) = A := by
    ext s; cases s <;> rfl
  have hB : Sum.elim (fun j => B (Sum.inl j)) (fun m => B (Sum.inr m)) = B := by
    ext s; cases s <;> rfl
  rw [← hA, ← hB] at hc ⊢
  change Poly.zcoeffParam (circleAvgPolyParam P) _ _ _ _ ≠ 0 at hc
  rw [zcoeffParam_circleAvgPolyParam] at hc
  split_ifs at hc with hwt
  · exact hP _ _ hc
  · exact absurd rfl hc

/-- Weight on `Fin (k + l)` selecting the first `k` (`ζ`) coordinates with weight `1` and the
remaining `l` (`θ`) coordinates with weight `0`. -/
def paramCircleWeight (k l : ℕ) : Fin (k + l) → ℕ :=
  fun i => match finSumFinEquiv.symm i with
    | Sum.inl _ => 1
    | Sum.inr _ => 0

private theorem holNatWt_paramCircleWeight {k l : ℕ} (α' : Fin (k + l) → ℕ) :
    holNatWt (paramCircleWeight k l) α' = midxAbs (fun j : Fin k => α' (Fin.castAdd l j)) := by
  unfold holNatWt midxAbs
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, paramCircleWeight]

private theorem paramEquiv_symm_circleAct_paramCircleWeight {k l : ℕ} (φ : ℝ)
    (y : Cn (k + l)) :
    paramEquiv.symm (circleActByWeight (paramCircleWeight k l) φ y) =
      (Complex.exp (Complex.I * (φ : ℂ)) • (paramEquiv.symm y).1, (paramEquiv.symm y).2) := by
  ext s
  · change (paramEquiv.symm (circleActByWeight (paramCircleWeight k l) φ y)).1 s =
      Complex.exp (Complex.I * (φ : ℂ)) * (paramEquiv.symm y).1 s
    simp [paramCircleWeight]
  · change (paramEquiv.symm (circleActByWeight (paramCircleWeight k l) φ y)).2 s =
      (paramEquiv.symm y).2 s
    simp [paramCircleWeight]

private theorem circleAvgParam_comp_paramEquiv_symm {k l : ℕ} (r : Cn k × Cn l → ℝ) :
    circleAvgParam r ∘ paramEquiv.symm =
      circleAvgByWeight (paramCircleWeight k l) (r ∘ paramEquiv.symm) := by
  funext y
  simp only [Function.comp_apply, circleAvgParam, circleAvgByWeight]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [paramEquiv_symm_circleAct_paramCircleWeight]

private theorem renameParam_circleAvgPolyParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l)) :
    Poly.renameParam (circleAvgPolyParam P) =
      circleAvgPolyByWeight (paramCircleWeight k l) (Poly.renameParam P) := by
  apply Poly.ext_coeff
  intro α' β'
  rw [zcoeff_renameParam, zcoeffParam_circleAvgPolyParam,
    zcoeff_circleAvgPolyByWeight, zcoeff_renameParam,
    holNatWt_paramCircleWeight, holNatWt_paramCircleWeight]

/-- Polynomial evaluation identity for `Poly.toFnParam` under circle averaging on `ℂᵏ × ℂˡ`. -/
theorem circle_average_toFnParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l)) (x : Cn k × Cn l) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Poly.toFnParam P (Complex.exp (Complex.I * (φ : ℂ)) • x.1, x.2)) =
      Poly.toFnParam (circleAvgPolyParam P) x := by
  rw [← Poly.toFn_renameParam (circleAvgPolyParam P) x, renameParam_circleAvgPolyParam,
    ← circle_average_toFn_byWeight (paramCircleWeight k l) (Poly.renameParam P) (paramEquiv x)]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  have h := Poly.toFn_renameParam P
    (paramEquiv.symm (circleActByWeight (paramCircleWeight k l) φ (paramEquiv x)))
  rw [paramEquiv.apply_symm_apply, paramEquiv_symm_circleAct_paramCircleWeight,
    paramEquiv.symm_apply_apply] at h
  exact h.symm

/-- Core `found:psh-circle-average` theorem on `ℂᵏ × ℂˡ`: if `r : Cn k × Cn l → ℝ` is a
plurisubharmonic polynomial (`cplx r = Poly.toFnParam P`, `C84.IsPshParam r`), then its circle
average `circleAvgParam r` is a plurisubharmonic polynomial represented by
`circleAvgPolyParam P`. -/
theorem isPshParam_circleAvgParam {k l : ℕ}
    {r : Cn k × Cn l → ℝ} {P : Poly (Fin k ⊕ Fin l)}
    (hr : cplx r = Poly.toFnParam P)
    (hpsh : C84.IsPshParam r) :
    (circleAvgPolyParam P).totalDegree ≤ P.totalDegree ∧
      cplx (circleAvgParam r) = Poly.toFnParam (circleAvgPolyParam P) ∧
      C84.IsPshParam (circleAvgParam r) := by
  unfold C84.IsPshParam at hpsh ⊢
  obtain ⟨_, hcplx_wt, hpsh_wt, _⟩ :=
    isPshOn_circleAvgByWeight (paramCircleWeight k l) (cplx_comp_paramEquiv_symm hr) hpsh
  rw [← circleAvgParam_comp_paramEquiv_symm] at hcplx_wt hpsh_wt
  rw [← renameParam_circleAvgPolyParam] at hcplx_wt
  have hcplx_param : cplx (circleAvgParam r) = Poly.toFnParam (circleAvgPolyParam P) := by
    funext x
    have hy := congrFun hcplx_wt (paramEquiv x)
    simpa [cplx, Function.comp_apply, paramEquiv.symm_apply_apply, Poly.toFn_renameParam] using hy
  exact ⟨totalDegree_circleAvgPolyParam_le P, hcplx_param, hpsh_wt⟩

/-- Self-contained formal-polynomial parameter-space version of `isPshParam_circleAvgParam`. -/
theorem isPshParam_re_circleAvgPolyParam {k l : ℕ} {P : Poly (Fin k ⊕ Fin l)}
    (hreal : ∀ x : Cn k × Cn l, (Poly.toFnParam P x).im = 0)
    (hpsh : C84.IsPshParam (fun x : Cn k × Cn l => (Poly.toFnParam P x).re)) :
    let P_avg := circleAvgPolyParam P
    let r_avg := fun x : Cn k × Cn l => (Poly.toFnParam P_avg x).re
    P_avg.totalDegree ≤ P.totalDegree ∧
      cplx r_avg = Poly.toFnParam P_avg ∧
      (∀ x : Cn k × Cn l, r_avg x = circleAvgParam (fun y => (Poly.toFnParam P y).re) x) ∧
      C84.IsPshParam r_avg := by
  dsimp only
  have hr : cplx (fun x : Cn k × Cn l => (Poly.toFnParam P x).re) = Poly.toFnParam P :=
    funext fun x => Complex.ext rfl (by simp [hreal x])
  obtain ⟨hdeg, hcplx, hPsh⟩ := isPshParam_circleAvgParam hr hpsh
  have hre : ∀ x : Cn k × Cn l,
      (Poly.toFnParam (circleAvgPolyParam P) x).re =
        circleAvgParam (fun y => (Poly.toFnParam P y).re) x := by
    intro x
    simpa [cplx] using (congrArg Complex.re (congrFun hcplx x)).symm
  have hfn : (fun x : Cn k × Cn l => (Poly.toFnParam (circleAvgPolyParam P) x).re) =
      circleAvgParam (fun y => (Poly.toFnParam P y).re) :=
    funext hre
  rw [hfn]
  exact ⟨hdeg, hcplx, hre, hPsh⟩

end ParamCircleAverage

/-! ## 4. Full `ℂⁿ` and Single-Coordinate Circle Averages -/

section CoordCircleAverage

/-- Full circle average `z ↦ (2π)⁻¹ ∫_{0..2π} r(e^{iφ} z) dφ` on `ℂⁿ`. -/
noncomputable def circleAvgCn {n : ℕ} (r : Cn n → ℝ) (z : Cn n) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), r (Complex.exp (Complex.I * (φ : ℂ)) • z)

/-- Formal circle-averaged polynomial on `ℂⁿ` keeping `midxAbs α = midxAbs β`. -/
noncomputable abbrev circleAvgPolyCn {n : ℕ} (P : Poly (Fin n)) : Poly (Fin n) :=
  circleAvgPolyByWeight (fun _ => 1) P

theorem circleAvgCn_eq_circleAvgByWeight {n : ℕ} (r : Cn n → ℝ) :
    circleAvgCn r = circleAvgByWeight (fun _ => 1) r := by
  funext z
  simp only [circleAvgCn, circleAvgByWeight]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  congr 1
  apply Cn.ext; intro j
  simp [circleActByWeight]

/-- Full `ℂⁿ` circle-averaging preservation of `IsPshOn Set.univ` and `IsContinuousPSH Set.univ`. -/
theorem isPshOn_circleAvgCn {n : ℕ} {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (circleAvgPolyCn P).totalDegree ≤ P.totalDegree ∧
      (∀ α β : Fin n → ℕ,
        Poly.zcoeff (circleAvgPolyCn P) α β =
          if midxAbs α = midxAbs β then Poly.zcoeff P α β else 0) ∧
      cplx (circleAvgCn r) = Poly.toFn (circleAvgPolyCn P) ∧
      C84.IsPshOn Set.univ (circleAvgCn r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (circleAvgCn r) := by
  rw [circleAvgCn_eq_circleAvgByWeight]
  obtain ⟨hdeg, hcplx, hPsh, hCont⟩ := isPshOn_circleAvgByWeight (fun _ => 1) hr hpsh
  refine ⟨hdeg, fun α β => ?_, hcplx, hPsh, hCont⟩
  simp [circleAvgPolyCn]

/-- Single-coordinate circle rotation `z ↦ (…, e^{iφ} z_i, …)` on `ℂⁿ`. -/
noncomputable abbrev rotCoordSingle {n : ℕ} (i : Fin n) (φ : ℝ) : Cn n →ₗ[ℂ] Cn n :=
  circleActByWeight (Pi.single i 1) φ

@[simp] theorem rotCoordSingle_apply_self {n : ℕ} (i : Fin n) (φ : ℝ) (z : Cn n) :
    rotCoordSingle i φ z i = Complex.exp (Complex.I * (φ : ℂ)) * z i := by
  simp [rotCoordSingle]

@[simp] theorem rotCoordSingle_apply_ne {n : ℕ} (i : Fin n) (φ : ℝ) (z : Cn n)
    {j : Fin n} (hji : j ≠ i) :
    rotCoordSingle i φ z j = z j := by
  simp [rotCoordSingle, Pi.single_eq_of_ne hji]

/-- Single-coordinate circle average `(2π)⁻¹ ∫_{0..2π} r(rotCoordSingle i φ z) dφ` on `ℂⁿ`. -/
noncomputable abbrev circleAvgCoord {n : ℕ} (i : Fin n) (r : Cn n → ℝ) : Cn n → ℝ :=
  circleAvgByWeight (Pi.single i 1) r

/-- Formal single-coordinate circle-averaged polynomial keeping `α i = β i`. -/
noncomputable abbrev circleAvgPolyCoord {n : ℕ} (i : Fin n) (P : Poly (Fin n)) : Poly (Fin n) :=
  circleAvgPolyByWeight (Pi.single i 1) P

/-- Single-coordinate circle-averaging theorem on `ℂⁿ`. -/
theorem isPshOn_circleAvgCoord {n : ℕ} (i : Fin n) {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (circleAvgPolyCoord i P).totalDegree ≤ P.totalDegree ∧
      (∀ α β : Fin n → ℕ,
        Poly.zcoeff (circleAvgPolyCoord i P) α β =
          if α i = β i then Poly.zcoeff P α β else 0) ∧
      cplx (circleAvgCoord i r) = Poly.toFn (circleAvgPolyCoord i P) ∧
      C84.IsPshOn Set.univ (circleAvgCoord i r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (circleAvgCoord i r) := by
  obtain ⟨hdeg, hcplx, hPsh, hCont⟩ := isPshOn_circleAvgByWeight (Pi.single i 1) hr hpsh
  refine ⟨hdeg, fun α β => ?_, hcplx, hPsh, hCont⟩
  simp [circleAvgPolyCoord]

/-- Explicit `ℂ²` coordinate-`0` circle average
`(u, θ) ↦ (2π)⁻¹ ∫_{0..2π} r(![e^{iφ} u, θ]) dφ` (`z 0 = u`, `z 1 = θ`). -/
noncomputable def circleAvgFin2Coord0 (r : Cn 2 → ℝ) (z : Cn 2) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      r (Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * z 0, z 1])

theorem circleAvgFin2Coord0_eq (r : Cn 2 → ℝ) :
    circleAvgFin2Coord0 r = circleAvgCoord 0 r := by
  funext z
  simp only [circleAvgFin2Coord0, circleAvgCoord, circleAvgByWeight]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  congr 1
  apply Cn.ext; intro j
  fin_cases j <;> simp [circleActByWeight]

end CoordCircleAverage

/-! ## 5. Downstream Caller Adapters (`c84:aux:W3-rank-R` & `c84:aux:W3-scaling`) -/

section DownstreamAdapters

/-- Restrict a `Poly (Fin 2)` to `(0, θ)` as a formal `Poly (Fin 1)`. -/
private noncomputable def substCoord0Zero (Q : Poly (Fin 2)) : Poly (Fin 1) :=
  MvPolynomial.aeval
    (fun s : Fin 2 ⊕ Fin 2 =>
      match s with
      | Sum.inl j => if j = 0 then 0 else Poly.z 0
      | Sum.inr j => if j = 0 then 0 else Poly.zbar 0)
    Q

private theorem zeval_substCoord0Zero (Q : Poly (Fin 2)) (θ : ℂ) :
    Poly.zeval (substCoord0Zero Q) (fun _ => θ) = Poly.toFn Q (Cn.mk ![0, θ]) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [substCoord0Zero, Poly.zeval, Poly.toFn]
  | add p q ihp ihq =>
    have h1 : substCoord0Zero (p + q) = substCoord0Zero p + substCoord0Zero q := map_add _ p q
    change Poly.zeval (substCoord0Zero (p + q)) (fun _ => θ) =
      Poly.zeval (p + q) (fun j => (Cn.mk ![0, θ] : Cn 2) j)
    rw [h1]
    simp only [Poly.zeval, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
    rfl
  | mul_X p s ih =>
    have h1 : substCoord0Zero (p * MvPolynomial.X s) =
        substCoord0Zero p * substCoord0Zero (MvPolynomial.X s) := map_mul _ p _
    change Poly.zeval (substCoord0Zero (p * MvPolynomial.X s)) (fun _ => θ) =
      Poly.zeval (p * MvPolynomial.X s) (fun j => (Cn.mk ![0, θ] : Cn 2) j)
    rw [h1]
    simp only [Poly.zeval, map_mul] at ih ⊢
    rw [ih]
    congr 1
    simp only [substCoord0Zero, MvPolynomial.aeval_X]
    rcases s with j | j <;> fin_cases j <;> simp [Poly.z, Poly.zbar]

private theorem toFn_coord0_zero_eq_of_zcoeff_eq {Q₁ Q₂ : Poly (Fin 2)}
    (h : ∀ α β : Fin 2 → ℕ, α 0 = 0 → β 0 = 0 → Poly.zcoeff Q₁ α β = Poly.zcoeff Q₂ α β)
    (θ : ℂ) :
    Poly.toFn Q₁ (Cn.mk ![0, θ]) = Poly.toFn Q₂ (Cn.mk ![0, θ]) := by
  let d : ℕ := max Q₁.totalDegree Q₂.totalDegree
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe (le_max_left _ _ : Q₁.totalDegree ≤ d) (Cn.mk ![0, θ]),
    Standard.Algebra.toFn_eq_sum_biMidxLe (le_max_right _ _ : Q₂.totalDegree ≤ d) (Cn.mk ![0, θ])]
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases ha0 : ab.1 0 = 0
  · by_cases hb0 : ab.2 0 = 0
    · rw [h ab.1 ab.2 ha0 hb0]
    · have hzero : (∏ i : Fin 2, conj ((Cn.mk ![0, θ] : Cn 2) i) ^ ab.2 i) = 0 := by
        rw [Fin.prod_univ_two]
        simp [zero_pow hb0]
      simp [hzero]
  · have hzero : (∏ i : Fin 2, ((Cn.mk ![0, θ] : Cn 2) i) ^ ab.1 i) = 0 := by
      rw [Fin.prod_univ_two]
      simp [zero_pow ha0]
    simp [hzero]

private theorem toFn_eq_coord0_zero_of_indep {Q : Poly (Fin 2)}
    (h : ∀ α β : Fin 2 → ℕ, Poly.zcoeff Q α β ≠ 0 → α 0 = 0 ∧ β 0 = 0)
    (z : Cn 2) :
    Poly.toFn Q z = Poly.toFn Q (Cn.mk ![0, z 1]) := by
  let d : ℕ := Q.totalDegree
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl d) z,
    Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl d) (Cn.mk ![0, z 1])]
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases hc : Poly.zcoeff Q ab.1 ab.2 = 0
  · simp [hc]
  · obtain ⟨ha0, hb0⟩ := h ab.1 ab.2 hc
    congr 1
    congr 1
    · rw [Fin.prod_univ_two, Fin.prod_univ_two, ha0]
      simp
    · rw [Fin.prod_univ_two, Fin.prod_univ_two, hb0]
      simp

private theorem cplx_re_toFn_of_zcoeff_conj_symm {n : ℕ} {Q : Poly (Fin n)}
    (hsymm : ∀ α β : Fin n → ℕ, Poly.zcoeff Q β α = conj (Poly.zcoeff Q α β)) :
    cplx (fun z : Cn n => (Poly.toFn Q z).re) = Poly.toFn Q := by
  have hreal : ∀ z ∈ (Set.univ : Set (Cn n)), conj (Poly.toFn Q z) = Poly.toFn Q z :=
    (Poly.zcoeff_conj_symm_iff_toFn_real Q isOpen_univ Set.univ_nonempty).mpr hsymm
  funext z
  have him : (Poly.toFn Q z).im = 0 :=
    Complex.conj_eq_iff_im.mp (hreal z (Set.mem_univ z))
  change ((Poly.toFn Q z).re : ℂ) = Poly.toFn Q z
  exact Complex.ext rfl (by simp [him])

/-- `c84:aux:W3-rank-R` Step 5 turnkey adapter on `ℂ²`: if `G(u, θ)` (`z 0 = u`, `z 1 = θ`) is a
plurisubharmonic polynomial on `ℂ²` (`cplx G = Poly.toFn P`, `IsPshOn Set.univ G`) vanishing along
`u = 0` (`∀ θ, G(0, θ) = 0`), then for `c(θ) := (∂_u ∂_{ū} G(0, θ)).re`:
1. `(c θ : ℂ) = dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) = LeviForm G (Cn.mk ![0, θ]) (Cn.e 0) (Cn.e 0)`,
2. `c` is a real polynomial in `(θ, θ̄)` (`∃ p : Poly (Fin 1), ∀ θ, (c θ : ℂ) = Poly.zeval p (fun _ => θ)`),
3. the circle average `Ḡ = circleAvgFin2Coord0 G` is plurisubharmonic on `ℂ²` and decomposes as
   `Ḡ(u, θ) = c(θ)|u|² + Ē(u, θ)` where `Ē` is a real polynomial of `(u, ū)`-degree `≥ 4`, and
4. `(u, θ) ↦ c(θ)|u|²` is plurisubharmonic on `ℂ²` (`IsPshOn Set.univ`). -/
theorem isPshOn_fin2_quad_of_vanish_coord0
    {G : Cn 2 → ℝ} {P : Poly (Fin 2)}
    (hr : cplx G = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ G)
    (hzero : ∀ θ : ℂ, G (Cn.mk ![0, θ]) = 0) :
    let c : ℂ → ℝ := fun θ => (dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ])).re
    (∀ θ : ℂ, (c θ : ℂ) = dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) ∧
        dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) =
          C84.LeviForm G (Cn.mk ![0, θ]) (Cn.e 0) (Cn.e 0)) ∧
      (∃ p : Poly (Fin 1), ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p (fun _ => θ)) ∧
      (∃ (E_bar : Cn 2 → ℝ) (P_E : Poly (Fin 2)),
        cplx E_bar = Poly.toFn P_E ∧
        (∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E α β ≠ 0 → 4 ≤ α 0 + β 0 ∧ α 0 = β 0) ∧
        (∀ z : Cn 2, circleAvgFin2Coord0 G z = c (z 1) * ‖z 0‖ ^ 2 + E_bar z)) ∧
      C84.IsPshOn Set.univ (circleAvgFin2Coord0 G) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) := by
  dsimp only
  let c : ℂ → ℝ := fun θ => (dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ])).re
  -- 1. Reality of c(θ) and agreement with LeviForm along e_0.
  have hc_eq : ∀ θ : ℂ,
      (c θ : ℂ) = dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) ∧
        dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) =
          C84.LeviForm G (Cn.mk ![0, θ]) (Cn.e 0) (Cn.e 0) := by
    intro θ
    have hpsd : (DF78.complexHessian G (Cn.mk ![0, θ])).PosSemidef :=
      ((DF78.isPshOn_iff_complexHessian_posSemidef isOpen_univ).mp hpsh).2
        (Cn.mk ![0, θ]) (Set.mem_univ _)
    have hreal_diag := posSemidef_diag_eq_ofReal_re hpsd 0
    rw [DF78.complexHessian_apply] at hreal_diag
    refine ⟨hreal_diag.symm, ?_⟩
    simp only [C84.LeviForm_def]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp [Cn.e]
      · intro k _ hk0
        have hk1 : k = 1 := by omega
        subst hk1; simp [Cn.e]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    · intro j _ hj0
      have hj1 : j = 1 := by omega
      subst hj1; simp [Cn.e]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  -- 2. Polynomial representation of c(θ) via substCoord0Zero.
  let p_c : Poly (Fin 1) := substCoord0Zero (Poly.pderivZ 0 (Poly.pderivZbar 0 P))
  have hpc_eval : ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p_c (fun _ => θ) := by
    intro θ
    rw [(hc_eq θ).1, hr, Poly.dzbar_toFn, Poly.dz_toFn, ← zeval_substCoord0Zero]
  -- 3. Circle average Ḡ and polynomial decomposition P̄ = P_quad + P_E.
  obtain ⟨_, hzcoeff_bar, hcplx_bar0, hpsh_bar0, _⟩ := isPshOn_circleAvgCoord 0 hr hpsh
  have hcplx_bar : cplx (circleAvgFin2Coord0 G) = Poly.toFn (circleAvgPolyCoord 0 P) := by
    rwa [circleAvgFin2Coord0_eq]
  have hpsh_bar : C84.IsPshOn Set.univ (circleAvgFin2Coord0 G) := by
    rwa [circleAvgFin2Coord0_eq]
  let P_bar : Poly (Fin 2) := circleAvgPolyCoord 0 P
  have hbar_zero : ∀ θ : ℂ, Poly.toFn P_bar (Cn.mk ![0, θ]) = 0 := by
    intro θ
    rw [← congrFun hcplx_bar (Cn.mk ![0, θ])]
    have hg0 : circleAvgFin2Coord0 G (Cn.mk ![0, θ]) = 0 := by
      simp only [circleAvgFin2Coord0]
      have hfn : (fun φ : ℝ =>
          G (Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * (Cn.mk ![0, θ] : Cn 2) 0,
            (Cn.mk ![0, θ] : Cn 2) 1])) = fun _ => (0 : ℝ) := by
        funext φ
        have hpt : (Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * (Cn.mk ![0, θ] : Cn 2) 0,
            (Cn.mk ![0, θ] : Cn 2) 1] : Cn 2) = Cn.mk ![0, θ] := by
          apply Cn.ext; intro j
          fin_cases j <;> simp
        rw [hpt, hzero θ]
      rw [hfn, intervalIntegral.integral_zero, mul_zero]
    simp [cplx, hg0]
  -- Vanishing of the (0, 0)-degree part in coordinate 0.
  let P_0 : Poly (Fin 2) := coordHomogPart 0 0 P_bar
  have hzcoeff_P0 : ∀ α β : Fin 2 → ℕ,
      Poly.zcoeff P_0 α β = if α 0 + β 0 = 0 then Poly.zcoeff P_bar α β else 0 := by
    intro α β
    simp only [P_0, coordHomogPart, Poly.zcoeff, MvPolynomial.coeff_weightedHomogeneousComponent,
      fins_weight_biIdx_nat, natWt_single]
  have hP0_indep : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_0 α β ≠ 0 → α 0 = 0 ∧ β 0 = 0 := by
    intro α β hc
    rw [hzcoeff_P0] at hc
    split_ifs at hc with h0
    · omega
    · exact absurd rfl hc
  have hP0_eq_zero : P_0 = 0 := by
    rw [← Poly.toFn_eq_zero_iff]
    funext z
    rw [toFn_eq_coord0_zero_of_indep hP0_indep z]
    have heq0 : Poly.toFn P_0 (Cn.mk ![0, z 1]) = Poly.toFn P_bar (Cn.mk ![0, z 1]) :=
      toFn_coord0_zero_eq_of_zcoeff_eq
        (fun α β ha0 hb0 => by rw [hzcoeff_P0]; simp [ha0, hb0]) (z 1)
    rw [heq0, hbar_zero]
    rfl
  have hbar_no_deg0 : ∀ α β : Fin 2 → ℕ, α 0 = 0 → β 0 = 0 → Poly.zcoeff P_bar α β = 0 := by
    intro α β ha0 hb0
    have h := congrArg (fun Q => Poly.zcoeff Q α β) hP0_eq_zero
    rw [hzcoeff_P0, Poly.zcoeff_zero] at h
    simpa [ha0, hb0] using h
  -- Split P_bar = P_quad + P_E where P_quad = coordHomogPart 0 2 P_bar.
  let P_quad : Poly (Fin 2) := coordHomogPart 0 2 P_bar
  let P_E : Poly (Fin 2) := P_bar - P_quad
  have hzcoeff_Pquad : ∀ α β : Fin 2 → ℕ,
      Poly.zcoeff P_quad α β = if α 0 + β 0 = 2 then Poly.zcoeff P_bar α β else 0 := by
    intro α β
    simp only [P_quad, coordHomogPart, Poly.zcoeff,
      MvPolynomial.coeff_weightedHomogeneousComponent, fins_weight_biIdx_nat, natWt_single]
  have hPquad_supp : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_quad α β ≠ 0 → α 0 = 1 ∧ β 0 = 1 := by
    intro α β hc
    rw [hzcoeff_Pquad, hzcoeff_bar] at hc
    split_ifs at hc with hsum heq
    · omega
    · exact absurd rfl hc
    · exact absurd rfl hc
  have hPE_deg : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E α β ≠ 0 → 4 ≤ α 0 + β 0 ∧ α 0 = β 0 := by
    intro α β hc
    have hsub : Poly.zcoeff P_E α β = Poly.zcoeff P_bar α β - Poly.zcoeff P_quad α β := by
      simp [P_E, Poly.zcoeff]
    rw [hsub, hzcoeff_Pquad, hzcoeff_bar] at hc
    by_cases heq : α 0 = β 0
    · by_cases h2 : α 0 + β 0 = 2
      · have h2' : β 0 + β 0 = 2 := by omega
        simp [heq] at hc
        simp [h2'] at hc
      · by_cases ha0 : α 0 = 0
        · have hb0 : β 0 = 0 := by omega
          have hz := hbar_no_deg0 α β ha0 hb0
          rw [hzcoeff_bar] at hz
          simp [heq] at hz
          simp [heq, hz] at hc
        · refine ⟨?_, heq⟩
          omega
    · simp [heq] at hc
  -- Identify P_quad = R_quad * z 0 * zbar 0 where R_quad = pderivZ 0 (pderivZbar 0 P_quad).
  let R_quad : Poly (Fin 2) := Poly.pderivZ 0 (Poly.pderivZbar 0 P_quad)
  have hR_indep : ∀ α β : Fin 2 → ℕ, Poly.zcoeff R_quad α β ≠ 0 → α 0 = 0 ∧ β 0 = 0 := by
    intro α β hc
    simp only [R_quad, Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar] at hc
    have hc1 : Poly.zcoeff P_quad (α + Pi.single 0 1) (β + Pi.single 0 1) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hc)
    obtain ⟨ha1, hb1⟩ := hPquad_supp _ _ hc1
    simp only [Pi.add_apply, Pi.single_eq_same] at ha1 hb1
    omega
  have hPquad_fact : R_quad * Poly.z 0 * Poly.zbar 0 = P_quad := by
    have hmono : R_quad * Poly.z 0 * Poly.zbar 0 =
        R_quad * MvPolynomial.monomial
          (Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr (0 : Fin 2)) 1) 1 := by
      simp only [Poly.z, Poly.zbar, mul_assoc]
      congr 1
      have hX1 : (MvPolynomial.X (Sum.inl (0 : Fin 2)) : Poly (Fin 2)) =
          MvPolynomial.monomial (Finsupp.single (Sum.inl 0) 1) 1 := by
        apply MvPolynomial.ext; intro d
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]
      have hX2 : (MvPolynomial.X (Sum.inr (0 : Fin 2)) : Poly (Fin 2)) =
          MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 1) 1 := by
        apply MvPolynomial.ext; intro d
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]
      rw [hX1, hX2, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmono]
    apply Poly.ext_coeff
    intro α β
    change (R_quad * MvPolynomial.monomial _ 1).coeff (Poly.biIdx α β) = Poly.zcoeff P_quad α β
    rw [MvPolynomial.coeff_mul_monomial', mul_one]
    split_ifs with hle
    · have ha_le : 1 ≤ α 0 := by simpa [Poly.biIdx_inl] using hle (Sum.inl 0)
      have hb_le : 1 ≤ β 0 := by simpa [Poly.biIdx_inr] using hle (Sum.inr 0)
      let α' : Fin 2 → ℕ := fun j => if j = 0 then α 0 - 1 else α j
      let β' : Fin 2 → ℕ := fun j => if j = 0 then β 0 - 1 else β j
      have hbi : Poly.biIdx α β -
          (Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr (0 : Fin 2)) 1) =
          Poly.biIdx α' β' := by
        ext s
        rcases s with j | j <;> fin_cases j <;> simp [α', β', Poly.biIdx_inl, Poly.biIdx_inr]
      have ha_add : α' + Pi.single 0 1 = α := by
        funext j; fin_cases j <;> simp [α']; omega
      have hb_add : β' + Pi.single 0 1 = β := by
        funext j; fin_cases j <;> simp [β']; omega
      rw [hbi]
      change Poly.zcoeff R_quad α' β' = Poly.zcoeff P_quad α β
      simp only [R_quad, Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, ha_add, hb_add]
      by_cases hc : Poly.zcoeff P_quad α β = 0
      · simp [hc]
      · obtain ⟨ha1, hb1⟩ := hPquad_supp α β hc
        have ha'0 : α' 0 = 0 := by simp [α', ha1]
        have hb'0 : β' 0 = 0 := by simp [β', hb1]
        simp [ha'0, hb'0]
    · symm
      by_contra hc
      obtain ⟨ha1, hb1⟩ := hPquad_supp α β hc
      apply hle
      intro s
      rcases s with j | j <;> fin_cases j <;> simp [Poly.biIdx_inl, Poly.biIdx_inr, ha1, hb1]
  have hPquad_eval : ∀ z : Cn 2,
      Poly.toFn P_quad z = ((c (z 1) * ‖z 0‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [← hPquad_fact]
    simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar]
    change Poly.toFn R_quad z * z 0 * conj (z 0) = _
    rw [toFn_eq_coord0_zero_of_indep hR_indep z]
    have hR_eq : Poly.toFn R_quad (Cn.mk ![0, z 1]) =
        Poly.toFn (Poly.pderivZ 0 (Poly.pderivZbar 0 P)) (Cn.mk ![0, z 1]) := by
      refine toFn_coord0_zero_eq_of_zcoeff_eq (fun α β ha0 hb0 => ?_) (z 1)
      simp only [R_quad, Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, hzcoeff_Pquad]
      dsimp only [P_bar]
      rw [hzcoeff_bar]
      simp [ha0, hb0]
    have hdd_eq : Poly.toFn (Poly.pderivZ 0 (Poly.pderivZbar 0 P)) (Cn.mk ![0, z 1]) =
        (c (z 1) : ℂ) := by
      rw [← Poly.dz_toFn, ← Poly.dzbar_toFn, ← hr, ← (hc_eq (z 1)).1]
    have hnorm : ((‖z 0‖ ^ 2 : ℝ) : ℂ) = z 0 * conj (z 0) :=
      ((Complex.mul_conj (z 0)).trans (by rw [Complex.normSq_eq_norm_sq])).symm
    rw [hR_eq, hdd_eq, Complex.ofReal_mul, hnorm]
    ring
  -- Reality of P_E and additive decomposition of Ḡ.
  have hsymm_bar : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_bar β α = conj (Poly.zcoeff P_bar α β) := by
    refine (Poly.zcoeff_conj_symm_iff_toFn_real P_bar isOpen_univ Set.univ_nonempty).mp ?_
    intro z _
    rw [← congrFun hcplx_bar z]
    simp [cplx]
  have hsymm_quad : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_quad β α = conj (Poly.zcoeff P_quad α β) := by
    intro α β
    rw [hzcoeff_Pquad, hzcoeff_Pquad, Nat.add_comm (β 0) (α 0)]
    split_ifs
    · exact hsymm_bar α β
    · simp
  have hsymm_PE : ∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E β α = conj (Poly.zcoeff P_E α β) := by
    intro α β
    simp only [P_E, Poly.zcoeff, MvPolynomial.coeff_sub, map_sub]
    have h1 := hsymm_bar α β
    have h2 := hsymm_quad α β
    simp only [Poly.zcoeff] at h1 h2
    rw [h1, h2]
  let E_bar : Cn 2 → ℝ := fun z => (Poly.toFn P_E z).re
  have hcplx_PE : cplx E_bar = Poly.toFn P_E := cplx_re_toFn_of_zcoeff_conj_symm hsymm_PE
  have hGbar_decomp : ∀ z : Cn 2,
      circleAvgFin2Coord0 G z = c (z 1) * ‖z 0‖ ^ 2 + E_bar z := by
    intro z
    have hsum_poly : P_bar = P_quad + P_E := by simp [P_E]
    have hc_z : (circleAvgFin2Coord0 G z : ℂ) =
        ((c (z 1) * ‖z 0‖ ^ 2 + E_bar z : ℝ) : ℂ) := by
      calc (circleAvgFin2Coord0 G z : ℂ)
          = Poly.toFn P_bar z := congrFun hcplx_bar z
        _ = Poly.toFn P_quad z + Poly.toFn P_E z := by
            rw [hsum_poly]; simp [Poly.toFn]
        _ = ((c (z 1) * ‖z 0‖ ^ 2 : ℝ) : ℂ) + (E_bar z : ℂ) := by
            rw [hPquad_eval z, ← congrFun hcplx_PE z]
        _ = ((c (z 1) * ‖z 0‖ ^ 2 + E_bar z : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective hc_z
  have hpsh_quad : C84.IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) :=
    isPshOn_fin2_quad_of_higher_deg ⟨p_c, hpc_eval⟩ hcplx_PE
      (fun α β hc => by have h := (hPE_deg α β hc).1; omega)
      hGbar_decomp hpsh_bar
  exact ⟨hc_eq, ⟨p_c, hpc_eval⟩, ⟨E_bar, P_E, hcplx_PE, hPE_deg, hGbar_decomp⟩, hpsh_bar, hpsh_quad⟩

/-- Formal circle average of a homogeneous polynomial `p : Poly (Fin 1)` of degree `m`. -/
theorem circleAvgPolyCn_of_isHomog_fin1 {m : ℕ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p) :
    circleAvgPolyCn p =
      if Even m then
        MvPolynomial.C (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)) *
          Poly.zmono (fun _ => m / 2) (fun _ => m / 2)
      else 0 := by
  have hdeg := (Poly.isHomog_one_nat_iff m p).mp hp
  apply Poly.ext_coeff
  intro α β
  simp only [circleAvgPolyCn, zcoeff_circleAvgPolyByWeight, holNatWt_ones]
  have hma : midxAbs α = α 0 := by simp [midxAbs]
  have hmb : midxAbs β = β 0 := by simp [midxAbs]
  rw [hma, hmb]
  by_cases hm : Even m
  · obtain ⟨k, hk_add⟩ := hm
    have hm_even : Even m := ⟨k, hk_add⟩
    have hk : m / 2 = k := by omega
    simp only [hm_even, ↓reduceIte, hk]
    have hRHS :
        Poly.zcoeff
            (MvPolynomial.C (Poly.zcoeff p (fun _ => k) (fun _ => k)) *
              Poly.zmono (fun _ => k) (fun _ => k)) α β =
          if α 0 = k ∧ β 0 = k then Poly.zcoeff p (fun _ => k) (fun _ => k) else 0 := by
      change (MvPolynomial.C _ * Poly.zmono (fun _ => k) (fun _ => k)).coeff (Poly.biIdx α β) = _
      rw [MvPolynomial.coeff_C_mul]
      change _ * Poly.zcoeff (Poly.zmono (fun _ => k) (fun _ => k)) α β = _
      rw [Poly.zcoeff_zmono]
      have heq_a : ((fun _ : Fin 1 => k) = α) ↔ α 0 = k := by
        constructor
        · intro h; exact (congrFun h 0).symm
        · intro h; funext i; rw [Subsingleton.elim i 0]; exact h.symm
      have heq_b : ((fun _ : Fin 1 => k) = β) ↔ β 0 = k := by
        constructor
        · intro h; exact (congrFun h 0).symm
        · intro h; funext i; rw [Subsingleton.elim i 0]; exact h.symm
      rw [heq_a, heq_b]
      split_ifs <;> simp
    rw [hRHS]
    by_cases hab : α 0 = β 0
    · simp only [hab, ↓reduceIte]
      by_cases hbk : β 0 = k
      · have ha_eq : α = fun _ => k := by
          funext i; rw [Subsingleton.elim i 0]; omega
        have hb_eq : β = fun _ => k := by
          funext i; rw [Subsingleton.elim i 0]; exact hbk
        subst ha_eq; subst hb_eq
        simp
      · simp only [hbk, and_false, ↓reduceIte]
        by_contra hc
        have hsum := hdeg α β hc
        omega
    · have hnot : ¬ (α 0 = k ∧ β 0 = k) := by omega
      simp [hab, hnot]
  · simp only [hm, ↓reduceIte, Poly.zcoeff_zero]
    split_ifs with hab
    · by_contra hc
      have hsum := hdeg α β hc
      exact hm ⟨α 0, by omega⟩
    · rfl

/-- Planar circle average of `ζ ↦ Poly.zeval p (fun _ => e^{iφ} ζ)` for `p : Poly (Fin 1)`
homogeneous of degree `m`. -/
theorem circle_average_homog_zeval {m : ℕ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p) (ζ : ℂ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Poly.zeval p (fun _ => Complex.exp (Complex.I * (φ : ℂ)) * ζ)) =
      if Even m then
        Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2) * ((‖ζ‖ ^ m : ℝ) : ℂ)
      else 0 := by
  have hfn : (fun φ : ℝ => Poly.zeval p (fun _ => Complex.exp (Complex.I * (φ : ℂ)) * ζ)) =
      fun φ : ℝ => Poly.toFn p (circleActByWeight (fun _ => 1) φ (cn1OfC ζ)) := by
    funext φ
    change Poly.zeval p (fun _ => Complex.exp (Complex.I * (φ : ℂ)) * ζ) =
      Poly.zeval p (fun j => circleActByWeight (fun _ => 1) φ (cn1OfC ζ) j)
    congr 1
    funext j
    simp [circleActByWeight]
  rw [hfn, circle_average_toFn_byWeight]
  change Poly.toFn (circleAvgPolyCn p) (cn1OfC ζ) = _
  rw [circleAvgPolyCn_of_isHomog_fin1 hp]
  split_ifs with hm
  · obtain ⟨k, hk_add⟩ := hm
    have hk : m / 2 = k := by omega
    have hm_eq : m = 2 * k := by omega
    simp only [hk, Poly.toFn_cn1OfC, Poly.zeval, map_mul, MvPolynomial.eval_C]
    change _ * Poly.zeval (Poly.zmono (fun _ => k) (fun _ => k)) (fun _ => ζ) = _
    rw [Poly.zeval_mono]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    have hnorm : ζ ^ k * conj ζ ^ k = ((‖ζ‖ ^ m : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        ← pow_mul, hm_eq]
    rw [hnorm]
  · simp [Poly.toFn, Poly.zeval]

/-- Planar circle average of a real homogeneous polynomial `g : ℂ → ℝ` of degree `m`. -/
theorem circle_average_homog_real {m : ℕ} {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ)) (ζ : ℂ) :
    (2 * Real.pi)⁻¹ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), g (Complex.exp (Complex.I * (φ : ℂ)) * ζ)) =
      if Even m then
        (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re * ‖ζ‖ ^ m
      else 0 := by
  have hg_cont : Continuous g := (contDiff_of_zeval_eq (k := ∞) hg).continuous
  have hint : IntervalIntegrable
      (fun φ : ℝ => g (Complex.exp (Complex.I * (φ : ℂ)) * ζ)) volume (0 : ℝ) (2 * Real.pi) :=
    (hg_cont.comp (by fun_prop)).intervalIntegrable _ _
  have hcomm :
      ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          g (Complex.exp (Complex.I * (φ : ℂ)) * ζ) : ℝ) : ℂ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Poly.zeval p (fun _ => Complex.exp (Complex.I * (φ : ℂ)) * ζ) := by
    have hc := (Complex.ofRealCLM.intervalIntegral_comp_comm hint).symm
    simp only [Complex.ofRealCLM_apply] at hc
    rw [hc]
    exact intervalIntegral.integral_congr fun φ _ => hg _
  have hc_avg :
      (((2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            g (Complex.exp (Complex.I * (φ : ℂ)) * ζ) : ℝ) : ℂ) =
        if Even m then
          Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2) * ((‖ζ‖ ^ m : ℝ) : ℂ)
        else 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, hcomm]
    simpa using circle_average_homog_zeval hp ζ
  have hre := congrArg Complex.re hc_avg
  rw [Complex.ofReal_re] at hre
  rw [hre]
  split_ifs with hm
  · simp [Complex.mul_re, -Complex.ofReal_pow]
  · simp

private theorem zeval_homog_real_mul {d : ℕ} {q : Poly (Fin 1)}
    (hq : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (d : ℝ) q) (r : ℝ) (u : ℂ) :
    Poly.zeval q (fun _ => (r : ℂ) * u) = ((r ^ d : ℝ) : ℂ) * Poly.zeval q (fun _ => u) := by
  have hdeg := (Poly.isHomog_one_nat_iff d q).mp hq
  let dmax : ℕ := q.totalDegree
  change Poly.toFn q (cn1OfC ((r : ℂ) * u)) = ((r ^ d : ℝ) : ℂ) * Poly.toFn q (cn1OfC u)
  rw [Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl dmax) (cn1OfC ((r : ℂ) * u)),
    Standard.Algebra.toFn_eq_sum_biMidxLe (le_refl dmax) (cn1OfC u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases hc : Poly.zcoeff q ab.1 ab.2 = 0
  · simp [hc]
  · have hsum : ab.1 0 + ab.2 0 = d := hdeg ab.1 ab.2 hc
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      map_mul, Complex.conj_ofReal, mul_pow]
    have hr_pow : (r : ℂ) ^ ab.1 0 * (r : ℂ) ^ ab.2 0 = ((r ^ d : ℝ) : ℂ) := by
      rw [← pow_add, hsum, Complex.ofReal_pow]
    calc Poly.zcoeff q ab.1 ab.2 *
            (((r : ℂ) ^ ab.1 0 * u ^ ab.1 0) * ((r : ℂ) ^ ab.2 0 * conj u ^ ab.2 0))
        = ((r : ℂ) ^ ab.1 0 * (r : ℂ) ^ ab.2 0) *
            (Poly.zcoeff q ab.1 ab.2 * (u ^ ab.1 0 * conj u ^ ab.2 0)) := by ring
      _ = ((r ^ d : ℝ) : ℂ) *
            (Poly.zcoeff q ab.1 ab.2 * (u ^ ab.1 0 * conj u ^ ab.2 0)) := by rw [hr_pow]

/-- Every unit complex number `u` (`‖u‖ = 1`) is `exp(i φ)` for some `φ ∈ [0, 2π]`. -/
private theorem exists_Icc_two_pi_exp_eq_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (φ : ℂ)) = u := by
  have harg := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul, mul_comm (u.arg : ℂ) Complex.I] at harg
  by_cases hnn : 0 ≤ u.arg
  · refine ⟨u.arg, ⟨hnn, ?_⟩, harg⟩
    linarith [Complex.arg_le_pi u, Real.pi_pos]
  · push Not at hnn
    refine ⟨u.arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
    · linarith
    · have hexp : Complex.exp (Complex.I * ((u.arg + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (u.arg : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp, Complex.exp_two_pi_mul_I, mul_one, harg]

/-- `c84:aux:W3-scaling` Step 8 adapter: if `g : ℂ → ℝ` is a real polynomial homogeneous of degree
`m` (`Poly.IsHomog (fun _ => 1) m p`, `∀ ζ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ)`) satisfying
`∀ ζ, 0 ≤ Laplacian.laplacian g ζ` and `Laplacian.laplacian g ≠ 0`, then `2 ≤ m`, `Even m`, and
`0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re`. -/
theorem even_and_diag_zcoeff_pos_of_homog_laplacian_nonneg
    {m : ℕ} {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hlap_nn : ∀ ζ : ℂ, 0 ≤ Laplacian.laplacian g ζ)
    (hlap_ne : Laplacian.laplacian g ≠ 0) :
    2 ≤ m ∧ Even m ∧ 0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re := by
  have hdeg_p := (Poly.isHomog_one_nat_iff m p).mp hp
  let q : Poly (Fin 1) := MvPolynomial.C 4 * Poly.pderivZ 0 (Poly.pderivZbar 0 p)
  have hlap_eq : ∀ ζ : ℂ, (Laplacian.laplacian g ζ : ℂ) = Poly.zeval q (fun _ => ζ) := by
    intro ζ
    have hcplx : cplx g = fun w : ℂ => Poly.zeval p (fun _ => w) := funext hg
    have hg_smooth : ContDiff ℝ 2 g := contDiff_of_zeval_eq hg
    have hclm := (hg_smooth.contDiffAt (x := ζ)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx g) ζ = (Laplacian.laplacian g ζ : ℂ) at hclm
    rw [← hclm, hcplx, Poly.laplacian_zeval p ζ]
    simp [q, Poly.zeval]
  -- 1. Degree bound 2 ≤ m.
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hq0 : q = 0 := by
      apply Poly.ext_coeff
      intro α β
      have hz0 : Poly.zcoeff p (α + Pi.single 0 1) (β + Pi.single 0 1) = 0 := by
        by_contra hc
        have hsum := hdeg_p _ _ hc
        simp only [Pi.add_apply, Pi.single_eq_same] at hsum
        omega
      change (MvPolynomial.C 4 * Poly.pderivZ 0 (Poly.pderivZbar 0 p)).coeff (Poly.biIdx α β) = 0
      rw [MvPolynomial.coeff_C_mul]
      change 4 * Poly.zcoeff (Poly.pderivZ 0 (Poly.pderivZbar 0 p)) α β = 0
      simp [Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, hz0]
    apply hlap_ne
    funext ζ
    have h0 := hlap_eq ζ
    rw [hq0] at h0
    simpa [Poly.zeval] using h0
  -- 2. q is homogeneous of degree m - 2.
  have hq_hom : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) ((m - 2 : ℕ) : ℝ) q := by
    rw [Poly.isHomog_one_nat_iff]
    intro α β hc
    change (MvPolynomial.C 4 * Poly.pderivZ 0 (Poly.pderivZbar 0 p)).coeff (Poly.biIdx α β) ≠ 0 at hc
    rw [MvPolynomial.coeff_C_mul] at hc
    have hc' : Poly.zcoeff (Poly.pderivZ 0 (Poly.pderivZbar 0 p)) α β ≠ 0 :=
      right_ne_zero_of_mul hc
    rw [Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar] at hc'
    have hc_p : Poly.zcoeff p (α + Pi.single 0 1) (β + Pi.single 0 1) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hc')
    have hsum := hdeg_p _ _ hc_p
    simp only [Pi.add_apply, Pi.single_eq_same] at hsum
    omega
  -- 3. Δg is strictly positive somewhere on the unit circle [0, 2π].
  have hex_pos : ∃ φ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < Laplacian.laplacian g (Complex.exp (Complex.I * (φ₀ : ℂ))) := by
    by_contra hnone
    push Not at hnone
    have hcircle_zero : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Poly.zeval q (fun _ => Complex.exp (Complex.I * (φ : ℂ))) = 0 := by
      intro φ hφ
      have h0 : Laplacian.laplacian g (Complex.exp (Complex.I * (φ : ℂ))) = 0 :=
        le_antisymm (hnone φ hφ) (hlap_nn _)
      rw [← hlap_eq, h0, Complex.ofReal_zero]
    apply hlap_ne
    funext ζ
    apply Complex.ofReal_injective
    simp only [Pi.zero_apply, Complex.ofReal_zero]
    rw [hlap_eq ζ]
    by_cases hζ : ζ = 0
    · subst hζ
      by_cases hm2 : m = 2
      · have h0_eq_1 : Poly.zeval q (fun _ => (0 : ℂ)) = Poly.zeval q (fun _ => (1 : ℂ)) := by
          have hhom0 : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) ((0 : ℕ) : ℝ) q := by
            simpa [hm2] using hq_hom
          have hmul0 := zeval_homog_real_mul hhom0 0 1
          simpa using hmul0
        have h1 : Poly.zeval q (fun _ => (1 : ℂ)) = 0 := by
          simpa using hcircle_zero 0 ⟨le_rfl, Real.two_pi_pos.le⟩
        rw [h0_eq_1, h1]
      · have hd_pos : m - 2 ≠ 0 := by omega
        have hmul0 := zeval_homog_real_mul hq_hom 0 1
        simpa [zero_pow hd_pos] using hmul0
    · have hr_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      let u : ℂ := ζ / (‖ζ‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, div_self hr_pos.ne']
      have hru : (‖ζ‖ : ℂ) * u = ζ := by
        dsimp [u]
        exact mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      obtain ⟨φ, hφ, hexp⟩ := exists_Icc_two_pi_exp_eq_of_norm_one hu_norm
      rw [← hru, zeval_homog_real_mul hq_hom ‖ζ‖ u, ← hexp, hcircle_zero φ hφ, mul_zero]
  -- 4. Integral positivity on [0, 2π] and homogeneous circle-average evaluation at ζ = 1.
  have hlap_cont : Continuous (Laplacian.laplacian g) :=
    (contDiff_of_zeval_eq (k := ∞) hlap_eq).continuous
  have hint_pos :
      0 < (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Laplacian.laplacian g (Complex.exp (Complex.I * (φ : ℂ)) * 1) := by
    refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
    refine intervalIntegral.integral_pos Real.two_pi_pos ?_ ?_ ?_
    · exact (hlap_cont.comp (by fun_prop)).continuousOn
    · intro φ _
      exact hlap_nn _
    · obtain ⟨φ₀, hφ₀, hpos₀⟩ := hex_pos
      exact ⟨φ₀, hφ₀, by simpa using hpos₀⟩
  rw [circle_average_homog_real hq_hom hlap_eq 1] at hint_pos
  have hm_sub_even : Even (m - 2) := by
    by_contra hodd
    simp [hodd] at hint_pos
  obtain ⟨j, hj⟩ := hm_sub_even
  have hm_even : Even m := ⟨j + 1, by omega⟩
  have hk_sub : (m - 2) / 2 = j := by omega
  have hk_div : m / 2 = j + 1 := by omega
  simp only [Even, show ∃ r, m - 2 = r + r from ⟨j, hj⟩, ↓reduceIte, norm_one, one_pow,
    mul_one, hk_sub] at hint_pos
  have hzcoeff_q :
      Poly.zcoeff q (fun _ => j) (fun _ => j) =
        4 * ((j + 1 : ℕ) : ℂ) ^ 2 * Poly.zcoeff p (fun _ => j + 1) (fun _ => j + 1) := by
    change (MvPolynomial.C 4 * Poly.pderivZ 0 (Poly.pderivZbar 0 p)).coeff
        (Poly.biIdx (fun _ => j) (fun _ => j)) = _
    rw [MvPolynomial.coeff_C_mul]
    change 4 * Poly.zcoeff (Poly.pderivZ 0 (Poly.pderivZbar 0 p)) (fun _ => j) (fun _ => j) = _
    rw [Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar]
    have hadd : ((fun _ : Fin 1 => j) + Pi.single 0 1) = fun _ => j + 1 := by
      funext i; rw [Subsingleton.elim i 0]; simp
    rw [hadd]
    push_cast
    ring
  rw [hzcoeff_q] at hint_pos
  have hre_q :
      (4 * ((j + 1 : ℕ) : ℂ) ^ 2 * Poly.zcoeff p (fun _ => j + 1) (fun _ => j + 1)).re =
        (4 * ((j + 1 : ℕ) : ℝ) ^ 2) *
          (Poly.zcoeff p (fun _ => j + 1) (fun _ => j + 1)).re := by
    have hcast : (4 * ((j + 1 : ℕ) : ℂ) ^ 2 : ℂ) = ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre_q] at hint_pos
  have hfac_pos : 0 < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hc_pos : 0 < (Poly.zcoeff p (fun _ => j + 1) (fun _ => j + 1)).re :=
    pos_of_mul_pos_right hint_pos hfac_pos.le
  rw [hk_div]
  exact ⟨hm_ge2, hm_even, hc_pos⟩

/-- `Cn 1 → ℝ` counterpart of `even_and_diag_zcoeff_pos_of_homog_laplacian_nonneg`. -/
theorem even_and_diag_zcoeff_pos_of_homog_cn1_laplacian_nonneg
    {m : ℕ} {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hlap_nn : ∀ z : Cn 1, 0 ≤ Laplacian.laplacian g z)
    (hlap_ne : Laplacian.laplacian g ≠ 0) :
    2 ≤ m ∧ Even m ∧ 0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re := by
  let gC : ℂ → ℝ := fun ζ => g (cn1OfC ζ)
  have hgC : ∀ ζ : ℂ, (gC ζ : ℂ) = Poly.zeval p (fun _ => ζ) := by
    intro ζ
    simpa [gC, cplx] using congrFun hg (cn1OfC ζ)
  have hg_smooth : ContDiff ℝ 2 g := contDiff_of_cplx_eq_toFn hg
  have hlap_bridge : ∀ ζ : ℂ, Laplacian.laplacian gC ζ = Laplacian.laplacian g (cn1OfC ζ) := by
    intro ζ
    have hgC_smooth : ContDiff ℝ 2 gC := contDiff_of_zeval_eq hgC
    have h1 := (hgC_smooth.contDiffAt (x := ζ)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx gC) ζ = (Laplacian.laplacian gC ζ : ℂ) at h1
    have h2 := (hg_smooth.contDiffAt (x := cn1OfC ζ)).laplacian_CLM_comp_left
      (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx g) (cn1OfC ζ) =
      (Laplacian.laplacian g (cn1OfC ζ) : ℂ) at h2
    have hc1 : cplx gC = fun w => Poly.zeval p (fun _ => w) := funext hgC
    rw [hc1, Poly.laplacian_zeval] at h1
    rw [hg, Poly.laplacian_toFn, Poly.toFn_cn1OfC] at h2
    exact Complex.ofReal_injective (h1.symm.trans h2)
  refine even_and_diag_zcoeff_pos_of_homog_laplacian_nonneg hp hgC
    (fun ζ => by rw [hlap_bridge]; exact hlap_nn _) ?_
  intro h0
  apply hlap_ne
  funext z
  rw [← cn1OfC_coord_zero z, ← hlap_bridge]
  exact congrFun h0 (z 0)

/-- `c84:aux:W3-scaling` Step 9 adapter on `ℂ²`: if `f̂(ζ, θ) = (Im θ)^l g(ζ)` (`z 0 = ζ`,
`z 1 = θ`) is plurisubharmonic on `ℂ²`, where `g : ℂ → ℝ` is represented by `p : Poly (Fin 1)`
homogeneous of even degree `m`, then with `c := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re`,
the circle average `circleAvgFin2Coord0 f̂` equals `(ζ, θ) ↦ c * (Im θ)^l * ‖ζ‖^m` and is
plurisubharmonic on `ℂ²` (`IsPshOn Set.univ`). -/
theorem isPshOn_fin2_im_pow_mul_norm_pow_of_homog
    {l m : ℕ} (hm : Even m) {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hpsh : C84.IsPshOn Set.univ (fun z : Cn 2 => (z 1).im ^ l * g (z 0))) :
    let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
    (∀ z : Cn 2,
      circleAvgFin2Coord0 (fun w : Cn 2 => (w 1).im ^ l * g (w 0)) z =
        c * (z 1).im ^ l * ‖z 0‖ ^ m) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c * (z 1).im ^ l * ‖z 0‖ ^ m) := by
  dsimp only
  let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
  let fHat : Cn 2 → ℝ := fun z => (z 1).im ^ l * g (z 0)
  let imPoly1 : Poly (Fin 2) := MvPolynomial.C (-(Complex.I / 2)) * (Poly.z 1 - Poly.zbar 1)
  let p0 : Poly (Fin 2) :=
    MvPolynomial.rename
      (Sum.elim (fun _ : Fin 1 => Sum.inl (0 : Fin 2)) (fun _ : Fin 1 => Sum.inr (0 : Fin 2))) p
  let P_fHat : Poly (Fin 2) := imPoly1 ^ l * p0
  have him_eval : ∀ z : Cn 2, Poly.toFn imPoly1 z = ((z 1).im : ℂ) := by
    intro z
    have hdiff : z 1 - conj (z 1) = 2 * Complex.I * ((z 1).im : ℂ) := by
      apply Complex.ext <;> simp
      ring
    simp only [imPoly1, Poly.toFn, Poly.zeval, map_mul, map_sub, MvPolynomial.eval_C,
      Poly.z, Poly.zbar, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    change -(Complex.I / 2) * (z 1 - conj (z 1)) = ((z 1).im : ℂ)
    rw [hdiff]
    ring_nf
    simp [Complex.I_sq]
  have hp0_eval : ∀ z : Cn 2, Poly.toFn p0 z = (g (z 0) : ℂ) := by
    intro z
    rw [hg (z 0)]
    simp only [p0, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
    apply congrArg (fun f => MvPolynomial.eval f p)
    funext s
    cases s <;> rfl
  have hfHat_poly : cplx fHat = Poly.toFn P_fHat := by
    funext z
    simp only [fHat, cplx, Complex.ofReal_mul, Complex.ofReal_pow, P_fHat]
    have hmul : Poly.toFn (imPoly1 ^ l * p0) z = (Poly.toFn imPoly1 z) ^ l * Poly.toFn p0 z := by
      simp [Poly.toFn, Poly.zeval]
    rw [hmul, him_eval z, hp0_eval z]
  obtain ⟨_, _, _, hpsh_avg0, _⟩ := isPshOn_circleAvgCoord 0 hfHat_poly hpsh
  have hpsh_avg : C84.IsPshOn Set.univ (circleAvgFin2Coord0 fHat) := by
    rwa [circleAvgFin2Coord0_eq]
  have havg_eq : ∀ z : Cn 2,
      circleAvgFin2Coord0 fHat z = c * (z 1).im ^ l * ‖z 0‖ ^ m := by
    intro z
    simp only [circleAvgFin2Coord0, fHat]
    have hfn :
        (fun φ : ℝ =>
          ((Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * z 0, z 1] : Cn 2) 1).im ^ l *
            g ((Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * z 0, z 1] : Cn 2) 0)) =
          fun φ : ℝ => (z 1).im ^ l * g (Complex.exp (Complex.I * (φ : ℂ)) * z 0) := by
      funext φ
      simp
    rw [hfn, intervalIntegral.integral_const_mul]
    have hg_avg := circle_average_homog_real hp hg (z 0)
    simp only [hm, ↓reduceIte] at hg_avg
    calc (2 * Real.pi)⁻¹ *
            ((z 1).im ^ l * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              g (Complex.exp (Complex.I * (φ : ℂ)) * z 0))
        = (z 1).im ^ l *
            ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              g (Complex.exp (Complex.I * (φ : ℂ)) * z 0)) := by ring
      _ = (z 1).im ^ l * (c * ‖z 0‖ ^ m) := by rw [hg_avg]
      _ = c * (z 1).im ^ l * ‖z 0‖ ^ m := by ring
  have hfn_eq : circleAvgFin2Coord0 fHat = fun z : Cn 2 => c * (z 1).im ^ l * ‖z 0‖ ^ m :=
    funext havg_eq
  rw [hfn_eq] at hpsh_avg
  exact ⟨havg_eq, hpsh_avg⟩

/-- Parameter-space (`Cn 1 × Cn 1`, `IsPshParam`) counterpart of
`isPshOn_fin2_im_pow_mul_norm_pow_of_homog`. -/
theorem isPshParam_fin1_im_pow_mul_norm_pow_of_homog
    {l m : ℕ} (hm : Even m) {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hpsh : C84.IsPshParam (fun x : Cn 1 × Cn 1 => (x.2 0).im ^ l * g x.1)) :
    let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
    (∀ x : Cn 1 × Cn 1,
      circleAvgParam (fun y : Cn 1 × Cn 1 => (y.2 0).im ^ l * g y.1) x =
        c * (x.2 0).im ^ l * ‖x.1 0‖ ^ m) ∧
      C84.IsPshParam (fun x : Cn 1 × Cn 1 => c * (x.2 0).im ^ l * ‖x.1 0‖ ^ m) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c * (z 1).im ^ l * ‖z 0‖ ^ m) := by
  dsimp only
  let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
  let gC : ℂ → ℝ := fun ζ => g (cn1OfC ζ)
  have hgC : ∀ ζ : ℂ, (gC ζ : ℂ) = Poly.zeval p (fun _ => ζ) := by
    intro ζ
    simpa [gC, cplx] using congrFun hg (cn1OfC ζ)
  have hpsh2 : C84.IsPshOn Set.univ (fun z : Cn 2 => (z 1).im ^ l * gC (z 0)) :=
    isPshParam_fin1_iff_isPshOn_fin2.mp hpsh
  obtain ⟨havg2, hpsh_out2⟩ := isPshOn_fin2_im_pow_mul_norm_pow_of_homog hm hp hgC hpsh2
  have hpsh_param : C84.IsPshParam (fun x : Cn 1 × Cn 1 => c * (x.2 0).im ^ l * ‖x.1 0‖ ^ m) :=
    isPshParam_fin1_iff_isPshOn_fin2.mpr hpsh_out2
  refine ⟨fun x => ?_, hpsh_param, hpsh_out2⟩
  have h := havg2 (Cn.mk ![x.1 0, x.2 0])
  simp only [circleAvgFin2Coord0, circleAvgParam] at h ⊢
  have hfn :
      (fun φ : ℝ => (x.2 0).im ^ l * g (Complex.exp (Complex.I * (φ : ℂ)) • x.1)) =
        fun φ : ℝ =>
          ((Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * (Cn.mk ![x.1 0, x.2 0] : Cn 2) 0,
            (Cn.mk ![x.1 0, x.2 0] : Cn 2) 1] : Cn 2) 1).im ^ l *
          gC ((Cn.mk ![Complex.exp (Complex.I * (φ : ℂ)) * (Cn.mk ![x.1 0, x.2 0] : Cn 2) 0,
            (Cn.mk ![x.1 0, x.2 0] : Cn 2) 1] : Cn 2) 0) := by
    funext φ
    have hx1 : Complex.exp (Complex.I * (φ : ℂ)) • x.1 =
        cn1OfC (Complex.exp (Complex.I * (φ : ℂ)) * x.1 0) := by
      apply Cn.ext; intro j
      rw [Subsingleton.elim j 0]
      simp
    simp [gC, hx1]
  rw [hfn]
  simpa using h

end DownstreamAdapters

end Catlin.Standard.Psh

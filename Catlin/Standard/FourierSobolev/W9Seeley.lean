import Mathlib

/-!
# Catlin.Standard.FourierSobolev.W9Seeley

Seeley's `C^∞` half-space extension theorem (R. T. Seeley, Proc. AMS 15 (1964), 625–626) for
`found:W9-seeley` (`Catlin/Cited/W9Seeley.lean`) and `c83:aux:W9-smooth-extension`:

* Explicit construction of Seeley's rapidly decaying moment sequence `seeleyCoeff : ℕ → ℝ`
  satisfying `∑' k, |seeleyCoeff k| * (2 ^ k) ^ p < ∞` and `∑' k, seeleyCoeff k * (-(2 ^ k)) ^ p = 1`
  for every `p : ℕ`, proved via the functional equation `seeleyEFun z = (1 - z) * seeleyEFun (z / 2)`.
* Smooth cutoff `seeleyCutoff t = Real.smoothTransition (2 - t)` equal to `1` on `(-∞, 1]` and `0`
  on `[2, ∞)`.
* Seeley extension operator `seeleyExtend c f` on `E × ℝ → F` for any finite-dimensional real
  normed space `E` and real Banach space `F`, proving `ContDiff ℝ ∞ (seeleyExtend seeleyCoeff f)`
  and agreement with `f` on `E × (-∞, 0]`.
* Basis-partial and Euclidean coordinate-split adapters matching both `C83.W9.SmoothOnHalfSpaceW9`
  (`C87.ChartSpace n = TangentialSpace (2 * n - 1) × ℝ`) and `EuclideanSpace ℝ (Fin N)`.
-/

set_option autoImplicit false

universe u uE uF

open scoped ContDiff Topology
open Set Filter Metric

namespace Catlin.Standard.FourierSobolev

/-! ## 1. Seeley moment sequence (`∑ a_k (-2^k)^p = 1`) -/

section SeeleySequence

/-- Partial product `∏_{j=1}^r (2^j - 1)` used in the power series for `E(z)`. -/
def seeleyProd : ℕ → ℕ
  | 0 => 1
  | r + 1 => seeleyProd r * (2 ^ (r + 1) - 1)

theorem seeleyProd_pos : ∀ r : ℕ, 0 < seeleyProd r
  | 0 => Nat.one_pos
  | r + 1 => Nat.mul_pos (seeleyProd_pos r) (Nat.sub_pos_of_lt (by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos r)))

theorem seeleyProd_mono (r : ℕ) : seeleyProd r ≤ seeleyProd (r + 1) := by
  change seeleyProd r ≤ seeleyProd r * (2 ^ (r + 1) - 1)
  exact Nat.le_mul_of_pos_right (seeleyProd r) (Nat.sub_pos_of_lt (by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos r)))

private theorem nat_two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩

private theorem nat_two_dvd_succ_mul (n : ℕ) : 2 ∣ (n + 1) * n := by
  simpa only [Nat.add_sub_cancel] using nat_two_dvd_mul_pred (n + 1)

private theorem nat_tri_succ (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1' : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' (nat_two_dvd_succ_mul k)
    have h2' : 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) :=
      Nat.mul_div_cancel' (nat_two_dvd_succ_mul (k + 1))
    have hmul : 2 * ((k + 1) * k / 2 + (k + 1)) = 2 * ((k + 1 + 1) * (k + 1) / 2) := by
      rw [mul_add, h1', h2']
      ring
    omega

theorem seeleyProd_ge_two_pow : ∀ r : ℕ, 2 ^ (r * (r - 1) / 2) ≤ seeleyProd r
  | 0 => by simp [seeleyProd]
  | r + 1 => by
    have hpow : 2 ^ r ≤ 2 ^ (r + 1) - 1 := by
      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    calc 2 ^ ((r + 1) * r / 2)
        = 2 ^ (r * (r - 1) / 2 + r) := by rw [nat_tri_succ]
      _ = 2 ^ (r * (r - 1) / 2) * 2 ^ r := pow_add 2 _ r
      _ ≤ seeleyProd r * (2 ^ (r + 1) - 1) :=
          Nat.mul_le_mul (seeleyProd_ge_two_pow r) hpow
      _ = seeleyProd (r + 1) := rfl

/-- Coefficients `e_i = (-1)^i * 2^i / ∏_{j=1}^i (2^j - 1)` of the entire function `E(z)`. -/
noncomputable def seeleyE (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (2 : ℝ) ^ i / (seeleyProd i : ℝ)

theorem norm_seeleyE_le (i : ℕ) :
    ‖seeleyE i‖ ≤ (2 : ℝ) ^ i / (2 : ℝ) ^ (i * (i - 1) / 2) := by
  rw [seeleyE, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  gcongr
  exact_mod_cast seeleyProd_ge_two_pow i

private theorem two_pow_tri_ge_mul (K i : ℕ) (hi : 2 * K + 2 ≤ i) :
    K * i ≤ i * (i - 1) / 2 := by
  have h1 : 2 * (K * i) ≤ i * (i - 1) := by
    calc 2 * (K * i) = i * (2 * K) := by ring
      _ ≤ i * (i - 1) := Nat.mul_le_mul_left i (by omega)
  omega

/-- Super-exponential summability of `A ^ i / 2 ^ (i * (i - 1) / 2)` for any `A ≥ 0`. -/
theorem summable_pow_div_two_tri (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun i : ℕ => A ^ i / (2 : ℝ) ^ (i * (i - 1) / 2)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (A + 1))
  have hK_pow : 2 * (A + 1) ≤ (2 : ℝ) ^ K := by
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_pow_self (n := K) (by norm_num : 1 < 2)).le
    exact hK.le.trans hK_le
  have hgeom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Filter.eventually_cofinite]
  have hsub : {i : ℕ | ¬ ‖A ^ i / (2 : ℝ) ^ (i * (i - 1) / 2)‖ ≤ (1 / 2 : ℝ) ^ i} ⊆
      Finset.range (2 * K + 2) := by
    intro i hi
    simp only [Set.mem_ofPred_eq, not_le] at hi ⊢
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    have hi_ge : 2 * K + 2 ≤ i := Nat.le_of_not_lt hnot
    have htri : K * i ≤ i * (i - 1) / 2 := two_pow_tri_ge_mul K i hi_ge
    have hden : ((2 : ℝ) ^ K) ^ i ≤ (2 : ℝ) ^ (i * (i - 1) / 2) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) htri
    have hnum : A ^ i ≤ (1 / 2 : ℝ) ^ i * ((2 : ℝ) ^ K) ^ i := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hA ?_ i
      calc A ≤ A + 1 := by linarith
        _ = (1 / 2 : ℝ) * (2 * (A + 1)) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ K := by gcongr
    have hle : ‖A ^ i / (2 : ℝ) ^ (i * (i - 1) / 2)‖ ≤ (1 / 2 : ℝ) ^ i := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc A ^ i / (2 : ℝ) ^ (i * (i - 1) / 2)
          ≤ ((1 / 2 : ℝ) ^ i * ((2 : ℝ) ^ K) ^ i) / ((2 : ℝ) ^ K) ^ i :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (1 / 2 : ℝ) ^ i := by
            have hne : ((2 : ℝ) ^ K) ^ i ≠ 0 := by positivity
            field_simp [hne]
    exact (not_lt_of_ge hle) hi
  exact (Finset.finite_toSet _).subset hsub

/-- Super-exponential summability of `‖seeleyE i‖ * |R| ^ i` for every `R : ℝ`. -/
theorem summable_norm_seeleyE_mul_pow (R : ℝ) :
    Summable (fun i : ℕ => ‖seeleyE i‖ * |R| ^ i) := by
  have hdom := summable_pow_div_two_tri (2 * |R|) (by positivity)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hdom
  calc ‖seeleyE i‖ * |R| ^ i
      ≤ ((2 : ℝ) ^ i / (2 : ℝ) ^ (i * (i - 1) / 2)) * |R| ^ i := by
        gcongr; exact norm_seeleyE_le i
    _ = (2 * |R|) ^ i / (2 : ℝ) ^ (i * (i - 1) / 2) := by
        rw [mul_pow, div_mul_eq_mul_div]

theorem summable_seeleyE_mul_pow (z : ℝ) : Summable (fun i : ℕ => seeleyE i * z ^ i) := by
  refine .of_norm ?_
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs] using summable_norm_seeleyE_mul_pow z

/-- Entire function `E(z) = ∑' i, seeleyE i * z ^ i`. -/
noncomputable def seeleyEFun (z : ℝ) : ℝ :=
  ∑' i : ℕ, seeleyE i * z ^ i

theorem seeleyE_half_step (i : ℕ) :
    seeleyE (i + 1) * (1 / 2 : ℝ) ^ (i + 1) - seeleyE i * (1 / 2 : ℝ) ^ i = seeleyE (i + 1) := by
  simp only [seeleyE]
  have hp0 : (seeleyProd i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (seeleyProd_pos i).ne'
  have hprod : (seeleyProd (i + 1) : ℝ) = (seeleyProd i : ℝ) * ((2 : ℝ) ^ (i + 1) - 1) := by
    simp only [seeleyProd, Nat.cast_mul]
    congr 1
    have hle : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h2 : (2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h2' : (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := by
    rw [← mul_pow]; norm_num
  calc ((-1 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (i + 1) / (seeleyProd (i + 1) : ℝ)) * (1 / 2 : ℝ) ^ (i + 1)
        - ((-1 : ℝ) ^ i * (2 : ℝ) ^ i / (seeleyProd i : ℝ)) * (1 / 2 : ℝ) ^ i
      = (-1 : ℝ) ^ (i + 1) / (seeleyProd (i + 1) : ℝ) - (-1 : ℝ) ^ i / (seeleyProd i : ℝ) := by
          rw [div_mul_eq_mul_div, mul_assoc, h2, mul_one,
            div_mul_eq_mul_div, mul_assoc, h2', mul_one]
    _ = (-1 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (i + 1) / (seeleyProd (i + 1) : ℝ) := by
          rw [hprod, pow_succ (-1 : ℝ) i]
          have h2sub : (2 : ℝ) ^ (i + 1) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos i)
            linarith
          field_simp [hp0, h2sub]
          ring

/-- Functional equation `E(z) = (1 - z) * E(z / 2)`. -/
theorem seeleyEFun_eq (z : ℝ) : seeleyEFun z = (1 - z) * seeleyEFun (z / 2) := by
  have hs1 : Summable (fun i : ℕ => seeleyE i * (z / 2) ^ i) := summable_seeleyE_mul_pow (z / 2)
  have hs2 : Summable (fun i : ℕ => z * (seeleyE i * (z / 2) ^ i)) := hs1.mul_left z
  have hs_shift : Summable (fun i : ℕ => seeleyE (i + 1) * (z / 2) ^ (i + 1)) :=
    (summable_nat_add_iff 1).2 hs1
  have hz : seeleyEFun z =
      seeleyE 0 * z ^ 0 + ∑' i : ℕ, seeleyE (i + 1) * z ^ (i + 1) :=
    (summable_seeleyE_mul_pow z).tsum_eq_zero_add
  have h1 : seeleyEFun (z / 2) =
      seeleyE 0 * (z / 2) ^ 0 + ∑' i : ℕ, seeleyE (i + 1) * (z / 2) ^ (i + 1) :=
    hs1.tsum_eq_zero_add
  have h2 : z * seeleyEFun (z / 2) = ∑' i : ℕ, z * (seeleyE i * (z / 2) ^ i) := by
    simpa only [seeleyEFun] using
      (tsum_mul_left (a := z) (f := fun i : ℕ => seeleyE i * (z / 2) ^ i)).symm
  have hsub : (∑' i : ℕ, seeleyE (i + 1) * (z / 2) ^ (i + 1)) -
      (∑' i : ℕ, z * (seeleyE i * (z / 2) ^ i)) =
      ∑' i : ℕ, seeleyE (i + 1) * z ^ (i + 1) := by
    rw [← hs_shift.tsum_sub hs2]
    refine tsum_congr fun i => ?_
    have hz1 : (z / 2) ^ (i + 1) = (1 / 2 : ℝ) ^ (i + 1) * z ^ (i + 1) := by
      rw [div_eq_mul_inv, mul_pow, one_div]; ring
    have hz2 : z * (seeleyE i * (z / 2) ^ i) = (seeleyE i * (1 / 2 : ℝ) ^ i) * z ^ (i + 1) := by
      rw [div_eq_mul_inv, mul_pow, one_div, pow_succ]; ring
    rw [hz1, hz2, ← mul_assoc, ← sub_mul, seeleyE_half_step]
  calc seeleyEFun z
      = seeleyE 0 * z ^ 0 + ∑' i : ℕ, seeleyE (i + 1) * z ^ (i + 1) := hz
    _ = seeleyE 0 * (z / 2) ^ 0 +
          ((∑' i : ℕ, seeleyE (i + 1) * (z / 2) ^ (i + 1)) -
            ∑' i : ℕ, z * (seeleyE i * (z / 2) ^ i)) := by
          simp only [pow_zero, mul_one, hsub]
    _ = (1 - z) * seeleyEFun (z / 2) := by
          have hmul_sub : (1 - z) * seeleyEFun (z / 2) =
              seeleyEFun (z / 2) - z * seeleyEFun (z / 2) := by ring
          rw [hmul_sub, h2, h1]
          ring

theorem seeleyEFun_two_pow : ∀ p : ℕ, seeleyEFun ((2 : ℝ) ^ p) = 0
  | 0 => by rw [pow_zero, seeleyEFun_eq]; ring
  | p + 1 => by
    rw [seeleyEFun_eq]
    have hdiv : (2 : ℝ) ^ (p + 1) / 2 = (2 : ℝ) ^ p := by
      rw [pow_succ]; ring
    rw [hdiv, seeleyEFun_two_pow p, mul_zero]

theorem seeleyEFun_half_ge : (2 / 7 : ℝ) ≤ seeleyEFun (1 / 2) := by
  have hs : Summable (fun i : ℕ => seeleyE i * (1 / 2 : ℝ) ^ i) := summable_seeleyE_mul_pow (1 / 2)
  have hterm : ∀ i : ℕ, seeleyE i * (1 / 2 : ℝ) ^ i = (-1 : ℝ) ^ i / (seeleyProd i : ℝ) := by
    intro i
    simp only [seeleyE]
    have h2 : (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
    rw [div_mul_eq_mul_div, mul_assoc, h2, mul_one]
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, seeleyE i * (1 / 2 : ℝ) ^ i)
      atTop (𝓝 (seeleyEFun (1 / 2))) := hs.hasSum.tendsto_sum_nat
  refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨4, fun N hN => ?_⟩)
  have hpair_ge : ∀ m : ℕ,
      (2 / 7 : ℝ) ≤ ∑ i ∈ Finset.range (2 * (m + 2)), ((-1 : ℝ) ^ i / (seeleyProd i : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, seeleyProd]
      norm_num
    | succ m ih =>
      have heq : 2 * (m + 1 + 2) = 2 * (m + 2) + 2 := by ring
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hpair : 0 ≤ (-1 : ℝ) ^ (2 * (m + 2)) / (seeleyProd (2 * (m + 2)) : ℝ) +
          (-1 : ℝ) ^ (2 * (m + 2) + 1) / (seeleyProd (2 * (m + 2) + 1) : ℝ) := by
        have hpos1 : (0 : ℝ) < seeleyProd (2 * (m + 2)) := Nat.cast_pos.mpr (seeleyProd_pos _)
        have hle : (seeleyProd (2 * (m + 2)) : ℝ) ≤ seeleyProd (2 * (m + 2) + 1) := by
          exact_mod_cast seeleyProd_mono (2 * (m + 2))
        have hpow_even : (-1 : ℝ) ^ (2 * (m + 2)) = 1 := by
          rw [pow_mul, neg_one_sq, one_pow]
        have hpow_odd : (-1 : ℝ) ^ (2 * (m + 2) + 1) = -1 := by
          rw [pow_succ, hpow_even, one_mul]
        rw [hpow_even, hpow_odd, neg_div, ← sub_eq_add_neg, sub_nonneg]
        exact one_div_le_one_div_of_le hpos1 hle
      linarith
  have hsum_eq : ∑ i ∈ Finset.range N, seeleyE i * (1 / 2 : ℝ) ^ i =
      ∑ i ∈ Finset.range N, ((-1 : ℝ) ^ i / (seeleyProd i : ℝ)) :=
    Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum_eq]
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hN2 : N = 2 * (m + 2) := by omega
    rw [hN2]
    exact hpair_ge m
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hN2 : N = 2 * (m + 2) + 1 := by omega
    rw [hN2, Finset.sum_range_succ]
    have heven_pos : 0 ≤ (-1 : ℝ) ^ (2 * (m + 2)) / (seeleyProd (2 * (m + 2)) : ℝ) := by
      have hpow_even : (-1 : ℝ) ^ (2 * (m + 2)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hpow_even]
      positivity
    linarith [hpair_ge m]

theorem seeleyEFun_half_pos : 0 < seeleyEFun (1 / 2) :=
  lt_of_lt_of_le (by norm_num) seeleyEFun_half_ge

/-- Generic differentiability of an entire real power series `∑' i, c i * z ^ i`. -/
private theorem differentiable_powerSeries (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, Summable (fun i : ℕ => ‖c i‖ * |R| ^ i)) :
    Differentiable ℝ (fun z : ℝ => ∑' i : ℕ, c i * z ^ i) := by
  intro z
  have hR1 : (1 : ℝ) ≤ |z| + 1 := by linarith [abs_nonneg z]
  have hR0 : 0 < |z| + 1 := by linarith
  let R : ℝ := |z| + 1
  have hu : Summable (fun i : ℕ => ‖c i‖ * (i : ℝ) * R ^ (i - 1)) := by
    have h2R : |2 * R| = 2 * R := abs_of_pos (by positivity)
    have hbd : Summable (fun i : ℕ => ‖c i‖ * (2 * R) ^ i) := by
      simpa [h2R] using hc (2 * R)
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hbd
    rcases i with _ | i
    · simp
    · have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
        exact_mod_cast (Nat.lt_pow_self (n := i + 1) (by norm_num : 1 < 2)).le
      have hRi : R ^ i ≤ R ^ (i + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hR1
      calc ‖c (i + 1)‖ * ((i + 1 : ℕ) : ℝ) * R ^ (i + 1 - 1)
          = ‖c (i + 1)‖ * ((i + 1 : ℕ) : ℝ) * R ^ i := by simp
        _ ≤ ‖c (i + 1)‖ * (2 : ℝ) ^ (i + 1) * R ^ (i + 1) := by gcongr
        _ = ‖c (i + 1)‖ * (2 * R) ^ (i + 1) := by rw [mul_pow]; ring
  let g : ℕ → ℝ → ℝ := fun i x => c i * x ^ i
  let g' : ℕ → ℝ → ℝ := fun i x => c i * ((i : ℝ) * x ^ (i - 1))
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR0⟩
  have hz_mem : z ∈ Ioo (-R) R := abs_lt.mp (by linarith [abs_nonneg z])
  have hg0 : Summable (fun i => g i 0) := by
    refine .of_norm ?_
    simpa [g] using hc 0
  have hderiv := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    hu isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => (hasDerivAt_pow i y).const_mul (c i))
    (fun i y hy => by
      have hyR : |y| ≤ R := (abs_lt.mpr hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (c i),
        abs_of_nonneg (Nat.cast_nonneg i), abs_pow]
      change ‖c i‖ * ((i : ℝ) * |y| ^ (i - 1)) ≤ ‖c i‖ * (i : ℝ) * R ^ (i - 1)
      rw [← mul_assoc]
      gcongr)
    h0_mem hg0 hz_mem
  exact hderiv.differentiableAt

theorem differentiable_seeleyEFun : Differentiable ℝ seeleyEFun :=
  differentiable_powerSeries seeleyE summable_norm_seeleyE_mul_pow

theorem deriv_seeleyEFun_two_pow (k : ℕ) :
    -(2 : ℝ) ^ k * deriv seeleyEFun ((2 : ℝ) ^ k) =
      (-1 : ℝ) ^ k * (seeleyProd k : ℝ) * seeleyEFun (1 / 2) := by
  have hEq : seeleyEFun = fun z => (1 - z) * seeleyEFun (z / 2) := funext seeleyEFun_eq
  induction k with
  | zero =>
    have hd1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun z : ℝ => seeleyEFun (z / 2))
        (deriv seeleyEFun (1 / 2) * (1 / 2)) 1 := by
      have hdiv : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) 1 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (1 : ℝ)).mul_const (1 / 2 : ℝ)
      exact (differentiable_seeleyEFun (1 / 2)).hasDerivAt.comp 1 hdiv
    have hderiv1 : deriv seeleyEFun 1 =
        -1 * seeleyEFun (1 / 2) + (1 - 1) * (deriv seeleyEFun (1 / 2) * (1 / 2)) := by
      conv_lhs => rw [hEq]
      exact (hd1.mul hd2).deriv
    have hderiv1' : deriv seeleyEFun 1 = -seeleyEFun (1 / 2) := by linarith
    simp [pow_zero, seeleyProd, hderiv1']
  | succ k ih =>
    let z : ℝ := (2 : ℝ) ^ (k + 1)
    have hz_div : z / 2 = (2 : ℝ) ^ k := by dsimp only [z]; rw [pow_succ]; ring
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => seeleyEFun (x / 2))
        (deriv seeleyEFun (z / 2) * (1 / 2)) z := by
      have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (1 / 2 : ℝ)
      exact (differentiable_seeleyEFun (z / 2)).hasDerivAt.comp z hdiv
    have hderiv : deriv seeleyEFun z =
        -1 * seeleyEFun (z / 2) + (1 - z) * (deriv seeleyEFun (z / 2) * (1 / 2)) := by
      conv_lhs => rw [hEq]
      exact (hd1.mul hd2).deriv
    rw [hz_div, seeleyEFun_two_pow k] at hderiv
    have hderiv' : deriv seeleyEFun ((2 : ℝ) ^ (k + 1)) =
        (1 - (2 : ℝ) ^ (k + 1)) * (deriv seeleyEFun ((2 : ℝ) ^ k) * (1 / 2)) := by
      change deriv seeleyEFun z = _ at hderiv
      dsimp only [z] at hderiv
      linarith
    have hprod : (seeleyProd (k + 1) : ℝ) = (seeleyProd k : ℝ) * ((2 : ℝ) ^ (k + 1) - 1) := by
      simp only [seeleyProd, Nat.cast_mul]
      congr 1
      have hle : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hstep1 : -(2 : ℝ) ^ (k + 1) * ((1 - (2 : ℝ) ^ (k + 1)) * (deriv seeleyEFun ((2 : ℝ) ^ k) * (1 / 2))) =
        -((2 : ℝ) ^ (k + 1) - 1) * (-(2 : ℝ) ^ k * deriv seeleyEFun ((2 : ℝ) ^ k)) := by
      rw [pow_succ (2 : ℝ) k]; ring
    calc -(2 : ℝ) ^ (k + 1) * deriv seeleyEFun ((2 : ℝ) ^ (k + 1))
        = -(2 : ℝ) ^ (k + 1) *
            ((1 - (2 : ℝ) ^ (k + 1)) * (deriv seeleyEFun ((2 : ℝ) ^ k) * (1 / 2))) := by
          rw [hderiv']
      _ = -((2 : ℝ) ^ (k + 1) - 1) * (-(2 : ℝ) ^ k * deriv seeleyEFun ((2 : ℝ) ^ k)) := hstep1
      _ = -((2 : ℝ) ^ (k + 1) - 1) * ((-1 : ℝ) ^ k * (seeleyProd k : ℝ) * seeleyEFun (1 / 2)) := by
          rw [ih]
      _ = (-1 : ℝ) ^ (k + 1) * (seeleyProd (k + 1) : ℝ) * seeleyEFun (1 / 2) := by
          rw [hprod, pow_succ (-1 : ℝ) k]; ring

/-- Taylor coefficients `q_{k, m}` of `Q_k(z) = E(z) / (1 - z / 2^k)`. -/
noncomputable def seeleyQ (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), seeleyE (m - j) * (1 / 2 : ℝ) ^ (k * j)

theorem seeleyQ_zero (k : ℕ) : seeleyQ k 0 = 1 := by
  simp [seeleyQ, seeleyE, seeleyProd]

theorem seeleyQ_step (k m : ℕ) :
    seeleyQ k (m + 1) - (1 / 2 : ℝ) ^ k * seeleyQ k m = seeleyE (m + 1) := by
  rw [seeleyQ, Finset.sum_range_succ', seeleyQ, Finset.mul_sum]
  simp only [Nat.sub_zero]
  have hsum : (∑ x ∈ Finset.range (m + 1), seeleyE (m + 1 - (x + 1)) * (1 / 2 : ℝ) ^ (k * (x + 1))) =
      ∑ x ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * (seeleyE (m - x) * (1 / 2 : ℝ) ^ (k * x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.succ_sub_succ, Nat.mul_add, mul_one, pow_add]
    ring
  rw [hsum]
  ring

theorem seeleyQ_eq_tail (k m : ℕ) :
    seeleyQ k m = -((1 / 2 : ℝ) ^ (k * m)) *
      ∑' i : ℕ, seeleyE (m + 1 + i) * ((2 : ℝ) ^ k) ^ (m + 1 + i) := by
  have hsum : ∑' i : ℕ, seeleyE i * ((2 : ℝ) ^ k) ^ i = 0 := seeleyEFun_two_pow k
  have hs : Summable (fun i : ℕ => seeleyE i * ((2 : ℝ) ^ k) ^ i) :=
    summable_seeleyE_mul_pow ((2 : ℝ) ^ k)
  rw [← hs.sum_add_tsum_nat_add (m + 1)] at hsum
  have hfin : ∑ i ∈ Finset.range (m + 1), seeleyE i * ((2 : ℝ) ^ k) ^ i =
      ((2 : ℝ) ^ (k * m)) * seeleyQ k m := by
    rw [seeleyQ, Finset.mul_sum, ← Finset.sum_range_reflect (fun i => seeleyE i * ((2 : ℝ) ^ k) ^ i) (m + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
    have hsub_eq : m + 1 - 1 - j = m - j := by omega
    rw [hsub_eq, mul_comm ((2 : ℝ) ^ (k * m)), mul_assoc]
    congr 1
    have hkm : k * m = k * (m - j) + k * j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj_le]
    have hne : (2 : ℝ) ^ (k * j) ≠ 0 := by positivity
    rw [hkm, pow_add, one_div, inv_pow, mul_left_comm, inv_mul_cancel₀ hne, mul_one, pow_mul]
  have hadd : ((2 : ℝ) ^ (k * m)) * seeleyQ k m =
      - ∑' i : ℕ, seeleyE (i + (m + 1)) * ((2 : ℝ) ^ k) ^ (i + (m + 1)) := by
    linarith [hsum, hfin]
  have h2ne : (2 : ℝ) ^ (k * m) ≠ 0 := by positivity
  calc seeleyQ k m = ((1 / 2 : ℝ) ^ (k * m)) * (((2 : ℝ) ^ (k * m)) * seeleyQ k m) := by
          rw [one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    _ = -((1 / 2 : ℝ) ^ (k * m)) *
          ∑' i : ℕ, seeleyE (m + 1 + i) * ((2 : ℝ) ^ k) ^ (m + 1 + i) := by
          rw [hadd]
          have hcomm : (fun i : ℕ => seeleyE (i + (m + 1)) * ((2 : ℝ) ^ k) ^ (i + (m + 1))) =
              (fun i : ℕ => seeleyE (m + 1 + i) * ((2 : ℝ) ^ k) ^ (m + 1 + i)) := by
            ext i; simp only [add_comm i (m + 1)]
          rw [hcomm]; ring

private theorem nat_tri_split (m u : ℕ) (hm : 1 ≤ m) :
    m * (m - 1) / 2 + (u + 1) * u / 2 + m * (u + 1) = (m + 1 + u) * (m + u) / 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have he1 : 2 ∣ (m' + 1) * m' := nat_two_dvd_succ_mul m'
  have he2 : 2 ∣ (u + 1) * u := nat_two_dvd_succ_mul u
  have he3 : 2 ∣ (m' + 1 + 1 + u) * (m' + 1 + u) := by
    rw [show m' + 1 + 1 + u = m' + 1 + u + 1 by ring]
    exact nat_two_dvd_succ_mul (m' + 1 + u)
  have h1 : 2 * ((m' + 1) * m' / 2) = (m' + 1) * m' := Nat.mul_div_cancel' he1
  have h2 : 2 * ((u + 1) * u / 2) = (u + 1) * u := Nat.mul_div_cancel' he2
  have h3 : 2 * ((m' + 1 + 1 + u) * (m' + 1 + u) / 2) = (m' + 1 + 1 + u) * (m' + 1 + u) :=
    Nat.mul_div_cancel' he3
  simp only [Nat.add_sub_cancel]
  have hmul : 2 * ((m' + 1) * m' / 2 + (u + 1) * u / 2 + (m' + 1) * (u + 1)) =
      2 * ((m' + 1 + 1 + u) * (m' + 1 + u) / 2) := by
    rw [mul_add, mul_add, h1, h2, h3]
    ring
  omega

noncomputable def seeleyTailConst : ℝ :=
  ∑' u : ℕ, (2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2)

theorem summable_seeleyTailConst :
    Summable (fun u : ℕ => (2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2)) := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_div_two_tri 2 (by norm_num))
  simpa only [add_comm 1 _, Nat.add_sub_cancel] using h

theorem seeleyQ_tail_bound {k m : ℕ} (hkm : k < m) :
    ‖seeleyQ k m‖ ≤
      seeleyTailConst * ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) := by
  have hm : 1 ≤ m := by omega
  have hsum_norm : Summable (fun i : ℕ => ‖seeleyE (m + 1 + i) * ((2 : ℝ) ^ k) ^ (m + 1 + i)‖) := by
    have hs := (summable_nat_add_iff (m + 1)).2 (summable_norm_seeleyE_mul_pow ((2 : ℝ) ^ k))
    refine hs.congr fun i => ?_
    have habs : |(2 : ℝ) ^ k| = (2 : ℝ) ^ k := abs_of_pos (by positivity)
    rw [add_comm i (m + 1), norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, habs]
  have h1 : ‖seeleyQ k m‖ ≤ (1 / 2 : ℝ) ^ (k * m) *
      ∑' u : ℕ, ‖seeleyE (m + 1 + u) * ((2 : ℝ) ^ k) ^ (m + 1 + u)‖ := by
    rw [seeleyQ_eq_tail, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k * m))]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) (by positivity)
  have hterm : ∀ u : ℕ,
      (1 / 2 : ℝ) ^ (k * m) * ‖seeleyE (m + 1 + u) * ((2 : ℝ) ^ k) ^ (m + 1 + u)‖ ≤
        ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) *
          ((2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2)) := by
    intro u
    have hnorm_eq : ‖seeleyE (m + 1 + u) * ((2 : ℝ) ^ k) ^ (m + 1 + u)‖ =
        ‖seeleyE (m + 1 + u)‖ * ((2 : ℝ) ^ k) ^ (m + 1 + u) := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (m + 1 + u))]
    rw [hnorm_eq]
    have hE := norm_seeleyE_le (m + 1 + u)
    have hsub : m + 1 + u - 1 = m + u := by omega
    rw [hsub] at hE
    have h2exp : (1 / 2 : ℝ) ^ (k * m) * ((2 : ℝ) ^ k) ^ (m + 1 + u) =
        (2 : ℝ) ^ (k * (u + 1)) := by
      have hexp : k * (m + 1 + u) = k * m + k * (u + 1) := by ring
      rw [← pow_mul, hexp, pow_add, one_div, inv_pow, ← mul_assoc]
      have hne : (2 : ℝ) ^ (k * m) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, one_mul]
    have hk_le : (2 : ℝ) ^ (k * (u + 1)) ≤ (2 : ℝ) ^ (m * (u + 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (u + 1) hkm.le)
    have hp1 : (2 : ℝ) ^ (m + 1 + u) = (2 : ℝ) ^ m * (2 : ℝ) ^ (u + 1) := by
      rw [show m + 1 + u = m + (u + 1) by ring, pow_add]
    have hp2 : (2 : ℝ) ^ ((m + 1 + u) * (m + u) / 2) =
        (2 : ℝ) ^ (m * (m - 1) / 2) * (2 : ℝ) ^ ((u + 1) * u / 2) * (2 : ℝ) ^ (m * (u + 1)) := by
      rw [← nat_tri_split m u hm, pow_add, pow_add]
    calc (1 / 2 : ℝ) ^ (k * m) * (‖seeleyE (m + 1 + u)‖ * ((2 : ℝ) ^ k) ^ (m + 1 + u))
        = ‖seeleyE (m + 1 + u)‖ * ((1 / 2 : ℝ) ^ (k * m) * ((2 : ℝ) ^ k) ^ (m + 1 + u)) := by ring
      _ ≤ ((2 : ℝ) ^ (m + 1 + u) / (2 : ℝ) ^ ((m + 1 + u) * (m + u) / 2)) *
            (2 : ℝ) ^ (m * (u + 1)) := by
          rw [h2exp]
          exact mul_le_mul hE hk_le (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) *
            ((2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2)) := by
          rw [hp1, hp2]
          have hne1 : (2 : ℝ) ^ (m * (m - 1) / 2) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ ((u + 1) * u / 2) ≠ 0 := by positivity
          have hne3 : (2 : ℝ) ^ (m * (u + 1)) ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
  have hrhs_sum : Summable (fun u : ℕ =>
      ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) *
        ((2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2))) :=
    summable_seeleyTailConst.mul_left _
  calc ‖seeleyQ k m‖
      ≤ ∑' u : ℕ, (1 / 2 : ℝ) ^ (k * m) * ‖seeleyE (m + 1 + u) * ((2 : ℝ) ^ k) ^ (m + 1 + u)‖ := by
        simpa only [← tsum_mul_left] using h1
    _ ≤ ∑' u : ℕ, ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) *
          ((2 : ℝ) ^ (u + 1) / (2 : ℝ) ^ ((u + 1) * u / 2)) :=
        (hsum_norm.mul_left _).tsum_le_tsum hterm hrhs_sum
    _ = seeleyTailConst * ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) := by
        rw [tsum_mul_left, seeleyTailConst, mul_comm]

theorem summable_norm_seeleyQ_mul_pow (k : ℕ) (R : ℝ) :
    Summable (fun m : ℕ => ‖seeleyQ k m‖ * |R| ^ m) := by
  have hdom : Summable (fun m : ℕ => seeleyTailConst * ((2 * |R|) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2))) :=
    (summable_pow_div_two_tri (2 * |R|) (by positivity)).mul_left seeleyTailConst
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Filter.eventually_cofinite]
  have hsub : {m : ℕ | ¬ ‖‖seeleyQ k m‖ * |R| ^ m‖ ≤
      seeleyTailConst * ((2 * |R|) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2))} ⊆ Finset.range (k + 1) := by
    intro m hm
    simp only [Set.mem_ofPred_eq, not_le] at hm ⊢
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    have hkm : k < m := Nat.lt_of_succ_le (Nat.le_of_not_lt hnot)
    have hbd : ‖‖seeleyQ k m‖ * |R| ^ m‖ ≤
        seeleyTailConst * ((2 * |R|) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖seeleyQ k m‖ * |R| ^ m
          ≤ (seeleyTailConst * ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2))) * |R| ^ m :=
            mul_le_mul_of_nonneg_right (seeleyQ_tail_bound hkm) (by positivity)
        _ = seeleyTailConst * ((2 * |R|) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) := by
            rw [mul_pow]; ring
    exact (not_lt_of_ge hbd) hm
  exact (Finset.finite_toSet _).subset hsub

theorem summable_seeleyQ_mul_pow (k : ℕ) (z : ℝ) :
    Summable (fun m : ℕ => seeleyQ k m * z ^ m) := by
  refine .of_norm ?_
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs] using summable_norm_seeleyQ_mul_pow k z

noncomputable def seeleyQFun (k : ℕ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, seeleyQ k m * z ^ m

theorem seeleyQFun_eq (k : ℕ) (z : ℝ) :
    (1 - z / (2 : ℝ) ^ k) * seeleyQFun k z = seeleyEFun z := by
  have hs1 : Summable (fun m : ℕ => seeleyQ k m * z ^ m) := summable_seeleyQ_mul_pow k z
  have hs2 : Summable (fun m : ℕ => (z / (2 : ℝ) ^ k) * (seeleyQ k m * z ^ m)) :=
    hs1.mul_left (z / (2 : ℝ) ^ k)
  have hs_shift : Summable (fun m : ℕ => seeleyQ k (m + 1) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 hs1
  have h1 : seeleyQFun k z = seeleyQ k 0 * z ^ 0 + ∑' m : ℕ, seeleyQ k (m + 1) * z ^ (m + 1) :=
    hs1.tsum_eq_zero_add
  have h2 : (z / (2 : ℝ) ^ k) * seeleyQFun k z =
      ∑' m : ℕ, (z / (2 : ℝ) ^ k) * (seeleyQ k m * z ^ m) := by
    simpa only [seeleyQFun] using
      (tsum_mul_left (a := z / (2 : ℝ) ^ k) (f := fun m : ℕ => seeleyQ k m * z ^ m)).symm
  have hsub : (∑' m : ℕ, seeleyQ k (m + 1) * z ^ (m + 1)) -
      (∑' m : ℕ, (z / (2 : ℝ) ^ k) * (seeleyQ k m * z ^ m)) =
      ∑' m : ℕ, seeleyE (m + 1) * z ^ (m + 1) := by
    rw [← hs_shift.tsum_sub hs2]
    refine tsum_congr fun m => ?_
    have hzm : (z / (2 : ℝ) ^ k) * (seeleyQ k m * z ^ m) =
        ((1 / 2 : ℝ) ^ k * seeleyQ k m) * z ^ (m + 1) := by
      rw [pow_succ z m, one_div, inv_pow]; ring
    rw [hzm, ← sub_mul, seeleyQ_step]
  have hE : seeleyEFun z = seeleyE 0 * z ^ 0 + ∑' m : ℕ, seeleyE (m + 1) * z ^ (m + 1) :=
    (summable_seeleyE_mul_pow z).tsum_eq_zero_add
  calc (1 - z / (2 : ℝ) ^ k) * seeleyQFun k z
      = seeleyQFun k z - (z / (2 : ℝ) ^ k) * seeleyQFun k z := by ring
    _ = seeleyQ k 0 * z ^ 0 +
          ((∑' m : ℕ, seeleyQ k (m + 1) * z ^ (m + 1)) -
            ∑' m : ℕ, (z / (2 : ℝ) ^ k) * (seeleyQ k m * z ^ m)) := by
          rw [h2, h1]; ring
    _ = seeleyE 0 * z ^ 0 + ∑' m : ℕ, seeleyE (m + 1) * z ^ (m + 1) := by
          rw [hsub, seeleyQ_zero]; simp [seeleyE, seeleyProd]
    _ = seeleyEFun z := hE.symm

theorem seeleyQFun_two_pow_ne {k p : ℕ} (hpk : p ≠ k) :
    seeleyQFun k ((2 : ℝ) ^ p) = 0 := by
  have h := seeleyQFun_eq k ((2 : ℝ) ^ p)
  rw [seeleyEFun_two_pow p, mul_eq_zero] at h
  rcases h with h0 | h0
  · exfalso
    have hpow_eq : (2 : ℝ) ^ p = (2 : ℝ) ^ k := by
      have hdiv : (2 : ℝ) ^ p / (2 : ℝ) ^ k = 1 := by linarith
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      exact (div_eq_one_iff_eq hne).mp hdiv
    have hnat : 2 ^ p = 2 ^ k := by exact_mod_cast hpow_eq
    exact hpk (Nat.pow_right_injective (by norm_num) hnat)
  · exact h0

theorem seeleyQFun_two_pow_eq (k : ℕ) :
    seeleyQFun k ((2 : ℝ) ^ k) =
      (-1 : ℝ) ^ k * (seeleyProd k : ℝ) * seeleyEFun (1 / 2) := by
  have hdiffQ : Differentiable ℝ (seeleyQFun k) :=
    differentiable_powerSeries (seeleyQ k) (summable_norm_seeleyQ_mul_pow k)
  let x : ℝ := (2 : ℝ) ^ k
  have hd1 : HasDerivAt (fun z : ℝ => 1 - z / (2 : ℝ) ^ k) (-(1 / (2 : ℝ) ^ k)) x := by
    have hdiv : HasDerivAt (fun z : ℝ => z / (2 : ℝ) ^ k) (1 / (2 : ℝ) ^ k) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((2 : ℝ) ^ k)⁻¹
    exact ((hasDerivAt_const x (1 : ℝ)).sub hdiv).congr_deriv (by ring)
  have hd2 : HasDerivAt (seeleyQFun k) (deriv (seeleyQFun k) x) x :=
    (hdiffQ x).hasDerivAt
  have hmul : HasDerivAt (fun z : ℝ => (1 - z / (2 : ℝ) ^ k) * seeleyQFun k z)
      (-(1 / (2 : ℝ) ^ k) * seeleyQFun k x + (1 - x / (2 : ℝ) ^ k) * deriv (seeleyQFun k) x) x :=
    hd1.mul hd2
  have hEq : (fun z : ℝ => (1 - z / (2 : ℝ) ^ k) * seeleyQFun k z) = seeleyEFun :=
    funext (seeleyQFun_eq k)
  rw [hEq] at hmul
  have hderiv_eq : deriv seeleyEFun x =
      -(1 / (2 : ℝ) ^ k) * seeleyQFun k x +
        (1 - x / (2 : ℝ) ^ k) * deriv (seeleyQFun k) x := hmul.deriv
  have hx_div : x / (2 : ℝ) ^ k = 1 := div_self (by positivity)
  rw [hx_div, sub_self, zero_mul, add_zero] at hderiv_eq
  have h2k : -(2 : ℝ) ^ k * deriv seeleyEFun x = seeleyQFun k x := by
    rw [hderiv_eq]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hne]
  rw [← h2k]
  exact deriv_seeleyEFun_two_pow k

/-- Weights `d_k = 1 / (E(1/2) * ∏_{j=1}^k (2^j - 1))`. -/
noncomputable def seeleyD (k : ℕ) : ℝ :=
  1 / (seeleyEFun (1 / 2) * (seeleyProd k : ℝ))

theorem seeleyD_pos (k : ℕ) : 0 < seeleyD k := by
  unfold seeleyD
  have h1 : 0 < seeleyEFun (1 / 2) := seeleyEFun_half_pos
  have h2 : (0 : ℝ) < seeleyProd k := Nat.cast_pos.mpr (seeleyProd_pos k)
  positivity

theorem seeleyD_le (k : ℕ) :
    seeleyD k ≤ (seeleyEFun (1 / 2))⁻¹ / (2 : ℝ) ^ (k * (k - 1) / 2) := by
  have hE : 0 < seeleyEFun (1 / 2) := seeleyEFun_half_pos
  have hprod : (2 : ℝ) ^ (k * (k - 1) / 2) ≤ (seeleyProd k : ℝ) := by
    exact_mod_cast seeleyProd_ge_two_pow k
  have hmul : seeleyEFun (1 / 2) * (2 : ℝ) ^ (k * (k - 1) / 2) ≤
      seeleyEFun (1 / 2) * (seeleyProd k : ℝ) :=
    mul_le_mul_of_nonneg_left hprod hE.le
  calc seeleyD k
      = 1 / (seeleyEFun (1 / 2) * (seeleyProd k : ℝ)) := rfl
    _ ≤ 1 / (seeleyEFun (1 / 2) * (2 : ℝ) ^ (k * (k - 1) / 2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hmul
    _ = (seeleyEFun (1 / 2))⁻¹ / (2 : ℝ) ^ (k * (k - 1) / 2) := by
        rw [one_div, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm]

/-- Seeley's sequence `a_m = ∑' k, d_k * q_{k, m}`. -/
noncomputable def seeleyCoeff (m : ℕ) : ℝ :=
  ∑' k : ℕ, seeleyD k * seeleyQ k m

private theorem seeleyQ_le_tsum_norm_seeleyE (k m : ℕ) :
    ‖seeleyQ k m‖ ≤ ∑' i : ℕ, ‖seeleyE i‖ := by
  have hME_sum : Summable (fun i : ℕ => ‖seeleyE i‖) := by
    simpa using summable_norm_seeleyE_mul_pow 1
  have h1 : ‖seeleyQ k m‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖seeleyE (m - j)‖ := by
    rw [seeleyQ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k * j) := by positivity
    rw [norm_mul, Real.norm_of_nonneg hpow_nonneg]
    have hpow : (1 / 2 : ℝ) ^ (k * j) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact mul_le_of_le_one_right (norm_nonneg _) hpow
  have h2 : (∑ j ∈ Finset.range (m + 1), ‖seeleyE (m - j)‖) =
      ∑ i ∈ Finset.range (m + 1), ‖seeleyE i‖ := by
    rw [← Finset.sum_range_reflect (fun i => ‖seeleyE i‖) (m + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : m + 1 - 1 - j = m - j := by omega
    rw [this]
  exact h1.trans (h2.le.trans (hME_sum.sum_le_tsum (Finset.range (m + 1)) (fun i _ => norm_nonneg _)))

private noncomputable def seeleyCT (R : ℝ) : ℝ :=
  ∑' m : ℕ, (2 * R) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)

private theorem seeley_prod_col_part1 {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), ‖seeleyD k * seeleyQ k m‖ * R ^ m) ≤
      ((2 : ℝ) * (2 * R) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2)) *
        ((seeleyEFun (1 / 2))⁻¹ * ∑' i : ℕ, ‖seeleyE i‖) := by
  let ME : ℝ := ∑' i : ℕ, ‖seeleyE i‖
  have hME_nonneg : 0 ≤ ME := tsum_nonneg fun i => norm_nonneg _
  have hR_nonneg : 0 ≤ R := by linarith
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (n := k + 1) (by norm_num : 1 < 2)).le
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
    linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
  have hsum_le : (∑ m ∈ Finset.range (k + 1), ‖seeleyD k * seeleyQ k m‖ * R ^ m) ≤
      ((k + 1 : ℕ) : ℝ) * (seeleyD k * ME * R ^ k) := by
    calc (∑ m ∈ Finset.range (k + 1), ‖seeleyD k * seeleyQ k m‖ * R ^ m)
        ≤ ∑ _ ∈ Finset.range (k + 1), (seeleyD k * ME * R ^ k) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [norm_mul, Real.norm_of_nonneg (seeleyD_pos k).le]
          have hRm : R ^ m ≤ R ^ k := pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp hm)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (seeleyQ_le_tsum_norm_seeleyE k m) (seeleyD_pos k).le)
            hRm (pow_nonneg hR_nonneg m) (mul_nonneg (seeleyD_pos k).le hME_nonneg)
      _ = ((k + 1 : ℕ) : ℝ) * (seeleyD k * ME * R ^ k) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hD_le := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (seeleyD_le k) hME_nonneg) (pow_nonneg hR_nonneg k)
  calc (∑ m ∈ Finset.range (k + 1), ‖seeleyD k * seeleyQ k m‖ * R ^ m)
      ≤ ((k + 1 : ℕ) : ℝ) * (seeleyD k * ME * R ^ k) := hsum_le
    _ ≤ (2 * (2 : ℝ) ^ k) *
          (((seeleyEFun (1 / 2))⁻¹ / (2 : ℝ) ^ (k * (k - 1) / 2)) * ME * R ^ k) :=
        mul_le_mul hk1_le hD_le (mul_nonneg (mul_nonneg (seeleyD_pos k).le hME_nonneg) (pow_nonneg hR_nonneg k)) (by positivity)
    _ = ((2 : ℝ) * (2 * R) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2)) *
          ((seeleyEFun (1 / 2))⁻¹ * ME) := by
        rw [mul_pow]; ring

private theorem seeley_prod_col_part2 {R : ℝ} (hR : 1 ≤ R) (k : ℕ)
    (hrow : Summable (fun m : ℕ => ‖seeleyD k * seeleyQ k m‖ * R ^ m)) :
    (∑' i : ℕ, ‖seeleyD k * seeleyQ k (i + (k + 1))‖ * R ^ (i + (k + 1))) ≤
      ((1 : ℝ) / (2 : ℝ) ^ (k * (k - 1) / 2)) *
        ((seeleyEFun (1 / 2))⁻¹ * (seeleyTailConst * seeleyCT R)) := by
  have hR_nonneg : 0 ≤ R := by linarith
  let g : ℕ → ℝ := fun m => (2 * R) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)
  have hCT_sum : Summable g := summable_pow_div_two_tri (2 * R) (by linarith)
  have hCT_nonneg : 0 ≤ seeleyCT R := tsum_nonneg fun m => by positivity
  have hTc_nonneg : 0 ≤ seeleyTailConst := tsum_nonneg fun u => by positivity
  let f : ℕ → ℝ := fun i => g (i + (k + 1))
  have hf_sum : Summable f := (summable_nat_add_iff (f := g) (k + 1)).2 hCT_sum
  have hs_tail_dom : Summable (fun i : ℕ => (seeleyD k * seeleyTailConst) * f i) :=
    hf_sum.mul_left (seeleyD k * seeleyTailConst)
  have hs_tail : Summable (fun i : ℕ => ‖seeleyD k * seeleyQ k (i + (k + 1))‖ * R ^ (i + (k + 1))) :=
    (summable_nat_add_iff (f := fun m : ℕ => ‖seeleyD k * seeleyQ k m‖ * R ^ m) (k + 1)).2 hrow
  have hterm_le : ∀ i : ℕ,
      ‖seeleyD k * seeleyQ k (i + (k + 1))‖ * R ^ (i + (k + 1)) ≤
        (seeleyD k * seeleyTailConst) * f i := by
    intro i
    have hkm : k < i + (k + 1) := by omega
    rw [norm_mul, Real.norm_of_nonneg (seeleyD_pos k).le]
    have h1 := mul_le_mul_of_nonneg_left (seeleyQ_tail_bound hkm) (seeleyD_pos k).le
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR_nonneg (i + (k + 1)))
    have harith (d tc p D' r : ℝ) : d * (tc * (p / D')) * r = (d * tc) * ((p * r) / D') := by ring
    refine h2.trans_eq ?_
    dsimp only [f, g]
    rw [mul_pow]
    exact harith _ _ _ _ _
  have hle_ct : (∑' i : ℕ, f i) ≤ seeleyCT R := by
    have hadd : (∑ i ∈ Finset.range (k + 1), g i) + ∑' i : ℕ, f i = seeleyCT R :=
      hCT_sum.sum_add_tsum_nat_add (k + 1)
    have hnonneg_fin : 0 ≤ ∑ i ∈ Finset.range (k + 1), g i :=
      Finset.sum_nonneg fun i _ => by dsimp only [g]; positivity
    exact (le_add_of_nonneg_left hnonneg_fin).trans_eq hadd
  have h1 : (∑' i : ℕ, ‖seeleyD k * seeleyQ k (i + (k + 1))‖ * R ^ (i + (k + 1))) ≤
      (seeleyD k * seeleyTailConst) * ∑' i : ℕ, f i :=
    (hs_tail.tsum_le_tsum hterm_le hs_tail_dom).trans_eq
      (tsum_mul_left (a := seeleyD k * seeleyTailConst) (f := f))
  have h2 : (seeleyD k * seeleyTailConst) * ∑' i : ℕ, f i ≤
      (seeleyD k * seeleyTailConst) * seeleyCT R :=
    mul_le_mul_of_nonneg_left hle_ct (mul_nonneg (seeleyD_pos k).le hTc_nonneg)
  have h3 : seeleyD k * (seeleyTailConst * seeleyCT R) ≤
      ((seeleyEFun (1 / 2))⁻¹ / (2 : ℝ) ^ (k * (k - 1) / 2)) * (seeleyTailConst * seeleyCT R) :=
    mul_le_mul_of_nonneg_right (seeleyD_le k) (mul_nonneg hTc_nonneg hCT_nonneg)
  have h4 := (h1.trans h2).trans ((mul_assoc (seeleyD k) seeleyTailConst (seeleyCT R)).le.trans h3)
  have harith2 (a d b : ℝ) : (a⁻¹ / d) * b = ((1 : ℝ) / d) * (a⁻¹ * b) := by ring
  exact h4.trans_eq (harith2 _ _ _)

theorem summable_seeley_prod_norm (R : ℝ) (hR : 1 ≤ R) :
    Summable (fun p : ℕ × ℕ => ‖seeleyD p.1 * seeleyQ p.1 p.2‖ * R ^ p.2) := by
  have hR0 : 0 < R := by linarith
  have hrow_sum : ∀ k : ℕ, Summable (fun m : ℕ => ‖seeleyD k * seeleyQ k m‖ * R ^ m) := by
    intro k
    have hRabs : |R| = R := abs_of_pos hR0
    have h := (summable_norm_seeleyQ_mul_pow k R).mul_left ‖seeleyD k‖
    refine h.congr fun m => ?_
    rw [norm_mul, hRabs, mul_assoc]
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le p.2))]
  refine ⟨hrow_sum, ?_⟩
  let ME : ℝ := ∑' i : ℕ, ‖seeleyE i‖
  have hCT_sum : Summable (fun m : ℕ => (2 * R) ^ m / (2 : ℝ) ^ (m * (m - 1) / 2)) :=
    summable_pow_div_two_tri (2 * R) (by positivity)
  have hcol_bound : ∀ k : ℕ,
      (∑' m : ℕ, ‖seeleyD k * seeleyQ k m‖ * R ^ m) ≤
        ((2 : ℝ) * (2 * R) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2)) * ((seeleyEFun (1 / 2))⁻¹ * ME) +
        ((1 : ℝ) / (2 : ℝ) ^ (k * (k - 1) / 2)) * ((seeleyEFun (1 / 2))⁻¹ * (seeleyTailConst * seeleyCT R)) := by
    intro k
    rw [← (hrow_sum k).sum_add_tsum_nat_add (k + 1)]
    exact add_le_add (seeley_prod_col_part1 hR k) (seeley_prod_col_part2 hR k (hrow_sum k))
  have hdom_sum : Summable (fun k : ℕ =>
      ((2 : ℝ) * (2 * R) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2)) * ((seeleyEFun (1 / 2))⁻¹ * ME) +
      ((1 : ℝ) / (2 : ℝ) ^ (k * (k - 1) / 2)) * ((seeleyEFun (1 / 2))⁻¹ * (seeleyTailConst * seeleyCT R))) := by
    have hsA : Summable (fun k : ℕ =>
        (2 * ((seeleyEFun (1 / 2))⁻¹ * ME)) * ((2 * R) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2))) :=
      hCT_sum.mul_left _
    have hsB : Summable (fun k : ℕ =>
        ((seeleyEFun (1 / 2))⁻¹ * (seeleyTailConst * seeleyCT R)) * ((1 : ℝ) ^ k / (2 : ℝ) ^ (k * (k - 1) / 2))) :=
      (summable_pow_div_two_tri 1 (by norm_num)).mul_left _
    refine (hsA.add hsB).congr fun k => ?_
    simp only [one_pow]; ring
  exact Summable.of_nonneg_of_le
    (fun k => tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le m))
    hcol_bound hdom_sum

theorem seeleyCoeff_summable_pow (p : ℕ) :
    Summable (fun m : ℕ => |seeleyCoeff m| * ((2 : ℝ) ^ m) ^ p) := by
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have hjoint := summable_seeley_prod_norm ((2 : ℝ) ^ p) hR
  have hcol : Summable (fun m : ℕ => ∑' k : ℕ, ‖seeleyD k * seeleyQ k m‖ * ((2 : ℝ) ^ p) ^ m) :=
    hjoint.prod_symm.prod
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hcol
  have hm_sum : Summable (fun k : ℕ => seeleyD k * seeleyQ k m) := by
    refine .of_norm ?_
    have h := hjoint.prod_symm.prod_factor m
    simpa [mul_comm _ (((2 : ℝ) ^ p) ^ m)] using h.div_const (((2 : ℝ) ^ p) ^ m)
  have hpow_eq : ((2 : ℝ) ^ m) ^ p = ((2 : ℝ) ^ p) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow_eq, seeleyCoeff]
  calc |∑' k : ℕ, seeleyD k * seeleyQ k m| * ((2 : ℝ) ^ p) ^ m
      ≤ (∑' k : ℕ, ‖seeleyD k * seeleyQ k m‖) * ((2 : ℝ) ^ p) ^ m := by
        gcongr
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hm_sum.norm
    _ = ∑' k : ℕ, ‖seeleyD k * seeleyQ k m‖ * ((2 : ℝ) ^ p) ^ m := tsum_mul_right.symm

theorem seeleyCoeff_moment (p : ℕ) :
    (∑' m : ℕ, seeleyCoeff m * (-(2 : ℝ) ^ m) ^ p) = 1 := by
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have hjoint : Summable (fun q : ℕ × ℕ => (seeleyD q.1 * seeleyQ q.1 q.2) * ((2 : ℝ) ^ p) ^ q.2) := by
    refine .of_norm ?_
    have h := summable_seeley_prod_norm ((2 : ℝ) ^ p) hR
    refine h.congr fun q => ?_
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ p) ^ q.2 := by positivity
    rw [norm_mul (seeleyD q.1 * seeleyQ q.1 q.2) (((2 : ℝ) ^ p) ^ q.2), Real.norm_of_nonneg hnonneg]
  have hsum_comm : (∑' m : ℕ, ∑' k : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m) =
      ∑' k : ℕ, ∑' m : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m :=
    Summable.tsum_comm (f := fun k m => (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m) hjoint
  have hpow_neg : ∀ m : ℕ, (-(2 : ℝ) ^ m) ^ p = (-1 : ℝ) ^ p * ((2 : ℝ) ^ p) ^ m := by
    intro m
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm m p]
  have hcol_sum : ∀ m : ℕ, seeleyCoeff m * ((2 : ℝ) ^ p) ^ m =
      ∑' k : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m := by
    intro m
    rw [seeleyCoeff, tsum_mul_right]
  have hrow_sum : ∀ k : ℕ, (∑' m : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m) =
      if k = p then (-1 : ℝ) ^ p else 0 := by
    intro k
    have hmul : (∑' m : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m) =
        seeleyD k * seeleyQFun k ((2 : ℝ) ^ p) := by
      rw [seeleyQFun, ← tsum_mul_left]
      refine tsum_congr fun m => by ring
    rw [hmul]
    split_ifs with hkp
    · rw [hkp, seeleyQFun_two_pow_eq p, seeleyD]
      have h1 : seeleyEFun (1 / 2) ≠ 0 := seeleyEFun_half_pos.ne'
      have h2 : (seeleyProd p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (seeleyProd_pos p).ne'
      field_simp [h1, h2]
    · rw [seeleyQFun_two_pow_ne (Ne.symm hkp), mul_zero]
  calc (∑' m : ℕ, seeleyCoeff m * (-(2 : ℝ) ^ m) ^ p)
      = ∑' m : ℕ, (-1 : ℝ) ^ p * (seeleyCoeff m * ((2 : ℝ) ^ p) ^ m) := by
        refine tsum_congr fun m => by rw [hpow_neg m]; ring
    _ = (-1 : ℝ) ^ p * ∑' m : ℕ, seeleyCoeff m * ((2 : ℝ) ^ p) ^ m := tsum_mul_left
    _ = (-1 : ℝ) ^ p * ∑' m : ℕ, ∑' k : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m := by
        congr 1; exact tsum_congr hcol_sum
    _ = (-1 : ℝ) ^ p * ∑' k : ℕ, ∑' m : ℕ, (seeleyD k * seeleyQ k m) * ((2 : ℝ) ^ p) ^ m := by
        rw [hsum_comm]
    _ = (-1 : ℝ) ^ p * ∑' k : ℕ, (if k = p then (-1 : ℝ) ^ p else 0) := by
        congr 1; exact tsum_congr hrow_sum
    _ = (-1 : ℝ) ^ p * (-1 : ℝ) ^ p := by simp
    _ = 1 := by rw [← mul_pow]; norm_num

end SeeleySequence

/-! ## 2. Smooth cutoff and valid Seeley moment sequences -/

section CutoffAndMoment

/-- Smooth cutoff `φ(t) = Real.smoothTransition (2 - t)`: `1` on `(-∞, 1]`, `0` on `[2, ∞)`. -/
noncomputable def seeleyCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

theorem seeleyCutoff_contDiff : ContDiff ℝ ∞ seeleyCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem seeleyCutoff_eq_one {t : ℝ} (ht : t ≤ 1) : seeleyCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem seeleyCutoff_eq_zero {t : ℝ} (ht : 2 ≤ t) : seeleyCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem seeleyCutoff_nonneg (t : ℝ) : 0 ≤ seeleyCutoff t :=
  Real.smoothTransition.nonneg _

theorem seeleyCutoff_le_one (t : ℝ) : seeleyCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem deriv_seeleyCutoff_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) :
    deriv seeleyCutoff t = 0 := by
  have hev : seeleyCutoff =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact seeleyCutoff_eq_one hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_seeleyCutoff_eq_zero_of_two_lt {t : ℝ} (ht : 2 < t) :
    deriv seeleyCutoff t = 0 := by
  have hev : seeleyCutoff =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact seeleyCutoff_eq_zero hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_seeleyCutoff_contDiff : ContDiff ℝ ∞ (deriv seeleyCutoff) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ seeleyCutoff) :=
    (contDiff_infty_iff_fderiv.mp seeleyCutoff_contDiff).2
  have hev : deriv seeleyCutoff = fun t => fderiv ℝ seeleyCutoff t 1 := by
    ext t
    exact ((seeleyCutoff_contDiff.differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv.symm
  rw [hev]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp h1

/-- Moment and rapid-decay conditions on a sequence `c : ℕ → ℝ` for the Seeley operator. -/
structure ValidSeeleySeq (c : ℕ → ℝ) : Prop where
  summable_pow : ∀ p : ℕ, Summable (fun k : ℕ => |c k| * ((2 : ℝ) ^ k) ^ p)
  moment_eq : ∀ p : ℕ, (∑' k : ℕ, c k * (-(2 : ℝ) ^ k) ^ p) = 1

theorem seeleyCoeff_valid : ValidSeeleySeq seeleyCoeff :=
  ⟨seeleyCoeff_summable_pow, seeleyCoeff_moment⟩

theorem ValidSeeleySeq.shift {c : ℕ → ℝ} (hc : ValidSeeleySeq c) :
    ValidSeeleySeq (fun k : ℕ => c k * (-(2 : ℝ) ^ k)) where
  summable_pow p := by
    refine (hc.summable_pow (p + 1)).congr fun k => ?_
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), pow_succ']
    ring
  moment_eq p := by
    rw [← hc.moment_eq (p + 1)]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
    ring

theorem ValidSeeleySeq.summable {c : ℕ → ℝ} (hc : ValidSeeleySeq c) : Summable c := by
  have h0 := hc.summable_pow 0
  have h0' : Summable (fun k : ℕ => |c k|) := by
    refine h0.congr fun k => ?_
    simp [pow_zero, mul_one]
  exact h0'.of_abs

theorem ValidSeeleySeq.tsum_eq_one {c : ℕ → ℝ} (hc : ValidSeeleySeq c) : (∑' k : ℕ, c k) = 1 := by
  have h0 := hc.moment_eq 0
  have h0' : (∑' k : ℕ, c k * (-(2 : ℝ) ^ k) ^ 0) = ∑' k : ℕ, c k := by
    refine tsum_congr fun k => ?_
    simp [pow_zero]
  exact h0'.symm.trans h0

end CutoffAndMoment

/-! ## 3. Half-space `C^k` / `C^∞` regularity and derivative extraction -/

section HalfSpaceRegularity

/-- `f : E × ℝ → F` is `C^k` on `E × (-∞, 0)` and its derivatives up to order `k` extend
continuously to `E × (-∞, 0]`. -/
def CkHalfSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E × ℝ → F) : Prop :=
  ContDiffOn ℝ k f (Set.univ ×ˢ Set.Iio 0) ∧
    ContinuousOn f (Set.univ ×ˢ Set.Iic 0) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ Dm : E × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E × ℝ) F,
        ContinuousOn Dm (Set.univ ×ˢ Set.Iic 0) ∧
        ∀ y ∈ Set.univ ×ˢ Set.Iio 0, Dm y = iteratedFDeriv ℝ m f y

/-- `f : E × ℝ → F` is `C^∞` on `E × (-∞, 0)` and every derivative extends continuously to
`E × (-∞, 0]`. -/
def SmoothHalfSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × ℝ → F) : Prop :=
  ∀ k : ℕ, CkHalfSpace k f

theorem CkHalfSpace.of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ} (hkl : k ≤ l) {f : E × ℝ → F}
    (hf : CkHalfSpace l f) : CkHalfSpace k f :=
  ⟨hf.1.of_le (by exact_mod_cast hkl), hf.2.1, fun m hm1 hmk => hf.2.2 m hm1 (hmk.trans hkl)⟩

private noncomputable def compCMML {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Fintype ι] {D G₁ G₂ : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    (Φ : G₁ →L[𝕜] G₂) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι => D) G₁ →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι => D) G₂ :=
  LinearMap.mkContinuous
    { toFun := Φ.compContinuousMultilinearMap
      map_add' := fun M₁ M₂ => by ext v; simp
      map_smul' := fun c M => by ext v; simp }
    ‖Φ‖ (fun M => Φ.norm_compContinuousMultilinearMap_le M)

private theorem continuous_compContinuousMultilinearMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Fintype ι] {D G₁ G₂ : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    (Φ : G₁ →L[𝕜] G₂) :
    Continuous (fun M : ContinuousMultilinearMap 𝕜 (fun _ : ι => D) G₁ =>
      Φ.compContinuousMultilinearMap M) :=
  (compCMML Φ).continuous

/-- Extracting a continuous extension `g₁` of `fderiv ℝ f` to `E × (-∞, 0]`, and showing that
`Φ ∘ g₁` inherits `CkHalfSpace k` for any continuous linear map `Φ`. -/
theorem CkHalfSpace.exists_fderiv_ext {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E × ℝ → F}
    (hf : CkHalfSpace (k + 1) f) :
    ∃ g₁ : E × ℝ → (E × ℝ →L[ℝ] F),
      ContinuousOn g₁ (Set.univ ×ˢ Set.Iic 0) ∧
      (∀ y ∈ Set.univ ×ˢ Set.Iio 0, g₁ y = fderiv ℝ f y) ∧
      ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
        (Φ : (E × ℝ →L[ℝ] F) →L[ℝ] G),
        CkHalfSpace k (Φ ∘ g₁) := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hf.2.2 1 le_rfl (Nat.le_add_left 1 k)
  let g₁ : E × ℝ → (E × ℝ →L[ℝ] F) :=
    fun y => continuousMultilinearCurryFin1 ℝ (E × ℝ) F (D₁ y)
  have hg₁_cont : ContinuousOn g₁ (Set.univ ×ˢ Set.Iic 0) :=
    (continuousMultilinearCurryFin1 ℝ (E × ℝ) F).continuous.comp_continuousOn hD₁_cont
  have hg₁_eq : ∀ y ∈ Set.univ ×ˢ Set.Iio 0, g₁ y = fderiv ℝ f y := by
    intro y hy
    refine ContinuousLinearMap.ext fun v => ?_
    change (continuousMultilinearCurryFin1 ℝ (E × ℝ) F (D₁ y)) v = fderiv ℝ f y v
    rw [hD₁_eq y hy, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simp
  refine ⟨g₁, hg₁_cont, hg₁_eq, fun {G} _ _ Φ => ?_⟩
  have hU : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
  have hfd_cd : ContDiffOn ℝ k (fderiv ℝ f) (Set.univ ×ˢ Set.Iio 0) :=
    hf.1.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
  have hg₁_cd : ContDiffOn ℝ k g₁ (Set.univ ×ˢ Set.Iio 0) :=
    hfd_cd.congr (fun y hy => hg₁_eq y hy)
  refine ⟨Φ.contDiff.comp_contDiffOn hg₁_cd, Φ.continuous.comp_continuousOn hg₁_cont, ?_⟩
  intro m hm1 hmk
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hf.2.2 (m + 1) (by omega) (by omega)
  let curry := continuousMultilinearCurryRightEquiv' ℝ m (E × ℝ) F
  let D'm : E × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E × ℝ) G :=
    fun y => Φ.compContinuousMultilinearMap (curry (Dm1 y))
  have hD'm_cont : ContinuousOn D'm (Set.univ ×ˢ Set.Iic 0) :=
    (continuous_compContinuousMultilinearMap Φ).comp_continuousOn
      (curry.continuous.comp_continuousOn hDm1_cont)
  refine ⟨D'm, hD'm_cont, fun y hy => ?_⟩
  have hg₁_ev : g₁ =ᶠ[𝓝 y] fderiv ℝ f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.univ ×ˢ Set.Iio 0, hU.mem_nhds hy, hg₁_eq⟩
  have hg₁_at : ContDiffAt ℝ k g₁ y := hg₁_cd.contDiffAt (hU.mem_nhds hy)
  have hcomp : iteratedFDeriv ℝ m (Φ ∘ g₁) y =
      Φ.compContinuousMultilinearMap (iteratedFDeriv ℝ m g₁ y) :=
    Φ.iteratedFDeriv_comp_left hg₁_at (by exact_mod_cast hmk)
  have hder_eq : iteratedFDeriv ℝ m g₁ y = iteratedFDeriv ℝ m (fderiv ℝ f) y :=
    (hg₁_ev.iteratedFDeriv ℝ m).eq_of_nhds
  have hcurry : curry (iteratedFDeriv ℝ (m + 1) f y) = iteratedFDeriv ℝ m (fderiv ℝ f) y := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  dsimp only [D'm]
  rw [hcomp, hder_eq, ← hcurry, hDm1_eq y hy]

end HalfSpaceRegularity

/-! ## 4. Mean-Value boundary gluing lemma -/

section BoundaryGluing

/-- If `G : E × ℝ → F` and `L : E × ℝ → (E × ℝ →L[ℝ] F)` are continuous everywhere and
`HasFDerivAt G (L p) p` holds whenever `p.2 ≠ 0`, then `HasFDerivAt G (L p) p` holds
everywhere on `E × ℝ`. -/
theorem hasFDerivAt_of_continuous_of_tendsto_off_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E × ℝ → F} {L : E × ℝ → (E × ℝ →L[ℝ] F)}
    (hG : Continuous G) (hL : Continuous L)
    (hdiff : ∀ p : E × ℝ, p.2 ≠ 0 → HasFDerivAt G (L p) p) :
    ∀ p : E × ℝ, HasFDerivAt G (L p) p := by
  intro p
  by_cases hp2 : p.2 ≠ 0
  · exact hdiff p hp2
  · have hp0 : p.2 = 0 := not_not.mp hp2
    rcases p with ⟨x₀, t₀⟩
    dsimp only at hp0
    subst hp0
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hL.continuousAt (x := (x₀, 0))) c hc
    let δ : ℝ := δ₁ / 2
    have hδ_pos : 0 < δ := half_pos hδ₁_pos
    filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) hδ_pos] with h hh
    rw [mem_ball_zero_iff] at hh
    rcases h with ⟨u, t⟩
    have hsum_pt : (x₀, (0 : ℝ)) + (u, t) = (x₀ + u, t) := by ext <;> simp
    rw [hsum_pt]
    have hL_ball : ∀ q : E × ℝ, dist q (x₀, (0 : ℝ)) < δ₁ → ‖L q - L (x₀, 0)‖ ≤ c :=
      fun q hq => by simpa [dist_eq_norm] using (hδ₁ hq).le
    by_cases ht : t ≠ 0
    · let φ : ℝ → F := fun s => G (x₀ + s • u, s * t) - s • L (x₀, 0) (u, t)
      have hφ_cont : Continuous φ := by
        have h1 : Continuous (fun s : ℝ => (x₀ + s • u, s * t)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).prodMk
            (continuous_id.mul continuous_const)
        exact (hG.comp h1).sub (continuous_id.smul continuous_const)
      have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖φ 1 - φ ε‖ ≤ (c * ‖(u, t)‖) * (1 - ε) := by
        intro ε hε
        have hderiv_seg : ∀ s ∈ Icc ε 1,
            HasDerivAt φ ((L (x₀ + s • u, s * t) - L (x₀, 0)) (u, t)) s := by
          intro s hs
          have hs_pos : 0 < s := lt_of_lt_of_le hε.1 hs.1
          have hst_ne : (x₀ + s • u, s * t).2 ≠ 0 := mul_ne_zero hs_pos.ne' ht
          have hG_s := hdiff (x₀ + s • u, s * t) hst_ne
          have hpath : HasDerivAt (fun r : ℝ => (x₀ + r • u, r * t)) (u, t) s := by
            have h1 : HasDerivAt (fun r : ℝ => x₀ + r • u) u s := by
              simpa using (hasDerivAt_id s).smul_const u |>.const_add x₀
            have h2 : HasDerivAt (fun r : ℝ => r * t) t s := by
              simpa using (hasDerivAt_id s).mul_const t
            exact h1.prodMk h2
          have hcomp := hG_s.comp_hasDerivAt s hpath
          have hlin : HasDerivAt (fun r : ℝ => r • L (x₀, 0) (u, t)) (L (x₀, 0) (u, t)) s := by
            simpa using (hasDerivAt_id s).smul_const (L (x₀, 0) (u, t))
          rw [sub_apply]
          exact hcomp.sub hlin
        have hnorm_seg : ∀ s ∈ Ico ε 1,
            ‖(L (x₀ + s • u, s * t) - L (x₀, 0)) (u, t)‖ ≤ c * ‖(u, t)‖ := by
          intro s hs
          have hs_le : |s| ≤ 1 := by
            have hs0 : 0 ≤ s := le_trans hε.1.le hs.1
            rw [abs_of_nonneg hs0]
            exact hs.2.le
          have hdist : dist (x₀ + s • u, s * t) (x₀, (0 : ℝ)) < δ₁ := by
            rw [dist_eq_norm]
            have hdiff_pt : (x₀ + s • u, s * t) - (x₀, (0 : ℝ)) = s • (u, t) := by
              ext <;> simp [Prod.smul_mk, smul_eq_mul]
            rw [hdiff_pt, norm_smul, Real.norm_eq_abs]
            calc |s| * ‖(u, t)‖ ≤ 1 * ‖(u, t)‖ := mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
              _ = ‖(u, t)‖ := one_mul _
              _ < δ := hh
              _ < δ₁ := half_lt_self hδ₁_pos
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hL_ball _ hdist) (norm_nonneg _))
        have hdiff_on : DifferentiableOn ℝ φ (Icc ε 1) :=
          fun s hs => (hderiv_seg s hs).differentiableAt.differentiableWithinAt
        have hbound_within : ∀ s ∈ Ico ε 1, ‖derivWithin φ (Icc ε 1) s‖ ≤ c * ‖(u, t)‖ := by
          intro s hs
          have hs_mem : s ∈ Icc ε 1 := Ico_subset_Icc_self hs
          have huniq : UniqueDiffWithinAt ℝ (Icc ε 1) s :=
            uniqueDiffOn_Icc hε.2 s hs_mem
          rw [(hderiv_seg s hs_mem).hasDerivWithinAt.derivWithin huniq]
          exact hnorm_seg s hs
        exact norm_image_sub_le_of_norm_deriv_le_segment hdiff_on hbound_within 1
          (right_mem_Icc.mpr hε.2.le)
      have htend : Tendsto (fun ε : ℝ => ‖φ 1 - φ ε‖) (𝓝[>] 0) (𝓝 ‖φ 1 - φ 0‖) :=
        ((continuous_const.sub hφ_cont).norm.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖φ 1 - φ ε‖ ≤ c * ‖(u, t)‖ := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
        refine (hε_bound ε hε).trans ?_
        have h1e : 1 - ε ≤ 1 := by linarith [hε.1]
        exact mul_le_of_le_one_right (mul_nonneg hc.le (norm_nonneg _)) h1e
      have hres := le_of_tendsto htend hle_ev
      simpa [φ, sub_right_comm] using hres
    · have ht0 : t = 0 := not_not.mp ht
      subst ht0
      have hη_bound : ∀ η ∈ Ioo (0 : ℝ) δ,
          ‖(G (x₀ + u, η) - L (x₀, 0) (u, 0)) - G (x₀, η)‖ ≤ c * ‖(u, (0 : ℝ))‖ := by
        intro η hη
        let ψ : ℝ → F := fun s => G (x₀ + s • u, η) - s • L (x₀, 0) (u, 0)
        have hderiv_seg : ∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivAt ψ ((L (x₀ + s • u, η) - L (x₀, 0)) (u, 0)) s := by
          intro s _
          have hG_s := hdiff (x₀ + s • u, η) hη.1.ne'
          have hpath : HasDerivAt (fun r : ℝ => (x₀ + r • u, η)) (u, (0 : ℝ)) s := by
            have h1 : HasDerivAt (fun r : ℝ => x₀ + r • u) u s := by
              simpa using (hasDerivAt_id s).smul_const u |>.const_add x₀
            exact h1.prodMk (hasDerivAt_const s η)
          have hcomp := hG_s.comp_hasDerivAt s hpath
          have hlin : HasDerivAt (fun r : ℝ => r • L (x₀, 0) (u, 0)) (L (x₀, 0) (u, 0)) s := by
            simpa using (hasDerivAt_id s).smul_const (L (x₀, 0) (u, 0))
          rw [sub_apply]
          exact hcomp.sub hlin
        have hnorm_seg : ∀ s ∈ Ico (0 : ℝ) 1,
            ‖(L (x₀ + s • u, η) - L (x₀, 0)) (u, 0)‖ ≤ c * ‖(u, (0 : ℝ))‖ := by
          intro s hs
          have hs_le : |s| ≤ 1 := by
            rw [abs_of_nonneg hs.1]
            exact hs.2.le
          have hdist : dist (x₀ + s • u, η) (x₀, (0 : ℝ)) < δ₁ := by
            rw [dist_eq_norm]
            have hdiff_pt : (x₀ + s • u, η) - (x₀, (0 : ℝ)) = (s • u, η) := by ext <;> simp
            rw [hdiff_pt, Prod.norm_def]
            have hsu : ‖s • u‖ < δ := by
              rw [norm_smul, Real.norm_eq_abs]
              have hu_norm : ‖u‖ ≤ ‖(u, (0 : ℝ))‖ := le_max_left _ _
              calc |s| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
                _ = ‖u‖ := one_mul _
                _ ≤ ‖(u, (0 : ℝ))‖ := hu_norm
                _ < δ := hh
            have hη_norm : ‖η‖ < δ := by
              rw [Real.norm_of_nonneg hη.1.le]
              exact hη.2
            exact (max_lt hsu hη_norm).trans (half_lt_self hδ₁_pos)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hL_ball _ hdist) (norm_nonneg _))
        have hdiff_on : DifferentiableOn ℝ ψ (Icc 0 1) :=
          fun s hs => (hderiv_seg s hs).differentiableAt.differentiableWithinAt
        have hbound_within : ∀ s ∈ Ico (0 : ℝ) 1, ‖derivWithin ψ (Icc 0 1) s‖ ≤ c * ‖(u, (0 : ℝ))‖ := by
          intro s hs
          have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
          have huniq : UniqueDiffWithinAt ℝ (Icc 0 1) s :=
            uniqueDiffOn_Icc zero_lt_one s hs_mem
          rw [(hderiv_seg s hs_mem).hasDerivWithinAt.derivWithin huniq]
          exact hnorm_seg s hs
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment hdiff_on hbound_within 1
          (right_mem_Icc.mpr zero_le_one)
        simpa [ψ] using hmv
      have hG_tend1 : Tendsto (fun η : ℝ => G (x₀ + u, η)) (𝓝[>] 0) (𝓝 (G (x₀ + u, 0))) := by
        have hc1 : Continuous (fun η : ℝ => G (x₀ + u, η)) :=
          hG.comp (continuous_const.prodMk continuous_id)
        exact hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hG_tend2 : Tendsto (fun η : ℝ => G (x₀, η)) (𝓝[>] 0) (𝓝 (G (x₀, 0))) := by
        have hc2 : Continuous (fun η : ℝ => G (x₀, η)) :=
          hG.comp (continuous_const.prodMk continuous_id)
        exact hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend : Tendsto (fun η : ℝ => ‖(G (x₀ + u, η) - L (x₀, 0) (u, 0)) - G (x₀, η)‖)
          (𝓝[>] 0) (𝓝 ‖(G (x₀ + u, 0) - L (x₀, 0) (u, 0)) - G (x₀, 0)‖) :=
        ((hG_tend1.sub tendsto_const_nhds).sub hG_tend2).norm
      have hle_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          ‖(G (x₀ + u, η) - L (x₀, 0) (u, 0)) - G (x₀, η)‖ ≤ c * ‖(u, (0 : ℝ))‖ := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with η hη
        exact hη_bound η hη
      have hres := le_of_tendsto htend hle_ev
      simpa only [sub_right_comm] using hres

end BoundaryGluing

/-! ## 5. The Seeley extension operator and `C^∞` regularity -/

section SeeleyOperator

/-- Seeley's half-space extension operator `(Ef)(x, t)` using coefficient sequence `c`. -/
noncomputable def seeleyExtend {E F : Type*} [SMul ℝ F] [TopologicalSpace F] [AddCommMonoid F]
    (c : ℕ → ℝ) (f : E × ℝ → F) (p : E × ℝ) : F :=
  if p.2 ≤ 0 then f p
  else ∑' k : ℕ, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (p.1, -(2 : ℝ) ^ k * p.2)

/-- Individual remainder term `c_k 2^k φ'(2^k t) f(x, -2^k t)` (for `t > 0`) arising from `∂_t`. -/
noncomputable def seeleyRemTerm {E F : Type*} [SMul ℝ F] [Zero F]
    (c : ℕ → ℝ) (f : E × ℝ → F) (k : ℕ) (p : E × ℝ) : F :=
  if p.2 ≤ 0 then 0
  else (c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (p.1, -(2 : ℝ) ^ k * p.2)

/-- Remainder series `R(x, t) = ∑' k, seeleyRemTerm c f k (x, t)`. -/
noncomputable def seeleyRem {E F : Type*} [SMul ℝ F] [TopologicalSpace F] [AddCommMonoid F]
    (c : ℕ → ℝ) (f : E × ℝ → F) (p : E × ℝ) : F :=
  ∑' k : ℕ, seeleyRemTerm c f k p

theorem seeleyExtend_eqOn {E F : Type*} [SMul ℝ F] [TopologicalSpace F] [AddCommMonoid F]
    (c : ℕ → ℝ) (f : E × ℝ → F) :
    Set.EqOn (seeleyExtend c f) f (Set.univ ×ˢ Set.Iic 0) := by
  intro p hp
  simp only [seeleyExtend, mem_prod, mem_univ, mem_Iic, true_and] at hp ⊢
  simp [hp]

private theorem exists_two_pow_mul_gt {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t : ℝ, t₀ / 2 < t → 2 < (2 : ℝ) ^ k * t := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / t₀)
  refine ⟨K, fun k hk t ht => ?_⟩
  have hK_pow : 4 / t₀ < (2 : ℝ) ^ K := by
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_pow_self (n := K) (by norm_num : 1 < 2)).le
    exact hK.trans_le hK_le
  have h2k : 4 / t₀ < (2 : ℝ) ^ k :=
    hK_pow.trans_le (pow_le_pow_right₀ (by norm_num) hk)
  calc (2 : ℝ) = (4 / t₀) * (t₀ / 2) := by field_simp [ht₀.ne']; norm_num
    _ < (2 : ℝ) ^ k * (t₀ / 2) := mul_lt_mul_of_pos_right h2k (half_pos ht₀)
    _ < (2 : ℝ) ^ k * t := mul_lt_mul_of_pos_left ht (by positivity)

private theorem seeleyExtend_eq_sum_of_gt {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℕ → ℝ) (f : E × ℝ → F) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℕ, ∀ p : E × ℝ, t₀ / 2 < p.2 →
      seeleyExtend c f p =
        ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (p.1, -(2 : ℝ) ^ k * p.2) := by
  obtain ⟨K, hK⟩ := exists_two_pow_mul_gt ht₀
  refine ⟨K, fun p hp => ?_⟩
  have hp_pos : 0 < p.2 := lt_trans (half_pos ht₀) hp
  simp only [seeleyExtend, not_le.mpr hp_pos, ↓reduceIte]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seeleyCutoff_eq_zero (hK k hk p.2 hp).le, mul_zero, zero_smul]

private theorem seeleyRem_eq_sum_of_gt {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℕ → ℝ) (f : E × ℝ → F) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℕ, ∀ p : E × ℝ, t₀ / 2 < p.2 →
      seeleyRem c f p =
        ∑ k ∈ Finset.range K,
          (c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (p.1, -(2 : ℝ) ^ k * p.2) := by
  obtain ⟨K, hK⟩ := exists_two_pow_mul_gt ht₀
  refine ⟨K, fun p hp => ?_⟩
  have hp_pos : 0 < p.2 := lt_trans (half_pos ht₀) hp
  have hterm : ∀ k : ℕ, k ∉ Finset.range K → seeleyRemTerm c f k p = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp only [seeleyRemTerm, not_le.mpr hp_pos, ↓reduceIte]
    rw [deriv_seeleyCutoff_eq_zero_of_two_lt (hK k hk p.2 hp), mul_zero, zero_smul]
  rw [seeleyRem, tsum_eq_sum hterm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [seeleyRemTerm, not_le.mpr hp_pos, ↓reduceIte]

private noncomputable def seeleyScaleMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod ((-(2 : ℝ) ^ k) • ContinuousLinearMap.snd ℝ E ℝ)

private theorem seeleyScaleMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : E × ℝ) :
    seeleyScaleMap E k p = (p.1, -(2 : ℝ) ^ k * p.2) := by
  simp [seeleyScaleMap, smul_eq_mul]

private theorem opNorm_seeleyScaleMap_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : ‖seeleyScaleMap E k‖ ≤ (2 : ℝ) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [seeleyScaleMap_apply, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ (2 : ℝ) ^ k * ‖p‖ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
      _ = 1 * ‖p‖ := by rw [Prod.norm_def, one_mul]
      _ ≤ (2 : ℝ) ^ k * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h2 : ‖-(2 : ℝ) ^ k * p.2‖ ≤ (2 : ℝ) ^ k * ‖p‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    exact mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (by positivity)
  exact max_le h1 h2

private noncomputable def seeleySndScale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : E × ℝ →L[ℝ] ℝ :=
  ((2 : ℝ) ^ k) • ContinuousLinearMap.snd ℝ E ℝ

private theorem seeleySndScale_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : E × ℝ) :
    seeleySndScale E k p = (2 : ℝ) ^ k * p.2 := by
  simp [seeleySndScale, smul_eq_mul]

private theorem opNorm_seeleySndScale_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : ‖seeleySndScale E k‖ ≤ (2 : ℝ) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [seeleySndScale_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (by positivity)

private theorem contDiff_seeleyRemTerm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (c : ℕ → ℝ) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ m f (Set.univ ×ˢ Set.Iio 0)) (k : ℕ) :
    ContDiff ℝ m (seeleyRemTerm c f k) := by
  rw [← contDiffOn_univ]
  let U₁ : Set (E × ℝ) := Set.univ ×ˢ Set.Iio (((2 : ℝ) ^ k)⁻¹)
  let U₂ : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi 0
  have hU₁ : IsOpen U₁ := isOpen_univ.prod isOpen_Iio
  have hU₂ : IsOpen U₂ := isOpen_univ.prod isOpen_Ioi
  have hcov : (Set.univ : Set (E × ℝ)) ⊆ U₁ ∪ U₂ := by
    rintro ⟨x, t⟩ _
    rcases lt_or_ge 0 t with ht | ht
    · exact Or.inr ⟨mem_univ x, ht⟩
    · exact Or.inl ⟨mem_univ x, lt_of_le_of_lt ht (by positivity)⟩
  refine contDiffOn_of_locally_contDiffOn fun p _ => ?_
  rcases hcov (mem_univ p) with hp₁ | hp₂
  · refine ⟨U₁, hU₁, hp₁, ?_⟩
    rw [Set.univ_inter]
    refine (contDiffOn_const (c := (0 : F))).congr fun q hq => ?_
    have hqt : q.2 < ((2 : ℝ) ^ k)⁻¹ := hq.2
    dsimp only [seeleyRemTerm]
    split_ifs with hq0
    · rfl
    · have hlt : (2 : ℝ) ^ k * q.2 < 1 := by
        calc (2 : ℝ) ^ k * q.2 < (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ :=
              mul_lt_mul_of_pos_left hqt (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      rw [deriv_seeleyCutoff_eq_zero_of_lt_one hlt, mul_zero, zero_smul]
  · refine ⟨U₂, hU₂, hp₂, ?_⟩
    rw [Set.univ_inter]
    have hmap : MapsTo (seeleyScaleMap E k) U₂ (Set.univ ×ˢ Set.Iio 0) := by
      intro q hq
      rw [seeleyScaleMap_apply]
      have hqt : (0 : ℝ) < q.2 := hq.2
      exact ⟨mem_univ _, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)) hqt⟩
    have hcomp : ContDiffOn ℝ m (fun q : E × ℝ => f (q.1, -(2 : ℝ) ^ k * q.2)) U₂ := by
      have hcd := hf.comp (seeleyScaleMap E k).contDiff.contDiffOn hmap
      refine hcd.congr fun q _ => ?_
      simp [seeleyScaleMap_apply]
    have hsc : ContDiffOn ℝ m
        (fun q : E × ℝ => c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * q.2)) U₂ :=
      (((deriv_seeleyCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (seeleySndScale E k).contDiff).const_smul (c k * (2 : ℝ) ^ k)).contDiffOn.congr fun q _ => by
        simp [seeleySndScale_apply, smul_eq_mul]
    exact (hsc.smul hcomp).congr fun q hq => by
      have hqt : 0 < q.2 := hq.2
      dsimp only [seeleyRemTerm]
      split_ifs with hq0
      · exact absurd hq0 (not_le.mpr hqt)
      · rfl

/-- Smoothness (`C^m`) of the remainder series `seeleyRem c f` for any `ValidSeeleySeq c`
when `f` is `C^m` on `E × (-∞, 0)`. -/
theorem contDiff_seeleyRem {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {c : ℕ → ℝ} (hc : ValidSeeleySeq c) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ m f (Set.univ ×ˢ Set.Iio 0)) :
    ContDiff ℝ m (seeleyRem c f) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  rcases p₀ with ⟨x₀, t₀⟩
  let cb : ContDiffBump (toEuclidean x₀) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  let χ : E → ℝ := cb ∘ toEuclidean
  have hχ_cd : ContDiff ℝ ∞ χ := cb.contDiff.comp toEuclidean.contDiff
  let U₀ : Set E := Euclidean.ball x₀ 1
  have hU₀_open : IsOpen U₀ := Euclidean.isOpen_ball
  have hx₀_U₀ : x₀ ∈ U₀ := Euclidean.mem_ball_self zero_lt_one
  have hχ_one : ∀ x ∈ U₀, χ x = 1 := by
    intro x hx
    dsimp only [U₀] at hx
    rw [Euclidean.ball_eq_preimage] at hx
    exact cb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  let K_E : Set E := Euclidean.closedBall x₀ 2
  have hK_E_compact : IsCompact K_E := Euclidean.isCompact_closedBall
  have hχ_zero : ∀ x, x ∉ K_E → χ x = 0 := by
    intro x hx
    dsimp only [K_E] at hx
    rw [Euclidean.closedBall_eq_preimage, mem_preimage, mem_closedBall] at hx
    have hnot : toEuclidean x ∉ Function.support cb := by
      rw [cb.support_eq, mem_ball]; linarith
    exact Function.notMem_support.mp hnot
  let Rtilde : ℕ → E × ℝ → F := fun k p => χ p.1 • seeleyRemTerm c f k p
  have hRtilde_cd : ∀ k : ℕ, ContDiff ℝ m (Rtilde k) := fun k =>
    ((hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst).smul (contDiff_seeleyRemTerm c hf k)
  let K : Set (E × ℝ) := K_E ×ˢ Icc (-2 : ℝ) (-1)
  have hK_compact : IsCompact K := hK_E_compact.prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Iio 0 := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    exact ⟨mem_univ x, lt_of_le_of_lt hs.2 (by norm_num)⟩
  have hU_open : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
  have hf_bound : ∀ i ≤ m, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖iteratedFDeriv ℝ i f q‖ ≤ M := by
    intro i hi
    have hcont_w : ContinuousOn (iteratedFDerivWithin ℝ i f (Set.univ ×ˢ Set.Iio 0))
        (Set.univ ×ˢ Set.Iio 0) :=
      (hf.of_le (show (i : WithTop ℕ∞) ≤ m from by exact_mod_cast hi)).continuousOn_iteratedFDerivWithin
        le_rfl hU_open.uniqueDiffOn
    have hcont : ContinuousOn (iteratedFDeriv ℝ i f) (Set.univ ×ˢ Set.Iio 0) :=
      hcont_w.congr fun q hq => (iteratedFDerivWithin_of_isOpen i hU_open hq).symm
    obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn (hcont.mono hK_sub)).isBounded.exists_norm_le
    refine ⟨max M 0, le_max_right _ _, fun q hq => ?_⟩
    exact (hM _ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  let Mf_val : ℕ → ℝ := fun i => if hi : i ≤ m then Classical.choose (hf_bound i hi) else 0
  have hMf_val_nonneg : ∀ i, 0 ≤ Mf_val i := fun i => by
    dsimp only [Mf_val]
    split_ifs with hi
    · exact (Classical.choose_spec (hf_bound i hi)).1
    · exact le_rfl
  have hMf_val_bd : ∀ i ≤ m, ∀ q ∈ K, ‖iteratedFDeriv ℝ i f q‖ ≤ Mf_val i := fun i hi q hq => by
    dsimp only [Mf_val]
    split_ifs
    exact (Classical.choose_spec (hf_bound i hi)).2 q hq
  have hχ_bound : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K_E, ‖iteratedFDeriv ℝ i χ x‖ ≤ C := by
    intro i
    have hcont : Continuous (iteratedFDeriv ℝ i χ) :=
      hχ_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨C, hC⟩ := (hK_E_compact.image hcont).isBounded.exists_norm_le
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  let Cχ : ℕ → ℝ := fun i => Classical.choose (hχ_bound i)
  have hCχ_nonneg : ∀ i, 0 ≤ Cχ i := fun i => (Classical.choose_spec (hχ_bound i)).1
  have hCχ_bd : ∀ i, ∀ x ∈ K_E, ‖iteratedFDeriv ℝ i χ x‖ ≤ Cχ i := fun i =>
    (Classical.choose_spec (hχ_bound i)).2
  have hφ_bound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (1 : ℝ) 2,
      ‖iteratedFDeriv ℝ i (deriv seeleyCutoff) s‖ ≤ B := by
    intro i
    have hcont : Continuous (iteratedFDeriv ℝ i (deriv seeleyCutoff)) :=
      deriv_seeleyCutoff_contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hcont).isBounded.exists_norm_le
    exact ⟨max B 0, le_max_right _ _, fun s hs => (hB _ (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  let Bφ : ℕ → ℝ := fun i => Classical.choose (hφ_bound i)
  have hBφ_nonneg : ∀ i, 0 ≤ Bφ i := fun i => (Classical.choose_spec (hφ_bound i)).1
  have hBφ_bd : ∀ i, ∀ s ∈ Icc (1 : ℝ) 2, ‖iteratedFDeriv ℝ i (deriv seeleyCutoff) s‖ ≤ Bφ i :=
    fun i => (Classical.choose_spec (hφ_bound i)).2
  let Cψ : ℕ → ℝ := fun a => ∑ p ∈ Finset.range (a + 1), (a.choose p : ℝ) * Cχ p * Bφ (a - p)
  have hCψ_nonneg : ∀ a, 0 ≤ Cψ a := fun a =>
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCχ_nonneg p)) (hBφ_nonneg _)
  let Cj : ℕ → ℝ := fun j =>
    ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * Cψ a * Mf_val (j - a)
  have hCj_nonneg : ∀ j, 0 ≤ Cj j := fun j =>
    Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCψ_nonneg a)) (hMf_val_nonneg _)
  let v : ℕ → ℕ → ℝ := fun j k => Cj j * |c k| * ((2 : ℝ) ^ k) ^ (j + 1)
  have hv_sum : ∀ j : ℕ, (j : ℕ∞) ≤ m → Summable (v j) := by
    intro j _
    have hs := (hc.summable_pow (j + 1)).mul_left (Cj j)
    refine hs.congr fun k => ?_
    dsimp only [v]; ring
  have hRtilde_bd : ∀ (j k : ℕ) (p : E × ℝ), (j : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ j (Rtilde k) p‖ ≤ v j k := by
    intro j k p hj
    have hj_nat : j ≤ m := by exact_mod_cast hj
    by_cases hp_in : p ∈ K_E ×ˢ Icc (((2 : ℝ) ^ k)⁻¹) (2 * ((2 : ℝ) ^ k)⁻¹)
    · have hp_pos : 0 < p.2 := lt_of_lt_of_le (by positivity) hp_in.2.1
      let W : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi 0
      have hW : IsOpen W := isOpen_univ.prod isOpen_Ioi
      have hpW : p ∈ W := ⟨mem_univ p.1, hp_pos⟩
      let ψ : E × ℝ → ℝ := fun q => χ q.1 * deriv seeleyCutoff ((2 : ℝ) ^ k * q.2)
      let g : E × ℝ → F := fun q => f (seeleyScaleMap E k q)
      have hψ_cd : ContDiff ℝ ∞ ψ :=
        (hχ_cd.comp contDiff_fst).mul (deriv_seeleyCutoff_contDiff.comp (seeleySndScale E k).contDiff)
      have hpre : seeleyScaleMap E k ⁻¹' (Set.univ ×ˢ Set.Iio (0 : ℝ)) = W := by
        ext ⟨x, t⟩
        simp only [mem_preimage, seeleyScaleMap_apply, mem_prod, mem_univ, mem_Iio, mem_Ioi,
          true_and, W]
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      have hmap : MapsTo (seeleyScaleMap E k) W (Set.univ ×ˢ Set.Iio 0) := by
        intro q hq; rw [← hpre] at hq; exact hq
      have hg_cd : ContDiffOn ℝ m g W := (hf.comp (seeleyScaleMap E k).contDiff.contDiffOn hmap)
      have heq_W : Rtilde k =ᶠ[𝓝 p] fun q => (c k * (2 : ℝ) ^ k) • (ψ q • g q) := by
        filter_upwards [hW.mem_nhds hpW] with q hq
        have hqt : 0 < q.2 := hq.2
        dsimp only [Rtilde, seeleyRemTerm, ψ, g]
        simp only [not_le.mpr hqt, ↓reduceIte, seeleyScaleMap_apply, smul_smul]
        congr 1
        ring
      have hφg_at : ContDiffAt ℝ j (fun q => ψ q • g q) p :=
        ((((hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn.smul hg_cd).of_le
          (by exact_mod_cast hj_nat)).contDiffAt (hW.mem_nhds hpW))
      rw [(heq_W.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply' hφg_at,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have hsmul_within : iteratedFDeriv ℝ j (fun q => ψ q • g q) p =
          iteratedFDerivWithin ℝ j (fun q => ψ q • g q) W p :=
        (iteratedFDerivWithin_of_isOpen j hW hpW).symm
      rw [hsmul_within]
      have hsmul_le := norm_iteratedFDerivWithin_smul_le
        ((hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) hg_cd hW.uniqueDiffOn hpW (by exact_mod_cast hj_nat)
      have hψ_bd : ∀ a ≤ j, ‖iteratedFDerivWithin ℝ a ψ W p‖ ≤ Cψ a * ((2 : ℝ) ^ k) ^ a := by
        intro a ha
        rw [iteratedFDerivWithin_of_isOpen a hW hpW]
        let ψ₁ : E × ℝ → ℝ := χ ∘ ContinuousLinearMap.fst ℝ E ℝ
        let ψ₂ : E × ℝ → ℝ := deriv seeleyCutoff ∘ seeleySndScale E k
        have hψ_eq : ψ = fun q => ψ₁ q * ψ₂ q := by
          ext q; simp [ψ, ψ₁, ψ₂, seeleySndScale_apply]
        rw [hψ_eq]
        have hmul_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
          (hχ_cd.comp (ContinuousLinearMap.fst ℝ E ℝ).contDiff)
          (deriv_seeleyCutoff_contDiff.comp (seeleySndScale E k).contDiff) p (WithTop.coe_le_coe.mpr le_top) (n := a)
        refine hmul_le.trans ?_
        dsimp only [Cψ]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hψ₁_bd : ‖iteratedFDeriv ℝ r ψ₁ p‖ ≤ Cχ r := by
          rw [(ContinuousLinearMap.fst ℝ E ℝ).iteratedFDeriv_comp_right hχ_cd p
            (WithTop.coe_le_coe.mpr le_top)]
          calc ‖(iteratedFDeriv ℝ r χ p.1).compContinuousLinearMap fun _ => ContinuousLinearMap.fst ℝ E ℝ‖
              ≤ ‖iteratedFDeriv ℝ r χ p.1‖ * ‖ContinuousLinearMap.fst ℝ E ℝ‖ ^ r :=
                (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)
            _ ≤ Cχ r * 1 ^ r :=
                mul_le_mul (hCχ_bd r p.1 hp_in.1)
                  (pow_le_pow_left₀ (norm_nonneg _)
                    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
                      rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]
                      exact le_max_left _ _)
                    r)
                  (by positivity) (hCχ_nonneg r)
            _ = Cχ r := by simp
        have hψ₂_bd : ‖iteratedFDeriv ℝ (a - r) ψ₂ p‖ ≤ Bφ (a - r) * ((2 : ℝ) ^ k) ^ a := by
          rw [(seeleySndScale E k).iteratedFDeriv_comp_right deriv_seeleyCutoff_contDiff p
            (WithTop.coe_le_coe.mpr le_top)]
          have hst : seeleySndScale E k p ∈ Icc (1 : ℝ) 2 := by
            rw [seeleySndScale_apply]
            have h1 : 1 ≤ (2 : ℝ) ^ k * p.2 := by
              calc (1 : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
                _ ≤ (2 : ℝ) ^ k * p.2 := mul_le_mul_of_nonneg_left hp_in.2.1 (by positivity)
            have h2 : (2 : ℝ) ^ k * p.2 ≤ 2 := by
              calc (2 : ℝ) ^ k * p.2 ≤ (2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ k)⁻¹) :=
                  mul_le_mul_of_nonneg_left hp_in.2.2 (by positivity)
                _ = 2 := by field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
            exact ⟨h1, h2⟩
          have hpow_le : ((2 : ℝ) ^ k) ^ (a - r) ≤ ((2 : ℝ) ^ k) ^ a :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le a r)
          calc ‖(iteratedFDeriv ℝ (a - r) (deriv seeleyCutoff) (seeleySndScale E k p)).compContinuousLinearMap
                  fun _ => seeleySndScale E k‖
              ≤ ‖iteratedFDeriv ℝ (a - r) (deriv seeleyCutoff) (seeleySndScale E k p)‖ *
                  ‖seeleySndScale E k‖ ^ (a - r) :=
                (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)
            _ ≤ Bφ (a - r) * ((2 : ℝ) ^ k) ^ (a - r) :=
                mul_le_mul (hBφ_bd (a - r) _ hst)
                  (pow_le_pow_left₀ (norm_nonneg _) (opNorm_seeleySndScale_le E k) _)
                  (by positivity) (hBφ_nonneg _)
            _ ≤ Bφ (a - r) * ((2 : ℝ) ^ k) ^ a :=
                mul_le_mul_of_nonneg_left hpow_le (hBφ_nonneg _)
        have hstep := mul_le_mul
          (mul_le_mul_of_nonneg_left hψ₁_bd (Nat.cast_nonneg (a.choose r))) hψ₂_bd
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg (a.choose r)) (hCχ_nonneg r))
        refine hstep.trans_eq (by ring)
      have hg_bd : ∀ b ≤ j, ‖iteratedFDerivWithin ℝ b g W p‖ ≤ Mf_val b * ((2 : ℝ) ^ k) ^ b := by
        intro b hb
        have hW_pre : UniqueDiffOn ℝ (seeleyScaleMap E k ⁻¹' (Set.univ ×ˢ Set.Iio (0 : ℝ))) := by
          rw [hpre]; exact hW.uniqueDiffOn
        have hcomp_w := (seeleyScaleMap E k).iteratedFDerivWithin_comp_right hf hU_open.uniqueDiffOn
          hW_pre (x := p) (hmap hpW) (by exact_mod_cast hb.trans hj_nat)
        have hcomp_W : iteratedFDerivWithin ℝ b g W p =
            (iteratedFDerivWithin ℝ b f (Set.univ ×ˢ Set.Iio 0) (seeleyScaleMap E k p)).compContinuousLinearMap
              fun _ => seeleyScaleMap E k := by
          rw [hpre] at hcomp_w
          exact hcomp_w
        have hp_K : seeleyScaleMap E k p ∈ K := by
          rw [seeleyScaleMap_apply]
          refine ⟨hp_in.1, ?_, ?_⟩
          · have h2 : (2 : ℝ) ^ k * p.2 ≤ 2 := by
              calc (2 : ℝ) ^ k * p.2 ≤ (2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ k)⁻¹) :=
                  mul_le_mul_of_nonneg_left hp_in.2.2 (by positivity)
                _ = 2 := by field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
            linarith
          · have h1 : 1 ≤ (2 : ℝ) ^ k * p.2 := by
              calc (1 : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
                _ ≤ (2 : ℝ) ^ k * p.2 := mul_le_mul_of_nonneg_left hp_in.2.1 (by positivity)
            linarith
        rw [hcomp_W, iteratedFDerivWithin_of_isOpen b hU_open (hK_sub hp_K)]
        calc ‖(iteratedFDeriv ℝ b f (seeleyScaleMap E k p)).compContinuousLinearMap fun _ => seeleyScaleMap E k‖
            ≤ ‖iteratedFDeriv ℝ b f (seeleyScaleMap E k p)‖ * ‖seeleyScaleMap E k‖ ^ b :=
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)
          _ ≤ Mf_val b * ((2 : ℝ) ^ k) ^ b :=
              mul_le_mul (hMf_val_bd b (hb.trans hj_nat) _ hp_K)
                (pow_le_pow_left₀ (norm_nonneg _) (opNorm_seeleyScaleMap_le E k) _)
                (by positivity) (hMf_val_nonneg b)
      have hprod_le : ‖iteratedFDerivWithin ℝ j (fun q => ψ q • g q) W p‖ ≤ Cj j * ((2 : ℝ) ^ k) ^ j := by
        refine hsmul_le.trans ?_
        dsimp only [Cj]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_range] at ha
        have ha_le : a ≤ j := Nat.lt_succ_iff.mp ha
        have hstep := mul_le_mul
          (mul_le_mul_of_nonneg_left (hψ_bd a ha_le) (Nat.cast_nonneg (j.choose a)))
          (hg_bd (j - a) (Nat.sub_le j a)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg (j.choose a)) (mul_nonneg (hCψ_nonneg a) (by positivity)))
        refine hstep.trans_eq ?_
        have hpow_add : ((2 : ℝ) ^ k) ^ a * ((2 : ℝ) ^ k) ^ (j - a) = ((2 : ℝ) ^ k) ^ j := by
          rw [← pow_add, Nat.add_sub_cancel' ha_le]
        calc ((j.choose a : ℝ) * (Cψ a * ((2 : ℝ) ^ k) ^ a)) * (Mf_val (j - a) * ((2 : ℝ) ^ k) ^ (j - a))
            = (j.choose a : ℝ) * Cψ a * Mf_val (j - a) * (((2 : ℝ) ^ k) ^ a * ((2 : ℝ) ^ k) ^ (j - a)) := by ring
          _ = (j.choose a : ℝ) * Cψ a * Mf_val (j - a) * ((2 : ℝ) ^ k) ^ j := by rw [hpow_add]
      calc |c k| * (2 : ℝ) ^ k * ‖iteratedFDerivWithin ℝ j (fun q => ψ q • g q) W p‖
          ≤ |c k| * (2 : ℝ) ^ k * (Cj j * ((2 : ℝ) ^ k) ^ j) := by
            gcongr
        _ = v j k := by dsimp only [v]; rw [pow_succ]; ring
    · let S : Set (E × ℝ) := K_E ×ˢ Icc (((2 : ℝ) ^ k)⁻¹) (2 * ((2 : ℝ) ^ k)⁻¹)
      have hS_closed : IsClosed S := hK_E_compact.isClosed.prod isClosed_Icc
      have hev_zero : Rtilde k =ᶠ[𝓝 p] 0 := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hp_in] with q hq
        rw [mem_compl_iff, mem_prod, mem_Icc, not_and_or, not_and_or] at hq
        dsimp only [Rtilde, seeleyRemTerm, Pi.zero_apply]
        rcases hq with hqE | hqt | hqt
        · rw [hχ_zero q.1 hqE, zero_smul]
        · have hqt' : q.2 < ((2 : ℝ) ^ k)⁻¹ := lt_of_not_ge hqt
          split_ifs with hq0
          · simp
          · have hlt : (2 : ℝ) ^ k * q.2 < 1 := by
              calc (2 : ℝ) ^ k * q.2 < (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ :=
                    mul_lt_mul_of_pos_left hqt' (by positivity)
                _ = 1 := mul_inv_cancel₀ (by positivity)
            rw [deriv_seeleyCutoff_eq_zero_of_lt_one hlt, mul_zero, zero_smul, smul_zero]
        · have hqt' : 2 * ((2 : ℝ) ^ k)⁻¹ < q.2 := lt_of_not_ge hqt
          split_ifs with hq0
          · simp
          · have hgt : 2 < (2 : ℝ) ^ k * q.2 := by
              calc (2 : ℝ) = (2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ k)⁻¹) := by
                    field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
                _ < (2 : ℝ) ^ k * q.2 := mul_lt_mul_of_pos_left hqt' (by positivity)
            rw [deriv_seeleyCutoff_eq_zero_of_two_lt hgt, mul_zero, zero_smul, smul_zero]
      rw [(hev_zero.iteratedFDeriv ℝ j).eq_of_nhds, show iteratedFDeriv ℝ j (0 : E × ℝ → F) p = 0 from by
        change iteratedFDeriv ℝ j (fun _ => (0 : F)) p = 0
        rcases j with _ | j
        · ext; simp
        · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : F)) p, norm_zero]
      dsimp only [v]
      exact mul_nonneg (mul_nonneg (hCj_nonneg j) (abs_nonneg _)) (by positivity)
  have htsum_cd : ContDiff ℝ m (fun q : E × ℝ => ∑' k : ℕ, Rtilde k q) :=
    contDiff_tsum hRtilde_cd hv_sum hRtilde_bd
  have hev_eq : (fun q : E × ℝ => ∑' k : ℕ, Rtilde k q) =ᶠ[𝓝 (x₀, t₀)] seeleyRem c f := by
    filter_upwards [(hU₀_open.prod isOpen_univ).mem_nhds ⟨hx₀_U₀, mem_univ t₀⟩] with q hq
    simp only [Rtilde, seeleyRem]
    exact tsum_congr fun k => by rw [hχ_one q.1 hq.1, one_smul]
  exact (htsum_cd.contDiffAt).congr_of_eventuallyEq hev_eq.symm

private theorem continuous_seeleyExtend {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℕ → ℝ} (hc : ValidSeeleySeq c) {f : E × ℝ → F}
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Iic 0)) :
    Continuous (seeleyExtend c f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hev : seeleyExtend c f =ᶠ[𝓝 (x₀, t₀)] f := by
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds (⟨mem_univ x₀, ht₀⟩ : (x₀, t₀) ∈ Set.univ ×ˢ Set.Iio (0 : ℝ))] with q hq
      exact seeleyExtend_eqOn c f ⟨mem_univ _, Set.mem_Iic.mpr (Set.mem_Iio.mp hq.2).le⟩
    exact (hf.continuousAt ((isOpen_univ.prod isOpen_Iio).mem_nhds (⟨mem_univ x₀, ht₀⟩ : (x₀, t₀) ∈ Set.univ ×ˢ Set.Iio (0 : ℝ)) |>
      Filter.mem_of_superset <| fun _ hq => ⟨mem_univ _, Set.mem_Iic.mpr (Set.mem_Iio.mp hq.2).le⟩)).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hE0 : seeleyExtend c f (x₀, 0) = f (x₀, 0) :=
      seeleyExtend_eqOn c f ⟨mem_univ _, Set.mem_Iic.mpr le_rfl⟩
    rw [hE0]
    let K : Set (E × ℝ) := Euclidean.closedBall x₀ 1 ×ˢ Icc (-2 : ℝ) 0
    have hK_compact : IsCompact K := Euclidean.isCompact_closedBall.prod isCompact_Icc
    have hK_sub : K ⊆ Set.univ ×ˢ Set.Iic 0 := fun q hq => ⟨mem_univ q.1, hq.2.2⟩
    obtain ⟨M₀, hM₀⟩ := (hK_compact.image_of_continuousOn (hf.mono hK_sub)).isBounded.exists_norm_le
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hM_bd : ∀ q ∈ K, ‖f q‖ ≤ M := fun q hq => (hM₀ _ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
    have hx₀_K : (x₀, (0 : ℝ)) ∈ K :=
      ⟨Euclidean.ball_subset_closedBall (Euclidean.mem_ball_self zero_lt_one), by norm_num, le_rfl⟩
    have hx₀_bd : ‖f (x₀, 0)‖ ≤ M := hM_bd _ hx₀_K
    have htail_tend : Tendsto (fun N : ℕ => ∑' k : ℕ, |c (k + N)|) atTop (𝓝 0) := by
      have hs := hc.summable.abs
      have hsub : ∀ N : ℕ, (∑' k : ℕ, |c (k + N)|) = (∑' k : ℕ, |c k|) - ∑ k ∈ Finset.range N, |c k| := by
        intro N
        linarith [hs.sum_add_tsum_nat_add N]
      simp_rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, |c k|)).sub hs.hasSum.tendsto_sum_nat
    have h2M_pos : 0 < 2 * M + 1 := by positivity
    obtain ⟨N, hN⟩ := (htail_tend.eventually (Iio_mem_nhds (div_pos (half_pos hε) h2M_pos))).exists
    let SN : ℝ := ∑ k ∈ Finset.range N, |c k| + 1
    have hSN_pos : 0 < SN := by positivity
    have hf_cont_at : ContinuousWithinAt f (Set.univ ×ˢ Set.Iic 0) (x₀, 0) :=
      hf (x₀, 0) ⟨mem_univ x₀, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hf_cont_at
      ((ε / 2) / SN) (div_pos (half_pos hε) hSN_pos)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp
      (Euclidean.isOpen_ball.mem_nhds (Euclidean.mem_ball_self zero_lt_one : x₀ ∈ Euclidean.ball x₀ 1))
    let δ : ℝ := min δ₀ (min (δ₂ / ((2 : ℝ) ^ N + 1)) ((2 : ℝ) ^ N)⁻¹)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (div_pos hδ₂_pos (by positivity)) (by positivity))
    refine ⟨δ, hδ_pos, fun ⟨x, t⟩ hdist => ?_⟩
    rcases le_or_gt t 0 with ht | ht
    · rw [seeleyExtend_eqOn c f ⟨mem_univ x, Set.mem_Iic.mpr ht⟩]
      have hdist2 : dist (x, t) (x₀, (0 : ℝ)) < δ₂ := by
        refine hdist.trans (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) ?_))
        exact div_lt_self hδ₂_pos (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)])
      have hlt := hδ₂ ⟨mem_univ x, Set.mem_Iic.mpr ht⟩ hdist2
      have hSN1 : 1 ≤ SN := by simp [SN]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact hlt.trans_le (div_le_self (half_pos hε).le hSN1 |>.trans (by linarith))
    · have hE_fin : ∃ Kfin : ℕ, ∀ k, Kfin ≤ k → seeleyCutoff ((2 : ℝ) ^ k * t) = 0 := by
        obtain ⟨Kfin, hKfin⟩ := exists_two_pow_mul_gt ht
        exact ⟨Kfin, fun k hk => seeleyCutoff_eq_zero (hKfin k hk t (by linarith)).le⟩
      obtain ⟨Kfin, hKfin⟩ := hE_fin
      have hsum_term : Summable (fun k : ℕ =>
          (c k * seeleyCutoff ((2 : ℝ) ^ k * t)) • f (x, -(2 : ℝ) ^ k * t)) :=
        summable_of_ne_finset_zero (s := Finset.range Kfin) fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          rw [hKfin k hk, mul_zero, zero_smul]
      have hsum_const : Summable (fun k : ℕ => c k • f (x₀, 0)) := hc.summable.smul_const _
      have hf_const : (∑' k : ℕ, c k • f (x₀, 0)) = f (x₀, 0) := by
        rw [hc.summable.tsum_smul_const, hc.tsum_eq_one, one_smul]
      simp only [seeleyExtend, not_le.mpr ht, ↓reduceIte]
      have hdiff_eq : (∑' k : ℕ, (c k * seeleyCutoff ((2 : ℝ) ^ k * t)) • f (x, -(2 : ℝ) ^ k * t)) -
          f (x₀, 0) =
          ∑' k : ℕ, c k • (seeleyCutoff ((2 : ℝ) ^ k * t) • f (x, -(2 : ℝ) ^ k * t) - f (x₀, 0)) := by
        conv_lhs => rhs; rw [← hf_const]
        rw [← hsum_term.tsum_sub hsum_const]
        refine tsum_congr fun k => ?_
        rw [smul_sub, smul_smul]
      rw [dist_eq_norm, hdiff_eq]
      have hsum_diff : Summable (fun k : ℕ =>
          c k • (seeleyCutoff ((2 : ℝ) ^ k * t) • f (x, -(2 : ℝ) ^ k * t) - f (x₀, 0))) := by
        refine (hsum_term.sub hsum_const).congr fun k => ?_
        rw [smul_sub, smul_smul]
      rw [← hsum_diff.sum_add_tsum_nat_add N]
      have hdx : dist x x₀ < δ := lt_of_le_of_lt (le_max_left _ _) hdist
      have hdt : t < δ := by
        have h1 : ‖t - 0‖ ≤ dist (x, t) (x₀, (0 : ℝ)) := le_max_right _ _
        rw [sub_zero, Real.norm_of_nonneg ht.le] at h1
        exact lt_of_le_of_lt h1 hdist
      have hx_KE : x ∈ Euclidean.closedBall x₀ 1 :=
        Euclidean.ball_subset_closedBall (hδ₀ (lt_of_lt_of_le hdx (min_le_left _ _)))
      have hpart1 : ‖∑ k ∈ Finset.range N,
          c k • (seeleyCutoff ((2 : ℝ) ^ k * t) • f (x, -(2 : ℝ) ^ k * t) - f (x₀, 0))‖ < ε / 2 := by
        have hle_sum : ‖∑ k ∈ Finset.range N,
            c k • (seeleyCutoff ((2 : ℝ) ^ k * t) • f (x, -(2 : ℝ) ^ k * t) - f (x₀, 0))‖ ≤
            ∑ k ∈ Finset.range N, |c k| * ((ε / 2) / SN) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [Finset.mem_range] at hk
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h2kt : (2 : ℝ) ^ k * t ≤ 1 := by
            have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk.le
            have ht_le : t ≤ ((2 : ℝ) ^ N)⁻¹ :=
              (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
            calc (2 : ℝ) ^ k * t ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹ :=
                  mul_le_mul hk_le ht_le ht.le (by positivity)
              _ = 1 := mul_inv_cancel₀ (by positivity)
          rw [seeleyCutoff_eq_one h2kt, one_smul]
          have hq_mem : (x, -(2 : ℝ) ^ k * t) ∈ Set.univ ×ˢ Set.Iic (0 : ℝ) :=
            ⟨mem_univ x, Set.mem_Iic.mpr (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])⟩
          have hq_dist : dist (x, -(2 : ℝ) ^ k * t) (x₀, (0 : ℝ)) < δ₂ := by
            rw [Prod.dist_eq]
            have h1 : dist x x₀ < δ₂ / ((2 : ℝ) ^ N + 1) :=
              hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            have h1' : dist x x₀ < δ₂ := by
              exact lt_of_lt_of_le h1 (div_le_self hδ₂_pos.le (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]))
            have h2 : dist (-(2 : ℝ) ^ k * t) 0 < δ₂ := by
              rw [Real.dist_eq, sub_zero, abs_mul, abs_neg,
                abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), abs_of_pos ht]
              have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk.le
              have ht_lt : t < δ₂ / ((2 : ℝ) ^ N + 1) :=
                hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
              calc (2 : ℝ) ^ k * t ≤ (2 : ℝ) ^ N * t := mul_le_mul_of_nonneg_right hk_le ht.le
                _ < (2 : ℝ) ^ N * (δ₂ / ((2 : ℝ) ^ N + 1)) := mul_lt_mul_of_pos_left ht_lt (by positivity)
                _ ≤ δ₂ := by
                    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                    nlinarith
            exact max_lt h1' h2
          simpa only [dist_eq_norm] using (hδ₂ hq_mem hq_dist).le
        have hSN_lt : (∑ k ∈ Finset.range N, |c k|) * ((ε / 2) / SN) < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hSN_pos]
          have hsum_lt : ∑ k ∈ Finset.range N, |c k| < SN := by simp [SN]
          exact (mul_lt_mul_of_pos_right hsum_lt (half_pos hε)).trans_eq (mul_comm _ _)
        exact hle_sum.trans_lt (by simpa [Finset.sum_mul] using hSN_lt)
      have hpart2 : ‖∑' i : ℕ, c (i + N) •
          (seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0))‖ < ε / 2 := by
        have hterm_bd : ∀ i : ℕ, ‖c (i + N) •
            (seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0))‖ ≤
            |c (i + N)| * (2 * M) := by
          intro i
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          by_cases h2t : 2 ≤ (2 : ℝ) ^ (i + N) * t
          · rw [seeleyCutoff_eq_zero h2t, zero_smul, zero_sub, norm_neg]
            linarith [hx₀_bd]
          · have h2t_lt : (2 : ℝ) ^ (i + N) * t < 2 := lt_of_not_ge h2t
            have hqK : (x, -(2 : ℝ) ^ (i + N) * t) ∈ K :=
              ⟨hx_KE, by linarith, by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (i + N) by positivity]⟩
            have hfq : ‖f (x, -(2 : ℝ) ^ (i + N) * t)‖ ≤ M := hM_bd _ hqK
            calc ‖seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0)‖
                ≤ ‖seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t)‖ + ‖f (x₀, 0)‖ :=
                  norm_sub_le _ _
              _ ≤ 1 * M + M := by
                  refine add_le_add ?_ hx₀_bd
                  rw [norm_smul, Real.norm_of_nonneg (seeleyCutoff_nonneg _)]
                  exact mul_le_mul (seeleyCutoff_le_one _) hfq (norm_nonneg _) zero_le_one
              _ = 2 * M := by ring
        have hdom_sum : Summable (fun i : ℕ => |c (i + N)| * (2 * M)) :=
          ((summable_nat_add_iff N).2 hc.summable.abs).mul_right (2 * M)
        have htail_sum : Summable (fun i : ℕ => ‖c (i + N) •
            (seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hdom_sum
        calc ‖∑' i : ℕ, c (i + N) •
              (seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0))‖
            ≤ ∑' i : ℕ, ‖c (i + N) •
                (seeleyCutoff ((2 : ℝ) ^ (i + N) * t) • f (x, -(2 : ℝ) ^ (i + N) * t) - f (x₀, 0))‖ :=
              norm_tsum_le_tsum_norm htail_sum
          _ ≤ ∑' i : ℕ, |c (i + N)| * (2 * M) := htail_sum.tsum_le_tsum hterm_bd hdom_sum
          _ = (∑' i : ℕ, |c (i + N)|) * (2 * M) := tsum_mul_right
          _ ≤ (∑' i : ℕ, |c (i + N)|) * (2 * M + 1) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (tsum_nonneg fun _ => abs_nonneg _)
          _ < ε / 2 := (lt_div_iff₀ h2M_pos).mp hN
      exact (norm_add_le _ _).trans_lt (by linarith)
  · obtain ⟨K, hK⟩ := seeleyExtend_eq_sum_of_gt c f ht₀
    let W : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (t₀ / 2)
    have hW : IsOpen W := isOpen_univ.prod isOpen_Ioi
    have hpW : (x₀, t₀) ∈ W := ⟨mem_univ x₀, half_lt_self ht₀⟩
    have hsum_cont : ContinuousOn (fun q : E × ℝ =>
        ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) • f (q.1, -(2 : ℝ) ^ k * q.2)) W := by
      refine continuousOn_finsetSum _ fun k _ => ?_
      have hsc : Continuous (fun q : E × ℝ => c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) :=
        continuous_const.mul (seeleyCutoff_contDiff.continuous.comp (continuous_const.mul continuous_snd))
      have hmap : MapsTo (seeleyScaleMap E k) W (Set.univ ×ˢ Set.Iic 0) := by
        intro q hq
        rw [seeleyScaleMap_apply]
        have hqt : t₀ / 2 < q.2 := hq.2
        refine ⟨mem_univ _, Set.mem_Iic.mpr ?_⟩
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity, half_pos ht₀]
      have hf_comp : ContinuousOn (fun q : E × ℝ => f (q.1, -(2 : ℝ) ^ k * q.2)) W :=
        (hf.comp (seeleyScaleMap E k).continuous.continuousOn hmap).congr fun q _ => by
          simp [seeleyScaleMap_apply]
      exact hsc.continuousOn.smul hf_comp
    have hev : (fun q : E × ℝ =>
        ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) • f (q.1, -(2 : ℝ) ^ k * q.2)) =ᶠ[𝓝 (x₀, t₀)]
        seeleyExtend c f := by
      filter_upwards [hW.mem_nhds hpW] with q hq
      exact (hK q hq.2).symm
    exact (hsum_cont.continuousAt (hW.mem_nhds hpW)).congr hev

private noncomputable def precompInlCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun T => T.comp (ContinuousLinearMap.inl ℝ E ℝ)
      map_add' := fun T₁ T₂ => by ext u; simp
      map_smul' := fun r T => by ext u; simp }
    1 (fun T => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
      calc ‖T (u, (0 : ℝ))‖ ≤ ‖T‖ * ‖(u, (0 : ℝ))‖ := T.le_opNorm _
        _ = ‖T‖ * ‖u‖ := by simp [Prod.norm_def])

private noncomputable def assembleProdCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ((E →L[ℝ] F) × F) →L[ℝ] (E × ℝ →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight p.2
      map_add' := fun p₁ p₂ => ContinuousLinearMap.ext fun v => by
        rcases v with ⟨u, s⟩
        change (p₁.1 u + p₂.1 u) + s • (p₁.2 + p₂.2) =
          (p₁.1 u + s • p₁.2) + (p₂.1 u + s • p₂.2)
        rw [smul_add]; abel
      map_smul' := fun r p => ContinuousLinearMap.ext fun v => by
        rcases v with ⟨u, s⟩
        change (r • p.1) u + s • (r • p.2) = r • (p.1 u + s • p.2)
        simp [smul_add, smul_smul, mul_comm] }
    2 (fun p => by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg p)) fun v => ?_
      rcases v with ⟨u, s⟩
      change ‖p.1 u + s • p.2‖ ≤ 2 * ‖p‖ * ‖(u, s)‖
      have h1 : ‖p.1 u‖ ≤ ‖p‖ * ‖(u, s)‖ :=
        (p.1.le_opNorm u).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
      have h2 : ‖s • p.2‖ ≤ ‖p‖ * ‖(u, s)‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (norm_nonneg _)
      calc ‖p.1 u + s • p.2‖ ≤ ‖p.1 u‖ + ‖s • p.2‖ := norm_add_le _ _
        _ ≤ ‖p‖ * ‖(u, s)‖ + ‖p‖ * ‖(u, s)‖ := add_le_add h1 h2
        _ = 2 * ‖p‖ * ‖(u, s)‖ := by ring)

private theorem clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ℕ) (T : ℕ → E →L[ℝ] F) (v : E) :
    (∑ k ∈ s, T k) v = ∑ k ∈ s, T k v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private theorem contDiff_seeleyExtend_sameUniv {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {c : ℕ → ℝ} {f : E × ℝ → F},
      ValidSeeleySeq c → CkHalfSpace m f → ContDiff ℝ m (seeleyExtend c f)
  | 0, F, _, _, _, c, f, hc, hf => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_seeleyExtend hc hf.2.1
  | m + 1, F, _, _, _, c, f, hc, hf => by
    have hcont_E : Continuous (seeleyExtend c f) := continuous_seeleyExtend hc hf.2.1
    obtain ⟨g₁, _, hg₁_eq, hg₁_ck⟩ := hf.exists_fderiv_ext
    let Φx := precompInlCLM E F
    let Φt : (E × ℝ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (0, 1)
    let gx : E × ℝ → (E →L[ℝ] F) := seeleyExtend c (Φx ∘ g₁)
    let c' : ℕ → ℝ := fun k => c k * (-(2 : ℝ) ^ k)
    let gt : E × ℝ → F := fun p => seeleyExtend c' (Φt ∘ g₁) p + seeleyRem c f p
    let L : E × ℝ → (E × ℝ →L[ℝ] F) := fun p => assembleProdCLM E F (gx p, gt p)
    have hgx_cd : ContDiff ℝ m gx := contDiff_seeleyExtend_sameUniv m hc (hg₁_ck Φx)
    have hgt1_cd : ContDiff ℝ m (seeleyExtend c' (Φt ∘ g₁)) :=
      contDiff_seeleyExtend_sameUniv m hc.shift (hg₁_ck Φt)
    have hgt2_cd : ContDiff ℝ m (seeleyRem c f) :=
      contDiff_seeleyRem hc (hf.1.of_le (by exact_mod_cast Nat.le_succ m))
    have hL_cd : ContDiff ℝ m L :=
      (assembleProdCLM E F).contDiff.comp (hgx_cd.prodMk (hgt1_cd.add hgt2_cd))
    have hL_cont : Continuous L := hL_cd.continuous
    have hdiff_off : ∀ p : E × ℝ, p.2 ≠ 0 → HasFDerivAt (seeleyExtend c f) (L p) p := by
      intro p hp
      rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
      · have hU : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
        have hpU : p ∈ Set.univ ×ˢ Set.Iio (0 : ℝ) := ⟨mem_univ p.1, hp_neg⟩
        have hf_diff : HasFDerivAt f (fderiv ℝ f p) p :=
          ((hf.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
        have hev : seeleyExtend c f =ᶠ[𝓝 p] f := by
          filter_upwards [hU.mem_nhds hpU] with q hq
          exact seeleyExtend_eqOn c f ⟨mem_univ _, Set.mem_Iic.mpr (Set.mem_Iio.mp hq.2).le⟩
        have hLp : L p = fderiv ℝ f p := by
          have hgx_p : gx p = Φx (g₁ p) :=
            seeleyExtend_eqOn c (Φx ∘ g₁) ⟨mem_univ _, Set.mem_Iic.mpr hp_neg.le⟩
          have hgt1_p : seeleyExtend c' (Φt ∘ g₁) p = Φt (g₁ p) :=
            seeleyExtend_eqOn c' (Φt ∘ g₁) ⟨mem_univ _, Set.mem_Iic.mpr hp_neg.le⟩
          have hgt2_p : seeleyRem c f p = 0 := by
            rw [seeleyRem, show (fun k => seeleyRemTerm c f k p) = fun _ => (0 : F) from
              funext fun k => by simp [seeleyRemTerm, hp_neg.le], hasSum_zero.tsum_eq]
          refine ContinuousLinearMap.ext fun v => ?_
          rcases v with ⟨u, s⟩
          change gx p u + s • (seeleyExtend c' (Φt ∘ g₁) p + seeleyRem c f p) = fderiv ℝ f p (u, s)
          rw [hgx_p, hgt1_p, hgt2_p, add_zero]
          dsimp only [Φx, precompInlCLM, Φt]
          change g₁ p (u, (0 : ℝ)) + s • g₁ p (0, (1 : ℝ)) = fderiv ℝ f p (u, s)
          rw [hg₁_eq p hpU, ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add]
          congr 1; ext <;> simp
        rw [hLp]
        exact hf_diff.congr_of_eventuallyEq hev
      · obtain ⟨K, hK⟩ := exists_two_pow_mul_gt hp_pos
        let W : Set (E × ℝ) := Set.univ ×ˢ Set.Ioi (p.2 / 2)
        have hW : IsOpen W := isOpen_univ.prod isOpen_Ioi
        have hpW : p ∈ W := ⟨mem_univ p.1, half_lt_self hp_pos⟩
        have hterm_diff : ∀ k : ℕ, HasFDerivAt
            (fun q : E × ℝ => (c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) • f (q.1, -(2 : ℝ) ^ k * q.2))
            ((c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
              ((fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2)).comp (seeleyScaleMap E k)) +
             ((c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
              ContinuousLinearMap.snd ℝ E ℝ).smulRight (f (p.1, -(2 : ℝ) ^ k * p.2))) p := by
          intro k
          have hφ_at : HasFDerivAt (fun q : E × ℝ => c k * seeleyCutoff ((2 : ℝ) ^ k * q.2))
              ((c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
                ContinuousLinearMap.snd ℝ E ℝ) p := by
            have h1 : HasDerivAt seeleyCutoff (deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) ((2 : ℝ) ^ k * p.2) :=
              (seeleyCutoff_contDiff.differentiable (by simp) _).hasDerivAt
            have h2 : HasFDerivAt (seeleySndScale E k) (seeleySndScale E k) p :=
              (seeleySndScale E k).hasFDerivAt
            have h3 := (h1.comp_hasFDerivAt p h2).const_mul (c k)
            refine h3.congr_fderiv ?_
            refine ContinuousLinearMap.ext fun v => ?_
            rcases v with ⟨u, s⟩
            simp [seeleySndScale, smul_eq_mul]; ring
          have hf_at : HasFDerivAt (fun q : E × ℝ => f (q.1, -(2 : ℝ) ^ k * q.2))
              ((fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2)).comp (seeleyScaleMap E k)) p := by
            have hU : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
            have hsc_mem : seeleyScaleMap E k p ∈ Set.univ ×ˢ Set.Iio (0 : ℝ) := by
              rw [seeleyScaleMap_apply]
              exact ⟨mem_univ p.1, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)) hp_pos⟩
            have hfp : HasFDerivAt f (fderiv ℝ f (seeleyScaleMap E k p)) (seeleyScaleMap E k p) :=
              ((hf.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hsc_mem)).hasFDerivAt
            have hcomp := hfp.comp p (seeleyScaleMap E k).hasFDerivAt
            simpa only [Function.comp_def, seeleyScaleMap_apply] using hcomp
          exact hφ_at.smul hf_at
        have hsum_at : HasFDerivAt (fun q : E × ℝ =>
            ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) • f (q.1, -(2 : ℝ) ^ k * q.2))
            (∑ k ∈ Finset.range K,
              ((c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
                ((fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2)).comp (seeleyScaleMap E k)) +
               ((c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
                ContinuousLinearMap.snd ℝ E ℝ).smulRight (f (p.1, -(2 : ℝ) ^ k * p.2)))) p :=
          HasFDerivAt.fun_sum fun k _ => hterm_diff k
        have hev : seeleyExtend c f =ᶠ[𝓝 p] fun q : E × ℝ =>
            ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * q.2)) • f (q.1, -(2 : ℝ) ^ k * q.2) := by
          filter_upwards [hW.mem_nhds hpW] with q hq
          have hqt : p.2 / 2 < q.2 := hq.2
          have hq_pos : 0 < q.2 := lt_trans (half_pos hp_pos) hqt
          simp only [seeleyExtend, not_le.mpr hq_pos, ↓reduceIte]
          refine tsum_eq_sum fun k hk => ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [seeleyCutoff_eq_zero (hK k hk q.2 hqt).le, mul_zero, zero_smul]
        have hgx_p : gx p = ∑ k ∈ Finset.range K,
            (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • (Φx (g₁ (p.1, -(2 : ℝ) ^ k * p.2))) := by
          change seeleyExtend c (Φx ∘ g₁) p = _
          simp only [seeleyExtend, not_le.mpr hp_pos, ↓reduceIte]
          refine tsum_eq_sum fun k hk => ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [seeleyCutoff_eq_zero (hK k hk p.2 (half_lt_self hp_pos)).le, mul_zero, zero_smul]
        have hgt1_p : seeleyExtend c' (Φt ∘ g₁) p = ∑ k ∈ Finset.range K,
            (c' k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • (Φt (g₁ (p.1, -(2 : ℝ) ^ k * p.2))) := by
          simp only [seeleyExtend, not_le.mpr hp_pos, ↓reduceIte]
          refine tsum_eq_sum fun k hk => ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [seeleyCutoff_eq_zero (hK k hk p.2 (half_lt_self hp_pos)).le, mul_zero, zero_smul]
        have hgt2_p : seeleyRem c f p = ∑ k ∈ Finset.range K,
            (c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (p.1, -(2 : ℝ) ^ k * p.2) := by
          rw [seeleyRem, tsum_eq_sum (s := Finset.range K) fun k hk => ?_]
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp only [seeleyRemTerm, not_le.mpr hp_pos, ↓reduceIte]
          · rw [Finset.mem_range, not_lt] at hk
            simp only [seeleyRemTerm, not_le.mpr hp_pos, ↓reduceIte]
            rw [deriv_seeleyCutoff_eq_zero_of_two_lt (hK k hk p.2 (half_lt_self hp_pos)),
              mul_zero, zero_smul]
        have hL_eq : L p = ∑ k ∈ Finset.range K,
            ((c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
              ((fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2)).comp (seeleyScaleMap E k)) +
             ((c k * (2 : ℝ) ^ k * deriv seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
              ContinuousLinearMap.snd ℝ E ℝ).smulRight (f (p.1, -(2 : ℝ) ^ k * p.2))) := by
          refine ContinuousLinearMap.ext fun v => ?_
          rcases v with ⟨u, s⟩
          change gx p u + s • (seeleyExtend c' (Φt ∘ g₁) p + seeleyRem c f p) = _
          rw [hgx_p, hgt1_p, hgt2_p, clm_sum_apply, clm_sum_apply]
          simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
            seeleyScaleMap_apply, smul_add, Finset.smul_sum, smul_smul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hmem : (p.1, -(2 : ℝ) ^ k * p.2) ∈ Set.univ ×ˢ Set.Iio (0 : ℝ) :=
            ⟨mem_univ p.1, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)) hp_pos⟩
          have hg1k : g₁ (p.1, -(2 : ℝ) ^ k * p.2) = fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) := hg₁_eq _ hmem
          have hΦx : Φx (g₁ (p.1, -(2 : ℝ) ^ k * p.2)) u = fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (u, 0) := by
            rw [hg1k]; rfl
          have hΦt : Φt (g₁ (p.1, -(2 : ℝ) ^ k * p.2)) = fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (0, 1) := by
            rw [hg1k]; rfl
          rw [hΦx, hΦt]
          have hlin : fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (u, -(2 : ℝ) ^ k * s) =
              fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (u, 0) +
                (-(2 : ℝ) ^ k * s) • fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (0, 1) := by
            have hvec : (u, -(2 : ℝ) ^ k * s) = (u, (0 : ℝ)) + (-(2 : ℝ) ^ k * s) • (0, (1 : ℝ)) := by
              ext <;> simp
            rw [hvec, map_add, map_smul]
          rw [hlin, smul_add, smul_smul, smul_eq_mul, add_assoc]
          apply congrArg₂ (· + ·) rfl
          apply congrArg₂ (· + ·)
          · change (s * (c' k * seeleyCutoff ((2 : ℝ) ^ k * p.2))) • fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (0, 1) =
              (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2) * (-(2 : ℝ) ^ k * s)) • fderiv ℝ f (p.1, -(2 : ℝ) ^ k * p.2) (0, 1)
            congr 1; dsimp only [c']; ring
          · congr 1; ring
        rw [hL_eq]
        exact hsum_at.congr_of_eventuallyEq hev
    have hdiff_all := hasFDerivAt_of_continuous_of_tendsto_off_zero hcont_E hL_cont hdiff_off
    have hdiff_E : Differentiable ℝ (seeleyExtend c f) := fun p => (hdiff_all p).differentiableAt
    have hfderiv_E : fderiv ℝ (seeleyExtend c f) = L := funext fun p => (hdiff_all p).fderiv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨hdiff_E, fun h => by simp at h, ?_⟩
    rw [hfderiv_E]
    exact hL_cd

private theorem seeleyExtend_ulift {E : Type uE} {F : Type uF}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℕ → ℝ) (f : E × ℝ → F) (p : ULift.{uF} E × ℝ) :
    (LinearIsometryEquiv.ulift ℝ F : ULift.{uE} F ≃ₗᵢ[ℝ] F).symm
        (seeleyExtend c f ((LinearIsometryEquiv.ulift ℝ E : ULift.{uF} E ≃ₗᵢ[ℝ] E) p.1, p.2)) =
      seeleyExtend c
        (fun q : ULift.{uF} E × ℝ =>
          (LinearIsometryEquiv.ulift ℝ F : ULift.{uE} F ≃ₗᵢ[ℝ] F).symm
            (f ((LinearIsometryEquiv.ulift ℝ E : ULift.{uF} E ≃ₗᵢ[ℝ] E) q.1, q.2)))
        p := by
  let isoE : ULift.{uF} E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let isoF : ULift.{uE} F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  change isoF.symm (seeleyExtend c f (isoE p.1, p.2)) =
    seeleyExtend c (fun q => isoF.symm (f (isoE q.1, q.2))) p
  dsimp only [seeleyExtend]
  split_ifs with hp
  · rfl
  · have hp_pos : 0 < p.2 := lt_of_not_ge hp
    obtain ⟨K, hK⟩ := exists_two_pow_mul_gt hp_pos
    have hsum1 : (∑' k : ℕ, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (isoE p.1, -(2 : ℝ) ^ k * p.2)) =
        ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) • f (isoE p.1, -(2 : ℝ) ^ k * p.2) := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [seeleyCutoff_eq_zero (hK k hk p.2 (half_lt_self hp_pos)).le, mul_zero, zero_smul]
    have hsum2 : (∑' k : ℕ, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
        isoF.symm (f (isoE p.1, -(2 : ℝ) ^ k * p.2))) =
        ∑ k ∈ Finset.range K, (c k * seeleyCutoff ((2 : ℝ) ^ k * p.2)) •
          isoF.symm (f (isoE p.1, -(2 : ℝ) ^ k * p.2)) := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [seeleyCutoff_eq_zero (hK k hk p.2 (half_lt_self hp_pos)).le, mul_zero, zero_smul]
    rw [hsum1, hsum2, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul]

theorem contDiff_seeleyExtend {E : Type uE} {F : Type uF}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {c : ℕ → ℝ} {f : E × ℝ → F}
    (hc : ValidSeeleySeq c) (hf : CkHalfSpace m f) :
    ContDiff ℝ m (seeleyExtend c f) := by
  let isoE : ULift.{uF} E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let isoF : ULift.{uE} F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let isoProd : (ULift.{uF} E × ℝ) ≃L[ℝ] (E × ℝ) := isoE.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let f' : ULift.{uF} E × ℝ → ULift.{uE} F := fun q => isoF.symm (f (isoProd q))
  have hmap : MapsTo isoProd (Set.univ ×ˢ Set.Iio (0 : ℝ)) (Set.univ ×ˢ Set.Iio 0) :=
    fun q hq => ⟨mem_univ _, hq.2⟩
  have hmap_cl : MapsTo isoProd (Set.univ ×ˢ Set.Iic (0 : ℝ)) (Set.univ ×ˢ Set.Iic 0) :=
    fun q hq => ⟨mem_univ _, hq.2⟩
  have hf' : CkHalfSpace m f' := by
    refine ⟨isoF.symm.contDiff.comp_contDiffOn (hf.1.comp isoProd.contDiff.contDiffOn hmap),
      isoF.symm.continuous.comp_continuousOn (hf.2.1.comp isoProd.continuous.continuousOn hmap_cl),
      fun j hj1 hjm => ?_⟩
    obtain ⟨Dj, hDj_cont, hDj_eq⟩ := hf.2.2 j hj1 hjm
    let D'j : ULift.{uF} E × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => ULift.{uF} E × ℝ) (ULift.{uE} F) :=
      fun q => (isoF.symm : F →L[ℝ] ULift.{uE} F).compContinuousMultilinearMap
        ((Dj (isoProd q)).compContinuousLinearMap fun _ => (isoProd : ULift.{uF} E × ℝ →L[ℝ] E × ℝ))
    have hD'j_cont : ContinuousOn D'j (Set.univ ×ˢ Set.Iic 0) := by
      let compR : ContinuousMultilinearMap ℝ (fun _ : Fin j => E × ℝ) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => ULift.{uF} E × ℝ) F :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap fun _ => (isoProd : ULift.{uF} E × ℝ →L[ℝ] E × ℝ)
            map_add' := fun M₁ M₂ => by ext v; simp
            map_smul' := fun r M => by ext v; simp }
          (‖(isoProd : ULift.{uF} E × ℝ →L[ℝ] E × ℝ)‖ ^ j)
          (fun M => by
            rw [mul_comm]
            exact (M.norm_compContinuousLinearMap_le _).trans_eq (by simp))
      exact (continuous_compContinuousMultilinearMap (isoF.symm : F →L[ℝ] ULift.{uE} F)).comp_continuousOn
        (compR.continuous.comp_continuousOn (hDj_cont.comp isoProd.continuous.continuousOn hmap_cl))
    refine ⟨D'j, hD'j_cont, fun q hq => ?_⟩
    have hU' : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (ULift.{uF} E × ℝ)) := isOpen_univ.prod isOpen_Iio
    have hU : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
    have hpre_iso : isoProd ⁻¹' (Set.univ ×ˢ Set.Iio (0 : ℝ)) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext p; rfl
    have hf_iso_cd : ContDiffOn ℝ m (f ∘ isoProd) (Set.univ ×ˢ Set.Iio 0) :=
      hf.1.comp isoProd.contDiff.contDiffOn hmap
    have hf_iso_at : ContDiffAt ℝ m (f ∘ isoProd) q := hf_iso_cd.contDiffAt (hU'.mem_nhds hq)
    rw [show f' = (isoF.symm : F →L[ℝ] ULift.{uE} F) ∘ (f ∘ isoProd) from rfl]
    rw [(isoF.symm : F →L[ℝ] ULift.{uE} F).iteratedFDeriv_comp_left hf_iso_at (by exact_mod_cast hjm)]
    have hcomp_w := isoProd.iteratedFDerivWithin_comp_right f hU.uniqueDiffOn (hmap hq) j
    rw [hpre_iso, iteratedFDerivWithin_of_isOpen j hU' hq, iteratedFDerivWithin_of_isOpen j hU (hmap hq)] at hcomp_w
    rw [hcomp_w]
    dsimp only [D'j]
    rw [hDj_eq _ (hmap hq)]
  have hcd' := contDiff_seeleyExtend_sameUniv m hc hf'
  have hrel : seeleyExtend c f = fun p : E × ℝ => isoF (seeleyExtend c f' (isoProd.symm p)) := by
    ext p
    have h := seeleyExtend_ulift c f (isoProd.symm p)
    have h2 : isoProd (isoProd.symm p) = p := isoProd.apply_symm_apply p
    have h1 : (isoE (isoProd.symm p).1, (isoProd.symm p).2) = isoProd (isoProd.symm p) := rfl
    rw [h1, h2] at h
    exact (LinearIsometryEquiv.symm_apply_eq isoF).mp h
  rw [hrel]
  exact isoF.contDiff.comp (hcd'.comp isoProd.symm.contDiff)

/-- Main half-space Seeley extension theorem on `E × ℝ → F` (`found:W9-seeley`). -/
theorem seeley_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} (hf : SmoothHalfSpace f) :
    ∃ G : E × ℝ → F, ContDiff ℝ ∞ G ∧ Set.EqOn G f (Set.univ ×ˢ Set.Iic 0) :=
  ⟨seeleyExtend seeleyCoeff f,
    contDiff_infty.mpr fun m => contDiff_seeleyExtend seeleyCoeff_valid (hf m),
    seeleyExtend_eqOn seeleyCoeff f⟩

end SeeleyOperator

/-! ## 6. Basis-partial, Euclidean, and open-half-space adapters -/

section Adapters

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Assembling a `ContinuousMultilinearMap` continuously from its evaluations on basis tuples. -/
private noncomputable def assembleFromBasisTotal {ι V F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis ι ℝ V) (m : ℕ) :
    ((Fin m → ι) → F) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin m => V) F :=
  let reprCLM : ι → V →L[ℝ] ℝ := fun i =>
    (Finsupp.lapply i).comp b.repr.toLinearMap |>.toContinuousLinearMap
  let termL : (Fin m → ι) → F →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin m => V) F := fun α =>
    { toFun := fun y =>
        ((MultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compLinearMap
          (fun r => (reprCLM (α r)).toLinearMap)).smulRight y
      map_add' := fun y₁ y₂ => by ext v; simp [smul_add]
      map_smul' := fun r y => by ext v; simp [smul_smul, mul_comm] }
  { toFun := fun c => ∑ α : Fin m → ι, termL α (c α)
    map_add' := fun c₁ c₂ => by
      ext v; simp [Finset.sum_add_distrib]
    map_smul' := fun r c => by
      ext v; simp [Finset.smul_sum] }

private noncomputable def assembleFromBasis {ι V F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis ι ℝ V) (m : ℕ) :
    ((Fin m → ι) → F) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => V) F :=
  let reprCLM : ι → V →L[ℝ] ℝ := fun i =>
    (Finsupp.lapply i).comp b.repr.toLinearMap |>.toContinuousLinearMap
  let C : ℝ := ∑ α : Fin m → ι, ∏ r : Fin m, ‖reprCLM (α r)‖
  MultilinearMap.mkContinuousLinear (assembleFromBasisTotal b m) C fun c v => by
    have hsum : assembleFromBasisTotal b m c v =
        ∑ α : Fin m → ι, (∏ r : Fin m, reprCLM (α r) (v r)) • c α := by
      simp [assembleFromBasisTotal, reprCLM]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α : Fin m → ι, ‖(∏ r : Fin m, reprCLM (α r) (v r)) • c α‖
        = ∑ α : Fin m → ι, (∏ r : Fin m, |reprCLM (α r) (v r)|) * ‖c α‖ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      _ ≤ ∑ α : Fin m → ι, (∏ r : Fin m, ‖reprCLM (α r)‖ * ‖v r‖) * ‖c‖ := by
          refine Finset.sum_le_sum fun α _ => ?_
          refine mul_le_mul ?_ (norm_le_pi_norm c α) (norm_nonneg _) (by positivity)
          exact finset_prod_le_prod Finset.univ _ _
            (fun _ _ => abs_nonneg _) fun r _ => (reprCLM (α r)).le_opNorm (v r)
      _ = (∑ α : Fin m → ι, ∏ r : Fin m, ‖reprCLM (α r)‖) * ‖c‖ * ∏ r : Fin m, ‖v r‖ := by
          rw [Finset.sum_congr rfl fun α _ => by rw [Finset.prod_mul_distrib, mul_assoc]]
          simp only [← Finset.sum_mul, mul_assoc, mul_comm ‖c‖]

private theorem assembleFromBasis_apply_eq {ι V F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis ι ℝ V) (m : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) F) :
    assembleFromBasis b m (fun α => T (fun r => b (α r))) = T := by
  ext v
  -- Using `Module.Basis.ext_multilinear` on the underlying `MultilinearMap`:
  have hext : (assembleFromBasis b m (fun α => T (fun r => b (α r)))).toMultilinearMap =
      T.toMultilinearMap := by
    refine Module.Basis.ext_multilinear (fun _ : Fin m => b) fun α => ?_
    have hval : (assembleFromBasis b m (fun β => T (fun r => b (β r)))).toMultilinearMap
        (fun i => b (α i)) =
        ∑ β : Fin m → ι, (∏ r : Fin m, b.repr (b (α r)) (β r)) • T (fun r => b (β r)) := by
      change assembleFromBasisTotal b m (fun β => T (fun r => b (β r))) (fun i => b (α i)) = _
      simp [assembleFromBasisTotal]
    rw [hval, Finset.sum_eq_single α]
    · simp [Module.Basis.repr_self]
    · intro β _ hβα
      have hex : ∃ r, β r ≠ α r := by
        by_contra h; exact hβα (funext fun r => not_ne_iff.mp (fun hr => h ⟨r, hr⟩))
      obtain ⟨r, hr⟩ := hex
      have hprod0 : (∏ s : Fin m, b.repr (b (α s)) (β s)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp [Module.Basis.repr_self, hr.symm]
      rw [hprod0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ α) h
  exact congrArg (fun M : MultilinearMap ℝ (fun _ : Fin m => V) F => M v) hext

/-- If every basis partial derivative `(x ↦ iteratedFDeriv ℝ m f x (fun r => b (α r)))` extends
continuously from `S₀` to `S₁`, then `iteratedFDeriv ℝ m f` extends continuously from `S₀` to `S₁`. -/
theorem exists_continuousOn_iteratedFDeriv_of_basisPartials
    {ι V F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis ι ℝ V) {S₀ S₁ : Set V} {f : V → F} {m : ℕ}
    (hpart : ∀ α : Fin m → ι, ∃ g : V → F, ContinuousOn g S₁ ∧
      ∀ x ∈ S₀, g x = iteratedFDeriv ℝ m f x (fun r => b (α r))) :
    ∃ Dm : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) F,
      ContinuousOn Dm S₁ ∧ ∀ x ∈ S₀, Dm x = iteratedFDeriv ℝ m f x := by
  choose g hg_cont hg_eq using hpart
  let Dm : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) F :=
    fun x => assembleFromBasis b m (fun α => g α x)
  have hDm_cont : ContinuousOn Dm S₁ :=
    (assembleFromBasis b m).continuous.comp_continuousOn
      (continuousOn_pi.mpr fun α => hg_cont α)
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  dsimp only [Dm]
  have harg : (fun α => g α x) = (fun α => iteratedFDeriv ℝ m f x (fun r => b (α r))) :=
    funext fun α => hg_eq α x hx
  rw [harg, assembleFromBasis_apply_eq]

/-- Seeley extension for `E × ℝ → F` assuming continuous extension of all basis partial
derivatives of `iteratedFDeriv ℝ m f` to `E × (-∞, 0]`. -/
theorem seeley_prod_of_basisPartials {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Module.Basis ι ℝ (E × ℝ)) {f : E × ℝ → F}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.univ ×ˢ Set.Iio 0))
    (hf_cont : ContinuousOn f (Set.univ ×ˢ Set.Iic 0))
    (hf_part : ∀ (m : ℕ) (α : Fin m → ι), 1 ≤ m →
      ∃ g : E × ℝ → F, ContinuousOn g (Set.univ ×ˢ Set.Iic 0) ∧
        ∀ y ∈ Set.univ ×ˢ Set.Iio 0, g y = iteratedFDeriv ℝ m f y (fun r => b (α r))) :
    ∃ G : E × ℝ → F, ContDiff ℝ ∞ G ∧ Set.EqOn G f (Set.univ ×ˢ Set.Iic 0) := by
  refine seeley_prod fun k => ⟨hf_smooth.of_le (WithTop.coe_le_coe.mpr le_top), hf_cont, fun m hm1 _ => ?_⟩
  exact exists_continuousOn_iteratedFDeriv_of_basisPartials b (hf_part m · hm1)

/-- Open-half-space variant: when `f` is only assumed `C^∞` on `E × (-∞, 0)` with continuous
extensions `D₀` and `Dm` to `E × (-∞, 0]`, there exists `G ∈ C^∞(E × ℝ)` agreeing with `f`
on `E × (-∞, 0)` (and with `D₀` on `E × (-∞, 0]`). -/
theorem seeley_prod_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f D₀ : E × ℝ → F}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.univ ×ˢ Set.Iio 0))
    (hD₀_cont : ContinuousOn D₀ (Set.univ ×ˢ Set.Iic 0))
    (hD₀_eq : ∀ y ∈ Set.univ ×ˢ Set.Iio 0, D₀ y = f y)
    (hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : E × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E × ℝ) F,
        ContinuousOn Dm (Set.univ ×ˢ Set.Iic 0) ∧
        ∀ y ∈ Set.univ ×ˢ Set.Iio 0, Dm y = iteratedFDeriv ℝ m f y) :
    ∃ G : E × ℝ → F, ContDiff ℝ ∞ G ∧
      Set.EqOn G f (Set.univ ×ˢ Set.Iio 0) ∧
      Set.EqOn G D₀ (Set.univ ×ˢ Set.Iic 0) := by
  have hU : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Iio
  have hD₀_smooth : ContDiffOn ℝ ∞ D₀ (Set.univ ×ˢ Set.Iio 0) :=
    hf_smooth.congr (fun y hy => hD₀_eq y hy)
  have hD₀_hs : SmoothHalfSpace D₀ := by
    intro k
    refine ⟨hD₀_smooth.of_le (WithTop.coe_le_coe.mpr le_top), hD₀_cont, fun m hm1 _ => ?_⟩
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf_derivs m hm1
    refine ⟨Dm, hDm_cont, fun y hy => ?_⟩
    have hev : D₀ =ᶠ[𝓝 y] f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.univ ×ˢ Set.Iio 0, hU.mem_nhds hy, hD₀_eq⟩
    rw [hDm_eq y hy, (hev.iteratedFDeriv ℝ m).eq_of_nhds]
  obtain ⟨G, hG_cd, hG_eq⟩ := seeley_prod hD₀_hs
  refine ⟨G, hG_cd, fun y hy => ?_, hG_eq⟩
  rw [hG_eq ⟨mem_univ y.1, Set.mem_Iic.mpr (Set.mem_Iio.mp hy.2).le⟩, hD₀_eq y hy]

/-- Continuous linear equivalence splitting off the last coordinate of `EuclideanSpace ℝ (Fin N)`
for `1 ≤ N`. -/
noncomputable def euclideanSplitLast (N : ℕ) (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) × ℝ :=
  let toFunL : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N - 1)) × ℝ :=
    { toFun := fun x =>
        (WithLp.toLp 2 (fun i : Fin (N - 1) => x ⟨i.1, by omega⟩), x ⟨N - 1, by omega⟩)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  let invFunL : EuclideanSpace ℝ (Fin (N - 1)) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun p =>
        WithLp.toLp 2 (fun j : Fin N =>
          if h : j.1 < N - 1 then p.1 ⟨j.1, h⟩ else p.2)
      map_add' := fun p q => by
        ext j
        rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r p => by
        ext j
        rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        dsimp only [Pi.smul_apply]
        split_ifs <;> simp }
  { toLinearEquiv :=
      { toFun := toFunL
        invFun := invFunL
        map_add' := toFunL.map_add'
        map_smul' := toFunL.map_smul'
        left_inv := fun x => by
          ext j
          dsimp only [toFunL, invFunL, LinearMap.coe_mk, AddHom.coe_mk]
          rw [WithLp.ofLp_toLp]
          split_ifs with hj
          · rfl
          · have hj_lt := j.isLt
            have hj_val : j.1 = N - 1 := by omega
            have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext hj_val
            rw [hj_eq]
        right_inv := fun p => by
          ext i
          · dsimp only [toFunL, invFunL, LinearMap.coe_mk, AddHom.coe_mk]
            have hi : i.1 < N - 1 := i.isLt
            rw [WithLp.ofLp_toLp]
            simp [hi]
          · dsimp only [toFunL, invFunL, LinearMap.coe_mk, AddHom.coe_mk]
            simp }
    continuous_toFun := by
      have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin N) =>
          WithLp.toLp 2 (fun i : Fin (N - 1) => x ⟨i.1, by omega⟩)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (N - 1) => ℝ)).comp
          (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ => ℝ) _)
      have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) => x ⟨N - 1, by omega⟩) :=
        PiLp.continuous_apply 2 (fun _ => ℝ) _
      exact h1.prodMk h2
    continuous_invFun := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp
        (continuous_pi fun j => ?_)
      by_cases hj : j.1 < N - 1
      · simp only [hj, ↓reduceDIte]
        exact (PiLp.continuous_apply 2 (fun _ => ℝ) _).comp continuous_fst
      · simp only [hj, ↓reduceDIte]
        exact continuous_snd }

theorem euclideanSplitLast_snd {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (euclideanSplitLast N hN x).2 = x ⟨N - 1, by omega⟩ := rfl

/-- Seeley extension theorem on `EuclideanSpace ℝ (Fin N)` (`1 ≤ N`) with half-space
`{x | x ⟨N - 1, _⟩ < 0}` / `{x | x ⟨N - 1, _⟩ ≤ 0}`. -/
theorem seeley_euclidean {N : ℕ} (hN : 1 ≤ N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin N) → F}
    (hf_smooth : ContDiffOn ℝ ∞ f {x | x ⟨N - 1, by omega⟩ < 0})
    (hf_cont : ContinuousOn f {x | x ⟨N - 1, by omega⟩ ≤ 0})
    (hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : EuclideanSpace ℝ (Fin N) →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin N)) F,
        ContinuousOn Dm {x | x ⟨N - 1, by omega⟩ ≤ 0} ∧
        ∀ x : EuclideanSpace ℝ (Fin N), x ⟨N - 1, by omega⟩ < 0 → Dm x = iteratedFDeriv ℝ m f x) :
    ∃ G : EuclideanSpace ℝ (Fin N) → F,
      ContDiff ℝ ∞ G ∧ Set.EqOn G f {x | x ⟨N - 1, by omega⟩ ≤ 0} := by
  let e := euclideanSplitLast N hN
  let f₀ : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → F := f ∘ e.symm
  let H_open : Set (EuclideanSpace ℝ (Fin N)) := {x | x ⟨N - 1, by omega⟩ < 0}
  let idx : Fin N := ⟨N - 1, by omega⟩
  have hH_open : IsOpen H_open :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) idx) continuous_const
  have hU_open : IsOpen (Set.univ ×ˢ Set.Iio (0 : ℝ) : Set (EuclideanSpace ℝ (Fin (N - 1)) × ℝ)) :=
    isOpen_univ.prod isOpen_Iio
  have hmap_open : MapsTo e.symm (Set.univ ×ˢ Set.Iio (0 : ℝ)) H_open := by
    intro p hp
    have h2 : (e (e.symm p)).2 = p.2 := congrArg Prod.snd (e.apply_symm_apply p)
    rw [euclideanSplitLast_snd] at h2
    change e.symm p ⟨N - 1, by omega⟩ < 0
    rw [h2]; exact hp.2
  have hpre_e : e.symm ⁻¹' H_open = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext p
    have h2 : (e (e.symm p)).2 = p.2 := congrArg Prod.snd (e.apply_symm_apply p)
    rw [euclideanSplitLast_snd] at h2
    change e.symm p ⟨N - 1, by omega⟩ < 0 ↔ p.1 ∈ univ ∧ p.2 < 0
    rw [h2]
    simp
  have hmap_closed : MapsTo e.symm (Set.univ ×ˢ Set.Iic (0 : ℝ)) {x | x ⟨N - 1, by omega⟩ ≤ 0} := by
    intro p hp
    have h2 : (e (e.symm p)).2 = p.2 := congrArg Prod.snd (e.apply_symm_apply p)
    rw [euclideanSplitLast_snd] at h2
    change e.symm p ⟨N - 1, by omega⟩ ≤ 0
    rw [h2]; exact hp.2
  have hf₀_hs : SmoothHalfSpace f₀ := by
    intro k
    refine ⟨(hf_smooth.comp e.symm.contDiff.contDiffOn hmap_open).of_le (WithTop.coe_le_coe.mpr le_top),
      hf_cont.comp e.symm.continuous.continuousOn hmap_closed, fun m hm1 _ => ?_⟩
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf_derivs m hm1
    let compR : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin N)) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin (N - 1)) × ℝ) F :=
      LinearMap.mkContinuous
        { toFun := fun M => M.compContinuousLinearMap fun _ => (e.symm : _ →L[ℝ] _)
          map_add' := fun M₁ M₂ => by ext v; simp
          map_smul' := fun r M => by ext v; simp }
        (‖(e.symm : EuclideanSpace ℝ (Fin (N - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ^ m)
        (fun M => by
          rw [mul_comm]
          exact (M.norm_compContinuousLinearMap_le _).trans_eq (by simp))
    let D'm := fun p => compR (Dm (e.symm p))
    refine ⟨D'm, compR.continuous.comp_continuousOn (hDm_cont.comp e.symm.continuous.continuousOn hmap_closed),
      fun p hp => ?_⟩
    dsimp only [D'm, compR, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, f₀]
    have hx := hmap_open hp
    have hcomp_w := e.symm.iteratedFDerivWithin_comp_right f hH_open.uniqueDiffOn hx m
    rw [hpre_e, iteratedFDerivWithin_of_isOpen m hU_open hp, iteratedFDerivWithin_of_isOpen m hH_open hx] at hcomp_w
    rw [hDm_eq (e.symm p) hx, hcomp_w]
  obtain ⟨G₀, hG₀_cd, hG₀_eq⟩ := seeley_prod hf₀_hs
  refine ⟨G₀ ∘ e, hG₀_cd.comp e.contDiff, fun x hx => ?_⟩
  have hmem : e x ∈ Set.univ ×ˢ Set.Iic (0 : ℝ) := ⟨mem_univ _, Set.mem_Iic.mpr hx⟩
  simp only [Function.comp_apply, hG₀_eq hmem, f₀, e.symm_apply_apply]

end Adapters

end Catlin.Standard.FourierSobolev

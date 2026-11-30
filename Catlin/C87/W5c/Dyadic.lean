import Mathlib
import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.TangentialSobolev

/-!
# Catlin.C87.W5c.Dyadic

Dyadic cutoff functions, radial Littlewood–Paley profiles, symbols, and Fourier / tangential
multiplier operators on `ℝ` and `ℝ^d` (Definition 17.6, `pde:def:dyadic`, Catlin 1987, p. 137):
* `IsDyadicCutoff ψ₀` and bundled `DyadicCutoff`: smooth (`C^∞(ℝ)`), nonincreasing (`Antitone`)
  cutoff `ψ₀ : ℝ → ℝ` with `0 ≤ ψ₀ ≤ 1`, `ψ₀ = 1` on `(-∞, 1]`, and `ψ₀ = 0` on `{t | 2 ≤ t}`.
* `canonicalDyadicPsi0` (`ψ₀(t) = 1 - Real.smoothTransition (t - 1)`) and the canonical package
  `dyadic : DyadicCutoff` (carrying the node label for Definition 17.6).
* Derivative bound `dyadicSupDeriv ψ₀` (`Ψ := sup |ψ₀'| ≥ 1`) and `dyadicLipConst ψ₀` (`C_p := 73 Ψ`).
* Difference functions `dyadicA ψ₀ k` (`a_0 = ψ₀`, `a_k(t) = ψ₀(2^{-k} t) - ψ₀(2^{1-k} t)`),
  square-sum `dyadicSumSq ψ₀` (`S(t) = ∑_{k ≥ 0} a_k(t)² ∈ {s | 1/2 ≤ s ∧ s ≤ 1}`), and normalized
  profiles `dyadicProfile ψ₀ k` (`p_k(t) = a_k(t) / √(S(t))`, `∑_{k ≥ 0} p_k(t)² = 1`).
* Radial symbols `dyadicSymbolReal ψ₀ d k` and `dyadicSymbol ψ₀ d k` (`p_k(ξ) = p_k(|ξ|) ∈ C_c^∞(ℝ^d)`).
* Multiplier operators `P_k = p_k(D)` on `L²(ℝ^d)` (`DyadicCutoff.P : L2Rd d →L[ℂ] L2Rd d` and
  `dyadicMultiplierL2`), pointwise on `ℝ^d → ℂ` (`dyadicMultiplierFn`), and slice-wise on
  `ℝ^d × ℝ → ℂ` (`dyadicTangentialMultiplier` / `DyadicCutoff.P_tan`), together with commutator
  helpers `dyadicCommutatorL2` and `dyadicCommutatorTan`.
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal ContDiff ComplexConjugate

namespace Catlin.C87

/-! ## 1. Admissible dyadic cutoffs and canonical `dyadic` package -/

/-- Admissibility predicate for a dyadic cutoff `ψ₀ : ℝ → ℝ` (`pde:def:dyadic`, Catlin 1987, p. 137):
`ψ₀ ∈ C^∞(ℝ)` is nonincreasing (`Antitone ψ₀`), satisfies `0 ≤ ψ₀ ≤ 1`, equals `1` for `t ≤ 1`,
and equals `0` for `2 ≤ t`. -/
structure IsDyadicCutoff (ψ₀ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ₀
  antitone : Antitone ψ₀
  nonneg : ∀ t : ℝ, 0 ≤ ψ₀ t
  le_one : ∀ t : ℝ, ψ₀ t ≤ 1
  eq_one_of_le_one : ∀ t : ℝ, t ≤ 1 → ψ₀ t = 1
  eq_zero_of_two_le : ∀ t : ℝ, 2 ≤ t → ψ₀ t = 0

/-- Bundled dyadic cutoff data (`pde:def:dyadic`, Catlin 1987, p. 137), packaging `ψ₀ : ℝ → ℝ`
together with `IsDyadicCutoff ψ₀`. -/
structure DyadicCutoff where
  ψ₀ : ℝ → ℝ
  isDyadicCutoff : IsDyadicCutoff ψ₀

/-- Package an admissible cutoff `IsDyadicCutoff ψ₀` into a `DyadicCutoff`. -/
def IsDyadicCutoff.toCutoff {ψ₀ : ℝ → ℝ} (h : IsDyadicCutoff ψ₀) : DyadicCutoff :=
  ⟨ψ₀, h⟩

namespace DyadicCutoff

theorem smooth (D : DyadicCutoff) : ContDiff ℝ ∞ D.ψ₀ := D.isDyadicCutoff.smooth
theorem antitone (D : DyadicCutoff) : Antitone D.ψ₀ := D.isDyadicCutoff.antitone
theorem nonneg (D : DyadicCutoff) (t : ℝ) : 0 ≤ D.ψ₀ t := D.isDyadicCutoff.nonneg t
theorem le_one (D : DyadicCutoff) (t : ℝ) : D.ψ₀ t ≤ 1 := D.isDyadicCutoff.le_one t

theorem eq_one_of_le_one (D : DyadicCutoff) {t : ℝ} (ht : t ≤ 1) : D.ψ₀ t = 1 :=
  D.isDyadicCutoff.eq_one_of_le_one t ht

theorem eq_zero_of_two_le (D : DyadicCutoff) {t : ℝ} (ht : 2 ≤ t) : D.ψ₀ t = 0 :=
  D.isDyadicCutoff.eq_zero_of_two_le t ht

end DyadicCutoff

/-- Canonical smooth nonincreasing cutoff `ψ₀(t) = 1 - Real.smoothTransition (t - 1)`
(`found:smooth-urysohn` (b), `pde:def:dyadic`). -/
noncomputable def canonicalDyadicPsi0 (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t - 1)

theorem isDyadicCutoff_canonicalDyadicPsi0 : IsDyadicCutoff canonicalDyadicPsi0 where
  smooth :=
    contDiff_const.sub
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))
  antitone := fun x y hxy => by
    unfold canonicalDyadicPsi0
    linarith [Real.smoothTransition.monotone (by linarith : x - 1 ≤ y - 1)]
  nonneg := fun t => by
    unfold canonicalDyadicPsi0
    linarith [Real.smoothTransition.le_one (t - 1)]
  le_one := fun t => by
    unfold canonicalDyadicPsi0
    linarith [Real.smoothTransition.nonneg (t - 1)]
  eq_one_of_le_one := fun t ht => by
    unfold canonicalDyadicPsi0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  eq_zero_of_two_le := fun t ht => by
    unfold canonicalDyadicPsi0
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Midpoint value `canonicalDyadicPsi0 (3 / 2) = 1 / 2` by symmetry of `Real.smoothTransition`. -/
theorem canonicalDyadicPsi0_three_halves : canonicalDyadicPsi0 (3 / 2 : ℝ) = 1 / 2 := by
  unfold canonicalDyadicPsi0 Real.smoothTransition
  have hsub1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have hsub2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hsub1, hsub2]
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  have hne : expNegInvGlue (1 / 2 : ℝ) ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- [pde:def:dyadic] Canonical dyadic cutoff and operator package (`ψ₀`, `Ψ`, `a_k`, `S`, `p_k`,
`P_k = p_k(D)`) on `ℝ` and `ℝ^d` (Catlin 1987, p. 137). -/
noncomputable def dyadic : DyadicCutoff where
  ψ₀ := canonicalDyadicPsi0
  isDyadicCutoff := isDyadicCutoff_canonicalDyadicPsi0

/-! ## 2. Derivative supremum `Ψ := sup |ψ₀'|` and Lipschitz constant `C_p := 73 Ψ` -/

/-- Derivative supremum `Ψ := sup_{t ∈ ℝ} |ψ₀'(t)|` (`pde:def:dyadic`). -/
noncomputable def dyadicSupDeriv (ψ₀ : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ => |deriv ψ₀ t|)

/-- Profile Lipschitz constant `C_p := 73 Ψ` (`pde:lem:dyadic` (4)). -/
noncomputable def dyadicLipConst (ψ₀ : ℝ → ℝ) : ℝ :=
  73 * dyadicSupDeriv ψ₀

namespace IsDyadicCutoff

variable {ψ₀ : ℝ → ℝ}

theorem differentiable (h : IsDyadicCutoff ψ₀) : Differentiable ℝ ψ₀ :=
  h.smooth.differentiable (by simp)

theorem continuous_deriv (h : IsDyadicCutoff ψ₀) : Continuous (deriv ψ₀) :=
  h.smooth.continuous_deriv (by simp)

theorem deriv_eq_zero_of_lt_one (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : t < 1) :
    deriv ψ₀ t = 0 := by
  have heq : ψ₀ =ᶠ[nhds t] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact h.eq_one_of_le_one s (le_of_lt hs)
  exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq).deriv

theorem deriv_eq_zero_of_two_lt (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : 2 < t) :
    deriv ψ₀ t = 0 := by
  have heq : ψ₀ =ᶠ[nhds t] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact h.eq_zero_of_two_le s (le_of_lt hs)
  exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv

theorem bddAbove_abs_deriv (h : IsDyadicCutoff ψ₀) :
    BddAbove (Set.range fun t : ℝ => |deriv ψ₀ t|) := by
  have hcomp : IsCompact ((fun t : ℝ => |deriv ψ₀ t|) '' Set.Icc 1 2) :=
    isCompact_Icc.image (continuous_abs.comp h.continuous_deriv)
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [h.deriv_eq_zero_of_lt_one ht1, abs_zero]
    exact le_max_right M 0
  · rcases lt_or_ge 2 t with ht2 | ht2
    · rw [h.deriv_eq_zero_of_two_lt ht2, abs_zero]
      exact le_max_right M 0
    · exact (hM ⟨t, ⟨ht1, ht2⟩, rfl⟩).trans (le_max_left M 0)

theorem abs_deriv_le (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    |deriv ψ₀ t| ≤ dyadicSupDeriv ψ₀ :=
  le_csSup h.bddAbove_abs_deriv ⟨t, rfl⟩

theorem supDeriv_le_iff (h : IsDyadicCutoff ψ₀) {M : ℝ} :
    dyadicSupDeriv ψ₀ ≤ M ↔ ∀ t : ℝ, |deriv ψ₀ t| ≤ M :=
  ⟨fun hM t => (h.abs_deriv_le t).trans hM,
    fun hM => csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hM t)⟩

theorem one_le_supDeriv (h : IsDyadicCutoff ψ₀) : 1 ≤ dyadicSupDeriv ψ₀ := by
  obtain ⟨c, _, hc⟩ :=
    exists_deriv_eq_slope ψ₀ (by norm_num : (1 : ℝ) < 2)
      h.smooth.continuous.continuousOn h.differentiable.differentiableOn
  rw [h.eq_zero_of_two_le 2 le_rfl, h.eq_one_of_le_one 1 le_rfl] at hc
  have hc' : deriv ψ₀ c = -1 := by linarith
  have habs : |deriv ψ₀ c| = 1 := by rw [hc']; norm_num
  linarith [h.abs_deriv_le c]

theorem supDeriv_pos (h : IsDyadicCutoff ψ₀) : 0 < dyadicSupDeriv ψ₀ :=
  lt_of_lt_of_le zero_lt_one h.one_le_supDeriv

theorem lipConst_pos (h : IsDyadicCutoff ψ₀) : 0 < dyadicLipConst ψ₀ := by
  unfold dyadicLipConst
  positivity [h.supDeriv_pos]

end IsDyadicCutoff

namespace DyadicCutoff

/-- Derivative supremum `Ψ := sup |ψ₀'|` (`pde:def:dyadic`). -/
noncomputable def Ψ (D : DyadicCutoff) : ℝ := dyadicSupDeriv D.ψ₀

/-- Profile Lipschitz constant `C_p := 73 Ψ` (`pde:lem:dyadic` (4)). -/
noncomputable def C_p (D : DyadicCutoff) : ℝ := dyadicLipConst D.ψ₀

theorem abs_deriv_le (D : DyadicCutoff) (t : ℝ) : |deriv D.ψ₀ t| ≤ D.Ψ :=
  D.isDyadicCutoff.abs_deriv_le t

theorem Ψ_le_iff (D : DyadicCutoff) {M : ℝ} :
    D.Ψ ≤ M ↔ ∀ t : ℝ, |deriv D.ψ₀ t| ≤ M :=
  D.isDyadicCutoff.supDeriv_le_iff

theorem one_le_Ψ (D : DyadicCutoff) : 1 ≤ D.Ψ := D.isDyadicCutoff.one_le_supDeriv
theorem Ψ_pos (D : DyadicCutoff) : 0 < D.Ψ := D.isDyadicCutoff.supDeriv_pos
theorem C_p_pos (D : DyadicCutoff) : 0 < D.C_p := D.isDyadicCutoff.lipConst_pos

end DyadicCutoff

/-! ## 3. Dyadic difference functions `a_k(t)` and square-sum `S(t)` -/

/-- Dyadic difference functions (`pde:def:dyadic`):
`a_0(t) = ψ₀(t)` and `a_{m+1}(t) = ψ₀(2^{-(m+1)} t) - ψ₀(2^{-m} t)`. -/
noncomputable def dyadicA (ψ₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => ψ₀ t
  | m + 1, t => ψ₀ (((2 : ℝ) ^ (m + 1))⁻¹ * t) - ψ₀ (((2 : ℝ) ^ m)⁻¹ * t)

@[simp] theorem dyadicA_zero (ψ₀ : ℝ → ℝ) (t : ℝ) : dyadicA ψ₀ 0 t = ψ₀ t := rfl

@[simp] theorem dyadicA_succ (ψ₀ : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    dyadicA ψ₀ (m + 1) t = ψ₀ (((2 : ℝ) ^ (m + 1))⁻¹ * t) - ψ₀ (((2 : ℝ) ^ m)⁻¹ * t) := rfl

/-- Equivalent `zpow` formula `a_k(t) = ψ₀(2^{-k} t) - ψ₀(2^{1-k} t)` for `1 ≤ k` (`pde:def:dyadic`). -/
theorem dyadicA_of_one_le_zpow (ψ₀ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    dyadicA ψ₀ k t =
      ψ₀ ((2 : ℝ) ^ (-(k : ℤ)) * t) - ψ₀ ((2 : ℝ) ^ (1 - (k : ℤ)) * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [dyadicA_succ]
  have h1 : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have h2 : (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
    have he : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
    rw [he, zpow_neg, zpow_natCast]
  rw [h1, h2]

/-- Equivalent `rpow` formula `a_k(t) = ψ₀(2^{-k} t) - ψ₀(2^{1-k} t)` for `1 ≤ k` (`pde:def:dyadic`). -/
theorem dyadicA_of_one_le_rpow (ψ₀ : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    dyadicA ψ₀ k t =
      ψ₀ ((2 : ℝ) ^ (-(k : ℝ)) * t) - ψ₀ ((2 : ℝ) ^ (1 - (k : ℝ)) * t) := by
  rw [dyadicA_of_one_le_zpow ψ₀ hk t]
  have h1 : (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [show (-(k : ℝ)) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
  have h2 : (2 : ℝ) ^ (1 - (k : ℝ)) = (2 : ℝ) ^ (1 - (k : ℤ)) := by
    rw [show (1 - (k : ℝ)) = (((1 - (k : ℤ)) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
  rw [h1, h2]

/-- Telescoping partial sum `∑_{k=0}^K a_k(t) = ψ₀(2^{-K} t)` (`pde:lem:dyadic` (1)). -/
theorem sum_dyadicA_range_succ (ψ₀ : ℝ → ℝ) (K : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (K + 1), dyadicA ψ₀ k t) = ψ₀ (((2 : ℝ) ^ K)⁻¹ * t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, dyadicA_succ]
    ring

/-- Square-sum `S(t) := ∑_{k ≥ 0} a_k(t)²` (`pde:def:dyadic`). -/
noncomputable def dyadicSumSq (ψ₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (dyadicA ψ₀ k t) ^ 2

theorem dyadicSumSq_nonneg (ψ₀ : ℝ → ℝ) (t : ℝ) : 0 ≤ dyadicSumSq ψ₀ t :=
  tsum_nonneg fun k => sq_nonneg (dyadicA ψ₀ k t)

namespace IsDyadicCutoff

variable {ψ₀ : ℝ → ℝ}

theorem contDiff_dyadicA (h : IsDyadicCutoff ψ₀) (k : ℕ) : ContDiff ℝ ∞ (dyadicA ψ₀ k) := by
  cases k with
  | zero => exact h.smooth
  | succ m =>
    exact (h.smooth.comp (contDiff_const.mul contDiff_id)).sub
      (h.smooth.comp (contDiff_const.mul contDiff_id))

theorem dyadicA_nonneg (h : IsDyadicCutoff ψ₀) (k : ℕ) (t : ℝ) : 0 ≤ dyadicA ψ₀ k t := by
  cases k with
  | zero => exact h.nonneg t
  | succ m =>
    simp only [dyadicA_succ]
    rcases le_or_gt 0 t with ht | ht
    · have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ m)
      have hinv : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
        inv_anti₀ (by positivity) hpow
      have hmul : ((2 : ℝ) ^ (m + 1))⁻¹ * t ≤ ((2 : ℝ) ^ m)⁻¹ * t :=
        mul_le_mul_of_nonneg_right hinv ht
      linarith [h.antitone hmul]
    · have h1 : ((2 : ℝ) ^ (m + 1))⁻¹ * t ≤ 1 := by
        have : ((2 : ℝ) ^ (m + 1))⁻¹ * t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le
        linarith
      have h2 : ((2 : ℝ) ^ m)⁻¹ * t ≤ 1 := by
        have : ((2 : ℝ) ^ m)⁻¹ * t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le
        linarith
      rw [h.eq_one_of_le_one _ h1, h.eq_one_of_le_one _ h2, sub_self]

theorem dyadicA_le_one (h : IsDyadicCutoff ψ₀) (k : ℕ) (t : ℝ) : dyadicA ψ₀ k t ≤ 1 := by
  cases k with
  | zero => exact h.le_one t
  | succ m =>
    simp only [dyadicA_succ]
    linarith [h.le_one (((2 : ℝ) ^ (m + 1))⁻¹ * t), h.nonneg (((2 : ℝ) ^ m)⁻¹ * t)]

theorem dyadicA_zero_eq_one_of_le_one (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : t ≤ 1) :
    dyadicA ψ₀ 0 t = 1 :=
  h.eq_one_of_le_one t ht

theorem dyadicA_zero_eq_zero_of_two_le (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : 2 ≤ t) :
    dyadicA ψ₀ 0 t = 0 :=
  h.eq_zero_of_two_le t ht

theorem dyadicA_succ_eq_zero_of_le (h : IsDyadicCutoff ψ₀) (m : ℕ) {t : ℝ}
    (ht : t ≤ (2 : ℝ) ^ m) : dyadicA ψ₀ (m + 1) t = 0 := by
  simp only [dyadicA_succ]
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2 : ((2 : ℝ) ^ m)⁻¹ * t ≤ 1 := by
    calc ((2 : ℝ) ^ m)⁻¹ * t ≤ ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have h1 : ((2 : ℝ) ^ (m + 1))⁻¹ * t ≤ 1 := by
    calc ((2 : ℝ) ^ (m + 1))⁻¹ * t ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 1 / 2 := by rw [pow_succ]; field_simp [hm_pos.ne']
      _ ≤ 1 := by norm_num
  rw [h.eq_one_of_le_one _ h1, h.eq_one_of_le_one _ h2, sub_self]

theorem dyadicA_succ_eq_zero_of_ge (h : IsDyadicCutoff ψ₀) (m : ℕ) {t : ℝ}
    (ht : (2 : ℝ) ^ (m + 2) ≤ t) : dyadicA ψ₀ (m + 1) t = 0 := by
  simp only [dyadicA_succ]
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : 2 ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * t := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ (m + 2) := by
          rw [pow_succ _ (m + 1)]; field_simp [hm_pos.ne']
      _ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * t := mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : 2 ≤ ((2 : ℝ) ^ m)⁻¹ * t := by
    calc (2 : ℝ) ≤ 4 := by norm_num
      _ = ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ (m + 2) := by
          rw [pow_add]; field_simp [hm_pos.ne']; ring
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * t := mul_le_mul_of_nonneg_left ht (by positivity)
  rw [h.eq_zero_of_two_le _ h1, h.eq_zero_of_two_le _ h2, sub_self]

theorem mem_Ioo_of_dyadicA_succ_ne_zero (h : IsDyadicCutoff ψ₀) {m : ℕ} {t : ℝ}
    (hne : dyadicA ψ₀ (m + 1) t ≠ 0) :
    (2 : ℝ) ^ m < t ∧ t < (2 : ℝ) ^ (m + 2) := by
  refine ⟨lt_of_not_ge fun hle => hne (h.dyadicA_succ_eq_zero_of_le m hle),
    lt_of_not_ge fun hge => hne (h.dyadicA_succ_eq_zero_of_ge m hge)⟩

private theorem exists_le_two_pow (t : ℝ) : ∃ K : ℕ, t < (2 : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_gt t
  refine ⟨K, hK.trans_le ?_⟩
  have hnat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
  exact_mod_cast hnat

theorem dyadicA_eq_zero_of_notMem_range (h : IsDyadicCutoff ψ₀) {K : ℕ} {t : ℝ}
    (ht : t ≤ (2 : ℝ) ^ K) {k : ℕ} (hk : k ∉ Finset.range (K + 1)) :
    dyadicA ψ₀ k t = 0 := by
  have hk_ge : K + 1 ≤ k := Finset.mem_range.not.mp hk |> Nat.le_of_not_lt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hKm : K ≤ m := by omega
  have ht' : t ≤ (2 : ℝ) ^ m :=
    ht.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKm)
  exact h.dyadicA_succ_eq_zero_of_le m ht'

theorem summable_dyadicA (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    Summable (fun k : ℕ => dyadicA ψ₀ k t) := by
  obtain ⟨K, hK⟩ := exists_le_two_pow t
  exact summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun k hk =>
    h.dyadicA_eq_zero_of_notMem_range hK.le hk

theorem tsum_dyadicA (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    (∑' k : ℕ, dyadicA ψ₀ k t) = 1 := by
  obtain ⟨K, hK⟩ := exists_le_two_pow t
  rw [tsum_eq_sum fun k hk => h.dyadicA_eq_zero_of_notMem_range hK.le hk,
    sum_dyadicA_range_succ]
  have hK_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hle : ((2 : ℝ) ^ K)⁻¹ * t ≤ 1 := by
    calc ((2 : ℝ) ^ K)⁻¹ * t ≤ ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left hK.le (by positivity)
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'
  exact h.eq_one_of_le_one _ hle

theorem summable_dyadicA_sq (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    Summable (fun k : ℕ => (dyadicA ψ₀ k t) ^ 2) := by
  obtain ⟨K, hK⟩ := exists_le_two_pow t
  refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun k hk => ?_
  rw [h.dyadicA_eq_zero_of_notMem_range hK.le hk, sq, zero_mul]

theorem dyadicSumSq_eq_sum_range_of_le (h : IsDyadicCutoff ψ₀) {K : ℕ} {t : ℝ}
    (ht : t ≤ (2 : ℝ) ^ K) :
    dyadicSumSq ψ₀ t = ∑ k ∈ Finset.range (K + 1), (dyadicA ψ₀ k t) ^ 2 := by
  unfold dyadicSumSq
  refine tsum_eq_sum fun k hk => ?_
  rw [h.dyadicA_eq_zero_of_notMem_range ht hk, sq, zero_mul]

theorem dyadicSumSq_eq_one_of_le_one (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : t ≤ 1) :
    dyadicSumSq ψ₀ t = 1 := by
  have ht0 : t ≤ (2 : ℝ) ^ 0 := by simpa using ht
  rw [h.dyadicSumSq_eq_sum_range_of_le ht0, Finset.sum_range_one,
    h.dyadicA_zero_eq_one_of_le_one ht, one_pow]

theorem half_le_dyadicSumSq_and_le_one (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    (1 / 2 : ℝ) ≤ dyadicSumSq ψ₀ t ∧ dyadicSumSq ψ₀ t ≤ 1 := by
  classical
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [h.dyadicSumSq_eq_one_of_le_one ht1]
    exact ⟨by norm_num, le_rfl⟩
  · have hex : ∃ K : ℕ, t ≤ (2 : ℝ) ^ K := by
      obtain ⟨K, hK⟩ := exists_le_two_pow t
      exact ⟨K, hK.le⟩
    let K := Nat.find hex
    have hK_le : t ≤ (2 : ℝ) ^ K := Nat.find_spec hex
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hK_le
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hK_ne)
    have hm_lt : (2 : ℝ) ^ m < t := by
      have hmin := Nat.find_min hex (by omega : m < K)
      exact lt_of_not_ge hmin
    have hm1_le : t ≤ (2 : ℝ) ^ (m + 1) := by simpa [hm_eq] using hK_le
    have hzero_out : ∀ k ∉ ({m, m + 1} : Finset ℕ), dyadicA ψ₀ k t = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases lt_or_gt_of_ne hk.1 with hkm | hkm
      · cases k with
        | zero =>
          have hm1 : 1 ≤ m := by omega
          have h2 : (2 : ℝ) ≤ t := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
              _ ≤ t := hm_lt.le
          exact h.dyadicA_zero_eq_zero_of_two_le h2
        | succ j =>
          have hj : j + 2 ≤ m := by omega
          have hge : (2 : ℝ) ^ (j + 2) ≤ t :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hm_lt.le
          exact h.dyadicA_succ_eq_zero_of_ge j hge
      · have hkm1 : m + 2 ≤ k := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
        have hmj : m + 1 ≤ j := by omega
        have hle : t ≤ (2 : ℝ) ^ j :=
          hm1_le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmj)
        exact h.dyadicA_succ_eq_zero_of_le j hle
    have hne_pair : m ≠ m + 1 := by omega
    have hsum1 : dyadicA ψ₀ m t + dyadicA ψ₀ (m + 1) t = 1 := by
      have hts := h.tsum_dyadicA t
      rw [tsum_eq_sum hzero_out, Finset.sum_pair hne_pair] at hts
      exact hts
    have hsum2 : dyadicSumSq ψ₀ t = (dyadicA ψ₀ m t) ^ 2 + (dyadicA ψ₀ (m + 1) t) ^ 2 := by
      unfold dyadicSumSq
      rw [tsum_eq_sum fun k hk => by rw [hzero_out k hk, sq, zero_mul], Finset.sum_pair hne_pair]
    have ha0 : 0 ≤ dyadicA ψ₀ m t := h.dyadicA_nonneg m t
    have ha1 : 0 ≤ dyadicA ψ₀ (m + 1) t := h.dyadicA_nonneg (m + 1) t
    rw [hsum2]
    constructor
    · nlinarith [sq_nonneg (dyadicA ψ₀ m t - dyadicA ψ₀ (m + 1) t)]
    · nlinarith [mul_nonneg ha0 ha1]

theorem half_le_dyadicSumSq (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    (1 / 2 : ℝ) ≤ dyadicSumSq ψ₀ t :=
  (h.half_le_dyadicSumSq_and_le_one t).1

theorem dyadicSumSq_le_one (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    dyadicSumSq ψ₀ t ≤ 1 :=
  (h.half_le_dyadicSumSq_and_le_one t).2

theorem dyadicSumSq_pos (h : IsDyadicCutoff ψ₀) (t : ℝ) : 0 < dyadicSumSq ψ₀ t :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (h.half_le_dyadicSumSq t)

theorem contDiff_dyadicSumSq (h : IsDyadicCutoff ψ₀) : ContDiff ℝ ∞ (dyadicSumSq ψ₀) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  obtain ⟨K, hK⟩ := exists_le_two_pow t₀
  have hfin : ContDiff ℝ ∞ (fun t : ℝ => ∑ k ∈ Finset.range (K + 1), (dyadicA ψ₀ k t) ^ 2) :=
    ContDiff.sum fun k _ => (h.contDiff_dyadicA k).pow 2
  refine hfin.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hK] with t ht
  exact h.dyadicSumSq_eq_sum_range_of_le (le_of_lt ht)

end IsDyadicCutoff

/-! ## 4. Normalized profiles `p_k(t) = a_k(t) / √(S(t))` -/

/-- Normalized dyadic profile `p_k(t) := a_k(t) / √(S(t))` (`pde:def:dyadic`).
Defined totally on all of `ℝ`: for `h : IsDyadicCutoff ψ₀`, `S(t) = 1` on `(-∞, 1]` so `p_0 = 1`
and `p_{k+1} = 0` on `(-∞, 1]`, avoiding any artificial jump at `t = 0` while remaining bounded by
`1` for every arbitrary `ψ₀ : ℝ → ℝ`. -/
noncomputable def dyadicProfile (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  dyadicA ψ₀ k t / Real.sqrt (dyadicSumSq ψ₀ t)

/-- Junk-safe unconditional bound `|p_k(t)| ≤ 1` for every function `ψ₀ : ℝ → ℝ`, `k : ℕ`, `t : ℝ`
(even without `IsDyadicCutoff ψ₀`). -/
theorem abs_dyadicProfile_le_one (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    |dyadicProfile ψ₀ k t| ≤ 1 := by
  unfold dyadicProfile
  by_cases hs : Summable (fun j : ℕ => (dyadicA ψ₀ j t) ^ 2)
  · have hle : (dyadicA ψ₀ k t) ^ 2 ≤ dyadicSumSq ψ₀ t :=
      hs.le_tsum k fun j _ => sq_nonneg (dyadicA ψ₀ j t)
    rcases le_or_gt (dyadicSumSq ψ₀ t) 0 with hS0 | hS_pos
    · have ha0 : dyadicA ψ₀ k t = 0 := by nlinarith [sq_nonneg (dyadicA ψ₀ k t)]
      rw [ha0, zero_div, abs_zero]
      exact zero_le_one
    · have hsqrt_pos : 0 < Real.sqrt (dyadicSumSq ψ₀ t) := Real.sqrt_pos.mpr hS_pos
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle
  · have hS0 : dyadicSumSq ψ₀ t = 0 := tsum_eq_zero_of_not_summable hs
    rw [hS0, Real.sqrt_zero, div_zero, abs_zero]
    exact zero_le_one

theorem dyadicProfile_le_one (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    dyadicProfile ψ₀ k t ≤ 1 :=
  (le_abs_self _).trans (abs_dyadicProfile_le_one ψ₀ k t)

namespace IsDyadicCutoff

variable {ψ₀ : ℝ → ℝ}

theorem dyadicProfile_nonneg (h : IsDyadicCutoff ψ₀) (k : ℕ) (t : ℝ) :
    0 ≤ dyadicProfile ψ₀ k t :=
  div_nonneg (h.dyadicA_nonneg k t) (Real.sqrt_nonneg _)

theorem summable_dyadicProfile_sq (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    Summable (fun k : ℕ => (dyadicProfile ψ₀ k t) ^ 2) := by
  have heq : (fun k : ℕ => (dyadicProfile ψ₀ k t) ^ 2) =
      fun k : ℕ => (dyadicA ψ₀ k t) ^ 2 / dyadicSumSq ψ₀ t := by
    funext k
    unfold dyadicProfile
    rw [div_pow, Real.sq_sqrt (dyadicSumSq_nonneg ψ₀ t)]
  rw [heq]
  exact (h.summable_dyadicA_sq t).div_const (dyadicSumSq ψ₀ t)

theorem tsum_dyadicProfile_sq (h : IsDyadicCutoff ψ₀) (t : ℝ) :
    (∑' k : ℕ, (dyadicProfile ψ₀ k t) ^ 2) = 1 := by
  have heq : (fun k : ℕ => (dyadicProfile ψ₀ k t) ^ 2) =
      fun k : ℕ => (dyadicA ψ₀ k t) ^ 2 / dyadicSumSq ψ₀ t := by
    funext k
    unfold dyadicProfile
    rw [div_pow, Real.sq_sqrt (dyadicSumSq_nonneg ψ₀ t)]
  rw [heq, tsum_div_const]
  exact div_self (h.dyadicSumSq_pos t).ne'

theorem dyadicProfile_eq_zero_iff (h : IsDyadicCutoff ψ₀) (k : ℕ) (t : ℝ) :
    dyadicProfile ψ₀ k t = 0 ↔ dyadicA ψ₀ k t = 0 :=
  div_eq_zero_iff.trans <| or_iff_left (Real.sqrt_pos.mpr (h.dyadicSumSq_pos t)).ne'

theorem dyadicProfile_zero_eq_one_of_le_one (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : t ≤ 1) :
    dyadicProfile ψ₀ 0 t = 1 := by
  unfold dyadicProfile
  rw [h.dyadicA_zero_eq_one_of_le_one ht, h.dyadicSumSq_eq_one_of_le_one ht, Real.sqrt_one, div_one]

theorem dyadicProfile_zero_eq_zero_of_two_le (h : IsDyadicCutoff ψ₀) {t : ℝ} (ht : 2 ≤ t) :
    dyadicProfile ψ₀ 0 t = 0 :=
  (h.dyadicProfile_eq_zero_iff 0 t).mpr (h.dyadicA_zero_eq_zero_of_two_le ht)

theorem dyadicProfile_succ_eq_zero_of_le (h : IsDyadicCutoff ψ₀) (m : ℕ) {t : ℝ}
    (ht : t ≤ (2 : ℝ) ^ m) : dyadicProfile ψ₀ (m + 1) t = 0 :=
  (h.dyadicProfile_eq_zero_iff (m + 1) t).mpr (h.dyadicA_succ_eq_zero_of_le m ht)

theorem dyadicProfile_succ_eq_zero_of_ge (h : IsDyadicCutoff ψ₀) (m : ℕ) {t : ℝ}
    (ht : (2 : ℝ) ^ (m + 2) ≤ t) : dyadicProfile ψ₀ (m + 1) t = 0 :=
  (h.dyadicProfile_eq_zero_iff (m + 1) t).mpr (h.dyadicA_succ_eq_zero_of_ge m ht)

theorem mem_Ioo_of_dyadicProfile_succ_ne_zero (h : IsDyadicCutoff ψ₀) {m : ℕ} {t : ℝ}
    (hne : dyadicProfile ψ₀ (m + 1) t ≠ 0) :
    (2 : ℝ) ^ m < t ∧ t < (2 : ℝ) ^ (m + 2) :=
  h.mem_Ioo_of_dyadicA_succ_ne_zero ((h.dyadicProfile_eq_zero_iff (m + 1) t).not.mp hne)

theorem dyadicProfile_mul_eq_zero_of_dist_ge_three (h : IsDyadicCutoff ψ₀) {k l : ℕ}
    (hkl : 3 ≤ |(k : ℤ) - (l : ℤ)|) (t : ℝ) :
    dyadicProfile ψ₀ k t * dyadicProfile ψ₀ l t = 0 := by
  have aux : ∀ a b : ℕ, b + 3 ≤ a → dyadicProfile ψ₀ a t * dyadicProfile ψ₀ b t = 0 := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ a)
    rcases le_or_gt t ((2 : ℝ) ^ m) with ht | ht
    · rw [h.dyadicProfile_succ_eq_zero_of_le m ht, zero_mul]
    · cases b with
      | zero =>
        have hm2 : 2 ≤ m := by omega
        have ht2 : 2 ≤ t := by
          calc (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm2
            _ ≤ t := ht.le
        rw [h.dyadicProfile_zero_eq_zero_of_two_le ht2, mul_zero]
      | succ j =>
        have hjm : j + 2 ≤ m := by omega
        have hge : (2 : ℝ) ^ (j + 2) ≤ t :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjm).trans ht.le
        rw [h.dyadicProfile_succ_eq_zero_of_ge j hge, mul_zero]
  rcases le_or_gt l k with hlk | hlk
  · rw [abs_of_nonneg (by omega)] at hkl
    exact aux k l (by omega)
  · rw [abs_sub_comm, abs_of_nonneg (by omega)] at hkl
    rw [mul_comm]
    exact aux l k (by omega)

theorem contDiff_dyadicProfile (h : IsDyadicCutoff ψ₀) (k : ℕ) :
    ContDiff ℝ ∞ (dyadicProfile ψ₀ k) :=
  (h.contDiff_dyadicA k).div
    (h.contDiff_dyadicSumSq.sqrt fun t => (h.dyadicSumSq_pos t).ne')
    fun t => (Real.sqrt_pos.mpr (h.dyadicSumSq_pos t)).ne'

end IsDyadicCutoff

/-! ## 5. Radial symbols `p_k(ξ) := p_k(|ξ|)` on `ℝ^d` -/

/-- Real radial symbol `p_k(ξ) := p_k(‖ξ‖)` on `TangentialSpace d = ℝ^d` (`pde:def:dyadic`). -/
noncomputable def dyadicSymbolReal (ψ₀ : ℝ → ℝ) (d : ℕ) (k : ℕ)
    (ξ : TangentialSpace d) : ℝ :=
  dyadicProfile ψ₀ k ‖ξ‖

/-- Complex radial symbol `p_k(ξ) := (p_k(‖ξ‖) : ℂ)` on `TangentialSpace d = ℝ^d`
(`pde:def:dyadic`). -/
noncomputable def dyadicSymbol (ψ₀ : ℝ → ℝ) (d : ℕ) (k : ℕ)
    (ξ : TangentialSpace d) : ℂ :=
  (dyadicSymbolReal ψ₀ d k ξ : ℂ)

@[simp] theorem dyadicSymbolReal_apply (ψ₀ : ℝ → ℝ) (d k : ℕ) (ξ : TangentialSpace d) :
    dyadicSymbolReal ψ₀ d k ξ = dyadicProfile ψ₀ k ‖ξ‖ := rfl

@[simp] theorem dyadicSymbol_apply (ψ₀ : ℝ → ℝ) (d k : ℕ) (ξ : TangentialSpace d) :
    dyadicSymbol ψ₀ d k ξ = (dyadicProfile ψ₀ k ‖ξ‖ : ℂ) := rfl

/-- Unconditional symbol norm bound `‖p_k(ξ)‖ ≤ 1` for every `ψ₀ : ℝ → ℝ`. -/
theorem norm_dyadicSymbol_le_one (ψ₀ : ℝ → ℝ) (d k : ℕ) (ξ : TangentialSpace d) :
    ‖dyadicSymbol ψ₀ d k ξ‖ ≤ 1 := by
  rw [dyadicSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_dyadicProfile_le_one ψ₀ k ‖ξ‖

namespace IsDyadicCutoff

variable {ψ₀ : ℝ → ℝ}

theorem dyadicSymbolReal_nonneg (h : IsDyadicCutoff ψ₀) (d k : ℕ) (ξ : TangentialSpace d) :
    0 ≤ dyadicSymbolReal ψ₀ d k ξ :=
  h.dyadicProfile_nonneg k ‖ξ‖

theorem dyadicSymbolReal_le_one (_h : IsDyadicCutoff ψ₀) (d k : ℕ) (ξ : TangentialSpace d) :
    dyadicSymbolReal ψ₀ d k ξ ≤ 1 :=
  dyadicProfile_le_one ψ₀ k ‖ξ‖

theorem tsum_dyadicSymbolReal_sq (h : IsDyadicCutoff ψ₀) (d : ℕ) (ξ : TangentialSpace d) :
    (∑' k : ℕ, (dyadicSymbolReal ψ₀ d k ξ) ^ 2) = 1 :=
  h.tsum_dyadicProfile_sq ‖ξ‖

theorem norm_le_two_of_dyadicSymbol_zero_ne_zero (h : IsDyadicCutoff ψ₀) {d : ℕ}
    {ξ : TangentialSpace d} (hne : dyadicSymbol ψ₀ d 0 ξ ≠ 0) :
    ‖ξ‖ ≤ 2 := by
  refine le_of_not_gt fun hgt => hne ?_
  rw [dyadicSymbol_apply, h.dyadicProfile_zero_eq_zero_of_two_le hgt.le, Complex.ofReal_zero]

theorem mem_Ioo_of_dyadicSymbol_succ_ne_zero (h : IsDyadicCutoff ψ₀) {d m : ℕ}
    {ξ : TangentialSpace d} (hne : dyadicSymbol ψ₀ d (m + 1) ξ ≠ 0) :
    (2 : ℝ) ^ m < ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (m + 2) := by
  apply h.mem_Ioo_of_dyadicProfile_succ_ne_zero
  intro hp
  apply hne
  rw [dyadicSymbol_apply, hp, Complex.ofReal_zero]

theorem dyadicSymbol_mul_eq_zero_of_dist_ge_three (h : IsDyadicCutoff ψ₀) (d : ℕ) {k l : ℕ}
    (hkl : 3 ≤ |(k : ℤ) - (l : ℤ)|) (ξ : TangentialSpace d) :
    dyadicSymbol ψ₀ d k ξ * dyadicSymbol ψ₀ d l ξ = 0 := by
  rw [dyadicSymbol_apply, dyadicSymbol_apply, ← Complex.ofReal_mul,
    h.dyadicProfile_mul_eq_zero_of_dist_ge_three hkl ‖ξ‖, Complex.ofReal_zero]

theorem contDiff_dyadicSymbolReal (h : IsDyadicCutoff ψ₀) (d k : ℕ) :
    ContDiff ℝ ∞ (dyadicSymbolReal ψ₀ d k) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    have hball : Metric.ball (0 : TangentialSpace d) 1 ∈ nhds (0 : TangentialSpace d) :=
      Metric.ball_mem_nhds 0 zero_lt_one
    cases k with
    | zero =>
      refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hball] with η hη
      have hη_le : ‖η‖ ≤ 1 := (mem_ball_zero_iff.mp hη).le
      exact h.dyadicProfile_zero_eq_one_of_le_one hη_le
    | succ m =>
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hball] with η hη
      have hη_le : ‖η‖ ≤ (2 : ℝ) ^ m :=
        (mem_ball_zero_iff.mp hη).le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      exact h.dyadicProfile_succ_eq_zero_of_le m hη_le
  · exact (h.contDiff_dyadicProfile k).contDiffAt.comp ξ (contDiffAt_norm ℝ hξ)

theorem contDiff_dyadicSymbol (h : IsDyadicCutoff ψ₀) (d k : ℕ) :
    ContDiff ℝ ∞ (dyadicSymbol ψ₀ d k) :=
  Complex.ofRealCLM.contDiff.comp (h.contDiff_dyadicSymbolReal d k)

theorem hasCompactSupport_dyadicSymbolReal (h : IsDyadicCutoff ψ₀) (d k : ℕ) :
    HasCompactSupport (dyadicSymbolReal ψ₀ d k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : TangentialSpace d) ((2 : ℝ) ^ (k + 1))) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun hgt => hξ ?_
  cases k with
  | zero =>
    rw [pow_one] at hgt
    exact h.dyadicProfile_zero_eq_zero_of_two_le hgt.le
  | succ m =>
    exact h.dyadicProfile_succ_eq_zero_of_ge m hgt.le

theorem hasCompactSupport_dyadicSymbol (h : IsDyadicCutoff ψ₀) (d k : ℕ) :
    HasCompactSupport (dyadicSymbol ψ₀ d k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : TangentialSpace d) ((2 : ℝ) ^ (k + 1))) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun hgt => hξ ?_
  rw [dyadicSymbol_apply]
  cases k with
  | zero =>
    rw [pow_one] at hgt
    rw [h.dyadicProfile_zero_eq_zero_of_two_le hgt.le, Complex.ofReal_zero]
  | succ m =>
    rw [h.dyadicProfile_succ_eq_zero_of_ge m hgt.le, Complex.ofReal_zero]

theorem norm_le_two_of_mem_tsupport_dyadicSymbol_zero (h : IsDyadicCutoff ψ₀) {d : ℕ}
    {ξ : TangentialSpace d} (hξ : ξ ∈ tsupport (dyadicSymbol ψ₀ d 0)) :
    ‖ξ‖ ≤ 2 := by
  have hsub : tsupport (dyadicSymbol ψ₀ d 0) ⊆ {η : TangentialSpace d | ‖η‖ ≤ 2} :=
    closure_minimal
      (fun η hη => h.norm_le_two_of_dyadicSymbol_zero_ne_zero (Function.mem_support.mp hη))
      (isClosed_le continuous_norm continuous_const)
  exact hsub hξ

theorem mem_Icc_of_mem_tsupport_dyadicSymbol_succ (h : IsDyadicCutoff ψ₀) {d m : ℕ}
    {ξ : TangentialSpace d} (hξ : ξ ∈ tsupport (dyadicSymbol ψ₀ d (m + 1))) :
    (2 : ℝ) ^ m ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (m + 2) := by
  have hsub : tsupport (dyadicSymbol ψ₀ d (m + 1)) ⊆
      {η : TangentialSpace d | (2 : ℝ) ^ m ≤ ‖η‖ ∧ ‖η‖ ≤ (2 : ℝ) ^ (m + 2)} :=
    closure_minimal
      (fun η hη => by
        have hIoo := h.mem_Ioo_of_dyadicSymbol_succ_ne_zero (Function.mem_support.mp hη)
        exact ⟨hIoo.1.le, hIoo.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  exact hsub hξ

end IsDyadicCutoff

/-! ## 6. Bounded measurable multipliers and dyadic operators `P_k := p_k(D)` -/

section MultiplierOperators

variable {d : ℕ}

/-- Pointwise classical Fourier multiplier `(m(D) f)(x) = ℱ⁻¹(m · ℱ f)(x)` on `ℝ^d → ℂ`
(`pde:def:fourier`), matching `tangentialMultiplierFn` slice-by-slice. -/
noncomputable def fourierMultiplierFn (m : TangentialSpace d → ℂ)
    (f : TangentialSpace d → ℂ) : TangentialSpace d → ℂ :=
  fun x => fourierInvIntegralRd (fun ξ => m ξ * fourierIntegralRd f ξ) x

@[simp] theorem tangentialMultiplierFn_apply_eq_fourierMultiplierFn (m : TangentialSpace d → ℂ)
    (g : TangentialSpace d × ℝ → ℂ) (x : TangentialSpace d) (r : ℝ) :
    tangentialMultiplierFn m g (x, r) = fourierMultiplierFn m (fun x' => g (x', r)) x := rfl

@[simp] theorem boundaryTrace_tangentialMultiplierFn (m : TangentialSpace d → ℂ)
    (g : TangentialSpace d × ℝ → ℂ) :
    boundaryTrace (tangentialMultiplierFn m g) = fourierMultiplierFn m (boundaryTrace g) := rfl

theorem memLp_mul_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (g : L2Rd d) :
    MeasureTheory.MemLp (fun ξ => m ξ * (g : TangentialSpace d → ℂ) ξ) 2 MeasureTheory.volume := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ξ => m ξ * (g : TangentialSpace d → ℂ) ξ) MeasureTheory.volume :=
    hm.mul (MeasureTheory.Lp.aestronglyMeasurable g)
  have hsmul : MeasureTheory.MemLp (fun ξ => (C : ℂ) * (g : TangentialSpace d → ℂ) ξ) 2
      MeasureTheory.volume :=
    (MeasureTheory.Lp.memLp g).const_mul (C : ℂ)
  have hle : MeasureTheory.eLpNorm (fun ξ => m ξ * (g : TangentialSpace d → ℂ) ξ) 2
        MeasureTheory.volume ≤
      MeasureTheory.eLpNorm (fun ξ => (C : ℂ) * (g : TangentialSpace d → ℂ) ξ) 2
        MeasureTheory.volume := by
    refine MeasureTheory.eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbdd ξ) (norm_nonneg _)
  exact lt_of_le_of_lt hle hsmul.eLpNorm_lt_top

/-- Every bounded `AEStronglyMeasurable` function `m` defines an `L²(ℝ^d)` multiplier product. -/
theorem hasMultiplierProduct_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (g : L2Rd d) :
    HasMultiplierProduct m g := by
  have hmem := memLp_mul_of_bdd hm hC hbdd g
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

theorem mulL2_ae_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (g : L2Rd d) :
    (mulL2 m g : TangentialSpace d → ℂ) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ => m ξ * (g : TangentialSpace d → ℂ) ξ := by
  classical
  have hp := hasMultiplierProduct_of_bdd hm hC hbdd g
  simp only [mulL2, hp, ↓reduceDIte]
  exact hp.choose_spec

theorem norm_mulL2_le_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (g : L2Rd d) :
    ‖mulL2 m g‖ ≤ C * ‖g‖ := by
  have hae := mulL2_ae_of_bdd hm hC hbdd g
  have hsmul_ae := MeasureTheory.Lp.coeFn_smul (C : ℂ) g
  have hle : MeasureTheory.eLpNorm (mulL2 m g) 2 MeasureTheory.volume ≤
      MeasureTheory.eLpNorm ((C : ℂ) • g) 2 MeasureTheory.volume := by
    refine MeasureTheory.eLpNorm_mono_ae (MeasureTheory.Lp.aestronglyMeasurable (mulL2 m g)) ?_
    filter_upwards [hae, hsmul_ae] with ξ h1 h2
    rw [h1, h2, Pi.smul_apply, norm_mul, norm_smul, Complex.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbdd ξ) (norm_nonneg _)
  have hfin : MeasureTheory.eLpNorm ((C : ℂ) • g) 2 MeasureTheory.volume ≠ ⊤ :=
    MeasureTheory.Lp.eLpNorm_ne_top ((C : ℂ) • g)
  calc ‖mulL2 m g‖
      = (MeasureTheory.eLpNorm (mulL2 m g) 2 MeasureTheory.volume).toReal :=
          MeasureTheory.Lp.norm_def (mulL2 m g)
    _ ≤ (MeasureTheory.eLpNorm ((C : ℂ) • g) 2 MeasureTheory.volume).toReal :=
          ENNReal.toReal_mono hfin hle
    _ = ‖(C : ℂ) • g‖ := (MeasureTheory.Lp.norm_def ((C : ℂ) • g)).symm
    _ = C * ‖g‖ := by rw [norm_smul, Complex.norm_of_nonneg hC]

theorem mulL2_add_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (g₁ g₂ : L2Rd d) :
    mulL2 m (g₁ + g₂) = mulL2 m g₁ + mulL2 m g₂ := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [mulL2_ae_of_bdd hm hC hbdd (g₁ + g₂),
    mulL2_ae_of_bdd hm hC hbdd g₁,
    mulL2_ae_of_bdd hm hC hbdd g₂,
    MeasureTheory.Lp.coeFn_add (mulL2 m g₁) (mulL2 m g₂),
    MeasureTheory.Lp.coeFn_add g₁ g₂] with ξ h12 h1 h2 hadd_out hadd_in
  rw [h12, hadd_out, Pi.add_apply, h1, h2, hadd_in, Pi.add_apply, mul_add]

theorem mulL2_smul_of_bdd {m : TangentialSpace d → ℂ}
    (hm : MeasureTheory.AEStronglyMeasurable m MeasureTheory.volume)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ ξ : TangentialSpace d, ‖m ξ‖ ≤ C) (c : ℂ) (g : L2Rd d) :
    mulL2 m (c • g) = c • mulL2 m g := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [mulL2_ae_of_bdd hm hC hbdd (c • g),
    mulL2_ae_of_bdd hm hC hbdd g,
    MeasureTheory.Lp.coeFn_smul c (mulL2 m g),
    MeasureTheory.Lp.coeFn_smul c g] with ξ hcg hg hsmul_out hsmul_in
  rw [hcg, hsmul_out, Pi.smul_apply, hg, hsmul_in, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Dyadic `L²(ℝ^d)` Fourier multiplier `P_k f := p_k(D) f` (`pde:def:dyadic`). -/
noncomputable def dyadicMultiplierL2 (ψ₀ : ℝ → ℝ) {d : ℕ} (k : ℕ) (f : L2Rd d) : L2Rd d :=
  fourierMultiplierL2 (dyadicSymbol ψ₀ d k) f

/-- Dyadic pointwise Fourier multiplier `P_k f := p_k(D) f` on `ℝ^d → ℂ` (`pde:def:dyadic`). -/
noncomputable def dyadicMultiplierFn (ψ₀ : ℝ → ℝ) {d : ℕ} (k : ℕ)
    (f : TangentialSpace d → ℂ) : TangentialSpace d → ℂ :=
  fourierMultiplierFn (dyadicSymbol ψ₀ d k) f

/-- Dyadic slice-wise tangential Fourier multiplier `P_k g := p_k(D_x) g` on `ℝ^d × ℝ → ℂ`
(`pde:def:dyadic`, `pde:def:tangential-sobolev`). -/
noncomputable def dyadicTangentialMultiplier (ψ₀ : ℝ → ℝ) {d : ℕ} (k : ℕ)
    (g : TangentialSpace d × ℝ → ℂ) : TangentialSpace d × ℝ → ℂ :=
  tangentialMultiplierFn (dyadicSymbol ψ₀ d k) g

/-- Commutator `E_k g := P_k (f · g) - f · (P_k g)` on `L²(ℝ^d)` (`c87:lem:2.3`). -/
noncomputable def dyadicCommutatorL2 (ψ₀ : ℝ → ℝ) {d : ℕ}
    (f : TangentialSpace d → ℂ) (k : ℕ) (g : L2Rd d) : L2Rd d :=
  dyadicMultiplierL2 ψ₀ k (mulL2 f g) - mulL2 f (dyadicMultiplierL2 ψ₀ k g)

/-- Slice-wise tangential commutator `((P_k (ψ · a)) - ψ · (P_k a))` on `ℝ^d × ℝ → ℂ`
(`c87:lem:2.4`, `c87:lem:2.5`). -/
noncomputable def dyadicCommutatorTan (ψ₀ : ℝ → ℝ) {d : ℕ}
    (ψ : TangentialSpace d × ℝ → ℂ) (k : ℕ)
    (a : TangentialSpace d × ℝ → ℂ) : TangentialSpace d × ℝ → ℂ :=
  fun y => dyadicTangentialMultiplier ψ₀ k (fun z => ψ z * a z) y -
    ψ y * dyadicTangentialMultiplier ψ₀ k a y

end MultiplierOperators

/-! ## 7. Bundled `DyadicCutoff` API (`D.a`, `D.S`, `D.p`, `D.symbol`, `D.P`, `D.P_tan`) -/

namespace DyadicCutoff

/-- Dyadic difference function `a_k(t)` (`pde:def:dyadic`). -/
noncomputable def a (D : DyadicCutoff) (k : ℕ) (t : ℝ) : ℝ := dyadicA D.ψ₀ k t

/-- Square-sum `S(t) = ∑_{k ≥ 0} a_k(t)²` (`pde:def:dyadic`). -/
noncomputable def S (D : DyadicCutoff) (t : ℝ) : ℝ := dyadicSumSq D.ψ₀ t

/-- Normalized dyadic profile `p_k(t) = a_k(t) / √(S(t))` (`pde:def:dyadic`). -/
noncomputable def p (D : DyadicCutoff) (k : ℕ) (t : ℝ) : ℝ := dyadicProfile D.ψ₀ k t

/-- Real radial symbol `p_k(ξ) = p_k(‖ξ‖)` on `ℝ^d` (`pde:def:dyadic`). -/
noncomputable def symbolReal (D : DyadicCutoff) (d k : ℕ) (ξ : TangentialSpace d) : ℝ :=
  dyadicSymbolReal D.ψ₀ d k ξ

/-- Complex radial symbol `p_k(ξ) = (p_k(‖ξ‖) : ℂ)` on `ℝ^d` (`pde:def:dyadic`). -/
noncomputable def symbol (D : DyadicCutoff) (d k : ℕ) (ξ : TangentialSpace d) : ℂ :=
  dyadicSymbol D.ψ₀ d k ξ

/-- Function-level `L²(ℝ^d)` dyadic multiplier `P_k = p_k(D)` (`pde:def:dyadic`). -/
noncomputable def P_L2 (D : DyadicCutoff) {d : ℕ} (k : ℕ) (f : L2Rd d) : L2Rd d :=
  dyadicMultiplierL2 D.ψ₀ k f

/-- Pointwise dyadic multiplier `P_k = p_k(D)` on `ℝ^d → ℂ` (`pde:def:dyadic`). -/
noncomputable def P_fn (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (f : TangentialSpace d → ℂ) : TangentialSpace d → ℂ :=
  dyadicMultiplierFn D.ψ₀ k f

/-- Slice-wise tangential dyadic multiplier `P_k = p_k(D_x)` on `ℝ^d × ℝ → ℂ`
(`pde:def:dyadic`, `pde:def:tangential-sobolev`). -/
noncomputable def P_tan (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (g : TangentialSpace d × ℝ → ℂ) : TangentialSpace d × ℝ → ℂ :=
  dyadicTangentialMultiplier D.ψ₀ k g

/-- `L²(ℝ^d)` commutator `E_k g = P_k (f · g) - f · (P_k g)` (`c87:lem:2.3`). -/
noncomputable def commutatorL2 (D : DyadicCutoff) {d : ℕ}
    (f : TangentialSpace d → ℂ) (k : ℕ) (g : L2Rd d) : L2Rd d :=
  dyadicCommutatorL2 D.ψ₀ f k g

/-- Slice-wise tangential commutator `(P_k (ψ · a) - ψ · (P_k a))` (`c87:lem:2.4`, `c87:lem:2.5`). -/
noncomputable def commutatorTan (D : DyadicCutoff) {d : ℕ}
    (ψ : TangentialSpace d × ℝ → ℂ) (k : ℕ)
    (a : TangentialSpace d × ℝ → ℂ) : TangentialSpace d × ℝ → ℂ :=
  dyadicCommutatorTan D.ψ₀ ψ k a

@[simp] theorem a_zero (D : DyadicCutoff) (t : ℝ) : D.a 0 t = D.ψ₀ t := rfl

@[simp] theorem a_succ (D : DyadicCutoff) (m : ℕ) (t : ℝ) :
    D.a (m + 1) t = D.ψ₀ (((2 : ℝ) ^ (m + 1))⁻¹ * t) - D.ψ₀ (((2 : ℝ) ^ m)⁻¹ * t) := rfl

theorem a_of_one_le_zpow (D : DyadicCutoff) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    D.a k t = D.ψ₀ ((2 : ℝ) ^ (-(k : ℤ)) * t) - D.ψ₀ ((2 : ℝ) ^ (1 - (k : ℤ)) * t) :=
  dyadicA_of_one_le_zpow D.ψ₀ hk t

theorem a_of_one_le_rpow (D : DyadicCutoff) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    D.a k t = D.ψ₀ ((2 : ℝ) ^ (-(k : ℝ)) * t) - D.ψ₀ ((2 : ℝ) ^ (1 - (k : ℝ)) * t) :=
  dyadicA_of_one_le_rpow D.ψ₀ hk t

theorem sum_a_range_succ (D : DyadicCutoff) (K : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (K + 1), D.a k t) = D.ψ₀ (((2 : ℝ) ^ K)⁻¹ * t) :=
  sum_dyadicA_range_succ D.ψ₀ K t

theorem a_nonneg (D : DyadicCutoff) (k : ℕ) (t : ℝ) : 0 ≤ D.a k t :=
  D.isDyadicCutoff.dyadicA_nonneg k t

theorem a_le_one (D : DyadicCutoff) (k : ℕ) (t : ℝ) : D.a k t ≤ 1 :=
  D.isDyadicCutoff.dyadicA_le_one k t

theorem contDiff_a (D : DyadicCutoff) (k : ℕ) : ContDiff ℝ ∞ (D.a k) :=
  D.isDyadicCutoff.contDiff_dyadicA k

theorem a_zero_eq_one_of_le_one (D : DyadicCutoff) {t : ℝ} (ht : t ≤ 1) : D.a 0 t = 1 :=
  D.isDyadicCutoff.dyadicA_zero_eq_one_of_le_one ht

theorem a_zero_eq_zero_of_two_le (D : DyadicCutoff) {t : ℝ} (ht : 2 ≤ t) : D.a 0 t = 0 :=
  D.isDyadicCutoff.dyadicA_zero_eq_zero_of_two_le ht

theorem a_succ_eq_zero_of_le (D : DyadicCutoff) (m : ℕ) {t : ℝ} (ht : t ≤ (2 : ℝ) ^ m) :
    D.a (m + 1) t = 0 :=
  D.isDyadicCutoff.dyadicA_succ_eq_zero_of_le m ht

theorem a_succ_eq_zero_of_ge (D : DyadicCutoff) (m : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ (m + 2) ≤ t) :
    D.a (m + 1) t = 0 :=
  D.isDyadicCutoff.dyadicA_succ_eq_zero_of_ge m ht

theorem mem_Ioo_of_a_succ_ne_zero (D : DyadicCutoff) {m : ℕ} {t : ℝ}
    (hne : D.a (m + 1) t ≠ 0) :
    (2 : ℝ) ^ m < t ∧ t < (2 : ℝ) ^ (m + 2) :=
  D.isDyadicCutoff.mem_Ioo_of_dyadicA_succ_ne_zero hne

theorem summable_a (D : DyadicCutoff) (t : ℝ) : Summable (fun k : ℕ => D.a k t) :=
  D.isDyadicCutoff.summable_dyadicA t

theorem tsum_a (D : DyadicCutoff) (t : ℝ) : (∑' k : ℕ, D.a k t) = 1 :=
  D.isDyadicCutoff.tsum_dyadicA t

theorem summable_a_sq (D : DyadicCutoff) (t : ℝ) : Summable (fun k : ℕ => (D.a k t) ^ 2) :=
  D.isDyadicCutoff.summable_dyadicA_sq t

theorem S_eq_sum_range_of_le (D : DyadicCutoff) {K : ℕ} {t : ℝ} (ht : t ≤ (2 : ℝ) ^ K) :
    D.S t = ∑ k ∈ Finset.range (K + 1), (D.a k t) ^ 2 :=
  D.isDyadicCutoff.dyadicSumSq_eq_sum_range_of_le ht

theorem half_le_S (D : DyadicCutoff) (t : ℝ) : (1 / 2 : ℝ) ≤ D.S t :=
  D.isDyadicCutoff.half_le_dyadicSumSq t

theorem S_le_one (D : DyadicCutoff) (t : ℝ) : D.S t ≤ 1 :=
  D.isDyadicCutoff.dyadicSumSq_le_one t

theorem S_pos (D : DyadicCutoff) (t : ℝ) : 0 < D.S t :=
  D.isDyadicCutoff.dyadicSumSq_pos t

theorem S_eq_one_of_le_one (D : DyadicCutoff) {t : ℝ} (ht : t ≤ 1) : D.S t = 1 :=
  D.isDyadicCutoff.dyadicSumSq_eq_one_of_le_one ht

theorem contDiff_S (D : DyadicCutoff) : ContDiff ℝ ∞ D.S :=
  D.isDyadicCutoff.contDiff_dyadicSumSq

theorem p_nonneg (D : DyadicCutoff) (k : ℕ) (t : ℝ) : 0 ≤ D.p k t :=
  D.isDyadicCutoff.dyadicProfile_nonneg k t

theorem p_le_one (D : DyadicCutoff) (k : ℕ) (t : ℝ) : D.p k t ≤ 1 :=
  dyadicProfile_le_one D.ψ₀ k t

theorem summable_p_sq (D : DyadicCutoff) (t : ℝ) : Summable (fun k : ℕ => (D.p k t) ^ 2) :=
  D.isDyadicCutoff.summable_dyadicProfile_sq t

theorem tsum_p_sq (D : DyadicCutoff) (t : ℝ) : (∑' k : ℕ, (D.p k t) ^ 2) = 1 :=
  D.isDyadicCutoff.tsum_dyadicProfile_sq t

theorem p_zero_eq_one_of_le_one (D : DyadicCutoff) {t : ℝ} (ht : t ≤ 1) : D.p 0 t = 1 :=
  D.isDyadicCutoff.dyadicProfile_zero_eq_one_of_le_one ht

theorem p_zero_eq_zero_of_two_le (D : DyadicCutoff) {t : ℝ} (ht : 2 ≤ t) : D.p 0 t = 0 :=
  D.isDyadicCutoff.dyadicProfile_zero_eq_zero_of_two_le ht

theorem p_succ_eq_zero_of_le (D : DyadicCutoff) (m : ℕ) {t : ℝ} (ht : t ≤ (2 : ℝ) ^ m) :
    D.p (m + 1) t = 0 :=
  D.isDyadicCutoff.dyadicProfile_succ_eq_zero_of_le m ht

theorem p_succ_eq_zero_of_ge (D : DyadicCutoff) (m : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ (m + 2) ≤ t) :
    D.p (m + 1) t = 0 :=
  D.isDyadicCutoff.dyadicProfile_succ_eq_zero_of_ge m ht

theorem p_mul_p_eq_zero (D : DyadicCutoff) {k l : ℕ} (hkl : 3 ≤ |(k : ℤ) - (l : ℤ)|) (t : ℝ) :
    D.p k t * D.p l t = 0 :=
  D.isDyadicCutoff.dyadicProfile_mul_eq_zero_of_dist_ge_three hkl t

theorem contDiff_p (D : DyadicCutoff) (k : ℕ) : ContDiff ℝ ∞ (D.p k) :=
  D.isDyadicCutoff.contDiff_dyadicProfile k

theorem symbolReal_nonneg (D : DyadicCutoff) (d k : ℕ) (ξ : TangentialSpace d) :
    0 ≤ D.symbolReal d k ξ :=
  D.isDyadicCutoff.dyadicSymbolReal_nonneg d k ξ

theorem symbolReal_le_one (D : DyadicCutoff) (d k : ℕ) (ξ : TangentialSpace d) :
    D.symbolReal d k ξ ≤ 1 :=
  D.isDyadicCutoff.dyadicSymbolReal_le_one d k ξ

theorem norm_symbol_le_one (D : DyadicCutoff) (d k : ℕ) (ξ : TangentialSpace d) :
    ‖D.symbol d k ξ‖ ≤ 1 :=
  norm_dyadicSymbol_le_one D.ψ₀ d k ξ

theorem tsum_symbolReal_sq (D : DyadicCutoff) (d : ℕ) (ξ : TangentialSpace d) :
    (∑' k : ℕ, (D.symbolReal d k ξ) ^ 2) = 1 :=
  D.isDyadicCutoff.tsum_dyadicSymbolReal_sq d ξ

theorem symbol_mul_symbol_eq_zero (D : DyadicCutoff) (d : ℕ) {k l : ℕ}
    (hkl : 3 ≤ |(k : ℤ) - (l : ℤ)|) (ξ : TangentialSpace d) :
    D.symbol d k ξ * D.symbol d l ξ = 0 :=
  D.isDyadicCutoff.dyadicSymbol_mul_eq_zero_of_dist_ge_three d hkl ξ

theorem contDiff_symbolReal (D : DyadicCutoff) (d k : ℕ) : ContDiff ℝ ∞ (D.symbolReal d k) :=
  D.isDyadicCutoff.contDiff_dyadicSymbolReal d k

theorem contDiff_symbol (D : DyadicCutoff) (d k : ℕ) : ContDiff ℝ ∞ (D.symbol d k) :=
  D.isDyadicCutoff.contDiff_dyadicSymbol d k

theorem hasCompactSupport_symbolReal (D : DyadicCutoff) (d k : ℕ) :
    HasCompactSupport (D.symbolReal d k) :=
  D.isDyadicCutoff.hasCompactSupport_dyadicSymbolReal d k

theorem hasCompactSupport_symbol (D : DyadicCutoff) (d k : ℕ) :
    HasCompactSupport (D.symbol d k) :=
  D.isDyadicCutoff.hasCompactSupport_dyadicSymbol d k

theorem norm_le_two_of_symbol_zero_ne_zero (D : DyadicCutoff) {d : ℕ} {ξ : TangentialSpace d}
    (hne : D.symbol d 0 ξ ≠ 0) :
    ‖ξ‖ ≤ 2 :=
  D.isDyadicCutoff.norm_le_two_of_dyadicSymbol_zero_ne_zero hne

theorem mem_Ioo_of_symbol_succ_ne_zero (D : DyadicCutoff) {d m : ℕ} {ξ : TangentialSpace d}
    (hne : D.symbol d (m + 1) ξ ≠ 0) :
    (2 : ℝ) ^ m < ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (m + 2) :=
  D.isDyadicCutoff.mem_Ioo_of_dyadicSymbol_succ_ne_zero hne

theorem norm_le_two_of_mem_tsupport_symbol_zero (D : DyadicCutoff) {d : ℕ} {ξ : TangentialSpace d}
    (hξ : ξ ∈ tsupport (D.symbol d 0)) :
    ‖ξ‖ ≤ 2 :=
  D.isDyadicCutoff.norm_le_two_of_mem_tsupport_dyadicSymbol_zero hξ

theorem mem_Icc_of_mem_tsupport_symbol_succ (D : DyadicCutoff) {d m : ℕ} {ξ : TangentialSpace d}
    (hξ : ξ ∈ tsupport (D.symbol d (m + 1))) :
    (2 : ℝ) ^ m ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (m + 2) :=
  D.isDyadicCutoff.mem_Icc_of_mem_tsupport_dyadicSymbol_succ hξ

theorem aestronglyMeasurable_symbol (D : DyadicCutoff) (d k : ℕ) :
    MeasureTheory.AEStronglyMeasurable (D.symbol d k) MeasureTheory.volume :=
  (D.contDiff_symbol d k).continuous.aestronglyMeasurable

theorem hasMultiplierProduct_symbol (D : DyadicCutoff) {d : ℕ} (k : ℕ) (g : L2Rd d) :
    HasMultiplierProduct (D.symbol d k) g :=
  hasMultiplierProduct_of_bdd (D.aestronglyMeasurable_symbol d k) zero_le_one
    (D.norm_symbol_le_one d k) g

theorem fourier_P_L2_ae (D : DyadicCutoff) {d : ℕ} (k : ℕ) (f : L2Rd d) :
    (fourier d (D.P_L2 k f) : TangentialSpace d → ℂ) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ => D.symbol d k ξ * (fourier d f : TangentialSpace d → ℂ) ξ :=
  fourier_fourierMultiplierL2_ae (D.hasMultiplierProduct_symbol k (fourier d f))

theorem norm_P_L2_le (D : DyadicCutoff) {d : ℕ} (k : ℕ) (f : L2Rd d) :
    ‖D.P_L2 k f‖ ≤ ‖f‖ := by
  change ‖(fourier d).symm (mulL2 (D.symbol d k) (fourier d f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  calc ‖mulL2 (D.symbol d k) (fourier d f)‖
      ≤ 1 * ‖fourier d f‖ :=
        norm_mulL2_le_of_bdd (D.aestronglyMeasurable_symbol d k) zero_le_one
          (D.norm_symbol_le_one d k) (fourier d f)
    _ = ‖f‖ := by rw [one_mul, norm_fourier]

/-- Bounded continuous `ℂ`-linear dyadic multiplier `P_k := p_k(D) : L²(ℝ^d) →L[ℂ] L²(ℝ^d)`
(`pde:def:dyadic`), definitionally equal on elements to `D.P_L2 k` (`fourierMultiplierL2`). -/
noncomputable def P (D : DyadicCutoff) (d k : ℕ) : L2Rd d →L[ℂ] L2Rd d :=
  LinearMap.mkContinuous
    { toFun := D.P_L2 (d := d) k
      map_add' := fun f₁ f₂ => by
        change (fourier d).symm (mulL2 (D.symbol d k) (fourier d (f₁ + f₂))) =
          (fourier d).symm (mulL2 (D.symbol d k) (fourier d f₁)) +
          (fourier d).symm (mulL2 (D.symbol d k) (fourier d f₂))
        rw [map_add, mulL2_add_of_bdd (D.aestronglyMeasurable_symbol d k) zero_le_one
          (D.norm_symbol_le_one d k), map_add]
      map_smul' := fun c f => by
        change (fourier d).symm (mulL2 (D.symbol d k) (fourier d (c • f))) =
          (RingHom.id ℂ c) • (fourier d).symm (mulL2 (D.symbol d k) (fourier d f))
        rw [map_smul, mulL2_smul_of_bdd (D.aestronglyMeasurable_symbol d k) zero_le_one
          (D.norm_symbol_le_one d k), map_smul, RingHom.id_apply] }
    1 (fun f => by rw [one_mul]; exact D.norm_P_L2_le k f)

@[simp] theorem P_apply (D : DyadicCutoff) (d k : ℕ) (f : L2Rd d) :
    D.P d k f = fourierMultiplierL2 (D.symbol d k) f := rfl

theorem P_apply_eq_P_L2 (D : DyadicCutoff) (d k : ℕ) (f : L2Rd d) :
    D.P d k f = D.P_L2 k f := rfl

theorem fourier_P_ae (D : DyadicCutoff) (d k : ℕ) (f : L2Rd d) :
    (fourier d (D.P d k f) : TangentialSpace d → ℂ) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ => D.symbol d k ξ * (fourier d f : TangentialSpace d → ℂ) ξ :=
  D.fourier_P_L2_ae k f

theorem norm_P_apply_le (D : DyadicCutoff) (d k : ℕ) (f : L2Rd d) :
    ‖D.P d k f‖ ≤ ‖f‖ :=
  D.norm_P_L2_le k f

/-- Operator norm bound `‖P_k‖_{L² → L²} ≤ 1` (`pde:lem:dyadic-sobolev`). -/
theorem opNorm_P_le_one (D : DyadicCutoff) (d k : ℕ) : ‖D.P d k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact D.norm_P_apply_le d k f

/-- Self-adjointness `⟪P_k f, g⟫_{L²} = ⟪f, P_k g⟫_{L²}` since `p_k(ξ) ∈ ℝ`. -/
theorem inner_P_selfAdjoint (D : DyadicCutoff) (d k : ℕ) (f g : L2Rd d) :
    inner ℂ (D.P d k f) g = inner ℂ f (D.P d k g) := by
  rw [← inner_fourier (D.P d k f) g, ← inner_fourier f (D.P d k g),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [D.fourier_P_ae d k f, D.fourier_P_ae d k g] with ξ hf hg
  rw [hf, hg]
  have hreal : conj (D.symbol d k ξ) = D.symbol d k ξ := Complex.conj_ofReal _
  calc inner ℂ (D.symbol d k ξ * (fourier d f : TangentialSpace d → ℂ) ξ)
        ((fourier d g : TangentialSpace d → ℂ) ξ)
      = inner ℂ (D.symbol d k ξ • (fourier d f : TangentialSpace d → ℂ) ξ)
          ((fourier d g : TangentialSpace d → ℂ) ξ) := by rw [smul_eq_mul]
    _ = conj (D.symbol d k ξ) *
          inner ℂ ((fourier d f : TangentialSpace d → ℂ) ξ)
            ((fourier d g : TangentialSpace d → ℂ) ξ) := inner_smul_left _ _ _
    _ = D.symbol d k ξ *
          inner ℂ ((fourier d f : TangentialSpace d → ℂ) ξ)
            ((fourier d g : TangentialSpace d → ℂ) ξ) := by rw [hreal]
    _ = inner ℂ ((fourier d f : TangentialSpace d → ℂ) ξ)
          (D.symbol d k ξ • (fourier d g : TangentialSpace d → ℂ) ξ) :=
          (inner_smul_right _ _ _).symm
    _ = inner ℂ ((fourier d f : TangentialSpace d → ℂ) ξ)
          (D.symbol d k ξ * (fourier d g : TangentialSpace d → ℂ) ξ) := by rw [smul_eq_mul]

/-- Disjoint-shell orthogonality `P_k ∘ P_l = 0` on `L²(ℝ^d)` for `|k - l| ≥ 3`
(`pde:lem:W5-off-diagonal` Step 2). -/
theorem P_comp_P_eq_zero (D : DyadicCutoff) (d : ℕ) {k l : ℕ}
    (hkl : 3 ≤ |(k : ℤ) - (l : ℤ)|) :
    (D.P d k).comp (D.P d l) = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  apply (fourier d).injective
  rw [ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    MeasureTheory.Lp.ext_iff]
  filter_upwards [D.fourier_P_ae d k (D.P d l f), D.fourier_P_ae d l f,
    MeasureTheory.Lp.coeFn_zero ℂ 2
      (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d))] with ξ hk hl h0
  rw [hk, hl, h0, Pi.zero_apply, ← mul_assoc, D.symbol_mul_symbol_eq_zero d hkl ξ, zero_mul]

@[simp] theorem P_tan_apply (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (g : TangentialSpace d × ℝ → ℂ) (x : TangentialSpace d) (r : ℝ) :
    D.P_tan k g (x, r) = D.P_fn k (fun x' => g (x', r)) x := rfl

@[simp] theorem boundaryTrace_P_tan (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (g : TangentialSpace d × ℝ → ℂ) :
    boundaryTrace (D.P_tan k g) = D.P_fn k (boundaryTrace g) := rfl

theorem eqOn_P_tan_halfSpaceClosed (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    {g₁ g₂ : TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn g₁ g₂ (halfSpaceClosed d)) :
    Set.EqOn (D.P_tan k g₁) (D.P_tan k g₂) (halfSpaceClosed d) :=
  eqOn_tangentialMultiplierFn_halfSpaceClosed (D.symbol d k) heq

end DyadicCutoff

end Catlin.C87

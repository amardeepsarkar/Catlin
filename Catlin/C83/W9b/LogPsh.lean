import Catlin.C83.W9b.FamilyStanding
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

open scoped InnerProductSpace

/-- `projTan` as a `ℂ`-linear map `ℂⁿ → ℂ^{n-1}`. -/
private noncomputable def projTanLin (n : ℕ) : Cn n →ₗ[ℂ] Cn (n - 1) where
  toFun := projTan
  map_add' x y := by
    apply Cn.ext
    intro j
    simp [projTan]
  map_smul' c x := by
    apply Cn.ext
    intro j
    simp [projTan]

private theorem projTan_continuous (n : ℕ) : Continuous (projTan : Cn n → Cn (n - 1)) :=
  (projTanLin n).continuous_of_finiteDimensional

private theorem projTan_add_smul {n : ℕ} (a b : Cn n) (t : ℂ) :
    projTan (a + t • b) = projTan a + t • projTan b := by
  have h1 := (projTanLin n).map_add a (t • b)
  have h2 := (projTanLin n).map_smul t b
  exact h1.trans (by rw [h2]; rfl)

/-- Explicit form of `K * log (ofReal r)` in `EReal` for `K > 0`. -/
private theorem natCast_mul_log_ofReal {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r) :
    ((K : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal r) =
      if r = 0 then ⊥ else (((K : ℝ) * Real.log r : ℝ) : EReal) := by
  split_ifs with h
  · subst h
    simp only [ENNReal.ofReal_zero, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (by exact_mod_cast hK)
  · rw [ENNReal.log_ofReal_of_pos (lt_of_le_of_ne hr (Ne.symm h)), EReal.coe_mul]
    rfl

/-- The real sub-mean-value inequality for `K log ‖c + e^{iθ} d‖` on a complex Hilbert space. -/
private theorem subMean_log_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ℝ} (hK : 0 ≤ K) {c d : E} (hc : c ≠ 0) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      c + Complex.exp ((θ : ℂ) * Complex.I) • d ≠ 0 →
        K * Real.log ‖c + Complex.exp ((θ : ℂ) * Complex.I) • d‖ ≤ g θ) :
    K * Real.log ‖c‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) :=
    hg.intervalIntegrable_of_Icc hpi.le
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set e : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I) with he
  set α : ℂ := ⟪c, c⟫_ℂ with hαdef
  set β : ℂ := ⟪c, d⟫_ℂ with hβdef
  have hinner : ∀ θ : ℝ, ⟪c, c + e θ • d⟫_ℂ = α + e θ * β := by
    intro θ
    simp [inner_add_right, inner_smul_right, hαdef, hβdef]
  have hαn : ‖α‖ = ‖c‖ ^ 2 := by
    rw [hαdef, inner_self_eq_norm_sq_to_K]
    simp
  have hαne : α ≠ 0 := by
    intro h0
    have : ‖α‖ = 0 := by rw [h0, norm_zero]
    rw [hαn] at this
    exact (pow_pos hcpos 2).ne' this
  have hlogα : Real.log ‖α‖ = 2 * Real.log ‖c‖ := by
    rw [hαn, Real.log_pow]
    norm_num
  have hbound : ∀ θ : ℝ, ‖α + e θ * β‖ ≤ ‖c‖ * ‖c + e θ • d‖ := by
    intro θ
    rw [← hinner]
    exact norm_inner_le_norm _ _
  -- the pointwise lower bound on the circle away from the zeros of `α + e β`
  have hkey : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), α + e θ * β ≠ 0 →
      K * (Real.log ‖α + e θ * β‖ - Real.log ‖c‖) ≤ g θ := by
    intro θ hθ hne
    have hx : c + e θ • d ≠ 0 := by
      intro h0
      apply hne
      have := hbound θ
      rw [h0, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    have hlog : Real.log ‖α + e θ * β‖ ≤ Real.log ‖c‖ + Real.log ‖c + e θ • d‖ := by
      rw [← Real.log_mul hcpos.ne' (norm_pos_iff.2 hx).ne']
      exact Real.log_le_log (norm_pos_iff.2 hne) (hbound θ)
    calc K * (Real.log ‖α + e θ * β‖ - Real.log ‖c‖)
        ≤ K * Real.log ‖c + e θ • d‖ := by
          apply mul_le_mul_of_nonneg_left _ hK
          linarith
      _ ≤ g θ := hle θ hθ hx
  rw [le_inv_mul_iff₀ hpi]
  by_cases hβ : β = 0
  · -- the restriction is constant along the circle
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), K * Real.log ‖c‖ ≤ g θ := by
      intro θ hθ
      have := hkey θ hθ (by simpa [hβ] using hαne)
      simp only [hβ, mul_zero, add_zero, hlogα] at this
      linarith
    have := intervalIntegral.integral_mono_on hpi.le intervalIntegrable_const hgi hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith
  · set w : ℂ := -α / β with hw
    have hrep : ∀ θ : ℝ, α + e θ * β ≠ 0 →
        Real.log ‖α + e θ * β‖ = Real.log ‖β‖ + Real.log ‖circleMap 0 1 θ - w‖ := by
      intro θ hne
      have hfac : α + e θ * β = β * (circleMap 0 1 θ - w) := by
        rw [circleMap_zero, hw, he]
        field_simp
        push_cast
        ring
      have hne' : circleMap 0 1 θ - w ≠ 0 := by
        intro h0
        apply hne
        rw [hfac, h0, mul_zero]
      rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hβ) (norm_ne_zero_iff.2 hne')]
    -- the zero set of `α + e β` is countable
    set Z : Set ℝ := {θ | α + e θ * β = 0} with hZ
    have hZc : Z.Countable := by
      rcases Z.eq_empty_or_nonempty with h | ⟨θ₁, hθ₁⟩
      · rw [h]
        exact Set.countable_empty
      · refine (Set.countable_range (fun m : ℤ => θ₁ + m * (2 * Real.pi))).mono ?_
        intro θ hθ
        have h1 : e θ = e θ₁ := by
          have ha : e θ * β = e θ₁ * β := by
            have h2 : α + e θ * β = 0 := hθ
            have h3 : α + e θ₁ * β = 0 := hθ₁
            linear_combination h2 - h3
          exact mul_right_cancel₀ hβ ha
        rw [he] at h1
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        refine ⟨m, ?_⟩
        have := congrArg Complex.im hm
        simp at this
        simp only
        linarith
    have hZnull : MeasureTheory.volume Z = 0 := hZc.measure_zero _
    have hLi : IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 1 θ - w‖)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      circleIntegrable_log_norm_sub_const (a := w) (c := 0) 1
    have hL : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - w‖ =
        2 * Real.pi * Real.posLog ‖w‖ := by
      have h := circleAverage_log_norm_sub_const_eq_posLog (a := w)
      rw [Real.circleAverage_def, smul_eq_mul] at h
      rw [← h]
      field_simp
    set F : ℝ → ℝ := fun θ =>
      K * Real.log ‖circleMap 0 1 θ - w‖ + K * (Real.log ‖β‖ - Real.log ‖c‖) with hF
    have hFi : IntervalIntegrable F MeasureTheory.volume 0 (2 * Real.pi) :=
      (hLi.const_mul K).add intervalIntegrable_const
    have hFg : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      apply intervalIntegral.integral_mono_ae_restrict hpi.le hFi hgi
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hZnull] with θ hθZ hθ
      have hne : α + e θ * β ≠ 0 := hθZ
      have := hkey θ hθ hne
      rw [hrep θ hne] at this
      simp only [hF]
      linarith
    have hFint : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
        K * (2 * Real.pi * Real.posLog ‖w‖) +
          2 * Real.pi * (K * (Real.log ‖β‖ - Real.log ‖c‖)) := by
      simp only [hF]
      rw [intervalIntegral.integral_add (hLi.const_mul K) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hL, intervalIntegral.integral_const]
      simp
    have hwlog : Real.log ‖w‖ = 2 * Real.log ‖c‖ - Real.log ‖β‖ := by
      rw [hw, norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.2 hαne)
        (norm_ne_zero_iff.2 hβ), hlogα]
    have hpos : Real.log ‖w‖ ≤ Real.posLog ‖w‖ := le_max_right _ _
    have h1 : K * (2 * Real.pi * Real.log ‖w‖) ≤ K * (2 * Real.pi * Real.posLog ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos hpi.le) hK
    rw [hwlog] at h1
    nlinarith [hFg, hFint, h1]

/-- [c83:aux:W9-log-psh] For `n ≥ 2` and `p' ∈ ℂ^{n-1}`, the singular weight `φ(z) = 2(n - 1) log ‖z_tan - p'‖` (with `log 0 = -∞`) is plurisubharmonic on `ℂⁿ`. -/
theorem logPsh {n : ℕ} (hn : 2 ≤ n) (p' : Cn (n - 1)) :
    let φ : Cn n → EReal := fun z =>
      ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)
    UpperSemicontinuous φ ∧
    (∀ z : Cn n, φ z < ⊤) ∧
    (∃ z : Cn n, φ z ≠ ⊥) ∧
    ∀ (a b : Cn n) (g : ℝ → ℝ),
      ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) →
      (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) ≤ (g θ : EReal)) →
      φ a ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ : ℝ) : EReal) := by
  intro φ
  have hK : 0 < 2 * (n - 1) := by omega
  have hφ : ∀ z : Cn n, φ z = if projTan z - p' = 0 then ⊥ else
      ((((2 * (n - 1) : ℕ) : ℝ) * Real.log ‖projTan z - p'‖ : ℝ) : EReal) := by
    intro z
    have h := natCast_mul_log_ofReal hK (norm_nonneg (projTan z - p'))
    simp only [norm_eq_zero] at h
    exact h
  -- Step 1: `φ` is continuous into `EReal`, hence upper semicontinuous.
  have hcont : Continuous φ := by
    have h1 : Continuous fun z : Cn n => projTan z - p' :=
      (projTan_continuous n).sub continuous_const
    have h2 : Continuous fun x : ENNReal =>
        ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log x := by
      have : (fun x : ENNReal => ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log x) =
          fun x => ENNReal.log (x ^ (2 * (n - 1))) := by
        funext x
        rw [ENNReal.log_pow]
      rw [this]
      exact ENNReal.logHomeomorph.continuous.comp (ENNReal.continuous_pow _)
    exact h2.comp (ENNReal.continuous_ofReal.comp (continuous_norm.comp h1))
  -- Step 2: `φ < ⊤` everywhere.
  have htop : ∀ z : Cn n, φ z < ⊤ := by
    intro z
    rw [hφ z]
    split_ifs
    · exact bot_lt_top
    · exact EReal.coe_lt_top _
  -- Step 3: `φ ≢ -∞`.
  have hne : ∃ z : Cn n, φ z ≠ ⊥ := by
    by_contra hall
    push_neg at hall
    have hz : ∀ z : Cn n, projTan z = p' := by
      intro z
      have h := hall z
      rw [hφ z] at h
      split_ifs at h with h0
      · exact sub_eq_zero.1 h0
      · exact absurd h (EReal.coe_ne_bot _)
    have h0 : projTan (0 : Cn n) = 0 := by
      simpa using projTan_add_smul (0 : Cn n) 0 0
    have he := hz (Cn.e ⟨0, by omega⟩)
    rw [← hz 0, h0] at he
    have := congrArg (fun v : Cn (n - 1) => v ⟨0, by omega⟩) he
    simp [projTan] at this
  -- Step 4: the sub-mean-value inequality on complex circles.
  refine ⟨hcont.upperSemicontinuous, htop, hne, ?_⟩
  intro a b g hg hle
  have hline : ∀ θ : ℝ, projTan (a + Complex.exp ((θ : ℂ) * Complex.I) • b) - p' =
      (projTan a - p') + Complex.exp ((θ : ℂ) * Complex.I) • projTan b := by
    intro θ
    rw [projTan_add_smul]
    abel
  by_cases hc : projTan a - p' = 0
  · rw [hφ a, if_pos hc]
    exact bot_le
  · rw [hφ a, if_neg hc, EReal.coe_le_coe_iff]
    refine subMean_log_norm (d := projTan b) (by positivity) hc g hg ?_
    intro θ hθ hx
    have h := hle θ hθ
    rw [hφ, if_neg (by rw [hline]; exact hx), EReal.coe_le_coe_iff, hline] at h
    exact h

end Catlin.C83.W9

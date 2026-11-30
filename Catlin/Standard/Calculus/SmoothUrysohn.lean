import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.SmoothUrysohn

General smooth Urysohn cutoff constructions on arbitrary finite-dimensional real normed spaces `E`
and the canonical monotone `C^∞` transition step `stepCutoff` on `ℝ`, supporting
`Catlin.Cited.smoothUrysohn` (`found:smooth-urysohn`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.SmoothUrysohn

section FiniteDimCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth Urysohn cutoff on any finite-dimensional real normed space `E`: for compact `K` and
open `U` with `K ⊆ U`, there exists `χ : E → ℝ` in `C_c^∞(U)` with `0 ≤ χ ≤ 1` everywhere and
`χ = 1` on an open neighbourhood `V ⊇ K`. -/
theorem exists_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨L₂, hL₂c, hKL₂, hL₂U⟩ := exists_compact_between hK hU hKU
  obtain ⟨L₁, hL₁c, hKL₁, hL₁L₂⟩ := exists_compact_between hK isOpen_interior hKL₂
  obtain ⟨χ, hχ_sm, hχ_rng, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := L₂)) hL₁c.isClosed hL₁L₂
  have hts : tsupport χ ⊆ L₂ :=
    closure_minimal (hχ_supp.symm ▸ interior_subset) hL₂c.isClosed
  refine ⟨χ, hχ_sm, hL₂c.of_isClosed_subset (isClosed_tsupport χ) hts,
    hts.trans hL₂U, fun x => hχ_rng ⟨x, rfl⟩,
    interior L₁, isOpen_interior, hKL₁,
    fun x hx => (hχ_one x).mp (interior_subset hx)⟩

/-- Smooth Urysohn cutoff equal to `1` on `K` (without exposing the intermediate open
neighbourhood `V`). -/
theorem exists_cutoff_on_compact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1) := by
  obtain ⟨χ, hsm, hcs, hts, hbnd, V, -, hKV, hV⟩ := exists_cutoff hK hU hKU
  exact ⟨χ, hsm, hcs, hts, hbnd, fun x hx => hV x (hKV hx)⟩

/-- Smooth Urysohn cutoff between concentric balls `closedBall x₀ r₁ ⊆ ball x₀ r₂` (`r₁ < r₂`)
in any finite-dimensional real normed space `E`. -/
theorem exists_cutoff_ball (x₀ : E) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball x₀ r₂ ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ Metric.closedBall x₀ r₁ ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  exists_cutoff (isCompact_closedBall x₀ r₁) Metric.isOpen_ball (Metric.closedBall_subset_ball hr)

/-- Complex-valued smooth Urysohn cutoff with real values in `[0, 1]`. -/
theorem exists_cutoff_cplx {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℂ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ x = (t : ℂ)) ∧
      (∀ x : E, ‖χ x‖ ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨χ₀, hsm, hcs, hts, hbnd, V, hVo, hKV, hV⟩ := exists_cutoff hK hU hKU
  have hsupp : Function.support (Catlin.cplx χ₀) = Function.support χ₀ := by
    ext x
    simp [Catlin.cplx]
  have hts_eq : tsupport (Catlin.cplx χ₀) = tsupport χ₀ := by
    rw [tsupport, hsupp, tsupport]
  refine ⟨Catlin.cplx χ₀, Complex.ofRealCLM.contDiff.comp hsm,
    hcs.comp_left Complex.ofReal_zero, hts_eq ▸ hts,
    fun x => ⟨χ₀ x, (hbnd x).1, (hbnd x).2, rfl⟩,
    fun x => ?_, V, hVo, hKV, fun x hx => by simp [Catlin.cplx, hV x hx]⟩
  rw [Catlin.cplx_apply, Complex.norm_of_nonneg (hbnd x).1]
  exact (hbnd x).2

end FiniteDimCutoff

section StepCutoff

/-- Canonical smooth nonincreasing step cutoff on `ℝ`,
`ψ₀(t) = 1 - Real.smoothTransition (t - 1) = h(2 - t) / (h(2 - t) + h(t - 1))`
where `h = expNegInvGlue` (`h(s) = e^{-1/s} 1_{s > 0}`). -/
noncomputable def stepCutoff (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t - 1)

/-- Exact Hörmander quotient formula `ψ₀(t) = h(2 - t) / (h(2 - t) + h(t - 1))` with
`h = expNegInvGlue`. -/
theorem stepCutoff_eq_expNegInvGlue (t : ℝ) :
    stepCutoff t =
      expNegInvGlue (2 - t) / (expNegInvGlue (2 - t) + expNegInvGlue (t - 1)) := by
  unfold stepCutoff Real.smoothTransition
  have hpos : 0 < expNegInvGlue (t - 1) + expNegInvGlue (1 - (t - 1)) :=
    Real.smoothTransition.pos_denom (t - 1)
  have h1 : (1 : ℝ) - (t - 1) = 2 - t := by ring
  rw [h1] at hpos ⊢
  rw [one_sub_div hpos.ne', add_sub_cancel_left, add_comm (expNegInvGlue (t - 1))]

theorem contDiff_stepCutoff : ContDiff ℝ ∞ stepCutoff :=
  contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))

theorem antitone_stepCutoff : Antitone stepCutoff := by
  intro x y hxy
  unfold stepCutoff
  linarith [Real.smoothTransition.monotone (by linarith : x - 1 ≤ y - 1)]

theorem stepCutoff_nonneg (t : ℝ) : 0 ≤ stepCutoff t := by
  unfold stepCutoff
  linarith [Real.smoothTransition.le_one (t - 1)]

theorem stepCutoff_le_one (t : ℝ) : stepCutoff t ≤ 1 := by
  unfold stepCutoff
  linarith [Real.smoothTransition.nonneg (t - 1)]

theorem stepCutoff_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) : stepCutoff t = 1 := by
  unfold stepCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem stepCutoff_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : stepCutoff t = 0 := by
  unfold stepCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem stepCutoff_eq_one_iff {t : ℝ} : stepCutoff t = 1 ↔ t ≤ 1 := by
  unfold stepCutoff
  rw [sub_eq_self, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

theorem stepCutoff_eq_zero_iff {t : ℝ} : stepCutoff t = 0 ↔ 2 ≤ t := by
  unfold stepCutoff
  rw [sub_eq_zero, eq_comm, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

theorem stepCutoff_pos_of_lt_two {t : ℝ} (ht : t < 2) : 0 < stepCutoff t := by
  unfold stepCutoff
  linarith [Real.smoothTransition.lt_one_of_lt_one (by linarith : t - 1 < 1)]

theorem stepCutoff_lt_one_of_one_lt {t : ℝ} (ht : 1 < t) : stepCutoff t < 1 := by
  unfold stepCutoff
  linarith [Real.smoothTransition.pos_of_pos (by linarith : 0 < t - 1)]

/-- Existence of a smooth nonincreasing cutoff on `ℝ` equal to `1` on `(-∞, 1]` and `0` on
`[2, ∞)` (blueprint `found:smooth-urysohn` (b)). -/
theorem exists_stepCutoff :
    ∃ ψ₀ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ₀ ∧
      Antitone ψ₀ ∧
      (∀ t : ℝ, 0 ≤ ψ₀ t ∧ ψ₀ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ 1 → ψ₀ t = 1) ∧
      (∀ t : ℝ, 2 ≤ t → ψ₀ t = 0) :=
  ⟨stepCutoff, contDiff_stepCutoff, antitone_stepCutoff,
    fun t => ⟨stepCutoff_nonneg t, stepCutoff_le_one t⟩,
    fun _ ht => stepCutoff_eq_one_of_le_one ht,
    fun _ ht => stepCutoff_eq_zero_of_two_le ht⟩

/-- Affine-rescaled smooth nonincreasing step cutoff on `ℝ`, equal to `1` on `(-∞, a]` and `0` on
`[b, ∞)` when `a < b`. -/
noncomputable def rescaledStepCutoff (a b t : ℝ) : ℝ :=
  stepCutoff (1 + (t - a) / (b - a))

theorem rescaledStepCutoff_one_two : rescaledStepCutoff 1 2 = stepCutoff := by
  ext t
  rw [rescaledStepCutoff]
  congr 1
  ring

theorem contDiff_rescaledStepCutoff (a b : ℝ) : ContDiff ℝ ∞ (rescaledStepCutoff a b) :=
  contDiff_stepCutoff.comp
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const (b - a)))

theorem antitone_rescaledStepCutoff {a b : ℝ} (hab : a < b) :
    Antitone (rescaledStepCutoff a b) := by
  intro x y hxy
  apply antitone_stepCutoff
  have hba : 0 < b - a := sub_pos.mpr hab
  gcongr

theorem rescaledStepCutoff_nonneg (a b t : ℝ) : 0 ≤ rescaledStepCutoff a b t :=
  stepCutoff_nonneg _

theorem rescaledStepCutoff_le_one (a b t : ℝ) : rescaledStepCutoff a b t ≤ 1 :=
  stepCutoff_le_one _

theorem rescaledStepCutoff_eq_one_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    rescaledStepCutoff a b t = 1 := by
  apply stepCutoff_eq_one_of_le_one
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnum : t - a ≤ 0 := sub_nonpos.mpr ht
  linarith [div_nonpos_of_nonpos_of_nonneg hnum hba.le]

theorem rescaledStepCutoff_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    rescaledStepCutoff a b t = 0 := by
  apply stepCutoff_eq_zero_of_two_le
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
  linarith

end StepCutoff

end Catlin.Standard.Calculus.SmoothUrysohn

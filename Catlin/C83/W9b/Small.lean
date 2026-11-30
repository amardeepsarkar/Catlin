import Catlin.C83.W9b.FamilyStanding

/-!
# Catlin.C83.W9b.Small

Small-parameter constants `(K_*, θ_0)`, the smallness predicate `Catlin.C83.W9.small` for
`σ ∈ Σ'`, existence of arbitrarily small `σ ∈ Σ'` ("all sufficiently small `σ ∈ Σ'` are small"),
and geometric consequences `δ ≤ σ ≤ 1`, shell containments, and `Tube` / `HoloH` parameter bounds
(Definition 20.5, blueprint `c83:aux:W9-small`).

## Main declarations

* `constKStar` (`K_* = C₀ + R_S + 3 c_1 (1 + C_1') + A + 2 C₁ / c_* + b + 2`) and `constTheta0`
  (`θ_0 = min(c' / (8 β_0), 1 / (A + 2 C₁ / c_* + β_0))`), with dot-projections
  `familyStanding.KStar` and `familyStanding.theta0`.
* `IsSmallRaw`: decoupled raw parameter smallness predicate `(S1)`–`(S3)` for `σ ∈ Σ'`.
* Primary blueprint node `Catlin.C83.W9.small fs σ` (`[c83:aux:W9-small]`): `σ ∈ fs.SigmaPrime`
  satisfies `(S1)` `σ ≤ min (min fs.σ₀ fs.σ₂) 1`, `(S2)` `‖w_σ‖ ≤ R_1 / 8` and
  `K_* σ ≤ R_1 / 8`, and `(S3)` `σ^{η - 1} ≤ θ_0`.
* Zero-`sorry` API:
  - `small.delta_le_σ` and `small.delta_le_one` (`0 < δ ≤ σ ≤ 1` for every small `σ`);
  - `familyStanding.eventually_small` ("all sufficiently small `σ ∈ Σ'` are small"),
    `familyStanding.exists_small`, and `familyStanding.exists_small_lt` (for `c83:thm:3` Step 16);
  - `Tube` / `AmpObjects` inequalities `beta0_delta_le_cPrime_div_eight`,
    `tube_vertical_delta_le`, `ball_KStar_subset_quarter_R1`, `shellS_subset_quarter_R1`,
    `shellS_subset_V`, and `shellS_subset_Uc`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Explicit constants `K_*`, `θ_0` and raw smallness predicate -/

section SmallConstants

/-- `K_* = C₀ + R_S + 3 c_1 (1 + C_1') + A + 2 C₁ / c_* + b + 2` (`c83:aux:W9-small`). -/
noncomputable def constKStar (C₀ RS c1 C1Prime A C₁ cStar b : ℝ) : ℝ :=
  C₀ + RS + 3 * c1 * (1 + C1Prime) + A + 2 * C₁ / cStar + b + 2

/-- `θ_0 = min(c' / (8 β_0), 1 / (A + 2 C₁ / c_* + β_0))` (`c83:aux:W9-small`). -/
noncomputable def constTheta0 (cPrime beta0 A C₁ cStar : ℝ) : ℝ :=
  min (cPrime / (8 * beta0)) (1 / (A + 2 * C₁ / cStar + beta0))

theorem two_le_constKStar {C₀ RS c1 C1Prime A C₁ cStar b : ℝ}
    (hC₀ : 0 ≤ C₀) (hRS : 0 ≤ RS) (hc1 : 0 ≤ c1) (hC1' : 0 ≤ C1Prime)
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ cStar) (hb : 0 ≤ b) :
    2 ≤ constKStar C₀ RS c1 C1Prime A C₁ cStar b := by
  have h1 : 0 ≤ 3 * c1 * (1 + C1Prime) := by positivity
  have h2 : 0 ≤ 2 * C₁ / cStar := by positivity
  unfold constKStar
  linarith

theorem constKStar_pos {C₀ RS c1 C1Prime A C₁ cStar b : ℝ}
    (hC₀ : 0 ≤ C₀) (hRS : 0 ≤ RS) (hc1 : 0 ≤ c1) (hC1' : 0 ≤ C1Prime)
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ cStar) (hb : 0 ≤ b) :
    0 < constKStar C₀ RS c1 C1Prime A C₁ cStar b :=
  lt_of_lt_of_le two_pos (two_le_constKStar hC₀ hRS hc1 hC1' hA hC₁ hc hb)

theorem constTheta0_pos {cPrime beta0 A C₁ cStar : ℝ}
    (hc' : 0 < cPrime) (hb0 : 0 < beta0) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ cStar) :
    0 < constTheta0 cPrime beta0 A C₁ cStar := by
  have hden : 0 < A + 2 * C₁ / cStar + beta0 := by
    have : 0 ≤ 2 * C₁ / cStar := by positivity
    linarith
  exact lt_min (by positivity) (by positivity)

theorem constTheta0_le_left (cPrime beta0 A C₁ cStar : ℝ) :
    constTheta0 cPrime beta0 A C₁ cStar ≤ cPrime / (8 * beta0) :=
  min_le_left _ _

theorem constTheta0_le_right (cPrime beta0 A C₁ cStar : ℝ) :
    constTheta0 cPrime beta0 A C₁ cStar ≤ 1 / (A + 2 * C₁ / cStar + beta0) :=
  min_le_right _ _

/-- Decoupled smallness predicate for `σ ∈ SigmaPrime` given raw thresholds and constants
(`c83:aux:W9-small`). -/
structure IsSmallRaw (SigmaPrime : Set ℝ) (σ₀ σ₂ R1 KStar η theta0 wNorm σ : ℝ) : Prop where
  mem_SigmaPrime : σ ∈ SigmaPrime
  S1 : σ ≤ min (min σ₀ σ₂) 1
  norm_w_le : wNorm ≤ R1 / 8
  KStar_mul_le : KStar * σ ≤ R1 / 8
  rpow_eta_sub_one_le : σ ^ (η - 1) ≤ theta0

theorem IsSmallRaw.delta_le_σ {SigmaPrime : Set ℝ}
    {σ₀ σ₂ R1 KStar η theta0 wNorm σ : ℝ}
    (h : IsSmallRaw SigmaPrime σ₀ σ₂ R1 KStar η theta0 wNorm σ)
    (hpos : 0 < σ) (hη : 1 ≤ η) :
    σ ^ η ≤ σ ∧ σ ≤ 1 := by
  have hle1 : σ ≤ 1 := h.S1.trans (min_le_right _ _)
  refine ⟨?_, hle1⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hη

end SmallConstants

/-! ## 2. Primary node `small` (`c83:aux:W9-small`) and API -/

namespace familyStanding

variable {n p q : ℕ} (fs : familyStanding n p q)

/-- `K_* = C₀ + R_S + 3 c_1 (1 + C_1') + A + 2 C₁ / c_* + b + 2` (`c83:aux:W9-small`). -/
noncomputable def KStar : ℝ :=
  constKStar fs.C₀ fs.RS fs.c1 fs.C1Prime fs.A fs.C₁ fs.st.cStar fs.b

/-- `θ_0 = min(c' / (8 β_0), 1 / (A + 2 C₁ / c_* + β_0))` (`c83:aux:W9-small`). -/
noncomputable def theta0 : ℝ :=
  constTheta0 fs.cPrime fs.beta0 fs.A fs.C₁ fs.st.cStar

theorem two_le_KStar : 2 ≤ fs.KStar := by
  unfold KStar
  exact two_le_constKStar fs.C₀_pos.le fs.RS_pos.le fs.c1_pos.le fs.C1Prime_pos.le
    fs.A_pos.le fs.C₁_pos.le fs.st.cStar_pos.le fs.b_pos.le

theorem KStar_pos : 0 < fs.KStar :=
  lt_of_lt_of_le two_pos fs.two_le_KStar

theorem RS_lt_KStar : fs.RS < fs.KStar := by
  have h1 : 0 < fs.C₀ := fs.C₀_pos
  have h2 : 0 ≤ 3 * fs.c1 * (1 + fs.C1Prime) := by
    have := fs.c1_pos.le
    have := fs.C1Prime_pos.le
    positivity
  have h3 : 0 ≤ fs.A := fs.A_pos.le
  have h4 : 0 ≤ 2 * fs.C₁ / fs.st.cStar :=
    div_nonneg (mul_nonneg zero_le_two fs.C₁_pos.le) fs.st.cStar_pos.le
  have h5 : 0 ≤ fs.b := fs.b_pos.le
  unfold KStar constKStar
  linarith

theorem C₀_lt_KStar : fs.C₀ < fs.KStar := by
  have h1 : 0 < fs.RS := fs.RS_pos
  have h2 : 0 ≤ 3 * fs.c1 * (1 + fs.C1Prime) := by
    have := fs.c1_pos.le
    have := fs.C1Prime_pos.le
    positivity
  have h3 : 0 ≤ fs.A := fs.A_pos.le
  have h4 : 0 ≤ 2 * fs.C₁ / fs.st.cStar :=
    div_nonneg (mul_nonneg zero_le_two fs.C₁_pos.le) fs.st.cStar_pos.le
  have h5 : 0 ≤ fs.b := fs.b_pos.le
  unfold KStar constKStar
  linarith

theorem theta0_pos : 0 < fs.theta0 := by
  unfold theta0
  exact constTheta0_pos fs.cPrime_pos fs.beta0_pos fs.A_pos.le fs.C₁_pos.le fs.st.cStar_pos.le

theorem quarter_R1_subset_two_R1 :
    Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆ Metric.closedBall (0 : Cn n) (2 * fs.st.R1) := by
  intro z hz
  rw [Metric.mem_ball] at hz
  rw [Metric.mem_closedBall]
  linarith [fs.st.R1_pos]

theorem quarter_R1_subset_V :
    Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆ fs.st.V :=
  fs.quarter_R1_subset_two_R1.trans (fs.st.closedBall_two_R1_sub.trans Set.inter_subset_left)

theorem quarter_R1_subset_half_R0 :
    Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆ Metric.ball (0 : Cn n) (fs.st.R0 / 2) :=
  fs.quarter_R1_subset_two_R1.trans (fs.st.closedBall_two_R1_sub.trans Set.inter_subset_right)

theorem quarter_R1_subset_Uc :
    Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆ fs.st.stdSys.Uc := by
  rw [fs.st.stdSys_Uc]
  exact fs.quarter_R1_subset_half_R0.trans (Metric.ball_subset_ball (half_le_self fs.st.R0_pos.le))

end familyStanding

/-- [c83:aux:W9-small] A parameter `σ ∈ fs.SigmaPrime` is *small* if
`(S1)` `σ ≤ min (min fs.σ₀ fs.σ₂) 1`,
`(S2)` `‖fs.wSigma σ‖ ≤ fs.st.R1 / 8` and `fs.KStar * σ ≤ fs.st.R1 / 8`, and
`(S3)` `σ ^ (fs.η - 1) ≤ fs.theta0` (Definition 20.5). -/
structure small {n p q : ℕ} (fs : familyStanding n p q) (σ : ℝ) : Prop where
  /-- Parameter membership `σ ∈ Σ'`. -/
  mem_SigmaPrime : σ ∈ fs.SigmaPrime
  /-- `(S1)`: `σ ≤ min {σ₀, σ₂, 1}`. -/
  S1 : σ ≤ min (min fs.σ₀ fs.σ₂) 1
  /-- `(S2)` center bound: `‖w_σ‖ ≤ R_1 / 8`. -/
  norm_wSigma_le : ‖fs.wSigma σ‖ ≤ fs.st.R1 / 8
  /-- `(S2)` scale bound: `K_* σ ≤ R_1 / 8`. -/
  KStar_mul_le : fs.KStar * σ ≤ fs.st.R1 / 8
  /-- `(S3)` contact-ratio bound: `σ^{η - 1} ≤ θ_0`. -/
  rpow_eta_sub_one_le : σ ^ (fs.η - 1) ≤ fs.theta0

/-- Reducible dot-projection for `Catlin.C83.W9.small` on `familyStanding`. -/
abbrev familyStanding.small {n p q : ℕ} (fs : familyStanding n p q) (σ : ℝ) : Prop :=
  W9.small fs σ

theorem small_iff_isSmallRaw {n p q : ℕ} (fs : familyStanding n p q) (σ : ℝ) :
    small fs σ ↔
      IsSmallRaw fs.SigmaPrime fs.σ₀ fs.σ₂ fs.st.R1 fs.KStar fs.η fs.theta0 ‖fs.wSigma σ‖ σ :=
  ⟨fun h => ⟨h.mem_SigmaPrime, h.S1, h.norm_wSigma_le, h.KStar_mul_le, h.rpow_eta_sub_one_le⟩,
    fun h => ⟨h.mem_SigmaPrime, h.S1, h.norm_w_le, h.KStar_mul_le, h.rpow_eta_sub_one_le⟩⟩

namespace small

variable {n p q : ℕ} {fs : familyStanding n p q} {σ : ℝ}

theorem mem_S_idx (h : small fs σ) : σ ∈ fs.S_idx :=
  fs.SigmaPrime_sub h.mem_SigmaPrime

theorem σ_pos (h : small fs σ) : 0 < σ :=
  fs.σ_pos_of_mem_SigmaPrime h.mem_SigmaPrime

theorem le_σ₀ (h : small fs σ) : σ ≤ fs.σ₀ :=
  (h.S1.trans (min_le_left _ _)).trans (min_le_left _ _)

theorem le_σ₂ (h : small fs σ) : σ ≤ fs.σ₂ :=
  (h.S1.trans (min_le_left _ _)).trans (min_le_right _ _)

theorem le_one (h : small fs σ) : σ ≤ 1 :=
  h.S1.trans (min_le_right _ _)

theorem mem_Ioc_one (h : small fs σ) : σ ∈ Set.Ioc 0 1 :=
  ⟨h.σ_pos, h.le_one⟩

theorem delta_pos (h : small fs σ) : 0 < fs.delta σ :=
  fs.delta_pos_of_pos h.σ_pos

/-- For small `σ`, `δ = σ^η ≤ σ` (`c83:aux:W9-small`). -/
theorem delta_le_σ (h : small fs σ) : fs.delta σ ≤ σ := by
  simpa only [familyStanding.delta, Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge h.σ_pos h.le_one fs.one_lt_η.le

/-- For small `σ`, `δ ≤ 1` (`c83:aux:W9-small`). -/
theorem delta_le_one (h : small fs σ) : fs.delta σ ≤ 1 :=
  h.delta_le_σ.trans h.le_one

/-- `δ = σ * σ^{η - 1}` for small `σ` (`0 < σ`). -/
theorem delta_eq_mul_rpow_sub_one (h : small fs σ) :
    fs.delta σ = σ * σ ^ (fs.η - 1) := by
  unfold familyStanding.delta
  rw [← Real.rpow_one_add' h.σ_pos.le (by linarith [fs.one_lt_η] : 1 + (fs.η - 1) ≠ 0)]
  congr 1
  ring

theorem det_ASigma_ge (h : small fs σ) : fs.cm ≤ ‖(fs.ASigma σ).det‖ :=
  fs.det_ASigma_ge h.mem_SigmaPrime

theorem manifoldImage_subset_Vr (h : small fs σ) :
    C87.manifoldImage fs.gFam σ ⊆ fs.st.S.Vr :=
  (fs.contact_σ₀ σ h.mem_S_idx h.le_σ₀).1

theorem abs_r_le (h : small fs σ) {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    |fs.st.S.r (fs.gFam σ x)| ≤ fs.C₁ * fs.delta σ :=
  (fs.contact_σ₀ σ h.mem_S_idx h.le_σ₀).2 x hx

theorem abs_r_wSigma_le (h : small fs σ) :
    |fs.st.S.r (fs.wSigma σ)| ≤ fs.C₁ * fs.delta σ :=
  h.abs_r_le (Metric.mem_ball_self h.σ_pos)

theorem norm_wSigma_add_mul_lt_R0 (h : small fs σ) :
    ‖fs.wSigma σ‖ + fs.C₀ * σ < fs.st.R0 :=
  (fs.σ₂_spec σ h.mem_S_idx h.le_σ₂).2.1

/-- `β_0 δ ≤ c' σ / 8` from `(S3)` (`c83:aux:W9-tube` Steps 10, 12). -/
theorem beta0_delta_le_cPrime_div_eight (h : small fs σ) :
    fs.beta0 * fs.delta σ ≤ fs.cPrime * σ / 8 := by
  have hb0 : 0 < fs.beta0 := fs.beta0_pos
  have hθ : σ ^ (fs.η - 1) ≤ fs.cPrime / (8 * fs.beta0) :=
    h.rpow_eta_sub_one_le.trans (by
      unfold familyStanding.theta0
      exact constTheta0_le_left _ _ _ _ _)
  have hcancel : (fs.beta0 * σ) * (fs.cPrime / (8 * fs.beta0)) = fs.cPrime * σ / 8 := by
    calc (fs.beta0 * σ) * (fs.cPrime / (8 * fs.beta0))
        = fs.beta0 * (fs.cPrime * σ / (8 * fs.beta0)) := by ring
      _ = (fs.cPrime * σ / 8) * (fs.beta0 / fs.beta0) := by ring
      _ = fs.cPrime * σ / 8 := by rw [div_self hb0.ne', mul_one]
  rw [h.delta_eq_mul_rpow_sub_one]
  calc fs.beta0 * (σ * σ ^ (fs.η - 1))
      = (fs.beta0 * σ) * σ ^ (fs.η - 1) := by ring
    _ ≤ (fs.beta0 * σ) * (fs.cPrime / (8 * fs.beta0)) :=
        mul_le_mul_of_nonneg_left hθ (mul_nonneg hb0.le h.σ_pos.le)
    _ = fs.cPrime * σ / 8 := hcancel

/-- `(A + 2 C₁ / c_* + β_0) δ ≤ σ` from `(S3)` (`c83:aux:W9-tube` Step 13). -/
theorem tube_vertical_delta_le (h : small fs σ) :
    (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.beta0) * fs.delta σ ≤ σ := by
  let D := fs.A + 2 * fs.C₁ / fs.st.cStar + fs.beta0
  have hD_pos : 0 < D := by
    have := fs.A_pos
    have := fs.C₁_pos
    have := fs.st.cStar_pos
    have := fs.beta0_pos
    dsimp [D]
    positivity
  have hθ : σ ^ (fs.η - 1) ≤ 1 / D :=
    h.rpow_eta_sub_one_le.trans (by
      unfold familyStanding.theta0
      exact constTheta0_le_right _ _ _ _ _)
  rw [h.delta_eq_mul_rpow_sub_one]
  calc D * (σ * σ ^ (fs.η - 1))
      = (D * σ) * σ ^ (fs.η - 1) := by ring
    _ ≤ (D * σ) * (1 / D) :=
        mul_le_mul_of_nonneg_left hθ (mul_nonneg hD_pos.le h.σ_pos.le)
    _ = σ * (D / D) := by ring
    _ = σ := by rw [div_self hD_pos.ne', mul_one]

/-- `B_{K_* σ}(w_σ) ⊆ B_{R_1 / 4}(0)` from `(S2)` (`c83:aux:W9-tube` Step 1). -/
theorem ball_KStar_subset_quarter_R1 (h : small fs σ) :
    Metric.ball (fs.wSigma σ) (fs.KStar * σ) ⊆ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖z‖ = ‖(z - fs.wSigma σ) + fs.wSigma σ‖ :=
        (congrArg Norm.norm (sub_add_cancel z (fs.wSigma σ))).symm
    _ ≤ ‖z - fs.wSigma σ‖ + ‖fs.wSigma σ‖ := norm_add_le _ _
    _ < fs.KStar * σ + ‖fs.wSigma σ‖ := by linarith
    _ ≤ fs.st.R1 / 8 + fs.st.R1 / 8 := add_le_add h.KStar_mul_le h.norm_wSigma_le
    _ = fs.st.R1 / 4 := by ring

theorem shellSIn_subset_shellS (h : small fs σ) :
    fs.shellSIn σ ⊆ fs.shellS σ :=
  shellInner_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos h.σ_pos

theorem shellS_subset_ball_RS (_ : small fs σ) :
    fs.shellS σ ⊆ Metric.ball (fs.wSigma σ) (fs.RS * σ) := by
  rw [familyStanding.shellS, familyStanding.RS]
  exact shellOuter_subset_ball fs.st.hq_le (fs.wSigma σ) fs.cPrime fs.KS σ

/-- `S_σ ⊆ B_{R_1 / 4}(0)` (`c83:aux:W9-tube` (4)). -/
theorem shellS_subset_quarter_R1 (h : small fs σ) :
    fs.shellS σ ⊆ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := by
  have hlt : fs.RS * σ ≤ fs.KStar * σ :=
    mul_le_mul_of_nonneg_right fs.RS_lt_KStar.le h.σ_pos.le
  exact (h.shellS_subset_ball_RS.trans (Metric.ball_subset_ball hlt)).trans
    h.ball_KStar_subset_quarter_R1

theorem shellS_subset_V (h : small fs σ) : fs.shellS σ ⊆ fs.st.V :=
  h.shellS_subset_quarter_R1.trans fs.quarter_R1_subset_V

theorem shellS_subset_Uc (h : small fs σ) : fs.shellS σ ⊆ fs.st.stdSys.Uc :=
  h.shellS_subset_quarter_R1.trans fs.quarter_R1_subset_Uc

@[simp] theorem mono_eps_iff (fs : familyStanding n p q) {ε' : ℝ}
    (hε'0 : 0 < ε') (hε' : ε' ≤ fs.st.ε) (σ : ℝ) :
    W9.small (fs.mono_eps hε'0 hε') σ ↔ W9.small fs σ := by
  let fs' := fs.mono_eps hε'0 hε'
  have hcm : fs'.cm = fs.cm := rfl
  have hM0 : fs'.M0 = fs.M0 := by unfold familyStanding.M0; rw [hcm]; rfl
  have hrStar : fs'.rStar = fs.rStar := by unfold familyStanding.rStar; rw [hM0]; rfl
  have hc1 : fs'.c1 = fs.c1 := by unfold familyStanding.c1; rw [hrStar, hM0]
  have hC1' : fs'.C1Prime = fs.C1Prime := by unfold familyStanding.C1Prime; rw [hM0]; rfl
  have hA : fs'.A = fs.A := rfl
  have hb : fs'.b = fs.b := rfl
  have hbeta0 : fs'.beta0 = fs.beta0 := by unfold familyStanding.beta0; rw [hb, hC1']
  have hc' : fs'.cPrime = fs.cPrime := by unfold familyStanding.cPrime; rw [hc1]
  have hKS : fs'.KS = fs.KS := by unfold familyStanding.KS; rw [hC1', hc']
  have hRS : fs'.RS = fs.RS := by unfold familyStanding.RS; rw [hc', hKS]
  have hKStar : fs'.KStar = fs.KStar := by
    unfold familyStanding.KStar
    rw [hRS, hc1, hC1', hA, hb]
    rfl
  have htheta0 : fs'.theta0 = fs.theta0 := by
    unfold familyStanding.theta0
    rw [hc', hbeta0, hA]
    rfl
  change W9.small fs' σ ↔ W9.small fs σ
  rw [small_iff_isSmallRaw, small_iff_isSmallRaw, hKStar, htheta0]
  rfl

end small

/-! ## 3. Existence of small parameters ("All sufficiently small `σ ∈ Σ'` are small") -/

namespace familyStanding

variable {n p q : ℕ} (fs : familyStanding n p q)

/-- All sufficiently small `σ ∈ Σ'` satisfy `small fs σ` (`c83:aux:W9-small`, by `(F3)` and
`η > 1`). -/
theorem eventually_small :
    ∃ σ_small : ℝ, 0 < σ_small ∧ ∀ σ ∈ fs.SigmaPrime, σ ≤ σ_small → W9.small fs σ := by
  have hR1 : 0 < fs.st.R1 / 8 := by linarith [fs.st.R1_pos]
  have hη_sub : 0 < fs.η - 1 := sub_pos.mpr fs.one_lt_η
  have ht_id : Filter.Tendsto (fun σ : ℝ => σ) (𝓝[fs.SigmaPrime] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht_w : Filter.Tendsto (fun σ : ℝ => ‖fs.wSigma σ‖) (𝓝[fs.SigmaPrime] 0) (𝓝 0) := by
    simpa using fs.approaches_SigmaPrime.norm
  have ht_K : Filter.Tendsto (fun σ : ℝ => fs.KStar * σ) (𝓝[fs.SigmaPrime] 0) (𝓝 0) := by
    simpa using ht_id.const_mul fs.KStar
  have ht_θ : Filter.Tendsto (fun σ : ℝ => σ ^ (fs.η - 1)) (𝓝[fs.SigmaPrime] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun σ : ℝ => σ ^ (fs.η - 1)) 0 :=
      Real.continuousAt_rpow_const 0 (fs.η - 1) (Or.inr hη_sub.le)
    simpa [Real.zero_rpow hη_sub.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev := (ht_w.eventually (isOpen_Iio.mem_nhds hR1)).and
    ((ht_K.eventually (isOpen_Iio.mem_nhds hR1)).and
      (ht_θ.eventually (isOpen_Iio.mem_nhds fs.theta0_pos)))
  obtain ⟨r_s, hr_s_pos, hr_s⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let σ_b : ℝ := min (min fs.σ₀ fs.σ₂) 1
  have hσ_b_pos : 0 < σ_b := lt_min (lt_min fs.σ₀_pos fs.σ₂_pos) zero_lt_one
  refine ⟨min σ_b (r_s / 2), lt_min hσ_b_pos (half_pos hr_s_pos), fun σ hσ hle => ?_⟩
  have hσ_pos : 0 < σ := fs.σ_pos_of_mem_SigmaPrime hσ
  have hle_rs : σ ≤ r_s / 2 := hle.trans (min_le_right _ _)
  have hmem_ball : σ ∈ Metric.ball (0 : ℝ) r_s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ_pos]
    linarith
  obtain ⟨hw, hK, hθ⟩ := hr_s hmem_ball hσ
  exact ⟨hσ, hle.trans (min_le_left _ _), hw.le, hK.le, hθ.le⟩

/-- Arbitrarily small `σ ∈ Σ'` exist (`0 < σ < r` and `small fs σ`), used to pass `σ → 0` in
`c83:thm:3` Step 16. -/
theorem exists_small_lt {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℝ, σ < r ∧ W9.small fs σ := by
  obtain ⟨σ_small, hσ_small_pos, hall⟩ := fs.eventually_small
  let rad : ℝ := min r σ_small
  have hrad : 0 < rad := lt_min hr hσ_small_pos
  obtain ⟨σ, hmem, hdist⟩ := Metric.mem_closure_iff.mp fs.zero_mem_closure_SigmaPrime rad hrad
  have hσ_pos : 0 < σ := fs.σ_pos_of_mem_SigmaPrime hmem
  have hlt_rad : σ < rad := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hσ_pos] at hdist
    exact hdist
  exact ⟨σ, hlt_rad.trans_le (min_le_left _ _),
    hall σ hmem (hlt_rad.le.trans (min_le_right _ _))⟩

/-- Every `familyStanding` admits at least one small parameter `σ ∈ Σ'`. -/
theorem exists_small : ∃ σ : ℝ, W9.small fs σ := by
  obtain ⟨σ, _, hsmall⟩ := fs.exists_small_lt zero_lt_one
  exact ⟨σ, hsmall⟩

end familyStanding

/-! ## 4. Degenerate-case falsity checks -/

section DegenerateCases

theorem not_small_of_notMem {n p q : ℕ} {fs : familyStanding n p q} {σ : ℝ}
    (hnot : σ ∉ fs.SigmaPrime) : ¬ small fs σ :=
  fun h => hnot h.mem_SigmaPrime

theorem not_small_of_nonpos {n p q : ℕ} {fs : familyStanding n p q} {σ : ℝ}
    (hσ : σ ≤ 0) : ¬ small fs σ :=
  fun h => not_lt_of_ge hσ h.σ_pos

theorem not_small_of_gt_one {n p q : ℕ} {fs : familyStanding n p q} {σ : ℝ}
    (hσ : 1 < σ) : ¬ small fs σ :=
  fun h => not_lt_of_ge h.le_one hσ

end DegenerateCases

end Catlin.C83.W9

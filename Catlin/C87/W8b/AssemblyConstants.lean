import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.Strip
import Catlin.C87.W8b.SystemSupply

/-!
# Catlin.C87.W8b.AssemblyConstants

Assembly constants, geometric collar/Theorem-9.1 specifications, and closed-form threshold `s₁`
for Chapter W8b (Catlin 1987, §9, Convention 34.10, blueprint label `c87:aux:W8-assembly-constants`):

* Standalone total formulas:
  - `assemblySetW S η = frontier S.Ω ∩ Metric.closedBall S.z₀ (3 * η)` (`W`),
  - `assemblyOverlapD n C_star c_star = ((16 * C_star + c_star) / c_star) ^ (2 * n)` (`D`),
  - `assemblyConstC l D q C_v = l * D * q * C_v` (`C_l`),
  - `assemblyBoundML L D C_b = L * D * C_b` (`M_L`),
  - `assemblyGainP c_star s = (c_star / 2) * (s ^ 4)⁻¹` (`P(s)`),
  - `assemblyS1 s₀ δ_K C_π c_star C_L`: closed-form largest scale `s₁ ≤ min(s₀, δ_K)` satisfying
    `C_π s₁^4 ≤ c_* / 2` and `s₁^3 ≤ c_* / (2 C_L)`, certified by `isGreatest_assemblyS1`,
  - `assemblyM`, `assemblyAStar`, `assemblyEpsW`, `assemblyCFin` for Theorem 9.2 (`W8b` / `W8c`).
* Upstream `Prop` specifications (decoupling `def-W8b` from unproved `W8a` theorem files):
  - `IsCollarConsts S ρ_π C_π` (Lemma 33.13, `collarDist`),
  - `IsThm91LocalWeight` and `IsThm91Consts` (Theorem 33.29, `thm91`).
* `assemblyConstants S M T K V_s s₀` (`[c87:aux:W8-assembly-constants]`): bundled Convention 34.10
  data, together with constructive `assemblyConstants.ofSpecs` (choosing `η > 0` automatically from
  `IsOpen V_s`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff Topology

namespace Catlin.C87.W8

/-! ## 1. Standalone total formulas of Convention 34.10 and Theorem 9.2 -/

/-- Target boundary neighbourhood `W := bΩ ∩ closedBall z₀ (3η)` of Convention 34.10. -/
def assemblySetW {n : ℕ} (S : Setting n) (η : ℝ) : Set (Cn n) :=
  frontier S.Ω ∩ Metric.closedBall S.z₀ (3 * η)

/-- Whitney overlap bound `D := ((16 C_* + c_*) / c_*)^{2n}` of Convention 34.10. -/
noncomputable def assemblyOverlapD (n : ℕ) (C_star c_star : ℝ) : ℝ :=
  ((16 * C_star + c_star) / c_star) ^ (2 * n)

/-- Cumulative Hessian-loss constant `C_l := l · D · q · C_v` of Convention 34.10. -/
def assemblyConstC (l : ℕ) (D : ℝ) (q : ℕ) (C_v : ℝ) : ℝ :=
  (l : ℝ) * D * (q : ℝ) * C_v

/-- Assembled supremum bound `M_L := L · D · C_b` of Convention 34.10. -/
def assemblyBoundML (L : ℕ) (D C_b : ℝ) : ℝ :=
  (L : ℝ) * D * C_b

/-- Target strip Levi–Hessian gain `P(s) := (c_* / 2) s^{-4}` of Convention 34.10. -/
noncomputable def assemblyGainP (c_star s : ℝ) : ℝ :=
  (c_star / 2) * (s ^ 4)⁻¹

/-- Closed-form largest scale `s₁` satisfying `s₁ ≤ min(s₀, δ_K)`, `C_π s₁^4 ≤ c_* / 2`, and
`s₁^3 ≤ c_* / (2 C_L)` when all five parameters are positive (`0` otherwise). -/
noncomputable def assemblyS1 (s₀ δ_K C_π c_star C_L : ℝ) : ℝ :=
  if 0 < s₀ ∧ 0 < δ_K ∧ 0 < C_π ∧ 0 < c_star ∧ 0 < C_L then
    min (min s₀ δ_K)
      (min ((c_star / (2 * C_π)) ^ ((1 : ℝ) / 4))
           ((c_star / (2 * C_L)) ^ ((1 : ℝ) / 3)))
  else 0

/-- Normalized weight bound `M := max(1, M_L)` of Theorem 34.14 (`thm92Abstract`). -/
def assemblyM (M_L : ℝ) : ℝ :=
  max 1 M_L

/-- Combined exponent `A_* := 6 A_L` of Theorem 34.14 (`thm92Abstract`). -/
noncomputable def assemblyAStar (n q T : ℕ) : ℕ :=
  6 * expALast n q T

/-- Subelliptic weight-gain exponent `ε_w := 2 / A_* = 1 / (3 A_L)` of Theorem 34.14 / 9.2. -/
noncomputable def assemblyEpsW (n q T : ℕ) : ℝ :=
  2 / (assemblyAStar n q T : ℝ)

/-- Final strip gain constant `c_fin := c_* / (32 M)` of Theorem 34.14 / 9.2. -/
noncomputable def assemblyCFin (c_star M_L : ℝ) : ℝ :=
  c_star / (32 * assemblyM M_L)

section StandaloneFormulaAPI

theorem isCompact_assemblySetW {n : ℕ} (S : Setting n) (η : ℝ) :
    IsCompact (assemblySetW S η) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact ⟨isClosed_frontier.inter Metric.isClosed_closedBall,
    (Metric.isBounded_closedBall (x := S.z₀) (r := 3 * η)).subset Set.inter_subset_right⟩

theorem z₀_mem_assemblySetW {n : ℕ} (S : Setting n) {η : ℝ} (hη : 0 ≤ η) :
    S.z₀ ∈ assemblySetW S η :=
  ⟨S.z₀_mem_frontier, Metric.mem_closedBall_self (by linarith)⟩

@[simp] theorem assemblySetW_of_neg {n : ℕ} (S : Setting n) {η : ℝ} (hη : η < 0) :
    assemblySetW S η = ∅ := by
  ext z
  simp only [assemblySetW, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro _ hd
  linarith [dist_nonneg (x := z) (y := S.z₀)]

/-- Exact algebraic match `((2 C_* ρ + c_* ρ / 8) / (c_* ρ / 8))^{2n} = D` for `assembly` Step 6. -/
theorem assemblyOverlapD_eq_cover_ratio (n : ℕ) {C_star c_star ρ : ℝ}
    (hc : c_star ≠ 0) (hρ : ρ ≠ 0) :
    ((2 * C_star * ρ + c_star * ρ / 8) / (c_star * ρ / 8)) ^ (2 * n) =
      assemblyOverlapD n C_star c_star := by
  unfold assemblyOverlapD
  congr 1
  field_simp [hc, hρ]
  ring

theorem one_lt_assemblyOverlapD {n : ℕ} (hn : 1 ≤ n) {C_star c_star : ℝ}
    (hC : 0 < C_star) (hc : 0 < c_star) :
    1 < assemblyOverlapD n C_star c_star := by
  unfold assemblyOverlapD
  have hbase : 1 < (16 * C_star + c_star) / c_star := by
    rw [one_lt_div hc]
    linarith
  exact one_lt_pow₀ hbase (by omega)

theorem one_le_assemblyOverlapD (n : ℕ) {C_star c_star : ℝ}
    (hC : 0 ≤ C_star) (hc : 0 < c_star) :
    1 ≤ assemblyOverlapD n C_star c_star := by
  unfold assemblyOverlapD
  have hbase : 1 ≤ (16 * C_star + c_star) / c_star := by
    rw [one_le_div hc]
    linarith
  exact one_le_pow₀ hbase

theorem assemblyOverlapD_pos (n : ℕ) {C_star c_star : ℝ}
    (hC : 0 ≤ C_star) (hc : 0 < c_star) :
    0 < assemblyOverlapD n C_star c_star :=
  lt_of_lt_of_le zero_lt_one (one_le_assemblyOverlapD n hC hc)

@[simp] theorem assemblyConstC_zero (D : ℝ) (q : ℕ) (C_v : ℝ) :
    assemblyConstC 0 D q C_v = 0 := by
  simp [assemblyConstC]

theorem assemblyConstC_succ (l : ℕ) (D : ℝ) (q : ℕ) (C_v : ℝ) :
    assemblyConstC (l + 1) D q C_v = assemblyConstC l D q C_v + D * (q : ℝ) * C_v := by
  unfold assemblyConstC
  push_cast
  ring

theorem assemblyConstC_mono {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) {D : ℝ} (hD : 0 ≤ D)
    (q : ℕ) {C_v : ℝ} (hCv : 0 ≤ C_v) :
    assemblyConstC l₁ D q C_v ≤ assemblyConstC l₂ D q C_v := by
  unfold assemblyConstC
  have hlR : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl
  have hprod : 0 ≤ D * (q : ℝ) * C_v :=
    mul_nonneg (mul_nonneg hD (Nat.cast_nonneg q)) hCv
  nlinarith

theorem assemblyConstC_pos {l : ℕ} (hl : 1 ≤ l) {D : ℝ} (hD : 0 < D)
    {q : ℕ} (hq : 1 ≤ q) {C_v : ℝ} (hCv : 0 < C_v) :
    0 < assemblyConstC l D q C_v := by
  unfold assemblyConstC
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  exact mul_pos (mul_pos (mul_pos hl_pos hD) hq_pos) hCv

theorem assemblyGainP_pos {c_star s : ℝ} (hc : 0 < c_star) (hs : 0 < s) :
    0 < assemblyGainP c_star s :=
  mul_pos (half_pos hc) (inv_pos.mpr (pow_pos hs 4))

theorem assemblyGainP_anti {c_star ρ s : ℝ} (hc : 0 ≤ c_star)
    (hρ : 0 < ρ) (hle : ρ ≤ s) :
    assemblyGainP c_star s ≤ assemblyGainP c_star ρ := by
  unfold assemblyGainP
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact inv_anti₀ (pow_pos hρ 4) (pow_le_pow_left₀ hρ.le hle 4)

theorem assemblyGainP_eq_rpow {c_star s : ℝ} (hs : 0 < s) :
    assemblyGainP c_star s = (c_star / 2) * s ^ (-4 : ℝ) := by
  unfold assemblyGainP
  congr 1
  have h4 : (-4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_neg hs.le, Real.rpow_natCast]

theorem assemblyS1_of_pos {s₀ δ_K C_π c_star C_L : ℝ}
    (hs₀ : 0 < s₀) (hδ : 0 < δ_K) (hCπ : 0 < C_π) (hc : 0 < c_star) (hCL : 0 < C_L) :
    assemblyS1 s₀ δ_K C_π c_star C_L =
      min (min s₀ δ_K)
        (min ((c_star / (2 * C_π)) ^ ((1 : ℝ) / 4))
             ((c_star / (2 * C_L)) ^ ((1 : ℝ) / 3))) := by
  have hcond : 0 < s₀ ∧ 0 < δ_K ∧ 0 < C_π ∧ 0 < c_star ∧ 0 < C_L :=
    ⟨hs₀, hδ, hCπ, hc, hCL⟩
  simp [assemblyS1, hcond]

theorem assemblyS1_pos {s₀ δ_K C_π c_star C_L : ℝ}
    (hs₀ : 0 < s₀) (hδ : 0 < δ_K) (hCπ : 0 < C_π) (hc : 0 < c_star) (hCL : 0 < C_L) :
    0 < assemblyS1 s₀ δ_K C_π c_star C_L := by
  rw [assemblyS1_of_pos hs₀ hδ hCπ hc hCL]
  have h1 : 0 < (c_star / (2 * C_π)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (div_pos hc (mul_pos zero_lt_two hCπ)) _
  have h2 : 0 < (c_star / (2 * C_L)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (div_pos hc (mul_pos zero_lt_two hCL)) _
  exact lt_min (lt_min hs₀ hδ) (lt_min h1 h2)

/-- `assemblyS1` is the largest real number `≤ min(s₀, δ_K)` satisfying `C_π s₁^4 ≤ c_* / 2` and
`s₁^3 ≤ c_* / (2 C_L)` (certifying Convention 34.10's ``largest number'' characterization). -/
theorem isGreatest_assemblyS1 {s₀ δ_K C_π c_star C_L : ℝ}
    (hs₀ : 0 < s₀) (hδ : 0 < δ_K) (hCπ : 0 < C_π) (hc : 0 < c_star) (hCL : 0 < C_L) :
    IsGreatest
      {x : ℝ | 0 ≤ x ∧ x ≤ min s₀ δ_K ∧ C_π * x ^ 4 ≤ c_star / 2 ∧ x ^ 3 ≤ c_star / (2 * C_L)}
      (assemblyS1 s₀ δ_K C_π c_star C_L) := by
  let s₁ := assemblyS1 s₀ δ_K C_π c_star C_L
  have hs₁_pos : 0 < s₁ := assemblyS1_pos hs₀ hδ hCπ hc hCL
  have hs₁_eq : s₁ =
      min (min s₀ δ_K)
        (min ((c_star / (2 * C_π)) ^ ((1 : ℝ) / 4))
             ((c_star / (2 * C_L)) ^ ((1 : ℝ) / 3))) :=
    assemblyS1_of_pos hs₀ hδ hCπ hc hCL
  have haπ_pos : 0 < c_star / (2 * C_π) := div_pos hc (mul_pos zero_lt_two hCπ)
  have haL_pos : 0 < c_star / (2 * C_L) := div_pos hc (mul_pos zero_lt_two hCL)
  change IsGreatest _ s₁
  refine ⟨⟨hs₁_pos.le, ?_, ?_, ?_⟩, ?_⟩
  · rw [hs₁_eq]
    exact min_le_left _ _
  · have hle_rpow : s₁ ≤ (c_star / (2 * C_π)) ^ ((1 : ℝ) / 4) := by
      rw [hs₁_eq]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hpow4 : s₁ ^ 4 ≤ c_star / (2 * C_π) := by
      calc s₁ ^ 4
          ≤ ((c_star / (2 * C_π)) ^ ((1 : ℝ) / 4)) ^ 4 :=
            pow_le_pow_left₀ hs₁_pos.le hle_rpow 4
        _ = (c_star / (2 * C_π)) ^ (((1 : ℝ) / 4) * ((4 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul haπ_pos.le]
        _ = c_star / (2 * C_π) := by
            have hexp : ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 := by norm_num
            rw [hexp, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hpow4 hCπ.le
    have hrhs : C_π * (c_star / (2 * C_π)) = c_star / 2 := by
      have hne : C_π ≠ 0 := hCπ.ne'
      field_simp [hne]
    rwa [hrhs] at hmul
  · have hle_rpow : s₁ ≤ (c_star / (2 * C_L)) ^ ((1 : ℝ) / 3) := by
      rw [hs₁_eq]
      exact (min_le_right _ _).trans (min_le_right _ _)
    calc s₁ ^ 3
        ≤ ((c_star / (2 * C_L)) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ hs₁_pos.le hle_rpow 3
      _ = (c_star / (2 * C_L)) ^ (((1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul haL_pos.le]
      _ = c_star / (2 * C_L) := by
          have hexp : ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 := by norm_num
          rw [hexp, Real.rpow_one]
  · rintro x ⟨hx_nn, hx_min, hx_π, hx_L⟩
    rw [hs₁_eq]
    refine le_min hx_min (le_min ?_ ?_)
    · have hx4 : x ^ 4 ≤ c_star / (2 * C_π) := by
        have hdiv : x ^ 4 ≤ (c_star / 2) / C_π := (le_div_iff₀' hCπ).mpr hx_π
        rwa [div_div] at hdiv
      have hr : (x ^ 4) ^ ((1 : ℝ) / 4) ≤ (c_star / (2 * C_π)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (pow_nonneg hx_nn 4) hx4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hlhs : (x ^ 4) ^ ((1 : ℝ) / 4) = x := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_nn]
        have hexp : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      rwa [hlhs] at hr
    · have hr : (x ^ 3) ^ ((1 : ℝ) / 3) ≤ (c_star / (2 * C_L)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (pow_nonneg hx_nn 3) hx_L (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hlhs : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
        rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_nn]
        have hexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      rwa [hlhs] at hr

theorem one_le_assemblyM (M_L : ℝ) : 1 ≤ assemblyM M_L :=
  le_max_left 1 M_L

theorem assemblyM_pos (M_L : ℝ) : 0 < assemblyM M_L :=
  lt_of_lt_of_le zero_lt_one (one_le_assemblyM M_L)

theorem le_assemblyM (M_L : ℝ) : M_L ≤ assemblyM M_L :=
  le_max_right 1 M_L

theorem six_le_assemblyAStar {n q T : ℕ} (hT : 1 ≤ T) :
    6 ≤ assemblyAStar n q T := by
  have h1 := one_le_expALast (n := n) (q := q) hT
  unfold assemblyAStar
  omega

theorem assemblyEpsW_pos {n q T : ℕ} (hT : 1 ≤ T) :
    0 < assemblyEpsW n q T := by
  unfold assemblyEpsW
  have h6 : (0 : ℝ) < (assemblyAStar n q T : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 6) (six_le_assemblyAStar (n := n) (q := q) hT))
  exact div_pos zero_lt_two h6

theorem assemblyEpsW_eq_inv_three_expALast (n q T : ℕ) :
    assemblyEpsW n q T = (3 * (expALast n q T : ℝ))⁻¹ := by
  unfold assemblyEpsW assemblyAStar
  push_cast
  ring

theorem assemblyCFin_pos {c_star : ℝ} (hc : 0 < c_star) (M_L : ℝ) :
    0 < assemblyCFin c_star M_L :=
  div_pos hc (mul_pos (by norm_num) (assemblyM_pos M_L))

end StandaloneFormulaAPI

/-! ## 2. Upstream specifications: `IsCollarConsts` (Lemma 33.13) and `IsThm91Consts` (Thm 9.1) -/

/-- Specification of collar-projection constants `(ρ_π, C_π)` from Lemma 33.13 (`collarDist`):
`ρ_π ∈ (0, 1]`, `1 ≤ C_π`, `closedBall z₀ (4 ρ_π) ⊆ U₀`, and for every
`z ∈ closure Ω ∩ ball z₀ ρ_π`, `π(z) ∈ frontier Ω ∩ ball z₀ (3 ρ_π)` and
`‖z - π(z)‖ ≤ C_π |r(z)|`. -/
structure IsCollarConsts {n : ℕ} (S : Setting n) (ρ_π C_π : ℝ) : Prop where
  ρ_π_pos : 0 < ρ_π
  ρ_π_le_one : ρ_π ≤ 1
  one_le_C_π : 1 ≤ C_π
  closedBall_four_sub_U₀ : Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀
  pi_mem_frontier_inter_ball :
    ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
      S.pi z ∈ frontier S.Ω ∩ Metric.ball S.z₀ (3 * ρ_π)
  norm_sub_pi_le :
    ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
      ‖z - S.pi z‖ ≤ C_π * |S.r z|

namespace IsCollarConsts

variable {n : ℕ} {S : Setting n} {ρ_π C_π : ℝ}

theorem C_π_pos (h : IsCollarConsts S ρ_π C_π) : 0 < C_π :=
  lt_of_lt_of_le zero_lt_one h.one_le_C_π

theorem ball_sub_U₀ (h : IsCollarConsts S ρ_π C_π) :
    Metric.ball S.z₀ ρ_π ⊆ S.U₀ := by
  intro z hz
  apply h.closedBall_four_sub_U₀
  rw [Metric.mem_closedBall]
  rw [Metric.mem_ball] at hz
  linarith [h.ρ_π_pos]

end IsCollarConsts

/-- Conclusions `(i)`–`(v)` of Theorem 33.29 (`thm91`) for a smooth function `lam : ℂⁿ → ℝ` on an
open set `O ⊇ closure Ω ∩ U₀` associated to `(a, δ, P)` and constants `(ρ_π, C_b, C_v, C_*, c_*)`. -/
structure IsThm91LocalWeight {n : ℕ} (S : Setting n) (M : MetricData S)
    (ρ_π C_b C_v C_star c_star : ℝ) (a : Cn n) (δ : ℝ) (P : Set (Cn n))
    (O : Set (Cn n)) (lam : Cn n → ℝ) : Prop where
  isOpen_O : IsOpen O
  closure_inter_sub_O : closure S.Ω ∩ S.U₀ ⊆ O
  smooth_lam : ContDiffOn ℝ ∞ lam O
  /-- `(i)` Support confinement inside `Z_lam ⊆ ball a (C_* δ)`. -/
  cl_i : ∃ (Z_lam O₀ : Set (Cn n)),
    IsCompact Z_lam ∧
    Z_lam ⊆ Metric.ball a (C_star * δ) ∧
    IsOpen O₀ ∧
    O₀ ⊆ O ∧
    ((closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀) ∧
    (∀ z ∈ O₀, lam z = 0)
  /-- `(ii)` Uniform range `0 ≤ λ ≤ C_b` on `closure Ω ∩ U₀`. -/
  cl_ii : ∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ lam z ∧ lam z ≤ C_b
  /-- `(iii)` Nonnegativity-or-drop alternative on the collar strip `-δ^5 ≤ r(z) ≤ 0`. -/
  cl_iii : ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
    -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → ¬ M.HqGe lam z 0 → S.pi z ∈ P
  /-- `(iv)` Gain-or-drop alternative on `ball a (c_* δ)` along `-δ^5 ≤ r(z) ≤ 0`. -/
  cl_iv : ∀ z ∈ closure S.Ω ∩ Metric.ball a (c_star * δ),
    -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → ¬ M.HqGe lam z (c_star * (δ ^ 4)⁻¹) → S.pi z ∈ P
  /-- `(v)` Global lower Hessian bound `Hλ(z)(s, s) ≥ -C_v δ^{-5} ‖s‖_z²` on `closure Ω ∩ U₀`. -/
  cl_v : ∀ z ∈ closure S.Ω ∩ S.U₀, ∀ v : Cn n,
    -C_v * (δ ^ 5)⁻¹ * M.normSq z v ≤ hessianDiag lam z v

/-- Specification of the Theorem 9.1 constant package `(C_b, C_v, C_*, c_*, δ_K)` for class `K`
relative to `(S, M, ρ_π)`. -/
structure IsThm91Consts {n : ℕ} (S : Setting n) (M : MetricData S) (K : LWClass)
    (ρ_π C_b C_v C_star c_star δ_K : ℝ) : Prop where
  one_le_C_b : 1 ≤ C_b
  one_le_C_v : 1 ≤ C_v
  one_le_C_star : 1 ≤ C_star
  c_star_pos : 0 < c_star
  c_star_le_one : c_star ≤ 1
  δ_K_pos : 0 < δ_K
  δ_K_le_one : δ_K ≤ 1
  exists_weight :
    ∀ {a : Cn n}, a ∈ frontier S.Ω ∩ Metric.ball S.z₀ (ρ_π / 2) →
    ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ_K →
    ∀ {P : Set (Cn n)}, P ⊆ frontier S.Ω →
    LWData S K a δ P →
      ∃ (O : Set (Cn n)) (lam : Cn n → ℝ),
        IsThm91LocalWeight S M ρ_π C_b C_v C_star c_star a δ P O lam

namespace IsThm91Consts

variable {n : ℕ} {S : Setting n} {M : MetricData S} {K : LWClass}
  {ρ_π C_b C_v C_star c_star δ_K : ℝ}

theorem C_b_pos (h : IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K) : 0 < C_b :=
  lt_of_lt_of_le zero_lt_one h.one_le_C_b

theorem C_v_pos (h : IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K) : 0 < C_v :=
  lt_of_lt_of_le zero_lt_one h.one_le_C_v

theorem C_star_pos (h : IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K) : 0 < C_star :=
  lt_of_lt_of_le zero_lt_one h.one_le_C_star

end IsThm91Consts

/-! ## 3. Primary convention `Catlin.C87.W8.assemblyConstants` (`c87:aux:W8-assembly-constants`) -/

/-- [c87:aux:W8-assembly-constants] Bundled assembly constants and standing hypotheses of
Convention 34.10: a system supply of class `K` on `V_s` with threshold `s₀ ∈ (0, 1)`, collar
constants `(ρ_π, C_π)` satisfying `IsCollarConsts`, Theorem 9.1 constants
`(C_b, C_v, C_*, c_*, δ_K)` satisfying `IsThm91Consts`, and radius `η > 0` with
`η ≤ ρ_π / 8` and `ball z₀ (4 η) ⊆ V_s`, determining `W`, `D`, `C_l`, `M_L`, `P(s)`, and `s₁`
(Convention 34.10, Catlin 1987, §9). -/
structure assemblyConstants {n : ℕ} (S : Setting n) (M : MetricData S) (T : ℕ)
    (K : LWClass) (V_s : Set (Cn n)) (s₀ : ℝ) where
  /-- Underlying system supply of class `K` on `V_s` with base threshold `s₀`. -/
  sysSupply : SystemSupply S T K V_s s₀
  /-- Collar radius `ρ_π ∈ (0, 1]` from Lemma 33.13. -/
  ρ_π : ℝ
  /-- Collar Lipschitz constant `C_π ≥ 1` from Lemma 33.13. -/
  C_π : ℝ
  /-- Verification that `(ρ_π, C_π)` satisfy Lemma 33.13 (`collarDist`). -/
  collar : IsCollarConsts S ρ_π C_π
  /-- Local-weight upper bound `C_b ≥ 1` from Theorem 9.1. -/
  C_b : ℝ
  /-- Local-weight Hessian loss constant `C_v ≥ 1` from Theorem 9.1. -/
  C_v : ℝ
  /-- Support radius factor `C_* ≥ 1` from Theorem 9.1. -/
  C_star : ℝ
  /-- Good-ball and gain constant `c_* ∈ (0, 1]` from Theorem 9.1. -/
  c_star : ℝ
  /-- Scale threshold `δ_K ∈ (0, 1]` from Theorem 9.1. -/
  δ_K : ℝ
  /-- Verification that `(C_b, C_v, C_*, c_*, δ_K)` satisfy Theorem 9.1 for `(S, M, K, ρ_π)`. -/
  thm91Consts : IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K
  /-- Ball radius `η > 0` fixing `U = B_η(z₀)` and `W = bΩ ∩ closedBall z₀ (3η)`. -/
  η : ℝ
  /-- Positivity `0 < η`. -/
  η_pos : 0 < η
  /-- Upper bound `η ≤ ρ_π / 8`. -/
  η_le : η ≤ ρ_π / 8
  /-- Containment `ball z₀ (4η) ⊆ V_s`. -/
  ball_four_η_sub_V_s : Metric.ball S.z₀ (4 * η) ⊆ V_s

/-! ## 4. Constructive `η` choice and derived API for `assemblyConstants` -/

/-- Existence of `η > 0` with `η ≤ ρ_π / 8` and `ball z₀ (4η) ⊆ V_s` whenever `0 < ρ_π`, `V_s` is
open, and `z₀ ∈ V_s` (discharging Step 2 of `c87:thm:9.2`). -/
theorem exists_assembly_eta {n : ℕ} (S : Setting n) {V_s : Set (Cn n)}
    (hV_open : IsOpen V_s) (hz₀ : S.z₀ ∈ V_s) {ρ_π : ℝ} (hρ : 0 < ρ_π) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ_π / 8 ∧ Metric.ball S.z₀ (4 * η) ⊆ V_s := by
  obtain ⟨r_V, hr_pos, hball⟩ := Metric.isOpen_iff.mp hV_open S.z₀ hz₀
  refine ⟨min (ρ_π / 8) (r_V / 8), lt_min (by linarith) (by linarith), min_le_left _ _, ?_⟩
  intro z hz
  apply hball
  rw [Metric.mem_ball] at hz ⊢
  have hle : min (ρ_π / 8) (r_V / 8) ≤ r_V / 8 := min_le_right _ _
  linarith

namespace assemblyConstants

variable {n : ℕ} {S : Setting n} {M : MetricData S} {T : ℕ}
  {K : LWClass} {V_s : Set (Cn n)} {s₀ : ℝ}

/-- Construct `assemblyConstants` directly from a `SystemSupply`, `IsCollarConsts`, and
`IsThm91Consts` by choosing `η > 0` automatically from `IsOpen V_s` (`thm92` Step 2). -/
noncomputable def ofSpecs (sup : SystemSupply S T K V_s s₀)
    {ρ_π C_π : ℝ} (hcol : IsCollarConsts S ρ_π C_π)
    {C_b C_v C_star c_star δ_K : ℝ}
    (hthm91 : IsThm91Consts S M K ρ_π C_b C_v C_star c_star δ_K) :
    assemblyConstants S M T K V_s s₀ :=
  let hη := exists_assembly_eta S sup.isOpen_V_s sup.z₀_mem_V_s hcol.ρ_π_pos
  { sysSupply := sup
    ρ_π := ρ_π
    C_π := C_π
    collar := hcol
    C_b := C_b
    C_v := C_v
    C_star := C_star
    c_star := c_star
    δ_K := δ_K
    thm91Consts := hthm91
    η := Classical.choose hη
    η_pos := (Classical.choose_spec hη).1
    η_le := (Classical.choose_spec hη).2.1
    ball_four_η_sub_V_s := (Classical.choose_spec hη).2.2 }

/-- Top-list cardinality `L := |Γ'_d(T)|` (`= G`). -/
noncomputable def L (_ : assemblyConstants S M T K V_s s₀) : ℕ :=
  topCountL n S.q T

/-- Target boundary compact set `W := bΩ ∩ closedBall z₀ (3η)`. -/
def W (ac : assemblyConstants S M T K V_s s₀) : Set (Cn n) :=
  assemblySetW S ac.η

/-- Target open ball `U := ball z₀ η` of Theorem 34.14 / Theorem 9.2. -/
def U (ac : assemblyConstants S M T K V_s s₀) : Set (Cn n) :=
  Metric.ball S.z₀ ac.η

/-- Overlap bound `D := ((16 C_* + c_*) / c_*)^{2n}`. -/
noncomputable def D (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyOverlapD n ac.C_star ac.c_star

/-- Level-`l` Hessian loss constant `C_l := l · D · q · C_v`. -/
noncomputable def C_l (ac : assemblyConstants S M T K V_s s₀) (l : ℕ) : ℝ :=
  assemblyConstC l ac.D S.q ac.C_v

/-- Top-level Hessian loss constant `C_L := L · D · q · C_v`. -/
noncomputable def C_L (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  ac.C_l ac.L

/-- Assembled supremum bound `M_L := L · D · C_b`. -/
noncomputable def M_L (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyBoundML ac.L ac.D ac.C_b

/-- Target strip gain `P(s) := (c_* / 2) s^{-4}`. -/
noncomputable def P (ac : assemblyConstants S M T K V_s s₀) (s : ℝ) : ℝ :=
  assemblyGainP ac.c_star s

/-- Largest assembly scale `s₁ ∈ (0, s₀]` of Convention 34.10. -/
noncomputable def s₁ (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyS1 s₀ ac.δ_K ac.C_π ac.c_star ac.C_L

/-- Level-`l` scale `ρ_l(s) := δ_s(Θ_l^+) = s^{A_l}` on `ac`. -/
noncomputable def rho (_ : assemblyConstants S M T K V_s s₀) (l : ℕ) (s : ℝ) : ℝ :=
  rhoScale n S.q T s l

/-- Terminal scale `ρ_L(s) := δ_s(Θ_L^+) = s^{A_L}` on `ac`. -/
noncomputable def rho_L (_ : assemblyConstants S M T K V_s s₀) (s : ℝ) : ℝ :=
  rhoLast n S.q T s

/-- Normalized bound `M := max(1, M_L)` of Theorem 34.14. -/
noncomputable def normM (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyM ac.M_L

/-- Exponent `A_* := 6 A_L` of Theorem 34.14. -/
noncomputable def A_star (_ : assemblyConstants S M T K V_s s₀) : ℕ :=
  assemblyAStar n S.q T

/-- Gain exponent `ε_w := 2 / A_*` of Theorem 34.14 / Theorem 9.2. -/
noncomputable def eps_w (_ : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyEpsW n S.q T

/-- Gain constant `c_fin := c_* / (32 M)` of Theorem 34.14 / Theorem 9.2. -/
noncomputable def c_fin (ac : assemblyConstants S M T K V_s s₀) : ℝ :=
  assemblyCFin ac.c_star ac.M_L

section DerivedProperties

variable (ac : assemblyConstants S M T K V_s s₀)

theorem one_le_L : 1 ≤ ac.L :=
  ac.sysSupply.one_le_G

theorem L_pos : 0 < ac.L :=
  ac.one_le_L

theorem isCompact_W : IsCompact ac.W :=
  isCompact_assemblySetW S ac.η

theorem z₀_mem_W : S.z₀ ∈ ac.W :=
  z₀_mem_assemblySetW S ac.η_pos.le

theorem z₀_mem_U : S.z₀ ∈ ac.U :=
  Metric.mem_ball_self ac.η_pos

theorem isOpen_U : IsOpen ac.U :=
  Metric.isOpen_ball

theorem three_η_lt_half_ρ_π : 3 * ac.η < ac.ρ_π / 2 := by
  linarith [ac.η_pos, ac.η_le]

theorem W_sub_ball_four_η : ac.W ⊆ Metric.ball S.z₀ (4 * ac.η) := by
  intro z ⟨_, hz⟩
  rw [Metric.mem_closedBall] at hz
  rw [Metric.mem_ball]
  linarith [ac.η_pos]

theorem W_sub_V_s : ac.W ⊆ V_s :=
  ac.W_sub_ball_four_η.trans ac.ball_four_η_sub_V_s

theorem W_sub_frontier_inter_V_s : ac.W ⊆ frontier S.Ω ∩ V_s :=
  fun _ hz => ⟨hz.1, ac.W_sub_V_s hz⟩

theorem W_sub_frontier_inter_half_collar :
    ac.W ⊆ frontier S.Ω ∩ Metric.ball S.z₀ (ac.ρ_π / 2) := by
  intro z ⟨hzf, hzb⟩
  refine ⟨hzf, ?_⟩
  rw [Metric.mem_closedBall] at hzb
  rw [Metric.mem_ball]
  linarith [ac.three_η_lt_half_ρ_π]

theorem U_sub_ball_ρ_π : ac.U ⊆ Metric.ball S.z₀ ac.ρ_π := by
  intro z hz
  change z ∈ Metric.ball S.z₀ ac.η at hz
  rw [Metric.mem_ball] at hz ⊢
  linarith [ac.η_le, ac.collar.ρ_π_pos]

theorem U_sub_U₀ : ac.U ⊆ S.U₀ :=
  ac.U_sub_ball_ρ_π.trans ac.collar.ball_sub_U₀

theorem U_sub_V_s : ac.U ⊆ V_s := by
  refine (Metric.ball_subset_ball ?_).trans ac.ball_four_η_sub_V_s
  linarith [ac.η_pos]

theorem one_lt_D : 1 < ac.D :=
  one_lt_assemblyOverlapD S.one_le_n ac.thm91Consts.C_star_pos ac.thm91Consts.c_star_pos

theorem D_pos : 0 < ac.D :=
  lt_trans zero_lt_one ac.one_lt_D

theorem C_l_nonneg (l : ℕ) : 0 ≤ ac.C_l l := by
  unfold C_l assemblyConstC
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg l) ac.D_pos.le) (Nat.cast_nonneg S.q))
    ac.thm91Consts.C_v_pos.le

theorem C_l_pos {l : ℕ} (hl : 1 ≤ l) : 0 < ac.C_l l :=
  assemblyConstC_pos hl ac.D_pos S.hq_pos ac.thm91Consts.C_v_pos

theorem C_l_mono {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) : ac.C_l l₁ ≤ ac.C_l l₂ :=
  assemblyConstC_mono hl ac.D_pos.le S.q ac.thm91Consts.C_v_pos.le

theorem C_L_pos : 0 < ac.C_L :=
  ac.C_l_pos ac.one_le_L

theorem M_L_pos : 0 < ac.M_L := by
  unfold M_L assemblyBoundML
  have hL : (0 : ℝ) < (ac.L : ℝ) := by exact_mod_cast ac.L_pos
  exact mul_pos (mul_pos hL ac.D_pos) ac.thm91Consts.C_b_pos

theorem s₁_pos : 0 < ac.s₁ :=
  assemblyS1_pos ac.sysSupply.s₀_pos ac.thm91Consts.δ_K_pos ac.collar.C_π_pos
    ac.thm91Consts.c_star_pos ac.C_L_pos

theorem isGreatest_s₁ :
    IsGreatest
      {x : ℝ | 0 ≤ x ∧ x ≤ min s₀ ac.δ_K ∧
        ac.C_π * x ^ 4 ≤ ac.c_star / 2 ∧ x ^ 3 ≤ ac.c_star / (2 * ac.C_L)}
      ac.s₁ :=
  isGreatest_assemblyS1 ac.sysSupply.s₀_pos ac.thm91Consts.δ_K_pos ac.collar.C_π_pos
    ac.thm91Consts.c_star_pos ac.C_L_pos

theorem s₁_le_min : ac.s₁ ≤ min s₀ ac.δ_K :=
  ac.isGreatest_s₁.1.2.1

theorem s₁_le_s₀ : ac.s₁ ≤ s₀ :=
  ac.s₁_le_min.trans (min_le_left _ _)

theorem s₁_le_δ_K : ac.s₁ ≤ ac.δ_K :=
  ac.s₁_le_min.trans (min_le_right _ _)

theorem s₁_lt_one : ac.s₁ < 1 :=
  ac.s₁_le_s₀.trans_lt ac.sysSupply.s₀_lt_one

theorem s₁_mem_Ioc : ac.s₁ ∈ Set.Ioc 0 s₀ :=
  ⟨ac.s₁_pos, ac.s₁_le_s₀⟩

theorem C_π_mul_s₁_pow_four_le : ac.C_π * ac.s₁ ^ 4 ≤ ac.c_star / 2 :=
  ac.isGreatest_s₁.1.2.2.1

theorem s₁_pow_three_le : ac.s₁ ^ 3 ≤ ac.c_star / (2 * ac.C_L) :=
  ac.isGreatest_s₁.1.2.2.2

/-- For any `s ∈ (0, s₁]`, `s ∈ (0, s₀]` and `s ≤ δ_K`. -/
theorem mem_Ioc_s₀_of_le_s₁ {s : ℝ} (hs : s ∈ Set.Ioc 0 ac.s₁) :
    s ∈ Set.Ioc 0 s₀ :=
  ⟨hs.1, hs.2.trans ac.s₁_le_s₀⟩

/-- Key collar-step inequality `C_π ρ^5 + (3/8) c_* ρ < c_* ρ` for `0 < ρ ≤ s₁`
(`assembly` Step 10). -/
theorem collar_step_lt {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ac.s₁) :
    ac.C_π * ρ ^ 5 + (3 / 8 : ℝ) * ac.c_star * ρ < ac.c_star * ρ := by
  have h4 : ac.C_π * ρ ^ 4 ≤ ac.c_star / 2 := by
    calc ac.C_π * ρ ^ 4
        ≤ ac.C_π * ac.s₁ ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_le 4) ac.collar.C_π_pos.le
      _ ≤ ac.c_star / 2 := ac.C_π_mul_s₁_pow_four_le
  have h5 : ac.C_π * ρ ^ 5 ≤ (ac.c_star / 2) * ρ := by
    have heq : ac.C_π * ρ ^ 5 = (ac.C_π * ρ ^ 4) * ρ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h4 hρ_pos.le
  have hc_pos : 0 < ac.c_star * ρ := mul_pos ac.thm91Consts.c_star_pos hρ_pos
  linarith

end DerivedProperties

end assemblyConstants

end Catlin.C87.W8

import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.Strip
import Catlin.C87.W8a.LWData
import Catlin.C87.W8a.BallLemma
import Catlin.C87.W8a.Support
import Catlin.C87.W8a.GlobalBound
import Catlin.C87.W8a.GoodRegion
import Catlin.C87.W8a.HolChain
import Catlin.C87.W8a.CfTransfer
import Catlin.C87.W8a.HqElementary
import Catlin.C87.W8a.TaylorBounds
import Catlin.C87.W8a.RealChain
import Catlin.Cited.HolomorphicInverseFunction

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87

section Thm91Helpers

private lemma isCompact_closedPolydiscR (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closedPolydiscR n R) := by
  have hsub : closedPolydiscR n R ⊆ Metric.closedBall (0 : Cn n) (Real.sqrt n * R) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnn : 0 ≤ Real.sqrt n * R := mul_nonneg (Real.sqrt_nonneg n) hR
    rw [← sq_le_sq₀ (norm_nonneg w) hnn]
    calc
      ‖w‖ ^ 2 = ∑ j : Fin n, ‖w j‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ ≤ ∑ _j : Fin n, R ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw j) 2
      _ = (n : ℝ) * R ^ 2 := by simp
      _ = (Real.sqrt n * R) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (isCompact_closedBall (0 : Cn n) (Real.sqrt n * R)).of_isClosed_subset
    (isClosed_closedPolydiscR R) hsub

private lemma hessianDiag_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℝ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) (s : Cn n) :
    W8.hessianDiag f z s = W8.hessianDiag g z s := by
  obtain ⟨U, hfg, hU, hzU⟩ := eventually_nhds_iff.mp h
  have hlevi : leviAt (cplx f) z s s = leviAt (cplx g) z s s := by
    simp only [leviAt_def]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hdzbar : dzbar k (cplx f) =ᶠ[nhds z] dzbar k (cplx g) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun y hy => ?_⟩
      have hfc : cplx f =ᶠ[nhds y] cplx g :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hy, fun w hw => by simp [cplx, hfg w hw]⟩
      exact dzbar_congr_of_eventuallyEq hfc k
    rw [dz_congr_of_eventuallyEq hdzbar j]
  exact congrArg Complex.re hlevi

private lemma hessianDiag_zero_of_eventuallyEq_zero {n : ℕ} {f : Cn n → ℝ} {z : Cn n}
    (h : f =ᶠ[nhds z] (0 : Cn n → ℝ)) (s : Cn n) :
    W8.hessianDiag f z s = 0 := by
  rw [hessianDiag_congr_of_eventuallyEq h s]
  have hdzbar : ∀ k : Fin n, dzbar k (cplx (0 : Cn n → ℝ)) = 0 := by
    intro k
    funext y
    change dzbar k (fun _ => (0 : ℂ)) y = 0
    exact dzbar_const k 0 y
  have hdz0 : ∀ j : Fin n, dz j (0 : Cn n → ℂ) z = 0 := fun j => dz_const j 0 z
  simp [W8.hessianDiag, leviAt_def, hdzbar, hdz0]

private lemma rpow_bound_of_le_inv {δ M A B α : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδ_rpow : δ ^ ((1 : ℝ) / 4) ≤ (M + 1)⁻¹)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 < B) (hα : 1 / 4 ≤ α) (hAB : A / B ≤ M) :
    A * δ ^ α ≤ B := by
  have hM1_pos : 0 < M + 1 := by linarith
  have hpow_le : δ ^ α ≤ δ ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le hα
  have hAM : A ≤ (M + 1) * B := by
    have h1 : A / B ≤ M + 1 := hAB.trans (by linarith)
    exact (div_le_iff₀ hB).mp h1
  calc
    A * δ ^ α ≤ A * δ ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hpow_le hA
    _ ≤ A * (M + 1)⁻¹ := mul_le_mul_of_nonneg_left hδ_rpow hA
    _ ≤ ((M + 1) * B) * (M + 1)⁻¹ := mul_le_mul_of_nonneg_right hAM (inv_nonneg.mpr hM1_pos.le)
    _ = B := by field_simp [hM1_pos.ne']

private lemma matrixToCLM_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    matrixToCLM (X * Y) = (matrixToCLM X).comp (matrixToCLM Y) := by
  rw [← matrixToCLM_clmMatrix ((matrixToCLM X).comp (matrixToCLM Y)), clmMatrix_comp,
    clmMatrix_matrixToCLM, clmMatrix_matrixToCLM]

private lemma matrixToCLM_one {n : ℕ} :
    matrixToCLM (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Cn n) := by
  rw [← clmMatrix_id n, matrixToCLM_clmMatrix]

private lemma matrixToCLM_inv_mul_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : A.det ≠ 0) (t : Cn n) :
    matrixToCLM A⁻¹ (matrixToCLM A t) = t := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  rw [← ContinuousLinearMap.comp_apply, ← matrixToCLM_mul, Matrix.nonsing_inv_mul A hunit,
    matrixToCLM_one, ContinuousLinearMap.id_apply]

private lemma injective_matrixToCLM_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : A.det ≠ 0) : Function.Injective (matrixToCLM A) := by
  intro x y hxy
  have h := congrArg (matrixToCLM A⁻¹) hxy
  simpa [matrixToCLM_inv_mul_apply hdet] using h

private structure Thm91Consts (n q : ℕ) (K : W8.LWClass) (c_g C_g C_π ρ_π : ℝ) where
  d : ℕ
  C_A : ℝ
  C'_A : ℝ
  C_H : ℝ
  C_L : ℝ
  c₀ : ℝ
  w₀ : ℝ
  C₅ : ℝ
  a₀ : ℝ
  B_g : ℝ
  B_good : ℝ
  a' : ℝ
  B' : ℝ
  C_v : ℝ
  C_b : ℝ
  C_star : ℝ
  C_6 : ℝ
  c_star : ℝ
  δ_K : ℝ
  d_eq : d = W8.topDim n q
  C_A_eq : C_A = (n : ℝ) * K.C_N
  C'_A_eq : C'_A = (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
  C_H_eq : C_H = 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
  C_L_eq : C_L = (d : ℝ) * (2 * (d : ℝ) * K.C_N) ^ (d - 1)
  c₀_eq : c₀ = 1 / (4 * C_L ^ 2)
  w₀_eq : w₀ = 1 / (2 * Real.sqrt d * C_H * C_L)
  C₅_eq : C₅ = 7 * C_H ^ 2
  a₀_eq : a₀ = Real.exp (-2) * c₀ / 4
  B_g_eq : B_g = (n : ℝ) * W8.cutoffCPhi n * K.C_N ^ 2 +
    4 * W8.cutoffCChi * (d : ℝ) * C_H ^ 2 +
    2 * W8.cutoffCChi * Real.sqrt d * C_H +
    (1 / 2 : ℝ) * C₅ ^ 2 + C₅
  B_good_eq : B_good = (n : ℝ) * W8.cutoffCPhi n * K.C_N ^ 2 +
    Real.sqrt d * C_H + (1 / 2 : ℝ) * C₅ ^ 2 +
    Real.sqrt n * K.c_N⁻¹ * C₅
  a'_eq : a' = a₀ * (C_A * K.C_N * C_g)⁻¹ ^ 2
  B'_eq : B' = B_good * (C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2
  C_v_eq : C_v = deriv W8.cutoffH 3 * B_g * (C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 + 1
  C_b_eq : C_b = W8.cutoffH 3 + 1
  C_star_eq : C_star = 2 * C_A
  C_6_eq : C_6 = C'_A * K.c_N⁻¹ * C_π
  c_star_le_1 : c_star ≤ 1
  c_star_le_ball : c_star ≤ 1 / (2 * C'_A)
  c_star_le_slope : c_star ≤ a' * W8.cutoffHStar / 2
  one_le_C_b : 1 ≤ C_b
  one_le_C_v : 1 ≤ C_v
  one_le_C_star : 1 ≤ C_star
  c_star_pos : 0 < c_star
  δ_K_pos : 0 < δ_K
  δ_K_le_one : δ_K ≤ 1
  one_le_C_A : 1 ≤ C_A
  one_le_C'_A : 1 ≤ C'_A
  C'_A_pos : 0 < C'_A
  a₀_pos : 0 < a₀
  a'_pos : 0 < a'
  B'_nonneg : 0 ≤ B'
  B_g_nonneg : 0 ≤ B_g
  B_good_nonneg : 0 ≤ B_good
  C_6_nonneg : 0 ≤ C_6
  scales_ok : ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ_K →
    Real.sqrt n * K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4) ≤ w₀ ∧
    Real.sqrt n * K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4) ≤ 1 ∧
    B_good * δ ^ ((3 : ℝ) / 4) ≤ a₀ ∧
    ((q : ℝ) - 1) * B' * δ ^ ((1 : ℝ) / 4) ≤ a' / 2 ∧
    6 * C_A * C'_A * δ ≤ K.c_N * δ ^ ((1 : ℝ) / 4) ∧
    C_π * δ ^ 4 ≤ C_A ∧
    3 * C_A * δ ^ ((1 : ℝ) / 2) ≤ 1 ∧
    3 * C_A * δ ≤ ρ_π / 2 ∧
    Real.sqrt d * C_H * C_6 * δ ^ ((11 : ℝ) / 4) ≤ 1 / 4 ∧
    4 * Real.sqrt d * K.c_D * δ ^ 2 ≤ 1 ∧
    C_H * C_6 * δ ^ ((3 : ℝ) / 4) ≤ 1 / 4

private lemma exists_thm91Consts {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (K : W8.LWClass)
    {c_g C_g C_π ρ_π : ℝ} (hc_g_pos : 0 < c_g) (hC_g : 1 ≤ C_g)
    (hC_π : 1 ≤ C_π) (hρ_pos : 0 < ρ_π) :
    Nonempty (Thm91Consts n q K c_g C_g C_π ρ_π) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hq1.trans hqn)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hq_nonneg : 0 ≤ (q : ℝ) - 1 := by
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  let d : ℕ := W8.topDim n q
  have hd_pos : 0 < d := W8.one_le_topDim n q
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hcut := W8.cutoffs n
  have hCPhi_nonneg : 0 ≤ W8.cutoffCPhi n := by
    have h0 := hcut.1.2.2.2.2.2 0 ⟨0, hn_pos⟩ ⟨0, hn_pos⟩
    exact (norm_nonneg _).trans h0
  have hCChi_nonneg : 0 ≤ W8.cutoffCChi := by
    have h0 := hcut.2.1.2.2.2.2.2 (1 / 2) le_rfl
    linarith [abs_nonneg (deriv W8.cutoffChi1 (1 / 2)),
      abs_nonneg (deriv (deriv W8.cutoffChi1) (1 / 2))]
  obtain ⟨_, hh_nn, _, _, _, hh_d1_nn, _, _, hHStar_pos⟩ := hcut.2.2.1
  have hh3_nonneg : 0 ≤ W8.cutoffH 3 := hh_nn 3
  have hdh3_nonneg : 0 ≤ deriv W8.cutoffH 3 := hh_d1_nn 3
  let C_A : ℝ := (n : ℝ) * K.C_N
  let C'_A : ℝ := (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
  let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
  let C_L : ℝ := (d : ℝ) * (2 * (d : ℝ) * K.C_N) ^ (d - 1)
  let c₀ : ℝ := 1 / (4 * C_L ^ 2)
  let w₀ : ℝ := 1 / (2 * Real.sqrt d * C_H * C_L)
  let C₅ : ℝ := 7 * C_H ^ 2
  let a₀ : ℝ := Real.exp (-2) * c₀ / 4
  let B_g : ℝ := (n : ℝ) * W8.cutoffCPhi n * K.C_N ^ 2 +
    4 * W8.cutoffCChi * (d : ℝ) * C_H ^ 2 +
    2 * W8.cutoffCChi * Real.sqrt d * C_H +
    (1 / 2 : ℝ) * C₅ ^ 2 + C₅
  let B_good : ℝ := (n : ℝ) * W8.cutoffCPhi n * K.C_N ^ 2 +
    Real.sqrt d * C_H + (1 / 2 : ℝ) * C₅ ^ 2 +
    Real.sqrt n * K.c_N⁻¹ * C₅
  let a' : ℝ := a₀ * (C_A * K.C_N * C_g)⁻¹ ^ 2
  let B' : ℝ := B_good * (C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2
  let C_v : ℝ := deriv W8.cutoffH 3 * B_g * (C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 + 1
  let C_b : ℝ := W8.cutoffH 3 + 1
  let C_star : ℝ := 2 * C_A
  let C_6 : ℝ := C'_A * K.c_N⁻¹ * C_π
  let c_star : ℝ := min 1 (min (1 / (2 * C'_A)) (a' * W8.cutoffHStar / 2))
  have hCA_ge_1 : 1 ≤ C_A := by dsimp [C_A]; nlinarith [K.one_le_C_N]
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA_ge_1
  have hC'A_ge_1 : 1 ≤ C'_A := by
    dsimp [C'_A]
    have hnf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
    have hCN : 1 ≤ K.C_N ^ (n - 1) := one_le_pow₀ K.one_le_C_N
    have hnum : 1 ≤ (n.factorial : ℝ) * K.C_N ^ (n - 1) := one_le_mul_of_one_le_of_one_le hnf hCN
    exact (one_le_div K.c_N_pos).mpr (K.c_N_le_one.trans hnum)
  have hC'A_pos : 0 < C'_A := lt_of_lt_of_le zero_lt_one hC'A_ge_1
  have hCH_pos : 0 < C_H := by dsimp [C_H]; have := K.C_N_pos; positivity
  have hCL_pos : 0 < C_L := by dsimp [C_L]; have := K.C_N_pos; positivity
  have hc0_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hw0_pos : 0 < w₀ := by
    dsimp [w₀]; have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity); positivity
  have ha0_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hBg_nonneg : 0 ≤ B_g := by dsimp [B_g]; have := K.C_N_pos.le; positivity
  have hBgood_nonneg : 0 ≤ B_good := by
    dsimp [B_good]; have := K.C_N_pos.le; have := K.c_N_pos.le; positivity
  have ha'_pos : 0 < a' := by dsimp [a']; have := K.C_N_pos; positivity
  have hB'_nonneg : 0 ≤ B' := by dsimp [B']; have := K.c_N_pos.le; positivity
  have hC6_nonneg : 0 ≤ C_6 := by dsimp [C_6]; have := K.c_N_pos.le; positivity
  let M_max : ℝ :=
    max (Real.sqrt n * K.c_N⁻¹ / w₀) <|
    max (Real.sqrt n * K.c_N⁻¹) <|
    max (B_good / a₀) <|
    max (2 * ((q : ℝ) - 1) * B' / a') <|
    max (6 * C_A * C'_A / K.c_N) <|
    max (C_π / C_A) <|
    max (3 * C_A) <|
    max (6 * C_A / ρ_π) <|
    max (4 * Real.sqrt d * C_H * C_6) <|
    max (4 * Real.sqrt d * K.c_D) (4 * C_H * C_6)
  have hM_nonneg : 0 ≤ M_max := by
    have h3CA : 0 ≤ 3 * C_A := by positivity
    exact h3CA.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))))))
  let δ_K : ℝ := min 1 ((M_max + 1)⁻¹ ^ 4)
  refine ⟨⟨d, C_A, C'_A, C_H, C_L, c₀, w₀, C₅, a₀, B_g, B_good, a', B', C_v, C_b, C_star, C_6,
    c_star, δ_K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),
    ?_, ?_, ?_, ?_, ?_, min_le_left _ _, hCA_ge_1, hC'A_ge_1, hC'A_pos, ha0_pos, ha'_pos,
    hB'_nonneg, hBg_nonneg, hBgood_nonneg, hC6_nonneg, ?_⟩⟩
  · dsimp [C_b]; linarith
  · dsimp [C_v]
    have hterm : 0 ≤ deriv W8.cutoffH 3 * B_g * (C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 := by
      have := K.c_N_pos.le; positivity
    linarith
  · dsimp [C_star]; linarith
  · dsimp [c_star]; exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  · dsimp [δ_K]
    refine lt_min zero_lt_one ?_
    have hM1 : 0 < M_max + 1 := by linarith
    positivity
  · intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ_le_K : δ ≤ δ_K := hδ.2
    have hδ_le_one : δ ≤ 1 := hδ_le_K.trans (min_le_left _ _)
    have hδ_rpow : δ ^ ((1 : ℝ) / 4) ≤ (M_max + 1)⁻¹ := by
      have hM1 : 0 < M_max + 1 := by linarith
      have hle : δ ≤ (M_max + 1)⁻¹ ^ 4 := hδ_le_K.trans (min_le_right _ _)
      calc
        δ ^ ((1 : ℝ) / 4) ≤ ((M_max + 1)⁻¹ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hδ_pos.le hle (by norm_num)
        _ = (M_max + 1)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hM1.le)]
          norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr K.c_N_pos.le)) hw0_pos (by norm_num)
        (le_max_left _ _)
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr K.c_N_pos.le)) zero_lt_one (by norm_num) ?_
      rw [div_one]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · exact rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg hBgood_nonneg ha0_pos
        (by norm_num) ((le_max_left _ _).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg
        (mul_nonneg hq_nonneg hB'_nonneg) (by positivity) le_rfl ?_
      have heq : ((q : ℝ) - 1) * B' / (a' / 2) = 2 * ((q : ℝ) - 1) * B' / a' := by ring
      rw [heq]
      exact (le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have h34 : 6 * C_A * C'_A * δ ^ ((3 : ℝ) / 4) ≤ K.c_N :=
        rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) K.c_N_pos
          (by norm_num) ((le_max_left _ _).trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have hmul := mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg hδ_pos.le ((1 : ℝ) / 4))
      have hδeq : δ ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) = δ := by
        rw [← Real.rpow_add hδ_pos]; norm_num
      calc
        6 * C_A * C'_A * δ = 6 * C_A * C'_A * (δ ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4)) := by
          rw [hδeq]
        _ = 6 * C_A * C'_A * δ ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := by ring
        _ ≤ K.c_N * δ ^ ((1 : ℝ) / 4) := hmul
    · rw [← Real.rpow_natCast δ 4]
      exact rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) hCA_pos
        (by norm_num) ((le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))))
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) zero_lt_one
        (by norm_num) ?_
      rw [div_one]
      exact (le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    · rw [← Real.rpow_one δ]
      refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) (by positivity)
        (by norm_num) ?_
      have heq : 3 * C_A / (ρ_π / 2) = 6 * C_A / ρ_π := by ring
      rw [heq]
      exact (le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) (by norm_num)
        (by norm_num) ?_
      have heq : Real.sqrt d * C_H * C_6 / (1 / 4) = 4 * Real.sqrt d * C_H * C_6 := by ring
      rw [heq]
      exact (le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
    · rw [← Real.rpow_natCast δ 2]
      refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg
        (by have := K.c_D_pos.le; positivity) zero_lt_one (by norm_num) ?_
      rw [div_one]
      exact (le_max_left _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))))))
    · refine rpow_bound_of_le_inv hδ_pos hδ_le_one hδ_rpow hM_nonneg (by positivity) (by norm_num)
        (by norm_num) ?_
      have heq : C_H * C_6 / (1 / 4) = 4 * C_H * C_6 := by ring
      rw [heq]
      exact (le_max_right _ _).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))))))

end Thm91Helpers

/-- [c87:thm:9.1] Repaired Theorem 9.1 (Catlin 1987): existence of smooth local weights with uniform bounds and positive-or-drop alternatives on boundary strips. -/
theorem thm91 {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (K : W8.LWClass)
    {c_g C_g C_π ρ_π : ℝ} (hc_g_pos : 0 < c_g) (hc_g_le : c_g ≤ 1) (hC_g : 1 ≤ C_g)
    (hC_π : 1 ≤ C_π) (hρ_pos : 0 < ρ_π) (hρ_le : ρ_π ≤ 1) :
    ∃ C_b C_v C_star c_star δ_K : ℝ,
      1 ≤ C_b ∧ 1 ≤ C_v ∧ 1 ≤ C_star ∧
      0 < c_star ∧ c_star ≤ 1 ∧
      0 < δ_K ∧ δ_K ≤ 1 ∧
      ∀ (S : W8.Setting n), S.q = q →
      ∀ (M : W8.MetricData S), M.c_g = c_g → M.C_g = C_g →
      Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀ →
      (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
        S.pi z ∈ frontier S.Ω ∩ Metric.ball S.z₀ (3 * ρ_π) ∧
        ‖z - S.pi z‖ ≤ C_π * |S.r z|) →
      ∀ {a : Cn n}, a ∈ frontier S.Ω ∩ Metric.ball S.z₀ (ρ_π / 2) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ_K →
      ∀ {P : Set (Cn n)}, P ⊆ frontier S.Ω →
      W8.LWData S K a δ P →
        ∃ (O : Set (Cn n)) (lam : Cn n → ℝ),
          IsOpen O ∧
          closure S.Ω ∩ S.U₀ ⊆ O ∧
          ContDiffOn ℝ ∞ lam O ∧
          (∃ (Z_lam O₀ : Set (Cn n)),
            IsCompact Z_lam ∧
            Z_lam ⊆ Metric.ball a (C_star * δ) ∧
            IsOpen O₀ ∧
            O₀ ⊆ O ∧
            (closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀ ∧
            ∀ z ∈ O₀, lam z = 0) ∧
          (∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ lam z ∧ lam z ≤ C_b) ∧
          (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
            -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → ¬ M.HqGe lam z 0 → S.pi z ∈ P) ∧
          (∀ z ∈ closure S.Ω ∩ Metric.ball a (c_star * δ),
            -δ ^ 5 ≤ S.r z → S.r z ≤ 0 →
              ¬ M.HqGe lam z (c_star * (δ ^ 4)⁻¹) → S.pi z ∈ P) ∧
          ((∀ z ∈ closure S.Ω ∩ S.U₀, ∀ s : Cn n,
              -C_v * (δ ^ 5)⁻¹ * M.normSq z s ≤ W8.hessianDiag lam z s) ∧
            (∀ z ∈ closure S.Ω ∩ S.U₀,
              M.HqGe lam z (-(S.q : ℝ) * C_v * (δ ^ 5)⁻¹))) := by
  let _ := hc_g_le
  let _ := hρ_le
  obtain ⟨hc⟩ := exists_thm91Consts hq1 hqn K hc_g_pos hC_g hC_π hρ_pos
  have hcut := W8.cutoffs n
  obtain ⟨hh_cd, hh_nn, _, hh_d2_nn, _, hh_d1_nn, hh_d1_mono, _, hHStar_pos⟩ := hcut.2.2.1
  have hh3_nonneg : 0 ≤ W8.cutoffH 3 := hh_nn 3
  have hdh3_nonneg : 0 ≤ deriv W8.cutoffH 3 := hh_d1_nn 3
  refine ⟨hc.C_b, hc.C_v, hc.C_star, hc.c_star, hc.δ_K, hc.one_le_C_b, hc.one_le_C_v,
    hc.one_le_C_star, hc.c_star_pos, hc.c_star_le_1, hc.δ_K_pos, hc.δ_K_le_one, ?_⟩
  intro S hSq M hMc_g hMC_g hball hpi a ha δ hδ P hP D
  have hd : S.d = hc.d := by simp [W8.Setting.d, hSq, hc.d_eq]
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le_K : δ ≤ hc.δ_K := hδ.2
  have hδ_le_one : δ ≤ 1 := hδ_le_K.trans hc.δ_K_le_one
  obtain ⟨hs1_a, hs1_b, hs1_c, hs2, hs3, hs4, hs5, hs6, hs7_a, hs7_b, hs8⟩ := hc.scales_ok hδ
  have hCA_pos : 0 < hc.C_A := lt_of_lt_of_le zero_lt_one hc.one_le_C_A
  let ϱ : ℝ := Real.sqrt n * K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4)
  have hδ_ball_le : δ ≤ K.c_N * δ ^ ((1 : ℝ) / 4) / 2 := by
    have h1 : 1 ≤ hc.C_A * hc.C'_A := one_le_mul_of_one_le_of_one_le hc.one_le_C_A hc.one_le_C'_A
    have h6 : 6 ≤ 6 * hc.C_A * hc.C'_A := by
      calc (6 : ℝ) = 6 * 1 := by ring
        _ ≤ 6 * (hc.C_A * hc.C'_A) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 6 * hc.C_A * hc.C'_A := by ring
    have h2δ : 2 * δ ≤ 6 * hc.C_A * hc.C'_A * δ := by
      calc 2 * δ ≤ 6 * δ := by linarith only [hδ_pos]
        _ ≤ (6 * hc.C_A * hc.C'_A) * δ := mul_le_mul_of_nonneg_right h6 hδ_pos.le
    linarith only [h2δ, hs3]
  have hball_D := W8.ballLemma D
  have hball_δ := hball_D.2 hδ_pos hδ_ball_le
  -- Step 1: Definition of O and λ.
  let ψInv : Cn n → Cn n := Function.invFunOn D.ψ (unitPolydisc n)
  let D34 : Set (Cn n) := polydiscR n (3 / 4)
  let Z_lam : Set (Cn n) := D.ψ '' D.ellipsoidClosed δ
  let Z : Set (Cn n) := {w ∈ closedPolydiscR n (3 / 4) |
    δ ≤ ‖D.Mw w‖ ∧ δ ^ 4 * Real.log (5 / 4) ≤ D.r₁ w}
  let O₀ : Set (Cn n) := S.U₀ \ (Z_lam ∪ D.ψ '' Z)
  let O : Set (Cn n) := D.ψ '' D34 ∪ O₀
  open Classical in
  let lam : Cn n → ℝ := fun z =>
    if z ∈ D.ψ '' D34 then W8.localWeight D (ψInv z) else 0
  have hlam_pos : ∀ z ∈ D.ψ '' D34, lam z = W8.localWeight D (ψInv z) := fun z hz => by
    dsimp only [lam]
    exact ite_eq_left_of_eq_true _ _ (eq_true hz)
  have hlam_neg : ∀ z, z ∉ D.ψ '' D34 → lam z = 0 := fun z hz => by
    dsimp only [lam]
    exact ite_eq_right_of_eq_false _ _ (eq_false hz)
  have hD34_open : IsOpen D34 := isOpen_polydiscR (3 / 4)
  have hD34_sub : D34 ⊆ unitPolydisc n := polydiscR_mono (by norm_num)
  have hc34_sub : closedPolydiscR n (3 / 4) ⊆ unitPolydisc n :=
    fun w hw j => (hw j).trans_lt (by norm_num)
  have hell_δ_sub_D34 : D.ellipsoidClosed δ ⊆ D34 := by
    intro w hw j
    exact (hball_δ.1.1 hw j).trans_lt (by norm_num)
  have hell_δ_sub : D.ellipsoidClosed δ ⊆ unitPolydisc n :=
    hell_δ_sub_D34.trans hD34_sub
  have hZ_sub : Z ⊆ unitPolydisc n := fun w hw => hc34_sub hw.1
  -- Step 2: Z_lam and ψ(Z) are compact subsets of U₀, so O₀ is open; ψ(D34) is open and ψ⁻¹ is holomorphic on it.
  have step2 :
      IsCompact Z_lam ∧ IsCompact (D.ψ '' Z) ∧
      IsOpen O₀ ∧ IsOpen (D.ψ '' D34) ∧
      ContDiffOn ℝ ∞ ψInv (D.ψ '' D34) ∧
      Set.MapsTo ψInv (D.ψ '' D34) D34 := by
    have hψ_cont : ContinuousOn D.ψ (unitPolydisc n) := D.hol_ψ.continuousOn
    have hZlam_comp : IsCompact Z_lam :=
      (D.isCompact_ellipsoidClosed δ).image_of_continuousOn (hψ_cont.mono hell_δ_sub)
    have hZ_closed : IsClosed Z := by
      have h1 : IsClosed (closedPolydiscR n (3 / 4) ∩
          (fun w : Cn n => ‖D.Mw w‖) ⁻¹' Set.Ici δ) := by
        refine (isClosed_closedPolydiscR (3 / 4)).inter ?_
        have hcont : Continuous (fun w : Cn n => ‖D.Mw w‖) := by
          have heq : (fun w : Cn n => ‖D.Mw w‖) = fun w => ‖W8.diagCLM D.M w‖ := by
            funext w; simp [W8.LWData.Mw, W8.diagCLM_apply_eq]
          rw [heq]
          exact (W8.diagCLM D.M).continuous.norm
        exact isClosed_Ici.preimage hcont
      have h2 : IsClosed ((closedPolydiscR n (3 / 4) ∩
          (fun w : Cn n => ‖D.Mw w‖) ⁻¹' Set.Ici δ) ∩
          D.r₁ ⁻¹' Set.Ici (δ ^ 4 * Real.log (5 / 4))) :=
        (D.smooth_r₁.continuousOn.mono
          (Set.inter_subset_left.trans hc34_sub)).preimage_isClosed_of_isClosed h1 isClosed_Ici
      convert h2 using 1
      ext w
      simp only [Z, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
      exact and_assoc.symm
    have hZ_comp : IsCompact (D.ψ '' Z) := by
      have hZc : IsCompact Z :=
        (isCompact_closedPolydiscR n (by norm_num)).of_isClosed_subset hZ_closed
          (fun _ hw => hw.1)
      exact hZc.image_of_continuousOn (hψ_cont.mono hZ_sub)
    have hO0_open : IsOpen O₀ :=
      S.isOpen_U₀.sdiff (hZlam_comp.union hZ_comp).isClosed
    have hOpen_sub := Catlin.Cited.holomorphicInverseFunction_open_subset
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero hD34_open hD34_sub
    have hInv_cd := (Catlin.Cited.holomorphicInverseFunction_contDiffOn
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero).2.mono hOpen_sub.2.1
    have hMaps : Set.MapsTo ψInv (D.ψ '' D34) D34 := by
      rintro z hz
      rw [hOpen_sub.2.2.2.1] at hz
      exact hz.2
    exact ⟨hZlam_comp, hZ_comp, hO0_open, hOpen_sub.1, hInv_cd, hMaps⟩
  obtain ⟨hZlam_comp, hZ_comp, hO0_open, hD34_img_open, hψInv_cd, hψInv_maps⟩ := step2
  obtain ⟨hImg_open, _, hInv_hol, hInv_maps, hInv_left, hInv_right, _⟩ :=
    Catlin.Cited.holomorphicInverseFunction
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero
  -- Step 3: Consistency on ψ(D34) ∩ O₀ and smoothness of λ on O.
  have step3 :
      (∀ z ∈ D.ψ '' D34 ∩ O₀, W8.localWeight D (ψInv z) = 0) ∧
      ContDiffOn ℝ ∞ lam O := by
    have hcons : ∀ z ∈ D.ψ '' D34 ∩ O₀, W8.localWeight D (ψInv z) = 0 := by
      rintro z ⟨hzD34, hzO0⟩
      have hwD34 : ψInv z ∈ D34 := hψInv_maps hzD34
      have hψw : D.ψ (ψInv z) = z := hInv_right z (Set.image_mono hD34_sub hzD34)
      have hnot_ell : ψInv z ∉ D.ellipsoidClosed δ := by
        intro hmem
        exact hzO0.2 (Or.inl ⟨ψInv z, hmem, hψw⟩)
      have hnot_Z : ψInv z ∉ Z := by
        intro hmem
        exact hzO0.2 (Or.inr ⟨ψInv z, hmem, hψw⟩)
      have hMw_gt : δ < ‖D.Mw (ψInv z)‖ := by
        change ¬ ‖D.Mw (ψInv z)‖ ≤ δ at hnot_ell
        exact lt_of_not_ge hnot_ell
      have hr1_lt : D.r₁ (ψInv z) < δ ^ 4 * Real.log (5 / 4) := by
        by_contra hge
        exact hnot_Z ⟨polydiscR_subset_closedPolydiscR _ hwD34, hMw_gt.le, le_of_not_gt hge⟩
      have hPhi0 : W8.precursorPhi D (ψInv z) = 0 := by
        unfold W8.precursorPhi W8.precursorPhiWith
        refine hcut.1.2.2.2.1 _ ?_
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm_gt : 1 < ‖δ⁻¹ • D.Mw (ψInv z)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
          calc
            (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ_pos.ne').symm
            _ < δ⁻¹ * ‖D.Mw (ψInv z)‖ := mul_lt_mul_of_pos_left hMw_gt (inv_pos.mpr hδ_pos)
        have hsqrt2 : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
          have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
          exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg 2)
        exact not_lt.mpr (hsqrt2.trans hnorm_gt.le)
      have hchi1_le : W8.cutoffChi1 (W8.precursorU D (ψInv z)) ≤ 1 :=
        (hcut.2.1.2.2.2.1 _ (W8.half_le_precursorU D (ψInv z))).2
      have hexp_lt : Real.exp (D.r₁ (ψInv z) / δ ^ 4) < 5 / 4 := by
        have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
        have hdiv : D.r₁ (ψInv z) / δ ^ 4 < Real.log (5 / 4) :=
          (div_lt_iff₀ hδ4_pos).mpr (by simpa [mul_comm] using hr1_lt)
        calc
          Real.exp (D.r₁ (ψInv z) / δ ^ 4) < Real.exp (Real.log (5 / 4)) :=
            Real.exp_lt_exp.mpr hdiv
          _ = 5 / 4 := Real.exp_log (by norm_num)
      have hg_le : W8.precursor D (ψInv z) ≤ 9 / 4 := by
        unfold W8.precursor
        linarith only [hPhi0, hchi1_le, hexp_lt]
      exact W8.localWeight_eq_zero_of_precursor_le D hg_le
    have hlam_D34 : ContDiffOn ℝ ∞ lam (D.ψ '' D34) := by
      have hcomp : ContDiffOn ℝ ∞ (W8.localWeight D ∘ ψInv) (D.ψ '' D34) :=
        (W8.contDiffOn_localWeight D).comp hψInv_cd (hψInv_maps.mono_right hD34_sub)
      refine hcomp.congr fun z hz => ?_
      exact hlam_pos z hz
    have hlam_O0 : ContDiffOn ℝ ∞ lam O₀ := by
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun z hz => ?_
      by_cases hmem : z ∈ D.ψ '' D34
      · rw [hlam_pos z hmem, hcons z ⟨hmem, hz⟩]
      · rw [hlam_neg z hmem]
    exact ⟨hcons, hlam_D34.union_of_isOpen hlam_O0 hD34_img_open hO0_open⟩
  -- Step 4: closure Ω ∩ U₀ ⊆ O and (i).
  have step4 :
      D.ψ '' Z ∩ closure S.Ω = ∅ ∧
      Z_lam ⊆ D.ψ '' D34 ∧
      Z_lam ⊆ Metric.ball a (hc.C_star * δ) ∧
      closure S.Ω ∩ S.U₀ ⊆ O ∧
      O₀ ⊆ O ∧
      (closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀ ∧
      ∀ z ∈ O₀, lam z = 0 := by
    have hZ_disj : D.ψ '' Z ∩ closure S.Ω = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨w, hwZ, rfl⟩, hcl⟩
      have hw_disc : w ∈ unitPolydisc n := hZ_sub hwZ
      have hr1_pos : 0 < D.r₁ w := by
        have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
        have hprod : 0 < δ ^ 4 * Real.log (5 / 4) := mul_pos (pow_pos hδ_pos 4) hlog
        exact lt_of_lt_of_le hprod hwZ.2.2
      have hr1_le : D.r₁ w ≤ 0 := (D.r₁_nonpos_iff hw_disc).mpr hcl
      linarith only [hr1_pos, hr1_le]
    have hZlam_sub_D34 : Z_lam ⊆ D.ψ '' D34 := Set.image_mono hell_δ_sub_D34
    have hZlam_ball : Z_lam ⊆ Metric.ball a (hc.C_star * δ) := by
      intro z hz
      have hz_cb : z ∈ Metric.closedBall a (hc.C_A * δ) := by
        rw [hc.C_A_eq]
        exact hball_δ.2.1 hz
      rw [Metric.mem_closedBall] at hz_cb
      rw [Metric.mem_ball]
      have hCAδ : 0 < hc.C_A * δ := mul_pos hCA_pos hδ_pos
      rw [hc.C_star_eq]
      linarith only [hz_cb, hCAδ]
    have hO0_sub : O₀ ⊆ O := Set.subset_union_right
    have hdiff_sub : (closure S.Ω ∩ S.U₀) \ Z_lam ⊆ O₀ := by
      rintro z ⟨⟨hzcl, hzU⟩, hzZlam⟩
      refine ⟨hzU, ?_⟩
      rintro (hz1 | hz2)
      · exact hzZlam hz1
      · exact Set.eq_empty_iff_forall_notMem.mp hZ_disj z ⟨hz2, hzcl⟩
    have hcl_sub : closure S.Ω ∩ S.U₀ ⊆ O := by
      intro z hz
      by_cases hzZlam : z ∈ Z_lam
      · exact Or.inl (hZlam_sub_D34 hzZlam)
      · exact Or.inr (hdiff_sub ⟨hz, hzZlam⟩)
    have hlam_zero : ∀ z ∈ O₀, lam z = 0 := by
      intro z hz
      by_cases hzD34 : z ∈ D.ψ '' D34
      · rw [hlam_pos z hzD34, step3.1 z ⟨hzD34, hz⟩]
      · rw [hlam_neg z hzD34]
    exact ⟨hZ_disj, hZlam_sub_D34, hZlam_ball, hcl_sub, hO0_sub, hdiff_sub, hlam_zero⟩
  obtain ⟨hZ_disj, hZlam_sub_D34, hZlam_ball, hcl_sub, hO0_sub, hdiff_sub, hlam_zero⟩ := step4
  -- Step 5: (ii).
  have step5 : ∀ z ∈ closure S.Ω ∩ S.U₀, 0 ≤ lam z ∧ lam z ≤ hc.C_b := by
    intro z hz
    by_cases hzO0 : z ∈ O₀
    · rw [hlam_zero z hzO0]
      refine ⟨le_rfl, ?_⟩
      rw [hc.C_b_eq]
      linarith only [hh3_nonneg]
    · have hzZlam : z ∈ Z_lam := by
        by_contra hnot
        exact hzO0 (hdiff_sub ⟨hz, hnot⟩)
      have hzD34 : z ∈ D.ψ '' D34 := hZlam_sub_D34 hzZlam
      have hwD34 : ψInv z ∈ D34 := hψInv_maps hzD34
      have hw_disc : ψInv z ∈ unitPolydisc n := hD34_sub hwD34
      have hψw : D.ψ (ψInv z) = z := hInv_right z (Set.image_mono hD34_sub hzD34)
      have hr1_le : D.r₁ (ψInv z) ≤ 0 := (D.r₁_nonpos_iff hw_disc).mpr (by rw [hψw]; exact hz.1)
      have hsupp := W8.support D hw_disc hr1_le
      have hlam_eq : lam z = W8.localWeight D (ψInv z) := hlam_pos z hzD34
      rw [hlam_eq]
      refine ⟨hsupp.2.1.1, ?_⟩
      rw [hc.C_b_eq]
      linarith only [hsupp.2.1.2]
  have hO_open : IsOpen O := hD34_img_open.union hO0_open
  -- Step 6: Hessian formula on closure Ω ∩ ψ(D34).
  have step6 :
      ∀ z ∈ closure S.Ω ∩ (D.ψ '' D34),
        let w := ψInv z
        w ∈ D34 ∧ D.ψ w = z ∧ D.r₁ w ≤ 0 ∧
        (∀ s : Cn n,
          let J := matrixToCLM (holJacMatrix D.ψ w)⁻¹
          W8.hessianDiag lam z s =
            deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w (J s) +
            deriv (deriv W8.cutoffH) (W8.precursor D w) *
              ‖W8.dReal (W8.precursor D) w (J s)‖ ^ 2) ∧
        (W8.precursor D w ≤ 9 / 4 → ∀ s : Cn n, W8.hessianDiag lam z s = 0) ∧
        (9 / 4 < W8.precursor D w →
          ‖w‖ ≤ ϱ ∧ -2 * δ ^ 4 < D.r₁ w ∧
          W8.precursor D w ≤ 3 ∧
          0 ≤ deriv W8.cutoffH (W8.precursor D w) ∧
          deriv W8.cutoffH (W8.precursor D w) ≤ deriv W8.cutoffH 3) := by
    intro z ⟨hzcl, hzD34⟩
    dsimp only
    set w : Cn n := ψInv z
    have hwD34 : w ∈ D34 := hψInv_maps hzD34
    have hw_disc : w ∈ unitPolydisc n := hD34_sub hwD34
    have hz_img : z ∈ D.ψ '' unitPolydisc n := Set.image_mono hD34_sub hzD34
    have hψw : D.ψ w = z := hInv_right z hz_img
    have hr1_le : D.r₁ w ≤ 0 := (D.r₁_nonpos_iff hw_disc).mpr (by rw [hψw]; exact hzcl)
    have hhess : ∀ s : Cn n,
        let J := matrixToCLM (holJacMatrix D.ψ w)⁻¹
        W8.hessianDiag lam z s =
          deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w (J s) +
          deriv (deriv W8.cutoffH) (W8.precursor D w) *
            ‖W8.dReal (W8.precursor D) w (J s)‖ ^ 2 := by
      intro s
      dsimp only
      have hev : lam =ᶠ[nhds z] (W8.localWeight D ∘ ψInv) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨D.ψ '' D34, hD34_img_open.mem_nhds hzD34, fun y hy => hlam_pos y hy⟩
      rw [hessianDiag_congr_of_eventuallyEq hev s]
      have hhc := W8.holChain hD34_img_open isOpen_unitPolydisc
        (hInv_hol.mono (Set.image_mono hD34_sub)) (hψInv_maps.mono_right hD34_sub)
        ((W8.contDiffOn_localWeight D).of_le (by norm_num)) hzD34 s s
      obtain ⟨_, _, _, _, _, _, _, hJac_inv, _⟩ :=
        Catlin.Cited.holomorphicInverseFunction_fderiv_at_image
          isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero hz_img
      have hhol_diag :
          W8.hessianDiag (W8.localWeight D ∘ ψInv) z s =
            W8.hessianDiag (W8.localWeight D) w (matrixToCLM (holJacMatrix D.ψ w)⁻¹ s) := by
        have hre := congrArg Complex.re hhc.2
        change W8.hessianDiag (W8.localWeight D ∘ ψInv) z s =
          W8.hessianDiag (W8.localWeight D) (ψInv z) (matrixToCLM (holJacMatrix ψInv z) s) at hre
        rw [hre, hJac_inv]
      rw [hhol_diag]
      have hg_near : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 (W8.precursor D) U :=
        ⟨unitPolydisc n, isOpen_unitPolydisc, hw_disc, (W8.contDiffOn_precursor D).of_le (by norm_num)⟩
      have hrc := (W8.realChain hg_near hg_near hg_near (hh_cd.of_le (by norm_num))
        (matrixToCLM (holJacMatrix D.ψ w)⁻¹ s)).1
      change W8.hessianDiag (W8.cutoffH ∘ W8.precursor D) w _ = _ at hrc
      exact hrc
    have hsupp := W8.support D hw_disc hr1_le
    have hvanish : W8.precursor D w ≤ 9 / 4 → ∀ s : Cn n, W8.hessianDiag lam z s = 0 := by
      intro hg_le s
      obtain ⟨_, hdh1, hdh2⟩ := hsupp.2.2.1 hg_le
      rw [hhess s, hdh1, hdh2]
      ring
    have hpos_g : 9 / 4 < W8.precursor D w →
        ‖w‖ ≤ ϱ ∧ -2 * δ ^ 4 < D.r₁ w ∧
        W8.precursor D w ≤ 3 ∧
        0 ≤ deriv W8.cutoffH (W8.precursor D w) ∧
        deriv W8.cutoffH (W8.precursor D w) ≤ deriv W8.cutoffH 3 := by
      intro hg_gt
      obtain ⟨⟨_, hMw⟩, _, hr1_gt⟩ := hsupp.2.2.2 hg_gt
      have hw_ell : w ∈ D.ellipsoidClosed δ := hMw.le
      have hw_norm_raw := hball_δ.1.2.2 w hw_ell
      have hw_norm : ‖w‖ ≤ ϱ := by
        have hpow_eq : δ / (K.c_N * δ ^ ((1 : ℝ) / 4)) = K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4) := by
          have hδeq : δ ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) = δ := by
            rw [← Real.rpow_add hδ_pos]; norm_num
          have hcN_ne : K.c_N ≠ 0 := K.c_N_pos.ne'
          have hrp_ne : δ ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
          calc
            δ / (K.c_N * δ ^ ((1 : ℝ) / 4))
                = (δ ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4)) / (K.c_N * δ ^ ((1 : ℝ) / 4)) := by
                    rw [hδeq]
            _ = K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4) := by field_simp [hcN_ne, hrp_ne]
        calc
          ‖w‖ ≤ Real.sqrt n * δ / (K.c_N * δ ^ ((1 : ℝ) / 4)) := hw_norm_raw
          _ = Real.sqrt n * (δ / (K.c_N * δ ^ ((1 : ℝ) / 4))) := by ring
          _ = ϱ := by rw [hpow_eq]; dsimp [ϱ]; ring
      exact ⟨hw_norm, hr1_gt, hsupp.1.2, hh_d1_nn _, hh_d1_mono hsupp.1.2⟩
    exact ⟨hwD34, hψw, hr1_le, hhess, hvanish, hpos_g⟩
  -- Step 7: (v).
  have step7 :
      (∀ z ∈ closure S.Ω ∩ S.U₀, ∀ s : Cn n,
        -hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s ≤ W8.hessianDiag lam z s) ∧
      (∀ z ∈ closure S.Ω ∩ S.U₀,
        M.HqGe lam z (-(S.q : ℝ) * hc.C_v * (δ ^ 5)⁻¹)) := by
    have hCv_pos : 0 ≤ hc.C_v := zero_le_one.trans hc.one_le_C_v
    have hhess_all : ∀ z ∈ closure S.Ω ∩ S.U₀, ∀ s : Cn n,
        -hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s ≤ W8.hessianDiag lam z s := by
      intro z hz s
      have hnormSq_nn : 0 ≤ M.normSq z s := metricNormSqAt_nonneg (M.posDef_on_U₀ hz.2) s
      have hrhs_le_zero : -hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s ≤ 0 := by
        have hpos : 0 ≤ hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s := by positivity
        linarith only [hpos]
      by_cases hzO0 : z ∈ O₀
      · have hev0 : lam =ᶠ[nhds z] (0 : Cn n → ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O₀, hO0_open.mem_nhds hzO0, fun y hy => hlam_zero y hy⟩
        rw [hessianDiag_zero_of_eventuallyEq_zero hev0 s]
        exact hrhs_le_zero
      · have hzZlam : z ∈ Z_lam := by
          by_contra hnot
          exact hzO0 (hdiff_sub ⟨hz, hnot⟩)
        have hzD34 : z ∈ D.ψ '' D34 := hZlam_sub_D34 hzZlam
        obtain ⟨hwD34, _, hr1_le, hhess_eq, hvanish, hpos_g⟩ := step6 z ⟨hz.1, hzD34⟩
        set w : Cn n := ψInv z
        by_cases hg_le : W8.precursor D w ≤ 9 / 4
        · rw [hvanish hg_le s]
          exact hrhs_le_zero
        · have hg_gt : 9 / 4 < W8.precursor D w := lt_of_not_ge hg_le
          obtain ⟨hw_norm, _, _, hdh_nn, hdh_le⟩ := hpos_g hg_gt
          have hw_disc : w ∈ unitPolydisc n := hD34_sub hwD34
          have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hs1_b
          set t : Cn n := matrixToCLM (holJacMatrix D.ψ w)⁻¹ s
          have hglob := W8.globalBound D w hw_disc hr1_le hw_le1 t
          rw [hd, ← hc.C_H_eq, ← hc.C₅_eq, ← hc.B_g_eq] at hglob
          have ht_bound := (hball_D.1 w hw_disc).2 s
          rw [← hc.C_A_eq, ← hc.C'_A_eq] at ht_bound
          have ht_sq : ‖t‖ ^ 2 ≤ (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2 := by
            have hle1 : ‖t‖ ≤ (hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖ := by
              simpa [div_eq_mul_inv] using ht_bound.2
            have hsq1 : ‖t‖ ^ 2 ≤ ((hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg t) hle1 2
            have hrpow_sq : (δ ^ (-(1 : ℝ) / 4)) ^ 2 = δ ^ (-(1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ_pos.le]
              norm_num
            calc
              ‖t‖ ^ 2 ≤ ((hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖) ^ 2 := hsq1
              _ = (hc.C'_A / K.c_N) ^ 2 * (δ ^ (-(1 : ℝ) / 4)) ^ 2 * ‖s‖ ^ 2 := by ring
              _ = (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2 := by rw [hrpow_sq]
          have hs_sq : ‖s‖ ^ 2 ≤ c_g⁻¹ ^ 2 * M.normSq z s := by
            have hns := M.normSq_lower hz.2 s
            rw [hMc_g] at hns
            calc
              ‖s‖ ^ 2 = c_g⁻¹ ^ 2 * (c_g ^ 2 * ‖s‖ ^ 2) := by field_simp [hc_g_pos.ne']
              _ ≤ c_g⁻¹ ^ 2 * M.normSq z s := mul_le_mul_of_nonneg_left hns (sq_nonneg _)
          have hδ_half_inv : (δ ^ 4)⁻¹ * δ ^ (-(1 : ℝ) / 2) ≤ (δ ^ 5)⁻¹ := by
            have h1 : (δ ^ 4)⁻¹ * δ ^ (-(1 : ℝ) / 2) = δ ^ ((1 : ℝ) / 2) * (δ ^ 5)⁻¹ := by
              rw [← Real.rpow_natCast δ 4, ← Real.rpow_natCast δ 5,
                ← Real.rpow_neg hδ_pos.le, ← Real.rpow_neg hδ_pos.le,
                ← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
              norm_num
            have h2 : δ ^ ((1 : ℝ) / 2) ≤ 1 :=
              Real.rpow_le_one hδ_pos.le hδ_le_one (by norm_num)
            rw [h1]
            calc
              δ ^ ((1 : ℝ) / 2) * (δ ^ 5)⁻¹ ≤ 1 * (δ ^ 5)⁻¹ :=
                mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (pow_nonneg hδ_pos.le 5))
              _ = (δ ^ 5)⁻¹ := one_mul _
          have hterm1_bound :
              hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
                hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s := by
            have hcn_nn : 0 ≤ (hc.C'_A / K.c_N) ^ 2 := sq_nonneg _
            have hrp_nn : 0 ≤ δ ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hδ_pos.le _
            have ht_sq2 : ‖t‖ ^ 2 ≤
                (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * δ ^ (-(1 : ℝ) / 2) * M.normSq z s := by
              calc
                ‖t‖ ^ 2 ≤ (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2 := ht_sq
                _ ≤ (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * (c_g⁻¹ ^ 2 * M.normSq z s) :=
                    mul_le_mul_of_nonneg_left hs_sq (mul_nonneg hcn_nn hrp_nn)
                _ = (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * δ ^ (-(1 : ℝ) / 2) * M.normSq z s := by ring
            have hBg_δ_nn : 0 ≤ hc.B_g * (δ ^ 4)⁻¹ :=
              mul_nonneg hc.B_g_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le 4))
            have hcoef_nn : 0 ≤ hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 :=
              mul_nonneg (mul_nonneg hc.B_g_nonneg hcn_nn) (sq_nonneg _)
            calc
              hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2
                  ≤ hc.B_g * (δ ^ 4)⁻¹ *
                      ((hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * δ ^ (-(1 : ℝ) / 2) * M.normSq z s) :=
                      mul_le_mul_of_nonneg_left ht_sq2 hBg_δ_nn
              _ = hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 *
                    ((δ ^ 4)⁻¹ * δ ^ (-(1 : ℝ) / 2)) * M.normSq z s := by ring
              _ ≤ hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hδ_half_inv hcoef_nn) hnormSq_nn
          have hterm1_h :
              -hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s ≤
                deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w t := by
            have h_prod1 :
                -(deriv W8.cutoffH 3 * (hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s)) ≤
                  deriv W8.cutoffH (W8.precursor D w) * (-hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) := by
              have hposA : 0 ≤ hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 :=
                mul_nonneg (mul_nonneg hc.B_g_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le 4)))
                  (sq_nonneg _)
              have hmul1 :
                  deriv W8.cutoffH (W8.precursor D w) * (hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) ≤
                    deriv W8.cutoffH 3 * (hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s) :=
                mul_le_mul hdh_le hterm1_bound hposA hdh3_nonneg
              linarith only [hmul1]
            have h_prod2 :
                deriv W8.cutoffH (W8.precursor D w) * (-hc.B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) ≤
                  deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w t :=
              mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hglob) hdh_nn
            have hCv_ge :
                deriv W8.cutoffH 3 * (hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s) ≤
                  hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s := by
              rw [hc.C_v_eq]
              have hnonneg : 0 ≤ (δ ^ 5)⁻¹ * M.normSq z s :=
                mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le 5)) hnormSq_nn
              calc
                deriv W8.cutoffH 3 * (hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 * (δ ^ 5)⁻¹ * M.normSq z s)
                    = (deriv W8.cutoffH 3 * hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2) *
                        ((δ ^ 5)⁻¹ * M.normSq z s) := by ring
                _ ≤ (deriv W8.cutoffH 3 * hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 + 1) *
                      ((δ ^ 5)⁻¹ * M.normSq z s) :=
                    mul_le_mul_of_nonneg_right (by linarith) hnonneg
                _ = (deriv W8.cutoffH 3 * hc.B_g * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2 + 1) *
                      (δ ^ 5)⁻¹ * M.normSq z s := by ring
            linarith only [h_prod1, h_prod2, hCv_ge]
          have hterm2_nn :
              0 ≤ deriv (deriv W8.cutoffH) (W8.precursor D w) *
                ‖W8.dReal (W8.precursor D) w t‖ ^ 2 :=
            mul_nonneg (hh_d2_nn _) (sq_nonneg _)
          rw [hhess_eq s]
          linarith only [hterm1_h, hterm2_nn]
    have hHq_all : ∀ z ∈ closure S.Ω ∩ S.U₀,
        M.HqGe lam z (-(S.q : ℝ) * hc.C_v * (δ ^ 5)⁻¹) := by
      intro z hz
      have hlam_near : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U :=
        ⟨O, hO_open, hcl_sub hz, step3.2.of_le (by norm_num)⟩
      have hC_nn : 0 ≤ hc.C_v * (δ ^ 5)⁻¹ :=
        mul_nonneg hCv_pos (inv_nonneg.mpr (pow_nonneg hδ_pos.le 5))
      have h_el := (W8.HqElementary hq1 hqn (M.posDef_on_U₀ hz.2)
        hlam_near hlam_near le_rfl).2.1 hC_nn fun s => by
        calc
          -(hc.C_v * (δ ^ 5)⁻¹) * M.normSq z s = -hc.C_v * (δ ^ 5)⁻¹ * M.normSq z s := by ring
          _ ≤ W8.hessianDiag lam z s := hhess_all z hz s
      have heq : -(q : ℝ) * (hc.C_v * (δ ^ 5)⁻¹) = -(S.q : ℝ) * hc.C_v * (δ ^ 5)⁻¹ := by
        rw [hSq]; ring
      rw [← heq]
      simpa [W8.MetricData.HqGe, hSq] using h_el
    exact ⟨hhess_all, hHq_all⟩
  -- Step 8: Good points.
  have step8 :
      ∀ w ∈ unitPolydisc n, 9 / 4 < W8.precursor D w → D.r₁ w ≤ 0 → D.rho w ≤ δ ^ 4 / 4 →
        M.HqGe lam (D.ψ w)
          ((1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹) := by
    intro w hw hg_gt hr1_le hrho
    set z : Cn n := D.ψ w
    have hzU : z ∈ S.U₀ := D.mapsTo_ψ hw
    have hzcl : z ∈ closure S.Ω := (D.r₁_nonpos_iff hw).mp hr1_le
    have hsupp := W8.support D hw hr1_le
    obtain ⟨⟨_, hMw⟩, _, hr1_gt⟩ := hsupp.2.2.2 hg_gt
    have hw_ell : w ∈ D.ellipsoidClosed δ := hMw.le
    have hzZlam : z ∈ Z_lam := ⟨w, hw_ell, rfl⟩
    have hzD34 : z ∈ D.ψ '' D34 := hZlam_sub_D34 hzZlam
    have hψInv_z : ψInv z = w := hInv_left w hw
    obtain ⟨_, _, _, hhess_eq, _, hpos_g⟩ := step6 z ⟨hzcl, hzD34⟩
    rw [hψInv_z] at hhess_eq hpos_g
    obtain ⟨hw_norm, hr1_ge, _, hdh_nn, _⟩ := hpos_g hg_gt
    have hgood := W8.goodRegion D
    dsimp only at hgood
    rw [hd, ← hc.C_H_eq, ← hc.C_L_eq, ← hc.c₀_eq, ← hc.w₀_eq, ← hc.C₅_eq, ← hc.a₀_eq,
      ← hc.B_good_eq] at hgood
    obtain ⟨hE_good, hall_good⟩ := hgood (le_min hs1_a hs1_b) hs1_c w hw hw_norm hr1_gt.le hr1_le hrho
    let W : Submodule ℂ (Cn n) := S.E.map (matrixToCLM (holJacMatrix D.ψ w)).toLinearMap
    have hinj : Function.Injective (matrixToCLM (holJacMatrix D.ψ w)).toLinearMap :=
      injective_matrixToCLM_of_det_ne_zero (D.det_ne_zero w hw)
    have hW_dim : Module.finrank ℂ W = W8.topDim n q := by
      rw [show W = S.E.map (matrixToCLM (holJacMatrix D.ψ w)).toLinearMap from rfl,
        ← (Submodule.equivMapOfInjective _ hinj S.E).finrank_eq, S.finrank_E, W8.Setting.d, hSq]
    let a_cf : ℝ := hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹
    let b_cf : ℝ := hc.B' * deriv W8.cutoffH (W8.precursor D w) * δ ^ (-(15 : ℝ) / 4)
    have hb_cf : 0 ≤ b_cf := by
      dsimp [b_cf]
      exact mul_nonneg (mul_nonneg hc.B'_nonneg hdh_nn) (Real.rpow_nonneg hδ_pos.le _)
    have hW_lower : ∀ s ∈ W, a_cf * M.normSq z s ≤ W8.hessianDiag lam z s := by
      intro s hsW
      obtain ⟨t, htE, rfl⟩ := hsW
      set s0 : Cn n := matrixToCLM (holJacMatrix D.ψ w) t
      change a_cf * M.normSq z s0 ≤ W8.hessianDiag lam z s0
      have hJ_eq : matrixToCLM (holJacMatrix D.ψ w)⁻¹ s0 = t :=
        matrixToCLM_inv_mul_apply (D.det_ne_zero w hw) t
      have hs0_bound := (hball_D.1 w hw).2 s0
      rw [← hc.C_A_eq, hJ_eq] at hs0_bound
      have hCA_CN_pos : 0 < hc.C_A * K.C_N := mul_pos hCA_pos K.C_N_pos
      have hs0_le : ‖s0‖ ≤ (hc.C_A * K.C_N) * ‖t‖ :=
        ((div_le_iff₀ hCA_CN_pos).mp hs0_bound.1).trans (le_of_eq (mul_comm _ _))
      have hnormSq_le : M.normSq z s0 ≤ (hc.C_A * K.C_N * C_g) ^ 2 * ‖t‖ ^ 2 := by
        have hup := M.normSq_upper hzU s0
        rw [hMC_g] at hup
        have hsq : ‖s0‖ ^ 2 ≤ ((hc.C_A * K.C_N) * ‖t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg s0) hs0_le 2
        calc
          M.normSq z s0 ≤ C_g ^ 2 * ‖s0‖ ^ 2 := hup
          _ ≤ C_g ^ 2 * ((hc.C_A * K.C_N) * ‖t‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (sq_nonneg C_g)
          _ = (hc.C_A * K.C_N * C_g) ^ 2 * ‖t‖ ^ 2 := by ring
      have hCACNCg_pos : 0 < hc.C_A * K.C_N * C_g := mul_pos hCA_CN_pos (lt_of_lt_of_le zero_lt_one hC_g)
      have ha'_norm : hc.a' * M.normSq z s0 ≤ hc.a₀ * ‖t‖ ^ 2 := by
        rw [hc.a'_eq]
        have hinv_nn : 0 ≤ (hc.C_A * K.C_N * C_g)⁻¹ ^ 2 := sq_nonneg _
        calc
          hc.a₀ * (hc.C_A * K.C_N * C_g)⁻¹ ^ 2 * M.normSq z s0
              ≤ hc.a₀ * (hc.C_A * K.C_N * C_g)⁻¹ ^ 2 * ((hc.C_A * K.C_N * C_g) ^ 2 * ‖t‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hnormSq_le (mul_nonneg hc.a₀_pos.le hinv_nn)
          _ = hc.a₀ * ‖t‖ ^ 2 := by field_simp [hCACNCg_pos.ne', K.C_N_pos.ne']
      have hE_t := hE_good t htE
      have h1 : a_cf * M.normSq z s0 ≤
          deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w t := by
        have hcoeff_nn : 0 ≤ deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ :=
          mul_nonneg hdh_nn (inv_nonneg.mpr (pow_nonneg hδ_pos.le 4))
        calc
          a_cf * M.normSq z s0
              = deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ * (hc.a' * M.normSq z s0) := by
                dsimp [a_cf]; ring
          _ ≤ deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ * (hc.a₀ * ‖t‖ ^ 2) :=
                mul_le_mul_of_nonneg_left ha'_norm hcoeff_nn
          _ = deriv W8.cutoffH (W8.precursor D w) * (hc.a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) := by ring
          _ ≤ deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w t :=
                mul_le_mul_of_nonneg_left hE_t hdh_nn
      have hterm2_nn :
          0 ≤ deriv (deriv W8.cutoffH) (W8.precursor D w) *
            ‖W8.dReal (W8.precursor D) w t‖ ^ 2 :=
        mul_nonneg (hh_d2_nn _) (sq_nonneg _)
      rw [hhess_eq s0]
      change deriv W8.cutoffH (W8.precursor D w) *
          W8.hessianDiag (W8.precursor D) w (matrixToCLM (holJacMatrix D.ψ w)⁻¹ s0) +
          deriv (deriv W8.cutoffH) (W8.precursor D w) *
          ‖W8.dReal (W8.precursor D) w (matrixToCLM (holJacMatrix D.ψ w)⁻¹ s0)‖ ^ 2 ≥
          a_cf * M.normSq z s0
      rw [hJ_eq]
      linarith only [h1, hterm2_nn]
    have hall_lower : ∀ s : Cn n, -b_cf * M.normSq z s ≤ W8.hessianDiag lam z s := by
      intro s
      set t : Cn n := matrixToCLM (holJacMatrix D.ψ w)⁻¹ s
      have ht_bound := (hball_D.1 w hw).2 s
      rw [← hc.C'_A_eq] at ht_bound
      have ht_sq : ‖t‖ ^ 2 ≤ (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2 := by
        have hle1 : ‖t‖ ≤ (hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖ := by
          simpa [div_eq_mul_inv] using ht_bound.2
        have hsq1 : ‖t‖ ^ 2 ≤ ((hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg t) hle1 2
        have hrpow_sq : (δ ^ (-(1 : ℝ) / 4)) ^ 2 = δ ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ_pos.le]
          norm_num
        calc
          ‖t‖ ^ 2 ≤ ((hc.C'_A / K.c_N) * δ ^ (-(1 : ℝ) / 4) * ‖s‖) ^ 2 := hsq1
          _ = (hc.C'_A / K.c_N) ^ 2 * (δ ^ (-(1 : ℝ) / 4)) ^ 2 * ‖s‖ ^ 2 := by ring
          _ = (hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2 := by rw [hrpow_sq]
      have hs_sq : ‖s‖ ^ 2 ≤ c_g⁻¹ ^ 2 * M.normSq z s := by
        have hns := M.normSq_lower hzU s
        rw [hMc_g] at hns
        calc
          ‖s‖ ^ 2 = c_g⁻¹ ^ 2 * (c_g ^ 2 * ‖s‖ ^ 2) := by field_simp [hc_g_pos.ne']
          _ ≤ c_g⁻¹ ^ 2 * M.normSq z s := mul_le_mul_of_nonneg_left hns (sq_nonneg _)
      have hrpow_mul : δ ^ (-(13 : ℝ) / 4) * δ ^ (-(1 : ℝ) / 2) = δ ^ (-(15 : ℝ) / 4) := by
        rw [← Real.rpow_add hδ_pos]
        norm_num
      have hBgood_t : hc.B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤
          hc.B' * δ ^ (-(15 : ℝ) / 4) * M.normSq z s := by
        have hrp1 : 0 ≤ δ ^ (-(13 : ℝ) / 4) := Real.rpow_nonneg hδ_pos.le _
        have hrp2 : 0 ≤ δ ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hδ_pos.le _
        have hcn_nn : 0 ≤ (hc.C'_A / K.c_N) ^ 2 := sq_nonneg _
        calc
          hc.B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2
              ≤ hc.B_good * δ ^ (-(13 : ℝ) / 4) * ((hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ 2) :=
                mul_le_mul_of_nonneg_left ht_sq (mul_nonneg hc.B_good_nonneg hrp1)
          _ ≤ hc.B_good * δ ^ (-(13 : ℝ) / 4) *
                ((hc.C'_A / K.c_N) ^ 2 * δ ^ (-(1 : ℝ) / 2) * (c_g⁻¹ ^ 2 * M.normSq z s)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hs_sq (mul_nonneg hcn_nn hrp2))
                  (mul_nonneg hc.B_good_nonneg hrp1)
          _ = (hc.B_good * (hc.C'_A / K.c_N) ^ 2 * c_g⁻¹ ^ 2) *
                (δ ^ (-(13 : ℝ) / 4) * δ ^ (-(1 : ℝ) / 2)) * M.normSq z s := by ring
          _ = hc.B' * δ ^ (-(15 : ℝ) / 4) * M.normSq z s := by
                rw [hrpow_mul, ← hc.B'_eq]
      have hall_t := hall_good t
      have h_prod1 :
          -b_cf * M.normSq z s ≤
            deriv W8.cutoffH (W8.precursor D w) * (-hc.B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hBgood_t hdh_nn
        have heq : deriv W8.cutoffH (W8.precursor D w) * (hc.B' * δ ^ (-(15 : ℝ) / 4) * M.normSq z s) =
            b_cf * M.normSq z s := by
          dsimp [b_cf]; ring
        linarith only [hmul, heq]
      have h_prod2 :
          deriv W8.cutoffH (W8.precursor D w) * (-hc.B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2) ≤
            deriv W8.cutoffH (W8.precursor D w) * W8.hessianDiag (W8.precursor D) w t :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hall_t) hdh_nn
      have hterm2_nn :
          0 ≤ deriv (deriv W8.cutoffH) (W8.precursor D w) *
            ‖W8.dReal (W8.precursor D) w t‖ ^ 2 :=
        mul_nonneg (hh_d2_nn _) (sq_nonneg _)
      rw [hhess_eq s]
      linarith only [h_prod1, h_prod2, hterm2_nn]
    have hlam_near : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U :=
      ⟨O, hO_open, hcl_sub ⟨hzcl, hzU⟩, step3.2.of_le (by norm_num)⟩
    have hcf := (W8.cfTransfer hq1 hqn (M.posDef_on_U₀ hzU) hlam_near a_cf hb_cf
      hW_dim hW_lower hall_lower).2
    have h_lb :
        (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ ≤
          a_cf - ((q : ℝ) - 1) * b_cf := by
      have hrpow_split : δ ^ (-(15 : ℝ) / 4) = δ ^ ((1 : ℝ) / 4) * (δ ^ 4)⁻¹ := by
        rw [← Real.rpow_natCast δ 4, ← Real.rpow_neg hδ_pos.le, ← Real.rpow_add hδ_pos]
        norm_num
      have hdiff_eq :
          a_cf - ((q : ℝ) - 1) * b_cf =
            deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ *
              (hc.a' - ((q : ℝ) - 1) * hc.B' * δ ^ ((1 : ℝ) / 4)) := by
        dsimp [a_cf, b_cf]
        rw [hrpow_split]
        ring
      rw [hdiff_eq]
      have ha_half : (1 / 2 : ℝ) * hc.a' ≤ hc.a' - ((q : ℝ) - 1) * hc.B' * δ ^ ((1 : ℝ) / 4) := by
        linarith only [hs2]
      have hcoeff_nn : 0 ≤ deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ :=
        mul_nonneg hdh_nn (inv_nonneg.mpr (pow_nonneg hδ_pos.le 4))
      calc
        (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹
            = deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ * ((1 / 2 : ℝ) * hc.a') := by ring
        _ ≤ deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ *
              (hc.a' - ((q : ℝ) - 1) * hc.B' * δ ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left ha_half hcoeff_nn
    have hres := W8.HqGe_mono (M.posDef_on_U₀ hzU) h_lb hcf
    simpa [W8.MetricData.HqGe, hSq] using hres
  -- Steps 9-19: Projection estimate and drop.
  have step9_19 :
      ∀ z ∈ closure S.Ω ∩ Z_lam, -δ ^ 5 ≤ S.r z → S.r z ≤ 0 →
        let w := ψInv z
        z ∈ Metric.ball S.z₀ ρ_π ∧
        S.pi z ∈ frontier S.Ω ∧
        ‖z - S.pi z‖ ≤ C_π * δ ^ 5 ∧
        ‖S.pi z - a‖ < Real.rpow δ ((1 : ℝ) / 2) ∧
        ψInv (S.pi z) ∈ unitPolydisc n ∧
        D.ψ (ψInv (S.pi z)) = S.pi z ∧
        |D.r₁ w| ≤ δ ^ 4 / 4 ∧
        (δ ^ 4 / 4 < D.rho w → S.pi z ∈ P) := by
    intro z ⟨hzcl, hzZlam⟩ hr_ge hr_le
    dsimp only
    set w : Cn n := ψInv z
    have hzD34 : z ∈ D.ψ '' D34 := hZlam_sub_D34 hzZlam
    have hwD34 : w ∈ D34 := hψInv_maps hzD34
    have hw_disc : w ∈ unitPolydisc n := hD34_sub hwD34
    have hψw : D.ψ w = z := hInv_right z (Set.image_mono hD34_sub hzD34)
    -- Step 9: z ∈ B_{ρ_π}(z₀).
    have hza_le : ‖z - a‖ ≤ hc.C_A * δ := by
      have hcb : z ∈ Metric.closedBall a (hc.C_A * δ) := by
        rw [hc.C_A_eq]
        exact hball_δ.2.1 hzZlam
      simpa [Metric.mem_closedBall, dist_eq_norm] using hcb
    have hCAδ_pos : 0 < hc.C_A * δ := mul_pos hCA_pos hδ_pos
    have hz_ball : z ∈ Metric.ball S.z₀ ρ_π := by
      have ha_ball : ‖a - S.z₀‖ < ρ_π / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using ha.2
      have hCAδ_le : hc.C_A * δ ≤ ρ_π / 2 := by linarith only [hs6, hCAδ_pos]
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖z - S.z₀‖ = ‖(z - a) + (a - S.z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - a‖ + ‖a - S.z₀‖ := norm_add_le _ _
        _ < hc.C_A * δ + ρ_π / 2 := add_lt_add_of_le_of_lt hza_le ha_ball
        _ ≤ ρ_π / 2 + ρ_π / 2 := add_le_add_left hCAδ_le _
        _ = ρ_π := add_halves ρ_π
    -- Step 10: π(z) ∈ bΩ and ‖z - π(z)‖ ≤ C_π δ⁵.
    obtain ⟨hpi_mem, hpi_dist⟩ := hpi z ⟨hzcl, hz_ball⟩
    have hpi_front : S.pi z ∈ frontier S.Ω := hpi_mem.1
    have hrz_abs : |S.r z| ≤ δ ^ 5 := by
      rw [abs_of_nonpos hr_le]
      linarith only [hr_ge]
    have hzpi_le5 : ‖z - S.pi z‖ ≤ C_π * δ ^ 5 :=
      hpi_dist.trans (mul_le_mul_of_nonneg_left hrz_abs (zero_le_one.trans hC_π))
    -- Step 11: ‖z - π(z)‖ ≤ C_A δ.
    have hzpi_le_CA : ‖z - S.pi z‖ ≤ hc.C_A * δ := by
      have h1 : C_π * δ ^ 5 ≤ hc.C_A * δ := by
        calc
          C_π * δ ^ 5 = (C_π * δ ^ 4) * δ := by ring
          _ ≤ hc.C_A * δ := mul_le_mul_of_nonneg_right hs4 hδ_pos.le
      exact hzpi_le5.trans h1
    -- Step 12: z, π(z) ∈ B_{3 C_A δ}(a) and ‖π(z) - a‖ < δ^{1/2}.
    have hz_ball3 : z ∈ Metric.ball a (3 * hc.C_A * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith only [hza_le, hCAδ_pos]
    have hpia_le2 : ‖S.pi z - a‖ ≤ 2 * hc.C_A * δ := by
      calc
        ‖S.pi z - a‖ = ‖(S.pi z - z) + (z - a)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖S.pi z - z‖ + ‖z - a‖ := norm_add_le _ _
        _ = ‖z - S.pi z‖ + ‖z - a‖ := by rw [norm_sub_rev]
        _ ≤ hc.C_A * δ + hc.C_A * δ := add_le_add hzpi_le_CA hza_le
        _ = 2 * hc.C_A * δ := by ring
    have hpiz_ball3 : S.pi z ∈ Metric.ball a (3 * hc.C_A * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith only [hpia_le2, hCAδ_pos]
    have hpiz_half : ‖S.pi z - a‖ < Real.rpow δ ((1 : ℝ) / 2) := by
      have h3CA_le : 3 * hc.C_A * δ ≤ Real.rpow δ ((1 : ℝ) / 2) := by
        have hrp_nn : 0 ≤ Real.rpow δ ((1 : ℝ) / 2) := Real.rpow_nonneg hδ_pos.le _
        have hδ_split : δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) = δ := by
          rw [← Real.rpow_add hδ_pos]; norm_num
        calc
          3 * hc.C_A * δ = 3 * hc.C_A * (δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2)) := by
              rw [hδ_split]
          _ = (3 * hc.C_A * δ ^ ((1 : ℝ) / 2)) * δ ^ ((1 : ℝ) / 2) := by ring
          _ ≤ 1 * δ ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hs5 hrp_nn
          _ = Real.rpow δ ((1 : ℝ) / 2) := one_mul _
      have hpia_lt3 : ‖S.pi z - a‖ < 3 * hc.C_A * δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hpiz_ball3
      exact lt_of_lt_of_le hpia_lt3 h3CA_le
    -- Step 13: Preimages via ballLemma at η₁ = 3 C_A C'_A δ.
    let η₁ : ℝ := 3 * hc.C_A * hc.C'_A * δ
    have hη₁_pos : 0 < η₁ := by
      dsimp [η₁]
      exact mul_pos (mul_pos (mul_pos (by norm_num) hCA_pos) hc.C'_A_pos) hδ_pos
    have hη₁_le : η₁ ≤ K.c_N * δ ^ ((1 : ℝ) / 4) / 2 := by
      dsimp [η₁]
      linarith only [hs3]
    have hball_η₁ := hball_D.2 hη₁_pos hη₁_le
    have hη₁_div : η₁ / hc.C'_A = 3 * hc.C_A * δ := by
      dsimp [η₁]
      field_simp [hc.C'_A_pos.ne']
    have hell_η₁_sub : D.ellipsoid η₁ ⊆ unitPolydisc n :=
      (W8.ellipsoidOpen_subset_closed D.M η₁).trans (hball_η₁.1.1.trans hball_η₁.1.2.1)
    have hball3_sub_img : Metric.ball a (3 * hc.C_A * δ) ⊆ D.ψ '' unitPolydisc n := by
      have h1 : Metric.ball a (3 * hc.C_A * δ) ⊆ D.ψ '' D.ellipsoid η₁ := by
        rw [← hη₁_div]
        simpa [← hc.C'_A_eq] using hball_η₁.2.2.1
      exact h1.trans (Set.image_mono hell_η₁_sub)
    set w_b : Cn n := ψInv (S.pi z)
    have hw_b_disc : w_b ∈ unitPolydisc n := hInv_maps (hball3_sub_img hpiz_ball3)
    have hψw_b : D.ψ w_b = S.pi z := hInv_right (S.pi z) (hball3_sub_img hpiz_ball3)
    -- Step 14: Lipschitz bound ‖w - w_b‖ ≤ C_6 δ^{19/4}.
    have hwwb_le : ‖w - w_b‖ ≤ hc.C_6 * δ ^ ((19 : ℝ) / 4) := by
      have hz_bη : z ∈ Metric.ball a (η₁ / (↑n.factorial * K.C_N ^ (n - 1) / K.c_N)) := by
        rw [← hc.C'_A_eq, hη₁_div]; exact hz_ball3
      have hpiz_bη : S.pi z ∈ Metric.ball a (η₁ / (↑n.factorial * K.C_N ^ (n - 1) / K.c_N)) := by
        rw [← hc.C'_A_eq, hη₁_div]; exact hpiz_ball3
      have hlip := hball_η₁.2.2.2 z hz_bη (S.pi z) hpiz_bη
      rw [← hc.C'_A_eq] at hlip
      have hcoef_nn : 0 ≤ hc.C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) :=
        mul_nonneg (mul_nonneg hc.C'_A_pos.le (inv_nonneg.mpr K.c_N_pos.le))
          (Real.rpow_nonneg hδ_pos.le _)
      have hpow19 : δ ^ (-(1 : ℝ) / 4) * δ ^ 5 = δ ^ ((19 : ℝ) / 4) := by
        rw [← Real.rpow_natCast δ 5, ← Real.rpow_add hδ_pos]
        norm_num
      calc
        ‖w - w_b‖ ≤ hc.C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖z - S.pi z‖ := hlip
        _ ≤ hc.C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * (C_π * δ ^ 5) :=
            mul_le_mul_of_nonneg_left hzpi_le5 hcoef_nn
        _ = (hc.C'_A * K.c_N⁻¹ * C_π) * (δ ^ (-(1 : ℝ) / 4) * δ ^ 5) := by ring
        _ = hc.C_6 * δ ^ ((19 : ℝ) / 4) := by rw [← hc.C_6_eq, hpow19]
    -- Step 15: |r₁(w)| ≤ δ⁴ / 4.
    have hr1_wb : D.r₁ w_b = 0 :=
      (D.r₁_eq_zero_iff hw_b_disc).mpr (by rw [hψw_b]; exact hpi_front)
    have hr1_abs : |D.r₁ w| ≤ δ ^ 4 / 4 := by
      have htay := (W8.taylorBounds (D.smooth_r₁.of_le (by norm_num)) K.one_le_C_N D.wirt_r₁_le
        hw_disc hw_b_disc 0 0).1
      rw [← hc.C_H_eq, hr1_wb, sub_zero] at htay
      have hCH_nn : 0 ≤ hc.C_H := by
        rw [hc.C_H_eq]; have := K.C_N_pos.le; positivity
      have hpow19_split : δ ^ ((19 : ℝ) / 4) = δ ^ ((3 : ℝ) / 4) * δ ^ 4 := by
        rw [← Real.rpow_natCast δ 4, ← Real.rpow_add hδ_pos]
        norm_num
      calc
        |D.r₁ w| ≤ hc.C_H * ‖w - w_b‖ := htay
        _ ≤ hc.C_H * (hc.C_6 * δ ^ ((19 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hwwb_le hCH_nn
        _ = (hc.C_H * hc.C_6 * δ ^ ((3 : ℝ) / 4)) * δ ^ 4 := by rw [hpow19_split]; ring
        _ ≤ (1 / 4 : ℝ) * δ ^ 4 := mul_le_mul_of_nonneg_right hs8 (pow_nonneg hδ_pos.le 4)
        _ = δ ^ 4 / 4 := by ring
    -- Steps 16-19: Drop when ρ(w) > δ⁴ / 4.
    have hdrop_rho : δ ^ 4 / 4 < D.rho w → S.pi z ∈ P := by
      intro hrho_gt
      let vec : Cn n → Cn n := fun w' => Cn.mk fun k =>
        if k ∈ D.I then (D.rk k w' : ℂ) else 0
      have hvec_norm_sq : ∀ w' : Cn n, ‖vec w'‖ ^ 2 = D.rho w' := by
        intro w'
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ k : Fin n,
            ‖(vec w') k‖ ^ 2 = if k ∈ D.I then (D.rk k w') ^ 2 else 0 := by
          intro k
          by_cases hk : k ∈ D.I
          · simp [vec, hk]
          · simp [vec, hk]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      have hvec_diff_sq : ‖vec w - vec w_b‖ ^ 2 ≤
          (Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm_le : ∀ k : Fin n,
            ‖(vec w - vec w_b) k‖ ^ 2 ≤
              if k ∈ D.I then (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 else 0 := by
          intro k
          by_cases hk : k ∈ D.I
          · have hk_mem := W8.mem_indexSetI.mp hk
            have htay_k := (W8.taylorBounds ((D.smooth_rk k hk_mem.1 hk_mem.2).of_le (by norm_num))
              K.one_le_C_N (D.wirt_rk_le k hk_mem.1 hk_mem.2) hw_disc hw_b_disc 0 0).1
            rw [← hc.C_H_eq] at htay_k
            have hCH_nn : 0 ≤ hc.C_H := by
              rw [hc.C_H_eq]; have := K.C_N_pos.le; positivity
            have hdiff_k : |D.rk k w - D.rk k w_b| ≤ hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4) :=
              htay_k.trans (by
                calc hc.C_H * ‖w - w_b‖ ≤ hc.C_H * (hc.C_6 * δ ^ ((19 : ℝ) / 4)) :=
                      mul_le_mul_of_nonneg_left hwwb_le hCH_nn
                  _ = hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4) := by ring)
            have hcomp : ‖(vec w - vec w_b) k‖ = |D.rk k w - D.rk k w_b| := by
              have hk_eq : (vec w - vec w_b) k = ((D.rk k w - D.rk k w_b : ℝ) : ℂ) := by
                simp [vec, hk]
              rw [hk_eq, Complex.norm_real, Real.norm_eq_abs]
            simp only [hk, ↓reduceIte, hcomp]
            exact pow_le_pow_left₀ (abs_nonneg _) hdiff_k 2
          · have hzero : (vec w - vec w_b) k = 0 := by
              change (if k ∈ D.I then (D.rk k w : ℂ) else 0) -
                (if k ∈ D.I then (D.rk k w_b : ℂ) else 0) = 0
              simp [hk]
            simp [hk, hzero]
        have hm_le : (D.m : ℝ) ≤ (hc.d : ℝ) := by
          rw [← hd]
          exact_mod_cast D.m_le_d
        have hCH_nn : 0 ≤ hc.C_H := by rw [hc.C_H_eq]; have := K.C_N_pos.le; positivity
        have hsq_nn : 0 ≤ (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 := sq_nonneg _
        calc
          ∑ k : Fin n, ‖(vec w - vec w_b) k‖ ^ 2
              ≤ ∑ k : Fin n, if k ∈ D.I then (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 else 0 :=
                Finset.sum_le_sum fun k _ => hterm_le k
          _ = (D.m : ℝ) * (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
              rfl
          _ ≤ (hc.d : ℝ) * (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 :=
              mul_le_mul_of_nonneg_right hm_le hsq_nn
          _ = (Real.sqrt hc.d) ^ 2 * (hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg hc.d)]
          _ = (Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4)) ^ 2 := by ring
      have hvec_diff_le : ‖vec w - vec w_b‖ ≤ δ ^ 2 / 4 := by
        have hCH_nn : 0 ≤ hc.C_H := by rw [hc.C_H_eq]; have := K.C_N_pos.le; positivity
        have hrhs_nn : 0 ≤ Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCH_nn) hc.C_6_nonneg)
            (Real.rpow_nonneg hδ_pos.le _)
        have h1 : ‖vec w - vec w_b‖ ≤ Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
          exact Real.sqrt_le_sqrt hvec_diff_sq
        have hpow_split : δ ^ ((19 : ℝ) / 4) = δ ^ ((11 : ℝ) / 4) * δ ^ 2 := by
          rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ_pos]
          norm_num
        calc
          ‖vec w - vec w_b‖ ≤ Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((19 : ℝ) / 4) := h1
          _ = (Real.sqrt hc.d * hc.C_H * hc.C_6 * δ ^ ((11 : ℝ) / 4)) * δ ^ 2 := by
              rw [hpow_split]; ring
          _ ≤ (1 / 4 : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hs7_a (sq_nonneg δ)
          _ = δ ^ 2 / 4 := by ring
      have hvec_w_gt : δ ^ 2 / 2 < ‖vec w‖ := by
        have hsq_lt : (δ ^ 2 / 2) ^ 2 < ‖vec w‖ ^ 2 := by
          rw [hvec_norm_sq w]
          linarith only [hrho_gt]
        have h1 : Real.sqrt ((δ ^ 2 / 2) ^ 2) < Real.sqrt (‖vec w‖ ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
      have hvec_wb_gt : δ ^ 2 / 4 < ‖vec w_b‖ := by
        have htri : ‖vec w‖ ≤ ‖vec w_b‖ + ‖vec w - vec w_b‖ := by
          calc
            ‖vec w‖ = ‖vec w_b + (vec w - vec w_b)‖ := by rw [add_sub_cancel]
            _ ≤ ‖vec w_b‖ + ‖vec w - vec w_b‖ := norm_add_le _ _
        linarith only [htri, hvec_w_gt, hvec_diff_le]
      have hrho_wb_gt : δ ^ 4 / 16 < D.rho w_b := by
        have hsq_lt : (δ ^ 2 / 4) ^ 2 < ‖vec w_b‖ ^ 2 :=
          pow_lt_pow_left₀ hvec_wb_gt (by positivity) (by norm_num)
        rw [hvec_norm_sq w_b] at hsq_lt
        linarith only [hsq_lt]
      have hrho_wb_le : D.rho w_b ≤ (hc.d : ℝ) * (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 := by
        have hsum_le : D.rho w_b ≤ (D.m : ℝ) * (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 := by
          calc
            D.rho w_b = ∑ k ∈ D.I, (D.rk k w_b) ^ 2 := rfl
            _ ≤ ∑ _k ∈ D.I, (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [← sq_abs (D.rk k w_b)]
                exact pow_le_pow_left₀ (abs_nonneg _) (W8.abs_rk_le_maxAbsRk hk w_b) 2
            _ = (D.m : ℝ) * (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                rfl
        have hm_le : (D.m : ℝ) ≤ (hc.d : ℝ) := by
          rw [← hd]
          exact_mod_cast D.m_le_d
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _))
      have hd_pos : (0 : ℝ) < (hc.d : ℝ) := by
        rw [← hd]
        exact_mod_cast S.one_le_d
      have hcD_le_max : K.c_D * δ ^ 4 ≤ W8.maxAbsRk D.p S.d D.rk w_b := by
        have hsq7b : 16 * (hc.d : ℝ) * K.c_D ^ 2 * δ ^ 4 ≤ 1 := by
          have h1 : (4 * Real.sqrt hc.d * K.c_D * δ ^ 2) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by have := K.c_D_pos.le; positivity) hs7_b 2
          calc
            16 * (hc.d : ℝ) * K.c_D ^ 2 * δ ^ 4
                = (4 * Real.sqrt hc.d * K.c_D * δ ^ 2) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg hc.d)]
                  ring
            _ ≤ 1 ^ 2 := h1
            _ = 1 := one_pow 2
        have hsq_chain : (K.c_D * δ ^ 4) ^ 2 < (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 := by
          have h1 : (K.c_D * δ ^ 4) ^ 2 ≤ δ ^ 4 / (16 * (hc.d : ℝ)) := by
            have h16d : (0 : ℝ) < 16 * (hc.d : ℝ) := by positivity
            rw [le_div_iff₀ h16d]
            calc
              (K.c_D * δ ^ 4) ^ 2 * (16 * (hc.d : ℝ))
                  = (16 * (hc.d : ℝ) * K.c_D ^ 2 * δ ^ 4) * δ ^ 4 := by ring
              _ ≤ 1 * δ ^ 4 := mul_le_mul_of_nonneg_right hsq7b (pow_nonneg hδ_pos.le 4)
              _ = δ ^ 4 := one_mul _
          have h2 : δ ^ 4 / (16 * (hc.d : ℝ)) < D.rho w_b / (hc.d : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hd_pos]
            nlinarith only [hrho_wb_gt, hd_pos]
          have h3 : D.rho w_b / (hc.d : ℝ) ≤ (W8.maxAbsRk D.p S.d D.rk w_b) ^ 2 :=
            (div_le_iff₀ hd_pos).mpr (by simpa [mul_comm] using hrho_wb_le)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_chain
        rw [Real.sqrt_sq (mul_nonneg K.c_D_pos.le (pow_nonneg hδ_pos.le 4)),
          Real.sqrt_sq (W8.maxAbsRk_nonneg D.p S.d D.rk w_b)] at hsqrt
        exact hsqrt.le
      have hdrop := D.drop w_b hw_b_disc (by rw [hψw_b]; exact hpi_front)
        (by rw [hψw_b]; exact hpiz_half) hcD_le_max
      rwa [hψw_b] at hdrop
    exact ⟨hz_ball, hpi_front, hzpi_le5, hpiz_half, hw_b_disc, hψw_b, hr1_abs, hdrop_rho⟩
  -- Step 20: (iii).
  have step20 :
      ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
        -δ ^ 5 ≤ S.r z → S.r z ≤ 0 → ¬ M.HqGe lam z 0 → S.pi z ∈ P := by
    intro z ⟨hzcl, hz_ball⟩ hr_ge hr_le hnot
    have hzU : z ∈ S.U₀ := by
      refine hball ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball
      linarith only [hz_ball, hρ_pos]
    have hz_not_O0 : z ∉ O₀ := by
      intro hzO0
      have hev0 : lam =ᶠ[nhds z] (0 : Cn n → ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨O₀, hO0_open.mem_nhds hzO0, fun y hy => hlam_zero y hy⟩
      have hlam_near : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U :=
        ⟨O₀, hO0_open, hzO0, (contDiffOn_const (c := (0 : ℝ))).congr (fun y hy => hlam_zero y hy)⟩
      have h_el := (W8.HqElementary hq1 hqn (M.posDef_on_U₀ hzU)
        hlam_near hlam_near le_rfl).2.1 (C := 0) le_rfl (fun s => by
        rw [hessianDiag_zero_of_eventuallyEq_zero hev0 s]
        simp)
      have h0 : M.HqGe lam z 0 := by simpa [W8.MetricData.HqGe, hSq] using h_el
      exact hnot h0
    have hzZlam : z ∈ Z_lam := by
      by_contra hnot_Z
      exact hz_not_O0 (hdiff_sub ⟨⟨hzcl, hzU⟩, hnot_Z⟩)
    have hzD34 : z ∈ D.ψ '' D34 := hZlam_sub_D34 hzZlam
    obtain ⟨hwD34, hψw, hr1_le, _, hvanish, _⟩ := step6 z ⟨hzcl, hzD34⟩
    set w : Cn n := ψInv z
    have hw_disc : w ∈ unitPolydisc n := hD34_sub hwD34
    have hg_gt : 9 / 4 < W8.precursor D w := by
      by_contra hle
      have hg_le : W8.precursor D w ≤ 9 / 4 := le_of_not_gt hle
      have hlam_near : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U :=
        ⟨O, hO_open, hcl_sub ⟨hzcl, hzU⟩, step3.2.of_le (by norm_num)⟩
      have h_el := (W8.HqElementary hq1 hqn (M.posDef_on_U₀ hzU)
        hlam_near hlam_near le_rfl).2.1 (C := 0) le_rfl (fun s => by
        rw [hvanish hg_le s]
        simp)
      have h0 : M.HqGe lam z 0 := by simpa [W8.MetricData.HqGe, hSq] using h_el
      exact hnot h0
    have hrho_gt : δ ^ 4 / 4 < D.rho w := by
      by_contra hle
      have hrho_le : D.rho w ≤ δ ^ 4 / 4 := le_of_not_gt hle
      have h8 := step8 w hw_disc hg_gt hr1_le hrho_le
      rw [hψw] at h8
      have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ := by
        have := hc.a'_pos.le
        have := hh_d1_nn (W8.precursor D w)
        positivity
      have h0 : M.HqGe lam z 0 := W8.HqGe_mono (M.posDef_on_U₀ hzU) hcoeff_nn h8
      exact hnot h0
    exact (step9_19 z ⟨hzcl, hzZlam⟩ hr_ge hr_le).2.2.2.2.2.2.2 hrho_gt
  -- Step 21: (iv).
  have step21 :
      ∀ z ∈ closure S.Ω ∩ Metric.ball a (hc.c_star * δ),
        -δ ^ 5 ≤ S.r z → S.r z ≤ 0 →
          ¬ M.HqGe lam z (hc.c_star * (δ ^ 4)⁻¹) → S.pi z ∈ P := by
    intro z ⟨hzcl, hz_ball_a⟩ hr_ge hr_le hnot
    let η₂ : ℝ := δ / 2
    have hη₂_pos : 0 < η₂ := by dsimp [η₂]; linarith only [hδ_pos]
    have hη₂_le : η₂ ≤ K.c_N * δ ^ ((1 : ℝ) / 4) / 2 := by
      dsimp [η₂]; linarith only [hδ_ball_le, hδ_pos]
    have hball_η₂ := hball_D.2 hη₂_pos hη₂_le
    have hz_ball_η₂ : z ∈ Metric.ball a (η₂ / (↑n.factorial * K.C_N ^ (n - 1) / K.c_N)) := by
      rw [← hc.C'_A_eq]
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball_a ⊢
      have hc_le : hc.c_star * δ ≤ η₂ / hc.C'_A := by
        dsimp [η₂]
        have h1 := mul_le_mul_of_nonneg_right hc.c_star_le_ball hδ_pos.le
        calc
          hc.c_star * δ ≤ 1 / (2 * hc.C'_A) * δ := h1
          _ = δ / 2 / hc.C'_A := by ring
      exact lt_of_lt_of_le hz_ball_a hc_le
    obtain ⟨w, hw_ell2, hψw⟩ := hball_η₂.2.2.1 hz_ball_η₂
    have hMw_lt : ‖D.Mw w‖ < δ / 2 := hw_ell2
    have hw_ell : w ∈ D.ellipsoidClosed δ := by
      change ‖D.Mw w‖ ≤ δ
      linarith only [hMw_lt, hδ_pos]
    have hw_disc : w ∈ unitPolydisc n := hell_δ_sub hw_ell
    have hzZlam : z ∈ Z_lam := ⟨w, hw_ell, hψw⟩
    have hzU : z ∈ S.U₀ := by rw [← hψw]; exact D.mapsTo_ψ hw_disc
    have hψInv_z : ψInv z = w := by rw [← hψw]; exact hInv_left w hw_disc
    have hr1_le : D.r₁ w ≤ 0 := (D.r₁_nonpos_iff hw_disc).mpr (by rw [hψw]; exact hzcl)
    have h919 := step9_19 z ⟨hzcl, hzZlam⟩ hr_ge hr_le
    have hr1_abs : |D.r₁ w| ≤ δ ^ 4 / 4 := by
      simpa [hψInv_z] using h919.2.2.2.2.2.2.1
    have hrho_gt : δ ^ 4 / 4 < D.rho w := by
      by_contra hle
      have hrho_le : D.rho w ≤ δ ^ 4 / 4 := le_of_not_gt hle
      have hPhi_eq : W8.precursorPhi D w = 1 := by
        unfold W8.precursorPhi W8.precursorPhiWith
        refine hcut.1.2.2.1 _ ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        calc
          δ⁻¹ * ‖D.Mw w‖ ≤ δ⁻¹ * (δ / 2) := mul_le_mul_of_nonneg_left hMw_lt.le (inv_nonneg.mpr hδ_pos.le)
          _ = 1 / 2 := by field_simp [hδ_pos.ne']
      have hu_le : W8.precursorU D w ≤ 3 / 4 := by
        unfold W8.precursorU
        have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
        have h1 : (δ ^ 4)⁻¹ * D.rho w ≤ 1 / 4 := by
          calc
            (δ ^ 4)⁻¹ * D.rho w ≤ (δ ^ 4)⁻¹ * (δ ^ 4 / 4) :=
              mul_le_mul_of_nonneg_left hrho_le (inv_nonneg.mpr hδ4_pos.le)
            _ = 1 / 4 := by field_simp [hδ4_pos.ne']
        linarith only [h1]
      have hchi1_ge : 1 / 2 ≤ W8.cutoffChi1 (W8.precursorU D w) := by
        rw [hcut.2.1.2.1 _ hu_le]
        exact W8.half_le_precursorU D w
      have hexp_ge : Real.exp (-1 / 4) ≤ Real.exp (D.r₁ w / δ ^ 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
        have hr1_neg_le : -(δ ^ 4 / 4) ≤ D.r₁ w := (abs_le.mp hr1_abs).1
        rw [le_div_iff₀ hδ4_pos]
        calc
          (-1 / 4 : ℝ) * δ ^ 4 = -(δ ^ 4 / 4) := by ring
          _ ≤ D.r₁ w := hr1_neg_le
      have hg_ge : 3 / 2 + Real.exp (-1 / 4) ≤ W8.precursor D w := by
        unfold W8.precursor
        linarith only [hPhi_eq, hchi1_ge, hexp_ge]
      have hg_gt : 9 / 4 < W8.precursor D w := by
        have hexp_gt : (3 / 4 : ℝ) < Real.exp (-1 / 4) := by
          have h1 := Real.add_one_lt_exp (by norm_num : (-1 / 4 : ℝ) ≠ 0)
          linarith only [h1]
        linarith only [hexp_gt, hg_ge]
      have hdh_ge : W8.cutoffHStar ≤ deriv W8.cutoffH (W8.precursor D w) :=
        hh_d1_mono hg_ge
      have h8 := step8 w hw_disc hg_gt hr1_le hrho_le
      rw [hψw] at h8
      have hcstar_le : hc.c_star * (δ ^ 4)⁻¹ ≤
          (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) * (δ ^ 4)⁻¹ := by
        have h1 : hc.c_star ≤ (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) := by
          have h2 : (1 / 2 : ℝ) * hc.a' * W8.cutoffHStar ≤
              (1 / 2 : ℝ) * hc.a' * deriv W8.cutoffH (W8.precursor D w) :=
            mul_le_mul_of_nonneg_left hdh_ge (by have := hc.a'_pos.le; positivity)
          linarith only [hc.c_star_le_slope, h2]
        exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hδ_pos.le 4))
      exact hnot (W8.HqGe_mono (M.posDef_on_U₀ hzU) hcstar_le h8)
    rw [← hψInv_z] at hrho_gt
    exact h919.2.2.2.2.2.2.2 hrho_gt
  refine ⟨O, lam, hO_open, hcl_sub, step3.2,
    ⟨Z_lam, O₀, hZlam_comp, hZlam_ball, hO0_open, hO0_sub, hdiff_sub, hlam_zero⟩,
    step5, step20, step21, step7⟩

end Catlin.C87

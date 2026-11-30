import Catlin.C87.W8a.LWData
import Catlin.Cited.Adjugate
import Catlin.Cited.HolomorphicInverseFunction
import Catlin.Cited.MeanValue

set_option autoImplicit false

open Catlin
open scoped Topology

namespace Catlin.C87.W8

section Helpers

private theorem matrixToCLM_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    matrixToCLM (X * Y) = (matrixToCLM X).comp (matrixToCLM Y) := by
  rw [← matrixToCLM_clmMatrix ((matrixToCLM X).comp (matrixToCLM Y)), clmMatrix_comp,
    clmMatrix_matrixToCLM, clmMatrix_matrixToCLM]

private theorem matrixToCLM_one {n : ℕ} :
    matrixToCLM (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Cn n) := by
  rw [← clmMatrix_id n, matrixToCLM_clmMatrix]

private theorem matrixToCLM_diagMatrix_M {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (t : Cn n) :
    matrixToCLM (diagMatrix D.M) t = D.Mw t :=
  diagCLM_apply_eq D.M t

private theorem Mw_smul_real {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n}
    {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (c : ℝ) (w : Cn n) :
    D.Mw (c • w) = c • D.Mw w := by
  change diagScale D.M (c • w) = c • diagScale D.M w
  rw [← diagCLM_apply_eq D.M (c • w), ← diagCLM_apply_eq D.M w]
  exact (diagCLM D.M).map_smul_of_tower c w

private theorem norm_Mw_le {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (t : Cn n) :
    ‖D.Mw t‖ ≤ K.C_N * ‖t‖ := by
  have hnonneg : 0 ≤ K.C_N * ‖t‖ := mul_nonneg K.C_N_pos.le (norm_nonneg t)
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg]
  calc
    ‖D.Mw t‖ ^ 2
        = ∑ j : Fin n, (D.M j) ^ 2 * ‖t j‖ ^ 2 := norm_sq_diagScale D.M t
    _ ≤ ∑ j : Fin n, K.C_N ^ 2 * ‖t j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (D.M_pos j).le (D.M_upper j) 2) (sq_nonneg _)
    _ = K.C_N ^ 2 * ‖t‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    _ = (K.C_N * ‖t‖) ^ 2 := by ring

private theorem scale_mul_norm_le_norm_Mw {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (t : Cn n) :
    (K.c_N * δ ^ ((1 : ℝ) / 4)) * ‖t‖ ≤ ‖D.Mw t‖ := by
  set m₀ : ℝ := K.c_N * δ ^ ((1 : ℝ) / 4)
  have hm₀_pos : 0 < m₀ := mul_pos K.c_N_pos (Real.rpow_pos_of_pos D.δ_pos _)
  have hm₀_nonneg : 0 ≤ m₀ * ‖t‖ := mul_nonneg hm₀_pos.le (norm_nonneg t)
  rw [← sq_le_sq₀ hm₀_nonneg (norm_nonneg _)]
  calc
    (m₀ * ‖t‖) ^ 2
        = m₀ ^ 2 * ‖t‖ ^ 2 := mul_pow m₀ ‖t‖ 2
    _ = ∑ j : Fin n, m₀ ^ 2 * ‖t j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    _ ≤ ∑ j : Fin n, (D.M j) ^ 2 * ‖t j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hm₀_pos.le (D.M_lower j) 2) (sq_nonneg _)
    _ = ‖D.Mw t‖ ^ 2 := (norm_sq_diagScale D.M t).symm

private theorem norm_le_inv_scale_mul_Mw {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (t : Cn n) :
    ‖t‖ ≤ K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖D.Mw t‖ := by
  set m₀ : ℝ := K.c_N * δ ^ ((1 : ℝ) / 4)
  have hm₀_pos : 0 < m₀ := mul_pos K.c_N_pos (Real.rpow_pos_of_pos D.δ_pos _)
  have hle : ‖t‖ ≤ m₀⁻¹ * ‖D.Mw t‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hm₀_pos]
    exact scale_mul_norm_le_norm_Mw D t
  have hinv : m₀⁻¹ = K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) := by
    dsimp [m₀]
    rw [mul_inv_rev, mul_comm, neg_div, Real.rpow_neg D.δ_pos.le]
  rwa [hinv] at hle

private noncomputable def normJac {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (w : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => holJacMatrix D.ψ w i j / (D.M j : ℂ)

private theorem normJac_mul_diagMatrix {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) (w : Cn n) :
    normJac D w * diagMatrix D.M = holJacMatrix D.ψ w := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [normJac, diagMatrix, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (D.M_pos k).ne')]
  · intro j _ hjk
    simp [diagMatrix, Matrix.diagonal_apply_ne _ hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private theorem norm_normJac_le {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    ∀ i j : Fin n, ‖normJac D w i j‖ ≤ K.C_N := by
  intro i j
  simp only [normJac, Matrix.of_apply, holJacMatrix_apply, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (D.M_pos j)]
  exact (div_le_iff₀ (D.M_pos j)).mpr (D.dz_ψ_le i j w hw)

private theorem c_N_le_norm_det_normJac {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) :
    K.c_N ≤ ‖(normJac D w).det‖ := by
  have hprod_pos : 0 < ∏ j : Fin n, D.M j := Finset.prod_pos fun j _ => D.M_pos j
  have hdet_mul : (holJacMatrix D.ψ w).det = (normJac D w).det * (diagMatrix D.M).det := by
    rw [← normJac_mul_diagMatrix D w, Matrix.det_mul]
  have hdiag_det : (diagMatrix D.M).det = ((∏ j : Fin n, D.M j : ℝ) : ℂ) := by
    simp [diagMatrix, Matrix.det_diagonal]
  have hnorm_eq : ‖(holJacMatrix D.ψ w).det‖ = ‖(normJac D w).det‖ * (∏ j : Fin n, D.M j) := by
    rw [hdet_mul, hdiag_det, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hprod_pos]
  have hge := D.det_ge w hw
  rw [hnorm_eq] at hge
  exact le_of_mul_le_mul_right hge hprod_pos

private theorem matrixToCLM_holJac_eq_normJac_Mw {n : ℕ} {S : Setting n} {K : LWClass}
    {a : Cn n} {δ : ℝ} {P : Set (Cn n)} (D : LWData S K a δ P) (w t : Cn n) :
    matrixToCLM (holJacMatrix D.ψ w) t = matrixToCLM (normJac D w) (D.Mw t) := by
  rw [← normJac_mul_diagMatrix D w, matrixToCLM_mul, ContinuousLinearMap.comp_apply,
    matrixToCLM_diagMatrix_M]

private theorem ballLemma_partA {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) :
    let C_A : ℝ := (n : ℝ) * K.C_N
    let C'_A : ℝ := (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
    ∀ w ∈ unitPolydisc n,
      (∀ t : Cn n,
        ‖matrixToCLM (holJacMatrix D.ψ w) t‖ ≤ C_A * ‖D.Mw t‖ ∧
        C_A * ‖D.Mw t‖ ≤ C_A * K.C_N * ‖t‖ ∧
        ‖D.Mw t‖ ≤ C'_A * ‖matrixToCLM (holJacMatrix D.ψ w) t‖) ∧
      (∀ s : Cn n,
        ‖s‖ / (C_A * K.C_N) ≤ ‖matrixToCLM (holJacMatrix D.ψ w)⁻¹ s‖ ∧
        ‖matrixToCLM (holJacMatrix D.ψ w)⁻¹ s‖ ≤
          C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖s‖) := by
  intro C_A C'_A w hw
  have hA_entry := norm_normJac_le D hw
  have hA_det := c_N_le_norm_det_normJac D hw
  have hA_det_ne : (normJac D w).det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hA_det
    linarith [K.c_N_pos]
  have hA_op : ‖matrixToCLM (normJac D w)‖ ≤ C_A :=
    Catlin.Cited.adjugate_opNorm_clm_le (normJac D w) (matrixToCLM (normJac D w))
      (matrixToCLM_apply _) K.C_N_pos.le hA_entry
  have hA_inv_op : ‖matrixToCLM (normJac D w)⁻¹‖ ≤ C'_A :=
    (Catlin.Cited.adjugate_opNorm_clm_inv_le (normJac D w) (matrixToCLM (normJac D w)⁻¹)
      (matrixToCLM_apply _) K.C_N_pos.le hA_entry K.c_N_pos hA_det).2
  have hpart_t : ∀ t : Cn n,
      ‖matrixToCLM (holJacMatrix D.ψ w) t‖ ≤ C_A * ‖D.Mw t‖ ∧
      C_A * ‖D.Mw t‖ ≤ C_A * K.C_N * ‖t‖ ∧
      ‖D.Mw t‖ ≤ C'_A * ‖matrixToCLM (holJacMatrix D.ψ w) t‖ := by
    intro t
    have h1 : ‖matrixToCLM (holJacMatrix D.ψ w) t‖ ≤ C_A * ‖D.Mw t‖ := by
      rw [matrixToCLM_holJac_eq_normJac_Mw]
      exact ((matrixToCLM (normJac D w)).le_opNorm (D.Mw t)).trans
        (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
    have h2 : C_A * ‖D.Mw t‖ ≤ C_A * K.C_N * ‖t‖ := by
      have hCA_nonneg : 0 ≤ C_A := mul_nonneg (Nat.cast_nonneg n) K.C_N_pos.le
      calc
        C_A * ‖D.Mw t‖ ≤ C_A * (K.C_N * ‖t‖) :=
          mul_le_mul_of_nonneg_left (norm_Mw_le D t) hCA_nonneg
        _ = C_A * K.C_N * ‖t‖ := (mul_assoc _ _ _).symm
    have h3 : ‖D.Mw t‖ ≤ C'_A * ‖matrixToCLM (holJacMatrix D.ψ w) t‖ := by
      have hinv_mul := (Catlin.Cited.adjugate_of_det_ne_zero hA_det_ne).2.2.2.2
      have hcancel : matrixToCLM (normJac D w)⁻¹ (matrixToCLM (normJac D w) (D.Mw t)) = D.Mw t := by
        rw [← ContinuousLinearMap.comp_apply, ← matrixToCLM_mul, hinv_mul, matrixToCLM_one,
          ContinuousLinearMap.id_apply]
      calc
        ‖D.Mw t‖ = ‖matrixToCLM (normJac D w)⁻¹ (matrixToCLM (normJac D w) (D.Mw t))‖ := by
              rw [hcancel]
        _ ≤ ‖matrixToCLM (normJac D w)⁻¹‖ * ‖matrixToCLM (normJac D w) (D.Mw t)‖ :=
              (matrixToCLM (normJac D w)⁻¹).le_opNorm _
        _ ≤ C'_A * ‖matrixToCLM (holJacMatrix D.ψ w) t‖ := by
              rw [matrixToCLM_holJac_eq_normJac_Mw]
              exact mul_le_mul_of_nonneg_right hA_inv_op (norm_nonneg _)
    exact ⟨h1, h2, h3⟩
  refine ⟨hpart_t, fun s => ?_⟩
  let t : Cn n := matrixToCLM (holJacMatrix D.ψ w)⁻¹ s
  have hmul_inv := (Catlin.Cited.adjugate_of_det_ne_zero (D.det_ne_zero w hw)).2.2.2.1
  have hJt : matrixToCLM (holJacMatrix D.ψ w) t = s := by
    dsimp [t]
    rw [← ContinuousLinearMap.comp_apply, ← matrixToCLM_mul, hmul_inv, matrixToCLM_one,
      ContinuousLinearMap.id_apply]
  obtain ⟨h1, h2, h3⟩ := hpart_t t
  rw [hJt] at h1 h3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr S.n_pos
  have hCA_pos : 0 < C_A * K.C_N := mul_pos (mul_pos hn_pos K.C_N_pos) K.C_N_pos
  have h4 : ‖s‖ / (C_A * K.C_N) ≤ ‖t‖ := by
    rw [div_le_iff₀ hCA_pos]
    calc
      ‖s‖ ≤ C_A * K.C_N * ‖t‖ := h1.trans h2
      _ = ‖t‖ * (C_A * K.C_N) := mul_comm _ _
  have h5 : ‖t‖ ≤ C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖s‖ := by
    have hinv_sc : 0 ≤ K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) :=
      mul_nonneg (inv_nonneg.mpr K.c_N_pos.le) (Real.rpow_nonneg D.δ_pos.le _)
    calc
      ‖t‖ ≤ K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖D.Mw t‖ := norm_le_inv_scale_mul_Mw D t
      _ ≤ K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * (C'_A * ‖s‖) :=
          mul_le_mul_of_nonneg_left h3 hinv_sc
      _ = C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖s‖ := by ring
  exact ⟨h4, h5⟩

private theorem ballLemma_partB {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ K.c_N * δ ^ ((1 : ℝ) / 4) / 2) :
    D.ellipsoidClosed η ⊆ {w : Cn n | ∀ j : Fin n, ‖w j‖ ≤ 1 / 2} ∧
    {w : Cn n | ∀ j : Fin n, ‖w j‖ ≤ 1 / 2} ⊆ unitPolydisc n ∧
    ∀ w ∈ D.ellipsoidClosed η,
      ‖w‖ ≤ Real.sqrt n * η / (K.c_N * δ ^ ((1 : ℝ) / 4)) := by
  set m₀ : ℝ := K.c_N * δ ^ ((1 : ℝ) / 4)
  have hm₀_pos : 0 < m₀ := mul_pos K.c_N_pos (Real.rpow_pos_of_pos D.δ_pos _)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw j
    have hcoord : m₀ * ‖w j‖ ≤ η := by
      calc
        m₀ * ‖w j‖ ≤ D.M j * ‖w j‖ :=
          mul_le_mul_of_nonneg_right (D.M_lower j) (norm_nonneg _)
        _ = ‖(D.M j : ℂ) * w j‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.M_pos j)]
        _ = ‖D.Mw w j‖ := rfl
        _ ≤ ‖D.Mw w‖ := PiLp.norm_apply_le (D.Mw w) j
        _ ≤ η := hw
    have hdiv : ‖w j‖ ≤ η / m₀ := by
      rw [le_div_iff₀ hm₀_pos]
      simpa [mul_comm] using hcoord
    exact hdiv.trans (by rw [div_le_iff₀ hm₀_pos]; linarith)
  · intro w hw
    rw [mem_unitPolydisc]
    intro j
    exact (hw j).trans_lt (by norm_num)
  · intro w hw
    have hmul : m₀ * ‖w‖ ≤ η := (scale_mul_norm_le_norm_Mw D w).trans hw
    have hdiv : ‖w‖ ≤ η / m₀ := (le_div_iff₀' hm₀_pos).mpr hmul
    have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.one_le_n
      simpa using Real.sqrt_le_sqrt hn1
    have hdiv_nonneg : 0 ≤ η / m₀ := div_nonneg hη.le hm₀_pos.le
    calc
      ‖w‖ ≤ 1 * (η / m₀) := by simpa using hdiv
      _ ≤ Real.sqrt n * (η / m₀) := mul_le_mul_of_nonneg_right hsqrt_ge_one hdiv_nonneg
      _ = Real.sqrt n * η / m₀ := by ring

private theorem ballLemma_partC {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {η : ℝ}
    (hsub : D.ellipsoidClosed η ⊆ unitPolydisc n) :
    D.ψ '' D.ellipsoidClosed η ⊆ Metric.closedBall a ((n : ℝ) * K.C_N * η) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, show D.ψ w - a = D.ψ w - D.ψ 0 by rw [D.ψ_zero]]
  refine Catlin.Cited.meanValue_fderiv_complex_ray (w := w) (C := (n : ℝ) * K.C_N * η) ?_ ?_
  · intro t ht
    have ht_norm : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have htw_ell : t • w ∈ D.ellipsoidClosed η := by
      rw [LWData.ellipsoidClosed, mem_ellipsoidClosed]
      change ‖D.Mw (t • w)‖ ≤ η
      rw [Mw_smul_real, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖D.Mw w‖ ≤ 1 * η :=
          mul_le_mul ht_norm hw (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    exact D.hol_ψ.differentiableAt (isOpen_unitPolydisc.mem_nhds (hsub htw_ell))
  · intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have ht_norm : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht_icc.1], ht_icc.2⟩
    have htw_ell : t • w ∈ D.ellipsoidClosed η := by
      rw [LWData.ellipsoidClosed, mem_ellipsoidClosed]
      change ‖D.Mw (t • w)‖ ≤ η
      rw [Mw_smul_real, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖D.Mw w‖ ≤ 1 * η :=
          mul_le_mul ht_norm hw (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    have htw_disc : t • w ∈ unitPolydisc n := hsub htw_ell
    have hdiff : DifferentiableAt ℂ D.ψ (t • w) :=
      D.hol_ψ.differentiableAt (isOpen_unitPolydisc.mem_nhds htw_disc)
    rw [← Catlin.Cited.matrixToCLM_holJacMatrix hdiff]
    have hA1 := (ballLemma_partA D (t • w) htw_disc).1 w
    have hCA_nonneg : 0 ≤ (n : ℝ) * K.C_N := mul_nonneg (Nat.cast_nonneg n) K.C_N_pos.le
    exact hA1.1.trans (mul_le_mul_of_nonneg_left hw hCA_nonneg)

private theorem ballLemma_partD {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {η : ℝ} (hη : 0 < η)
    (hsub : D.ellipsoidClosed η ⊆ unitPolydisc n) :
    Metric.ball a (η / ((n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N)) ⊆ D.ψ '' D.ellipsoid η := by
  set C'_A : ℝ := (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
  let ψInv : Cn n → Cn n := Function.invFunOn D.ψ (unitPolydisc n)
  have hC'_pos : 0 < C'_A := by
    have hnf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hCN : 0 < K.C_N ^ (n - 1) := pow_pos K.C_N_pos _
    exact div_pos (mul_pos hnf hCN) K.c_N_pos
  have hEllSub : D.ellipsoid η ⊆ unitPolydisc n :=
    (ellipsoidOpen_subset_closed D.M η).trans hsub
  obtain ⟨hOpenEll, hSubImg, _, _, _⟩ :=
    Catlin.Cited.holomorphicInverseFunction_open_subset
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero
      (isOpen_ellipsoidOpen D.M η) hEllSub
  obtain ⟨_, _, _, hMapsInv, hLeft, hRight, _⟩ :=
    Catlin.Cited.holomorphicInverseFunction
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero
  have ha_mem : a ∈ D.ψ '' D.ellipsoid η :=
    ⟨0, zero_mem_ellipsoidOpen D.M hη, D.ψ_zero⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hη'_lt : C'_A * ‖z - a‖ < η := (lt_div_iff₀' hC'_pos).mp hz
  let η' : ℝ := C'_A * ‖z - a‖
  let γ : ℝ → Cn n := fun τ => a + τ • (z - a)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (z - a) τ := fun τ => by
    have hid : HasDerivAt (fun t : ℝ => t • (z - a)) ((1 : ℝ) • (z - a)) τ :=
      (hasDerivAt_id τ).smul_const (z - a)
    simpa [γ, one_smul] using hid.const_add a
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun τ => (hγ_deriv τ).continuousAt
  let T : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) τ, γ s ∈ D.ψ '' D.ellipsoid η}
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun s hs => ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    simpa [γ] using ha_mem
  have hT_bdd : BddAbove T := ⟨1, fun _ hτ => hτ.1.2⟩
  let τ₀ : ℝ := sSup T
  have hτ₀_nonneg : 0 ≤ τ₀ := le_csSup hT_bdd h0T
  have hτ₀_le_one : τ₀ ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ hτ => hτ.1.2
  have hIco : ∀ s ∈ Set.Ico (0 : ℝ) τ₀, γ s ∈ D.ψ '' D.ellipsoid η := by
    intro s hs
    obtain ⟨τ₁, hτ₁, hs_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ hs.2
    exact hτ₁.2 s ⟨hs.1, hs_lt.le⟩
  have hγτ₀ : γ τ₀ ∈ D.ψ '' D.ellipsoid η := by
    rcases eq_or_lt_of_le hτ₀_nonneg with h0 | hτ₀_pos
    · rw [← h0]
      simpa [γ] using ha_mem
    · let w : ℝ → Cn n := fun t => ψInv (γ t)
      let g₁ : ℝ → Cn n := fun t => D.Mw (w t)
      have hg₁_eq : g₁ = fun t => ((diagCLM D.M).restrictScalars ℝ) (w t) := by
        funext t
        exact (diagCLM_apply_eq D.M (w t)).symm
      have hg₁_zero : g₁ 0 = 0 := by
        have hγ0 : γ 0 = D.ψ 0 := by simp [γ, D.ψ_zero]
        have hw0 : w 0 = 0 := by
          dsimp [w, ψInv]
          rw [hγ0]
          exact hLeft 0 zero_mem_unitPolydisc
        dsimp [g₁, LWData.Mw]
        rw [hw0, diagScale_zero]
      have hg₁_deriv : ∀ s ∈ Set.Ico (0 : ℝ) τ₀,
          HasDerivAt g₁ (D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))) s ∧
          ‖D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))‖ ≤ η' := by
        intro s hs
        have hγs_img : γ s ∈ D.ψ '' unitPolydisc n := hSubImg (hIco s hs)
        obtain ⟨hws_disc, _, _, _, hHasR, _, _, _, _⟩ :=
          Catlin.Cited.holomorphicInverseFunction_fderiv_at_image
            isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero hγs_img
        have hMat : (Catlin.clmInv (fderiv ℂ D.ψ (w s))).restrictScalars ℝ =
            (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹).restrictScalars ℝ := by
          have hdiffψ : DifferentiableAt ℂ D.ψ (w s) :=
            D.hol_ψ.differentiableAt (isOpen_unitPolydisc.mem_nhds hws_disc)
          rw [Catlin.Cited.matrixToCLM_holJacMatrix_inv hdiffψ (D.det_ne_zero (w s) hws_disc)]
        have hw_deriv : HasDerivAt w (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a)) s := by
          have hcomp : HasDerivAt (ψInv ∘ γ)
              ((Catlin.clmInv (fderiv ℂ D.ψ (w s))).restrictScalars ℝ (z - a)) s :=
            hHasR.comp_hasDerivAt s (hγ_deriv s)
          rw [hMat] at hcomp
          exact hcomp
        have hg₁_s :
            HasDerivAt g₁ (D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))) s := by
          have hcomp : HasDerivAt (fun t => ((diagCLM D.M).restrictScalars ℝ) (w t))
              (((diagCLM D.M).restrictScalars ℝ) (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))) s :=
            ((diagCLM D.M).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hw_deriv
          change HasDerivAt (fun t => ((diagCLM D.M).restrictScalars ℝ) (w t))
            (diagCLM D.M (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))) s at hcomp
          rw [diagCLM_apply_eq] at hcomp
          rwa [hg₁_eq]
        have hg'_norm : ‖D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))‖ ≤ η' := by
          have hmul_inv :=
            (Catlin.Cited.adjugate_of_det_ne_zero (D.det_ne_zero (w s) hws_disc)).2.2.2.1
          have hJ_cancel :
              matrixToCLM (holJacMatrix D.ψ (w s))
                (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a)) = z - a := by
            rw [← ContinuousLinearMap.comp_apply, ← matrixToCLM_mul, hmul_inv, matrixToCLM_one,
              ContinuousLinearMap.id_apply]
          have hA3 := ((ballLemma_partA D (w s) hws_disc).1
            (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))).2.2
          rw [hJ_cancel] at hA3
          exact hA3
        exact ⟨hg₁_s, hg'_norm⟩
      have hw_mem_ell : ∀ t ∈ Set.Ico (0 : ℝ) τ₀, w t ∈ D.ellipsoidClosed η' := by
        intro t ht
        have ht_nonneg : 0 ≤ t := ht.1
        have ht_le_one : t ≤ 1 := ht.2.le.trans hτ₀_le_one
        have hg_seg : ∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivWithinAt g₁ (D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a)))
              (Set.Icc 0 t) s := fun s hs =>
          (hg₁_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).1.hasDerivWithinAt
        have hg_bound : ∀ s ∈ Set.Ico (0 : ℝ) t,
            ‖D.Mw (matrixToCLM (holJacMatrix D.ψ (w s))⁻¹ (z - a))‖ ≤ η' := fun s hs =>
          (hg₁_deriv s ⟨hs.1, lt_trans hs.2 ht.2⟩).2
        have hmv := Catlin.Cited.meanValue_segment hg_seg hg_bound t (Set.right_mem_Icc.mpr ht_nonneg)
        rw [hg₁_zero, sub_zero, sub_zero] at hmv
        have hη'_nonneg : 0 ≤ η' := mul_nonneg hC'_pos.le (norm_nonneg _)
        rw [LWData.ellipsoidClosed, mem_ellipsoidClosed]
        change ‖g₁ t‖ ≤ η'
        calc
          ‖g₁ t‖ ≤ η' * t := hmv
          _ ≤ η' * 1 := mul_le_mul_of_nonneg_left ht_le_one hη'_nonneg
          _ = η' := mul_one η'
      have hf_ne : (𝓝[<] τ₀).NeBot := nhdsLT_neBot τ₀
      have hle_prin : Filter.map w (𝓝[<] τ₀) ≤ Filter.principal (D.ellipsoidClosed η') := by
        rw [Filter.le_principal_iff, Filter.mem_map]
        filter_upwards [Ico_mem_nhdsLT hτ₀_pos] with t ht
        exact hw_mem_ell t ht
      obtain ⟨w₀, hw₀_closed, hw₀_clust⟩ :=
        (D.isCompact_ellipsoidClosed η').exists_clusterPt hle_prin
      have hw₀_ell : w₀ ∈ D.ellipsoid η :=
        lt_of_le_of_lt hw₀_closed hη'_lt
      have hw₀_disc : w₀ ∈ unitPolydisc n := hEllSub hw₀_ell
      have hψ_cont : ContinuousAt D.ψ w₀ :=
        (D.hol_ψ.differentiableAt (isOpen_unitPolydisc.mem_nhds hw₀_disc)).continuousAt
      have hψ_tend : Filter.Tendsto (D.ψ ∘ w) (𝓝[<] τ₀) (𝓝 (γ τ₀)) := by
        have hγ_tend : Filter.Tendsto γ (𝓝[<] τ₀) (𝓝 (γ τ₀)) :=
          hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine hγ_tend.congr' ?_
        filter_upwards [Ico_mem_nhdsLT hτ₀_pos] with t ht
        exact (hRight (γ t) (hSubImg (hIco t ht))).symm
      have hclust_img : ClusterPt (D.ψ w₀) (𝓝 (γ τ₀)) :=
        hw₀_clust.map hψ_cont hψ_tend
      have hψw₀_eq : D.ψ w₀ = γ τ₀ := eq_of_nhds_neBot hclust_img
      exact ⟨w₀, hw₀_ell, hψw₀_eq⟩
  have hτ₀_mem : τ₀ ∈ T := by
    refine ⟨⟨hτ₀_nonneg, hτ₀_le_one⟩, fun s hs => ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact hγτ₀
    · exact hIco s ⟨hs.1, hs_lt⟩
  have hτ₀_eq_one : τ₀ = 1 := by
    by_contra hne
    have hτ₀_lt_one : τ₀ < 1 := lt_of_le_of_ne hτ₀_le_one hne
    have hnhds : γ ⁻¹' (D.ψ '' D.ellipsoid η) ∈ 𝓝 τ₀ :=
      hγ_cont.continuousAt.preimage_mem_nhds (hOpenEll.mem_nhds hγτ₀)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hnhds
    let τ₂ : ℝ := min 1 (τ₀ + ε / 2)
    have hτ₀_lt_τ₂ : τ₀ < τ₂ := lt_min hτ₀_lt_one (by linarith)
    have hτ₂_mem : τ₂ ∈ T := by
      refine ⟨⟨hτ₀_nonneg.trans hτ₀_lt_τ₂.le, min_le_left _ _⟩, fun s hs => ?_⟩
      rcases le_or_gt s τ₀ with hs_le | hτ₀_lt_s
      · exact hτ₀_mem.2 s ⟨hs.1, hs_le⟩
      · apply hε
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτ₀_lt_s)]
        have hs_le' : s ≤ τ₀ + ε / 2 := hs.2.trans (min_le_right _ _)
        linarith
    have hτ₂_le_τ₀ : τ₂ ≤ τ₀ := le_csSup hT_bdd hτ₂_mem
    linarith
  have h1_mem : (1 : ℝ) ∈ T := hτ₀_eq_one ▸ hτ₀_mem
  simpa [γ] using h1_mem.2 1 ⟨zero_le_one, le_rfl⟩

private theorem ballLemma_partE {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ}
    {P : Set (Cn n)} (D : LWData S K a δ P) {η : ℝ}
    (hEllSub : D.ellipsoid η ⊆ unitPolydisc n)
    (hBallSub : Metric.ball a (η / ((n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N)) ⊆
      D.ψ '' D.ellipsoid η) :
    let C'_A : ℝ := (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
    let ψInv : Cn n → Cn n := Function.invFunOn D.ψ (unitPolydisc n)
    ∀ z ∈ Metric.ball a (η / C'_A), ∀ z' ∈ Metric.ball a (η / C'_A),
      ‖ψInv z - ψInv z'‖ ≤ C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖z - z'‖ := by
  intro C'_A ψInv z hz z' hz'
  have hSubU : Metric.ball a (η / C'_A) ⊆ D.ψ '' unitPolydisc n :=
    hBallSub.trans (Set.image_mono hEllSub)
  obtain ⟨_, _, hInvHol, _, _, _, _⟩ :=
    Catlin.Cited.holomorphicInverseFunction
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero
  have hC'_nonneg : 0 ≤ C'_A :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg K.C_N_pos.le _)) K.c_N_pos.le
  have hBound_nonneg : 0 ≤ C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg hC'_nonneg (inv_nonneg.mpr K.c_N_pos.le))
      (Real.rpow_nonneg D.δ_pos.le _)
  refine Catlin.Cited.meanValue_ball (𝕜 := ℂ) (hInvHol.mono hSubU) (fun x hx => ?_) hz hz'
  obtain ⟨hw_disc, _, _, _, _, _, _, _, hMat⟩ :=
    Catlin.Cited.holomorphicInverseFunction_fderiv_at_image
      isOpen_unitPolydisc D.hol_ψ D.injOn_ψ D.det_ne_zero (hSubU hx)
  rw [hMat]
  refine ContinuousLinearMap.opNorm_le_bound _ hBound_nonneg fun s => ?_
  exact ((ballLemma_partA D (ψInv x) hw_disc).2 s).2

end Helpers

/-- [c87:aux:W8-ball] Jacobian distortion bounds, ellipsoid inclusions, image-ball sandwiching, and inverse Lipschitz bound for a local weight datum. -/
theorem ballLemma {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_A : ℝ := (n : ℝ) * K.C_N
    let C'_A : ℝ := (n.factorial : ℝ) * K.C_N ^ (n - 1) / K.c_N
    let ψInv : Cn n → Cn n := Function.invFunOn D.ψ (unitPolydisc n)
    (∀ w ∈ unitPolydisc n,
      (∀ t : Cn n,
        ‖matrixToCLM (holJacMatrix D.ψ w) t‖ ≤ C_A * ‖D.Mw t‖ ∧
        C_A * ‖D.Mw t‖ ≤ C_A * K.C_N * ‖t‖ ∧
        ‖D.Mw t‖ ≤ C'_A * ‖matrixToCLM (holJacMatrix D.ψ w) t‖) ∧
      (∀ s : Cn n,
        ‖s‖ / (C_A * K.C_N) ≤ ‖matrixToCLM (holJacMatrix D.ψ w)⁻¹ s‖ ∧
        ‖matrixToCLM (holJacMatrix D.ψ w)⁻¹ s‖ ≤
          C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖s‖)) ∧
    (∀ {η : ℝ}, 0 < η → η ≤ K.c_N * δ ^ ((1 : ℝ) / 4) / 2 →
      (D.ellipsoidClosed η ⊆ {w : Cn n | ∀ j : Fin n, ‖w j‖ ≤ 1 / 2} ∧
        {w : Cn n | ∀ j : Fin n, ‖w j‖ ≤ 1 / 2} ⊆ unitPolydisc n ∧
        ∀ w ∈ D.ellipsoidClosed η,
          ‖w‖ ≤ Real.sqrt n * η / (K.c_N * δ ^ ((1 : ℝ) / 4))) ∧
      D.ψ '' D.ellipsoidClosed η ⊆ Metric.closedBall a (C_A * η) ∧
      Metric.ball a (η / C'_A) ⊆ D.ψ '' D.ellipsoid η ∧
      (∀ z ∈ Metric.ball a (η / C'_A), ∀ z' ∈ Metric.ball a (η / C'_A),
        ‖ψInv z - ψInv z'‖ ≤
          C'_A * K.c_N⁻¹ * δ ^ (-(1 : ℝ) / 4) * ‖z - z'‖)) := by
  refine ⟨ballLemma_partA D, fun {η} hη hη_le => ?_⟩
  have hB := ballLemma_partB D hη hη_le
  have hsub : D.ellipsoidClosed η ⊆ unitPolydisc n := hB.1.trans hB.2.1
  have hEllSub : D.ellipsoid η ⊆ unitPolydisc n :=
    (ellipsoidOpen_subset_closed D.M η).trans hsub
  have hC := ballLemma_partC D hsub
  have hD := ballLemma_partD D hη hsub
  have hE := ballLemma_partE D hEllSub hD
  exact ⟨hB, hC, hD, hE⟩

end Catlin.C87.W8

import Catlin.C87.W8a.Precursor
import Catlin.C87.W8a.Cutoffs
import Catlin.C87.W8a.RealChain
import Catlin.C87.W8a.HolChain
import Catlin.Cited.MeanValue

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate Topology

namespace Catlin.C87.W8

private theorem dReal_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℝ}
    {w : Cn n} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) w) (t : Cn n) :
    dReal (fun y => ∑ k ∈ s, f k y) w t = ∑ k ∈ s, dReal (f k) w t := by
  have hfc : ∀ k ∈ s, DifferentiableAt ℝ (cplx (f k)) w := fun k hk =>
    Complex.ofRealCLM.differentiableAt.comp w (hf k hk)
  have hsum : cplx (fun y => ∑ k ∈ s, f k y) = fun y => ∑ k ∈ s, cplx (f k) y := by
    funext y; simp [cplx]
  simp only [dReal, dAt_def, hsum]
  have hdz : ∀ a : Fin n, dz a (fun y => ∑ k ∈ s, cplx (f k) y) w =
      ∑ k ∈ s, dz a (cplx (f k)) w := fun a => dz_finset_sum s hfc a
  simp_rw [hdz, Finset.sum_mul]
  exact Finset.sum_comm

private theorem hessianDiag_add {n : ℕ} {u v : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (hv : ContDiffAt ℝ 2 v w) (t : Cn n) :
    hessianDiag (fun y => u y + v y) w t = hessianDiag u w t + hessianDiag v w t := by
  have huc : ContDiffAt ℝ 2 (cplx u) w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hu
  have hvc : ContDiffAt ℝ 2 (cplx v) w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hv
  have hev : ∀ k : Fin n,
      dzbar k (cplx (fun y => u y + v y)) =ᶠ[𝓝 w] fun y => dzbar k (cplx u) y + dzbar k (cplx v) y := by
    intro k
    filter_upwards [huc.eventually (by simp), hvc.eventually (by simp)] with y hyu hyv
    have hsum : cplx (fun z => u z + v z) = fun z => cplx u z + cplx v z := by
      funext z; simp [cplx]
    rw [hsum]
    exact dzbar_add k (hyu.differentiableAt (by norm_num)) (hyv.differentiableAt (by norm_num))
  have hdz : ∀ a b : Fin n,
      dz a (dzbar b (cplx (fun y => u y + v y))) w =
        dz a (dzbar b (cplx u)) w + dz a (dzbar b (cplx v)) w := by
    intro a b
    rw [dz_congr_of_eventuallyEq (hev b) a]
    exact dz_add a
      (differentiableAt_dzbar_of_contDiffAt_two huc b)
      (differentiableAt_dzbar_of_contDiffAt_two hvc b)
  have hlevi : leviAt (cplx (fun y => u y + v y)) w t t =
      leviAt (cplx u) w t t + leviAt (cplx v) w t t := by
    simp only [leviAt_def, hdz, add_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
  simp only [hessianDiag, hlevi, Complex.add_re]

private theorem hessianDiag_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℝ}
    {w : Cn n} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) w) (t : Cn n) :
    hessianDiag (fun y => ∑ k ∈ s, f k y) w t = ∑ k ∈ s, hessianDiag (f k) w t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbar0 : ∀ k : Fin n, dzbar k (cplx (fun _ : Cn n => (0 : ℝ))) = fun _ => 0 := by
      intro k
      funext y
      simp [dzbar, dzbarDir]
    simp [hessianDiag, leviAt_def, hbar0, dz, dzDir]
  | insert a s has ih =>
    have ha : ContDiffAt ℝ 2 (f a) w := hf a (Finset.mem_insert_self a s)
    have hs : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) w := fun k hk =>
      hf k (Finset.mem_insert_of_mem hk)
    have hsum : ContDiffAt ℝ 2 (fun y => ∑ k ∈ s, f k y) w :=
      ContDiffAt.sum fun k hk => hs k hk
    have heq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      funext y; exact Finset.sum_insert has
    rw [heq, hessianDiag_add ha hsum t, Finset.sum_insert has, ih hs]

/-- [c87:aux:W8-g-hessian] Repaired complex Hessian identity for Catlin's precursor g on 𝔻ⁿ and quadratic bound on HΦ. -/
theorem gHessian {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    ∀ w ∈ unitPolydisc n, ∀ t : Cn n,
      hessianDiag (precursor D) w t =
          hessianDiag (precursorPhi D) w t +
          4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
            ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 +
          2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
            (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
          2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
            (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) +
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) ∧
      |hessianDiag (precursorPhi D) w t| ≤
        (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
  intro w hw t
  have hU : IsOpen (unitPolydisc n) := isOpen_unitPolydisc
  have hPhi_cd : ContDiffAt ℝ 2 (precursorPhi D) w :=
    ((contDiffOn_precursorPhi D).contDiffAt (hU.mem_nhds hw)).of_le (by simp)
  have hu_near : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 (precursorU D) U :=
    ⟨unitPolydisc n, hU, hw, (contDiffOn_precursorU D).of_le (by simp)⟩
  have hrho_near : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 D.rho U :=
    ⟨unitPolydisc n, hU, hw, D.smooth_rho.of_le (by simp)⟩
  have hr1_near : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 D.r₁ U :=
    ⟨unitPolydisc n, hU, hw, D.smooth_r₁.of_le (by simp)⟩
  have hrk_near : ∀ k ∈ D.I, ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 (D.rk k) U := by
    intro k hk
    rw [LWData.I, mem_indexSetI] at hk
    exact ⟨unitPolydisc n, hU, hw, (D.smooth_rk k hk.1 hk.2).of_le (by simp)⟩
  have hchi_u_cd : ContDiffAt ℝ 2 (cutoffChi1 ∘ precursorU D) w :=
    ((contDiff_cutoffChi1.comp_contDiffOn (contDiffOn_precursorU D)).contDiffAt
      (hU.mem_nhds hw)).of_le (by simp)
  have hexp_cd : ContDiffAt ℝ 2 (fun y => Real.exp (D.r₁ y / δ ^ 4)) w :=
    ((Real.contDiff_exp.comp_contDiffOn (D.smooth_r₁.div_const (δ ^ 4))).contDiffAt
      (hU.mem_nhds hw)).of_le (by simp)
  have step1 :
      dReal D.rho w t = 2 * ∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t ∧
      hessianDiag D.rho w t =
        2 * (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
          2 * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
    have hsq_d : ∀ k ∈ D.I,
        dReal (fun y => D.rk k y ^ 2) w t = 2 * (D.rk k w : ℂ) * dReal (D.rk k) w t := by
      intro k hk
      have hrk := hrk_near k hk
      exact (realChain hrk hrk hrk contDiff_id t).2.2.2
    have hsq_H : ∀ k ∈ D.I,
        hessianDiag (fun y => D.rk k y ^ 2) w t =
          2 * D.rk k w * hessianDiag (D.rk k) w t + 2 * ‖dReal (D.rk k) w t‖ ^ 2 := by
      intro k hk
      have hrk := hrk_near k hk
      exact (realChain hrk hrk hrk contDiff_id t).2.2.1
    have hrk_diff : ∀ k ∈ D.I, DifferentiableAt ℝ (fun y => D.rk k y ^ 2) w := by
      intro k hk
      rw [LWData.I, mem_indexSetI] at hk
      exact (((D.smooth_rk k hk.1 hk.2).pow 2).contDiffAt (hU.mem_nhds hw)).differentiableAt
        (by norm_num)
    have hrk_c2 : ∀ k ∈ D.I, ContDiffAt ℝ 2 (fun y => D.rk k y ^ 2) w := by
      intro k hk
      rw [LWData.I, mem_indexSetI] at hk
      exact (((D.smooth_rk k hk.1 hk.2).pow 2).contDiffAt (hU.mem_nhds hw)).of_le (by simp)
    refine ⟨?_, ?_⟩
    · change dReal (fun y => ∑ k ∈ D.I, D.rk k y ^ 2) w t = _
      rw [dReal_finset_sum D.I hrk_diff t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsq_d k hk, mul_assoc]
    · change hessianDiag (fun y => ∑ k ∈ D.I, D.rk k y ^ 2) w t = _
      rw [hessianDiag_finset_sum D.I hrk_c2 t]
      have hcongr : ∑ k ∈ D.I, hessianDiag (fun y => D.rk k y ^ 2) w t =
          ∑ k ∈ D.I, (2 * D.rk k w * hessianDiag (D.rk k) w t + 2 * ‖dReal (D.rk k) w t‖ ^ 2) :=
        Finset.sum_congr rfl fun k hk => hsq_H k hk
      rw [hcongr, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
  have step2 :
      hessianDiag (cutoffChi1 ∘ precursorU D) w t =
        4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
          ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 +
        2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
          (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
        2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
          (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
    let linU : ℝ → ℝ := fun s => 1 / 2 + (δ ^ 4)⁻¹ * s
    have hlinU_cd : ContDiff ℝ 2 linU :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hlinU_hasDeriv : ∀ s : ℝ, HasDerivAt linU ((δ ^ 4)⁻¹) s := by
      intro s
      simpa [linU] using ((hasDerivAt_id s).const_mul ((δ ^ 4)⁻¹)).const_add (1 / 2 : ℝ)
    have hlinU_d1 : deriv linU = fun _ => (δ ^ 4)⁻¹ := by
      funext s; exact (hlinU_hasDeriv s).deriv
    have hlinU_d2 : deriv (deriv linU) (D.rho w) = 0 := by
      rw [hlinU_d1, deriv_const]
    have hu_eq : precursorU D = linU ∘ D.rho := rfl
    have hu_H : hessianDiag (precursorU D) w t = (δ ^ 4)⁻¹ * hessianDiag D.rho w t := by
      rw [hu_eq, (realChain hrho_near hrho_near hrho_near hlinU_cd t).1, hlinU_d2, hlinU_d1]
      ring
    have hu_d : dReal (precursorU D) w t = (((δ ^ 4)⁻¹ : ℝ) : ℂ) * dReal D.rho w t := by
      have hrho_diff : DifferentiableAt ℝ D.rho w :=
        (D.smooth_rho.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
      rw [hu_eq, dReal, dAt_cplx_comp_real (hlinU_hasDeriv (D.rho w)).differentiableAt hrho_diff t,
        hlinU_d1]
    have hnorm_u : ‖dReal (precursorU D) w t‖ ^ 2 =
        4 * (δ ^ 8)⁻¹ * ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 := by
      rw [hu_d, step1.1, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg D.δ_pos.le 4)),
        show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, mul_pow, inv_pow]
      have hpow : (δ ^ 4) ^ 2 = δ ^ 8 := by ring
      rw [hpow]
      ring
    have hchi2 : ContDiff ℝ 2 cutoffChi1 := contDiff_cutoffChi1.of_le (by simp)
    rw [(realChain hu_near hu_near hu_near hchi2 t).1, hu_H, step1.2, hnorm_u]
    ring
  have step3 :
      hessianDiag (fun y => Real.exp (D.r₁ y / δ ^ 4)) w t =
        Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    let expChi : ℝ → ℝ := fun s => Real.exp (s / δ ^ 4)
    have hexpChi_cd : ContDiff ℝ 2 expChi :=
      Real.contDiff_exp.comp (contDiff_id.div_const (δ ^ 4))
    have hexpChi_hasDeriv : ∀ s : ℝ,
        HasDerivAt expChi (Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹) s := by
      intro s
      have hdiv : HasDerivAt (fun x : ℝ => x / δ ^ 4) (1 / δ ^ 4) s :=
        (hasDerivAt_id s).div_const (δ ^ 4)
      change HasDerivAt (Real.exp ∘ fun x : ℝ => x / δ ^ 4) (Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹) s
      rw [← one_div]
      exact (Real.hasDerivAt_exp (s / δ ^ 4)).comp s hdiv
    have hexpChi_d1 : deriv expChi = fun s => Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹ := by
      funext s; exact (hexpChi_hasDeriv s).deriv
    have hexpChi_d2 : deriv (deriv expChi) (D.r₁ w) = Real.exp (D.r₁ w / δ ^ 4) * (δ ^ 8)⁻¹ := by
      rw [hexpChi_d1]
      have hd2 : HasDerivAt (fun s => Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹)
          ((Real.exp (D.r₁ w / δ ^ 4) * (δ ^ 4)⁻¹) * (δ ^ 4)⁻¹) (D.r₁ w) :=
        (hexpChi_hasDeriv (D.r₁ w)).mul_const ((δ ^ 4)⁻¹)
      rw [hd2.deriv, mul_assoc, ← mul_inv, show δ ^ 4 * δ ^ 4 = δ ^ 8 by ring]
    have hcomp : (fun y => Real.exp (D.r₁ y / δ ^ 4)) = expChi ∘ D.r₁ := rfl
    rw [hcomp, (realChain hr1_near hr1_near hr1_near hexpChi_cd t).1, hexpChi_d2, hexpChi_d1]
    ring
  have hpart1 :
      hessianDiag (precursor D) w t =
        hessianDiag (precursorPhi D) w t +
        4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
          ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 +
        2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
          (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
        2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
          (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) +
        Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    have hg_eq : precursor D =
        fun y => (precursorPhi D y + (cutoffChi1 ∘ precursorU D) y) + Real.exp (D.r₁ y / δ ^ 4) := rfl
    rw [hg_eq, hessianDiag_add (hPhi_cd.add hchi_u_cd) hexp_cd t,
      hessianDiag_add hPhi_cd hchi_u_cd t, step2, step3]
    ring
  have step4 :
      |hessianDiag (precursorPhi D) w t| ≤
        (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
    let L : Cn n →L[ℂ] Cn n := (δ⁻¹ : ℂ) • diagCLM D.M
    have hL_apply : ∀ y : Cn n, L y = δ⁻¹ • D.Mw y := by
      intro y
      apply Cn.ext
      intro j
      simp [L, diagCLM_apply_eq, LWData.Mw, Complex.real_smul]
    have hPhi_eq : precursorPhi D = cutoffPhi n ∘ L := by
      funext y
      change cutoffPhi n (δ⁻¹ • D.Mw y) = cutoffPhi n (L y)
      rw [hL_apply y]
    have hJac_L : matrixToCLM (holJacMatrix (L : Cn n → Cn n) w) = L := by
      rw [← clmMatrix_fderiv_eq_holJacMatrix L.differentiableAt, matrixToCLM_clmMatrix, L.fderiv]
    have hchain :=
      (holChain isOpen_univ isOpen_univ L.differentiable.differentiableOn
        (Set.mapsTo_univ _ _) ((contDiff_cutoffPhi n).contDiffOn.of_le (by simp))
        (Set.mem_univ w) t t).2
    rw [hJac_L, ← hPhi_eq] at hchain
    have hH_eq : hessianDiag (precursorPhi D) w t = hessianDiag (cutoffPhi n) (L w) (L t) := by
      unfold hessianDiag
      change (hessian (precursorPhi D) w t t).re = (hessian (cutoffPhi n) (L w) (L t) (L t)).re
      rw [hchain]
    have hCPhi_bound : ∀ a b : Fin n,
        ‖dz a (dzbar b (cplx (cutoffPhi n))) (L w)‖ ≤ cutoffCPhi n :=
      (cutoffs n).1.2.2.2.2.2 (L w)
    have hlevi_le : |hessianDiag (precursorPhi D) w t| ≤
        (n : ℝ) * cutoffCPhi n * ‖L t‖ ^ 2 := by
      rw [hH_eq]
      calc |hessianDiag (cutoffPhi n) (L w) (L t)|
          ≤ ‖hessian (cutoffPhi n) (L w) (L t) (L t)‖ := Complex.abs_re_le_norm _
        _ ≤ (n : ℝ) * cutoffCPhi n * ‖L t‖ * ‖L t‖ :=
            Catlin.Cited.meanValue_leviAt_le hCPhi_bound (L t) (L t)
        _ = (n : ℝ) * cutoffCPhi n * ‖L t‖ ^ 2 := by ring
    have hLt_sq : ‖L t‖ ^ 2 ≤ K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
      rw [hL_apply t, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr D.δ_pos.le), mul_pow, inv_pow]
      have hMw_sq : ‖D.Mw t‖ ^ 2 ≤ K.C_N ^ 2 * ‖t‖ ^ 2 := by
        change ‖diagScale D.M t‖ ^ 2 ≤ K.C_N ^ 2 * ‖t‖ ^ 2
        rw [norm_sq_diagScale, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hM_sq : (D.M j) ^ 2 ≤ K.C_N ^ 2 :=
          pow_le_pow_left₀ (D.M_pos j).le (D.M_upper j) 2
        exact mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)
      calc (δ ^ 2)⁻¹ * ‖D.Mw t‖ ^ 2
          ≤ (δ ^ 2)⁻¹ * (K.C_N ^ 2 * ‖t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hMw_sq (inv_nonneg.mpr (pow_nonneg D.δ_pos.le 2))
        _ = K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by ring
    have hnCPhi_nonneg : 0 ≤ (n : ℝ) * cutoffCPhi n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h0 : 0 ≤ cutoffCPhi n :=
          (norm_nonneg _).trans (hCPhi_bound ⟨0, hn⟩ ⟨0, hn⟩)
        exact mul_nonneg (Nat.cast_nonneg n) h0
    calc |hessianDiag (precursorPhi D) w t|
        ≤ (n : ℝ) * cutoffCPhi n * ‖L t‖ ^ 2 := hlevi_le
      _ ≤ (n : ℝ) * cutoffCPhi n * (K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hLt_sq hnCPhi_nonneg
      _ = (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by ring
  exact ⟨hpart1, step4⟩

end Catlin.C87.W8

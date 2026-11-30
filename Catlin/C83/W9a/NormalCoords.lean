import Catlin.C83.W9a.Standing
import Catlin.Cited.W9Ift
import Catlin.Cited.GramSchmidt
import Catlin.Cited.MeanValue
import Catlin.Cited.Ivt

set_option autoImplicit false

open scoped BigOperators ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.C83.W9

private noncomputable def unitaryMulVecCLM {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Cn n →L[ℝ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk (U.mulVec z.ofLp)
      map_add' := fun x y => by
        apply Cn.ext; intro i
        simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        apply Cn.ext; intro i
        simp [Matrix.mulVec_smul, Complex.real_smul] }

@[simp] private theorem unitaryMulVecCLM_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) :
    unitaryMulVecCLM U z = Cn.mk (U.mulVec z.ofLp) := rfl

private theorem norm_cn_e {n : ℕ} (j : Fin n) : ‖(Cn.e j : Cn n)‖ = 1 := by
  simp [Cn.e, PiLp.norm_single]

private theorem norm_I_smul_cn_e {n : ℕ} (j : Fin n) : ‖Complex.I • (Cn.e j : Cn n)‖ = 1 := by
  rw [norm_smul, Complex.norm_I, one_mul, norm_cn_e]

private theorem cn_eq_sum_re_im {n : ℕ} (v : Cn n) :
    v = ∑ j : Fin n,
      (((v j).re : ℝ) • (Cn.e j : Cn n) + ((v j).im : ℝ) • (Complex.I • (Cn.e j : Cn n))) := by
  conv_lhs => rw [Cn.eq_sum_smul_e v]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (v j)]
  simp only [add_smul, mul_smul, Complex.coe_smul]

private theorem fderiv_real_eq_sum_partial {n : ℕ} (r : Cn n → ℝ) (z v : Cn n) :
    fderiv ℝ r z v =
      ∑ j : Fin n, ((v j).re * partialRe j r z + (v j).im * partialIm j r z) := by
  conv_lhs => rw [cn_eq_sum_re_im v]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, partialRe, partialIm]

private theorem fderiv_real_eq_two_re_sum_dz {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : DifferentiableAt ℝ r z) (v : Cn n) :
    fderiv ℝ r z v = 2 * (∑ j : Fin n, dz j (cplx r) z * v j).re := by
  rw [fderiv_real_eq_sum_partial, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dz_cplx_eq_partialRe_partialIm hr j]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im,
    Complex.im_ofNat]
  ring

private theorem norm_le_constCr {n : ℕ} {r : Cn n → ℝ} {Vr : Set (Cn n)}
    (hVr_open : IsOpen Vr) (hr : ContDiffOn ℝ ∞ r Vr)
    {R' : ℝ} (hsub : Metric.closedBall (0 : Cn n) R' ⊆ Vr)
    {z : Cn n} (hz : z ∈ Metric.closedBall (0 : Cn n) R') :
    ‖fderiv ℝ r z‖ ≤ constCr r R' := by
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ r) Vr :=
    hr.fderiv_of_isOpen hVr_open (by simp)
  have hfd_cont : ContinuousOn (fun w => ‖fderiv ℝ r w‖) (Metric.closedBall (0 : Cn n) R') :=
    (hfd_cd.continuousOn.mono hsub).norm
  have hcomp : IsCompact ((fun w => ‖fderiv ℝ r w‖) '' Metric.closedBall (0 : Cn n) R') :=
    (isCompact_closedBall (0 : Cn n) R').image_of_continuousOn hfd_cont
  have hle : ‖fderiv ℝ r z‖ ≤
      sSup ((fun w => ‖fderiv ℝ r w‖) '' Metric.closedBall (0 : Cn n) R') :=
    le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hz)
  unfold constCr
  linarith

private theorem norm_iteratedFDeriv_two_le_constMr {n : ℕ} {r : Cn n → ℝ} {Vr : Set (Cn n)}
    (hVr_open : IsOpen Vr) (hr : ContDiffOn ℝ ∞ r Vr)
    {R' : ℝ} (hsub : Metric.closedBall (0 : Cn n) R' ⊆ Vr)
    {z : Cn n} (hz : z ∈ Metric.closedBall (0 : Cn n) R') :
    ‖iteratedFDeriv ℝ 2 r z‖ ≤ constMr r R' := by
  have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ 2 r Vr) Vr :=
    hr.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hVr_open.uniqueDiffOn
  have hcont : ContinuousOn (fun w => ‖iteratedFDeriv ℝ 2 r w‖) (Metric.closedBall (0 : Cn n) R') := by
    have heq : Set.EqOn (iteratedFDeriv ℝ 2 r) (iteratedFDerivWithin ℝ 2 r Vr) Vr := by
      intro w hw
      exact (iteratedFDerivWithin_eq_iteratedFDeriv hVr_open.uniqueDiffOn
        ((hr.contDiffAt (hVr_open.mem_nhds hw)).of_le (by simp)) hw).symm
    exact ((hcont_within.congr heq).mono hsub).norm
  have hcomp : IsCompact ((fun w => ‖iteratedFDeriv ℝ 2 r w‖) '' Metric.closedBall (0 : Cn n) R') :=
    (isCompact_closedBall (0 : Cn n) R').image_of_continuousOn hcont
  have hle : ‖iteratedFDeriv ℝ 2 r z‖ ≤
      sSup ((fun w => ‖iteratedFDeriv ℝ 2 r w‖) '' Metric.closedBall (0 : Cn n) R') :=
    le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hz)
  unfold constMr
  linarith

private theorem hasFDerivAt_fderiv_apply {n : ℕ} {r : Cn n → ℝ} {Vr : Set (Cn n)}
    (hVr_open : IsOpen Vr) (hr : ContDiffOn ℝ ∞ r Vr)
    {z : Cn n} (hz : z ∈ Vr) (v : Cn n) :
    DifferentiableAt ℝ (fun w => fderiv ℝ r w v) z ∧
      ∀ u : Cn n, fderiv ℝ (fun w => fderiv ℝ r w v) z u = iteratedFDeriv ℝ 2 r z ![u, v] := by
  have hcd : ContDiffAt ℝ 2 r z := (hr.contDiffAt (hVr_open.mem_nhds hz)).of_le (by simp)
  have hf1 : DifferentiableAt ℝ (fderiv ℝ r) z :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun w => fderiv ℝ r w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ r) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hf1.hasFDerivAt
  refine ⟨hd.differentiableAt, fun u => ?_⟩
  rw [iteratedFDeriv_two_apply]
  exact congrArg (fun L : Cn n →L[ℝ] ℝ => L u) hd.fderiv

private theorem norm_fderiv_partialDir_le_constMr {n : ℕ} {r : Cn n → ℝ} {Vr : Set (Cn n)}
    (hVr_open : IsOpen Vr) (hr : ContDiffOn ℝ ∞ r Vr)
    {R' : ℝ} (hsub : Metric.closedBall (0 : Cn n) R' ⊆ Vr)
    {v : Cn n} (hv : ‖v‖ = 1) {z : Cn n} (hz : z ∈ Metric.closedBall (0 : Cn n) R') :
    ‖fderiv ℝ (fun w => fderiv ℝ r w v) z‖ ≤ constMr r R' := by
  refine ContinuousLinearMap.opNorm_le_bound _ (constMr_pos r R').le fun u => ?_
  rw [(hasFDerivAt_fderiv_apply hVr_open hr (hsub hz) v).2 u]
  have hle := (iteratedFDeriv ℝ 2 r z).le_opNorm ![u, v]
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    hv, mul_one] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_two_le_constMr hVr_open hr hsub hz) (norm_nonneg u))

private noncomputable def cnMkCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := Cn.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem eq_re_smul_normal_of_stdTangentialCLM_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {v : Cn n} (hv : stdTangentialCLM n v = 0) :
    v = ((v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).re : ℝ) •
      (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Cn n) := by
  have hcoord : ∀ k : Fin (2 * n - 1), stdTangentialCoordCLM n k v = 0 := by
    intro k
    have hk := congrArg (fun x : C87.TangentialSpace (2 * n - 1) => x k) hv
    simpa [stdTangentialCLM, stdTangentialLM] using hk
  apply Cn.ext; intro i
  by_cases hi : i.val < n - 1
  · have hre : (v i).re = 0 := by
      have hk := hcoord ⟨2 * i.val, by omega⟩
      have hlt : 2 * i.val < 2 * (n - 1) := by omega
      have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hmod : (2 * i.val) % 2 = 0 := by omega
      simpa [stdTangentialCoordCLM, hlt, hmod, hdiv] using hk
    have him : (v i).im = 0 := by
      have hk := hcoord ⟨2 * i.val + 1, by omega⟩
      have hlt : 2 * i.val + 1 < 2 * (n - 1) := by omega
      have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simpa [stdTangentialCoordCLM, hlt, hmod, hdiv] using hk
    have hne : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [Complex.ext_iff, hre, him, PiLp.smul_apply, hne]
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    subst hi_eq
    have him : (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).im = 0 := by
      have hk := hcoord ⟨2 * (n - 1), by omega⟩
      have hnot : ¬ (2 * (n - 1) < 2 * (n - 1)) := lt_irrefl _
      simpa [stdTangentialCoordCLM, hnot] using hk
    simp [Complex.ext_iff, him, PiLp.smul_apply, Complex.real_smul]

private noncomputable def stdTangentialLift (n : ℕ)
    (x : C87.TangentialSpace (2 * n - 1)) : Cn n :=
  Cn.mk fun j : Fin n =>
    if h : j.val < n - 1 then
      ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩
    else
      ⟨0, x ⟨2 * (n - 1), by have := j.isLt; omega⟩⟩

private theorem stdTangentialCLM_lift {n : ℕ} (hn : 1 ≤ n)
    (x : C87.TangentialSpace (2 * n - 1)) :
    stdTangentialCLM n (stdTangentialLift n x) = x := by
  apply PiLp.ext; intro k
  change stdTangentialCoordCLM n k (stdTangentialLift n x) = x k
  unfold stdTangentialCoordCLM stdTangentialLift
  have hk := k.isLt
  split_ifs with h1 h2
  · have hj : k.val / 2 < n - 1 := by omega
    have hk_eq : (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * n - 1)) = k :=
      Fin.ext (by dsimp; omega)
    simp [hj, hk_eq]
  · have hj : k.val / 2 < n - 1 := by omega
    have hk_eq : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (2 * n - 1)) = k :=
      Fin.ext (by dsimp; omega)
    simp [hj, hk_eq]
  · have hk_eq : (⟨2 * (n - 1), by omega⟩ : Fin (2 * n - 1)) = k :=
      Fin.ext (by dsimp; omega)
    simp [hk_eq]

private theorem sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ k : Fin (2 * m), f k =
      ∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ∑ k : Fin (2 * (m + 1)), f k
        = (∑ k : Fin (2 * m + 1), f k.castSucc) + f (Fin.last (2 * m + 1)) :=
          Fin.sum_univ_castSucc (n := 2 * m + 1) f
      _ = ((∑ k : Fin (2 * m), f k.castSucc.castSucc) + f (Fin.last (2 * m)).castSucc) +
            f (Fin.last (2 * m + 1)) := by
          rw [Fin.sum_univ_castSucc (n := 2 * m) (fun k => f k.castSucc)]
      _ = (∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩)) +
            (f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩) := by
          rw [ih (fun k => f k.castSucc.castSucc)]
          have h1 : (Fin.last (2 * m)).castSucc = (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) :=
            Fin.ext rfl
          have h2 : Fin.last (2 * m + 1) = (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) :=
            Fin.ext rfl
          rw [h1, h2, add_assoc]
          rfl
      _ = ∑ j : Fin (m + 1), (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
          symm
          exact Fin.sum_univ_castSucc (n := m)
            (fun j => f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩)

private theorem cn_sum_apply {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Cn n) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem norm_stdTangentialLift {n : ℕ} (hn : 1 ≤ n)
    (x : C87.TangentialSpace (2 * n - 1)) :
    ‖stdTangentialLift n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hdim : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hL : ∑ j : Fin (m + 1), ‖(stdTangentialLift (m + 1) x) j‖ ^ 2 =
      (∑ j : Fin m, (x ⟨2 * j.val, by omega⟩ ^ 2 + x ⟨2 * j.val + 1, by omega⟩ ^ 2)) +
        x ⟨2 * m, by omega⟩ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j.castSucc : Fin (m + 1)).val < m + 1 - 1 := by simp
      simp only [stdTangentialLift, Cn.mk_apply, hj, ↓reduceDIte]
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp; ring
    · have hnot : ¬ ((Fin.last m : Fin (m + 1)).val < m + 1 - 1) := by simp
      simp only [stdTangentialLift, Cn.mk_apply, hnot, ↓reduceDIte]
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp; ring
  have hR : ∑ k : Fin (2 * (m + 1) - 1), ‖x k‖ ^ 2 =
      (∑ j : Fin m, (x ⟨2 * j.val, by omega⟩ ^ 2 + x ⟨2 * j.val + 1, by omega⟩ ^ 2)) +
        x ⟨2 * m, by omega⟩ ^ 2 := by
    have hsplit : ∑ k : Fin (2 * m + 1), x k ^ 2 =
        (∑ k : Fin (2 * m), x k.castSucc ^ 2) + x ⟨2 * m, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hfin : ∑ k : Fin (2 * (m + 1) - 1), ‖x k‖ ^ 2 = ∑ k : Fin (2 * m + 1), x k ^ 2 := by
      refine Finset.sum_equiv (finCongr hdim) (by simp) fun k _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hfin, hsplit, sum_fin_two_mul]
    rfl
  rw [hL, hR]

private theorem norm_stdTangentialCLM_le {n : ℕ} (hn : 1 ≤ n) (w : Cn n) :
    ‖stdTangentialCLM n w‖ ≤ ‖w‖ := by
  rw [← norm_stdTangentialLift hn (stdTangentialCLM n w)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := j.isLt
  by_cases h : j.val < n - 1
  · have hk0 : (2 * j.val) < 2 * (n - 1) := by omega
    have hk1 : (2 * j.val + 1) < 2 * (n - 1) := by omega
    have hm0 : (2 * j.val) % 2 = 0 := by omega
    have hre : stdTangentialCLM n w ⟨2 * j.val, by omega⟩ = (w j).re := by
      change stdTangentialCoordCLM n ⟨2 * j.val, by omega⟩ w = (w j).re
      simp [stdTangentialCoordCLM, hk0, hm0]
    have him : stdTangentialCLM n w ⟨2 * j.val + 1, by omega⟩ = (w j).im := by
      change stdTangentialCoordCLM n ⟨2 * j.val + 1, by omega⟩ w = (w j).im
      have hd1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp [stdTangentialCoordCLM, hk1, hd1]
    simp only [stdTangentialLift, Cn.mk_apply, h, ↓reduceDIte, hre, him]
    apply le_of_eq
    congr 2
  · have hji : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have him : stdTangentialCLM n w ⟨2 * (n - 1), by omega⟩ = (w j).im := by
      change stdTangentialCoordCLM n ⟨2 * (n - 1), by omega⟩ w = (w j).im
      simp [stdTangentialCoordCLM, ← hji]
    simp only [stdTangentialLift, Cn.mk_apply, h, ↓reduceDIte, him]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    dsimp
    nlinarith [sq_nonneg (w j).re]

private theorem stdSys_partialRe_comp {n : ℕ} {S : Setting n} (stdSys : AdmissibleSystem S)
    (hΨ_eq : ∀ z ∈ stdSys.Uc, stdSys.Ψ z = stdPsi S.r z)
    (hr_diff : ∀ z ∈ stdSys.Uc, DifferentiableAt ℝ S.r z) :
    (∀ z ∈ stdSys.Uc,
      fderiv ℝ stdSys.Ψ z (Cn.e S.normalIdx) = (0, partialRe S.normalIdx S.r z)) ∧
    (∀ y ∈ stdSys.Ψ '' stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
      DifferentiableAt ℝ f y →
      partialRe S.normalIdx (f ∘ stdSys.Ψ) (stdSys.Ψinv y) =
        ((partialRe S.normalIdx S.r (stdSys.Ψinv y) : ℝ) : ℂ) * C87.partialNormal f y) := by
  have hfd_Ψ : ∀ z ∈ stdSys.Uc,
      fderiv ℝ stdSys.Ψ z (Cn.e S.normalIdx) = (0, partialRe S.normalIdx S.r z) := by
    intro z hz
    have hev : stdSys.Ψ =ᶠ[𝓝 z] stdPsi S.r :=
      Filter.eventually_of_mem (stdSys.isOpen_Uc.mem_nhds hz) hΨ_eq
    rw [hev.fderiv_eq]
    exact fderiv_stdPsi_normal_real S.hn (hr_diff z hz)
  refine ⟨hfd_Ψ, fun y hy f hf => ?_⟩
  have hz_Uc : stdSys.Ψinv y ∈ stdSys.Uc := stdSys.mapsTo_Ψinv hy
  have hΨz : stdSys.Ψ (stdSys.Ψinv y) = y := stdSys.right_inv hy
  have hdiffΨ : DifferentiableAt ℝ stdSys.Ψ (stdSys.Ψinv y) :=
    (stdSys.smooth_Ψ.differentiableOn (by simp)).differentiableAt
      (stdSys.isOpen_Uc.mem_nhds hz_Uc)
  have hf_at : DifferentiableAt ℝ f (stdSys.Ψ (stdSys.Ψinv y)) := by rwa [hΨz]
  have hcomp : HasFDerivAt (f ∘ stdSys.Ψ)
      ((fderiv ℝ f (stdSys.Ψ (stdSys.Ψinv y))).comp (fderiv ℝ stdSys.Ψ (stdSys.Ψinv y)))
      (stdSys.Ψinv y) :=
    hf_at.hasFDerivAt.comp (stdSys.Ψinv y) hdiffΨ.hasFDerivAt
  change fderiv ℝ (f ∘ stdSys.Ψ) (stdSys.Ψinv y) (Cn.e S.normalIdx) =
    ((partialRe S.normalIdx S.r (stdSys.Ψinv y) : ℝ) : ℂ) * C87.partialNormal f y
  rw [hcomp.fderiv]
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [hΨz, hfd_Ψ (stdSys.Ψinv y) hz_Uc]
  have hpair : (0, partialRe S.normalIdx S.r (stdSys.Ψinv y)) =
      partialRe S.normalIdx S.r (stdSys.Ψinv y) •
        ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  rw [hpair, map_smul, Complex.real_smul]
  rfl

/-- [c83:aux:W9-normal-coords] Existence and tangential-permutation stability of unitary affine coordinates normalizing `r` at `0`, quantitative Taylor/gradient bounds `(R1)`–`(R4)` on `closedBall 0 R_0`, construction of the standard admissible system `(B_{R_0}(0), Ψ, ω)`, ball distortion bounds, and `∂_{x_n} = ((∂_{x_n} r) ∘ Ψ⁻¹) ∂_t`. -/
theorem normalCoords {n : ℕ} :
    (∀ S : Setting n,
      let cStar : ℝ := ‖fderiv ℝ S.r S.z₀‖
      0 < cStar ∧
      (∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
        let T (z : Cn n) : Cn n := S.z₀ + Cn.mk (U.mulVec z.ofLp)
        ∀ ST : Setting n,
          ST.z₀ = 0 → ST.r = S.r ∘ T → IsNormalizedCoords ST cStar) ∧
      (∀ (S₀ : Setting n) {c : ℝ}, IsNormalizedCoords S₀ c →
        ∀ π : Equiv.Perm (Fin n), π S₀.normalIdx = S₀.normalIdx →
          let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if π i = j then 1 else 0
          P ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
            ∀ SP : Setting n,
              SP.z₀ = 0 →
              (SP.r = fun z => S₀.r (Cn.mk (P.mulVec z.ofLp))) →
              IsNormalizedCoords SP c)) ∧
    (∀ (S : Setting n) {cStar R' : ℝ},
      IsNormalizedCoords S cStar →
      0 < R' →
      Metric.closedBall (0 : Cn n) R' ⊆ S.Vr →
      Metric.closedBall (0 : Cn n) R' ⊆ S.Nhd →
      let Mr : ℝ := constMr S.r R'
      let Cr : ℝ := constCr S.r R'
      let R0 : ℝ := constR0 R' cStar Mr
      let B_R0 : Set (Cn n) := Metric.closedBall (0 : Cn n) R0
      (∀ z ∈ B_R0, cStar / 2 ≤ partialRe S.normalIdx S.r z) ∧
      (∀ z ∈ B_R0, ∀ z' ∈ B_R0, |S.r z - S.r z'| ≤ Cr * ‖z - z'‖) ∧
      (∀ z ∈ B_R0, ∀ h : Cn n, z + h ∈ B_R0 →
        |S.r (z + h) - S.r z - 2 * (∑ j : Fin n, dz j (cplx S.r) z * h j).re| ≤
          (1 / 2 : ℝ) * Mr * ‖h‖ ^ 2) ∧
      (∀ z ∈ B_R0, ∀ j : Fin n, j ≠ S.normalIdx → ‖dz j (cplx S.r) z‖ ≤ Mr * ‖z‖) ∧
      (∀ z ∈ B_R0, cStar / 4 ≤ ‖dz S.normalIdx (cplx S.r) z‖) ∧
      (∃ stdSys : AdmissibleSystem S,
        stdSys.Uc = Metric.ball (0 : Cn n) R0 ∧
        (∀ z ∈ stdSys.Uc, stdSys.Ψ z = stdPsi S.r z) ∧
        (∀ a : Fin n, ∀ z ∈ stdSys.Uc, stdSys.coframe a z = stdCoframe S a z) ∧
        (∀ (z : Cn n) (τ : ℝ), Metric.closedBall z τ ⊆ stdSys.Uc →
          stdSys.Ψ '' Metric.ball z τ ⊆
            Metric.ball (stdSys.Ψ z) (constLPsi Cr * τ) ∧
          Metric.ball (stdSys.Ψ z) (constCPsi cStar Cr * τ) ⊆
            stdSys.Ψ '' Metric.ball z τ) ∧
        (∀ z ∈ stdSys.Uc,
          fderiv ℝ stdSys.Ψ z (Cn.e S.normalIdx) = (0, partialRe S.normalIdx S.r z)) ∧
        (∀ y ∈ stdSys.Ψ '' stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
          DifferentiableAt ℝ f y →
          partialRe S.normalIdx (f ∘ stdSys.Ψ) (stdSys.Ψinv y) =
            ((partialRe S.normalIdx S.r (stdSys.Ψinv y) : ℝ) : ℂ) * C87.partialNormal f y))) := by
  refine ⟨?_, ?_⟩
  · intro S
    dsimp only
    set cStar : ℝ := ‖fderiv ℝ S.r S.z₀‖
    let N : Cn n := Cn.mk fun j =>
      ((partialRe j S.r S.z₀ : ℝ) : ℂ) + Complex.I * ((partialIm j S.r S.z₀ : ℝ) : ℂ)
    have hfd_re : ∀ v : Cn n, fderiv ℝ S.r S.z₀ v = (∑ j : Fin n, conj (N j) * v j).re := by
      intro v
      rw [fderiv_real_eq_sum_partial, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [N, Complex.mul_re, mul_comm]
    -- Step 1: `N ≠ 0`, `‖N‖ = cStar > 0`, and unitary `U` with `U e_n = N / ‖N‖`.
    have step1 : 0 < cStar ∧ N ≠ 0 ∧ ‖N‖ = cStar ∧
        ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
          Cn.mk (U.mulVec (Cn.e S.normalIdx).ofLp) = (‖N‖⁻¹ : ℂ) • N := by
      have hcStar_pos : 0 < cStar :=
        norm_pos_iff.mpr (S.isDefining_r.dr_ne S.z₀ S.z₀_mem_Vr)
      have hcStar_le_N : cStar ≤ ‖N‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun v => ?_
        rw [Real.norm_eq_abs, hfd_re v]
        have h1 : |(∑ j : Fin n, conj (N j) * v j).re| ≤ ‖∑ j : Fin n, conj (N j) * v j‖ :=
          Complex.abs_re_le_norm _
        have h2 : ‖∑ j : Fin n, conj (N j) * v j‖ ≤ ∑ j : Fin n, ‖N j‖ * ‖v j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_conj]
        have hcs : (∑ j : Fin n, ‖N j‖ * ‖v j‖) ^ 2 ≤ (‖N‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq N, EuclideanSpace.norm_sq_eq v]
          exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun j => ‖N j‖) (fun j => ‖v j‖)
        have h3 : ∑ j : Fin n, ‖N j‖ * ‖v j‖ ≤ ‖N‖ * ‖v‖ :=
          le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg N) (norm_nonneg v))
        exact h1.trans (h2.trans h3)
      have hN_pos : 0 < ‖N‖ := hcStar_pos.trans_le hcStar_le_N
      have hN_ne : N ≠ 0 := norm_pos_iff.mp hN_pos
      have hN_eval : fderiv ℝ S.r S.z₀ N = ‖N‖ ^ 2 := by
        rw [hfd_re N, EuclideanSpace.norm_sq_eq]
        have hsum : (∑ j : Fin n, conj (N j) * N j) = ∑ j : Fin n, ((‖N j‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re]
      have hN_le_cStar : ‖N‖ ≤ cStar := by
        have hle : ‖fderiv ℝ S.r S.z₀ N‖ ≤ cStar * ‖N‖ :=
          (fderiv ℝ S.r S.z₀).le_opNorm N
        rw [hN_eval, Real.norm_of_nonneg (sq_nonneg ‖N‖), sq] at hle
        exact le_of_mul_le_mul_right hle hN_pos
      have hN_norm : ‖N‖ = cStar := le_antisymm hN_le_cStar hcStar_le_N
      have hu : ‖((‖N‖⁻¹ : ℂ) • N)‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg N),
          inv_mul_cancel₀ hN_pos.ne']
      obtain ⟨U, hU_unit, _, hU_col⟩ :=
        Catlin.Cited.gramSchmidt_exists_unitary_col_eq hu S.normalIdx
      exact ⟨hcStar_pos, hN_ne, hN_norm, U, hU_unit, hU_col⟩
    rcases step1 with ⟨hcStar_pos, hN_ne, hN_norm, U, hU_unit, hU_col⟩
    -- Step 2: Real orthogonality / chain rule for `ST.r = S.r ∘ T` at `0`.
    have step2 : ∀ ST : Setting n, ST.z₀ = 0 →
        ST.r = S.r ∘ (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) →
        (∀ j : Fin n, partialRe j ST.r 0 = if j = S.normalIdx then cStar else 0) ∧
        (∀ j : Fin n, partialIm j ST.r 0 = 0) := by
      intro ST _ hSTr
      let T : Cn n → Cn n := fun z => S.z₀ + Cn.mk (U.mulVec z.ofLp)
      have hT_zero : T 0 = S.z₀ := by simp [T]
      have hT_deriv : HasFDerivAt T (unitaryMulVecCLM U) 0 := by
        simpa [T] using (unitaryMulVecCLM U).hasFDerivAt.const_add S.z₀
      have hSr_diff : DifferentiableAt ℝ S.r S.z₀ :=
        (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
          (S.isDefining_r.isOpen.mem_nhds S.z₀_mem_Vr)
      have hcomp : HasFDerivAt (S.r ∘ T) ((fderiv ℝ S.r S.z₀).comp (unitaryMulVecCLM U)) 0 := by
        have hSr0 : HasFDerivAt S.r (fderiv ℝ S.r S.z₀) (T 0) := by
          rw [hT_zero]
          exact hSr_diff.hasFDerivAt
        exact hSr0.comp 0 hT_deriv
      have hN_col : ∀ i : Fin n, N i = (cStar : ℂ) * U i S.normalIdx := by
        intro i
        have hi := congrArg (fun w : Cn n => w i) hU_col
        simp only [PiLp.smul_apply, smul_eq_mul, hN_norm] at hi
        have hmul : (U.mulVec (Cn.e S.normalIdx).ofLp) i = U i S.normalIdx := by
          simp [Matrix.mulVec, dotProduct, Cn.e]
        rw [hmul] at hi
        have hne0 : (cStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcStar_pos.ne'
        calc N i = (cStar : ℂ) * ((cStar : ℂ)⁻¹ * N i) := by
              field_simp [hne0]
          _ = (cStar : ℂ) * U i S.normalIdx := by rw [← hi]
      have hST_eval : ∀ v : Cn n, fderiv ℝ ST.r 0 v = cStar * (v S.normalIdx).re := by
        intro v
        rw [hSTr, hcomp.fderiv, ContinuousLinearMap.comp_apply, unitaryMulVecCLM_apply, hfd_re]
        have hstar : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_unit
        have hsum : (∑ i : Fin n, conj (N i) * (Cn.mk (U.mulVec v.ofLp)) i) =
            (cStar : ℂ) * v S.normalIdx := by
          calc ∑ i : Fin n, conj (N i) * (Cn.mk (U.mulVec v.ofLp)) i
              = ∑ i : Fin n, (cStar : ℂ) * (conj (U i S.normalIdx) * (∑ j : Fin n, U i j * v j)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hN_col i, map_mul, Complex.conj_ofReal]
                change ((cStar : ℂ) * conj (U i S.normalIdx)) * (∑ j : Fin n, U i j * v j) = _
                ring
            _ = (cStar : ℂ) * ∑ i : Fin n, conj (U i S.normalIdx) * (∑ j : Fin n, U i j * v j) :=
                (Finset.mul_sum _ _ _).symm
            _ = (cStar : ℂ) * ∑ i : Fin n, ∑ j : Fin n, (conj (U i S.normalIdx) * U i j) * v j := by
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = (cStar : ℂ) * ∑ j : Fin n, (∑ i : Fin n, star U S.normalIdx i * U i j) * v j := by
                rw [Finset.sum_comm]
                refine congrArg ((cStar : ℂ) * ·) (Finset.sum_congr rfl fun j _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Matrix.star_apply, RCLike.star_def]
            _ = (cStar : ℂ) * ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) S.normalIdx j * v j := by
                refine congrArg ((cStar : ℂ) * ·) (Finset.sum_congr rfl fun j _ => ?_)
                have hj := congrFun (congrFun hstar S.normalIdx) j
                simpa [Matrix.mul_apply] using congrArg (· * v j) hj
            _ = (cStar : ℂ) * v S.normalIdx := by
                rw [Fintype.sum_eq_single S.normalIdx]
                · simp
                · intro j hj
                  simp [Matrix.one_apply_ne (Ne.symm hj)]
        rw [hsum]
        simp
      refine ⟨fun j => ?_, fun j => ?_⟩
      · simp only [partialRe, hST_eval, Cn.e_apply]
        by_cases hj : j = S.normalIdx
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · simp only [partialIm, hST_eval, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
        split_ifs <;> simp
    -- Step 3: Deduce `IsNormalizedCoords ST cStar`.
    have step3 : ∀ ST : Setting n, ST.z₀ = 0 →
        ST.r = S.r ∘ (fun z : Cn n => S.z₀ + Cn.mk (U.mulVec z.ofLp)) →
        IsNormalizedCoords ST cStar := by
      intro ST hSTz hSTr
      obtain ⟨hre, him⟩ := step2 ST hSTz hSTr
      have hnorm : ST.normalIdx = S.normalIdx := rfl
      have hdiff : DifferentiableAt ℝ ST.r 0 :=
        (ST.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
          (ST.isDefining_r.isOpen.mem_nhds (hSTz ▸ ST.z₀_mem_Vr))
      refine
        { z₀_eq_zero := hSTz
          cStar_pos := hcStar_pos
          dz_tangential_zero := fun j hj => by
            rw [dz_cplx_eq_partialRe_partialIm hdiff j, hre j, him j]
            have hj' : j ≠ S.normalIdx := by simpa [hnorm] using hj
            simp [hj']
          partialIm_normal_zero := by rw [hnorm]; exact him S.normalIdx
          partialRe_normal_eq := by rw [hnorm]; simpa using hre S.normalIdx }
    -- Step 4: Stability under permutations fixing `normalIdx`.
    have step4 : ∀ (S₀ : Setting n) {c : ℝ}, IsNormalizedCoords S₀ c →
        ∀ π : Equiv.Perm (Fin n), π S₀.normalIdx = S₀.normalIdx →
          let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if π i = j then 1 else 0
          P ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
            ∀ SP : Setting n,
              SP.z₀ = 0 →
              (SP.r = fun z => S₀.r (Cn.mk (P.mulVec z.ofLp))) →
              IsNormalizedCoords SP c := by
      intro S₀ c hS₀ π hπ
      let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if π i = j then 1 else 0
      have hP_unit : P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext i k
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hsum : (∑ j : Fin n, P i j * (star P) j k) = P i (π i) * (star P) (π i) k := by
          refine Fintype.sum_eq_single (π i) fun j hj => ?_
          simp [P, hj.symm]
        rw [hsum]
        have hP_diag : P i (π i) = 1 := by simp [P]
        have hP_star : (star P) (π i) k = conj (P k (π i)) := by
          simp [Matrix.star_apply, RCLike.star_def]
        rw [hP_diag, one_mul, hP_star]
        by_cases hik : i = k
        · subst hik; simp [P]
        · have hne : π k ≠ π i := fun h => hik (π.injective h).symm
          simp [P, hik, hne]
      refine ⟨hP_unit, fun SP hSPz hSPr => ?_⟩
      have hSP_eq : SP.r = S₀.r ∘ (unitaryMulVecCLM P) := funext fun z => by rw [hSPr]; rfl
      have hP_e : ∀ j : Fin n, unitaryMulVecCLM P (Cn.e j) = Cn.e (π.symm j) := by
        intro j
        apply Cn.ext; intro i
        simp only [unitaryMulVecCLM_apply, Cn.mk_apply, Matrix.mulVec, dotProduct, Cn.e_apply]
        rw [Fintype.sum_eq_single (π i)]
        · by_cases hij : π i = j
          · have hij' : i = π.symm j := (π.eq_symm_apply).mpr hij
            simp [P, hij']
          · have hij' : i ≠ π.symm j := fun h => hij (by rw [h, π.apply_symm_apply])
            simp [P, hij, hij']
        · intro k hk
          simp [P, hk.symm]
      have hP_Ie : ∀ j : Fin n,
          unitaryMulVecCLM P (Complex.I • (Cn.e j : Cn n)) = Complex.I • Cn.e (π.symm j) := by
        intro j
        apply Cn.ext; intro i
        have := congrArg (fun w : Cn n => w i) (hP_e j)
        simp only [unitaryMulVecCLM_apply, Cn.mk_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply,
          smul_eq_mul, Cn.e_apply] at this ⊢
        calc ∑ k : Fin n, P i k * (Complex.I * (if k = j then 1 else 0))
            = Complex.I * ∑ k : Fin n, P i k * (if k = j then 1 else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = Complex.I * (if i = π.symm j then 1 else 0) := by rw [this]
      have hcomp : HasFDerivAt (S₀.r ∘ unitaryMulVecCLM P)
          ((fderiv ℝ S₀.r 0).comp (unitaryMulVecCLM P)) 0 := by
        have h0 : unitaryMulVecCLM P 0 = 0 := (unitaryMulVecCLM P).map_zero
        have hSr0 : HasFDerivAt S₀.r (fderiv ℝ S₀.r 0) (unitaryMulVecCLM P 0) := by
          rw [h0]
          exact hS₀.differentiableAt_r_zero.hasFDerivAt
        exact hSr0.comp 0 (unitaryMulVecCLM P).hasFDerivAt
      have hre : ∀ j : Fin n, partialRe j SP.r 0 = partialRe (π.symm j) S₀.r 0 := by
        intro j
        simp only [partialRe, hSP_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hP_e j]
      have him : ∀ j : Fin n, partialIm j SP.r 0 = partialIm (π.symm j) S₀.r 0 := by
        intro j
        simp only [partialIm, hSP_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hP_Ie j]
      have hdiff : DifferentiableAt ℝ SP.r 0 :=
        (SP.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
          (SP.isDefining_r.isOpen.mem_nhds (hSPz ▸ SP.z₀_mem_Vr))
      have hnorm : SP.normalIdx = S₀.normalIdx := rfl
      have hπsymm : π.symm S₀.normalIdx = S₀.normalIdx := (π.symm_apply_eq).mpr hπ.symm
      refine
        { z₀_eq_zero := hSPz
          cStar_pos := hS₀.cStar_pos
          dz_tangential_zero := fun j hj => by
            rw [dz_cplx_eq_partialRe_partialIm hdiff j, hre j, him j,
              ← dz_cplx_eq_partialRe_partialIm hS₀.differentiableAt_r_zero (π.symm j)]
            apply hS₀.dz_tangential_zero
            intro heq
            apply hj
            rw [← hπsymm] at heq
            exact hnorm.symm ▸ π.symm.injective heq
          partialIm_normal_zero := by
            rw [hnorm, him S₀.normalIdx, hπsymm]
            exact hS₀.partialIm_normal_zero
          partialRe_normal_eq := by
            rw [hnorm, hre S₀.normalIdx, hπsymm]
            exact hS₀.partialRe_normal_eq }
    exact ⟨hcStar_pos, ⟨U, hU_unit, step3⟩, step4⟩
  · intro S cStar R' hS hR' hVr hNhd
    dsimp only
    set Mr : ℝ := constMr S.r R'
    set Cr : ℝ := constCr S.r R'
    set R0 : ℝ := constR0 R' cStar Mr
    set B_R0 : Set (Cn n) := Metric.closedBall (0 : Cn n) R0
    have hcStar_pos : 0 < cStar := hS.cStar_pos
    have hMr_pos : 0 < Mr := constMr_pos S.r R'
    have hCr_pos : 0 < Cr := constCr_pos S.r R'
    have hOneLeCr : 1 ≤ Cr := one_le_constCr S.r R'
    have hR0_pos : 0 < R0 := constR0_pos hR' hcStar_pos hMr_pos
    have hR0_le_R' : R0 ≤ R' := constR0_le_left R' cStar Mr
    have hMrR0 : Mr * R0 ≤ cStar / 4 := mul_constR0_le_quarter hMr_pos
    have hBR0_sub_R' : B_R0 ⊆ Metric.closedBall (0 : Cn n) R' :=
      Metric.closedBall_subset_closedBall hR0_le_R'
    have hBR0_sub_Vr : B_R0 ⊆ S.Vr := hBR0_sub_R'.trans hVr
    have hBR0_sub_Nhd : B_R0 ⊆ S.Nhd := hBR0_sub_R'.trans hNhd
    have h0_mem_BR0 : (0 : Cn n) ∈ B_R0 := Metric.mem_closedBall_self hR0_pos.le
    have hr_diff : ∀ z ∈ B_R0, DifferentiableAt ℝ S.r z := fun z hz =>
      (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
        (S.isDefining_r.isOpen.mem_nhds (hBR0_sub_Vr hz))
    -- Step 5: `(R1)` `cStar / 2 ≤ ∂_{x_n} r(z)` on `closedBall 0 R0`.
    have step5 : ∀ z ∈ B_R0, cStar / 2 ≤ partialRe S.normalIdx S.r z := by
      intro z hz
      have hmvt : |partialRe S.normalIdx S.r z - partialRe S.normalIdx S.r 0| ≤ Mr * ‖z - 0‖ :=
        Catlin.Cited.meanValue_closedBall_real
          (fun w hw => (hasFDerivAt_fderiv_apply S.isDefining_r.isOpen S.isDefining_r.smooth
            (hBR0_sub_Vr hw) (Cn.e S.normalIdx)).1)
          (fun w hw => norm_fderiv_partialDir_le_constMr S.isDefining_r.isOpen
            S.isDefining_r.smooth hVr (norm_cn_e S.normalIdx) (hBR0_sub_R' hw))
          hz h0_mem_BR0
      rw [sub_zero, hS.partialRe_normal_eq] at hmvt
      have hle : Mr * ‖z‖ ≤ cStar / 4 :=
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz |> fun h => by simpa using h)
          hMr_pos.le).trans hMrR0
      linarith [(abs_le.mp hmvt).1]
    -- Step 6: `(R2)` and `(R3)` via MVT and Taylor's theorem on `closedBall 0 R0`.
    have step6 :
        (∀ z ∈ B_R0, ∀ z' ∈ B_R0, |S.r z - S.r z'| ≤ Cr * ‖z - z'‖) ∧
        (∀ z ∈ B_R0, ∀ h : Cn n, z + h ∈ B_R0 →
          |S.r (z + h) - S.r z - 2 * (∑ j : Fin n, dz j (cplx S.r) z * h j).re| ≤
            (1 / 2 : ℝ) * Mr * ‖h‖ ^ 2) := by
      refine ⟨?_, ?_⟩
      · intro z hz z' hz'
        exact Catlin.Cited.meanValue_closedBall_real hr_diff
          (fun w hw => norm_le_constCr S.isDefining_r.isOpen S.isDefining_r.smooth hVr
            (hBR0_sub_R' hw))
          hz hz'
      · intro z hz h hzh
        rw [← fderiv_real_eq_two_re_sum_dz (hr_diff z hz) h]
        let φ : ℝ → ℝ := fun t => S.r (z + t • h)
        have hseg_sub : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z + t • h ∈ B_R0 := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hconv : Convex ℝ B_R0 := convex_closedBall 0 R0
          have heq : z + t • h = (1 - t) • z + t • (z + h) := by module
          rw [heq]
          exact hconv hz hzh (sub_nonneg.mpr ht.2) ht.1 (by ring)
        let U1 : Set ℝ := {t : ℝ | z + t • h ∈ S.Vr}
        have hU1_open : IsOpen U1 :=
          S.isDefining_r.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
        have hIcc_sub : Set.uIcc (0 : ℝ) 1 ⊆ U1 := fun t ht => hBR0_sub_Vr (hseg_sub t ht)
        have hφ_cd : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
          have hγ : ContDiff ℝ ∞ (fun t : ℝ => z + t • h) :=
            contDiff_const.add (contDiff_id.smul contDiff_const)
          exact (((S.isDefining_r.smooth.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp
            (hγ.contDiffOn.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞))
            (fun t ht => ht)).mono hIcc_sub)
        obtain ⟨c, hc, hrem⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := 0) (x := 1)
            zero_ne_one hφ_cd
        have htaylor : taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 =
            S.r z + fderiv ℝ S.r z h := by
          have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
          rw [taylorWithinEval_succ, taylor_within_zero_eval]
          have hd0 : derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 = fderiv ℝ S.r z h := by
            have hγ0 : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
              simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
            have hf0 : HasDerivAt φ (fderiv ℝ S.r z h) 0 := by
              have hdr0 : HasFDerivAt S.r (fderiv ℝ S.r z) (z + (0 : ℝ) • h) := by
                simpa using (hr_diff z hz).hasFDerivAt
              exact hdr0.comp_hasDerivAt 0 hγ0
            exact (hf0.hasDerivWithinAt).derivWithin (hu 0 Set.left_mem_uIcc)
          rw [iteratedDerivWithin_one, hd0]
          simp [φ]
        have hderiv2 : iteratedDeriv 2 φ c =
            iteratedFDeriv ℝ 2 S.r (z + c • h) ![h, h] := by
          have hcU1 : c ∈ U1 := hIcc_sub (Set.Ioo_subset_Icc_self (by
            rwa [Set.uIoo_of_le zero_le_one] at hc) |> fun hm => by rwa [Set.uIcc_of_le zero_le_one])
          have hderiv_eq : ∀ t ∈ U1,
              deriv φ t = fderiv ℝ S.r (z + t • h) h := by
            intro t ht
            have hγt : HasDerivAt (fun s : ℝ => z + s • h) h t := by
              simpa [one_smul] using (hasDerivAt_id t).smul_const h |>.const_add z
            have hdt : DifferentiableAt ℝ S.r (z + t • h) :=
              (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
                (S.isDefining_r.isOpen.mem_nhds ht)
            exact (hdt.hasFDerivAt.comp_hasDerivAt t hγt).deriv
          have hd1_nhds : deriv φ =ᶠ[𝓝 c] fun t => fderiv ℝ S.r (z + t • h) h :=
            Filter.eventually_of_mem (hU1_open.mem_nhds hcU1) hderiv_eq
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_nhds.deriv_eq]
          have hfd_apply := hasFDerivAt_fderiv_apply S.isDefining_r.isOpen S.isDefining_r.smooth
            hcU1 h
          have hγc : HasDerivAt (fun t : ℝ => z + t • h) h c := by
            simpa [one_smul] using (hasDerivAt_id c).smul_const h |>.const_add z
          have hcomp2 := hfd_apply.1.hasFDerivAt.comp_hasDerivAt c hγc
          have hcomp2' : deriv (fun t : ℝ => fderiv ℝ S.r (z + t • h) h) c =
              fderiv ℝ (fun w => fderiv ℝ S.r w h) (z + c • h) h := hcomp2.deriv
          rw [hcomp2', hfd_apply.2 h]
        rw [htaylor, hderiv2] at hrem
        have hrem' : S.r (z + h) - S.r z - fderiv ℝ S.r z h =
            iteratedFDeriv ℝ 2 S.r (z + c • h) ![h, h] / 2 := by
          have := hrem
          simp only [φ, one_smul, sub_zero, one_pow, mul_one] at this
          norm_num at this
          linarith
        rw [hrem', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hc_mem : z + c • h ∈ B_R0 := hseg_sub c (Set.Ioo_subset_Icc_self (by
          rwa [Set.uIoo_of_le zero_le_one] at hc) |> fun hm => by rwa [Set.uIcc_of_le zero_le_one])
        have hnorm2 : ‖iteratedFDeriv ℝ 2 S.r (z + c • h) ![h, h]‖ ≤ Mr * ‖h‖ ^ 2 := by
          have hle := (iteratedFDeriv ℝ 2 S.r (z + c • h)).le_opNorm ![h, h]
          rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
            ← sq] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right
            (norm_iteratedFDeriv_two_le_constMr S.isDefining_r.isOpen S.isDefining_r.smooth hVr
              (hBR0_sub_R' hc_mem)) (sq_nonneg ‖h‖))
        rw [Real.norm_eq_abs] at hnorm2
        linarith
    -- Step 7: `(R4)` gradient bounds on `closedBall 0 R0`.
    have step7 :
        (∀ z ∈ B_R0, ∀ j : Fin n, j ≠ S.normalIdx → ‖dz j (cplx S.r) z‖ ≤ Mr * ‖z‖) ∧
        (∀ z ∈ B_R0, cStar / 4 ≤ ‖dz S.normalIdx (cplx S.r) z‖) := by
      have hdz_diff : ∀ z ∈ B_R0, ∀ j : Fin n,
          ‖dz j (cplx S.r) z - dz j (cplx S.r) 0‖ ≤ Mr * ‖z‖ := by
        intro z hz j
        have hre_mvt : |partialRe j S.r z - partialRe j S.r 0| ≤ Mr * ‖z‖ := by
          have := Catlin.Cited.meanValue_closedBall_real
            (fun w hw => (hasFDerivAt_fderiv_apply S.isDefining_r.isOpen S.isDefining_r.smooth
              (hBR0_sub_Vr hw) (Cn.e j)).1)
            (fun w hw => norm_fderiv_partialDir_le_constMr S.isDefining_r.isOpen
              S.isDefining_r.smooth hVr (norm_cn_e j) (hBR0_sub_R' hw))
            hz h0_mem_BR0
          simpa [partialRe, sub_zero] using this
        have him_mvt : |partialIm j S.r z - partialIm j S.r 0| ≤ Mr * ‖z‖ := by
          have := Catlin.Cited.meanValue_closedBall_real
            (fun w hw => (hasFDerivAt_fderiv_apply S.isDefining_r.isOpen S.isDefining_r.smooth
              (hBR0_sub_Vr hw) (Complex.I • Cn.e j)).1)
            (fun w hw => norm_fderiv_partialDir_le_constMr S.isDefining_r.isOpen
              S.isDefining_r.smooth hVr (norm_I_smul_cn_e j) (hBR0_sub_R' hw))
            hz h0_mem_BR0
          simpa [partialIm, sub_zero] using this
        rw [dz_cplx_eq_partialRe_partialIm (hr_diff z hz) j,
          dz_cplx_eq_partialRe_partialIm hS.differentiableAt_r_zero j]
        have heq : (1 / 2 : ℂ) * (((partialRe j S.r z : ℝ) : ℂ) - Complex.I * ((partialIm j S.r z : ℝ) : ℂ)) -
            (1 / 2 : ℂ) * (((partialRe j S.r 0 : ℝ) : ℂ) - Complex.I * ((partialIm j S.r 0 : ℝ) : ℂ)) =
            (1 / 2 : ℂ) * (((partialRe j S.r z - partialRe j S.r 0 : ℝ) : ℂ) -
              Complex.I * ((partialIm j S.r z - partialIm j S.r 0 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have htri : ‖((partialRe j S.r z - partialRe j S.r 0 : ℝ) : ℂ) -
            Complex.I * ((partialIm j S.r z - partialIm j S.r 0 : ℝ) : ℂ)‖ ≤
            |partialRe j S.r z - partialRe j S.r 0| + |partialIm j S.r z - partialIm j S.r 0| := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      refine ⟨?_, ?_⟩
      · intro z hz j hj
        simpa [hS.dz_tangential_zero j hj] using hdz_diff z hz j
      · intro z hz
        have h0 := hS.norm_dz_normal_zero
        have hdiff := hdz_diff z hz S.normalIdx
        have hzR0 : ‖z‖ ≤ R0 := by simpa using Metric.mem_closedBall.mp hz
        have hle : Mr * ‖z‖ ≤ cStar / 4 :=
          (mul_le_mul_of_nonneg_left hzR0 hMr_pos.le).trans hMrR0
        have hrev' : ‖dz S.normalIdx (cplx S.r) 0‖ ≤
            ‖dz S.normalIdx (cplx S.r) z‖ +
              ‖dz S.normalIdx (cplx S.r) z - dz S.normalIdx (cplx S.r) 0‖ := by
          calc ‖dz S.normalIdx (cplx S.r) 0‖
              = ‖dz S.normalIdx (cplx S.r) z -
                  (dz S.normalIdx (cplx S.r) z - dz S.normalIdx (cplx S.r) 0)‖ := by ring_nf
            _ ≤ ‖dz S.normalIdx (cplx S.r) z‖ +
                  ‖dz S.normalIdx (cplx S.r) z - dz S.normalIdx (cplx S.r) 0‖ := norm_sub_le _ _
        linarith
    -- Step 8: Pointwise bijectivity of `DΨ` on `ball 0 R0`.
    have hrank : Module.finrank ℝ (Cn n) = Module.finrank ℝ (C87.ChartSpace n) :=
      (C87.cnToChartCLE S.hn).toLinearEquiv.finrank_eq
    have hUc_sub_BR0 : Metric.ball (0 : Cn n) R0 ⊆ B_R0 := Metric.ball_subset_closedBall
    have hUc_sub_Vr : Metric.ball (0 : Cn n) R0 ⊆ S.Vr := hUc_sub_BR0.trans hBR0_sub_Vr
    have hUc_sub_Nhd : Metric.ball (0 : Cn n) R0 ⊆ S.Nhd := hUc_sub_BR0.trans hBR0_sub_Nhd
    have hPsi_fderiv : ∀ z ∈ Metric.ball (0 : Cn n) R0,
        fderiv ℝ (stdPsi S.r) z = (stdTangentialCLM n).prod (fderiv ℝ S.r z) := by
      intro z hz
      have hd : HasFDerivAt (stdPsi S.r) ((stdTangentialCLM n).prod (fderiv ℝ S.r z)) z :=
        ((stdTangentialCLM n).hasFDerivAt (x := z)).prodMk
          (hr_diff z (hUc_sub_BR0 hz)).hasFDerivAt
      exact hd.fderiv
    have hDerivInj : ∀ z ∈ Metric.ball (0 : Cn n) R0,
        Function.Injective (fderiv ℝ (stdPsi S.r) z) := by
      intro z hz
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hPsi_fderiv z hz, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      have hv_eq := eq_re_smul_normal_of_stdTangentialCLM_eq_zero S.hn hv.1
      change v = ((v S.normalIdx).re : ℝ) • (Cn.e S.normalIdx : Cn n) at hv_eq
      have hfd0 : fderiv ℝ S.r z v = 0 := hv.2
      rw [hv_eq, map_smul, smul_eq_mul] at hfd0
      have hpos : 0 < partialRe S.normalIdx S.r z :=
        lt_of_lt_of_le (half_pos hcStar_pos) (step5 z (hUc_sub_BR0 hz))
      have hre0 : (v S.normalIdx).re = 0 :=
        (mul_eq_zero.mp hfd0).resolve_right hpos.ne'
      rw [hv_eq, hre0, zero_smul]
    have step8 : ∀ z ∈ Metric.ball (0 : Cn n) R0,
        Function.Bijective (fderiv ℝ (stdPsi S.r) z) := fun z hz =>
      (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ (stdPsi S.r) z).toLinearMap
        (hDerivInj z hz) hrank).bijective
    -- Step 9: Global injectivity of `Ψ` on `ball 0 R0` and smooth inverse `Ψinv` via `w9Ift`.
    have hPsi_smooth : ContDiffOn ℝ ∞ (stdPsi S.r) (Metric.ball (0 : Cn n) R0) :=
      contDiffOn_stdPsi (S.isDefining_r.smooth.mono hUc_sub_Vr)
    have hPsi_inj : Set.InjOn (stdPsi S.r) (Metric.ball (0 : Cn n) R0) := by
      have hdir : ∀ z₁ ∈ Metric.ball (0 : Cn n) R0, ∀ z₂ ∈ Metric.ball (0 : Cn n) R0,
          stdPsi S.r z₁ = stdPsi S.r z₂ →
          ((z₂ - z₁) S.normalIdx).re ≤ 0 := by
        intro z₁ hz₁ z₂ hz₂ heq
        by_contra hpos
        push Not at hpos
        have htan : stdTangentialCLM n (z₂ - z₁) = 0 := by
          have h1 := congrArg Prod.fst heq
          simp only [fst_stdPsi] at h1
          rw [map_sub, h1, sub_self]
        have hv_eq := eq_re_smul_normal_of_stdTangentialCLM_eq_zero S.hn htan
        set t₀ : ℝ := ((z₂ - z₁) S.normalIdx).re
        have hv_eq' : z₂ - z₁ = t₀ • (Cn.e S.normalIdx : Cn n) := hv_eq
        let φ : ℝ → ℝ := fun t => S.r (z₁ + t • (z₂ - z₁))
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₁ + t • (z₂ - z₁) ∈ Metric.ball (0 : Cn n) R0 := by
          intro t ht
          have hconv : Convex ℝ (Metric.ball (0 : Cn n) R0) := convex_ball 0 R0
          have hpt : z₁ + t • (z₂ - z₁) = (1 - t) • z₁ + t • z₂ := by module
          rw [hpt]
          exact hconv hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt φ (t₀ * partialRe S.normalIdx S.r (z₁ + t • (z₂ - z₁))) t := by
          intro t ht
          have hγ : HasDerivAt (fun s : ℝ => z₁ + s • (z₂ - z₁)) (z₂ - z₁) t := by
            simpa [one_smul] using (hasDerivAt_id t).smul_const (z₂ - z₁) |>.const_add z₁
          have hdr : HasFDerivAt S.r (fderiv ℝ S.r (z₁ + t • (z₂ - z₁))) (z₁ + t • (z₂ - z₁)) :=
            (hr_diff _ (hUc_sub_BR0 (hseg t ht))).hasFDerivAt
          have hc := hdr.comp_hasDerivAt t hγ
          have hval : fderiv ℝ S.r (z₁ + t • (z₂ - z₁)) (z₂ - z₁) =
              t₀ * partialRe S.normalIdx S.r (z₁ + t • (z₂ - z₁)) := by
            rw [hv_eq', map_smul, smul_eq_mul, partialRe]
          rwa [← hval]
        have hlower := Catlin.Cited.meanValue_1d_lower_endpoint zero_le_one hφ_deriv
          (c := t₀ * (cStar / 2)) (fun t ht =>
            mul_le_mul_of_nonneg_left (step5 _ (hUc_sub_BR0 (hseg t ⟨ht.1, ht.2.le⟩))) hpos.le)
        have hφ_eq : φ 1 - φ 0 = 0 := by
          have h2 := congrArg Prod.snd heq
          simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel, snd_stdPsi] at h2 ⊢
          linarith
        rw [hφ_eq, sub_zero, mul_one] at hlower
        have hmul_pos : 0 < t₀ * (cStar / 2) := mul_pos hpos (half_pos hcStar_pos)
        linarith
      intro z₁ hz₁ z₂ hz₂ heq
      have hle1 : ((z₂ - z₁) S.normalIdx).re ≤ 0 := hdir z₁ hz₁ z₂ hz₂ heq
      have hle2 : ((z₁ - z₂) S.normalIdx).re ≤ 0 := hdir z₂ hz₂ z₁ hz₁ heq.symm
      have hre0 : ((z₂ - z₁) S.normalIdx).re = 0 := by
        have : ((z₁ - z₂) S.normalIdx).re = -((z₂ - z₁) S.normalIdx).re := by
          simp [PiLp.sub_apply]
        linarith
      have htan : stdTangentialCLM n (z₂ - z₁) = 0 := by
        have h1 := congrArg Prod.fst heq
        simp only [fst_stdPsi] at h1
        rw [map_sub, h1, sub_self]
      have hv_eq := eq_re_smul_normal_of_stdTangentialCLM_eq_zero S.hn htan
      change z₂ - z₁ = ((z₂ - z₁) S.normalIdx).re • (Cn.e S.normalIdx : Cn n) at hv_eq
      rw [hre0, zero_smul, sub_eq_zero] at hv_eq
      exact hv_eq.symm
    have hift := Catlin.Cited.w9Ift_injOn_finrank_eq hrank Metric.isOpen_ball hPsi_smooth
      hPsi_inj hDerivInj
    have step9 : Set.InjOn (stdPsi S.r) (Metric.ball (0 : Cn n) R0) ∧
        IsOpen (stdPsi S.r '' Metric.ball (0 : Cn n) R0) ∧
        ContDiffOn ℝ ∞ (Function.invFunOn (stdPsi S.r) (Metric.ball (0 : Cn n) R0))
          (stdPsi S.r '' Metric.ball (0 : Cn n) R0) ∧
        (∀ z ∈ Metric.ball (0 : Cn n) R0,
          Function.invFunOn (stdPsi S.r) (Metric.ball (0 : Cn n) R0) (stdPsi S.r z) = z) :=
      ⟨hPsi_inj, hift.1, hift.2.2.1, hift.2.2.2.2.1⟩
    -- Step 10: Smoothness and `g`-orthonormality of `stdCoframe`, assembling `stdSys`.
    have step10 : ∃ stdSys : AdmissibleSystem S,
        stdSys.Uc = Metric.ball (0 : Cn n) R0 ∧
        (∀ z ∈ stdSys.Uc, stdSys.Ψ z = stdPsi S.r z) ∧
        (∀ a : Fin n, ∀ z ∈ stdSys.Uc, stdSys.coframe a z = stdCoframe S a z) := by
      let Uc : Set (Cn n) := Metric.ball (0 : Cn n) R0
      let X : Fin n → Cn n → Cn n := fun j z => stdRawCovectors S z j.val
      have hX_smooth : ∀ j : Fin n, ContDiffOn ℝ ∞ (X j) Uc := by
        intro j
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have hX0 : X j = delR S := funext fun z => by simp [X, hj0, stdRawCovectors]
          rw [hX0]
          have hdz : ∀ i : Fin n, ContDiffOn ℝ ∞ (dz i (cplx S.r)) Uc := fun i =>
            (((S.isDefining_r.smooth.cplx).dz S.isDefining_r.isOpen i).mono hUc_sub_Vr)
          have hpi : ContDiffOn ℝ ∞ (fun z i => dz i (cplx S.r) z) Uc :=
            contDiffOn_pi.mpr hdz
          exact (cnMkCLM n).contDiff.comp_contDiffOn hpi
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
          have hm_lt : m < n := by have := j.isLt; omega
          have hXm : X j = fun _ => Cn.e ⟨m, hm_lt⟩ := funext fun z => by
            simp [X, hm, stdRawCovectors, hm_lt]
          rw [hXm]
          exact contDiffOn_const
      have hX_lin : ∀ z ∈ Uc, LinearIndependent ℂ (fun j => X j z) := by
        intro z hz
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc0 : c ⟨0, S.hn⟩ = 0 := by
          have hsn := congrArg (fun w : Cn n => w S.normalIdx) hc
          rw [cn_sum_apply] at hsn
          have hsn' : (∑ j : Fin n, c j * X j z S.normalIdx) = 0 := by
            simpa [PiLp.smul_apply, smul_eq_mul] using hsn
          have hsum : (∑ j : Fin n, c j * X j z S.normalIdx) =
              c ⟨0, S.hn⟩ * dz S.normalIdx (cplx S.r) z := by
            rw [Fintype.sum_eq_single ⟨0, S.hn⟩]
            · simp [X, stdRawCovectors, delR, delCovector]
            · intro j hj
              have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
              obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
              have hm_lt : m < n := by have := j.isLt; omega
              have hm_ne : S.normalIdx ≠ ⟨m, hm_lt⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega
              simp [X, hm, stdRawCovectors, hm_lt, hm_ne]
          rw [hsum] at hsn'
          have hdz_ne : dz S.normalIdx (cplx S.r) z ≠ 0 := by
            have hge := step7.2 z (hUc_sub_BR0 hz)
            intro h0
            rw [h0, norm_zero] at hge
            linarith only [hcStar_pos, hge]
          exact (mul_eq_zero.mp hsn').resolve_right hdz_ne
        intro j
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · exact (Fin.ext hj0 : j = ⟨0, S.hn⟩) ▸ hc0
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
          have hm_lt : m < n := by have := j.isLt; omega
          have hcm := congrArg (fun w : Cn n => w ⟨m, hm_lt⟩) hc
          rw [cn_sum_apply] at hcm
          have hcm' : (∑ k : Fin n, c k * X k z ⟨m, hm_lt⟩) = 0 := by
            simpa [PiLp.smul_apply, smul_eq_mul] using hcm
          have hsum : (∑ k : Fin n, c k * X k z ⟨m, hm_lt⟩) = c j := by
            rw [Fintype.sum_eq_single j]
            · simp [X, hm, stdRawCovectors, hm_lt]
            · intro k hk
              rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
              · have hk_eq : k = ⟨0, S.hn⟩ := Fin.ext hk0
                rw [hk_eq, hc0, zero_mul]
              · obtain ⟨m', hm'⟩ : ∃ m' : ℕ, k.val = m' + 1 := ⟨k.val - 1, by omega⟩
                have hm'_lt : m' < n := by have := k.isLt; omega
                have hne : (⟨m, hm_lt⟩ : Fin n) ≠ ⟨m', hm'_lt⟩ := fun h => hk (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this; omega))
                simp [X, hm', stdRawCovectors, hm'_lt, hne]
          rwa [hsum] at hcm'
      obtain ⟨hY_smooth, hY_orth, _⟩ := Catlin.Cited.gramSchmidt_covector
        (fun a b => (S.smooth_G a b).mono hUc_sub_Nhd)
        (fun z hz => S.posDef_G z (hUc_sub_Nhd hz))
        hX_smooth hX_lin
      have hgs_eq : ∀ (z : Cn n) (i : Fin n),
          gramSchmidtAux (S.G z) (stdRawCovectors S z) n i =
            Catlin.Standard.Algebra.gramSchmidtNormedAt ((S.G z)⁻¹).transpose
              (fun j : Fin n => X j z) i := by
        intro z i
        exact Catlin.Cited.gramSchmidt_snoc ((S.G z)⁻¹).transpose (stdRawCovectors S z)
          (gramSchmidtAux (S.G z) (stdRawCovectors S z)) (fun _ => rfl) n i
      let idxFn (a : Fin n) : Fin n :=
        if h : a.val < n - 1 then ⟨a.val + 1, by omega⟩ else ⟨0, S.hn⟩
      have hidx_inj : Function.Injective idxFn := by
        intro a b hab
        dsimp only [idxFn] at hab
        split_ifs at hab with ha hb
        · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
        · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      have hco_eq : ∀ a : Fin n, ∀ z : Cn n,
          stdCoframe S a z =
            Catlin.Standard.Algebra.gramSchmidtNormedAt ((S.G z)⁻¹).transpose
              (fun j : Fin n => X j z) (idxFn a) := by
        intro a z
        unfold stdCoframe
        dsimp only [idxFn]
        split_ifs with ha <;> exact hgs_eq z _
      refine ⟨
        { Uc := Uc
          Ψ := stdPsi S.r
          Ψinv := Function.invFunOn (stdPsi S.r) Uc
          coframe := stdCoframe S
          isOpen_Uc := Metric.isOpen_ball
          z₀_mem_Uc := by rw [hS.z₀_eq_zero]; exact Metric.mem_ball_self hR0_pos
          Uc_sub_Vr := hUc_sub_Vr
          Uc_sub_Nhd := hUc_sub_Nhd
          isOpen_image := step9.2.1
          smooth_Ψ := hPsi_smooth
          smooth_Ψinv := step9.2.2.1
          left_inv := step9.2.2.2
          last_eq_r := fun _ _ => rfl
          smooth_coframe := fun a => by
            have heq : stdCoframe S a = fun z =>
                Catlin.Standard.Algebra.gramSchmidtNormedAt ((S.G z)⁻¹).transpose
                  (fun j : Fin n => X j z) (idxFn a) := funext (hco_eq a)
            rw [heq]
            exact hY_smooth (idxFn a)
          orthonormal_coframe := fun z hz a b => by
            dsimp only
            rw [hco_eq a z, hco_eq b z]
            change Catlin.Standard.Algebra.hermInner ((S.G z)⁻¹).transpose _ _ = _
            rw [hY_orth z hz (idxFn a) (idxFn b)]
            simp [hidx_inj.eq_iff]
          normal_coframe := fun z _ => stdCoframe_normalIdx S z },
        rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rcases step10 with ⟨stdSys, hUc, hΨ_eq, hcoframe_eq⟩
    -- Step 11: Upper ball-distortion inclusion `Ψ(B_τ(z)) ⊆ B_{L_Ψ τ}(Ψ(z))`.
    have step11 : ∀ (z : Cn n) (τ : ℝ), Metric.closedBall z τ ⊆ stdSys.Uc →
        stdSys.Ψ '' Metric.ball z τ ⊆ Metric.ball (stdSys.Ψ z) (constLPsi Cr * τ) := by
      intro z τ hτ y hy
      rcases hy with ⟨z', hz', rfl⟩
      have hτ_pos : 0 < τ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz')
      have hz_Uc : z ∈ stdSys.Uc := hτ (Metric.mem_closedBall_self hτ_pos.le)
      have hz'_Uc : z' ∈ stdSys.Uc := hτ (Metric.ball_subset_closedBall hz')
      have hz_BR0 : z ∈ B_R0 := Metric.ball_subset_closedBall (hUc ▸ hz_Uc)
      have hz'_BR0 : z' ∈ B_R0 := Metric.ball_subset_closedBall (hUc ▸ hz'_Uc)
      rw [Metric.mem_ball, hΨ_eq z' hz'_Uc, hΨ_eq z hz_Uc, Prod.dist_eq]
      refine max_lt ?_ ?_
      · change dist (stdTangentialCLM n z') (stdTangentialCLM n z) < constLPsi Cr * τ
        rw [dist_eq_norm, ← map_sub]
        have h1 : ‖stdTangentialCLM n (z' - z)‖ ≤ ‖z' - z‖ := norm_stdTangentialCLM_le S.hn _
        have h2 : ‖z' - z‖ < τ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz'
        have h3 : τ < constLPsi Cr * τ := by
          unfold constLPsi
          nlinarith only [hτ_pos, hOneLeCr]
        exact lt_of_le_of_lt h1 (lt_trans h2 h3)
      · change |S.r z' - S.r z| < constLPsi Cr * τ
        have h1 : |S.r z' - S.r z| ≤ Cr * ‖z' - z‖ := step6.1 z' hz'_BR0 z hz_BR0
        have h2 : ‖z' - z‖ < τ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz'
        have h3 : Cr * ‖z' - z‖ < Cr * τ := mul_lt_mul_of_pos_left h2 hCr_pos
        have h4 : Cr * τ < constLPsi Cr * τ := by
          unfold constLPsi
          nlinarith only [hτ_pos]
        exact lt_of_le_of_lt h1 (lt_trans h3 h4)
    have hcStar_lt_Cr : cStar < Cr := by
      have h0_mem_R' : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) R' :=
        Metric.mem_closedBall_self hR'.le
      have hle : cStar ≤ ‖fderiv ℝ S.r 0‖ := by
        rw [← hS.partialRe_normal_eq, partialRe]
        exact (le_abs_self _).trans
          (by simpa [norm_cn_e] using (fderiv ℝ S.r 0).le_opNorm (Cn.e S.normalIdx))
      have hnorm : ‖fderiv ℝ S.r 0‖ ≤ Cr - 1 := by
        have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ S.r) S.Vr :=
          S.isDefining_r.smooth.fderiv_of_isOpen S.isDefining_r.isOpen (by simp)
        have hfd_cont : ContinuousOn (fun w => ‖fderiv ℝ S.r w‖) (Metric.closedBall (0 : Cn n) R') :=
          (hfd_cd.continuousOn.mono hVr).norm
        have hcomp : IsCompact ((fun w => ‖fderiv ℝ S.r w‖) '' Metric.closedBall (0 : Cn n) R') :=
          (isCompact_closedBall (0 : Cn n) R').image_of_continuousOn hfd_cont
        have hs : ‖fderiv ℝ S.r 0‖ ≤
            sSup ((fun w => ‖fderiv ℝ S.r w‖) '' Metric.closedBall (0 : Cn n) R') :=
          le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ h0_mem_R')
        change ‖fderiv ℝ S.r 0‖ ≤ constCr S.r R' - 1
        unfold constCr; linarith only [hs]
      linarith only [hle, hnorm]
    have hcPsi_pos : 0 < constCPsi cStar Cr := constCPsi_pos hcStar_pos hCr_pos
    have hcPsi_lt : constCPsi cStar Cr < (1 / 8 : ℝ) := by
      unfold constCPsi
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hcStar_lt_Cr]
    have hcPsi_le_eighth : constCPsi cStar Cr ≤ cStar / 8 := by
      unfold constCPsi
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hcStar_pos, hOneLeCr]
    -- Step 12: Construction of segment endpoints `(x', s_±)` inside `B_τ(z)` for `(x', t) ∈ B_{c_Ψ τ}(Ψ(z))`.
    have step12 : ∀ (z : Cn n) (τ : ℝ), 0 < τ → Metric.closedBall z τ ⊆ stdSys.Uc →
        ∀ y ∈ Metric.ball (stdSys.Ψ z) (constCPsi cStar Cr * τ),
          ∃ z_mid : Cn n,
            stdTangentialCLM n z_mid = y.1 ∧
            ‖z_mid - z‖ < constCPsi cStar Cr * τ ∧
            (∀ s ∈ Set.Icc (-(τ / 2)) (τ / 2), z_mid + s • Cn.e S.normalIdx ∈ Metric.ball z τ) := by
      intro z τ hτ hτ_sub y hy
      have hz_Uc : z ∈ stdSys.Uc := hτ_sub (Metric.mem_closedBall_self hτ.le)
      let z_mid : Cn n := z + stdTangentialLift n (y.1 - stdTangentialCLM n z)
      have hdist : ‖y.1 - stdTangentialCLM n z‖ < constCPsi cStar Cr * τ := by
        have hy_dist : dist y (stdPsi S.r z) < constCPsi cStar Cr * τ := by
          simpa [hΨ_eq z hz_Uc] using Metric.mem_ball.mp hy
        have hfst : dist y.1 (stdTangentialCLM n z) ≤ dist y (stdPsi S.r z) := by
          rw [Prod.dist_eq, fst_stdPsi]; exact le_max_left _ _
        rw [dist_eq_norm] at hfst
        exact lt_of_le_of_lt hfst hy_dist
      refine ⟨z_mid, ?_, ?_, ?_⟩
      · simp [z_mid, map_add, stdTangentialCLM_lift S.hn]
      · simpa [z_mid, norm_stdTangentialLift S.hn] using hdist
      · intro s hs
        rw [Metric.mem_ball, dist_eq_norm]
        have hmid : ‖z_mid - z‖ < constCPsi cStar Cr * τ := by
          simpa [z_mid, norm_stdTangentialLift S.hn] using hdist
        have htri : ‖z_mid + s • Cn.e S.normalIdx - z‖ ≤ ‖z_mid - z‖ + |s| := by
          calc ‖z_mid + s • Cn.e S.normalIdx - z‖
              = ‖(z_mid - z) + s • Cn.e S.normalIdx‖ := by congr 1; abel
            _ ≤ ‖z_mid - z‖ + ‖s • (Cn.e S.normalIdx : Cn n)‖ := norm_add_le _ _
            _ = ‖z_mid - z‖ + |s| := by
              rw [norm_smul, Real.norm_eq_abs, norm_cn_e, mul_one]
        have hs_abs : |s| ≤ τ / 2 := abs_le.mpr hs
        have hmid_lt : ‖z_mid - z‖ < τ / 8 := by
          have : constCPsi cStar Cr * τ < (1 / 8 : ℝ) * τ := mul_lt_mul_of_pos_right hcPsi_lt hτ
          linarith only [hmid, this]
        linarith only [hτ, htri, hs_abs, hmid_lt]
    -- Step 13: Monotonicity bounds at `s_± = ± τ / 2`.
    have step13 : ∀ (z : Cn n) (τ : ℝ), 0 < τ → Metric.closedBall z τ ⊆ stdSys.Uc →
        ∀ y ∈ Metric.ball (stdSys.Ψ z) (constCPsi cStar Cr * τ),
          ∀ z_mid : Cn n,
            ‖z_mid - z‖ < constCPsi cStar Cr * τ →
            (∀ s ∈ Set.Icc (-(τ / 2)) (τ / 2), z_mid + s • Cn.e S.normalIdx ∈ Metric.ball z τ) →
            S.r (z_mid + (-(τ / 2)) • Cn.e S.normalIdx) < y.2 ∧
              y.2 < S.r (z_mid + (τ / 2) • Cn.e S.normalIdx) := by
      intro z τ hτ hτ_sub y hy z_mid hz_mid hseg
      have hz_Uc : z ∈ stdSys.Uc := hτ_sub (Metric.mem_closedBall_self hτ.le)
      have hz_BR0 : z ∈ B_R0 := Metric.ball_subset_closedBall (hUc ▸ hz_Uc)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(τ / 2)) (τ / 2) :=
        ⟨by linarith only [hτ], by linarith only [hτ]⟩
      have hz_mid_BR0 : z_mid ∈ B_R0 := by
        have hmem := hseg 0 h0_mem
        simp only [zero_smul, add_zero] at hmem
        exact Metric.ball_subset_closedBall (hUc ▸ hτ_sub (Metric.ball_subset_closedBall hmem))
      let ψ : ℝ → ℝ := fun s => S.r (z_mid + s • Cn.e S.normalIdx)
      have hψ_deriv : ∀ s ∈ Set.Icc (-(τ / 2)) (τ / 2),
          HasDerivAt ψ (partialRe S.normalIdx S.r (z_mid + s • Cn.e S.normalIdx)) s := by
        intro s hs
        have hs_BR0 : z_mid + s • Cn.e S.normalIdx ∈ B_R0 :=
          Metric.ball_subset_closedBall (hUc ▸ hτ_sub (Metric.ball_subset_closedBall (hseg s hs)))
        have hγ : HasDerivAt (fun t : ℝ => z_mid + t • Cn.e S.normalIdx) (Cn.e S.normalIdx) s := by
          simpa [one_smul] using (hasDerivAt_id s).smul_const (Cn.e S.normalIdx) |>.const_add z_mid
        exact (hr_diff _ hs_BR0).hasFDerivAt.comp_hasDerivAt s hγ
      have hψ_slope : ∀ s ∈ Set.Icc (-(τ / 2)) (τ / 2),
          cStar / 2 ≤ partialRe S.normalIdx S.r (z_mid + s • Cn.e S.normalIdx) := by
        intro s hs
        exact step5 _ (Metric.ball_subset_closedBall
          (hUc ▸ hτ_sub (Metric.ball_subset_closedBall (hseg s hs))))
      have hplus : cStar * τ / 4 ≤ ψ (τ / 2) - ψ 0 := by
        have hle := Catlin.Cited.meanValue_1d_lower_endpoint (a := 0) (b := τ / 2)
          (by linarith only [hτ])
          (fun s hs => hψ_deriv s ⟨by linarith only [hs.1, hτ], hs.2⟩)
          (fun s hs => hψ_slope s ⟨by linarith only [hs.1, hτ], hs.2.le⟩)
        calc cStar * τ / 4 = (cStar / 2) * (τ / 2 - 0) := by ring
          _ ≤ ψ (τ / 2) - ψ 0 := hle
      have hminus : cStar * τ / 4 ≤ ψ 0 - ψ (-(τ / 2)) := by
        have hle := Catlin.Cited.meanValue_1d_lower_endpoint (a := -(τ / 2)) (b := 0)
          (by linarith only [hτ])
          (fun s hs => hψ_deriv s ⟨hs.1, by linarith only [hs.2, hτ]⟩)
          (fun s hs => hψ_slope s ⟨hs.1, by linarith only [hs.2, hτ]⟩)
        calc cStar * τ / 4 = (cStar / 2) * (0 - -(τ / 2)) := by ring
          _ ≤ ψ 0 - ψ (-(τ / 2)) := hle
      have hr_mid : |ψ 0 - S.r z| < cStar * τ / 8 := by
        have h1 : |ψ 0 - S.r z| ≤ Cr * ‖z_mid - z‖ := by
          simpa [ψ] using step6.1 z_mid hz_mid_BR0 z hz_BR0
        have h2 : Cr * ‖z_mid - z‖ < Cr * (constCPsi cStar Cr * τ) :=
          mul_lt_mul_of_pos_left hz_mid hCr_pos
        have h3 : Cr * (constCPsi cStar Cr * τ) = cStar * τ / 8 := by
          unfold constCPsi
          field_simp [hCr_pos.ne']
        linarith only [h1, h2, h3]
      have hy_dist : |y.2 - S.r z| < constCPsi cStar Cr * τ := by
        have h : dist y (stdPsi S.r z) < constCPsi cStar Cr * τ := by
          simpa [hΨ_eq z hz_Uc] using Metric.mem_ball.mp hy
        have hsnd : dist y.2 (S.r z) ≤ dist y (stdPsi S.r z) := by
          rw [Prod.dist_eq, snd_stdPsi]; exact le_max_right _ _
        rw [Real.dist_eq] at hsnd
        exact lt_of_le_of_lt hsnd h
      have hy_eight : |y.2 - S.r z| < cStar * τ / 8 := by
        calc |y.2 - S.r z| < constCPsi cStar Cr * τ := hy_dist
          _ ≤ (cStar / 8) * τ := mul_le_mul_of_nonneg_right hcPsi_le_eighth hτ.le
          _ = cStar * τ / 8 := by ring
      have hr_bds := abs_lt.mp hr_mid
      have hy_bds := abs_lt.mp hy_eight
      have hψp : ψ (τ / 2) = S.r (z_mid + (τ / 2) • Cn.e S.normalIdx) := rfl
      have hψm : ψ (-(τ / 2)) = S.r (z_mid + (-(τ / 2)) • Cn.e S.normalIdx) := rfl
      rw [← hψm, ← hψp]
      exact ⟨by linarith only [hminus, hr_bds.2, hy_bds.1],
        by linarith only [hplus, hr_bds.1, hy_bds.2]⟩
    -- Step 14: Lower ball-distortion inclusion `B_{c_Ψ τ}(Ψ(z)) ⊆ Ψ(B_τ(z))` via IVT.
    have step14 : ∀ (z : Cn n) (τ : ℝ), Metric.closedBall z τ ⊆ stdSys.Uc →
        Metric.ball (stdSys.Ψ z) (constCPsi cStar Cr * τ) ⊆ stdSys.Ψ '' Metric.ball z τ := by
      intro z τ hτ_sub y hy
      by_cases hτ_pos : 0 < τ
      · obtain ⟨z_mid, htan, hz_mid, hseg⟩ := step12 z τ hτ_pos hτ_sub y hy
        obtain ⟨hlo, hhi⟩ := step13 z τ hτ_pos hτ_sub y hy z_mid hz_mid hseg
        let g : ℝ → ℝ := fun s => S.r (z_mid + s • Cn.e S.normalIdx) - y.2
        have hg_cont : ContinuousOn g (Set.Icc (-(τ / 2)) (τ / 2)) := by
          refine ContinuousOn.sub ?_ continuousOn_const
          have hγ : Continuous (fun s : ℝ => z_mid + s • Cn.e S.normalIdx) :=
            continuous_const.add (continuous_id.smul continuous_const)
          refine (S.isDefining_r.smooth.continuousOn).comp hγ.continuousOn fun s hs => ?_
          exact hUc_sub_Vr (hUc ▸ hτ_sub (Metric.ball_subset_closedBall (hseg s hs)))
        obtain ⟨s₀, hs₀, hgs₀⟩ := Catlin.Cited.ivt_b (a := -(τ / 2)) (b := τ / 2)
          (by linarith only [hτ_pos]) hg_cont
          (by simp only [g]; linarith only [hlo])
          (by simp only [g]; linarith only [hhi])
        have hs₀_Icc : s₀ ∈ Set.Icc (-(τ / 2)) (τ / 2) := Set.Ioo_subset_Icc_self hs₀
        let w : Cn n := z_mid + s₀ • Cn.e S.normalIdx
        have hw_ball : w ∈ Metric.ball z τ := hseg s₀ hs₀_Icc
        have hw_Uc : w ∈ stdSys.Uc := hτ_sub (Metric.ball_subset_closedBall hw_ball)
        refine ⟨w, hw_ball, ?_⟩
        rw [hΨ_eq w hw_Uc]
        have htan0 : stdTangentialCLM n (Cn.e S.normalIdx) = 0 := stdTangentialCLM_normal_real S.hn
        apply Prod.ext
        · rw [fst_stdPsi]
          dsimp only [w]
          rw [map_add, map_smul, htan, htan0, smul_zero, add_zero]
        · simp only [snd_stdPsi]
          exact sub_eq_zero.mp hgs₀
      · exfalso
        have hle : constCPsi cStar Cr * τ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcPsi_pos.le (not_lt.mp hτ_pos)
        have hd := Metric.mem_ball.mp hy
        linarith only [hle, hd, dist_nonneg (x := y) (y := stdSys.Ψ z)]
    -- Step 15: `∂_{x_n} Ψ = (0, ∂_{x_n} r)` and `∂_{x_n}(f ∘ Ψ)(Ψ⁻¹ y) = (∂_{x_n} r)(Ψ⁻¹ y) ∂_t f(y)`.
    have step15 :
        (∀ z ∈ stdSys.Uc,
          fderiv ℝ stdSys.Ψ z (Cn.e S.normalIdx) = (0, partialRe S.normalIdx S.r z)) ∧
        (∀ y ∈ stdSys.Ψ '' stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
          DifferentiableAt ℝ f y →
          partialRe S.normalIdx (f ∘ stdSys.Ψ) (stdSys.Ψinv y) =
            ((partialRe S.normalIdx S.r (stdSys.Ψinv y) : ℝ) : ℂ) * C87.partialNormal f y) :=
      stdSys_partialRe_comp stdSys hΨ_eq fun z hz => hr_diff z (Metric.ball_subset_closedBall (hUc ▸ hz))
    exact ⟨step5, step6.1, step6.2, step7.1, step7.2,
      stdSys, hUc, hΨ_eq, hcoframe_eq,
      fun z τ hτ => ⟨step11 z τ hτ, step14 z τ hτ⟩,
      step15.1, step15.2⟩

end Catlin.C83.W9

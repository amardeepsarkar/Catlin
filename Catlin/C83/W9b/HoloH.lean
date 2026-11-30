import Catlin.C83.W9b.Small
import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9b.Straightening
import Catlin.C83.W9b.Tube
import Catlin.C83.W9b.LogPsh
import Catlin.Cited.W9Hormander
import Catlin.Cited.W9Elliptic
import Catlin.Cited.W9Psh
import Catlin.Cited.MeanValue
import Catlin.Cited.LebesgueBalls
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Psh.LeviPseudoconvexDomain

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal Topology

namespace Catlin.C83.W9

section HoloHHelpers

private theorem norm_cn_e {n : ℕ} (j : Fin n) : ‖(Cn.e j : Cn n)‖ = 1 := by
  simp [Cn.e, PiLp.norm_single]

private theorem norm_projTan_le {n : ℕ} (z : Cn n) : ‖projTan z‖ ≤ ‖z‖ := by
  rw [projTan_eq_projPrime]
  exact norm_projPrime_le z

private theorem projTan_add {n : ℕ} (z w : Cn n) :
    projTan (z + w) = projTan z + projTan w := by
  apply Cn.ext
  intro j
  simp [projTan]

private theorem projTan_sub {n : ℕ} (z w : Cn n) :
    projTan (z - w) = projTan z - projTan w := by
  apply Cn.ext
  intro j
  simp [projTan]

private theorem joinTan_sub_joinTan {n : ℕ} (w₁ w₂ : Cn (n - 1)) (ζ₁ ζ₂ : ℂ) :
    joinTan w₁ ζ₁ - joinTan w₂ ζ₂ = joinTan (w₁ - w₂) (ζ₁ - ζ₂) := by
  apply Cn.ext
  intro j
  change joinTan w₁ ζ₁ j - joinTan w₂ ζ₂ j = joinTan (w₁ - w₂) (ζ₁ - ζ₂) j
  unfold joinTan
  by_cases hj : j.val < n - 1
  · simp [hj]
  · simp [hj]

private theorem joinTan_eq_add_smul_eNormal {n : ℕ} (S : Setting n) (p : Cn n) (t : ℝ) :
    joinTan (projTan p) (p S.normalIdx + (t : ℂ)) = p + t • Cn.e S.normalIdx := by
  apply Cn.ext
  intro j
  change joinTan (projTan p) (p S.normalIdx + (t : ℂ)) j = p j + t • (Cn.e S.normalIdx : Cn n) j
  unfold joinTan
  by_cases hj : j.val < n - 1
  · have hne : j ≠ S.normalIdx := (S.lt_normalIdx_iff j).mp hj
    simp [hj, projTan, Cn.e, hne]
  · have hjeq : j = S.normalIdx := by
      have hj_lt : j.val < n := j.isLt
      exact Fin.ext (by simp [Setting.val_normalIdx]; omega)
    subst hjeq
    simp [Cn.e, Complex.real_smul]

private theorem joinTan_sub_self_eq_smul {n : ℕ} (S : Setting n) (z : Cn n) (ζ : ℂ) :
    joinTan (projTan z) ζ - z = (ζ - z S.normalIdx) • (Cn.e S.normalIdx : Cn n) := by
  apply Cn.ext
  intro j
  change joinTan (projTan z) ζ j - z j = ((ζ - z S.normalIdx) • (Cn.e S.normalIdx : Cn n)) j
  unfold joinTan
  by_cases hj : j.val < n - 1
  · have hne : j ≠ S.normalIdx := (S.lt_normalIdx_iff j).mp hj
    simp [hj, projTan, Cn.e, hne]
  · have hjeq : j = S.normalIdx := by
      have hj_lt : j.val < n := j.isLt
      exact Fin.ext (by simp [Setting.val_normalIdx]; omega)
    subst hjeq
    simp [Cn.e]

private theorem norm_joinTan_sub_self {n : ℕ} (S : Setting n) (z : Cn n) (ζ : ℂ) :
    ‖joinTan (projTan z) ζ - z‖ = ‖z S.normalIdx - ζ‖ := by
  rw [joinTan_sub_self_eq_smul S z ζ, norm_smul, norm_cn_e, mul_one, norm_sub_rev]

private theorem norm_joinTan_same_zeta {n : ℕ} (hn : 1 ≤ n) (w₁ w₂ : Cn (n - 1)) (ζ : ℂ) :
    ‖joinTan w₁ ζ - joinTan w₂ ζ‖ = ‖w₁ - w₂‖ := by
  rw [joinTan_sub_joinTan, sub_self]
  have hsq : ‖joinTan (w₁ - w₂) (0 : ℂ)‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsplit : (∑ j : Fin n, ‖joinTan (w₁ - w₂) (0 : ℂ) j‖ ^ 2) =
        ∑ j : Fin ((n - 1) + 1), ‖joinTan (w₁ - w₂) (0 : ℂ) (Fin.cast (Nat.sub_add_cancel hn) j)‖ ^ 2 :=
      (Equiv.sum_comp (Fin.castOrderIso (Nat.sub_add_cancel hn)).toEquiv _).symm
    rw [hsplit, Fin.sum_univ_castSucc]
    have hlast : ‖joinTan (w₁ - w₂) (0 : ℂ)
        (Fin.cast (Nat.sub_add_cancel hn) (Fin.last (n - 1)))‖ ^ 2 = 0 := by
      have hnot : ¬ (Fin.cast (Nat.sub_add_cancel hn) (Fin.last (n - 1))).val < n - 1 := by
        simp
      simp [joinTan]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.cast (Nat.sub_add_cancel hn) j.castSucc).val < n - 1 := j.isLt
    simp [joinTan]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem cStar_lt_Cr {n p q : ℕ} (st : standing n p q) :
    st.cStar < st.Cr := by
  have h0_mem : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) st.R' :=
    Metric.mem_closedBall_self st.R'_pos.le
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ st.S.r z‖)
      (Metric.closedBall (0 : Cn n) st.R') :=
    ((st.S.isDefining_r.smooth.continuousOn_fderiv_of_isOpen st.S.isDefining_r.isOpen
      (by simp)).mono st.closedBall_R'_sub_Vr).norm
  have hcomp : IsCompact ((fun z => ‖fderiv ℝ st.S.r z‖) '' Metric.closedBall (0 : Cn n) st.R') :=
    (isCompact_closedBall (0 : Cn n) st.R').image_of_continuousOn hcont
  have hle_sup : ‖fderiv ℝ st.S.r 0‖ ≤ st.Cr - 1 := by
    have hle := le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ h0_mem)
    change ‖fderiv ℝ st.S.r 0‖ ≤
      constCr st.S.r st.R' - 1 at *
    unfold constCr at *
    linarith
  have hcStar_eq : st.cStar = fderiv ℝ st.S.r 0 (Cn.e st.S.normalIdx) :=
    st.normalized.partialRe_normal_eq.symm
  have hcStar_le : st.cStar ≤ ‖fderiv ℝ st.S.r 0‖ := by
    calc st.cStar = ‖fderiv ℝ st.S.r 0 (Cn.e st.S.normalIdx)‖ := by
          rw [← hcStar_eq, Real.norm_of_nonneg st.cStar_pos.le]
      _ ≤ ‖fderiv ℝ st.S.r 0‖ * ‖(Cn.e st.S.normalIdx : Cn n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ st.S.r 0‖ := by rw [norm_cn_e, mul_one]
  linarith

private theorem two_mul_R1_lt_half_R0 {n p q : ℕ} (st : standing n p q) :
    2 * st.R1 < st.R0 / 2 := by
  let z : Cn n := (2 * st.R1) • Cn.e ⟨0, st.S.hn⟩
  have hz_norm : ‖z‖ = 2 * st.R1 := by
    rw [norm_smul, Real.norm_eq_abs, norm_cn_e, mul_one, abs_of_pos (mul_pos two_pos st.R1_pos)]
  have hz_mem : z ∈ Metric.closedBall (0 : Cn n) (2 * st.R1) := by
    rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
  have hz_ball := (st.closedBall_two_R1_sub hz_mem).2
  rw [Metric.mem_ball, dist_zero_right, hz_norm] at hz_ball
  exact hz_ball

private theorem ball_KStar_mem_quarter_R1_R0_Vr' {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ) {z : Cn n}
    (hz : z ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ)) :
    z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
      z ∈ Metric.closedBall (0 : Cn n) fs.st.R0 ∧
      z ∈ fs.st.S.Vr := by
  have hz1 : z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) :=
    hσ.ball_KStar_subset_quarter_R1 hz
  have hz_half : z ∈ Metric.ball (0 : Cn n) (fs.st.R0 / 2) :=
    fs.quarter_R1_subset_half_R0 hz1
  have hz_R0 : z ∈ Metric.closedBall (0 : Cn n) fs.st.R0 := by
    rw [Metric.mem_ball, dist_zero_right] at hz_half
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [fs.st.R0_pos]
  have hz_R' : z ∈ Metric.closedBall (0 : Cn n) fs.st.R' :=
    Metric.closedBall_subset_closedBall (constR0_le_left _ _ _) hz_R0
  exact ⟨hz1, hz_R0, fs.st.closedBall_R'_sub_Vr hz_R'⟩

private theorem deriv_chi0_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : deriv chi0 s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact deriv_chi0_eq_zero_of_lt_zero hlt
  · have hcont : Continuous (deriv chi0) := contDiff_chi0.continuous_deriv (by simp)
    have hcl : IsClosed {t : ℝ | deriv chi0 t = 0} := isClosed_eq hcont continuous_const
    have hmem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨-(ε / 2), by change -(ε / 2) < 0; linarith, ?_⟩
      rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos (half_pos hε)]
      linarith
    exact closure_minimal (fun t (ht : t < 0) => deriv_chi0_eq_zero_of_lt_zero ht) hcl hmem

private theorem deriv_chi0_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : deriv chi0 s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact deriv_chi0_eq_zero_of_one_lt hlt
  · have hcont : Continuous (deriv chi0) := contDiff_chi0.continuous_deriv (by simp)
    have hcl : IsClosed {t : ℝ | deriv chi0 t = 0} := isClosed_eq hcont continuous_const
    have hmem : (1 : ℝ) ∈ closure (Set.Ioi (1 : ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨1 + ε / 2, by change 1 < 1 + ε / 2; linarith, ?_⟩
      rw [Real.dist_eq, show (1 : ℝ) - (1 + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    exact closure_minimal (fun t (ht : 1 < t) => deriv_chi0_eq_zero_of_one_lt ht) hcl hmem

private theorem contDiff_norm_sq_cn (m : ℕ) :
    ContDiff ℝ ∞ (fun x : Cn m => ‖x‖ ^ 2) := by
  have heq : (fun x : Cn m => ‖x‖ ^ 2) =
      fun x => ∑ j : Fin m, ((x j).re ^ 2 + (x j).im ^ 2) := by
    funext x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [heq]
  refine ContDiff.sum fun j _ => ?_
  have hre : ContDiff ℝ ∞ (fun x : Cn m => (x j).re) :=
    (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)).contDiff
  have him : ContDiff ℝ ∞ (fun x : Cn m => (x j).im) :=
    (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)).contDiff
  exact (hre.pow 2).add (him.pow 2)

private theorem contDiffAt_norm_cn {m : ℕ} {w : Cn m} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Cn m => ‖x‖) w := by
  have heq : (fun x : Cn m => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) :=
    funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm
  rw [heq]
  have hpos : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  exact (Real.contDiffAt_sqrt hpos).comp w (contDiff_norm_sq_cn m).contDiffAt

private theorem fderiv_apply_eq_zero_of_const_line' {n : ℕ} {F : Cn n → ℂ} {z v : Cn n}
    (hconst : ∀ t : ℝ, F (z + t • v) = F z) :
    fderiv ℝ F z v = 0 := by
  by_cases hd : DifferentiableAt ℝ F z
  · have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hf0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => F (z + t • v)) (fderiv ℝ F z v) 0 :=
      hf0.comp_hasDerivAt 0 h1
    have heq : (fun t : ℝ => F (z + t • v)) = fun _ : ℝ => F z := funext hconst
    rw [heq] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (F z))
  · simp [fderiv_zero_of_not_differentiableAt hd]

private theorem dzbar_eq_zero_of_indep_coord' {n : ℕ} {F : Cn n → ℂ} {z : Cn n} {k : Fin n}
    (hre : ∀ t : ℝ, F (z + t • Cn.e k) = F z)
    (him : ∀ t : ℝ, F (z + t • (Complex.I • Cn.e k)) = F z) :
    dzbar k F z = 0 := by
  simp only [dzbar, dzbarDir, fderiv_apply_eq_zero_of_const_line' hre,
    fderiv_apply_eq_zero_of_const_line' him, mul_zero, add_zero]

private theorem dbarCoord_zero_zero_coeff {n : ℕ} (f : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    PQForm.coeff (C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => f))
      default ⟨{k}, Finset.card_singleton k⟩ z = dzbar k f z := by
  let J : MultiIdx n 1 := ⟨{k}, Finset.card_singleton k⟩
  rw [C87.dbarCoord_coeff, koszulSign_zero, one_mul]
  have hattach : J.1.attach = {⟨k, Finset.mem_singleton_self k⟩} := by
    ext ⟨x, hx⟩
    simp [J] at hx ⊢
    exact hx
  rw [hattach, Finset.sum_singleton]
  have hws : wedgeSign J.1 k = 1 := by
    rw [← wedgeSign_erase_self J.1 k]
    simp [J, Finset.erase_singleton, wedgeSign_empty]
  have herase : MultiIdx.erase J k (Finset.mem_singleton_self k) = default :=
    Subsingleton.elim _ _
  rw [hws, one_mul, herase, PQForm.coeff_ofCoeff]

private theorem dbarCoord_zero_zero_eq_zero {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : ∀ k : Fin n, dzbar k f z = 0) :
    C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => f) z = 0 := by
  apply FormFiber.ext
  intro I J
  have hI : I = default := Subsingleton.elim I default
  subst hI
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp J.2
  have hJ : J = ⟨{k}, Finset.card_singleton k⟩ := Subtype.ext hk
  subst hJ
  change PQForm.coeff (C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => f))
    default ⟨{k}, Finset.card_singleton k⟩ z = 0
  rw [dbarCoord_zero_zero_coeff, hf k]

private theorem norm_sq_dbarCoord_zero_zero {n : ℕ} (f : Cn n → ℂ) (z : Cn n) :
    ‖C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => f) z‖ ^ 2 =
      ∑ k : Fin n, ‖dzbar k f z‖ ^ 2 := by
  rw [FormFiber.norm_sq_eq, Fintype.sum_unique]
  let e : Fin n ≃ MultiIdx n 1 :=
    { toFun := fun k => ⟨{k}, Finset.card_singleton k⟩
      invFun := fun J => (Finset.card_eq_one.mp J.2).choose
      left_inv := fun k => by
        have hch := (Finset.card_eq_one.mp
          (⟨{k}, Finset.card_singleton k⟩ : MultiIdx n 1).2).choose_spec
        have hmem : k ∈ ({(Finset.card_eq_one.mp
            (⟨{k}, Finset.card_singleton k⟩ : MultiIdx n 1).2).choose} : Finset (Fin n)) := by
          rw [← hch]
          exact Finset.mem_singleton_self k
        exact (Finset.mem_singleton.mp hmem).symm
      right_inv := fun J => Subtype.ext (Finset.card_eq_one.mp J.2).choose_spec.symm }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖PQForm.coeff (C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => f))
    default ⟨{k}, Finset.card_singleton k⟩ z‖ ^ 2 = ‖dzbar k f z‖ ^ 2
  rw [dbarCoord_zero_zero_coeff]

private theorem norm_sq_projTan_add_e {n : ℕ} (p' : Cn (n - 1)) {z : Cn n} {k : Fin n}
    (hk : k.val < n - 1) (t : ℝ) :
    ‖projTan (z + t • Cn.e k) - p'‖ ^ 2 =
      ‖projTan z - p'‖ ^ 2 + 2 * ((projTan z - p') ⟨k.val, hk⟩).re * t + t ^ 2 := by
  let w : Cn (n - 1) := projTan z - p'
  let jk : Fin (n - 1) := ⟨k.val, hk⟩
  have hw_t : projTan (z + t • Cn.e k) - p' = w + (t : ℂ) • Cn.e jk := by
    apply Cn.ext
    intro j
    have hj_ne : (⟨j.val, by omega⟩ : Fin n) = k ↔ j = jk := by
      rw [Fin.ext_iff, Fin.ext_iff]
    simp [w, jk, projTan, Cn.e, hj_ne, Complex.real_smul]
    ring
  rw [hw_t, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hdiff :
      (∑ j : Fin (n - 1), ‖(w + (t : ℂ) • Cn.e jk) j‖ ^ 2) - ∑ j : Fin (n - 1), ‖w j‖ ^ 2 =
        2 * (w jk).re * t + t ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jk]
    · have hjk : (w + (t : ℂ) • Cn.e jk) jk = w jk + (t : ℂ) := by
        simp [Cn.e]
      rw [hjk, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero]
      ring
    · intro j _ hne
      have hj : (w + (t : ℂ) • Cn.e jk) j = w j := by simp [Cn.e, hne]
      rw [hj, sub_self]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ jk))
  linarith

private theorem norm_sq_projTan_add_Ie {n : ℕ} (p' : Cn (n - 1)) {z : Cn n} {k : Fin n}
    (hk : k.val < n - 1) (t : ℝ) :
    ‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2 =
      ‖projTan z - p'‖ ^ 2 + 2 * ((projTan z - p') ⟨k.val, hk⟩).im * t + t ^ 2 := by
  let w : Cn (n - 1) := projTan z - p'
  let jk : Fin (n - 1) := ⟨k.val, hk⟩
  have hw_t : projTan (z + t • (Complex.I • Cn.e k)) - p' =
      w + ((t : ℂ) * Complex.I) • Cn.e jk := by
    apply Cn.ext
    intro j
    have hj_ne : (⟨j.val, by omega⟩ : Fin n) = k ↔ j = jk := by
      rw [Fin.ext_iff, Fin.ext_iff]
    simp [w, jk, projTan, Cn.e, hj_ne, Complex.real_smul, mul_comm]
    ring
  rw [hw_t, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hdiff :
      (∑ j : Fin (n - 1), ‖(w + ((t : ℂ) * Complex.I) • Cn.e jk) j‖ ^ 2) -
          ∑ j : Fin (n - 1), ‖w j‖ ^ 2 =
        2 * (w jk).im * t + t ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jk]
    · have hjk : (w + ((t : ℂ) * Complex.I) • Cn.e jk) jk = w jk + (t : ℂ) * Complex.I := by
        simp [Cn.e]
      rw [hjk, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one]
      ring
    · intro j _ hne
      have hj : (w + ((t : ℂ) * Complex.I) • Cn.e jk) j = w j := by simp [Cn.e, hne]
      rw [hj, sub_self]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ jk))
  linarith

private theorem norm_coord_le {n : ℕ} (z : Cn n) (j : Fin n) : ‖z j‖ ≤ ‖z‖ := by
  have hsq : ‖z j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖z i‖) (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def splitTanEquiv {n : ℕ} (hn : 1 ≤ n) :
    Cn n ≃L[ℝ] (Cn (n - 1) × ℂ) :=
  let le : Cn n ≃ₗ[ℝ] (Cn (n - 1) × ℂ) :=
    { toFun := fun z => (projTan z, z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      invFun := fun p => joinTan p.1 p.2
      left_inv := fun z => by
        apply Cn.ext
        intro j
        change joinTan (projTan z) (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) j = z j
        unfold joinTan
        by_cases hj : j.val < n - 1
        · simp [hj, projTan]
        · have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
            have := hn
            have := j.isLt
            exact Fin.ext (by simp; omega)
          simp [hjeq]
      right_inv := fun p => by
        refine Prod.ext (Cn.ext fun j => ?_) ?_
        · change projTan (joinTan p.1 p.2) j = p.1 j
          simp [projTan, joinTan]
        · change joinTan p.1 p.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = p.2
          simp [joinTan]
      map_add' := fun z w => Prod.ext (projTan_add z w) rfl
      map_smul' := fun c z => Prod.ext (Cn.ext fun j => by
        change projTan (c • z) j = c • projTan z j
        simp [projTan, Complex.real_smul]) rfl }
  { le with
    continuous_toFun := le.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := le.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp] private theorem splitTanEquiv_fst {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    (splitTanEquiv hn z).1 = projTan z := rfl

@[simp] private theorem splitTanEquiv_snd {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    (splitTanEquiv hn z).2 = z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

private theorem norm_sq_splitTanEquiv {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    ‖(splitTanEquiv hn z).1‖ ^ 2 + ‖(splitTanEquiv hn z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  change ‖projTan z‖ ^ 2 + ‖z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩‖ ^ 2 = ‖z‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsplit : (∑ j : Fin n, ‖z j‖ ^ 2) =
      ∑ k : Fin (n - 1 + 1), ‖z (Fin.cast (Nat.sub_add_cancel hn) k)‖ ^ 2 :=
    (Equiv.sum_comp (Fin.castOrderIso (Nat.sub_add_cancel hn)).toEquiv _).symm
  rw [hsplit, Fin.sum_univ_castSucc]
  congr 1

private theorem measurePreserving_splitTanEquiv {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.MeasurePreserving (splitTanEquiv hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n))
      (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1) × ℂ)) :=
  Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq
    (splitTanEquiv hn) (norm_sq_splitTanEquiv hn)

private theorem volume_preimage_ball_prod {n : ℕ} (hn : 2 ≤ n) (p' : Cn (n - 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    MeasureTheory.volume
        ((splitTanEquiv (by omega : 1 ≤ n)) ⁻¹' (Metric.ball p' r₁ ×ˢ Metric.ball (0 : ℂ) r₂)) =
      ENNReal.ofReal (unitBallVolRd (2 * n - 2) * r₁ ^ (2 * n - 2) * (Real.pi * r₂ ^ 2)) := by
  have hmp := measurePreserving_splitTanEquiv (by omega : 1 ≤ n)
  have hm : MeasureTheory.NullMeasurableSet (Metric.ball p' r₁ ×ˢ Metric.ball (0 : ℂ) r₂)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1) × ℂ)) :=
    (MeasurableSet.prod measurableSet_ball measurableSet_ball).nullMeasurableSet
  rw [hmp.measure_preimage hm]
  have hprod : (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1) × ℂ)) =
      (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1))).prod
        (MeasureTheory.volume : MeasureTheory.Measure ℂ) := rfl
  rw [hprod, MeasureTheory.Measure.prod_prod]
  have hb1 : MeasureTheory.volume (Metric.ball p' r₁) =
      ENNReal.ofReal (unitBallVolRd (2 * n - 2) * r₁ ^ (2 * n - 2)) := by
    rw [Catlin.Cited.lebesgueBalls_innerProduct_ball p' hr₁]
    have hfin : Module.finrank ℝ (Cn (n - 1)) = 2 * n - 2 := by
      have h1 : Module.finrank ℂ (Cn (n - 1)) = n - 1 := finrank_euclideanSpace_fin
      have h2 := Module.finrank_mul_finrank ℝ ℂ (Cn (n - 1))
      rw [Complex.finrank_real_complex, h1] at h2
      omega
    have hvol : Catlin.Cited.lebesgueBalls_euclidUnitVol (2 * n - 2) = unitBallVolRd (2 * n - 2) :=
      Catlin.Cited.lebesgueBalls_euclidUnitVol_eq_toReal (2 * n - 2)
    rw [hfin, hvol]
  have hb2 : MeasureTheory.volume (Metric.ball (0 : ℂ) r₂) =
      ENNReal.ofReal (Real.pi * r₂ ^ 2) := by
    rw [Catlin.Cited.lebesgueBalls_innerProduct_ball (0 : ℂ) hr₂]
    have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have hvol : Catlin.Cited.lebesgueBalls_euclidUnitVol 2 = Real.pi := by
      rw [show (2 : ℕ) = 2 * 1 from rfl,
        Catlin.Cited.lebesgueBalls_euclidUnitVol_two_mul 1,
        Catlin.Cited.lebesgueBalls_cnUnitVol_eq]
      norm_num
    rw [hfin, hvol]
  rw [hb1, hb2, ← ENNReal.ofReal_mul (by
    have := (unitBallVolRd_pos (2 * n - 2)).le
    positivity)]

private theorem holoH_step1_4 {n p q : ℕ} (fs : familyStanding n p q) {σ tSigma : ℝ}
    (hσ : small fs σ)
    (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar)
    (hpSigma : fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx ∈ frontier fs.st.S.Ω) :
    let pSigma : Cn n := fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx
    let δ : ℝ := fs.delta σ
    let p' : Cn (n - 1) := projTan pSigma
    let σh : ℝ := fs.st.cStar * δ / (8 * fs.st.Cr)
    let c3 : ℝ := 3 * fs.st.cStar / (8 * fs.st.Cr)
    let ζStar : ℂ := pSigma fs.st.S.normalIdx + (δ : ℂ)
    (joinTan p' ζStar ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
      fs.st.cStar * δ / 2 ≤ fs.st.S.r (joinTan p' ζStar)) ∧
    (∀ w' : Cn (n - 1), ‖w' - p'‖ ≤ σh →
      joinTan w' ζStar ∈ Metric.closedBall (0 : Cn n) fs.st.R0 ∧
        3 * fs.st.cStar * δ / 8 ≤ fs.st.S.r (joinTan w' ζStar)) ∧
    (∀ z ∈ fs.st.S.Ω ∩ Metric.closedBall (0 : Cn n) fs.st.R0,
      ‖projTan z - p'‖ ≤ σh → c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖) ∧
    (∀ z ∈ fs.st.S.Ω \ Metric.closedBall (0 : Cn n) fs.st.R0,
      ‖projTan z - p'‖ ≤ σh →
        fs.st.R0 / 4 ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ c3 * δ ≤ fs.st.R0 / 4) ∧
    (∀ z ∈ fs.st.S.Ω, ‖projTan z - p'‖ ≤ σh →
      c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ z fs.st.S.normalIdx - ζStar ≠ 0) := by
  intro pSigma δ p' σh c3 ζStar
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_pos : 0 < δ := hσ.delta_pos
  have hδ_le_σ : δ ≤ σ := hσ.delta_le_σ
  have hcStar_pos : 0 < fs.st.cStar := fs.st.cStar_pos
  have hCr_pos : 0 < fs.st.Cr := fs.st.Cr_pos
  have hcStar_lt_Cr : fs.st.cStar < fs.st.Cr := cStar_lt_Cr fs.st
  have hσh_pos : 0 < σh := by dsimp [σh]; positivity
  have hσh_lt_δ : σh < δ / 8 := by
    dsimp [σh]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hδ_pos, hcStar_lt_Cr]
  have hc3_pos : 0 < c3 := by dsimp [c3]; positivity
  have hc3_lt_one : c3 < 1 := by
    dsimp [c3]
    rw [div_lt_one (by positivity)]
    linarith [hcStar_lt_Cr, hcStar_pos]
  have hline_ball : ∀ s : ℝ, s ∈ Set.Icc 0 δ →
      pSigma + s • Cn.e fs.st.S.normalIdx ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) := by
    intro s hs
    have hK_gt : 2 * fs.C₁ / fs.st.cStar + 1 < fs.KStar := by
      have := fs.C₀_pos
      have := fs.RS_pos
      have h3 : 0 ≤ 3 * fs.c1 * (1 + fs.C1Prime) := by
        have := fs.c1_pos.le; have := fs.C1Prime_pos.le; positivity
      have := fs.A_pos
      have := fs.b_pos
      change 2 * fs.C₁ / fs.st.cStar + 1 <
        constKStar fs.C₀ fs.RS fs.c1 fs.C1Prime fs.A fs.C₁ fs.st.cStar fs.b
      unfold constKStar
      linarith
    have hsum_abs : |tSigma + s| ≤ (2 * fs.C₁ / fs.st.cStar + 1) * δ := by
      have hs_abs : |s| ≤ δ := by rw [abs_of_nonneg hs.1]; exact hs.2
      have ht_abs : |tSigma| ≤ (2 * fs.C₁ / fs.st.cStar) * δ :=
        htSigma.trans_eq (by ring)
      calc |tSigma + s| ≤ |tSigma| + |s| := abs_add_le _ _
        _ ≤ (2 * fs.C₁ / fs.st.cStar) * δ + δ := add_le_add ht_abs hs_abs
        _ = (2 * fs.C₁ / fs.st.cStar + 1) * δ := by ring
    have heq : pSigma + s • Cn.e fs.st.S.normalIdx - fs.wSigma σ =
        (tSigma + s) • Cn.e fs.st.S.normalIdx := by
      dsimp [pSigma]
      rw [add_assoc, add_sub_cancel_left, ← add_smul]
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, norm_cn_e, mul_one]
    calc |tSigma + s| ≤ (2 * fs.C₁ / fs.st.cStar + 1) * δ := hsum_abs
      _ ≤ (2 * fs.C₁ / fs.st.cStar + 1) * σ :=
          mul_le_mul_of_nonneg_left hδ_le_σ (by have := fs.C₁_pos; positivity)
      _ < fs.KStar * σ := mul_lt_mul_of_pos_right hK_gt hσ_pos
  have hjoin_mem_ball : ∀ w' : Cn (n - 1), ‖w' - p'‖ ≤ σh →
      joinTan w' ζStar ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) := by
    intro w' hw'
    have hK_gt : 2 * fs.C₁ / fs.st.cStar + 1 + 1 / 8 < fs.KStar := by
      have := fs.C₀_pos
      have := fs.RS_pos
      have h3 : 0 ≤ 3 * fs.c1 * (1 + fs.C1Prime) := by
        have := fs.c1_pos.le; have := fs.C1Prime_pos.le; positivity
      have := fs.A_pos
      have := fs.b_pos
      change 2 * fs.C₁ / fs.st.cStar + 1 + 1 / 8 <
        constKStar fs.C₀ fs.RS fs.c1 fs.C1Prime fs.A fs.C₁ fs.st.cStar fs.b
      unfold constKStar
      linarith
    have hjp_eq : joinTan p' ζStar = pSigma + δ • Cn.e fs.st.S.normalIdx :=
      joinTan_eq_add_smul_eNormal fs.st.S pSigma δ
    have hdist1 : ‖joinTan w' ζStar - joinTan p' ζStar‖ ≤ δ / 8 := by
      rw [norm_joinTan_same_zeta fs.st.S.hn w' p' ζStar]
      linarith
    have hdist2 : ‖joinTan p' ζStar - fs.wSigma σ‖ ≤ (2 * fs.C₁ / fs.st.cStar + 1) * δ := by
      have heq : joinTan p' ζStar - fs.wSigma σ = (tSigma + δ) • Cn.e fs.st.S.normalIdx := by
        rw [hjp_eq]
        dsimp [pSigma]
        rw [add_assoc, add_sub_cancel_left, ← add_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, norm_cn_e, mul_one]
      have ht_abs : |tSigma| ≤ (2 * fs.C₁ / fs.st.cStar) * δ :=
        htSigma.trans_eq (by ring)
      calc |tSigma + δ| ≤ |tSigma| + |δ| := abs_add_le _ _
        _ = |tSigma| + δ := by rw [abs_of_pos hδ_pos]
        _ ≤ (2 * fs.C₁ / fs.st.cStar) * δ + δ := add_le_add ht_abs le_rfl
        _ = (2 * fs.C₁ / fs.st.cStar + 1) * δ := by ring
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖joinTan w' ζStar - fs.wSigma σ‖
        = ‖(joinTan w' ζStar - joinTan p' ζStar) + (joinTan p' ζStar - fs.wSigma σ)‖ := by
          congr 1; abel
      _ ≤ ‖joinTan w' ζStar - joinTan p' ζStar‖ + ‖joinTan p' ζStar - fs.wSigma σ‖ :=
          norm_add_le _ _
      _ ≤ δ / 8 + (2 * fs.C₁ / fs.st.cStar + 1) * δ := add_le_add hdist1 hdist2
      _ = (2 * fs.C₁ / fs.st.cStar + 1 + 1 / 8) * δ := by ring
      _ ≤ (2 * fs.C₁ / fs.st.cStar + 1 + 1 / 8) * σ :=
          mul_le_mul_of_nonneg_left hδ_le_σ (by have := fs.C₁_pos; positivity)
      _ < fs.KStar * σ := mul_lt_mul_of_pos_right hK_gt hσ_pos
  have step1 :
      joinTan p' ζStar ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
        fs.st.cStar * δ / 2 ≤ fs.st.S.r (joinTan p' ζStar) := by
    have hjp_ball : joinTan p' ζStar ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) :=
      hjoin_mem_ball p' (by simp [hσh_pos.le])
    have hjp_mem := ball_KStar_mem_quarter_R1_R0_Vr' fs hσ hjp_ball
    have hp0_mem := ball_KStar_mem_quarter_R1_R0_Vr' fs hσ (hline_ball 0 ⟨le_rfl, hδ_pos.le⟩)
    have hp0_eq : pSigma + (0 : ℝ) • Cn.e fs.st.S.normalIdx = pSigma := by simp
    have hr_pSigma : fs.st.S.r pSigma = 0 :=
      (fs.st.S.mem_frontier_iff_of_mem_Vr (hp0_eq ▸ hp0_mem.2.2)).mp hpSigma
    have hr_diff : ∀ z ∈ fs.st.S.Vr, DifferentiableAt ℝ fs.st.S.r z := fun z hz =>
      (fs.st.S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
        (fs.st.S.isDefining_r.isOpen.mem_nhds hz)
    let ψ : ℝ → ℝ := fun s => fs.st.S.r (pSigma + s • Cn.e fs.st.S.normalIdx)
    have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        HasDerivAt ψ (partialRe fs.st.S.normalIdx fs.st.S.r
          (pSigma + s • Cn.e fs.st.S.normalIdx)) s := by
      intro s hs
      have hs_Vr : pSigma + s • Cn.e fs.st.S.normalIdx ∈ fs.st.S.Vr :=
        (ball_KStar_mem_quarter_R1_R0_Vr' fs hσ (hline_ball s hs)).2.2
      have hline : HasDerivAt (fun t : ℝ => pSigma + t • Cn.e fs.st.S.normalIdx)
          (Cn.e fs.st.S.normalIdx) s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const (Cn.e fs.st.S.normalIdx)).const_add pSigma
      exact (hr_diff _ hs_Vr).hasFDerivAt.comp_hasDerivAt s hline
    have hψ_slope : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        fs.st.cStar / 2 ≤ partialRe fs.st.S.normalIdx fs.st.S.r
          (pSigma + s • Cn.e fs.st.S.normalIdx) :=
      fun s hs => fs.st.R1_bound _ (ball_KStar_mem_quarter_R1_R0_Vr' fs hσ (hline_ball s hs)).2.1
    have hlow := Catlin.Cited.meanValue_1d_lower_endpoint hδ_pos.le
      (fun s hs => hψ_deriv s ⟨hs.1, hs.2⟩)
      (fun s hs => hψ_slope s ⟨hs.1, hs.2.le⟩)
    have hjp_eq : joinTan p' ζStar = pSigma + δ • Cn.e fs.st.S.normalIdx :=
      joinTan_eq_add_smul_eNormal fs.st.S pSigma δ
    have hψ0 : ψ 0 = 0 := by simp [ψ, hr_pSigma]
    refine ⟨hjp_mem.1, ?_⟩
    rw [hjp_eq]
    change fs.st.cStar * δ / 2 ≤ ψ δ
    linarith [hlow, hψ0]
  have step2 :
      ∀ w' : Cn (n - 1), ‖w' - p'‖ ≤ σh →
        joinTan w' ζStar ∈ Metric.closedBall (0 : Cn n) fs.st.R0 ∧
          3 * fs.st.cStar * δ / 8 ≤ fs.st.S.r (joinTan w' ζStar) := by
    intro w' hw'
    have hw'_mem := ball_KStar_mem_quarter_R1_R0_Vr' fs hσ (hjoin_mem_ball w' hw')
    have hp'_mem := ball_KStar_mem_quarter_R1_R0_Vr' fs hσ
      (hjoin_mem_ball p' (by simp [hσh_pos.le]))
    have hR2 := (abs_le.mp (fs.st.R2_bound _ hp'_mem.2.1 _ hw'_mem.2.1)).2
    have hdiff_norm : ‖joinTan p' ζStar - joinTan w' ζStar‖ ≤ σh := by
      rw [norm_joinTan_same_zeta fs.st.S.hn p' w' ζStar, norm_sub_rev]
      exact hw'
    have hCr_bd : fs.st.Cr * ‖joinTan p' ζStar - joinTan w' ζStar‖ ≤ fs.st.cStar * δ / 8 := by
      calc fs.st.Cr * ‖joinTan p' ζStar - joinTan w' ζStar‖
          ≤ fs.st.Cr * σh := mul_le_mul_of_nonneg_left hdiff_norm hCr_pos.le
        _ = fs.st.cStar * δ / 8 := by dsimp [σh]; field_simp [hCr_pos.ne']
    exact ⟨hw'_mem.2.1, by linarith [step1.2, hR2, hCr_bd]⟩
  have step3 :
      ∀ z ∈ fs.st.S.Ω ∩ Metric.closedBall (0 : Cn n) fs.st.R0,
        ‖projTan z - p'‖ ≤ σh → c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ := by
    intro z ⟨hzΩ, hzR0⟩ htan
    have hzVr : z ∈ fs.st.S.Vr :=
      fs.st.closedBall_R'_sub_Vr (Metric.closedBall_subset_closedBall (constR0_le_left _ _ _) hzR0)
    have hrz : fs.st.S.r z < 0 := (fs.st.S.isDefining_r.mem_iff z hzVr).mp hzΩ
    obtain ⟨hzwR0, hr_zw⟩ := step2 (projTan z) htan
    have hR2 := (abs_le.mp (fs.st.R2_bound _ hzwR0 _ hzR0)).2
    rw [norm_joinTan_sub_self fs.st.S z ζStar] at hR2
    have hprod : 3 * fs.st.cStar * δ / 8 ≤ fs.st.Cr * ‖z fs.st.S.normalIdx - ζStar‖ := by
      linarith
    have hc3_eq : c3 * δ = (3 * fs.st.cStar * δ / 8) / fs.st.Cr := by
      dsimp [c3]; ring
    rw [hc3_eq]
    exact (div_le_iff₀ hCr_pos).mpr (by linarith)
  have step4 :
      ∀ z ∈ fs.st.S.Ω \ Metric.closedBall (0 : Cn n) fs.st.R0,
        ‖projTan z - p'‖ ≤ σh →
          fs.st.R0 / 4 ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ c3 * δ ≤ fs.st.R0 / 4 := by
    intro z ⟨_, hz_not⟩ htan
    have hz_gt : fs.st.R0 < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_not
    have hzw_ball : joinTan (projTan z) ζStar ∈ Metric.ball (0 : Cn n) (fs.st.R0 / 2) :=
      fs.quarter_R1_subset_half_R0 (ball_KStar_mem_quarter_R1_R0_Vr' fs hσ
        (hjoin_mem_ball (projTan z) htan)).1
    rw [Metric.mem_ball, dist_zero_right] at hzw_ball
    have htri : ‖z‖ - ‖joinTan (projTan z) ζStar‖ ≤ ‖z fs.st.S.normalIdx - ζStar‖ := by
      rw [← norm_joinTan_sub_self fs.st.S z ζStar, norm_sub_rev]
      exact norm_sub_norm_le z (joinTan (projTan z) ζStar)
    have hR1_lt : fs.st.R1 < fs.st.R0 / 4 := by linarith [two_mul_R1_lt_half_R0 fs.st]
    have hδ_lt_R0 : δ < fs.st.R0 / 4 := by
      have hK_ge : 2 ≤ fs.KStar := fs.two_le_KStar
      have hKσ := hσ.KStar_mul_le
      have hσ_le : 2 * σ ≤ fs.st.R1 / 8 := by nlinarith
      linarith
    refine ⟨by linarith, ?_⟩
    calc c3 * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc3_lt_one.le hδ_pos.le
      _ = δ := one_mul δ
      _ ≤ fs.st.R0 / 4 := hδ_lt_R0.le
  have h_denom :
      ∀ z ∈ fs.st.S.Ω, ‖projTan z - p'‖ ≤ σh →
        c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ z fs.st.S.normalIdx - ζStar ≠ 0 := by
    intro z hzΩ htan
    have hbd : c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ := by
      by_cases hzR0 : z ∈ Metric.closedBall (0 : Cn n) fs.st.R0
      · exact step3 z ⟨hzΩ, hzR0⟩ htan
      · obtain ⟨h1, h2⟩ := step4 z ⟨hzΩ, hzR0⟩ htan
        exact h2.trans h1
    have hpos : 0 < ‖z fs.st.S.normalIdx - ζStar‖ := lt_of_lt_of_le (mul_pos hc3_pos hδ_pos) hbd
    exact ⟨hbd, norm_pos_iff.mp hpos⟩
  exact ⟨step1, step2, step3, step4, h_denom⟩

private theorem holoH_step9_bound {n p q : ℕ} (fs : familyStanding n p q) (p' : Cn (n - 1))
    {δ CBeta : ℝ} (hδ_pos : 0 < δ)
    (β : PQForm n 0 1)
    (hβ_zero : ∀ z : Cn n,
      (‖projTan z - p'‖ ≤ (fs.st.cStar * δ / (8 * fs.st.Cr)) / 2 ∨
        fs.st.cStar * δ / (8 * fs.st.Cr) ≤ ‖projTan z - p'‖) → β z = 0)
    (hβ_bd : ∀ z ∈ fs.st.S.Ω, ‖β z‖ ≤ CBeta * δ ^ (-2 : ℝ)) :
    let φ : Cn n → EReal := fun z =>
      ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)
    (∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖β z‖ ^ 2) * EReal.exp (-φ z)) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2 *
          CBeta ^ 2 * δ ^ (-4 : ℝ)) := by
  intro φ
  let σh : ℝ := fs.st.cStar * δ / (8 * fs.st.Cr)
  have hσh_pos : 0 < σh := by
    have := fs.st.cStar_pos; have := fs.st.Cr_pos; dsimp [σh]; positivity
  let S_set : Set (Cn n) :=
    (splitTanEquiv fs.st.S.hn) ⁻¹'
      (Metric.ball p' σh ×ˢ Metric.ball (0 : ℂ) fs.st.S.D)
  let d : ℕ := 2 * n - 2
  have hd_eq : 2 * (n - 1) = d := by
    have := fs.two_le_n
    dsimp [d]
    omega
  let M : ℝ :=
    CBeta ^ 2 * δ ^ (-4 : ℝ) * (2 : ℝ) ^ d * σh ^ (-(d : ℝ))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hpt : ∀ z ∈ fs.st.S.Ω,
      ENNReal.ofReal (‖β z‖ ^ 2) * EReal.exp (-φ z) ≤
        S_set.indicator (fun _ => ENNReal.ofReal M) z := by
    intro z hz
    by_cases hlow : ‖projTan z - p'‖ ≤ σh / 2
    · have hβ0 : β z = 0 := hβ_zero z (Or.inl hlow)
      simp [hβ0]
    · by_cases hhigh : σh ≤ ‖projTan z - p'‖
      · have hβ0 : β z = 0 := hβ_zero z (Or.inr hhigh)
        simp [hβ0]
      · have hlow' : σh / 2 < ‖projTan z - p'‖ := lt_of_not_ge hlow
        have hhigh' : ‖projTan z - p'‖ < σh := lt_of_not_ge hhigh
        have hz_D : ‖z fs.st.S.normalIdx‖ < fs.st.S.D := by
          have hball : z ∈ Metric.ball (0 : Cn n) fs.st.S.D := fs.st.S.Ω_sub_ball hz
          rw [Metric.mem_ball, dist_zero_right] at hball
          exact lt_of_le_of_lt (norm_coord_le z fs.st.S.normalIdx) hball
        have hz_S : z ∈ S_set := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, splitTanEquiv_fst]
            exact hhigh'
          · rw [Metric.mem_ball, dist_zero_right, splitTanEquiv_snd]
            have hidx : (⟨n - 1, Nat.sub_lt fs.st.S.hn Nat.one_pos⟩ : Fin n) =
                fs.st.S.normalIdx := Fin.ext (by simp [Setting.val_normalIdx])
            simpa [hidx] using hz_D
        rw [Set.indicator_of_mem hz_S]
        have hw_pos : 0 < ‖projTan z - p'‖ := lt_trans (half_pos hσh_pos) hlow'
        have hexp : EReal.exp (-φ z) = ENNReal.ofReal (‖projTan z - p'‖ ^ (-(d : ℝ))) := by
          dsimp [φ]
          rw [hd_eq]
          exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_mul_log_ofReal hw_pos
        have hφ_le : ‖projTan z - p'‖ ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * σh ^ (-(d : ℝ)) := by
          have hexp_le : ‖projTan z - p'‖ ^ (-(d : ℝ)) ≤ (σh / 2) ^ (-(d : ℝ)) := by
            rw [Real.rpow_neg hw_pos.le, Real.rpow_neg (half_pos hσh_pos).le]
            refine inv_anti₀ (Real.rpow_pos_of_pos (half_pos hσh_pos) _) ?_
            exact Real.rpow_le_rpow (half_pos hσh_pos).le hlow'.le (Nat.cast_nonneg d)
          refine hexp_le.trans_eq ?_
          rw [div_eq_mul_inv, Real.mul_rpow hσh_pos.le (inv_nonneg.mpr two_pos.le),
            Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg, Real.rpow_natCast]
          ring
        have hβ_sq : ‖β z‖ ^ 2 ≤ CBeta ^ 2 * δ ^ (-4 : ℝ) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hβ_bd z hz) 2
          refine h1.trans_eq ?_
          rw [mul_pow, ← Real.rpow_two (δ ^ (-2 : ℝ)), ← Real.rpow_mul hδ_pos.le]
          norm_num
        rw [hexp, ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖β z‖ ^ 2 * ‖projTan z - p'‖ ^ (-(d : ℝ))
            ≤ (CBeta ^ 2 * δ ^ (-4 : ℝ)) * ((2 : ℝ) ^ d * σh ^ (-(d : ℝ))) :=
              mul_le_mul hβ_sq hφ_le (Real.rpow_nonneg hw_pos.le _) (by positivity)
          _ = M := by dsimp [M]; ring
  have hm : MeasurableSet S_set :=
    (MeasurableSet.prod measurableSet_ball measurableSet_ball).preimage
      (splitTanEquiv fs.st.S.hn).continuous.measurable
  calc (∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖β z‖ ^ 2) * EReal.exp (-φ z))
      ≤ ∫⁻ z in fs.st.S.Ω, S_set.indicator (fun _ => ENNReal.ofReal M) z :=
        MeasureTheory.setLIntegral_mono' fs.st.S.isOpen_Ω.measurableSet hpt
    _ ≤ ∫⁻ z, S_set.indicator (fun _ => ENNReal.ofReal M) z :=
        MeasureTheory.setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal M * MeasureTheory.volume S_set := by
        rw [MeasureTheory.lintegral_indicator hm, MeasureTheory.setLIntegral_const]
    _ = ENNReal.ofReal M *
          ENNReal.ofReal
            (unitBallVolRd d * σh ^ d * (Real.pi * fs.st.S.D ^ 2)) := by
        rw [volume_preimage_ball_prod fs.two_le_n p' hσh_pos fs.st.S.D_pos]
    _ = ENNReal.ofReal
          ((2 : ℝ) ^ d * unitBallVolRd d * Real.pi * fs.st.S.D ^ 2 *
            CBeta ^ 2 * δ ^ (-4 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hM_nn]
        congr 1
        have hpow : σh ^ (-(d : ℝ)) * σh ^ d = 1 := by
          rw [Real.rpow_neg hσh_pos.le, Real.rpow_natCast]
          exact inv_mul_cancel₀ (pow_ne_zero _ hσh_pos.ne')
        dsimp [M]
        linear_combination
          CBeta ^ 2 * δ ^ (-4 : ℝ) * (2 : ℝ) ^ d * unitBallVolRd d *
            Real.pi * fs.st.S.D ^ 2 * hpow

private theorem holoH_step11_bound {n p q : ℕ} (fs : familyStanding n p q) (pSigma : Cn n)
    (hpSigma : pSigma ∈ frontier fs.st.S.Ω) {δ CBeta : ℝ} (hδ_pos : 0 < δ)
    (hCBeta_nn : 0 ≤ CBeta) (θ : Cn n → ℂ)
    (hθ_meas : MeasureTheory.AEStronglyMeasurable θ (MeasureTheory.volume.restrict fs.st.S.Ω))
    (hθ_wt : (∫⁻ z in fs.st.S.Ω,
      ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-(((2 * (n - 1) : ℕ) : EReal) *
          ENNReal.log (ENNReal.ofReal ‖projTan z - projTan pSigma‖)))) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2 *
          CBeta ^ 2 * δ ^ (-4 : ℝ))) :
    MeasureTheory.MemLp θ 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
      fs.st.S.scalarEuclidL2Norm θ ≤
        (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
          Real.sqrt
            ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
          CBeta * δ ^ (-2 : ℝ) := by
  let p' : Cn (n - 1) := projTan pSigma
  let φ : Cn n → EReal := fun z =>
    ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)
  let Cθ : ℝ := (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2)
  have hCθ_pos : 0 < Cθ := by dsimp [Cθ]; have := fs.st.S.D_pos; positivity
  have hpSigma_le : ‖pSigma‖ ≤ fs.st.S.D := by
    have hcl : pSigma ∈ closure fs.st.S.Ω := frontier_subset_closure hpSigma
    have hsub : closure fs.st.S.Ω ⊆ Metric.closedBall (0 : Cn n) fs.st.S.D :=
      closure_minimal (fs.st.S.Ω_sub_ball.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hcl
  have hpt_θ : ∀ z ∈ fs.st.S.Ω,
      ENNReal.ofReal (‖θ z‖ ^ 2) ≤
        ENNReal.ofReal (Cθ ^ 2) *
          (ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) := by
    intro z hz
    by_cases hθz : θ z = 0
    · simp [hθz]
    · have hz_norm : ‖z‖ < fs.st.S.D := by
        simpa [Metric.mem_ball, dist_zero_right] using fs.st.S.Ω_sub_ball hz
      have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
      have hθz_pos : 0 < ‖θ z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hθz)
      by_cases htan0 : ‖projTan z - p'‖ = 0
      · have h2n_pos : 0 < 2 * (n - 1) := by have := fs.two_le_n; omega
        have hexp_top : EReal.exp (-φ z) = ⊤ := by
          dsimp [φ]
          rw [htan0]
          exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_natMul_log_ofReal_zero h2n_pos
        have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (Cθ ^ 2) :=
          ENNReal.ofReal_pos.mpr (pow_pos hCθ_pos 2)
        have hpos2 : (0 : ℝ≥0∞) < ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) :=
          ENNReal.ofReal_pos.mpr (mul_pos hθz_pos (Real.rpow_pos_of_pos h1z_pos _))
        rw [hexp_top, ENNReal.mul_top hpos2.ne', ENNReal.mul_top hpos1.ne']
        exact le_top
      · have htan_pos : 0 < ‖projTan z - p'‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm htan0)
        have htan_le : ‖projTan z - p'‖ ≤ 2 * fs.st.S.D := by
          have h1 : projTan z - p' = projTan (z - pSigma) := (projTan_sub z pSigma).symm
          calc ‖projTan z - p'‖ = ‖projTan (z - pSigma)‖ := by rw [h1]
            _ ≤ ‖z - pSigma‖ := norm_projTan_le _
            _ ≤ ‖z‖ + ‖pSigma‖ := norm_sub_le _ _
            _ ≤ fs.st.S.D + fs.st.S.D := add_le_add hz_norm.le hpSigma_le
            _ = 2 * fs.st.S.D := by ring
        have hexp : EReal.exp (-φ z) =
            ENNReal.ofReal (‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ))) := by
          dsimp [φ]
          exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_mul_log_ofReal htan_pos
        rw [hexp, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1z_pos.le _)),
          ← ENNReal.ofReal_mul (sq_nonneg Cθ)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv_z : (1 + fs.st.S.D ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg h1z_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos h1z_pos _) ?_
          exact Real.rpow_le_rpow h1z_pos.le
            (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg z) hz_norm.le 2)) (by norm_num)
        have hinv_t : (2 * fs.st.S.D) ^ (-((2 * (n - 1) : ℕ) : ℝ)) ≤
            ‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by have := fs.st.S.D_pos; positivity), Real.rpow_neg htan_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos htan_pos _) ?_
          exact Real.rpow_le_rpow htan_pos.le htan_le (Nat.cast_nonneg _)
        have hprod : 1 ≤ Cθ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) *
            ‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ))) := by
          have h1 : 1 = Cθ ^ 2 * ((1 + fs.st.S.D ^ 2) ^ (-2 : ℝ) *
              (2 * fs.st.S.D) ^ (-((2 * (n - 1) : ℕ) : ℝ))) := by
            have hD := fs.st.S.D_pos
            have hCsq : Cθ ^ 2 = (2 * fs.st.S.D) ^ (2 * (n - 1)) * (1 + fs.st.S.D ^ 2) ^ 2 := by
              dsimp [Cθ]
              rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2]
            rw [hCsq, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
              Real.rpow_natCast, Real.rpow_two]
            field_simp [hD.ne', (by positivity : 1 + fs.st.S.D ^ 2 ≠ 0)]
          have hD := fs.st.S.D_pos
          calc (1 : ℝ)
              = Cθ ^ 2 * ((1 + fs.st.S.D ^ 2) ^ (-2 : ℝ) *
                  (2 * fs.st.S.D) ^ (-((2 * (n - 1) : ℕ) : ℝ))) := h1
            _ ≤ Cθ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) *
                  ‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hinv_z hinv_t (Real.rpow_nonneg (by positivity) _)
                    (Real.rpow_nonneg h1z_pos.le _))
                  (sq_nonneg Cθ)
        calc ‖θ z‖ ^ 2 = ‖θ z‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖θ z‖ ^ 2 * (Cθ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) *
                ‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
          _ = Cθ ^ 2 * (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) *
                ‖projTan z - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ))) := by ring
  let R9 : ℝ :=
    (2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2 *
      CBeta ^ 2 * δ ^ (-4 : ℝ)
  have hR9_nn : 0 ≤ R9 := by
    have := (unitBallVolRd_pos (2 * n - 2)).le
    have := fs.st.S.D_pos.le
    dsimp [R9]
    positivity
  have hlint : (∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖θ z‖ ^ 2)) ≤ ENNReal.ofReal (Cθ ^ 2 * R9) := by
    calc (∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖θ z‖ ^ 2))
        ≤ ∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (Cθ ^ 2) *
            (ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) :=
          MeasureTheory.setLIntegral_mono' fs.st.S.isOpen_Ω.measurableSet hpt_θ
      _ = ENNReal.ofReal (Cθ ^ 2) * ∫⁻ z in fs.st.S.Ω,
            ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Cθ ^ 2) * ENNReal.ofReal R9 := by gcongr
      _ = ENNReal.ofReal (Cθ ^ 2 * R9) := (ENNReal.ofReal_mul (sq_nonneg Cθ)).symm
  have hmem : MeasureTheory.MemLp θ 2 (MeasureTheory.volume.restrict fs.st.S.Ω) := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hθ_meas]
    refine ⟨(hθ_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : MeasureTheory.Integrable (fun z => ‖θ z‖ ^ 2)
      (MeasureTheory.volume.restrict fs.st.S.Ω) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hθ_meas).mp hmem
  have hsq : fs.st.S.scalarEuclidL2NormSq θ ≤ Cθ ^ 2 * R9 := by
    unfold Setting.scalarEuclidL2NormSq
    have hof : ENNReal.ofReal (∫ z in fs.st.S.Ω, ‖θ z‖ ^ 2) =
        ∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖θ z‖ ^ 2) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg Cθ) hR9_nn)).mp (hof ▸ hlint)
  refine ⟨hmem, ?_⟩
  unfold Setting.scalarEuclidL2Norm
  calc Real.sqrt (fs.st.S.scalarEuclidL2NormSq θ)
      ≤ Real.sqrt (Cθ ^ 2 * R9) := Real.sqrt_le_sqrt hsq
    _ = Cθ * Real.sqrt R9 := by
        rw [Real.sqrt_mul (sq_nonneg Cθ), Real.sqrt_sq hCθ_pos.le]
    _ = _ := by
        have hδ4 : δ ^ (-4 : ℝ) = (δ ^ (-2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_two (δ ^ (-2 : ℝ)), ← Real.rpow_mul hδ_pos.le]; norm_num
        have hR9_eq : R9 =
            ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
              (CBeta * δ ^ (-2 : ℝ)) ^ 2 := by
          dsimp [R9]; rw [mul_pow, ← hδ4]; ring
        rw [hR9_eq, Real.sqrt_mul (by
          have := (unitBallVolRd_pos (2 * n - 2)).le; have := fs.st.S.D_pos.le; positivity),
          Real.sqrt_sq (mul_nonneg hCBeta_nn (Real.rpow_nonneg hδ_pos.le _))]
        dsimp [Cθ]
        ring

private theorem holoH_step12_bound {n p q : ℕ} (fs : familyStanding n p q) (p' : Cn (n - 1))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hσh_le_one : fs.st.cStar * δ / (8 * fs.st.Cr) ≤ 1) (ζStar : ℂ) :
    let σh : ℝ := fs.st.cStar * δ / (8 * fs.st.Cr)
    let c3 : ℝ := 3 * fs.st.cStar / (8 * fs.st.Cr)
    let fCut : Cn n → ℝ := fun z => chi0 (2 * ‖projTan z - p'‖ / σh - 1)
    let G : Cn n → ℂ := fun z => ((fCut z : ℝ) : ℂ) * (z fs.st.S.normalIdx - ζStar)⁻¹
    ContDiffOn ℝ ∞ G fs.st.S.Ω →
    (∀ z ∈ fs.st.S.Ω, σh ≤ ‖projTan z - p'‖ → G z = 0) →
    (∀ z ∈ fs.st.S.Ω, ‖projTan z - p'‖ ≤ σh →
      c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ z fs.st.S.normalIdx - ζStar ≠ 0) →
    MeasureTheory.MemLp G 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
      fs.st.S.scalarEuclidL2Norm G ≤
        (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) := by
  intro σh c3 fCut G hG_cd hG_zero h_denom
  have hcStar_pos : 0 < fs.st.cStar := fs.st.cStar_pos
  have hCr_pos : 0 < fs.st.Cr := fs.st.Cr_pos
  have hσh_pos : 0 < σh := by dsimp [σh]; positivity
  have hc3_pos : 0 < c3 := by dsimp [c3]; positivity
  let S_set : Set (Cn n) :=
    (splitTanEquiv fs.st.S.hn) ⁻¹'
      (Metric.ball p' σh ×ˢ Metric.ball (0 : ℂ) fs.st.S.D)
  have hS_meas : MeasurableSet S_set :=
    (MeasurableSet.prod measurableSet_ball measurableSet_ball).preimage
      (splitTanEquiv fs.st.S.hn).continuous.measurable
  have hG_meas : MeasureTheory.AEStronglyMeasurable G
      (MeasureTheory.volume.restrict fs.st.S.Ω) :=
    hG_cd.continuousOn.aestronglyMeasurable fs.st.S.isOpen_Ω.measurableSet
  have hpt_G : ∀ z ∈ fs.st.S.Ω,
      ‖G z‖ ^ 2 ≤ S_set.indicator (fun _ => ((c3 * δ)⁻¹) ^ 2) z := by
    intro z hz
    by_cases hhigh : σh ≤ ‖projTan z - p'‖
    · have hG0 : G z = 0 := hG_zero z hz hhigh
      rw [hG0, norm_zero, sq, zero_mul]
      exact Set.indicator_apply_nonneg fun _ => sq_nonneg _
    · have htan : ‖projTan z - p'‖ ≤ σh := (lt_of_not_ge hhigh).le
      have hbd := (h_denom z hz htan).1
      have hz_D : ‖z fs.st.S.normalIdx‖ < fs.st.S.D := by
        have hball : z ∈ Metric.ball (0 : Cn n) fs.st.S.D := fs.st.S.Ω_sub_ball hz
        rw [Metric.mem_ball, dist_zero_right] at hball
        exact lt_of_le_of_lt (norm_coord_le z fs.st.S.normalIdx) hball
      have hz_S : z ∈ S_set := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, splitTanEquiv_fst]
          exact lt_of_not_ge hhigh
        · rw [Metric.mem_ball, dist_zero_right, splitTanEquiv_snd]
          have hidx : (⟨n - 1, Nat.sub_lt fs.st.S.hn Nat.one_pos⟩ : Fin n) =
              fs.st.S.normalIdx := Fin.ext (by simp [Setting.val_normalIdx])
          simpa [hidx] using hz_D
      rw [Set.indicator_of_mem hz_S]
      have hf_bd : |fCut z| ≤ 1 := by
        rw [abs_of_nonneg (chi0_nonneg _)]
        exact chi0_le_one _
      have hinv_bd : ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖ ≤ (c3 * δ)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ (mul_pos hc3_pos hδ_pos) hbd
      have hG_bd : ‖G z‖ ≤ (c3 * δ)⁻¹ := by
        dsimp [G]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |fCut z| * ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖
            ≤ 1 * (c3 * δ)⁻¹ :=
              mul_le_mul hf_bd hinv_bd (norm_nonneg _) zero_le_one
          _ = (c3 * δ)⁻¹ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hG_bd 2
  have hS_vol : MeasureTheory.volume S_set =
      ENNReal.ofReal
        (unitBallVolRd (2 * n - 2) * σh ^ (2 * n - 2) * (Real.pi * fs.st.S.D ^ 2)) :=
    volume_preimage_ball_prod fs.two_le_n p' hσh_pos fs.st.S.D_pos
  have hS_lt_top : MeasureTheory.volume S_set < ⊤ := by
    rw [hS_vol]; exact ENNReal.ofReal_lt_top
  have h_ind_int : MeasureTheory.Integrable
      (S_set.indicator (fun _ => ((c3 * δ)⁻¹) ^ 2)) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff hS_meas).mpr
      (MeasureTheory.integrableOn_const hS_lt_top.ne)
  have hΩ_sub_ball : MeasureTheory.volume fs.st.S.Ω < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono fs.st.S.Ω_sub_ball)
      (Catlin.Cited.lebesgueBalls_ball_lt_top 0 fs.st.S.D)
  have hmem : MeasureTheory.MemLp G 2 (MeasureTheory.volume.restrict fs.st.S.Ω) := by
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict fs.st.S.Ω) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hΩ_sub_ball⟩
    refine MeasureTheory.MemLp.of_bound hG_meas (c3 * δ)⁻¹ ?_
    rw [MeasureTheory.ae_restrict_iff' fs.st.S.isOpen_Ω.measurableSet]
    filter_upwards with z hz
    by_cases hhigh : σh ≤ ‖projTan z - p'‖
    · rw [hG_zero z hz hhigh, norm_zero]
      exact inv_nonneg.mpr (mul_pos hc3_pos hδ_pos).le
    · have htan : ‖projTan z - p'‖ ≤ σh := (lt_of_not_ge hhigh).le
      have hbd := (h_denom z hz htan).1
      have hf_bd : |fCut z| ≤ 1 := by
        rw [abs_of_nonneg (chi0_nonneg _)]
        exact chi0_le_one _
      have hinv_bd : ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖ ≤ (c3 * δ)⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ (mul_pos hc3_pos hδ_pos) hbd
      dsimp [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |fCut z| * ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖
          ≤ 1 * (c3 * δ)⁻¹ := mul_le_mul hf_bd hinv_bd (norm_nonneg _) zero_le_one
        _ = (c3 * δ)⁻¹ := one_mul _
  have hint_G : MeasureTheory.Integrable (fun z => ‖G z‖ ^ 2)
      (MeasureTheory.volume.restrict fs.st.S.Ω) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hG_meas).mp hmem
  have hsq : fs.st.S.scalarEuclidL2NormSq G ≤
      ((c3 * δ)⁻¹) ^ 2 *
        (unitBallVolRd (2 * n - 2) * σh ^ (2 * n - 2) * (Real.pi * fs.st.S.D ^ 2)) := by
    unfold Setting.scalarEuclidL2NormSq
    calc (∫ z in fs.st.S.Ω, ‖G z‖ ^ 2)
        ≤ ∫ z in fs.st.S.Ω, S_set.indicator (fun _ => ((c3 * δ)⁻¹) ^ 2) z :=
          MeasureTheory.setIntegral_mono_on hint_G h_ind_int.integrableOn
            fs.st.S.isOpen_Ω.measurableSet hpt_G
      _ ≤ ∫ z, S_set.indicator (fun _ => ((c3 * δ)⁻¹) ^ 2) z :=
          MeasureTheory.setIntegral_le_integral h_ind_int
            (Filter.Eventually.of_forall fun _ => Set.indicator_apply_nonneg fun _ => sq_nonneg _)
      _ = ((c3 * δ)⁻¹) ^ 2 * MeasureTheory.volume.real S_set := by
          rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const,
            smul_eq_mul, mul_comm]
      _ = ((c3 * δ)⁻¹) ^ 2 *
            (unitBallVolRd (2 * n - 2) * σh ^ (2 * n - 2) * (Real.pi * fs.st.S.D ^ 2)) := by
          rw [MeasureTheory.Measure.real, hS_vol,
            ENNReal.toReal_ofReal (by
              have := (unitBallVolRd_pos (2 * n - 2)).le; have := fs.st.S.D_pos.le; positivity)]
  have hσh_pow : σh ^ (2 * n - 2) ≤ σh ^ 2 :=
    pow_le_pow_of_le_one hσh_pos.le hσh_le_one (by have := fs.two_le_n; omega)
  have hratio : σh / (c3 * δ) = 1 / 3 := by
    dsimp [σh, c3]
    field_simp [hcStar_pos.ne', hCr_pos.ne', hδ_pos.ne']
  have hsq2 : fs.st.S.scalarEuclidL2NormSq G ≤
      (1 / 3 : ℝ) ^ 2 * (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) := by
    refine hsq.trans ?_
    calc ((c3 * δ)⁻¹) ^ 2 *
            (unitBallVolRd (2 * n - 2) * σh ^ (2 * n - 2) * (Real.pi * fs.st.S.D ^ 2))
        ≤ ((c3 * δ)⁻¹) ^ 2 *
            (unitBallVolRd (2 * n - 2) * σh ^ 2 * (Real.pi * fs.st.S.D ^ 2)) := by
          gcongr
          exact (unitBallVolRd_pos (2 * n - 2)).le
      _ = (σh / (c3 * δ)) ^ 2 * (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ = (1 / 3 : ℝ) ^ 2 * (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) := by
          rw [hratio]
  refine ⟨hmem, ?_⟩
  unfold Setting.scalarEuclidL2Norm
  calc Real.sqrt (fs.st.S.scalarEuclidL2NormSq G)
      ≤ Real.sqrt ((1 / 3 : ℝ) ^ 2 * (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2)) :=
        Real.sqrt_le_sqrt hsq2
    _ = (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private theorem holoH_l2_sub_le {n : ℕ} (S : Setting n) {u v : Cn n → ℂ}
    (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict S.Ω))
    (hv : MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict S.Ω)) :
    S.scalarEuclidL2Norm (u - v) ≤ S.scalarEuclidL2Norm u + S.scalarEuclidL2Norm v := by
  let μ := MeasureTheory.volume.restrict S.Ω
  have hnu : MeasureTheory.MemLp (fun z => ‖u z‖) 2 μ := hu.norm
  have hnv : MeasureTheory.MemLp (fun z => ‖v z‖) 2 μ := hv.norm
  have hiu : MeasureTheory.Integrable (fun z => ‖u z‖ ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hiv : MeasureTheory.Integrable (fun z => ‖v z‖ ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hiuv : MeasureTheory.Integrable (fun z => ‖u z‖ * ‖v z‖) μ := hnu.integrable_mul hnv
  have hcs : ∫ z in S.Ω, ‖u z‖ * ‖v z‖ ≤ S.scalarEuclidL2Norm u * S.scalarEuclidL2Norm v := by
    let A := S.scalarEuclidL2Norm u
    let B := S.scalarEuclidL2Norm v
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hA_sq : A ^ 2 = ∫ z in S.Ω, ‖u z‖ ^ 2 :=
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    have hB_sq : B ^ 2 = ∫ z in S.Ω, ‖v z‖ ^ 2 :=
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    by_cases hA0 : A = 0
    · have hiu0 : ∫ z in S.Ω, ‖u z‖ ^ 2 = 0 := by rw [← hA_sq, hA0]; ring
      have hae0 : ∀ᵐ z ∂μ, ‖u z‖ ^ 2 = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) hiu).mp hiu0
      have hae_prod : ∀ᵐ z ∂μ, ‖u z‖ * ‖v z‖ = 0 := by
        filter_upwards [hae0] with z hz
        simp [sq_eq_zero_iff.mp hz]
      rw [MeasureTheory.integral_eq_zero_of_ae hae_prod]
      change 0 ≤ A * B
      rw [hA0, zero_mul]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let t : ℝ := B / A
      have hquad_nn : 0 ≤ ∫ z in S.Ω, (t * ‖u z‖ - ‖v z‖) ^ 2 :=
        MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have hquad_eq : ∫ z in S.Ω, (t * ‖u z‖ - ‖v z‖) ^ 2 =
          t ^ 2 * A ^ 2 - 2 * t * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) + B ^ 2 := by
        have hpt : (fun z => (t * ‖u z‖ - ‖v z‖) ^ 2) =
            fun z => (t ^ 2 * ‖u z‖ ^ 2 - 2 * t * (‖u z‖ * ‖v z‖)) + ‖v z‖ ^ 2 := by
          ext z; ring
        rw [hpt,
          MeasureTheory.integral_add (f := fun z => t ^ 2 * ‖u z‖ ^ 2 - 2 * t * (‖u z‖ * ‖v z‖))
            (g := fun z => ‖v z‖ ^ 2) ((hiu.const_mul _).sub (hiuv.const_mul _)) hiv,
          MeasureTheory.integral_sub (f := fun z => t ^ 2 * ‖u z‖ ^ 2)
            (g := fun z => 2 * t * (‖u z‖ * ‖v z‖)) (hiu.const_mul _) (hiuv.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hA_sq, ← hB_sq]
      have hle : 2 * t * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) ≤ t ^ 2 * A ^ 2 + B ^ 2 := by linarith
      by_cases hB0 : B = 0
      · have hiv0 : ∫ z in S.Ω, ‖v z‖ ^ 2 = 0 := by rw [← hB_sq, hB0]; ring
        have hae0 : ∀ᵐ z ∂μ, ‖v z‖ ^ 2 = 0 :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) hiv).mp hiv0
        have hae_prod : ∀ᵐ z ∂μ, ‖u z‖ * ‖v z‖ = 0 := by
          filter_upwards [hae0] with z hz
          simp [sq_eq_zero_iff.mp hz]
        rw [MeasureTheory.integral_eq_zero_of_ae hae_prod]
        change 0 ≤ A * B
        rw [hB0, mul_zero]
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have h1 : t ^ 2 * A ^ 2 + B ^ 2 = 2 * B ^ 2 := by
          dsimp [t]; field_simp [hA_pos.ne']; ring
        have h2 : 2 * t * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) =
            2 * (B / A) * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) := rfl
        rw [h1, h2] at hle
        have h3 : (B / A) * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) ≤ B ^ 2 := by linarith
        calc ∫ z in S.Ω, ‖u z‖ * ‖v z‖
            = (A / B) * ((B / A) * (∫ z in S.Ω, ‖u z‖ * ‖v z‖)) := by
              field_simp [hA_pos.ne', hB_pos.ne']
          _ ≤ (A / B) * B ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = A * B := by field_simp [hB_pos.ne']
  have hsub_int : MeasureTheory.Integrable (fun z => (‖u z‖ + ‖v z‖) ^ 2) μ := by
    have hpt : (fun z => (‖u z‖ + ‖v z‖) ^ 2) =
        fun z => (‖u z‖ ^ 2 + 2 * (‖u z‖ * ‖v z‖)) + ‖v z‖ ^ 2 := by
      ext z; ring
    rw [hpt]
    exact (hiu.add (hiuv.const_mul 2)).add hiv
  have hdiff_int : MeasureTheory.Integrable (fun z => ‖(u - v) z‖ ^ 2) μ := by
    have hsub := hu.sub hv
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hsq_le : S.scalarEuclidL2NormSq (u - v) ≤
      (S.scalarEuclidL2Norm u + S.scalarEuclidL2Norm v) ^ 2 := by
    unfold Setting.scalarEuclidL2NormSq
    calc ∫ z in S.Ω, ‖(u - v) z‖ ^ 2
        ≤ ∫ z in S.Ω, (‖u z‖ + ‖v z‖) ^ 2 := by
          refine MeasureTheory.integral_mono hdiff_int hsub_int fun z => ?_
          change ‖u z - v z‖ ^ 2 ≤ (‖u z‖ + ‖v z‖) ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ = (∫ z in S.Ω, ‖u z‖ ^ 2) + 2 * (∫ z in S.Ω, ‖u z‖ * ‖v z‖) + (∫ z in S.Ω, ‖v z‖ ^ 2) := by
          have hpt : (fun z => (‖u z‖ + ‖v z‖) ^ 2) =
              fun z => (‖u z‖ ^ 2 + 2 * (‖u z‖ * ‖v z‖)) + ‖v z‖ ^ 2 := by
            ext z; ring
          rw [hpt,
            MeasureTheory.integral_add (f := fun z => ‖u z‖ ^ 2 + 2 * (‖u z‖ * ‖v z‖))
              (g := fun z => ‖v z‖ ^ 2) (hiu.add (hiuv.const_mul 2)) hiv,
            MeasureTheory.integral_add (f := fun z => ‖u z‖ ^ 2)
              (g := fun z => 2 * (‖u z‖ * ‖v z‖)) hiu (hiuv.const_mul 2),
            MeasureTheory.integral_const_mul]
      _ ≤ S.scalarEuclidL2Norm u ^ 2 + 2 * (S.scalarEuclidL2Norm u * S.scalarEuclidL2Norm v) +
            S.scalarEuclidL2Norm v ^ 2 := by
          have hA_sq : S.scalarEuclidL2Norm u ^ 2 = ∫ z in S.Ω, ‖u z‖ ^ 2 :=
            Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
          have hB_sq : S.scalarEuclidL2Norm v ^ 2 = ∫ z in S.Ω, ‖v z‖ ^ 2 :=
            Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
          linarith [hcs]
      _ = (S.scalarEuclidL2Norm u + S.scalarEuclidL2Norm v) ^ 2 := by ring
  unfold Setting.scalarEuclidL2Norm
  calc Real.sqrt (S.scalarEuclidL2NormSq (u - v))
      ≤ Real.sqrt ((S.scalarEuclidL2Norm u + S.scalarEuclidL2Norm v) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = S.scalarEuclidL2Norm u + S.scalarEuclidL2Norm v :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem holoH_dzbar_sub {n : ℕ} {u v : Cn n → ℂ} {z : Cn n}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (k : Fin n) :
    dzbar k (u - v) z = dzbar k u z - dzbar k v z := by
  unfold dzbar dzbarDir
  rw [fderiv_sub hu hv]
  simp only [sub_apply]
  ring

private theorem holoH_annuli_ball_divergence {k : ℕ} (hk : 1 ≤ k) (p' : Cn k)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ w in Metric.ball p' s,
      EReal.exp (-(((2 * k : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - p'‖))) = ⊤ := by
  let g : Cn k → ℝ≥0∞ := fun w =>
    EReal.exp (-(((2 * k : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - p'‖)))
  have hg_eq : g = fun w =>
      if w = p' then ⊤ else ENNReal.ofReal (‖w - p'‖ ^ (-((2 * k : ℕ) : ℝ))) := by
    ext w
    by_cases hw : w = p'
    · subst hw
      simp only [g, sub_self, norm_zero, ↓reduceIte]
      exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_natMul_log_ofReal_zero
        (Nat.mul_pos two_pos hk)
    · have hpos : 0 < ‖w - p'‖ := norm_sub_pos_iff.mpr hw
      simp only [g, hw, ↓reduceIte]
      exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_mul_log_ofReal hpos
  have hg_meas : Measurable g := by
    rw [hg_eq]
    exact Measurable.ite (measurableSet_singleton p') measurable_const
      (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _))
  let r₁ : ℕ → ℝ := fun m => (2 : ℝ) ^ (-(m : ℤ)) * s
  let r₂ : ℕ → ℝ := fun m => (2 : ℝ) ^ (-((m : ℤ) + 1)) * s
  let A : ℕ → Set (Cn k) := fun m => Metric.ball p' (r₁ m) \ Metric.ball p' (r₂ m)
  have hr₁_pos : ∀ m : ℕ, 0 < r₁ m := fun m => mul_pos (zpow_pos two_pos _) hs
  have hr₂_pos : ∀ m : ℕ, 0 < r₂ m := fun m => mul_pos (zpow_pos two_pos _) hs
  have hr₂_eq : ∀ m : ℕ, r₂ m = r₁ m / 2 := fun m => by
    dsimp [r₁, r₂]
    rw [neg_add, zpow_add₀ two_pos.ne', zpow_neg_one]
    ring
  have hr₁_le_s : ∀ m : ℕ, r₁ m ≤ s := fun m => by
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    dsimp [r₁]
    nlinarith
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m =>
    measurableSet_ball.diff measurableSet_ball
  have hA_sub : ∀ m : ℕ, A m ⊆ Metric.ball p' s := fun m w hw =>
    Metric.ball_subset_ball (hr₁_le_s m) hw.1
  have hA_disj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    have haux : ∀ i j : ℕ, i < j → Disjoint (A i) (A j) := by
      intro i j hlt
      have hexp : -(j : ℤ) ≤ -((i : ℤ) + 1) := by omega
      have hpow : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
        zpow_le_zpow_right₀ one_le_two hexp
      have hle : r₁ j ≤ r₂ i := mul_le_mul_of_nonneg_right hpow hs.le
      rw [Set.disjoint_left]
      intro w hwi hwj
      exact hwi.2 (Metric.ball_subset_ball hle hwj.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact haux i j hlt
    · exact (haux j i hlt).symm
  let c_real : ℝ := unitBallVolRd (2 * k) * (1 - (1 / 2 : ℝ) ^ (2 * k))
  have hc_pos : 0 < c_real := by
    have hvol := unitBallVolRd_pos (2 * k)
    have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hsub : 0 < 1 - (1 / 2 : ℝ) ^ (2 * k) := by linarith
    exact mul_pos hvol hsub
  have hA_lb : ∀ m : ℕ, ENNReal.ofReal c_real ≤ ∫⁻ w, (A m).indicator g w := by
    intro m
    have hr₂_le_r₁ : r₂ m ≤ r₁ m := by rw [hr₂_eq m]; linarith [hr₁_pos m]
    have hvol : MeasureTheory.volume (A m) =
        ENNReal.ofReal (unitBallVolRd (2 * k) * ((r₁ m) ^ (2 * k) - (r₂ m) ^ (2 * k))) := by
      rw [MeasureTheory.measure_sdiff (Metric.ball_subset_ball hr₂_le_r₁)
        measurableSet_ball.nullMeasurableSet (Catlin.Cited.lebesgueBalls_ball_lt_top p' (r₂ m)).ne]
      have hfin : Module.finrank ℝ (Cn k) = 2 * k := by
        have h1 : Module.finrank ℂ (Cn k) = k := finrank_euclideanSpace_fin
        have h2 := Module.finrank_mul_finrank ℝ ℂ (Cn k)
        rw [Complex.finrank_real_complex, h1] at h2
        omega
      have hv : Catlin.Cited.lebesgueBalls_euclidUnitVol (2 * k) = unitBallVolRd (2 * k) :=
        Catlin.Cited.lebesgueBalls_euclidUnitVol_eq_toReal (2 * k)
      rw [Catlin.Cited.lebesgueBalls_innerProduct_ball p' (hr₁_pos m),
        Catlin.Cited.lebesgueBalls_innerProduct_ball p' (hr₂_pos m), hfin, hv,
        ← ENNReal.ofReal_sub _ (by have := (unitBallVolRd_pos (2 * k)).le; positivity)]
      congr 1; ring
    have hpt : ∀ w : Cn k,
        (A m).indicator (fun _ => ENNReal.ofReal ((r₁ m) ^ (-((2 * k : ℕ) : ℝ)))) w ≤
          (A m).indicator g w := by
      intro w
      by_cases hw : w ∈ A m
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        have hw_lo : r₂ m ≤ ‖w - p'‖ := by
          have := hw.2
          rw [Metric.mem_ball, dist_eq_norm] at this
          linarith
        have hw_hi : ‖w - p'‖ < r₁ m := by
          simpa [Metric.mem_ball, dist_eq_norm] using hw.1
        have hw_pos : 0 < ‖w - p'‖ := lt_of_lt_of_le (hr₂_pos m) hw_lo
        rw [hg_eq]
        simp only [norm_sub_pos_iff.mp hw_pos, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg (hr₁_pos m).le, Real.rpow_neg hw_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hw_pos _)
          (Real.rpow_le_rpow hw_pos.le hw_hi.le (Nat.cast_nonneg _))
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
    have hlint := MeasureTheory.lintegral_mono (μ := MeasureTheory.volume) hpt
    rw [MeasureTheory.lintegral_indicator (hA_meas m), MeasureTheory.setLIntegral_const, hvol,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hr₁_pos m).le _)] at hlint
    refine hlint.trans_eq' (congrArg ENNReal.ofReal ?_)
    have hdiff_eq : (r₁ m) ^ (2 * k) - (r₂ m) ^ (2 * k) =
        (r₁ m) ^ (2 * k) * (1 - (1 / 2 : ℝ) ^ (2 * k)) := by
      rw [hr₂_eq m, div_pow, one_div_pow]
      ring
    have hinv : (r₁ m) ^ (-((2 * k : ℕ) : ℝ)) * (r₁ m) ^ (2 * k) = 1 := by
      rw [Real.rpow_neg (hr₁_pos m).le, Real.rpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero _ (hr₁_pos m).ne')
    rw [hdiff_eq]
    dsimp [c_real]
    linear_combination (unitBallVolRd (2 * k) * (1 - (1 / 2 : ℝ) ^ (2 * k))) * hinv
  have hsum_le : ∀ N : ℕ,
      (N : ℝ≥0∞) * ENNReal.ofReal c_real ≤ ∫⁻ w in Metric.ball p' s, g w := by
    intro N
    have hpt_sum : ∀ w : Cn k,
        (∑ m ∈ Finset.range N, (A m).indicator g w) ≤ (Metric.ball p' s).indicator g w := by
      intro w
      by_cases hmem : ∃ m ∈ Finset.range N, w ∈ A m
      · obtain ⟨m, hmN, hwm⟩ := hmem
        rw [Finset.sum_eq_single m]
        · exact Set.indicator_le_indicator_of_subset (hA_sub m) (fun _ => bot_le) w
        · intro m' _ hne
          have hnot : w ∉ A m' := fun hwm' => Set.disjoint_left.mp (hA_disj hne) hwm' hwm
          exact Set.indicator_of_notMem hnot g
        · intro hnot
          exact False.elim (hnot hmN)
      · simp only [not_exists, not_and] at hmem
        have h0 : ∑ m ∈ Finset.range N, (A m).indicator g w = 0 :=
          Finset.sum_eq_zero fun m hm => Set.indicator_of_notMem (hmem m hm) g
        rw [h0]
        exact bot_le
    calc (N : ℝ≥0∞) * ENNReal.ofReal c_real
        = ∑ _ ∈ Finset.range N, ENNReal.ofReal c_real := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ∫⁻ w, (A m).indicator g w :=
          Finset.sum_le_sum fun m _ => hA_lb m
      _ = ∫⁻ w, ∑ m ∈ Finset.range N, (A m).indicator g w :=
          (MeasureTheory.lintegral_finsetSum (Finset.range N)
            fun m _ => hg_meas.indicator (hA_meas m)).symm
      _ ≤ ∫⁻ w, (Metric.ball p' s).indicator g w :=
          MeasureTheory.lintegral_mono hpt_sum
      _ = ∫⁻ w in Metric.ball p' s, g w :=
          MeasureTheory.lintegral_indicator measurableSet_ball g
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∫⁻ w in Metric.ball p' s, g w).toReal / c_real)
  have hlt : (∫⁻ w in Metric.ball p' s, g w).toReal < (N : ℝ) * c_real :=
    (div_lt_iff₀ hc_pos).mp hN
  have hpos_prod : 0 < (N : ℝ) * c_real := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  have hle' := hsum_le N
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_toReal hne] at hle'
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff hpos_prod).mpr hlt) (not_lt_of_ge hle')

private theorem holoH_step14_vanishing {n : ℕ} (hn : 2 ≤ n) (D : ℝ) (hD_pos : 0 < D)
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ Metric.ball (0 : Cn n) D)
    (p' : Cn (n - 1)) {θ' θ : Cn n → ℂ}
    (hθ'_ae : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω), θ' z = θ z)
    (hθ'_cd : ContDiffOn ℝ ∞ θ' Ω)
    (hθ_wt_lt :
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-(((2 * (n - 1) : ℕ) : EReal) *
          ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)))) < ⊤) :
    ∀ z ∈ Ω, projTan z = p' → θ' z = 0 := by
  intro z₀ hz₀ hproj₀
  by_contra hne
  let φ : Cn n → EReal := fun z =>
    ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)
  have hn1 : 1 ≤ n := by omega
  have hcont_norm : ContinuousAt (fun z => ‖θ' z‖) z₀ :=
    (hθ'_cd.continuousOn.continuousAt (hΩ.mem_nhds hz₀)).norm
  have hc0_pos : 0 < ‖θ' z₀‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  have hmem_nhds₁ : {z : Cn n | ‖θ' z₀‖ / 2 < ‖θ' z‖} ∈ 𝓝 z₀ :=
    hcont_norm.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show ‖θ' z₀‖ / 2 < ‖θ' z₀‖ by linarith [norm_pos_iff.mpr hne]))
  have hmem_nhds₂ : Ω ∈ 𝓝 z₀ := hΩ.mem_nhds hz₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem_nhds₁ hmem_nhds₂)
  let s : ℝ := ρ / 2
  have hs_pos : 0 < s := half_pos hρ_pos
  let ζ₀ : ℂ := z₀ ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩
  let U_set : Set (Cn n) :=
    (splitTanEquiv hn1) ⁻¹' (Metric.ball p' s ×ˢ Metric.ball ζ₀ s)
  have hU_sub_ball : U_set ⊆ Metric.ball z₀ ρ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖projTan (z - z₀)‖ < s := by
      have hz1 : (splitTanEquiv hn1 z).1 ∈ Metric.ball p' s := hz.1
      rw [Metric.mem_ball, dist_eq_norm, splitTanEquiv_fst] at hz1
      rwa [projTan_sub, hproj₀]
    have h2 : ‖(z - z₀) ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩‖ < s := by
      have hz2 : (splitTanEquiv hn1 z).2 ∈ Metric.ball ζ₀ s := hz.2
      rw [Metric.mem_ball, dist_eq_norm, splitTanEquiv_snd] at hz2
      exact hz2
    have hsq : ‖z - z₀‖ ^ 2 < ρ ^ 2 := by
      rw [← norm_sq_splitTanEquiv hn1 (z - z₀), splitTanEquiv_fst, splitTanEquiv_snd]
      have hs1 : ‖projTan (z - z₀)‖ ^ 2 < s ^ 2 :=
        pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
      have hs2 : ‖(z - z₀) ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩‖ ^ 2 < s ^ 2 :=
        pow_lt_pow_left₀ h2 (norm_nonneg _) (by norm_num)
      have hs_sq : 2 * s ^ 2 < ρ ^ 2 := by
        dsimp [s]
        nlinarith [sq_pos_of_pos hρ_pos]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hρ_pos.le hsq
  have hU_sub_Ω : U_set ⊆ Ω := fun z hz => (hρ_sub (hU_sub_ball hz)).2
  let K₀ : ℝ := (‖θ' z₀‖ / 2) ^ 2 * (1 + D ^ 2) ^ (-2 : ℝ)
  have hK₀_pos : 0 < K₀ := by positivity
  have hpt_U : ∀ z ∈ U_set,
      ENNReal.ofReal K₀ * EReal.exp (-φ z) ≤
        ENNReal.ofReal (‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) := by
    intro z hz
    have hθ_lb : ‖θ' z₀‖ / 2 < ‖θ' z‖ := (hρ_sub (hU_sub_ball hz)).1
    have hz_norm : ‖z‖ < D := by
      simpa [Metric.mem_ball, dist_zero_right] using hΩ_sub (hU_sub_Ω hz)
    have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hinv_z : (1 + D ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg h1z_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos h1z_pos _) ?_
      exact Real.rpow_le_rpow h1z_pos.le
        (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg z) hz_norm.le 2)) (by norm_num)
    have hsq_θ : (‖θ' z₀‖ / 2) ^ 2 ≤ ‖θ' z‖ ^ 2 :=
      pow_le_pow_left₀ hc0_pos.le hθ_lb.le 2
    have hle : K₀ ≤ ‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) :=
      mul_le_mul hsq_θ hinv_z (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    gcongr
  let g : Cn (n - 1) → ℝ≥0∞ := fun w =>
    EReal.exp (-(((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - p'‖)))
  have hg_eq : g = fun w =>
      if w = p' then ⊤ else ENNReal.ofReal (‖w - p'‖ ^ (-((2 * (n - 1) : ℕ) : ℝ))) := by
    ext w
    by_cases hw : w = p'
    · subst hw
      simp only [g, sub_self, norm_zero, ↓reduceIte]
      exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_natMul_log_ofReal_zero
        (Nat.mul_pos two_pos (Nat.sub_pos_of_lt hn))
    · have hpos : 0 < ‖w - p'‖ := norm_sub_pos_iff.mpr hw
      simp only [g, hw, ↓reduceIte]
      exact Catlin.Standard.DbarTheory.Hormander.erealExpNeg_mul_log_ofReal hpos
  have hg_meas : Measurable g := by
    rw [hg_eq]
    exact Measurable.ite (measurableSet_singleton p') measurable_const
      (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _))
  have hU_int_top : (∫⁻ z in U_set, EReal.exp (-φ z)) = ⊤ := by
    have heq_pre : (∫⁻ z in U_set, EReal.exp (-φ z)) =
        ∫⁻ z in (splitTanEquiv hn1) ⁻¹' (Metric.ball p' s ×ˢ Metric.ball ζ₀ s),
          g (splitTanEquiv hn1 z).1 := rfl
    rw [heq_pre, (measurePreserving_splitTanEquiv hn1).setLIntegral_comp_preimage_emb
      (splitTanEquiv hn1).toHomeomorph.measurableEmbedding (fun p : Cn (n - 1) × ℂ => g p.1)
      (Metric.ball p' s ×ˢ Metric.ball ζ₀ s)]
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.prod measurableSet_ball measurableSet_ball)]
    have hprod_ind :
        ((Metric.ball p' s ×ˢ Metric.ball ζ₀ s).indicator (fun p : Cn (n - 1) × ℂ => g p.1)) =
          fun p : Cn (n - 1) × ℂ =>
            (Metric.ball p' s).indicator g p.1 *
              (Metric.ball ζ₀ s).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
      ext ⟨w, ζ⟩
      by_cases hw : w ∈ Metric.ball p' s <;> by_cases hζ : ζ ∈ Metric.ball ζ₀ s <;>
        simp [Set.mem_prod, hw, hζ]
    have hprod_meas : Measurable (fun p : Cn (n - 1) × ℂ =>
        (Metric.ball p' s).indicator g p.1 *
          (Metric.ball ζ₀ s).indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
      ((hg_meas.indicator measurableSet_ball).comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_ball).comp measurable_snd)
    have hprod_vol : (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1) × ℂ)) =
        (MeasureTheory.volume : MeasureTheory.Measure (Cn (n - 1))).prod
          (MeasureTheory.volume : MeasureTheory.Measure ℂ) := rfl
    rw [hprod_ind, hprod_vol,
      MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable]
    have hinner : ∀ w : Cn (n - 1),
        (∫⁻ ζ : ℂ, (Metric.ball p' s).indicator g w *
            (Metric.ball ζ₀ s).indicator (fun _ => (1 : ℝ≥0∞)) ζ) =
          (Metric.ball p' s).indicator g w * MeasureTheory.volume (Metric.ball ζ₀ s) := by
      intro w
      rw [MeasureTheory.lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
        MeasureTheory.lintegral_indicator measurableSet_ball, MeasureTheory.setLIntegral_const,
        one_mul]
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_mul_const _ (hg_meas.indicator measurableSet_ball),
      MeasureTheory.lintegral_indicator measurableSet_ball g]
    have hdiv_top : ∫⁻ w in Metric.ball p' s, g w = ⊤ :=
      holoH_annuli_ball_divergence (by omega : 1 ≤ n - 1) p' hs_pos
    have hball_pos : MeasureTheory.volume (Metric.ball ζ₀ s) ≠ 0 := by
      rw [Catlin.Cited.lebesgueBalls_innerProduct_ball ζ₀ hs_pos]
      exact (ENNReal.ofReal_pos.mpr (mul_pos
        (Catlin.Cited.lebesgueBalls_euclidUnitVol_pos _)
        (pow_pos hs_pos _))).ne'
    rw [hdiv_top, ENNReal.top_mul hball_pos]
  have hθ'_eq : (∫⁻ z in Ω, ENNReal.ofReal (‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) =
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hθ'_ae] with z hz
    rw [hz]
  have hU_meas : MeasurableSet U_set :=
    (MeasurableSet.prod measurableSet_ball measurableSet_ball).preimage
      (splitTanEquiv hn1).continuous.measurable
  have htop_le : ⊤ ≤ ∫⁻ z in Ω,
      ENNReal.ofReal (‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) := by
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal K₀ * ⊤ :=
          (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK₀_pos).ne').symm
      _ = ENNReal.ofReal K₀ * ∫⁻ z in U_set, EReal.exp (-φ z) := by rw [hU_int_top]
      _ = ∫⁻ z in U_set, ENNReal.ofReal K₀ * EReal.exp (-φ z) :=
          (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ z in U_set,
            ENNReal.ofReal (‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) :=
          MeasureTheory.setLIntegral_mono' hU_meas hpt_U
      _ ≤ ∫⁻ z in Ω,
            ENNReal.ofReal (‖θ' z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) :=
          MeasureTheory.lintegral_mono_set hU_sub_Ω
  rw [hθ'_eq] at htop_le
  exact absurd (lt_of_le_of_lt htop_le hθ_wt_lt) (lt_irrefl _)

private theorem holoH_iterate_dz_joinTan {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (p' : Cn (n - 1)) {h : Cn n → ℂ} :
    ∀ k : ℕ, DifferentiableOn ℂ h Ω →
      DifferentiableOn ℂ ((dz ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)^[k] h) Ω ∧
        ∀ ζ : ℂ, joinTan p' ζ ∈ Ω →
          ((dz ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)^[k] h) (joinTan p' ζ) =
            deriv^[k] (fun w : ℂ => h (joinTan p' w)) ζ
  | 0, hh => ⟨hh, fun _ _ => rfl⟩
  | k + 1, hh => by
    let j : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    obtain ⟨hg_holo, hg_eq⟩ := holoH_iterate_dz_joinTan hn hΩ p' k hh
    let g := (dz j)^[k] h
    have hsucc : (dz j)^[k + 1] h = dz j g := Function.iterate_succ_apply' _ k h
    have hdiff_next : DifferentiableOn ℂ ((dz j)^[k + 1] h) Ω := by
      rw [hsucc]
      exact hg_holo.dz_holomorphic hΩ j
    refine ⟨hdiff_next, fun ζ hζ => ?_⟩
    rw [hsucc]
    have hg_at : DifferentiableAt ℂ g (joinTan p' ζ) := hg_holo.differentiableAt (hΩ.mem_nhds hζ)
    have hdz_eq : dz j g (joinTan p' ζ) = fderiv ℂ g (joinTan p' ζ) (Cn.e j) :=
      Catlin.dz_of_differentiableAt_complex hg_at j
    have hjoin_line : (fun w : ℂ => joinTan p' w) = fun w => joinTan p' 0 + w • Cn.e j := by
      ext w i
      change joinTan p' w i = joinTan p' 0 i + (w • (Cn.e j : Cn n)) i
      unfold joinTan
      by_cases hi : i.val < n - 1
      · have hne : i ≠ j := by
          intro h_eq; have := congrArg Fin.val h_eq; dsimp [j] at this; omega
        simp [hi, Cn.e, hne]
      · have heq : i = j := by have := hn; have := i.isLt; exact Fin.ext (by dsimp [j]; omega)
        subst heq
        simp [hi, Cn.e]
    have hline : HasDerivAt (fun w : ℂ => joinTan p' w) (Cn.e j) ζ := by
      rw [hjoin_line]
      simpa [one_smul] using ((hasDerivAt_id ζ).smul_const (Cn.e j)).const_add (joinTan p' 0)
    have hcomp := hg_at.hasFDerivAt.comp_hasDerivAt ζ hline
    have hcont_join : Continuous (fun w : ℂ => joinTan p' w) := by
      rw [hjoin_line]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hU_open : IsOpen {w : ℂ | joinTan p' w ∈ Ω} := hΩ.preimage hcont_join
    have hev : (g ∘ joinTan p') =ᶠ[𝓝 ζ]
        deriv^[k] (fun t : ℂ => h (joinTan p' t)) := by
      filter_upwards [hU_open.mem_nhds hζ] with w hw
      exact hg_eq w hw
    rw [hdz_eq, hcomp.deriv.symm, hev.deriv_eq, Function.iterate_succ_apply']

private theorem holoH_hasDerivAt_sub_pow (ζStar ζ : ℂ) : ∀ m : ℕ,
    HasDerivAt (fun w : ℂ => (w - ζStar) ^ m) ((m : ℂ) * (ζ - ζStar) ^ (m - 1)) ζ
  | 0 => by simpa using hasDerivAt_const ζ (1 : ℂ)
  | m + 1 => by
    have h1 : HasDerivAt (fun w : ℂ => w - ζStar) 1 ζ := (hasDerivAt_id ζ).sub_const ζStar
    have hm := holoH_hasDerivAt_sub_pow ζStar ζ m
    have hmul := hm.mul h1
    rcases m with _ | m
    · convert hmul using 1
      · ext w; simp
      · simp
    · convert hmul using 1
      · ext w; simp [pow_succ]
      · simp [pow_succ]; ring

private theorem holoH_iterate_deriv_sub_inv (ζStar : ℂ) :
    ∀ (k : ℕ) (ζ : ℂ), ζ - ζStar ≠ 0 →
      deriv^[k] (fun w : ℂ => (w - ζStar)⁻¹) ζ =
        (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((ζ - ζStar) ^ (k + 1))⁻¹
  | 0, ζ, _ => by simp
  | k + 1, ζ, hζ => by
    have hopen : IsOpen {w : ℂ | w - ζStar ≠ 0} :=
      isOpen_ne.preimage (continuous_id.sub continuous_const)
    have hev : deriv^[k] (fun w : ℂ => (w - ζStar)⁻¹) =ᶠ[𝓝 ζ]
        fun w : ℂ => (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((w - ζStar) ^ (k + 1))⁻¹ := by
      filter_upwards [hopen.mem_nhds hζ] with w hw
      exact holoH_iterate_deriv_sub_inv ζStar k w hw
    rw [Function.iterate_succ_apply', hev.deriv_eq]
    have hpow := holoH_hasDerivAt_sub_pow ζStar ζ (k + 1)
    have hinv := hpow.inv (pow_ne_zero _ hζ)
    have hmul := hinv.const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
    have hderiv : deriv (fun w : ℂ => (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        ((w - ζStar) ^ (k + 1))⁻¹) ζ = _ := hmul.deriv
    rw [hderiv, Nat.factorial_succ, pow_succ (-1 : ℂ) k]
    simp
    field_simp [hζ]
    ring

end HoloHHelpers

/-- [c83:aux:W9-holo-h] Existence of a holomorphic function `h ∈ 𝒪(Ω)` with `‖h‖_{L²(Ω, dλ)} ≤ C_h δ^{-2}`, `h(p'_σ, ζ) = (ζ - p_{σ,n} - δ)⁻¹` on `Ω`, and `|∂_{z_n}^k h(z_σ)| = k! ((A + 1) δ)^{-(k + 1)}`. -/
theorem holoH {n p q : ℕ} (fs : familyStanding n p q) {σ tSigma : ℝ}
    (hσ : small fs σ)
    (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar)
    (hpSigma : fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx ∈ frontier fs.st.S.Ω) :
    let pSigma : Cn n := fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx
    let zSigma : Cn n :=
      joinTan (projTan pSigma) (pSigma fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ))
    let CBeta : ℝ :=
      constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar))
    let Ch : ℝ :=
      (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
        (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
          Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
          CBeta
    ∃ h : Cn n → ℂ,
      DifferentiableOn ℂ h fs.st.S.Ω ∧
      MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
      fs.st.S.scalarEuclidL2Norm h ≤ Ch * (fs.delta σ) ^ (-2 : ℝ) ∧
      (∀ ζ : ℂ, joinTan (projTan pSigma) ζ ∈ fs.st.S.Ω →
        ζ - pSigma fs.st.S.normalIdx - ((fs.delta σ : ℝ) : ℂ) ≠ 0 ∧
          h (joinTan (projTan pSigma) ζ) =
            (ζ - pSigma fs.st.S.normalIdx - ((fs.delta σ : ℝ) : ℂ))⁻¹) ∧
      ∀ k : ℕ,
        ‖((dz fs.st.S.normalIdx)^[k] h) zSigma‖ =
          (k.factorial : ℝ) * ((fs.A + 1) * fs.delta σ) ^ (-((k : ℝ) + 1)) := by
  intro pSigma zSigma CBeta Ch
  let δ : ℝ := fs.delta σ
  let p' : Cn (n - 1) := projTan pSigma
  let σh : ℝ := fs.st.cStar * δ / (8 * fs.st.Cr)
  let c3 : ℝ := 3 * fs.st.cStar / (8 * fs.st.Cr)
  let ζStar : ℂ := pSigma fs.st.S.normalIdx + (δ : ℂ)
  let fCut : Cn n → ℝ := fun z => chi0 (2 * ‖projTan z - p'‖ / σh - 1)
  let G : Cn n → ℂ := fun z => ((fCut z : ℝ) : ℂ) * (z fs.st.S.normalIdx - ζStar)⁻¹
  let dbarCut : PQForm n 0 1 :=
    C87.dbarCoord (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => cplx fCut)
  let β : PQForm n 0 1 := fun z => (z fs.st.S.normalIdx - ζStar)⁻¹ • dbarCut z
  let φ : Cn n → EReal := fun z =>
    ((2 * (n - 1) : ℕ) : EReal) * ENNReal.log (ENNReal.ofReal ‖projTan z - p'‖)
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_pos : 0 < δ := hσ.delta_pos
  have hδ_le_σ : δ ≤ σ := hσ.delta_le_σ
  have hδ_le_one : δ ≤ 1 := hσ.delta_le_one
  have hcStar_pos : 0 < fs.st.cStar := fs.st.cStar_pos
  have hCr_pos : 0 < fs.st.Cr := fs.st.Cr_pos
  have hcStar_lt_Cr : fs.st.cStar < fs.st.Cr := cStar_lt_Cr fs.st
  have hσh_pos : 0 < σh := by dsimp [σh]; positivity
  have hσh_lt_δ : σh < δ / 8 := by
    dsimp [σh]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hδ_pos, hcStar_lt_Cr]
  have hσh_le_one : σh ≤ 1 := by linarith
  have hc3_pos : 0 < c3 := by dsimp [c3]; positivity
  have hc3_lt_one : c3 < 1 := by
    dsimp [c3]
    rw [div_lt_one (by positivity)]
    linarith [hcStar_lt_Cr, hcStar_pos]
  have h14 := holoH_step1_4 fs hσ htSigma hpSigma
  have step1 :
      joinTan p' ζStar ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
        fs.st.cStar * δ / 2 ≤ fs.st.S.r (joinTan p' ζStar) := h14.1
  have step2 :
      ∀ w' : Cn (n - 1), ‖w' - p'‖ ≤ σh →
        joinTan w' ζStar ∈ Metric.closedBall (0 : Cn n) fs.st.R0 ∧
          3 * fs.st.cStar * δ / 8 ≤ fs.st.S.r (joinTan w' ζStar) := h14.2.1
  have step3 :
      ∀ z ∈ fs.st.S.Ω ∩ Metric.closedBall (0 : Cn n) fs.st.R0,
        ‖projTan z - p'‖ ≤ σh → c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ := h14.2.2.1
  have step4 :
      ∀ z ∈ fs.st.S.Ω \ Metric.closedBall (0 : Cn n) fs.st.R0,
        ‖projTan z - p'‖ ≤ σh →
          fs.st.R0 / 4 ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ c3 * δ ≤ fs.st.R0 / 4 := h14.2.2.2.1
  have h_denom :
      ∀ z ∈ fs.st.S.Ω, ‖projTan z - p'‖ ≤ σh →
        c3 * δ ≤ ‖z fs.st.S.normalIdx - ζStar‖ ∧ z fs.st.S.normalIdx - ζStar ≠ 0 := h14.2.2.2.2
  have hfCut_cd : ContDiff ℝ ∞ fCut := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_or_ge ‖projTan z - p'‖ (σh / 2) with hlt | hge
    · have hopen : IsOpen {x : Cn n | ‖projTan x - p'‖ < σh / 2} :=
        isOpen_lt ((contDiff_projTan n).continuous.sub continuous_const).norm continuous_const
      have hev : fCut =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hlt] with x hx
        dsimp only [fCut]
        exact chi0_eq_one_of_nonpos (by
          have : 2 * ‖projTan x - p'‖ / σh ≤ 1 := (div_le_one hσh_pos).mpr (by linarith)
          linarith)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : projTan z - p' ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (half_pos hσh_pos) hge)
      have hnorm_cd : ContDiffAt ℝ ∞ (fun x : Cn n => ‖projTan x - p'‖) z :=
        (contDiffAt_norm_cn hne).comp z
          ((contDiff_projTan n).contDiffAt.sub contDiffAt_const)
      have harg_cd : ContDiffAt ℝ ∞ (fun x : Cn n => 2 * ‖projTan x - p'‖ / σh - 1) z :=
        ((contDiffAt_const.mul hnorm_cd).div_const σh).sub contDiffAt_const
      exact contDiff_chi0.contDiffAt.comp z harg_cd
  have hfCut_cplx_cd : ContDiff ℝ ∞ (cplx fCut) :=
    Complex.ofRealCLM.contDiff.comp hfCut_cd
  have hdbarCut_formula : ∀ z : Cn n, ∀ k : Fin n,
      dzbar k (cplx fCut) z =
        if hk : k.val < n - 1 then
          if hw : projTan z - p' = 0 then 0
          else
            ((deriv chi0 (2 * ‖projTan z - p'‖ / σh - 1) /
              (σh * ‖projTan z - p'‖) : ℝ) : ℂ) *
              (projTan z - p') ⟨k.val, hk⟩
        else 0 := by
    intro z k
    by_cases hk : k.val < n - 1
    · simp only [hk, ↓reduceDIte]
      split_ifs with h1
      · have hw : projTan z - p' = 0 := h1
        have hopen : IsOpen {x : Cn n | ‖projTan x - p'‖ < σh / 2} :=
          isOpen_lt ((contDiff_projTan n).continuous.sub continuous_const).norm continuous_const
        have hz_mem : z ∈ {x : Cn n | ‖projTan x - p'‖ < σh / 2} := by
          change ‖projTan z - p'‖ < σh / 2
          rw [hw, norm_zero]
          exact half_pos hσh_pos
        have hev : cplx fCut =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
          filter_upwards [hopen.mem_nhds hz_mem] with x hx
          have hx1 : fCut x = 1 := chi0_eq_one_of_nonpos (by
            have : 2 * ‖projTan x - p'‖ / σh ≤ 1 := (div_le_one hσh_pos).mpr (by linarith)
            linarith)
          simp [cplx, hx1]
        rw [dzbar_congr_of_eventuallyEq hev k]
        simp [dzbar, dzbarDir]
      · have hw : projTan z - p' ≠ 0 := h1
        set w : Cn (n - 1) := projTan z - p'
        let jk : Fin (n - 1) := ⟨k.val, hk⟩
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hdiff_f : DifferentiableAt ℝ (cplx fCut) z :=
          hfCut_cplx_cd.differentiable (by simp) z
        let g : ℝ → ℝ := fun u => chi0 (2 * Real.sqrt u / σh - 1)
        have hg_deriv : HasDerivAt g
            (deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖))) (‖w‖ ^ 2) := by
          have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖w‖)) (‖w‖ ^ 2) := by
            have := Real.hasDerivAt_sqrt (pow_pos hw_pos 2).ne'
            rwa [Real.sqrt_sq hw_pos.le] at this
          have hlin : HasDerivAt (fun u : ℝ => 2 * Real.sqrt u / σh - 1)
              (2 * (1 / (2 * ‖w‖)) / σh) (‖w‖ ^ 2) :=
            ((hsqrt.const_mul 2).div_const σh).sub_const 1
          have hchi : HasDerivAt chi0 (deriv chi0 (2 * ‖w‖ / σh - 1))
              (2 * Real.sqrt (‖w‖ ^ 2) / σh - 1) := by
            rw [Real.sqrt_sq hw_pos.le]
            exact (contDiff_chi0.differentiable (by simp) _).hasDerivAt
          have hcomp := hchi.comp (‖w‖ ^ 2) hlin
          have hsimp : deriv chi0 (2 * ‖w‖ / σh - 1) * (2 * (1 / (2 * ‖w‖)) / σh) =
              deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)) := by
            field_simp [hw_pos.ne', hσh_pos.ne']
          rwa [hsimp] at hcomp
        have hdf_re : fderiv ℝ (cplx fCut) z (Cn.e k) =
            ((2 * deriv chi0 (2 * ‖w‖ / σh - 1) / (σh * ‖w‖) * (w jk).re : ℝ) : ℂ) := by
          have hcomp1 : HasDerivAt (fun t : ℝ => cplx fCut (z + t • Cn.e k))
              (fderiv ℝ (cplx fCut) z (Cn.e k)) 0 := by
            have hl : HasDerivAt (fun t : ℝ => z + t • Cn.e k) (Cn.e k) 0 := by
              simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (Cn.e k)).const_add z
            have hf0 : HasFDerivAt (cplx fCut) (fderiv ℝ (cplx fCut) z) (z + (0 : ℝ) • Cn.e k) := by
              simpa using hdiff_f.hasFDerivAt
            exact hf0.comp_hasDerivAt 0 hl
          have hq : HasDerivAt (fun t : ℝ => ‖projTan (z + t • Cn.e k) - p'‖ ^ 2)
              (2 * (w jk).re) 0 := by
            have hfun : (fun t : ℝ => ‖projTan (z + t • Cn.e k) - p'‖ ^ 2) =
                fun t : ℝ => ‖w‖ ^ 2 + 2 * (w jk).re * t + t ^ 2 :=
              funext fun t => norm_sq_projTan_add_e p' hk t
            rw [hfun]
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (w jk).re)).const_add (‖w‖ ^ 2)
            have h2 := (hasDerivAt_id (0 : ℝ)).pow 2
            convert h1.add h2 using 1
            · ext t; simp [Pi.add_apply]
            · simp
          have hq0 : ‖projTan (z + (0 : ℝ) • Cn.e k) - p'‖ ^ 2 = ‖w‖ ^ 2 := by simp [w]
          have hg_at : HasDerivAt g
              (deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)))
              (‖projTan (z + (0 : ℝ) • Cn.e k) - p'‖ ^ 2) := by
            rw [hq0]
            exact hg_deriv
          have hg_comp : HasDerivAt (fun t : ℝ => g (‖projTan (z + t • Cn.e k) - p'‖ ^ 2))
              (deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)) * (2 * (w jk).re)) 0 :=
            HasDerivAt.comp (h₂ := g) 0 hg_at hq
          have hfn_eq : (fun t : ℝ => cplx fCut (z + t • Cn.e k)) =
              fun t : ℝ => ((g (‖projTan (z + t • Cn.e k) - p'‖ ^ 2) : ℝ) : ℂ) := by
            funext t
            simp only [cplx, fCut, g, Real.sqrt_sq (norm_nonneg _)]
          have hcomp2 : HasDerivAt
              (fun t : ℝ => ((g (‖projTan (z + t • Cn.e k) - p'‖ ^ 2) : ℝ) : ℂ))
              ((deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)) * (2 * (w jk).re) : ℝ) : ℂ) 0 :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg_comp
          rw [hfn_eq] at hcomp1
          have heq := hcomp1.unique hcomp2
          rw [heq]
          congr 1
          ring
        have hdf_im : fderiv ℝ (cplx fCut) z (Complex.I • Cn.e k) =
            ((2 * deriv chi0 (2 * ‖w‖ / σh - 1) / (σh * ‖w‖) * (w jk).im : ℝ) : ℂ) := by
          have hcomp1 : HasDerivAt (fun t : ℝ => cplx fCut (z + t • (Complex.I • Cn.e k)))
              (fderiv ℝ (cplx fCut) z (Complex.I • Cn.e k)) 0 := by
            have hl : HasDerivAt (fun t : ℝ => z + t • (Complex.I • Cn.e k))
                (Complex.I • Cn.e k) 0 := by
              simpa [one_smul] using
                ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • Cn.e k)).const_add z
            have hf0 : HasFDerivAt (cplx fCut) (fderiv ℝ (cplx fCut) z)
                (z + (0 : ℝ) • (Complex.I • Cn.e k)) := by
              simpa using hdiff_f.hasFDerivAt
            exact hf0.comp_hasDerivAt 0 hl
          have hq : HasDerivAt
              (fun t : ℝ => ‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2)
              (2 * (w jk).im) 0 := by
            have hfun : (fun t : ℝ => ‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2) =
                fun t : ℝ => ‖w‖ ^ 2 + 2 * (w jk).im * t + t ^ 2 :=
              funext fun t => norm_sq_projTan_add_Ie p' hk t
            rw [hfun]
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (w jk).im)).const_add (‖w‖ ^ 2)
            have h2 := (hasDerivAt_id (0 : ℝ)).pow 2
            convert h1.add h2 using 1
            · ext t; simp [Pi.add_apply]
            · simp
          have hq0 : ‖projTan (z + (0 : ℝ) • (Complex.I • Cn.e k)) - p'‖ ^ 2 = ‖w‖ ^ 2 := by
            simp [w]
          have hg_at : HasDerivAt g
              (deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)))
              (‖projTan (z + (0 : ℝ) • (Complex.I • Cn.e k)) - p'‖ ^ 2) := by
            rw [hq0]
            exact hg_deriv
          have hg_comp :
              HasDerivAt (fun t : ℝ => g (‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2))
                (deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)) * (2 * (w jk).im)) 0 :=
            HasDerivAt.comp (h₂ := g) 0 hg_at hq
          have hfn_eq : (fun t : ℝ => cplx fCut (z + t • (Complex.I • Cn.e k))) =
              fun t : ℝ => ((g (‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2) : ℝ) : ℂ) := by
            funext t
            simp only [cplx, fCut, g, Real.sqrt_sq (norm_nonneg _)]
          have hcomp2 : HasDerivAt
              (fun t : ℝ => ((g (‖projTan (z + t • (Complex.I • Cn.e k)) - p'‖ ^ 2) : ℝ) : ℂ))
              ((deriv chi0 (2 * ‖w‖ / σh - 1) * (1 / (σh * ‖w‖)) * (2 * (w jk).im) : ℝ) : ℂ) 0 :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg_comp
          rw [hfn_eq] at hcomp1
          have heq := hcomp1.unique hcomp2
          rw [heq]
          congr 1
          ring
        have hsimp : fderiv ℝ (cplx fCut) z (Cn.e k) +
            Complex.I * fderiv ℝ (cplx fCut) z (Complex.I • Cn.e k) =
            2 * ((deriv chi0 (2 * ‖w‖ / σh - 1) / (σh * ‖w‖) : ℝ) : ℂ) * w jk := by
          rw [hdf_re, hdf_im]
          let c : ℝ := deriv chi0 (2 * ‖w‖ / σh - 1) / (σh * ‖w‖)
          have h2c : 2 * deriv chi0 (2 * ‖w‖ / σh - 1) / (σh * ‖w‖) = 2 * c := by
            dsimp [c]; ring
          rw [h2c]
          calc ((2 * c * (w jk).re : ℝ) : ℂ) + Complex.I * ((2 * c * (w jk).im : ℝ) : ℂ)
              = 2 * (c : ℂ) * (((w jk).re : ℂ) + ((w jk).im : ℂ) * Complex.I) := by
                push_cast; ring
            _ = 2 * (c : ℂ) * w jk := by rw [Complex.re_add_im]
        simp only [dzbar, dzbarDir, hsimp]
        ring
    · simp only [hk, ↓reduceDIte]
      have hnot : k = fs.st.S.normalIdx := by
        have h1 : k.val < n := k.isLt
        exact Fin.ext (by simp [Setting.val_normalIdx]; omega)
      subst hnot
      refine dzbar_eq_zero_of_indep_coord' (fun t => ?_) (fun t => ?_)
      · have hp : projTan (z + t • Cn.e fs.st.S.normalIdx) = projTan z := by
          apply Cn.ext; intro j
          have hne : (⟨j.val, by omega⟩ : Fin n) ≠ fs.st.S.normalIdx := by
            intro h; have := congrArg Fin.val h; simp [Setting.val_normalIdx] at this; omega
          simp [projTan, Cn.e, hne]
        dsimp [cplx, fCut]
        rw [hp]
      · have hp : projTan (z + t • (Complex.I • Cn.e fs.st.S.normalIdx)) = projTan z := by
          apply Cn.ext; intro j
          have hne : (⟨j.val, by omega⟩ : Fin n) ≠ fs.st.S.normalIdx := by
            intro h; have := congrArg Fin.val h; simp [Setting.val_normalIdx] at this; omega
          simp [projTan, Cn.e, hne]
        dsimp [cplx, fCut]
        rw [hp]
  have hdbarCut_zero : ∀ z : Cn n,
      (‖projTan z - p'‖ ≤ σh / 2 ∨ σh ≤ ‖projTan z - p'‖) → dbarCut z = 0 := by
    intro z hz
    refine dbarCoord_zero_zero_eq_zero fun k => ?_
    rw [hdbarCut_formula z k]
    split_ifs with hk hw
    · rfl
    · rcases hz with hle | hge
      · have hs : 2 * ‖projTan z - p'‖ / σh - 1 ≤ 0 := by
          have : 2 * ‖projTan z - p'‖ / σh ≤ 1 := (div_le_one hσh_pos).mpr (by linarith)
          linarith
        rw [deriv_chi0_eq_zero_of_nonpos hs, zero_div, Complex.ofReal_zero, zero_mul]
      · have hs : 1 ≤ 2 * ‖projTan z - p'‖ / σh - 1 := by
          have : 2 ≤ 2 * ‖projTan z - p'‖ / σh := (le_div_iff₀ hσh_pos).mpr (by linarith)
          linarith
        rw [deriv_chi0_eq_zero_of_one_le hs, zero_div, Complex.ofReal_zero, zero_mul]
    · rfl
  have step5 :
      ContDiffOn ℝ ∞ G fs.st.S.Ω ∧
        (∀ z ∈ fs.st.S.Ω, ‖projTan z - p'‖ ≤ σh / 2 →
          G z = (z fs.st.S.normalIdx - ζStar)⁻¹) ∧
        (∀ z ∈ fs.st.S.Ω, σh ≤ ‖projTan z - p'‖ → G z = 0) := by
    have hG_cd : ContDiffOn ℝ ∞ G fs.st.S.Ω := by
      intro z hz
      by_cases htan : ‖projTan z - p'‖ ≤ σh
      · have hnz : z fs.st.S.normalIdx - ζStar ≠ 0 := (h_denom z hz htan).2
        have hlin : ContDiff ℝ ∞ (fun x : Cn n => x fs.st.S.normalIdx - ζStar) :=
          ((EuclideanSpace.proj (𝕜 := ℂ) fs.st.S.normalIdx).restrictScalars ℝ).contDiff.sub
            contDiff_const
        have hinv : ContDiffAt ℝ ∞ (fun x : Cn n => (x fs.st.S.normalIdx - ζStar)⁻¹) z :=
          hlin.contDiffAt.inv hnz
        exact (hfCut_cplx_cd.contDiffAt.mul hinv).contDiffWithinAt
      · have hgt : σh < ‖projTan z - p'‖ := lt_of_not_ge htan
        have hopen : IsOpen {x : Cn n | σh < ‖projTan x - p'‖} :=
          isOpen_lt continuous_const ((contDiff_projTan n).continuous.sub continuous_const).norm
        have hev : G =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hgt] with x hx
          have hx0 : fCut x = 0 := chi0_eq_zero_of_one_le (by
            have : 2 ≤ 2 * ‖projTan x - p'‖ / σh := (le_div_iff₀ hσh_pos).mpr (by linarith)
            linarith)
          simp [G, hx0]
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    refine ⟨hG_cd, fun z _ hle => ?_, fun z _ hge => ?_⟩
    · have h1 : fCut z = 1 := chi0_eq_one_of_nonpos (by
        have : 2 * ‖projTan z - p'‖ / σh ≤ 1 := (div_le_one hσh_pos).mpr (by linarith)
        linarith)
      simp [G, h1]
    · have h0 : fCut z = 0 := chi0_eq_zero_of_one_le (by
        have : 2 ≤ 2 * ‖projTan z - p'‖ / σh := (le_div_iff₀ hσh_pos).mpr (by linarith)
        linarith)
      simp [G, h0]
  have step7 :
      ContDiff ℝ ∞ fCut ∧
        ∀ z : Cn n, ‖dbarCut z‖ ≤ constCChi / σh := by
    refine ⟨hfCut_cd, fun z => ?_⟩
    by_cases hw : projTan z - p' = 0
    · have hz0 : dbarCut z = 0 := hdbarCut_zero z (Or.inl (by rw [hw, norm_zero]; positivity))
      rw [hz0, norm_zero]
      exact div_nonneg constCChi_pos.le hσh_pos.le
    · have hw_pos : 0 < ‖projTan z - p'‖ := norm_pos_iff.mpr hw
      have hsq : ‖dbarCut z‖ ^ 2 ≤ (constCChi / σh) ^ 2 := by
        dsimp [dbarCut]
        rw [norm_sq_dbarCoord_zero_zero]
        have hn : 1 ≤ n := fs.st.S.hn
        have hsplit : (∑ k : Fin n, ‖dzbar k (cplx fCut) z‖ ^ 2) =
            ∑ k : Fin ((n - 1) + 1),
              ‖dzbar (Fin.cast (Nat.sub_add_cancel hn) k) (cplx fCut) z‖ ^ 2 :=
          (Equiv.sum_comp (Fin.castOrderIso (Nat.sub_add_cancel hn)).toEquiv _).symm
        rw [hsplit, Fin.sum_univ_castSucc]
        have hlast : ‖dzbar (Fin.cast (Nat.sub_add_cancel hn) (Fin.last (n - 1)))
            (cplx fCut) z‖ ^ 2 = 0 := by
          rw [hdbarCut_formula]
          have hnot : ¬ (Fin.cast (Nat.sub_add_cancel hn) (Fin.last (n - 1))).val < n - 1 := by
            simp
          simp only [hnot, ↓reduceDIte, norm_zero, sq, zero_mul]
        rw [hlast, add_zero]
        let c : ℝ := deriv chi0 (2 * ‖projTan z - p'‖ / σh - 1) / (σh * ‖projTan z - p'‖)
        have hterm : ∀ j : Fin (n - 1),
            ‖dzbar (Fin.cast (Nat.sub_add_cancel hn) j.castSucc) (cplx fCut) z‖ ^ 2 =
              c ^ 2 * ‖(projTan z - p') j‖ ^ 2 := by
          intro j
          rw [hdbarCut_formula z _]
          simp only [Fin.val_cast, Fin.val_castSucc, j.isLt, ↓reduceDIte, hw, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          rfl
        simp_rw [hterm, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
        have hc_eq : c ^ 2 * ‖projTan z - p'‖ ^ 2 =
            (|deriv chi0 (2 * ‖projTan z - p'‖ / σh - 1)| / σh) ^ 2 := by
          dsimp [c]
          field_simp [hw_pos.ne', hσh_pos.ne']
          rw [sq_abs]
        rw [hc_eq]
        have hchi := abs_deriv_chi0_le_constCChi (2 * ‖projTan z - p'‖ / σh - 1)
        have hdiv : |deriv chi0 (2 * ‖projTan z - p'‖ / σh - 1)| / σh ≤ constCChi / σh :=
          div_le_div_of_nonneg_right hchi hσh_pos.le
        exact pow_le_pow_left₀ (by positivity) hdiv 2
      exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg constCChi_pos.le hσh_pos.le)).mp hsq
  have step6 :
      ContDiffOn ℝ ∞ β fs.st.S.Ω ∧
        Catlin.Standard.DbarTheory.Hormander.IsDistributionalDbar fs.st.S.Ω β 0 ∧
        (∀ z ∈ fs.st.S.Ω, ∀ k : Fin n,
          dzbar k G z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z) ∧
        (∀ z, (‖projTan z - p'‖ ≤ σh / 2 ∨ σh ≤ ‖projTan z - p'‖) → β z = 0) := by
    have hfCut_form_cd :
        ContDiff ℝ ∞ (PQForm.ofCoeff (n := n) (p := 0) (q := 0) fun _ _ => cplx fCut) := by
      rw [← contDiffOn_univ, PQForm.contDiffOn_iff_coeff]
      intro _ _
      rw [contDiffOn_univ]
      exact hfCut_cplx_cd
    have hdbarCut_cd : ContDiff ℝ ∞ dbarCut :=
      Catlin.Standard.DbarTheory.W9Elliptic.contDiff_dbarCoord hfCut_form_cd
    have hβ_zero : ∀ z, (‖projTan z - p'‖ ≤ σh / 2 ∨ σh ≤ ‖projTan z - p'‖) → β z = 0 := by
      intro z hz
      dsimp [β]
      rw [hdbarCut_zero z hz, smul_zero]
    have hβ_cd : ContDiffOn ℝ ∞ β fs.st.S.Ω := by
      intro z hz
      by_cases htan : ‖projTan z - p'‖ ≤ σh
      · have hnz : z fs.st.S.normalIdx - ζStar ≠ 0 := (h_denom z hz htan).2
        have hlin : ContDiff ℝ ∞ (fun x : Cn n => x fs.st.S.normalIdx - ζStar) :=
          ((EuclideanSpace.proj (𝕜 := ℂ) fs.st.S.normalIdx).restrictScalars ℝ).contDiff.sub
            contDiff_const
        have hinv : ContDiffAt ℝ ∞ (fun x : Cn n => (x fs.st.S.normalIdx - ζStar)⁻¹) z :=
          hlin.contDiffAt.inv hnz
        exact (hinv.smul hdbarCut_cd.contDiffAt).contDiffWithinAt
      · have hgt : σh < ‖projTan z - p'‖ := lt_of_not_ge htan
        have hopen : IsOpen {x : Cn n | σh < ‖projTan x - p'‖} :=
          isOpen_lt continuous_const ((contDiff_projTan n).continuous.sub continuous_const).norm
        have hev : β =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hgt] with x hx
          exact hβ_zero x (Or.inr hx.le)
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    have hdzbar_G : ∀ z ∈ fs.st.S.Ω, ∀ k : Fin n,
        dzbar k G z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z := by
      intro z hz k
      have hcoeff_β : PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z =
          (z fs.st.S.normalIdx - ζStar)⁻¹ * dzbar k (cplx fCut) z := by
        change (z fs.st.S.normalIdx - ζStar)⁻¹ *
            PQForm.coeff dbarCut default ⟨{k}, Finset.card_singleton k⟩ z = _
        rw [dbarCoord_zero_zero_coeff]
      rw [hcoeff_β]
      by_cases htan : ‖projTan z - p'‖ ≤ σh
      · have hnz : z fs.st.S.normalIdx - ζStar ≠ 0 := (h_denom z hz htan).2
        have hlin_diff : DifferentiableAt ℂ (fun x : Cn n => x fs.st.S.normalIdx - ζStar) z :=
          (EuclideanSpace.proj (𝕜 := ℂ) fs.st.S.normalIdx).differentiableAt.sub_const ζStar
        have hinv_c : DifferentiableAt ℂ (fun x : Cn n => (x fs.st.S.normalIdx - ζStar)⁻¹) z :=
          hlin_diff.inv hnz
        have hinv_r : DifferentiableAt ℝ (fun x : Cn n => (x fs.st.S.normalIdx - ζStar)⁻¹) z :=
          hinv_c.restrictScalars ℝ
        have hinv_bar : dzbar k (fun x : Cn n => (x fs.st.S.normalIdx - ζStar)⁻¹) z = 0 :=
          dzbar_of_differentiableAt_complex hinv_c k
        have hf_r : DifferentiableAt ℝ (cplx fCut) z := hfCut_cplx_cd.differentiable (by simp) z
        change dzbar k (fun x => cplx fCut x * (x fs.st.S.normalIdx - ζStar)⁻¹) z = _
        rw [Catlin.Standard.DbarTheory.W9Elliptic.dzbar_mul hf_r hinv_r k, hinv_bar, mul_zero,
          add_zero, mul_comm]
      · have hgt : σh < ‖projTan z - p'‖ := lt_of_not_ge htan
        have hopen : IsOpen {x : Cn n | σh < ‖projTan x - p'‖} :=
          isOpen_lt continuous_const ((contDiff_projTan n).continuous.sub continuous_const).norm
        have hevG : G =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hgt] with x hx
          have hx0 : fCut x = 0 := chi0_eq_zero_of_one_le (by
            have : 2 ≤ 2 * ‖projTan x - p'‖ / σh := (le_div_iff₀ hσh_pos).mpr (by linarith)
            linarith)
          simp [G, hx0]
        have h0_cut : dbarCut z = 0 := hdbarCut_zero z (Or.inr hgt.le)
        have h0_coeff : dzbar k (cplx fCut) z = 0 := by
          rw [← dbarCoord_zero_zero_coeff (cplx fCut) k z]
          change FormFiber.coeff (dbarCut z) default ⟨{k}, Finset.card_singleton k⟩ = 0
          rw [h0_cut]
          rfl
        have h0_G : dzbar k G z = 0 := by
          rw [dzbar_congr_of_eventuallyEq hevG k]
          simp [dzbar, dzbarDir]
        rw [h0_G, h0_coeff, mul_zero]
    have hdbar_dist : Catlin.Standard.DbarTheory.Hormander.IsDistributionalDbar fs.st.S.Ω β 0 := by
      intro I J ψ hψ
      have hI : I = default := Subsingleton.elim I default
      subst hI
      simp only [PQForm.coeff_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero]
      obtain ⟨a, b, hab, hJ⟩ := Finset.card_eq_two.mp J.2
      have hattach : J.1.attach = {⟨a, hJ ▸ Finset.mem_insert_self a {b}⟩,
          ⟨b, hJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} := by
        ext ⟨x, hx⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        simp only [Subtype.mk.injEq, Finset.mem_attach, true_iff]
        rw [hJ, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx
      have hne_att : (⟨a, hJ ▸ Finset.mem_insert_self a {b}⟩ : {x // x ∈ J.1}) ≠
          ⟨b, hJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
        intro h
        exact hab (congrArg Subtype.val h)
      have ha_erase : MultiIdx.erase J a (hJ ▸ Finset.mem_insert_self a {b}) =
          ⟨{b}, Finset.card_singleton b⟩ := by
        apply Subtype.ext
        change J.1.erase a = {b}
        rw [hJ, Finset.erase_insert (Finset.notMem_singleton.mpr hab)]
      have hb_erase : MultiIdx.erase J b
          (hJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) =
          ⟨{a}, Finset.card_singleton a⟩ := by
        apply Subtype.ext
        change J.1.erase b = {a}
        rw [hJ, Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)]
      have hws_sum : wedgeSign J.1 a + wedgeSign J.1 b = 0 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hf_a : ({x ∈ J.1 | x < a} : Finset (Fin n)) = ∅ := by
            ext x; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hx <;> [exact lt_irrefl _ hx; exact not_lt_of_gt hlt hx]
          have hf_b : ({x ∈ J.1 | x < b} : Finset (Fin n)) = {a} := by
            ext x; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · exact absurd hx (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
          simp [wedgeSign, CConvexGromov.wedgeSign, hf_a, hf_b]
        · have hf_b : ({x ∈ J.1 | x < b} : Finset (Fin n)) = ∅ := by
            ext x; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hx <;> [exact not_lt_of_gt hgt hx; exact lt_irrefl _ hx]
          have hf_a : ({x ∈ J.1 | x < a} : Finset (Fin n)) = {b} := by
            ext x; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · exact absurd hx (lt_irrefl _)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
          simp [wedgeSign, CConvexGromov.wedgeSign, hf_a, hf_b]
      have hibp : ∀ (j k : Fin n),
          (∫ z in fs.st.S.Ω, PQForm.coeff β default ⟨{j}, Finset.card_singleton j⟩ z *
            dzbar k ψ z) =
            -∫ z, G z * CConvexGromov.dbarPartial j (CConvexGromov.dbarPartial k ψ) z := by
        intro j k
        have hdz_eq : ∀ z ∈ fs.st.S.Ω,
            PQForm.coeff β default ⟨{j}, Finset.card_singleton j⟩ z * dzbar k ψ z =
              CConvexGromov.dbarPartial j G z * CConvexGromov.dbarPartial k ψ z := by
          intro z hz
          rw [← hdzbar_G z hz j, dzbar_eq_dbarPartial, dzbar_eq_dbarPartial]
        rw [MeasureTheory.setIntegral_congr_fun fs.st.S.isOpen_Ω.measurableSet hdz_eq]
        have hk_test : CConvexGromov.IsTestFn fs.st.S.Ω (CConvexGromov.dbarPartial k ψ) :=
          hψ.dbarPartial k
        have hcomp : ∀ z ∉ fs.st.S.Ω,
            CConvexGromov.dbarPartial j G z * CConvexGromov.dbarPartial k ψ z = 0 := by
          intro z hz
          have h0 : CConvexGromov.dbarPartial k ψ z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz (hk_test.2.2 hm)
          rw [h0, mul_zero]
        rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
        exact CConvexGromov.integral_dbarPartial_mul_eq_neg fs.st.S.isOpen_Ω
          (step5.1.of_le (by simp)) hk_test j
      rw [hattach, Finset.sum_pair hne_att, ha_erase, hb_erase, hibp b a, hibp a b]
      have hcomm : (∫ z, G z * CConvexGromov.dbarPartial b (CConvexGromov.dbarPartial a ψ) z) =
          ∫ z, G z * CConvexGromov.dbarPartial a (CConvexGromov.dbarPartial b ψ) z := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [CConvexGromov.dbarPartial_comm (hψ.1.of_le (by simp)) b a z]
      rw [hcomm]
      have hws' : wedgeSign J.1 b = -wedgeSign J.1 a := by linear_combination hws_sum
      rw [hws']
      ring
    refine ⟨hβ_cd, hdbar_dist, hdzbar_G, hβ_zero⟩
  have step8 :
      ∀ z ∈ fs.st.S.Ω, ‖β z‖ ≤ CBeta * δ ^ (-2 : ℝ) := by
    intro z hz
    by_cases htan : ‖projTan z - p'‖ ≤ σh
    · have hbd := (h_denom z hz htan).1
      have hc3δ_pos : 0 < c3 * δ := mul_pos hc3_pos hδ_pos
      have hinv : ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖ ≤ (c3 * δ)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hc3δ_pos hbd
      dsimp [β]
      rw [norm_smul]
      calc ‖(z fs.st.S.normalIdx - ζStar)⁻¹‖ * ‖dbarCut z‖
          ≤ (c3 * δ)⁻¹ * (constCChi / σh) :=
            mul_le_mul hinv (step7.2 z) (norm_nonneg _) (inv_nonneg.mpr hc3δ_pos.le)
        _ = CBeta * δ ^ (-2 : ℝ) := by
            have hpow : δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ := by
              rw [Real.rpow_neg hδ_pos.le, Real.rpow_two]
            dsimp [CBeta, c3, σh]
            rw [hpow]
            field_simp [hcStar_pos.ne', hCr_pos.ne', hδ_pos.ne']
    · have hβ0 : β z = 0 := step6.2.2.2 z (Or.inr (lt_of_not_ge htan).le)
      rw [hβ0, norm_zero]
      have : 0 ≤ CBeta := by
        dsimp [CBeta]
        have := constCChi_pos.le
        positivity
      exact mul_nonneg this (Real.rpow_nonneg hδ_pos.le _)
  have step9 :
      (∫⁻ z in fs.st.S.Ω, ENNReal.ofReal (‖β z‖ ^ 2) * EReal.exp (-φ z)) ≤
        ENNReal.ofReal
          ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2 *
            CBeta ^ 2 * δ ^ (-4 : ℝ)) :=
    holoH_step9_bound fs p' hδ_pos β step6.2.2.2 step8
  have step10 :
      ∃ θ : Cn n → ℂ,
        MeasureTheory.AEStronglyMeasurable θ (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
        (∀ K : Set (Cn n), IsCompact K → K ⊆ fs.st.S.Ω →
          MeasureTheory.IntegrableOn (fun z => ‖θ z‖ ^ 2) K MeasureTheory.volume) ∧
        (∀ (k : Fin n) (ψ : Cn n → ℂ),
          Catlin.Standard.DbarTheory.W9Elliptic.IsTestFnOn fs.st.S.Ω ψ →
            (∫ z in fs.st.S.Ω,
              PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z * ψ z) =
              -∫ z in fs.st.S.Ω, θ z * dzbar k ψ z) ∧
        (∫⁻ z in fs.st.S.Ω,
          ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2 *
              CBeta ^ 2 * δ ^ (-4 : ℝ)) := by
    have hΩ_psc : IsPseudoconvex fs.st.S.Ω :=
      Catlin.Standard.Psh.isPseudoconvex_of_isLeviPseudoconvex
        fs.st.S.isOpen_Ω fs.st.S.isBounded_Ω
        (fs.st.S.hasSmoothBoundary_Ω.hasCkBoundary 2) fs.st.S.pseudoconvex_Ω
    have hφ_psh : Catlin.Standard.Psh.IsERealPshOn fs.st.S.Ω φ :=
      ((Catlin.Cited.w9Psh_isProperERealPshOn_univ_iff).mpr
        (logPsh fs.two_le_n p')).isERealPshOn.mono (Set.subset_univ _)
    have hβ_l2 : Catlin.Standard.DbarTheory.Hormander.MemWeightedL2Form fs.st.S.Ω φ β :=
      ⟨step6.1.continuousOn.aestronglyMeasurable fs.st.S.isOpen_Ω.measurableSet,
        lt_of_le_of_lt step9 ENNReal.ofReal_lt_top⟩
    obtain ⟨θ, hθ_m, hθ_l, hθ_d, hθ_w⟩ :=
      Catlin.Cited.w9Hormander_zero_deg fs.st.S.hn hΩ_psc hφ_psh hβ_l2 step6.2.1
    exact ⟨θ, hθ_m, hθ_l, hθ_d, hθ_w.trans step9⟩
  obtain ⟨θ, hθ_meas, hθ_loc, hθ_db, hθ_wt⟩ := step10
  have hCBeta_nn : 0 ≤ CBeta := by dsimp [CBeta]; have := constCChi_pos.le; positivity
  have step11 :
      MeasureTheory.MemLp θ 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
        fs.st.S.scalarEuclidL2Norm θ ≤
          (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
            Real.sqrt
              ((2 : ℝ) ^ (2 * n - 2) * unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
            CBeta * δ ^ (-2 : ℝ) :=
    holoH_step11_bound fs pSigma hpSigma hδ_pos hCBeta_nn θ hθ_meas hθ_wt
  have step12 :
      MeasureTheory.MemLp G 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
        fs.st.S.scalarEuclidL2Norm G ≤
          (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) :=
    holoH_step12_bound fs p' hδ_pos hσh_le_one ζStar step5.1 step5.2.2 h_denom
  have step13 :
      ∃ θ' : Cn n → ℂ,
        (∀ᵐ z ∂(MeasureTheory.volume.restrict fs.st.S.Ω), θ' z = θ z) ∧
        ContDiffOn ℝ ∞ θ' fs.st.S.Ω ∧
        (∀ z ∈ fs.st.S.Ω, ∀ k : Fin n,
          dzbar k θ' z = PQForm.coeff β default ⟨{k}, Finset.card_singleton k⟩ z) ∧
        DifferentiableOn ℂ (G - θ') fs.st.S.Ω ∧
        MeasureTheory.MemLp (G - θ') 2 (MeasureTheory.volume.restrict fs.st.S.Ω) ∧
        fs.st.S.scalarEuclidL2Norm (G - θ') ≤ Ch * δ ^ (-2 : ℝ) := by
    obtain ⟨θ', hθ'_ae, hθ'_cd, hθ'_db⟩ :=
      Catlin.Cited.w9Elliptic_scalar_dir fs.st.S.isOpen_Ω hθ_meas hθ_loc step6.1 hθ_db
    have h_holo : DifferentiableOn ℂ (G - θ') fs.st.S.Ω := by
      intro z hz
      have hG_r : DifferentiableAt ℝ G z :=
        (step5.1.differentiableOn (by simp) z hz).differentiableAt (fs.st.S.isOpen_Ω.mem_nhds hz)
      have hθ'_r : DifferentiableAt ℝ θ' z :=
        (hθ'_cd.differentiableOn (by simp) z hz).differentiableAt (fs.st.S.isOpen_Ω.mem_nhds hz)
      have hdiff_c : DifferentiableAt ℂ (G - θ') z := by
        refine (Catlin.differentiableAt_complex_iff_dzbar_eq_zero).mpr ⟨hG_r.sub hθ'_r, fun k => ?_⟩
        rw [holoH_dzbar_sub hG_r hθ'_r k, step6.2.2.1 z hz k, hθ'_db z hz k, sub_self]
      exact hdiff_c.differentiableWithinAt
    have hθ'_mem : MeasureTheory.MemLp θ' 2 (MeasureTheory.volume.restrict fs.st.S.Ω) :=
      step11.1.ae_eq (Filter.EventuallyEq.symm hθ'_ae)
    have h_mem : MeasureTheory.MemLp (G - θ') 2 (MeasureTheory.volume.restrict fs.st.S.Ω) :=
      step12.1.sub hθ'_mem
    have hθ'_norm_eq : fs.st.S.scalarEuclidL2Norm θ' = fs.st.S.scalarEuclidL2Norm θ := by
      unfold Setting.scalarEuclidL2Norm Setting.scalarEuclidL2NormSq
      congr 1
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hθ'_ae] with z hz
      rw [hz]
    have h_one_le : 1 ≤ δ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hδ_pos.le, Real.rpow_two]
      exact one_le_inv₀ (pow_pos hδ_pos 2) |>.mpr (pow_le_one₀ hδ_pos.le hδ_le_one)
    have hG_scale : fs.st.S.scalarEuclidL2Norm G ≤
        (1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
          δ ^ (-2 : ℝ) := by
      calc fs.st.S.scalarEuclidL2Norm G
          ≤ ((1 / 3 : ℝ) * Real.sqrt (unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2)) * 1 := by
            simpa using step12.2
        _ ≤ _ := mul_le_mul_of_nonneg_left h_one_le (by positivity)
    have h_l2 : fs.st.S.scalarEuclidL2Norm (G - θ') ≤ Ch * δ ^ (-2 : ℝ) := by
      calc fs.st.S.scalarEuclidL2Norm (G - θ')
          ≤ fs.st.S.scalarEuclidL2Norm G + fs.st.S.scalarEuclidL2Norm θ' :=
            holoH_l2_sub_le fs.st.S step12.1 hθ'_mem
        _ = fs.st.S.scalarEuclidL2Norm G + fs.st.S.scalarEuclidL2Norm θ := by rw [hθ'_norm_eq]
        _ ≤ Ch * δ ^ (-2 : ℝ) := by
            dsimp [Ch]
            linarith [step11.2, hG_scale]
    exact ⟨θ', hθ'_ae, hθ'_cd, hθ'_db, h_holo, h_mem, h_l2⟩
  obtain ⟨θ', hθ'_ae, hθ'_cd, hθ'_db, h_holo, h_mem, h_l2⟩ := step13
  have step14 : ∀ z ∈ fs.st.S.Ω, projTan z = p' → θ' z = 0 :=
    holoH_step14_vanishing fs.two_le_n fs.st.S.D fs.st.S.D_pos fs.st.S.isOpen_Ω
      fs.st.S.Ω_sub_ball p' hθ'_ae hθ'_cd (lt_of_le_of_lt hθ_wt ENNReal.ofReal_lt_top)
  have step15 :
      ∀ ζ : ℂ, joinTan p' ζ ∈ fs.st.S.Ω →
        ζ - pSigma fs.st.S.normalIdx - (δ : ℂ) ≠ 0 ∧
          (G - θ') (joinTan p' ζ) = (ζ - pSigma fs.st.S.normalIdx - (δ : ℂ))⁻¹ := by
    intro ζ hζ
    have hpj : projTan (joinTan p' ζ) = p' := projTan_joinTan p' ζ
    have htan : ‖projTan (joinTan p' ζ) - p'‖ ≤ σh / 2 := by
      rw [hpj, sub_self, norm_zero]
      exact (half_pos hσh_pos).le
    have htan2 : ‖projTan (joinTan p' ζ) - p'‖ ≤ σh := htan.trans (half_le_self hσh_pos.le)
    have hj_idx : (joinTan p' ζ) fs.st.S.normalIdx = ζ := by
      simp [joinTan]
    have hne : ζ - pSigma fs.st.S.normalIdx - (δ : ℂ) ≠ 0 := by
      have h0 := (h_denom (joinTan p' ζ) hζ htan2).2
      rw [hj_idx] at h0
      dsimp [ζStar] at h0
      intro h
      apply h0
      linear_combination h
    have hG_eq : G (joinTan p' ζ) = (ζ - pSigma fs.st.S.normalIdx - (δ : ℂ))⁻¹ := by
      rw [step5.2.1 (joinTan p' ζ) hζ htan, hj_idx]
      dsimp [ζStar]
      ring_nf
    have hθ'_eq : θ' (joinTan p' ζ) = 0 := step14 (joinTan p' ζ) hζ hpj
    exact ⟨hne, by change G (joinTan p' ζ) - θ' (joinTan p' ζ) = _; rw [hG_eq, hθ'_eq, sub_zero]⟩
  have step16 :
      ∀ k : ℕ,
        ‖((dz fs.st.S.normalIdx)^[k] (G - θ')) zSigma‖ =
          (k.factorial : ℝ) * ((fs.A + 1) * δ) ^ (-((k : ℝ) + 1)) := by
    have hzSig_mem : zSigma ∈ fs.st.S.Ω := by
      obtain ⟨γ, hγ_holo, ⟨hγ_zero, hγ_lip⟩, hγ_r, _⟩ := straightening fs hσ
      obtain ⟨_, htube, _⟩ := tube fs hσ hγ_holo hγ_zero hγ_lip (fun z' hz' => (hγ_r z' hz').2)
      obtain ⟨_, ⟨hPS_sub, _⟩, ⟨hzSig_eq, hiota⟩, _⟩ := htube tSigma htSigma hpSigma
      have h0_lt : |(0 : ℝ)| < fs.b * fs.delta σ / 2 := by
        simpa using div_pos (mul_pos fs.b_pos hδ_pos) two_pos
      have h0_B : (0 : Cn q) ∈ Metric.ball (0 : Cn q) (3 * fs.c1 * σ) :=
        Metric.mem_ball_self (by have := fs.c1_pos; positivity)
      obtain ⟨_, h_in_PS, h_eq_zSig, _⟩ := hiota 0 h0_lt 0 h0_B
      rw [h_eq_zSig, zero_smul, add_zero, hzSig_eq] at h_in_PS
      exact (hPS_sub h_in_PS).1
    let ζ₀ : ℂ := pSigma fs.st.S.normalIdx - ((fs.A * δ : ℝ) : ℂ)
    have hnorm_eq : fs.st.S.normalIdx = ⟨n - 1, Nat.sub_lt fs.st.S.hn Nat.one_pos⟩ :=
      Fin.ext (by simp [Setting.val_normalIdx])
    intro k
    have hdz_eq : ((dz fs.st.S.normalIdx)^[k] (G - θ')) zSigma =
        deriv^[k] (fun w : ℂ => (G - θ') (joinTan p' w)) ζ₀ := by
      rw [hnorm_eq]
      exact (holoH_iterate_dz_joinTan fs.st.S.hn fs.st.S.isOpen_Ω p' k h_holo).2 ζ₀ hzSig_mem
    have hU_open : IsOpen {w : ℂ | joinTan p' w ∈ fs.st.S.Ω} := by
      have hcont : Continuous (fun w : ℂ => joinTan p' w) :=
        (splitTanEquiv fs.st.S.hn).symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact fs.st.S.isOpen_Ω.preimage hcont
    have hev_fn : (fun w : ℂ => (G - θ') (joinTan p' w)) =ᶠ[𝓝 ζ₀]
        fun w : ℂ => (w - ζStar)⁻¹ := by
      filter_upwards [hU_open.mem_nhds hzSig_mem] with w hw
      rw [(step15 w hw).2]
      dsimp [ζStar]
      ring_nf
    have hderiv_eq : deriv^[k] (fun w : ℂ => (G - θ') (joinTan p' w)) ζ₀ =
        deriv^[k] (fun w : ℂ => (w - ζStar)⁻¹) ζ₀ := by
      have hiter : ∀ m : ℕ, ∀ w ∈ {w : ℂ | joinTan p' w ∈ fs.st.S.Ω},
          deriv^[m] (fun t : ℂ => (G - θ') (joinTan p' t)) w =
            deriv^[m] (fun t : ℂ => (t - ζStar)⁻¹) w := by
        intro m
        induction m with
        | zero =>
          intro w hw
          dsimp only [Function.iterate_zero, id_eq]
          rw [(step15 w hw).2]
          dsimp [ζStar]
          ring_nf
        | succ m ihm =>
          intro w hw
          have hev_m : deriv^[m] (fun t : ℂ => (G - θ') (joinTan p' t)) =ᶠ[𝓝 w]
              deriv^[m] (fun t : ℂ => (t - ζStar)⁻¹) := by
            filter_upwards [hU_open.mem_nhds hw] with t ht
            exact ihm t ht
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev_m.deriv_eq]
      exact hiter k ζ₀ hzSig_mem
    have hζ₀_ne : ζ₀ - ζStar ≠ 0 := by
      have h0 := (step15 ζ₀ hzSig_mem).1
      dsimp [ζStar]
      intro h
      apply h0
      linear_combination h
    rw [hdz_eq, hderiv_eq, holoH_iterate_deriv_sub_inv ζStar k ζ₀ hζ₀_ne]
    have hdiff_eq : ζ₀ - ζStar = -(((fs.A + 1) * δ : ℝ) : ℂ) := by
      dsimp [ζ₀, ζStar]
      push_cast
      ring
    have hnorm_diff : ‖ζ₀ - ζStar‖ = (fs.A + 1) * δ := by
      rw [hdiff_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by linarith [fs.A_pos]) hδ_pos)]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      norm_inv, norm_pow, hnorm_diff, ← Real.rpow_natCast ((fs.A + 1) * δ) (k + 1),
      ← Real.rpow_neg (mul_pos (by linarith [fs.A_pos]) hδ_pos).le]
    push_cast
    ring_nf
  exact ⟨G - θ', h_holo, h_mem, h_l2, step15, step16⟩

end Catlin.C83.W9

import Catlin.C87.W8a.Hq
import Catlin.C87.W5a.HqEigen
import Catlin.Cited.CourantFischer

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.C87.W8

private noncomputable def frameLinearEquiv {n : ℕ} {L : Fin n → Cn n}
    (hdet : (frameMatrix L).det ≠ 0) : Cn n ≃ₗ[ℂ] Cn n where
  toFun c := Cn.mk ((frameMatrix L).mulVec c.ofLp)
  invFun s := Cn.mk ((frameMatrix L)⁻¹.mulVec s.ofLp)
  map_add' c₁ c₂ := by
    apply Cn.ext
    intro i
    simp [Matrix.mulVec_add]
  map_smul' α c := by
    apply Cn.ext
    intro i
    simp [Matrix.mulVec_smul]
  left_inv c := by
    apply Cn.ext
    intro i
    have hmul : (frameMatrix L)⁻¹ * frameMatrix L = 1 :=
      Matrix.nonsing_inv_mul _ hdet.isUnit
    change ((frameMatrix L)⁻¹.mulVec ((frameMatrix L).mulVec c.ofLp)) i = c.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  right_inv s := by
    apply Cn.ext
    intro i
    have hmul : frameMatrix L * (frameMatrix L)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet.isUnit
    change ((frameMatrix L).mulVec ((frameMatrix L)⁻¹.mulVec s.ofLp)) i = s.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private theorem sesq_frame_expand {n : ℕ} (K : Fin n → Fin n → ℂ)
    (L : Fin n → Cn n) (c : Cn n) :
    (∑ a : Fin n, ∑ b : Fin n,
      K a b * ((frameMatrix L).mulVec c.ofLp a) *
        conj ((frameMatrix L).mulVec c.ofLp b)) =
      ∑ j : Fin n, ∑ l : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, K a b * L j a * conj (L l b)) * c j * conj (c l) := by
  simp only [Matrix.mulVec, dotProduct, frameMatrix]
  calc (∑ a : Fin n, ∑ b : Fin n,
        K a b * (∑ j : Fin n, L j a * c.ofLp j) * conj (∑ l : Fin n, L l b * c.ofLp l))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          (K a b * L j a * conj (L l b)) * c j * conj (c l) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          change K a b * (L j a * c j) * (conj (L l b) * conj (c l)) = _
          ring
    _ = ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ l : Fin n,
          (K a b * L j a * conj (L l b)) * c j * conj (c l) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
          (K a b * L j a * conj (L l b)) * c j * conj (c l) :=
          Finset.sum_comm
    _ = ∑ j : Fin n, ∑ a : Fin n, ∑ l : Fin n, ∑ b : Fin n,
          (K a b * L j a * conj (L l b)) * c j * conj (c l) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ l : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (K a b * L j a * conj (L l b)) * c j * conj (c l) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ l : Fin n,
          (∑ a : Fin n, ∑ b : Fin n, K a b * L j a * conj (L l b)) * c j * conj (c l) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]

private theorem metricNormSqAt_frameEquiv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → Cn n} (hL : IsOrthonormalAt G L) (c : Cn n) :
    metricNormSqAt G (frameLinearEquiv hL.det_frameMatrix_ne_zero c) = ‖c‖ ^ 2 := by
  unfold metricNormSqAt
  have hinner :
      metricInnerAt G (frameLinearEquiv hL.det_frameMatrix_ne_zero c)
        (frameLinearEquiv hL.det_frameMatrix_ne_zero c) =
      ∑ j : Fin n, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    change (∑ a : Fin n, ∑ b : Fin n,
      (fun a b => G a b) a b * ((frameMatrix L).mulVec c.ofLp a) *
        conj ((frameMatrix L).mulVec c.ofLp b)) = _
    rw [sesq_frame_expand (fun a b => G a b) L c]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiag : ∀ l : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, G a b * L j a * conj (L l b)) * c j * conj (c l) =
          (if j = l then 1 else 0) * c j * conj (c l) := by
      intro l
      congr 2
      exact hL j l
    simp_rw [hdiag]
    rw [Fintype.sum_eq_single j (fun l hl => by simp [Ne.symm hl])]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hinner, Complex.re_sum]
  simp_rw [Complex.ofReal_re]
  rw [PiLp.norm_sq_eq_of_L2]

private theorem hessianDiag_frameEquiv {n : ℕ} (lam : Cn n → ℝ) (z : Cn n)
    {L : Fin n → Cn n} (hdet : (frameMatrix L).det ≠ 0) (c : Cn n) :
    hessianDiag lam z (frameLinearEquiv hdet c) =
      (∑ j : Fin n, ∑ l : Fin n, leviMatrixAt lam L z j l * c j * conj (c l)).re := by
  unfold hessianDiag
  change (leviAt (cplx lam) z (Cn.mk ((frameMatrix L).mulVec c.ofLp))
    (Cn.mk ((frameMatrix L).mulVec c.ofLp))).re = _
  simp only [leviAt_def]
  rw [sesq_frame_expand (fun a b => dz a (dzbar b (cplx lam)) z) L c]
  rfl

/-- [c87:aux:W8-CF-transfer] Courant–Fischer transfer from a lower Hessian bound on a `(n - q + 1)`-plane and a global lower bound to `𝔪_q(λ)(z)` and `H_q(λ)(z)`. -/
theorem cfTransfer {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {z : Cn n} {lam : Cn n → ℝ}
    (hlam : ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 lam U)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    {W : Submodule ℂ (Cn n)} (hW : Module.finrank ℂ W = topDim n q)
    (hW_lower : ∀ s ∈ W, a * metricNormSqAt G s ≤ hessianDiag lam z s)
    (hall_lower : ∀ s : Cn n, -b * metricNormSqAt G s ≤ hessianDiag lam z s) :
    a - ((q : ℝ) - 1) * b ≤ mq G q lam z ∧
      HqGe G q lam z (a - ((q : ℝ) - 1) * b) := by
  let _ := hb
  let L : Fin n → Cn n := canonicalFrame G
  have hL : IsOrthonormalAt G L := isOrthonormalAt_canonicalFrame hG
  let e : Cn n ≃ₗ[ℂ] Cn n := frameLinearEquiv hL.det_frameMatrix_ne_zero
  obtain ⟨U₀, hU₀, hzU₀, hlam_cd⟩ := hlam
  have hcplx : ContDiffAt ℝ 2 (cplx lam) z :=
    hlam_cd.cplx.contDiffAt (hU₀.mem_nhds hzU₀)
  have hA : (leviMatrixAt lam L z).IsHermitian :=
    isHermitian_leviMatrixAt (fun α β => dz_dzbar_comm hcplx β α) L
  have hmq : a - ((q : ℝ) - 1) * b ≤ mq G q lam z := by
    change a - ((q : ℝ) - 1) * b ≤ sumSmallestEig (leviMatrixAt lam L z) q
    exact Catlin.Cited.courantFischer_transfer_via_equiv hA hq1 hqn e
      (metricNormSqAt_frameEquiv hL)
      (hessianDiag_frameEquiv lam z hL.det_frameMatrix_ne_zero)
      hW hW_lower hall_lower
  refine ⟨hmq, ?_⟩
  obtain ⟨_, ⟨hdeg0_mq, _⟩, _⟩ :=
    Catlin.C87.HqEigen (p := 0) (Nat.zero_le n) hq1 hqn hL ⟨U₀, hU₀, hzU₀, hlam_cd⟩
  exact HqGe_mono hG hmq ((HqGe_iff_degZero hG q lam z (mq G q lam z)).mpr hdeg0_mq)

end Catlin.C87.W8

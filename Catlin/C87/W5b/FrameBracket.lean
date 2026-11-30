import Catlin.C87.W5a.AdaptedFrame

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-- `∂(0)/∂z_b = 0`. -/
private theorem frameBracket_dz_zero {n : ℕ} (b : Fin n) (z : Cn n) :
    dz b (fun _ : Cn n => (0 : ℂ)) z = 0 := by
  simp [dz, dzDir]

/-- The `(1,0)` part of `[L_j, L̄_k]`: `[L_j, L̄_k]^a = -L̄_k (L_j^a)`. -/
private theorem frameBracket_hol {n : ℕ} (X Y : VField n) (z : Cn n) (a : Fin n) :
    ((CVField.ofHol X).bracket (CVField.ofBar Y)).hol z a = -(Y.applyBar (X.coeff a) z) := by
  have h0 : (0 : VField n).coeff a = fun _ => (0 : ℂ) := rfl
  simp only [CVField.bracket, VField.ofCoeff_apply, CVField.ofBar_hol, CVField.ofHol_hol, h0,
    CVField.apply_ofHol, CVField.apply_ofBar, VField.apply_def, frameBracket_dz_zero, mul_zero,
    Finset.sum_const_zero, zero_sub]

/-- The conjugated `(0,1)` part of `[L_j, L̄_k]`: `conj [L_j, L̄_k]^{ā} = L̄_j (L_k^a)`. -/
private theorem frameBracket_bar {n : ℕ} (X Y : VField n) (z : Cn n) (a : Fin n) :
    ((CVField.ofHol X).bracket (CVField.ofBar Y)).bar z a = X.applyBar (Y.coeff a) z := by
  have h0 : (0 : VField n).coeff a = fun _ => (0 : ℂ) := rfl
  simp only [CVField.bracket, VField.ofCoeff_apply, CVField.ofBar_bar, CVField.ofHol_bar, h0,
    CVField.conjugate_ofHol, CVField.conjugate_ofBar,
    CVField.apply_ofHol, CVField.apply_ofBar, VField.apply_def, frameBracket_dz_zero, mul_zero,
    Finset.sum_const_zero, sub_zero]

/-- [pde:lem:bracket] Smoothness of the frame structure functions `α^m_{jk} = ω_m([L_j, L̄_k]^{1,0})` on `W` and expansion `[L_j, L̄_k] = ∑_m α^m_{jk} L_m - ∑_m conj(α^m_{kj}) L̄_m` on `W`. -/
theorem frameBracket {n : ℕ} {S : Setting n} {W : Set (Cn n)} {L : Fin n → VField n}
    (hL : AdaptedFrame S W L) :
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j k m z =>
      ∑ a : Fin n,
        dualCoframeMatrix L z m a *
          ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a
    (∀ j k m : Fin n, ContDiffOn ℝ ∞ (α j k m) W) ∧
    (∀ j k : Fin n, ∀ z ∈ W,
      ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z =
        ∑ m : Fin n, α j k m z • L m z ∧
      ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).bar z =
        -∑ m : Fin n, α k j m z • L m z) := by
  intro α
  -- coefficients of the frame are smooth on `W`
  have hLc : ∀ (j a : Fin n), ContDiffOn ℝ ∞ (fun z => L j z a) W := fun j a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL.smooth_L j) a
  -- Step 1 (smoothness): the `(1,0)` coefficients of `[L_j, L̄_k]` are smooth on `W`,
  -- hence so are `α^m_{jk} = ω_m([L_j, L̄_k]^{1,0})`.
  have hholSmooth : ∀ (j k a : Fin n),
      ContDiffOn ℝ ∞ (fun z => ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a) W := by
    intro j k a
    have heq : (fun z => ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z a) =
        fun z => -∑ b : Fin n, conj (L k z b) * dzbar b ((L j).coeff a) z := by
      funext z
      rw [frameBracket_hol, VField.applyBar_def]
    rw [heq]
    refine ContDiffOn.neg (ContDiffOn.sum fun b _ => ContDiffOn.mul ?_ ?_)
    · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (hLc k b)
    · exact (hLc j a).dzbar hL.isOpen_W b
  have step1 : ∀ j k m : Fin n, ContDiffOn ℝ ∞ (α j k m) W := by
    intro j k m
    exact ContDiffOn.sum fun a _ =>
      (hL.contDiffOn_dualCoframeMatrix m a).mul (hholSmooth j k a)
  -- Step 1 (expansion): by duality `ω_m(L_l) = δ_{ml}` the `(1,0)` part is `∑_m α^m_{jk} L_m`.
  have step1' : ∀ j k : Fin n, ∀ z ∈ W,
      ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z =
        ∑ m : Fin n, α j k m z • L m z := by
    intro j k z hz
    have hdet := (hL.orthonormal z hz).det_frameMatrix_ne_zero
    have key : (frameMatrix fun j => L j z) * dualCoframeMatrix L z = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    apply Cn.ext
    intro i
    have key' : ∀ a, ∑ m, L m z i * dualCoframeMatrix L z m a = (1 : Matrix (Fin n) (Fin n) ℂ) i a :=
      fun a => by rw [← key, Matrix.mul_apply]; rfl
    set h := ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).hol z with hh
    simp only [α, ← hh, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    symm
    calc ∑ m, (∑ a, dualCoframeMatrix L z m a * h a) * L m z i
        = ∑ a, (∑ m, L m z i * dualCoframeMatrix L z m a) * h a := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      _ = h i := by
          simp only [key', Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
  -- Step 2: conjugation symmetry `[L_j, L̄_k]^{0,1} = -conj([L_k, L̄_j]^{1,0})`.
  have step2 : ∀ j k : Fin n,
      ((CVField.ofHol (L j)).bracket (CVField.ofBar (L k))).bar =
        -((CVField.ofHol (L k)).bracket (CVField.ofBar (L j))).hol := by
    intro j k
    funext z
    apply Cn.ext
    intro a
    rw [frameBracket_bar, Pi.neg_apply, PiLp.neg_apply, frameBracket_hol, neg_neg]
  refine ⟨step1, fun j k z hz => ⟨step1' j k z hz, ?_⟩⟩
  rw [step2 j k, Pi.neg_apply, step1' k j z hz]

end Catlin.C87

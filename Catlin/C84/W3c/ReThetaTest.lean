import Mathlib
import Catlin.Core.Poly
import Catlin.C84.W1a.LeviForm
import Catlin.Cited.PshHessian
import Catlin.Standard.Polynomials.HarmonicHomogeneous

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

/-! ### Private helpers for Step 1: Complex Hessian of `c(z₁) ‖z₀‖²` on `ℂ²` -/

private theorem contDiff_dzbarDir_one {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dzbarDir (1 : ℂ) g) := by
  rw [← contDiffOn_univ]
  have h1 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w) Set.univ :=
    hg.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)
  have h2 : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w v) Set.univ :=
    fun v => h1.clm_apply contDiffOn_const
  unfold dzbarDir
  exact contDiffOn_const.mul ((h2 _).add (contDiffOn_const.mul (h2 _)))

private theorem dz_comp_proj1 {g : ℂ → ℂ} {z : Cn 2} (hg : DifferentiableAt ℝ g (z 1)) :
    dz 0 (fun w : Cn 2 => g (w 1)) z = 0 ∧
      dz 1 (fun w : Cn 2 => g (w 1)) z = dzDir (1 : ℂ) g (z 1) := by
  let F : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  have hgF : DifferentiableAt ℝ g (F z) := hg
  have h0 : dz 0 (g ∘ F) z = dzDir (F (Cn.e 0)) g (F z) := by
    unfold dz
    rw [dzDir_comp_holomorphic hgF F.differentiableAt, F.fderiv]
  have h1 : dz 1 (g ∘ F) z = dzDir (F (Cn.e 1)) g (F z) := by
    unfold dz
    rw [dzDir_comp_holomorphic hgF F.differentiableAt, F.fderiv]
  have he0 : F (Cn.e 0) = 0 := by
    change (Cn.e (0 : Fin 2) : Cn 2) 1 = 0
    simp
  have he1 : F (Cn.e 1) = 1 := by
    change (Cn.e (1 : Fin 2) : Cn 2) 1 = 1
    simp
  rw [he0, dzDir_zero_dir] at h0
  rw [he1] at h1
  exact ⟨h0, h1⟩

private theorem dzbar_comp_proj1 {g : ℂ → ℂ} {z : Cn 2} (hg : DifferentiableAt ℝ g (z 1)) :
    dzbar 0 (fun w : Cn 2 => g (w 1)) z = 0 ∧
      dzbar 1 (fun w : Cn 2 => g (w 1)) z = dzbarDir (1 : ℂ) g (z 1) := by
  let F : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  have hgF : DifferentiableAt ℝ g (F z) := hg
  have h0 : dzbar 0 (g ∘ F) z = dzbarDir (F (Cn.e 0)) g (F z) := by
    unfold dzbar
    rw [dzbarDir_comp_holomorphic hgF F.differentiableAt, F.fderiv]
  have h1 : dzbar 1 (g ∘ F) z = dzbarDir (F (Cn.e 1)) g (F z) := by
    unfold dzbar
    rw [dzbarDir_comp_holomorphic hgF F.differentiableAt, F.fderiv]
  have he0 : F (Cn.e 0) = 0 := by
    change (Cn.e (0 : Fin 2) : Cn 2) 1 = 0
    simp
  have he1 : F (Cn.e 1) = 1 := by
    change (Cn.e (1 : Fin 2) : Cn 2) 1 = 1
    simp
  rw [he0, dzbarDir_zero_dir] at h0
  rw [he1] at h1
  exact ⟨h0, h1⟩

private theorem dz_dzbar_normSq0 (z : Cn 2) :
    dzbar 0 (fun w : Cn 2 => w 0 * conj (w 0)) z = z 0 ∧
      dzbar 1 (fun w : Cn 2 => w 0 * conj (w 0)) z = 0 ∧
      dz 0 (fun w : Cn 2 => w 0 * conj (w 0)) z = conj (z 0) ∧
      dz 1 (fun w : Cn 2 => w 0 * conj (w 0)) z = 0 := by
  let P0 : Cn 2 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ
  have hd0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0) z := P0.differentiableAt
  have hdc0 : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 0)) z :=
    (Complex.conjCLE.toContinuousLinearMap.comp P0).differentiableAt
  have h_conj_dzbar0 : dzbar 0 (fun w : Cn 2 => conj (w 0)) z = 1 := by
    rw [← conj_dz 0 (fun w : Cn 2 => w 0) z, dz_coord]
    simp
  have h_conj_dzbar1 : dzbar 1 (fun w : Cn 2 => conj (w 0)) z = 0 := by
    rw [← conj_dz 1 (fun w : Cn 2 => w 0) z, dz_coord]
    simp
  have h_conj_dz0 : dz 0 (fun w : Cn 2 => conj (w 0)) z = 0 := by
    rw [← conj_dzbar 0 (fun w : Cn 2 => w 0) z, dzbar_coord]
    simp
  have h_conj_dz1 : dz 1 (fun w : Cn 2 => conj (w 0)) z = 0 := by
    rw [← conj_dzbar 1 (fun w : Cn 2 => w 0) z, dzbar_coord]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dzbar_mul hd0 hdc0, dzbar_coord, h_conj_dzbar0]
    ring
  · rw [dzbar_mul hd0 hdc0, dzbar_coord, h_conj_dzbar1]
    ring
  · rw [dz_mul hd0 hdc0, dz_coord, h_conj_dz0]
    simp
  · rw [dz_mul hd0 hdc0, dz_coord, h_conj_dz1]
    simp

/-! ### Private helpers for Steps 2 & 3: Real polynomials in `(x, y)` via `(ℝ[y])[x]` -/

private noncomputable def evalXYHom (x y : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom y) x

private noncomputable def evalXYCHom (x y : ℝ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom (y : ℂ)) (x : ℂ)

private theorem evalXYHom_X (x y : ℝ) :
    evalXYHom x y Polynomial.X = x := by
  simp [evalXYHom]

private theorem evalXYHom_C (x y : ℝ) (a : Polynomial ℝ) :
    evalXYHom x y (Polynomial.C a) = Polynomial.eval y a := by
  simp [evalXYHom]

private theorem evalXYHom_monomial (x y : ℝ) (n : ℕ) (a : Polynomial ℝ) :
    evalXYHom x y (Polynomial.monomial n a) = Polynomial.eval y a * x ^ n := by
  simp [evalXYHom]

private theorem evalXYHom_zero_left (y : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    evalXYHom 0 y Q = Polynomial.eval y (Q.coeff 0) := by
  simp [evalXYHom]

private theorem continuous_evalXYHom_left (y : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    Continuous (fun x : ℝ => evalXYHom x y Q) := by
  have h : (fun x : ℝ => evalXYHom x y Q) =
      fun x : ℝ => Polynomial.eval x (Q.map (Polynomial.evalRingHom y)) := by
    funext x
    exact (Polynomial.eval_map (Polynomial.evalRingHom y) x).symm
  rw [h]
  exact (Q.map (Polynomial.evalRingHom y)).continuous

private noncomputable def thetaPolyC : Polynomial (Polynomial ℂ) :=
  Polynomial.X + Polynomial.C (Polynomial.C Complex.I * Polynomial.X)

private noncomputable def thetaBarPolyC : Polynomial (Polynomial ℂ) :=
  Polynomial.X - Polynomial.C (Polynomial.C Complex.I * Polynomial.X)

private noncomputable def toPolyXYC (p : Poly (Fin 1)) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    (Sum.elim (fun _ => thetaPolyC) (fun _ => thetaBarPolyC)) p

private theorem evalXYCHom_toPolyXYC (p : Poly (Fin 1)) (x y : ℝ) :
    evalXYCHom x y (toPolyXYC p) =
      Poly.zeval p (fun _ => (x : ℂ) + (y : ℂ) * Complex.I) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [toPolyXYC, evalXYCHom]
  | add p₁ p₂ ih₁ ih₂ =>
      unfold toPolyXYC at ih₁ ih₂ ⊢
      rw [MvPolynomial.eval₂_add, map_add, Poly.zeval_add, ih₁, ih₂]
  | mul_X q s ih =>
      unfold toPolyXYC at ih
      rcases s with i | i
      · change evalXYCHom x y (MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
            (Sum.elim (fun _ => thetaPolyC) (fun _ => thetaBarPolyC)) (q * MvPolynomial.X (Sum.inl i))) =
            Poly.zeval (q * Poly.z i) (fun _ => (x : ℂ) + (y : ℂ) * Complex.I)
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inl, map_mul, ih,
          Poly.zeval_mul, Poly.zeval_z]
        have hθ : evalXYCHom x y thetaPolyC = (x : ℂ) + (y : ℂ) * Complex.I := by
          simp [thetaPolyC, evalXYCHom]
          ring
        rw [hθ]
      · change evalXYCHom x y (MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
            (Sum.elim (fun _ => thetaPolyC) (fun _ => thetaBarPolyC)) (q * MvPolynomial.X (Sum.inr i))) =
            Poly.zeval (q * Poly.zbar i) (fun _ => (x : ℂ) + (y : ℂ) * Complex.I)
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inr, map_mul, ih,
          Poly.zeval_mul, Poly.zeval_zbar]
        have hθb : evalXYCHom x y thetaBarPolyC =
            conj ((x : ℂ) + (y : ℂ) * Complex.I) := by
          simp [thetaBarPolyC, evalXYCHom]
          ring
        rw [hθb]

private noncomputable def rePoly1 (q : Polynomial ℂ) : Polynomial ℝ :=
  q.sum fun k α => Polynomial.monomial k α.re

private theorem rePoly1_monomial (k : ℕ) (α : ℂ) :
    rePoly1 (Polynomial.monomial k α) = Polynomial.monomial k α.re := by
  unfold rePoly1
  rw [Polynomial.sum_monomial_index]
  simp

private theorem rePoly1_add (q₁ q₂ : Polynomial ℂ) :
    rePoly1 (q₁ + q₂) = rePoly1 q₁ + rePoly1 q₂ :=
  Polynomial.sum_add_index q₁ q₂ _ (by simp)
    (fun k _ _ => by rw [Complex.add_re, map_add (Polynomial.monomial k)])

private theorem eval_rePoly1 (q : Polynomial ℂ) (y : ℝ) :
    Polynomial.eval y (rePoly1 q) = (Polynomial.eval (y : ℂ) q).re := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
      rw [rePoly1_add, Polynomial.eval_add, Polynomial.eval_add, Complex.add_re, ih₁, ih₂]
  | monomial k α =>
      rw [rePoly1_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]

private noncomputable def rePoly2 (Q : Polynomial (Polynomial ℂ)) :
    Polynomial (Polynomial ℝ) :=
  Q.sum fun j q => Polynomial.monomial j (rePoly1 q)

private theorem rePoly2_monomial (j : ℕ) (q : Polynomial ℂ) :
    rePoly2 (Polynomial.monomial j q) = Polynomial.monomial j (rePoly1 q) := by
  unfold rePoly2
  rw [Polynomial.sum_monomial_index]
  simp [rePoly1, Polynomial.sum_zero_index]

private theorem rePoly2_add (Q₁ Q₂ : Polynomial (Polynomial ℂ)) :
    rePoly2 (Q₁ + Q₂) = rePoly2 Q₁ + rePoly2 Q₂ :=
  Polynomial.sum_add_index Q₁ Q₂ _ (by simp [rePoly1, Polynomial.sum_zero_index])
    (fun j _ _ => by rw [rePoly1_add, map_add (Polynomial.monomial j)])

private theorem evalXYHom_rePoly2 (Q : Polynomial (Polynomial ℂ)) (x y : ℝ) :
    evalXYHom x y (rePoly2 Q) = (evalXYCHom x y Q).re := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
      rw [rePoly2_add, map_add, map_add, Complex.add_re, ih₁, ih₂]
  | monomial j q =>
      rw [rePoly2_monomial, evalXYHom_monomial]
      have hC : evalXYCHom x y (Polynomial.monomial j q) =
          Polynomial.eval (y : ℂ) q * (x : ℂ) ^ j := by
        simp [evalXYCHom]
      rw [hC, eval_rePoly1, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem X_pow_mul_monomial_aux {R : Type*} [CommRing R] (n m : ℕ) (a : R) :
    (Polynomial.X : Polynomial R) ^ n * Polynomial.monomial m a =
      Polynomial.monomial (n + m) a := by
  have hX : (Polynomial.X : Polynomial R) = Polynomial.monomial 1 1 := by
    ext d
    simp [Polynomial.coeff_X, Polynomial.coeff_monomial]
  have hpow : ∀ k : ℕ, (Polynomial.X : Polynomial R) ^ k = Polynomial.monomial k 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, hX, Polynomial.monomial_mul_monomial, one_mul]
  rw [hpow n, Polynomial.monomial_mul_monomial, one_mul]

private noncomputable def pderivX (Q : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  Polynomial.derivative Q

private noncomputable def pderivY (Q : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  Q.sum fun n a => Polynomial.monomial n a.derivative

private theorem pderivY_monomial (n : ℕ) (a : Polynomial ℝ) :
    pderivY (Polynomial.monomial n a) = Polynomial.monomial n a.derivative := by
  unfold pderivY
  rw [Polynomial.sum_monomial_index]
  simp

private theorem pderivY_add (Q₁ Q₂ : Polynomial (Polynomial ℝ)) :
    pderivY (Q₁ + Q₂) = pderivY Q₁ + pderivY Q₂ :=
  Polynomial.sum_add_index Q₁ Q₂ _ (by simp)
    (fun n _ _ => by rw [Polynomial.derivative_add, map_add (Polynomial.monomial n)])

private theorem pderivY_X_pow_mul (n : ℕ) (Q : Polynomial (Polynomial ℝ)) :
    pderivY (Polynomial.X ^ n * Q) = Polynomial.X ^ n * pderivY Q := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, pderivY_add, ih₁, ih₂, pderivY_add, mul_add]
  | monomial m a =>
      rw [X_pow_mul_monomial_aux, pderivY_monomial, pderivY_monomial, X_pow_mul_monomial_aux]

private theorem hasFDerivAt_evalXYHom (Q : Polynomial (Polynomial ℝ)) (θ : ℂ) :
    HasFDerivAt (fun w : ℂ => evalXYHom w.re w.im Q)
      ((evalXYHom θ.re θ.im (pderivX Q)) • Complex.reCLM +
       (evalXYHom θ.re θ.im (pderivY Q)) • Complex.imCLM) θ := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
      have hfn : (fun w : ℂ => evalXYHom w.re w.im (Q₁ + Q₂)) =
          fun w : ℂ => evalXYHom w.re w.im Q₁ + evalXYHom w.re w.im Q₂ := by
        funext w
        exact map_add _ Q₁ Q₂
      rw [hfn]
      convert ih₁.add ih₂ using 1
      ext v
      simp only [pderivX, pderivY_add, map_add, add_apply, smul_apply, smul_eq_mul]
      ring
  | monomial n a =>
      have hfn : (fun w : ℂ => evalXYHom w.re w.im (Polynomial.monomial n a)) =
          fun w : ℂ => Polynomial.eval (Complex.imCLM w) a *
            Polynomial.eval (Complex.reCLM w) (Polynomial.X ^ n : Polynomial ℝ) := by
        funext w
        rw [evalXYHom_monomial]
        simp
      rw [hfn]
      have ha : HasFDerivAt (fun w : ℂ => Polynomial.eval (Complex.imCLM w) a)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (Polynomial.eval (Complex.imCLM θ) a.derivative)).comp Complex.imCLM) θ :=
        (a.hasDerivAt (Complex.imCLM θ)).hasFDerivAt.comp θ Complex.imCLM.hasFDerivAt
      have hxn : HasFDerivAt
          (fun w : ℂ => Polynomial.eval (Complex.reCLM w) (Polynomial.X ^ n : Polynomial ℝ))
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (Polynomial.eval (Complex.reCLM θ)
                (Polynomial.X ^ n : Polynomial ℝ).derivative)).comp Complex.reCLM) θ :=
        ((Polynomial.X ^ n : Polynomial ℝ).hasDerivAt (Complex.reCLM θ)).hasFDerivAt.comp
          θ Complex.reCLM.hasFDerivAt
      convert ha.mul hxn using 1
      ext v
      simp only [pderivX, Polynomial.derivative_monomial, pderivY_monomial,
        evalXYHom_monomial, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      ring

private theorem dzDir_evalXYHom (Q : Polynomial (Polynomial ℝ)) (θ : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ)) θ ∧
      dzDir (1 : ℂ) (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ)) θ =
        (1 / 2 : ℂ) * ((evalXYHom θ.re θ.im (pderivX Q) : ℂ) -
          Complex.I * (evalXYHom θ.re θ.im (pderivY Q) : ℂ)) ∧
      dzbarDir (1 : ℂ) (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ)) θ =
        (1 / 2 : ℂ) * ((evalXYHom θ.re θ.im (pderivX Q) : ℂ) +
          Complex.I * (evalXYHom θ.re θ.im (pderivY Q) : ℂ)) := by
  have hfd : HasFDerivAt (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ))
      (Complex.ofRealCLM.comp
        ((evalXYHom θ.re θ.im (pderivX Q)) • Complex.reCLM +
         (evalXYHom θ.re θ.im (pderivY Q)) • Complex.imCLM)) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp θ (hasFDerivAt_evalXYHom Q θ)
  have hf1 : fderiv ℝ (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ)) θ (1 : ℂ) =
      (evalXYHom θ.re θ.im (pderivX Q) : ℂ) := by
    rw [hfd.fderiv]
    simp
  have hfI : fderiv ℝ (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ)) θ (Complex.I • (1 : ℂ)) =
      (evalXYHom θ.re θ.im (pderivY Q) : ℂ) := by
    rw [hfd.fderiv]
    simp
  exact ⟨hfd.differentiableAt,
    by rw [dzDir, hf1, hfI],
    by rw [dzbarDir, hf1, hfI]⟩

private theorem dzDir_dzbarDir_re_evalXYHom (Q : Polynomial (Polynomial ℝ)) (θ : ℂ) :
    (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fun w : ℂ => (evalXYHom w.re w.im Q : ℂ))) θ).re =
      (1 / 4 : ℝ) * (evalXYHom θ.re θ.im (pderivX (pderivX Q)) +
        evalXYHom θ.re θ.im (pderivY (pderivY Q))) := by
  let fnC : Polynomial (Polynomial ℝ) → ℂ → ℂ :=
    fun R w => (evalXYHom w.re w.im R : ℂ)
  have hbar : dzbarDir (1 : ℂ) (fnC Q) =
      fun w : ℂ => (1 / 2 : ℂ) * fnC (pderivX Q) w +
        ((1 / 2 : ℂ) * Complex.I) * fnC (pderivY Q) w := by
    funext w
    rw [(dzDir_evalXYHom Q w).2.2]
    dsimp [fnC]
    ring
  have hdx := dzDir_evalXYHom (pderivX Q) θ
  have hdy := dzDir_evalXYHom (pderivY Q) θ
  have h2 : dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fnC Q)) θ =
      (1 / 2 : ℂ) * dzDir (1 : ℂ) (fnC (pderivX Q)) θ +
        ((1 / 2 : ℂ) * Complex.I) * dzDir (1 : ℂ) (fnC (pderivY Q)) θ := by
    rw [hbar, dzDir_add (hdx.1.const_mul _) (hdy.1.const_mul _),
      dzDir_const_mul _ hdx.1, dzDir_const_mul _ hdy.1]
  change (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (fnC Q)) θ).re = _
  rw [h2, hdx.2.1, hdy.2.1]
  have halg :
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((evalXYHom θ.re θ.im (pderivX (pderivX Q)) : ℂ) -
          Complex.I * (evalXYHom θ.re θ.im (pderivY (pderivX Q)) : ℂ))) +
        ((1 / 2 : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) * ((evalXYHom θ.re θ.im (pderivX (pderivY Q)) : ℂ) -
            Complex.I * (evalXYHom θ.re θ.im (pderivY (pderivY Q)) : ℂ))) =
      (((1 / 4 : ℝ) * (evalXYHom θ.re θ.im (pderivX (pderivX Q)) +
          evalXYHom θ.re θ.im (pderivY (pderivY Q))) : ℝ) : ℂ) +
        (((1 / 4 : ℝ) * (evalXYHom θ.re θ.im (pderivX (pderivY Q)) -
          evalXYHom θ.re θ.im (pderivY (pderivX Q))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [halg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem norm_sq_half_sub_I (a b : ℝ) :
    ‖(1 / 2 : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ))‖ ^ 2 =
      (1 / 4 : ℝ) * (a ^ 2 + b ^ 2) := by
  have hz : (1 / 2 : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ)) =
      ((a / 2 : ℝ) : ℂ) + ((-b / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hre : (((a / 2 : ℝ) : ℂ) + ((-b / 2 : ℝ) : ℂ) * Complex.I).re = a / 2 := by
    simp
  have him : (((a / 2 : ℝ) : ℂ) + ((-b / 2 : ℝ) : ℂ) * Complex.I).im = -b / 2 := by
    simp
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  ring

private theorem eval_pderivX_X_pow_mul (m : ℕ) (Φ : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    evalXYHom x y (pderivX (Polynomial.X ^ (m + 1) * Φ)) =
      ((m + 1 : ℕ) : ℝ) * x ^ m * evalXYHom x y Φ +
        x ^ (m + 1) * evalXYHom x y (pderivX Φ) := by
  unfold pderivX
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
  simp only [map_add, map_mul, map_pow, evalXYHom_X, evalXYHom_C, Polynomial.eval_natCast]

private theorem mul_eval_pderivX_twice (m : ℕ) (Φ : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    x ^ (m + 1) * evalXYHom x y (pderivX (pderivX (Polynomial.X ^ (m + 1) * Φ))) =
      x ^ m * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ m * evalXYHom x y Φ +
        2 * ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) * evalXYHom x y (pderivX Φ) +
        x ^ (m + 2) * evalXYHom x y (pderivX (pderivX Φ))) := by
  unfold pderivX
  cases m with
  | zero =>
      simp only [Nat.zero_add, pow_one, pow_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, map_add, map_mul,
        evalXYHom_X, Nat.cast_zero, Nat.cast_one]
      ring
  | succ k =>
      have hd1 : Polynomial.derivative (Polynomial.X ^ (k + 1 + 1) * Φ) =
          Polynomial.C ((k + 1 + 1 : ℕ) : Polynomial ℝ) * Polynomial.X ^ (k + 1) * Φ +
            Polynomial.X ^ (k + 1 + 1) * Polynomial.derivative Φ := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
        Nat.add_sub_cancel, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        Nat.add_sub_cancel]
      simp only [map_add, map_mul, map_pow, evalXYHom_X, evalXYHom_C, Polynomial.eval_natCast]
      ring

/-- [c84:aux:W3-Re-theta] If `c(θ)` is a real polynomial in `(θ, θ̄)` vanishing on `{Re θ = 0}` such that `(u, θ) ↦ c(θ) |u|²` is plurisubharmonic on `ℂ²`, then `c ≡ 0`. -/
theorem reThetaTest {c : ℂ → ℝ}
    (hc_poly : ∃ p : Poly (Fin 1), ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p (fun _ => θ))
    (hc_zero : ∀ θ : ℂ, θ.re = 0 → c θ = 0)
    (hpsh : IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2)) :
    ∀ θ : ℂ, c θ = 0 := by
  let r : Cn 2 → ℝ := fun z => c (z 1) * ‖z 0‖ ^ 2
  have step1 :
      (∀ z : Cn 2,
        DF78.complexHessian r z 0 0 = (c (z 1) : ℂ) ∧
        DF78.complexHessian r z 0 1 = dzbarDir (1 : ℂ) (cplx c) (z 1) * conj (z 0) ∧
        DF78.complexHessian r z 1 0 = dzDir (1 : ℂ) (cplx c) (z 1) * z 0 ∧
        DF78.complexHessian r z 1 1 =
          dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) (z 1) * (‖z 0‖ ^ 2 : ℂ)) ∧
      ∀ θ : ℂ, 0 ≤ c θ ∧
        0 ≤ c θ * (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) θ).re -
          ‖dzDir (1 : ℂ) (cplx c) θ‖ ^ 2 := by
    obtain ⟨p₀, hp₀⟩ := hc_poly
    have hc_smooth : ContDiff ℝ ∞ c := contDiff_of_zeval_eq hp₀
    have hcplx_smooth : ContDiff ℝ ∞ (cplx c) := Complex.ofRealCLM.contDiff.comp hc_smooth
    have hcplx_diff : Differentiable ℝ (cplx c) := hcplx_smooth.differentiable (by simp)
    have hbar_diff : Differentiable ℝ (dzbarDir (1 : ℂ) (cplx c)) :=
      (contDiff_dzbarDir_one hcplx_smooth).differentiable (by simp)
    let P0 : Cn 2 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ
    let P1 : Cn 2 →L[ℝ] ℂ := (EuclideanSpace.proj (1 : Fin 2)).restrictScalars ℝ
    have hf_all : Differentiable ℝ (fun y : Cn 2 => cplx c (y 1)) :=
      hcplx_diff.comp P1.differentiable
    have hfb_all : Differentiable ℝ (fun y : Cn 2 => dzbarDir (1 : ℂ) (cplx c) (y 1)) :=
      hbar_diff.comp P1.differentiable
    have hg_all : Differentiable ℝ (fun y : Cn 2 => y 0 * conj (y 0)) :=
      P0.differentiable.mul (Complex.conjCLE.toContinuousLinearMap.comp P0).differentiable
    have hr_eq : cplx r = fun w : Cn 2 => cplx c (w 1) * (w 0 * conj (w 0)) := by
      funext w
      simp only [cplx_apply, r, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hbar0 : dzbar 0 (cplx r) = fun w : Cn 2 => cplx c (w 1) * w 0 := by
      funext w
      rw [hr_eq, dzbar_mul (hf_all w) (hg_all w),
        (dzbar_comp_proj1 (hcplx_diff (w 1))).1, (dz_dzbar_normSq0 w).1]
      ring
    have hbar1 : dzbar 1 (cplx r) =
        fun w : Cn 2 => dzbarDir (1 : ℂ) (cplx c) (w 1) * (w 0 * conj (w 0)) := by
      funext w
      rw [hr_eq, dzbar_mul (hf_all w) (hg_all w),
        (dzbar_comp_proj1 (hcplx_diff (w 1))).2, (dz_dzbar_normSq0 w).2.1]
      ring
    have hentries : ∀ z : Cn 2,
        DF78.complexHessian r z 0 0 = (c (z 1) : ℂ) ∧
        DF78.complexHessian r z 0 1 = dzbarDir (1 : ℂ) (cplx c) (z 1) * conj (z 0) ∧
        DF78.complexHessian r z 1 0 = dzDir (1 : ℂ) (cplx c) (z 1) * z 0 ∧
        DF78.complexHessian r z 1 1 =
          dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) (z 1) * (‖z 0‖ ^ 2 : ℂ) := by
      intro z
      have hg0 : DifferentiableAt ℝ (fun y : Cn 2 => y 0) z := P0.differentiableAt
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [DF78.complexHessian_apply, hbar0, dz_mul (hf_all z) hg0,
          (dz_comp_proj1 (hcplx_diff (z 1))).1, dz_coord]
        simp [cplx_apply]
      · rw [DF78.complexHessian_apply, hbar1, dz_mul (hfb_all z) (hg_all z),
          (dz_comp_proj1 (hbar_diff (z 1))).1, (dz_dzbar_normSq0 z).2.2.1]
        ring
      · rw [DF78.complexHessian_apply, hbar0, dz_mul (hf_all z) hg0,
          (dz_comp_proj1 (hcplx_diff (z 1))).2, dz_coord]
        simp
      · rw [DF78.complexHessian_apply, hbar1, dz_mul (hfb_all z) (hg_all z),
          (dz_comp_proj1 (hbar_diff (z 1))).2, (dz_dzbar_normSq0 z).2.2.2]
        simp only [mul_zero, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
    refine ⟨hentries, fun θ => ?_⟩
    let z : Cn 2 := Cn.mk ![1, θ]
    have hz0 : z 0 = 1 := rfl
    have hz1 : z 1 = θ := rfl
    obtain ⟨h00, _, _, hdet⟩ :=
      Catlin.Cited.pshHessian_fin2_diag_and_det_univ_of_isPshOn (r := r) hpsh z
    obtain ⟨he00, _, he10, he11⟩ := hentries z
    rw [he00, hz1, Complex.ofReal_re] at h00 hdet
    rw [he11, hz0, hz1, norm_one, Complex.ofReal_one, one_pow, mul_one] at hdet
    rw [he10, hz0, hz1, mul_one] at hdet
    exact ⟨h00, hdet⟩
  by_contra hc_not_zero
  obtain ⟨θ₀, hθ₀⟩ := not_forall.mp hc_not_zero
  have step2 :
      ∃ (l : ℕ) (Φ : Polynomial (Polynomial ℝ)) (y₀ : ℝ),
        1 ≤ l ∧
        (∀ θ : ℂ, c θ = evalXYHom θ.re θ.im (Polynomial.X ^ l * Φ)) ∧
        Φ.coeff 0 ≠ 0 ∧
        evalXYHom 0 y₀ Φ ≠ 0 := by
    obtain ⟨p₀, hp₀⟩ := hc_poly
    let P : Polynomial (Polynomial ℝ) := rePoly2 (toPolyXYC p₀)
    have hcP : ∀ θ : ℂ, c θ = evalXYHom θ.re θ.im P := by
      intro θ
      have hreim : (θ.re : ℂ) + (θ.im : ℂ) * Complex.I = θ := Complex.re_add_im θ
      rw [evalXYHom_rePoly2, evalXYCHom_toPolyXYC, hreim, ← hp₀ θ, Complex.ofReal_re]
    have hP_ne : P ≠ 0 := by
      intro h0
      apply hθ₀
      rw [hcP θ₀, h0, map_zero]
    have hP0 : P.coeff 0 = 0 := by
      apply Polynomial.funext
      intro y
      have hy_re : (((y : ℂ) * Complex.I).re) = 0 := by simp
      have hy_im : (((y : ℂ) * Complex.I).im) = y := by simp
      have hy0 : evalXYHom 0 y P = 0 := by
        have h := hcP ((y : ℂ) * Complex.I)
        rw [hy_re, hy_im, hc_zero _ hy_re] at h
        exact h.symm
      rw [Polynomial.eval_zero, ← evalXYHom_zero_left, hy0]
    have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
    let l : ℕ := P.support.min' hsupp
    have hl_mem : l ∈ P.support := Finset.min'_mem P.support hsupp
    have hl_coeff : P.coeff l ≠ 0 := Polynomial.mem_support_iff.mp hl_mem
    have hl : 1 ≤ l := by
      have hl_ne : l ≠ 0 := fun h => hl_coeff (h ▸ hP0)
      omega
    let Φ : Polynomial (Polynomial ℝ) :=
      ∑ k ∈ P.support, Polynomial.monomial (k - l) (P.coeff k)
    have hP_fact : Polynomial.X ^ l * Φ = P := by
      dsimp [Φ]
      rw [Finset.mul_sum]
      conv_rhs => rw [Polynomial.as_sum_support P]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlk : l ≤ k := Finset.min'_le P.support k hk
      rw [X_pow_mul_monomial_aux, Nat.add_sub_of_le hlk]
    have hΦ0 : Φ.coeff 0 ≠ 0 := by
      have hcoeff : Φ.coeff 0 = P.coeff l := by
        dsimp [Φ]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
        · rw [Nat.sub_self, Polynomial.coeff_monomial_same]
        · intro k hk hkl
          have hlk : l ≤ k := Finset.min'_le P.support k hk
          have hsub_ne : k - l ≠ 0 := by omega
          simp [Polynomial.coeff_monomial, hsub_ne]
        · intro hl_not
          exact absurd hl_mem hl_not
      rw [hcoeff]
      exact hl_coeff
    have hex_y₀ : ∃ y₀ : ℝ, evalXYHom 0 y₀ Φ ≠ 0 := by
      by_contra hall
      apply hΦ0
      apply Polynomial.funext
      intro y
      rw [Polynomial.eval_zero, ← evalXYHom_zero_left]
      by_contra hy_ne
      exact hall ⟨y, hy_ne⟩
    obtain ⟨y₀, hy₀⟩ := hex_y₀
    refine ⟨l, Φ, y₀, hl, fun θ => ?_, hΦ0, hy₀⟩
    rw [hP_fact]
    exact hcP θ
  obtain ⟨l, Φ, y₀, hl, hc_eq, hΦ0, hy₀⟩ := step2
  have step3 :
      ∃ R : ℝ → ℝ, Continuous R ∧
        ∀ x : ℝ,
          let θ : ℂ := (x : ℂ) + (y₀ : ℂ) * Complex.I
          4 * (c θ * (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) θ).re -
              ‖dzDir (1 : ℂ) (cplx c) θ‖ ^ 2) =
            x ^ (2 * l - 2) * (-(l : ℝ) * (evalXYHom x y₀ Φ) ^ 2 + x * R x) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    let P : Polynomial (Polynomial ℝ) := Polynomial.X ^ (m + 1) * Φ
    let R : ℝ → ℝ := fun x =>
      x * (evalXYHom x y₀ Φ *
            (evalXYHom x y₀ (pderivX (pderivX Φ)) + evalXYHom x y₀ (pderivY (pderivY Φ))) -
          (evalXYHom x y₀ (pderivX Φ)) ^ 2 -
          (evalXYHom x y₀ (pderivY Φ)) ^ 2)
    have hR_cont : Continuous R := by
      dsimp [R]
      refine continuous_id.mul ?_
      refine (((continuous_evalXYHom_left y₀ Φ).mul
          ((continuous_evalXYHom_left y₀ _).add (continuous_evalXYHom_left y₀ _))).sub
          ((continuous_evalXYHom_left y₀ _).pow 2)).sub
          ((continuous_evalXYHom_left y₀ _).pow 2)
    refine ⟨R, hR_cont, fun x => ?_⟩
    let θ : ℂ := (x : ℂ) + (y₀ : ℂ) * Complex.I
    have hθ_re : θ.re = x := by simp [θ]
    have hθ_im : θ.im = y₀ := by simp [θ]
    have hcplx_eq : cplx c = fun w : ℂ => (evalXYHom w.re w.im P : ℂ) := by
      funext w
      simp only [cplx_apply, hc_eq w, P]
    have hcθ : c θ = x ^ (m + 1) * evalXYHom x y₀ Φ := by
      rw [hc_eq θ, hθ_re, hθ_im, map_mul, map_pow, evalXYHom_X]
    have hdd : (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) θ).re =
        (1 / 4 : ℝ) * (evalXYHom x y₀ (pderivX (pderivX P)) +
          x ^ (m + 1) * evalXYHom x y₀ (pderivY (pderivY Φ))) := by
      rw [hcplx_eq, dzDir_dzbarDir_re_evalXYHom P θ, hθ_re, hθ_im]
      have hpyy : pderivY (pderivY P) = Polynomial.X ^ (m + 1) * pderivY (pderivY Φ) := by
        dsimp [P]
        rw [pderivY_X_pow_mul, pderivY_X_pow_mul]
      rw [hpyy, map_mul, map_pow, evalXYHom_X]
    have hnorm : ‖dzDir (1 : ℂ) (cplx c) θ‖ ^ 2 =
        (1 / 4 : ℝ) * ((((m + 1 : ℕ) : ℝ) * x ^ m * evalXYHom x y₀ Φ +
            x ^ (m + 1) * evalXYHom x y₀ (pderivX Φ)) ^ 2 +
          (x ^ (m + 1) * evalXYHom x y₀ (pderivY Φ)) ^ 2) := by
      rw [hcplx_eq, (dzDir_evalXYHom P θ).2.1, norm_sq_half_sub_I, hθ_re, hθ_im]
      have hpx : evalXYHom x y₀ (pderivX P) =
          ((m + 1 : ℕ) : ℝ) * x ^ m * evalXYHom x y₀ Φ +
            x ^ (m + 1) * evalXYHom x y₀ (pderivX Φ) :=
        eval_pderivX_X_pow_mul m Φ x y₀
      have hpy : evalXYHom x y₀ (pderivY P) =
          x ^ (m + 1) * evalXYHom x y₀ (pderivY Φ) := by
        dsimp [P]
        rw [pderivY_X_pow_mul, map_mul, map_pow, evalXYHom_X]
      rw [hpx, hpy]
    have hxx := mul_eval_pderivX_twice m Φ x y₀
    have hexp : 2 * (m + 1) - 2 = 2 * m := by omega
    dsimp only
    change 4 * (c θ * (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) θ).re -
        ‖dzDir (1 : ℂ) (cplx c) θ‖ ^ 2) =
      x ^ (2 * (m + 1) - 2) * (-((m + 1 : ℕ) : ℝ) * (evalXYHom x y₀ Φ) ^ 2 + x * R x)
    rw [hcθ, hdd, hnorm, hexp]
    have hmul_xx : (x ^ (m + 1) * evalXYHom x y₀ Φ) *
        ((1 / 4 : ℝ) * (evalXYHom x y₀ (pderivX (pderivX P)) +
          x ^ (m + 1) * evalXYHom x y₀ (pderivY (pderivY Φ)))) =
        (1 / 4 : ℝ) * (evalXYHom x y₀ Φ * (x ^ (m + 1) * evalXYHom x y₀ (pderivX (pderivX P))) +
          x ^ (2 * m + 2) * evalXYHom x y₀ Φ * evalXYHom x y₀ (pderivY (pderivY Φ))) := by
      ring
    rw [hmul_xx, show P = Polynomial.X ^ (m + 1) * Φ from rfl, hxx]
    dsimp [R]
    push_cast
    ring
  obtain ⟨R, hR_cont, hident⟩ := step3
  have step4 :
      ∃ x : ℝ, x ≠ 0 ∧
        let θ : ℂ := (x : ℂ) + (y₀ : ℂ) * Complex.I
        4 * (c θ * (dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx c)) θ).re -
            ‖dzDir (1 : ℂ) (cplx c) θ‖ ^ 2) < 0 := by
    let G : ℝ → ℝ := fun x => -(l : ℝ) * (evalXYHom x y₀ Φ) ^ 2 + x * R x
    have hΦ_cont : Continuous (fun x : ℝ => evalXYHom x y₀ Φ) :=
      continuous_evalXYHom_left y₀ Φ
    have hG_cont : Continuous G :=
      (continuous_const.mul (hΦ_cont.pow 2)).add (continuous_id.mul hR_cont)
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
    have hsq_pos : 0 < (evalXYHom 0 y₀ Φ) ^ 2 := sq_pos_of_ne_zero hy₀
    have hG0 : G 0 < 0 := by
      dsimp [G]
      nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hG_cont) 0 hG0
    refine ⟨δ / 2, by linarith, ?_⟩
    have hx_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hGx : G (δ / 2) < 0 := hball hx_mem
    have hpow_pos : 0 < (δ / 2) ^ (2 * l - 2) := by
      rw [show 2 * l - 2 = (l - 1) * 2 by omega, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ (by linarith))
    dsimp only
    rw [hident (δ / 2)]
    exact mul_neg_of_pos_of_neg hpow_pos hGx
  obtain ⟨x, _, hx_neg⟩ := step4
  have hnonneg := (step1.2 ((x : ℂ) + (y₀ : ℂ) * Complex.I)).2
  linarith

end Catlin.C84.W3

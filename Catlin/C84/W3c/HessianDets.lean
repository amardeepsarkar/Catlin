import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.NullSpace
import Catlin.Cited.PshHessian

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem differentiable_coord {n : ℕ} (k : Fin n) :
    Differentiable ℝ (fun w : Cn n => w k) :=
  ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiable

private theorem differentiable_conj_coord {n : ℕ} (k : Fin n) :
    Differentiable ℝ (fun w : Cn n => conj (w k)) :=
  show Differentiable ℝ (Complex.conjCLE ∘ fun w : Cn n => w k) from
    Complex.conjCLE.differentiable.comp (differentiable_coord k)

private theorem diff_const_mul {n : ℕ} (c : ℂ) {f : Cn n → ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun w => c * f w) :=
  hf.const_mul c

private theorem diff_add {n : ℕ} {f g : Cn n → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun w => f w + g w) :=
  hf.add hg

private theorem diff_sub {n : ℕ} {f g : Cn n → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun w => f w - g w) :=
  hf.sub hg

private theorem diff_mul {n : ℕ} {f g : Cn n → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun w => f w * g w) :=
  hf.mul hg

private theorem diff_pow {n : ℕ} {f : Cn n → ℂ} (hf : Differentiable ℝ f) (p : ℕ) :
    Differentiable ℝ (fun w => f w ^ p) :=
  hf.pow p

@[simp] private theorem dz_const_fn {n : ℕ} (j : Fin n) (c : ℂ) (z : Cn n) :
    dz j (fun _ : Cn n => c) z = 0 :=
  dzDir_const (Cn.e j) c z

@[simp] private theorem dzbar_const_fn {n : ℕ} (j : Fin n) (c : ℂ) (z : Cn n) :
    dzbar j (fun _ : Cn n => c) z = 0 :=
  dzbarDir_const (Cn.e j) c z

@[simp] private theorem dz_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dz j (fun w : Cn n => conj (w k)) z = 0 := by
  rw [← conj_dzbar, dzbar_coord, map_zero]

@[simp] private theorem dzbar_conj_coord {n : ℕ} (j k : Fin n) (z : Cn n) :
    dzbar j (fun w : Cn n => conj (w k)) z = if k = j then 1 else 0 := by
  rw [← conj_dz, dz_coord]
  split_ifs <;> simp

private theorem dz_add_fn {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dz j (fun w => f w + g w) z = dz j f z + dz j g z :=
  dzDir_add hf hg (Cn.e j)

private theorem dzbar_add_fn {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dzbar j (fun w => f w + g w) z = dzbar j f z + dzbar j g z :=
  dzbarDir_add hf hg (Cn.e j)

private theorem dz_sub_fn {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dz j (fun w => f w - g w) z = dz j f z - dz j g z :=
  dzDir_sub hf hg (Cn.e j)

private theorem dzbar_sub_fn {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dzbar j (fun w => f w - g w) z = dzbar j f z - dzbar j g z :=
  dzbarDir_sub hf hg (Cn.e j)

private theorem dz_const_mul_fn {n : ℕ} {f : Cn n → ℂ} {z : Cn n} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (j : Fin n) :
    dz j (fun w => c * f w) z = c * dz j f z :=
  dzDir_const_mul c hf (Cn.e j)

private theorem dzbar_const_mul_fn {n : ℕ} {f : Cn n → ℂ} {z : Cn n} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (j : Fin n) :
    dzbar j (fun w => c * f w) z = c * dzbar j f z :=
  dzbarDir_const_mul c hf (Cn.e j)

private theorem dz_pow_fn {n : ℕ} {f : Cn n → ℂ} (hf : Differentiable ℝ f)
    (p : ℕ) (j : Fin n) (z : Cn n) :
    dz j (fun w => f w ^ p) z = (p : ℂ) * f z ^ (p - 1) * dz j f z := by
  induction p with
  | zero => simp
  | succ d ih =>
    have hmul : (fun w => f w ^ (d + 1)) = fun w => f w ^ d * f w := by
      funext w; exact pow_succ (f w) d
    rw [hmul, dz_mul (diff_pow hf d).differentiableAt hf.differentiableAt j, ih]
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

private theorem dzbar_pow_fn {n : ℕ} {f : Cn n → ℂ} (hf : Differentiable ℝ f)
    (p : ℕ) (j : Fin n) (z : Cn n) :
    dzbar j (fun w => f w ^ p) z = (p : ℂ) * f z ^ (p - 1) * dzbar j f z := by
  induction p with
  | zero => simp
  | succ d ih =>
    have hmul : (fun w => f w ^ (d + 1)) = fun w => f w ^ d * f w := by
      funext w; exact pow_succ (f w) d
    rw [hmul, dzbar_mul (diff_pow hf d).differentiableAt hf.differentiableAt j, ih]
    cases d with
    | zero => simp
    | succ d' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

private theorem ofReal_im_eq (ζ : ℂ) :
    (ζ.im : ℂ) = -(Complex.I / 2) * (ζ - conj ζ) := by
  have h : ζ - conj ζ = 2 * Complex.I * (ζ.im : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [h]
  ring_nf
  simp [Complex.I_sq]

private theorem ofReal_re_eq (ζ : ℂ) :
    (ζ.re : ℂ) = (1 / 2 : ℂ) * (ζ + conj ζ) := by
  have h : ζ + conj ζ = 2 * (ζ.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [h]
  ring

private theorem mul_conj_pow_eq_norm_pow (ζ : ℂ) (d : ℕ) :
    ζ ^ d * conj ζ ^ d = ((‖ζ‖ ^ (2 * d) : ℝ) : ℂ) := by
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]

private theorem differentiable_imCoord1 :
    Differentiable ℝ (fun w : Cn 2 => ((w 1).im : ℂ)) := by
  have h : (fun w : Cn 2 => ((w 1).im : ℂ)) =
      fun w => -(Complex.I / 2) * (w 1 - conj (w 1)) := by
    funext w; exact ofReal_im_eq (w 1)
  rw [h]
  exact diff_const_mul _ (diff_sub (differentiable_coord 1) (differentiable_conj_coord 1))

private theorem dz_imCoord1_zero (z : Cn 2) :
    dz 0 (fun w : Cn 2 => ((w 1).im : ℂ)) z = 0 := by
  have h : (fun w : Cn 2 => ((w 1).im : ℂ)) =
      fun w => -(Complex.I / 2) * (w 1 - conj (w 1)) := by
    funext w; exact ofReal_im_eq (w 1)
  have hsub := diff_sub (differentiable_coord (n := 2) 1) (differentiable_conj_coord 1)
  rw [h, dz_const_mul_fn _ hsub.differentiableAt 0,
    dz_sub_fn (differentiable_coord 1).differentiableAt
      (differentiable_conj_coord 1).differentiableAt 0]
  simp

private theorem dzbar_imCoord1_zero (z : Cn 2) :
    dzbar 0 (fun w : Cn 2 => ((w 1).im : ℂ)) z = 0 := by
  have h : (fun w : Cn 2 => ((w 1).im : ℂ)) =
      fun w => -(Complex.I / 2) * (w 1 - conj (w 1)) := by
    funext w; exact ofReal_im_eq (w 1)
  have hsub := diff_sub (differentiable_coord (n := 2) 1) (differentiable_conj_coord 1)
  rw [h, dzbar_const_mul_fn _ hsub.differentiableAt 0,
    dzbar_sub_fn (differentiable_coord 1).differentiableAt
      (differentiable_conj_coord 1).differentiableAt 0]
  simp

private theorem dz_imCoord1_one (z : Cn 2) :
    dz 1 (fun w : Cn 2 => ((w 1).im : ℂ)) z = -(Complex.I / 2) := by
  have h : (fun w : Cn 2 => ((w 1).im : ℂ)) =
      fun w => -(Complex.I / 2) * (w 1 - conj (w 1)) := by
    funext w; exact ofReal_im_eq (w 1)
  have hsub := diff_sub (differentiable_coord (n := 2) 1) (differentiable_conj_coord 1)
  rw [h, dz_const_mul_fn _ hsub.differentiableAt 1,
    dz_sub_fn (differentiable_coord 1).differentiableAt
      (differentiable_conj_coord 1).differentiableAt 1]
  simp

private theorem dzbar_imCoord1_one (z : Cn 2) :
    dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ)) z = Complex.I / 2 := by
  have h : (fun w : Cn 2 => ((w 1).im : ℂ)) =
      fun w => -(Complex.I / 2) * (w 1 - conj (w 1)) := by
    funext w; exact ofReal_im_eq (w 1)
  have hsub := diff_sub (differentiable_coord (n := 2) 1) (differentiable_conj_coord 1)
  rw [h, dzbar_const_mul_fn _ hsub.differentiableAt 1,
    dzbar_sub_fn (differentiable_coord 1).differentiableAt
      (differentiable_conj_coord 1).differentiableAt 1]
  simp

private theorem imPow1_derivs (l : ℕ) :
    let A : Cn 2 → ℂ := fun w => ((w 1).im : ℂ) ^ l
    Differentiable ℝ A ∧
    Differentiable ℝ (dzbar 1 A) ∧
    (∀ z, dz 0 A z = 0) ∧
    (∀ z, dzbar 0 A z = 0) ∧
    (∀ z, dz 1 A z = -(Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1)) ∧
    (∀ z, dzbar 1 A z = (Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1)) ∧
    (∀ z, dz 0 (dzbar 1 A) z = 0) ∧
    (∀ z, dz 1 (dzbar 1 A) z =
      (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) * ((z 1).im : ℂ) ^ (l - 2)) := by
  dsimp only
  have hA : Differentiable ℝ (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) :=
    diff_pow differentiable_imCoord1 l
  have hdz0 : ∀ z : Cn 2, dz 0 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) z = 0 := by
    intro z
    rw [dz_pow_fn differentiable_imCoord1 l 0 z, dz_imCoord1_zero z, mul_zero]
  have hdzbar0 : ∀ z : Cn 2, dzbar 0 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) z = 0 := by
    intro z
    rw [dzbar_pow_fn differentiable_imCoord1 l 0 z, dzbar_imCoord1_zero z, mul_zero]
  have hdz1 : ∀ z : Cn 2,
      dz 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) z =
        -(Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1) := by
    intro z
    rw [dz_pow_fn differentiable_imCoord1 l 1 z, dz_imCoord1_one z]
    ring
  have hdzbar1 : ∀ z : Cn 2,
      dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) z =
        (Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1) := by
    intro z
    rw [dzbar_pow_fn differentiable_imCoord1 l 1 z, dzbar_imCoord1_one z]
    ring
  have hdzbar1_eq : dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l) =
      fun w => ((Complex.I / 2) * (l : ℂ)) * ((w 1).im : ℂ) ^ (l - 1) := by
    funext z
    exact hdzbar1 z
  have hp_sub : Differentiable ℝ (fun w : Cn 2 => ((w 1).im : ℂ) ^ (l - 1)) :=
    diff_pow differentiable_imCoord1 (l - 1)
  have hAbar : Differentiable ℝ (dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l)) := by
    rw [hdzbar1_eq]
    exact diff_const_mul _ hp_sub
  have h01 : ∀ z : Cn 2, dz 0 (dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l)) z = 0 := by
    intro z
    rw [hdzbar1_eq, dz_const_mul_fn _ hp_sub.differentiableAt 0,
      dz_pow_fn differentiable_imCoord1 (l - 1) 0 z, dz_imCoord1_zero z]
    ring
  have h11 : ∀ z : Cn 2, dz 1 (dzbar 1 (fun w : Cn 2 => ((w 1).im : ℂ) ^ l)) z =
      (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) * ((z 1).im : ℂ) ^ (l - 2) := by
    intro z
    rw [hdzbar1_eq, dz_const_mul_fn _ hp_sub.differentiableAt 1,
      dz_pow_fn differentiable_imCoord1 (l - 1) 1 z, dz_imCoord1_one z]
    have hsub : l - 1 - 1 = l - 2 := rfl
    rw [hsub]
    ring_nf
    simp only [Complex.I_sq]
    ring
  exact ⟨hA, hAbar, hdz0, hdzbar0, hdz1, hdzbar1, h01, h11⟩

private theorem complexHessian_det_separated (r : Cn 2 → ℝ) {A B : Cn 2 → ℂ}
    (hr : ∀ w : Cn 2, cplx r w = A w * B w)
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hAbar : Differentiable ℝ (dzbar 1 A)) (hBbar : Differentiable ℝ (dzbar 0 B))
    (hA0 : ∀ w, dz 0 A w = 0) (hAbar0 : ∀ w, dzbar 0 A w = 0)
    (hA01 : ∀ w, dz 0 (dzbar 1 A) w = 0)
    (hB1 : ∀ w, dz 1 B w = 0) (hBbar1 : ∀ w, dzbar 1 B w = 0)
    (hB10 : ∀ w, dz 1 (dzbar 0 B) w = 0) (z : Cn 2) :
    (DF78.complexHessian r z).det =
      (A z * dz 1 (dzbar 1 A) z) * (B z * dz 0 (dzbar 0 B) z) -
        (dzbar 1 A z * dz 1 A z) * (dz 0 B z * dzbar 0 B z) := by
  have hcplx : cplx r = fun w => A w * B w := funext hr
  have hbar0 : dzbar 0 (cplx r) = fun w => A w * dzbar 0 B w := by
    funext w
    rw [hcplx, dzbar_mul hA.differentiableAt hB.differentiableAt 0, hAbar0 w, zero_mul, zero_add]
  have hbar1 : dzbar 1 (cplx r) = fun w => dzbar 1 A w * B w := by
    funext w
    rw [hcplx, dzbar_mul hA.differentiableAt hB.differentiableAt 1, hBbar1 w, mul_zero, add_zero]
  have h00 : DF78.complexHessian r z 0 0 = A z * dz 0 (dzbar 0 B) z := by
    rw [DF78.complexHessian_apply, hbar0,
      dz_mul hA.differentiableAt hBbar.differentiableAt 0, hA0 z, zero_mul, zero_add]
  have h01 : DF78.complexHessian r z 0 1 = dzbar 1 A z * dz 0 B z := by
    rw [DF78.complexHessian_apply, hbar1,
      dz_mul hAbar.differentiableAt hB.differentiableAt 0, hA01 z, zero_mul, zero_add]
  have h10 : DF78.complexHessian r z 1 0 = dz 1 A z * dzbar 0 B z := by
    rw [DF78.complexHessian_apply, hbar0,
      dz_mul hA.differentiableAt hBbar.differentiableAt 1, hB10 z, mul_zero, add_zero]
  have h11 : DF78.complexHessian r z 1 1 = dz 1 (dzbar 1 A) z * B z := by
    rw [DF78.complexHessian_apply, hbar1,
      dz_mul hAbar.differentiableAt hB.differentiableAt 1, hB1 z, mul_zero, add_zero]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  ring

private theorem imPow1_quad_identities {l : ℕ} (hl : 1 ≤ l) (z : Cn 2) :
    let A : Cn 2 → ℂ := fun w => ((w 1).im : ℂ) ^ l
    dzbar 1 A z * dz 1 A z =
      (1 / 4 : ℂ) * (l : ℂ) ^ 2 * (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) ∧
    A z * dz 1 (dzbar 1 A) z =
      (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) * (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨_, _, _, _, hdz1, hdzbar1, _, h11⟩ := imPow1_derivs l
  constructor
  · rw [hdzbar1 z, hdz1 z]
    have hpow : ((z 1).im : ℂ) ^ (l - 1) * ((z 1).im : ℂ) ^ (l - 1) =
        (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
      rw [← pow_add, show (l - 1) + (l - 1) = 2 * l - 2 by omega, Complex.ofReal_pow]
    calc
      (Complex.I / 2 * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1)) *
          (-(Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1))
          = (-(Complex.I ^ 2) / 4) * (l : ℂ) ^ 2 *
              (((z 1).im : ℂ) ^ (l - 1) * ((z 1).im : ℂ) ^ (l - 1)) := by ring
      _ = (1 / 4 : ℂ) * (l : ℂ) ^ 2 * (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
          rw [hpow, Complex.I_sq]; ring
  · rw [h11 z]
    rcases eq_or_lt_of_le hl with rfl | hl2
    · simp
    · have hpow : ((z 1).im : ℂ) ^ l * ((z 1).im : ℂ) ^ (l - 2) =
          (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
        rw [← pow_add, show l + (l - 2) = 2 * l - 2 by omega, Complex.ofReal_pow]
      calc
        ((z 1).im : ℂ) ^ l *
            ((1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) * ((z 1).im : ℂ) ^ (l - 2))
            = (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) *
                (((z 1).im : ℂ) ^ l * ((z 1).im : ℂ) ^ (l - 2)) := by ring
        _ = (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) *
              (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by rw [hpow]

private theorem reMonomial0_derivs (a : ℂ) (m : ℕ) :
    let B : Cn 2 → ℂ := fun w => ((a * (w 0) ^ m).re : ℂ)
    Differentiable ℝ B ∧
    Differentiable ℝ (dzbar 0 B) ∧
    (∀ z, dz 1 B z = 0) ∧
    (∀ z, dzbar 1 B z = 0) ∧
    (∀ z, dz 0 B z = (1 / 2 : ℂ) * a * (m : ℂ) * (z 0) ^ (m - 1)) ∧
    (∀ z, dzbar 0 B z = (1 / 2 : ℂ) * conj a * (m : ℂ) * conj (z 0) ^ (m - 1)) ∧
    (∀ z, dz 1 (dzbar 0 B) z = 0) ∧
    (∀ z, dz 0 (dzbar 0 B) z = 0) := by
  dsimp only
  have hB_eq : (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) =
      fun w => (1 / 2 : ℂ) * (a * (w 0) ^ m + conj a * conj (w 0) ^ m) := by
    funext w
    rw [ofReal_re_eq]
    simp [map_mul, map_pow]
  have hp0 : Differentiable ℝ (fun w : Cn 2 => (w 0) ^ m) :=
    diff_pow (differentiable_coord 0) m
  have hpc0 : Differentiable ℝ (fun w : Cn 2 => conj (w 0) ^ m) :=
    diff_pow (differentiable_conj_coord 0) m
  have hd1 : Differentiable ℝ (fun w : Cn 2 => a * (w 0) ^ m) :=
    diff_const_mul a hp0
  have hd2 : Differentiable ℝ (fun w : Cn 2 => conj a * conj (w 0) ^ m) :=
    diff_const_mul (conj a) hpc0
  have hsum : Differentiable ℝ (fun w : Cn 2 => a * (w 0) ^ m + conj a * conj (w 0) ^ m) :=
    diff_add hd1 hd2
  have hB : Differentiable ℝ (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) := by
    rw [hB_eq]
    exact diff_const_mul _ hsum
  have hdz1 : ∀ z : Cn 2, dz 1 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z = 0 := by
    intro z
    rw [hB_eq, dz_const_mul_fn _ hsum.differentiableAt 1,
      dz_add_fn hd1.differentiableAt hd2.differentiableAt 1,
      dz_const_mul_fn _ hp0.differentiableAt 1,
      dz_const_mul_fn _ hpc0.differentiableAt 1,
      dz_pow_fn (differentiable_coord 0) m 1 z,
      dz_pow_fn (differentiable_conj_coord 0) m 1 z]
    simp
  have hdzbar1 : ∀ z : Cn 2, dzbar 1 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z = 0 := by
    intro z
    rw [hB_eq, dzbar_const_mul_fn _ hsum.differentiableAt 1,
      dzbar_add_fn hd1.differentiableAt hd2.differentiableAt 1,
      dzbar_const_mul_fn _ hp0.differentiableAt 1,
      dzbar_const_mul_fn _ hpc0.differentiableAt 1,
      dzbar_pow_fn (differentiable_coord 0) m 1 z,
      dzbar_pow_fn (differentiable_conj_coord 0) m 1 z]
    simp
  have hdz0 : ∀ z : Cn 2,
      dz 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z =
        (1 / 2 : ℂ) * a * (m : ℂ) * (z 0) ^ (m - 1) := by
    intro z
    rw [hB_eq, dz_const_mul_fn _ hsum.differentiableAt 0,
      dz_add_fn hd1.differentiableAt hd2.differentiableAt 0,
      dz_const_mul_fn _ hp0.differentiableAt 0,
      dz_const_mul_fn _ hpc0.differentiableAt 0,
      dz_pow_fn (differentiable_coord 0) m 0 z,
      dz_pow_fn (differentiable_conj_coord 0) m 0 z]
    simp
    ring
  have hdzbar0 : ∀ z : Cn 2,
      dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z =
        (1 / 2 : ℂ) * conj a * (m : ℂ) * conj (z 0) ^ (m - 1) := by
    intro z
    rw [hB_eq, dzbar_const_mul_fn _ hsum.differentiableAt 0,
      dzbar_add_fn hd1.differentiableAt hd2.differentiableAt 0,
      dzbar_const_mul_fn _ hp0.differentiableAt 0,
      dzbar_const_mul_fn _ hpc0.differentiableAt 0,
      dzbar_pow_fn (differentiable_coord 0) m 0 z,
      dzbar_pow_fn (differentiable_conj_coord 0) m 0 z]
    simp
    ring
  have hdzbar0_eq : dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) =
      fun w => ((1 / 2 : ℂ) * conj a * (m : ℂ)) * conj (w 0) ^ (m - 1) := by
    funext z; exact hdzbar0 z
  have hpc_sub : Differentiable ℝ (fun w : Cn 2 => conj (w 0) ^ (m - 1)) :=
    diff_pow (differentiable_conj_coord 0) (m - 1)
  have hBbar : Differentiable ℝ (dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ))) := by
    rw [hdzbar0_eq]
    exact diff_const_mul _ hpc_sub
  have h10 : ∀ z : Cn 2,
      dz 1 (dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ))) z = 0 := by
    intro z
    rw [hdzbar0_eq, dz_const_mul_fn _ hpc_sub.differentiableAt 1,
      dz_pow_fn (differentiable_conj_coord 0) (m - 1) 1 z]
    simp
  have h00 : ∀ z : Cn 2,
      dz 0 (dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ))) z = 0 := by
    intro z
    rw [hdzbar0_eq, dz_const_mul_fn _ hpc_sub.differentiableAt 0,
      dz_pow_fn (differentiable_conj_coord 0) (m - 1) 0 z]
    simp
  exact ⟨hB, hBbar, hdz1, hdzbar1, hdz0, hdzbar0, h10, h00⟩

private theorem normEven0_derivs (c : ℝ) (k : ℕ) :
    let B : Cn 2 → ℂ := fun w => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)
    Differentiable ℝ B ∧
    Differentiable ℝ (dzbar 0 B) ∧
    (∀ z, dz 1 B z = 0) ∧
    (∀ z, dzbar 1 B z = 0) ∧
    (∀ z, dz 0 B z = (c : ℂ) * (k : ℂ) * (z 0) ^ (k - 1) * conj (z 0) ^ k) ∧
    (∀ z, dzbar 0 B z = (c : ℂ) * (k : ℂ) * (z 0) ^ k * conj (z 0) ^ (k - 1)) ∧
    (∀ z, dz 1 (dzbar 0 B) z = 0) ∧
    (∀ z, dz 0 (dzbar 0 B) z =
      (c : ℂ) * (k : ℂ) ^ 2 * (z 0) ^ (k - 1) * conj (z 0) ^ (k - 1)) := by
  dsimp only
  have hp1 : Differentiable ℝ (fun w : Cn 2 => (w 0) ^ k) :=
    diff_pow (differentiable_coord 0) k
  have hp2 : Differentiable ℝ (fun w : Cn 2 => conj (w 0) ^ k) :=
    diff_pow (differentiable_conj_coord 0) k
  have hprod : Differentiable ℝ (fun w : Cn 2 => (w 0) ^ k * conj (w 0) ^ k) :=
    diff_mul hp1 hp2
  have hB : Differentiable ℝ (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) :=
    diff_const_mul _ hprod
  have hdz1 : ∀ z : Cn 2,
      dz 1 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z = 0 := by
    intro z
    rw [dz_const_mul_fn _ hprod.differentiableAt 1,
      dz_mul hp1.differentiableAt hp2.differentiableAt 1,
      dz_pow_fn (differentiable_coord 0) k 1 z,
      dz_pow_fn (differentiable_conj_coord 0) k 1 z]
    simp
  have hdzbar1 : ∀ z : Cn 2,
      dzbar 1 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z = 0 := by
    intro z
    rw [dzbar_const_mul_fn _ hprod.differentiableAt 1,
      dzbar_mul hp1.differentiableAt hp2.differentiableAt 1,
      dzbar_pow_fn (differentiable_coord 0) k 1 z,
      dzbar_pow_fn (differentiable_conj_coord 0) k 1 z]
    simp
  have hdz0 : ∀ z : Cn 2,
      dz 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z =
        (c : ℂ) * (k : ℂ) * (z 0) ^ (k - 1) * conj (z 0) ^ k := by
    intro z
    rw [dz_const_mul_fn _ hprod.differentiableAt 0,
      dz_mul hp1.differentiableAt hp2.differentiableAt 0,
      dz_pow_fn (differentiable_coord 0) k 0 z,
      dz_pow_fn (differentiable_conj_coord 0) k 0 z]
    simp
    ring
  have hdzbar0 : ∀ z : Cn 2,
      dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z =
        (c : ℂ) * (k : ℂ) * (z 0) ^ k * conj (z 0) ^ (k - 1) := by
    intro z
    rw [dzbar_const_mul_fn _ hprod.differentiableAt 0,
      dzbar_mul hp1.differentiableAt hp2.differentiableAt 0,
      dzbar_pow_fn (differentiable_coord 0) k 0 z,
      dzbar_pow_fn (differentiable_conj_coord 0) k 0 z]
    simp
    ring
  have hdzbar0_eq : dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) =
      fun w => ((c : ℂ) * (k : ℂ)) * ((w 0) ^ k * conj (w 0) ^ (k - 1)) := by
    funext z; rw [hdzbar0 z]; ring
  have hp2' : Differentiable ℝ (fun w : Cn 2 => conj (w 0) ^ (k - 1)) :=
    diff_pow (differentiable_conj_coord 0) (k - 1)
  have hprod' : Differentiable ℝ (fun w : Cn 2 => (w 0) ^ k * conj (w 0) ^ (k - 1)) :=
    diff_mul hp1 hp2'
  have hBbar :
      Differentiable ℝ (dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k))) := by
    rw [hdzbar0_eq]
    exact diff_const_mul _ hprod'
  have h10 : ∀ z : Cn 2,
      dz 1 (dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k))) z = 0 := by
    intro z
    rw [hdzbar0_eq, dz_const_mul_fn _ hprod'.differentiableAt 1,
      dz_mul hp1.differentiableAt hp2'.differentiableAt 1,
      dz_pow_fn (differentiable_coord 0) k 1 z,
      dz_pow_fn (differentiable_conj_coord 0) (k - 1) 1 z]
    simp
  have h00 : ∀ z : Cn 2,
      dz 0 (dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k))) z =
        (c : ℂ) * (k : ℂ) ^ 2 * (z 0) ^ (k - 1) * conj (z 0) ^ (k - 1) := by
    intro z
    rw [hdzbar0_eq, dz_const_mul_fn _ hprod'.differentiableAt 0,
      dz_mul hp1.differentiableAt hp2'.differentiableAt 0,
      dz_pow_fn (differentiable_coord 0) k 0 z,
      dz_pow_fn (differentiable_conj_coord 0) (k - 1) 0 z]
    simp
    ring
  exact ⟨hB, hBbar, hdz1, hdzbar1, hdz0, hdzbar0, h10, h00⟩

private theorem even_pow_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    0 < x ^ (2 * d - 2) := by
  have heq : 2 * d - 2 = 2 * (d - 1) := by omega
  rw [heq, pow_mul']
  exact sq_pos_of_ne_zero (pow_ne_zero (d - 1) hx)

/-- [c84:aux:W3-hessians] Complex Hessian determinants of `F(ζ, θ) = (Im θ)^l Re(a ζ^m)` and (for `m` even) `G(ζ, θ) = c (Im θ)^l |ζ|^m` on `ℂ²`, negativity where `Im θ ≠ 0` and `ζ ≠ 0`, and non-plurisubharmonicity on `ℂ²`. -/
theorem hessianDets {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {a : ℂ} (ha : a ≠ 0) {c : ℝ} (hc : 0 < c) :
    let F : Cn 2 → ℝ := fun z => (z 1).im ^ l * (a * (z 0) ^ m).re
    let G : Cn 2 → ℝ := fun z => c * (z 1).im ^ l * ‖z 0‖ ^ m
    ((∀ z : Cn 2,
        (DF78.complexHessian F z).det =
          ((-(1 / 16 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 * ‖a‖ ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ)) ∧
      (∀ z : Cn 2, (z 1).im ≠ 0 → z 0 ≠ 0 → ((DF78.complexHessian F z).det).re < 0) ∧
      ¬ IsPshOn Set.univ F) ∧
    (Even m →
      (∀ z : Cn 2,
        (DF78.complexHessian G z).det =
          ((-(1 / 16 : ℝ) * c ^ 2 * (l : ℝ) * (m : ℝ) ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ)) ∧
      (∀ z : Cn 2, (z 1).im ≠ 0 → z 0 ≠ 0 → ((DF78.complexHessian G z).det).re < 0) ∧
      ¬ IsPshOn Set.univ G) := by
  dsimp only
  let F : Cn 2 → ℝ := fun z => (z 1).im ^ l * (a * (z 0) ^ m).re
  let G : Cn 2 → ℝ := fun z => c * (z 1).im ^ l * ‖z 0‖ ^ m
  let yl : Cn 2 → ℂ := fun z => ((z 1).im : ℂ) ^ l
  -- Step 1: Wirtinger derivatives of y = Im θ and y^l on ℂ².
  have step1 : ∀ z : Cn 2,
      dz 1 yl z = -(Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1) ∧
      dzbar 1 yl z = (Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1) ∧
      dz 1 (dzbar 1 yl) z =
        (1 / 4 : ℂ) * (l : ℂ) * ((l - 1 : ℕ) : ℂ) * ((z 1).im : ℂ) ^ (l - 2) := by
    obtain ⟨_, _, _, _, hdz1, hdzbar1, _, h11⟩ := imPow1_derivs l
    exact fun z => ⟨hdz1 z, hdzbar1 z, h11 z⟩
  -- Step 2: Determinant and negativity of complexHessian F.
  have step2 :
      (∀ z : Cn 2,
        (DF78.complexHessian F z).det =
          ((-(1 / 16 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 * ‖a‖ ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ)) ∧
      (∀ z : Cn 2, (z 1).im ≠ 0 → z 0 ≠ 0 → ((DF78.complexHessian F z).det).re < 0) := by
    have hdetF : ∀ z : Cn 2,
        (DF78.complexHessian F z).det =
          ((-(1 / 16 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 * ‖a‖ ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
      obtain ⟨hA, hAbar, hA0, hAbar0, _, _, hA01, _⟩ := imPow1_derivs l
      obtain ⟨hB, hBbar, hB1, hBbar1, hBdz0, hBdzbar0, hB10, hB00⟩ := reMonomial0_derivs a m
      have hF_cplx : ∀ w : Cn 2, cplx F w = yl w * ((a * (w 0) ^ m).re : ℂ) := by
        intro w
        simp only [F, yl, cplx, Complex.ofReal_mul, Complex.ofReal_pow]
      intro z
      have hsep := complexHessian_det_separated F hF_cplx
        hA hB hAbar hBbar hA0 hAbar0 hA01 hB1 hBbar1 hB10 z
      have hAq : dzbar 1 yl z * dz 1 yl z =
          (1 / 4 : ℂ) * (l : ℂ) ^ 2 * (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
        rw [(step1 z).2.1, (step1 z).1]
        have hpow : ((z 1).im : ℂ) ^ (l - 1) * ((z 1).im : ℂ) ^ (l - 1) =
            (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
          rw [← pow_add, show (l - 1) + (l - 1) = 2 * l - 2 by omega, Complex.ofReal_pow]
        calc
          (Complex.I / 2 * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1)) *
              (-(Complex.I / 2) * (l : ℂ) * ((z 1).im : ℂ) ^ (l - 1))
              = (-(Complex.I ^ 2) / 4) * (l : ℂ) ^ 2 *
                  (((z 1).im : ℂ) ^ (l - 1) * ((z 1).im : ℂ) ^ (l - 1)) := by ring
          _ = (1 / 4 : ℂ) * (l : ℂ) ^ 2 * (((z 1).im ^ (2 * l - 2) : ℝ) : ℂ) := by
              rw [hpow, Complex.I_sq]; ring
      have hBq : dz 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z *
            dzbar 0 (fun w : Cn 2 => ((a * (w 0) ^ m).re : ℂ)) z =
          (1 / 4 : ℂ) * (m : ℂ) ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ) *
            ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
        rw [hBdz0 z, hBdzbar0 z]
        have ha_norm : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hz_norm : (z 0) ^ (m - 1) * conj (z 0) ^ (m - 1) =
            ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
          rw [mul_conj_pow_eq_norm_pow, show 2 * (m - 1) = 2 * m - 2 by omega]
        calc
          ((1 / 2 : ℂ) * a * (m : ℂ) * (z 0) ^ (m - 1)) *
              ((1 / 2 : ℂ) * conj a * (m : ℂ) * conj (z 0) ^ (m - 1))
              = (1 / 4 : ℂ) * (m : ℂ) ^ 2 * (a * conj a) *
                  ((z 0) ^ (m - 1) * conj (z 0) ^ (m - 1)) := by ring
          _ = (1 / 4 : ℂ) * (m : ℂ) ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ) *
                ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by rw [ha_norm, hz_norm]
      rw [hsep, hB00 z, mul_zero, mul_zero, zero_sub, hAq, hBq]
      push_cast
      ring
    refine ⟨hdetF, fun z hy hz => ?_⟩
    rw [hdetF z, Complex.ofReal_re]
    have hprod_pos : 0 < (1 / 16 : ℝ) * (m : ℝ) ^ 2 * (l : ℝ) ^ 2 * ‖a‖ ^ 2 *
        (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))))
        (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)))
        (even_pow_pos_of_ne_zero hy hl))
        (even_pow_pos_of_ne_zero (norm_ne_zero_iff.mpr hz) hm)
    linarith
  -- Step 3: Determinant and negativity of complexHessian G for Even m.
  have step3 : Even m →
      (∀ z : Cn 2,
        (DF78.complexHessian G z).det =
          ((-(1 / 16 : ℝ) * c ^ 2 * (l : ℝ) * (m : ℝ) ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ)) ∧
      (∀ z : Cn 2, (z 1).im ≠ 0 → z 0 ≠ 0 → ((DF78.complexHessian G z).det).re < 0) := by
    intro hm_even
    obtain ⟨k, hk_add⟩ := hm_even
    have hk : m = 2 * k := by omega
    have hdetG : ∀ z : Cn 2,
        (DF78.complexHessian G z).det =
          ((-(1 / 16 : ℝ) * c ^ 2 * (l : ℝ) * (m : ℝ) ^ 2 *
            (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
      obtain ⟨hA, hAbar, hA0, hAbar0, _, _, hA01, _⟩ := imPow1_derivs l
      obtain ⟨hB, hBbar, hB1, hBbar1, hBdz0, hBdzbar0, hB10, hB00⟩ := normEven0_derivs c k
      have hG_cplx : ∀ w : Cn 2,
          cplx G w = yl w * ((c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) := by
        intro w
        have hnorm : (‖w 0‖ : ℂ) ^ m = (w 0) ^ k * conj (w 0) ^ k := by
          rw [← Complex.ofReal_pow, hk, (mul_conj_pow_eq_norm_pow (w 0) k).symm]
        simp only [G, yl, cplx, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [hnorm]
        ring
      intro z
      have hsep := complexHessian_det_separated G hG_cplx
        hA hB hAbar hBbar hA0 hAbar0 hA01 hB1 hBbar1 hB10 z
      obtain ⟨hAq1, hAq2⟩ := imPow1_quad_identities hl z
      have hz_pow : (z 0) ^ (2 * k - 1) * conj (z 0) ^ (2 * k - 1) =
          ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
        rw [mul_conj_pow_eq_norm_pow, show 2 * (2 * k - 1) = 2 * m - 2 by omega]
      have hBq1 : ((c : ℂ) * ((z 0) ^ k * conj (z 0) ^ k)) *
            dz 0 (dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k))) z =
          (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
        rw [hB00 z]
        have hp : (z 0) ^ k * (z 0) ^ (k - 1) = (z 0) ^ (2 * k - 1) := by
          rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
        have hpc : conj (z 0) ^ k * conj (z 0) ^ (k - 1) = conj (z 0) ^ (2 * k - 1) := by
          rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
        calc
          ((c : ℂ) * ((z 0) ^ k * conj (z 0) ^ k)) *
              ((c : ℂ) * (k : ℂ) ^ 2 * (z 0) ^ (k - 1) * conj (z 0) ^ (k - 1))
              = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((z 0) ^ k * (z 0) ^ (k - 1)) *
                  (conj (z 0) ^ k * conj (z 0) ^ (k - 1)) := by ring
          _ = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 *
                ((z 0) ^ (2 * k - 1) * conj (z 0) ^ (2 * k - 1)) := by
                rw [hp, hpc]; ring
          _ = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by rw [hz_pow]
      have hBq2 : dz 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z *
            dzbar 0 (fun w : Cn 2 => (c : ℂ) * ((w 0) ^ k * conj (w 0) ^ k)) z =
          (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by
        rw [hBdz0 z, hBdzbar0 z]
        have hp : (z 0) ^ (k - 1) * (z 0) ^ k = (z 0) ^ (2 * k - 1) := by
          rw [← pow_add, show (k - 1) + k = 2 * k - 1 by omega]
        have hpc : conj (z 0) ^ k * conj (z 0) ^ (k - 1) = conj (z 0) ^ (2 * k - 1) := by
          rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
        calc
          ((c : ℂ) * (k : ℂ) * (z 0) ^ (k - 1) * conj (z 0) ^ k) *
              ((c : ℂ) * (k : ℂ) * (z 0) ^ k * conj (z 0) ^ (k - 1))
              = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((z 0) ^ (k - 1) * (z 0) ^ k) *
                  (conj (z 0) ^ k * conj (z 0) ^ (k - 1)) := by ring
          _ = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 *
                ((z 0) ^ (2 * k - 1) * conj (z 0) ^ (2 * k - 1)) := by
                rw [hp, hpc]; ring
          _ = (c : ℂ) ^ 2 * (k : ℂ) ^ 2 * ((‖z 0‖ ^ (2 * m - 2) : ℝ) : ℂ) := by rw [hz_pow]
      have hl_cast : ((l - 1 : ℕ) : ℂ) = (l : ℂ) - 1 := by
        rw [Nat.cast_sub hl, Nat.cast_one]
      have hm_cast : (m : ℝ) = 2 * (k : ℝ) := by
        exact_mod_cast hk
      rw [hsep, hAq1, hAq2, hBq1, hBq2, hl_cast]
      push_cast [hm_cast]
      ring
    refine ⟨hdetG, fun z hy hz => ?_⟩
    rw [hdetG z, Complex.ofReal_re]
    have hprod_pos : 0 < (1 / 16 : ℝ) * c ^ 2 * (l : ℝ) * (m : ℝ) ^ 2 *
        (z 1).im ^ (2 * l - 2) * ‖z 0‖ ^ (2 * m - 2) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_pos hc))
        (Nat.cast_pos.mpr (by omega)))
        (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))))
        (even_pow_pos_of_ne_zero hy hl))
        (even_pow_pos_of_ne_zero (norm_ne_zero_iff.mpr hz) hm)
    linarith
  -- Step 4: Non-plurisubharmonicity from negative complex Hessian determinant at (1, i).
  have step4 : ¬ IsPshOn Set.univ F ∧ (Even m → ¬ IsPshOn Set.univ G) := by
    let z₀ : Cn 2 := Cn.mk ![1, Complex.I]
    have hy₀ : (z₀ 1).im ≠ 0 := by simp [z₀]
    have hz₀ : z₀ 0 ≠ 0 := by simp [z₀]
    exact ⟨Cited.pshHessian_not_isPshOn_univ_of_det_re_lt_zero (step2.2 z₀ hy₀ hz₀),
      fun hm_even =>
        Cited.pshHessian_not_isPshOn_univ_of_det_re_lt_zero ((step3 hm_even).2 z₀ hy₀ hz₀)⟩
  exact ⟨⟨step2.1, step2.2, step4.1⟩,
    fun hm_even => ⟨(step3 hm_even).1, (step3 hm_even).2, step4.2 hm_even⟩⟩

end Catlin.C84.W3

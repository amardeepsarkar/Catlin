import Catlin.Core.Wirtinger
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-normalize-order] Rescaling `z_m = c^{-1/2} w_m` before shearing `w_m = u_m - c^{-1/2} S(z)` eliminates mixed terms in `Q(z) = c ‖z_m‖² + 2 Re(S(z) z̄_m)`, whereas the printed one-step substitution `z_m = c^{-1/2}(u_m - S(z))` of (7.10) retains `2(c^{-1/2} - 1) Re(S ū_m)`. -/
theorem normalizeOrder {n : ℕ} {c : ℝ} (hc : 0 < c) (m : Fin n)
    (J : Finset (Fin n)) (hm : m ∉ J) (σ : Fin n → ℂ) :
    let S : Cn n → ℂ := fun z => ∑ l ∈ J, σ l * z l
    let Q : Cn n → ℝ := fun z => c * ‖z m‖ ^ 2 + 2 * (S z * conj (z m)).re
    let scaleMap : Cn n → Cn n := fun w =>
      Cn.mk fun k => if k = m then (Real.rpow c (-(1 / 2 : ℝ)) : ℂ) * w m else w k
    let shearMap : Cn n → Cn n := fun u =>
      Cn.mk fun k => if k = m then u m - (Real.rpow c (-(1 / 2 : ℝ)) : ℂ) * S u else u k
    let sub1 : Cn n → Cn n := fun u =>
      Cn.mk fun k =>
        if k = m then
          (Real.rpow c (-(1 / 2 : ℝ)) : ℂ) * u m - ((c⁻¹ : ℝ) : ℂ) * S u
        else u k
    let sub2 : Cn n → Cn n := fun u =>
      Cn.mk fun k =>
        if k = m then (Real.rpow c (-(1 / 2 : ℝ)) : ℂ) * (u m - S u) else u k
    (scaleMap ∘ shearMap = sub1 ∧
      (∀ u : Cn n, Q (sub1 u) = ‖u m‖ ^ 2 - c⁻¹ * ‖S u‖ ^ 2) ∧
      (∀ l : Fin n, l ≠ m → ∀ u : Cn n,
        dz m (dzbar l (cplx (Q ∘ sub1))) u = 0 ∧
        dz l (dzbar m (cplx (Q ∘ sub1))) u = 0)) ∧
    ((∀ u : Cn n,
        Q (sub2 u) =
          ‖u m‖ ^ 2 +
            2 * (Real.rpow c (-(1 / 2 : ℝ)) - 1) * (S u * conj (u m)).re +
            (1 - 2 * Real.rpow c (-(1 / 2 : ℝ))) * ‖S u‖ ^ 2) ∧
      (c ≠ 1 → S ≠ 0 →
        (fun u : Cn n =>
          2 * (Real.rpow c (-(1 / 2 : ℝ)) - 1) * (S u * conj (u m)).re) ≠ 0)) := by
  intro S Q scaleMap shearMap sub1 sub2
  let r : ℝ := Real.rpow c (-(1 / 2 : ℝ))
  have hr_mul : r * r = c⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_add hc]
    norm_num
    exact Real.rpow_neg_one c
  have hr_sq : r ^ 2 = c⁻¹ := by
    rw [sq, hr_mul]
  have hc_r_sq : c * r ^ 2 = 1 := by
    rw [hr_sq, mul_inv_cancel₀ hc.ne']
  have hrrC : (r : ℂ) * (r : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hr_mul
  have hS_upd : ∀ (u : Cn n) (y : ℂ),
      S (Cn.mk fun k => if k = m then y else u k) = S u := by
    intro u y
    dsimp [S]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    simp [hlm]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := by
    intro z
    have hmc : z * conj z = (Complex.normSq z : ℂ) := Complex.mul_conj z
    rw [hmc, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_sub_sq : ∀ a b : ℂ,
      ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (b * conj a).re + ‖b‖ ^ 2 := by
    intro a b
    rw [hnorm_sq (a - b), hnorm_sq a, hnorm_sq b]
    have hconj_symm : (a * conj b).re = (b * conj a).re := by
      calc
        (a * conj b).re = (conj (a * conj b)).re := (Complex.conj_re _).symm
        _ = (b * conj a).re := by simp [map_mul, mul_comm]
    have hexp : (a - b) * conj (a - b) =
        a * conj a - a * conj b - b * conj a + b * conj b := by
      simp only [map_sub]
      ring
    rw [hexp]
    simp only [Complex.add_re, Complex.sub_re]
    linarith [hconj_symm]
  have hnorm_smul_real : ∀ (a : ℝ) (z : ℂ), ‖(a : ℂ) * z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
    intro a z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hstep1 :
      scaleMap ∘ shearMap = sub1 ∧
        (∀ u : Cn n, Q (sub1 u) = ‖u m‖ ^ 2 - c⁻¹ * ‖S u‖ ^ 2) ∧
        (∀ l : Fin n, l ≠ m → ∀ u : Cn n,
          dz m (dzbar l (cplx (Q ∘ sub1))) u = 0 ∧
          dz l (dzbar m (cplx (Q ∘ sub1))) u = 0) := by
    have hcomp : scaleMap ∘ shearMap = sub1 := by
      funext u
      apply Cn.ext
      intro k
      by_cases hk : k = m
      · subst hk
        simp only [Function.comp_apply, scaleMap, shearMap, sub1, Cn.mk_apply, ↓reduceIte]
        calc
          (r : ℂ) * (u k - (r : ℂ) * S u)
              = (r : ℂ) * u k - ((r : ℂ) * (r : ℂ)) * S u := by ring
          _ = (r : ℂ) * u k - ((c⁻¹ : ℝ) : ℂ) * S u := by rw [hrrC]
      · simp only [Function.comp_apply, scaleMap, shearMap, sub1, Cn.mk_apply, hk, ↓reduceIte]
    have heval : ∀ u : Cn n, Q (sub1 u) = ‖u m‖ ^ 2 - c⁻¹ * ‖S u‖ ^ 2 := by
      intro u
      let S_tilde : ℂ := (r : ℂ) * S u
      have hS1 : S (sub1 u) = S u := hS_upd u _
      have hsub1_m : sub1 u m = (r : ℂ) * (u m - S_tilde) := by
        simp only [sub1, ↓reduceIte, S_tilde]
        calc
          (r : ℂ) * u m - ((c⁻¹ : ℝ) : ℂ) * S u
              = (r : ℂ) * u m - ((r : ℂ) * (r : ℂ)) * S u := by rw [hrrC]
          _ = (r : ℂ) * (u m - (r : ℂ) * S u) := by ring
      have hquad : c * ‖sub1 u m‖ ^ 2 =
          ‖u m‖ ^ 2 - 2 * (S_tilde * conj (u m)).re + ‖S_tilde‖ ^ 2 := by
        rw [hsub1_m, hnorm_smul_real, ← mul_assoc, hc_r_sq, one_mul, hnorm_sub_sq]
      have hcross : 2 * (S (sub1 u) * conj (sub1 u m)).re =
          2 * (S_tilde * conj (u m)).re - 2 * ‖S_tilde‖ ^ 2 := by
        rw [hS1, hsub1_m]
        have hmul : S u * conj ((r : ℂ) * (u m - S_tilde)) =
            S_tilde * conj (u m) - S_tilde * conj S_tilde := by
          simp only [map_mul, map_sub, Complex.conj_ofReal, S_tilde]
          ring
        rw [hmul, Complex.sub_re, ← hnorm_sq S_tilde]
        ring
      have hStilde_norm : ‖S_tilde‖ ^ 2 = c⁻¹ * ‖S u‖ ^ 2 := by
        dsimp [S_tilde]
        rw [hnorm_smul_real, hr_sq]
      dsimp [Q]
      rw [hquad, hcross]
      linarith [hStilde_norm]
    have hmixed : ∀ l : Fin n, l ≠ m → ∀ u : Cn n,
        dz m (dzbar l (cplx (Q ∘ sub1))) u = 0 ∧
        dz l (dzbar m (cplx (Q ∘ sub1))) u = 0 := by
      have hcplx : cplx (Q ∘ sub1) =
          fun y => y m * conj (y m) - ((c⁻¹ : ℝ) : ℂ) * (S y * conj (S y)) := by
        funext y
        simp only [cplx, Function.comp_apply, heval y]
        have h1 : ((‖y m‖ ^ 2 : ℝ) : ℂ) = y m * conj (y m) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        have h2 : ((‖S y‖ ^ 2 : ℝ) : ℂ) = S y * conj (S y) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, h1, h2]
      have hcoordC : ∀ k : Fin n, Differentiable ℂ (fun y : Cn n => y k) := fun k =>
        (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable
      have hcoordR : ∀ k : Fin n, Differentiable ℝ (fun y : Cn n => y k) := fun k =>
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiable
      have hcoordBarR : ∀ k : Fin n, Differentiable ℝ (fun y : Cn n => conj (y k)) := fun k =>
        Complex.conjCLE.differentiable.comp (hcoordR k)
      have hSC : Differentiable ℂ S :=
        Differentiable.fun_sum fun k _ => (differentiable_const (σ k)).mul (hcoordC k)
      have hSR : Differentiable ℝ S :=
        Differentiable.fun_sum fun k _ => (differentiable_const (σ k)).mul (hcoordR k)
      have hSBarR : Differentiable ℝ (fun y : Cn n => conj (S y)) :=
        Complex.conjCLE.differentiable.comp hSR
      have hf1R : Differentiable ℝ (fun y : Cn n => y m * conj (y m)) :=
        (hcoordR m).mul (hcoordBarR m)
      have hf2R : Differentiable ℝ (fun y : Cn n => ((c⁻¹ : ℝ) : ℂ) * (S y * conj (S y))) :=
        (differentiable_const _).mul (hSR.mul hSBarR)
      have hdzS : ∀ (j : Fin n) (y : Cn n), dz j S y = ∑ k ∈ J, σ k * (if k = j then 1 else 0) := by
        intro j y
        dsimp [S]
        rw [dz_finset_sum J (F := fun k y => σ k * y k)
          (fun k _ => (differentiableAt_const _).mul (hcoordR k y)) j]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [dz]
        rw [dzDir_const_mul (σ k) (hcoordR k y) (Cn.e j)]
        exact congrArg (σ k * ·) (dz_coord j k y)
      have hdzmS : ∀ y : Cn n, dz m S y = 0 := by
        intro y
        rw [hdzS]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k ≠ m := fun h => hm (h ▸ hk)
        simp [hkm]
      have hdzbar_split : ∀ (j : Fin n) (y : Cn n),
          dzbar j (cplx (Q ∘ sub1)) y =
            conj (y m) * dzbar j (fun z => z m) y +
              y m * conj (dz j (fun z => z m) y) -
            ((c⁻¹ : ℝ) : ℂ) * (dzbar j S y * conj (S y) + S y * conj (dz j S y)) := by
        intro j y
        rw [hcplx]
        dsimp only [dzbar]
        rw [dzbarDir_sub (hf1R y) (hf2R y) (Cn.e j)]
        have h1 : dzbar j (fun z => z m * conj (z m)) y =
            conj (y m) * dzbar j (fun z => z m) y + y m * conj (dz j (fun z => z m) y) := by
          rw [dzbar_mul (hcoordR m y) (hcoordBarR m y) j, ← conj_dz j (fun z => z m) y,
            mul_comm (dzbar j _ y)]
        have h2 : dzbar j (fun z => ((c⁻¹ : ℝ) : ℂ) * (S z * conj (S z))) y =
            ((c⁻¹ : ℝ) : ℂ) * (dzbar j S y * conj (S y) + S y * conj (dz j S y)) := by
          dsimp only [dzbar]
          rw [dzbarDir_const_mul ((c⁻¹ : ℝ) : ℂ) ((hSR y).fun_mul (hSBarR y)) (Cn.e j)]
          change ((c⁻¹ : ℝ) : ℂ) * dzbar j (fun z => S z * conj (S z)) y = _
          rw [dzbar_mul (hSR y) (hSBarR y) j, ← conj_dz j S y]
          rfl
        exact congrArg₂ (· - ·) h1 h2
      intro l hlm u
      constructor
      · let a : ℂ := ∑ k ∈ J, σ k * (if k = l then 1 else 0)
        have hdzbar_l : dzbar l (cplx (Q ∘ sub1)) =
            fun y => (-(((c⁻¹ : ℝ) : ℂ) * conj a)) * S y := by
          funext y
          rw [hdzbar_split l y, dzbar_coord, dz_coord,
            dzbar_of_differentiableAt_complex (hSC y) l, hdzS l y]
          have hml : m ≠ l := hlm.symm
          simp [hml, a]
          ring
        rw [hdzbar_l]
        dsimp only [dz]
        rw [dzDir_const_mul _ (hSR u) (Cn.e m)]
        change (-(((c⁻¹ : ℝ) : ℂ) * conj a)) * dz m S u = 0
        rw [hdzmS u, mul_zero]
      · have hdzbar_m : dzbar m (cplx (Q ∘ sub1)) = fun y => y m := by
          funext y
          rw [hdzbar_split m y, dzbar_coord, dz_coord,
            dzbar_of_differentiableAt_complex (hSC y) m, hdzmS y]
          simp
        rw [hdzbar_m, dz_coord]
        simp [hlm.symm]
    exact ⟨hcomp, heval, hmixed⟩
  have hstep2 :
      (∀ u : Cn n,
          Q (sub2 u) =
            ‖u m‖ ^ 2 +
              2 * (Real.rpow c (-(1 / 2 : ℝ)) - 1) * (S u * conj (u m)).re +
              (1 - 2 * Real.rpow c (-(1 / 2 : ℝ))) * ‖S u‖ ^ 2) ∧
        (c ≠ 1 → S ≠ 0 →
          (fun u : Cn n =>
            2 * (Real.rpow c (-(1 / 2 : ℝ)) - 1) * (S u * conj (u m)).re) ≠ 0) := by
    have heval2 : ∀ u : Cn n,
        Q (sub2 u) =
          ‖u m‖ ^ 2 +
            2 * (r - 1) * (S u * conj (u m)).re +
            (1 - 2 * r) * ‖S u‖ ^ 2 := by
      intro u
      have hS2 : S (sub2 u) = S u := hS_upd u _
      have hsub2_m : sub2 u m = (r : ℂ) * (u m - S u) := by
        simp only [sub2, ↓reduceIte]
        rfl
      have hquad : c * ‖sub2 u m‖ ^ 2 =
          ‖u m‖ ^ 2 - 2 * (S u * conj (u m)).re + ‖S u‖ ^ 2 := by
        rw [hsub2_m, hnorm_smul_real, ← mul_assoc, hc_r_sq, one_mul, hnorm_sub_sq]
      have hcross : 2 * (S (sub2 u) * conj (sub2 u m)).re =
          2 * r * (S u * conj (u m)).re - 2 * r * ‖S u‖ ^ 2 := by
        rw [hS2, hsub2_m]
        have hmul : S u * conj ((r : ℂ) * (u m - S u)) =
            (r : ℂ) * (S u * conj (u m) - S u * conj (S u)) := by
          simp only [map_mul, map_sub, Complex.conj_ofReal]
          ring
        rw [hmul, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re,
          ← hnorm_sq (S u)]
        ring
      dsimp [Q]
      rw [hquad, hcross]
      ring
    have hne : c ≠ 1 → S ≠ 0 →
        (fun u : Cn n => 2 * (r - 1) * (S u * conj (u m)).re) ≠ 0 := by
      intro hc1 hS0 hfun
      have hne0 : ∃ z : Cn n, S z ≠ 0 := by
        by_contra h
        push Not at h
        apply hS0
        funext z
        exact h z
      obtain ⟨z, hz⟩ := hne0
      let u : Cn n := Cn.mk fun k => if k = m then S z else z k
      have hum : u m = S z := by simp [u]
      have hSu : S u = S z := hS_upd z (S z)
      have hre_pos : 0 < (S u * conj (u m)).re := by
        rw [hSu, hum, ← hnorm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hr1 : r - 1 ≠ 0 := by
        intro h0
        have hr_eq : r = 1 := sub_eq_zero.mp h0
        have hcinv : c⁻¹ = 1 := by
          rw [← hr_mul, hr_eq, one_mul]
        exact hc1 (inv_injective (hcinv.trans inv_one.symm))
      have hval : 2 * (r - 1) * (S u * conj (u m)).re = 0 := congrFun hfun u
      rcases mul_eq_zero.mp hval with h2r | hre0
      · rcases mul_eq_zero.mp h2r with h2 | hr0
        · norm_num at h2
        · exact hr1 hr0
      · exact hre_pos.ne' hre0
    exact ⟨heval2, hne⟩
  exact ⟨hstep1, hstep2⟩

end Catlin.C87

import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1c.Lem41
import Catlin.C84.W1c.PiCalculus
import Catlin.Cited.Ivt
import Catlin.Cited.ChainHolomorphic

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

section TruncPshHelpers

private theorem foldr_zero_exp {m : ℕ} (l : _root_.List (Fin m))
    (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(0 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

private theorem foldr_single_notMem {m : ℕ} (l : _root_.List (Fin m)) {j : Fin m}
    (hj : j ∉ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ j := fun h => hj (by simp [h])
    have hjt : j ∉ t := fun h => hj (by simp [h])
    simp [Pi.single_eq_of_ne hne, ih hjt]

private theorem foldr_single_of_mem {m : ℕ} {l : _root_.List (Fin m)} (hl : l.Nodup) {j : Fin m}
    (hj : j ∈ l) (D : Fin m → (Cn m → ℂ) → Cn m → ℂ) (f : Cn m → ℂ) :
    l.foldr (fun k g => (D k)^[(Pi.single j 1 : Fin m → ℕ) k] g) f = D j f := by
  induction l with
  | nil => nomatch hj
  | cons a t ih =>
    rw [_root_.List.nodup_cons] at hl
    rcases _root_.List.mem_cons.mp hj with rfl | hjt
    · simp [foldr_single_notMem t hl.1 D f]
    · have hne : a ≠ j := fun h => hl.1 (h ▸ hjt)
      simp [Pi.single_eq_of_ne hne, ih hl.2 hjt]

private theorem wirt_single_zero {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt (Pi.single j 1) 0 f = dz j f := by
  unfold wirt wirtDir
  rw [foldr_zero_exp (_root_.List.finRange n) (fun k => dzbarDir (Cn.e k)) f,
    foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzDir (Cn.e k)) f]
  rfl

private theorem wirt_zero_single {n : ℕ} (j : Fin n) (f : Cn n → ℂ) :
    wirt 0 (Pi.single j 1) f = dzbar j f := by
  unfold wirt wirtDir
  rw [foldr_single_of_mem (_root_.List.nodup_finRange n) (_root_.List.mem_finRange j)
      (fun k => dzbarDir (Cn.e k)) f,
    foldr_zero_exp (_root_.List.finRange n) (fun k => dzDir (Cn.e k)) _]
  rfl

private theorem midxFact_zero_eq {n : ℕ} : midxFact (0 : Fin n → ℕ) = 1 := by
  simp [midxFact]

private theorem midxFact_single {n : ℕ} (j : Fin n) : midxFact (Pi.single j 1 : Fin n → ℕ) = 1 := by
  unfold midxFact
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : i = j <;> simp [h]

private theorem wt_single_zero {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ (Pi.single j 1) 0 = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem wt_zero_single {n : ℕ} (μ : Fin n → ℝ) (j : Fin n) :
    wt μ 0 (Pi.single j 1) = μ j := by
  unfold wt
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem wt_one_i0_cases {n : ℕ} {μ : Fin n → ℝ} {i₀ : Fin n}
    (hμ : ∀ i : Fin n, 0 < μ i) (hμ0 : μ i₀ = 1)
    {α β : Fin n → ℕ} (hwt : wt μ α β = 1) (hne : ¬ (α i₀ = 0 ∧ β i₀ = 0)) :
    (α = Pi.single i₀ 1 ∧ β = 0) ∨ (α = 0 ∧ β = Pi.single i₀ 1) := by
  have hpos_i0 : 1 ≤ α i₀ + β i₀ := by omega
  have hsplit :
      ((α i₀ : ℝ) + (β i₀ : ℝ)) * μ i₀ +
        ∑ j ∈ Finset.univ.erase i₀, ((α j : ℝ) + (β j : ℝ)) * μ j = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * μ j)
      (Finset.mem_univ i₀)]
    exact hwt
  have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, ((α j : ℝ) + (β j : ℝ)) * μ j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ j).le
  have hi0_ge : (1 : ℝ) ≤ ((α i₀ : ℝ) + (β i₀ : ℝ)) * μ i₀ := by
    rw [hμ0, mul_one]
    exact_mod_cast hpos_i0
  have hrest_zero : ∑ j ∈ Finset.univ.erase i₀, ((α j : ℝ) + (β j : ℝ)) * μ j = 0 := by linarith
  have hi0_eq_one : (α i₀ : ℝ) + (β i₀ : ℝ) = 1 := by
    rw [hμ0, mul_one] at hsplit
    linarith
  have hi0_nat : α i₀ + β i₀ = 1 := by exact_mod_cast hi0_eq_one
  have hall_zero : ∀ j : Fin n, j ≠ i₀ → α j = 0 ∧ β j = 0 := by
    intro j hj
    have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hj0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ k).le).mp
        hrest_zero j hmem
    have hsum0 : (α j : ℝ) + (β j : ℝ) = 0 := (mul_eq_zero.mp hj0).resolve_right (hμ j).ne'
    have hα0 : (α j : ℝ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (α j), Nat.cast_nonneg (α := ℝ) (β j)]
    have hβ0 : (β j : ℝ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (α j), Nat.cast_nonneg (α := ℝ) (β j)]
    exact ⟨Nat.cast_eq_zero.mp hα0, Nat.cast_eq_zero.mp hβ0⟩
  rcases (by omega : (α i₀ = 1 ∧ β i₀ = 0) ∨ (α i₀ = 0 ∧ β i₀ = 1)) with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · left
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simp [hα]
      · simp [(hall_zero j hj).1, hj]
    · by_cases hj : j = i₀
      · subst hj; simp [hβ]
      · simp [(hall_zero j hj).2]
  · right
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simp [hα]
      · simp [(hall_zero j hj).1]
    · by_cases hj : j = i₀
      · subst hj; simp [hβ]
      · simp [(hall_zero j hj).2, hj]

private theorem toFn_add_apply {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_sub_apply {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p - q) z = Poly.toFn p z - Poly.toFn q z := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_smul_apply {n : ℕ} (a : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (a • p) z = a * Poly.toFn p z := by
  rw [MvPolynomial.smul_eq_C_mul]
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_C_apply {n : ℕ} (a : ℂ) (z : Cn n) :
    Poly.toFn (MvPolynomial.C a) z = a := by
  simp [Poly.toFn]

private theorem toFn_zmono_single_zero {n : ℕ} (i₀ : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zmono (Pi.single i₀ 1) 0) z = z i₀ := by
  change Poly.zeval (Poly.zmono (Pi.single i₀ 1) 0) (fun j => z j) = z i₀
  rw [Poly.zeval_mono]
  have hp2 : (∏ i : Fin n, conj (z i) ^ (0 : Fin n → ℕ) i) = 1 := by simp
  rw [hp2, mul_one, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

private theorem toFn_zmono_zero_single {n : ℕ} (i₀ : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zmono 0 (Pi.single i₀ 1)) z = conj (z i₀) := by
  change Poly.zeval (Poly.zmono 0 (Pi.single i₀ 1)) (fun j => z j) = conj (z i₀)
  rw [Poly.zeval_mono]
  have hp1 : (∏ i : Fin n, z i ^ (0 : Fin n → ℕ) i) = 1 := by simp
  rw [hp1, one_mul, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

private theorem toFn_congr_of_zcoeff_zero {n : ℕ} {i₀ : Fin n} {Q : Poly (Fin n)}
    (hQ : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0)
    {z w : Cn n} (hzw : ∀ j : Fin n, j ≠ i₀ → z j = w j) :
    Poly.toFn Q z = Poly.toFn Q w := by
  change MvPolynomial.eval (Sum.elim (fun j => z j) fun j => conj (z j)) Q =
    MvPolynomial.eval (Sum.elim (fun j => w j) fun j => conj (w j)) Q
  rw [Q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl j)
  let β : Fin n → ℕ := fun j => d (Sum.inr j)
  have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
  have hc_ne : Poly.zcoeff Q α β ≠ 0 := by
    change Q.coeff (Poly.biIdx α β) ≠ 0
    rw [hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨hα0, hβ0⟩ := hQ α β hc_ne
  have hmon : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • Poly.zmono α β := by
    rw [← hbi]
    simp [Poly.zmono, MvPolynomial.smul_monomial]
  rw [hmon, MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_C]
  congr 1
  change Poly.zeval (Poly.zmono α β) (fun j => z j) =
    Poly.zeval (Poly.zmono α β) (fun j => w j)
  rw [Poly.zeval_mono, Poly.zeval_mono]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj; rw [hα0, pow_zero, pow_zero]
    · rw [hzw j hj]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj; rw [hβ0, pow_zero, pow_zero]
    · rw [hzw j hj]

private theorem zcoeff_zero_pderivZ {n : ℕ} {i₀ : Fin n} {Q : Poly (Fin n)}
    (hQ : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0) (j : Fin n) :
    ∀ α β : Fin n → ℕ,
      Poly.zcoeff (MvPolynomial.pderiv (Sum.inl j) Q) α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
  intro α β hc
  rw [Poly.zcoeff_pderivZ] at hc
  obtain ⟨h1, h2⟩ := hQ (α + Pi.single j 1) β (left_ne_zero_of_mul hc)
  have hadd : α i₀ + (Pi.single j 1 : Fin n → ℕ) i₀ = 0 := h1
  exact ⟨by omega, h2⟩

private theorem zcoeff_zero_pderivZbar {n : ℕ} {i₀ : Fin n} {Q : Poly (Fin n)}
    (hQ : ∀ α β : Fin n → ℕ, Poly.zcoeff Q α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0) (k : Fin n) :
    ∀ α β : Fin n → ℕ,
      Poly.zcoeff (MvPolynomial.pderiv (Sum.inr k) Q) α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
  intro α β hc
  rw [Poly.zcoeff_pderivZbar] at hc
  obtain ⟨h1, h2⟩ := hQ α (β + Pi.single k 1) (left_ne_zero_of_mul hc)
  have hadd : β i₀ + (Pi.single k 1 : Fin n → ℕ) i₀ = 0 := h2
  exact ⟨h1, by omega⟩

private theorem pderivZ_linear_part {n : ℕ} (i₀ j : Fin n) (c : ℂ) :
    MvPolynomial.pderiv (Sum.inl j)
      (c • Poly.zmono (Pi.single i₀ 1) 0 + conj c • Poly.zmono 0 (Pi.single i₀ 1)) =
      if j = i₀ then MvPolynomial.C c else 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZ, Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul,
    Poly.zcoeff_zmono, Poly.zcoeff_zmono]
  have hne0 : ¬ (0 : Fin n → ℕ) = α + Pi.single j 1 := by
    intro h
    have := congrFun h j
    simp at this
  simp only [hne0, false_and, ↓reduceIte, mul_zero, add_zero]
  by_cases hj : j = i₀
  · subst hj
    simp only [↓reduceIte, Poly.zcoeff_C]
    by_cases hab : α = 0 ∧ β = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · have hne1 : ¬ (Pi.single j 1 = α + Pi.single j 1 ∧ (0 : Fin n → ℕ) = β) := by
        rintro ⟨h1, h2⟩
        apply hab
        refine ⟨funext fun m => ?_, h2.symm⟩
        have hm := congrFun h1 m
        by_cases hmj : m = j
        · subst hmj; simp at hm; omega
        · simp [hmj] at hm; exact hm.symm
      simp only [hne1, hab, ↓reduceIte, mul_zero, zero_mul]
  · simp only [hj, ↓reduceIte, Poly.zcoeff_zero]
    have hne1 : ¬ (Pi.single i₀ 1 = α + Pi.single j 1 ∧ (0 : Fin n → ℕ) = β) := by
      rintro ⟨h1, _⟩
      have hj_eq := congrFun h1 j
      rw [Pi.single_eq_of_ne hj] at hj_eq
      simp at hj_eq
    simp only [hne1, ↓reduceIte, mul_zero, zero_mul]

private theorem pderivZbar_linear_part {n : ℕ} (i₀ k : Fin n) (c : ℂ) :
    MvPolynomial.pderiv (Sum.inr k)
      (c • Poly.zmono (Pi.single i₀ 1) 0 + conj c • Poly.zmono 0 (Pi.single i₀ 1)) =
      if k = i₀ then MvPolynomial.C (conj c) else 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZbar, Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul,
    Poly.zcoeff_zmono, Poly.zcoeff_zmono]
  have hne0 : ¬ (0 : Fin n → ℕ) = β + Pi.single k 1 := by
    intro h
    have := congrFun h k
    simp at this
  simp only [hne0, and_false, ↓reduceIte, mul_zero, zero_add]
  by_cases hk : k = i₀
  · subst hk
    simp only [↓reduceIte, Poly.zcoeff_C]
    by_cases hab : α = 0 ∧ β = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · have hne1 : ¬ ((0 : Fin n → ℕ) = α ∧ Pi.single k 1 = β + Pi.single k 1) := by
        rintro ⟨h1, h2⟩
        apply hab
        refine ⟨h1.symm, funext fun m => ?_⟩
        have hm := congrFun h2 m
        by_cases hmk : m = k
        · subst hmk; simp at hm; omega
        · simp [hmk] at hm; exact hm.symm
      simp only [hne1, hab, ↓reduceIte, mul_zero, zero_mul]
  · simp only [hk, ↓reduceIte, Poly.zcoeff_zero]
    have hne1 : ¬ ((0 : Fin n → ℕ) = α ∧ Pi.single i₀ 1 = β + Pi.single k 1) := by
      rintro ⟨_, h2⟩
      have hk_eq := congrFun h2 k
      rw [Pi.single_eq_of_ne hk] at hk_eq
      simp at hk_eq
    simp only [hne1, ↓reduceIte, mul_zero, zero_mul]

private theorem norm_cn_e {n : ℕ} (j : Fin n) : ‖(Cn.e j : Cn n)‖ = 1 := by
  have hsq : ‖(Cn.e j : Cn n)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [Cn.e]
    · intro k _ hk; simp [Cn.e, hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  nlinarith [norm_nonneg (Cn.e j : Cn n)]

private theorem norm_I_smul_cn_e {n : ℕ} (j : Fin n) :
    ‖Complex.I • (Cn.e j : Cn n)‖ = 1 := by
  rw [norm_smul, Complex.norm_I, one_mul, norm_cn_e]

private theorem norm_dz_le_iteratedFDeriv_one {n : ℕ} (h : Cn n → ℂ) (z : Cn n) (j : Fin n) :
    ‖dz j h z‖ ≤ ‖iteratedFDeriv ℝ 1 h z‖ := by
  rw [norm_iteratedFDeriv_one]
  unfold dz dzDir
  have h1 : ‖fderiv ℝ h z (Cn.e j)‖ ≤ ‖fderiv ℝ h z‖ := by
    have := (fderiv ℝ h z).le_opNorm (Cn.e j)
    rwa [norm_cn_e, mul_one] at this
  have h2 : ‖Complex.I * fderiv ℝ h z (Complex.I • Cn.e j)‖ ≤ ‖fderiv ℝ h z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have := (fderiv ℝ h z).le_opNorm (Complex.I • Cn.e j)
    rwa [norm_I_smul_cn_e, mul_one] at this
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ h z (Cn.e j) - Complex.I * fderiv ℝ h z (Complex.I • Cn.e j))‖
      = (1 / 2 : ℝ) * ‖fderiv ℝ h z (Cn.e j) - Complex.I * fderiv ℝ h z (Complex.I • Cn.e j)‖ := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ h z (Cn.e j)‖ +
          ‖Complex.I * fderiv ℝ h z (Complex.I • Cn.e j)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ ‖fderiv ℝ h z‖ := by linarith

private theorem norm_dz_dzbar_le_iteratedFDeriv_two {n : ℕ} {h : Cn n → ℂ} {z : Cn n}
    (hh : ContDiffAt ℝ 2 h z) (j k : Fin n) :
    ‖dz j (dzbar k h) z‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have happ : ∀ a b : Cn n,
      DifferentiableAt ℝ (fun y => fderiv ℝ h y a) z ∧
        fderiv ℝ (fun y => fderiv ℝ h y a) z b = iteratedFDeriv ℝ 2 h z ![b, a] := by
    intro a b
    have hd : HasFDerivAt (fun y => fderiv ℝ h y a)
        ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ h) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z hf1.hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [iteratedFDeriv_two_apply]
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L b) hd.fderiv
  have hbar_fd : ∀ b : Cn n,
      fderiv ℝ (dzbar k h) z b =
        (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
          Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]) := by
    intro b
    have h1 := (happ (Cn.e k) b).1.hasFDerivAt
    have h2 := ((happ (Complex.I • Cn.e k) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbar k h) z b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ h y (Cn.e k)) z b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ h y (Complex.I • Cn.e k)) z b) :=
      congrArg (fun L : Cn n →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (happ (Cn.e k) b).2, (happ (Complex.I • Cn.e k) b).2]
  have hbound2 : ∀ b a : Cn n, ‖b‖ = 1 → ‖a‖ = 1 →
      ‖iteratedFDeriv ℝ 2 h z ![b, a]‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
    intro b a hb ha
    have hle := (iteratedFDeriv ℝ 2 h z).le_opNorm ![b, a]
    rwa [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hb, ha, mul_one, mul_one] at hle
  have hbar_b : ∀ b : Cn n, ‖b‖ = 1 →
      ‖fderiv ℝ (dzbar k h) z b‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
    intro b hb
    rw [hbar_fd b]
    have t1 := hbound2 b (Cn.e k) hb (norm_cn_e k)
    have t2 : ‖Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖ ≤
        ‖iteratedFDeriv ℝ 2 h z‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hbound2 b (Complex.I • Cn.e k) hb (norm_I_smul_cn_e k)
    calc ‖(1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
            Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k])‖
        = (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ 2 h z ![b, Cn.e k] +
            Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖ := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      _ ≤ (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ 2 h z ![b, Cn.e k]‖ +
            ‖Complex.I * iteratedFDeriv ℝ 2 h z ![b, Complex.I • Cn.e k]‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by linarith
  unfold dz dzDir
  have s1 := hbar_b (Cn.e j) (norm_cn_e j)
  have s2 : ‖Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖ ≤
      ‖iteratedFDeriv ℝ 2 h z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hbar_b (Complex.I • Cn.e j) (norm_I_smul_cn_e j)
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ (dzbar k h) z (Cn.e j) -
          Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j))‖
      = (1 / 2 : ℝ) * ‖fderiv ℝ (dzbar k h) z (Cn.e j) -
          Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖ := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (dzbar k h) z (Cn.e j)‖ +
          ‖Complex.I * fderiv ℝ (dzbar k h) z (Complex.I • Cn.e j)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by linarith

private theorem dz_sub_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dz j (f - g) z = dz j f z - dz j g z := by
  have hfd : fderiv ℝ (f - g) z = fderiv ℝ f z - fderiv ℝ g z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  unfold dz dzDir
  rw [hfd]
  simp only [sub_apply]
  ring

private theorem dzbar_sub_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (k : Fin n) :
    dzbar k (f - g) z = dzbar k f z - dzbar k g z := by
  have hfd : fderiv ℝ (f - g) z = fderiv ℝ f z - fderiv ℝ g z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  unfold dzbar dzbarDir
  rw [hfd]
  simp only [sub_apply]
  ring

private theorem differentiableAt_dzbar_of_contDiffAt_two {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (k : Fin n) :
    DifferentiableAt ℝ (dzbar k f) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun v =>
    (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold dzbar dzbarDir
  exact ((h2 _).add ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)

private theorem dz_dzbar_sub_at {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (j k : Fin n) :
    dz j (dzbar k (f - g)) z = dz j (dzbar k f) z - dz j (dzbar k g) z := by
  have hev : dzbar k (f - g) =ᶠ[nhds z] dzbar k f - dzbar k g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact dzbar_sub_at (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num)) k
  rw [dz_congr_of_eventuallyEq hev]
  exact dz_sub_at (differentiableAt_dzbar_of_contDiffAt_two hf k)
    (differentiableAt_dzbar_of_contDiffAt_two hg k) j

private noncomputable def dilationCLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := weightDilation μ t
      map_add' := fun x y => by
        apply Cn.ext; intro i; simp [weightDilation, mul_add]
      map_smul' := fun c x => by
        apply Cn.ext; intro i; simp [weightDilation]; ring }

@[simp] private theorem coe_dilationCLM_eq {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (dilationCLM μ t : Cn n → Cn n) = weightDilation μ t := rfl

private theorem dz_const_mul_at {n : ℕ} (a : ℂ) {g : Cn n → ℂ} {z : Cn n}
    (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dz j (fun y => a * g y) z = a * dz j g z := by
  have hfd : fderiv ℝ (fun y => a * g y) z = a • fderiv ℝ g z :=
    (hg.hasFDerivAt.const_mul a).fderiv
  unfold dz dzDir
  rw [hfd]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem dzbar_const_mul_at {n : ℕ} (a : ℂ) {g : Cn n → ℂ} {z : Cn n}
    (hg : DifferentiableAt ℝ g z) (k : Fin n) :
    dzbar k (fun y => a * g y) z = a * dzbar k g z := by
  have hfd : fderiv ℝ (fun y => a * g y) z = a • fderiv ℝ g z :=
    (hg.hasFDerivAt.const_mul a).fderiv
  unfold dzbar dzbarDir
  rw [hfd]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem dAt_const_mul {n : ℕ} (a : ℂ) {g : Cn n → ℂ} {z : Cn n}
    (hg : DifferentiableAt ℝ g z) (ξ : Cn n) :
    dAt (fun y => a * g y) z ξ = a * dAt g z ξ := by
  simp only [dAt_def, dz_const_mul_at a hg, Finset.mul_sum, mul_assoc]

private theorem leviAt_const_mul {n : ℕ} (a : ℂ) {g : Cn n → ℂ} {z : Cn n}
    (hg : ContDiffAt ℝ 2 g z) (ξ η : Cn n) :
    leviAt (fun y => a * g y) z ξ η = a * leviAt g z ξ η := by
  have hdz_dzbar : ∀ j k : Fin n,
      dz j (dzbar k (fun y => a * g y)) z = a * dz j (dzbar k g) z := by
    intro j k
    have hev : dzbar k (fun y => a * g y) =ᶠ[nhds z] fun y => a * dzbar k g y := by
      filter_upwards [hg.eventually (by simp)] with y hgy
      exact dzbar_const_mul_at a (hgy.differentiableAt (by norm_num)) k
    rw [dz_congr_of_eventuallyEq hev]
    exact dz_const_mul_at a (differentiableAt_dzbar_of_contDiffAt_two hg k) j
  simp only [leviAt_def, hdz_dzbar, Finset.mul_sum, mul_assoc]

/-! ### Stepwise auxiliary lemmas for `truncPsh` -/

private noncomputable def projPrimeFn {n : ℕ} (i₀ : Fin n) (z : Cn n) : Cn n :=
  Cn.mk fun j => if j = i₀ then 0 else z j

@[simp] private theorem projPrimeFn_apply {n : ℕ} (i₀ : Fin n) (z : Cn n) (j : Fin n) :
    projPrimeFn i₀ z j = if j = i₀ then 0 else z j := rfl

private noncomputable def z0Vec {n : ℕ} (i₀ : Fin n) (c : ℂ) (p₁ : Cn n → ℝ) (z' : Cn n) : Cn n :=
  Cn.mk fun j => if j = i₀ then -(p₁ (projPrimeFn i₀ z') : ℂ) / (2 * c) else projPrimeFn i₀ z' j

private noncomputable def xiVec {n : ℕ} (i₀ : Fin n) (c : ℂ) (p₁ : Cn n → ℝ)
    (z' ξ' : Cn n) : Cn n :=
  Cn.mk fun j =>
    if j = i₀ then
      -c⁻¹ * ∑ k ∈ Finset.univ.erase i₀,
        dz k (cplx p₁) (projPrimeFn i₀ z') * projPrimeFn i₀ ξ' k
    else projPrimeFn i₀ ξ' j

private noncomputable def unitNormal (c : ℂ) : ℂ :=
  conj c / ((‖c‖ : ℝ) : ℂ)

private noncomputable def epsSetFn {n : ℕ} (z0 : Cn n)
    (rt : ℝ → Cn n → ℝ) (r1Tilde : Cn n → ℝ) (t : ℝ) : Set ℝ :=
  {y : ℝ | ∃ m ≤ 2, ∃ z ∈ Metric.closedBall z0 1,
    y = ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖}

private noncomputable def epsFn {n : ℕ} (z0 : Cn n)
    (rt : ℝ → Cn n → ℝ) (r1Tilde : Cn n → ℝ) (t : ℝ) : ℝ :=
  sSup (epsSetFn z0 rt r1Tilde t)

private noncomputable def sliceG {n : ℕ} (i₀ : Fin n) (c : ℂ) (z0 : Cn n)
    (r1Tilde : Cn n → ℝ) (x : ℝ) : ℝ :=
  r1Tilde (z0 + (x : ℝ) • (unitNormal c • Cn.e i₀))

private noncomputable def sliceGt {n : ℕ} (i₀ : Fin n) (c : ℂ) (z0 : Cn n)
    (rt : ℝ → Cn n → ℝ) (t x : ℝ) : ℝ :=
  rt t (z0 + (x : ℝ) • (unitNormal c • Cn.e i₀))

private noncomputable def xtFn {n : ℕ} (i₀ : Fin n) (c : ℂ) (z0 : Cn n)
    (rt : ℝ → Cn n → ℝ) (t : ℝ) : ℝ :=
  open Classical in
  if h : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, sliceGt i₀ c z0 rt t x = 0 then Classical.choose h else 0

private noncomputable def ztFn {n : ℕ} (i₀ : Fin n) (c : ℂ) (z0 : Cn n)
    (rt : ℝ → Cn n → ℝ) (t : ℝ) : Cn n :=
  z0 + (xtFn i₀ c z0 rt t : ℝ) • (unitNormal c • Cn.e i₀)

private noncomputable def xitFn {n : ℕ} (i₀ : Fin n) (rt : ℝ → Cn n → ℝ)
    (zt : ℝ → Cn n) (ξ' : Cn n) (t : ℝ) : Cn n :=
  Cn.mk fun j =>
    if j = i₀ then
      -(∑ k ∈ Finset.univ.erase i₀, dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k) /
        dz i₀ (cplx (rt t)) (zt t)
    else projPrimeFn i₀ ξ' j

private theorem truncPsh_step1 {n : ℕ} (hn : 0 < n) {Λ : Weight n} (hfin : Λ.IsFinite)
    (h1 : Λ ⟨0, hn⟩ = 1) (h2 : ∀ j : Fin n, 1 ≤ j.val → (2 : WithTop ℝ) ≤ Λ j)
    {r₁ : Cn n → ℝ} (hdr₁ : fderiv ℝ r₁ 0 ≠ 0) (hr₁A : cplx r₁ ∈ Aclass Λ.recip 1) :
    let i₀ : Fin n := ⟨0, hn⟩
    let r1Tilde : Cn n → ℝ := fun z => (piFn Λ.recip 1 (cplx r₁) z).re
    let c : ℂ := dz i₀ (cplx r₁) 0
    ∃ p₁ : Cn n → ℝ,
      c ≠ 0 ∧
      cplx r1Tilde = piFn Λ.recip 1 (cplx r₁) ∧
      ContDiff ℝ ∞ r1Tilde ∧
      ContDiff ℝ ∞ (cplx r1Tilde) ∧
      (∀ j : Fin n, Continuous (dz j (cplx r1Tilde))) ∧
      (∀ j k : Fin n, Continuous (dz j (dzbar k (cplx r1Tilde)))) ∧
      (∀ z : Cn n, r1Tilde z = 2 * (c * z i₀).re + p₁ z) ∧
      (∀ (z : Cn n) (w : ℂ), p₁ (z + w • Cn.e i₀) = p₁ z) ∧
      (∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c) ∧
      (∀ j : Fin n, j ≠ i₀ → ∀ z : Cn n,
        dz j (cplx r1Tilde) z = dz j (cplx p₁) (projPrimeFn i₀ z)) ∧
      (∀ z ξ : Cn n,
        LeviForm r1Tilde z ξ ξ =
          LeviForm p₁ (projPrimeFn i₀ z) (projPrimeFn i₀ ξ) (projPrimeFn i₀ ξ)) := by
  intro i₀ r1Tilde c
  let P : Poly (Fin n) := pi Λ.recip 1 (cplx r₁)
  let Lpoly : Poly (Fin n) :=
    c • Poly.zmono (Pi.single i₀ 1) 0 + conj c • Poly.zmono 0 (Pi.single i₀ 1)
  let P₁ : Poly (Fin n) := P - Lpoly
  let p₁ : Cn n → ℝ := fun z => (Poly.toFn P₁ z).re
  refine ⟨p₁, ?_⟩
  have hμ : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
  have hμ0 : Λ.recip i₀ = 1 := by simp [Weight.recip, i₀, h1]
  have hdz_ge : ∀ j : Fin n, 1 ≤ j.val → dz j (cplx r₁) 0 = 0 := by
    intro j hj
    have hrec_le : Λ.recip j ≤ (2 : ℝ)⁻¹ := by
      have := (wtRecip_le_wtRecip_iff (by norm_num : (1 : WithTop ℝ) ≤ 2) (Λ.one_le j)).mpr
        (h2 j hj)
      simpa [Weight.recip, wtRecip] using this
    have hwt : wt Λ.recip (Pi.single j 1) 0 < 1 := by
      rw [wt_single_zero]; linarith
    have hw := hr₁A.2 (Pi.single j 1) 0 hwt
    rwa [wirt_single_zero] at hw
  have hc_ne : c ≠ 0 := by
    obtain ⟨j, hj_ne⟩ := (fderiv_ne_zero_iff_exists_dz_ne_zero r₁ 0).mp hdr₁
    have hj0 : j.val = 0 := by
      by_contra hne
      exact hj_ne (hdz_ge j (by omega))
    have hjeq : j = i₀ := Fin.ext hj0
    dsimp only [c]
    rwa [← hjeq]
  have hcplx_r1 : cplx r1Tilde = Poly.toFn P :=
    (((pi.calculus hfin).1.2.2.1 1 hr₁A.1).2.1).symm
  have hr1_smooth : ContDiff ℝ ∞ r1Tilde :=
    Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real P)
  have hr1_c_smooth : ContDiff ℝ ∞ (cplx r1Tilde) :=
    hcplx_r1 ▸ Poly.contDiff_toFn_real P
  have hcont_dz : ∀ j : Fin n, Continuous (dz j (cplx r1Tilde)) := fun j => by
    rw [hcplx_r1, Poly.dz_toFn]
    exact (Poly.contDiff_toFn_real (k := ∞) _).continuous
  have hcont_dz2 : ∀ j k : Fin n, Continuous (dz j (dzbar k (cplx r1Tilde))) := fun j k => by
    rw [hcplx_r1, Poly.dzbar_toFn, Poly.dz_toFn]
    exact (Poly.contDiff_toFn_real (k := ∞) _).continuous
  have hLpoly_toFn : ∀ z : Cn n, Poly.toFn Lpoly z = ((2 * (c * z i₀).re : ℝ) : ℂ) := by
    intro z
    dsimp only [Lpoly]
    rw [toFn_add_apply, toFn_smul_apply, toFn_smul_apply,
      toFn_zmono_single_zero, toFn_zmono_zero_single, ← map_mul]
    apply Complex.ext <;> simp <;> ring
  have hP1_toFn : ∀ z : Cn n, Poly.toFn P₁ z = ((r1Tilde z - 2 * (c * z i₀).re : ℝ) : ℂ) := by
    intro z
    dsimp only [P₁]
    rw [toFn_sub_apply, ← hcplx_r1, hLpoly_toFn]
    simp [cplx]
  have hp1_eq : ∀ z : Cn n, p₁ z = r1Tilde z - 2 * (c * z i₀).re := by
    intro z
    dsimp only [p₁]
    rw [hP1_toFn, Complex.ofReal_re]
  have hcplx_p1 : cplx p₁ = Poly.toFn P₁ := by
    funext z
    rw [hP1_toFn, cplx_apply, hp1_eq]
  have hr1_decomp : ∀ z : Cn n, r1Tilde z = 2 * (c * z i₀).re + p₁ z := by
    intro z; linarith [hp1_eq z]
  have hcP_10 : Poly.zcoeff P (Pi.single i₀ 1) 0 = c := by
    dsimp only [P]
    have hwt1 : wt Λ.recip (Pi.single i₀ 1) 0 = 1 := by rw [wt_single_zero, hμ0]
    rw [zcoeff_pi hμ]
    simp only [hwt1, ↓reduceIte, wirt_single_zero, midxFact_single, midxFact_zero_eq]
    simp [c]
  have hcP_01 : Poly.zcoeff P 0 (Pi.single i₀ 1) = conj c := by
    dsimp only [P]
    have hwt1 : wt Λ.recip 0 (Pi.single i₀ 1) = 1 := by rw [wt_zero_single, hμ0]
    rw [zcoeff_pi hμ]
    simp only [hwt1, ↓reduceIte, wirt_zero_single, midxFact_zero_eq, midxFact_single]
    have hconj : conj c = dzbar i₀ (cplx r₁) 0 := by
      dsimp only [c]
      rw [conj_dz]
      have hcr : (fun y : Cn n => conj (cplx r₁ y)) = cplx r₁ := by
        funext y; simp [cplx]
      rw [hcr]
    simp [hconj]
  have hsingle_ne_zero : (Pi.single i₀ 1 : Fin n → ℕ) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp at this
  have hP1_indep : ∀ α β : Fin n → ℕ, Poly.zcoeff P₁ α β ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
    intro α β hne
    by_contra hnot
    have hne_10 : ¬ (α = Pi.single i₀ 1 ∧ β = 0) := by
      rintro ⟨rfl, rfl⟩
      apply hne
      dsimp only [P₁, Lpoly]
      rw [Poly.zcoeff_sub, Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul,
        Poly.zcoeff_zmono, Poly.zcoeff_zmono, hcP_10]
      simp [hsingle_ne_zero.symm]
    have hne_01 : ¬ (α = 0 ∧ β = Pi.single i₀ 1) := by
      rintro ⟨rfl, rfl⟩
      apply hne
      dsimp only [P₁, Lpoly]
      rw [Poly.zcoeff_sub, Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul,
        Poly.zcoeff_zmono, Poly.zcoeff_zmono, hcP_01]
      simp [hsingle_ne_zero]
    have hL0 : Poly.zcoeff Lpoly α β = 0 := by
      dsimp only [Lpoly]
      rw [Poly.zcoeff_add, Poly.zcoeff_smul, Poly.zcoeff_smul,
        Poly.zcoeff_zmono, Poly.zcoeff_zmono]
      have h1' : ¬ (Pi.single i₀ 1 = α ∧ (0 : Fin n → ℕ) = β) :=
        fun ⟨a, b⟩ => hne_10 ⟨a.symm, b.symm⟩
      have h2' : ¬ ((0 : Fin n → ℕ) = α ∧ Pi.single i₀ 1 = β) :=
        fun ⟨a, b⟩ => hne_01 ⟨a.symm, b.symm⟩
      simp [h1', h2']
    have hcP_ne : Poly.zcoeff P α β ≠ 0 := by
      intro hcP0
      apply hne
      dsimp only [P₁]
      rw [Poly.zcoeff_sub, hcP0, hL0, sub_zero]
    have hwt := mem_Hclass_iff.mp (pi_mem_Hclass Λ.recip 1 (cplx r₁)) α β hcP_ne
    rcases wt_one_i0_cases hμ hμ0 hwt hnot with h10 | h01
    · exact hne_10 h10
    · exact hne_01 h01
  have hP_eq : P = Lpoly + P₁ := by dsimp only [P₁]; abel
  have hp1_shift : ∀ (z : Cn n) (w : ℂ), p₁ (z + w • Cn.e i₀) = p₁ z := by
    intro z w
    dsimp only [p₁]
    rw [toFn_congr_of_zcoeff_zero hP1_indep (w := z)]
    intro j hj
    simp [hj]
  have hdz_i0 : ∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c := by
    intro z
    have hpderivP1 : MvPolynomial.pderiv (Sum.inl i₀) P₁ = 0 :=
      (Poly.pderivZ_eq_zero_iff P₁ i₀).mpr fun α β hc => (hP1_indep α β hc).1
    have hpderivP : MvPolynomial.pderiv (Sum.inl i₀) P = MvPolynomial.C c := by
      rw [hP_eq, map_add, pderivZ_linear_part i₀ i₀ c]
      simp only [↓reduceIte, hpderivP1, add_zero]
    rw [hcplx_r1, Poly.dz_toFn, hpderivP, toFn_C_apply]
  have hdz_ne : ∀ j : Fin n, j ≠ i₀ → ∀ z : Cn n,
      dz j (cplx r1Tilde) z = dz j (cplx p₁) (projPrimeFn i₀ z) := by
    intro j hj z
    have hpderivP : MvPolynomial.pderiv (Sum.inl j) P = MvPolynomial.pderiv (Sum.inl j) P₁ := by
      rw [hP_eq, map_add, pderivZ_linear_part i₀ j c]
      simp only [hj, ↓reduceIte, zero_add]
    rw [hcplx_r1, hcplx_p1, Poly.dz_toFn, Poly.dz_toFn, hpderivP]
    exact toFn_congr_of_zcoeff_zero (zcoeff_zero_pderivZ hP1_indep j) fun m hm => by
      simp [hm]
  have hLevi : ∀ z ξ : Cn n,
      LeviForm r1Tilde z ξ ξ =
        LeviForm p₁ (projPrimeFn i₀ z) (projPrimeFn i₀ ξ) (projPrimeFn i₀ ξ) := by
    intro z ξ
    rw [LeviForm_def, LeviForm_def]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hpderiv2L :
        MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr k) Lpoly) = 0 := by
      rw [pderivZbar_linear_part i₀ k c]
      by_cases hk : k = i₀
      · simp only [hk, ↓reduceIte, MvPolynomial.pderiv_C]
      · simp only [hk, ↓reduceIte, map_zero]
    have hdd_eq :
        dz j (dzbar k (cplx r1Tilde)) =
          Poly.toFn (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr k) P₁)) := by
      rw [hcplx_r1, Poly.dzbar_toFn, Poly.dz_toFn, hP_eq, map_add, map_add, hpderiv2L, zero_add]
    have hdd_p1 :
        dz j (dzbar k (cplx p₁)) =
          Poly.toFn (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr k) P₁)) := by
      rw [hcplx_p1, Poly.dzbar_toFn, Poly.dz_toFn]
    rw [hdd_eq, hdd_p1]
    by_cases hji : j = i₀
    · rw [hji]
      have h0 : MvPolynomial.pderiv (Sum.inl i₀) (MvPolynomial.pderiv (Sum.inr k) P₁) = 0 :=
        (Poly.pderivZ_eq_zero_iff _ i₀).mpr fun α β hc =>
          (zcoeff_zero_pderivZbar hP1_indep k α β hc).1
      rw [h0]
      simp [Poly.toFn, Poly.zeval]
    · by_cases hki : k = i₀
      · rw [hki]
        have h0 : MvPolynomial.pderiv (Sum.inr i₀) P₁ = 0 :=
          (Poly.pderivZbar_eq_zero_iff _ i₀).mpr fun α β hc => (hP1_indep α β hc).2
        rw [h0, map_zero]
        simp [Poly.toFn, Poly.zeval]
      · have hval := toFn_congr_of_zcoeff_zero
          (zcoeff_zero_pderivZ (zcoeff_zero_pderivZbar hP1_indep k) j)
          (z := z) (w := projPrimeFn i₀ z) (fun m hm => by simp [hm])
        rw [hval]
        simp [hji, hki]
  exact ⟨hc_ne, hcplx_r1, hr1_smooth, hr1_c_smooth, hcont_dz, hcont_dz2,
    hr1_decomp, hp1_shift, hdz_i0, hdz_ne, hLevi⟩

private theorem truncPsh_step2 {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite)
    {U : Set (Cn n)} {r₁ r1Tilde : Cn n → ℝ}
    (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U) (hr₁_smooth : ContDiffOn ℝ ∞ r₁ U)
    (hr₁A : cplx r₁ ∈ Aclass Λ.recip 1)
    (hcplx_r1 : cplx r1Tilde = piFn Λ.recip 1 (cplx r₁)) (R : ℝ) (hR : 0 < R) :
    let Λt : ℝ → Cn n → Cn n := weightDilation Λ.recip
    let rt : ℝ → Cn n → ℝ := fun t z => t⁻¹ * r₁ (Λt t z)
    (∀ ρ : ℝ, 0 < ρ →
      ∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) tR, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
          Λt t z ∈ Metric.ball (0 : Cn n) ρ) ∧
    (∃ t_sm : ℝ, 0 < t_sm ∧ t_sm ≤ 1 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) t_sm,
        ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
          ContDiffOn ℝ ∞ (cplx (rt t)) V) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ 2, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
          ‖iteratedFDeriv ℝ m (cplx (rt t)) z -
            iteratedFDeriv ℝ m (cplx r1Tilde) z‖ ≤ ε) := by
  intro Λt rt
  obtain ⟨ρ₀, hρ₀_pos, hballU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hgt_eq : ∀ t : ℝ,
      (fun z : Cn n => ((Real.rpow t (-1 : ℝ) : ℝ) : ℂ) * cplx r₁ (weightDilation Λ.recip t z)) =
        cplx (rt t) := by
    intro t
    funext z
    have hrp : Real.rpow t (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    rw [hrp]
    simp [cplx, rt, Λt]
  have hl0 := ((lem41 hfin).1 1 hρ₀_pos (hr₁_smooth.mono hballU).cplx hr₁A).2 R hR
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    let ρ' : ℝ := min ρ ρ₀
    have hρ'_pos : 0 < ρ' := lt_min hρ hρ₀_pos
    have hsubU : Metric.ball (0 : Cn n) ρ' ⊆ U :=
      (Metric.ball_subset_ball (min_le_right ρ ρ₀)).trans hballU
    obtain ⟨tR, htR_pos, htR_le, htR⟩ :=
      (((lem41 hfin).1 1 hρ'_pos (hr₁_smooth.mono hsubU).cplx hr₁A).2 R hR).1
    exact ⟨tR, htR_pos, htR_le, fun t ht z hz =>
      Metric.ball_subset_ball (min_le_left ρ ρ₀) ((htR t ht).1 z hz)⟩
  · obtain ⟨t_sm, ht_pos, ht_le, hsm⟩ := hl0.1
    refine ⟨t_sm, ht_pos, ht_le, fun t ht => ?_⟩
    obtain ⟨V, hVo, hRV, hVsm⟩ := (hsm t ht).2
    dsimp only at hVsm
    rw [hgt_eq t] at hVsm
    exact ⟨V, hVo, hRV, hVsm⟩
  · intro ε hε
    obtain ⟨t₀, ht₀_pos, ht₀_le, hconv⟩ := hl0.2 2 ε hε
    refine ⟨t₀, ht₀_pos, ht₀_le, fun t ht m hm z hz => ?_⟩
    have h := hconv t ht m hm z hz
    dsimp only at h
    rwa [hgt_eq t, ← hcplx_r1] at h

private theorem truncPsh_step3 {n : ℕ} {Λ : Weight n} {U U' : Set (Cn n)} {r₁ : Cn n → ℝ}
    (hU : IsOpen U) (hr₁_smooth : ContDiffOn ℝ ∞ r₁ U)
    (hU'U : U' ⊆ U) (hU'psc : LeviPscOn r₁ U')
    {t : ℝ} (ht : 0 < t) {z ξ : Cn n}
    (hzU' : weightDilation Λ.recip t z ∈ U')
    (hrt0 : t⁻¹ * r₁ (weightDilation Λ.recip t z) = 0)
    (hd0 : dAt (cplx fun w => t⁻¹ * r₁ (weightDilation Λ.recip t w)) z ξ = 0) :
    r₁ (weightDilation Λ.recip t z) = 0 ∧
    dAt (cplx r₁) (weightDilation Λ.recip t z) (weightDilation Λ.recip t ξ) = 0 ∧
    0 ≤ (LeviForm (fun w => t⁻¹ * r₁ (weightDilation Λ.recip t w)) z ξ ξ).re := by
  let Λt : Cn n → Cn n := weightDilation Λ.recip t
  let rt : Cn n → ℝ := fun w => t⁻¹ * r₁ (Λt w)
  have hr1_0 : r₁ (Λt z) = 0 :=
    (mul_eq_zero.mp hrt0).resolve_left (inv_ne_zero ht.ne')
  have hc2_r1 : ContDiffAt ℝ 2 (cplx r₁) (Λt z) :=
    ((hr₁_smooth.cplx).of_le (by simp)).contDiffAt (hU.mem_nhds (hU'U hzU'))
  have hdf_r1 : DifferentiableAt ℝ (cplx r₁) (Λt z) :=
    hc2_r1.differentiableAt (by norm_num)
  have hΛ_hol : Differentiable ℂ Λt := (dilationCLM Λ.recip t).differentiable
  have hΛ_fd : ∀ v : Cn n, fderiv ℂ Λt z v = Λt v := fun v => by
    change (fderiv ℂ (dilationCLM Λ.recip t : Cn n → Cn n) z) v = dilationCLM Λ.recip t v
    exact congrArg (fun L : Cn n →L[ℂ] Cn n => L v) (dilationCLM Λ.recip t).fderiv
  have hc2_comp : ContDiffAt ℝ 2 (cplx r₁ ∘ Λt) z :=
    hc2_r1.comp z (((dilationCLM Λ.recip t).restrictScalars ℝ).contDiff.contDiffAt)
  have hdf_comp : DifferentiableAt ℝ (cplx r₁ ∘ Λt) z :=
    hc2_comp.differentiableAt (by norm_num)
  have hrt_cplx : cplx rt = fun w => ((t⁻¹ : ℝ) : ℂ) * (cplx r₁ ∘ Λt) w := by
    funext w; simp [cplx, rt]
  have hd_rel : dAt (cplx rt) z ξ = ((t⁻¹ : ℝ) : ℂ) * dAt (cplx r₁) (Λt z) (Λt ξ) := by
    rw [hrt_cplx, dAt_const_mul _ hdf_comp, dAt_comp_holomorphic hdf_r1 (hΛ_hol z), hΛ_fd ξ]
  have htinv_ne : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero ht.ne'
  have hd1_0 : dAt (cplx r₁) (Λt z) (Λt ξ) = 0 :=
    (mul_eq_zero.mp (hd_rel.symm.trans hd0)).resolve_left htinv_ne
  have hlevi_rel : LeviForm rt z ξ ξ =
      ((t⁻¹ : ℝ) : ℂ) * leviAt (cplx r₁) (Λt z) (Λt ξ) (Λt ξ) := by
    change leviAt (cplx rt) z ξ ξ = _
    rw [hrt_cplx, leviAt_const_mul _ hc2_comp,
      leviAt_comp_holomorphic isOpen_univ hΛ_hol.differentiableOn (Set.mem_univ z) hc2_r1,
      hΛ_fd ξ]
  have hre : (LeviForm rt z ξ ξ).re = t⁻¹ * (leviAt (cplx r₁) (Λt z) (Λt ξ) (Λt ξ)).re := by
    rw [hlevi_rel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpsc_pt : 0 ≤ (leviAt (cplx r₁) (Λt z) (Λt ξ) (Λt ξ)).re :=
    hU'psc (Λt z) hzU' hr1_0 (Λt ξ) hd1_0
  exact ⟨hr1_0, hd1_0, hre ▸ mul_nonneg (inv_nonneg.mpr ht.le) hpsc_pt⟩

private theorem truncPsh_step4 {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0)
    {r1Tilde p₁ : Cn n → ℝ}
    (hr1_decomp : ∀ z : Cn n, r1Tilde z = 2 * (c * z i₀).re + p₁ z)
    (hp1_shift : ∀ (z : Cn n) (w : ℂ), p₁ (z + w • Cn.e i₀) = p₁ z)
    (hdz_i0 : ∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c)
    (hdz_ne : ∀ j : Fin n, j ≠ i₀ → ∀ z : Cn n,
      dz j (cplx r1Tilde) z = dz j (cplx p₁) (projPrimeFn i₀ z))
    (z' ξ' : Cn n) :
    projPrimeFn i₀ (z0Vec i₀ c p₁ z') = projPrimeFn i₀ z' ∧
    projPrimeFn i₀ (xiVec i₀ c p₁ z' ξ') = projPrimeFn i₀ ξ' ∧
    r1Tilde (z0Vec i₀ c p₁ z') = 0 ∧
    dAt (cplx r1Tilde) (z0Vec i₀ c p₁ z') (xiVec i₀ c p₁ z' ξ') = 0 := by
  let z0 := z0Vec i₀ c p₁ z'
  let xi := xiVec i₀ c p₁ z' ξ'
  have hpz0 : projPrimeFn i₀ z0 = projPrimeFn i₀ z' := by
    apply Cn.ext; intro j; by_cases hj : j = i₀ <;> simp [z0, z0Vec, hj]
  have hpxi : projPrimeFn i₀ xi = projPrimeFn i₀ ξ' := by
    apply Cn.ext; intro j; by_cases hj : j = i₀ <;> simp [xi, xiVec, hj]
  have hz0_shift :
      z0 = projPrimeFn i₀ z' + (-(p₁ (projPrimeFn i₀ z') : ℂ) / (2 * c)) • Cn.e i₀ := by
    apply Cn.ext; intro j
    by_cases hj : j = i₀ <;> simp [z0, z0Vec, hj]
  have hp1_z0 : p₁ z0 = p₁ (projPrimeFn i₀ z') := by
    rw [hz0_shift, hp1_shift]
  have hr1_z0 : r1Tilde z0 = 0 := by
    rw [hr1_decomp z0, hp1_z0]
    have hz0_i0 : z0 i₀ = -(p₁ (projPrimeFn i₀ z') : ℂ) / (2 * c) := by simp [z0, z0Vec]
    have hmul : c * z0 i₀ = ((-p₁ (projPrimeFn i₀ z') / 2 : ℝ) : ℂ) := by
      rw [hz0_i0]
      have hc2 : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero hc_ne
      field_simp [hc_ne, hc2]
      push_cast
      ring
    rw [hmul, Complex.ofReal_re]
    ring
  have hd_z0 : dAt (cplx r1Tilde) z0 xi = 0 := by
    rw [dAt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi0_term : dz i₀ (cplx r1Tilde) z0 * xi i₀ =
        -(∑ k ∈ Finset.univ.erase i₀,
          dz k (cplx p₁) (projPrimeFn i₀ z') * projPrimeFn i₀ ξ' k) := by
      rw [hdz_i0 z0]
      have hxi0 : xi i₀ = -c⁻¹ *
          ∑ k ∈ Finset.univ.erase i₀,
            dz k (cplx p₁) (projPrimeFn i₀ z') * projPrimeFn i₀ ξ' k := by
        simp [xi, xiVec]
      rw [hxi0]
      field_simp [hc_ne]
    have hrest_eq :
        ∑ k ∈ Finset.univ.erase i₀, dz k (cplx r1Tilde) z0 * xi k =
          ∑ k ∈ Finset.univ.erase i₀,
            dz k (cplx p₁) (projPrimeFn i₀ z') * projPrimeFn i₀ ξ' k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k ≠ i₀ := Finset.ne_of_mem_erase hk
      rw [hdz_ne k hkne z0, hpz0]
      simp [xi, xiVec, hkne]
    rw [hi0_term, hrest_eq, neg_add_cancel]
  exact ⟨hpz0, hpxi, hr1_z0, hd_z0⟩

private theorem unitNormal_props {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0) :
    0 < ‖c‖ ∧
    ‖unitNormal c‖ = 1 ∧
    ‖unitNormal c • (Cn.e i₀ : Cn n)‖ = 1 ∧
    c * unitNormal c = ((‖c‖ : ℝ) : ℂ) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hu_norm : ‖unitNormal c‖ = 1 := by
    simp [unitNormal, div_self hc_pos.ne']
  have hue_norm : ‖unitNormal c • (Cn.e i₀ : Cn n)‖ = 1 := by
    rw [norm_smul, hu_norm, one_mul, norm_cn_e]
  have hcu : c * unitNormal c = ((‖c‖ : ℝ) : ℂ) := by
    unfold unitNormal
    have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    calc c * (conj c / ((‖c‖ : ℝ) : ℂ))
        = (c * conj c) / ((‖c‖ : ℝ) : ℂ) := (mul_div_assoc c (conj c) _).symm
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) / ((‖c‖ : ℝ) : ℂ) := by rw [hcc]
      _ = ((‖c‖ : ℝ) : ℂ) := by push_cast; field_simp [hne]
  exact ⟨hc_pos, hu_norm, hue_norm, hcu⟩

private theorem truncPsh_step5 {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0)
    {U' : Set (Cn n)} (hU' : IsOpen U') (h0U' : (0 : Cn n) ∈ U')
    {Λt : ℝ → Cn n → Cn n} {rt : ℝ → Cn n → ℝ} {r1Tilde p₁ : Cn n → ℝ}
    (hr1_smooth : ContDiff ℝ ∞ r1Tilde) (hr1_c_smooth : ContDiff ℝ ∞ (cplx r1Tilde))
    (hr1_decomp : ∀ z : Cn n, r1Tilde z = 2 * (c * z i₀).re + p₁ z)
    (hp1_shift : ∀ (z : Cn n) (w : ℂ), p₁ (z + w • Cn.e i₀) = p₁ z)
    (hstep2 : ∀ R : ℝ, 0 < R →
      (∀ ρ : ℝ, 0 < ρ →
        ∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
            Λt t z ∈ Metric.ball (0 : Cn n) ρ) ∧
      (∃ t_sm : ℝ, 0 < t_sm ∧ t_sm ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t_sm,
          ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
            ContDiffOn ℝ ∞ (cplx (rt t)) V) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ 2, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
            ‖iteratedFDeriv ℝ m (cplx (rt t)) z -
              iteratedFDeriv ℝ m (cplx r1Tilde) z‖ ≤ ε))
    {z0 : Cn n} (hr1_z0 : r1Tilde z0 = 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ z ∈ Metric.closedBall z0 1, Λt t z ∈ U') ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) t₁,
        ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall z0 1 ⊆ V ∧
          ContDiffOn ℝ ∞ (cplx (rt t)) V) ∧
      Filter.Tendsto (epsFn z0 rt r1Tilde) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) t₁,
        0 ≤ epsFn z0 rt r1Tilde t ∧ ∀ m ≤ 2, ∀ z ∈ Metric.closedBall z0 1,
          ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖ ≤ epsFn z0 rt r1Tilde t) ∧
      (∀ x : ℝ,
        sliceG i₀ c z0 r1Tilde x = 2 * ‖c‖ * x ∧
          deriv (sliceG i₀ c z0 r1Tilde) x = 2 * ‖c‖) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) t₁,
        ContinuousOn (sliceGt i₀ c z0 rt t) (Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |sliceGt i₀ c z0 rt t x - sliceG i₀ c z0 r1Tilde x| ≤ epsFn z0 rt r1Tilde t ∧
          |deriv (sliceGt i₀ c z0 rt t) x - deriv (sliceG i₀ c z0 r1Tilde) x| ≤
            2 * epsFn z0 rt r1Tilde t) := by
  obtain ⟨_, _, hue_norm, hcu⟩ := unitNormal_props i₀ hc_ne
  let R : ℝ := ‖z0‖ + 1
  have hR_pos : 0 < R := by positivity
  have hK_sub_R : Metric.closedBall z0 1 ⊆ Metric.closedBall (0 : Cn n) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - z0) z0
    dsimp only [R]
    linarith
  obtain ⟨ρ_U', hρ_U'_pos, hball_U'⟩ := Metric.isOpen_iff.mp hU' 0 h0U'
  obtain ⟨t_U', ht_U'_pos, ht_U'_le, h_U'⟩ := (hstep2 R hR_pos).1 ρ_U' hρ_U'_pos
  obtain ⟨t_sm, ht_sm_pos, ht_sm_le, h_sm⟩ := (hstep2 R hR_pos).2.1
  obtain ⟨t_b1, ht_b1_pos, _, h_b1⟩ := (hstep2 R hR_pos).2.2 1 zero_lt_one
  let t₁ : ℝ := min t_U' (min t_sm t_b1)
  have ht₁_pos : 0 < t₁ := lt_min ht_U'_pos (lt_min ht_sm_pos ht_b1_pos)
  have ht₁_le : t₁ ≤ 1 := (min_le_left _ _).trans ht_U'_le
  have hK_U' : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ z ∈ Metric.closedBall z0 1, Λt t z ∈ U' := by
    intro t ht z hz
    have ht' : t ∈ Set.Ioc (0 : ℝ) t_U' := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact hball_U' (h_U' t ht' z (hK_sub_R hz))
  have hK_sm : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall z0 1 ⊆ V ∧
        ContDiffOn ℝ ∞ (cplx (rt t)) V := by
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) t_sm :=
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    obtain ⟨V, hVo, hRV, hVsm⟩ := h_sm t ht'
    exact ⟨V, hVo, hK_sub_R.trans hRV, hVsm⟩
  have hiter_sub : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ (m : ℕ), ∀ z ∈ Metric.closedBall z0 1,
      iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z =
        iteratedFDeriv ℝ m (cplx (rt t)) z - iteratedFDeriv ℝ m (cplx r1Tilde) z := by
    intro t ht m z hz
    obtain ⟨V, hVo, hKV, hVsm⟩ := hK_sm t ht
    have hc1 : ContDiffAt ℝ m (cplx (rt t)) z :=
      (hVsm.contDiffAt (hVo.mem_nhds (hKV hz))).of_le (by simp)
    have hc2 : ContDiffAt ℝ m (cplx r1Tilde) z :=
      (hr1_c_smooth.contDiffAt).of_le (by simp)
    exact iteratedFDeriv_sub_apply hc1 hc2
  have heps_ne : ∀ t : ℝ, (epsSetFn z0 rt r1Tilde t).Nonempty := fun t =>
    ⟨‖iteratedFDeriv ℝ 0 (cplx (rt t) - cplx r1Tilde) z0‖, 0, Nat.zero_le 2, z0,
      Metric.mem_closedBall_self zero_le_one, rfl⟩
  have heps_bdd : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, BddAbove (epsSetFn z0 rt r1Tilde t) := by
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) t_b1 :=
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨m, hm, z, hz, rfl⟩
    rw [hiter_sub t ht m z hz]
    exact h_b1 t ht' m hm z (hK_sub_R hz)
  have heps_bound : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      0 ≤ epsFn z0 rt r1Tilde t ∧ ∀ m ≤ 2, ∀ z ∈ Metric.closedBall z0 1,
        ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖ ≤ epsFn z0 rt r1Tilde t := by
    intro t ht
    have hmem : ∀ m ≤ 2, ∀ z ∈ Metric.closedBall z0 1,
        ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖ ≤ epsFn z0 rt r1Tilde t :=
      fun m hm z hz => le_csSup (heps_bdd t ht) ⟨m, hm, z, hz, rfl⟩
    exact ⟨(norm_nonneg _).trans (hmem 0 (Nat.zero_le 2) z0
      (Metric.mem_closedBall_self zero_le_one)), hmem⟩
  have heps_tendsto :
      Filter.Tendsto (epsFn z0 rt r1Tilde) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨t₀, ht₀_pos, _, hconv⟩ := (hstep2 R hR_pos).2.2 (ε / 2) (half_pos hε)
    refine ⟨min t₁ t₀, lt_min ht₁_pos ht₀_pos, fun t ht_gt ht_dist => ?_⟩
    have ht_pos : 0 < t := ht_gt
    have ht_lt : t < min t₁ t₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
      exact ht_dist
    have ht1' : t ∈ Set.Ioc (0 : ℝ) t₁ := ⟨ht_pos, ht_lt.le.trans (min_le_left _ _)⟩
    have ht0' : t ∈ Set.Ioc (0 : ℝ) t₀ := ⟨ht_pos, ht_lt.le.trans (min_le_right _ _)⟩
    have hle_half : epsFn z0 rt r1Tilde t ≤ ε / 2 := by
      refine csSup_le (heps_ne t) ?_
      rintro _ ⟨m, hm, z, hz, rfl⟩
      rw [hiter_sub t ht1' m z hz]
      exact hconv t ht0' m hm z (hK_sub_R hz)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heps_bound t ht1').1]
    linarith
  have hg_val : ∀ x : ℝ, sliceG i₀ c z0 r1Tilde x = (2 * ‖c‖) * x := by
    intro x
    unfold sliceG
    have hsm :
        (x : ℝ) • (unitNormal c • (Cn.e i₀ : Cn n)) =
          ((x : ℂ) * unitNormal c) • Cn.e i₀ := by
      rw [← Complex.coe_smul, smul_smul]
    rw [hsm, hr1_decomp, hp1_shift]
    have hi0_coord :
        (z0 + ((x : ℂ) * unitNormal c) • Cn.e i₀) i₀ = z0 i₀ + (x : ℂ) * unitNormal c := by
      simp
    rw [hi0_coord, mul_add, Complex.add_re]
    have h0 := hr1_z0
    rw [hr1_decomp z0] at h0
    have hxu : c * ((x : ℂ) * unitNormal c) = ((‖c‖ * x : ℝ) : ℂ) := by
      calc c * ((x : ℂ) * unitNormal c) = (x : ℂ) * (c * unitNormal c) := by ring
        _ = (x : ℂ) * ((‖c‖ : ℝ) : ℂ) := by rw [hcu]
        _ = ((‖c‖ * x : ℝ) : ℂ) := by push_cast; ring
    rw [hxu, Complex.ofReal_re]
    linarith
  have hg_eq : ∀ x : ℝ,
      sliceG i₀ c z0 r1Tilde x = 2 * ‖c‖ * x ∧
        deriv (sliceG i₀ c z0 r1Tilde) x = 2 * ‖c‖ := by
    have hg_fun : sliceG i₀ c z0 r1Tilde = fun x : ℝ => (2 * ‖c‖) * x := funext hg_val
    intro x
    refine ⟨hg_val x, ?_⟩
    rw [hg_fun]
    exact (((hasDerivAt_id x).const_mul (2 * ‖c‖)).congr_deriv (mul_one _)).deriv
  let γ : ℝ → Cn n := fun x => z0 + (x : ℝ) • (unitNormal c • Cn.e i₀)
  have hγ_deriv : ∀ x : ℝ, HasDerivAt γ (unitNormal c • Cn.e i₀) x := fun x => by
    simpa [γ] using ((hasDerivAt_id x).smul_const (unitNormal c • Cn.e i₀)).const_add z0
  have hγ_mem_K : ∀ x ∈ Set.Icc (-1 : ℝ) 1, γ x ∈ Metric.closedBall z0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : γ x - z0 = (x : ℝ) • (unitNormal c • Cn.e i₀) := by simp [γ]
    rw [hsub, norm_smul, Real.norm_eq_abs, hue_norm, mul_one]
    exact abs_le.mpr hx
  have hgt_est : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      ContinuousOn (sliceGt i₀ c z0 rt t) (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |sliceGt i₀ c z0 rt t x - sliceG i₀ c z0 r1Tilde x| ≤ epsFn z0 rt r1Tilde t ∧
        |deriv (sliceGt i₀ c z0 rt t) x - deriv (sliceG i₀ c z0 r1Tilde) x| ≤
          2 * epsFn z0 rt r1Tilde t := by
    intro t ht
    obtain ⟨V, hVo, hKV, hVsm⟩ := hK_sm t ht
    have hrt_sm_real : ContDiffOn ℝ ∞ (rt t) V :=
      Complex.reCLM.contDiff.comp_contDiffOn hVsm
    have hgt_hd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt (sliceGt i₀ c z0 rt t)
          (fderiv ℝ (rt t) (γ x) (unitNormal c • Cn.e i₀)) x := by
      intro x hx
      have hdrt : DifferentiableAt ℝ (rt t) (γ x) :=
        (hrt_sm_real.contDiffAt (hVo.mem_nhds (hKV (hγ_mem_K x hx)))).differentiableAt (by simp)
      exact hdrt.hasFDerivAt.comp_hasDerivAt x (hγ_deriv x)
    have hg_hd : ∀ x : ℝ,
        HasDerivAt (sliceG i₀ c z0 r1Tilde)
          (fderiv ℝ r1Tilde (γ x) (unitNormal c • Cn.e i₀)) x := fun x =>
      (hr1_smooth.differentiable (by simp) (γ x)).hasFDerivAt.comp_hasDerivAt x (hγ_deriv x)
    have hcont : ContinuousOn (sliceGt i₀ c z0 rt t) (Set.Icc (-1 : ℝ) 1) := fun x hx =>
      (hgt_hd x hx).continuousAt.continuousWithinAt
    refine ⟨hcont, fun x hx => ?_⟩
    have hγK : γ x ∈ Metric.closedBall z0 1 := hγ_mem_K x hx
    have heps0 : 0 ≤ epsFn z0 rt r1Tilde t := (heps_bound t ht).1
    refine ⟨?_, ?_⟩
    · have h0 := (heps_bound t ht).2 0 (Nat.zero_le 2) (γ x) hγK
      rw [norm_iteratedFDeriv_zero] at h0
      have heq : ‖(cplx (rt t) - cplx r1Tilde) (γ x)‖ =
          |sliceGt i₀ c z0 rt t x - sliceG i₀ c z0 r1Tilde x| := by
        change ‖((sliceGt i₀ c z0 rt t x : ℂ) - (sliceG i₀ c z0 r1Tilde x : ℂ))‖ = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rwa [← heq]
    · rw [(hgt_hd x hx).deriv, (hg_hd x).deriv]
      have hd1 : DifferentiableAt ℝ (cplx (rt t)) (γ x) :=
        (hVsm.contDiffAt (hVo.mem_nhds (hKV hγK))).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (cplx r1Tilde) (γ x) :=
        hr1_c_smooth.differentiable (by simp) (γ x)
      have hfd_sub : fderiv ℝ (cplx (rt t) - cplx r1Tilde) (γ x) =
          fderiv ℝ (cplx (rt t)) (γ x) - fderiv ℝ (cplx r1Tilde) (γ x) :=
        (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
      have hval_eq :
          ((fderiv ℝ (rt t) (γ x) (unitNormal c • Cn.e i₀) -
            fderiv ℝ r1Tilde (γ x) (unitNormal c • Cn.e i₀) : ℝ) : ℂ) =
            fderiv ℝ (cplx (rt t) - cplx r1Tilde) (γ x) (unitNormal c • Cn.e i₀) := by
        rw [hfd_sub, sub_apply, fderiv_cplx, fderiv_cplx, Complex.ofReal_sub]
      have hnorm_eq :
          |fderiv ℝ (rt t) (γ x) (unitNormal c • Cn.e i₀) -
            fderiv ℝ r1Tilde (γ x) (unitNormal c • Cn.e i₀)| =
            ‖fderiv ℝ (cplx (rt t) - cplx r1Tilde) (γ x) (unitNormal c • Cn.e i₀)‖ := by
        rw [← hval_eq, Complex.norm_real, Real.norm_eq_abs]
      have h1 := (heps_bound t ht).2 1 (by decide) (γ x) hγK
      rw [norm_iteratedFDeriv_one] at h1
      have hop :=
        (fderiv ℝ (cplx (rt t) - cplx r1Tilde) (γ x)).le_opNorm (unitNormal c • Cn.e i₀)
      rw [hue_norm, mul_one] at hop
      linarith
  exact ⟨t₁, ht₁_pos, ht₁_le, hK_U', hK_sm, heps_tendsto, heps_bound, hg_eq, hgt_est⟩

private theorem truncPsh_step6 {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0)
    {z0 : Cn n} {rt : ℝ → Cn n → ℝ} {r1Tilde : Cn n → ℝ}
    {t₁ : ℝ} (ht₁_pos : 0 < t₁)
    (heps_tendsto : Filter.Tendsto (epsFn z0 rt r1Tilde)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hg_eq : ∀ x : ℝ,
      sliceG i₀ c z0 r1Tilde x = 2 * ‖c‖ * x ∧
        deriv (sliceG i₀ c z0 r1Tilde) x = 2 * ‖c‖)
    (hgt_est : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      ContinuousOn (sliceGt i₀ c z0 rt t) (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |sliceGt i₀ c z0 rt t x - sliceG i₀ c z0 r1Tilde x| ≤ epsFn z0 rt r1Tilde t ∧
        |deriv (sliceGt i₀ c z0 rt t) x - deriv (sliceG i₀ c z0 r1Tilde) x| ≤
          2 * epsFn z0 rt r1Tilde t) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ t ∈ Set.Ioc (0 : ℝ) t₁, epsFn z0 rt r1Tilde t < min (‖c‖ * δ) (‖c‖ / 2) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖c‖ ≤ deriv (sliceGt i₀ c z0 rt t) x) ∧
        sliceGt i₀ c z0 rt t (-δ) < 0 ∧ 0 < sliceGt i₀ c z0 rt t δ ∧
        (∃! x : ℝ, x ∈ Set.Ioo (-δ) δ ∧ sliceGt i₀ c z0 rt t x = 0) ∧
        xtFn i₀ c z0 rt t ∈ Set.Ioo (-δ) δ ∧
        sliceGt i₀ c z0 rt t (xtFn i₀ c z0 rt t) = 0) ∧
    Filter.Tendsto (xtFn i₀ c z0 rt) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (ztFn i₀ c z0 rt) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z0) ∧
    (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∈ Set.Ioc (0 : ℝ) t₁ ∧
      ztFn i₀ c z0 rt t ∈ Metric.closedBall z0 1 ∧
      rt t (ztFn i₀ c z0 rt t) = 0) := by
  obtain ⟨hc_pos, _, hue_norm, _⟩ := unitNormal_props i₀ hc_ne
  have h_core : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ t ∈ Set.Ioc (0 : ℝ) t₁, epsFn z0 rt r1Tilde t < min (‖c‖ * δ) (‖c‖ / 2) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖c‖ ≤ deriv (sliceGt i₀ c z0 rt t) x) ∧
        sliceGt i₀ c z0 rt t (-δ) < 0 ∧ 0 < sliceGt i₀ c z0 rt t δ ∧
        (∃! x : ℝ, x ∈ Set.Ioo (-δ) δ ∧ sliceGt i₀ c z0 rt t x = 0) ∧
        xtFn i₀ c z0 rt t ∈ Set.Ioo (-δ) δ ∧
        sliceGt i₀ c z0 rt t (xtFn i₀ c z0 rt t) = 0 := by
    intro δ hδ_pos hδ_le t ht heps_lt
    have heps_c2 : epsFn z0 rt r1Tilde t < ‖c‖ / 2 := lt_of_lt_of_le heps_lt (min_le_right _ _)
    have heps_cd : epsFn z0 rt r1Tilde t < ‖c‖ * δ := lt_of_lt_of_le heps_lt (min_le_left _ _)
    obtain ⟨hcont1, hest1⟩ := hgt_est t ht
    have hderiv_ge : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖c‖ ≤ deriv (sliceGt i₀ c z0 rt t) x := by
      intro x hx
      have hd := (hest1 x hx).2
      rw [(hg_eq x).2, abs_sub_le_iff] at hd
      linarith
    have hmono1 : StrictMonoOn (sliceGt i₀ c z0 rt t) (Set.Icc (-1 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hcont1 fun x hx =>
        lt_of_lt_of_le hc_pos (hderiv_ge x (interior_subset hx))
    have hneg_1 : sliceGt i₀ c z0 rt t (-1) < 0 := by
      have hv := (hest1 (-1) ⟨le_rfl, by norm_num⟩).1
      rw [(hg_eq (-1)).1, abs_sub_le_iff] at hv
      linarith
    have hpos_1 : 0 < sliceGt i₀ c z0 rt t 1 := by
      have hv := (hest1 1 ⟨by norm_num, le_rfl⟩).1
      rw [(hg_eq 1).1, abs_sub_le_iff] at hv
      linarith
    have hex1 : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, sliceGt i₀ c z0 rt t x = 0 :=
      Catlin.Cited.ivt_b (by norm_num) hcont1 hneg_1 hpos_1
    have hxt_spec : xtFn i₀ c z0 rt t ∈ Set.Ioo (-1 : ℝ) 1 ∧
        sliceGt i₀ c z0 rt t (xtFn i₀ c z0 rt t) = 0 := by
      unfold xtFn
      simp only [hex1, ↓reduceDIte]
      exact Classical.choose_spec hex1
    have hneg_d : sliceGt i₀ c z0 rt t (-δ) < 0 := by
      have hv := (hest1 (-δ) ⟨by linarith, by linarith⟩).1
      rw [(hg_eq (-δ)).1, abs_sub_le_iff] at hv
      linarith
    have hpos_d : 0 < sliceGt i₀ c z0 rt t δ := by
      have hv := (hest1 δ ⟨by linarith, hδ_le⟩).1
      rw [(hg_eq δ).1, abs_sub_le_iff] at hv
      linarith
    have hsub_d : Set.Icc (-δ) δ ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc (by linarith) hδ_le
    have hexu_d : ∃! x : ℝ, x ∈ Set.Ioo (-δ) δ ∧ sliceGt i₀ c z0 rt t x = 0 :=
      Catlin.Cited.ivt_unique_Ioo (by linarith) (hcont1.mono hsub_d)
        (hmono1.mono hsub_d) hneg_d hpos_d
    obtain ⟨x_d, hx_d_mem, hx_d_zero⟩ := hexu_d.exists
    have hxt_eq_xd : xtFn i₀ c z0 rt t = x_d :=
      Catlin.Cited.ivt_c hmono1 (Set.Ioo_subset_Icc_self hxt_spec.1)
        (hsub_d (Set.Ioo_subset_Icc_self hx_d_mem)) hxt_spec.2 hx_d_zero
    exact ⟨hderiv_ge, hneg_d, hpos_d, hexu_d, hxt_eq_xd ▸ hx_d_mem, hxt_spec.2⟩
  have hev_Ioc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) t₁ :=
    eventually_nhdsWithin_iff.mpr
      (((isOpen_lt continuous_id continuous_const).eventually_mem ht₁_pos).mono
        fun t hlt hgt => ⟨hgt, hlt.le⟩)
  have hxt_tendsto : Filter.Tendsto (xtFn i₀ c z0 rt)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
    have hmin_pos : 0 < min (‖c‖ * δ) (‖c‖ / 2) :=
      lt_min (mul_pos hc_pos hδ_pos) (half_pos hc_pos)
    have hev_eps : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        epsFn z0 rt r1Tilde t < min (‖c‖ * δ) (‖c‖ / 2) :=
      heps_tendsto.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hmin_pos)
    filter_upwards [hev_Ioc, hev_eps] with t ht heps_t
    have hmem := (h_core δ hδ_pos hδ_le1 t ht heps_t).2.2.2.2.1
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hzt_tendsto : Filter.Tendsto (ztFn i₀ c z0 rt)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z0) := by
    unfold ztFn
    simpa using (hxt_tendsto.smul_const (unitNormal c • Cn.e i₀)).const_add z0
  have hev_zt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∈ Set.Ioc (0 : ℝ) t₁ ∧
      ztFn i₀ c z0 rt t ∈ Metric.closedBall z0 1 ∧
      rt t (ztFn i₀ c z0 rt t) = 0 := by
    have hmin1_pos : 0 < min (‖c‖ * 1) (‖c‖ / 2) :=
      lt_min (mul_pos hc_pos zero_lt_one) (half_pos hc_pos)
    have hev_eps1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        epsFn z0 rt r1Tilde t < min (‖c‖ * 1) (‖c‖ / 2) :=
      heps_tendsto.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hmin1_pos)
    filter_upwards [hev_Ioc, hev_eps1] with t ht heps1
    obtain ⟨_, _, _, _, hxt1, hgt0⟩ := h_core 1 zero_lt_one le_rfl t ht heps1
    have hztK : ztFn i₀ c z0 rt t ∈ Metric.closedBall z0 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : ztFn i₀ c z0 rt t - z0 =
          (xtFn i₀ c z0 rt t : ℝ) • (unitNormal c • Cn.e i₀) := by simp [ztFn]
      rw [hsub, norm_smul, Real.norm_eq_abs, hue_norm, mul_one]
      exact abs_le.mpr (Set.Ioo_subset_Icc_self hxt1)
    exact ⟨ht, hztK, hgt0⟩
  exact ⟨h_core, hxt_tendsto, hzt_tendsto, hev_zt⟩

private theorem truncPsh_step7 {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0)
    {r1Tilde p₁ : Cn n → ℝ} {rt : ℝ → Cn n → ℝ}
    (hr1_c_smooth : ContDiff ℝ ∞ (cplx r1Tilde))
    (hcont_dz : ∀ j : Fin n, Continuous (dz j (cplx r1Tilde)))
    (hdz_i0 : ∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c)
    (hdz_ne : ∀ j : Fin n, j ≠ i₀ → ∀ z : Cn n,
      dz j (cplx r1Tilde) z = dz j (cplx p₁) (projPrimeFn i₀ z))
    {z' ξ' z0 : Cn n} (hpz0 : projPrimeFn i₀ z0 = projPrimeFn i₀ z')
    {zt : ℝ → Cn n} {t₁ : ℝ}
    (hKt_sm : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall z0 1 ⊆ V ∧
        ContDiffOn ℝ ∞ (cplx (rt t)) V)
    (heps_tendsto : Filter.Tendsto (epsFn z0 rt r1Tilde)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (heps_bound : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      0 ≤ epsFn z0 rt r1Tilde t ∧ ∀ m ≤ 2, ∀ z ∈ Metric.closedBall z0 1,
        ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖ ≤ epsFn z0 rt r1Tilde t)
    (hzt_tendsto : Filter.Tendsto zt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z0))
    (hev_zt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∈ Set.Ioc (0 : ℝ) t₁ ∧ zt t ∈ Metric.closedBall z0 1 ∧ rt t (zt t) = 0) :
    (∀ j : Fin n,
      Filter.Tendsto (fun t => dz j (cplx (rt t)) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (dz j (cplx r1Tilde) z0))) ∧
    Filter.Tendsto (fun t => dz i₀ (cplx (rt t)) (zt t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) ∧
    (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dAt (cplx (rt t)) (zt t) (xitFn i₀ rt zt ξ' t) = 0) ∧
    Filter.Tendsto (xitFn i₀ rt zt ξ')
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (xiVec i₀ c p₁ z' ξ')) := by
  have hdz_tend : ∀ j : Fin n,
      Filter.Tendsto (fun t => dz j (cplx (rt t)) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (dz j (cplx r1Tilde) z0)) := by
    intro j
    have htend_base : Filter.Tendsto (fun t => dz j (cplx r1Tilde) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (dz j (cplx r1Tilde) z0)) :=
      ((hcont_dz j).tendsto z0).comp hzt_tendsto
    have htend_diff : Filter.Tendsto
        (fun t => dz j (cplx (rt t)) (zt t) - dz j (cplx r1Tilde) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ heps_tendsto
      filter_upwards [hev_zt] with t ⟨ht, hztK, _⟩
      obtain ⟨V, hVo, hKV, hVsm⟩ := hKt_sm t ht
      have hd1 : DifferentiableAt ℝ (cplx (rt t)) (zt t) :=
        (hVsm.contDiffAt (hVo.mem_nhds (hKV hztK))).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (cplx r1Tilde) (zt t) :=
        hr1_c_smooth.differentiable (by simp) (zt t)
      rw [← dz_sub_at hd1 hd2 j]
      exact (norm_dz_le_iteratedFDeriv_one _ (zt t) j).trans
        ((heps_bound t ht).2 1 (by decide) (zt t) hztK)
    simpa [sub_add_cancel] using htend_diff.add htend_base
  have hdz_i0_tend : Filter.Tendsto (fun t => dz i₀ (cplx (rt t)) (zt t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) := by
    simpa [hdz_i0 z0] using hdz_tend i₀
  have hev_dz_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dz i₀ (cplx (rt t)) (zt t) ≠ 0 :=
    hdz_i0_tend.eventually (isOpen_ne.mem_nhds hc_ne)
  have hev_dAt0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dAt (cplx (rt t)) (zt t) (xitFn i₀ rt zt ξ' t) = 0 := by
    filter_upwards [hev_dz_ne] with t hne
    rw [dAt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi0_eq : dz i₀ (cplx (rt t)) (zt t) * xitFn i₀ rt zt ξ' t i₀ =
        -(∑ k ∈ Finset.univ.erase i₀,
          dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k) := by
      have hx0 : xitFn i₀ rt zt ξ' t i₀ =
          -(∑ k ∈ Finset.univ.erase i₀, dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k) /
            dz i₀ (cplx (rt t)) (zt t) := by
        simp [xitFn]
      rw [hx0, mul_div_cancel₀ _ hne]
    have hrest_eq :
        ∑ k ∈ Finset.univ.erase i₀, dz k (cplx (rt t)) (zt t) * xitFn i₀ rt zt ξ' t k =
          ∑ k ∈ Finset.univ.erase i₀, dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [xitFn, Finset.ne_of_mem_erase hk]
    rw [hi0_eq, hrest_eq, neg_add_cancel]
  have hxit_tend : Filter.Tendsto (xitFn i₀ rt zt ξ')
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (xiVec i₀ c p₁ z' ξ')) := by
    let xitCoord : ℝ → Fin n → ℂ := fun t j => xitFn i₀ rt zt ξ' t j
    let xiCoord : Fin n → ℂ := fun j => xiVec i₀ c p₁ z' ξ' j
    have hcoord_tend : Filter.Tendsto xitCoord
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds xiCoord) := by
      rw [tendsto_pi_nhds]
      intro j
      by_cases hj : j = i₀
      · rw [hj]
        have hsum_tend : Filter.Tendsto
            (fun t => ∑ k ∈ Finset.univ.erase i₀,
              dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhds (∑ k ∈ Finset.univ.erase i₀,
              dz k (cplx r1Tilde) z0 * projPrimeFn i₀ ξ' k)) :=
          tendsto_finsetSum _ fun k _ => (hdz_tend k).mul tendsto_const_nhds
        have hsum_eq :
            (∑ k ∈ Finset.univ.erase i₀, dz k (cplx r1Tilde) z0 * projPrimeFn i₀ ξ' k) =
              ∑ k ∈ Finset.univ.erase i₀,
                dz k (cplx p₁) (projPrimeFn i₀ z') * projPrimeFn i₀ ξ' k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hdz_ne k (Finset.ne_of_mem_erase hk) z0, hpz0]
        have hdiv : Filter.Tendsto
            (fun t => -(∑ k ∈ Finset.univ.erase i₀,
              dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k) /
              dz i₀ (cplx (rt t)) (zt t))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhds (-(∑ k ∈ Finset.univ.erase i₀,
              dz k (cplx r1Tilde) z0 * projPrimeFn i₀ ξ' k) / c)) :=
          (hsum_tend.neg).div hdz_i0_tend hc_ne
        have hlim_eq :
            -(∑ k ∈ Finset.univ.erase i₀, dz k (cplx r1Tilde) z0 * projPrimeFn i₀ ξ' k) / c =
              xiCoord i₀ := by
          rw [hsum_eq]
          dsimp only [xiCoord, xiVec]
          simp only [↓reduceIte]
          ring
        have hfun_eq :
            (fun t => xitCoord t i₀) =
              fun t => -(∑ k ∈ Finset.univ.erase i₀,
                dz k (cplx (rt t)) (zt t) * projPrimeFn i₀ ξ' k) /
                dz i₀ (cplx (rt t)) (zt t) := by
          funext t; dsimp only [xitCoord, xitFn]; simp only [↓reduceIte]
        rw [hfun_eq, ← hlim_eq]
        exact hdiv
      · have hxi_j : xiCoord j = projPrimeFn i₀ ξ' j := by simp [xiCoord, xiVec, hj]
        have hfun_j : (fun t => xitCoord t j) = fun _ => projPrimeFn i₀ ξ' j := by
          funext t; simp [xitCoord, xitFn, hj]
        rw [hfun_j, hxi_j]
        exact tendsto_const_nhds
    have hxit_mk : (fun t => Cn.mk (xitCoord t)) = xitFn i₀ rt zt ξ' := by
      funext t; apply Cn.ext; intro j; rfl
    have hxi_mk : Cn.mk xiCoord = xiVec i₀ c p₁ z' ξ' := by
      apply Cn.ext; intro j; rfl
    have hcont_mk : Continuous (Cn.mk : (Fin n → ℂ) → Cn n) :=
      PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)
    rw [← hxit_mk, ← hxi_mk]
    exact (hcont_mk.tendsto xiCoord).comp hcoord_tend
  exact ⟨hdz_tend, hdz_i0_tend, hev_dAt0, hxit_tend⟩

private theorem truncPsh_step8 {n : ℕ} {U' : Set (Cn n)}
    {Λt : ℝ → Cn n → Cn n} {rt : ℝ → Cn n → ℝ} {r1Tilde : Cn n → ℝ}
    (hr1_c_smooth : ContDiff ℝ ∞ (cplx r1Tilde))
    (hcont_dz2 : ∀ j k : Fin n, Continuous (dz j (dzbar k (cplx r1Tilde))))
    (hstep3 : ∀ {t : ℝ}, 0 < t → ∀ {z ξ : Cn n},
      Λt t z ∈ U' → rt t z = 0 → dAt (cplx (rt t)) z ξ = 0 →
        0 ≤ (LeviForm (rt t) z ξ ξ).re)
    {z0 xi : Cn n} {zt xit : ℝ → Cn n} {t₁ : ℝ}
    (hKt_U' : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ z ∈ Metric.closedBall z0 1, Λt t z ∈ U')
    (hKt_sm : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall z0 1 ⊆ V ∧
        ContDiffOn ℝ ∞ (cplx (rt t)) V)
    (heps_tendsto : Filter.Tendsto (epsFn z0 rt r1Tilde)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (heps_bound : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      0 ≤ epsFn z0 rt r1Tilde t ∧ ∀ m ≤ 2, ∀ z ∈ Metric.closedBall z0 1,
        ‖iteratedFDeriv ℝ m (cplx (rt t) - cplx r1Tilde) z‖ ≤ epsFn z0 rt r1Tilde t)
    (hzt_tendsto : Filter.Tendsto zt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z0))
    (hev_zt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∈ Set.Ioc (0 : ℝ) t₁ ∧ zt t ∈ Metric.closedBall z0 1 ∧ rt t (zt t) = 0)
    (hev_dAt0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dAt (cplx (rt t)) (zt t) (xit t) = 0)
    (hxit_tend : Filter.Tendsto xit (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds xi)) :
    (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (LeviForm (rt t) (zt t) (xit t) (xit t)).re) ∧
    Filter.Tendsto (fun t => (LeviForm (rt t) (zt t) (xit t) (xit t)).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (LeviForm r1Tilde z0 xi xi).re) ∧
    0 ≤ (LeviForm r1Tilde z0 xi xi).re := by
  have hev_psc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (LeviForm (rt t) (zt t) (xit t) (xit t)).re := by
    filter_upwards [hev_zt, hev_dAt0] with t ⟨ht, hztK, hrt0⟩ hd0
    exact hstep3 ht.1 (hKt_U' t ht (zt t) hztK) hrt0 hd0
  have hdz2_tend : ∀ j k : Fin n,
      Filter.Tendsto (fun t => dz j (dzbar k (cplx (rt t))) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (dz j (dzbar k (cplx r1Tilde)) z0)) := by
    intro j k
    have htend_base : Filter.Tendsto (fun t => dz j (dzbar k (cplx r1Tilde)) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (dz j (dzbar k (cplx r1Tilde)) z0)) :=
      ((hcont_dz2 j k).tendsto z0).comp hzt_tendsto
    have htend_diff : Filter.Tendsto
        (fun t => dz j (dzbar k (cplx (rt t))) (zt t) -
          dz j (dzbar k (cplx r1Tilde)) (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ heps_tendsto
      filter_upwards [hev_zt] with t ⟨ht, hztK, _⟩
      obtain ⟨V, hVo, hKV, hVsm⟩ := hKt_sm t ht
      have hc1 : ContDiffAt ℝ 2 (cplx (rt t)) (zt t) :=
        (hVsm.contDiffAt (hVo.mem_nhds (hKV hztK))).of_le (by simp)
      have hc2 : ContDiffAt ℝ 2 (cplx r1Tilde) (zt t) :=
        (hr1_c_smooth.contDiffAt).of_le (by simp)
      rw [← dz_dzbar_sub_at hc1 hc2 j k]
      exact (norm_dz_dzbar_le_iteratedFDeriv_two (hc1.sub hc2) j k).trans
        ((heps_bound t ht).2 2 le_rfl (zt t) hztK)
    simpa [sub_add_cancel] using htend_diff.add htend_base
  have hxit_coord : ∀ j : Fin n,
      Filter.Tendsto (fun t => xit t j) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (xi j)) :=
    fun j => ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).continuous.tendsto xi).comp hxit_tend
  have hlevi_tend : Filter.Tendsto
      (fun t => LeviForm (rt t) (zt t) (xit t) (xit t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (LeviForm r1Tilde z0 xi xi)) := by
    simp only [LeviForm_def]
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact ((hdz2_tend j k).mul (hxit_coord j)).mul
      ((Complex.continuous_conj.tendsto (xi k)).comp (hxit_coord k))
  have hlevi_re_tend : Filter.Tendsto
      (fun t => (LeviForm (rt t) (zt t) (xit t) (xit t)).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (LeviForm r1Tilde z0 xi xi).re) :=
    (Complex.continuous_re.tendsto _).comp hlevi_tend
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h0_le : 0 ≤ (LeviForm r1Tilde z0 xi xi).re :=
    isClosed_Ici.mem_of_tendsto hlevi_re_tend hev_psc
  exact ⟨hev_psc, hlevi_re_tend, h0_le⟩

private theorem truncPsh_step9 {n : ℕ} (i₀ : Fin n) {c : ℂ} (hc_ne : c ≠ 0)
    {r1Tilde p₁ : Cn n → ℝ} (hr1_smooth : ContDiff ℝ ∞ r1Tilde)
    (hr1_decomp : ∀ z : Cn n, r1Tilde z = 2 * (c * z i₀).re + p₁ z)
    (hp1_shift : ∀ (z : Cn n) (w : ℂ), p₁ (z + w • Cn.e i₀) = p₁ z)
    (hdz_i0 : ∀ z : Cn n, dz i₀ (cplx r1Tilde) z = c)
    (hLevi : ∀ z ξ : Cn n,
      LeviForm r1Tilde z ξ ξ =
        LeviForm p₁ (projPrimeFn i₀ z) (projPrimeFn i₀ ξ) (projPrimeFn i₀ ξ))
    (hP1_nonneg : ∀ z' ξ' : Cn n,
      0 ≤ (LeviForm p₁ (projPrimeFn i₀ z') (projPrimeFn i₀ ξ') (projPrimeFn i₀ ξ')).re) :
    IsPshOn Set.univ r1Tilde ∧
    IsDefiningFunction {z : Cn n | r1Tilde z < 0} r1Tilde ∧
    LeviPscOn r1Tilde Set.univ := by
  have hPsh : IsPshOn Set.univ r1Tilde :=
    ⟨(hr1_smooth.of_le (by simp)).contDiffOn, fun z _ ξ => by
      rw [hLevi z ξ]
      exact hP1_nonneg z ξ⟩
  have hDef : IsDefiningFunction {z : Cn n | r1Tilde z < 0} r1Tilde := by
    let Ω : Set (Cn n) := {z : Cn n | r1Tilde z < 0}
    have hcont : Continuous r1Tilde := hr1_smooth.continuous
    have hopen : IsOpen Ω := isOpen_lt hcont continuous_const
    have hclosed : IsClosed {z : Cn n | r1Tilde z ≤ 0} := isClosed_le hcont continuous_const
    refine
      { smooth := hr1_smooth
        mem_iff := fun _ => Iff.rfl
        frontier_iff := fun x => ?_
        fderiv_ne := fun x _ =>
          (fderiv_ne_zero_iff_exists_dz_ne_zero r1Tilde x).mpr
            ⟨i₀, by rw [hdz_i0 x]; exact hc_ne⟩ }
    rw [frontier, Set.mem_sdiff, hopen.interior_eq]
    constructor
    · rintro ⟨hx_cl, hx_nmem⟩
      have hle : r1Tilde x ≤ 0 :=
        (closure_minimal (fun z (hz : r1Tilde z < 0) => hz.le) hclosed) hx_cl
      have hnge : ¬ r1Tilde x < 0 := hx_nmem
      linarith
    · intro hx0
      refine ⟨?_, by simp [Ω, hx0]⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let v : Cn n := conj c • Cn.e i₀
      let s : ℝ := ε / (2 * ‖v‖ + 1)
      have hs_pos : 0 < s := div_pos hε (by positivity)
      let y : Cn n := x - (s : ℝ) • v
      refine ⟨y, ?_, ?_⟩
      · show r1Tilde y < 0
        have hy_shift : y = x + ((-(s : ℂ)) * conj c) • Cn.e i₀ := by
          dsimp only [y, v]
          rw [sub_eq_add_neg, ← neg_smul, ← Complex.coe_smul, Complex.ofReal_neg, smul_smul]
        rw [hy_shift, hr1_decomp, hp1_shift]
        have hy_i0 : (x + ((-(s : ℂ)) * conj c) • Cn.e i₀) i₀ = x i₀ - (s : ℂ) * conj c := by
          simp [sub_eq_add_neg]
        rw [hy_i0, mul_sub, Complex.sub_re]
        have hx0' := hr1_decomp x
        rw [hx0] at hx0'
        have hcc : (c * ((s : ℂ) * conj c)).re = s * ‖c‖ ^ 2 := by
          have h1 : c * ((s : ℂ) * conj c) = ((s * ‖c‖ ^ 2 : ℝ) : ℂ) := by
            have hmc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc c * ((s : ℂ) * conj c) = (s : ℂ) * (c * conj c) := by ring
              _ = (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [hmc]
              _ = ((s * ‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [h1, Complex.ofReal_re]
        rw [hcc]
        have hc2_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
        have hprod_pos : 0 < s * ‖c‖ ^ 2 := mul_pos hs_pos hc2_pos
        linarith
      · rw [dist_eq_norm]
        have hsub : x - y = (s : ℝ) • v := by simp [y]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        have hden_pos : 0 < 2 * ‖v‖ + 1 := by positivity
        calc s * ‖v‖ = ε * ‖v‖ / (2 * ‖v‖ + 1) := div_mul_eq_mul_div ε _ ‖v‖
          _ < ε * (2 * ‖v‖ + 1) / (2 * ‖v‖ + 1) := by
              refine div_lt_div_of_pos_right ?_ hden_pos
              nlinarith [norm_nonneg v]
          _ = ε := mul_div_cancel_right₀ ε hden_pos.ne'
  have hLpsc : LeviPscOn r1Tilde Set.univ := fun z _ _ ξ _ => hPsh.2 z (Set.mem_univ z) ξ
  exact ⟨hPsh, hDef, hLpsc⟩

end TruncPshHelpers

/-- [c84:aux:W1-psh] For a finite weight `Λ` with `λ₁ = 1` and `λ_j ≥ 2` (`j ≥ 2`) and a real
function `r₁ ∈ 𝒜(1; Λ)` smooth near `0` with `r₁(0) = 0`, `dr₁(0) ≠ 0`, and Levi pseudoconvex
near `0`, the truncation `r̃₁ = Π₁(r₁)` is plurisubharmonic on `ℂⁿ`, and `{r̃₁ < 0}` has global
defining function `r̃₁` and is Levi pseudoconvex at every boundary point. -/
theorem truncPsh {n : ℕ} (hn : 0 < n) {Λ : Weight n} (hfin : Λ.IsFinite)
    (h1 : Λ ⟨0, hn⟩ = 1) (h2 : ∀ j : Fin n, 1 ≤ j.val → (2 : WithTop ℝ) ≤ Λ j)
    {U : Set (Cn n)} {r₁ : Cn n → ℝ}
    (hU : IsOpen U) (h0U : (0 : Cn n) ∈ U) (hr₁_smooth : ContDiffOn ℝ ∞ r₁ U)
    (hr₁0 : r₁ 0 = 0) (hdr₁ : fderiv ℝ r₁ 0 ≠ 0)
    (hr₁A : cplx r₁ ∈ Aclass Λ.recip 1) (hpsc : LeviPscNear U r₁ 0) :
    let r1Tilde : Cn n → ℝ := fun z => (piFn Λ.recip 1 (cplx r₁) z).re
    IsPshOn Set.univ r1Tilde ∧
    IsDefiningFunction {z : Cn n | r1Tilde z < 0} r1Tilde ∧
    LeviPscOn r1Tilde Set.univ := by
  have _ := hr₁0
  intro r1Tilde
  let i₀ : Fin n := ⟨0, hn⟩
  let c : ℂ := dz i₀ (cplx r₁) 0
  -- Step 1: Normal-variable decomposition r̃₁ = 2 Re(c z₁) + P₁(z') with c ≠ 0, P₁ real,
  -- and ∂∂̄r̃₁(z)(ξ, ξ̄) = ∂∂̄P₁(z')(ξ', ξ̄').
  have step1 := truncPsh_step1 hn hfin h1 h2 hdr₁ hr₁A
  obtain ⟨p₁, hc_ne, hcplx_r1, hr1_smooth, hr1_c_smooth, hcont_dz, hcont_dz2,
    hr1_decomp, hp1_shift, hdz_i0, hdz_ne, hLevi⟩ := step1
  -- Step 2: Weighted dilation rescaling r^t := t⁻¹ (r₁ ∘ Λ_t) → r̃₁ in C²_loc(ℂⁿ).
  let Λt : ℝ → Cn n → Cn n := weightDilation Λ.recip
  let rt : ℝ → Cn n → ℝ := fun t z => t⁻¹ * r₁ (Λt t z)
  have step2 := truncPsh_step2 hfin hU h0U hr₁_smooth hr₁A hcplx_r1
  -- Step 3: Pseudoconvexity neighbourhood U' ∋ 0 and transfer of the Levi condition to r^t.
  obtain ⟨U', hU', h0U', hU'U, hU'psc⟩ := hpsc
  have step3 :
      ∀ {t : ℝ}, 0 < t → ∀ {z ξ : Cn n},
        Λt t z ∈ U' → rt t z = 0 → dAt (cplx (rt t)) z ξ = 0 →
          r₁ (Λt t z) = 0 ∧
          dAt (cplx r₁) (Λt t z) (Λt t ξ) = 0 ∧
          0 ≤ (LeviForm (rt t) z ξ ξ).re :=
    fun {_} ht {_ _} hzU' hrt0 hd0 => truncPsh_step3 hU hr₁_smooth hU'U hU'psc ht hzU' hrt0 hd0
  -- Steps 4–8: Fix z', ξ', construct z⁰, ξ, perturbed zeros z^t, tangent vectors ξ^t,
  -- and pass the Levi inequality to the limit as t → 0⁺.
  have hP1_nonneg : ∀ z' ξ' : Cn n,
      0 ≤ (LeviForm p₁ (projPrimeFn i₀ z') (projPrimeFn i₀ ξ') (projPrimeFn i₀ ξ')).re := by
    intro z' ξ'
    -- Step 4: r̃₁(z⁰) = 0, ∂r̃₁(z⁰)ξ = 0, and projection compatibility.
    have step4 := truncPsh_step4 i₀ hc_ne hr1_decomp hp1_shift hdz_i0 hdz_ne z' ξ'
    -- Step 5: Unit normal slice g(x) = 2|c|x, g_t(x) = r^t(z⁰ + x u e₁), and C² norm ε_t → 0 on K.
    have step5 :=
      truncPsh_step5 i₀ hc_ne hU' h0U' hr1_smooth hr1_c_smooth hr1_decomp hp1_shift
        step2 step4.2.2.1
    obtain ⟨t₁, ht₁_pos, _, hKt_U', hKt_sm, heps_tendsto, heps_bound, hg_eq, hgt_est⟩ := step5
    -- Step 6: By IVT, unique zero x_t ∈ (-δ, δ) of g_t; hence x_t → 0, z^t → z⁰, and r^t(z^t) = 0.
    have step6 := truncPsh_step6 i₀ hc_ne ht₁_pos heps_tendsto hg_eq hgt_est
    -- Step 7: ∂_{z_j} r^t(z^t) → ∂_{z_j} r̃₁(z⁰), ∂_{z₁} r^t(z^t) → c ≠ 0,
    -- ∂r^t(z^t)ξ^t = 0 eventually, and ξ^t → ξ.
    have step7 :=
      truncPsh_step7 (ξ' := ξ') i₀ hc_ne hr1_c_smooth hcont_dz hdz_i0 hdz_ne step4.1 hKt_sm
        heps_tendsto heps_bound step6.2.2.1 step6.2.2.2
    -- Step 8: ∂∂̄r^t(z^t)(ξ^t, ξ̄^t) ≥ 0 tends to ∂∂̄r̃₁(z⁰)(ξ, ξ̄), hence ≥ 0.
    have step8 :=
      truncPsh_step8 hr1_c_smooth hcont_dz2
        (fun {_} ht {_ _} hzU' hrt0 hd0 => (step3 ht hzU' hrt0 hd0).2.2)
        hKt_U' hKt_sm heps_tendsto heps_bound step6.2.2.1 step6.2.2.2 step7.2.2.1 step7.2.2.2
    have hEq := hLevi (z0Vec i₀ c p₁ z') (xiVec i₀ c p₁ z' ξ')
    rw [step4.1, step4.2.1] at hEq
    exact hEq ▸ step8.2.2
  -- Step 9: By Step 1, r̃₁ is plurisubharmonic on ℂⁿ, is a global defining function of {r̃₁ < 0},
  -- and satisfies LeviPscOn on ℂⁿ.
  have step9 := truncPsh_step9 i₀ hc_ne hr1_smooth hr1_decomp hp1_shift hdz_i0 hLevi hP1_nonneg
  exact step9

end Catlin.C84

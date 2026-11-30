import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.OrbitM
import Catlin.C84.W3a.AxisRecurrence
import Catlin.C84.W3a.NoZn
import Catlin.C84.W3a.NormalForm

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C84

section Lem74Helpers

variable {n : ℕ}

/-! ### Calculus along the `z_n`-axis `A_n` -/

private theorem l74_tailProj_eq_smul_e (hn : 0 < n) (w : Cn n) :
    W4.tailProj (n - 1) w = (w ⟨n - 1, by omega⟩) • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
  apply Cn.ext
  intro i
  by_cases hi : n - 1 ≤ i.val
  · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; have := i.isLt; omega)
    have hge : n - 1 ≤ (⟨n - 1, by omega⟩ : Fin n).val := le_rfl
    rw [heq, W4.tailProj_apply_of_ge (n - 1) w ⟨n - 1, by omega⟩ hge]
    simp
  · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h => hi (by simp [h])
    simp [W4.tailProj_apply_of_lt (n - 1) w i (not_le.mp hi), hne]

private noncomputable def l74TailCLM (hn : 0 < n) : Cn n →L[ℝ] Cn n :=
  ((EuclideanSpace.proj ⟨n - 1, by omega⟩ : Cn n →L[ℂ] ℂ).smulRight
    (Cn.e ⟨n - 1, by omega⟩ : Cn n)).restrictScalars ℝ

private theorem l74TailCLM_apply (hn : 0 < n) (w : Cn n) :
    l74TailCLM hn w = W4.tailProj (n - 1) w := by
  rw [l74_tailProj_eq_smul_e hn w]
  simp [l74TailCLM]

private theorem l74TailCLM_e (hn : 0 < n) :
    l74TailCLM hn (Cn.e ⟨n - 1, by omega⟩ : Cn n) = Cn.e ⟨n - 1, by omega⟩ := by
  simp [l74TailCLM]

private theorem l74TailCLM_I_smul_e (hn : 0 < n) :
    l74TailCLM hn (Complex.I • (Cn.e ⟨n - 1, by omega⟩ : Cn n)) =
      Complex.I • (Cn.e ⟨n - 1, by omega⟩ : Cn n) := by
  simp [l74TailCLM]

private theorem l74_dz_comp_tailProj (hn : 0 < n) {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f (W4.tailProj (n - 1) z)) :
    dz ⟨n - 1, by omega⟩ (fun w => f (W4.tailProj (n - 1) w)) z =
      dz ⟨n - 1, by omega⟩ f (W4.tailProj (n - 1) z) := by
  have heq : (fun w => f (W4.tailProj (n - 1) w)) = f ∘ ⇑(l74TailCLM hn) := by
    funext w
    exact congrArg f (l74TailCLM_apply hn w).symm
  rw [← l74TailCLM_apply hn z] at hf
  have hfd : fderiv ℝ (fun w => f (W4.tailProj (n - 1) w)) z =
      (fderiv ℝ f (W4.tailProj (n - 1) z)).comp (l74TailCLM hn) := by
    rw [heq]
    have h1 : HasFDerivAt (⇑(l74TailCLM hn)) (l74TailCLM hn) z :=
      (l74TailCLM hn).hasFDerivAt
    have hcomp := (hf.hasFDerivAt.comp z h1).fderiv
    simpa [l74TailCLM_apply] using hcomp
  simp only [dz, dzDir, hfd, ContinuousLinearMap.comp_apply, l74TailCLM_e, l74TailCLM_I_smul_e]

private theorem l74_dzbar_comp_tailProj (hn : 0 < n) {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f (W4.tailProj (n - 1) z)) :
    dzbar ⟨n - 1, by omega⟩ (fun w => f (W4.tailProj (n - 1) w)) z =
      dzbar ⟨n - 1, by omega⟩ f (W4.tailProj (n - 1) z) := by
  have heq : (fun w => f (W4.tailProj (n - 1) w)) = f ∘ ⇑(l74TailCLM hn) := by
    funext w
    exact congrArg f (l74TailCLM_apply hn w).symm
  rw [← l74TailCLM_apply hn z] at hf
  have hfd : fderiv ℝ (fun w => f (W4.tailProj (n - 1) w)) z =
      (fderiv ℝ f (W4.tailProj (n - 1) z)).comp (l74TailCLM hn) := by
    rw [heq]
    have h1 : HasFDerivAt (⇑(l74TailCLM hn)) (l74TailCLM hn) z :=
      (l74TailCLM hn).hasFDerivAt
    have hcomp := (hf.hasFDerivAt.comp z h1).fderiv
    simpa [l74TailCLM_apply] using hcomp
  simp only [dzbar, dzbarDir, hfd, ContinuousLinearMap.comp_apply, l74TailCLM_e,
    l74TailCLM_I_smul_e]

private theorem l74_dz_congr (hn : 0 < n) {f₁ f₂ : Cn n → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (heq : ∀ w ∈ W4.tailSubspace n (n - 1), f₁ w = f₂ w)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    dz ⟨n - 1, by omega⟩ f₁ z = dz ⟨n - 1, by omega⟩ f₂ z := by
  have hproj : W4.tailProj (n - 1) z = z := W4.mem_tailSubspace_iff_tailProj_eq_self.mp hz
  have hcomp : (fun w => f₁ (W4.tailProj (n - 1) w)) = fun w => f₂ (W4.tailProj (n - 1) w) :=
    funext fun w => heq _ (W4.tailProj_mem_tailSubspace (n - 1) w)
  calc dz ⟨n - 1, by omega⟩ f₁ z
      = dz ⟨n - 1, by omega⟩ f₁ (W4.tailProj (n - 1) z) := by rw [hproj]
    _ = dz ⟨n - 1, by omega⟩ (fun w => f₁ (W4.tailProj (n - 1) w)) z :=
      (l74_dz_comp_tailProj hn (hf₁ _)).symm
    _ = dz ⟨n - 1, by omega⟩ (fun w => f₂ (W4.tailProj (n - 1) w)) z := by rw [hcomp]
    _ = dz ⟨n - 1, by omega⟩ f₂ (W4.tailProj (n - 1) z) := l74_dz_comp_tailProj hn (hf₂ _)
    _ = dz ⟨n - 1, by omega⟩ f₂ z := by rw [hproj]

private theorem l74_poly_diff (P : Poly (Fin n)) : Differentiable ℝ (Poly.toFn P) :=
  (Poly.contDiff_toFn_real (k := ∞) P).differentiable (by simp)

private theorem l74_dz_poly_comp (hn : 0 < n) (P : Poly (Fin n)) :
    dz ⟨n - 1, by omega⟩ (fun w => Poly.toFn P (W4.tailProj (n - 1) w)) =
      fun w => Poly.toFn (MvPolynomial.pderiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n)) P)
        (W4.tailProj (n - 1) w) := by
  funext w
  rw [l74_dz_comp_tailProj hn (l74_poly_diff P _), Poly.dz_toFn]

private theorem l74_dzbar_poly_comp (hn : 0 < n) (P : Poly (Fin n)) :
    dzbar ⟨n - 1, by omega⟩ (fun w => Poly.toFn P (W4.tailProj (n - 1) w)) =
      fun w => Poly.toFn (MvPolynomial.pderiv (Sum.inr (⟨n - 1, by omega⟩ : Fin n)) P)
        (W4.tailProj (n - 1) w) := by
  funext w
  rw [l74_dzbar_comp_tailProj hn (l74_poly_diff P _), Poly.dzbar_toFn]

private theorem l74_dz_iter_comp (hn : 0 < n) (s : ℕ) (P : Poly (Fin n)) :
    (dz ⟨n - 1, by omega⟩)^[s] (fun w => Poly.toFn P (W4.tailProj (n - 1) w)) =
      fun w => Poly.toFn ((MvPolynomial.pderiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n)))^[s] P)
        (W4.tailProj (n - 1) w) := by
  induction s generalizing P with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, l74_dz_poly_comp hn, ih]

private theorem l74_dzbar_iter_comp (hn : 0 < n) (t : ℕ) (P : Poly (Fin n)) :
    (dzbar ⟨n - 1, by omega⟩)^[t] (fun w => Poly.toFn P (W4.tailProj (n - 1) w)) =
      fun w => Poly.toFn ((MvPolynomial.pderiv (Sum.inr (⟨n - 1, by omega⟩ : Fin n)))^[t] P)
        (W4.tailProj (n - 1) w) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, l74_dzbar_poly_comp hn, ih]

private theorem l74_iter_toFn_zero (hn : 0 < n) (P : Poly (Fin n)) (s t : ℕ) :
    Poly.toFn ((MvPolynomial.pderiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n)))^[s]
      ((MvPolynomial.pderiv (Sum.inr (⟨n - 1, by omega⟩ : Fin n)))^[t] P)) 0 =
    Poly.zcoeff P (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) *
      ((s.factorial : ℂ) * (t.factorial : ℂ)) := by
  classical
  rw [Poly.toFn_zero_pt, Catlin.coeff_iterate_pderiv_of_eq_zero _ _ _ (by simp),
    Catlin.coeff_iterate_pderiv_of_eq_zero _ _ _ (by simp)]
  have hbi : (0 : (Fin n ⊕ Fin n) →₀ ℕ) + Finsupp.single (Sum.inl ⟨n - 1, by omega⟩) s +
      Finsupp.single (Sum.inr ⟨n - 1, by omega⟩) t =
      Poly.biIdx (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) := by
    ext v
    cases v with
    | inl i => simp [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm]
    | inr i => simp [Poly.biIdx_inr, Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hbi]
  simp only [Poly.zcoeff]
  ring

private theorem l74_axis_deriv (hn : 0 < n) (P : Poly (Fin n)) (s t : ℕ) :
    (dz ⟨n - 1, by omega⟩)^[s] ((dzbar ⟨n - 1, by omega⟩)^[t]
      (fun w => Poly.toFn P (W4.tailProj (n - 1) w))) 0 =
    Poly.zcoeff P (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) *
      ((s.factorial : ℂ) * (t.factorial : ℂ)) := by
  rw [l74_dzbar_iter_comp hn, l74_dz_iter_comp hn]
  simp only [W4.tailProj_zero_pt]
  exact l74_iter_toFn_zero hn P s t

private theorem l74_fact_ne_zero (s t : ℕ) : ((s.factorial : ℂ) * (t.factorial : ℂ)) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))

private theorem l74_zcoeff_eq_zero_of_vanish (hn : 0 < n) {R : Poly (Fin n)}
    (h : ∀ z ∈ W4.tailSubspace n (n - 1), Poly.toFn R z = 0) (s t : ℕ) :
    Poly.zcoeff R (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) = 0 := by
  have hfun : (fun w => Poly.toFn R (W4.tailProj (n - 1) w)) =
      fun w => Poly.toFn (0 : Poly (Fin n)) (W4.tailProj (n - 1) w) := by
    funext w
    rw [h _ (W4.tailProj_mem_tailSubspace (n - 1) w)]
    simp [Poly.toFn, Poly.zeval]
  have h1 := l74_axis_deriv hn R s t
  rw [hfun, l74_axis_deriv hn 0 s t] at h1
  simp only [Poly.zcoeff_zero, zero_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right (l74_fact_ne_zero s t)

private theorem l74_vanish_of_zcoeff (hn : 0 < n) {Q : Poly (Fin n)}
    (h : ∀ s t : ℕ,
      Poly.zcoeff Q (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) = 0)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) : Poly.toFn Q z = 0 := by
  classical
  have hzi : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → z i = 0 := by
    intro i hi
    apply hz i
    have := i.isLt
    have : i.val ≠ n - 1 := fun h' => hi (Fin.ext h')
    omega
  simp only [Poly.toFn, Poly.zeval]
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hdl : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → d (Sum.inl i) = 0 ∧ d (Sum.inr i) = 0
  · have hdeq : d = Poly.biIdx (Pi.single ⟨n - 1, by omega⟩ (d (Sum.inl ⟨n - 1, by omega⟩)))
        (Pi.single ⟨n - 1, by omega⟩ (d (Sum.inr ⟨n - 1, by omega⟩))) := by
      ext v
      cases v with
      | inl i =>
        by_cases hi : i = ⟨n - 1, by omega⟩
        · subst hi; simp [Poly.biIdx_inl]
        · simp [Poly.biIdx_inl, Pi.single_apply, hi, (hdl i hi).1]
      | inr i =>
        by_cases hi : i = ⟨n - 1, by omega⟩
        · subst hi; simp [Poly.biIdx_inr]
        · simp [Poly.biIdx_inr, Pi.single_apply, hi, (hdl i hi).2]
    have hc : Q.coeff d = 0 := by
      rw [hdeq]
      exact h _ _
    rw [hc, zero_mul]
  · push_neg at hdl
    obtain ⟨i, hi, hdi⟩ := hdl
    apply mul_eq_zero_of_right
    by_cases h1 : d (Sum.inl i) = 0
    · have h2 := hdi h1
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i)) (by simp [hzi i hi, zero_pow h2])
    · exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) (by simp [hzi i hi, zero_pow h1])

/-- Steps 1–4 of the blueprint proof: the axis argument. If `a = -∂_n F` on `A_n`, `F` has no pure
terms and `F(0) = 0`, and all `∂_n^{s-1} ∂̄_n^t (a|_{A_n})(0)` (`s, t ≥ 1`) vanish, then `a` and `F`
vanish on `A_n`. -/
private theorem l74_axis (hn : 0 < n) {P A : Poly (Fin n)}
    (hP : W2.WithoutPureTerms P) (hP0 : Poly.zcoeff P 0 0 = 0)
    (hA : ∀ z ∈ W4.tailSubspace n (n - 1),
      Poly.toFn A z = -dz ⟨n - 1, by omega⟩ (Poly.toFn P) z)
    (hder : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      (dz ⟨n - 1, by omega⟩)^[s - 1] ((dzbar ⟨n - 1, by omega⟩)^[t]
        (fun w => Poly.toFn A (W4.tailProj (n - 1) w))) 0 = 0) :
    ∀ z ∈ W4.tailSubspace n (n - 1), Poly.toFn A z = 0 ∧ Poly.toFn P z = 0 := by
  classical
  have hR : ∀ s t : ℕ,
      Poly.zcoeff A (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) +
      Poly.zcoeff P (Pi.single ⟨n - 1, by omega⟩ (s + 1)) (Pi.single ⟨n - 1, by omega⟩ t) *
        ((s : ℂ) + 1) = 0 := by
    intro s t
    have hvan : ∀ z ∈ W4.tailSubspace n (n - 1),
        Poly.toFn (A + MvPolynomial.pderiv (Sum.inl (⟨n - 1, by omega⟩ : Fin n)) P) z = 0 := by
      intro z hz
      have h1 := hA z hz
      rw [Poly.dz_toFn] at h1
      simp only [Poly.toFn, Poly.zeval_add] at h1 ⊢
      linear_combination h1
    have h2 := l74_zcoeff_eq_zero_of_vanish hn hvan s t
    rw [Poly.zcoeff_add, Poly.zcoeff_pderivZ, ← Pi.single_add, Pi.single_eq_same] at h2
    exact h2
  have hD : ∀ s t : ℕ,
      Poly.zcoeff A (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ (t + 1)) = 0 := by
    intro s t
    have h1 := hder (s + 1) (t + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, l74_axis_deriv hn A s (t + 1)] at h1
    exact (mul_eq_zero.mp h1).resolve_right (l74_fact_ne_zero _ _)
  have hPmix : ∀ s t : ℕ, Poly.zcoeff P (Pi.single ⟨n - 1, by omega⟩ (s + 1))
      (Pi.single ⟨n - 1, by omega⟩ (t + 1)) = 0 := by
    intro s t
    have h1 := hR s (t + 1)
    rw [hD s t, zero_add] at h1
    have hs : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
    exact (mul_eq_zero.mp h1).resolve_right hs
  have hsne : ∀ k : ℕ, (Pi.single (⟨n - 1, by omega⟩ : Fin n) (k + 1) : Fin n → ℕ) ≠ 0 := by
    intro k hk
    have := congrFun hk ⟨n - 1, by omega⟩
    simp at this
  have hPall : ∀ s t : ℕ,
      Poly.zcoeff P (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) = 0 := by
    intro s t
    rcases s with _ | s <;> rcases t with _ | t
    · simpa using hP0
    · by_contra hc
      exact hP _ _ hc (Or.inr ⟨by simp, hsne t⟩)
    · by_contra hc
      exact hP _ _ hc (Or.inl ⟨by simp, hsne s⟩)
    · exact hPmix s t
  have hAall : ∀ s t : ℕ,
      Poly.zcoeff A (Pi.single ⟨n - 1, by omega⟩ s) (Pi.single ⟨n - 1, by omega⟩ t) = 0 := by
    intro s t
    have h1 := hR s t
    rw [hPall, zero_mul, add_zero] at h1
    exact h1
  intro z hz
  exact ⟨l74_vanish_of_zcoeff hn hAall hz, l74_vanish_of_zcoeff hn hPall hz⟩

private theorem l74_rightBracket_append_singleton (L : _root_.List (CVField n))
    (X Y : CVField n) :
    W3.rightBracket L (X.bracket Y) = W3.rightBracket (L ++ [X]) Y := by
  induction L with
  | nil => rfl
  | cons Z L ih => simp [W3.rightBracket, ih]

/-- Steps 1–2 of the blueprint proof: from Lemma 7.23 and Lemma 7.22 (second sentence, `m = 2`),
all mixed derivatives `∂_n^{s-1} ∂̄_n^t (a_l|_{A_n})(0)` with `s, t ≥ 1` vanish. -/
private theorem l74_hder {Λ : Weight n} {L_n : VField n}
    (h : W3.IsCodimOneField Λ.recip L_n) (hm : W3.orbitDim L_n = 2)
    {l : Fin n} (hl : l.val < n - 1) (hΛl : Λ l < Λ ⟨n - 1, by have := h.hn; omega⟩)
    (haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := h.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0)
    {A : Poly (Fin n)} (hA : L_n.coeff l = Poly.toFn A) :
    ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      (dz ⟨n - 1, by have := h.hn; omega⟩)^[s - 1] ((dzbar ⟨n - 1, by have := h.hn; omega⟩)^[t]
        (fun w => Poly.toFn A (W4.tailProj (n - 1) w))) 0 = 0 := by
  intro s t hs ht
  have hax := W3.axisRecurrence h hl hΛl haS hs ht
  simp only at hax
  have h0 := hax 0 (W4.zero_mem_tailSubspace n (n - 1))
  rw [hA] at h0
  have hLst : (W3.rightBracket
      (_root_.List.replicate (s - 1) (CVField.ofHol L_n) ++
        _root_.List.replicate (t - 1) (CVField.ofBar L_n))
      ((CVField.ofHol L_n).bracket (CVField.ofBar L_n))).coeff l 0 = 0 := by
    rw [l74_rightBracket_append_singleton]
    obtain ⟨X, Xs, hXXs⟩ : ∃ X Xs, (_root_.List.replicate (s - 1) (CVField.ofHol L_n) ++
        _root_.List.replicate (t - 1) (CVField.ofBar L_n)) ++ [CVField.ofHol L_n] = X :: Xs :=
      _root_.List.exists_cons_of_ne_nil (by simp)
    have hmem : ∀ Z ∈ X :: Xs, Z = CVField.ofHol L_n ∨ Z = CVField.ofBar L_n := by
      rw [← hXXs]
      intro Z hZ
      simp only [_root_.List.mem_append, _root_.List.mem_replicate,
        _root_.List.mem_singleton] at hZ
      rcases hZ with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [hXXs]
    have hz := (W3.noZn h (hmem X _root_.List.mem_cons_self)
      (fun Z hZ => hmem Z (_root_.List.mem_cons_of_mem X hZ))
      (Y := CVField.ofBar L_n) (Or.inr rfl)).2 hm
    show (W3.rightBracket (X :: Xs) (CVField.ofBar L_n)).hol 0 l = 0
    rw [hz.1]
    rfl
  rw [hLst] at h0
  exact neg_eq_zero.mp h0.symm

/-! ### Algebraic helpers -/

private theorem l74_dz_eq_zero_of_dependsOnZ {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) {k : Fin n} (hk : k ∉ S) (z : Cn n) :
    dz k (Poly.toFn p) z = 0 := by
  rw [Poly.dz_toFn]
  have h0 : MvPolynomial.pderiv (Sum.inl k) p = 0 :=
    (Poly.pderivZ_eq_zero_iff p k).mpr fun α β hc => (hp α β hc k hk).1
  rw [h0]
  simp [Poly.toFn, Poly.zeval]

private theorem l74_apply_of_dependsOnZ {Λ : Weight n} {L_n : VField n}
    (h : W3.IsCodimOneField Λ.recip L_n) {l : Fin n}
    (haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := h.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0)
    {p : Poly (Fin n)} (hp : W2.DependsOnZ {k : Fin n | Λ l < Λ k} p)
    {z : Cn n} (hz : z ∈ W4.tailSubspace n (n - 1)) :
    L_n.apply (Poly.toFn p) z = dz ⟨n - 1, by have := h.hn; omega⟩ (Poly.toFn p) z := by
  rw [VField.apply_def]
  rw [Finset.sum_eq_single_of_mem (⟨n - 1, by have := h.hn; omega⟩ : Fin n) (Finset.mem_univ _)]
  · have h1 := h.coeff_last_eq_one z
    simp only [VField.coeff_apply] at h1
    rw [h1, one_mul]
  · intro k _ hk
    by_cases hSk : Λ l < Λ k
    · have h1 := haS k hSk hk z hz
      simp only [VField.coeff_apply] at h1
      rw [h1, zero_mul]
    · rw [l74_dz_eq_zero_of_dependsOnZ hp hSk z, mul_zero]

private theorem l74_apply_coord_add (L : VField n) (l : Fin n) (q : Poly (Fin n)) (w : Cn n) :
    L.apply (Poly.toFn (Poly.z l + Poly.zbar l + q)) w = L w l + L.apply (Poly.toFn q) w := by
  classical
  simp only [VField.apply_def, Poly.dz_toFn, map_add, Poly.z, Poly.zbar, MvPolynomial.pderiv_X]
  simp [Poly.toFn, Poly.zeval, Pi.single_apply, mul_add, Finset.sum_add_distrib]

private theorem l74_zcoeff00_of_Hclass {μ : Fin n → ℝ} {t : ℝ} {P : Poly (Fin n)}
    (hP : P ∈ Hclass μ t) (ht : t ≠ 0) : Poly.zcoeff P 0 0 = 0 := by
  by_contra hc
  have h1 := (Poly.isHomog_iff μ t P).mp hP 0 0 hc
  have h2 : wt μ (0 : Fin n → ℕ) 0 = 0 := by simp [Catlin.wt]
  exact ht (h1.symm.trans h2)

private theorem l74_withoutPure_conj {P : Poly (Fin n)} (hP : W2.WithoutPureTerms P) :
    W2.WithoutPureTerms (Poly.conjPoly P) := by
  intro A B hc hpure
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff P B A ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
  apply hP B A hc'
  unfold W2.IsPureIdx at hpure ⊢
  tauto

private theorem l74_cn_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Cn n) (m : Fin n) :
    (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem l74_leviAt_eq (f : Cn n → ℂ) (z ξ η : Cn n) :
    leviAt f z ξ η = ∑ k, (∑ j, dz j (dzbar k f) z * ξ j) * conj (η k) := by
  rw [leviAt_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

private theorem l74_sum_conj_combo {p : ℕ} (hp : p + 1 ≤ n) (X : Fin n → ℂ)
    (c d : Fin p → ℂ) :
    ∑ k : Fin n, X k * conj ((∑ i : Fin p, c i • ((Cn.e ⟨i.val + 1, by omega⟩ : Cn n) -
        d i • (Cn.e ⟨0, by omega⟩ : Cn n))) k) =
      ∑ i : Fin p, conj (c i) * (X ⟨i.val + 1, by omega⟩ - conj (d i) * X ⟨0, by omega⟩) := by
  classical
  simp only [l74_cn_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.single_apply, map_sum, map_mul, map_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ k : Fin n, X k * (conj (c i) * (conj (if k = (⟨i.val + 1, by omega⟩ : Fin n)
      then (1 : ℂ) else 0) - conj (d i) * conj (if k = (⟨0, by omega⟩ : Fin n) then (1 : ℂ)
        else 0))) =
      conj (c i) * (if k = (⟨i.val + 1, by omega⟩ : Fin n) then X k else 0) -
        conj (c i) * conj (d i) * (if k = (⟨0, by omega⟩ : Fin n) then X k else 0) := by
    intro k
    split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end Lem74Helpers

/-- [c84:lem:7.4] Case `m = 2` (Catlin 1984, Lemma 7.4, p. 562): in the codimension-one setting,
if `orbitDim L_n = 2`, then `r_k` vanishes on `A_n = {z_1 = ⋯ = z_{n-1} = 0}` for all
`k ∈ {1, p + 2, …, n - 1}`, and `L_n = ∂_{z_n}` at every point of `A_n`. -/
theorem lem74 {n p : ℕ}
    {B : BoundarySystem n Set.univ 0 p (n - 1)} {Λ : Weight n}
    (h : W4.Thm61Hyp p (n - 1) Λ B)
    {L_n : VField n} (hL : W3.IsCodimOneTField B.toBoundaryData p Λ L_n)
    (hm : W3.orbitDim L_n = 2) :
    (∀ k : Fin n, W4.IsActiveSystemIdx p (n - 1) k →
      ∀ z ∈ W4.tailSubspace n (n - 1), B.r k z = 0) ∧
    (∀ z ∈ W4.tailSubspace n (n - 1), L_n z = Cn.e ⟨n - 1, by have := B.hn; omega⟩) := by
  classical
  have hn : 0 < n := B.hn
  have hpv : p + 1 ≤ n - 1 := B.hpv
  have hL1 : W3.IsCodimOneField Λ.recip L_n := hL.toIsCodimOneField
  have hv : n - 1 < n := by omega
  obtain ⟨f, C, hNk, hN1, hN2, -, hN4, -⟩ :=
    W3.normalForm hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized h.commutator_eq
      h.isPsh
  -- weight facts
  obtain ⟨-, ⟨hΛ0', hΛsp⟩, hΛ3⟩ := h.isStandard
  have hΛ0 : Λ ⟨0, hn⟩ = 1 := hΛ0' hn
  have h12 : (1 : WithTop ℝ) < 2 := by exact_mod_cast (by norm_num : (1 : ℝ) < 2)
  have h23 : (2 : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ) := by
    have h : ((2 : ℝ) : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.mpr (by norm_num)
    rwa [WithTop.coe_ofNat] at h
  have hlast3 : ((3 : ℝ) : WithTop ℝ) ≤ Λ ⟨n - 1, by omega⟩ := hΛ3 _ (by simp <;> omega)
  have hmono : ∀ i j : Fin n, i.val ≤ j.val → Λ i ≤ Λ j := fun i j hij => Λ.mono hij
  have hA_mem : ∀ z ∈ W4.tailSubspace n (n - 1), ∀ i : Fin n, i.val < n - 1 → z i = 0 :=
    fun z hz => hz
  have hne_last : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → i.val < n - 1 := by
    intro i hi
    have := i.isLt
    have : i.val ≠ n - 1 := fun h' => hi (Fin.ext h')
    omega
  /- Step 5: indices `l = n-1, …, p+2` (0-based `p + 1 ≤ l < n - 1`), downward induction. -/
  have step5 : ∀ d : ℕ, ∀ l : Fin n, p + 1 ≤ l.val → l.val < n - 1 → n - 1 - l.val = d →
      (∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff l z = 0) ∧
      (∀ z ∈ W4.tailSubspace n (n - 1), B.r l z = 0) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro l hl1 hl2 hd
    have IH : ∀ i : Fin n, l.val < i.val → i.val < n - 1 →
        ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0 := fun i hi1 hi2 =>
      (ih (n - 1 - i.val) (by omega) i (by omega) hi2 rfl).1
    obtain ⟨hform, hHcl, hpure, hdep, -, hzero⟩ := hNk l hl1 hl2
    obtain ⟨Al, -, hAl⟩ := hL1.L_homog l
    have haS : ∀ i : Fin n, Λ l < Λ i → i ≠ ⟨n - 1, by have := hL1.hn; omega⟩ →
        ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff i z = 0 := by
      intro i hi hne
      have hli : l.val < i.val := by
        by_contra hc
        push_neg at hc
        exact absurd hi (not_lt.mpr (hmono i l hc))
      exact IH i hli (hne_last i hne)
    have hRl : cplx (B.r l) = Poly.toFn (Poly.z l + Poly.zbar l + f l) := by
      funext w
      rw [hform w]
      simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
      rw [Complex.add_conj]
    have hid : ∀ z ∈ W4.tailSubspace n (n - 1),
        L_n.coeff l z = -dz ⟨n - 1, by omega⟩ (Poly.toFn (f l)) z := by
      intro z hz
      have h0 : L_n.apply (cplx (B.r l)) z = 0 := hL.satisfiesT.2.2 l hl1 hl2 z (Set.mem_univ z)
      rw [hRl, l74_apply_coord_add, l74_apply_of_dependsOnZ hL1 haS hdep hz] at h0
      simp only [VField.coeff_apply]
      linear_combination h0
    have hrl : ∀ z ∈ W4.tailSubspace n (n - 1), Poly.toFn (f l) z = 0 →
        B.r l z = 0 := by
      intro z hz hfz
      have h1 := hform z
      rw [hA_mem z hz l hl2, hfz] at h1
      simpa using h1
    by_cases hΛeq : Λ l = Λ ⟨n - 1, by omega⟩
    · have hf0 : f l = 0 := hzero hΛeq
      have hz0 : ∀ z, Poly.toFn (f l) z = 0 := by
        intro z
        rw [hf0]
        simp [Poly.toFn, Poly.zeval]
      refine ⟨fun z hz => ?_, fun z hz => hrl z hz (hz0 z)⟩
      rw [hid z hz]
      have : Poly.toFn (f l) = fun _ => 0 := funext hz0
      rw [this]
      simp [dz, dzDir]
    · have hlt : Λ l < Λ ⟨n - 1, by have := hL1.hn; omega⟩ :=
        lt_of_le_of_ne (hmono _ _ (by simp <;> omega)) hΛeq
      have hder := l74_hder hL1 hm hl2 hlt haS hAl
      have hpos : Λ.recip l ≠ 0 := (hL1.μ_pos l).ne'
      have hax := l74_axis hn hpure (l74_zcoeff00_of_Hclass hHcl hpos)
        (fun z hz => by rw [← hAl]; exact hid z hz) hder
      refine ⟨fun z hz => ?_, fun z hz => hrl z hz (hax z hz).2⟩
      rw [hAl]
      exact (hax z hz).1
  have step5' : ∀ l : Fin n, p + 1 ≤ l.val → l.val < n - 1 →
      (∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff l z = 0) ∧
      (∀ z ∈ W4.tailSubspace n (n - 1), B.r l z = 0) :=
    fun l hl1 hl2 => step5 _ l hl1 hl2 rfl
  /- Step 6: special indices `j = 2, …, p + 1` (0-based `1 ≤ j ≤ p`). -/
  -- `∂̄_1 r_1 ≡ 1`, hence `∂_a ∂̄_1 r_1 ≡ 0`.
  have hdzbar0 : dzbar ⟨0, hn⟩ (cplx B.r1) = fun _ => 1 := by
    funext w
    have h1 := hN2.1 w
    have hreal : (fun y => conj (cplx B.r1 y)) = cplx B.r1 := by
      funext y
      simp [cplx, Complex.conj_ofReal]
    rw [← hreal, ← conj_dz, h1, map_one]
  have hX0 : ∀ (z : Cn n) (ξ : Cn n),
      (∑ j, dz j (dzbar ⟨0, hn⟩ (cplx B.r1)) z * ξ j) = 0 := by
    intro z ξ
    rw [hdzbar0]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [dz, dzDir]
  have step6 : ∀ i : Fin p, ∀ z ∈ W4.tailSubspace n (n - 1),
      L_n.coeff ⟨i.val + 1, by omega⟩ z = 0 := by
    -- vanishing of `X_{i+1}(z) = ∑_j ∂_j ∂̄_{i+1} r_1 (z) a_j(z)` for all `i`
    have hXv : ∀ z : Cn n, ∀ i : Fin p,
        (∑ j, dz j (dzbar ⟨i.val + 1, by omega⟩ (cplx B.r1)) z * L_n z j) = 0 := by
      intro z
      have hk : ∀ k : Fin p, ∑ i : Fin p, conj (C k i) *
          (∑ j, dz j (dzbar ⟨i.val + 1, by omega⟩ (cplx B.r1)) z * L_n z j) = 0 := by
        intro k
        have h1 := hL.satisfiesT.2.1 ⟨k.val + 1, by omega⟩ (by simp) (by simp <;> omega) z
          (Set.mem_univ z)
        rw [CVField.ddbar_ofHol_ofBar, hN4.2 k z, l74_leviAt_eq,
          l74_sum_conj_combo (by omega)] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h0 := hX0 z (L_n z)
        simp only [BoundarySystem.r1] at h0 ⊢
        simp only [h0, mul_zero, sub_zero]
      have hmv : (C.map (starRingEnd ℂ)).mulVec
          (fun i : Fin p => ∑ j, dz j (dzbar ⟨i.val + 1, by omega⟩ (cplx B.r1)) z * L_n z j) =
          (C.map (starRingEnd ℂ)).mulVec 0 := by
        rw [Matrix.mulVec_zero]
        funext k
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
        exact hk k
      have hCu : IsUnit (C.map (starRingEnd ℂ)) :=
        hN4.1.map (RingHom.mapMatrix (starRingEnd ℂ))
      have := Matrix.mulVec_injective_iff_isUnit.mpr hCu hmv
      intro i
      exact congrFun this i
    intro i
    have hid : ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff ⟨i.val + 1, by omega⟩ z =
        -dz ⟨n - 1, by omega⟩ (Poly.toFn (Poly.conjPoly (f ⟨i.val + 1, by omega⟩))) z := by
      intro z hz
      -- evaluate `X_{i+1}(z)` on `A_n`
      have heval : (∑ j, dz j (dzbar ⟨i.val + 1, by omega⟩ (cplx B.r1)) z * L_n z j) =
          L_n z ⟨i.val + 1, by omega⟩ +
            dz ⟨n - 1, by omega⟩
              (fun w => conj (Poly.toFn (f ⟨i.val + 1, by omega⟩) w)) z := by
        have hterm : ∀ j : Fin n,
            dz j (dzbar ⟨i.val + 1, by omega⟩ (cplx B.r1)) z * L_n z j =
              (if j = ⟨i.val + 1, by omega⟩ then L_n z ⟨i.val + 1, by omega⟩ else 0) +
              (if j = ⟨n - 1, by omega⟩ then
                dz ⟨n - 1, by omega⟩
                  (fun w => conj (Poly.toFn (f ⟨i.val + 1, by omega⟩) w)) z else 0) := by
          intro j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, hn⟩ := Fin.ext hj0
            have hne1 : j ≠ ⟨i.val + 1, by omega⟩ := fun h' => by
              have := congrArg Fin.val h'; simp at this; omega
            have hne2 : j ≠ ⟨n - 1, by omega⟩ := fun h' => by
              have := congrArg Fin.val h'; simp at this; omega
            rw [if_neg hne1, if_neg hne2, hj, hN2.2.1 _ z, zero_mul, add_zero]
          · by_cases hjp : j.val ≤ p
            · have hne2 : j ≠ ⟨n - 1, by omega⟩ := fun h' => by
                have := congrArg Fin.val h'; simp at this; omega
              rw [hN2.2.2.1 j ⟨i.val + 1, by omega⟩ ⟨by omega, hjp⟩ ⟨by simp, by simp <;> omega⟩ z,
                if_neg hne2, add_zero]
              split_ifs with hji
              · rw [hji, one_mul]
              · simp
            · have hne1 : j ≠ ⟨i.val + 1, by omega⟩ := fun h' => by
                have := congrArg Fin.val h'; simp at this; omega
              rw [hN2.2.2.2 j i (by omega) z, if_neg hne1, zero_add]
              split_ifs with hjl
              · subst hjl
                have h1 := hL1.coeff_last_eq_one z
                simp only [VField.coeff_apply] at h1
                rw [h1, mul_one]
              · have h1 := (step5' j (by omega) (hne_last j hjl)).1 z hz
                simp only [VField.coeff_apply] at h1
                rw [h1, mul_zero]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp
      have h1 := hXv z i
      rw [heval] at h1
      have hconj : Poly.toFn (Poly.conjPoly (f ⟨i.val + 1, by omega⟩)) =
          fun w => conj (Poly.toFn (f ⟨i.val + 1, by omega⟩) w) := by
        funext w
        exact Poly.toFn_conjPoly _ w
      rw [hconj]
      simp only [VField.coeff_apply]
      linear_combination h1
    -- apply the axis argument with `F = f̄_j`
    have hJ : (⟨i.val + 1, by omega⟩ : Fin n).val < n - 1 := by simp <;> omega
    have hΛJ : Λ ⟨i.val + 1, by omega⟩ = 2 := hΛsp _ (by simp) (by simp <;> omega)
    have hlt : Λ ⟨i.val + 1, by omega⟩ < Λ ⟨n - 1, by have := hL1.hn; omega⟩ := by
      rw [hΛJ]
      exact lt_of_lt_of_le h23 hlast3
    have haS : ∀ k : Fin n, Λ ⟨i.val + 1, by omega⟩ < Λ k →
        k ≠ ⟨n - 1, by have := hL1.hn; omega⟩ →
        ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff k z = 0 := by
      intro k hk hne
      have hk1 : p + 1 ≤ k.val := by
        by_contra hc
        push_neg at hc
        rw [hΛJ] at hk
        by_cases hk0 : k.val = 0
        · have : k = ⟨0, hn⟩ := Fin.ext hk0
          rw [this, hΛ0] at hk
          exact absurd hk (not_lt.mpr h12.le)
        · rw [hΛsp k (by omega) (by omega)] at hk
          exact lt_irrefl _ hk
      exact (step5' k hk1 (hne_last k hne)).1
    obtain ⟨AJ, -, hAJ⟩ := hL1.L_homog ⟨i.val + 1, by omega⟩
    have hder := l74_hder hL1 hm hJ hlt haS hAJ
    have hHcl := hN1.2.2.1 i
    have hpure := (hN1.2.2.2.1 ⟨i.val + 1, by omega⟩ (by simp <;> omega)).2
    have hP0 : Poly.zcoeff (Poly.conjPoly (f ⟨i.val + 1, by omega⟩)) 0 0 = 0 := by
      rw [Poly.zcoeff_conjPoly, l74_zcoeff00_of_Hclass hHcl (by norm_num), map_zero]
    have hax := l74_axis hn (l74_withoutPure_conj hpure) hP0
      (fun w hw => by rw [← hAJ]; exact hid w hw) hder
    intro z hz
    rw [hAJ]
    exact (hax z hz).1
  /- Step 7: index `1` (0-based `0`). -/
  have hzero_mid : ∀ k : Fin n, 1 ≤ k.val → k.val < n - 1 →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff k z = 0 := by
    intro k hk1 hk2 z hz
    by_cases hkp : k.val ≤ p
    · have hk : k = ⟨(⟨k.val - 1, by omega⟩ : Fin p).val + 1, by simp <;> omega⟩ :=
        Fin.ext (by simp <;> omega)
      rw [hk]
      exact step6 _ z hz
    · exact (step5' k (by omega) hk2).1 z hz
  have hr1diff : Differentiable ℝ (cplx B.r1) := by
    have hs : ContDiff ℝ ∞ B.r1 := contDiffOn_univ.mp B.r1_def.smooth
    exact (Complex.ofRealCLM.contDiff.comp hs).differentiable (by simp)
  have hagree : ∀ w ∈ W4.tailSubspace n (n - 1), cplx B.r1 w = Poly.toFn (f ⟨0, hn⟩) w := by
    intro w hw
    have hw0 : w ⟨0, hn⟩ = 0 := hA_mem w hw _ (by simp <;> omega)
    have hwj : ∀ j : Fin p, w ⟨j.val + 1, by omega⟩ = 0 := fun j =>
      hA_mem w hw _ (by simp <;> omega)
    rw [hN1.1 w]
    simp [hw0, hwj]
  have hid0 : ∀ z ∈ W4.tailSubspace n (n - 1),
      L_n.coeff ⟨0, hn⟩ z = -dz ⟨n - 1, by omega⟩ (Poly.toFn (f ⟨0, hn⟩)) z := by
    intro z hz
    have h0 : L_n.apply (cplx (B.r ⟨0, hn⟩)) z = 0 := hL.satisfiesT.1 z (Set.mem_univ z)
    have hterm : ∀ k : Fin n, L_n z k * dz k (cplx B.r1) z =
        (if k = ⟨0, hn⟩ then L_n z ⟨0, hn⟩ else 0) +
        (if k = ⟨n - 1, by omega⟩ then dz ⟨n - 1, by omega⟩ (cplx B.r1) z else 0) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, hn⟩ := Fin.ext hk0
        have hne : k ≠ ⟨n - 1, by omega⟩ := fun h' => by
          have := congrArg Fin.val h'; simp at this; omega
        rw [if_neg hne, hk, if_pos rfl, hN2.1 z, mul_one, add_zero]
      · have hne : k ≠ ⟨0, hn⟩ := fun h' => hk0 (by rw [h'])
        rw [if_neg hne, zero_add]
        split_ifs with hkl
        · subst hkl
          have h1 := hL1.coeff_last_eq_one z
          simp only [VField.coeff_apply] at h1
          rw [h1, one_mul]
        · have h1 := hzero_mid k (by omega) (hne_last k hkl) z hz
          simp only [VField.coeff_apply] at h1
          rw [h1, zero_mul]
    rw [VField.apply_def] at h0
    change ∑ k, L_n z k * dz k (cplx B.r1) z = 0 at h0
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at h0
    simp only [Finset.mem_univ, if_true] at h0
    rw [l74_dz_congr hn hr1diff (l74_poly_diff _) hagree hz] at h0
    simp only [VField.coeff_apply]
    linear_combination h0
  have hlt0 : Λ ⟨0, hn⟩ < Λ ⟨n - 1, by have := hL1.hn; omega⟩ := by
    rw [hΛ0]
    exact lt_of_lt_of_le (lt_trans h12 h23) hlast3
  have haS0 : ∀ k : Fin n, Λ ⟨0, hn⟩ < Λ k → k ≠ ⟨n - 1, by have := hL1.hn; omega⟩ →
      ∀ z ∈ W4.tailSubspace n (n - 1), L_n.coeff k z = 0 := by
    intro k hk hne
    have hk1 : 1 ≤ k.val := by
      by_contra hc
      have : k = ⟨0, hn⟩ := Fin.ext (by simp only; omega)
      rw [this] at hk
      exact lt_irrefl _ hk
    exact hzero_mid k hk1 (hne_last k hne)
  obtain ⟨A0, -, hA0⟩ := hL1.L_homog ⟨0, hn⟩
  have hder0 := l74_hder hL1 hm (l := ⟨0, hn⟩) (by simp <;> omega) hlt0 haS0 hA0
  have hpure0 := (hN1.2.2.2.1 ⟨0, hn⟩ (by simp)).2
  have hP00 : Poly.zcoeff (f ⟨0, hn⟩) 0 0 = 0 := l74_zcoeff00_of_Hclass hN1.2.1 one_ne_zero
  have hax0 := l74_axis hn hpure0 hP00 (fun w hw => by rw [← hA0]; exact hid0 w hw) hder0
  refine ⟨fun k hk z hz => ?_, fun z hz => ?_⟩
  · rcases hk with hk0 | ⟨hk1, hk2⟩
    · have hk : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk
      have h1 := hagree z hz
      rw [(hax0 z hz).2] at h1
      simpa [cplx, BoundarySystem.r1] using h1
    · exact (step5' k hk1 hk2).2 z hz
  · apply Cn.ext
    intro k
    rw [EuclideanSpace.single_apply]
    split_ifs with hkl
    · subst hkl
      exact hL1.coeff_last_eq_one z
    · by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, hn⟩ := Fin.ext hk0
        subst hk
        have := (hax0 z hz).1
        rw [← hA0] at this
        exact this
      · exact hzero_mid k (by omega) (hne_last k hkl) z hz

end Catlin.C84

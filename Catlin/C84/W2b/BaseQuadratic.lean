import Mathlib
import Catlin.C84.W1a.RkVanish
import Catlin.C84.W1a.Truncation
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.NF
import Catlin.C84.W2b.BaseLinear
import Catlin.C84.W2b.Lem91
import Catlin.C84.W2b.SchurRank
import Catlin.C84.W2b.PshOps
import Catlin.C84.W2b.NFsources
import Catlin.Cited.PolyIdentity
import Catlin.Cited.Hermitian
import Catlin.Cited.BlockTriangularDet
import Catlin.Cited.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

section BaseQuadraticHelpers

private theorem ite_true_helper {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t e : α) : @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false_helper {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P)
    (t e : α) : @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem zeval_finset_sum_aux {m : ℕ} {κ : Type*} (s : Finset κ) (f : κ → Poly (Fin m))
    (x : Fin m → ℂ) : Poly.zeval (∑ k ∈ s, f k) x = ∑ k ∈ s, Poly.zeval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.zeval]
  | insert a s ha ih => rw [Finset.sum_insert ha, Poly.zeval_add, ih, Finset.sum_insert ha]

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ :=
  Poly.zcoeff_add p q _ _

private theorem zcoeffParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p - q) α β γ δ =
      Poly.zcoeffParam p α β γ δ - Poly.zcoeffParam q α β γ δ :=
  Poly.zcoeff_sub p q _ _

private theorem toFnParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (p - q) x = Poly.toFnParam p x - Poly.toFnParam q x := by
  simp [Poly.toFnParam, Poly.zeval]

private theorem slice_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (p - q) θ = Poly.slice p θ - Poly.slice q θ :=
  map_sub (Poly.sliceHom θ) p q

private theorem zcoeffParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ k ∈ s, g k) α β γ δ =
      ∑ k ∈ s, Poly.zcoeffParam (g k) α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem toFnParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ k ∈ s, g k) x = ∑ k ∈ s, Poly.toFnParam (g k) x := by
  simp [Poly.toFnParam, Poly.zeval, map_sum]

private theorem toFn_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ k ∈ s, g k) z = ∑ k ∈ s, Poly.toFn (g k) z := by
  simp [Poly.toFn, Poly.zeval, map_sum]

private theorem zcoeffParam_conjPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.conjPoly p) α β γ δ = conj (Poly.zcoeffParam p β α δ γ) :=
  Poly.zcoeff_conjPoly p (Sum.elim α γ) (Sum.elim β δ)

private theorem eq_conjPoly_of_cplx {n N : ℕ} {r : Cn n × Cn N → ℝ} {P : Poly (Fin n ⊕ Fin N)}
    (hr : cplx r = Poly.toFnParam P) : P = Poly.conjPoly P := by
  apply Poly.toFnParam_injective
  funext x
  rw [Poly.toFnParam_conjPoly, ← congrFun hr x]
  simp [cplx]

private theorem im_toFnParam_eq_zero_of_eq_conjPoly {n N : ℕ} {q : Poly (Fin n ⊕ Fin N)}
    (hq : q = Poly.conjPoly q) (x : Cn n × Cn N) :
    (Poly.toFnParam q x).im = 0 := by
  have hx := congrArg (fun p => Poly.toFnParam p x) hq
  rw [Poly.toFnParam_conjPoly] at hx
  have him := congrArg Complex.im hx
  simp only [Complex.conj_im] at him
  linarith

private theorem coeff_mul_X_eq {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ) (u : σ) (e : σ →₀ ℕ) :
    (p * MvPolynomial.X u).coeff e =
      if 1 ≤ e u then p.coeff (e - Finsupp.single u 1) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hX1 : (MvPolynomial.X u : MvPolynomial σ ℂ) ^ 1 =
        MvPolynomial.monomial (Finsupp.single u 1) (1 : ℂ) :=
      MvPolynomial.X_pow_eq_monomial
    have hX : (MvPolynomial.X u : MvPolynomial σ ℂ) =
        MvPolynomial.monomial (Finsupp.single u 1) (1 : ℂ) := by
      simpa using hX1
    rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases he : 1 ≤ e u
    · simp only [he, ↓reduceIte]
      have hiff : d + Finsupp.single u 1 = e ↔ d = e - Finsupp.single u 1 := by
        constructor
        · intro h
          ext v
          have hv := congrArg (fun f => f v) h
          by_cases hvu : v = u
          · subst hvu
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hv ⊢
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              eq_false (Ne.symm hvu), ↓reduceIte, add_zero, tsub_zero] at hv ⊢
            exact hv
        · intro h
          ext v
          have hv := congrArg (fun f => f v) h
          by_cases hvu : v = u
          · subst hvu
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hv ⊢
            omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              eq_false (Ne.symm hvu), ↓reduceIte, add_zero, tsub_zero] at hv ⊢
            exact hv
      by_cases hd : d = e - Finsupp.single u 1
      · have hde : d + Finsupp.single u 1 = e := hiff.mpr hd
        simp only [eq_true hde, eq_true hd, ↓reduceIte]
      · have hde : d + Finsupp.single u 1 ≠ e := fun h => hd (hiff.mp h)
        simp only [eq_false hde, eq_false hd, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      have hne : d + Finsupp.single u 1 ≠ e := by
        intro h
        have hu := congrArg (fun f => f u) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hu
        omega
      simp [hne]
  | add p₁ p₂ hp₁ hp₂ =>
    have hadd : (p₁ * MvPolynomial.X u + p₂ * MvPolynomial.X u).coeff e =
        (p₁ * MvPolynomial.X u).coeff e + (p₂ * MvPolynomial.X u).coeff e := by simp
    rw [add_mul, hadd, hp₁, hp₂]
    split_ifs <;> simp

private theorem zcoeffParam_zParam_mul {n N : ℕ} (m : Fin n) (Q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam m * Q) α β γ δ =
      if 1 ≤ α m then Poly.zcoeffParam Q (α - Pi.single m 1) β γ δ else 0 := by
  classical
  rw [Poly.zcoeffParam, Poly.zcoeff, Poly.zParam, Poly.z, mul_comm, coeff_mul_X_eq]
  simp only [Poly.biIdx_inl, Sum.elim_inl]
  by_cases hm : 1 ≤ α m
  · simp only [hm, ↓reduceIte]
    have hsub : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) -
        Finsupp.single (Sum.inl (Sum.inl m)) 1 =
        Poly.biIdx (Sum.elim (α - Pi.single m 1) γ) (Sum.elim β δ) := by
      ext t
      cases t with
      | inl s =>
        cases s with
        | inl j =>
          by_cases hjm : j = m
          · subst hjm
            simp [Poly.biIdx_inl, Pi.single_eq_same]
          · simp [Poly.biIdx_inl, Pi.single_eq_of_ne hjm,
              show Sum.inl (Sum.inl m) ≠ (Sum.inl (Sum.inl j) :
                (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) from
                fun h => hjm (Sum.inl.inj (Sum.inl.inj h)).symm]
        | inr l => simp [Poly.biIdx_inl]
      | inr s => simp [Poly.biIdx_inr]
    rw [hsub]
    rfl
  · simp [hm]

private theorem zcoeffParam_zbarParam_mul {n N : ℕ} (m : Fin n) (Q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zbarParam m * Q) α β γ δ =
      if 1 ≤ β m then Poly.zcoeffParam Q α (β - Pi.single m 1) γ δ else 0 := by
  classical
  rw [Poly.zcoeffParam, Poly.zcoeff, Poly.zbarParam, Poly.zbar, mul_comm, coeff_mul_X_eq]
  simp only [Poly.biIdx_inr, Sum.elim_inl]
  by_cases hm : 1 ≤ β m
  · simp only [hm, ↓reduceIte]
    have hsub : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) -
        Finsupp.single (Sum.inr (Sum.inl m)) 1 =
        Poly.biIdx (Sum.elim α γ) (Sum.elim (β - Pi.single m 1) δ) := by
      ext t
      cases t with
      | inl s => simp [Poly.biIdx_inl]
      | inr s =>
        cases s with
        | inl j =>
          by_cases hjm : j = m
          · subst hjm
            simp [Poly.biIdx_inr, Pi.single_eq_same]
          · simp [Poly.biIdx_inr, Pi.single_eq_of_ne hjm,
              show Sum.inr (Sum.inl m) ≠ (Sum.inr (Sum.inl j) :
                (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) from
                fun h => hjm (Sum.inl.inj (Sum.inr.inj h)).symm]
        | inr l => simp [Poly.biIdx_inr]
    rw [hsub]
    rfl
  · simp [hm]

private theorem zcoeffParam_zParam {n N : ℕ} (m : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam m) α β γ δ =
      if α = Pi.single m 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
  have h : (Poly.zParam m : Poly (Fin n ⊕ Fin N)) = Poly.zmonoParam (Pi.single m 1) 0 0 0 := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    rw [Poly.toFnParam_zParam, Poly.toFnParam_zmonoParam]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single m]
    · simp
    · intro i _ him; simp [Pi.single_eq_of_ne him]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  rw [h, Poly.zcoeffParam_zmonoParam]
  simp [eq_comm]

private theorem zcoeffParam_zbarParam {n N : ℕ} (m : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zbarParam m) α β γ δ =
      if α = 0 ∧ β = Pi.single m 1 ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
  have h : (Poly.zbarParam m : Poly (Fin n ⊕ Fin N)) = Poly.zmonoParam 0 (Pi.single m 1) 0 0 := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    rw [Poly.toFnParam_zbarParam, Poly.toFnParam_zmonoParam]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]
    rw [Finset.prod_eq_single m]
    · simp
    · intro i _ him; simp [Pi.single_eq_of_ne him]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  rw [h, Poly.zcoeffParam_zmonoParam]
  simp [eq_comm]

private theorem eq_single_one_of_sum_eq_one {n : ℕ} {α : Fin n → ℕ}
    (hsum : ∑ i : Fin n, α i = 1) : ∃ j : Fin n, α = Pi.single j 1 := by
  have hne : ∃ j : Fin n, α j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : ∑ i : Fin n, α i = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    have hle : α i ≤ ∑ k : Fin n, α k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.single_eq_same]
    omega
  · have hpair : α i + α j ≤ ∑ k : Fin n, α k :=
      Finset.add_le_sum (f := α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ j) hij
    rw [Pi.single_eq_of_ne hij]
    omega

open Classical in
private noncomputable def truncZwtPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ d ∈ P.support,
    if wt μ (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j))) = s
    then MvPolynomial.monomial d (P.coeff d)
    else 0

open Classical in
private theorem zcoeffParam_truncZwtPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (truncZwtPoly μ s P) α β γ δ =
      if wt μ α β = s then Poly.zcoeffParam P α β γ δ else 0 := by
  unfold truncZwtPoly Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if wt μ (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j))) = s then
        MvPolynomial.monomial d (P.coeff d)
      else 0).coeff d₀ =
        if d = d₀ then (if wt μ α β = s then P.coeff d₀ else 0) else 0 := by
    intro d
    by_cases hd : d = d₀
    · subst hd
      have hα : (fun j => d₀ (Sum.inl (Sum.inl j))) = α :=
        funext fun j => Poly.biIdx_inl (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      have hβ : (fun j => d₀ (Sum.inr (Sum.inl j))) = β :=
        funext fun j => Poly.biIdx_inr (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      rw [hα, hβ, ite_true_helper rfl]
      by_cases hwt : wt μ α β = s
      · rw [ite_true_helper hwt, ite_true_helper hwt, MvPolynomial.coeff_monomial,
          ite_true_helper rfl]
      · rw [ite_false_helper hwt, ite_false_helper hwt]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
    · rw [ite_false_helper hd]
      by_cases hwt : wt μ (fun j => d (Sum.inl (Sum.inl j)))
          (fun j => d (Sum.inr (Sum.inl j))) = s
      · rw [ite_true_helper hwt, MvPolynomial.coeff_monomial, ite_false_helper hd]
      · rw [ite_false_helper hwt]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
  rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ P.support
  · rw [ite_true_helper hmem]
  · have hp0 : P.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [ite_false_helper hmem]
    change (0 : ℂ) = if wt μ α β = s then P.coeff d₀ else 0
    rw [hp0, ite_self]

private theorem truncZwtPoly_conjPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (Poly.conjPoly P) = Poly.conjPoly (truncZwtPoly μ s P) := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  rw [zcoeffParam_truncZwtPoly, zcoeffParam_conjPoly, zcoeffParam_conjPoly,
    zcoeffParam_truncZwtPoly, wt_comm μ α β]
  by_cases hwt : wt μ β α = s
  · simp [hwt]
  · simp [hwt]

open Classical in
private theorem zcoeff_slice_truncZwtPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) (θ : Cn N) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.slice (truncZwtPoly μ s P) θ) α β =
      if wt μ α β = s then Poly.zcoeff (Poly.slice P θ) α β else 0 := by
  let αd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
    fun d j => d (Sum.inl (Sum.inl j))
  let βd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
    fun d j => d (Sum.inr (Sum.inl j))
  let γd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
    fun d l => d (Sum.inl (Sum.inr l))
  let δd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
    fun d l => d (Sum.inr (Sum.inr l))
  have hslice_mono : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β =
        if αd d = α ∧ βd d = β then
          P.coeff d * ((∏ l, θ l ^ γd d l) * (∏ l, conj (θ l) ^ δd d l))
        else 0 := by
    intro d
    have hd_idx : d = Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) := by
      ext t; rcases t with (j | l) | (j | l) <;> rfl
    have hd : MvPolynomial.monomial d (P.coeff d) =
        MvPolynomial.C (P.coeff d) * Poly.zmonoParam (αd d) (βd d) (γd d) (δd d) := by
      rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
    rw [hd, Poly.slice_mul, Poly.slice_C, Poly.slice_zmonoParam]
    unfold Poly.zcoeff
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    have hz := Poly.zcoeff_zmono (αd d) (βd d) α β
    unfold Poly.zcoeff at hz
    rw [hz]
    by_cases hab : αd d = α ∧ βd d = β <;> simp [hab]
  have hlhs_sum : Poly.zcoeff (Poly.slice (truncZwtPoly μ s P) θ) α β =
      ∑ d ∈ P.support,
        if wt μ (αd d) (βd d) = s then
          Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β
        else 0 := by
    unfold truncZwtPoly Poly.slice
    rw [map_sum]
    unfold Poly.zcoeff
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hwt : wt μ (αd d) (βd d) = s
    · simp only [αd, βd] at hwt
      rw [ite_true_helper hwt, ite_true_helper hwt]
    · simp only [αd, βd] at hwt
      rw [ite_false_helper hwt, ite_false_helper hwt]
      rfl
  have hP_sum : Poly.zcoeff (Poly.slice P θ) α β =
      ∑ d ∈ P.support, Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β := by
    conv_lhs => rw [P.as_sum]
    unfold Poly.slice
    rw [map_sum]
    unfold Poly.zcoeff
    rw [MvPolynomial.coeff_sum]
  rw [hlhs_sum]
  by_cases hwt : wt μ α β = s
  · rw [ite_true_helper hwt, hP_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hab : αd d = α ∧ βd d = β
    · have hwt_d : wt μ (αd d) (βd d) = s := by rw [hab.1, hab.2, hwt]
      rw [ite_true_helper hwt_d]
    · rw [hslice_mono d, ite_false_helper hab, ite_self]
  · rw [ite_false_helper hwt]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hwt_d : wt μ (αd d) (βd d) = s
    · have hne : ¬(αd d = α ∧ βd d = β) := fun hab => hwt (by rw [← hab.1, ← hab.2, hwt_d])
      rw [ite_true_helper hwt_d, hslice_mono d, ite_false_helper hne]
    · rw [ite_false_helper hwt_d]

private theorem rpow_sum_finset {ι : Type*} (S : Finset ι) {t : ℝ} (ht : 0 < t) (f : ι → ℝ) :
    t ^ (∑ i ∈ S, f i) = ∏ i ∈ S, t ^ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.rpow_add ht, Finset.prod_insert ha, ih]

private theorem toFnParam_zmonoParam_weightDilation {n N : ℕ} (μ : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (α : Fin n → ℕ) (β : Fin n → ℕ) (γ : Fin N → ℕ) (δ : Fin N → ℕ)
    (z : Cn n) (θ : Cn N) :
    Poly.toFnParam (Poly.zmonoParam α β γ δ) (weightDilation μ t z, θ) =
      ((Real.rpow t (wt μ α β) : ℝ) : ℂ) *
        Poly.toFnParam (Poly.zmonoParam α β γ δ) (z, θ) := by
  simp only [Poly.toFnParam_zmonoParam, weightDilation_apply, rpow_eq_pow]
  have h1 : (∏ i : Fin n, (((t ^ μ i : ℝ) : ℂ) * z i) ^ α i) =
      ((∏ i : Fin n, t ^ ((α i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, z i ^ α i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      mul_comm (μ i) (α i : ℝ)]
  have h2 : (∏ i : Fin n, conj (((t ^ μ i : ℝ) : ℂ) * z i) ^ β i) =
      ((∏ i : Fin n, t ^ ((β i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, conj (z i) ^ β i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_comm (μ i) (β i : ℝ)]
  rw [h1, h2]
  have hwt : wt μ α β = (∑ i : Fin n, (α i : ℝ) * μ i) + ∑ i : Fin n, (β i : ℝ) * μ i := by
    unfold wt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [hwt, Real.rpow_add ht, rpow_sum_finset Finset.univ ht, rpow_sum_finset Finset.univ ht,
    Complex.ofReal_mul]
  ring

private noncomputable def dilationLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun := weightDilation μ t
  map_add' x y := by
    apply Cn.ext; intro i
    simp [weightDilation, mul_add]
  map_smul' c x := by
    apply Cn.ext; intro i
    simp only [weightDilation_apply, RingHom.id_apply]
    change ((Real.rpow t (μ i) : ℝ) : ℂ) * (c * x i) =
      c * (((Real.rpow t (μ i) : ℝ) : ℂ) * x i)
    ring

private noncomputable def dilationCLE {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Cn n ≃L[ℂ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { dilationLM μ t with
      invFun := weightDilation (-μ) t
      left_inv := fun z => by
        apply Cn.ext; intro i
        simp only [dilationLM, weightDilation_apply, Pi.neg_apply, rpow_eq_pow]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
        simp
      right_inv := fun z => by
        apply Cn.ext; intro i
        simp only [dilationLM, weightDilation_apply, Pi.neg_apply, rpow_eq_pow]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
        simp }

open Classical in
private noncomputable def qPartPoly {n N : ℕ} (P : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ d ∈ P.support,
    if (∀ j : Fin n, d (Sum.inr (Sum.inl j)) = 0) ∧
       (∑ j : Fin n, d (Sum.inl (Sum.inl j)) = 2)
    then MvPolynomial.monomial d (P.coeff d)
    else 0

open Classical in
private theorem zcoeffParam_qPartPoly {n N : ℕ} (P : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (qPartPoly P) α β γ δ =
      if β = 0 ∧ ∑ j : Fin n, α j = 2 then Poly.zcoeffParam P α β γ δ else 0 := by
  unfold qPartPoly Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if (∀ j : Fin n, d (Sum.inr (Sum.inl j)) = 0) ∧
          (∑ j : Fin n, d (Sum.inl (Sum.inl j)) = 2)
       then MvPolynomial.monomial d (P.coeff d)
       else 0).coeff d₀ =
        if d = d₀ then (if β = 0 ∧ ∑ j : Fin n, α j = 2 then P.coeff d₀ else 0) else 0 := by
    intro d
    by_cases hd : d = d₀
    · subst hd
      have hβ : (∀ j : Fin n, d₀ (Sum.inr (Sum.inl j)) = 0) ↔ β = 0 := by
        constructor
        · intro h; ext j; simpa [d₀, Poly.biIdx_inr] using h j
        · intro h j; simp [d₀, Poly.biIdx_inr, h]
      have hα : (∑ j : Fin n, d₀ (Sum.inl (Sum.inl j))) = ∑ j : Fin n, α j :=
        Finset.sum_congr rfl fun j _ => Poly.biIdx_inl (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      rw [hα]
      by_cases hc : β = 0 ∧ ∑ j : Fin n, α j = 2
      · have hc' : (∀ j : Fin n, d₀ (Sum.inr (Sum.inl j)) = 0) ∧
            ∑ j : Fin n, α j = 2 := ⟨hβ.mpr hc.1, hc.2⟩
        rw [ite_true_helper hc', ite_true_helper rfl, ite_true_helper hc,
          MvPolynomial.coeff_monomial, ite_true_helper rfl]
      · have hc' : ¬((∀ j : Fin n, d₀ (Sum.inr (Sum.inl j)) = 0) ∧
            ∑ j : Fin n, α j = 2) := fun h => hc ⟨hβ.mp h.1, h.2⟩
        rw [ite_false_helper hc', ite_true_helper rfl, ite_false_helper hc]
        exact Poly.zcoeff_zero _ _
    · rw [ite_false_helper hd]
      by_cases hc : (∀ j : Fin n, d (Sum.inr (Sum.inl j)) = 0) ∧
          (∑ j : Fin n, d (Sum.inl (Sum.inl j)) = 2)
      · rw [ite_true_helper hc, MvPolynomial.coeff_monomial, ite_false_helper hd]
      · rw [ite_false_helper hc]
        exact Poly.zcoeff_zero _ _
  rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ P.support
  · rw [ite_true_helper hmem]
  · have hp0 : P.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [ite_false_helper hmem]
    change (0 : ℂ) = if β = 0 ∧ ∑ j : Fin n, α j = 2 then P.coeff d₀ else 0
    rw [hp0, ite_self]

open Classical in
private noncomputable def hEntryPoly {n N : ℕ} (P : Poly (Fin n ⊕ Fin N))
    (a b : Fin n) : Poly (Fin n ⊕ Fin N) :=
  ∑ d ∈ P.support,
    if (fun j : Fin n => d (Sum.inl (Sum.inl j))) = Pi.single a 1 ∧
       (fun j : Fin n => d (Sum.inr (Sum.inl j))) = Pi.single b 1
    then MvPolynomial.monomial
      (Poly.biIdx (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inl (Sum.inr l))))
                  (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inr (Sum.inr l)))))
      (P.coeff d)
    else 0

open Classical in
private theorem zcoeffParam_hEntryPoly {n N : ℕ} (P : Poly (Fin n ⊕ Fin N))
    (a b : Fin n) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (hEntryPoly P a b) α β γ δ =
      if α = 0 ∧ β = 0 then Poly.zcoeffParam P (Pi.single a 1) (Pi.single b 1) γ δ else 0 := by
  unfold hEntryPoly Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let e₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  let d₀ := Poly.biIdx (Sum.elim (Pi.single a 1) γ) (Sum.elim (Pi.single b 1) δ)
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if (fun j : Fin n => d (Sum.inl (Sum.inl j))) = Pi.single a 1 ∧
          (fun j : Fin n => d (Sum.inr (Sum.inl j))) = Pi.single b 1
       then MvPolynomial.monomial
         (Poly.biIdx (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inl (Sum.inr l))))
                     (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inr (Sum.inr l)))))
         (P.coeff d)
       else 0).coeff e₀ =
        if d = d₀ then (if α = 0 ∧ β = 0 then P.coeff d₀ else 0) else 0 := by
    intro d
    by_cases hcond : (fun j : Fin n => d (Sum.inl (Sum.inl j))) = Pi.single a 1 ∧
        (fun j : Fin n => d (Sum.inr (Sum.inl j))) = Pi.single b 1
    · rw [ite_true_helper hcond, MvPolynomial.coeff_monomial]
      have heq_iff : Poly.biIdx (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inl (Sum.inr l))))
          (Sum.elim (0 : Fin n → ℕ) (fun l => d (Sum.inr (Sum.inr l)))) = e₀ ↔
          (d = d₀ ∧ α = 0 ∧ β = 0) := by
        constructor
        · intro h
          have hα : α = 0 := funext fun j => by
            have := congrArg (fun f => f (Sum.inl (Sum.inl j))) h
            simpa [e₀, Poly.biIdx_inl] using this.symm
          have hβ : β = 0 := funext fun j => by
            have := congrArg (fun f => f (Sum.inr (Sum.inl j))) h
            simpa [e₀, Poly.biIdx_inr] using this.symm
          have hd : d = d₀ := by
            ext s
            rcases s with (j | l) | (j | l)
            · simpa [d₀, Poly.biIdx_inl] using congrFun hcond.1 j
            · have := congrArg (fun f => f (Sum.inl (Sum.inr l))) h
              simpa [e₀, d₀, Poly.biIdx_inl] using this
            · simpa [d₀, Poly.biIdx_inr] using congrFun hcond.2 j
            · have := congrArg (fun f => f (Sum.inr (Sum.inr l))) h
              simpa [e₀, d₀, Poly.biIdx_inr] using this
          exact ⟨hd, hα, hβ⟩
        · rintro ⟨rfl, rfl, rfl⟩
          ext s
          rcases s with (j | l) | (j | l) <;>
            simp [e₀, d₀, Poly.biIdx_inl, Poly.biIdx_inr]
      by_cases h1 : d = d₀
      · subst h1
        rw [ite_true_helper rfl]
        by_cases h0 : α = 0 ∧ β = 0
        · rw [ite_true_helper h0, ite_true_helper (heq_iff.mpr ⟨rfl, h0⟩)]
        · rw [ite_false_helper h0, ite_false_helper (fun h => h0 (heq_iff.mp h).2)]
      · rw [ite_false_helper h1, ite_false_helper (fun h => h1 (heq_iff.mp h).1)]
    · rw [ite_false_helper hcond]
      have hne : d ≠ d₀ := by
        rintro rfl
        apply hcond
        exact ⟨funext fun j => Poly.biIdx_inl _ _ (Sum.inl j),
               funext fun j => Poly.biIdx_inr _ _ (Sum.inl j)⟩
      rw [ite_false_helper hne]
      exact Poly.zcoeff_zero _ _
  rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ P.support
  · rw [ite_true_helper hmem]
  · have hp0 : P.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [ite_false_helper hmem]
    change (0 : ℂ) = if α = 0 ∧ β = 0 then P.coeff d₀ else 0
    rw [hp0, ite_self]

private theorem zcoeffParam_zParam_zbarParam_mul_of_indep {n N : ℕ}
    (a b : Fin n) {Q : Poly (Fin n ⊕ Fin N)}
    (hQ : ∀ α' β' γ' δ', Poly.zcoeffParam Q α' β' γ' δ' ≠ 0 → α' = 0 ∧ β' = 0)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam a * Poly.zbarParam b * Q) α β γ δ =
      if α = Pi.single a 1 ∧ β = Pi.single b 1 then Poly.zcoeffParam Q 0 0 γ δ else 0 := by
  rw [mul_assoc, zcoeffParam_zParam_mul]
  by_cases ha : 1 ≤ α a
  · rw [ite_true_helper ha, zcoeffParam_zbarParam_mul]
    by_cases hb : 1 ≤ β b
    · rw [ite_true_helper hb]
      by_cases hab : α = Pi.single a 1 ∧ β = Pi.single b 1
      · rw [hab.1, hab.2, tsub_self, tsub_self, ite_true_helper ⟨rfl, rfl⟩]
      · rw [ite_false_helper hab]
        by_contra hne
        obtain ⟨ha0, hb0⟩ := hQ _ _ _ _ hne
        apply hab
        constructor
        · ext i
          have hi := congrFun ha0 i
          by_cases hia : i = a
          · subst hia
            have hi1 : (Pi.single i 1 : Fin n → ℕ) i = 1 := Pi.single_eq_same i 1
            rw [Pi.sub_apply, hi1, Pi.zero_apply] at hi; omega
          · simp only [Pi.sub_apply, Pi.single_eq_of_ne hia, tsub_zero] at hi ⊢; exact hi
        · ext i
          have hi := congrFun hb0 i
          by_cases hib : i = b
          · subst hib
            have hi1 : (Pi.single i 1 : Fin n → ℕ) i = 1 := Pi.single_eq_same i 1
            rw [Pi.sub_apply, hi1, Pi.zero_apply] at hi; omega
          · simp only [Pi.sub_apply, Pi.single_eq_of_ne hib, tsub_zero] at hi ⊢; exact hi
    · rw [ite_false_helper hb]
      have hne : ¬(α = Pi.single a 1 ∧ β = Pi.single b 1) := by
        rintro ⟨_, hβ⟩
        have := congrFun hβ b
        simp only [Pi.single_eq_same] at this
        omega
      rw [ite_false_helper hne]
  · rw [ite_false_helper ha]
    have hne : ¬(α = Pi.single a 1 ∧ β = Pi.single b 1) := by
      rintro ⟨hα, _⟩
      have := congrFun hα a
      simp only [Pi.single_eq_same] at this
      omega
    rw [ite_false_helper hne]

private theorem oneTwoWeight_recip_zero {n : ℕ} (j : Fin n) (hj : j.val = 0) :
    (oneTwoWeight n).recip j = 1 := by
  rw [Weight.recip_apply]
  change wtRecip (if j.val = 0 then (1 : WithTop ℝ) else ((2 : ℝ) : WithTop ℝ)) = 1
  simp [hj, wtRecip]

private theorem oneTwoWeight_recip_pos {n : ℕ} (j : Fin n) (hj : j.val ≠ 0) :
    (oneTwoWeight n).recip j = 1 / 2 := by
  rw [Weight.recip_apply]
  change wtRecip (if j.val = 0 then (1 : WithTop ℝ) else ((2 : ℝ) : WithTop ℝ)) = 1 / 2
  simp [hj, wtRecip]

private theorem wt_oneTwoWeight_eq_one_cases {n : ℕ} (hn : 0 < n) {α β : Fin n → ℕ}
    (hwt : wt (oneTwoWeight n).recip α β = 1) :
    (α = Pi.single ⟨0, hn⟩ 1 ∧ β = 0) ∨
    (α = 0 ∧ β = Pi.single ⟨0, hn⟩ 1) ∨
    (α ⟨0, hn⟩ = 0 ∧ β ⟨0, hn⟩ = 0 ∧
      ((β = 0 ∧ ∑ j : Fin n, α j = 2) ∨
       (α = 0 ∧ ∑ j : Fin n, β j = 2) ∨
       (∃ a b : Fin n, 1 ≤ a.val ∧ 1 ≤ b.val ∧ α = Pi.single a 1 ∧ β = Pi.single b 1))) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hrec0 : (oneTwoWeight n).recip i₀ = 1 := by
    change wtRecip (if i₀.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1
    simp [i₀, wtRecip]
  have hrec_pos : ∀ j : Fin n, 1 ≤ j.val → (oneTwoWeight n).recip j = 1 / 2 := by
    intro j hj
    have hj0 : j.val ≠ 0 := by omega
    change wtRecip (if j.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1 / 2
    simp [hj0, wtRecip]
  have hsplit : 2 * wt (oneTwoWeight n).recip α β =
      ((2 * (α i₀ + β i₀) + ∑ j ∈ Finset.univ.erase i₀, (α j + β j) : ℕ) : ℝ) := by
    unfold wt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrec0]
    have hsum_er : ∑ j ∈ Finset.univ.erase i₀, ((α j : ℝ) + (β j : ℝ)) * (oneTwoWeight n).recip j =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, ((α j : ℝ) + (β j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hj1 : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      rw [hrec_pos j hj1]
      ring
    rw [hsum_er]
    push_cast
    ring
  have hnat : 2 * (α i₀ + β i₀) + ∑ j ∈ Finset.univ.erase i₀, (α j + β j) = 2 := by
    have hreal : ((2 * (α i₀ + β i₀) + ∑ j ∈ Finset.univ.erase i₀, (α j + β j) : ℕ) : ℝ) =
        (2 : ℕ) := by
      rw [← hsplit, hwt]
      norm_num
    exact_mod_cast hreal
  by_cases h0 : α i₀ + β i₀ = 1
  · have hrest : ∑ j ∈ Finset.univ.erase i₀, (α j + β j) = 0 := by omega
    have hzero : ∀ j : Fin n, j ≠ i₀ → α j = 0 ∧ β j = 0 := by
      intro j hj
      have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hrest j hj_mem
      omega
    by_cases hα0 : α i₀ = 1
    · left
      have hβ0 : β i₀ = 0 := by omega
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · by_cases hj : j = i₀
        · subst hj; dsimp [i₀] at hα0 ⊢; simp [hα0]
        · have hj' : j ≠ ⟨0, hn⟩ := hj
          simp [Pi.single_eq_of_ne hj', (hzero j hj).1]
      · by_cases hj : j = i₀
        · subst hj; dsimp [i₀] at hβ0 ⊢; simp [hβ0]
        · simp [(hzero j hj).2]
    · right; left
      have hα0' : α i₀ = 0 := by omega
      have hβ0 : β i₀ = 1 := by omega
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · by_cases hj : j = i₀
        · subst hj; dsimp [i₀] at hα0' ⊢; simp [hα0']
        · simp [(hzero j hj).1]
      · by_cases hj : j = i₀
        · subst hj; dsimp [i₀] at hβ0 ⊢; simp [hβ0]
        · have hj' : j ≠ ⟨0, hn⟩ := hj
          simp [Pi.single_eq_of_ne hj', (hzero j hj).2]
  · right; right
    have hi0_sum : α i₀ + β i₀ = 0 := by omega
    have hα_i0 : α i₀ = 0 := by omega
    have hβ_i0 : β i₀ = 0 := by omega
    have htot_sum : (∑ j : Fin n, α j) + (∑ j : Fin n, β j) = 2 := by
      have h1 : ∑ j : Fin n, (α j + β j) =
          (α i₀ + β i₀) + ∑ j ∈ Finset.univ.erase i₀, (α j + β j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [Finset.sum_add_distrib] at h1
      omega
    refine ⟨hα_i0, hβ_i0, ?_⟩
    by_cases hβs : ∑ j : Fin n, β j = 0
    · left
      refine ⟨funext fun j => ?_, by omega⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hβs j (Finset.mem_univ j)
    · by_cases hαs : ∑ j : Fin n, α j = 0
      · right; left
        refine ⟨funext fun j => ?_, by omega⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hαs j (Finset.mem_univ j)
      · right; right
        have hα1 : ∑ j : Fin n, α j = 1 := by omega
        have hβ1 : ∑ j : Fin n, β j = 1 := by omega
        obtain ⟨a, ha⟩ := eq_single_one_of_sum_eq_one hα1
        obtain ⟨b, hb⟩ := eq_single_one_of_sum_eq_one hβ1
        have ha1 : 1 ≤ a.val := by
          by_contra h
          have hai : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hai
          have := congrFun ha i₀
          simp [hα_i0] at this
        have hb1 : 1 ≤ b.val := by
          by_contra h
          have hbi : b = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hbi
          have := congrFun hb i₀
          simp [hβ_i0] at this
        exact ⟨a, b, ha1, hb1, ha, hb⟩

private noncomputable def substPoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N))
    (G : Fin n → Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.aeval
    (Sum.elim
      (Sum.elim G (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
      (Sum.elim (fun i => Poly.conjPoly (G i))
        (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
    f

private theorem isHolomorphicInZ_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (hg : ∀ i ∈ s, (g i).IsHolomorphicInZ) :
    (∑ i ∈ s, g i).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← MvPolynomial.C_0]
    exact Poly.isHolomorphicInZ_C 0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_finset_prod {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (hg : ∀ i ∈ s, (g i).IsHolomorphicInZ) :
    (∏ i ∈ s, g i).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← MvPolynomial.C_1]
    exact Poly.isHolomorphicInZ_C 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_pow {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (k : ℕ) : (p ^ k).IsHolomorphicInZ := by
  induction k with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact Poly.isHolomorphicInZ_C 1
  | succ k ih => rw [pow_succ]; exact ih.mul hp

private theorem isHolomorphicInZ_substPoly {n N : ℕ} {f : Poly (Fin n ⊕ Fin N)}
    {G : Fin n → Poly (Fin n ⊕ Fin N)}
    (hf : f.IsHolomorphicInZ) (hG : ∀ i : Fin n, (G i).IsHolomorphicInZ) :
    (substPoly f G).IsHolomorphicInZ := by
  classical
  unfold substPoly
  rw [f.as_sum, map_sum]
  refine isHolomorphicInZ_finset_sum f.support _ fun d hd => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
  let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
  let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
  let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
  have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hc : Poly.zcoeffParam f α β γ δ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  have hβ0 : β = 0 := hf α β γ δ hc
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (Poly.isHolomorphicInZ_C (f.coeff d)).mul
    (isHolomorphicInZ_finset_prod d.support _ fun s hs => ?_)
  apply isHolomorphicInZ_pow
  rcases s with (i | l) | (i | l)
  · exact hG i
  · exact Poly.isHolomorphicInZ_theta l
  · exfalso
    have hds : d (Sum.inr (Sum.inl i)) ≠ 0 := Finsupp.mem_support_iff.mp hs
    exact hds (congrFun hβ0 i)
  · exact Poly.isHolomorphicInZ_thetabar l

private theorem isHolomorphic_C_param {n N : ℕ} (c : ℂ) :
    Poly.IsHolomorphic (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [Poly.isHolomorphic_param_iff]
  intro α β γ δ hc
  simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = 0
  · constructor
    · ext j; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inl j))) h0
    · ext l; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inr l))) h0
  · simp [Ne.symm h0] at hc

private theorem isHolomorphic_theta {n N : ℕ} (l : Fin N) :
    (Poly.theta l : Poly (Fin n ⊕ Fin N)).IsHolomorphic := by
  classical
  rw [Poly.isHolomorphic_param_iff]
  intro α β γ δ hc
  have h : (Poly.theta l : Poly (Fin n ⊕ Fin N)) = Poly.zmonoParam 0 0 (Pi.single l 1) 0 := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    rw [Poly.toFnParam_theta, Poly.toFnParam_zmonoParam]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]
    rw [Finset.prod_eq_single l]
    · simp
    · intro k _ hkl; simp [Pi.single_eq_of_ne hkl]
    · intro hl; exact False.elim (hl (Finset.mem_univ l))
  rw [h, Poly.zcoeffParam_zmonoParam] at hc
  by_cases hcond : (0 : Fin n → ℕ) = α ∧ (0 : Fin n → ℕ) = β ∧ Pi.single l 1 = γ ∧ (0 : Fin N → ℕ) = δ
  · exact ⟨hcond.2.1.symm, hcond.2.2.2.symm⟩
  · simp [hcond] at hc

private theorem isHolomorphic_add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  rw [Poly.isHolomorphic_param_iff] at hp hq ⊢
  intro α β γ δ hc
  rw [zcoeffParam_add] at hc
  by_cases h1 : Poly.zcoeffParam p α β γ δ = 0
  · exact hq α β γ δ (fun h2 => hc (by rw [h1, h2, add_zero]))
  · exact hp α β γ δ h1

private theorem isHolomorphic_sub {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p - q).IsHolomorphic := by
  rw [Poly.isHolomorphic_param_iff] at hp hq ⊢
  intro α β γ δ hc
  rw [zcoeffParam_sub] at hc
  by_cases h1 : Poly.zcoeffParam p α β γ δ = 0
  · exact hq α β γ δ (fun h2 => hc (by rw [h1, h2, sub_zero]))
  · exact hp α β γ δ h1

private theorem isHolomorphic_mul {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p * q).IsHolomorphic := by
  classical
  intro A B hc
  change ((p * q).coeff (Poly.biIdx A B)) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨u, v⟩, huv, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hpu : p.coeff u ≠ 0 := left_ne_zero_of_mul hnz
  have hqv : q.coeff v ≠ 0 := right_ne_zero_of_mul hnz
  let Au : (Fin n ⊕ Fin N) → ℕ := fun x => u (Sum.inl x)
  let Bu : (Fin n ⊕ Fin N) → ℕ := fun y => u (Sum.inr y)
  let Av : (Fin n ⊕ Fin N) → ℕ := fun x => v (Sum.inl x)
  let Bv : (Fin n ⊕ Fin N) → ℕ := fun y => v (Sum.inr y)
  have hbu : Poly.biIdx Au Bu = u := Poly.biIdx_surj u
  have hbv : Poly.biIdx Av Bv = v := Poly.biIdx_surj v
  have hBu0 : Bu = 0 := hp Au Bu (by rwa [Poly.zcoeff, hbu])
  have hBv0 : Bv = 0 := hq Av Bv (by rwa [Poly.zcoeff, hbv])
  ext y
  have hy := congrArg (fun d => d (Sum.inr y)) hmem
  simp only [Finsupp.add_apply, Poly.biIdx_inr] at hy
  have hu0 : u (Sum.inr y) = 0 := congrFun hBu0 y
  have hv0 : v (Sum.inr y) = 0 := congrFun hBv0 y
  rw [← hy, hu0, hv0, add_zero, Pi.zero_apply]

private theorem isHolomorphic_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (hg : ∀ i ∈ s, (g i).IsHolomorphic) :
    (∑ i ∈ s, g i).IsHolomorphic := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← MvPolynomial.C_0]
    exact isHolomorphic_C_param 0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHolomorphic_add (hg a (Finset.mem_insert_self a t))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphic_finset_prod {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (hg : ∀ i ∈ s, (g i).IsHolomorphic) :
    (∏ i ∈ s, g i).IsHolomorphic := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← MvPolynomial.C_1]
    exact isHolomorphic_C_param 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isHolomorphic_mul (hg a (Finset.mem_insert_self a t))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphic_pow {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) (k : ℕ) : (p ^ k).IsHolomorphic := by
  induction k with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact isHolomorphic_C_param 1
  | succ k ih => rw [pow_succ]; exact isHolomorphic_mul ih hp

private theorem isHolomorphic_substPoly {n N : ℕ} {f : Poly (Fin n ⊕ Fin N)}
    {G : Fin n → Poly (Fin n ⊕ Fin N)}
    (hf : f.IsHolomorphic) (hG : ∀ i : Fin n, (G i).IsHolomorphic) :
    (substPoly f G).IsHolomorphic := by
  classical
  unfold substPoly
  rw [f.as_sum, map_sum]
  refine isHolomorphic_finset_sum f.support _ fun d hd => ?_
  let A : Fin n ⊕ Fin N → ℕ := fun x => d (Sum.inl x)
  let B : Fin n ⊕ Fin N → ℕ := fun y => d (Sum.inr y)
  have hbi : Poly.biIdx A B = d := Poly.biIdx_surj d
  have hc : Poly.zcoeff f A B ≠ 0 := by
    rw [Poly.zcoeff, hbi]
    exact MvPolynomial.mem_support_iff.mp hd
  have hB0 : B = 0 := hf A B hc
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine isHolomorphic_mul (isHolomorphic_C_param (f.coeff d))
    (isHolomorphic_finset_prod d.support _ fun s hs => ?_)
  apply isHolomorphic_pow
  rcases s with (i | l) | y
  · exact hG i
  · exact isHolomorphic_theta l
  · exfalso
    have hds : d (Sum.inr y) ≠ 0 := Finsupp.mem_support_iff.mp hs
    exact hds (congrFun hB0 y)

private theorem isHolomorphic_zParam {n N : ℕ} (j : Fin n) :
    (Poly.zParam j : Poly (Fin n ⊕ Fin N)).IsHolomorphic := by
  rw [Poly.isHolomorphic_param_iff]
  intro α β γ δ hc
  rw [zcoeffParam_zParam] at hc
  by_cases hcond : α = Pi.single j 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
  · exact ⟨hcond.2.1, hcond.2.2.2⟩
  · simp [hcond] at hc

private theorem isHolomorphic_smul_z {n : ℕ} (c : ℂ) (k : Fin n) :
    (MvPolynomial.C c * Poly.z k : Poly (Fin n)).IsHolomorphic := by
  classical
  intro α β hc
  have hz : (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn, Poly.zeval_z, Poly.toFn, Poly.zeval_mono]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hz, Poly.zcoeff, MvPolynomial.coeff_C_mul] at hc
  change c * Poly.zcoeff (Poly.zmono (Pi.single k 1) 0) α β ≠ 0 at hc
  rw [Poly.zcoeff_zmono] at hc
  by_cases h : Pi.single k 1 = α ∧ (0 : Fin n → ℕ) = β
  · exact h.2.symm
  · simp [h] at hc

private theorem zcoeff_slice_substPoly_quad {n N : ℕ}
    {qPoly : Poly (Fin n ⊕ Fin N)}
    (hq_props : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 →
      (∀ j : Fin n, j.val = 0 → α j = 0) ∧ β = 0 ∧ ∑ j : Fin n, α j = 2)
    {Φ_lin : Fin n → Poly (Fin n ⊕ Fin N)}
    (hΦ_lin : ∀ i : Fin n, 1 ≤ i.val → ∀ θ : Cn N,
      ∃ c : Fin n → ℂ, (∀ j : Fin n, j.val = 0 → c j = 0) ∧
        Poly.slice (Φ_lin i) θ = ∑ j : Fin n, MvPolynomial.C (c j) * Poly.z j)
    (θ : Cn N) :
    Poly.slice (substPoly qPoly Φ_lin) θ ∈ Hclass (oneTwoWeight n).recip 1 ∧
      (Poly.slice (substPoly qPoly Φ_lin) θ).IsHolomorphic ∧
      (∀ j : Fin n, Poly.zcoeff (Poly.slice (substPoly qPoly Φ_lin) θ) (Pi.single j 1) 0 = 0) := by
  classical
  let μ := (oneTwoWeight n).recip
  have hrec_pos : ∀ j : Fin n, 1 ≤ j.val → μ j = 1 / 2 := by
    intro j hj
    have hj0 : j.val ≠ 0 := by omega
    change wtRecip (if j.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1 / 2
    simp [hj0, wtRecip]
  have hslice_lin : ∀ i : Fin n, 1 ≤ i.val →
      Poly.slice (Φ_lin i) θ ∈ Hclass μ (1 / 2) ∧
      (Poly.slice (Φ_lin i) θ).IsHolomorphic ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff (Poly.slice (Φ_lin i) θ) α β ≠ 0 →
        β = 0 ∧ ∑ j : Fin n, α j = 1) := by
    intro i hi1
    obtain ⟨c, hc0, hslice_eq⟩ := hΦ_lin i hi1 θ
    have hterm : ∀ j : Fin n,
        MvPolynomial.C (c j) * Poly.z j ∈ Hclass μ (1 / 2) ∧
        Poly.IsHolomorphic (MvPolynomial.C (c j) * Poly.z j) ∧
        (∀ α β : Fin n → ℕ, Poly.zcoeff (MvPolynomial.C (c j) * Poly.z j) α β ≠ 0 →
          β = 0 ∧ ∑ k : Fin n, α k = 1) := by
      intro j
      by_cases hj0 : j.val = 0
      · have h0 : MvPolynomial.C (c j) * Poly.z j = 0 := by simp [hc0 j hj0]
        rw [h0]
        refine ⟨Poly.isHomog_zero μ (1 / 2),
          fun α β h => by simp [Poly.zcoeff] at h,
          fun α β h => by simp [Poly.zcoeff] at h⟩
      · have hj1 : 1 ≤ j.val := by omega
        have hz1 : (Poly.z j : Poly (Fin n)) = Poly.zmono (Pi.single j 1) 0 := by
          apply Poly.toFn_injective
          funext z
          simp only [Poly.toFn, Poly.zeval_z, Poly.zeval_mono, Pi.zero_apply, pow_zero,
            Finset.prod_const_one, mul_one]
          symm
          rw [Finset.prod_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
        have hz : MvPolynomial.C (c j) * Poly.z j = c j • Poly.zmono (Pi.single j 1) 0 := by
          rw [← hz1, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
        refine ⟨?_, isHolomorphic_smul_z (c j) j, fun α β h => ?_⟩
        · rw [hz]
          refine Hclass.smul (c j) ?_
          have hwt : wt μ (Pi.single j 1) 0 = 1 / 2 := by
            unfold wt
            rw [Finset.sum_eq_single j]
            · simp [hrec_pos j hj1]
            · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
            · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
          simpa [Hclass, ← hwt] using Poly.isHomog_zmono μ (Pi.single j 1) 0
        · rw [hz, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] at h
          change c j * Poly.zcoeff (Poly.zmono (Pi.single j 1) 0) α β ≠ 0 at h
          rw [Poly.zcoeff_zmono] at h
          by_cases heq : Pi.single j 1 = α ∧ (0 : Fin n → ℕ) = β
          · rw [← heq.1, ← heq.2]
            simp
          · simp [heq] at h
    rw [hslice_eq]
    refine ⟨?_, ?_, ?_⟩
    · induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact Poly.isHomog_zero μ (1 / 2)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact Poly.IsHomog.add (hterm a).1 ih
    · intro α β h
      rw [Poly.zcoeff, MvPolynomial.coeff_sum] at h
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hterm j).2.1 α β hj
    · intro α β h
      rw [Poly.zcoeff, MvPolynomial.coeff_sum] at h
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hterm j).2.2 α β hj
  have hmul_deg : ∀ (p q : Poly (Fin n)),
      (∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → β = 0 ∧ ∑ j : Fin n, α j = 1) →
      (∀ α β : Fin n → ℕ, Poly.zcoeff q α β ≠ 0 → β = 0 ∧ ∑ j : Fin n, α j = 1) →
      ∀ α β : Fin n → ℕ, Poly.zcoeff (p * q) α β ≠ 0 → β = 0 ∧ ∑ j : Fin n, α j = 2 := by
    intro p q hp hq α β hc
    change ((p * q).coeff (Poly.biIdx α β)) ≠ 0 at hc
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨u, v⟩, huv, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    let αu : Fin n → ℕ := fun j => u (Sum.inl j)
    let βu : Fin n → ℕ := fun j => u (Sum.inr j)
    let αv : Fin n → ℕ := fun j => v (Sum.inl j)
    let βv : Fin n → ℕ := fun j => v (Sum.inr j)
    have hpu := hp αu βu (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact left_ne_zero_of_mul hnz)
    have hqv := hq αv βv (by rw [Poly.zcoeff, Poly.biIdx_surj]; exact right_ne_zero_of_mul hnz)
    have hα : α = αu + αv := funext fun j => by
      have := congrArg (fun d => d (Sum.inl j)) hmem
      simpa [Poly.biIdx_inl] using this.symm
    have hβ : β = βu + βv := funext fun j => by
      have := congrArg (fun d => d (Sum.inr j)) hmem
      simpa [Poly.biIdx_inr] using this.symm
    rw [hα, hβ, hpu.1, hqv.1, add_zero]
    refine ⟨rfl, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hpu.2, hqv.2]
  have hq_slice_eq : ∀ d ∈ qPoly.support,
      ∃ (c : ℂ) (a b : Fin n), 1 ≤ a.val ∧ 1 ≤ b.val ∧
        Poly.slice (MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (MvPolynomial.monomial d (qPoly.coeff d))) θ =
          MvPolynomial.C c * (Poly.slice (Φ_lin a) θ * Poly.slice (Φ_lin b) θ) := by
    intro d hd
    let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
      ext s; rcases s with (j | l) | (j | l) <;> rfl
    have hc : Poly.zcoeffParam qPoly α β γ δ ≠ 0 := by
      rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    obtain ⟨hα0, hβ0, hα2⟩ := hq_props α β γ δ hc
    have hex_ab : ∃ a b : Fin n, 1 ≤ a.val ∧ 1 ≤ b.val ∧ α = Pi.single a 1 + Pi.single b 1 := by
      have hne : ∃ a : Fin n, 1 ≤ α a := by
        by_contra h
        simp only [not_exists, not_le, Nat.lt_one_iff] at h
        have : ∑ j : Fin n, α j = 0 := Finset.sum_eq_zero fun j _ => h j
        omega
      obtain ⟨a, ha⟩ := hne
      let α' := α - Pi.single a 1
      have hsum' : ∑ j : Fin n, α' j = 1 := by
        have h1 : α = α' + Pi.single a 1 := funext fun j => by
          by_cases hja : j = a
          · subst hja; simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
          · simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hja, tsub_zero, add_zero]
        have hsum_eq : ∑ j : Fin n, α j = ∑ j : Fin n, (α' j + (Pi.single a 1 : Fin n → ℕ) j) :=
          Finset.sum_congr rfl fun j _ => congrFun h1 j
        simp only [Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at hsum_eq
        omega
      obtain ⟨b, hb⟩ := eq_single_one_of_sum_eq_one hsum'
      have hab_eq : α = Pi.single a 1 + Pi.single b 1 := funext fun j => by
        by_cases hja : j = a
        · subst hja
          have hbj := congrFun hb j
          simp only [α', Pi.sub_apply, Pi.single_eq_same] at hbj
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · have hbj := congrFun hb j
          simp only [α', Pi.sub_apply, Pi.single_eq_of_ne hja, tsub_zero] at hbj
          simp only [Pi.add_apply, Pi.single_eq_of_ne hja, zero_add]
          exact hbj
      have ha1 : 1 ≤ a.val := by
        by_contra ha0
        have := congrFun hab_eq a
        simp only [hα0 a (by omega), Pi.add_apply, Pi.single_eq_same] at this
        omega
      have hb1 : 1 ≤ b.val := by
        by_contra hb0
        have := congrFun hab_eq b
        simp only [hα0 b (by omega), Pi.add_apply, Pi.single_eq_same] at this
        omega
      exact ⟨a, b, ha1, hb1, hab_eq⟩
    obtain ⟨a, b, ha1, hb1, hab⟩ := hex_ab
    have hd_mono : MvPolynomial.monomial d (qPoly.coeff d) =
        MvPolynomial.C (qPoly.coeff d) * (Poly.zParam a * Poly.zParam b *
          Poly.zmonoParam 0 0 γ δ) := by
      apply Poly.toFnParam_injective
      funext ⟨z, θ'⟩
      have hmono : MvPolynomial.monomial d (qPoly.coeff d) =
          MvPolynomial.C (qPoly.coeff d) * Poly.zmonoParam α β γ δ := by
        rw [← hbi, Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmono]
      simp only [Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_zParam,
        Poly.toFnParam_zmonoParam, hβ0, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        mul_one, one_mul, hab]
      congr 1
      have hprod : (∏ j : Fin n, z j ^ (Pi.single a 1 + Pi.single b 1 : Fin n → ℕ) j) =
          z a * z b := by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_eq_single a]
          · simp
          · intro j _ hja; simp [Pi.single_eq_of_ne hja]
          · intro ha'; exact False.elim (ha' (Finset.mem_univ a))
        · rw [Finset.prod_eq_single b]
          · simp
          · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
          · intro hb'; exact False.elim (hb' (Finset.mem_univ b))
      rw [hprod]
      ring
    let c : ℂ := qPoly.coeff d * ((∏ l, θ l ^ γ l) * (∏ l, conj (θ l) ^ δ l))
    refine ⟨c, a, b, ha1, hb1, ?_⟩
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn_slice, Poly.toFn, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_mul,
      ← Poly.toFn, ← Poly.toFn, Poly.toFn_slice, Poly.toFn_slice, hd_mono]
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have haeval_z : ∀ j : Fin n,
        MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (Poly.zParam j) = Φ_lin j := fun j => by
      simp [Poly.zParam, Poly.z]
    have haeval_th : Poly.toFnParam (MvPolynomial.aeval
        (Sum.elim
          (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
          (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
            (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
        (Poly.zmonoParam 0 0 γ δ)) (z, θ) =
        (∏ l, θ l ^ γ l) * (∏ l, conj (θ l) ^ δ l) := by
      have hz0 : (Poly.zmonoParam (0 : Fin n → ℕ) 0 γ δ : Poly (Fin n ⊕ Fin N)) =
          (∏ l : Fin N, Poly.theta l ^ γ l) * ∏ l : Fin N, Poly.thetabar l ^ δ l := by
        apply Poly.toFnParam_injective
        funext ⟨z', θ'⟩
        rw [Poly.toFnParam_zmonoParam, Poly.toFnParam]
        simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_mul,
          Poly.zeval, map_mul, map_prod, map_pow, Poly.theta, Poly.thetabar,
          Poly.z, Poly.zbar, MvPolynomial.eval_X]
        rfl
      have haeval_th1 : ∀ l : Fin N, MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (Poly.theta l) = Poly.theta l := fun l => by
        simp [Poly.theta, Poly.z]
      have haeval_th2 : ∀ l : Fin N, MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (Poly.thetabar l) = Poly.thetabar l := fun l => by
        simp [Poly.thetabar, Poly.zbar]
      rw [hz0, map_mul, map_prod, map_prod]
      simp_rw [map_pow, haeval_th1, haeval_th2]
      rw [Poly.toFnParam]
      simp only [Poly.zeval, map_mul, map_prod, map_pow, Poly.theta, Poly.thetabar,
        Poly.z, Poly.zbar, MvPolynomial.eval_X]
      rfl
    rw [haeval_z a, haeval_z b]
    simp only [Poly.toFnParam_mul, Poly.toFnParam_C, haeval_th]
    dsimp [c]
    ring
  have hmain : Poly.slice (substPoly qPoly Φ_lin) θ ∈ Hclass μ 1 ∧
      (Poly.slice (substPoly qPoly Φ_lin) θ).IsHolomorphic ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff (Poly.slice (substPoly qPoly Φ_lin) θ) α β ≠ 0 →
        β = 0 ∧ ∑ j : Fin n, α j = 2) := by
    unfold substPoly
    rw [qPoly.as_sum, map_sum]
    let evalMap : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
      Sum.elim
        (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
        (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
          (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N)))
    have hslice_sum : Poly.slice (∑ d ∈ qPoly.support, MvPolynomial.aeval evalMap (MvPolynomial.monomial d (qPoly.coeff d))) θ =
        ∑ d ∈ qPoly.support, Poly.slice (MvPolynomial.aeval evalMap (MvPolynomial.monomial d (qPoly.coeff d))) θ := by
      unfold Poly.slice
      rw [map_sum]
    rw [hslice_sum]
    have hterm_ok : ∀ d ∈ qPoly.support,
        Poly.slice (MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (MvPolynomial.monomial d (qPoly.coeff d))) θ ∈ Hclass μ 1 ∧
        (Poly.slice (MvPolynomial.aeval
          (Sum.elim
            (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
            (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
              (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
          (MvPolynomial.monomial d (qPoly.coeff d))) θ).IsHolomorphic ∧
        (∀ α β : Fin n → ℕ,
          Poly.zcoeff (Poly.slice (MvPolynomial.aeval
            (Sum.elim
              (Sum.elim Φ_lin (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
              (Sum.elim (fun i => Poly.conjPoly (Φ_lin i))
                (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N))))
            (MvPolynomial.monomial d (qPoly.coeff d))) θ) α β ≠ 0 →
            β = 0 ∧ ∑ j : Fin n, α j = 2) := by
      intro d hd
      obtain ⟨c, a, b, ha1, hb1, heq⟩ := hq_slice_eq d hd
      rw [heq]
      have hmul_hom : Poly.slice (Φ_lin a) θ * Poly.slice (Φ_lin b) θ ∈ Hclass μ 1 := by
        have h12 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
        rw [← h12]
        exact Hclass.mul (hslice_lin a ha1).1 (hslice_lin b hb1).1
      have hmul_deg' := hmul_deg (Poly.slice (Φ_lin a) θ) (Poly.slice (Φ_lin b) θ)
        (hslice_lin a ha1).2.2 (hslice_lin b hb1).2.2
      have hmul_hol : (Poly.slice (Φ_lin a) θ * Poly.slice (Φ_lin b) θ).IsHolomorphic :=
        fun α β hc => (hmul_deg' α β hc).1
      refine ⟨?_, ?_, ?_⟩
      · simpa [MvPolynomial.algebraMap_eq, Algebra.smul_def] using Hclass.smul c hmul_hom
      · intro α β hc
        rw [Poly.zcoeff, MvPolynomial.coeff_C_mul] at hc
        exact hmul_hol α β (right_ne_zero_of_mul hc)
      · intro α β hc
        rw [Poly.zcoeff, MvPolynomial.coeff_C_mul] at hc
        exact hmul_deg' α β (right_ne_zero_of_mul hc)
    refine ⟨?_, ?_, ?_⟩
    · have hsum_ind : ∀ s : Finset ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) →₀ ℕ),
          (∀ d ∈ s, Poly.slice (MvPolynomial.aeval evalMap (MvPolynomial.monomial d (qPoly.coeff d))) θ ∈ Hclass μ 1) →
          (∑ d ∈ s, Poly.slice (MvPolynomial.aeval evalMap (MvPolynomial.monomial d (qPoly.coeff d))) θ) ∈ Hclass μ 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact zero_mem_Hclass μ 1
        | insert d t hdt ih =>
          rw [Finset.sum_insert hdt]
          exact Hclass.add (hs d (Finset.mem_insert_self d t))
            (ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd'))
      exact hsum_ind qPoly.support fun d hd => (hterm_ok d hd).1
    · intro α β hc
      rw [Poly.zcoeff, MvPolynomial.coeff_sum] at hc
      obtain ⟨d, hd, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      exact (hterm_ok d hd).2.1 α β hnz
    · intro α β hc
      rw [Poly.zcoeff, MvPolynomial.coeff_sum] at hc
      obtain ⟨d, hd, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      exact (hterm_ok d hd).2.2 α β hnz
  refine ⟨hmain.1, hmain.2.1, fun j => ?_⟩
  by_contra hc
  have hsum := (hmain.2.2 (Pi.single j 1) 0 hc).2
  simp at hsum

private theorem dz_toFn_zero {m : ℕ} (q : Poly (Fin m)) (j : Fin m) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  classical
  have h0 : Poly.toFn (MvPolynomial.pderiv (Sum.inl j) q) 0 =
      Poly.zcoeff (MvPolynomial.pderiv (Sum.inl j) q) 0 0 := by
    rw [Poly.toFn_zero_pt, Poly.zcoeff, Poly.biIdx_zero]
  rw [Poly.dz_toFn, h0, Poly.zcoeff_pderivZ]
  simp

private theorem dz_dzbar_toFn_zero {m : ℕ} (q : Poly (Fin m)) (j k : Fin m) :
    dz j (dzbar k (Poly.toFn q)) 0 = Poly.zcoeff q (Pi.single j 1) (Pi.single k 1) := by
  classical
  rw [Poly.dzbar_toFn, dz_toFn_zero, Poly.zcoeff_pderivZbar]
  simp

private theorem leviForm_symm {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) (x y : Cn n) :
    LeviForm r z y x = conj (LeviForm r z x y) := by
  simp only [LeviForm_def, map_sum, map_mul, Complex.conj_conj]
  have hcoeff : ∀ j k : Fin n,
      conj (dz j (dzbar k (cplx r)) z) = dz k (dzbar j (cplx r)) z := by
    intro j k
    rw [conj_dz]
    have hfun : (fun w => conj (dzbar k (cplx r) w)) = dz k (cplx r) := by
      funext w
      rw [conj_dzbar]
      simp [cplx]
    rw [hfun, dz_dzbar_comm hr k j]
  simp only [hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private noncomputable def leviHermitianForm {n : ℕ} (r : Cn n → ℝ) (z : Cn n)
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    (holTangent r z) →ₗ[ℂ] (holTangent r z) →ₗ⋆[ℂ] ℂ :=
  Catlin.Standard.Algebra.mkHermitianForm
    (fun x y : holTangent r z => LeviForm r z x.1 y.1)
    (fun x₁ x₂ y => LeviForm_add_left r z x₁.1 x₂.1 y.1)
    (fun c x y => LeviForm_smul_left r z c x.1 y.1)
    (fun x y => leviForm_symm hr x.1 y.1)

private theorem leviRank_eq_hermitian_rank {n : ℕ} {r : Cn n → ℝ} {z : Cn n}
    (hr : ContDiffAt ℝ 2 (cplx r) z) :
    leviRank r z =
      Module.finrank ℂ (holTangent r z) -
        Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) := by
  have heq : Module.finrank ℂ (LinearMap.ker (leviHermitianForm r z hr)) =
      Module.finrank ℂ (leviNull r z) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x =>
          ⟨x.1.1, x.1.2, fun η hη =>
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff (leviHermitianForm r z hr) x.1).mp x.2 ⟨η, hη⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, y.2.1⟩,
            (Catlin.Standard.Algebra.mem_ker_hermitianForm_iff (leviHermitianForm r z hr) ⟨y.1, y.2.1⟩).mpr fun η =>
              y.2.2 η.1 η.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [leviRank, heq]

private theorem wtRecip_two : wtRecip (2 : WithTop ℝ) = (2 : ℝ)⁻¹ := rfl

private theorem wtRecip_three : wtRecip (3 : WithTop ℝ) = (3 : ℝ)⁻¹ := rfl

private def lam3Fn (n p : ℕ) (i : Fin n) : WithTop ℝ :=
  if i.val = 0 then 1 else if i.val ≤ p then 2 else 3

private theorem isWeightTuple_lam3Fn (n p : ℕ) : IsWeightTuple (lam3Fn n p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [lam3Fn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  · intro i j hij
    have hij' : i.val ≤ j.val := Fin.le_def.mp hij
    dsimp only [lam3Fn]
    split_ifs
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · omega
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (by norm_num)
    · omega
    · omega
    · exact le_rfl
  · intro k
    right
    by_cases hk0 : k.val = 0
    · refine ⟨Pi.single k 1, by simp, ?_⟩
      rw [Finset.sum_eq_single k]
      · simp [lam3Fn, hk0]
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
    · by_cases hkp : k.val ≤ p
      · refine ⟨Pi.single k 2, by simp, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Nat.cast_ofNat, lam3Fn, hk0, hkp, ↓reduceIte,
            wtRecip_two]
          norm_num
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro hk; exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))
      · refine ⟨Pi.single k 3, by simp, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, Nat.cast_ofNat, lam3Fn, hk0, hkp, ↓reduceIte,
            wtRecip_three]
          norm_num
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro hk; exact False.elim (hk (Finset.mem_Iic.mpr le_rfl))

private noncomputable def lam3Weight (n p : ℕ) : Weight n :=
  Weight.ofIsWeightTuple (isWeightTuple_lam3Fn n p)

private noncomputable def liftZPoly {n N : ℕ} (q : Poly (Fin n)) : Poly (Fin n ⊕ Fin N) :=
  MvPolynomial.rename
    (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)) q

private theorem toFnParam_liftZPoly {n N : ℕ} (q : Poly (Fin n)) (x : Cn n × Cn N) :
    Poly.toFnParam (liftZPoly q) x = Poly.toFn q x.1 := by
  simp only [liftZPoly, Poly.toFnParam, Poly.toFn, Poly.zeval, MvPolynomial.eval_rename]
  exact congrArg (fun g => MvPolynomial.eval g q) (funext fun s => by cases s <;> rfl)

private theorem zcoeffParam_liftZPoly_ne_zero {n N : ℕ} {q : Poly (Fin n)}
    {α β : Fin n → ℕ} {γ δ : Fin N → ℕ}
    (hc : Poly.zcoeffParam (liftZPoly q) α β γ δ ≠ 0) :
    γ = 0 ∧ δ = 0 ∧ Poly.zcoeff q α β ≠ 0 := by
  let f : Fin n ⊕ Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) :=
    Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)
  have hf : Function.Injective f := Sum.inl_injective.sumMap Sum.inl_injective
  obtain ⟨u, hu_eq, hu_ne⟩ := MvPolynomial.coeff_rename_ne_zero f q
    (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) hc
  have hα : (fun i => u (Sum.inl i)) = α := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inl i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hβ : (fun i => u (Sum.inr i)) = β := funext fun i => by
    have hi := congrArg (fun d => d (f (Sum.inr i))) hu_eq
    rw [Finsupp.mapDomain_apply_of_injective hf] at hi
    exact hi
  have hγ : γ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inl (Sum.inr l))) hu_eq
    have hnr : Sum.inl (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  have hδ : δ = 0 := funext fun l => by
    have hl := congrArg (fun d => d (Sum.inr (Sum.inr l))) hu_eq
    have hnr : Sum.inr (Sum.inr l) ∉ Set.range f := by
      rintro ⟨s, hs⟩
      cases s <;> simp [f] at hs
    rw [Finsupp.mapDomain_of_notMem_range u _ hnr] at hl
    exact hl.symm
  refine ⟨hγ, hδ, ?_⟩
  unfold Poly.zcoeff
  rw [← hα, ← hβ, Poly.biIdx_surj]
  exact hu_ne

private theorem zcoeffParam_liftZPoly {n N : ℕ} (q : Poly (Fin n))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (liftZPoly q) α β γ δ =
      if γ = 0 ∧ δ = 0 then Poly.zcoeff q α β else 0 := by
  by_cases h0 : γ = 0 ∧ δ = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [ite_true_helper ⟨rfl, rfl⟩]
    let f : Fin n ⊕ Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) :=
      Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin N) (Sum.inl : Fin n → Fin n ⊕ Fin N)
    have hf : Function.Injective f := Sum.inl_injective.sumMap Sum.inl_injective
    have hmap : Poly.biIdx (Sum.elim α (0 : Fin N → ℕ)) (Sum.elim β (0 : Fin N → ℕ)) =
        (Poly.biIdx α β).mapDomain f := by
      ext s
      rcases s with (i | l) | (i | l)
      · exact (Finsupp.mapDomain_apply_of_injective hf (Poly.biIdx α β) (Sum.inl i)).symm
      · have hnr : Sum.inl (Sum.inr l) ∉ Set.range f := by
          rintro ⟨t, ht⟩; cases t <;> simp [f] at ht
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnr]; rfl
      · exact (Finsupp.mapDomain_apply_of_injective hf (Poly.biIdx α β) (Sum.inr i)).symm
      · have hnr : Sum.inr (Sum.inr l) ∉ Set.range f := by
          rintro ⟨t, ht⟩; cases t <;> simp [f] at ht
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnr]; rfl
    change (MvPolynomial.rename f q).coeff
      (Poly.biIdx (Sum.elim α (0 : Fin N → ℕ)) (Sum.elim β (0 : Fin N → ℕ))) =
      q.coeff (Poly.biIdx α β)
    rw [hmap, MvPolynomial.coeff_rename_mapDomain f hf]
  · rw [ite_false_helper h0]
    by_contra hne
    obtain ⟨hγ, hδ, _⟩ := zcoeffParam_liftZPoly_ne_zero hne
    exact h0 ⟨hγ, hδ⟩

private theorem hclassParam_liftZPoly {n N : ℕ} {μ : Fin n → ℝ} {ε t : ℝ}
    {q : Poly (Fin n)} (hq : q ∈ Hclass μ t) :
    liftZPoly (N := N) q ∈ HclassParam (N := N) μ ε t := by
  rw [mem_HclassParam_iff]
  intro α β γ δ hc
  obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  simp only [wtParam_eq, Pi.zero_apply, CharP.cast_eq_zero, add_zero, zero_div,
    Finset.sum_const_zero]
  exact (mem_Hclass_iff.mp hq) α β hq_ne

private theorem hclassParamFn_liftZPoly {n N : ℕ} {μ : Fin n → ℝ} {ε t : ℝ}
    {g : Cn n → ℂ} (hg : g ∈ HclassFn μ t) :
    (fun x : Cn n × Cn N => g x.1) ∈ HclassParamFn (N := N) μ ε t := by
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨liftZPoly q, hclassParam_liftZPoly hq, funext fun x => (toFnParam_liftZPoly q x).symm⟩

private theorem withoutPureTerms_liftZPoly {n N : ℕ} {q : Poly (Fin n)}
    (hq : WithoutPureTerms q) : WithoutPureTerms (liftZPoly (N := N) q) := by
  rw [withoutPureTerms_param_iff]
  intro α β γ δ hc hpure
  obtain ⟨rfl, rfl, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  apply hq α β hq_ne
  rcases hpure with ⟨hβ, _, hα | h0⟩ | ⟨hα, _, hβ | h0⟩
  · exact Or.inl ⟨hβ, hα⟩
  · exact absurd rfl h0
  · exact Or.inr ⟨hα, hβ⟩
  · exact absurd rfl h0

private theorem dependsOnZParam_liftZPoly {n N : ℕ} {S : Set (Fin n)} {q : Poly (Fin n)}
    (hq : DependsOnZ S q) : DependsOnZParam S (liftZPoly (N := N) q) := by
  intro α β γ δ hc i hi
  obtain ⟨_, _, hq_ne⟩ := zcoeffParam_liftZPoly_ne_zero hc
  exact hq α β hq_ne i hi

private theorem isPshParam_fst {n N : ℕ} {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshParam (fun x : Cn n × Cn N => r x.1) := by
  let projFst : Cn (n + N) → Cn n := fun y => (paramEquiv.symm y).1
  have hproj_hol : Differentiable ℂ projFst := by
    let L : Cn (n + N) →L[ℂ] Cn n :=
      (ContinuousLinearMap.fst ℂ (Cn n) (Cn N)).comp paramEquiv.symm.toContinuousLinearMap
    exact L.differentiable
  have hproj_c2 : ContDiff ℝ 2 projFst := by
    rw [← contDiffOn_univ]
    exact ((hproj_hol.differentiableOn).contDiffOn_complex isOpen_univ (by decide)).restrict_scalars ℝ
  have hfn : (fun x : Cn n × Cn N => r x.1) ∘ paramEquiv.symm = r ∘ projFst := rfl
  refine ⟨?_, fun y _ ξ => ?_⟩
  · rw [hfn, contDiffOn_univ]
    exact (contDiffOn_univ.mp hr.1).comp hproj_c2
  · have hrc2 : ContDiffAt ℝ 2 (cplx r) (projFst y) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.1).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hlev : LeviForm ((fun x : Cn n × Cn N => r x.1) ∘ paramEquiv.symm) y ξ ξ =
        leviAt (cplx r) (projFst y) (fderiv ℂ projFst y ξ) (fderiv ℂ projFst y ξ) := by
      unfold LeviForm
      exact leviAt_comp_holomorphic isOpen_univ hproj_hol.differentiableOn (Set.mem_univ y)
        hrc2 ξ ξ
    rw [hlev]
    exact hr.2 (projFst y) (Set.mem_univ _) (fderiv ℂ projFst y ξ)

end BaseQuadraticHelpers

set_option maxHeartbeats 1000000 in
private theorem baseQuadratic_steps6to7_aux {n N p : ℕ} (hN : 1 ≤ N) (hpn : p + 1 < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p (p + 1))
    (hpsh : IsPshParam (F.r ⟨0, F.hn⟩))
    (P₀ Ptilde₀ qPoly : Poly (Fin n ⊕ Fin N))
    (H : Cn N → Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)
    (bPoly : Fin p → Fin (n - (p + 1)) → Poly (Fin n ⊕ Fin N))
    (hP₀_fn : cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P₀)
    (hP₀_lin : ∀ j : Fin n, 1 ≤ j.val → ∀ θ : Cn N, Poly.zcoeff (Poly.slice P₀ θ) (Pi.single j 1) 0 = 0)
    (hPtilde₀_def : Ptilde₀ = truncZwtPoly (oneTwoWeight n).recip 1 P₀)
    (hq_def : qPoly = qPartPoly Ptilde₀)
    (hrtilde_cplx : cplx (fun x => (Poly.toFnParam Ptilde₀ x).re) = Poly.toFnParam Ptilde₀)
    (hP₀_z1 : ∀ γ δ : Fin N → ℕ, Poly.zcoeffParam P₀ (Pi.single ⟨0, F.hn⟩ 1) 0 γ δ = if γ = 0 ∧ δ = 0 then 1 else 0)
    (step1 :
      (∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass (oneTwoWeight n).recip 1) ∧
      Ptilde₀ ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N 1 ∧
      (∀ θ : Cn N, Poly.slice Ptilde₀ θ ∈ Hclass (oneTwoWeight n).recip 1) ∧
      IsPshParam (fun x => (Poly.toFnParam Ptilde₀ x).re))
    (step2_holInZ : qPoly.IsHolomorphicInZ)
    (step2_qprops : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 →
      α ⟨0, F.hn⟩ = 0 ∧ β = 0 ∧ ∑ j : Fin n, α j = 2)
    (step2_fn : ∀ (z : Cn n) (θ : Cn N),
      Poly.toFnParam Ptilde₀ (z, θ) =
        ((2 * (z ⟨0, F.hn⟩).re + 2 * (Poly.toFnParam qPoly (z, θ)).re : ℝ) : ℂ) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          H θ a b * z ⟨a.val + 1, by omega⟩ * conj (z ⟨b.val + 1, by omega⟩))
    (step5 :
      (∀ (j : Fin p) (k : Fin (n - (p + 1))),
        bPoly j k ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
          (1 / 2 - (ParamWeight.ofWeight hstd.isFinite hε).recip ⟨p + 1 + k.val, by omega⟩) ∧
        (∀ α β γ δ, Poly.zcoeffParam (bPoly j k) α β γ δ ≠ 0 → α = 0 ∧ β = 0) ∧
        Poly.zcoeffParam (bPoly j k) 0 0 0 0 = 0 ∧
        0 < 1 / 2 - (ParamWeight.ofWeight hstd.isFinite hε).recip ⟨p + 1 + k.val, by omega⟩) ∧
      (∀ (θ : Cn N) (z : Cn n),
        (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          H θ a b * z ⟨a.val + 1, by omega⟩ * conj (z ⟨b.val + 1, by omega⟩)) =
          ((∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩ + ∑ k : Fin (n - (p + 1)),
            Poly.toFnParam (bPoly j k) (0, θ) * z ⟨p + 1 + k.val, by omega⟩‖ ^ 2 : ℝ) : ℂ)))
    (Φ_lin Φ_poly : Fin n → Poly (Fin n ⊕ Fin N))
    (Φ : Cn n × Cn N → Cn n)
    (hΦ_lin_def : ∀ i : Fin n, Φ_lin i =
      if hi0 : i.val = 0 then Poly.zParam i
      else if hip : i.val ≤ p then
        Poly.zParam i - ∑ k : Fin (n - (p + 1)),
          bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩
      else Poly.zParam i)
    (hΦ_poly_def : ∀ i : Fin n, Φ_poly i =
      if hi0 : i.val = 0 then Poly.zParam i - substPoly qPoly Φ_lin else Φ_lin i)
    (hΦ_def : ∀ x : Cn n × Cn N, Φ x = Cn.mk fun i => Poly.toFnParam (Φ_poly i) x) :
    (∀ i : Fin n, Φ_lin i ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
      ((ParamWeight.ofWeight hstd.isFinite hε).recip i)) ∧
    (∀ i : Fin n, (Φ_lin i).IsHolomorphicInZ) ∧
    qPoly ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N 1 ∧
    Differentiable ℂ Φ ∧
    (∀ i : Fin n, ∃ q ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
        ((ParamWeight.ofWeight hstd.isFinite hε).recip i),
      q.IsHolomorphic ∧ (fun x => Φ x i) = Poly.toFnParam q) := by
  have hn : 0 < n := F.hn
  let i₀ : Fin n := ⟨0, hn⟩
  let Ls₀ : ParamWeight n := ParamWeight.ofWeight hstd.isFinite hε
  have hLs₀_recip : Ls₀.recip = Λ₀.recip := ParamWeight.recip_ofWeight hstd.isFinite hε
  have hLs₀_eps : Ls₀.eps = ε := ParamWeight.eps_ofWeight hstd.isFinite hε
  have hΛ₀_0 : Λ₀.recip i₀ = 1 := by
    rw [Weight.recip_apply, hstd.hasBaseWeights.1 hn]
    simp [wtRecip]
  let rtilde : Cn n × Cn N → ℝ := fun x => (Poly.toFnParam Ptilde₀ x).re
  let idx : Fin p → Fin n := fun k => ⟨k.val + 1, by omega⟩
  let idxTail : Fin (n - 1) → Fin n := fun a => ⟨a.val + 1, by omega⟩
  let r_dim : ℕ := n - (p + 1)
  -- Step 6: Define Φ(w, θ) so that r̃₁(Φ(w, θ), θ) = 2 Re w₁ + ∑_{j=2}^{p+1} |w_j|².
  have hΦ_lin_mem : ∀ i : Fin n, Φ_lin i ∈ Ls₀.hclass N (Ls₀.recip i) := by
    intro i
    rw [hΦ_lin_def]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      have hz : Poly.zParam (N := N) i ∈ Ls₀.hclass N (Ls₀.recip i) := by
        simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt Ls₀.recip Ls₀.eps)
            (paramWt Ls₀.recip Ls₀.eps)) (Sum.inl (Sum.inl i)))
      exact hz
    · simp only [hi0, ↓reduceDIte]
      by_cases hip : i.val ≤ p
      · simp only [hip, ↓reduceDIte]
        have hi1 : 1 ≤ i.val := by omega
        have hrec_i : Ls₀.recip i = 1 / 2 := by
          rw [hLs₀_recip, Weight.recip_apply, hstd.hasBaseWeights.2 i hi1 hip]
          simp [wtRecip]
        have hz : Poly.zParam (N := N) i ∈ Ls₀.hclass N (Ls₀.recip i) := by
          simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt Ls₀.recip Ls₀.eps)
              (paramWt Ls₀.recip Ls₀.eps)) (Sum.inl (Sum.inl i)))
        have hsum_mem : (∑ k : Fin r_dim,
            bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) ∈
            Ls₀.hclass N (Ls₀.recip i) := by
          have hterm : ∀ k : Fin r_dim,
              bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩ ∈
                Ls₀.hclass N (Ls₀.recip i) := by
            intro k
            let k' : Fin n := ⟨p + 1 + k.val, by omega⟩
            have hb_m := (step5.1 ⟨i.val - 1, by omega⟩ k).1
            have hz_k : Poly.zParam (N := N) k' ∈ Ls₀.hclass N (Ls₀.recip k') := by
              simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
                (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt Ls₀.recip Ls₀.eps)
                  (paramWt Ls₀.recip Ls₀.eps)) (Sum.inl (Sum.inl k')))
            have hadd_t : (1 / 2 - Ls₀.recip k') + Ls₀.recip k' = Ls₀.recip i := by
              rw [hrec_i]; ring
            rw [← hadd_t]
            exact (monomialCalculus Ls₀ _ _ (1 / 2 - Ls₀.recip k') (Ls₀.recip k')).1.1 hb_m hz_k
          induction (Finset.univ : Finset (Fin r_dim)) using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty]
            exact Poly.isHomog_zero _ _
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (monomialCalculus Ls₀ _ _ (Ls₀.recip i) (Ls₀.recip i)).1.2 rfl (hterm a) ih
        rw [sub_eq_add_neg, ← neg_one_smul ℂ _]
        have hneg : ((-1 : ℂ) • ∑ k : Fin r_dim,
            bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) ∈
            Ls₀.hclass N (Ls₀.recip i) :=
          HclassParam.smul (-1) hsum_mem
        exact (monomialCalculus Ls₀ _ _ (Ls₀.recip i) (Ls₀.recip i)).1.2 rfl hz hneg
      · simp only [hip, ↓reduceDIte]
        simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
          (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt Ls₀.recip Ls₀.eps)
            (paramWt Ls₀.recip Ls₀.eps)) (Sum.inl (Sum.inl i)))
  have hΦ_lin_holInZ : ∀ i : Fin n, (Φ_lin i).IsHolomorphicInZ := by
    intro i
    rw [hΦ_lin_def]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]; exact Poly.isHolomorphicInZ_zParam i
    · simp only [hi0, ↓reduceDIte]
      by_cases hip : i.val ≤ p
      · simp only [hip, ↓reduceDIte]
        rw [sub_eq_add_neg, ← neg_one_smul ℂ _]
        refine (Poly.isHolomorphicInZ_zParam i).add ?_
        have hneg_smul : ∀ (p : Poly (Fin n ⊕ Fin N)), p.IsHolomorphicInZ →
            ((-1 : ℂ) • p).IsHolomorphicInZ := by
          intro p hp α β γ δ hc
          apply hp α β γ δ
          intro h0
          apply hc
          simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
          rw [show p.coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) = 0 from h0, mul_zero]
        apply hneg_smul
        refine isHolomorphicInZ_finset_sum Finset.univ _ fun k _ => ?_
        have hb_hol : (bPoly ⟨i.val - 1, by omega⟩ k).IsHolomorphicInZ := by
          intro α β γ δ hc
          exact ((step5.1 ⟨i.val - 1, by omega⟩ k).2.1 α β γ δ hc).2
        exact hb_hol.mul (Poly.isHolomorphicInZ_zParam ⟨p + 1 + k.val, by omega⟩)
      · simp only [hip, ↓reduceDIte]; exact Poly.isHolomorphicInZ_zParam i
  have hq_mem : qPoly ∈ Ls₀.hclass N 1 := by
    refine (monomialCalculus Ls₀ Ptilde₀ 0 1 0).2.2.2.2.1 step1.2.1 qPoly fun α β γ δ => ?_
    rw [hq_def]
    rw [zcoeffParam_qPartPoly]
    by_cases h : β = 0 ∧ ∑ j : Fin n, α j = 2
    · exact Or.inr (ite_true_helper h _ _)
    · exact Or.inl (ite_false_helper h _ _)
  have hsubst_q := (subst Ls₀ hq_mem).1 Φ_lin hΦ_lin_mem
  have hq_indep_0 : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
    intro α β γ δ hc
    have hp' := step2_qprops α β γ δ hc
    exact ⟨hp'.1, congrFun hp'.2.1 i₀⟩
  have step6 : ∀ (θ : Cn N) (w : Cn n),
      rtilde (Φ (w, θ), θ) = 2 * (w i₀).re + ∑ j : Fin p, ‖w (idx j)‖ ^ 2 := by
    intro θ w
    obtain ⟨z, hz_def⟩ : ∃ z : Cn n, z = Φ (w, θ) := ⟨Φ (w, θ), rfl⟩
    have hz_non0 : ∀ j : Fin n, j.val ≠ 0 → Poly.toFnParam (Φ_lin j) (w, θ) = z j := by
      intro j hjv
      rw [hz_def]
      rw [hΦ_def, Cn.mk_apply, hΦ_poly_def]
      simp only [hjv, ↓reduceDIte]
    have hq_val : Poly.toFnParam (substPoly qPoly Φ_lin) (w, θ) = Poly.toFnParam qPoly (z, θ) := by
      dsimp only [substPoly]
      rw [hsubst_q.1 w θ]
      have hsum_q : ∀ p : Poly (Fin n ⊕ Fin N),
          (∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → α i₀ = 0 ∧ β i₀ = 0) →
          Poly.toFnParam p (Cn.mk fun i => Poly.toFnParam (Φ_lin i) (w, θ), θ) =
            Poly.toFnParam p (z, θ) := by
        intro p hp
        conv_lhs => rw [p.as_sum]
        conv_rhs => rw [p.as_sum]
        simp only [toFnParam_finset_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
        let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
        let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
        let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
        have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
          ext s; rcases s with (j | l) | (j | l) <;> rfl
        have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
          rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
          exact MvPolynomial.mem_support_iff.mp hd
        have h0 := hp α β γ δ hc
        have hmono_eq : MvPolynomial.monomial d (p.coeff d) =
            MvPolynomial.C (p.coeff d) * Poly.zmonoParam α β γ δ := by
          rw [← hbi, Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one]
        rw [hmono_eq, Poly.toFnParam_mul, Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_C,
          Poly.toFnParam_zmonoParam, Poly.toFnParam_zmonoParam]
        have hz_prod : (∏ j : Fin n, (Cn.mk fun i => Poly.toFnParam (Φ_lin i) (w, θ)) j ^ α j) =
            ∏ j : Fin n, z j ^ α j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [h0.1]
          · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hz_non0 j hjv]
        have hzb_prod : (∏ j : Fin n, conj ((Cn.mk fun i => Poly.toFnParam (Φ_lin i) (w, θ)) j) ^ β j) =
            ∏ j : Fin n, conj (z j) ^ β j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [h0.2]
          · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hz_non0 j hjv]
        rw [hz_prod, hzb_prod]
      exact hsum_q qPoly hq_indep_0
    have hz0 : z i₀ = w i₀ - Poly.toFnParam qPoly (z, θ) := by
      conv_lhs => rw [hz_def, hΦ_def, Cn.mk_apply, hΦ_poly_def]
      have hi0_val : i₀.val = 0 := rfl
      simp only [hi0_val, ↓reduceDIte, toFnParam_sub, Poly.toFnParam_zParam]
      rw [← hq_val]
    have hzk : ∀ k : Fin r_dim, z ⟨p + 1 + k.val, by omega⟩ = w ⟨p + 1 + k.val, by omega⟩ := by
      intro k
      have hk0 : (⟨p + 1 + k.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
      have hkp : ¬ (⟨p + 1 + k.val, by omega⟩ : Fin n).val ≤ p := by dsimp; omega
      rw [hz_def, hΦ_def, Cn.mk_apply, hΦ_poly_def]
      simp only [hk0, ↓reduceDIte]
      rw [hΦ_lin_def]
      simp only [hk0, hkp, ↓reduceDIte, Poly.toFnParam_zParam]
    have hzj : ∀ j : Fin p,
        z (idx j) + ∑ k : Fin r_dim, Poly.toFnParam (bPoly j k) (0, θ) *
          z ⟨p + 1 + k.val, by omega⟩ = w (idx j) := by
      intro j
      have hj0 : (idx j).val ≠ 0 := by dsimp [idx]; omega
      have hjp : (idx j).val ≤ p := by dsimp [idx]; omega
      have hzj_eq : z (idx j) = w (idx j) - ∑ k : Fin r_dim,
          Poly.toFnParam (bPoly j k) (0, θ) * w ⟨p + 1 + k.val, by omega⟩ := by
        rw [hz_def, hΦ_def, Cn.mk_apply, hΦ_poly_def]
        simp only [hj0, ↓reduceDIte]
        rw [hΦ_lin_def]
        simp only [hj0, hjp, ↓reduceDIte, toFnParam_sub, Poly.toFnParam_zParam, toFnParam_finset_sum]
        refine congrArg (w (idx j) - ·) (Finset.sum_congr rfl fun k _ => ?_)
        rw [Poly.toFnParam_mul, Poly.toFnParam_zParam]
        have hj_idx : (⟨(idx j).val - 1, by omega⟩ : Fin p) = j := Fin.ext rfl
        rw [hj_idx]
        have hb_indep : DependsOnZParam ∅ (bPoly j k) := fun α β γ δ hc i _ =>
          (step5.1 j k).2.1 α β γ δ hc |> fun h => ⟨congrFun h.1 i, congrFun h.2 i⟩
        have hproj0 : projCoords (∅ : Set (Fin n)) w = 0 := by apply Cn.ext; intro m; simp
        have hbe := hb_indep.toFnParam_projCoords w θ
        rw [hproj0] at hbe
        rw [hbe]
      have hsum_z : (∑ k : Fin r_dim, Poly.toFnParam (bPoly j k) (0, θ) *
            z ⟨p + 1 + k.val, by omega⟩) =
          ∑ k : Fin r_dim, Poly.toFnParam (bPoly j k) (0, θ) * w ⟨p + 1 + k.val, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by rw [hzk k]
      rw [hzj_eq, hsum_z]
      ring
    have hrt_eq : ((rtilde (z, θ) : ℝ) : ℂ) = Poly.toFnParam Ptilde₀ (z, θ) :=
      congrFun hrtilde_cplx (z, θ)
    rw [step2_fn z θ, step5.2 θ z] at hrt_eq
    have hsum_w : (∑ j : Fin p, ‖z (idx j) + ∑ k : Fin r_dim,
        Poly.toFnParam (bPoly j k) (0, θ) * z ⟨p + 1 + k.val, by omega⟩‖ ^ 2) =
        ∑ j : Fin p, ‖w (idx j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hzj j]
    rw [hsum_w, hz0] at hrt_eq
    have hre_eq := congrArg Complex.re hrt_eq
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hre_eq
    rw [hz_def] at hre_eq
    linarith
  -- Step 7: Apply Lemma 6.13 (lem91) to r̃₁ with v = p + 1, λ' = 2, Λ' = Λ_{(2)}.
  let Λ₂cn : CnWeight n := CnWeight.ofWeight (oneTwoWeight_isFinite n)
  have step7 :
      Differentiable ℂ Φ ∧
      ∀ i : Fin n, ∃ q ∈ Ls₀.hclass N (Ls₀.recip i),
        q.IsHolomorphic ∧ (fun x => Φ x i) = Poly.toFnParam q := by
    have hΛ₂_eq : ∀ j : Fin n, Λ₂cn j = if j.val < p + 1 then Λ₀.toRealTuple j else (2 : ℝ) := by
      intro j
      change (oneTwoWeight n).toRealTuple j = _
      rw [← WithTop.coe_eq_coe, Weight.coe_toRealTuple_of_ne_top _ ((oneTwoWeight_isFinite n) j)]
      by_cases hj0 : j.val = 0
      · have hjv : j.val < p + 1 := by omega
        rw [ite_true_helper hjv, Weight.coe_toRealTuple_of_ne_top _ (hstd.isFinite j),
          show Λ₀ j = 1 from (Fin.ext hj0 : j = i₀) ▸ hstd.hasBaseWeights.1 hn]
        dsimp only [oneTwoWeight]
        simp [hj0]
      · by_cases hjp : j.val ≤ p
        · have hjv : j.val < p + 1 := by omega
          have hj1 : 1 ≤ j.val := by omega
          rw [ite_true_helper hjv, Weight.coe_toRealTuple_of_ne_top _ (hstd.isFinite j),
            hstd.hasBaseWeights.2 j hj1 hjp]
          dsimp only [oneTwoWeight]
          simp [hj0]
        · have hjv : ¬ j.val < p + 1 := by omega
          rw [ite_false_helper hjv]
          dsimp only [oneTwoWeight]
          simp [hj0]
    have hlam'_ge : Λ₀.toRealTuple ⟨(p + 1) - 1, by omega⟩ ≤ (2 : ℝ) := by
      rw [← WithTop.coe_le_coe, Weight.coe_toRealTuple_of_ne_top _ (hstd.isFinite _)]
      by_cases hp0 : p = 0
      · have h0 : (⟨(p + 1) - 1, by omega⟩ : Fin n) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        rw [h0, hstd.hasBaseWeights.1 hn]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · have hj1 : 1 ≤ (⟨(p + 1) - 1, by omega⟩ : Fin n).val := by simp; omega
        have hjp : (⟨(p + 1) - 1, by omega⟩ : Fin n).val ≤ p := by simp
        rw [hstd.hasBaseWeights.2 _ hj1 hjp]
        exact le_rfl
    have hi : cplx rtilde ∈ Ls₀.hclassFn N 1 :=
      ⟨Ptilde₀, step1.2.1, hrtilde_cplx⟩
    have hii : ∀ θ : Cn N, cplx (paramSlice rtilde θ) ∈ Aclass Λ₂cn.recip 1 := by
      intro θ
      have hslice_eq : cplx (paramSlice rtilde θ) = Poly.toFn (Poly.slice Ptilde₀ θ) := by
        funext z; rw [Poly.toFn_slice, paramSlice_apply, ← hrtilde_cplx]
      rw [hslice_eq, CnWeight.recip_ofWeight (oneTwoWeight_isFinite n)]
      exact HclassFn_subset_Aclass (oneTwoWeight n).recip 1
        ⟨Poly.slice Ptilde₀ θ, step1.2.2.1 θ, rfl⟩
    have hiii : rtilde (0, 0) = 0 ∧ fderiv ℝ (paramSlice rtilde 0) 0 ≠ 0 ∧
        W2.NF (paramSlice rtilde 0) (Λ₀.prefixTuple (p + 1)) := by
      have h00 : rtilde (0, 0) = 0 := by
        have hz0 := (monomialCalculus Ls₀ Ptilde₀ 0 1 0).2.2.2.1.2.2 zero_lt_one Ptilde₀ step1.2.1
        have hfn0 : Poly.toFnParam Ptilde₀ (0, 0) = 0 := by
          have := Poly.zeval_zero_eq_zcoeff (p := Ptilde₀)
          have hz_pt : Poly.toFnParam Ptilde₀ (0, 0) = Poly.zeval Ptilde₀ 0 := by
            change Poly.zeval Ptilde₀ (Sum.elim (fun j => (0 : Cn n) j) (fun l => (0 : Cn N) l)) = _
            have hzero : Sum.elim (fun j : Fin n => (0 : Cn n) j) (fun l : Fin N => (0 : Cn N) l) = 0 := by
              ext s; cases s <;> simp
            rw [hzero]
          rw [hz_pt, this]
          simpa [Poly.zcoeffParam] using hz0
        have := congrArg Complex.re hfn0
        simpa [rtilde] using this
      have hslice0 : cplx (paramSlice rtilde 0) = Poly.toFn (Poly.slice Ptilde₀ 0) := by
        funext z; rw [Poly.toFn_slice, paramSlice_apply, ← hrtilde_cplx]
      have hdz_rt : ∀ j : Fin n, dz j (cplx (paramSlice rtilde 0)) 0 = if j = i₀ then 1 else 0 := by
        intro j
        rw [hslice0, dz_toFn_zero]
        by_cases hj : j = i₀
        · subst hj
          rw [ite_true_helper rfl, hPtilde₀_def, zcoeff_slice_truncZwtPoly]
          have hwt1 : wt (oneTwoWeight n).recip (Pi.single i₀ 1) 0 = 1 := by
            unfold wt; rw [Finset.sum_eq_single i₀]
            · rw [oneTwoWeight_recip_zero i₀ rfl]; simp
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
          rw [ite_true_helper hwt1]
          have heq : Poly.zcoeff (Poly.slice P₀ 0) (Pi.single i₀ 1) 0 =
              Poly.zcoeffParam P₀ (Pi.single i₀ 1) 0 0 0 := by
            simp [Poly.zcoeffParam]
          rw [heq, hP₀_z1 0 0]
          simp
        · rw [ite_false_helper hj, hPtilde₀_def, zcoeff_slice_truncZwtPoly]
          have hj1 : 1 ≤ j.val := by
            have : j.val ≠ 0 := fun h => hj (Fin.ext h)
            omega
          have hwt_ne : wt (oneTwoWeight n).recip (Pi.single j 1) 0 ≠ 1 := by
            unfold wt; rw [Finset.sum_eq_single j]
            · have hj0 : j.val ≠ 0 := by omega
              rw [oneTwoWeight_recip_pos j hj0]; simp
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hi'; exact False.elim (hi' (Finset.mem_univ j))
          rw [ite_false_helper hwt_ne]
      have hd_ne0 : fderiv ℝ (paramSlice rtilde 0) 0 ≠ 0 := by
        intro hd0
        have hdz0 : dz i₀ (cplx (paramSlice rtilde 0)) 0 = 0 := by
          have hdiff : DifferentiableAt ℝ (paramSlice rtilde 0) 0 := by
            have heq : paramSlice rtilde 0 = fun z => (Poly.toFn (Poly.slice Ptilde₀ 0) z).re := by
              funext z; simp [rtilde, Poly.toFn_slice]
            rw [heq]
            have hcd : ContDiff ℝ 1 (fun z => (Poly.toFn (Poly.slice Ptilde₀ 0) z).re) :=
              Complex.reCLM.contDiff.comp (Poly.contDiff_toFn _)
            exact hcd.differentiable one_ne_zero 0
          have hfd_cplx : fderiv ℝ (cplx (paramSlice rtilde 0)) 0 = 0 := by
            have hcomp : cplx (paramSlice rtilde 0) = Complex.ofRealCLM ∘ paramSlice rtilde 0 := rfl
            rw [hcomp]
            have hfd := Complex.ofRealCLM.hasFDerivAt.comp 0 hdiff.hasFDerivAt
            rw [hfd.fderiv, hd0, ContinuousLinearMap.comp_zero]
          simp [dz, dzDir, hfd_cplx]
        have hdz1 := hdz_rt i₀
        rw [ite_true_helper rfl, hdz0] at hdz1
        exact zero_ne_one hdz1
      have hNF0 : W2.NF (paramSlice rtilde 0) (Λ₀.prefixTuple (p + 1)) := by
        have hsm : SmoothNear (paramSlice rtilde 0) 0 := by
          refine SmoothNear.of_contDiff ?_ 0
          have heq : paramSlice rtilde 0 = fun z => (Poly.toFn (Poly.slice Ptilde₀ 0) z).re := by
            funext z; simp [rtilde, Poly.toFn_slice]
          rw [heq]
          exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn _)
        have hrank_rt : leviRank (paramSlice rtilde 0) 0 = p := by
          have htan_eq : holTangent (paramSlice rtilde 0) 0 = holTangent ((F.slice 0).r i₀) 0 := by
            ext ξ
            rw [mem_holTangent, dAt_def]
            simp_rw [hdz_rt]
            rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, one_mul]
              rw [mem_holTangent, dAt_def]
              have hdz_F0 : ∀ j : Fin n, dz j (cplx ((F.slice 0).r i₀)) 0 = if j = i₀ then 1 else 0 := by
                intro j
                have hr0_poly : cplx ((F.slice 0).r i₀) = Poly.toFn (Poly.slice P₀ 0) := by
                  funext z; rw [Poly.toFn_slice]; exact congrFun hP₀_fn (z, 0)
                rw [hr0_poly, dz_toFn_zero]
                by_cases hj : j = i₀
                · subst hj
                  rw [ite_true_helper rfl]
                  have heq : Poly.zcoeff (Poly.slice P₀ 0) (Pi.single i₀ 1) 0 =
                      Poly.zcoeffParam P₀ (Pi.single i₀ 1) 0 0 0 := by simp [Poly.zcoeffParam]
                  rw [heq, hP₀_z1 0 0]
                  simp
                · rw [ite_false_helper hj]
                  exact hP₀_lin j (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega) 0
              simp_rw [hdz_F0]
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hj; simp [hj]
              · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
            · intro j _ hj; simp [hj]
            · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
          have hlev_eq : ∀ ξ η : Cn n, ξ i₀ = 0 → η i₀ = 0 →
              LeviForm (paramSlice rtilde 0) 0 ξ η = LeviForm ((F.slice 0).r i₀) 0 ξ η := by
            intro ξ η hξ0 hη0
            simp only [LeviForm_def]
            have hr0_poly : cplx ((F.slice 0).r i₀) = Poly.toFn (Poly.slice P₀ 0) := by
              funext z; rw [Poly.toFn_slice]; exact congrFun hP₀_fn (z, 0)
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            by_cases hj0 : j = i₀
            · subst hj0; simp [hξ0]
            · by_cases hk0 : k = i₀
              · subst hk0; simp [hη0]
              · congr 2
                rw [hslice0, hr0_poly, dz_dzbar_toFn_zero, dz_dzbar_toFn_zero]
                have hj1 : 1 ≤ j.val := by have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
                have hk1 : 1 ≤ k.val := by have : k.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
                have hwt1 : wt (oneTwoWeight n).recip (Pi.single j 1) (Pi.single k 1) = 1 := by
                  unfold wt
                  have hj' : (oneTwoWeight n).recip j = 1 / 2 := oneTwoWeight_recip_pos j (by omega)
                  have hk' : (oneTwoWeight n).recip k = 1 / 2 := oneTwoWeight_recip_pos k (by omega)
                  simp only [add_mul, Finset.sum_add_distrib]
                  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
                  · rw [hj', hk']; simp only [Pi.single_eq_same, Nat.cast_one, one_mul]; norm_num
                  · intro m _ hm; simp [Pi.single_eq_of_ne hm]
                  · intro hm; exact False.elim (hm (Finset.mem_univ _))
                  · intro m _ hm; simp [Pi.single_eq_of_ne hm]
                  · intro hm; exact False.elim (hm (Finset.mem_univ _))
                have hse := zcoeff_slice_truncZwtPoly (oneTwoWeight n).recip 1 P₀ 0
                  (Pi.single j 1) (Pi.single k 1)
                rw [← hPtilde₀_def] at hse
                rw [ite_true_helper hwt1] at hse
                exact hse
          have hnull_eq : leviNull (paramSlice rtilde 0) 0 = leviNull ((F.slice 0).r i₀) 0 := by
            ext ξ
            rw [mem_leviNull_iff, mem_leviNull_iff, htan_eq]
            have hxi_tan : ∀ ζ : Cn n, ζ ∈ holTangent ((F.slice 0).r i₀) 0 → ζ i₀ = 0 := by
              intro ζ hζ
              rw [← htan_eq, mem_holTangent, dAt_def] at hζ
              simp_rw [hdz_rt] at hζ
              rw [Finset.sum_eq_single i₀] at hζ
              · simpa using hζ
              · intro j _ hj; simp [hj]
              · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
            refine and_congr_right fun hξ => ?_
            constructor
            · intro h η hη
              rw [← hlev_eq ξ η (hxi_tan ξ hξ) (hxi_tan η hη)]
              exact h η hη
            · intro h η hη
              rw [hlev_eq ξ η (hxi_tan ξ hξ) (hxi_tan η hη)]
              exact h η hη
          unfold leviRank
          rw [htan_eq, hnull_eq]
          exact (F.slice 0).rank_eq
        rw [basePrefixTuple_eq_prefixTuple hpn.le hstd.hasBaseWeights]
        exact (NFsources hsm h00 hd_ne0).2.2 hrank_rt hpn.le
      exact ⟨h00, hd_ne0, hNF0⟩
    have hlin_slice : ∀ i : Fin n, 1 ≤ i.val → ∀ θ : Cn N,
        ∃ c : Fin n → ℂ, (∀ j : Fin n, j.val = 0 → c j = 0) ∧
          Poly.slice (Φ_lin i) θ = ∑ j : Fin n, MvPolynomial.C (c j) * Poly.z j := by
      intro i hi1 θ
      rw [hΦ_lin_def]
      have hi0 : i.val ≠ 0 := by omega
      simp only [hi0, ↓reduceDIte]
      by_cases hip : i.val ≤ p
      · simp only [hip, ↓reduceDIte]
        let c : Fin n → ℂ := fun j =>
          if j = i then 1
          else if hj : p + 1 ≤ j.val then
            - Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ ⟨j.val - (p + 1), by omega⟩) (0, θ)
          else 0
        refine ⟨c, fun j hj0 => by
            dsimp only [c]
            rw [if_neg (fun h => by subst h; omega), dif_neg (by omega)], ?_⟩
        have hc_eq : ∑ j : Fin n, MvPolynomial.C (c j) * Poly.z j =
            Poly.z i - ∑ k : Fin r_dim,
              MvPolynomial.C (Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k) (0, θ)) *
                Poly.z ⟨p + 1 + k.val, by have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hci : c i = 1 := by simp [c]
          rw [hci, MvPolynomial.C_1, one_mul]
          rw [sub_eq_add_neg]
          congr 1
          rw [← Finset.sum_neg_distrib]
          symm
          refine Finset.sum_bij_ne_zero
            (fun (k : Fin r_dim) _ _ =>
              (⟨p + 1 + k.val, by have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro k _ _
            exact Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
          · intro k₁ _ _ k₂ _ _ h
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j hj hcj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjp : p + 1 ≤ j.val := by
              by_contra hnot
              simp [c, hji, hnot] at hcj
              obtain ⟨⟨hx, -⟩, -⟩ := hcj
              omega
            let k₀ : Fin r_dim := ⟨j.val - (p + 1), by dsimp [r_dim]; omega⟩
            have hk_val : (⟨p + 1 + k₀.val, by
                have hk := k₀.isLt; dsimp [r_dim] at hk; omega⟩ : Fin n) = j :=
              Fin.ext (by simp [k₀]; omega)
            have hc' : c j = -Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k₀) (0, θ) := by
              dsimp only [c]
              rw [if_neg hji, dif_pos hjp]
            have hcj_eq : -(MvPolynomial.C (Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k₀) (0, θ)) *
                Poly.z ⟨p + 1 + k₀.val, by have hk := k₀.isLt; dsimp [r_dim] at hk; omega⟩) =
                MvPolynomial.C (c j) * Poly.z j := by
              rw [hk_val, hc', MvPolynomial.C_neg, neg_mul]
            refine ⟨k₀, Finset.mem_univ _, ?_, hk_val⟩
            rw [hcj_eq]
            exact hcj
          · intro k _ _
            have hne : (⟨p + 1 + k.val, by
                have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ : Fin n) ≠ i := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hge : p + 1 ≤ (⟨p + 1 + k.val, by
                have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ : Fin n).val := by simp
            have hck : c ⟨p + 1 + k.val, by
                  have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ =
                - Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k) (0, θ) := by
              dsimp only [c]
              rw [ite_false_helper hne, dif_pos hge]
              exact congrArg (fun x => -Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ x) (0, θ))
                (Fin.ext (by dsimp; omega))
            rw [hck, MvPolynomial.C_neg, neg_mul]
        rw [hc_eq, slice_sub, Poly.slice_zParam]
        congr 1
        rw [show Poly.slice (∑ k : Fin r_dim, bPoly ⟨i.val - 1, by omega⟩ k *
              Poly.zParam ⟨p + 1 + k.val, by omega⟩) θ =
            ∑ k : Fin r_dim, Poly.slice (bPoly ⟨i.val - 1, by omega⟩ k) θ *
              Poly.z ⟨p + 1 + k.val, by have hk := k.isLt; dsimp [r_dim] at hk; omega⟩ by
          unfold Poly.slice; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by
            rw [map_mul]; congr 1; exact Poly.slice_zParam _ θ]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        apply Poly.toFn_injective
        funext z
        rw [Poly.toFn_slice, Poly.toFn, Poly.zeval_C]
        have hb_indep : DependsOnZParam ∅ (bPoly ⟨i.val - 1, by omega⟩ k) :=
          fun α β γ δ hc m _ => (step5.1 ⟨i.val - 1, by omega⟩ k).2.1 α β γ δ hc |>
            fun h => ⟨congrFun h.1 m, congrFun h.2 m⟩
        have hproj0 : projCoords (∅ : Set (Fin n)) z = 0 := by apply Cn.ext; intro m; simp
        have hbe := hb_indep.toFnParam_projCoords z θ
        rw [hproj0] at hbe
        exact hbe.symm
      · simp only [hip, ↓reduceDIte]
        refine ⟨fun j => if j = i then 1 else 0, fun j hj0 => by
            simp [show j ≠ i from fun h => by subst h; omega], ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
    have hslice_Φ_props : ∀ (θ : Cn N) (k : Fin n),
        Poly.slice (Φ_poly k) θ ∈ Hclass Λ₂cn.recip (Λ₂cn.recip k) ∧
        (Poly.slice (Φ_poly k) θ).IsHolomorphic ∧
        (fun z => paramSlice Φ θ z k) = Poly.toFn (Poly.slice (Φ_poly k) θ) := by
      intro θ k
      have hfn_k : (fun z => paramSlice Φ θ z k) = Poly.toFn (Poly.slice (Φ_poly k) θ) := by
        funext z; rw [Poly.toFn_slice, paramSlice_apply, hΦ_def, Cn.mk_apply]
      refine ⟨?_, ?_, hfn_k⟩
      · rw [CnWeight.recip_ofWeight (oneTwoWeight_isFinite n)]
        rw [hΦ_poly_def]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte]
          have hrec0 : (oneTwoWeight n).recip k = 1 := oneTwoWeight_recip_zero k hk0
          rw [hrec0, slice_sub, Poly.slice_zParam]
          have hz_hom : (Poly.z k : Poly (Fin n)) ∈ Hclass (oneTwoWeight n).recip 1 := by
            have hwt : wt (oneTwoWeight n).recip (Pi.single k 1) 0 = 1 := by
              unfold wt; rw [Finset.sum_eq_single k]
              · rw [hrec0]; simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
            have hz_m : (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
              apply Poly.toFn_injective; funext z
              simp only [Poly.toFn, Poly.zeval_z, Poly.zeval_mono, Pi.zero_apply, pow_zero,
                Finset.prod_const_one, mul_one]
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
            rw [hz_m]
            simpa [Hclass, ← hwt] using Poly.isHomog_zmono (oneTwoWeight n).recip (Pi.single k 1) 0
          have hq_sub := (zcoeff_slice_substPoly_quad (fun α β γ δ hc =>
            let h := step2_qprops α β γ δ hc
            ⟨fun j hj0 => (Fin.ext hj0 : j = i₀) ▸ h.1, h.2.1, h.2.2⟩) hlin_slice θ).1
          rw [sub_eq_add_neg, ← neg_one_smul ℂ _]
          exact Hclass.add hz_hom (Hclass.smul (-1) hq_sub)
        · simp only [hk0, ↓reduceDIte]
          have hk1 : 1 ≤ k.val := by omega
          have hrec_k : (oneTwoWeight n).recip k = 1 / 2 := oneTwoWeight_recip_pos k hk0
          rw [hrec_k]
          obtain ⟨c, hc0, hslice_eq⟩ := hlin_slice k hk1 θ
          rw [hslice_eq]
          have hterm : ∀ j : Fin n, MvPolynomial.C (c j) * Poly.z j ∈ Hclass (oneTwoWeight n).recip (1 / 2) := by
            intro j
            by_cases hj0 : j.val = 0
            · simp [hc0 j hj0]; exact zero_mem_Hclass _ _
            · have hz1 : (Poly.z j : Poly (Fin n)) = Poly.zmono (Pi.single j 1) 0 := by
                apply Poly.toFn_injective; funext z
                simp only [Poly.toFn, Poly.zeval_z, Poly.zeval_mono, Pi.zero_apply, pow_zero,
                  Finset.prod_const_one, mul_one]
                symm
                rw [Finset.prod_eq_single j]
                · simp
                · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
                · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
              have hz : MvPolynomial.C (c j) * Poly.z j = c j • Poly.zmono (Pi.single j 1) 0 := by
                rw [← hz1, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
              rw [hz]
              refine Hclass.smul (c j) ?_
              have hwt : wt (oneTwoWeight n).recip (Pi.single j 1) 0 = 1 / 2 := by
                unfold wt; rw [Finset.sum_eq_single j]
                · have hrec_j : (oneTwoWeight n).recip j = 1 / 2 := oneTwoWeight_recip_pos j hj0
                  rw [hrec_j]; simp
                · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
                · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
              simpa [Hclass, ← hwt] using Poly.isHomog_zmono (oneTwoWeight n).recip (Pi.single j 1) 0
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => rw [Finset.sum_empty]; exact zero_mem_Hclass _ _
          | insert a s ha ih => rw [Finset.sum_insert ha]; exact Hclass.add (hterm a) ih
      · rw [hΦ_poly_def]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte, slice_sub, Poly.slice_zParam]
          have hq_hol := (zcoeff_slice_substPoly_quad (fun α β γ δ hc =>
            let h := step2_qprops α β γ δ hc
            ⟨fun j hj0 => (Fin.ext hj0 : j = i₀) ▸ h.1, h.2.1, h.2.2⟩) hlin_slice θ).2.1
          have hz_hol : (Poly.z k : Poly (Fin n)).IsHolomorphic := by
            intro α β hc
            have h1 : (Poly.z k : Poly (Fin n)) = MvPolynomial.C (1 : ℂ) * Poly.z k := by simp
            rw [h1] at hc
            exact isHolomorphic_smul_z (1 : ℂ) k α β hc
          intro α β hc
          rw [Poly.zcoeff_sub] at hc
          by_cases h1 : Poly.zcoeff (Poly.z k : Poly (Fin n)) α β = 0
          · exact hq_hol α β (fun h2 => hc (by rw [h1, h2, sub_zero]))
          · exact hz_hol α β h1
        · simp only [hk0, ↓reduceDIte]
          obtain ⟨c, _, hslice_eq⟩ := hlin_slice k (by omega) θ
          rw [hslice_eq]
          intro α β hc
          rw [Poly.zcoeff, MvPolynomial.coeff_sum] at hc
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
          exact isHolomorphic_smul_z (c j) j α β hj
    have hdet_ne : ∀ θ : Cn N, (holJacMatrix (paramSlice Φ θ) 0).det ≠ 0 := by
      intro θ
      have hJ_unitri : (holJacMatrix (paramSlice Φ θ) 0).BlockTriangular id ∧
          (∀ m j : Fin n, id m = id j →
            holJacMatrix (paramSlice Φ θ) 0 m j = (1 : Matrix (Fin n) (Fin n) ℂ) m j) := by
        have hdz_phi : ∀ m j : Fin n,
            holJacMatrix (paramSlice Φ θ) 0 m j =
              Poly.zcoeff (Poly.slice (Φ_poly m) θ) (Pi.single j 1) 0 := by
          intro m j
          rw [holJacMatrix_apply, (hslice_Φ_props θ m).2.2, dz_toFn_zero]
        have hdz_z : ∀ m j : Fin n, Poly.zcoeff (Poly.z m : Poly (Fin n)) (Pi.single j 1) 0 =
            if j = m then 1 else 0 := by
          intro m j
          rw [← dz_toFn_zero]
          have hfn : Poly.toFn (Poly.z m : Poly (Fin n)) = fun w => w m := by
            funext w; simp [Poly.toFn]
          rw [hfn, dz_coord]
          by_cases hjm : j = m
          · simp [hjm]
          · simp [hjm, Ne.symm hjm]
        constructor
        · intro m j hlt
          rw [hdz_phi m j]
          have hjm : j < m := hlt
          rw [hΦ_poly_def]
          by_cases hm0 : m.val = 0
          · exfalso; have := Fin.lt_def.mp hjm; omega
          · simp only [hm0, ↓reduceDIte]
            rw [hΦ_lin_def]
            by_cases hmp : m.val ≤ p
            · simp only [hm0, hmp, ↓reduceDIte, slice_sub, Poly.slice_zParam, Poly.zcoeff_sub]
              rw [hdz_z m j, ite_false_helper (ne_of_lt hjm)]
              have hsum0 : Poly.zcoeff (Poly.slice (∑ k : Fin r_dim,
                  bPoly ⟨m.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) θ)
                  (Pi.single j 1) 0 = 0 := by
                have hslice_s : Poly.slice (∑ k : Fin r_dim,
                    bPoly ⟨m.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) θ =
                    ∑ k : Fin r_dim, Poly.slice (bPoly ⟨m.val - 1, by omega⟩ k) θ *
                      Poly.z ⟨p + 1 + k.val, by omega⟩ := by
                  unfold Poly.slice
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun k _ => by
                    rw [map_mul]; congr 1; exact Poly.slice_zParam _ θ
                rw [hslice_s, Poly.zcoeff, MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun k _ => ?_
                have hbk_const : ∃ c : ℂ, Poly.slice (bPoly ⟨m.val - 1, by omega⟩ k) θ =
                    MvPolynomial.C c := by
                  refine ⟨Poly.toFnParam (bPoly ⟨m.val - 1, by omega⟩ k) (0, θ), ?_⟩
                  apply Poly.toFn_injective
                  funext z
                  rw [Poly.toFn_slice, Poly.toFn, Poly.zeval_C]
                  have hb_indep : DependsOnZParam ∅ (bPoly ⟨m.val - 1, by omega⟩ k) :=
                    fun α β γ δ hc' i' _ => (step5.1 ⟨m.val - 1, by omega⟩ k).2.1 α β γ δ hc' |>
                      fun h => ⟨congrFun h.1 i', congrFun h.2 i'⟩
                  have hproj0 : projCoords (∅ : Set (Fin n)) z = 0 := by apply Cn.ext; intro u; simp
                  have hbe := hb_indep.toFnParam_projCoords z θ
                  rw [hproj0] at hbe
                  exact hbe.symm
                obtain ⟨c, hc⟩ := hbk_const
                rw [hc]
                change Poly.zcoeff (MvPolynomial.C c * Poly.z (⟨p + 1 + k.val, by omega⟩ : Fin n))
                  (Pi.single j 1) 0 = 0
                rw [← dz_toFn_zero]
                have hfn : Poly.toFn (MvPolynomial.C c * Poly.z (⟨p + 1 + k.val, by omega⟩ : Fin n)) =
                    fun w => c * w ⟨p + 1 + k.val, by omega⟩ := by
                  funext w; simp [Poly.toFn]
                rw [hfn, dz_const_mul, dz_coord]
                have hne_k : j ≠ ⟨p + 1 + k.val, by omega⟩ := fun h => by
                  have h1 := Fin.lt_def.mp hjm
                  have h2 := congrArg Fin.val h
                  dsimp at h2
                  omega
                simp [Ne.symm hne_k]
              rw [hsum0, sub_zero]
            · simp only [hm0, hmp, ↓reduceDIte, Poly.slice_zParam]
              rw [hdz_z m j, ite_false_helper (ne_of_lt hjm)]
        · intro m j heq
          have hm_eq : m = j := heq
          subst hm_eq
          rw [hdz_phi m m, Matrix.one_apply_eq]
          rw [hΦ_poly_def]
          by_cases hm0 : m.val = 0
          · simp only [hm0, ↓reduceDIte, slice_sub, Poly.slice_zParam, Poly.zcoeff_sub]
            rw [hdz_z m m, ite_true_helper rfl]
            have hq0 := (zcoeff_slice_substPoly_quad (fun α β γ δ hc =>
              let h := step2_qprops α β γ δ hc
              ⟨fun j hj0 => (Fin.ext hj0 : j = i₀) ▸ h.1, h.2.1, h.2.2⟩) hlin_slice θ).2.2 m
            rw [hq0, sub_zero]
          · simp only [hm0, ↓reduceDIte]
            rw [hΦ_lin_def]
            by_cases hmp : m.val ≤ p
            · simp only [hm0, hmp, ↓reduceDIte, slice_sub, Poly.slice_zParam, Poly.zcoeff_sub]
              rw [hdz_z m m, ite_true_helper rfl]
              have hsum0 : Poly.zcoeff (Poly.slice (∑ k : Fin r_dim,
                  bPoly ⟨m.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) θ)
                  (Pi.single m 1) 0 = 0 := by
                have hslice_s : Poly.slice (∑ k : Fin r_dim,
                    bPoly ⟨m.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩) θ =
                    ∑ k : Fin r_dim, Poly.slice (bPoly ⟨m.val - 1, by omega⟩ k) θ *
                      Poly.z ⟨p + 1 + k.val, by omega⟩ := by
                  unfold Poly.slice
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun k _ => by
                    rw [map_mul]; congr 1; exact Poly.slice_zParam _ θ
                rw [hslice_s, Poly.zcoeff, MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun k _ => ?_
                have hbk_const : ∃ c : ℂ, Poly.slice (bPoly ⟨m.val - 1, by omega⟩ k) θ =
                    MvPolynomial.C c := by
                  refine ⟨Poly.toFnParam (bPoly ⟨m.val - 1, by omega⟩ k) (0, θ), ?_⟩
                  apply Poly.toFn_injective; funext z
                  rw [Poly.toFn_slice, Poly.toFn, Poly.zeval_C]
                  have hb_indep : DependsOnZParam ∅ (bPoly ⟨m.val - 1, by omega⟩ k) :=
                    fun α β γ δ hc' i' _ => (step5.1 ⟨m.val - 1, by omega⟩ k).2.1 α β γ δ hc' |>
                      fun h => ⟨congrFun h.1 i', congrFun h.2 i'⟩
                  have hproj0 : projCoords (∅ : Set (Fin n)) z = 0 := by apply Cn.ext; intro u; simp
                  have hbe := hb_indep.toFnParam_projCoords z θ
                  rw [hproj0] at hbe
                  exact hbe.symm
                obtain ⟨c, hc⟩ := hbk_const
                rw [hc]
                change Poly.zcoeff (MvPolynomial.C c * Poly.z (⟨p + 1 + k.val, by omega⟩ : Fin n))
                  (Pi.single m 1) 0 = 0
                rw [← dz_toFn_zero]
                have hfn : Poly.toFn (MvPolynomial.C c * Poly.z (⟨p + 1 + k.val, by omega⟩ : Fin n)) =
                    fun w => c * w ⟨p + 1 + k.val, by omega⟩ := by
                  funext w; simp [Poly.toFn]
                rw [hfn, dz_const_mul, dz_coord]
                have hne_k : m ≠ ⟨p + 1 + k.val, by omega⟩ := fun h => by
                  have h2 := congrArg Fin.val h; dsimp at h2; omega
                simp [Ne.symm hne_k]
              rw [hsum0, sub_zero]
            · simp only [hm0, hmp, ↓reduceDIte, Poly.slice_zParam]
              rw [hdz_z m m, ite_true_helper rfl]
      rw [Catlin.Cited.det_eq_one_of_blockUnitriangular hJ_unitri.1 hJ_unitri.2]
      exact one_ne_zero
    have hiv : Φ ∈ Ls₀.kmaps N := by
      refine ⟨fun k => ?_, fun θ => ?_, hdet_ne⟩
      · refine ⟨Φ_poly k, ?_, ?_, by funext x; rw [hΦ_def, Cn.mk_apply]⟩
        · rw [hΦ_poly_def]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceDIte]
            have hk_eq : k = i₀ := Fin.ext hk0
            have hLs₀_0 : Ls₀.recip i₀ = 1 := by rw [hLs₀_recip]; exact hΛ₀_0
            rw [hk_eq, hLs₀_0]
            have hz : Poly.zParam (N := N) i₀ ∈ Ls₀.hclass N 1 := by
              have h0 := hΦ_lin_mem i₀
              rw [hLs₀_0] at h0
              have hlin0 : Φ_lin i₀ = Poly.zParam i₀ := by
                rw [hΦ_lin_def]; simp [i₀]
              rwa [hlin0] at h0
            rw [sub_eq_add_neg, ← neg_one_smul ℂ _]
            exact (monomialCalculus Ls₀ _ _ 1 1).1.2 rfl hz
              (HclassParam.smul (-1) hsubst_q.2.1)
          · simp only [hk0, ↓reduceDIte]
            exact hΦ_lin_mem k
        · rw [hΦ_poly_def]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceDIte]
            rw [sub_eq_add_neg, ← neg_one_smul ℂ _]
            refine (Poly.isHolomorphicInZ_zParam k).add ?_
            intro α β γ δ hc
            apply (isHolomorphicInZ_substPoly step2_holInZ hΦ_lin_holInZ) α β γ δ
            intro h0
            apply hc
            simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
            rw [show (substPoly qPoly Φ_lin).coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) = 0 from h0,
              mul_zero]
          · simp only [hk0, ↓reduceDIte]
            exact hΦ_lin_holInZ k
      · apply Cn.ext; intro k
        rw [hΦ_def, Cn.mk_apply, hΦ_poly_def]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte, toFnParam_sub, Poly.toFnParam_zParam]
          change (0 : Cn n) k - Poly.toFnParam (substPoly qPoly Φ_lin) (0, θ) = 0
          dsimp only [substPoly]
          rw [hsubst_q.1 0 θ]
          have hlin0 : (Cn.mk fun i => Poly.toFnParam (Φ_lin i) (0, θ)) = 0 := by
            apply Cn.ext; intro i
            rw [Cn.mk_apply, hΦ_lin_def]
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · by_cases hip : i.val ≤ p
              · simp [hi0, hip, toFnParam_sub, toFnParam_finset_sum]
              · simp [hi0, hip]
          rw [hlin0]
          have hq0 : Poly.toFnParam qPoly (0, θ) = 0 := by
            conv_lhs => rw [qPoly.as_sum]
            rw [toFnParam_finset_sum]
            refine Finset.sum_eq_zero fun d hd => ?_
            let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
            let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
            let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
            let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
            have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
              ext s; rcases s with (j | l) | (j | l) <;> rfl
            have hc : Poly.zcoeffParam qPoly α β γ δ ≠ 0 := by
              rw [Poly.zcoeffParam, Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
            have hα2 := (step2_qprops α β γ δ hc).2.2
            have hne0 : ∃ j : Fin n, α j ≠ 0 := by
              by_contra h
              simp only [not_exists, not_not] at h
              have : ∑ j : Fin n, α j = 0 := Finset.sum_eq_zero fun j _ => h j
              omega
            obtain ⟨j, hj⟩ := hne0
            rw [show MvPolynomial.monomial d (qPoly.coeff d) =
              MvPolynomial.C (qPoly.coeff d) * Poly.zmonoParam α β γ δ from by
                rw [← hbi, Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one]]
            rw [Poly.toFnParam_mul, Poly.toFnParam_zmonoParam]
            have hprod0 : (∏ i : Fin n, (0 : Cn n) i ^ α i) = 0 := by
              rw [Finset.prod_eq_zero (Finset.mem_univ j)]
              simp [hj]
            rw [hprod0]
            simp
          simp [hq0]
        · simp only [hk0, ↓reduceDIte]
          rw [hΦ_lin_def]
          by_cases hkp : k.val ≤ p
          · simp [hk0, hkp, toFnParam_sub, toFnParam_finset_sum]
          · simp [hk0, hkp]
    have hv : ∀ θ : Cn N, paramSlice Φ θ ∈ Λ₂cn.kmaps := by
      intro θ
      rw [CnWeight.kmaps, mem_Kmaps_iff_det_ne_zero]
      exact ⟨fun k => ⟨Poly.slice (Φ_poly k) θ, hslice_Φ_props θ k⟩, hdet_ne θ⟩
    have hvi : ∀ i : Fin n, p + 1 ≤ i.val → ∀ (w : Cn n) (θ : Cn N), Φ (w, θ) i = w i := by
      intro i hi w θ
      have hi0 : i.val ≠ 0 := by omega
      have hip : ¬ i.val ≤ p := by omega
      simp [hΦ_def, hΦ_poly_def, hΦ_lin_def, hi0, hip]
    have hvii : ∀ (θ : Cn N) (w : Cn n),
        rtilde (Φ (w, θ), θ) = rtilde (Φ (zHead (p + 1) w, θ), θ) := by
      intro θ w
      rw [step6 θ w, step6 θ (zHead (p + 1) w)]
      have hi0_lt : i₀.val < p + 1 := Nat.zero_lt_succ p
      have h_i0 : (zHead (p + 1) w) i₀ = w i₀ := by
        simp [zHead_apply, hi0_lt]; try (intro h; omega)
      have h_idx : ∀ j : Fin p, (zHead (p + 1) w) (idx j) = w (idx j) := fun j => by
        have hj_lt : (idx j).val < p + 1 := by dsimp [idx]; omega
        simp [zHead_apply, hj_lt]; try (intro h; omega)
      rw [h_i0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [h_idx j]
    have hviii₀ : (2 : ℝ) < Λ₀.toRealTuple ⟨p + 1, hpn⟩ ∨
        ∀ i : Fin n, i.val < p + 1 →
          ∃ p_1 : Poly (Fin n),
            (fun w => Φ (w, 0) i) = Poly.toFn p_1 ∧
            DependsOnZ {j : Fin n | j.val < p + 1} p_1 := by
      left
      have h3 := hstd.three_le (j := ⟨p + 1, hpn⟩) le_rfl
      rw [← Λ₀.coe_toRealTuple_of_ne_top (hstd.isFinite ⟨p + 1, hpn⟩)] at h3
      have h3' : (3 : ℝ) ≤ Λ₀.toRealTuple ⟨p + 1, hpn⟩ := WithTop.coe_le_coe.mp h3
      linarith
    exact lem91 hN (Nat.le_add_left 1 p) hpn hstd.isFinite hε hlam'_ge Λ₂cn hΛ₂_eq
      step1.2.2.2 hi hii hiii hiv hv hvi hvii hviii₀
  exact ⟨hΦ_lin_mem, hΦ_lin_holInZ, hq_mem, step7.1, step7.2⟩

set_option maxHeartbeats 1000000 in
private theorem baseQuadratic_steps8to12_aux {n N p : ℕ} (hpn : p + 1 < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p (p + 1))
    (W : NormalFormParamWitness p (p + 1) F.toParamData)
    (P₀ Ptilde₀ qPoly : Poly (Fin n ⊕ Fin N))
    (HPoly : Fin (n - 1) → Fin (n - 1) → Poly (Fin n ⊕ Fin N))
    (H : Cn N → Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)
    (bPoly : Fin p → Fin (n - (p + 1)) → Poly (Fin n ⊕ Fin N))
    (Φ_lin Φ_poly : Fin n → Poly (Fin n ⊕ Fin N))
    (hP₀_fn : cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P₀)
    (hP₀_norm : P₀ =
      (Poly.zParam ⟨0, F.hn⟩ + Poly.zbarParam ⟨0, F.hn⟩) +
      (∑ k : Fin p, Poly.zParam ⟨k.val + 1, by omega⟩ * Poly.zbarParam ⟨k.val + 1, by omega⟩) +
      W.f ⟨0, F.hn⟩ +
      ∑ k : Fin p, (Poly.zParam ⟨k.val + 1, by omega⟩ * W.f ⟨k.val + 1, by omega⟩ +
        Poly.zbarParam ⟨k.val + 1, by omega⟩ * Poly.conjPoly (W.f ⟨k.val + 1, by omega⟩)))
    (hPtilde₀_def : Ptilde₀ = truncZwtPoly (oneTwoWeight n).recip 1 P₀)
    (hq_def : qPoly = qPartPoly Ptilde₀)
    (hHPoly_def : ∀ a b : Fin (n - 1), HPoly a b = hEntryPoly Ptilde₀ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩)
    (hb_def : ∀ (j : Fin p) (k : Fin (n - (p + 1))),
      bPoly j k = Poly.conjPoly (HPoly ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩))
    (hΦ_lin_def : ∀ i : Fin n, Φ_lin i =
      if hi0 : i.val = 0 then Poly.zParam i
      else if hip : i.val ≤ p then
        Poly.zParam i - ∑ k : Fin (n - (p + 1)),
          bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩
      else Poly.zParam i)
    (hΦ_poly_def : ∀ i : Fin n, Φ_poly i =
      if hi0 : i.val = 0 then Poly.zParam i - substPoly qPoly Φ_lin else Φ_lin i)
    (step1_1 : ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass (oneTwoWeight n).recip 1)
    (step2_qprops : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 →
      α ⟨0, F.hn⟩ = 0 ∧ β = 0 ∧ ∑ j : Fin n, α j = 2)
    (step2_fn : ∀ (z : Cn n) (θ : Cn N),
      Poly.toFnParam Ptilde₀ (z, θ) =
        ((2 * (z ⟨0, F.hn⟩).re + 2 * (Poly.toFnParam qPoly (z, θ)).re : ℝ) : ℂ) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          H θ a b * z ⟨a.val + 1, by omega⟩ * conj (z ⟨b.val + 1, by omega⟩))
    (step5 :
      (∀ (j : Fin p) (k : Fin (n - (p + 1))),
        bPoly j k ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
          (1 / 2 - (ParamWeight.ofWeight hstd.isFinite hε).recip ⟨p + 1 + k.val, by omega⟩) ∧
        (∀ α β γ δ, Poly.zcoeffParam (bPoly j k) α β γ δ ≠ 0 → α = 0 ∧ β = 0) ∧
        Poly.zcoeffParam (bPoly j k) 0 0 0 0 = 0 ∧
        0 < 1 / 2 - (ParamWeight.ofWeight hstd.isFinite hε).recip ⟨p + 1 + k.val, by omega⟩) ∧
      (∀ (θ : Cn N) (z : Cn n),
        (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          H θ a b * z ⟨a.val + 1, by omega⟩ * conj (z ⟨b.val + 1, by omega⟩)) =
          ((∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩ + ∑ k : Fin (n - (p + 1)),
            Poly.toFnParam (bPoly j k) (0, θ) * z ⟨p + 1 + k.val, by omega⟩‖ ^ 2 : ℝ) : ℂ)))
    (hΦ_lin_mem : ∀ i : Fin n, Φ_lin i ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
      ((ParamWeight.ofWeight hstd.isFinite hε).recip i))
    (hq_mem : qPoly ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N 1)
    (step7_2 : ∀ i : Fin n, ∃ q ∈ (ParamWeight.ofWeight hstd.isFinite hε).hclass N
        ((ParamWeight.ofWeight hstd.isFinite hε).recip i),
      q.IsHolomorphic ∧ (fun x => Poly.toFnParam (Φ_poly i) x) = Poly.toFnParam q) :
    (∀ P Ptilde : Poly (Fin n ⊕ Fin N),
      cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P →
      (∀ α β γ δ,
        Poly.zcoeffParam Ptilde α β γ δ =
          if wt (oneTwoWeight n).recip α β = 1 then Poly.zcoeffParam P α β γ δ else 0) →
      ∀ (z : Cn n) (θ : Cn N),
        Poly.toFnParam Ptilde (z, θ) =
          ((2 * (z ⟨0, F.hn⟩).re +
            ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ)) ∧
    (∃ Λ₃ : Weight n,
      IsTailReplacedWeight (p + 1) Λ₀ 3 Λ₃ ∧
      (∀ i : Fin n, Λ₃ i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
      ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ₃.recip 1) := by
  have hn : 0 < n := F.hn
  let i₀ : Fin n := ⟨0, hn⟩
  let Ls₀ : ParamWeight n := ParamWeight.ofWeight hstd.isFinite hε
  let idx : Fin p → Fin n := fun k => ⟨k.val + 1, by omega⟩
  let idxTail : Fin (n - 1) → Fin n := fun a => ⟨a.val + 1, by omega⟩
  let r_dim : ℕ := n - (p + 1)
  have hP₀_norm' : P₀ = (Poly.zParam i₀ + Poly.zbarParam i₀) +
      (∑ m : Fin p, Poly.zParam (idx m) * Poly.zbarParam (idx m)) + W.f i₀ +
      ∑ m : Fin p, (Poly.zParam (idx m) * W.f (idx m) +
        Poly.zbarParam (idx m) * Poly.conjPoly (W.f (idx m))) := hP₀_norm
  have hsplit : ∀ α β γ δ, Poly.zcoeffParam P₀ α β γ δ =
      Poly.zcoeffParam (Poly.zParam i₀ + Poly.zbarParam i₀) α β γ δ +
      (∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * Poly.zbarParam (idx m)) α β γ δ) +
      Poly.zcoeffParam (W.f i₀) α β γ δ +
      ∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * W.f (idx m) +
        Poly.zbarParam (idx m) * Poly.conjPoly (W.f (idx m))) α β γ δ := by
    intro α β γ δ
    rw [hP₀_norm']
    simp only [zcoeffParam_add, zcoeffParam_finset_sum]
  have hsubst_q := (subst Ls₀ hq_mem).1 Φ_lin hΦ_lin_mem
  have hq_indep_0 : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 → α i₀ = 0 ∧ β i₀ = 0 := by
    intro α β γ δ hc
    have hp' := step2_qprops α β γ δ hc
    exact ⟨hp'.1, congrFun hp'.2.1 i₀⟩
  -- Step 8: By lem91, Φ is holomorphic, hence each b_{jk} is holomorphic in θ and q is holomorphic in (z̃, θ).
  have step8 :
      (∀ (j : Fin p) (k : Fin r_dim), (bPoly j k).IsHolomorphic) ∧
      qPoly.IsHolomorphic := by
    have hΦ_hol : ∀ i : Fin n, (Φ_poly i).IsHolomorphic := by
      intro i
      obtain ⟨qi, _, hqi_hol, hqi_fn⟩ := step7_2 i
      have hfn_eq : Poly.toFnParam (Φ_poly i) = Poly.toFnParam qi := hqi_fn
      rw [Poly.toFnParam_injective hfn_eq]
      exact hqi_hol
    have hb_hol : ∀ (j : Fin p) (k : Fin r_dim), (bPoly j k).IsHolomorphic := by
      intro j k
      let j' : Fin n := idx j
      let k' : Fin n := ⟨p + 1 + k.val, by omega⟩
      have hj0 : j'.val ≠ 0 := by dsimp [j', idx]; omega
      have hjp : j'.val ≤ p := by dsimp [j', idx]; omega
      have hΦ_j := hΦ_hol j'
      rw [Poly.isHolomorphic_param_iff] at hΦ_j ⊢
      intro α β γ δ hc
      obtain ⟨rfl, rfl⟩ := (step5.1 j k).2.1 α β γ δ hc
      refine ⟨rfl, ?_⟩
      have hcoeff_j : Poly.zcoeffParam (Φ_poly j') (Pi.single k' 1) 0 γ δ =
          - Poly.zcoeffParam (bPoly j k) 0 0 γ δ := by
        rw [hΦ_poly_def, hΦ_lin_def]
        simp only [hj0, ↓reduceDIte, hjp, zcoeffParam_sub]
        have hzj : Poly.zcoeffParam (Poly.zParam j') (Pi.single k' 1) 0 γ δ = 0 := by
          rw [zcoeffParam_zParam]
          have hne : j' ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [j', idx, k'] at this; omega
          have hne' : (Pi.single k' 1 : Fin n → ℕ) ≠ Pi.single j' 1 := fun h => by
            have := congrFun h k'; simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
          simp [hne']
        rw [hzj, zero_sub, zcoeffParam_finset_sum]
        congr 1
        rw [Finset.sum_eq_single k]
        · have hj_idx : (⟨j'.val - 1, by omega⟩ : Fin p) = j := Fin.ext rfl
          rw [hj_idx, mul_comm, zcoeffParam_zParam_mul, Pi.single_eq_same, ite_true_helper le_rfl,
            tsub_self]
        · intro k₁ _ hk₁
          rw [mul_comm, zcoeffParam_zParam_mul]
          have hne : (⟨p + 1 + k₁.val, by omega⟩ : Fin n) ≠ k' := fun h => hk₁ <| Fin.ext <| by
            have := congrArg Fin.val h; dsimp [k'] at this; omega
          simp [Pi.single_eq_of_ne hne]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      have hnz : Poly.zcoeffParam (Φ_poly j') (Pi.single k' 1) 0 γ δ ≠ 0 := by
        rw [hcoeff_j]
        exact neg_ne_zero.mpr hc
      exact (hΦ_j (Pi.single k' 1) 0 γ δ hnz).2
    have hq_hol : qPoly.IsHolomorphic := by
      let Q_sub : Poly (Fin n ⊕ Fin N) := Poly.zParam i₀ - Φ_poly i₀
      have hQ_sub_eq : Q_sub = substPoly qPoly Φ_lin := by
        dsimp only [Q_sub]; rw [hΦ_poly_def]
        have hi0_val : i₀.val = 0 := rfl
        simp [hi0_val]
      have hQ_sub_hol : Q_sub.IsHolomorphic :=
        isHolomorphic_sub (isHolomorphic_zParam i₀) (hΦ_hol i₀)
      let Ψ_lin : Fin n → Poly (Fin n ⊕ Fin N) := fun i =>
        if hi0 : i.val = 0 then Poly.zParam i
        else if hip : i.val ≤ p then
          Poly.zParam i + ∑ k : Fin r_dim,
            bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩
        else Poly.zParam i
      have hΨ_hol : ∀ i : Fin n, (Ψ_lin i).IsHolomorphic := by
        intro i
        dsimp only [Ψ_lin]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte]; exact isHolomorphic_zParam i
        · simp only [hi0, ↓reduceDIte]
          by_cases hip : i.val ≤ p
          · simp only [hip, ↓reduceDIte]
            refine isHolomorphic_add (isHolomorphic_zParam i)
              (isHolomorphic_finset_sum Finset.univ _ fun k _ => ?_)
            exact isHolomorphic_mul (hb_hol ⟨i.val - 1, by omega⟩ k)
              (isHolomorphic_zParam ⟨p + 1 + k.val, by omega⟩)
          · simp only [hip, ↓reduceDIte]; exact isHolomorphic_zParam i
      have hq_eq : qPoly = substPoly Q_sub Ψ_lin := by
        apply Poly.toFnParam_injective
        funext ⟨z, θ⟩
        have haeval_id : ∀ f : Poly (Fin n ⊕ Fin N), ∀ G : Fin n → Poly (Fin n ⊕ Fin N),
            Poly.toFnParam (substPoly f G) (z, θ) =
              Poly.toFnParam f (Cn.mk (fun i => Poly.toFnParam (G i) (z, θ)), θ) := by
          intro f G
          unfold substPoly
          induction f using MvPolynomial.induction_on with
          | C c => simp [Poly.toFnParam]
          | add f₁ f₂ hf₁ hf₂ =>
            simp only [map_add, Poly.toFnParam_add] at hf₁ hf₂ ⊢; rw [hf₁, hf₂]
          | mul_X f₁ s hf₁ =>
            rw [map_mul, Poly.toFnParam_mul, Poly.toFnParam_mul, hf₁]
            congr 1
            rcases s with (i | l) | (i | l)
            · simp only [MvPolynomial.aeval_X, Sum.elim_inl]
              change Poly.toFnParam (G i) (z, θ) = Poly.toFnParam (Poly.zParam i) _
              rw [Poly.toFnParam_zParam, Cn.mk_apply]
            · simp only [MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
              change Poly.toFnParam (Poly.theta l) (z, θ) = Poly.toFnParam (Poly.theta l) _
              rw [Poly.toFnParam_theta, Poly.toFnParam_theta]
            · simp only [MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
              change Poly.toFnParam (Poly.conjPoly (G i)) (z, θ) = Poly.toFnParam (Poly.zbarParam i) _
              rw [Poly.toFnParam_conjPoly, Poly.toFnParam_zbarParam, Cn.mk_apply]
            · simp only [MvPolynomial.aeval_X, Sum.elim_inr]
              change Poly.toFnParam (Poly.thetabar l) (z, θ) = Poly.toFnParam (Poly.thetabar l) _
              rw [Poly.toFnParam_thetabar, Poly.toFnParam_thetabar]
        rw [haeval_id Q_sub Ψ_lin, hQ_sub_eq]
        dsimp only [substPoly]
        rw [hsubst_q.1]
        let w : Cn n := Cn.mk fun i => Poly.toFnParam (Ψ_lin i) (z, θ)
        have hcomp_eq : ∀ i : Fin n, i ≠ i₀ → Poly.toFnParam (Φ_lin i) (w, θ) = z i := by
          intro i hi
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          rw [hΦ_lin_def]
          simp only [hi0, ↓reduceDIte]
          by_cases hip : i.val ≤ p
          · simp only [hip, ↓reduceDIte, toFnParam_sub, Poly.toFnParam_zParam,
              toFnParam_finset_sum, Poly.toFnParam_mul]
            have hwk : ∀ k : Fin r_dim, w ⟨p + 1 + k.val, by omega⟩ = z ⟨p + 1 + k.val, by omega⟩ := by
              intro k
              have hk0 : (⟨p + 1 + k.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
              have hkp : ¬ (⟨p + 1 + k.val, by omega⟩ : Fin n).val ≤ p := by dsimp; omega
              simp [w, Ψ_lin, hk0, hkp]
            have hwi : w i = z i + ∑ k : Fin r_dim,
                Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k) (z, θ) *
                  z ⟨p + 1 + k.val, by omega⟩ := by
              simp [w, Ψ_lin, hi0, hip, toFnParam_finset_sum]
            have hbw : ∀ k : Fin r_dim,
                Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k) (w, θ) =
                  Poly.toFnParam (bPoly ⟨i.val - 1, by omega⟩ k) (z, θ) := by
              intro k
              have hb_indep : DependsOnZParam ∅ (bPoly ⟨i.val - 1, by omega⟩ k) :=
                fun α β γ δ hc m _ => (step5.1 ⟨i.val - 1, by omega⟩ k).2.1 α β γ δ hc |>
                  fun h => ⟨congrFun h.1 m, congrFun h.2 m⟩
              have h1 := hb_indep.toFnParam_projCoords w θ
              have h2 := hb_indep.toFnParam_projCoords z θ
              have h0w : projCoords (∅ : Set (Fin n)) w = 0 := by apply Cn.ext; intro m; simp
              have h0z : projCoords (∅ : Set (Fin n)) z = 0 := by apply Cn.ext; intro m; simp
              rw [h0w] at h1; rw [h0z] at h2; rw [← h1, ← h2]
            rw [hwi]
            simp_rw [hwk, hbw]
            ring
          · simp only [hip, ↓reduceDIte, Poly.toFnParam_zParam]
            simp [w, Ψ_lin, hi0, hip]
        conv_rhs => rw [qPoly.as_sum]
        conv_lhs => rw [qPoly.as_sum]
        simp only [toFnParam_finset_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
        let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
        let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
        let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
        have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
          ext s; rcases s with (j | l) | (j | l) <;> rfl
        have hc : Poly.zcoeffParam qPoly α β γ δ ≠ 0 := by
          rw [Poly.zcoeffParam, Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
        have h0 := hq_indep_0 α β γ δ hc
        rw [show MvPolynomial.monomial d (qPoly.coeff d) =
          MvPolynomial.C (qPoly.coeff d) * Poly.zmonoParam α β γ δ from by
            rw [← hbi, Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one]]
        simp only [Poly.toFnParam_mul, Poly.toFnParam_C, Poly.toFnParam_zmonoParam]
        have hw_prod : (∏ j : Fin n, (Cn.mk fun i => Poly.toFnParam (Φ_lin i) (w, θ)) j ^ α j) =
            ∏ j : Fin n, z j ^ α j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [h0.1]
          · simp [hcomp_eq j hj]
        have hwb_prod : (∏ j : Fin n, conj ((Cn.mk fun i => Poly.toFnParam (Φ_lin i) (w, θ)) j) ^ β j) =
            ∏ j : Fin n, conj (z j) ^ β j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [h0.2]
          · simp [hcomp_eq j hj]
        rw [hw_prod, hwb_prod]
      rw [hq_eq]
      exact isHolomorphic_substPoly hQ_sub_hol hΨ_hol
    exact ⟨hb_hol, hq_hol⟩
  -- Step 9: b_{jk} ≡ 0 since pure terms z̄_k θ̄^γ are excluded from f_j by (6.2).
  have step9 : ∀ (j : Fin p) (k : Fin r_dim), bPoly j k = 0 := by
    intro j k
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [show Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 by simp [Poly.zcoeffParam]]
    by_contra hc
    obtain ⟨rfl, rfl⟩ := (step5.1 j k).2.1 α β γ δ hc
    have hδ : δ = 0 := ((Poly.isHolomorphic_param_iff _).mp (step8.1 j k) 0 0 γ δ hc).2
    subst hδ
    have hγ : γ ≠ 0 := by
      intro hγ0
      subst hγ0
      exact hc (step5.1 j k).2.2.1
    let j' : Fin n := idx j
    let k' : Fin n := ⟨p + 1 + k.val, by omega⟩
    have hH_nz : Poly.zcoeffParam (HPoly ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩) 0 0 0 γ ≠ 0 := by
      rw [hb_def] at hc
      rw [zcoeffParam_conjPoly] at hc
      exact fun h0 => hc (by simp [h0])
    have hPt_nz : Poly.zcoeffParam Ptilde₀ (Pi.single j' 1) (Pi.single k' 1) 0 γ ≠ 0 := by
      rw [hHPoly_def] at hH_nz
      rw [zcoeffParam_hEntryPoly, ite_true_helper ⟨rfl, rfl⟩] at hH_nz
      have h1 : (⟨(⟨j.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = j' := Fin.ext rfl
      have h2 : (⟨(⟨p + k.val, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = k' :=
        Fin.ext (by dsimp [k']; omega)
      rwa [h1, h2] at hH_nz
    have hP_nz : Poly.zcoeffParam P₀ (Pi.single j' 1) (Pi.single k' 1) 0 γ ≠ 0 := by
      rw [hPtilde₀_def] at hPt_nz
      rw [zcoeffParam_truncZwtPoly] at hPt_nz
      by_cases hwt : wt (oneTwoWeight n).recip (Pi.single j' 1) (Pi.single k' 1) = 1
      · rwa [ite_true_helper hwt] at hPt_nz
      · simp [hwt] at hPt_nz
    rw [hsplit] at hP_nz
    have hz0 : Poly.zcoeffParam (Poly.zParam i₀ + Poly.zbarParam i₀) (Pi.single j' 1) (Pi.single k' 1) 0 γ = 0 := by
      rw [zcoeffParam_add, zcoeffParam_zParam, zcoeffParam_zbarParam]
      have h1 : (Pi.single j' 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h j'; simp at this
      have h2 : (Pi.single k' 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h k'; simp at this
      simp [h1, h2]
    have hquad0 : (∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * Poly.zbarParam (idx m))
        (Pi.single j' 1) (Pi.single k' 1) 0 γ) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [mul_comm, zcoeffParam_zbarParam_mul]
      have h0 : ¬ 1 ≤ (Pi.single k' 1 : Fin n → ℕ) (idx m) := by
        have h' : (Pi.single k' 1 : Fin n → ℕ) (idx m) = 0 := by
          apply Pi.single_eq_of_ne; intro h; have := congrArg Fin.val h; dsimp [idx, k'] at this; omega
        omega
      rw [ite_false_helper h0]
    have hf0 : Poly.zcoeffParam (W.f i₀) (Pi.single j' 1) (Pi.single k' 1) 0 γ = 0 := by
      by_contra hne
      have hdep := (W.dep_base i₀ (Nat.zero_le p) (Pi.single j' 1) (Pi.single k' 1) 0 γ hne j'
        (by change ¬ p + 1 ≤ j'.val; dsimp [j', idx]; omega)).1
      simp at hdep
    have hfk_sum : (∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * W.f (idx m) +
        Poly.zbarParam (idx m) * Poly.conjPoly (W.f (idx m))) (Pi.single j' 1) (Pi.single k' 1) 0 γ) =
        Poly.zcoeffParam (W.f j') 0 (Pi.single k' 1) 0 γ := by
      rw [Finset.sum_eq_single j]
      · rw [zcoeffParam_add, zcoeffParam_zParam_mul, zcoeffParam_zbarParam_mul]
        have hj_eq : idx j = j' := rfl
        have h0 : (Pi.single k' 1 : Fin n → ℕ) j' = 0 := by
          apply Pi.single_eq_of_ne; intro h; have := congrArg Fin.val h; dsimp [j', idx, k'] at this; omega
        rw [hj_eq, Pi.single_eq_same, ite_true_helper le_rfl, tsub_self, h0, ite_false_helper (by norm_num),
          add_zero]
      · intro m _ hm
        rw [zcoeffParam_add, zcoeffParam_zParam_mul, zcoeffParam_zbarParam_mul]
        have h1 : (Pi.single j' 1 : Fin n → ℕ) (idx m) = 0 := by
          apply Pi.single_eq_of_ne; intro h; apply hm; exact Fin.ext (by
            have := congrArg Fin.val h; dsimp [idx, j'] at this; omega)
        have h2 : (Pi.single k' 1 : Fin n → ℕ) (idx m) = 0 := by
          apply Pi.single_eq_of_ne; intro h; have := congrArg Fin.val h; dsimp [idx, k'] at this; omega
        simp [h1, h2]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hz0, hquad0, hf0, hfk_sum] at hP_nz
    simp only [zero_add] at hP_nz
    have hpure : IsPureParamIdx (0 : Fin n → ℕ) (Pi.single k' 1) 0 γ := by
      refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
      intro h0
      have := congrFun h0 k'
      simp at this
    exact (withoutPureTerms_param_iff (W.f j')).mp
      (W.noPure j' (by dsimp [j', idx]; omega)) 0 (Pi.single k' 1) 0 γ hP_nz hpure
  -- Step 10: q ≡ 0 since pure terms z_a z_b θ^γ are excluded from f_1 and f_j by (6.2).
  have step10 : qPoly = 0 := by
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [show Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 by simp [Poly.zcoeffParam]]
    by_contra hc
    obtain ⟨hα0, rfl, hα2⟩ := step2_qprops α β γ δ hc
    have hδ : δ = 0 := ((Poly.isHolomorphic_param_iff _).mp step8.2 α 0 γ δ hc).2
    subst hδ
    have hPt_nz : Poly.zcoeffParam Ptilde₀ α 0 γ 0 ≠ 0 := by
      rw [hq_def] at hc
      rwa [zcoeffParam_qPartPoly, ite_true_helper ⟨rfl, hα2⟩] at hc
    have hP_nz : Poly.zcoeffParam P₀ α 0 γ 0 ≠ 0 := by
      rw [hPtilde₀_def] at hPt_nz
      rw [zcoeffParam_truncZwtPoly] at hPt_nz
      by_cases hwt : wt (oneTwoWeight n).recip α 0 = 1
      · rwa [ite_true_helper hwt] at hPt_nz
      · simp [hwt] at hPt_nz
    rw [hsplit] at hP_nz
    have hz0 : Poly.zcoeffParam (Poly.zParam i₀ + Poly.zbarParam i₀) α 0 γ 0 = 0 := by
      rw [zcoeffParam_add, zcoeffParam_zParam, zcoeffParam_zbarParam]
      have h1 : α ≠ Pi.single i₀ 1 := fun h => by
        have hi : α i₀ = 1 := by simpa using congrFun h i₀
        change α ⟨0, by omega⟩ = 1 at hi
        rw [hα0] at hi
        exact zero_ne_one hi
      have h2 : (0 : Fin n → ℕ) ≠ Pi.single i₀ 1 := fun h => by have := congrFun h i₀; simp at this
      simp [h1, h2]
    have hquad0 : (∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * Poly.zbarParam (idx m))
        α 0 γ 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [zcoeffParam_zParam_mul]
      by_cases hm : 1 ≤ α (idx m)
      · rw [ite_true_helper hm, zcoeffParam_zbarParam]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single (idx m) 1 := fun h => by
          have := congrFun h (idx m); simp at this
        simp [hne]
      · rw [ite_false_helper hm]
    have hf0 : Poly.zcoeffParam (W.f i₀) α 0 γ 0 = 0 := by
      have hpure : IsPureParamIdx α 0 γ 0 := by
        refine Or.inl ⟨rfl, rfl, Or.inl ?_⟩
        intro h0
        rw [h0] at hα2
        simp at hα2
      by_contra hne
      exact (withoutPureTerms_param_iff (W.f i₀)).mp
        (W.noPure i₀ (Nat.zero_lt_succ p)) α 0 γ 0 hne hpure
    have hfk0 : (∑ m : Fin p, Poly.zcoeffParam (Poly.zParam (idx m) * W.f (idx m) +
        Poly.zbarParam (idx m) * Poly.conjPoly (W.f (idx m))) α 0 γ 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [zcoeffParam_add, zcoeffParam_zParam_mul, zcoeffParam_zbarParam_mul]
      rw [ite_false_helper (show ¬ 1 ≤ (0 : Fin n → ℕ) (idx m) by simp), add_zero]
      by_cases hm : 1 ≤ α (idx m)
      · rw [ite_true_helper hm]
        let α' := α - Pi.single (idx m) 1
        have hsum' : ∑ j : Fin n, α' j = 1 := by
          have h1 : α = α' + Pi.single (idx m) 1 := funext fun j => by
            by_cases hjm : j = idx m
            · subst hjm; simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
            · simp only [α', Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hjm, tsub_zero, add_zero]
          have hs : ∑ j : Fin n, α j = ∑ j : Fin n, α' j + 1 := by
            conv_lhs => rw [h1]
            simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
              ↓reduceIte]
          omega
        have hpure : IsPureParamIdx α' 0 γ 0 := by
          refine Or.inl ⟨rfl, rfl, Or.inl ?_⟩
          intro h0
          rw [h0] at hsum'
          simp at hsum'
        by_contra hne
        exact (withoutPureTerms_param_iff (W.f (idx m))).mp
          (W.noPure (idx m) (by dsimp [idx]; omega)) α' 0 γ 0 hne hpure
      · rw [ite_false_helper hm]
    rw [hz0, hquad0, hf0, hfk0] at hP_nz
    simp at hP_nz
  -- Step 11: With b = 0 and q = 0, r̃₁ = 2 Re z_1 + ∑_{j=2}^{p+1} |z_j|².
  have step11 : ∀ (z : Cn n) (θ : Cn N),
      Poly.toFnParam Ptilde₀ (z, θ) =
        ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) := by
    intro z θ
    rw [step2_fn z θ, step5.2 θ z, step10]
    simp only [Poly.toFnParam_zero_poly, Complex.zero_re, mul_zero, add_zero]
    have hb0 : ∀ (j : Fin p) (k : Fin r_dim), Poly.toFnParam (bPoly j k) (0, θ) = 0 := by
      intro j k
      rw [step9 j k, Poly.toFnParam_zero_poly]
    simp_rw [hb0, zero_mul, Finset.sum_const_zero, add_zero]
    push_cast
    rfl
  have hpart1 :
      ∀ P Ptilde : Poly (Fin n ⊕ Fin N),
        cplx (F.r i₀) = Poly.toFnParam P →
        (∀ α β γ δ,
          Poly.zcoeffParam Ptilde α β γ δ =
            if wt (oneTwoWeight n).recip α β = 1 then Poly.zcoeffParam P α β γ δ else 0) →
        ∀ (z : Cn n) (θ : Cn N),
          Poly.toFnParam Ptilde (z, θ) =
            ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) := by
    intro P Ptilde hP hPt z θ
    have hP_eq : P = P₀ := Poly.toFnParam_injective (hP.symm.trans hP₀_fn)
    have hPt_eq : Ptilde = Ptilde₀ := by
      apply Poly.ext_coeffParam
      intro α β γ δ
      rw [hPt α β γ δ, hP_eq]
      rw [hPtilde₀_def, zcoeffParam_truncZwtPoly]
    rw [hPt_eq]
    exact step11 z θ
  -- Step 12: Monomial analysis for Λ_{(3)} gives r₁(·, θ) ∈ 𝒜(1; Λ_{(3)}).
  have step12 :
      ∃ Λ₃ : Weight n,
        IsTailReplacedWeight (p + 1) Λ₀ 3 Λ₃ ∧
        (∀ i : Fin n, Λ₃ i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
        ∀ θ : Cn N, cplx ((F.slice θ).r i₀) ∈ Aclass Λ₃.recip 1 := by
    let Λ₃ : Weight n := lam3Weight n p
    have hΛ₃_apply : ∀ i : Fin n, Λ₃ i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3 :=
      fun _ => rfl
    have hΛ₃_tail : IsTailReplacedWeight (p + 1) Λ₀ 3 Λ₃ := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hΛ₃_apply]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          rw [hi_eq, hstd.hasBaseWeights.1 hn]
          simp [i₀]
        · have hi1 : 1 ≤ i.val := by omega
          have hip : i.val ≤ p := by omega
          rw [hstd.hasBaseWeights.2 i hi1 hip]
          simp [hi0, hip]
      · rw [hΛ₃_apply]
        have hi0 : i.val ≠ 0 := by omega
        have hip : ¬ i.val ≤ p := by omega
        simp [hi0, hip]
    have hfin₃ : Λ₃.IsFinite := hΛ₃_tail.isFinite hstd.isFinite
    let Λ₃cn : CnWeight n := CnWeight.ofWeight hfin₃
    let Ls₃ : ParamWeight n := ParamWeight.ofWeight hfin₃ hε
    have hLs₃_recip : Ls₃.recip = Λ₃.recip := ParamWeight.recip_ofWeight hfin₃ hε
    refine ⟨Λ₃, hΛ₃_tail, hΛ₃_apply, fun θ => ?_⟩
    have hslice_P : cplx ((F.slice θ).r i₀) = Poly.toFn (Poly.slice P₀ θ) := by
      funext z; rw [Poly.toFn_slice]; exact congrFun hP₀_fn (z, θ)
    rw [hslice_P, ← hLs₃_recip]
    rw [((monomialCalculus Ls₃ P₀ 0 1 0).2.2.2.2.2.2.2.2.2 (Poly.slice P₀ θ)).2]
    intro α β hc
    change 1 ≤ wt Ls₃.recip α β
    rw [hLs₃_recip]
    by_contra hlt_not
    have hlt : wt Λ₃.recip α β < 1 := lt_of_not_ge hlt_not
    let e₁ : ℕ := α i₀ + β i₀
    let d' : ℕ := ∑ i : Fin n, if 1 ≤ i.val ∧ i.val ≤ p then α i + β i else 0
    let d'' : ℕ := ∑ i : Fin n, if p + 1 ≤ i.val then α i + β i else 0
    have hwt3_eq : 6 * wt Λ₃.recip α β = ((6 * e₁ + 3 * d' + 2 * d'' : ℕ) : ℝ) := by
      have hterm : ∀ i : Fin n,
          6 * (((α i : ℝ) + (β i : ℝ)) * Λ₃.recip i) =
            ((6 * (if i = i₀ then α i + β i else 0) +
              3 * (if 1 ≤ i.val ∧ i.val ≤ p then α i + β i else 0) +
              2 * (if p + 1 ≤ i.val then α i + β i else 0) : ℕ) : ℝ) := by
        intro i
        by_cases hi0 : i.val = 0
        · have hieq : i = i₀ := Fin.ext hi0
          have hrec : Λ₃.recip i = 1 := by
            rw [Weight.recip_apply, hΛ₃_apply]; simp [hi0, wtRecip]
          have h1 : ¬ (1 ≤ i.val ∧ i.val ≤ p) := by omega
          have h2 : ¬ (p + 1 ≤ i.val) := by omega
          rw [hrec, if_pos hieq, if_neg h1, if_neg h2]
          push_cast; ring
        · by_cases hip : i.val ≤ p
          · have hne : i ≠ i₀ := fun h => hi0 (congrArg Fin.val h)
            have hrec : Λ₃.recip i = 1 / 2 := by
              rw [Weight.recip_apply, hΛ₃_apply]; simp [hi0, hip, wtRecip]
            have h1 : 1 ≤ i.val ∧ i.val ≤ p := ⟨by omega, hip⟩
            have h2 : ¬ (p + 1 ≤ i.val) := by omega
            rw [hrec, if_neg hne, if_pos h1, if_neg h2]
            push_cast; ring
          · have hne : i ≠ i₀ := fun h => hi0 (congrArg Fin.val h)
            have hrec : Λ₃.recip i = 1 / 3 := by
              rw [Weight.recip_apply, hΛ₃_apply]; simp [hi0, hip, wtRecip]
            have h1 : ¬ (1 ≤ i.val ∧ i.val ≤ p) := by omega
            have h2 : p + 1 ≤ i.val := by omega
            rw [hrec, if_neg hne, if_neg h1, if_pos h2]
            push_cast; ring
      unfold wt
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Nat.cast_sum]
      congr 1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rfl
    have hnat3 : 6 * e₁ + 3 * d' + 2 * d'' < 6 := by
      have hreal : ((6 * e₁ + 3 * d' + 2 * d'' : ℕ) : ℝ) < (6 : ℕ) := by
        rw [← hwt3_eq]; push_cast; linarith
      exact_mod_cast hreal
    have hwt2_eq : 2 * wt (oneTwoWeight n).recip α β = ((2 * e₁ + d' + d'' : ℕ) : ℝ) := by
      have hterm : ∀ i : Fin n,
          2 * (((α i : ℝ) + (β i : ℝ)) * (oneTwoWeight n).recip i) =
            ((2 * (if i = i₀ then α i + β i else 0) +
              (if 1 ≤ i.val ∧ i.val ≤ p then α i + β i else 0) +
              (if p + 1 ≤ i.val then α i + β i else 0) : ℕ) : ℝ) := by
        intro i
        by_cases hi0 : i.val = 0
        · have hieq : i = i₀ := Fin.ext hi0
          have hrec : (oneTwoWeight n).recip i = 1 := oneTwoWeight_recip_zero i hi0
          have h1 : ¬ (1 ≤ i.val ∧ i.val ≤ p) := by omega
          have h2 : ¬ (p + 1 ≤ i.val) := by omega
          rw [hrec, if_pos hieq, if_neg h1, if_neg h2]
          push_cast; ring
        · by_cases hip : i.val ≤ p
          · have hne : i ≠ i₀ := fun h => hi0 (congrArg Fin.val h)
            have hrec : (oneTwoWeight n).recip i = 1 / 2 := oneTwoWeight_recip_pos i hi0
            have h1 : 1 ≤ i.val ∧ i.val ≤ p := ⟨by omega, hip⟩
            have h2 : ¬ (p + 1 ≤ i.val) := by omega
            rw [hrec, if_neg hne, if_pos h1, if_neg h2]
            push_cast; ring
          · have hne : i ≠ i₀ := fun h => hi0 (congrArg Fin.val h)
            have hrec : (oneTwoWeight n).recip i = 1 / 2 := oneTwoWeight_recip_pos i hi0
            have h1 : ¬ (1 ≤ i.val ∧ i.val ≤ p) := by omega
            have h2 : p + 1 ≤ i.val := by omega
            rw [hrec, if_neg hne, if_neg h1, if_pos h2]
            push_cast; ring
      unfold wt
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Nat.cast_sum]
      congr 1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rfl
    have hle2 : 2 * e₁ + d' + d'' ≤ 2 := by omega
    by_cases heq2 : 2 * e₁ + d' + d'' = 2
    · have hwt2_1 : wt (oneTwoWeight n).recip α β = 1 := by
        have : 2 * wt (oneTwoWeight n).recip α β = 2 := by rw [hwt2_eq, heq2]; norm_num
        linarith
      have hd''_pos : 1 ≤ d'' := by omega
      have hex_k : ∃ k : Fin n, p + 1 ≤ k.val ∧ 1 ≤ α k + β k := by
        by_contra hall
        simp only [not_exists, not_and, not_le, Nat.lt_one_iff] at hall
        have hd''_0 : d'' = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : p + 1 ≤ k.val
          · simp [hk, hall k hk]
          · simp [hk]
        omega
      obtain ⟨k, hk_ge, hk_deg⟩ := hex_k
      have hPt_slice_eq : Poly.slice Ptilde₀ θ =
          Poly.z i₀ + Poly.zbar i₀ + ∑ j : Fin p, Poly.z (idx j) * Poly.zbar (idx j) := by
        apply Poly.toFn_injective
        funext z
        rw [Poly.toFn_slice, paramSlice_apply, step11 z θ]
        simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, zeval_finset_sum_aux,
          Poly.zeval_mul, add_conj_eq_two_re, mul_conj_eq_norm_sq, Complex.ofReal_sum]
        push_cast
        ring
      have hc_Pt : Poly.zcoeff (Poly.slice Ptilde₀ θ) α β = Poly.zcoeff (Poly.slice P₀ θ) α β := by
        have h := zcoeff_slice_truncZwtPoly (oneTwoWeight n).recip 1 P₀ θ α β
        rw [← hPtilde₀_def] at h
        rw [ite_true_helper hwt2_1] at h
        exact h
      rw [← hc_Pt, hPt_slice_eq, Poly.zcoeff_add, Poly.zcoeff_add] at hc
      have hzk_ne : ∀ (a b : Fin n → ℕ), a k = 0 → b k = 0 →
          Poly.zcoeff (Poly.zmono a b) α β = 0 := by
        intro a b ha0 hb0
        rw [Poly.zcoeff_zmono]
        have hne : ¬ (a = α ∧ b = β) := by
          rintro ⟨rfl, rfl⟩
          omega
        rw [ite_false_helper hne]
      have hz0 : Poly.zcoeff (Poly.z i₀ : Poly (Fin n)) α β = 0 := by
        have h : (Poly.z i₀ : Poly (Fin n)) = Poly.zmono (Pi.single i₀ 1) 0 := by
          apply Poly.toFn_injective; funext z
          simp only [Poly.toFn, Poly.zeval_z, Poly.zeval_mono, Pi.zero_apply, pow_zero,
            Finset.prod_const_one, mul_one]
          rw [Finset.prod_eq_single i₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
        rw [h]
        apply hzk_ne
        · apply Pi.single_eq_of_ne; intro h'; have := congrArg Fin.val h'; dsimp [i₀] at this; omega
        · rfl
      have hzb0 : Poly.zcoeff (Poly.zbar i₀ : Poly (Fin n)) α β = 0 := by
        have h : (Poly.zbar i₀ : Poly (Fin n)) = Poly.zmono 0 (Pi.single i₀ 1) := by
          apply Poly.toFn_injective; funext z
          simp only [Poly.toFn, Poly.zeval_zbar, Poly.zeval_mono, Pi.zero_apply, pow_zero,
            Finset.prod_const_one, one_mul]
          rw [Finset.prod_eq_single i₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i₀))
        rw [h]
        apply hzk_ne
        · rfl
        · apply Pi.single_eq_of_ne; intro h'; have := congrArg Fin.val h'; dsimp [i₀] at this; omega
      have hquad0 : Poly.zcoeff (∑ j : Fin p, Poly.z (idx j) * Poly.zbar (idx j) : Poly (Fin n)) α β = 0 := by
        rw [Poly.zcoeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h : (Poly.z (idx j) * Poly.zbar (idx j) : Poly (Fin n)) =
            Poly.zmono (Pi.single (idx j) 1) (Pi.single (idx j) 1) := by
          apply Poly.toFn_injective; funext z
          simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar, Poly.zeval_mono]
          rw [Finset.prod_eq_single (idx j), Finset.prod_eq_single (idx j)]
          · simp
          · intro m _ hm; simp [Pi.single_eq_of_ne hm]
          · intro hj'; exact False.elim (hj' (Finset.mem_univ _))
          · intro m _ hm; simp [Pi.single_eq_of_ne hm]
          · intro hj'; exact False.elim (hj' (Finset.mem_univ _))
        change Poly.zcoeff (Poly.z (idx j) * Poly.zbar (idx j)) α β = 0
        rw [h]
        apply hzk_ne
        · apply Pi.single_eq_of_ne; intro h'; have := congrArg Fin.val h'; dsimp [idx] at this; omega
        · apply Pi.single_eq_of_ne; intro h'; have := congrArg Fin.val h'; dsimp [idx] at this; omega
      rw [hz0, hzb0, hquad0, add_zero, add_zero] at hc
      exact hc rfl
    · have hlt2 : wt (oneTwoWeight n).recip α β < 1 := by
        have hnat : 2 * e₁ + d' + d'' < 2 := by omega
        have hreal : ((2 * e₁ + d' + d'' : ℕ) : ℝ) < 2 := by exact_mod_cast hnat
        linarith
      let Ls₂ : ParamWeight n := ParamWeight.ofWeight (oneTwoWeight_isFinite n) hε
      have hA_slice : Poly.toFn (Poly.slice P₀ θ) ∈ Aclass Ls₂.recip 1 := by
        rw [← hslice_P, ParamWeight.recip_ofWeight (oneTwoWeight_isFinite n) hε]
        exact step1_1 θ
      have hge1 := ((monomialCalculus Ls₂ P₀ 0 1 0).2.2.2.2.2.2.2.2.2 (Poly.slice P₀ θ)).2.1
        hA_slice α β hc
      change 1 ≤ wt Ls₂.recip α β at hge1
      rw [ParamWeight.recip_ofWeight (oneTwoWeight_isFinite n) hε] at hge1
      linarith
  exact ⟨hpart1, step12⟩

private theorem baseQuadratic_posN {n N p : ℕ} (hN : 1 ≤ N) (hpn : p + 1 < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p (p + 1))
    (hF : F ∈ HomogParamFamily n N p (p + 1) Λ₀.recip ε)
    (hnorm : F.IsNormalized)
    (hpsh : IsPshParam (F.r ⟨0, F.hn⟩)) :
    (∀ P Ptilde : Poly (Fin n ⊕ Fin N),
      cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P →
      (∀ α β γ δ,
        Poly.zcoeffParam Ptilde α β γ δ =
          if wt (oneTwoWeight n).recip α β = 1 then Poly.zcoeffParam P α β γ δ else 0) →
      ∀ (z : Cn n) (θ : Cn N),
        Poly.toFnParam Ptilde (z, θ) =
          ((2 * (z ⟨0, F.hn⟩).re +
            ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ)) ∧
    (∃ Λ₃ : Weight n,
      IsTailReplacedWeight (p + 1) Λ₀ 3 Λ₃ ∧
      (∀ i : Fin n, Λ₃ i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
      ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ₃.recip 1) := by
  have hn : 0 < n := F.hn
  let i₀ : Fin n := ⟨0, hn⟩
  let Ls₀ : ParamWeight n := ParamWeight.ofWeight hstd.isFinite hε
  have hLs₀_recip : Ls₀.recip = Λ₀.recip := ParamWeight.recip_ofWeight hstd.isFinite hε
  have hLs₀_eps : Ls₀.eps = ε := ParamWeight.eps_ofWeight hstd.isFinite hε
  have hΛ₀_0 : Λ₀.recip i₀ = 1 := by
    rw [Weight.recip_apply, hstd.hasBaseWeights.1 hn]
    simp [wtRecip]
  have hbaseLin := baseLinear hstd hε F hF hnorm hpsh
  obtain ⟨P₀, hP₀_fn, hP₀_lin⟩ := hbaseLin.1
  have hP₀_hom : P₀ ∈ Ls₀.hclass N 1 := by
    obtain ⟨Q, hQ_mem, hQ_fn⟩ := hF.1
    have hPQ : P₀ = Q := Poly.toFnParam_injective (hP₀_fn.symm.trans hQ_fn)
    rw [hPQ]
    change Q ∈ HclassParam Λ₀.recip ε (Λ₀.recip ⟨0, F.hn⟩) at hQ_mem
    change Q ∈ HclassParam Ls₀.recip Ls₀.eps 1
    rw [hLs₀_recip, hLs₀_eps, ← hΛ₀_0]
    exact hQ_mem
  let Ptilde₀ : Poly (Fin n ⊕ Fin N) := truncZwtPoly (oneTwoWeight n).recip 1 P₀
  have hP₀_conj : P₀ = Poly.conjPoly P₀ := eq_conjPoly_of_cplx hP₀_fn
  have hPtilde₀_conj : Ptilde₀ = Poly.conjPoly Ptilde₀ := by
    dsimp [Ptilde₀]
    rw [← truncZwtPoly_conjPoly, ← hP₀_conj]
  let rtilde : Cn n × Cn N → ℝ := fun x => (Poly.toFnParam Ptilde₀ x).re
  have hrtilde_cplx : cplx rtilde = Poly.toFnParam Ptilde₀ := by
    funext x
    apply Complex.ext
    · simp [cplx, rtilde]
    · simp [cplx, im_toFnParam_eq_zero_of_eq_conjPoly hPtilde₀_conj x]
  -- Step 1: r₁(·, θ) ∈ 𝒜(1; Λ_{(2)}); r̃₁ ∈ ℋ(1; Λ*) and r̃₁(·, θ) ∈ ℋ(1; Λ_{(2)}); r̃₁ psh on ℂⁿ × ℂᴺ.
  have step1 :
      (∀ θ : Cn N, cplx ((F.slice θ).r i₀) ∈ Aclass (oneTwoWeight n).recip 1) ∧
      Ptilde₀ ∈ Ls₀.hclass N 1 ∧
      (∀ θ : Cn N, Poly.slice Ptilde₀ θ ∈ Hclass (oneTwoWeight n).recip 1) ∧
      IsPshParam rtilde := by
    have hA2 : ∀ θ : Cn N, cplx ((F.slice θ).r i₀) ∈ Aclass (oneTwoWeight n).recip 1 :=
      hbaseLin.2.2
    have hPt_hom : Ptilde₀ ∈ Ls₀.hclass N 1 := by
      refine (monomialCalculus Ls₀ P₀ 0 1 0).2.2.2.2.1 hP₀_hom Ptilde₀ fun α β γ δ => ?_
      dsimp [Ptilde₀]
      rw [zcoeffParam_truncZwtPoly]
      by_cases hwt : wt (oneTwoWeight n).recip α β = 1
      · exact Or.inr (ite_true_helper hwt _ _)
      · exact Or.inl (ite_false_helper hwt _ _)
    have hPt_slice : ∀ θ : Cn N, Poly.slice Ptilde₀ θ ∈ Hclass (oneTwoWeight n).recip 1 := by
      intro θ
      rw [mem_Hclass_iff]
      intro α β hc
      by_contra hwt_ne
      rw [zcoeff_slice_truncZwtPoly, ite_false_helper hwt_ne] at hc
      exact hc rfl
    have hPt_psh : IsPshParam rtilde := by
      let Λ₂ : Weight n := oneTwoWeight n
      let Λ₂cn : CnWeight n := CnWeight.ofWeight (oneTwoWeight_isFinite n)
      have hwt_ge_one : ∀ α β γ δ, wt Λ₂.recip α β < 1 → Poly.zcoeffParam P₀ α β γ δ = 0 := by
        have h := (monomialCalculus Ls₀ P₀ 0 1 0).2.2.2.2.2.2.1 Λ₂cn |>.2 fun θ => by
          have hslice_eq : paramSlice (Poly.toFnParam P₀) θ =
              cplx ((F.slice θ).r i₀) := by
            funext z
            rw [paramSlice_apply, ← congrFun hP₀_fn (z, θ)]
            rfl
          rw [hslice_eq, CnWeight.recip_ofWeight (oneTwoWeight_isFinite n)]
          exact hA2 θ
        simpa [Λ₂cn, CnWeight.monomWt, CnWeight.recip_ofWeight (oneTwoWeight_isFinite n)] using h
      let αd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
        fun d j => d (Sum.inl (Sum.inl j))
      let βd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
        fun d j => d (Sum.inr (Sum.inl j))
      let γd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
        fun d l => d (Sum.inl (Sum.inr l))
      let δd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
        fun d l => d (Sum.inr (Sum.inr l))
      let E : Finset ℝ := P₀.support.image (fun d => wt Λ₂.recip (αd d) (βd d) - 1)
      let Q : ℝ → Cn (n + N) → ℝ := fun e y =>
        (Poly.toFnParam (truncZwtPoly Λ₂.recip (e + 1) P₀) (paramEquiv.symm y)).re
      let P_lim : Cn (n + N) → ℝ := rtilde ∘ paramEquiv.symm
      let u_t : ℝ → Cn (n + N) → ℝ := fun t y =>
        t⁻¹ * F.r i₀ (weightDilation Λ₂.recip t (paramEquiv.symm y).1, (paramEquiv.symm y).2)
      have hm : 1 ≤ n + N := by omega
      have hP_lim_cd : ContDiffOn ℝ 2 P_lim Set.univ := by
        rw [contDiffOn_univ]
        have hr_sm : ContDiff ℝ ∞ rtilde := by
          have : rtilde = fun x => (Poly.toFnParam Ptilde₀ x).re := rfl
          rw [this]
          exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFnParam Ptilde₀)
        exact (hr_sm.comp paramEquiv.symm.restrictScalarsReal.contDiff).of_le (by simp)
      have hut_psh : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsPshOn Set.univ (u_t t) := by
        intro t ht
        let Φ_t : Cn (n + N) ≃L[ℂ] Cn (n + N) :=
          (paramEquiv.symm.trans ((dilationCLE Λ₂.recip ht.1).prodCongr
            (ContinuousLinearEquiv.refl ℂ (Cn N)))).trans paramEquiv
        have hbih : IsBiholomorphOn (Φ_t : Cn (n + N) → Cn (n + N)) Set.univ Set.univ :=
          IsBiholomorphOn.of_cle Φ_t
        have hcomp_psh : IsPshOn Set.univ (((F.r i₀) ∘ paramEquiv.symm) ∘ Φ_t) :=
          ((pshOps hm).1 hpsh).1 hbih
        have hscaled : IsPshOn Set.univ (fun y => t⁻¹ * ((F.r i₀ ∘ paramEquiv.symm) (Φ_t y))) :=
          ((pshOps hm).1 hcomp_psh).2 (inv_pos.mpr ht.1)
        have heq_ut : (fun y => t⁻¹ * ((F.r i₀ ∘ paramEquiv.symm) (Φ_t y))) = u_t t := by
          funext y
          simp only [u_t, Φ_t, Function.comp_apply, ContinuousLinearEquiv.trans_apply,
            ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
            paramEquiv.symm_apply_apply]
          rfl
        rw [← heq_ut]
        exact hscaled
      have hE_nonneg : ∀ e ∈ E, 0 ≤ e := by
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        have hd_ne : P₀.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hd_idx : Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) = d := by
          ext s; rcases s with (j | l) | (j | l) <;> rfl
        have hzc : Poly.zcoeffParam P₀ (αd d) (βd d) (γd d) (δd d) ≠ 0 := by
          rwa [Poly.zcoeffParam, Poly.zcoeff, hd_idx]
        have hge : 1 ≤ wt Λ₂.recip (αd d) (βd d) := by
          by_contra hlt
          exact hzc (hwt_ge_one _ _ _ _ (lt_of_not_ge hlt))
        linarith
      have hQ_poly : ∀ e ∈ E, ∃ q : Poly (Fin (n + N)), cplx (Q e) = Poly.toFn q := by
        intro e _
        let Te := truncZwtPoly Λ₂.recip (e + 1) P₀
        have hTe_conj : Te = Poly.conjPoly Te := by
          dsimp [Te]
          rw [← truncZwtPoly_conjPoly, ← hP₀_conj]
        let qe : Poly (Fin (n + N)) := Poly.renameParam Te
        refine ⟨qe, ?_⟩
        funext y
        have hre_eq : cplx (Q e) y = Poly.toFnParam Te (paramEquiv.symm y) := by
          apply Complex.ext
          · simp [cplx, Q, Te]
          · simp [cplx, im_toFnParam_eq_zero_of_eq_conjPoly hTe_conj (paramEquiv.symm y)]
        rw [hre_eq]
        simpa [qe] using (Poly.toFn_renameParam Te (paramEquiv.symm y)).symm
      have hP_lim_cases : ((0 : ℝ) ∈ E → P_lim = Q 0) ∧ ((0 : ℝ) ∉ E → P_lim = 0) := by
        constructor
        · intro _
          funext y
          simp only [P_lim, Q, Function.comp_apply, zero_add, rtilde, Ptilde₀, Λ₂]
        · intro h0_not
          have hPt_zero : Ptilde₀ = 0 := by
            apply Poly.ext_coeffParam
            intro α β γ δ
            dsimp [Ptilde₀]
            rw [zcoeffParam_truncZwtPoly]
            have h0_coeff : Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 := by
              simp [Poly.zcoeffParam]
            rw [h0_coeff]
            by_cases hwt : wt Λ₂.recip α β = 1
            · rw [ite_true_helper hwt]
              by_contra hc
              let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
              have hd₀_mem : d₀ ∈ P₀.support := MvPolynomial.mem_support_iff.mpr hc
              have h0_mem : (0 : ℝ) ∈ E := Finset.mem_image.mpr ⟨d₀, hd₀_mem, by
                have hα : αd d₀ = α := funext fun j => Poly.biIdx_inl _ _ (Sum.inl j)
                have hβ : βd d₀ = β := funext fun j => Poly.biIdx_inr _ _ (Sum.inl j)
                rw [hα, hβ, hwt, sub_self]⟩
              exact h0_not h0_mem
            · rw [ite_false_helper hwt]
          funext y
          simp only [P_lim, Function.comp_apply, Pi.zero_apply, rtilde, hPt_zero,
            Poly.toFnParam_zero_poly, Complex.zero_re]
      have hut_sum : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          u_t t = fun y => ∑ e ∈ E, Real.rpow t e * Q e y := by
        intro t ht
        funext y
        set x := paramEquiv.symm y
        have hr_re : F.r i₀ (weightDilation Λ₂.recip t x.1, x.2) =
            (Poly.toFnParam P₀ (weightDilation Λ₂.recip t x.1, x.2)).re := by
          have h := congrArg Complex.re (congrFun hP₀_fn (weightDilation Λ₂.recip t x.1, x.2))
          simpa [cplx] using h
        have hterm_mono : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
            t⁻¹ * (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d))
              (weightDilation Λ₂.recip t x.1, x.2)).re =
              Real.rpow t (wt Λ₂.recip (αd d) (βd d) - 1) *
                (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re := by
          intro d
          have hd_idx : d = Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) := by
            ext s; rcases s with (j | l) | (j | l) <;> rfl
          have hd : MvPolynomial.monomial d (P₀.coeff d) =
              MvPolynomial.C (P₀.coeff d) * Poly.zmonoParam (αd d) (βd d) (γd d) (δd d) := by
            rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
          rw [hd, Poly.toFnParam_mul, Poly.toFnParam_C,
            toFnParam_zmonoParam_weightDilation Λ₂.recip ht.1 (αd d) (βd d) (γd d) (δd d) x.1 x.2]
          have hmul_c : P₀.coeff d * (((Real.rpow t (wt Λ₂.recip (αd d) (βd d)) : ℝ) : ℂ) *
              Poly.toFnParam (Poly.zmonoParam (αd d) (βd d) (γd d) (δd d)) x) =
              ((Real.rpow t (wt Λ₂.recip (αd d) (βd d)) : ℝ) : ℂ) *
                (P₀.coeff d * Poly.toFnParam (Poly.zmonoParam (αd d) (βd d) (γd d) (δd d)) x) := by
            ring
          rw [hmul_c, Complex.re_ofReal_mul, ← mul_assoc, Poly.toFnParam_mul, Poly.toFnParam_C]
          congr 1
          simp only [rpow_eq_pow]
          rw [show t⁻¹ = t ^ (-1 : ℝ) from (Real.rpow_neg_one t).symm,
            ← Real.rpow_add ht.1, neg_add_eq_sub]
        have hlhs : u_t t y = ∑ d ∈ P₀.support,
            Real.rpow t (wt Λ₂.recip (αd d) (βd d) - 1) *
              (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re := by
          change t⁻¹ * F.r i₀ (weightDilation Λ₂.recip t x.1, x.2) = _
          rw [hr_re]
          conv_lhs =>
            rw [P₀.as_sum, toFnParam_finset_sum, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => hterm_mono d
        have hrhs : (∑ e ∈ E, Real.rpow t e * Q e y) = ∑ d ∈ P₀.support,
            Real.rpow t (wt Λ₂.recip (αd d) (βd d) - 1) *
              (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re := by
          have hQ_eq : ∀ e : ℝ, Q e y = ∑ d ∈ P₀.support,
              if wt Λ₂.recip (αd d) (βd d) - 1 = e then
                (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re
              else 0 := by
            intro e
            simp only [Q, truncZwtPoly, toFnParam_finset_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hiff : wt Λ₂.recip (αd d) (βd d) = e + 1 ↔
                wt Λ₂.recip (αd d) (βd d) - 1 = e := ⟨fun h => by linarith, fun h => by linarith⟩
            by_cases h1 : wt Λ₂.recip (αd d) (βd d) = e + 1
            · have h2 : wt Λ₂.recip (αd d) (βd d) - 1 = e := hiff.mp h1
              simp only [αd, βd] at h1
              rw [ite_true_helper h1, ite_true_helper h2]
            · have h2 : wt Λ₂.recip (αd d) (βd d) - 1 ≠ e := mt hiff.mpr h1
              simp only [αd, βd] at h1
              rw [ite_false_helper h1, ite_false_helper h2, Poly.toFnParam_zero_poly, Complex.zero_re]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => wt Λ₂.recip (αd d) (βd d) - 1)
            (fun d hd => Finset.mem_image_of_mem _ hd)]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hQ_eq e, Finset.mul_sum]
          have hfilter : (∑ d ∈ P₀.support with wt Λ₂.recip (αd d) (βd d) - 1 = e,
              Real.rpow t (wt Λ₂.recip (αd d) (βd d) - 1) *
                (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re) =
              ∑ d ∈ P₀.support,
                if wt Λ₂.recip (αd d) (βd d) - 1 = e then
                  Real.rpow t e * (Poly.toFnParam (MvPolynomial.monomial d (P₀.coeff d)) x).re
                else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [(Finset.mem_filter.mp hd).2]
          rw [hfilter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hde : wt Λ₂.recip (αd d) (βd d) - 1 = e
          · rw [ite_true_helper hde, ite_true_helper hde]
          · rw [ite_false_helper hde, ite_false_helper hde, mul_zero]
        exact hlhs.trans hrhs.symm
      have hconv : ∀ K : Set (Cn (n + N)), IsCompact K → ∀ k ≤ 2, ∀ ε' : ℝ, 0 < ε' →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ y ∈ K,
            ‖iteratedFDeriv ℝ k (u_t t) y - iteratedFDeriv ℝ k P_lim y‖ ≤ ε' := by
        intro K hK k hk ε' hε'
        obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ :=
          (pshOps hm).2.2.1 E Q P_lim hE_nonneg hQ_poly hP_lim_cases K hK k hk ε' hε'
        refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun t ht y hy => ?_⟩
        have ht0 : t ∈ Set.Ioc (0 : ℝ) δ₀ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
        have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
        rw [hut_sum t ht1]
        exact hδ₀_bd t ht0 y hy
      exact (pshOps hm).2.1 hP_lim_cd hut_psh hconv
    exact ⟨hA2, hPt_hom, hPt_slice, hPt_psh⟩
  -- Prepare P_norm from (6.2) for Steps 2, 3, 9, 10.
  obtain ⟨W⟩ := hnorm
  let idx : Fin p → Fin n := fun k => ⟨k.val + 1, by omega⟩
  let P_norm : Poly (Fin n ⊕ Fin N) :=
    (Poly.zParam i₀ + Poly.zbarParam i₀) +
    (∑ k : Fin p, Poly.zParam (idx k) * Poly.zbarParam (idx k)) +
    W.f i₀ +
    ∑ k : Fin p, (Poly.zParam (idx k) * W.f (idx k) +
      Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k)))
  have hP₀_norm : P₀ = P_norm := by
    apply Poly.toFnParam_injective
    funext ⟨z, θ⟩
    rw [← congrFun hP₀_fn (z, θ), W.eq_r1 z θ]
    simp only [P_norm, Poly.toFnParam_add, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam]
    have hsum1 : Poly.toFnParam
        (∑ k : Fin p, Poly.zParam (idx k) * Poly.zbarParam (idx k)) (z, θ) =
        ∑ k : Fin p, ((‖z (idx k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [toFnParam_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Poly.toFnParam_mul, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam,
        mul_conj_eq_norm_sq]
    have hsum2 : Poly.toFnParam
        (∑ k : Fin p, (Poly.zParam (idx k) * W.f (idx k) +
          Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k)))) (z, θ) =
        ∑ k : Fin p, ((2 * (z (idx k) * Poly.toFnParam (W.f (idx k)) (z, θ)).re : ℝ) : ℂ) := by
      rw [toFnParam_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Poly.toFnParam_add, Poly.toFnParam_mul, Poly.toFnParam_zParam,
        Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly, ← map_mul, add_conj_eq_two_re]
    rw [hsum1, hsum2, add_conj_eq_two_re]
    push_cast
    ring
  have hP₀_z1 : ∀ γ δ : Fin N → ℕ,
      Poly.zcoeffParam P₀ (Pi.single i₀ 1) 0 γ δ = if γ = 0 ∧ δ = 0 then 1 else 0 := by
    intro γ δ
    rw [hP₀_norm]
    have hzb : Poly.zcoeffParam (Poly.zbarParam i₀) (Pi.single i₀ 1) 0 γ δ = 0 := by
      rw [zcoeffParam_zbarParam]
      have hne : (Pi.single i₀ 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h i₀; simp at this
      simp [hne]
    have hquad : ∀ k : Fin p,
        Poly.zcoeffParam (Poly.zParam (idx k) * Poly.zbarParam (idx k)) (Pi.single i₀ 1) 0 γ δ = 0 := by
      intro k
      rw [zcoeffParam_zParam_mul]
      have h0 : (Pi.single i₀ 1 : Fin n → ℕ) (idx k) = 0 := by
        apply Pi.single_eq_of_ne
        intro h; have := congrArg Fin.val h; dsimp [i₀, idx] at this; omega
      simp [h0]
    have hf0 : Poly.zcoeffParam (W.f i₀) (Pi.single i₀ 1) 0 γ δ = 0 := by
      by_contra hne
      have hdep := (W.dep_base i₀ (Nat.zero_le p) (Pi.single i₀ 1) 0 γ δ hne i₀
        (by change ¬ p + 1 ≤ i₀.val; dsimp [i₀]; omega)).1
      simp at hdep
    have hfk : ∀ k : Fin p,
        Poly.zcoeffParam (Poly.zParam (idx k) * W.f (idx k) +
          Poly.zbarParam (idx k) * Poly.conjPoly (W.f (idx k))) (Pi.single i₀ 1) 0 γ δ = 0 := by
      intro k
      rw [zcoeffParam_add, zcoeffParam_zParam_mul, zcoeffParam_zbarParam_mul]
      have h0 : (Pi.single i₀ 1 : Fin n → ℕ) (idx k) = 0 := by
        apply Pi.single_eq_of_ne
        intro h; have := congrArg Fin.val h; dsimp [i₀, idx] at this; omega
      simp [h0]
    dsimp [P_norm]
    rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add,
      zcoeffParam_finset_sum, zcoeffParam_finset_sum]
    simp only [hzb, hquad, hf0, hfk, Finset.sum_const_zero, add_zero]
    rw [zcoeffParam_zParam]
    simp
  -- Step 2: Decomposition of r̃₁ = 2 Re z_1 + 2 Re q(z̃, θ) + ∑_{a,b ≥ 2} H_{ab}(θ) z_a z̄_b with H Hermitian.
  let qPoly : Poly (Fin n ⊕ Fin N) := qPartPoly Ptilde₀
  let idxTail : Fin (n - 1) → Fin n := fun a => ⟨a.val + 1, by omega⟩
  let HPoly : Fin (n - 1) → Fin (n - 1) → Poly (Fin n ⊕ Fin N) := fun a b =>
    hEntryPoly Ptilde₀ (idxTail a) (idxTail b)
  let H : Cn N → Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := fun θ =>
    Matrix.of fun a b => Poly.toFnParam (HPoly a b) (0, θ)
  have step2 :
      Ptilde₀ =
        (Poly.zParam i₀ + Poly.zbarParam i₀) +
        (qPoly + Poly.conjPoly qPoly) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b ∧
      qPoly.IsHolomorphicInZ ∧
      (∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 →
        α i₀ = 0 ∧ β = 0 ∧ ∑ j : Fin n, α j = 2) ∧
      (∀ θ : Cn N, (H θ).IsHermitian) ∧
      (∀ (z : Cn n) (θ : Cn N),
        Poly.toFnParam Ptilde₀ (z, θ) =
          ((2 * (z i₀).re + 2 * (Poly.toFnParam qPoly (z, θ)).re : ℝ) : ℂ) +
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            H θ a b * z (idxTail a) * conj (z (idxTail b))) := by
    have hPtilde_z1 : ∀ γ δ : Fin N → ℕ,
        Poly.zcoeffParam Ptilde₀ (Pi.single i₀ 1) 0 γ δ = if γ = 0 ∧ δ = 0 then 1 else 0 := by
      intro γ δ
      have hwt1 : wt (oneTwoWeight n).recip (Pi.single i₀ 1) 0 = 1 := by
        unfold wt
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_one, Nat.cast_zero, add_zero,
            one_mul]
          simp [i₀, oneTwoWeight, wtRecip]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
      dsimp [Ptilde₀]
      rw [zcoeffParam_truncZwtPoly, ite_true_helper hwt1, hP₀_z1]
    have hPtilde_zb1 : ∀ γ δ : Fin N → ℕ,
        Poly.zcoeffParam Ptilde₀ 0 (Pi.single i₀ 1) γ δ = if γ = 0 ∧ δ = 0 then 1 else 0 := by
      intro γ δ
      have hc := congrArg (fun p => Poly.zcoeffParam p 0 (Pi.single i₀ 1) γ δ) hPtilde₀_conj
      rw [hc, zcoeffParam_conjPoly, hPtilde_z1 δ γ]
      by_cases h0 : γ = 0 ∧ δ = 0
      · simp [h0.1, h0.2]
      · have h0' : ¬(δ = 0 ∧ γ = 0) := fun ⟨h1, h2⟩ => h0 ⟨h2, h1⟩
        rw [ite_false_helper h0, ite_false_helper h0', map_zero]
    have hH_indep : ∀ a b α' β' γ' δ',
        Poly.zcoeffParam (HPoly a b) α' β' γ' δ' ≠ 0 → α' = 0 ∧ β' = 0 := by
      intro a b α' β' γ' δ' hc
      dsimp [HPoly] at hc
      rw [zcoeffParam_hEntryPoly] at hc
      by_cases h0 : α' = 0 ∧ β' = 0
      · exact h0
      · simp [h0] at hc
    have hdecomp : Ptilde₀ =
        (Poly.zParam i₀ + Poly.zbarParam i₀) +
        (qPoly + Poly.conjPoly qPoly) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b := by
      apply Poly.ext_coeffParam
      intro α β γ δ
      simp only [zcoeffParam_add, zcoeffParam_finset_sum]
      have hterm_sum :
          (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            Poly.zcoeffParam (Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b)
              α β γ δ) =
            if ∃ a b : Fin (n - 1), α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1
            then Poly.zcoeffParam Ptilde₀ α β γ δ
            else 0 := by
        have hinner : ∀ a b : Fin (n - 1),
            Poly.zcoeffParam (Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b)
              α β γ δ =
              if α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1
              then Poly.zcoeffParam Ptilde₀ α β γ δ else 0 := by
          intro a b
          rw [zcoeffParam_zParam_zbarParam_mul_of_indep (idxTail a) (idxTail b) (hH_indep a b)]
          by_cases hab : α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1
          · rw [ite_true_helper hab, ite_true_helper hab, hab.1, hab.2]
            dsimp [HPoly]
            rw [zcoeffParam_hEntryPoly, ite_true_helper ⟨rfl, rfl⟩]
          · rw [ite_false_helper hab, ite_false_helper hab]
        simp_rw [hinner]
        by_cases hex : ∃ a b : Fin (n - 1),
            α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1
        · obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hex
          rw [ite_true_helper ⟨a₀, b₀, ha₀, hb₀⟩]
          rw [Finset.sum_eq_single a₀]
          · rw [Finset.sum_eq_single b₀]
            · rw [ite_true_helper ⟨ha₀, hb₀⟩]
            · intro b _ hb_ne
              have hne : ¬(α = Pi.single (idxTail a₀) 1 ∧ β = Pi.single (idxTail b) 1) := by
                rintro ⟨_, hβ⟩
                rw [hb₀] at hβ
                have hpt := congrFun hβ (idxTail b₀)
                have hne_idx : idxTail b₀ ≠ idxTail b := fun h => hb_ne <| Fin.ext <| by
                  have := congrArg Fin.val h; dsimp [idxTail] at this; omega
                simp [Pi.single_eq_of_ne hne_idx] at hpt
              rw [ite_false_helper hne]
            · intro hb₀'; exact False.elim (hb₀' (Finset.mem_univ b₀))
          · intro a _ ha_ne
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : ¬(α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1) := by
              rintro ⟨hα, _⟩
              rw [ha₀] at hα
              have hpt := congrFun hα (idxTail a₀)
              have hne_idx : idxTail a₀ ≠ idxTail a := fun h => ha_ne <| Fin.ext <| by
                have := congrArg Fin.val h; dsimp [idxTail] at this; omega
              simp [Pi.single_eq_of_ne hne_idx] at hpt
            rw [ite_false_helper hne]
          · intro ha₀'; exact False.elim (ha₀' (Finset.mem_univ a₀))
        · rw [ite_false_helper hex]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          have hne : ¬(α = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1) :=
            fun h => hex ⟨a, b, h⟩
          rw [ite_false_helper hne]
      rw [hterm_sum]
      by_cases hwt1 : wt (oneTwoWeight n).recip α β = 1
      · rcases wt_oneTwoWeight_eq_one_cases hn hwt1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hα0, hβ0, hcases⟩
        · have hne1 : ¬(0 = (Pi.single i₀ 1 : Fin n → ℕ)) := fun h => by
            have := congrFun h i₀; simp at this
          have hq0 : Poly.zcoeffParam qPoly (Pi.single i₀ 1) 0 γ δ = 0 := by
            dsimp [qPoly]; rw [zcoeffParam_qPartPoly]; simp
          have hqc0 : Poly.zcoeffParam (Poly.conjPoly qPoly) (Pi.single i₀ 1) 0 γ δ = 0 := by
            rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
            simp [Ne.symm hne1]
          have hsum0 : ¬∃ a b : Fin (n - 1),
              (Pi.single i₀ (1 : ℕ) : Fin n → ℕ) = Pi.single (idxTail a) 1 ∧
              (0 : Fin n → ℕ) = Pi.single (idxTail b) 1 := by
            rintro ⟨a, b, _, hb⟩
            have := congrFun hb (idxTail b); simp at this
          rw [hPtilde_z1, zcoeffParam_zParam, zcoeffParam_zbarParam, hq0, hqc0,
            ite_false_helper hsum0]
          dsimp only [i₀]; simp
        · have hne1 : ¬((0 : Fin n → ℕ) = Pi.single i₀ 1) := fun h => by
            have := congrFun h i₀; simp at this
          have hq0 : Poly.zcoeffParam qPoly 0 (Pi.single i₀ 1) γ δ = 0 := by
            dsimp [qPoly]; rw [zcoeffParam_qPartPoly]; simp [Ne.symm hne1]
          have hqc0 : Poly.zcoeffParam (Poly.conjPoly qPoly) 0 (Pi.single i₀ 1) γ δ = 0 := by
            rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly]; simp
          have hsum0 : ¬∃ a b : Fin (n - 1),
              (0 : Fin n → ℕ) = Pi.single (idxTail a) 1 ∧
              (Pi.single i₀ (1 : ℕ) : Fin n → ℕ) = Pi.single (idxTail b) 1 := by
            rintro ⟨a, b, ha, _⟩
            have := congrFun ha (idxTail a); simp at this
          rw [hPtilde_zb1, zcoeffParam_zParam, zcoeffParam_zbarParam, hq0, hqc0,
            ite_false_helper hsum0]
          dsimp only [i₀]; simp
        · have hz0 : Poly.zcoeffParam (Poly.zParam i₀) α β γ δ = 0 := by
            rw [zcoeffParam_zParam]
            have hne : α ≠ Pi.single i₀ 1 := fun h => by
              have h1 := congrFun h i₀; dsimp [i₀] at h1
              rw [hα0, Pi.single_eq_same] at h1; exact Nat.zero_ne_one h1
            simp [hne]
          have hzb0 : Poly.zcoeffParam (Poly.zbarParam i₀) α β γ δ = 0 := by
            rw [zcoeffParam_zbarParam]
            have hne : β ≠ Pi.single i₀ 1 := fun h => by
              have h1 := congrFun h i₀; dsimp [i₀] at h1
              rw [hβ0, Pi.single_eq_same] at h1; exact Nat.zero_ne_one h1
            simp [hne]
          rw [hz0, hzb0, add_zero, zero_add]
          rcases hcases with ⟨rfl, hαs⟩ | ⟨rfl, hβs⟩ | ⟨a, b, ha1, hb1, rfl, rfl⟩
          · have hq1 : Poly.zcoeffParam qPoly α 0 γ δ = Poly.zcoeffParam Ptilde₀ α 0 γ δ := by
              dsimp [qPoly]; rw [zcoeffParam_qPartPoly, ite_true_helper ⟨rfl, hαs⟩]
            have hqc0 : Poly.zcoeffParam (Poly.conjPoly qPoly) α 0 γ δ = 0 := by
              rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
              have hne : ¬(α = 0 ∧ ∑ j : Fin n, (0 : Fin n → ℕ) j = 2) := fun h => by
                simp at h
              rw [ite_false_helper hne, map_zero]
            have hsum0 : ¬∃ a b : Fin (n - 1),
                α = Pi.single (idxTail a) 1 ∧ (0 : Fin n → ℕ) = Pi.single (idxTail b) 1 := by
              rintro ⟨a, b, _, hb⟩
              have := congrFun hb (idxTail b); simp at this
            rw [hq1, hqc0, ite_false_helper hsum0, add_zero, add_zero]
          · have hq0 : Poly.zcoeffParam qPoly 0 β γ δ = 0 := by
              dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
              have hne : ¬(β = 0 ∧ ∑ j : Fin n, (0 : Fin n → ℕ) j = 2) := fun h => by
                simp at h
              rw [ite_false_helper hne]
            have hqc1 : Poly.zcoeffParam (Poly.conjPoly qPoly) 0 β γ δ =
                Poly.zcoeffParam Ptilde₀ 0 β γ δ := by
              rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly,
                ite_true_helper ⟨rfl, hβs⟩]
              have hc := congrArg (fun p => Poly.zcoeffParam p 0 β γ δ) hPtilde₀_conj
              rw [zcoeffParam_conjPoly] at hc
              exact hc.symm
            have hsum0 : ¬∃ a b : Fin (n - 1),
                (0 : Fin n → ℕ) = Pi.single (idxTail a) 1 ∧ β = Pi.single (idxTail b) 1 := by
              rintro ⟨a, b, ha, _⟩
              have := congrFun ha (idxTail a); simp at this
            rw [hq0, hqc1, ite_false_helper hsum0, zero_add, add_zero]
          · have hq0 : Poly.zcoeffParam qPoly (Pi.single a 1) (Pi.single b 1) γ δ = 0 := by
              dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
              have hne : ¬(Pi.single b 1 = (0 : Fin n → ℕ) ∧
                  ∑ j : Fin n, (Pi.single a 1 : Fin n → ℕ) j = 2) := by
                rintro ⟨hb0, _⟩
                have := congrFun hb0 b; simp at this
              rw [ite_false_helper hne]
            have hqc0 : Poly.zcoeffParam (Poly.conjPoly qPoly)
                (Pi.single a 1) (Pi.single b 1) γ δ = 0 := by
              rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
              have hne : ¬(Pi.single a 1 = (0 : Fin n → ℕ) ∧
                  ∑ j : Fin n, (Pi.single b 1 : Fin n → ℕ) j = 2) := by
                rintro ⟨ha0, _⟩
                have := congrFun ha0 a; simp at this
              rw [ite_false_helper hne, map_zero]
            have ha' : a = idxTail ⟨a.val - 1, by omega⟩ := Fin.ext (by dsimp [idxTail]; omega)
            have hb' : b = idxTail ⟨b.val - 1, by omega⟩ := Fin.ext (by dsimp [idxTail]; omega)
            have hex1 : ∃ a' b' : Fin (n - 1),
                (Pi.single a 1 : Fin n → ℕ) = Pi.single (idxTail a') 1 ∧
                (Pi.single b 1 : Fin n → ℕ) = Pi.single (idxTail b') 1 :=
              ⟨⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩,
                by rw [← ha'], by rw [← hb']⟩
            rw [hq0, hqc0, ite_true_helper hex1, add_zero, zero_add]
      · have hPt0 : Poly.zcoeffParam Ptilde₀ α β γ δ = 0 := by
          dsimp [Ptilde₀]; rw [zcoeffParam_truncZwtPoly, ite_false_helper hwt1]
        have hz0 : Poly.zcoeffParam (Poly.zParam i₀) α β γ δ = 0 := by
          rw [zcoeffParam_zParam]
          by_cases hc : α = Pi.single i₀ 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
          · exfalso; apply hwt1
            rw [hc.1, hc.2.1]; unfold wt
            rw [Finset.sum_eq_single i₀]
            · simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_one, Nat.cast_zero, add_zero,
                one_mul]
              simp [i₀, oneTwoWeight, wtRecip]
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
          · simp [hc]
        have hzb0 : Poly.zcoeffParam (Poly.zbarParam i₀) α β γ δ = 0 := by
          rw [zcoeffParam_zbarParam]
          by_cases hc : α = 0 ∧ β = Pi.single i₀ 1 ∧ γ = 0 ∧ δ = 0
          · exfalso; apply hwt1
            rw [hc.1, hc.2.1]; unfold wt
            rw [Finset.sum_eq_single i₀]
            · simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_one, Nat.cast_zero, zero_add,
                one_mul]
              simp [i₀, oneTwoWeight, wtRecip]
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
          · simp [hc]
        have hq0 : Poly.zcoeffParam qPoly α β γ δ = 0 := by
          dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
          by_cases hc : β = 0 ∧ ∑ j : Fin n, α j = 2
          · rw [ite_true_helper hc]; exact hPt0
          · rw [ite_false_helper hc]
        have hqc0 : Poly.zcoeffParam (Poly.conjPoly qPoly) α β γ δ = 0 := by
          rw [zcoeffParam_conjPoly]; dsimp [qPoly]; rw [zcoeffParam_qPartPoly]
          by_cases hc : α = 0 ∧ ∑ j : Fin n, β j = 2
          · rw [ite_true_helper hc]
            have hPt0' : Poly.zcoeffParam Ptilde₀ β α δ γ = 0 := by
              dsimp [Ptilde₀]; rw [zcoeffParam_truncZwtPoly, ite_false_helper (by rwa [wt_comm])]
            rw [hPt0', map_zero]
          · rw [ite_false_helper hc, map_zero]
        rw [hPt0, hz0, hzb0, hq0, hqc0]; simp
    have hq_hol : qPoly.IsHolomorphicInZ := by
      intro α β γ δ hc
      dsimp [qPoly] at hc
      rw [zcoeffParam_qPartPoly] at hc
      by_cases h : β = 0 ∧ ∑ j : Fin n, α j = 2
      · exact h.1
      · simp [h] at hc
    have hq_props : ∀ α β γ δ, Poly.zcoeffParam qPoly α β γ δ ≠ 0 →
        α i₀ = 0 ∧ β = 0 ∧ ∑ j : Fin n, α j = 2 := by
      intro α β γ δ hc
      dsimp [qPoly] at hc
      rw [zcoeffParam_qPartPoly] at hc
      by_cases h : β = 0 ∧ ∑ j : Fin n, α j = 2
      · rw [ite_true_helper h] at hc
        have hwt1 : wt (oneTwoWeight n).recip α 0 = 1 := by
          dsimp [Ptilde₀] at hc
          rw [zcoeffParam_truncZwtPoly] at hc
          by_cases hw : wt (oneTwoWeight n).recip α β = 1
          · rwa [← h.1]
          · simp [hw] at hc
        have hα0 : α i₀ = 0 := by
          by_contra hne
          have h1 : 1 ≤ α i₀ := Nat.pos_of_ne_zero hne
          have hrec0 : (oneTwoWeight n).recip i₀ = 1 := by
            change wtRecip (if i₀.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1
            simp [i₀, wtRecip]
          have hrec_ge : ∀ j : Fin n, j ≠ i₀ → (oneTwoWeight n).recip j = 1 / 2 := by
            intro j hj
            have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
            change wtRecip (if j.val = 0 then 1 else ((2 : ℝ) : WithTop ℝ)) = 1 / 2
            simp [hj0, wtRecip]
          have hsum_er : ∑ j ∈ Finset.univ.erase i₀, α j = 2 - α i₀ := by
            have := (Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)).symm
            omega
          have hwt_val : wt (oneTwoWeight n).recip α 0 =
              (α i₀ : ℝ) + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i₀, (α j : ℝ) := by
            unfold wt
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrec0]
            simp only [Pi.zero_apply, CharP.cast_eq_zero, add_zero, mul_one]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hrec_ge j (Finset.mem_erase.mp hj).1]
            ring
          have hsum_cast : (∑ j ∈ Finset.univ.erase i₀, (α j : ℝ)) = ((2 - α i₀ : ℕ) : ℝ) := by
            rw [← Nat.cast_sum, hsum_er]
          rw [hwt_val, hsum_cast] at hwt1
          have hle2 : α i₀ ≤ 2 := by
            have hle : α i₀ ≤ ∑ j : Fin n, α j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
            omega
          rcases (show α i₀ = 1 ∨ α i₀ = 2 by omega) with ha | ha <;>
            · rw [ha] at hwt1; norm_num at hwt1
        exact ⟨hα0, h.1, h.2⟩
      · simp [h] at hc
    have hH_herm : ∀ θ : Cn N, (H θ).IsHermitian := by
      intro θ
      ext a b
      simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply, Complex.star_def]
      have hconj : Poly.conjPoly (HPoly b a) = HPoly a b := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [zcoeffParam_conjPoly]
        dsimp [HPoly]
        rw [zcoeffParam_hEntryPoly, zcoeffParam_hEntryPoly]
        by_cases h0 : α = 0 ∧ β = 0
        · have h0' : β = 0 ∧ α = 0 := ⟨h0.2, h0.1⟩
          rw [ite_true_helper h0, ite_true_helper h0']
          have hc := congrArg (fun p => Poly.zcoeffParam p (Pi.single (idxTail a) 1)
            (Pi.single (idxTail b) 1) γ δ) hPtilde₀_conj
          rw [zcoeffParam_conjPoly] at hc
          exact hc.symm
        · have h0' : ¬(β = 0 ∧ α = 0) := fun h => h0 ⟨h.2, h.1⟩
          rw [ite_false_helper h0, ite_false_helper h0', map_zero]
      rw [← hconj, Poly.toFnParam_conjPoly]
    have hfn_eq : ∀ (z : Cn n) (θ : Cn N),
        Poly.toFnParam Ptilde₀ (z, θ) =
          ((2 * (z i₀).re + 2 * (Poly.toFnParam qPoly (z, θ)).re : ℝ) : ℂ) +
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            H θ a b * z (idxTail a) * conj (z (idxTail b)) := by
      intro z θ
      conv_lhs => rw [hdecomp]
      simp only [Poly.toFnParam_add, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam,
        Poly.toFnParam_conjPoly, toFnParam_finset_sum]
      rw [add_conj_eq_two_re (z i₀), add_conj_eq_two_re (Poly.toFnParam qPoly (z, θ))]
      have hsum_H : (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          Poly.toFnParam (Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b) (z, θ)) =
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            H θ a b * z (idxTail a) * conj (z (idxTail b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Poly.toFnParam_mul, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam]
        have hind : DependsOnZParam ∅ (HPoly a b) := fun α β γ δ hc i _ => hH_indep a b α β γ δ hc |>
          fun h => ⟨congrFun h.1 i, congrFun h.2 i⟩
        have hproj0 : projCoords (∅ : Set (Fin n)) z = 0 := by
          apply Cn.ext; intro j; simp
        have heq_0 : Poly.toFnParam (HPoly a b) (z, θ) = Poly.toFnParam (HPoly a b) (0, θ) := by
          rw [← hind.toFnParam_projCoords z θ, hproj0]
        rw [heq_0]
        dsimp [H]
        ring
      rw [hsum_H]
      push_cast
      ring
    exact ⟨hdecomp, hq_hol, hq_props, hH_herm, hfn_eq⟩
  -- Step 3: H_{ab} = δ_{ab} for 2 ≤ a, b ≤ p + 1, and q has no monomial z_a z_b with a, b ≤ p + 1.
  have step3 :
      (∀ (j₁ j₂ : Fin p),
        HPoly ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ = if j₁ = j₂ then 1 else 0) ∧
      (∀ θ (j₁ j₂ : Fin p), H θ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ = if j₁ = j₂ then 1 else 0) ∧
      (∀ α β γ δ, (∀ k : Fin n, p + 1 ≤ k.val → α k = 0 ∧ β k = 0) →
        Poly.zcoeffParam qPoly α β γ δ = 0) := by
    have hP_zprime_quad : ∀ α β : Fin n → ℕ, ∀ γ δ : Fin N → ℕ,
        α i₀ = 0 → β i₀ = 0 →
        (∀ k : Fin n, p + 1 ≤ k.val → α k = 0 ∧ β k = 0) →
        ∑ j : Fin n, α j + ∑ j : Fin n, β j = 2 →
        Poly.zcoeffParam P₀ α β γ δ =
          Poly.zcoeffParam (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) α β γ δ := by
      intro α β γ δ hα0 hβ0 htail hdeg
      rw [hP₀_norm]
      have hz0 : Poly.zcoeffParam (Poly.zParam i₀ + Poly.zbarParam i₀) α β γ δ = 0 := by
        rw [zcoeffParam_add, zcoeffParam_zParam, zcoeffParam_zbarParam]
        have h1 : α ≠ Pi.single i₀ 1 := fun h => by have := congrFun h i₀; simp [hα0] at this
        have h2 : β ≠ Pi.single i₀ 1 := fun h => by have := congrFun h i₀; simp [hβ0] at this
        simp [h1, h2]
      have hnonzero_lt : ∀ α' β' : Fin n → ℕ, ∀ γ' δ' : Fin N → ℕ,
          (∀ k : Fin n, p + 1 ≤ k.val → α' k = 0 ∧ β' k = 0) →
          ∑ j : Fin n, α' j + ∑ j : Fin n, β' j ≠ 0 →
          ∀ m : Fin n, m.val ≤ p →
          Poly.zcoeffParam (W.f m) α' β' γ' δ' = 0 := by
        intro α' β' γ' δ' htail' hdeg' m hm
        by_contra hne
        have hdep := W.dep_base m hm α' β' γ' δ' hne
        have h0 : α' = 0 ∧ β' = 0 := by
          constructor
          · ext j
            by_cases hj : p + 1 ≤ j.val
            · exact (htail' j hj).1
            · exact (hdep j hj).1
          · ext j
            by_cases hj : p + 1 ≤ j.val
            · exact (htail' j hj).2
            · exact (hdep j hj).2
        rw [h0.1, h0.2] at hdeg'
        simp at hdeg'
      have hf0 : Poly.zcoeffParam (W.f i₀) α β γ δ = 0 :=
        hnonzero_lt α β γ δ htail (by omega) i₀ (Nat.zero_le p)
      have hfk : ∀ m : Fin p,
          Poly.zcoeffParam (Poly.zParam (idx m) * W.f (idx m) +
            Poly.zbarParam (idx m) * Poly.conjPoly (W.f (idx m))) α β γ δ = 0 := by
        intro m
        rw [zcoeffParam_add, zcoeffParam_zParam_mul, zcoeffParam_zbarParam_mul]
        have h1 : (if 1 ≤ α (idx m) then Poly.zcoeffParam (W.f (idx m)) (α - Pi.single (idx m) 1) β γ δ else 0) = 0 := by
          by_cases hm : 1 ≤ α (idx m)
          · rw [ite_true_helper hm]
            let α' : Fin n → ℕ := α - Pi.single (idx m) 1
            change Poly.zcoeffParam (W.f (idx m)) α' β γ δ = 0
            apply hnonzero_lt α' β γ δ _ _ (idx m) (by dsimp [idx]; omega)
            · intro k hk
              have hne : k ≠ idx m := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
              simp [α', Pi.single_eq_of_ne hne, htail k hk]
            · have hsum_sub : ∑ j : Fin n, α' j = (∑ j : Fin n, α j) - 1 := by
                have hsplit : ∑ j : Fin n, α j = ∑ j : Fin n, (α' j + (Pi.single (idx m) 1 : Fin n → ℕ) j) :=
                  Finset.sum_congr rfl fun j _ => by
                    by_cases hjm : j = idx m
                    · subst hjm; simp only [α', Pi.sub_apply, Pi.single_eq_same]; omega
                    · simp only [α', Pi.sub_apply, Pi.single_eq_of_ne hjm, tsub_zero, add_zero]
                simp only [Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at hsplit
                omega
              rw [hsum_sub]; omega
          · rw [ite_false_helper hm]
        have h2 : (if 1 ≤ β (idx m) then Poly.zcoeffParam (Poly.conjPoly (W.f (idx m))) α (β - Pi.single (idx m) 1) γ δ else 0) = 0 := by
          by_cases hm : 1 ≤ β (idx m)
          · rw [ite_true_helper hm, zcoeffParam_conjPoly]
            let β' : Fin n → ℕ := β - Pi.single (idx m) 1
            have h0 : Poly.zcoeffParam (W.f (idx m)) β' α δ γ = 0 := by
              apply hnonzero_lt β' α δ γ _ _ (idx m) (by dsimp [idx]; omega)
              · intro k hk
                have hne : k ≠ idx m := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
                simp [β', Pi.single_eq_of_ne hne, (htail k hk).2, (htail k hk).1]
              · have hsum_sub : ∑ j : Fin n, β' j = (∑ j : Fin n, β j) - 1 := by
                  have hsplit : ∑ j : Fin n, β j = ∑ j : Fin n, (β' j + (Pi.single (idx m) 1 : Fin n → ℕ) j) :=
                    Finset.sum_congr rfl fun j _ => by
                      by_cases hjm : j = idx m
                      · subst hjm; simp only [β', Pi.sub_apply, Pi.single_eq_same]; omega
                      · simp only [β', Pi.sub_apply, Pi.single_eq_of_ne hjm, tsub_zero, add_zero]
                  simp only [Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at hsplit
                  omega
                rw [hsum_sub]; omega
            rw [h0, map_zero]
          · rw [ite_false_helper hm]
        rw [h1, h2, add_zero]
      dsimp [P_norm]
      rw [zcoeffParam_add] at hz0
      rw [zcoeffParam_add, zcoeffParam_add, zcoeffParam_add, zcoeffParam_add,
        zcoeffParam_finset_sum, zcoeffParam_finset_sum]
      simp only [hz0, hf0, hfk, Finset.sum_const_zero, zero_add, add_zero]
    have hH_diag : ∀ j₁ j₂ : Fin p,
        HPoly ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      apply Poly.ext_coeffParam
      intro α β γ δ
      dsimp [HPoly]
      rw [zcoeffParam_hEntryPoly]
      by_cases h0 : α = 0 ∧ β = 0
      · rw [ite_true_helper h0]
        have hidx1 : idxTail ⟨j₁.val, by omega⟩ = idx j₁ := Fin.ext rfl
        have hidx2 : idxTail ⟨j₂.val, by omega⟩ = idx j₂ := Fin.ext rfl
        rw [hidx1, hidx2]
        have hwt1 : wt (oneTwoWeight n).recip (Pi.single (idx j₁) 1) (Pi.single (idx j₂) 1) = 1 := by
          unfold wt
          have hj10 : (idx j₁).val ≠ 0 := by dsimp [idx]; omega
          have hj20 : (idx j₂).val ≠ 0 := by dsimp [idx]; omega
          have h1 : (oneTwoWeight n).recip (idx j₁) = 1 / 2 := oneTwoWeight_recip_pos (idx j₁) hj10
          have h2 : (oneTwoWeight n).recip (idx j₂) = 1 / 2 := oneTwoWeight_recip_pos (idx j₂) hj20
          simp only [add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single (idx j₁), Finset.sum_eq_single (idx j₂)]
          · rw [h1, h2]; simp only [Pi.single_eq_same, Nat.cast_one, one_mul]; norm_num
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        dsimp [Ptilde₀]
        rw [zcoeffParam_truncZwtPoly, ite_true_helper hwt1]
        have hne1 : (Pi.single (idx j₁) 1 : Fin n → ℕ) i₀ = 0 := by
          apply Pi.single_eq_of_ne; intro h; have := congrArg Fin.val h; dsimp [i₀, idx] at this; omega
        have hne2 : (Pi.single (idx j₂) 1 : Fin n → ℕ) i₀ = 0 := by
          apply Pi.single_eq_of_ne; intro h; have := congrArg Fin.val h; dsimp [i₀, idx] at this; omega
        have htail' : ∀ k : Fin n, p + 1 ≤ k.val →
            (Pi.single (idx j₁) 1 : Fin n → ℕ) k = 0 ∧ (Pi.single (idx j₂) 1 : Fin n → ℕ) k = 0 := by
          intro k hk
          have hk1 : k ≠ idx j₁ := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          have hk2 : k ≠ idx j₂ := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          exact ⟨Pi.single_eq_of_ne hk1 1, Pi.single_eq_of_ne hk2 1⟩
        rw [hP_zprime_quad _ _ _ _ hne1 hne2 htail' (by simp), zcoeffParam_finset_sum]
        have hsum_diag : (∑ k : Fin p,
            Poly.zcoeffParam (Poly.zParam (idx k) * Poly.zbarParam (idx k))
              (Pi.single (idx j₁) 1) (Pi.single (idx j₂) 1) γ δ) =
            if j₁ = j₂ ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
          have hterm : ∀ k : Fin p,
              Poly.zcoeffParam (Poly.zParam (idx k) * Poly.zbarParam (idx k))
                (Pi.single (idx j₁) 1) (Pi.single (idx j₂) 1) γ δ =
                if k = j₁ ∧ k = j₂ ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
            intro k
            have h1 : (Poly.zParam (idx k) * Poly.zbarParam (idx k) : Poly (Fin n ⊕ Fin N)) =
                Poly.zParam (idx k) * Poly.zbarParam (idx k) * 1 := (mul_one _).symm
            rw [h1, zcoeffParam_zParam_zbarParam_mul_of_indep (idx k) (idx k)
              (fun α' β' γ' δ' hc => by
                simp only [Poly.zcoeffParam, Poly.zcoeff] at hc
                rw [MvPolynomial.coeff_one] at hc
                by_cases h0' : Poly.biIdx (Sum.elim α' γ') (Sum.elim β' δ') = 0
                · constructor
                  · ext i; simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inl i))) h0'
                  · ext i; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inl i))) h0'
                · simp [Ne.symm h0'] at hc)]
            have h1_coe : Poly.zcoeffParam (1 : Poly (Fin n ⊕ Fin N)) 0 0 γ δ =
                if γ = 0 ∧ δ = 0 then 1 else 0 := by
              simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_one]
              by_cases hγδ : γ = 0 ∧ δ = 0
              · rw [ite_true_helper hγδ, hγδ.1, hγδ.2]
                have hz0 : (0 : (Fin n ⊕ Fin N) ⊕ Fin n ⊕ Fin N →₀ ℕ) =
                    Poly.biIdx (Sum.elim (0 : Fin n → ℕ) 0) (Sum.elim (0 : Fin n → ℕ) 0) := by
                  ext s; rcases s with (a | l) | (a | l) <;> rfl
                rw [ite_true_helper hz0]
              · rw [ite_false_helper hγδ]
                have hnz : Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim (0 : Fin n → ℕ) δ) ≠ 0 := by
                  intro h
                  apply hγδ
                  constructor
                  · ext l; simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inr l))) h
                  · ext l; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inr l))) h
                rw [ite_false_helper (Ne.symm hnz)]
            rw [h1_coe]
            have hik1 : (Pi.single (idx j₁) 1 : Fin n → ℕ) = Pi.single (idx k) 1 ↔ k = j₁ := by
              constructor
              · intro h
                have := congrFun h (idx j₁)
                by_cases hkj : k = j₁
                · exact hkj
                · exfalso
                  have hne : idx j₁ ≠ idx k := fun heq => hkj <| Fin.ext <| by
                    have := congrArg Fin.val heq; dsimp [idx] at this; omega
                  simp [Pi.single_eq_of_ne hne] at this
              · rintro rfl; rfl
            have hik2 : (Pi.single (idx j₂) 1 : Fin n → ℕ) = Pi.single (idx k) 1 ↔ k = j₂ := by
              constructor
              · intro h
                have := congrFun h (idx j₂)
                by_cases hkj : k = j₂
                · exact hkj
                · exfalso
                  have hne : idx j₂ ≠ idx k := fun heq => hkj <| Fin.ext <| by
                    have := congrArg Fin.val heq; dsimp [idx] at this; omega
                  simp [Pi.single_eq_of_ne hne] at this
              · rintro rfl; rfl
            by_cases hkj1 : k = j₁
            · subst hkj1
              by_cases hkj2 : k = j₂
              · subst hkj2; by_cases hγδ : γ = 0 ∧ δ = 0 <;> simp [hγδ]
              · have hne : (Pi.single (idx j₂) 1 : Fin n → ℕ) ≠ Pi.single (idx k) 1 :=
                  mt hik2.mp hkj2
                simp [hkj2, hne]
            · have hne : (Pi.single (idx j₁) 1 : Fin n → ℕ) ≠ Pi.single (idx k) 1 :=
                mt hik1.mp hkj1
              simp [hkj1, hne]
          simp_rw [hterm]
          by_cases h12 : j₁ = j₂ ∧ γ = 0 ∧ δ = 0
          · obtain ⟨rfl, hγ0, hδ0⟩ := h12
            rw [ite_true_helper (P := j₁ = j₁ ∧ γ = 0 ∧ δ = 0) ⟨rfl, hγ0, hδ0⟩, Finset.sum_eq_single j₁]
            · simp [hγ0, hδ0]
            · intro k _ hk; simp [hk]
            · intro hj; exact False.elim (hj (Finset.mem_univ j₁))
          · rw [ite_false_helper h12]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk_ne : ¬(k = j₁ ∧ k = j₂ ∧ γ = 0 ∧ δ = 0) := fun ⟨h1, h2, h3, h4⟩ =>
              h12 ⟨h1.symm.trans h2, h3, h4⟩
            rw [ite_false_helper hk_ne]
        rw [hsum_diag]
        by_cases hj : j₁ = j₂
        · subst hj
          rw [ite_true_helper rfl]
          simp only [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_one]
          have hbi0 : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = 0 ↔ γ = 0 ∧ δ = 0 := by
            rw [h0.1, h0.2]
            constructor
            · intro h
              constructor
              · ext l; simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inr l))) h
              · ext l; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inr l))) h
            · rintro ⟨rfl, rfl⟩
              ext s; rcases s with (a | l) | (a | l) <;> rfl
          by_cases hγδ : γ = 0 ∧ δ = 0
          · simp [hγδ, (hbi0.mpr hγδ).symm]
          · have hne0 : (0 : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) →₀ ℕ) ≠
                Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) :=
              fun h => hγδ (hbi0.mp h.symm)
            simp [hγδ, hne0]
        · simp [hj, Poly.zcoeffParam, Poly.zcoeff]
      · rw [ite_false_helper h0]
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte, Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_one]
          have hne0 : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ≠ 0 := by
            intro h
            apply h0
            constructor
            · ext i; simpa [Poly.biIdx_inl] using congrArg (fun d => d (Sum.inl (Sum.inl i))) h
            · ext i; simpa [Poly.biIdx_inr] using congrArg (fun d => d (Sum.inr (Sum.inl i))) h
          rw [ite_false_helper (Ne.symm hne0)]
        · simp [hj, Poly.zcoeffParam, Poly.zcoeff]
    have hH_val : ∀ θ (j₁ j₂ : Fin p), H θ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ = if j₁ = j₂ then 1 else 0 := by
      intro θ j₁ j₂
      dsimp [H]
      rw [hH_diag j₁ j₂]
      split_ifs <;> simp
    have hq_tail : ∀ α β γ δ, (∀ k : Fin n, p + 1 ≤ k.val → α k = 0 ∧ β k = 0) →
        Poly.zcoeffParam qPoly α β γ δ = 0 := by
      intro α β γ δ htail'
      by_contra hc
      obtain ⟨hα0, hβ0, hα2⟩ := step2.2.2.1 α β γ δ hc
      subst hβ0
      have hwt1 : wt (oneTwoWeight n).recip α 0 = 1 := by
        dsimp [qPoly] at hc
        rw [zcoeffParam_qPartPoly, ite_true_helper ⟨rfl, hα2⟩] at hc
        dsimp [Ptilde₀] at hc
        rw [zcoeffParam_truncZwtPoly] at hc
        by_cases hw : wt (oneTwoWeight n).recip α 0 = 1
        · exact hw
        · simp [hw] at hc
      have hqp : Poly.zcoeffParam qPoly α 0 γ δ = Poly.zcoeffParam P₀ α 0 γ δ := by
        dsimp [qPoly, Ptilde₀]
        rw [zcoeffParam_qPartPoly, ite_true_helper ⟨rfl, hα2⟩,
          zcoeffParam_truncZwtPoly, ite_true_helper hwt1]
      rw [hqp, hP_zprime_quad α 0 γ δ hα0 rfl htail' (by simpa using hα2),
        zcoeffParam_finset_sum] at hc
      have hsum0 : (∑ j : Fin p, Poly.zcoeffParam (Poly.zParam (idx j) * Poly.zbarParam (idx j))
          α 0 γ δ) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [zcoeffParam_zParam_mul, zcoeffParam_zbarParam]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single (idx j) 1 := fun h => by
          have := congrFun h (idx j); simp at this
        simp [hne]
      exact hc hsum0
    exact ⟨hH_diag, hH_val, hq_tail⟩
  -- Step 4: ∂r₁(0, θ) = dz₁, T^{1,0}_0 = {ξ₁ = 0}, Levi matrix of r₁(·, θ) at 0 is H(θ) of rank p,
  -- and H(θ) ≥ 0 from psh of r̃₁.
  have step4 : ∀ θ : Cn N,
      (Matrix.fromBlocks
        (1 : Matrix (Fin p) (Fin p) ℂ)
        (Matrix.of fun (j : Fin p) (k : Fin (n - (p + 1))) =>
          H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩)
        (Matrix.of fun (j : Fin p) (k : Fin (n - (p + 1))) =>
          H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩).conjTranspose
        (Matrix.of fun (k l : Fin (n - (p + 1))) =>
          H θ ⟨p + k.val, by omega⟩ ⟨p + l.val, by omega⟩)).rank = p ∧
      (∀ v : Cn (n - 1), 0 ≤ (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        H θ a b * v a * conj (v b)).re) := by
    intro θ
    let rθ : Cn n → ℝ := (F.slice θ).r i₀
    have hrθ_poly : cplx rθ = Poly.toFn (Poly.slice P₀ θ) := by
      funext z
      rw [Poly.toFn_slice]
      exact congrFun hP₀_fn (z, θ)
    have hdz_rθ : ∀ j : Fin n, dz j (cplx rθ) 0 = if j = i₀ then 1 else 0 := by
      intro j
      rw [hrθ_poly, dz_toFn_zero]
      by_cases hj : j = i₀
      · subst hj
        rw [ite_true_helper rfl]
        have hslice_eq : Poly.zcoeff (Poly.slice P₀ θ) (Pi.single i₀ 1) 0 = 1 := by
          have hPt_slice : Poly.zcoeff (Poly.slice Ptilde₀ θ) (Pi.single i₀ 1) 0 = 1 := by
            have heq := congrArg (fun q => Poly.zcoeff (Poly.slice q θ) (Pi.single i₀ 1) 0) step2.1
            simp only [Poly.slice_add, Poly.slice_zParam, Poly.slice_zbarParam, Poly.zcoeff_add] at heq
            have hzb : Poly.zcoeff (Poly.zbar i₀ : Poly (Fin n)) (Pi.single i₀ 1) 0 = 0 := by
              rw [Poly.zcoeff, Poly.zbar, MvPolynomial.coeff_X]
              have hne : Finsupp.single (Sum.inr i₀ : Fin n ⊕ Fin n) 1 ≠ Poly.biIdx (Pi.single i₀ 1) 0 := by
                intro h
                have := congrArg (fun d => d (Sum.inr i₀)) h
                simp [Poly.biIdx_inr] at this
              simp [hne]
            have hz1 : Poly.zcoeff (Poly.z i₀ : Poly (Fin n)) (Pi.single i₀ 1) 0 = 1 := by
              rw [← dz_toFn_zero]
              have hfn : Poly.toFn (Poly.z i₀ : Poly (Fin n)) = fun w => w i₀ := by
                funext w; simp [Poly.toFn]
              rw [hfn, dz_coord]
              simp
            have hq0 : Poly.zcoeff (Poly.slice qPoly θ) (Pi.single i₀ 1) 0 = 0 := by
              by_contra hne
              obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
              have hdeg := (step2.2.2.1 (Pi.single i₀ 1) 0 γ δ hγδ).2.2
              simp at hdeg
            have hqc0 : Poly.zcoeff (Poly.slice (Poly.conjPoly qPoly) θ) (Pi.single i₀ 1) 0 = 0 := by
              by_contra hne
              obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
              have hc' : Poly.zcoeffParam qPoly 0 (Pi.single i₀ 1) δ γ ≠ 0 := by
                rw [zcoeffParam_conjPoly] at hγδ
                exact fun h => hγδ (by simp [h])
              have h0 := (step2.2.2.1 0 (Pi.single i₀ 1) δ γ hc').2.1
              have := congrFun h0 i₀
              simp at this
            have hsum0 : Poly.zcoeff (Poly.slice (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
                Poly.zParam (idxTail a) * Poly.zbarParam (idxTail b) * HPoly a b) θ)
                (Pi.single i₀ 1) 0 = 0 := by
              by_contra hne
              obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
              rw [zcoeffParam_finset_sum] at hγδ
              obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγδ
              rw [zcoeffParam_finset_sum] at ha
              obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
              rw [zcoeffParam_zParam_zbarParam_mul_of_indep (idxTail a) (idxTail b)
                (fun α' β' γ' δ' h => by
                  dsimp [HPoly] at h; rw [zcoeffParam_hEntryPoly] at h
                  by_cases h0 : α' = 0 ∧ β' = 0
                  · exact h0
                  · simp [h0] at h)] at hb
              by_cases hab : (Pi.single i₀ 1 : Fin n → ℕ) = Pi.single (idxTail a) 1 ∧ (0 : Fin n → ℕ) = Pi.single (idxTail b) 1
              · have := congrFun hab.2 (idxTail b); simp at this
              · simp [hab] at hb
            rw [hz1, hzb, hq0, hqc0, hsum0] at heq
            simpa using heq
          have hwt1 : wt (oneTwoWeight n).recip (Pi.single i₀ 1) 0 = 1 := by
            unfold wt
            rw [Finset.sum_eq_single i₀]
            · simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_one, Nat.cast_zero, add_zero,
                one_mul]
              simp [i₀, oneTwoWeight, wtRecip]
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
          have hslice_eq' := zcoeff_slice_truncZwtPoly (oneTwoWeight n).recip 1 P₀ θ (Pi.single i₀ 1) 0
          rw [ite_true_helper hwt1] at hslice_eq'
          change Poly.zcoeff (Poly.slice Ptilde₀ θ) (Pi.single i₀ 1) 0 =
            Poly.zcoeff (Poly.slice P₀ θ) (Pi.single i₀ 1) 0 at hslice_eq'
          rw [← hslice_eq', hPt_slice]
        exact hslice_eq
      · rw [ite_false_helper hj]
        have hj1 : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h => hj (Fin.ext h)
          omega
        exact hP₀_lin j hj1 θ
    have htan_rθ : ∀ ξ : Cn n, ξ ∈ holTangent rθ 0 ↔ ξ i₀ = 0 := by
      intro ξ
      rw [mem_holTangent, dAt_def]
      simp_rw [hdz_rθ]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    have hdzbar_H : ∀ a b : Fin (n - 1),
        dz (idxTail a) (dzbar (idxTail b) (cplx rθ)) 0 = H θ a b := by
      intro a b
      rw [hrθ_poly, dz_dzbar_toFn_zero]
      have hwt1 : wt (oneTwoWeight n).recip (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) = 1 := by
        unfold wt
        have ha0 : (idxTail a).val ≠ 0 := by dsimp [idxTail]; omega
        have hb0 : (idxTail b).val ≠ 0 := by dsimp [idxTail]; omega
        have h1 : (oneTwoWeight n).recip (idxTail a) = 1 / 2 := oneTwoWeight_recip_pos (idxTail a) ha0
        have h2 : (oneTwoWeight n).recip (idxTail b) = 1 / 2 := oneTwoWeight_recip_pos (idxTail b) hb0
        simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single (idxTail a), Finset.sum_eq_single (idxTail b)]
        · rw [h1, h2]; simp only [Pi.single_eq_same, Nat.cast_one, one_mul]; norm_num
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hslice_eq := zcoeff_slice_truncZwtPoly (oneTwoWeight n).recip 1 P₀ θ
        (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
      rw [ite_true_helper hwt1] at hslice_eq
      change Poly.zcoeff (Poly.slice Ptilde₀ θ) (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) =
        Poly.zcoeff (Poly.slice P₀ θ) (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) at hslice_eq
      rw [← hslice_eq]
      have hPt_slice : Poly.zcoeff (Poly.slice Ptilde₀ θ)
          (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) =
          Poly.toFnParam (HPoly a b) (0, θ) := by
        have hz_slice : Poly.toFn (Poly.slice Ptilde₀ θ) =
            fun z => Poly.toFnParam Ptilde₀ (z, θ) := by
          funext z; rw [Poly.toFn_slice]
        rw [← dz_dzbar_toFn_zero, hz_slice]
        have hpoly_eq : (fun z => Poly.toFnParam Ptilde₀ (z, θ)) =
            Poly.toFn ((Poly.z i₀ + Poly.zbar i₀) +
              (Poly.slice qPoly θ + Poly.conjPoly (Poly.slice qPoly θ)) +
              ∑ a' : Fin (n - 1), ∑ b' : Fin (n - 1),
                MvPolynomial.C (H θ a' b') * (Poly.z (idxTail a') * Poly.zbar (idxTail b'))) := by
          funext z
          rw [step2.2.2.2.2 z θ]
          have h_sum_rhs : Poly.toFn (∑ a' : Fin (n - 1), ∑ b' : Fin (n - 1),
              MvPolynomial.C (H θ a' b') * (Poly.z (idxTail a') * Poly.zbar (idxTail b'))) z =
              ∑ a' : Fin (n - 1), ∑ b' : Fin (n - 1),
                H θ a' b' * z (idxTail a') * conj (z (idxTail b')) := by
            rw [toFn_finset_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [toFn_finset_sum]
            refine Finset.sum_congr rfl fun b' _ => ?_
            simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_z, Poly.zeval_zbar]
            ring
          have hqslice : Poly.zeval (Poly.slice qPoly θ) (fun j => z j) = Poly.toFnParam qPoly (z, θ) :=
            congrFun (Poly.toFn_slice qPoly θ) z
          have h_lhs_p1 : Poly.toFn ((Poly.z i₀ + Poly.zbar i₀) +
              (Poly.slice qPoly θ + Poly.conjPoly (Poly.slice qPoly θ))) z =
              ((2 * (z i₀).re + 2 * (Poly.toFnParam qPoly (z, θ)).re : ℝ) : ℂ) := by
            simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar,
              Poly.zeval_conjPoly, hqslice,
              add_conj_eq_two_re (z i₀), add_conj_eq_two_re (Poly.toFnParam qPoly (z, θ))]
            push_cast; ring
          change _ = Poly.toFn (_ + _) z
          rw [show ∀ p₁ p₂ : Poly (Fin n), Poly.toFn (p₁ + p₂) z = Poly.toFn p₁ z + Poly.toFn p₂ z
            from fun p₁ p₂ => Poly.zeval_add p₁ p₂ _, h_lhs_p1, h_sum_rhs]
        rw [hpoly_eq, dz_dzbar_toFn_zero]
        have hq_hol_slice : (Poly.slice qPoly θ).IsHolomorphic := by
          intro α' β' hc'
          obtain ⟨γ', δ', hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc'
          exact (step2.2.2.1 α' β' γ' δ' hγδ).2.1
        have hq_z0 : Poly.zcoeff (Poly.slice qPoly θ) (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) = 0 := by
          by_contra hc
          have hb0 := hq_hol_slice _ _ hc
          have := congrFun hb0 (idxTail b)
          simp at this
        have hqc_z0 : Poly.zcoeff (Poly.conjPoly (Poly.slice qPoly θ))
            (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) = 0 := by
          by_contra hc
          rw [Poly.zcoeff_conjPoly] at hc
          have ha0 := hq_hol_slice (Pi.single (idxTail b) 1) (Pi.single (idxTail a) 1)
            (fun h => hc (by simp [h]))
          have := congrFun ha0 (idxTail a)
          simp at this
        have hz0 : Poly.zcoeff (Poly.z i₀ + Poly.zbar i₀ : Poly (Fin n))
            (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) = 0 := by
          rw [← dz_dzbar_toFn_zero]
          have hfn : Poly.toFn (Poly.z i₀ + Poly.zbar i₀ : Poly (Fin n)) =
              fun w => w i₀ + conj (w i₀) := by
            funext w; simp [Poly.toFn]
          have hdzb : dzbar (idxTail b) (fun w : Cn n => w i₀ + conj (w i₀)) = 0 := by
            funext w
            have hconst : Poly.toFn (Poly.z i₀ + Poly.zbar i₀ : Poly (Fin n)) =
                fun u => u i₀ + conj (u i₀) := hfn
            rw [← hconst, Poly.dzbar_toFn]
            have hpd : MvPolynomial.pderiv (Sum.inr (idxTail b)) (Poly.z i₀ + Poly.zbar i₀ : Poly (Fin n)) = 0 := by
              have hne : (idxTail b) ≠ i₀ := fun h => by
                have := congrArg Fin.val h; dsimp [idxTail, i₀] at this; omega
              simp [Poly.z, Poly.zbar, hne]
            rw [hpd]
            simp [Poly.toFn, Poly.zeval]
          rw [hfn, hdzb]
          simp [dz, dzDir]
        rw [Poly.zcoeff_add, Poly.zcoeff_add, Poly.zcoeff_add (Poly.slice qPoly θ),
          hz0, hq_z0, hqc_z0, add_zero, zero_add, zero_add]
        simp only [Poly.zcoeff, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
        · have hz_mono : (MvPolynomial.C (H θ a b) * (Poly.z (idxTail a) * Poly.zbar (idxTail b))).coeff
              (Poly.biIdx (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)) = H θ a b := by
            have heq : Poly.z (idxTail a) * Poly.zbar (idxTail b) =
                Poly.zmono (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) := by
              apply Poly.toFn_injective
              funext z
              simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar, Poly.zeval_mono]
              rw [Finset.prod_eq_single (idxTail a), Finset.prod_eq_single (idxTail b)]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro hb'; exact False.elim (hb' (Finset.mem_univ _))
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro ha'; exact False.elim (ha' (Finset.mem_univ _))
            rw [heq, MvPolynomial.coeff_C_mul]
            have h1 := Poly.zcoeff_zmono (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
              (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
            unfold Poly.zcoeff at h1
            rw [h1]
            simp
          exact hz_mono
        · intro b' _ hb'
          have heq : Poly.z (idxTail a) * Poly.zbar (idxTail b') =
              Poly.zmono (Pi.single (idxTail a) 1) (Pi.single (idxTail b') 1) := by
            apply Poly.toFn_injective
            funext z
            simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar, Poly.zeval_mono]
            rw [Finset.prod_eq_single (idxTail a), Finset.prod_eq_single (idxTail b')]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hb''; exact False.elim (hb'' (Finset.mem_univ _))
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro ha''; exact False.elim (ha'' (Finset.mem_univ _))
          rw [heq, MvPolynomial.coeff_C_mul]
          have h1 := Poly.zcoeff_zmono (Pi.single (idxTail a) 1) (Pi.single (idxTail b') 1)
            (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
          unfold Poly.zcoeff at h1
          rw [h1]
          have hne : Pi.single (idxTail b') 1 ≠ (Pi.single (idxTail b) 1 : Fin n → ℕ) := by
            intro h
            have := congrFun h (idxTail b')
            have hne_idx : idxTail b' ≠ idxTail b := fun h' => hb' <| Fin.ext <| by
              have := congrArg Fin.val h'; dsimp [idxTail] at this; omega
            simp [Pi.single_eq_of_ne hne_idx] at this
          simp [hne]
        · intro hb'; exact False.elim (hb' (Finset.mem_univ b))
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => ?_
          have heq : Poly.z (idxTail a') * Poly.zbar (idxTail b') =
              Poly.zmono (Pi.single (idxTail a') 1) (Pi.single (idxTail b') 1) := by
            apply Poly.toFn_injective
            funext z
            simp only [Poly.toFn, Poly.zeval_mul, Poly.zeval_z, Poly.zeval_zbar, Poly.zeval_mono]
            rw [Finset.prod_eq_single (idxTail a'), Finset.prod_eq_single (idxTail b')]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hb''; exact False.elim (hb'' (Finset.mem_univ _))
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro ha''; exact False.elim (ha'' (Finset.mem_univ _))
          rw [heq, MvPolynomial.coeff_C_mul]
          have h1 := Poly.zcoeff_zmono (Pi.single (idxTail a') 1) (Pi.single (idxTail b') 1)
            (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
          unfold Poly.zcoeff at h1
          rw [h1]
          have hne : Pi.single (idxTail a') 1 ≠ (Pi.single (idxTail a) 1 : Fin n → ℕ) := by
            intro h
            have := congrFun h (idxTail a')
            have hne_idx : idxTail a' ≠ idxTail a := fun h' => ha' <| Fin.ext <| by
              have := congrArg Fin.val h'; dsimp [idxTail] at this; omega
            simp [Pi.single_eq_of_ne hne_idx] at this
          simp [hne]
        · intro ha'; exact False.elim (ha' (Finset.mem_univ a))
      exact hPt_slice
    let r_dim : ℕ := n - (p + 1)
    let splitIdx : Fin p ⊕ Fin r_dim → Fin (n - 1) :=
      Sum.elim (fun j => ⟨j.val, by omega⟩) (fun k => ⟨p + k.val, by omega⟩)
    let e_tan : holTangent rθ 0 ≃ₗ[ℂ] (Fin p ⊕ Fin r_dim → ℂ) :=
      { toFun := fun ξ s => ξ.1 (idxTail (splitIdx s))
        invFun := fun v =>
          ⟨Cn.mk fun m =>
            if hm0 : m.val = 0 then 0
            else if hmp : m.val ≤ p then v (Sum.inl ⟨m.val - 1, by omega⟩)
            else v (Sum.inr ⟨m.val - (p + 1), by omega⟩),
          (htan_rθ _).mpr (by simp [i₀])⟩
        left_inv := fun ξ => by
          apply Subtype.ext; apply Cn.ext; intro m
          change (if hm0 : m.val = 0 then 0
            else if hmp : m.val ≤ p then ξ.1 (idxTail (splitIdx (Sum.inl ⟨m.val - 1, by omega⟩)))
            else ξ.1 (idxTail (splitIdx (Sum.inr ⟨m.val - (p + 1), by omega⟩)))) = ξ.1 m
          by_cases hm0 : m.val = 0
          · simp only [hm0, ↓reduceDIte]
            have hmi : m = i₀ := Fin.ext hm0
            rw [hmi, (htan_rθ ξ.1).mp ξ.2]
          · simp only [hm0, ↓reduceDIte]
            by_cases hmp : m.val ≤ p
            · simp only [hmp, ↓reduceDIte]
              exact congrArg ξ.1 (Fin.ext (by dsimp [idxTail, splitIdx]; omega))
            · simp only [hmp, ↓reduceDIte]
              exact congrArg ξ.1 (Fin.ext (by dsimp [idxTail, splitIdx]; omega))
        right_inv := fun v => by
          funext s
          cases s with
          | inl j =>
            have h1 : (idxTail (splitIdx (Sum.inl j))).val ≠ 0 := by
              dsimp [idxTail, splitIdx]; omega
            have h2 : (idxTail (splitIdx (Sum.inl j))).val ≤ p := by
              dsimp [idxTail, splitIdx]; omega
            dsimp only
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg v (congrArg Sum.inl (Fin.ext (by dsimp [idxTail, splitIdx])))
          | inr k =>
            have h1 : (idxTail (splitIdx (Sum.inr k))).val ≠ 0 := by
              dsimp [idxTail, splitIdx]; omega
            have h2 : ¬ (idxTail (splitIdx (Sum.inr k))).val ≤ p := by
              dsimp [idxTail, splitIdx]; omega
            dsimp only
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg v (congrArg Sum.inr (Fin.ext (by dsimp [idxTail, splitIdx]; omega)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let b_pr : Module.Basis (Fin p ⊕ Fin r_dim) ℂ (holTangent rθ 0) :=
      (Pi.basisFun ℂ (Fin p ⊕ Fin r_dim)).map e_tan.symm
    let b_emp : Module.Basis ((Fin p ⊕ Fin r_dim) ⊕ Empty) ℂ (holTangent rθ 0) :=
      b_pr.reindex (Equiv.sumEmpty (Fin p ⊕ Fin r_dim) Empty).symm
    have hb_apply : ∀ s : Fin p ⊕ Fin r_dim, (b_emp (Sum.inl s)).1 = Cn.e (idxTail (splitIdx s)) := by
      intro s
      have hbs : b_emp (Sum.inl s) = e_tan.symm (Pi.single s 1) := by
        simp [b_emp, b_pr, Pi.basisFun_apply]
      rw [hbs]
      apply Cn.ext; intro m
      rw [Cn.e_apply]
      have h_inv : (e_tan.symm (Pi.single s 1)).1 m =
          if hm0 : m.val = 0 then 0
          else if hmp : m.val ≤ p then (Pi.single s 1 : Fin p ⊕ Fin r_dim → ℂ) (Sum.inl ⟨m.val - 1, by omega⟩)
          else (Pi.single s 1 : Fin p ⊕ Fin r_dim → ℂ) (Sum.inr ⟨m.val - (p + 1), by omega⟩) := rfl
      rw [h_inv]
      by_cases hm0 : m.val = 0
      · have hne : m ≠ idxTail (splitIdx s) := fun h => by
          have := congrArg Fin.val h; cases s <;> dsimp [idxTail, splitIdx] at this <;> omega
        simp [hm0, hne]
      · simp only [hm0, ↓reduceDIte]
        by_cases hmp : m.val ≤ p
        · simp only [hmp, ↓reduceDIte]
          cases s with
          | inl j =>
            by_cases hmj : m.val - 1 = j.val
            · have hm_eq : m = idxTail (splitIdx (Sum.inl j)) := Fin.ext (by dsimp [idxTail, splitIdx]; omega)
              have hj_eq : (⟨m.val - 1, by omega⟩ : Fin p) = j := Fin.ext hmj
              rw [hj_eq, Pi.single_eq_same, ite_true_helper hm_eq]
            · have hm_ne : m ≠ idxTail (splitIdx (Sum.inl j)) := fun h => hmj <| by
                have := congrArg Fin.val h; dsimp [idxTail, splitIdx] at this; omega
              have hj_ne : (⟨m.val - 1, by omega⟩ : Fin p) ≠ j := fun h => hmj (congrArg Fin.val h)
              rw [Pi.single_eq_of_ne (Sum.inl_injective.ne hj_ne), ite_false_helper hm_ne]
          | inr k =>
            have hm_ne : m ≠ idxTail (splitIdx (Sum.inr k)) := fun h => by
              have := congrArg Fin.val h; dsimp [idxTail, splitIdx] at this; omega
            rw [Pi.single_eq_of_ne (by simp), ite_false_helper hm_ne]
        · simp only [hmp, ↓reduceDIte]
          cases s with
          | inl j =>
            have hm_ne : m ≠ idxTail (splitIdx (Sum.inl j)) := fun h => by
              have := congrArg Fin.val h; dsimp [idxTail, splitIdx] at this; omega
            rw [Pi.single_eq_of_ne (by simp), ite_false_helper hm_ne]
          | inr k =>
            by_cases hmk : m.val - (p + 1) = k.val
            · have hm_eq : m = idxTail (splitIdx (Sum.inr k)) := Fin.ext (by dsimp [idxTail, splitIdx]; omega)
              have hk_eq : (⟨m.val - (p + 1), by omega⟩ : Fin r_dim) = k := Fin.ext hmk
              rw [hk_eq, Pi.single_eq_same, ite_true_helper hm_eq]
            · have hm_ne : m ≠ idxTail (splitIdx (Sum.inr k)) := fun h => hmk <| by
                have := congrArg Fin.val h; dsimp [idxTail, splitIdx] at this; omega
              have hk_ne : (⟨m.val - (p + 1), by omega⟩ : Fin r_dim) ≠ k := fun h => hmk (congrArg Fin.val h)
              rw [Pi.single_eq_of_ne (Sum.inr_injective.ne hk_ne), ite_false_helper hm_ne]
    let X : Matrix (Fin p) (Fin r_dim) ℂ := Matrix.of fun j k =>
      H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩
    let Y : Matrix (Fin r_dim) (Fin r_dim) ℂ := Matrix.of fun k l =>
      H θ ⟨p + k.val, by omega⟩ ⟨p + l.val, by omega⟩
    let M : Matrix (Fin p ⊕ Fin r_dim) (Fin p ⊕ Fin r_dim) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X X.conjTranspose Y
    have hrθ_c2 : ContDiffAt ℝ 2 (cplx rθ) 0 :=
      ((F.slice θ).r1_def.smooth.cplx.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le (by simp)
    let h_form := leviHermitianForm rθ 0 hrθ_c2
    have hmat_eq : Matrix.of (fun s t : (Fin p ⊕ Fin r_dim) ⊕ Empty =>
        h_form (b_emp s) (b_emp t)) = Matrix.fromBlocks M 0 0 0 := by
      ext s t
      rcases s with s | e
      · rcases t with t | e
        · change LeviForm rθ 0 (b_emp (Sum.inl s)).1 (b_emp (Sum.inl t)).1 = M s t
          rw [hb_apply s, hb_apply t]
          have hlev_e : LeviForm rθ 0 (Cn.e (idxTail (splitIdx s))) (Cn.e (idxTail (splitIdx t))) =
              H θ (splitIdx s) (splitIdx t) := by
            rw [LeviForm_def]
            rw [Finset.sum_eq_single (idxTail (splitIdx s))]
            · rw [Finset.sum_eq_single (idxTail (splitIdx t))]
              · simp [hdzbar_H]
              · intro m _ hm; simp [hm]
              · intro ht'; exact False.elim (ht' (Finset.mem_univ _))
            · intro m _ hm
              refine Finset.sum_eq_zero fun m' _ => ?_
              simp [hm]
            · intro hs'; exact False.elim (hs' (Finset.mem_univ _))
          rw [hlev_e]
          cases s with
          | inl j₁ =>
            cases t with
            | inl j₂ =>
              simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, splitIdx, Sum.elim_inl]
              rw [step3.2.1 θ j₁ j₂]
            | inr k =>
              rfl
          | inr k =>
            cases t with
            | inl j =>
              simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
                X, Matrix.of_apply, Complex.star_def, splitIdx, Sum.elim_inl, Sum.elim_inr]
              have hh := congrArg (fun A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ =>
                A ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩) (step2.2.2.2.1 θ).eq
              simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh.symm
            | inr l => rfl
        · exact Empty.elim e
      · exact Empty.elim e
    have hrank_eq : M.rank = p := by
      have h1 := Catlin.Cited.hermitian_c h_form b_emp M hmat_eq
      rw [← leviRank_eq_hermitian_rank hrθ_c2, (F.slice θ).rank_eq] at h1
      exact h1.symm
    have hpos_H : ∀ v : Cn (n - 1), 0 ≤ (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        H θ a b * v a * conj (v b)).re := by
      intro v
      let w : Cn n := Cn.mk fun m =>
        if hm0 : m.val = 0 then 0 else v ⟨m.val - 1, by omega⟩
      have hpsh_θ : IsPshOn Set.univ (paramSlice rtilde θ) := step1.2.2.2.slice θ
      have hnonneg := hpsh_θ.2 0 (Set.mem_univ 0) w
      have hlev_eq : LeviForm (paramSlice rtilde θ) 0 w w =
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), H θ a b * v a * conj (v b) := by
        have hslice_rt : cplx (paramSlice rtilde θ) = Poly.toFn (Poly.slice Ptilde₀ θ) := by
          funext z; rw [Poly.toFn_slice, paramSlice_apply, ← hrtilde_cplx]
        have hdzbar_rt : ∀ a b : Fin (n - 1),
            dz (idxTail a) (dzbar (idxTail b) (cplx (paramSlice rtilde θ))) 0 = H θ a b := by
          intro a b
          have hdz_slice : dz (idxTail a) (dzbar (idxTail b) (cplx rθ)) 0 =
              dz (idxTail a) (dzbar (idxTail b) (cplx (paramSlice rtilde θ))) 0 := by
            rw [hrθ_poly, hslice_rt, dz_dzbar_toFn_zero, dz_dzbar_toFn_zero]
            have hwt1 : wt (oneTwoWeight n).recip (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1) = 1 := by
              unfold wt
              have ha0 : (idxTail a).val ≠ 0 := by dsimp [idxTail]; omega
              have hb0 : (idxTail b).val ≠ 0 := by dsimp [idxTail]; omega
              have h1 : (oneTwoWeight n).recip (idxTail a) = 1 / 2 := oneTwoWeight_recip_pos (idxTail a) ha0
              have h2 : (oneTwoWeight n).recip (idxTail b) = 1 / 2 := oneTwoWeight_recip_pos (idxTail b) hb0
              simp only [add_mul, Finset.sum_add_distrib]
              rw [Finset.sum_eq_single (idxTail a), Finset.sum_eq_single (idxTail b)]
              · rw [h1, h2]; simp only [Pi.single_eq_same, Nat.cast_one, one_mul]; norm_num
              · intro m _ hm; simp [Pi.single_eq_of_ne hm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
              · intro m _ hm; simp [Pi.single_eq_of_ne hm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            have hse := zcoeff_slice_truncZwtPoly (oneTwoWeight n).recip 1 P₀ θ
              (Pi.single (idxTail a) 1) (Pi.single (idxTail b) 1)
            rw [ite_true_helper hwt1] at hse
            exact hse.symm
          rw [← hdz_slice, hdzbar_H a b]
        rw [LeviForm_def]
        have hw0 : w i₀ = 0 := by simp [w, i₀]
        have hsum_drop : ∀ g : Fin n → ℂ, g i₀ = 0 →
            ∑ m : Fin n, g m = ∑ a : Fin (n - 1), g (idxTail a) := by
          intro g hg0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hg0, zero_add]
          refine Finset.sum_bij (fun m hm => ⟨m.val - 1, by
            have hne : m.val ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
            omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro m₁ hm₁ m₂ hm₂ h
            have h1 : m₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hm₁).1 (Fin.ext h0)
            have h2 : m₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hm₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega)
          · intro a _
            refine ⟨idxTail a, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp [idxTail, i₀] at this; omega, Finset.mem_univ _⟩, ?_⟩
            exact Fin.ext rfl
          · intro m hm
            have h1 : m.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hm).1 (Fin.ext h0)
            exact congrArg g (Fin.ext (by dsimp [idxTail]; omega))
        rw [hsum_drop _ (by simp [hw0])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsum_drop _ (by simp [hw0])]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hwa : w (idxTail a) = v a := by
          have ha1 : (idxTail a).val ≠ 0 := by dsimp [idxTail]; omega
          dsimp [w]
          exact congrArg v (Fin.ext rfl)
        have hwb : w (idxTail b) = v b := by
          have hb1 : (idxTail b).val ≠ 0 := by dsimp [idxTail]; omega
          dsimp [w]
          exact congrArg v (Fin.ext rfl)
        rw [hdzbar_rt a b, hwa, hwb]
      rw [hlev_eq] at hnonneg
      exact hnonneg
    exact ⟨hrank_eq, hpos_H⟩
  -- Step 5: Schur complement yields ∑_{a,b} H_{ab} z_a z̄_b = ∑_{j=2}^{p+1} |z_j + ∑_{k ≥ p+2} b_{jk}(θ) z_k|²
  -- with b_{jk} := conj(H_{jk}) ∈ ℋ(1/2 - 1/λ_k; Λ*) without constant term.
  let r_dim : ℕ := n - (p + 1)
  let bPoly : Fin p → Fin r_dim → Poly (Fin n ⊕ Fin N) := fun j k =>
    Poly.conjPoly (HPoly ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩)
  have step5 :
      (∀ (j : Fin p) (k : Fin r_dim),
        bPoly j k ∈ Ls₀.hclass N (1 / 2 - Ls₀.recip ⟨p + 1 + k.val, by omega⟩) ∧
        (∀ α β γ δ, Poly.zcoeffParam (bPoly j k) α β γ δ ≠ 0 → α = 0 ∧ β = 0) ∧
        Poly.zcoeffParam (bPoly j k) 0 0 0 0 = 0 ∧
        0 < 1 / 2 - Ls₀.recip ⟨p + 1 + k.val, by omega⟩) ∧
      (∀ (θ : Cn N) (z : Cn n),
        (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          H θ a b * z (idxTail a) * conj (z (idxTail b))) =
          ((∑ j : Fin p, ‖z (idx j) + ∑ k : Fin r_dim,
            Poly.toFnParam (bPoly j k) (0, θ) * z ⟨p + 1 + k.val, by omega⟩‖ ^ 2 : ℝ) : ℂ)) := by
    have hb_mem : ∀ (j : Fin p) (k : Fin r_dim),
        bPoly j k ∈ Ls₀.hclass N (1 / 2 - Ls₀.recip ⟨p + 1 + k.val, by omega⟩) ∧
        (∀ α β γ δ, Poly.zcoeffParam (bPoly j k) α β γ δ ≠ 0 → α = 0 ∧ β = 0) ∧
        Poly.zcoeffParam (bPoly j k) 0 0 0 0 = 0 ∧
        0 < 1 / 2 - Ls₀.recip ⟨p + 1 + k.val, by omega⟩ := by
      intro j k
      let j' : Fin n := idx j
      let k' : Fin n := ⟨p + 1 + k.val, by omega⟩
      have hj'1 : 1 ≤ j'.val := by dsimp [j', idx]; omega
      have hj'p : j'.val ≤ p := by dsimp [j', idx]; omega
      have hk'p : p + 1 ≤ k'.val := by dsimp [k']; omega
      have hrec_j : Ls₀.recip j' = 1 / 2 := by
        rw [hLs₀_recip, Weight.recip_apply, hstd.hasBaseWeights.2 j' hj'1 hj'p]
        simp [wtRecip]
      have hrec_k_le : Ls₀.recip k' ≤ 1 / 3 := by
        rw [hLs₀_recip]
        simpa [one_div] using hstd.recip_le_third hk'p
      have hpos_t : 0 < 1 / 2 - Ls₀.recip k' := by linarith
      have hH_hom : HPoly ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ ∈
          Ls₀.hclass N (1 / 2 - Ls₀.recip k') := by
        rw [ParamWeight.hclass, mem_HclassParam_iff]
        intro α β γ δ hc
        dsimp [HPoly] at hc
        rw [zcoeffParam_hEntryPoly] at hc
        by_cases h0 : α = 0 ∧ β = 0
        · rw [ite_true_helper h0] at hc
          have hwt := (mem_HclassParam_iff _ _ _ _).mp step1.2.1 (Pi.single (idxTail ⟨j.val, by omega⟩) 1)
            (Pi.single (idxTail ⟨p + k.val, by omega⟩) 1) γ δ hc
          have h1 : idxTail ⟨j.val, by omega⟩ = j' := Fin.ext rfl
          have h2 : idxTail ⟨p + k.val, by omega⟩ = k' := Fin.ext (by dsimp [idxTail, k']; omega)
          rw [h1, h2] at hwt
          rw [h0.1, h0.2]
          simp only [wtParam_eq, wt_zero, zero_add] at hwt ⊢
          have hsum_z : wt Ls₀.recip (Pi.single j' 1) (Pi.single k' 1) =
              Ls₀.recip j' + Ls₀.recip k' := by
            unfold wt
            have hne : j' ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [j', idx, k'] at this; omega
            simp only [add_mul, Finset.sum_add_distrib]
            rw [Finset.sum_eq_single j', Finset.sum_eq_single k']
            · simp
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [hsum_z, hrec_j] at hwt
          linarith
        · simp [h0] at hc
      have hb_hom : bPoly j k ∈ Ls₀.hclass N (1 / 2 - Ls₀.recip k') :=
        (monomialCalculus Ls₀ (HPoly ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩) 0
          (1 / 2 - Ls₀.recip k') 0).2.1 hH_hom
      have hb_indep : ∀ α β γ δ, Poly.zcoeffParam (bPoly j k) α β γ δ ≠ 0 → α = 0 ∧ β = 0 := by
        intro α β γ δ hc
        dsimp [bPoly] at hc
        rw [zcoeffParam_conjPoly] at hc
        dsimp [HPoly] at hc
        rw [zcoeffParam_hEntryPoly] at hc
        by_cases h0 : β = 0 ∧ α = 0
        · exact ⟨h0.2, h0.1⟩
        · simp [h0] at hc
      have hb_const : Poly.zcoeffParam (bPoly j k) 0 0 0 0 = 0 :=
        (monomialCalculus Ls₀ (bPoly j k) 0 (1 / 2 - Ls₀.recip k') 0).2.2.2.1.2.2 hpos_t
          (bPoly j k) hb_hom
      exact ⟨hb_hom, hb_indep, hb_const, hpos_t⟩
    refine ⟨hb_mem, fun θ z => ?_⟩
    let X : Matrix (Fin p) (Fin r_dim) ℂ := Matrix.of fun j k =>
      H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩
    let Y : Matrix (Fin r_dim) (Fin r_dim) ℂ := Matrix.of fun k l =>
      H θ ⟨p + k.val, by omega⟩ ⟨p + l.val, by omega⟩
    have hY_herm : Y.IsHermitian := by
      ext k l
      have hh := congrArg (fun A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ =>
        A ⟨p + k.val, by omega⟩ ⟨p + l.val, by omega⟩) (step2.2.2.2.1 θ).eq
      simpa [Y, Matrix.conjTranspose_apply, Complex.star_def] using hh
    let z' : Cn p := Cn.mk fun j => z (idx j)
    let z'' : Cn r_dim := Cn.mk fun k => z ⟨p + 1 + k.val, by omega⟩
    have hsplit_eq : ∀ (f : Fin (n - 1) → ℂ),
        (∑ a : Fin (n - 1), f a) =
          (∑ j : Fin p, f ⟨j.val, by omega⟩) + (∑ k : Fin r_dim, f ⟨p + k.val, by omega⟩) := by
      intro f
      let e : Fin p ⊕ Fin r_dim ≃ Fin (n - 1) :=
        finSumFinEquiv.trans (finCongr (show p + r_dim = n - 1 by dsimp [r_dim]; omega))
      have h1 : (∑ x : Fin p ⊕ Fin r_dim, f (e x)) = ∑ a : Fin (n - 1), f a :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [← h1, Fintype.sum_sum_type]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [e])))
        (Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (by simp [e])))
    have hschur := schurRank X Y hY_herm (fun w' w'' => by
      let v : Cn (n - 1) := Cn.mk fun a =>
        if ha : a.val < p then w' ⟨a.val, ha⟩ else w'' ⟨a.val - p, by omega⟩
      have hv_nonneg := (step4 θ).2 v
      have hquad_eq :
          ((∑ j : Fin p, ‖w' j‖ ^ 2 +
            2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k)).re : ℝ) : ℂ) +
          ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * w'' k * conj (w'' l) =
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), H θ a b * v a * conj (v b) := by
        rw [hsplit_eq]
        simp_rw [hsplit_eq]
        have hva : ∀ j : Fin p, v ⟨j.val, by omega⟩ = w' j := fun j => by
          simp [v, j.isLt]
        have hvb : ∀ k : Fin r_dim, v ⟨p + k.val, by omega⟩ = w'' k := fun k => by
          have hnot : ¬ (p + k.val < p) := by omega
          dsimp only [v]
          simp only [hnot, ↓reduceDIte]
          exact congrArg w'' (Fin.ext (by dsimp; omega))
        simp_rw [hva, hvb]
        have hpp : (∑ j₁ : Fin p, ∑ j₂ : Fin p, H θ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ *
            w' j₁ * conj (w' j₂)) = ((∑ j : Fin p, ‖w' j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single j₁]
          · rw [step3.2.1 θ j₁ j₁, ite_true_helper rfl, one_mul, mul_conj_eq_norm_sq]
          · intro j₂ _ hj₂
            rw [step3.2.1 θ j₁ j₂, ite_false_helper hj₂.symm]
            simp
          · intro hj₁; exact False.elim (hj₁ (Finset.mem_univ j₁))
        have hpr : (∑ j : Fin p, ∑ k : Fin r_dim,
            H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ * w' j * conj (w'' k)) +
            (∑ k : Fin r_dim, ∑ j : Fin p,
              H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ * w'' k * conj (w' j)) =
            ((2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k)).re : ℝ) : ℂ) := by
          have h1 : (∑ j : Fin p, ∑ k : Fin r_dim,
              H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ * w' j * conj (w'' k)) =
              ∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k) := rfl
          have h2 : (∑ k : Fin r_dim, ∑ j : Fin p,
              H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ * w'' k * conj (w' j)) =
              conj (∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k)) := by
            rw [Finset.sum_comm]
            simp only [map_sum, map_mul, Complex.conj_conj]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            have hh := congrArg (fun A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ =>
              A ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩) (step2.2.2.2.1 θ).eq
            have hHkj : H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ = conj (X j k) := by
              simpa [X, Matrix.conjTranspose_apply, Complex.star_def] using hh.symm
            rw [hHkj]
            ring
          rw [h1, h2, add_conj_eq_two_re]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        calc
          ((∑ j : Fin p, ‖w' j‖ ^ 2 +
              2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k)).re : ℝ) : ℂ) +
            ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * w'' k * conj (w'' l)
              = ((∑ j : Fin p, ‖w' j‖ ^ 2 : ℝ) : ℂ) +
                ((2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * w' j * conj (w'' k)).re : ℝ) : ℂ) +
                ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * w'' k * conj (w'' l) := by push_cast; ring
          _ = (∑ j₁ : Fin p, ∑ j₂ : Fin p, H θ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ *
                w' j₁ * conj (w' j₂)) +
              ((∑ j : Fin p, ∑ k : Fin r_dim,
                  H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ * w' j * conj (w'' k)) +
                (∑ k : Fin r_dim, ∑ j : Fin p,
                  H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ * w'' k * conj (w' j))) +
              ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * w'' k * conj (w'' l) := by
                rw [hpp, hpr]
          _ = _ := by dsimp only [Y]; simp only [Matrix.of_apply]; ring
      dsimp only
      rw [hquad_eq]
      exact hv_nonneg) (step4 θ).1
    have hsum_eq : (∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        H θ a b * z (idxTail a) * conj (z (idxTail b))) =
        ((∑ j : Fin p, ‖z' j‖ ^ 2 +
          2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * z' j * conj (z'' k)).re : ℝ) : ℂ) +
        ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * z'' k * conj (z'' l) := by
      rw [hsplit_eq]
      simp_rw [hsplit_eq]
      have hidx_j : ∀ j : Fin p, idxTail ⟨j.val, by omega⟩ = idx j := fun _ => Fin.ext rfl
      have hidx_k : ∀ k : Fin r_dim, idxTail ⟨p + k.val, by omega⟩ = ⟨p + 1 + k.val, by omega⟩ :=
        fun k => Fin.ext (by dsimp [idxTail]; omega)
      simp_rw [hidx_j, hidx_k]
      have hpp : (∑ j₁ : Fin p, ∑ j₂ : Fin p, H θ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ *
          z (idx j₁) * conj (z (idx j₂))) = ((∑ j : Fin p, ‖z' j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · rw [step3.2.1 θ j₁ j₁, ite_true_helper rfl, one_mul, mul_conj_eq_norm_sq]
        · intro j₂ _ hj₂; rw [step3.2.1 θ j₁ j₂, ite_false_helper hj₂.symm]; simp
        · intro hj₁; exact False.elim (hj₁ (Finset.mem_univ j₁))
      have hpr : (∑ j : Fin p, ∑ k : Fin r_dim,
          H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ * z (idx j) *
            conj (z ⟨p + 1 + k.val, by omega⟩)) +
          (∑ k : Fin r_dim, ∑ j : Fin p,
            H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ * z ⟨p + 1 + k.val, by omega⟩ *
              conj (z (idx j))) =
          ((2 * (∑ j : Fin p, ∑ k : Fin r_dim, X j k * z' j * conj (z'' k)).re : ℝ) : ℂ) := by
        have h1 : (∑ j : Fin p, ∑ k : Fin r_dim,
            H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ * z (idx j) *
              conj (z ⟨p + 1 + k.val, by omega⟩)) =
            ∑ j : Fin p, ∑ k : Fin r_dim, X j k * z' j * conj (z'' k) := rfl
        have h2 : (∑ k : Fin r_dim, ∑ j : Fin p,
            H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ * z ⟨p + 1 + k.val, by omega⟩ *
              conj (z (idx j))) =
            conj (∑ j : Fin p, ∑ k : Fin r_dim, X j k * z' j * conj (z'' k)) := by
          rw [Finset.sum_comm]
          simp only [map_sum, map_mul, Complex.conj_conj]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hh := congrArg (fun A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ =>
            A ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩) (step2.2.2.2.1 θ).eq
          have hHkj : H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ = conj (X j k) := by
            simpa [X, Matrix.conjTranspose_apply, Complex.star_def] using hh.symm
          rw [hHkj]
          change conj (X j k) * z'' k * conj (z' j) = conj (X j k) * conj (z' j) * z'' k
          ring
        rw [h1, h2, add_conj_eq_two_re]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpp]
      have hY : (∑ k : Fin r_dim, ∑ l : Fin r_dim,
          H θ ⟨p + k.val, by omega⟩ ⟨p + l.val, by omega⟩ * z ⟨p + 1 + k.val, by omega⟩ *
            conj (z ⟨p + 1 + l.val, by omega⟩)) =
          ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * z'' k * conj (z'' l) := rfl
      rw [hY]
      calc
        ((∑ j : Fin p, ‖z' j‖ ^ 2 : ℝ) : ℂ) +
            (∑ j : Fin p, ∑ k : Fin r_dim, H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ *
              z (idx j) * conj (z ⟨p + 1 + k.val, by omega⟩)) +
            ((∑ k : Fin r_dim, ∑ j : Fin p, H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ *
              z ⟨p + 1 + k.val, by omega⟩ * conj (z (idx j))) +
            ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * z'' k * conj (z'' l))
            = ((∑ j : Fin p, ‖z' j‖ ^ 2 : ℝ) : ℂ) +
              ((∑ j : Fin p, ∑ k : Fin r_dim, H θ ⟨j.val, by omega⟩ ⟨p + k.val, by omega⟩ *
                  z (idx j) * conj (z ⟨p + 1 + k.val, by omega⟩)) +
                (∑ k : Fin r_dim, ∑ j : Fin p, H θ ⟨p + k.val, by omega⟩ ⟨j.val, by omega⟩ *
                  z ⟨p + 1 + k.val, by omega⟩ * conj (z (idx j)))) +
              ∑ k : Fin r_dim, ∑ l : Fin r_dim, Y k l * z'' k * conj (z'' l) := by ring
        _ = _ := by rw [hpr]; push_cast; ring
    have hsc := hschur.2 z' z''
    dsimp only at hsc
    have hb_conj : ∀ (j : Fin p) (k : Fin r_dim),
        conj (X j k) = Poly.toFnParam (bPoly j k) (0, θ) := fun j k => by
      dsimp only [bPoly, X, H]
      rw [Matrix.of_apply, Poly.toFnParam_conjPoly]
      rfl
    have hz'_eq : ∀ j : Fin p, z' j = z (idx j) := fun _ => Cn.mk_apply _ _
    have hz''_eq : ∀ k : Fin r_dim, z'' k = z ⟨p + 1 + k.val, by omega⟩ := fun _ => Cn.mk_apply _ _
    simp_rw [hb_conj, hz'_eq, hz''_eq] at hsc
    rw [hsum_eq, hsc]
  let Φ_lin : Fin n → Poly (Fin n ⊕ Fin N) := fun i =>
    if hi0 : i.val = 0 then Poly.zParam i
    else if hip : i.val ≤ p then
      Poly.zParam i - ∑ k : Fin r_dim,
        bPoly ⟨i.val - 1, by omega⟩ k * Poly.zParam ⟨p + 1 + k.val, by omega⟩
    else Poly.zParam i
  let Φ_poly : Fin n → Poly (Fin n ⊕ Fin N) := fun i =>
    if hi0 : i.val = 0 then Poly.zParam i - substPoly qPoly Φ_lin else Φ_lin i
  let Φ : Cn n × Cn N → Cn n := fun x => Cn.mk fun i => Poly.toFnParam (Φ_poly i) x
  obtain ⟨hΦ_lin_mem, _, hq_mem, _, hstep7_2⟩ :=
    baseQuadratic_steps6to7_aux hN hpn hstd hε F hpsh P₀ Ptilde₀ qPoly H bPoly
      hP₀_fn hP₀_lin rfl rfl hrtilde_cplx hP₀_z1 step1 step2.2.1 step2.2.2.1 step2.2.2.2.2 step5
      Φ_lin Φ_poly Φ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact baseQuadratic_steps8to12_aux hpn hstd hε F W P₀ Ptilde₀ qPoly HPoly H bPoly Φ_lin Φ_poly
    hP₀_fn hP₀_norm rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    step1.1 step2.2.2.1 step2.2.2.2.2 step5 hΦ_lin_mem hq_mem hstep7_2

/-- [c84:aux:W2-base-quadratic] In the base case `v = p + 1 ≤ n - 1`, for normalized
`ℬ_{p+1} ∈ ℋ_{p,n-p-1}(Λ*)` with `r_1` plurisubharmonic on `ℂⁿ × ℂᴺ`, the `Λ_{(2)}`-weight-`1`
part `r̃_1` of `r_1` equals `2 Re z_1 + ∑_{j=2}^{p+1} |z_j|²` and `r_1(·, θ) ∈ 𝒜(1; Λ_{(3)})` for
all `θ ∈ ℂᴺ`, where `Λ_{(3)} = (1, 2, …, 2, 3, …, 3) ∈ Γ_n`. -/
theorem baseQuadratic {n N p : ℕ} (hpn : p + 1 < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p (p + 1))
    (hF : F ∈ HomogParamFamily n N p (p + 1) Λ₀.recip ε)
    (hnorm : F.IsNormalized)
    (hpsh : IsPshParam (F.r ⟨0, F.hn⟩)) :
    (∀ P Ptilde : Poly (Fin n ⊕ Fin N),
      cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P →
      (∀ α β γ δ,
        Poly.zcoeffParam Ptilde α β γ δ =
          if wt (oneTwoWeight n).recip α β = 1 then Poly.zcoeffParam P α β γ δ else 0) →
      ∀ (z : Cn n) (θ : Cn N),
        Poly.toFnParam Ptilde (z, θ) =
          ((2 * (z ⟨0, F.hn⟩).re +
            ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ)) ∧
    (∃ Λ₃ : Weight n,
      IsTailReplacedWeight (p + 1) Λ₀ 3 Λ₃ ∧
      (∀ i : Fin n, Λ₃ i = if i.val = 0 then 1 else if i.val ≤ p then 2 else 3) ∧
      ∀ θ : Cn N, cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ Aclass Λ₃.recip 1) := by
  by_cases hN : 1 ≤ N
  · exact baseQuadratic_posN hN hpn hstd hε F hF hnorm hpsh
  · have hN0 : N = 0 := by omega
    subst hN0
    let Fhat : ParamFamily n 1 p (p + 1) := ParamFamily.constOfBoundarySystem 1 (F.slice 0)
    have hF_slice : F.slice 0 ∈ HomogeneousSystem p (p + 1) Λ₀ :=
      (mem_HomogParamFamily_zero_iff hstd.hasBaseWeights ε F).mp hF
    obtain ⟨hr1', hrk', hLk'⟩ := (isHomogRelativeTo_univ_iff Λ₀ (F.slice 0)).mp hF_slice.2
    have hslice_eq : ∀ θ : Cn 1, Fhat.slice θ = F.slice 0 :=
      fun θ => ParamFamily.slice_constOfBoundarySystem 1 (F.slice 0) θ
    have hFhat : Fhat ∈ HomogParamFamily n 1 p (p + 1) Λ₀.recip ε :=
      ⟨hclassParamFn_liftZPoly hr1',
        fun k hk1 hkv => hclassParamFn_liftZPoly (hrk' k hk1 hkv),
        fun k hk1 hkv j => hclassParamFn_liftZPoly (hLk' k hk1 hkv j)⟩
    obtain ⟨W⟩ := hnorm
    have hnorm_hat : Fhat.IsNormalized := ⟨{
      hpv := W.hpv
      hvn := W.hvn
      f := fun i => liftZPoly (Poly.equivZero (W.f i))
      noPure := fun i hi =>
        withoutPureTerms_liftZPoly ((withoutPureTerms_equivZero_iff (W.f i)).mp (W.noPure i hi))
      dep_base := fun i hi =>
        dependsOnZParam_liftZPoly ((dependsOnZParam_equivZero_iff _ (W.f i)).mp (W.dep_base i hi))
      eq_rk := fun k hk1 hkv z θ => by
        rw [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right (W.f k) z (0 : Cn 0)]
        exact W.eq_rk k hk1 hkv z 0
      eq_r1 := fun z θ => by
        simp only [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right _ z (0 : Cn 0)]
        exact W.eq_r1 z 0
    }⟩
    have hpsh_hat : IsPshParam (Fhat.r ⟨0, Fhat.hn⟩) :=
      isPshParam_fst (IsPshParam.slice hpsh 0)
    obtain ⟨hp1, Λ₃, htail, hΛ₃_eq, hp2⟩ :=
      baseQuadratic_posN le_rfl hpn hstd hε Fhat hFhat hnorm_hat hpsh_hat
    refine ⟨fun P Ptilde hP hPt z θ => ?_, Λ₃, htail, hΛ₃_eq, fun θ => ?_⟩
    · let Phat := liftZPoly (N := 1) (Poly.equivZero P)
      let PtildeHat := liftZPoly (N := 1) (Poly.equivZero Ptilde)
      have hPhat : cplx (Fhat.r ⟨0, Fhat.hn⟩) = Poly.toFnParam Phat := by
        funext ⟨z', θ'⟩
        rw [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right P z' (0 : Cn 0), ← congrFun hP (z', 0)]
        rfl
      have hPtildeHat : ∀ α β γ δ, Poly.zcoeffParam PtildeHat α β γ δ =
          if wt (oneTwoWeight n).recip α β = 1 then Poly.zcoeffParam Phat α β γ δ else 0 := by
        intro α β γ δ
        dsimp only [PtildeHat, Phat]
        rw [zcoeffParam_liftZPoly, zcoeffParam_liftZPoly]
        by_cases h0 : γ = 0 ∧ δ = 0
        · rw [ite_true_helper h0, ite_true_helper h0,
            ← Poly.zcoeffParam_zero_right Ptilde α β 0 0, ← Poly.zcoeffParam_zero_right P α β 0 0,
            hPt α β 0 0]
        · rw [ite_false_helper h0]
          simp [h0]
      have hres := hp1 Phat PtildeHat hPhat hPtildeHat z 0
      have heq_Pt : Poly.toFnParam Ptilde (z, θ) = Poly.toFnParam PtildeHat (z, 0) := by
        rw [toFnParam_liftZPoly, ← Poly.toFnParam_zero_right Ptilde z θ]
      rw [heq_Pt]
      exact hres
    · rw [Subsingleton.elim θ 0, ← hslice_eq 0]
      exact hp2 0

end Catlin.C84.W2

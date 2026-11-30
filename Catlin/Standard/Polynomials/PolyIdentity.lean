import Mathlib
import Catlin.Core.Poly
import Catlin.Core.Wirtinger
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.Standard.Polynomials.PolyIdentity

Identity principles, Taylor / Wirtinger coefficient formulas, formal partial-derivative calculus,
formal conjugation, coordinate-independence characterizations, and parameter-space (`ℂⁿ × ℂᴺ`) and
real-space (`ℝᵏ`) versions for polynomials.

This module provides the shared foundation for the overlapping polynomial leaves listed in Front
Matter §1.3 item 5:
* `found:poly-identity` (`Catlin.Cited.polyIdentity`): polynomials in `(z, z̄)` are determined by
  their values on any nonempty open set, `c_{αβ}(F) = (D^α D̄^β F̂)(0) / (α! β!)`, and Wirtinger
  derivatives correspond to formal partial derivatives `MvPolynomial.pderiv`.
* `found:W4-poly-open`: vanishing on a nonempty open set, coefficient equality from equality on a
  nonempty open set, and extension of polynomial identities from a nonempty open set to `ℂᵐ`.
* `found:poly-coeff`: Taylor coefficients at `0`, `P = 0 ↔ ∀ α β, D^α D̄^β P(0) = 0`, and vanishing
  of `D^α D̄^β f` when `f` is independent of `z_s` and `α s + β s > 0`.
* `found:poly-open-zero` and `found:poly-derivatives-zero`: real multivariate polynomials on `ℝᵏ`
  vanishing on a nonempty open set or having all iterated derivatives zero at a point.
* Parameter-space (`ℂⁿ × ℂᴺ`) counterparts for `Poly.toFnParam` used across `W2a`, `W2b`, and `W3c`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Private definitional unfoldings (avoiding lazy `.eq_1` auxiliary constants on Core defs) -/

section DefUnfold

private theorem zcoeff_def {ι : Type*} [Finite ι] (p : Poly ι) (α β : ι → ℕ) :
    Poly.zcoeff p α β = p.coeff (Poly.biIdx α β) := rfl

private theorem zmono_def {ι : Type*} [Finite ι] (α β : ι → ℕ) :
    (Poly.zmono α β : Poly ι) = MvPolynomial.monomial (Poly.biIdx α β) 1 := rfl

private theorem z_def {ι : Type*} (i : ι) :
    (Poly.z i : Poly ι) = MvPolynomial.X (Sum.inl i) := rfl

private theorem zbar_def {ι : Type*} (i : ι) :
    (Poly.zbar i : Poly ι) = MvPolynomial.X (Sum.inr i) := rfl

private theorem zeval_def {ι : Type*} (p : Poly ι) (x : ι → ℂ) :
    Poly.zeval p x = MvPolynomial.eval (Sum.elim x fun i => conj (x i)) p := rfl

private theorem toFn_apply {n : ℕ} (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn p z = Poly.zeval p fun j => z j := rfl

private theorem toFnParam_apply {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam p x = Poly.zeval p (Sum.elim (fun j => x.1 j) fun l => x.2 l) := rfl

private theorem isHolomorphic_def {ι : Type*} [Finite ι] (p : Poly ι) :
    Poly.IsHolomorphic p = ∀ α β, Poly.zcoeff p α β ≠ 0 → β = 0 := rfl

private theorem midxFact_def {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    midxFact α = ∏ i, (α i).factorial := rfl

private theorem wt_def {ι : Type*} [Fintype ι] (μ : ι → ℝ) (α β : ι → ℕ) :
    wt μ α β = ∑ i, ((α i : ℝ) + (β i : ℝ)) * μ i := rfl

private theorem dzDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) (x : E) :
    dzDir v f x = (1 / 2 : ℂ) * (fderiv ℝ f x v - Complex.I * fderiv ℝ f x (Complex.I • v)) := rfl

private theorem dzbarDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) (x : E) :
    dzbarDir v f x = (1 / 2 : ℂ) * (fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v)) := rfl

private theorem wirtDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (e : Fin m → E) (α β : Fin m → ℕ) (f : E → ℂ) :
    wirtDir e α β f =
      (List.finRange m).foldr (fun j g => (dzDir (e j))^[α j] g)
        ((List.finRange m).foldr (fun j g => (dzbarDir (e j))^[β j] g) f) := rfl

private theorem dz_def {n : ℕ} (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    dz j f x = dzDir (Cn.e j) f x := rfl

private theorem dzbar_def {n : ℕ} (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    dzbar j f x = dzbarDir (Cn.e j) f x := rfl

private theorem wirt_def {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) :
    wirt α β f = wirtDir (fun j => Cn.e j) α β f := rfl

end DefUnfold

/-! ### Iterated formal partial derivatives on `MvPolynomial` -/

section IteratedPDeriv

/-- Iterating `MvPolynomial.pderiv i` `k` times shifts the `i`-th exponent by `k` and multiplies by
`k!` at any exponent `d` with `d i = 0`. -/
theorem coeff_iterate_pderiv_of_eq_zero {R σ : Type*} [CommSemiring R]
    (i : σ) (k : ℕ) (p : MvPolynomial σ R) {d : σ →₀ ℕ} (hd : d i = 0) :
    ((MvPolynomial.pderiv i)^[k] p).coeff d =
      p.coeff (d + Finsupp.single i k) * (k.factorial : R) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih (MvPolynomial.pderiv i p), MvPolynomial.coeff_pderiv]
      have hdi : (d + Finsupp.single i k) i = k := by
        simp [hd]
      have hadd : d + Finsupp.single i k + Finsupp.single i 1 = d + Finsupp.single i (k + 1) := by
        rw [add_assoc, ← Finsupp.single_add]
      rw [hdi, hadd, Nat.factorial_succ]
      push_cast
      rw [mul_assoc, mul_comm (((k : R) + 1))]

/-- Folding iterated formal partial derivatives `(MvPolynomial.pderiv (g k))^[exp k]` along a
nodup list `l` with injective variable map `g` shifts `d` by `∑_{k ∈ l} single (g k) (exp k)` and
multiplies by `∏_{k ∈ l} (exp k)!`. -/
theorem coeff_foldr_iterate_pderiv {R σ κ : Type*} [CommSemiring R]
    {g : κ → σ} (hg : Function.Injective g) {l : List κ} (hl : l.Nodup)
    (exp : κ → ℕ) (p : MvPolynomial σ R) {d : σ →₀ ℕ} (hd : ∀ k ∈ l, d (g k) = 0) :
    (l.foldr (fun k q => (MvPolynomial.pderiv (g k))^[exp k] q) p).coeff d =
      p.coeff (d + (l.map fun k => Finsupp.single (g k) (exp k)).sum) *
        (l.map fun k => ((exp k).factorial : R)).prod := by
  induction l generalizing d with
  | nil => simp
  | cons a l' ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨ha, hl'⟩ := hl
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.prod_cons]
      rw [coeff_iterate_pderiv_of_eq_zero (g a) (exp a) _ (hd a List.mem_cons_self)]
      have hd' : ∀ k ∈ l', (d + Finsupp.single (g a) (exp a)) (g k) = 0 := by
        intro k hk
        have hne : g k ≠ g a := fun h => ha (hg h ▸ hk)
        rw [Finsupp.add_apply, hd k (List.mem_cons_of_mem a hk), Finsupp.single_eq_of_ne hne,
          zero_add]
      rw [ih hl' hd', add_assoc, mul_right_comm, mul_assoc]

private theorem list_finRange_map_sum {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ j : Fin m, f j :=
  (Fin.sum_univ_def f).symm

private theorem list_finRange_map_prod {M : Type*} [CommMonoid M] {m : ℕ} (f : Fin m → M) :
    ((List.finRange m).map f).prod = ∏ j : Fin m, f j :=
  (Fin.prod_univ_def f).symm

end IteratedPDeriv

/-! ### Formal calculus, conjugation, and shifts on `Poly ι` -/

namespace Poly

section FormalCalculus

variable {ι : Type*}

/-- Formal partial derivative `∂/∂z_i` (`MvPolynomial.pderiv (Sum.inl i)`), reducible so that all
`MvPolynomial.pderiv` lemmas apply directly. -/
noncomputable abbrev pderivZ (i : ι) (p : Poly ι) : Poly ι :=
  MvPolynomial.pderiv (Sum.inl i) p

/-- Formal partial derivative `∂/∂z̄_i` (`MvPolynomial.pderiv (Sum.inr i)`), reducible so that all
`MvPolynomial.pderiv` lemmas apply directly. -/
noncomputable abbrev pderivZbar (i : ι) (p : Poly ι) : Poly ι :=
  MvPolynomial.pderiv (Sum.inr i) p

/-- Formal multi-index Wirtinger operator on `Poly (Fin m)`, applying formal `z̄`-derivatives then
formal `z`-derivatives in the exact order of `Catlin.wirt`. -/
noncomputable def wirtPoly {m : ℕ} (α β : Fin m → ℕ) (p : Poly (Fin m)) : Poly (Fin m) :=
  (List.finRange m).foldr (fun j q => (MvPolynomial.pderiv (Sum.inl j))^[α j] q)
    ((List.finRange m).foldr (fun j q => (MvPolynomial.pderiv (Sum.inr j))^[β j] q) p)

/-- Formal complex conjugation `p ↦ p̄` on `Poly ι`, swapping `z_i ↔ z̄_i` and conjugating
coefficients. -/
noncomputable def conjPoly (p : Poly ι) : Poly ι :=
  MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.rename Sum.swap p)

/-- Formal coordinate shift `p(x + a, x̄ + ā)` on `Poly ι`. -/
noncomputable def shiftPoly (a : ι → ℂ) (p : Poly ι) : Poly ι :=
  MvPolynomial.aeval
    (Sum.elim (fun i => z i + MvPolynomial.C (a i))
      (fun i => zbar i + MvPolynomial.C (conj (a i)))) p

@[simp] theorem biIdx_zero [Finite ι] : biIdx (0 : ι → ℕ) 0 = 0 := by
  ext s; cases s <;> rfl

theorem biIdx_add [Finite ι] (α α' β β' : ι → ℕ) :
    biIdx (α + α') (β + β') = biIdx α β + biIdx α' β' := by
  ext s; cases s <;> rfl

theorem biIdx_single_inl [Finite ι] [DecidableEq ι] (i : ι) (k : ℕ) :
    biIdx (Pi.single i k) 0 = Finsupp.single (Sum.inl i) k := by
  ext s
  cases s with
  | inl j => simp [biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
  | inr j => simp [biIdx_inr]

theorem biIdx_single_inr [Finite ι] [DecidableEq ι] (i : ι) (k : ℕ) :
    biIdx 0 (Pi.single i k) = Finsupp.single (Sum.inr i) k := by
  ext s
  cases s with
  | inl j => simp [biIdx_inl]
  | inr j => simp [biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]

@[simp] theorem zeval_zero (p : Poly ι) : zeval p 0 = p.coeff 0 := by
  rw [zeval_def]
  have h0 : (Sum.elim (0 : ι → ℂ) fun i => conj ((0 : ι → ℂ) i)) = 0 := by
    funext s; cases s <;> simp
  rw [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

theorem zeval_zero_eq_zcoeff [Finite ι] (p : Poly ι) : zeval p 0 = zcoeff p 0 0 := by
  rw [zeval_zero, zcoeff_def, biIdx_zero]

@[simp] theorem zcoeff_zero [Finite ι] (α β : ι → ℕ) : zcoeff (0 : Poly ι) α β = 0 := by
  simp [zcoeff_def]

@[simp] theorem zcoeff_add [Finite ι] (p q : Poly ι) (α β : ι → ℕ) :
    zcoeff (p + q) α β = zcoeff p α β + zcoeff q α β := by
  simp [zcoeff_def]

@[simp] theorem zcoeff_sub [Finite ι] (p q : Poly ι) (α β : ι → ℕ) :
    zcoeff (p - q) α β = zcoeff p α β - zcoeff q α β := by
  simp [zcoeff_def]

@[simp] theorem zcoeff_neg [Finite ι] (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (-p) α β = -zcoeff p α β := by
  simp [zcoeff_def]

@[simp] theorem zcoeff_smul [Finite ι] (c : ℂ) (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (c • p) α β = c * zcoeff p α β := by
  simp [zcoeff_def]

open Classical in
theorem zcoeff_C [Finite ι] (c : ℂ) (α β : ι → ℕ) :
    zcoeff (MvPolynomial.C c : Poly ι) α β = if α = 0 ∧ β = 0 then c else 0 := by
  rw [zcoeff_def, MvPolynomial.coeff_C]
  have hiff : biIdx α β = 0 ↔ α = 0 ∧ β = 0 := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simpa [biIdx_inl] using congrArg (fun d => d (Sum.inl i)) h
      · simpa [biIdx_inr] using congrArg (fun d => d (Sum.inr i)) h
    · rintro ⟨rfl, rfl⟩
      exact biIdx_zero
  by_cases h : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [biIdx_zero]
    simp
  · have hne : (0 : (ι ⊕ ι) →₀ ℕ) ≠ biIdx α β := fun h0 => h (hiff.mp h0.symm)
    simp [h, hne]

/-- Coefficient formula for the formal partial derivative `∂/∂z_i`. -/
theorem zcoeff_pderivZ [Finite ι] [DecidableEq ι] (i : ι) (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (MvPolynomial.pderiv (Sum.inl i) p) α β =
      zcoeff p (α + Pi.single i 1) β * ((α i : ℂ) + 1) := by
  rw [zcoeff_def, zcoeff_def, MvPolynomial.coeff_pderiv, biIdx_inl]
  have h : biIdx α β + Finsupp.single (Sum.inl i) 1 = biIdx (α + Pi.single i 1) β := by
    rw [← biIdx_single_inl, ← biIdx_add, add_zero]
  rw [h]

/-- Coefficient formula for the formal partial derivative `∂/∂z̄_i`. -/
theorem zcoeff_pderivZbar [Finite ι] [DecidableEq ι] (i : ι) (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (MvPolynomial.pderiv (Sum.inr i) p) α β =
      zcoeff p α (β + Pi.single i 1) * ((β i : ℂ) + 1) := by
  rw [zcoeff_def, zcoeff_def, MvPolynomial.coeff_pderiv, biIdx_inr]
  have h : biIdx α β + Finsupp.single (Sum.inr i) 1 = biIdx α (β + Pi.single i 1) := by
    rw [← biIdx_single_inr, ← biIdx_add, add_zero]
  rw [h]

theorem pderivZ_zmono [Finite ι] [DecidableEq ι] (i : ι) (α β : ι → ℕ) :
    MvPolynomial.pderiv (Sum.inl i) (zmono α β : Poly ι) =
      (α i : ℂ) • zmono (α - Pi.single i 1) β := by
  rw [zmono_def, zmono_def, MvPolynomial.pderiv_monomial, one_mul, biIdx_inl,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h : biIdx α β - Finsupp.single (Sum.inl i) 1 = biIdx (α - Pi.single i 1) β := by
    ext s
    cases s with
    | inl j => simp [biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
    | inr j => simp [biIdx_inr]
  rw [h]

theorem pderivZbar_zmono [Finite ι] [DecidableEq ι] (i : ι) (α β : ι → ℕ) :
    MvPolynomial.pderiv (Sum.inr i) (zmono α β : Poly ι) =
      (β i : ℂ) • zmono α (β - Pi.single i 1) := by
  rw [zmono_def, zmono_def, MvPolynomial.pderiv_monomial, one_mul, biIdx_inr,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h : biIdx α β - Finsupp.single (Sum.inr i) 1 = biIdx α (β - Pi.single i 1) := by
    ext s
    cases s with
    | inl j => simp [biIdx_inl]
    | inr j => simp [biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h]

/-- Formal `z_i`-differentiation lowers weighted homogeneity by `μ i`. -/
theorem IsHomog.pderivZ [Fintype ι] {μ : ι → ℝ} {t : ℝ} {p : Poly ι} (hp : IsHomog μ t p)
    (i : ι) : IsHomog μ (t - μ i) (MvPolynomial.pderiv (Sum.inl i) p) := by
  classical
  rw [isHomog_iff] at hp ⊢
  intro α β hc
  rw [zcoeff_pderivZ] at hc
  have hc' : zcoeff p (α + Pi.single i 1) β ≠ 0 := left_ne_zero_of_mul hc
  have hwt := hp (α + Pi.single i 1) β hc'
  have hsingle : wt μ (Pi.single i 1) 0 = μ i := by
    rw [wt_def]
    simp [Pi.single_apply]
  have hadd := wt_add μ α β (Pi.single i 1) 0
  rw [add_zero, hsingle] at hadd
  linarith

/-- Formal `z̄_i`-differentiation lowers weighted homogeneity by `μ i`. -/
theorem IsHomog.pderivZbar [Fintype ι] {μ : ι → ℝ} {t : ℝ} {p : Poly ι} (hp : IsHomog μ t p)
    (i : ι) : IsHomog μ (t - μ i) (MvPolynomial.pderiv (Sum.inr i) p) := by
  classical
  rw [isHomog_iff] at hp ⊢
  intro α β hc
  rw [zcoeff_pderivZbar] at hc
  have hc' : zcoeff p α (β + Pi.single i 1) ≠ 0 := left_ne_zero_of_mul hc
  have hwt := hp α (β + Pi.single i 1) hc'
  have hsingle : wt μ 0 (Pi.single i 1) = μ i := by
    rw [wt_def]
    simp [Pi.single_apply]
  have hadd := wt_add μ α β 0 (Pi.single i 1)
  rw [add_zero, hsingle] at hadd
  linarith

/-! #### Formal conjugation `conjPoly` -/

@[simp] theorem conjPoly_add (p q : Poly ι) : conjPoly (p + q) = conjPoly p + conjPoly q := by
  simp [conjPoly]

@[simp] theorem conjPoly_mul (p q : Poly ι) : conjPoly (p * q) = conjPoly p * conjPoly q := by
  simp [conjPoly]

@[simp] theorem conjPoly_C (c : ℂ) :
    conjPoly (MvPolynomial.C c : Poly ι) = MvPolynomial.C (conj c) := by
  simp [conjPoly]

@[simp] theorem conjPoly_z (i : ι) : conjPoly (z i : Poly ι) = zbar i := by
  rw [z_def, zbar_def, conjPoly, MvPolynomial.rename_X, Sum.swap_inl, MvPolynomial.map_X]

@[simp] theorem conjPoly_zbar (i : ι) : conjPoly (zbar i : Poly ι) = z i := by
  rw [z_def, zbar_def, conjPoly, MvPolynomial.rename_X, Sum.swap_inr, MvPolynomial.map_X]

@[simp] theorem conjPoly_conjPoly (p : Poly ι) : conjPoly (conjPoly p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X q s hq =>
      cases s with
      | inl i =>
          rw [← z_def, conjPoly_mul, conjPoly_z, conjPoly_mul, hq, conjPoly_zbar]
      | inr i =>
          rw [← zbar_def, conjPoly_mul, conjPoly_zbar, conjPoly_mul, hq, conjPoly_z]

@[simp] theorem zeval_conjPoly (p : Poly ι) (x : ι → ℂ) :
    zeval (conjPoly p) x = conj (zeval p x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X q s hq =>
      cases s with
      | inl i => rw [← z_def, conjPoly_mul, conjPoly_z, zeval_mul, zeval_zbar, hq, zeval_mul,
          zeval_z, map_mul]
      | inr i => rw [← zbar_def, conjPoly_mul, conjPoly_zbar, zeval_mul, zeval_z, hq, zeval_mul,
          zeval_zbar, map_mul, Complex.conj_conj]

@[simp] theorem toFn_conjPoly {m : ℕ} (p : Poly (Fin m)) (z : Cn m) :
    toFn (conjPoly p) z = conj (toFn p z) := by
  rw [toFn_apply, toFn_apply, zeval_conjPoly]

@[simp] theorem toFnParam_conjPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    toFnParam (conjPoly p) x = conj (toFnParam p x) := by
  rw [toFnParam_apply, toFnParam_apply, zeval_conjPoly]

theorem zcoeff_conjPoly [Finite ι] (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (conjPoly p) α β = conj (zcoeff p β α) := by
  rw [zcoeff_def, zcoeff_def, conjPoly, MvPolynomial.coeff_map]
  congr 1
  have hmap : (biIdx β α).mapDomain Sum.swap = biIdx α β := by
    have heq : (Sum.swap : ι ⊕ ι → ι ⊕ ι) = ⇑(Equiv.sumComm ι ι) := rfl
    rw [heq]
    ext s
    rw [Finsupp.mapDomain_equiv_apply]
    cases s <;> rfl
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain Sum.swap (Equiv.sumComm ι ι).injective]

theorem IsHomog.conjPoly [Fintype ι] {μ : ι → ℝ} {t : ℝ} {p : Poly ι} (hp : IsHomog μ t p) :
    IsHomog μ t (Poly.conjPoly p) := by
  rw [isHomog_iff] at hp ⊢
  intro α β hc
  rw [zcoeff_conjPoly] at hc
  have hc' : zcoeff p β α ≠ 0 := fun h => hc (by simp [h])
  rw [wt_comm]
  exact hp β α hc'

/-! #### Coordinate shifts `shiftPoly` -/

@[simp] theorem shiftPoly_zero (a : ι → ℂ) : shiftPoly a 0 = 0 := by
  simp [shiftPoly]

@[simp] theorem shiftPoly_C (a : ι → ℂ) (c : ℂ) :
    shiftPoly a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftPoly]

@[simp] theorem shiftPoly_add (a : ι → ℂ) (p q : Poly ι) :
    shiftPoly a (p + q) = shiftPoly a p + shiftPoly a q := by
  simp [shiftPoly]

@[simp] theorem shiftPoly_mul (a : ι → ℂ) (p q : Poly ι) :
    shiftPoly a (p * q) = shiftPoly a p * shiftPoly a q := by
  simp [shiftPoly]

@[simp] theorem shiftPoly_z (a : ι → ℂ) (i : ι) :
    shiftPoly a (z i) = z i + MvPolynomial.C (a i) := by
  conv_lhs => rw [z_def]
  simp [shiftPoly]

@[simp] theorem shiftPoly_zbar (a : ι → ℂ) (i : ι) :
    shiftPoly a (zbar i) = zbar i + MvPolynomial.C (conj (a i)) := by
  conv_lhs => rw [zbar_def]
  simp [shiftPoly]

theorem zeval_shiftPoly (a x : ι → ℂ) (p : Poly ι) :
    zeval (shiftPoly a p) x = zeval p (x + a) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X q s hq =>
      cases s with
      | inl i =>
          rw [← z_def, shiftPoly_mul, shiftPoly_z, zeval_mul, hq, zeval_add, zeval_z, zeval_C,
            zeval_mul, zeval_z, Pi.add_apply]
      | inr i =>
          rw [← zbar_def, shiftPoly_mul, shiftPoly_zbar, zeval_mul, hq, zeval_add, zeval_zbar,
            zeval_C, zeval_mul, zeval_zbar, Pi.add_apply, map_add]

theorem shiftPoly_neg_cancel (a : ι → ℂ) (p : Poly ι) :
    shiftPoly (-a) (shiftPoly a p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X q s hq =>
      cases s with
      | inl i =>
          rw [← z_def, shiftPoly_mul, shiftPoly_z, shiftPoly_mul, hq, shiftPoly_add, shiftPoly_z,
            shiftPoly_C, Pi.neg_apply, map_neg, add_assoc, neg_add_cancel, add_zero]
      | inr i =>
          rw [← zbar_def, shiftPoly_mul, shiftPoly_zbar, shiftPoly_mul, hq, shiftPoly_add,
            shiftPoly_zbar, shiftPoly_C, Pi.neg_apply, map_neg, map_neg, add_assoc, neg_add_cancel,
            add_zero]

theorem toFn_shiftPoly {m : ℕ} (z₀ w : Cn m) (p : Poly (Fin m)) :
    toFn (shiftPoly (fun j => z₀ j) p) w = toFn p (w + z₀) := by
  rw [toFn_apply, toFn_apply, zeval_shiftPoly]
  rfl

theorem toFnParam_shiftPoly {n N : ℕ} (x₀ x : Cn n × Cn N) (p : Poly (Fin n ⊕ Fin N)) :
    toFnParam (shiftPoly (Sum.elim (fun j => x₀.1 j) (fun l => x₀.2 l)) p) x =
      toFnParam p (x + x₀) := by
  rw [toFnParam_apply, toFnParam_apply, zeval_shiftPoly]
  congr 1
  funext s
  cases s <;> rfl

end FormalCalculus

/-! ### General directional Wirtinger evaluation for linear coordinate systems -/

section CoordSystem

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def evalCoord (coord : ι → (E →L[ℂ] ℂ)) (p : Poly ι) (x : E) : ℂ :=
  zeval p (fun i => coord i x)

private theorem evalCoord_C (coord : ι → (E →L[ℂ] ℂ)) (c : ℂ) :
    evalCoord coord (MvPolynomial.C c) = fun _ => c := by
  funext x; simp [evalCoord]

private theorem evalCoord_add (coord : ι → (E →L[ℂ] ℂ)) (p q : Poly ι) :
    evalCoord coord (p + q) = fun x => evalCoord coord p x + evalCoord coord q x := by
  funext x; simp [evalCoord]

private theorem evalCoord_mul (coord : ι → (E →L[ℂ] ℂ)) (p q : Poly ι) :
    evalCoord coord (p * q) = fun x => evalCoord coord p x * evalCoord coord q x := by
  funext x; simp [evalCoord]

private theorem evalCoord_X_inl (coord : ι → (E →L[ℂ] ℂ)) (i : ι) :
    evalCoord coord (MvPolynomial.X (Sum.inl i)) = fun x => coord i x := by
  funext x; rw [← z_def]; simp [evalCoord]

private theorem evalCoord_X_inr (coord : ι → (E →L[ℂ] ℂ)) (i : ι) :
    evalCoord coord (MvPolynomial.X (Sum.inr i)) = fun x => conj (coord i x) := by
  funext x; rw [← zbar_def]; simp [evalCoord]

private theorem contDiff_evalCoord (coord : ι → (E →L[ℂ] ℂ)) {k : WithTop ℕ∞} (p : Poly ι) :
    ContDiff ℝ k (evalCoord coord p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [evalCoord_C]
      exact contDiff_const
  | add p q hp hq =>
      rw [evalCoord_add]
      exact hp.add hq
  | mul_X q s hq =>
      rw [evalCoord_mul]
      refine hq.mul ?_
      cases s with
      | inl i =>
          rw [evalCoord_X_inl]
          exact ((coord i).restrictScalars ℝ).contDiff
      | inr i =>
          rw [evalCoord_X_inr]
          exact Complex.conjCLE.contDiff.comp ((coord i).restrictScalars ℝ).contDiff

private theorem differentiable_evalCoord (coord : ι → (E →L[ℂ] ℂ)) (p : Poly ι) :
    Differentiable ℝ (evalCoord coord p) :=
  (contDiff_evalCoord coord (k := 1) p).differentiable (by norm_num)

private theorem dzDir_evalCoord [DecidableEq ι] (coord : ι → (E →L[ℂ] ℂ)) {v : E} {i : ι}
    (hv : ∀ k : ι, coord k v = if k = i then 1 else 0) (p : Poly ι) :
    dzDir v (evalCoord coord p) = evalCoord coord (MvPolynomial.pderiv (Sum.inl i) p) := by
  funext x
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [evalCoord_C, MvPolynomial.pderiv_C]
      have h0 : evalCoord coord 0 x = 0 := by
        simpa using congrFun (evalCoord_C coord 0) x
      rw [h0, dzDir_def, fderiv_const_apply]
      simp
  | add p q hp hq =>
      rw [evalCoord_add, map_add, evalCoord_add,
        dzDir_add (differentiable_evalCoord coord p x) (differentiable_evalCoord coord q x),
        hp, hq]
  | mul_X q s hq =>
      rw [evalCoord_mul, MvPolynomial.pderiv_mul, evalCoord_add, evalCoord_mul, evalCoord_mul,
        dzDir_mul (differentiable_evalCoord coord q x)
          (differentiable_evalCoord coord (MvPolynomial.X s) x),
        hq]
      congr 2
      cases s with
      | inl k =>
          rw [evalCoord_X_inl]
          have hd : dzDir v (fun y => coord k y) x = coord k v := by
            rw [dzDir_of_differentiableAt_complex (coord k).differentiableAt v,
              ContinuousLinearMap.fderiv]
          rw [hd, hv k]
          by_cases hki : k = i
          · subst hki
            rw [MvPolynomial.pderiv_X_self, ← MvPolynomial.C_1, evalCoord_C]
            simp
          · rw [MvPolynomial.pderiv_X_of_ne (by simp [hki]), ← MvPolynomial.C_0, evalCoord_C]
            simp [hki]
      | inr k =>
          rw [evalCoord_X_inr, MvPolynomial.pderiv_X_of_ne (by simp),
            ← MvPolynomial.C_0, evalCoord_C]
          have hbar : dzbarDir v (fun y => coord k y) x = 0 :=
            dzbarDir_of_differentiableAt_complex (coord k).differentiableAt v
          have hconj := conj_dzbarDir v (fun y => coord k y) x
          rw [hbar, map_zero] at hconj
          exact hconj.symm

private theorem dzbarDir_evalCoord [DecidableEq ι] (coord : ι → (E →L[ℂ] ℂ)) {v : E} {i : ι}
    (hv : ∀ k : ι, coord k v = if k = i then 1 else 0) (p : Poly ι) :
    dzbarDir v (evalCoord coord p) = evalCoord coord (MvPolynomial.pderiv (Sum.inr i) p) := by
  funext x
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [evalCoord_C, MvPolynomial.pderiv_C]
      have h0 : evalCoord coord 0 x = 0 := by
        simpa using congrFun (evalCoord_C coord 0) x
      rw [h0, dzbarDir_def, fderiv_const_apply]
      simp
  | add p q hp hq =>
      rw [evalCoord_add, map_add, evalCoord_add,
        dzbarDir_add (differentiable_evalCoord coord p x) (differentiable_evalCoord coord q x),
        hp, hq]
  | mul_X q s hq =>
      rw [evalCoord_mul, MvPolynomial.pderiv_mul, evalCoord_add, evalCoord_mul, evalCoord_mul,
        dzbarDir_mul (differentiable_evalCoord coord q x)
          (differentiable_evalCoord coord (MvPolynomial.X s) x),
        hq]
      congr 2
      cases s with
      | inl k =>
          rw [evalCoord_X_inl, MvPolynomial.pderiv_X_of_ne (by simp),
            ← MvPolynomial.C_0, evalCoord_C]
          exact dzbarDir_of_differentiableAt_complex (coord k).differentiableAt v
      | inr k =>
          rw [evalCoord_X_inr]
          have hd : dzDir v (fun y => coord k y) x = coord k v := by
            rw [dzDir_of_differentiableAt_complex (coord k).differentiableAt v,
              ContinuousLinearMap.fderiv]
          have hconj := conj_dzDir v (fun y => coord k y) x
          rw [← hconj, hd, hv k]
          by_cases hki : k = i
          · subst hki
            rw [MvPolynomial.pderiv_X_self, ← MvPolynomial.C_1, evalCoord_C]
            simp
          · rw [MvPolynomial.pderiv_X_of_ne (by simp [hki]), ← MvPolynomial.C_0, evalCoord_C]
            simp [hki]

private theorem iterate_evalCoord {T : (E → ℂ) → E → ℂ} {P : Poly ι → Poly ι}
    (coord : ι → (E →L[ℂ] ℂ))
    (hTP : ∀ p, T (evalCoord coord p) = evalCoord coord (P p))
    (k : ℕ) (p : Poly ι) :
    (T^[k]) (evalCoord coord p) = evalCoord coord (P^[k] p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, hTP, ih, ← Function.iterate_succ_apply]

private theorem foldr_iterate_evalCoord {κ : Type*}
    {D : κ → (E → ℂ) → E → ℂ} {P : κ → Poly ι → Poly ι}
    (coord : ι → (E →L[ℂ] ℂ))
    (hDP : ∀ k p, D k (evalCoord coord p) = evalCoord coord (P k p))
    (l : List κ) (exp : κ → ℕ) (p : Poly ι) :
    l.foldr (fun k g => (D k)^[exp k] g) (evalCoord coord p) =
      evalCoord coord (l.foldr (fun k q => (P k)^[exp k] q) p) := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
      simp only [List.foldr_cons, ih]
      exact iterate_evalCoord coord (hDP a) (exp a) _

private theorem dzDir_eq_zero_on_open {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : ∀ x ∈ U, f x = 0) (v : E) : ∀ x ∈ U, dzDir v f x = 0 := by
  intro x hx
  have hev : f =ᶠ[nhds x] (fun _ : E => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hf y hy
  rw [dzDir_def, hev.fderiv_eq, fderiv_const_apply]
  simp

private theorem dzbarDir_eq_zero_on_open {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : ∀ x ∈ U, f x = 0) (v : E) : ∀ x ∈ U, dzbarDir v f x = 0 := by
  intro x hx
  have hev : f =ᶠ[nhds x] (fun _ : E => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hf y hy
  rw [dzbarDir_def, hev.fderiv_eq, fderiv_const_apply]
  simp

end CoordSystem

section OpenZeroFold

private theorem iterate_eq_zero_on_open {X : Type*} {U : Set X} {T : (X → ℂ) → X → ℂ}
    (hT : ∀ g : X → ℂ, (∀ x ∈ U, g x = 0) → ∀ x ∈ U, T g x = 0)
    (k : ℕ) {f : X → ℂ} (hf : ∀ x ∈ U, f x = 0) :
    ∀ x ∈ U, (T^[k] f) x = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

private theorem foldr_eq_zero_on_open {X κ : Type*} {U : Set X} {D : κ → (X → ℂ) → X → ℂ}
    (hD : ∀ k (g : X → ℂ), (∀ x ∈ U, g x = 0) → ∀ x ∈ U, D k g x = 0)
    (l : List κ) (exp : κ → ℕ) {f : X → ℂ} (hf : ∀ x ∈ U, f x = 0) :
    ∀ x ∈ U, (l.foldr (fun k g => (D k)^[exp k] g) f) x = 0 := by
  induction l with
  | nil => exact hf
  | cons a l' ih =>
      simp only [List.foldr_cons]
      exact iterate_eq_zero_on_open (hD a) (exp a) ih

private theorem wirtDir_eq_zero_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {U : Set E} (hU : IsOpen U)
    (e : Fin m → E) (α β : Fin m → ℕ) {f : E → ℂ} (hf : ∀ x ∈ U, f x = 0) :
    ∀ x ∈ U, wirtDir e α β f x = 0 := by
  rw [wirtDir_def]
  refine foldr_eq_zero_on_open (fun j _ hg => dzDir_eq_zero_on_open hU hg (e j))
    (List.finRange m) α ?_
  exact foldr_eq_zero_on_open (fun j _ hg => dzbarDir_eq_zero_on_open hU hg (e j))
    (List.finRange m) β hf

end OpenZeroFold

/-! ### Smoothness, Wirtinger calculus, Taylor coefficients, and uniqueness on `ℂᵐ` (`Poly.toFn`) -/

section OnCn

variable {m : ℕ}

private noncomputable def cnCoord (j : Fin m) : Cn m →L[ℂ] ℂ :=
  EuclideanSpace.proj j

private theorem evalCoord_cnCoord (p : Poly (Fin m)) :
    evalCoord cnCoord p = toFn p := rfl

private theorem cnCoord_e (j k : Fin m) :
    cnCoord k (Cn.e j : Cn m) = if k = j then 1 else 0 := by
  change (Cn.e j : Cn m) k = if k = j then 1 else 0
  exact Cn.e_apply j k

/-- Every polynomial `p : Poly (Fin m)` defines a real-`C^k` function `toFn p : Cn m → ℂ`. -/
theorem contDiff_toFn_real {k : WithTop ℕ∞} (p : Poly (Fin m)) :
    ContDiff ℝ k (toFn p) :=
  contDiff_evalCoord cnCoord p

/-- Every polynomial `p : Poly (Fin m)` defines a real-differentiable function on `ℂᵐ`. -/
theorem differentiable_toFn (p : Poly (Fin m)) :
    Differentiable ℝ (toFn p) :=
  differentiable_evalCoord cnCoord p

/-- Every polynomial `p : Poly (Fin m)` is `SmoothNear` every point `z ∈ ℂᵐ`. -/
theorem smoothNear_toFn (p : Poly (Fin m)) (z : Cn m) :
    SmoothNear (toFn p) z :=
  SmoothNear.of_contDiff (contDiff_toFn_real p) z

/-- Wirtinger `∂/∂z_j` of `toFn p` equals `toFn (MvPolynomial.pderiv (Sum.inl j) p)`. -/
theorem dz_toFn (j : Fin m) (p : Poly (Fin m)) :
    dz j (toFn p) = toFn (MvPolynomial.pderiv (Sum.inl j) p) := by
  have h := dzDir_evalCoord cnCoord (v := Cn.e j) (i := j) (cnCoord_e j) p
  funext z
  rw [dz_def]
  exact congrFun h z

/-- Wirtinger `∂/∂z̄_j` of `toFn p` equals `toFn (MvPolynomial.pderiv (Sum.inr j) p)`. -/
theorem dzbar_toFn (j : Fin m) (p : Poly (Fin m)) :
    dzbar j (toFn p) = toFn (MvPolynomial.pderiv (Sum.inr j) p) := by
  have h := dzbarDir_evalCoord cnCoord (v := Cn.e j) (i := j) (cnCoord_e j) p
  funext z
  rw [dzbar_def]
  exact congrFun h z

/-- Iterated Wirtinger derivative `wirt α β (toFn p)` equals `toFn (wirtPoly α β p)`. -/
theorem wirt_toFn (α β : Fin m → ℕ) (p : Poly (Fin m)) :
    wirt α β (toFn p) = toFn (wirtPoly α β p) := by
  rw [wirt_def, wirtDir_def, ← evalCoord_cnCoord p, wirtPoly]
  rw [foldr_iterate_evalCoord cnCoord
    (fun j q => dzbarDir_evalCoord cnCoord (cnCoord_e j) q) (List.finRange m) β p]
  rw [foldr_iterate_evalCoord cnCoord
    (fun j q => dzDir_evalCoord cnCoord (cnCoord_e j) q) (List.finRange m) α _]
  rfl

@[simp] theorem toFn_zero_pt (p : Poly (Fin m)) : toFn p 0 = p.coeff 0 := by
  rw [toFn_apply]
  have h0 : (fun j : Fin m => (0 : Cn m) j) = 0 := rfl
  rw [h0, zeval_zero]

/-- Evaluating `D^α D̄^β (toFn p)` at `0` recovers `zcoeff p α β * (α! * β!)`. -/
theorem wirt_toFn_zero (α β : Fin m → ℕ) (p : Poly (Fin m)) :
    wirt α β (toFn p) 0 = zcoeff p α β * ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  rw [wirt_toFn, toFn_zero_pt, wirtPoly]
  have h1 := coeff_foldr_iterate_pderiv (g := (Sum.inl : Fin m → Fin m ⊕ Fin m))
    Sum.inl_injective (List.nodup_finRange m) α
    ((List.finRange m).foldr (fun j q => (MvPolynomial.pderiv (Sum.inr j))^[β j] q) p)
    (d := 0) (fun _ _ => rfl)
  rw [zero_add, list_finRange_map_sum, list_finRange_map_prod] at h1
  have hd1 : ∀ k ∈ List.finRange m,
      (∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (α j)) (Sum.inr k) = 0 := by
    intro k _
    rw [Finsupp.finsetSum_apply]
    simp
  have h2 := coeff_foldr_iterate_pderiv (g := (Sum.inr : Fin m → Fin m ⊕ Fin m))
    Sum.inr_injective (List.nodup_finRange m) β p hd1
  rw [list_finRange_map_sum, list_finRange_map_prod] at h2
  rw [h1, h2]
  have hbi : (∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (α j)) +
      (∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (β j)) = biIdx α β := by
    ext s
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    cases s with
    | inl j => simp [biIdx_inl, Finsupp.single_apply, eq_comm]
    | inr j => simp [biIdx_inr, Finsupp.single_apply, eq_comm]
  have hfa : (∏ j : Fin m, ((α j).factorial : ℂ)) = (midxFact α : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  have hfb : (∏ j : Fin m, ((β j).factorial : ℂ)) = (midxFact β : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  rw [hbi, ← zcoeff_def, hfa, hfb]
  ring

/-- Taylor / Wirtinger coefficient formula: `c_{αβ}(p) = (D^α D̄^β (toFn p))(0) / (α! β!)`. -/
theorem zcoeff_eq_wirt_div (p : Poly (Fin m)) (α β : Fin m → ℕ) :
    zcoeff p α β = wirt α β (toFn p) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
  have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
  rw [wirt_toFn_zero, mul_div_cancel_right₀ _ (mul_ne_zero hfa hfb)]

/-- A polynomial in `(z, z̄)` is zero iff all its Wirtinger derivatives at `0` vanish. -/
theorem eq_zero_iff_wirt_zero (p : Poly (Fin m)) :
    p = 0 ↔ ∀ α β : Fin m → ℕ, wirt α β (toFn p) 0 = 0 := by
  constructor
  · rintro rfl α β
    rw [wirt_toFn_zero, zcoeff_zero, zero_mul]
  · intro h
    apply ext_coeff
    intro α β
    rw [zcoeff_eq_wirt_div, h α β, zero_div, zcoeff_zero]

/-- Identity principle on open sets: if `toFn p` vanishes on a nonempty open subset `U ⊆ ℂᵐ`,
then `p = 0`. -/
theorem eq_zero_of_toFn_eqOn_zero {p : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ z ∈ U, toFn p z = 0) : p = 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  let q : Poly (Fin m) := shiftPoly (fun j => z₀ j) p
  have hq : q = 0 := by
    rw [eq_zero_iff_wirt_zero]
    intro α β
    let U₀ : Set (Cn m) := (fun w => w + z₀) ⁻¹' U
    have hU₀ : IsOpen U₀ := hU.preimage (continuous_id.add continuous_const)
    have h0U₀ : (0 : Cn m) ∈ U₀ := by simp [U₀, hz₀]
    have hqU₀ : ∀ w ∈ U₀, toFn q w = 0 := fun w hw => by
      rw [toFn_shiftPoly]
      exact hzero (w + z₀) hw
    rw [wirt_def]
    exact wirtDir_eq_zero_on_open hU₀ (fun j => Cn.e j) α β hqU₀ 0 h0U₀
  have hcancel := shiftPoly_neg_cancel (fun j => z₀ j) p
  rw [show shiftPoly (fun j => z₀ j) p = q from rfl, hq, shiftPoly_zero] at hcancel
  exact hcancel.symm

/-- Two polynomials in `(z, z̄)` agreeing on a nonempty open subset `U ⊆ ℂᵐ` are equal. -/
theorem eq_of_toFn_eqOn {p q : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn (toFn p) (toFn q) U) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_toFn_eqOn_zero hU hne fun z hz => ?_
  have hsub : toFn (p - q) z = toFn p z - toFn q z := by
    rw [toFn_apply, toFn_apply, toFn_apply, zeval_def, zeval_def, zeval_def, map_sub]
  rw [hsub, heq hz, sub_self]

/-- If two polynomial functions in `(z, z̄)` agree on a nonempty open set `U ⊆ ℂᵐ`, they agree on
all of `ℂᵐ`. -/
theorem toFn_eq_of_eqOn {p q : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn (toFn p) (toFn q) U) :
    toFn p = toFn q := by
  rw [eq_of_toFn_eqOn hU hne heq]

/-- `Poly.toFn` is injective: a polynomial in `(z, z̄)` is uniquely determined by its function on
`ℂᵐ`. -/
theorem toFn_injective : Function.Injective (Poly.toFn : Poly (Fin m) → Cn m → ℂ) := by
  intro p q h
  exact eq_of_toFn_eqOn isOpen_univ Set.univ_nonempty (fun z _ => congrFun h z)

@[simp] theorem toFn_eq_zero_iff {p : Poly (Fin m)} : toFn p = 0 ↔ p = 0 := by
  constructor
  · intro h
    refine eq_zero_of_toFn_eqOn_zero isOpen_univ Set.univ_nonempty fun z _ => ?_
    exact congrFun h z
  · rintro rfl
    funext z
    rw [toFn_apply, zeval_def, map_zero]
    rfl

theorem toFn_inj {p q : Poly (Fin m)} : toFn p = toFn q ↔ p = q :=
  toFn_injective.eq_iff

end OnCn

/-! ### Parameter-space Wirtinger calculus, Taylor coefficients, and uniqueness (`Poly.toFnParam`) -/

section OnParam

variable {n N : ℕ}

private noncomputable def paramCoord : Fin n ⊕ Fin N → (Cn n × Cn N) →L[ℂ] ℂ
  | Sum.inl j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℂ (Cn n) (Cn N))
  | Sum.inr l => (EuclideanSpace.proj l).comp (ContinuousLinearMap.snd ℂ (Cn n) (Cn N))

private theorem evalCoord_paramCoord (p : Poly (Fin n ⊕ Fin N)) :
    evalCoord paramCoord p = toFnParam p := by
  funext x
  rw [evalCoord, toFnParam_apply]
  congr 1
  funext s
  cases s <;> rfl

private theorem paramCoord_inl_vec (j : Fin n) (k : Fin n ⊕ Fin N) :
    paramCoord k (Cn.e j, (0 : Cn N)) = if k = Sum.inl j then 1 else 0 := by
  cases k with
  | inl j' =>
      change (Cn.e j : Cn n) j' = if (Sum.inl j' : Fin n ⊕ Fin N) = Sum.inl j then 1 else 0
      simp
  | inr l' =>
      change (0 : Cn N) l' = if (Sum.inr l' : Fin n ⊕ Fin N) = Sum.inl j then 1 else 0
      simp only [reduceCtorEq, ↓reduceIte]
      rfl

private theorem paramCoord_inr_vec (l : Fin N) (k : Fin n ⊕ Fin N) :
    paramCoord k ((0 : Cn n), Cn.e l) = if k = Sum.inr l then 1 else 0 := by
  cases k with
  | inl j' =>
      change (0 : Cn n) j' = if (Sum.inl j' : Fin n ⊕ Fin N) = Sum.inr l then 1 else 0
      simp only [reduceCtorEq, ↓reduceIte]
      rfl
  | inr l' =>
      change (Cn.e l : Cn N) l' = if (Sum.inr l' : Fin n ⊕ Fin N) = Sum.inr l then 1 else 0
      simp

/-- Every polynomial `p : Poly (Fin n ⊕ Fin N)` defines a real-`C^k` function on `ℂⁿ × ℂᴺ`. -/
theorem contDiff_toFnParam_real {k : WithTop ℕ∞} (p : Poly (Fin n ⊕ Fin N)) :
    ContDiff ℝ k (toFnParam p) := by
  rw [← evalCoord_paramCoord]
  exact contDiff_evalCoord paramCoord p

/-- Every polynomial `p : Poly (Fin n ⊕ Fin N)` defines a real-differentiable function on
`ℂⁿ × ℂᴺ`. -/
theorem differentiable_toFnParam (p : Poly (Fin n ⊕ Fin N)) :
    Differentiable ℝ (toFnParam p) :=
  (contDiff_toFnParam_real (k := 1) p).differentiable (by norm_num)

/-- Every polynomial `p : Poly (Fin n ⊕ Fin N)` is `SmoothNear` every `x ∈ ℂⁿ × ℂᴺ`. -/
theorem smoothNear_toFnParam (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    SmoothNear (toFnParam p) x :=
  SmoothNear.of_contDiff (contDiff_toFnParam_real p) x

/-- Directional Wirtinger `∂_{z_j}` of `toFnParam p` equals
`toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) p)`. -/
theorem dzDir_inl_toFnParam (j : Fin n) (p : Poly (Fin n ⊕ Fin N)) :
    dzDir (Cn.e j, (0 : Cn N)) (toFnParam p) =
      toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) p) := by
  rw [← evalCoord_paramCoord p, ← evalCoord_paramCoord (MvPolynomial.pderiv _ p)]
  exact dzDir_evalCoord paramCoord (paramCoord_inl_vec j) p

/-- Directional Wirtinger `∂_{z̄_j}` of `toFnParam p` equals
`toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) p)`. -/
theorem dzbarDir_inl_toFnParam (j : Fin n) (p : Poly (Fin n ⊕ Fin N)) :
    dzbarDir (Cn.e j, (0 : Cn N)) (toFnParam p) =
      toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) p) := by
  rw [← evalCoord_paramCoord p, ← evalCoord_paramCoord (MvPolynomial.pderiv _ p)]
  exact dzbarDir_evalCoord paramCoord (paramCoord_inl_vec j) p

/-- Directional Wirtinger `∂_{θ_l}` of `toFnParam p` equals
`toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inr l)) p)`. -/
theorem dzDir_inr_toFnParam (l : Fin N) (p : Poly (Fin n ⊕ Fin N)) :
    dzDir ((0 : Cn n), Cn.e l) (toFnParam p) =
      toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inr l)) p) := by
  rw [← evalCoord_paramCoord p, ← evalCoord_paramCoord (MvPolynomial.pderiv _ p)]
  exact dzDir_evalCoord paramCoord (paramCoord_inr_vec l) p

/-- Directional Wirtinger `∂_{θ̄_l}` of `toFnParam p` equals
`toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) p)`. -/
theorem dzbarDir_inr_toFnParam (l : Fin N) (p : Poly (Fin n ⊕ Fin N)) :
    dzbarDir ((0 : Cn n), Cn.e l) (toFnParam p) =
      toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) p) := by
  rw [← evalCoord_paramCoord p, ← evalCoord_paramCoord (MvPolynomial.pderiv _ p)]
  exact dzbarDir_evalCoord paramCoord (paramCoord_inr_vec l) p

@[simp] theorem toFnParam_zero_pt (p : Poly (Fin n ⊕ Fin N)) :
    toFnParam p 0 = p.coeff 0 := by
  rw [toFnParam_apply]
  have h0 : (Sum.elim (fun j : Fin n => (0 : Cn n × Cn N).1 j)
      fun l : Fin N => (0 : Cn n × Cn N).2 l) = 0 := by
    funext s; cases s <;> rfl
  rw [h0, zeval_zero]

/-- Mixed multi-index Wirtinger derivative `∂_z^α ∂_{z̄}^β ∂_θ^γ ∂_{θ̄}^δ (toFnParam p)` at `(0, 0)`
recovers `c_{αβγδ}(p) * (α! β! γ! δ!)`. -/
theorem wirtDir_toFnParam_zero (α β : Fin n → ℕ) (γ δ : Fin N → ℕ)
    (p : Poly (Fin n ⊕ Fin N)) :
    wirtDir (fun j : Fin n => (Cn.e j, (0 : Cn N))) α β
      (wirtDir (fun l : Fin N => ((0 : Cn n), Cn.e l)) γ δ (toFnParam p)) (0, 0) =
      zcoeff p (Sum.elim α γ) (Sum.elim β δ) *
        ((midxFact α : ℂ) * (midxFact β : ℂ) * (midxFact γ : ℂ) * (midxFact δ : ℂ)) := by
  let g₁ : Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun j => Sum.inl (Sum.inl j)
  let g₂ : Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun j => Sum.inr (Sum.inl j)
  let g₃ : Fin N → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun l => Sum.inl (Sum.inr l)
  let g₄ : Fin N → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun l => Sum.inr (Sum.inr l)
  have hg₁ : Function.Injective g₁ := Sum.inl_injective.comp Sum.inl_injective
  have hg₂ : Function.Injective g₂ := Sum.inr_injective.comp Sum.inl_injective
  have hg₃ : Function.Injective g₃ := Sum.inl_injective.comp Sum.inr_injective
  have hg₄ : Function.Injective g₄ := Sum.inr_injective.comp Sum.inr_injective
  have hfun :
      wirtDir (fun j : Fin n => (Cn.e j, (0 : Cn N))) α β
        (wirtDir (fun l : Fin N => ((0 : Cn n), Cn.e l)) γ δ (toFnParam p)) =
      toFnParam
        ((List.finRange n).foldr (fun j q => (MvPolynomial.pderiv (g₁ j))^[α j] q)
          ((List.finRange n).foldr (fun j q => (MvPolynomial.pderiv (g₂ j))^[β j] q)
            ((List.finRange N).foldr (fun l q => (MvPolynomial.pderiv (g₃ l))^[γ l] q)
              ((List.finRange N).foldr (fun l q => (MvPolynomial.pderiv (g₄ l))^[δ l] q) p)))) := by
    rw [wirtDir_def, wirtDir_def, ← evalCoord_paramCoord p]
    rw [foldr_iterate_evalCoord paramCoord
      (fun l q => dzbarDir_evalCoord paramCoord (paramCoord_inr_vec l) q) (List.finRange N) δ p]
    rw [foldr_iterate_evalCoord paramCoord
      (fun l q => dzDir_evalCoord paramCoord (paramCoord_inr_vec l) q) (List.finRange N) γ _]
    rw [foldr_iterate_evalCoord paramCoord
      (fun j q => dzbarDir_evalCoord paramCoord (paramCoord_inl_vec j) q) (List.finRange n) β _]
    rw [foldr_iterate_evalCoord paramCoord
      (fun j q => dzDir_evalCoord paramCoord (paramCoord_inl_vec j) q) (List.finRange n) α _]
    rw [evalCoord_paramCoord]
  rw [congrFun hfun (0, 0), show ((0 : Cn n), (0 : Cn N)) = (0 : Cn n × Cn N) from rfl,
    toFnParam_zero_pt]
  let p₄ : Poly (Fin n ⊕ Fin N) :=
    (List.finRange N).foldr (fun l q => (MvPolynomial.pderiv (g₄ l))^[δ l] q) p
  let p₃ : Poly (Fin n ⊕ Fin N) :=
    (List.finRange N).foldr (fun l q => (MvPolynomial.pderiv (g₃ l))^[γ l] q) p₄
  let p₂ : Poly (Fin n ⊕ Fin N) :=
    (List.finRange n).foldr (fun j q => (MvPolynomial.pderiv (g₂ j))^[β j] q) p₃
  have h1 := coeff_foldr_iterate_pderiv (R := ℂ) hg₁ (List.nodup_finRange n) α p₂
    (d := 0) (fun _ _ => rfl)
  rw [zero_add, list_finRange_map_sum, list_finRange_map_prod] at h1
  let s₁ := ∑ j : Fin n, Finsupp.single (g₁ j) (α j)
  let s₂ := ∑ j : Fin n, Finsupp.single (g₂ j) (β j)
  let s₃ := ∑ l : Fin N, Finsupp.single (g₃ l) (γ l)
  let s₄ := ∑ l : Fin N, Finsupp.single (g₄ l) (δ l)
  have hd₂ : ∀ j ∈ List.finRange n, s₁ (g₂ j) = 0 := by
    intro j _; rw [Finsupp.finsetSum_apply]; simp [g₁, g₂]
  have h2 := coeff_foldr_iterate_pderiv (R := ℂ) hg₂ (List.nodup_finRange n) β p₃ hd₂
  rw [list_finRange_map_sum, list_finRange_map_prod] at h2
  have hd₃ : ∀ l ∈ List.finRange N, (s₁ + s₂) (g₃ l) = 0 := by
    intro l _; simp [s₁, s₂, g₁, g₂, g₃]
  have h3 := coeff_foldr_iterate_pderiv (R := ℂ) hg₃ (List.nodup_finRange N) γ p₄ hd₃
  rw [list_finRange_map_sum, list_finRange_map_prod] at h3
  have hd₄ : ∀ l ∈ List.finRange N, (s₁ + s₂ + s₃) (g₄ l) = 0 := by
    intro l _; simp [s₁, s₂, s₃, g₁, g₂, g₃, g₄]
  have h4 := coeff_foldr_iterate_pderiv (R := ℂ) hg₄ (List.nodup_finRange N) δ p hd₄
  rw [list_finRange_map_sum, list_finRange_map_prod] at h4
  rw [h1, h2, h3, h4]
  have hbi : s₁ + s₂ + s₃ + s₄ = biIdx (Sum.elim α γ) (Sum.elim β δ) := by
    ext t
    simp only [s₁, s₂, s₃, s₄, g₁, g₂, g₃, g₄, Finsupp.add_apply, Finsupp.finsetSum_apply]
    rcases t with (j | l) | (j | l)
    · simp [biIdx_inl, Finsupp.single_apply, eq_comm]
    · simp [biIdx_inl, Finsupp.single_apply, eq_comm]
    · simp [biIdx_inr, Finsupp.single_apply, eq_comm]
    · simp [biIdx_inr, Finsupp.single_apply, eq_comm]
  have hfa : (∏ j : Fin n, ((α j).factorial : ℂ)) = (midxFact α : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  have hfb : (∏ j : Fin n, ((β j).factorial : ℂ)) = (midxFact β : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  have hfc : (∏ l : Fin N, ((γ l).factorial : ℂ)) = (midxFact γ : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  have hfd : (∏ l : Fin N, ((δ l).factorial : ℂ)) = (midxFact δ : ℂ) := by
    rw [midxFact_def, Nat.cast_prod]
  rw [hbi, ← zcoeff_def, hfa, hfb, hfc, hfd]
  ring

/-- Taylor / Wirtinger coefficient formula on `ℂⁿ × ℂᴺ` for `p : Poly (Fin n ⊕ Fin N)`. -/
theorem zcoeff_sumElim_eq_wirtDir_div (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    zcoeff p (Sum.elim α γ) (Sum.elim β δ) =
      wirtDir (fun j : Fin n => (Cn.e j, (0 : Cn N))) α β
        (wirtDir (fun l : Fin N => ((0 : Cn n), Cn.e l)) γ δ (toFnParam p)) (0, 0) /
        ((midxFact α : ℂ) * (midxFact β : ℂ) * (midxFact γ : ℂ) * (midxFact δ : ℂ)) := by
  have hne : ((midxFact α : ℂ) * (midxFact β : ℂ) * (midxFact γ : ℂ) * (midxFact δ : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
    · exact Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
    · exact Nat.cast_ne_zero.mpr (midxFact_pos γ).ne'
    · exact Nat.cast_ne_zero.mpr (midxFact_pos δ).ne'
  rw [wirtDir_toFnParam_zero, mul_div_cancel_right₀ _ hne]

/-- Identity principle on open subsets of `ℂⁿ × ℂᴺ`: if `toFnParam p` vanishes on a nonempty open
subset `U ⊆ ℂⁿ × ℂᴺ`, then `p = 0`. -/
theorem eq_zero_of_toFnParam_eqOn_zero {p : Poly (Fin n ⊕ Fin N)} {U : Set (Cn n × Cn N)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ x ∈ U, toFnParam p x = 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let a : Fin n ⊕ Fin N → ℂ := Sum.elim (fun j => x₀.1 j) (fun l => x₀.2 l)
  let q : Poly (Fin n ⊕ Fin N) := shiftPoly a p
  have hq : q = 0 := by
    apply ext_coeff
    intro α' β'
    have hα : α' = Sum.elim (fun j => α' (Sum.inl j)) (fun l => α' (Sum.inr l)) := by
      funext s; cases s <;> rfl
    have hβ : β' = Sum.elim (fun j => β' (Sum.inl j)) (fun l => β' (Sum.inr l)) := by
      funext s; cases s <;> rfl
    rw [hα, hβ, zcoeff_sumElim_eq_wirtDir_div, zcoeff_zero]
    let U₀ : Set (Cn n × Cn N) := (fun x => x + x₀) ⁻¹' U
    have hU₀ : IsOpen U₀ := hU.preimage (continuous_id.add continuous_const)
    have h0U₀ : ((0 : Cn n), (0 : Cn N)) ∈ U₀ := by
      change (0 : Cn n × Cn N) + x₀ ∈ U
      simpa using hx₀
    have hqU₀ : ∀ x ∈ U₀, toFnParam q x = 0 := fun x hx => by
      rw [toFnParam_shiftPoly]
      exact hzero (x + x₀) hx
    have hθ := wirtDir_eq_zero_on_open hU₀ (fun l : Fin N => ((0 : Cn n), Cn.e l))
      (fun l => α' (Sum.inr l)) (fun l => β' (Sum.inr l)) hqU₀
    have hz := wirtDir_eq_zero_on_open hU₀ (fun j : Fin n => (Cn.e j, (0 : Cn N)))
      (fun j => α' (Sum.inl j)) (fun j => β' (Sum.inl j)) hθ (0, 0) h0U₀
    rw [hz, zero_div]
  have hcancel := shiftPoly_neg_cancel a p
  rw [show shiftPoly a p = q from rfl, hq, shiftPoly_zero] at hcancel
  exact hcancel.symm

/-- Two polynomials on `ℂⁿ × ℂᴺ` agreeing on a nonempty open subset `U` are equal. -/
theorem eq_of_toFnParam_eqOn {p q : Poly (Fin n ⊕ Fin N)} {U : Set (Cn n × Cn N)}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn (toFnParam p) (toFnParam q) U) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_toFnParam_eqOn_zero hU hne fun x hx => ?_
  have hsub : toFnParam (p - q) x = toFnParam p x - toFnParam q x := by
    rw [toFnParam_apply, toFnParam_apply, toFnParam_apply, zeval_def, zeval_def, zeval_def, map_sub]
  rw [hsub, heq hx, sub_self]

theorem toFnParam_eq_of_eqOn {p q : Poly (Fin n ⊕ Fin N)} {U : Set (Cn n × Cn N)}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn (toFnParam p) (toFnParam q) U) :
    toFnParam p = toFnParam q := by
  rw [eq_of_toFnParam_eqOn hU hne heq]

/-- `Poly.toFnParam` is injective. -/
theorem toFnParam_injective :
    Function.Injective (Poly.toFnParam : Poly (Fin n ⊕ Fin N) → Cn n × Cn N → ℂ) := by
  intro p q h
  exact eq_of_toFnParam_eqOn isOpen_univ Set.univ_nonempty (fun x _ => congrFun h x)

@[simp] theorem toFnParam_eq_zero_iff {p : Poly (Fin n ⊕ Fin N)} :
    toFnParam p = 0 ↔ p = 0 := by
  constructor
  · intro h
    refine eq_zero_of_toFnParam_eqOn_zero isOpen_univ Set.univ_nonempty fun x _ => ?_
    exact congrFun h x
  · rintro rfl
    funext x
    rw [toFnParam_apply, zeval_def, map_zero]
    rfl

theorem toFnParam_inj {p q : Poly (Fin n ⊕ Fin N)} :
    toFnParam p = toFnParam q ↔ p = q :=
  toFnParam_injective.eq_iff

end OnParam

/-! ### Characterizations of holomorphy, variable-independence, and reality -/

section Characterizations

/-- `∂p/∂z_i = 0` formally iff every occurring monomial `z^α z̄^β` in `p` has `α i = 0`. -/
theorem pderivZ_eq_zero_iff {ι : Type*} [Finite ι] [DecidableEq ι] (p : Poly ι) (i : ι) :
    MvPolynomial.pderiv (Sum.inl i) p = 0 ↔ ∀ α β, zcoeff p α β ≠ 0 → α i = 0 := by
  constructor
  · intro h α β hc
    by_contra hne
    have hpos : 1 ≤ α i := Nat.pos_of_ne_zero hne
    let α' : ι → ℕ := α - Pi.single i 1
    have hα : α' + Pi.single i 1 = α := by
      funext j
      by_cases hij : j = i
      · subst hij
        simp [α', Nat.sub_add_cancel hpos]
      · simp [α', hij]
    have hz : zcoeff (MvPolynomial.pderiv (Sum.inl i) p) α' β = 0 := by
      rw [h, zcoeff_zero]
    rw [zcoeff_pderivZ, hα] at hz
    have hnat : ((α' i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α' i)
    exact hc ((mul_eq_zero.mp hz).resolve_right hnat)
  · intro h
    apply ext_coeff
    intro α β
    rw [zcoeff_pderivZ, zcoeff_zero]
    have hne : ((α + Pi.single i (1 : ℕ) : ι → ℕ) i) ≠ 0 := by simp
    have hc : zcoeff p (α + Pi.single i 1) β = 0 := by
      by_contra hc'
      exact hne (h _ _ hc')
    rw [hc, zero_mul]

/-- `∂p/∂z̄_i = 0` formally iff every occurring monomial `z^α z̄^β` in `p` has `β i = 0`. -/
theorem pderivZbar_eq_zero_iff {ι : Type*} [Finite ι] [DecidableEq ι] (p : Poly ι) (i : ι) :
    MvPolynomial.pderiv (Sum.inr i) p = 0 ↔ ∀ α β, zcoeff p α β ≠ 0 → β i = 0 := by
  constructor
  · intro h α β hc
    by_contra hne
    have hpos : 1 ≤ β i := Nat.pos_of_ne_zero hne
    let β' : ι → ℕ := β - Pi.single i 1
    have hβ : β' + Pi.single i 1 = β := by
      funext j
      by_cases hij : j = i
      · subst hij
        simp [β', Nat.sub_add_cancel hpos]
      · simp [β', hij]
    have hz : zcoeff (MvPolynomial.pderiv (Sum.inr i) p) α β' = 0 := by
      rw [h, zcoeff_zero]
    rw [zcoeff_pderivZbar, hβ] at hz
    have hnat : ((β' i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β' i)
    exact hc ((mul_eq_zero.mp hz).resolve_right hnat)
  · intro h
    apply ext_coeff
    intro α β
    rw [zcoeff_pderivZbar, zcoeff_zero]
    have hne : ((β + Pi.single i (1 : ℕ) : ι → ℕ) i) ≠ 0 := by simp
    have hc : zcoeff p α (β + Pi.single i 1) = 0 := by
      by_contra hc'
      exact hne (h _ _ hc')
    rw [hc, zero_mul]

/-- `p : Poly ι` is holomorphic iff every formal barred partial derivative vanishes. -/
theorem isHolomorphic_iff_pderivZbar {ι : Type*} [Finite ι] [DecidableEq ι] (p : Poly ι) :
    IsHolomorphic p ↔ ∀ i : ι, MvPolynomial.pderiv (Sum.inr i) p = 0 := by
  rw [isHolomorphic_def]
  simp only [pderivZbar_eq_zero_iff]
  constructor
  · intro h i α β hc
    exact congrFun (h α β hc) i
  · intro h α β hc
    funext i
    exact h i α β hc

/-- `p : Poly (Fin m)` is holomorphic iff `dzbar j (toFn p) = 0` for all `j : Fin m`. -/
theorem isHolomorphic_iff_dzbar_toFn {m : ℕ} (p : Poly (Fin m)) :
    IsHolomorphic p ↔ ∀ j : Fin m, dzbar j (toFn p) = 0 := by
  rw [isHolomorphic_iff_pderivZbar]
  refine forall_congr' fun j => ?_
  rw [dzbar_toFn, toFn_eq_zero_iff]

/-- If `dzbar j (toFn p) = 0` on a nonempty open set `U ⊆ ℂᵐ` for all `j`, then `p` is
holomorphic. -/
theorem isHolomorphic_of_dzbar_toFn_eqOn_zero {m : ℕ} {p : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ j : Fin m, ∀ z ∈ U, dzbar j (toFn p) z = 0) :
    IsHolomorphic p := by
  rw [isHolomorphic_iff_pderivZbar]
  intro j
  refine eq_zero_of_toFn_eqOn_zero hU hne fun z hz => ?_
  rw [← dzbar_toFn]
  exact h j z hz

/-- `p : Poly (Fin n ⊕ Fin N)` is holomorphic on `ℂⁿ × ℂᴺ` iff all its `∂_{z̄_j}` and `∂_{θ̄_l}`
derivatives vanish identically. -/
theorem isHolomorphic_param_iff_dzbarDir {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    IsHolomorphic p ↔
      (∀ j : Fin n, dzbarDir (Cn.e j, (0 : Cn N)) (toFnParam p) = 0) ∧
      (∀ l : Fin N, dzbarDir ((0 : Cn n), Cn.e l) (toFnParam p) = 0) := by
  rw [isHolomorphic_iff_pderivZbar, Sum.forall]
  apply and_congr
  · refine forall_congr' fun j => ?_
    rw [dzbarDir_inl_toFnParam, toFnParam_eq_zero_iff]
  · refine forall_congr' fun l => ?_
    rw [dzbarDir_inr_toFnParam, toFnParam_eq_zero_iff]

/-- If `dz j (toFn p) = 0` and `dzbar j (toFn p) = 0`, no occurring monomial of `p` contains `z_j`
or `z̄_j` (`c84:aux:W2-flow` Step 9, `c84:lem:9.1` Step 3(a)). -/
theorem zcoeff_eq_zero_of_dz_dzbar_eq_zero {m : ℕ} {p : Poly (Fin m)} {j : Fin m}
    (hdz : dz j (toFn p) = 0) (hdzbar : dzbar j (toFn p) = 0)
    {α β : Fin m → ℕ} (hc : zcoeff p α β ≠ 0) : α j = 0 ∧ β j = 0 := by
  rw [dz_toFn, toFn_eq_zero_iff, pderivZ_eq_zero_iff] at hdz
  rw [dzbar_toFn, toFn_eq_zero_iff, pderivZbar_eq_zero_iff] at hdzbar
  exact ⟨hdz α β hc, hdzbar α β hc⟩

/-- Reality / Hermitian symmetry of coefficients: `toFn p` is real-valued (`conj (toFn p z) =
toFn p z`) on a nonempty open set `U ⊆ ℂᵐ` iff `c_{βα}(p) = conj (c_{αβ}(p))` for all `α, β`. -/
theorem zcoeff_conj_symm_iff_toFn_real {m : ℕ} (p : Poly (Fin m)) {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    (∀ z ∈ U, conj (toFn p z) = toFn p z) ↔
      ∀ α β : Fin m → ℕ, zcoeff p β α = conj (zcoeff p α β) := by
  have hpq : p = conjPoly p ↔ ∀ α β : Fin m → ℕ, zcoeff p β α = conj (zcoeff p α β) := by
    constructor
    · intro h α β
      have := congrArg (fun q => zcoeff q β α) h
      simpa [zcoeff_conjPoly] using this
    · intro h
      apply ext_coeff
      intro α β
      rw [zcoeff_conjPoly]
      have hαβ := congrArg (starRingEnd ℂ) (h α β)
      simpa using hαβ.symm
  rw [← hpq]
  constructor
  · intro hreal
    refine eq_of_toFn_eqOn hU hne fun z hz => ?_
    rw [toFn_conjPoly, hreal z hz]
  · intro hp z _
    have := congrArg (fun q => toFn q z) hp
    simpa [toFn_conjPoly] using this.symm

end Characterizations

end Poly

/-! ### Wirtinger derivatives of functions independent of a coordinate (`found:poly-coeff`) -/

section CoordinateIndependence

/-- If `f : Cn n → ℂ` is invariant under translations along `Cn.e s` (`∀ z c, f (z + c • Cn.e s) =
f z`), then `dz s f = 0`. No smoothness assumption is needed. -/
theorem dz_eq_zero_of_indep {n : ℕ} {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) :
    dz s f = 0 := by
  funext z
  by_cases hdf : DifferentiableAt ℝ f z
  · have hdir : ∀ c : ℂ, fderiv ℝ f z (c • Cn.e s) = 0 := by
      intro c
      let γ : ℝ → Cn n := fun t => z + (t : ℝ) • (c • Cn.e s)
      have hγ : HasDerivAt γ (c • Cn.e s) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (c • Cn.e s)).const_add z
      have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f z (c • Cn.e s)) 0 := by
        have hz0 : γ 0 = z := by simp [γ]
        have hfAt : HasFDerivAt f (fderiv ℝ f z) (γ 0) := by rw [hz0]; exact hdf.hasFDerivAt
        exact hfAt.comp_hasDerivAt 0 hγ
      have hconst : f ∘ γ = fun _ => f z := by
        funext t
        simp only [Function.comp_apply, γ]
        have hsmul : (t : ℝ) • (c • (Cn.e s : Cn n)) = ((t : ℂ) * c) • Cn.e s := by
          rw [← Complex.coe_smul, smul_smul]
        rw [hsmul, hind]
      rw [hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const 0 (f z))
    have h1 := hdir 1
    have hI := hdir Complex.I
    simp only [one_smul] at h1
    rw [dz_def, dzDir_def, h1, hI]
    simp
  · rw [dz_def, dzDir_def, fderiv_zero_of_not_differentiableAt hdf]
    simp

/-- If `f : Cn n → ℂ` is invariant under translations along `Cn.e s`, then `dzbar s f = 0`. -/
theorem dzbar_eq_zero_of_indep {n : ℕ} {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) :
    dzbar s f = 0 := by
  funext z
  have hconj : ∀ (w : Cn n) (c : ℂ), conj (f (w + c • Cn.e s)) = conj (f w) :=
    fun w c => congrArg (starRingEnd ℂ) (hind w c)
  have hdz := congrFun (dz_eq_zero_of_indep (f := fun w => conj (f w)) hconj) z
  have h := conj_dzbar s f z
  rw [hdz] at h
  exact (starRingEnd ℂ).injective (by simpa using h)

private theorem dz_indep_of_indep {n : ℕ} {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) (j : Fin n) :
    ∀ (z : Cn n) (c : ℂ), dz j f (z + c • Cn.e s) = dz j f z := by
  intro z c
  have hshift : (fun w => f (w + c • Cn.e s)) = f := funext fun w => hind w c
  have hfderiv : fderiv ℝ f (z + c • Cn.e s) = fderiv ℝ f z := by
    have hcomp : fderiv ℝ (fun w => f (w + c • Cn.e s)) z = fderiv ℝ f (z + c • Cn.e s) :=
      fderiv_comp_add_right (f := f) (c • Cn.e s)
    rwa [hshift, eq_comm] at hcomp
  simp only [dz_def, dzDir_def, hfderiv]

private theorem dzbar_indep_of_indep {n : ℕ} {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) (j : Fin n) :
    ∀ (z : Cn n) (c : ℂ), dzbar j f (z + c • Cn.e s) = dzbar j f z := by
  intro z c
  have hshift : (fun w => f (w + c • Cn.e s)) = f := funext fun w => hind w c
  have hfderiv : fderiv ℝ f (z + c • Cn.e s) = fderiv ℝ f z := by
    have hcomp : fderiv ℝ (fun w => f (w + c • Cn.e s)) z = fderiv ℝ f (z + c • Cn.e s) :=
      fderiv_comp_add_right (f := f) (c • Cn.e s)
    rwa [hshift, eq_comm] at hcomp
  simp only [dzbar_def, dzbarDir_def, hfderiv]

private theorem iterate_indep {n : ℕ} {T : (Cn n → ℂ) → Cn n → ℂ} {s : Fin n}
    (hT : ∀ g : Cn n → ℂ,
      (∀ (z : Cn n) (c : ℂ), g (z + c • Cn.e s) = g z) →
        ∀ (z : Cn n) (c : ℂ), T g (z + c • Cn.e s) = T g z)
    (k : ℕ) {f : Cn n → ℂ} (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) :
    ∀ (z : Cn n) (c : ℂ), (T^[k] f) (z + c • Cn.e s) = (T^[k] f) z := by
  induction k with
  | zero => exact hind
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

private theorem foldr_indep {n : ℕ} {D : Fin n → (Cn n → ℂ) → Cn n → ℂ} {s : Fin n}
    (hD : ∀ j (g : Cn n → ℂ),
      (∀ (z : Cn n) (c : ℂ), g (z + c • Cn.e s) = g z) →
        ∀ (z : Cn n) (c : ℂ), D j g (z + c • Cn.e s) = D j g z)
    (l : List (Fin n)) (exp : Fin n → ℕ) {f : Cn n → ℂ}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) :
    ∀ (z : Cn n) (c : ℂ), (l.foldr (fun j g => (D j)^[exp j] g) f) (z + c • Cn.e s) =
      (l.foldr (fun j g => (D j)^[exp j] g) f) z := by
  induction l with
  | nil => exact hind
  | cons a l' ih =>
      simp only [List.foldr_cons]
      exact iterate_indep (hD a) (exp a) ih

private theorem iterate_zero_preserve {n : ℕ} {T : (Cn n → ℂ) → Cn n → ℂ}
    (hT0 : T 0 = 0) (k : ℕ) : (T^[k]) (0 : Cn n → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hT0]

private theorem foldr_zero_preserve {n : ℕ} {D : Fin n → (Cn n → ℂ) → Cn n → ℂ}
    (hD0 : ∀ j, D j 0 = 0) (l : List (Fin n)) (exp : Fin n → ℕ) :
    l.foldr (fun j g => (D j)^[exp j] g) (0 : Cn n → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
      simp only [List.foldr_cons, ih]
      exact iterate_zero_preserve (hD0 a) (exp a)

private theorem foldr_eq_zero_of_mem_pos {n : ℕ} {D : Fin n → (Cn n → ℂ) → Cn n → ℂ} {s : Fin n}
    (hD0 : ∀ j, D j 0 = 0)
    (hDind : ∀ j (g : Cn n → ℂ),
      (∀ (z : Cn n) (c : ℂ), g (z + c • Cn.e s) = g z) →
        ∀ (z : Cn n) (c : ℂ), D j g (z + c • Cn.e s) = D j g z)
    (hDs : ∀ g : Cn n → ℂ, (∀ (z : Cn n) (c : ℂ), g (z + c • Cn.e s) = g z) → D s g = 0)
    {l : List (Fin n)} (hs : s ∈ l) {exp : Fin n → ℕ} (hpos : 0 < exp s)
    {f : Cn n → ℂ} (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) :
    l.foldr (fun j g => (D j)^[exp j] g) f = 0 := by
  induction l with
  | nil => cases hs
  | cons a l' ih =>
      simp only [List.foldr_cons]
      by_cases has : a = s
      · subst has
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, Function.iterate_succ_apply]
        have hind' := foldr_indep hDind l' exp hind
        rw [hDs _ hind']
        exact iterate_zero_preserve (hD0 a) k
      · have hs' : s ∈ l' := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
        rw [ih hs']
        exact iterate_zero_preserve (hD0 a) (exp a)

/-- If `f : Cn n → ℂ` is independent of coordinate `s` (`∀ z c, f (z + c • Cn.e s) = f z`), then
`wirt α β f = 0` whenever `0 < α s + β s` (`found:poly-coeff`). -/
theorem wirt_eq_zero_of_indep {n : ℕ} {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z)
    {α β : Fin n → ℕ} (hpos : 0 < α s + β s) :
    wirt α β f = 0 := by
  have hdz0 : ∀ j : Fin n, dz j (0 : Cn n → ℂ) = 0 := fun j => by
    funext z
    rw [dz_def, dzDir_def]
    have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
    rw [h0, fderiv_const_apply]
    simp
  have hdzbar0 : ∀ j : Fin n, dzbar j (0 : Cn n → ℂ) = 0 := fun j => by
    funext z
    rw [dzbar_def, dzbarDir_def]
    have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
    rw [h0, fderiv_const_apply]
    simp
  have hmem : s ∈ List.finRange n := List.mem_finRange s
  rw [wirt_def, wirtDir_def]
  change (List.finRange n).foldr (fun j g => (dz j)^[α j] g)
      ((List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) f) = 0
  by_cases hβ : 0 < β s
  · rw [foldr_eq_zero_of_mem_pos hdzbar0 (fun j _ hg => dzbar_indep_of_indep hg j)
      (fun _ hg => dzbar_eq_zero_of_indep hg) hmem hβ hind]
    exact foldr_zero_preserve hdz0 (List.finRange n) α
  · have hα : 0 < α s := by omega
    have hind' := foldr_indep (fun j _ hg => dzbar_indep_of_indep hg j) (List.finRange n) β hind
    exact foldr_eq_zero_of_mem_pos hdz0 (fun j _ hg => dz_indep_of_indep hg j)
      (fun _ hg => dz_eq_zero_of_indep hg) hmem hα hind'

/-- If `Poly.toFn p` is independent of coordinate `s`, no occurring monomial of `p` contains `z_s`
or `z̄_s`. -/
theorem Poly.zcoeff_eq_zero_of_toFn_indep {n : ℕ} {p : Poly (Fin n)} {s : Fin n}
    (hind : ∀ (z : Cn n) (c : ℂ), Poly.toFn p (z + c • Cn.e s) = Poly.toFn p z)
    {α β : Fin n → ℕ} (hc : Poly.zcoeff p α β ≠ 0) : α s = 0 ∧ β s = 0 :=
  Poly.zcoeff_eq_zero_of_dz_dzbar_eq_zero (dz_eq_zero_of_indep hind)
    (dzbar_eq_zero_of_indep hind) hc

end CoordinateIndependence

/-! ### Real multivariate polynomials on `ℝᵏ` (`found:poly-open-zero`, `found:poly-derivatives-zero`) -/

section RealPoly

/-- Two real polynomials in `k` variables that agree on a nonempty open subset `U ⊆ (Fin k → ℝ)`
are equal (`found:poly-open-zero`). -/
theorem mvPoly_real_eq_of_eval_eqOn_open {k : ℕ} {p q : MvPolynomial (Fin k) ℝ}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : ∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let s : Fin k → Set ℝ := fun i => Set.Ioo (x₀ i - r) (x₀ i + r)
  have hs : ∀ i : Fin k, (s i).Infinite := fun i => Set.Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs fun x hx => heq x (hball ?_)
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hxi : x i ∈ Set.Ioo (x₀ i - r) (x₀ i + r) := hx i (Set.mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩

/-- A real polynomial in `k` variables vanishing on a nonempty open subset `U ⊆ (Fin k → ℝ)` is
the zero polynomial. -/
theorem mvPoly_real_eq_zero_of_eval_eqOn_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 :=
  mvPoly_real_eq_of_eval_eqOn_open hU hne fun x hx => by simp [hzero x hx]

/-- `EuclideanSpace ℝ (Fin k)` version of `mvPoly_real_eq_zero_of_eval_eqOn_zero`. -/
theorem mvPoly_real_eq_zero_of_euclidean_open {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ x ∈ V, MvPolynomial.eval (fun i => x i) p = 0) : p = 0 := by
  let U : Set (Fin k → ℝ) := (fun x : Fin k → ℝ => WithLp.toLp 2 x) ⁻¹' V
  have hU : IsOpen U := hV.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨y₀, hy₀⟩ := hne
  have hUne : U.Nonempty := ⟨fun i => y₀ i, hy₀⟩
  exact mvPoly_real_eq_zero_of_eval_eqOn_zero hU hUne fun x hx => hzero (WithLp.toLp 2 x) hx

private theorem contDiff_mvPoly_real {k : ℕ} {m : WithTop ℕ∞} (p : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ m (fun x : Fin k → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have : (fun x : Fin k → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
        funext x; simp
      rw [this]
      exact contDiff_const
  | add p q hp hq =>
      have : (fun x : Fin k → ℝ => MvPolynomial.eval x (p + q)) =
          fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
        funext x; simp
      rw [this]
      exact hp.add hq
  | mul_X q i hq =>
      have : (fun x : Fin k → ℝ => MvPolynomial.eval x (q * MvPolynomial.X i)) =
          fun x => MvPolynomial.eval x q * x i := by
        funext x; simp
      rw [this]
      exact hq.mul (contDiff_apply ℝ ℝ i)

private theorem fderiv_mvPoly_real_single {k : ℕ} (i : Fin k) (p : MvPolynomial (Fin k) ℝ) :
    (fun x : Fin k → ℝ =>
      fderiv ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y p) x (Pi.single i 1)) =
      fun x => MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  funext x
  induction p using MvPolynomial.induction_on with
  | C a =>
      have hc : (fun y : Fin k → ℝ => MvPolynomial.eval y (MvPolynomial.C a)) = fun _ => a := by
        funext y; simp
      rw [hc, fderiv_const_apply, MvPolynomial.pderiv_C]
      simp
  | add p q hp hq =>
      have ha : (fun y : Fin k → ℝ => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q := by
        funext y; simp
      have hdp : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y p) x :=
        (contDiff_mvPoly_real (m := 1) p).differentiable (by norm_num) x
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPoly_real (m := 1) q).differentiable (by norm_num) x
      rw [ha, fderiv_fun_add hdp hdq]
      simp [hp, hq]
  | mul_X q j hq =>
      have hm : (fun y : Fin k → ℝ => MvPolynomial.eval y (q * MvPolynomial.X j)) =
          fun y => MvPolynomial.eval y q * y j := by
        funext y; simp
      have hdq : DifferentiableAt ℝ (fun y : Fin k → ℝ => MvPolynomial.eval y q) x :=
        (contDiff_mvPoly_real (m := 1) q).differentiable (by norm_num) x
      have hdj : DifferentiableAt ℝ (fun y : Fin k → ℝ => y j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).differentiableAt
      have hfj : fderiv ℝ (fun y : Fin k → ℝ => y j) x =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).fderiv
      rw [hm, fderiv_fun_mul hdq hdj]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hq, hfj,
        MvPolynomial.pderiv_mul, ContinuousLinearMap.proj_apply, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with hji <;> simp <;> ring

private def listDirVec {k : ℕ} : (L : List (Fin k)) → Fin L.length → (Fin k → ℝ)
  | [], r => r.elim0
  | i :: L', r => Fin.cons (α := fun _ => Fin k → ℝ) (Pi.single i (1 : ℝ)) (listDirVec L') r

private theorem foldr_fderiv_eq_iteratedFDeriv {k : ℕ} (L : List (Fin k))
    {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (x : Fin k → ℝ) :
    (L.foldr (fun i h y => fderiv ℝ h y (Pi.single i 1)) g) x =
      iteratedFDeriv ℝ L.length g x (listDirVec L) := by
  induction L generalizing x with
  | nil =>
      simp [listDirVec]
  | cons i L' ih =>
      simp only [List.foldr_cons, List.length_cons]
      have hfun : L'.foldr (fun j h y => fderiv ℝ h y (Pi.single j 1)) g =
          fun y => iteratedFDeriv ℝ L'.length g y (listDirVec L') :=
        funext fun y => ih y
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ L'.length g) x :=
        ((hg.iteratedFDeriv_right (i := L'.length) (m := (1 : WithTop ℕ∞))
          (by simp)).differentiable (by norm_num)) x
      have hsucc := hdiff.iteratedFDeriv_succ_apply_left' (m := listDirVec (i :: L'))
      simpa [listDirVec] using hsucc.symm

private theorem foldr_flatMap_replicate_pderiv {k : ℕ} (l : List (Fin k)) (α : Fin k → ℕ)
    (p : MvPolynomial (Fin k) ℝ) :
    (l.flatMap fun i => List.replicate (α i) i).foldr (fun i q => MvPolynomial.pderiv i q) p =
      l.foldr (fun i q => (MvPolynomial.pderiv i)^[α i] q) p := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
      simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, ih]
      have hrep : ∀ n (q : MvPolynomial (Fin k) ℝ),
          (List.replicate n a).foldr (fun i r => MvPolynomial.pderiv i r) q =
            ((MvPolynomial.pderiv a)^[n]) q := by
        intro n q
        induction n with
        | zero => rfl
        | succ n ihn => simp [List.replicate_succ, ihn, Function.iterate_succ_apply']
      exact hrep (α a) _

private theorem foldr_pderiv_eval {k : ℕ} (L : List (Fin k)) (p : MvPolynomial (Fin k) ℝ) :
    L.foldr (fun i h y => fderiv ℝ h y (Pi.single i 1))
      (fun y : Fin k → ℝ => MvPolynomial.eval y p) =
      fun y => MvPolynomial.eval y (L.foldr (fun i q => MvPolynomial.pderiv i q) p) := by
  induction L with
  | nil => rfl
  | cons i L' ih =>
      simp only [List.foldr_cons, ih]
      exact fderiv_mvPoly_real_single i _

/-- A real polynomial in `k` variables all of whose iterated Fréchet derivatives vanish at a point
`x₀ : Fin k → ℝ` is the zero polynomial (`found:poly-derivatives-zero`). -/
theorem mvPoly_real_eq_zero_of_iteratedFDeriv_zero {k : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (x₀ : Fin k → ℝ)
    (h : ∀ m : ℕ, iteratedFDeriv ℝ m (fun x => MvPolynomial.eval x p) x₀ = 0) :
    p = 0 := by
  let shiftR : (Fin k → ℝ) → MvPolynomial (Fin k) ℝ → MvPolynomial (Fin k) ℝ :=
    fun a r => MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) r
  have hshiftEval : ∀ (a y : Fin k → ℝ) (r : MvPolynomial (Fin k) ℝ),
      MvPolynomial.eval y (shiftR a r) = MvPolynomial.eval (y + a) r := by
    intro a y r
    induction r using MvPolynomial.induction_on with
    | C c => simp [shiftR]
    | add r₁ r₂ hr₁ hr₂ =>
        have ha : shiftR a (r₁ + r₂) = shiftR a r₁ + shiftR a r₂ := by simp [shiftR]
        rw [ha, map_add, hr₁, hr₂, map_add]
    | mul_X r₁ i hr₁ =>
        have hm : shiftR a (r₁ * MvPolynomial.X i) =
            shiftR a r₁ * (MvPolynomial.X i + MvPolynomial.C (a i)) := by
          simp [shiftR]
        rw [hm, map_mul, hr₁, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, map_mul,
          MvPolynomial.eval_X, Pi.add_apply]
  let q : MvPolynomial (Fin k) ℝ := shiftR x₀ p
  have hq : q = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [AddMonoidAlgebra.coeff_zero]
    let L : List (Fin k) := (List.finRange k).flatMap fun i => List.replicate (d i) i
    have hzero : MvPolynomial.eval 0 (L.foldr (fun i r => MvPolynomial.pderiv i r) q) = 0 := by
      have h1 := congrFun (foldr_pderiv_eval L q) 0
      rw [← h1, foldr_fderiv_eq_iteratedFDeriv L (contDiff_mvPoly_real q) 0]
      have hshift : (fun y : Fin k → ℝ => MvPolynomial.eval y q) =
          fun y => MvPolynomial.eval (y + x₀) p := funext fun y => hshiftEval x₀ y p
      rw [hshift,
        iteratedFDeriv_comp_add_right (f := fun x => MvPolynomial.eval x p) L.length x₀ 0,
        zero_add, h L.length]
      simp
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, foldr_flatMap_replicate_pderiv]
      at hzero
    have hc := coeff_foldr_iterate_pderiv (g := id) Function.injective_id
      (List.nodup_finRange k) (fun i => d i) q (d := 0) (fun _ _ => rfl)
    simp only [id_eq, zero_add, list_finRange_map_sum, list_finRange_map_prod] at hc
    rw [hc] at hzero
    have hd : (∑ j : Fin k, Finsupp.single j (d j)) = d := by
      ext i
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, eq_comm]
    rw [hd] at hzero
    have hprod : (∏ j : Fin k, ((d j).factorial : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      exact_mod_cast (Nat.factorial_pos (d j)).ne'
    exact (mul_eq_zero.mp hzero).resolve_right hprod
  have hcancel : shiftR (-x₀) q = p := by
    let φ : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ :=
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C ((-x₀) i))).comp
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (x₀ i)))
    have hφ : φ = AlgHom.id ℝ (MvPolynomial (Fin k) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ, add_assoc]
    exact congrArg (fun ψ : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ => ψ p) hφ
  have h0 : shiftR (-x₀) 0 = 0 := by simp [shiftR]
  rw [hq, h0] at hcancel
  exact hcancel.symm

/-- `EuclideanSpace ℝ (Fin k)` version of `mvPoly_real_eq_zero_of_iteratedFDeriv_zero`. -/
theorem mvPoly_real_eq_zero_of_euclidean_iteratedFDeriv_zero {k : ℕ}
    {p : MvPolynomial (Fin k) ℝ} (x₀ : EuclideanSpace ℝ (Fin k))
    (h : ∀ m : ℕ, iteratedFDeriv ℝ m
      (fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun i => x i) p) x₀ = 0) :
    p = 0 := by
  let L : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap
  refine mvPoly_real_eq_zero_of_iteratedFDeriv_zero (fun i => x₀ i) fun m => ?_
  have hcomp : (fun y : Fin k → ℝ => MvPolynomial.eval y p) =
      (fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun i => x i) p) ∘ L := rfl
  have hg : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun i => x i) p) := by
    have : (fun x : EuclideanSpace ℝ (Fin k) => MvPolynomial.eval (fun i => x i) p) =
        (fun y : Fin k → ℝ => MvPolynomial.eval y p) ∘ (EuclideanSpace.equiv (Fin k) ℝ) := rfl
    rw [this]
    exact (contDiff_mvPoly_real p).comp (EuclideanSpace.equiv (Fin k) ℝ).contDiff
  have hLx₀ : L (fun i => x₀ i) = x₀ := by
    apply (EuclideanSpace.equiv (Fin k) ℝ).injective
    rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hg (fun i => x₀ i) (by simp), hLx₀, h m]
  ext vs
  simp

end RealPoly

end Catlin

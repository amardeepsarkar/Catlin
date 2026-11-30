import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.KmapStructure
import Catlin.C84.W2a.KmapComp
import Catlin.C84.W2a.Subst
import Catlin.C84.W2a.MonomialCalculus
import Catlin.Cited.ChainHolomorphic

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem lambdaBlockDiag_inv {n : ℕ} {Λ : Fin n → WithTop ℝ}
    {C₀ : Matrix (Fin n) (Fin n) ℂ} (hC₀ : IsUnit C₀) (hdiag : LambdaBlockDiag Λ C₀) :
    LambdaBlockDiag Λ C₀⁻¹ := by
  classical
  have hdet : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp hC₀
  intro k₀ j hne
  let w : Fin n → ℂ := fun m => if Λ m = Λ j then 0 else C₀⁻¹ m j
  have hw0 : C₀.mulVec w = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
    by_cases hkj : Λ k = Λ j
    · refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmj : Λ m = Λ j
      · simp [hmj]
      · have hmk : Λ m ≠ Λ k := fun h => hmj (h.trans hkj)
        simp [hmj, hdiag k m hmk]
    · have hsum : (∑ m : Fin n, C₀ k m * (if Λ m = Λ j then 0 else C₀⁻¹ m j)) =
          (C₀ * C₀⁻¹) k j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmj : Λ m = Λ j
        · have hmk : Λ m ≠ Λ k := fun h => hkj (h.symm.trans hmj)
          simp [hmj, hdiag k m hmk]
        · simp [hmj]
      rw [hsum, Matrix.mul_nonsing_inv C₀ hdet]
      have hne_idx : k ≠ j := fun h => hkj (h ▸ rfl)
      simp [hne_idx]
  have hw_eq : w = 0 := by
    calc
      w = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec w := (Matrix.one_mulVec w).symm
      _ = (C₀⁻¹ * C₀).mulVec w := by rw [Matrix.nonsing_inv_mul C₀ hdet]
      _ = C₀⁻¹.mulVec (C₀.mulVec w) := by rw [← Matrix.mulVec_mulVec]
      _ = C₀⁻¹.mulVec 0 := by rw [hw0]
      _ = 0 := Matrix.mulVec_zero C₀⁻¹
  have hk₀ : Λ k₀ ≠ Λ j := hne.symm
  have hval := congrFun hw_eq k₀
  simpa [w, hk₀] using hval

private theorem dependsOnZParam_iff_support {n N : ℕ} (S : Set (Fin n))
    (p : Poly (Fin n ⊕ Fin N)) :
    DependsOnZParam S p ↔
      ∀ d ∈ p.support, ∀ i : Fin n, i ∉ S →
        d (Sum.inl (Sum.inl i)) = 0 ∧ d (Sum.inr (Sum.inl i)) = 0 := by
  constructor
  · intro hp d hd i hi
    have hd_ne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
      ext s
      rcases s with (j | l) | (j | l) <;> rfl
    have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
      rwa [Poly.zcoeffParam, Poly.zcoeff, hbi]
    exact hp α β γ δ hc i hi
  · intro h α β γ δ hc i hi
    have hd : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr hc
    exact h _ hd i hi

private theorem dependsOnZParam_C {n N : ℕ} (S : Set (Fin n)) (c : ℂ) :
    DependsOnZParam S (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i _
  have hd0 : d = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    simp [Ne.symm hne] at hd
  subst hd0
  simp

private theorem dependsOnZParam_mul {n N : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) (hq : DependsOnZParam S q) : DependsOnZParam S (p * q) := by
  classical
  rw [dependsOnZParam_iff_support] at hp hq ⊢
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) i hi
  have hd₂ := hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) i hi
  rw [← hsum]
  simp [hd₁.1, hd₁.2, hd₂.1, hd₂.2]

private theorem dependsOnZParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (Fin n)} {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ a ∈ s, DependsOnZParam S (f a)) :
    DependsOnZParam S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZParam_zParam {n N : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∈ S) :
    DependsOnZParam S (Poly.zParam j : Poly (Fin n ⊕ Fin N)) := by
  classical
  rw [dependsOnZParam_iff_support]
  intro d hd i hi
  change d ∈ (MvPolynomial.X (Sum.inl (Sum.inl j)) : Poly (Fin n ⊕ Fin N)).support at hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  have hji : Sum.inl (Sum.inl j) ≠ (Sum.inl (Sum.inl i) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) := by
    intro h
    exact hi (Sum.inl.inj (Sum.inl.inj h) ▸ hj)
  simp [hji]

private theorem isHolomorphicInZ_zero {n N : ℕ} :
    (0 : Poly (Fin n ⊕ Fin N)).IsHolomorphicInZ := by
  simpa using Poly.isHolomorphicInZ_C (n := n) (N := N) 0

private theorem isHolomorphicInZ_one {n N : ℕ} :
    (1 : Poly (Fin n ⊕ Fin N)).IsHolomorphicInZ := by
  simpa using Poly.isHolomorphicInZ_C (n := n) (N := N) 1

private theorem isHolomorphicInZ_sub {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (hq : q.IsHolomorphicInZ) :
    (p - q).IsHolomorphicInZ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q, MvPolynomial.smul_eq_C_mul]
  exact hp.add ((Poly.isHolomorphicInZ_C (-1)).mul hq)

private theorem isHolomorphicInZ_pow {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) : ∀ m : ℕ, (p ^ m).IsHolomorphicInZ
  | 0 => by simpa using isHolomorphicInZ_one
  | m + 1 => by
    rw [pow_succ]
    exact (isHolomorphicInZ_pow hp m).mul hp

private theorem isHolomorphicInZ_finset_prod {n N : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Poly (Fin n ⊕ Fin N))
    (hg : ∀ a ∈ s, (g a).IsHolomorphicInZ) :
    (∏ a ∈ s, g a).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isHolomorphicInZ_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_finset_sum {n N : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Poly (Fin n ⊕ Fin N))
    (hg : ∀ a ∈ s, (g a).IsHolomorphicInZ) :
    (∑ a ∈ s, g a).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isHolomorphicInZ_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem toFnParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (p - q) x = Poly.toFnParam p x - Poly.toFnParam q x := by
  simp [Poly.toFnParam, Poly.zeval]

private noncomputable abbrev substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) :
    (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n ⊕ Fin N) :=
  Sum.elim
    (Sum.elim F (Poly.theta : Fin N → Poly (Fin n ⊕ Fin N)))
    (Sum.elim (fun i => Poly.conjPoly (F i))
      (Poly.thetabar : Fin N → Poly (Fin n ⊕ Fin N)))

private theorem isHolomorphicInZ_aeval_substVar {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} (hp : p.IsHolomorphicInZ)
    {F : Fin n → Poly (Fin n ⊕ Fin N)} (hF : ∀ i : Fin n, (F i).IsHolomorphicInZ) :
    (MvPolynomial.aeval (substVar F) p).IsHolomorphicInZ := by
  classical
  have hsum : MvPolynomial.aeval (substVar F) p =
      ∑ d ∈ p.support, (MvPolynomial.aeval (substVar F)) (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  refine isHolomorphicInZ_finset_sum p.support _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (Poly.isHolomorphicInZ_C (p.coeff d)).mul ?_
  refine isHolomorphicInZ_finset_prod d.support _ fun s hs => ?_
  refine isHolomorphicInZ_pow ?_ (d s)
  rcases s with (i | l) | (i | l)
  · simp only [substVar, Sum.elim_inl]
    exact hF i
  · simp only [substVar, Sum.elim_inl, Sum.elim_inr]
    exact Poly.isHolomorphicInZ_theta l
  · exfalso
    let α : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hbi : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
      ext x; rcases x with (j | m) | (j | m) <;> rfl
    have hc : Poly.zcoeffParam p α β γ δ ≠ 0 := by
      rw [Poly.zcoeffParam, Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    have hβ : β = 0 := hp α β γ δ hc
    exact (Finsupp.mem_support_iff.mp hs) (congrFun hβ i)
  · simp only [substVar, Sum.elim_inr]
    exact Poly.isHolomorphicInZ_thetabar l

private theorem toFnParam_aeval_substVar {n N : ℕ}
    (F : Fin n → Poly (Fin n ⊕ Fin N)) (q : Poly (Fin n ⊕ Fin N))
    (u z : Cn n) (θ : Cn N)
    (hu : ∀ j : Fin n, u j = Poly.toFnParam (F j) (z, θ)) :
    Poly.toFnParam (MvPolynomial.aeval (substVar F) q) (z, θ) =
      Poly.toFnParam q (u, θ) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.toFnParam_C, Poly.toFnParam_C]
  | add p r hp hr =>
    rw [map_add, Poly.toFnParam_add, Poly.toFnParam_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, Poly.toFnParam_mul, Poly.toFnParam_mul, ih]
    congr 1
    rw [MvPolynomial.aeval_X]
    rcases s with (j | l) | (j | l)
    · simp only [substVar, Sum.elim_inl, ← hu j]
      exact (Poly.toFnParam_zParam j (u, θ)).symm
    · simp only [substVar, Sum.elim_inl, Sum.elim_inr, Poly.toFnParam_theta]
      exact (Poly.toFnParam_theta l (u, θ)).symm
    · simp only [substVar, Sum.elim_inr, Sum.elim_inl, Poly.toFnParam_conjPoly, ← hu j]
      exact (Poly.toFnParam_zbarParam j (u, θ)).symm
    · simp only [substVar, Sum.elim_inr, Poly.toFnParam_thetabar]
      exact (Poly.toFnParam_thetabar l (u, θ)).symm

private theorem hclass_finset_sum {n N : ℕ} {Ls : ParamWeight n} {t : ℝ} {ι : Type*}
    (s : Finset ι) (g : ι → Poly (Fin n ⊕ Fin N))
    (hg : ∀ a ∈ s, g a ∈ Ls.hclass N t) :
    (∑ a ∈ s, g a) ∈ Ls.hclass N t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_HclassParam Ls.recip Ls.eps t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (monomialCalculus Ls (g a) (∑ b ∈ s, g b) t t).1.2 rfl
      (hg a (Finset.mem_insert_self a s))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private theorem hclass_sub {n N : ℕ} {Ls : ParamWeight n} {t : ℝ}
    {p q : Poly (Fin n ⊕ Fin N)} (hp : p ∈ Ls.hclass N t) (hq : q ∈ Ls.hclass N t) :
    p - q ∈ Ls.hclass N t := by
  have hneg : -q ∈ Ls.hclass N t := by
    rw [← neg_one_smul ℂ q]
    exact HclassParam.smul (-1 : ℂ) hq
  rw [sub_eq_add_neg]
  exact (monomialCalculus Ls p (-q) t t).1.2 rfl hp hneg

private theorem zcoeffParam_finset_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ a ∈ s, g a) α β γ δ = ∑ a ∈ s, Poly.zcoeffParam (g a) α β γ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.zcoeffParam, Poly.zcoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_mul_zParam_zero {n N : ℕ} (q : Poly (Fin n ⊕ Fin N))
    (j : Fin n) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (q * Poly.zParam j) 0 0 γ δ = 0 := by
  classical
  rw [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = Poly.biIdx (Sum.elim (0 : Fin n → ℕ) γ) (Sum.elim (0 : Fin n → ℕ) δ) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hj0 : (x.1 + x.2) (Sum.inl (Sum.inl j)) = 0 := by
    rw [hsum]
    rfl
  have hx2_zero : x.2 (Sum.inl (Sum.inl j)) = 0 := by
    simp only [Finsupp.add_apply] at hj0
    omega
  have hX1 : (Poly.zParam j : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.zParam j : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) := by
    simpa using hX1
  rw [hX, MvPolynomial.coeff_monomial]
  have hne : Finsupp.single (Sum.inl (Sum.inl j)) 1 ≠ x.2 := by
    intro heq
    have h1 := congrArg (fun d => d (Sum.inl (Sum.inl j))) heq
    simp [hx2_zero] at h1
  simp [hne]

private noncomputable def hatPsiPoly {n N : ℕ} (Npoly : Fin n → Poly (Fin n ⊕ Fin N)) :
    Fin n → Poly (Fin n ⊕ Fin N) :=
  WellFounded.fix (measure (fun k : Fin n => n - k.val)).wf fun k rec =>
    Poly.zParam k -
      MvPolynomial.aeval
        (substVar fun j =>
          if h : k.val + 1 ≤ j.val then
            rec j (by change n - j.val < n - k.val; omega)
          else 0)
        (Npoly k)

private theorem hatPsiPoly_eq {n N : ℕ} (Npoly : Fin n → Poly (Fin n ⊕ Fin N)) (k : Fin n) :
    hatPsiPoly Npoly k =
      Poly.zParam k -
        MvPolynomial.aeval
          (substVar fun j => if k.val + 1 ≤ j.val then hatPsiPoly Npoly j else 0)
          (Npoly k) := by
  conv_lhs => unfold hatPsiPoly; rw [WellFounded.fix_eq]
  have hfun :
      (fun j : Fin n =>
        if h : k.val + 1 ≤ j.val then hatPsiPoly Npoly j else 0) =
      (fun j : Fin n =>
        if k.val + 1 ≤ j.val then hatPsiPoly Npoly j else 0) := by
    funext j
    by_cases h : k.val + 1 ≤ j.val <;> simp [h]
  change Poly.zParam k -
      MvPolynomial.aeval
        (substVar fun j : Fin n =>
          if h : k.val + 1 ≤ j.val then hatPsiPoly Npoly j else 0)
        (Npoly k) = _
  rw [hfun]

/-- [c84:aux:W2-inverse] Every `Φ ∈ 𝒦(Λ*)` (`N ≥ 0`) admits a two-sided fiberwise inverse
`Ψ = Φ⁻¹ ∈ 𝒦(Λ*)`, each slice `Φ_θ` is a bijection of `ℂⁿ`, and `θ`-independence is preserved. -/
theorem KmapInv {n N : ℕ} (Ls : ParamWeight n) {Φ : Cn n × Cn N → Cn n}
    (hΦ : Φ ∈ Ls.kmaps N) :
    ∃ Ψ ∈ Ls.kmaps N,
      (∀ (z : Cn n) (θ : Cn N), Φ (Ψ (z, θ), θ) = z) ∧
      (∀ (w : Cn n) (θ : Cn N), Ψ (Φ (w, θ), θ) = w) ∧
      (∀ θ : Cn N, Function.Bijective (paramSlice Φ θ)) ∧
      Ψ = kmapInv Φ ∧
      ((∀ (z : Cn n) (θ₁ θ₂ : Cn N), Φ (z, θ₁) = Φ (z, θ₂)) →
        ∀ (z : Cn n) (θ₁ θ₂ : Cn N), Ψ (z, θ₁) = Ψ (z, θ₂)) := by
  obtain ⟨⟨P, c, R, C₀, hP, hc, hdep, hC₀_eq, hC₀_diag, _, hC₀_unit, _⟩, _, hLift⟩ :=
    KmapStructure Ls hΦ
  -- Step 1: `C₀⁻¹` is invertible and `Λ`-block-diagonal, so `A(z) = C₀⁻¹ z` lies in `𝒦(Λ) ⊂ 𝒦(Λ*)`.
  let A : Cn n × Cn N → Cn n := fun x => psiMap C₀⁻¹ x.1
  have step1 :
      IsUnit C₀⁻¹ ∧
      LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) C₀⁻¹ ∧
      psiMap C₀⁻¹ ∈ Ls.base.kmaps ∧
      A ∈ Ls.kmaps N ∧
      (∀ u : Cn n, psiMap C₀ (psiMap C₀⁻¹ u) = u) ∧
      (∀ u : Cn n, psiMap C₀⁻¹ (psiMap C₀ u) = u) := by
    have hdet : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp hC₀_unit
    have hinv_unit : IsUnit C₀⁻¹ :=
      ⟨⟨C₀⁻¹, C₀, Matrix.nonsing_inv_mul C₀ hdet, Matrix.mul_nonsing_inv C₀ hdet⟩, rfl⟩
    have hinv_diag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) C₀⁻¹ :=
      lambdaBlockDiag_inv hC₀_unit hC₀_diag
    have hinv_recip_diag : ∀ k j : Fin n, Ls.base.recip j ≠ Ls.base.recip k → C₀⁻¹ k j = 0 := by
      intro k j hne
      apply hinv_diag k j
      intro hlam
      have hreal : Ls.lam j = Ls.lam k := WithTop.coe_inj.mp hlam
      apply hne
      simp only [CnWeight.recip_apply]
      exact congrArg Inv.inv hreal
    have hpsi_mem : psiMap C₀⁻¹ ∈ Ls.base.kmaps :=
      psiMap_mem_Kmaps hinv_unit hinv_recip_diag
    have hA_mem : A ∈ Ls.kmaps N := hLift (psiMap C₀⁻¹) hpsi_mem
    have hleft : ∀ u : Cn n, psiMap C₀ (psiMap C₀⁻¹ u) = u := by
      intro u
      rw [← psiMap_mul, Matrix.mul_nonsing_inv C₀ hdet, psiMap_one]
    have hright : ∀ u : Cn n, psiMap C₀⁻¹ (psiMap C₀ u) = u := by
      intro u
      rw [← psiMap_mul, Matrix.nonsing_inv_mul C₀ hdet, psiMap_one]
    exact ⟨hinv_unit, hinv_diag, hpsi_mem, hA_mem, hleft, hright⟩
  -- Step 2: `hatΦ := A ∘ Φ ∈ 𝒦(Λ*)` satisfies `hatΦ_k(w, θ) = w_k + 𝒩_k(w, θ)` where `𝒩_k` depends
  -- only on `w_j` with `λ_j > λ_k`, hence `j > k`.
  let hatΦ : Cn n × Cn N → Cn n := kmapComp A Φ
  let Npoly : Fin n → Poly (Fin n ⊕ Fin N) :=
    fun k => (∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * P m) - Poly.zParam k
  have hC₀_inv_zero : ∀ k m : Fin n, Ls.lam m ≠ Ls.lam k → C₀⁻¹ k m = 0 := by
    intro k m hne
    exact step1.2.1 k m (fun h => hne (WithTop.coe_inj.mp h))
  let hat_c : Fin n → Fin n → Poly (Fin n ⊕ Fin N) :=
    fun k j => ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * c m j
  have hNpoly_decomp : ∀ k : Fin n,
      Npoly k = (∑ j ∈ Finset.univ.erase k, hat_c k j * Poly.zParam j) +
        ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * R m ∧
      (∀ j : Fin n, Ls.lam j < Ls.lam k → hat_c k j = 0) ∧
      (∀ j : Fin n, Ls.lam j = Ls.lam k → j ≠ k → hat_c k j = 0) := by
    intro k
    have hdet : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp hC₀_unit
    have hlt : ∀ j : Fin n, Ls.lam j < Ls.lam k → hat_c k j = 0 := by
      intro j hjk
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmk : Ls.lam m = Ls.lam k
      · have hjm : Ls.lam j < Ls.lam m := hjk.trans_eq hmk.symm
        rw [(hc m j).2.2.2.1 hjm, mul_zero]
      · rw [hC₀_inv_zero k m hmk, map_zero, zero_mul]
    have heq_block : ∀ j : Fin n, Ls.lam j = Ls.lam k →
        hat_c k j = MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) k j) := by
      intro j hjk
      have hsum : hat_c k j = ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m * C₀ m j) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmk : Ls.lam m = Ls.lam k
        · have hjm : Ls.lam j = Ls.lam m := hjk.trans hmk.symm
          rw [(hC₀_eq m j).1 hjm, ← map_mul]
        · rw [hC₀_inv_zero k m hmk, zero_mul, map_zero, zero_mul]
      rw [hsum, ← map_sum]
      congr 1
      change (C₀⁻¹ * C₀) k j = (1 : Matrix (Fin n) (Fin n) ℂ) k j
      rw [Matrix.nonsing_inv_mul C₀ hdet]
    have heq_ne : ∀ j : Fin n, Ls.lam j = Ls.lam k → j ≠ k → hat_c k j = 0 := by
      intro j hjk hne
      rw [heq_block j hjk]
      have hkj : k ≠ j := hne.symm
      simp [hkj]
    have hdiag_kk : hat_c k k = 1 := by
      simpa using heq_block k rfl
    have hexpand : ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * P m =
        (∑ j : Fin n, hat_c k j * Poly.zParam j) +
          ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * R m := by
      have h1 : ∀ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * P m =
          (∑ j : Fin n, MvPolynomial.C (C₀⁻¹ k m) * c m j * Poly.zParam j) +
            MvPolynomial.C (C₀⁻¹ k m) * R m := by
        intro m
        rw [(hP m).2.2.2.1, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    have hsplit : ∑ j : Fin n, hat_c k j * Poly.zParam j =
        Poly.zParam k + ∑ j ∈ Finset.univ.erase k, hat_c k j * Poly.zParam j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag_kk, one_mul]
    refine ⟨?_, hlt, heq_ne⟩
    dsimp only [Npoly]
    rw [hexpand, hsplit]
    ring
  have step2 :
      hatΦ ∈ Ls.kmaps N ∧
      (∀ (k : Fin n) (w : Cn n) (θ : Cn N),
        hatΦ (w, θ) k = w k + Poly.toFnParam (Npoly k) (w, θ)) ∧
      (∀ k : Fin n, DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Npoly k)) ∧
      (∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (Npoly k)) := by
    have hhatΦ_mem : hatΦ ∈ Ls.kmaps N := KmapComp Ls step1.2.2.2.1 hΦ
    have hhatΦ_eq : ∀ (k : Fin n) (w : Cn n) (θ : Cn N),
        hatΦ (w, θ) k = w k + Poly.toFnParam (Npoly k) (w, θ) := by
      intro k w θ
      have hsub : Poly.toFnParam (Npoly k) (w, θ) =
          (∑ m : Fin n, C₀⁻¹ k m * Φ (w, θ) m) - w k := by
        dsimp only [Npoly]
        rw [toFnParam_sub, Poly.toFnParam_zParam]
        congr 1
        simp only [Poly.toFnParam, Poly.zeval, map_sum, map_mul, MvPolynomial.eval_C]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        exact (congrFun (hP m).2.2.1 (w, θ)).symm
      rw [hsub]
      change (∑ m : Fin n, C₀⁻¹ k m * Φ (w, θ) m) = _
      ring
    have hdep_lam : ∀ k : Fin n, DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Npoly k) := by
      intro k
      obtain ⟨hdec, hlt, heq_ne⟩ := hNpoly_decomp k
      rw [hdec]
      refine DependsOnZParam.add ?_ ?_
      · refine dependsOnZParam_finset_sum (Finset.univ.erase k) fun j hj => ?_
        have hj_ne : j ≠ k := Finset.ne_of_mem_erase hj
        rcases lt_trichotomy (Ls.lam j) (Ls.lam k) with hjk | hjk | hkj
        · rw [hlt j hjk, zero_mul]
          exact dependsOnZParam_zero _
        · rw [heq_ne j hjk hj_ne, zero_mul]
          exact dependsOnZParam_zero _
        · refine dependsOnZParam_mul ?_ (dependsOnZParam_zParam hkj)
          refine dependsOnZParam_finset_sum Finset.univ fun m _ => ?_
          exact dependsOnZParam_mul (dependsOnZParam_C _ _)
            (((hc m j).2.1).mono (Set.empty_subset _))
      · refine dependsOnZParam_finset_sum Finset.univ fun m _ => ?_
        by_cases hmk : Ls.lam m = Ls.lam k
        · refine dependsOnZParam_mul (dependsOnZParam_C _ _) ?_
          exact (hdep m).1.mono fun i hi => by
            change Ls.lam k < Ls.lam i
            have hi' : Ls.lam m < Ls.lam i := hi
            linarith
        · rw [hC₀_inv_zero k m hmk, map_zero, zero_mul]
          exact dependsOnZParam_zero _
    have hdep_idx : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (Npoly k) := by
      intro k
      refine (hdep_lam k).mono fun j hj => ?_
      change k.val + 1 ≤ j.val
      have hlt_lam : Ls.lam k < Ls.lam j := hj
      by_contra hle
      have hjk : j ≤ k := Fin.le_def.mpr (by omega)
      exact not_le_of_gt hlt_lam (Ls.base.mono hjk)
    exact ⟨hhatΦ_mem, hhatΦ_eq, hdep_lam, hdep_idx⟩
  -- Step 3: `𝒩_k = hatΦ_k - w_k ∈ ℋ(1/λ_k; Λ*)` is holomorphic in `w` and every monomial contains some `w_j`.
  have step3 :
      ∀ k : Fin n,
        Npoly k ∈ Ls.hclass N (Ls.recip k) ∧
        (Npoly k).IsHolomorphicInZ ∧
        (∀ α β γ δ, Poly.zcoeffParam (Npoly k) α β γ δ ≠ 0 → α ≠ 0) ∧
        (∀ θ : Cn N, Poly.toFnParam (Npoly k) (0, θ) = 0) := by
    intro k
    have hz_mem : (Poly.zParam k : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip k) := by
      simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ
          (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
          (Sum.inl (Sum.inl k)))
    have hsum_mem : (∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * P m) ∈ Ls.hclass N (Ls.recip k) := by
      refine hclass_finset_sum Finset.univ _ fun m _ => ?_
      by_cases hmk : Ls.lam m = Ls.lam k
      · have hrec : Ls.recip m = Ls.recip k := by
          simp only [ParamWeight.recip, CnWeight.recip_apply, ParamWeight.lam] at hmk ⊢
          exact congrArg Inv.inv hmk
        rw [← MvPolynomial.smul_eq_C_mul, ← hrec]
        exact HclassParam.smul (C₀⁻¹ k m) (hP m).1
      · rw [hC₀_inv_zero k m hmk, map_zero, zero_mul]
        exact zero_mem_HclassParam Ls.recip Ls.eps (Ls.recip k)
    have hN_mem : Npoly k ∈ Ls.hclass N (Ls.recip k) := hclass_sub hsum_mem hz_mem
    have hN_hol : (Npoly k).IsHolomorphicInZ := by
      refine isHolomorphicInZ_sub ?_ (Poly.isHolomorphicInZ_zParam k)
      refine isHolomorphicInZ_finset_sum Finset.univ _ fun m _ => ?_
      exact (Poly.isHolomorphicInZ_C (C₀⁻¹ k m)).mul (hP m).2.1
    have hN_monom : ∀ α β γ δ, Poly.zcoeffParam (Npoly k) α β γ δ ≠ 0 → α ≠ 0 := by
      intro α β γ δ hc_ne hα0
      have hβ0 : β = 0 := hN_hol α β γ δ hc_ne
      subst hα0; subst hβ0
      apply hc_ne
      rw [(hNpoly_decomp k).1]
      have hadd : Poly.zcoeffParam
          ((∑ j ∈ Finset.univ.erase k, hat_c k j * Poly.zParam j) +
            ∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * R m) 0 0 γ δ =
          Poly.zcoeffParam (∑ j ∈ Finset.univ.erase k, hat_c k j * Poly.zParam j) 0 0 γ δ +
            Poly.zcoeffParam (∑ m : Fin n, MvPolynomial.C (C₀⁻¹ k m) * R m) 0 0 γ δ := by
        simp [Poly.zcoeffParam, Poly.zcoeff]
      rw [hadd, zcoeffParam_finset_sum, zcoeffParam_finset_sum]
      have hs1 : ∑ j ∈ Finset.univ.erase k, Poly.zcoeffParam (hat_c k j * Poly.zParam j) 0 0 γ δ = 0 :=
        Finset.sum_eq_zero fun j _ => zcoeffParam_mul_zParam_zero (hat_c k j) j γ δ
      have hs2 : ∑ m : Fin n, Poly.zcoeffParam (MvPolynomial.C (C₀⁻¹ k m) * R m) 0 0 γ δ = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hRm0 : Poly.zcoeffParam (R m) 0 0 γ δ = 0 := by
          rw [(hP m).2.2.2.2.2 0 0 γ δ]
          simp
        rw [← MvPolynomial.smul_eq_C_mul]
        simpa [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using
          Or.inr hRm0
      rw [hs1, hs2, add_zero]
    have hN_zero : ∀ θ : Cn N, Poly.toFnParam (Npoly k) (0, θ) = 0 := by
      intro θ
      have hk0 : hatΦ (0, θ) k = 0 := by
        rw [step2.1.2.1 θ]
        rfl
      have hk1 := step2.2.1 k 0 θ
      rw [hk0] at hk1
      simpa using hk1.symm
    exact ⟨hN_mem, hN_hol, hN_monom, hN_zero⟩
  -- Step 4: Downward recursive definition `hatΨ_k(z, θ) = z_k - 𝒩_k(hatΨ_{>k}(z, θ), θ)`.
  let hatΨ : Cn n × Cn N → Cn n := fun x => Cn.mk fun k => Poly.toFnParam (hatPsiPoly Npoly k) x
  have step4 :
      (∀ (k : Fin n) (z : Cn n) (θ : Cn N),
        hatΨ (z, θ) k = z k - Poly.toFnParam (Npoly k)
          (projCoords {j : Fin n | k.val + 1 ≤ j.val} (hatΨ (z, θ)), θ)) ∧
      (∀ (k : Fin n) (z : Cn n) (θ : Cn N),
        hatΨ (z, θ) k = z k - Poly.toFnParam (Npoly k) (hatΨ (z, θ), θ)) := by
    have hproj : ∀ (k : Fin n) (z : Cn n) (θ : Cn N),
        hatΨ (z, θ) k = z k - Poly.toFnParam (Npoly k)
          (projCoords {j : Fin n | k.val + 1 ≤ j.val} (hatΨ (z, θ)), θ) := by
      intro k z θ
      change Poly.toFnParam (hatPsiPoly Npoly k) (z, θ) = _
      rw [hatPsiPoly_eq, toFnParam_sub, Poly.toFnParam_zParam]
      congr 1
      refine toFnParam_aeval_substVar _ (Npoly k) _ z θ fun j => ?_
      by_cases hj : k.val + 1 ≤ j.val
      · have hj_mem : j ∈ {m : Fin n | k.val + 1 ≤ m.val} := hj
        simp only [projCoords_apply, hj_mem, hj, ↓reduceIte, hatΨ]
      · have hj_mem : j ∉ {m : Fin n | k.val + 1 ≤ m.val} := hj
        simp only [projCoords_apply, hj_mem, hj, ↓reduceIte, Poly.toFnParam_zero_poly]
    refine ⟨hproj, fun k z θ => ?_⟩
    rw [hproj k z θ, (step2.2.2.2 k).toFnParam_projCoords (hatΨ (z, θ)) θ]
  -- Step 5: Downward induction shows `hatΨ_k ∈ ℋ(1/λ_k; Λ*)`, holomorphic in `z`, with `hatΨ_k(0, θ) = 0`.
  have step5 :
      ∀ k : Fin n,
        hatPsiPoly Npoly k ∈ Ls.hclass N (Ls.recip k) ∧
        (hatPsiPoly Npoly k).IsHolomorphicInZ ∧
        ∀ θ : Cn N, Poly.toFnParam (hatPsiPoly Npoly k) (0, θ) = 0 := by
    intro k
    refine WellFounded.induction
      (C := fun i : Fin n =>
        hatPsiPoly Npoly i ∈ Ls.hclass N (Ls.recip i) ∧
        (hatPsiPoly Npoly i).IsHolomorphicInZ ∧
        ∀ θ : Cn N, Poly.toFnParam (hatPsiPoly Npoly i) (0, θ) = 0)
      (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
    let F : Fin n → Poly (Fin n ⊕ Fin N) :=
      fun j => if i.val + 1 ≤ j.val then hatPsiPoly Npoly j else 0
    have hF_mem : ∀ j : Fin n, F j ∈ Ls.hclass N (Ls.recip j) := by
      intro j
      by_cases hj : i.val + 1 ≤ j.val
      · have hj_lt : n - j.val < n - i.val := by omega
        simp only [F, hj, ↓reduceIte]
        exact (ih j hj_lt).1
      · simp only [F, hj, ↓reduceIte]
        exact zero_mem_HclassParam Ls.recip Ls.eps (Ls.recip j)
    have hF_hol : ∀ j : Fin n, (F j).IsHolomorphicInZ := by
      intro j
      by_cases hj : i.val + 1 ≤ j.val
      · have hj_lt : n - j.val < n - i.val := by omega
        simp only [F, hj, ↓reduceIte]
        exact (ih j hj_lt).2.1
      · simp only [F, hj, ↓reduceIte]
        exact isHolomorphicInZ_zero
    have hz_mem : (Poly.zParam i : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip i) := by
      simpa [ParamWeight.hclass, HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ
          (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
          (Sum.inl (Sum.inl i)))
    have hsub_mem : MvPolynomial.aeval (substVar F) (Npoly i) ∈ Ls.hclass N (Ls.recip i) :=
      ((subst Ls (step3 i).1).1 F hF_mem).2.1
    have hsub_hol : (MvPolynomial.aeval (substVar F) (Npoly i)).IsHolomorphicInZ :=
      isHolomorphicInZ_aeval_substVar (step3 i).2.1 hF_hol
    refine ⟨?_, ?_, fun θ => ?_⟩
    · rw [hatPsiPoly_eq]
      exact hclass_sub hz_mem hsub_mem
    · rw [hatPsiPoly_eq]
      exact isHolomorphicInZ_sub (Poly.isHolomorphicInZ_zParam i) hsub_hol
    · change hatΨ (0, θ) i = 0
      rw [step4.1 i 0 θ]
      have hproj0 : projCoords {j : Fin n | i.val + 1 ≤ j.val} (hatΨ (0, θ)) = 0 := by
        apply Cn.ext
        intro j
        by_cases hj : i.val + 1 ≤ j.val
        · have hj_lt : n - j.val < n - i.val := by omega
          have hj_mem : j ∈ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte]
          exact (ih j hj_lt).2.2 θ
        · have hj_mem : j ∉ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte, PiLp.zero_apply]
      rw [hproj0, (step3 i).2.2.2 θ]
      simp
  -- Step 6: `hatΦ(hatΨ(z, θ), θ) = z`.
  have step6 : ∀ (z : Cn n) (θ : Cn N), hatΦ (hatΨ (z, θ), θ) = z := by
    intro z θ
    apply Cn.ext
    intro k
    rw [step2.2.1 k (hatΨ (z, θ)) θ, step4.2 k z θ]
    ring
  -- Step 7: `hatΨ(hatΦ(w, θ), θ) = w` by downward induction on `k`.
  have step7 : ∀ (w : Cn n) (θ : Cn N), hatΨ (hatΦ (w, θ), θ) = w := by
    intro w θ
    apply Cn.ext
    intro k
    refine WellFounded.induction
      (C := fun i : Fin n => hatΨ (hatΦ (w, θ), θ) i = w i)
      (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
    rw [step4.1 i (hatΦ (w, θ)) θ, step2.2.1 i w θ]
    have hproj : projCoords {j : Fin n | i.val + 1 ≤ j.val} (hatΨ (hatΦ (w, θ), θ)) =
        projCoords {j : Fin n | i.val + 1 ≤ j.val} w := by
      apply Cn.ext
      intro j
      by_cases hj : i.val + 1 ≤ j.val
      · have hj_lt : n - j.val < n - i.val := by omega
        have hj_mem : j ∈ {m : Fin n | i.val + 1 ≤ m.val} := hj
        simp only [projCoords_apply, hj_mem, ↓reduceIte]
        exact ih j hj_lt
      · have hj_mem : j ∉ {m : Fin n | i.val + 1 ≤ m.val} := hj
        simp only [projCoords_apply, hj_mem, ↓reduceIte]
    rw [hproj, (step2.2.2.2 i).toFnParam_projCoords w θ]
    ring
  -- Step 8: `d hatΨ_θ(0) = (d hatΦ_θ(0))⁻¹` is invertible, hence `hatΨ ∈ 𝒦(Λ*)`.
  have step8 :
      (∀ θ : Cn N, (holJacMatrix (paramSlice hatΨ θ) 0).det ≠ 0) ∧
      hatΨ ∈ Ls.kmaps N := by
    have hK1 : ∀ k : Fin n, ∃ p ∈ Ls.hclass N (Ls.recip k),
        p.IsHolomorphicInZ ∧ (fun x => hatΨ x k) = Poly.toFnParam p :=
      fun k => ⟨hatPsiPoly Npoly k, (step5 k).1, (step5 k).2.1, rfl⟩
    have hK2 : ∀ θ : Cn N, hatΨ (0, θ) = 0 := by
      intro θ
      apply Cn.ext
      intro k
      exact (step5 k).2.2 θ
    have hK3 : ∀ θ : Cn N, (holJacMatrix (paramSlice hatΨ θ) 0).det ≠ 0 := by
      intro θ
      let f : Cn n → Cn n := paramSlice hatΦ θ
      let g : Cn n → Cn n := paramSlice hatΨ θ
      have hg_diff : Differentiable ℂ g := by
        have hcoord : ∀ m : Fin n, Differentiable ℂ (fun z => g z m) := by
          intro m
          have heq : (fun z => g z m) = Poly.toFn (Poly.slice (hatPsiPoly Npoly m) θ) :=
            (Poly.toFn_slice (hatPsiPoly Npoly m) θ).symm
          rw [heq]
          exact (((step5 m).2.1).slice θ).differentiable_toFn
        have hsum : g = fun z => ∑ m : Fin n, (g z m) • (Cn.e m : Cn n) :=
          funext fun z => Cn.eq_sum_smul_e (g z)
        rw [hsum]
        intro z
        exact DifferentiableAt.fun_sum fun m _ => (hcoord m z).smul_const (Cn.e m)
      have hf_cinfty : ∀ k : Fin n, ContDiff ℝ ∞ (fun w => f w k) := by
        intro k
        obtain ⟨q, _, _, hq_fn⟩ := step2.1.1 k
        have heq : (fun w => f w k) = Poly.toFn (Poly.slice q θ) := by
          funext w
          rw [Poly.toFn_slice]
          exact congrFun hq_fn (w, θ)
        rw [heq]
        exact Poly.contDiff_toFn (Poly.slice q θ)
      have hg0 : g 0 = 0 := hK2 θ
      have hchain := (Catlin.Cited.chainHolomorphic isOpen_univ isOpen_univ
        hg_diff.differentiableOn (Set.mapsTo_univ g Set.univ)).1
      have hcomp_id : paramSlice (kmapComp hatΦ hatΨ) θ = fun z : Cn n => z := by
        funext z
        exact step6 z θ
      have hjac_mul : holJacMatrix (paramSlice (kmapComp hatΦ hatΨ) θ) 0 =
          holJacMatrix f 0 * holJacMatrix g 0 := by
        ext k j
        simp only [holJacMatrix_apply, Matrix.mul_apply]
        have hdz := (hchain (hf_cinfty k).contDiffOn (Set.mem_univ (0 : Cn n)) j).1
        rw [hg0] at hdz
        exact hdz
      have hjac_id : holJacMatrix (fun z : Cn n => z) 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext k j
        simp only [holJacMatrix_apply, Matrix.one_apply, dz_coord]
      rw [hcomp_id, hjac_id] at hjac_mul
      have hdet_mul : (holJacMatrix f 0).det * (holJacMatrix g 0).det = 1 := by
        rw [← Matrix.det_mul, ← hjac_mul, Matrix.det_one]
      exact right_ne_zero_of_mul_eq_one hdet_mul
    exact ⟨hK3, hK1, hK2, hK3⟩
  -- Step 9: `Ψ := hatΨ ∘ A ∈ 𝒦(Λ*)` is the two-sided fiberwise inverse `kmapInv Φ`.
  let Ψ : Cn n × Cn N → Cn n := kmapComp hatΨ A
  have step9 :
      Ψ ∈ Ls.kmaps N ∧
      (∀ (z : Cn n) (θ : Cn N), Φ (Ψ (z, θ), θ) = z) ∧
      (∀ (w : Cn n) (θ : Cn N), Ψ (Φ (w, θ), θ) = w) ∧
      (∀ θ : Cn N, Function.Bijective (paramSlice Φ θ)) ∧
      Ψ = kmapInv Φ := by
    have hΨ_mem : Ψ ∈ Ls.kmaps N := KmapComp Ls step8.2 step1.2.2.2.1
    have hΦΨ : ∀ (z : Cn n) (θ : Cn N), Φ (Ψ (z, θ), θ) = z := by
      intro z θ
      have hA_eq : psiMap C₀⁻¹ (Φ (Ψ (z, θ), θ)) = psiMap C₀⁻¹ z :=
        step6 (A (z, θ)) θ
      calc
        Φ (Ψ (z, θ), θ) = psiMap C₀ (psiMap C₀⁻¹ (Φ (Ψ (z, θ), θ))) :=
          (step1.2.2.2.2.1 _).symm
        _ = psiMap C₀ (psiMap C₀⁻¹ z) := by rw [hA_eq]
        _ = z := step1.2.2.2.2.1 z
    have hΨΦ : ∀ (w : Cn n) (θ : Cn N), Ψ (Φ (w, θ), θ) = w := by
      intro w θ
      exact step7 w θ
    have hBij : ∀ θ : Cn N, Function.Bijective (paramSlice Φ θ) := by
      intro θ
      have hL : Function.LeftInverse (paramSlice Ψ θ) (paramSlice Φ θ) := fun w => hΨΦ w θ
      have hR : Function.RightInverse (paramSlice Ψ θ) (paramSlice Φ θ) := fun z => hΦΨ z θ
      exact ⟨hL.injective, hR.surjective⟩
    have hΨ_inv : Ψ = kmapInv Φ := by
      funext ⟨z, θ⟩
      have hleft := Function.leftInverse_invFun (hBij θ).injective (Ψ (z, θ))
      have hz : paramSlice Φ θ (Ψ (z, θ)) = z := hΦΨ z θ
      rw [hz] at hleft
      exact hleft.symm
    exact ⟨hΨ_mem, hΦΨ, hΨΦ, hBij, hΨ_inv⟩
  -- Step 10: If `Φ` is `θ`-independent, so are `C₀`, `𝒩_k`, `hatΨ`, and `Ψ`.
  have step10 :
      (∀ (z : Cn n) (θ₁ θ₂ : Cn N), Φ (z, θ₁) = Φ (z, θ₂)) →
        ∀ (z : Cn n) (θ₁ θ₂ : Cn N), Ψ (z, θ₁) = Ψ (z, θ₂) := by
    intro hΦ_indep
    have hhatΦ_indep : ∀ (w : Cn n) (θ₁ θ₂ : Cn N), hatΦ (w, θ₁) = hatΦ (w, θ₂) := by
      intro w θ₁ θ₂
      change psiMap C₀⁻¹ (Φ (w, θ₁)) = psiMap C₀⁻¹ (Φ (w, θ₂))
      rw [hΦ_indep w θ₁ θ₂]
    have hN_indep : ∀ (k : Fin n) (w : Cn n) (θ₁ θ₂ : Cn N),
        Poly.toFnParam (Npoly k) (w, θ₁) = Poly.toFnParam (Npoly k) (w, θ₂) := by
      intro k w θ₁ θ₂
      have h1 : Poly.toFnParam (Npoly k) (w, θ₁) = hatΦ (w, θ₁) k - w k := by
        rw [step2.2.1 k w θ₁]
        ring
      have h2 : Poly.toFnParam (Npoly k) (w, θ₂) = hatΦ (w, θ₂) k - w k := by
        rw [step2.2.1 k w θ₂]
        ring
      rw [h1, h2, hhatΦ_indep w θ₁ θ₂]
    have hhatΨ_indep : ∀ (u : Cn n) (θ₁ θ₂ : Cn N), hatΨ (u, θ₁) = hatΨ (u, θ₂) := by
      intro u θ₁ θ₂
      apply Cn.ext
      intro k
      refine WellFounded.induction
        (C := fun i : Fin n => hatΨ (u, θ₁) i = hatΨ (u, θ₂) i)
        (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
      rw [step4.1 i u θ₁, step4.1 i u θ₂]
      have hproj : projCoords {j : Fin n | i.val + 1 ≤ j.val} (hatΨ (u, θ₁)) =
          projCoords {j : Fin n | i.val + 1 ≤ j.val} (hatΨ (u, θ₂)) := by
        apply Cn.ext
        intro j
        by_cases hj : i.val + 1 ≤ j.val
        · have hj_lt : n - j.val < n - i.val := by omega
          have hj_mem : j ∈ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte]
          exact ih j hj_lt
        · have hj_mem : j ∉ {m : Fin n | i.val + 1 ≤ m.val} := hj
          simp only [projCoords_apply, hj_mem, ↓reduceIte]
      rw [hproj, hN_indep i _ θ₁ θ₂]
    intro z θ₁ θ₂
    exact hhatΨ_indep (psiMap C₀⁻¹ z) θ₁ θ₂
  exact ⟨Ψ, step9.1, step9.2.1, step9.2.2.1, step9.2.2.2.1, step9.2.2.2.2, step10⟩

end Catlin.C84.W2

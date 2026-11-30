import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.Cited.PolyIdentity

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem wirt_toFn_zero_eq_zero_iff {m : ℕ} (p : Poly (Fin m)) (α β : Fin m → ℕ) :
    wirt α β (Poly.toFn p) 0 = 0 ↔ Poly.zcoeff p α β = 0 := by
  constructor
  · intro hw
    rw [Catlin.Cited.polyIdentity_zcoeff, hw, zero_div]
  · intro hc
    rw [Poly.wirt_toFn_zero, hc, zero_mul]

private theorem mem_Hclass_iff_wirt_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (p : Poly (Fin n)) :
    p ∈ Hclass μ t ↔ ∀ α β : Fin n → ℕ, wt μ α β ≠ t → wirt α β (Poly.toFn p) 0 = 0 := by
  rw [mem_Hclass_iff]
  constructor
  · intro hp α β hne
    rw [wirt_toFn_zero_eq_zero_iff]
    by_contra hc
    exact hne (hp α β hc)
  · intro hw α β hc
    by_contra hne
    exact hc ((wirt_toFn_zero_eq_zero_iff p α β).mp (hw α β hne))

private theorem toFn_mem_Aclass_iff_zcoeff {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (p : Poly (Fin n)) :
    Poly.toFn p ∈ Aclass μ t ↔ ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → t ≤ wt μ α β := by
  rw [mem_Aclass_iff]
  constructor
  · rintro ⟨_, hw⟩ α β hc
    by_contra hlt
    exact hc ((wirt_toFn_zero_eq_zero_iff p α β).mp (hw α β (lt_of_not_ge hlt)))
  · intro hc
    refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
    rw [wirt_toFn_zero_eq_zero_iff]
    by_contra hne
    exact not_lt_of_ge (hc α β hne) hlt

private theorem zcoeffParam_C {n N : ℕ} (c : ℂ) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) α β γ δ =
      if α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 then c else 0 := by
  rw [Poly.zcoeffParam, Poly.zcoeff_C]
  by_cases h : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
  · have hs : Sum.elim α γ = 0 ∧ Sum.elim β δ = 0 := by
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by ext s; cases s <;> rfl, by ext s; cases s <;> rfl⟩
    simp only [eq_true hs, eq_true h, ↓reduceIte]
  · have hs : ¬(Sum.elim α γ = 0 ∧ Sum.elim β δ = 0) := by
      rintro ⟨h1, h2⟩
      exact h ⟨funext fun i => congrFun h1 (Sum.inl i),
        funext fun i => congrFun h2 (Sum.inl i),
        funext fun l => congrFun h1 (Sum.inr l),
        funext fun l => congrFun h2 (Sum.inr l)⟩
    simp only [eq_false hs, eq_false h, ↓reduceIte]

open Classical in
private noncomputable def zSliceCoeffPoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) : Poly (Fin N) :=
  ∑ d ∈ f.support,
    if (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β then
      MvPolynomial.C (f.coeff d) *
        Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
    else 0

private theorem zcoeff_zSliceCoeffPoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (zSliceCoeffPoly f α β) γ δ = Poly.zcoeffParam f α β γ δ := by
  classical
  unfold zSliceCoeffPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β then
        MvPolynomial.C (f.coeff d) *
          Poly.zmono (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
      else 0).coeff (Poly.biIdx γ δ) =
        if d = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) then f.coeff d else 0 := by
    intro d
    have hd_iff : (d = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) ↔
        (((fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β) ∧
          ((fun l => d (Sum.inl (Sum.inr l))) = γ ∧ (fun l => d (Sum.inr (Sum.inr l))) = δ)) := by
      constructor
      · intro heq
        refine ⟨⟨funext fun j => ?_, funext fun j => ?_⟩,
          ⟨funext fun l => ?_, funext fun l => ?_⟩⟩ <;>
          { rw [heq]; rfl }
      · rintro ⟨⟨hα, hβ⟩, ⟨hγ, hδ⟩⟩
        ext s
        rcases s with (j | l) | (j | l)
        · exact congrFun hα j
        · exact congrFun hγ l
        · exact congrFun hβ j
        · exact congrFun hδ l
    by_cases hd : d = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
    · obtain ⟨hab, hcd⟩ := hd_iff.mp hd
      have hz := Poly.zcoeff_zmono (fun l => d (Sum.inl (Sum.inr l)))
        (fun l => d (Sum.inr (Sum.inr l))) γ δ
      unfold Poly.zcoeff at hz
      simp only [eq_true hab, eq_true hd, ↓reduceIte]
      rw [MvPolynomial.coeff_C_mul, hz]
      simp only [eq_true hcd, ↓reduceIte, mul_one]
    · simp only [eq_false hd, ↓reduceIte]
      by_cases hab :
          (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β
      · have hcd : ¬((fun l => d (Sum.inl (Sum.inr l))) = γ ∧
            (fun l => d (Sum.inr (Sum.inr l))) = δ) := fun hcd => hd (hd_iff.mpr ⟨hab, hcd⟩)
        have hz := Poly.zcoeff_zmono (fun l => d (Sum.inl (Sum.inr l)))
          (fun l => d (Sum.inr (Sum.inr l))) γ δ
        unfold Poly.zcoeff at hz
        simp only [eq_true hab, ↓reduceIte]
        rw [MvPolynomial.coeff_C_mul, hz]
        simp only [eq_false hcd, ↓reduceIte, mul_zero]
      · simp only [eq_false hab, ↓reduceIte]
        exact Poly.zcoeff_zero γ δ
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hmem : Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ f.support
  · simp [hmem, Poly.zcoeffParam, Poly.zcoeff]
  · simp only [hmem, ↓reduceIte, Poly.zcoeffParam, Poly.zcoeff]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private theorem toFn_zSliceCoeffPoly {n N : ℕ} (f : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (θ : Cn N) :
    Poly.toFn (zSliceCoeffPoly f α β) θ = Poly.zcoeff (Poly.slice f θ) α β := by
  classical
  have hlhs : Poly.toFn (zSliceCoeffPoly f α β) θ =
      ∑ d ∈ f.support,
        if (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β then
          f.coeff d * ((∏ l, θ l ^ d (Sum.inl (Sum.inr l))) *
            (∏ l, conj (θ l) ^ d (Sum.inr (Sum.inr l))))
        else 0 := by
    unfold zSliceCoeffPoly Poly.toFn Poly.zeval
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hab :
        (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β
    · simp only [eq_true hab, ↓reduceIte]
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      exact Poly.zeval_mono (fun l => d (Sum.inl (Sum.inr l)))
        (fun l => d (Sum.inr (Sum.inr l))) (fun l => θ l)
    · simp only [eq_false hab, ↓reduceIte, map_zero]
  rw [hlhs]
  conv_rhs => rw [f.as_sum]
  rw [show Poly.slice (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) θ =
      ∑ d ∈ f.support, Poly.slice (MvPolynomial.monomial d (f.coeff d)) θ from
      map_sum (Poly.sliceHom θ) _ _]
  simp only [Poly.zcoeff, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_idx : d = Poly.biIdx
      (Sum.elim (fun j => d (Sum.inl (Sum.inl j))) (fun l => d (Sum.inl (Sum.inr l))))
      (Sum.elim (fun j => d (Sum.inr (Sum.inl j))) (fun l => d (Sum.inr (Sum.inr l)))) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hd : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.C (f.coeff d) *
        Poly.zmonoParam (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j)))
          (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l))) := by
    rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
  rw [hd, Poly.slice_mul, Poly.slice_C, Poly.slice_zmonoParam, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul]
  have hz := Poly.zcoeff_zmono (fun j => d (Sum.inl (Sum.inl j)))
    (fun j => d (Sum.inr (Sum.inl j))) α β
  unfold Poly.zcoeff at hz
  rw [hz]
  by_cases hab :
      (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β
  · simp only [eq_true hab, ↓reduceIte, mul_one]
  · simp only [eq_false hab, ↓reduceIte, mul_zero]

/-- [c84:aux:W2-monomial] Monomial calculus for `ℋ(t; Λ*)`: closure under products, sums,
conjugation, formal derivatives, and monomial sub-sums, weight-sign cases, slice rules,
`|γ| + |δ|` homogeneity, and `N = 0` / `𝒜(t; Λ)` characterizations. -/
theorem monomialCalculus {n N : ℕ} (Ls : ParamWeight n)
    (f g : Poly (Fin n ⊕ Fin N)) (t t' : ℝ) :
    ((f ∈ Ls.hclass N t → g ∈ Ls.hclass N t' → f * g ∈ Ls.hclass N (t + t')) ∧
      (t = t' → f ∈ Ls.hclass N t → g ∈ Ls.hclass N t' → f + g ∈ Ls.hclass N t)) ∧
    (f ∈ Ls.hclass N t → Poly.conjPoly f ∈ Ls.hclass N t) ∧
    (f ∈ Ls.hclass N t →
      (∀ j : Fin n,
        Poly.pderivZ (Sum.inl j) f ∈ Ls.hclass N (t - Ls.recip j) ∧
        Poly.pderivZbar (Sum.inl j) f ∈ Ls.hclass N (t - Ls.recip j)) ∧
      (∀ l : Fin N,
        Poly.pderivZ (Sum.inr l) f ∈ Ls.hclass N (t - 1 / Ls.eps) ∧
        Poly.pderivZbar (Sum.inr l) f ∈ Ls.hclass N (t - 1 / Ls.eps))) ∧
    ((t < 0 → Ls.hclass N t = {0}) ∧
      (Ls.hclass N 0 = Set.range (MvPolynomial.C : ℂ → Poly (Fin n ⊕ Fin N))) ∧
      (0 < t → ∀ h ∈ Ls.hclass N t, Poly.zcoeffParam h 0 0 0 0 = 0)) ∧
    (f ∈ Ls.hclass N t → ∀ h : Poly (Fin n ⊕ Fin N),
      (∀ α β γ δ,
        Poly.zcoeffParam h α β γ δ = 0 ∨
          Poly.zcoeffParam h α β γ δ = Poly.zcoeffParam f α β γ δ) →
      h ∈ Ls.hclass N t) ∧
    (f ∈ Ls.hclass N t → Poly.slice f 0 ∈ Hclass Ls.recip t) ∧
    (∀ Λ' : CnWeight n,
      ((∀ θ : Cn N, Poly.slice f θ ∈ Hclass Λ'.recip t) →
        ∀ α β γ δ, Λ'.monomWt α β ≠ t → Poly.zcoeffParam f α β γ δ = 0) ∧
      ((∀ θ : Cn N, paramSlice (Poly.toFnParam f) θ ∈ Aclass Λ'.recip t) →
        ∀ α β γ δ, Λ'.monomWt α β < t → Poly.zcoeffParam f α β γ δ = 0)) ∧
    (f ∈ Ls.hclass N t → ∀ α β γ δ γ' δ',
      Poly.zcoeffParam f α β γ δ ≠ 0 → Poly.zcoeffParam f α β γ' δ' ≠ 0 →
      (∑ l : Fin N, γ l) + (∑ l : Fin N, δ l) =
        (∑ l : Fin N, γ' l) + (∑ l : Fin N, δ' l)) ∧
    ((∀ p₀ : Poly (Fin n ⊕ Fin 0),
        p₀ ∈ Ls.hclass 0 t ↔ Poly.equivZero p₀ ∈ Hclass Ls.recip t) ∧
      (∀ p : Poly (Fin n),
        (p ∈ Hclass Ls.recip t ↔
          ∀ α β : Fin n → ℕ, Ls.base.monomWt α β ≠ t → wirt α β (Poly.toFn p) 0 = 0) ∧
        (Poly.toFn p ∈ Aclass Ls.recip t ↔
          ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → t ≤ Ls.base.monomWt α β))) := by
  have step1 : (f ∈ Ls.hclass N t → g ∈ Ls.hclass N t' → f * g ∈ Ls.hclass N (t + t')) ∧
      (t = t' → f ∈ Ls.hclass N t → g ∈ Ls.hclass N t' → f + g ∈ Ls.hclass N t) := by
    refine ⟨fun hf hg => HclassParam.mul hf hg, ?_⟩
    rintro rfl hf hg
    exact HclassParam.add hf hg
  have step2 : f ∈ Ls.hclass N t → Poly.conjPoly f ∈ Ls.hclass N t :=
    fun hf => Poly.IsHomog.conjPoly hf
  have step3 : f ∈ Ls.hclass N t →
      (∀ j : Fin n,
        Poly.pderivZ (Sum.inl j) f ∈ Ls.hclass N (t - Ls.recip j) ∧
        Poly.pderivZbar (Sum.inl j) f ∈ Ls.hclass N (t - Ls.recip j)) ∧
      (∀ l : Fin N,
        Poly.pderivZ (Sum.inr l) f ∈ Ls.hclass N (t - 1 / Ls.eps) ∧
        Poly.pderivZbar (Sum.inr l) f ∈ Ls.hclass N (t - 1 / Ls.eps)) :=
    fun hf =>
      ⟨fun j => ⟨Poly.IsHomog.pderivZ hf (Sum.inl j), Poly.IsHomog.pderivZbar hf (Sum.inl j)⟩,
       fun l => ⟨Poly.IsHomog.pderivZ hf (Sum.inr l), Poly.IsHomog.pderivZbar hf (Sum.inr l)⟩⟩
  have step4 : (t < 0 → Ls.hclass N t = {0}) ∧
      (Ls.hclass N 0 = Set.range (MvPolynomial.C : ℂ → Poly (Fin n ⊕ Fin N))) ∧
      (0 < t → ∀ h ∈ Ls.hclass N t, Poly.zcoeffParam h 0 0 0 0 = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ht
      ext h
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hh
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [show Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 by simp [Poly.zcoeffParam]]
        by_contra hc
        have hwt : Ls.wt α β γ δ = t :=
          (mem_HclassParam_iff Ls.recip Ls.eps t h).mp hh α β γ δ hc
        linarith [Ls.wt_nonneg α β γ δ]
      · rintro rfl
        exact zero_mem_HclassParam Ls.recip Ls.eps t
    · ext h
      constructor
      · intro hh
        refine ⟨Poly.zcoeffParam h 0 0 0 0, Poly.ext_coeffParam fun α β γ δ => ?_⟩
        rw [zcoeffParam_C]
        by_cases h0 : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
        · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
          simp
        · simp only [h0, ↓reduceIte]
          symm
          by_contra hc
          have hwt : Ls.wt α β γ δ = 0 :=
            (mem_HclassParam_iff Ls.recip Ls.eps 0 h).mp hh α β γ δ hc
          exact h0 ((Ls.wt_eq_zero_iff α β γ δ).mp hwt)
      · rintro ⟨c, rfl⟩
        rw [ParamWeight.hclass, mem_HclassParam_iff]
        intro α β γ δ hc
        rw [zcoeffParam_C] at hc
        by_cases h0 : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
        · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
          exact wtParam_zero Ls.recip Ls.eps
        · simp [h0] at hc
    · intro ht h hh
      by_contra hc
      have hwt := (mem_HclassParam_iff Ls.recip Ls.eps t h).mp hh 0 0 0 0 hc
      rw [wtParam_zero] at hwt
      linarith
  have step5 : f ∈ Ls.hclass N t → ∀ h : Poly (Fin n ⊕ Fin N),
      (∀ α β γ δ,
        Poly.zcoeffParam h α β γ δ = 0 ∨
          Poly.zcoeffParam h α β γ δ = Poly.zcoeffParam f α β γ δ) →
      h ∈ Ls.hclass N t := by
    intro hf h hsub
    rw [ParamWeight.hclass, mem_HclassParam_iff] at hf ⊢
    intro α β γ δ hc
    rcases hsub α β γ δ with h0 | heq
    · exact absurd h0 hc
    · exact hf α β γ δ (heq ▸ hc)
  have step6 : f ∈ Ls.hclass N t → Poly.slice f 0 ∈ Hclass Ls.recip t :=
    fun hf => HclassParam.slice_zero hf
  have step7 : ∀ Λ' : CnWeight n,
      ((∀ θ : Cn N, Poly.slice f θ ∈ Hclass Λ'.recip t) →
        ∀ α β γ δ, Λ'.monomWt α β ≠ t → Poly.zcoeffParam f α β γ δ = 0) ∧
      ((∀ θ : Cn N, paramSlice (Poly.toFnParam f) θ ∈ Aclass Λ'.recip t) →
        ∀ α β γ δ, Λ'.monomWt α β < t → Poly.zcoeffParam f α β γ δ = 0) := by
    intro Λ'
    refine ⟨?_, ?_⟩
    · intro hslice α β γ δ hwt
      have hzero : zSliceCoeffPoly f α β = 0 := by
        refine Catlin.Cited.polyIdentity_open_zero isOpen_univ Set.univ_nonempty fun θ _ => ?_
        rw [toFn_zSliceCoeffPoly]
        have hw0 := (mem_Hclass_iff_wirt_zero Λ'.recip t (Poly.slice f θ)).mp (hslice θ) α β hwt
        exact (wirt_toFn_zero_eq_zero_iff (Poly.slice f θ) α β).mp hw0
      rw [← zcoeff_zSliceCoeffPoly, hzero, Poly.zcoeff_zero]
    · intro hslice α β γ δ hwt
      have hzero : zSliceCoeffPoly f α β = 0 := by
        refine Catlin.Cited.polyIdentity_open_zero isOpen_univ Set.univ_nonempty fun θ _ => ?_
        rw [toFn_zSliceCoeffPoly]
        have hA : Poly.toFn (Poly.slice f θ) ∈ Aclass Λ'.recip t := by
          rw [Poly.toFn_slice]
          exact hslice θ
        have hle := (toFn_mem_Aclass_iff_zcoeff Λ'.recip t (Poly.slice f θ)).mp hA α β
        by_contra hc
        exact not_lt_of_ge (hle hc) hwt
      rw [← zcoeff_zSliceCoeffPoly, hzero, Poly.zcoeff_zero]
  have step8 : f ∈ Ls.hclass N t → ∀ α β γ δ γ' δ',
      Poly.zcoeffParam f α β γ δ ≠ 0 → Poly.zcoeffParam f α β γ' δ' ≠ 0 →
      (∑ l : Fin N, γ l) + (∑ l : Fin N, δ l) =
        (∑ l : Fin N, γ' l) + (∑ l : Fin N, δ' l) := by
    intro hf α β γ δ γ' δ' hc1 hc2
    have hw1 : wtParam Ls.recip Ls.eps α β γ δ = t :=
      (mem_HclassParam_iff Ls.recip Ls.eps t f).mp hf α β γ δ hc1
    have hw2 : wtParam Ls.recip Ls.eps α β γ' δ' = t :=
      (mem_HclassParam_iff Ls.recip Ls.eps t f).mp hf α β γ' δ' hc2
    have heq : wtParam Ls.recip Ls.eps α β γ δ = wtParam Ls.recip Ls.eps α β γ' δ' :=
      hw1.trans hw2.symm
    rw [wtParam_eq, wtParam_eq] at heq
    have hsum_div : (∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / Ls.eps) =
        ∑ l : Fin N, ((γ' l : ℝ) + (δ' l : ℝ)) / Ls.eps := add_left_cancel heq
    rw [← Finset.sum_div, ← Finset.sum_div] at hsum_div
    have hsum : (∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ))) =
        ∑ l : Fin N, ((γ' l : ℝ) + (δ' l : ℝ)) := by
      have hmul := congrArg (· * Ls.eps) hsum_div
      simpa [div_mul_cancel₀ _ (ne_of_gt Ls.eps_pos)] using hmul
    have hreal : (((∑ l : Fin N, γ l) + (∑ l : Fin N, δ l) : ℕ) : ℝ) =
        (((∑ l : Fin N, γ' l) + (∑ l : Fin N, δ' l) : ℕ) : ℝ) := by
      push_cast
      simpa [Finset.sum_add_distrib] using hsum
    exact Nat.cast_injective hreal
  have step9 : (∀ p₀ : Poly (Fin n ⊕ Fin 0),
        p₀ ∈ Ls.hclass 0 t ↔ Poly.equivZero p₀ ∈ Hclass Ls.recip t) ∧
      (∀ p : Poly (Fin n),
        (p ∈ Hclass Ls.recip t ↔
          ∀ α β : Fin n → ℕ, Ls.base.monomWt α β ≠ t → wirt α β (Poly.toFn p) 0 = 0) ∧
        (Poly.toFn p ∈ Aclass Ls.recip t ↔
          ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → t ≤ Ls.base.monomWt α β)) :=
    ⟨fun p₀ => mem_HclassParam_zero_iff Ls.recip Ls.eps t p₀,
     fun p => ⟨mem_Hclass_iff_wirt_zero Ls.recip t p, toFn_mem_Aclass_iff_zcoeff Ls.recip t p⟩⟩
  exact ⟨step1, step2, step3, step4, step5, step6, step7, step8, step9⟩

end Catlin.C84.W2

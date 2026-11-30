import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.Aclass

private theorem aclass_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) (hg : g ∈ Aclass μ t) : f + g ∈ Aclass μ t := by
  refine ⟨hf.1.add hg.1, fun α β hlt => ?_⟩
  rw [wirt_add α β hf.1 hg.1, hf.2 α β hlt, hg.2 α β hlt, add_zero]

private theorem aclass_smul {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : c • f ∈ Aclass μ t := by
  refine ⟨hf.1.smul c, fun α β hlt => ?_⟩
  rw [wirt_smul α β c f, Pi.smul_apply, smul_eq_mul, hf.2 α β hlt, mul_zero]

private theorem aclass_conj {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) : (fun z => conj (f z)) ∈ Aclass μ t := by
  refine ⟨hf.1.conj, fun α β hlt => ?_⟩
  rw [wirt_conj α β hf.1, hf.2 β α ((wt_comm μ β α).trans_lt hlt), map_zero]

private theorem cplx_re_eq {n : ℕ} (f : Cn n → ℂ) :
    cplx (fun z => (f z).re) = ((1 / 2 : ℝ) : ℂ) • (f + fun z => conj (f z)) := by
  funext z
  apply Complex.ext <;> simp [cplx, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem cplx_im_eq {n : ℕ} (f : Cn n → ℂ) :
    cplx (fun z => (f z).im) =
      ((-(1 / 2 : ℝ) : ℂ) * Complex.I) • (f + (-1 : ℂ) • fun z => conj (f z)) := by
  funext z
  apply Complex.ext <;> simp [cplx, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem wt_eq_zero_iff_of_pos {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {α β : Fin n → ℕ} : wt μ α β = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro hwt
    unfold wt at hwt
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((α i : ℝ) + (β i : ℝ)) * μ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ i).le).mp hwt
    have hsum : ∀ i : Fin n, (α i : ℝ) + (β i : ℝ) = 0 := fun i =>
      (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (hμ i).ne'
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have h0 : (α i : ℝ) = 0 := by
        linarith [hsum i, Nat.cast_nonneg (α := ℝ) (α i), Nat.cast_nonneg (α := ℝ) (β i)]
      exact Nat.cast_eq_zero.mp h0
    · have h0 : (β i : ℝ) = 0 := by
        linarith [hsum i, Nat.cast_nonneg (α := ℝ) (α i), Nat.cast_nonneg (α := ℝ) (β i)]
      exact Nat.cast_eq_zero.mp h0
  · rintro ⟨rfl, rfl⟩
    exact wt_zero μ

/-- [c84:aux:W1-A-basic] Elementary vector-space, conjugation, monotonicity, vanishing, and polynomial properties of `Aclass` and `Hclass`. -/
theorem basic {n : ℕ} (Λ : Weight n) :
    (∀ t : ℝ,
      (0 : Cn n → ℂ) ∈ Aclass Λ.recip t ∧
      (∀ f ∈ Aclass Λ.recip t, ∀ g ∈ Aclass Λ.recip t, f + g ∈ Aclass Λ.recip t) ∧
      (∀ (c : ℂ), ∀ f ∈ Aclass Λ.recip t, c • f ∈ Aclass Λ.recip t) ∧
      (∀ f ∈ Aclass Λ.recip t, (fun z => conj (f z)) ∈ Aclass Λ.recip t) ∧
      (∀ f ∈ Aclass Λ.recip t,
        cplx (fun z => (f z).re) ∈ Aclass Λ.recip t ∧
        cplx (fun z => (f z).im) ∈ Aclass Λ.recip t)) ∧
    (∀ t t' : ℝ, t' ≤ t → Aclass Λ.recip t ⊆ Aclass Λ.recip t') ∧
    (∀ t : ℝ, t ≤ 0 → ∀ f : Cn n → ℂ, SmoothNear f 0 → f ∈ Aclass Λ.recip t) ∧
    (∀ t : ℝ, 0 < t → ∀ f ∈ Aclass Λ.recip t, f 0 = 0) ∧
    ((∀ (p : Poly (Fin n)) (α β : Fin n → ℕ),
        wirt α β (Poly.toFn p) 0 =
          (midxFact α : ℂ) * (midxFact β : ℂ) * Poly.zcoeff p α β) ∧
      (∀ t : ℝ, HclassFn Λ.recip t ⊆ Aclass Λ.recip t) ∧
      (∀ t : ℝ, t < 0 → Hclass Λ.recip t = {(0 : Poly (Fin n))}) ∧
      (Λ.IsFinite →
        Hclass Λ.recip 0 = Set.range (MvPolynomial.C : ℂ → Poly (Fin n)) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ p ∈ Hclass Λ.recip t, Poly.toFn p 0 = 0)) ∧
    (∀ t : ℝ,
      (0 : Poly (Fin n)) ∈ Hclass Λ.recip t ∧
      (∀ p ∈ Hclass Λ.recip t, ∀ q ∈ Hclass Λ.recip t, p + q ∈ Hclass Λ.recip t) ∧
      (∀ (c : ℂ), ∀ p ∈ Hclass Λ.recip t, c • p ∈ Hclass Λ.recip t) ∧
      (∀ p ∈ Hclass Λ.recip t, Poly.conjPoly p ∈ Hclass Λ.recip t)) := by
  -- Step 1: C-vector space, conjugation, and real/imaginary closure of Aclass
  have step1 : ∀ t : ℝ,
      (0 : Cn n → ℂ) ∈ Aclass Λ.recip t ∧
      (∀ f ∈ Aclass Λ.recip t, ∀ g ∈ Aclass Λ.recip t, f + g ∈ Aclass Λ.recip t) ∧
      (∀ (c : ℂ), ∀ f ∈ Aclass Λ.recip t, c • f ∈ Aclass Λ.recip t) ∧
      (∀ f ∈ Aclass Λ.recip t, (fun z => conj (f z)) ∈ Aclass Λ.recip t) ∧
      (∀ f ∈ Aclass Λ.recip t,
        cplx (fun z => (f z).re) ∈ Aclass Λ.recip t ∧
        cplx (fun z => (f z).im) ∈ Aclass Λ.recip t) := by
    intro t
    refine ⟨zero_mem_Aclass Λ.recip t,
      fun f hf g hg => aclass_add hf hg,
      fun c f hf => aclass_smul c hf,
      fun f hf => aclass_conj hf,
      fun f hf => ⟨?_, ?_⟩⟩
    · rw [cplx_re_eq]
      exact aclass_smul _ (aclass_add hf (aclass_conj hf))
    · rw [cplx_im_eq]
      exact aclass_smul _ (aclass_add hf (aclass_smul _ (aclass_conj hf)))
  -- Step 2: Monotonicity in t, t <= 0 smooth germs, and t > 0 vanishing at 0
  have step2 :
      (∀ t t' : ℝ, t' ≤ t → Aclass Λ.recip t ⊆ Aclass Λ.recip t') ∧
      (∀ t : ℝ, t ≤ 0 → ∀ f : Cn n → ℂ, SmoothNear f 0 → f ∈ Aclass Λ.recip t) ∧
      (∀ t : ℝ, 0 < t → ∀ f ∈ Aclass Λ.recip t, f 0 = 0) :=
    ⟨fun _ _ htt' => Aclass.mono htt',
     fun _ ht _ hf => mem_Aclass_of_nonpos Λ.recip_nonneg ht hf,
     fun _ ht _ hf => Aclass.eval_zero_eq_zero ht hf⟩
  -- Step 3: Polynomial Wirtinger coefficients at 0 and Hclass consequences
  have step3 :
      (∀ (p : Poly (Fin n)) (α β : Fin n → ℕ),
        wirt α β (Poly.toFn p) 0 =
          (midxFact α : ℂ) * (midxFact β : ℂ) * Poly.zcoeff p α β) ∧
      (∀ t : ℝ, HclassFn Λ.recip t ⊆ Aclass Λ.recip t) ∧
      (∀ t : ℝ, t < 0 → Hclass Λ.recip t = {(0 : Poly (Fin n))}) ∧
      (Λ.IsFinite →
        Hclass Λ.recip 0 = Set.range (MvPolynomial.C : ℂ → Poly (Fin n)) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ p ∈ Hclass Λ.recip t, Poly.toFn p 0 = 0) := by
    have hwirt : ∀ (p : Poly (Fin n)) (α β : Fin n → ℕ),
        wirt α β (Poly.toFn p) 0 =
          (midxFact α : ℂ) * (midxFact β : ℂ) * Poly.zcoeff p α β := by
      intro p α β
      rw [Poly.wirt_toFn_zero]
      ring
    refine ⟨hwirt, ?_, ?_, ?_⟩
    · intro t f hf
      obtain ⟨p, hp, rfl⟩ := hf
      refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
      have hcoeff : Poly.zcoeff p α β = 0 := by
        by_contra hne
        exact hlt.ne (mem_Hclass_iff.mp hp α β hne)
      rw [hwirt, hcoeff, mul_zero]
    · intro t ht
      ext p
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hp
        apply Poly.ext_coeff
        intro α β
        rw [Poly.zcoeff_zero]
        by_contra hne
        have hwt := mem_Hclass_iff.mp hp α β hne
        have hnn := wt_nonneg Λ.recip_nonneg α β
        linarith
      · rintro rfl
        exact zero_mem_Hclass Λ.recip t
    · intro hfin
      have hpos : ∀ i : Fin n, 0 < Λ.recip i :=
        (Weight.isFinite_iff_recip_pos Λ).mp hfin
      refine ⟨?_, ?_⟩
      · ext p
        simp only [Set.mem_range]
        constructor
        · intro hp
          refine ⟨Poly.zcoeff p 0 0, ?_⟩
          apply Poly.ext_coeff
          intro α β
          rw [Poly.zcoeff_C]
          by_cases h0 : α = 0 ∧ β = 0
          · obtain ⟨rfl, rfl⟩ := h0
            simp
          · simp only [h0, ↓reduceIte]
            symm
            by_contra hne
            exact h0 ((wt_eq_zero_iff_of_pos hpos).mp (mem_Hclass_iff.mp hp α β hne))
        · rintro ⟨c, rfl⟩
          rw [mem_Hclass_iff]
          intro α β hne
          rw [Poly.zcoeff_C] at hne
          by_cases h0 : α = 0 ∧ β = 0
          · obtain ⟨rfl, rfl⟩ := h0
            exact wt_zero Λ.recip
          · simp [h0] at hne
      · intro t ht p hp
        have h0 := hwirt p 0 0
        simp only [wirt_zero, midxFact_zero, Nat.cast_one, one_mul] at h0
        rw [h0]
        by_contra hne
        exact ht ((mem_Hclass_iff.mp hp 0 0 hne).symm.trans (wt_zero Λ.recip))
  -- Step 4: C-vector space and formal conjugation closure of Hclass
  have step4 : ∀ t : ℝ,
      (0 : Poly (Fin n)) ∈ Hclass Λ.recip t ∧
      (∀ p ∈ Hclass Λ.recip t, ∀ q ∈ Hclass Λ.recip t, p + q ∈ Hclass Λ.recip t) ∧
      (∀ (c : ℂ), ∀ p ∈ Hclass Λ.recip t, c • p ∈ Hclass Λ.recip t) ∧
      (∀ p ∈ Hclass Λ.recip t, Poly.conjPoly p ∈ Hclass Λ.recip t) := fun t =>
    ⟨zero_mem_Hclass Λ.recip t,
     fun _ hp _ hq => Hclass.add hp hq,
     fun c _ hp => Hclass.smul c hp,
     fun _ hp => Poly.IsHomog.conjPoly hp⟩
  exact ⟨step1, step2.1, step2.2.1, step2.2.2, step3, step4⟩

end Catlin.C84.Aclass

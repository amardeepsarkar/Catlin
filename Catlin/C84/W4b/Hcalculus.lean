import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1b.AclassBasic
import Catlin.C84.W1b.Lem31
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

private noncomputable def hclassSubmodule {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    Submodule ℂ (Poly (Fin n)) where
  carrier := Hclass μ t
  zero_mem' := zero_mem_Hclass μ t
  add_mem' := fun hp hq => Hclass.add hp hq
  smul_mem' := fun c _ hp => Hclass.smul c hp

private theorem mem_hclassSubmodule {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)} :
    p ∈ hclassSubmodule μ t ↔ p ∈ Hclass μ t :=
  Iff.rfl

private theorem coe_hclassSubmodule {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (hclassSubmodule μ t : Set (Poly (Fin n))) = Hclass μ t :=
  rfl

private theorem zcoeff_pi_toFn {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (p : Poly (Fin n)) (s : ℝ) (α β : Fin n → ℕ) :
    Poly.zcoeff (C84.pi μ s (Poly.toFn p)) α β =
      if wt μ α β = s then Poly.zcoeff p α β else 0 := by
  rw [zcoeff_pi hμ, ← Poly.zcoeff_eq_wirt_div]

private theorem eq_pi_toFn_of_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {t : ℝ} {p : Poly (Fin n)} (hp : p ∈ Hclass μ t) :
    p = C84.pi μ t (Poly.toFn p) := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi_toFn hμ]
  by_cases hwt : wt μ α β = t
  · simp [hwt]
  · simp only [hwt, ↓reduceIte]
    by_contra hne
    exact hwt (mem_Hclass_iff.mp hp α β hne)

private theorem zcoeff_sum {n : ℕ} {ι : Type*} (S : Finset ι) (q : ι → Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ s ∈ S, q s) α β = ∑ s ∈ S, Poly.zcoeff (q s) α β := by
  unfold Poly.zcoeff
  exact MvPolynomial.coeff_sum S q (Poly.biIdx α β)

private theorem finiteDimensional_hclassSubmodule {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (t : ℝ) :
    FiniteDimensional ℂ (hclassSubmodule μ t) := by
  classical
  let B : Finset (Poly (Fin n)) :=
    ((piSupportBox μ t).filter (fun ab => wt μ ab.1 ab.2 = t)).image
      (fun ab => Poly.zmono ab.1 ab.2)
  have heq : hclassSubmodule μ t = Submodule.span ℂ (B : Set (Poly (Fin n))) := by
    apply le_antisymm
    · intro p hp
      rw [mem_hclassSubmodule] at hp
      rw [eq_pi_toFn_of_mem_Hclass hμ hp]
      by_cases ht : 0 ≤ t
      · have hcond : (∀ i : Fin n, 0 < μ i) ∧ 0 ≤ t := ⟨hμ, ht⟩
        have hpi : C84.pi μ t (Poly.toFn p) =
            ∑ ab ∈ (piSupportBox μ t).filter (fun ab => wt μ ab.1 ab.2 = t),
              (wirt ab.1 ab.2 (Poly.toFn p) 0 /
                ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
                Poly.zmono ab.1 ab.2 := by
          unfold C84.pi
          simp [hcond]
        rw [hpi]
        refine Submodule.sum_mem _ fun ab hab => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hab))
      · rw [pi_of_neg μ (lt_of_not_ge ht)]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      intro q hq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨ab, hab, rfl⟩
      have hwt : wt μ ab.1 ab.2 = t := (Finset.mem_filter.mp hab).2
      rw [SetLike.mem_coe, mem_hclassSubmodule]
      change Poly.IsHomog μ t (Poly.zmono ab.1 ab.2)
      rw [← hwt]
      exact Poly.isHomog_zmono μ ab.1 ab.2
  rw [heq]
  exact FiniteDimensional.span_of_finite ℂ B.finite_toSet

/-- [c84:aux:W4-H-calculus] Calculus of the weighted homogeneous polynomial classes `ℋ(t; Λ)`,
weighted Taylor parts `π_s(f)`, and vanishing classes `𝒜(t; Λ)` for a finite weight `Λ`. -/
theorem Hcalculus {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite) :
    ((∀ t : ℝ, ∃ W : Submodule ℂ (Poly (Fin n)),
        (W : Set (Poly (Fin n))) = Hclass Λ.recip t ∧ FiniteDimensional ℂ W) ∧
      (∀ t : ℝ, t < 0 → Hclass Λ.recip t = {0} ∧ HclassFn Λ.recip t = {0}) ∧
      (Hclass Λ.recip 0 = Set.range MvPolynomial.C ∧
        HclassFn Λ.recip 0 = Set.range (fun c : ℂ => fun _ : Cn n => c))) ∧
    ((∀ s t : ℝ,
        (∀ p ∈ Hclass Λ.recip s, ∀ q ∈ Hclass Λ.recip t,
          p * q ∈ Hclass Λ.recip (s + t)) ∧
        (∀ f ∈ HclassFn Λ.recip s, ∀ g ∈ HclassFn Λ.recip t,
          f * g ∈ HclassFn Λ.recip (s + t))) ∧
      (∀ t : ℝ,
        Poly.conjPoly '' Hclass Λ.recip t = Hclass Λ.recip t ∧
        (fun (f : Cn n → ℂ) (z : Cn n) => conj (f z)) '' HclassFn Λ.recip t =
          HclassFn Λ.recip t)) ∧
    (∀ (t : ℝ) (j : Fin n),
      (∀ p ∈ Hclass Λ.recip t,
        Poly.pderivZ j p ∈ Hclass Λ.recip (t - Λ.recip j) ∧
        Poly.pderivZbar j p ∈ Hclass Λ.recip (t - Λ.recip j)) ∧
      (∀ f ∈ HclassFn Λ.recip t,
        dz j f ∈ HclassFn Λ.recip (t - Λ.recip j) ∧
        dzbar j f ∈ HclassFn Λ.recip (t - Λ.recip j))) ∧
    (∀ t : ℝ, 0 < t →
      (∀ p ∈ Hclass Λ.recip t, Poly.toFn p 0 = 0) ∧
      (∀ f ∈ HclassFn Λ.recip t, f 0 = 0)) ∧
    (∀ p : Poly (Fin n),
      (∀ s : ℝ, C84.pi Λ.recip s (Poly.toFn p) ∈ Hclass Λ.recip s) ∧
      (∃ S : Finset ℝ,
        (∀ s : ℝ, s ∉ S → C84.pi Λ.recip s (Poly.toFn p) = 0) ∧
        p = ∑ s ∈ S, C84.pi Λ.recip s (Poly.toFn p)) ∧
      (∀ t : ℝ,
        Poly.toFn p ∈ Aclass Λ.recip t ↔
          ∀ s : ℝ, s < t → C84.pi Λ.recip s (Poly.toFn p) = 0)) ∧
    ((∀ t : ℝ, t ≤ 0 → ∀ f : Cn n → ℂ, SmoothNear f 0 → f ∈ Aclass Λ.recip t) ∧
      (∀ s t : ℝ, ∀ f ∈ Aclass Λ.recip s, ∀ g ∈ Aclass Λ.recip t,
        f * g ∈ Aclass Λ.recip (s + t)) ∧
      (∀ (t : ℝ) (j : Fin n), ∀ f ∈ Aclass Λ.recip t,
        dz j f ∈ Aclass Λ.recip (t - Λ.recip j))) := by
  have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
  have hbasic := Aclass.basic Λ
  have hlem31 := lem31 Λ
  -- Step 1: Finite-dimensionality of Hclass(t; Λ), vanishing for t < 0, and constants at t = 0
  have step1 :
      (∀ t : ℝ, ∃ W : Submodule ℂ (Poly (Fin n)),
          (W : Set (Poly (Fin n))) = Hclass Λ.recip t ∧ FiniteDimensional ℂ W) ∧
        (∀ t : ℝ, t < 0 → Hclass Λ.recip t = {0} ∧ HclassFn Λ.recip t = {0}) ∧
        (Hclass Λ.recip 0 = Set.range MvPolynomial.C ∧
          HclassFn Λ.recip 0 = Set.range (fun c : ℂ => fun _ : Cn n => c)) := by
    refine ⟨fun t => ⟨hclassSubmodule Λ.recip t, coe_hclassSubmodule Λ.recip t,
      finiteDimensional_hclassSubmodule hpos t⟩, ?_, ?_⟩
    · intro t ht
      have hH0 : Hclass Λ.recip t = {0} := hbasic.2.2.2.2.1.2.2.1 t ht
      refine ⟨hH0, ?_⟩
      ext f
      dsimp only [HclassFn]
      simp only [hH0, Set.mem_singleton_iff, exists_eq_left]
      constructor
      · rintro rfl
        exact Poly.toFn_eq_zero_iff.mpr rfl
      · rintro rfl
        exact (Poly.toFn_eq_zero_iff.mpr rfl).symm
    · have hHC : Hclass Λ.recip 0 = Set.range MvPolynomial.C :=
        (hbasic.2.2.2.2.1.2.2.2 hfin).1
      refine ⟨hHC, ?_⟩
      ext f
      dsimp only [HclassFn]
      simp only [hHC, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        refine ⟨c, ?_⟩
        funext z
        exact (Poly.zeval_C c (fun j => z j)).symm
      · rintro ⟨c, rfl⟩
        refine ⟨MvPolynomial.C c, ⟨c, rfl⟩, ?_⟩
        funext z
        exact (Poly.zeval_C c (fun j => z j)).symm
  -- Step 2: Multiplicative additivity of weights and conjugation invariance of Hclass
  have step2 :
      (∀ s t : ℝ,
          (∀ p ∈ Hclass Λ.recip s, ∀ q ∈ Hclass Λ.recip t,
            p * q ∈ Hclass Λ.recip (s + t)) ∧
          (∀ f ∈ HclassFn Λ.recip s, ∀ g ∈ HclassFn Λ.recip t,
            f * g ∈ HclassFn Λ.recip (s + t))) ∧
        (∀ t : ℝ,
          Poly.conjPoly '' Hclass Λ.recip t = Hclass Λ.recip t ∧
          (fun (f : Cn n → ℂ) (z : Cn n) => conj (f z)) '' HclassFn Λ.recip t =
            HclassFn Λ.recip t) := by
    refine ⟨fun s t => ⟨fun _ hp _ hq => Hclass.mul hp hq, ?_⟩, fun t => ⟨?_, ?_⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      refine ⟨p * q, Hclass.mul hp hq, ?_⟩
      funext z
      exact (Poly.zeval_mul p q (fun j => z j)).symm
    · ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact Poly.IsHomog.conjPoly hq
      · intro hp
        exact ⟨Poly.conjPoly p, Poly.IsHomog.conjPoly hp, Poly.conjPoly_conjPoly p⟩
    · ext f
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨Poly.conjPoly q, Poly.IsHomog.conjPoly hq, ?_⟩
        funext z
        exact (Poly.toFn_conjPoly q z).symm
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Poly.toFn (Poly.conjPoly p), ⟨Poly.conjPoly p, Poly.IsHomog.conjPoly hp, rfl⟩, ?_⟩
        funext z
        rw [Poly.toFn_conjPoly, Complex.conj_conj]
  -- Step 3: Differentiation lowers Hclass weight by 1 / λ_j
  have step3 :
      ∀ (t : ℝ) (j : Fin n),
        (∀ p ∈ Hclass Λ.recip t,
          Poly.pderivZ j p ∈ Hclass Λ.recip (t - Λ.recip j) ∧
          Poly.pderivZbar j p ∈ Hclass Λ.recip (t - Λ.recip j)) ∧
        (∀ f ∈ HclassFn Λ.recip t,
          dz j f ∈ HclassFn Λ.recip (t - Λ.recip j) ∧
          dzbar j f ∈ HclassFn Λ.recip (t - Λ.recip j)) :=
    fun t j => ⟨fun p hp => hlem31.2.1 t p hp j, fun f hf => hlem31.2.2.1 t f hf j⟩
  -- Step 4: Positive-weight homogeneous polynomials vanish at 0
  have step4 :
      ∀ t : ℝ, 0 < t →
        (∀ p ∈ Hclass Λ.recip t, Poly.toFn p 0 = 0) ∧
        (∀ f ∈ HclassFn Λ.recip t, f 0 = 0) := by
    intro t ht
    have hp0 : ∀ p ∈ Hclass Λ.recip t, Poly.toFn p 0 = 0 :=
      (hbasic.2.2.2.2.1.2.2.2 hfin).2 t ht.ne'
    refine ⟨hp0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hp0 p hp
  -- Step 5: Finite homogeneous decomposition p = ∑_s π_s(p) and Aclass characterization
  have step5 :
      ∀ p : Poly (Fin n),
        (∀ s : ℝ, C84.pi Λ.recip s (Poly.toFn p) ∈ Hclass Λ.recip s) ∧
        (∃ S : Finset ℝ,
          (∀ s : ℝ, s ∉ S → C84.pi Λ.recip s (Poly.toFn p) = 0) ∧
          p = ∑ s ∈ S, C84.pi Λ.recip s (Poly.toFn p)) ∧
        (∀ t : ℝ,
          Poly.toFn p ∈ Aclass Λ.recip t ↔
            ∀ s : ℝ, s < t → C84.pi Λ.recip s (Poly.toFn p) = 0) := by
    classical
    intro p
    refine ⟨fun s => pi_mem_Hclass Λ.recip s (Poly.toFn p), ?_, ?_⟩
    · let S : Finset ℝ :=
        p.support.image fun d => wt Λ.recip (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))
      refine ⟨S, ?_, ?_⟩
      · intro s hs
        apply Poly.ext_coeff
        intro α β
        rw [zcoeff_pi_toFn hpos, Poly.zcoeff_zero]
        by_cases hwt : wt Λ.recip α β = s
        · simp only [hwt, ↓reduceIte]
          by_contra hc
          have hsupp : Poly.biIdx α β ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
          have hmem : wt Λ.recip α β ∈ S := by
            simpa [S, Poly.biIdx_inl, Poly.biIdx_inr] using
              Finset.mem_image_of_mem
                (fun d : (Fin n ⊕ Fin n) →₀ ℕ =>
                  wt Λ.recip (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))) hsupp
          exact hs (hwt ▸ hmem)
        · simp only [hwt, ↓reduceIte]
      · apply Poly.ext_coeff
        intro α β
        rw [zcoeff_sum]
        simp only [zcoeff_pi_toFn hpos]
        by_cases hc : Poly.zcoeff p α β = 0
        · simp [hc]
        · have hsupp : Poly.biIdx α β ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
          have hmem : wt Λ.recip α β ∈ S := by
            simpa [S, Poly.biIdx_inl, Poly.biIdx_inr] using
              Finset.mem_image_of_mem
                (fun d : (Fin n ⊕ Fin n) →₀ ℕ =>
                  wt Λ.recip (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i))) hsupp
          simp [Finset.sum_ite_eq, hmem]
    · intro t
      constructor
      · intro hp s hst
        apply Poly.ext_coeff
        intro α β
        rw [zcoeff_pi_toFn hpos, Poly.zcoeff_zero]
        by_cases hwt : wt Λ.recip α β = s
        · simp only [hwt, ↓reduceIte, Poly.zcoeff_eq_wirt_div, hp.2 α β (hwt.trans_lt hst),
            zero_div]
        · simp only [hwt, ↓reduceIte]
      · intro hpi
        refine ⟨Poly.smoothNear_toFn p 0, fun α β hlt => ?_⟩
        have h0 := congrArg (fun q => Poly.zcoeff q α β) (hpi (wt Λ.recip α β) hlt)
        simp only [zcoeff_pi_toFn hpos, ↓reduceIte, Poly.zcoeff_zero] at h0
        rw [Poly.wirt_toFn_zero, h0, zero_mul]
  -- Step 6: Aclass calculus for t ≤ 0, products, and ∂_{z_j}
  have step6 :
      (∀ t : ℝ, t ≤ 0 → ∀ f : Cn n → ℂ, SmoothNear f 0 → f ∈ Aclass Λ.recip t) ∧
        (∀ s t : ℝ, ∀ f ∈ Aclass Λ.recip s, ∀ g ∈ Aclass Λ.recip t,
          f * g ∈ Aclass Λ.recip (s + t)) ∧
        (∀ (t : ℝ) (j : Fin n), ∀ f ∈ Aclass Λ.recip t,
          dz j f ∈ Aclass Λ.recip (t - Λ.recip j)) := by
    refine ⟨fun _ ht _ hf => mem_Aclass_of_nonpos Λ.recip_nonneg ht hf, ?_,
      fun t j f hf => (hlem31.1 t f hf j).1⟩
    intro s t f hf g hg
    have hprod := hlem31.2.2.2.1 2 ![s, t] ![f, g] (by
      intro i
      fin_cases i
      · exact hf
      · exact hg)
    simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hprod
  exact ⟨step1, step2, step3, step4, step5, step6⟩

end Catlin.C84.W4

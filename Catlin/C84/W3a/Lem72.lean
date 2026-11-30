import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.Hclass
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open Catlin

namespace Catlin.C84

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p + q, Hclass.add hp hq, by funext z; exact (Poly.zeval_add p q _).symm⟩

private theorem hclassFn_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f - g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p - q, MvPolynomial.IsWeightedHomogeneous.sub hp hq, ?_⟩
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem hclassFn_mul {n : ℕ} {μ : Fin n → ℝ} {s t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ s) (hg : g ∈ HclassFn μ t) : f * g ∈ HclassFn μ (s + t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, Hclass.mul hp hq, by funext z; exact (Poly.zeval_mul p q _).symm⟩

private theorem hclassFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ j ∈ s, F j ∈ HclassFn μ t) :
    (fun z => ∑ j ∈ s, F j z) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hclassFn_zero μ t
  | insert a s ha ih =>
    have heq : (fun z => ∑ j ∈ insert a s, F j z) = F a + fun z => ∑ j ∈ s, F j z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem hclassFn_dz {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (j : Fin n) : dz j f ∈ HclassFn μ (t - μ j) := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨MvPolynomial.pderiv (Sum.inl j) p, Poly.IsHomog.pderivZ hp j, Poly.dz_toFn j p⟩

private theorem hclassFn_dzbar {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (j : Fin n) : dzbar j f ∈ HclassFn μ (t - μ j) := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨MvPolynomial.pderiv (Sum.inr j) p, Poly.IsHomog.pderivZbar hp j, Poly.dzbar_toFn j p⟩

/-- [c84:lem:7.2] Bracket weights (Catlin 1984, Lemma 7.2, p. 559): for positive real weights
`Λ' = (Λ'_1, …, Λ'_N)`, the Lie bracket `[X, Y]` of real polynomial vector fields with
`X_i ∈ ℋ(1/Λ'_i - t_X; Λ')` and `Y_i ∈ ℋ(1/Λ'_i - t_Y; Λ')` has coefficients in
`ℋ(1/Λ'_i - t_X - t_Y; Λ')`; the same holds for complex vector fields in `ℋ^{\mathrm{vf}}` on
`ℂⁿ`. -/
theorem lem72 :
    (∀ {N : ℕ} {Λ' : Fin N → ℝ}, (∀ i : Fin N, 0 < Λ' i) →
      ∀ {tX tY : ℝ} {a b : Fin N → MvPolynomial (Fin N) ℝ},
        (∀ i : Fin N,
          MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (a i) (1 / Λ' i - tX)) →
        (∀ i : Fin N,
          MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (b i) (1 / Λ' i - tY)) →
        ∀ i : Fin N,
          MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j)
            (∑ j : Fin N, (a j * MvPolynomial.pderiv j (b i) - b j * MvPolynomial.pderiv j (a i)))
            (1 / Λ' i - tX - tY)) ∧
    (∀ {n : ℕ} {lam : Fin n → ℝ}, (∀ i : Fin n, 0 < lam i) →
      ∀ {tX tY : ℝ} {X Y : CVField n},
        X ∈ HclassVF (fun i => 1 / lam i) tX →
        Y ∈ HclassVF (fun i => 1 / lam i) tY →
        X.bracket Y ∈ HclassVF (fun i => 1 / lam i) (tX + tY)) := by
  -- Step 1: Bracket coefficient formula for complex vector fields
  have step1 :
      ∀ {n : ℕ} (X Y : CVField n) (k : Fin n) (z : Cn n),
        (X.bracket Y).coeff k z =
          (∑ j : Fin n, X.coeff j z * dz j (Y.coeff k) z +
            ∑ j : Fin n, X.coeffBar j z * dzbar j (Y.coeff k) z) -
          (∑ j : Fin n, Y.coeff j z * dz j (X.coeff k) z +
            ∑ j : Fin n, Y.coeffBar j z * dzbar j (X.coeff k) z) ∧
        (X.bracket Y).coeffBar k z =
          (∑ j : Fin n, X.coeff j z * dz j (Y.coeffBar k) z +
            ∑ j : Fin n, X.coeffBar j z * dzbar j (Y.coeffBar k) z) -
          (∑ j : Fin n, Y.coeff j z * dz j (X.coeffBar k) z +
            ∑ j : Fin n, Y.coeffBar j z * dzbar j (X.coeffBar k) z) := by
    intro n X Y k z
    refine ⟨?_, ?_⟩
    · rw [CVField.bracket_coeff, CVField.apply_def, CVField.apply_def]
    · rw [bracket_coeffBar, CVField.apply_def, CVField.apply_def]
  -- Step 2: Differentiation lowers weight by `1/Λ'_j` (resp. `1/lam j`) and products add weights
  have step2 :
      (∀ {N : ℕ} {Λ' : Fin N → ℝ}, (∀ i : Fin N, 0 < Λ' i) →
        ∀ {tX tY : ℝ} {a b : Fin N → MvPolynomial (Fin N) ℝ},
          (∀ i : Fin N,
            MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (a i) (1 / Λ' i - tX)) →
          (∀ i : Fin N,
            MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j) (b i) (1 / Λ' i - tY)) →
          ∀ i : Fin N,
            MvPolynomial.IsWeightedHomogeneous (fun j => 1 / Λ' j)
              (∑ j : Fin N, (a j * MvPolynomial.pderiv j (b i) - b j * MvPolynomial.pderiv j (a i)))
              (1 / Λ' i - tX - tY)) ∧
      (∀ {n : ℕ} {lam : Fin n → ℝ}, (∀ i : Fin n, 0 < lam i) →
        ∀ {tX tY : ℝ} {X Y : CVField n},
          X ∈ HclassVF (fun i => 1 / lam i) tX →
          Y ∈ HclassVF (fun i => 1 / lam i) tY →
          X.bracket Y ∈ HclassVF (fun i => 1 / lam i) (tX + tY)) := by
    refine ⟨?_, ?_⟩
    · intro N Λ' _ tX tY a b ha hb i
      refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun j _ => ?_
      have hdb : MvPolynomial.IsWeightedHomogeneous (fun k => 1 / Λ' k)
          (MvPolynomial.pderiv j (b i)) (1 / Λ' i - tY - 1 / Λ' j) :=
        MvPolynomial.IsWeightedHomogeneous.pderiv (hb i) (by ring)
      have hda : MvPolynomial.IsWeightedHomogeneous (fun k => 1 / Λ' k)
          (MvPolynomial.pderiv j (a i)) (1 / Λ' i - tX - 1 / Λ' j) :=
        MvPolynomial.IsWeightedHomogeneous.pderiv (ha i) (by ring)
      have h1 : MvPolynomial.IsWeightedHomogeneous (fun k => 1 / Λ' k)
          (a j * MvPolynomial.pderiv j (b i)) (1 / Λ' i - tX - tY) := by
        have hm := MvPolynomial.IsWeightedHomogeneous.mul (ha j) hdb
        rwa [show (1 / Λ' j - tX) + (1 / Λ' i - tY - 1 / Λ' j) = 1 / Λ' i - tX - tY by ring] at hm
      have h2 : MvPolynomial.IsWeightedHomogeneous (fun k => 1 / Λ' k)
          (b j * MvPolynomial.pderiv j (a i)) (1 / Λ' i - tX - tY) := by
        have hm := MvPolynomial.IsWeightedHomogeneous.mul (hb j) hda
        rwa [show (1 / Λ' j - tY) + (1 / Λ' i - tX - 1 / Λ' j) = 1 / Λ' i - tX - tY by ring] at hm
      exact MvPolynomial.IsWeightedHomogeneous.sub h1 h2
    · intro n lam _ tX tY X Y hX hY k
      let μ : Fin n → ℝ := fun i => 1 / lam i
      have happly : ∀ (A : CVField n) (wA : ℝ), A ∈ HclassVF μ wA →
          ∀ {g : Cn n → ℂ} {s : ℝ}, g ∈ HclassFn μ s →
          (fun z => ∑ j : Fin n, A.coeff j z * dz j g z +
            ∑ j : Fin n, A.coeffBar j z * dzbar j g z) ∈ HclassFn μ (s - wA) := by
        intro A wA hA g s hg
        refine hclassFn_add (hclassFn_sum Finset.univ fun j _ => ?_)
          (hclassFn_sum Finset.univ fun j _ => ?_)
        · have hm := hclassFn_mul (hA j).1 (hclassFn_dz hg j)
          rwa [show (μ j - wA) + (s - μ j) = s - wA by ring] at hm
        · have hm := hclassFn_mul (hA j).2 (hclassFn_dzbar hg j)
          rwa [show (μ j - wA) + (s - μ j) = s - wA by ring] at hm
      refine ⟨?_, ?_⟩
      · have hcoeff : (X.bracket Y).coeff k =
            (fun z => ∑ j : Fin n, X.coeff j z * dz j (Y.coeff k) z +
              ∑ j : Fin n, X.coeffBar j z * dzbar j (Y.coeff k) z) -
            (fun z => ∑ j : Fin n, Y.coeff j z * dz j (X.coeff k) z +
              ∑ j : Fin n, Y.coeffBar j z * dzbar j (X.coeff k) z) :=
          funext fun z => (step1 X Y k z).1
        rw [hcoeff]
        have h1 := happly X tX hX (hY k).1
        have h2 := happly Y tY hY (hX k).1
        rw [show μ k - tY - tX = μ k - (tX + tY) by ring] at h1
        rw [show μ k - tX - tY = μ k - (tX + tY) by ring] at h2
        exact hclassFn_sub h1 h2
      · have hcoeffBar : (X.bracket Y).coeffBar k =
            (fun z => ∑ j : Fin n, X.coeff j z * dz j (Y.coeffBar k) z +
              ∑ j : Fin n, X.coeffBar j z * dzbar j (Y.coeffBar k) z) -
            (fun z => ∑ j : Fin n, Y.coeff j z * dz j (X.coeffBar k) z +
              ∑ j : Fin n, Y.coeffBar j z * dzbar j (X.coeffBar k) z) :=
          funext fun z => (step1 X Y k z).2
        rw [hcoeffBar]
        have h1 := happly X tX hX (hY k).2
        have h2 := happly Y tY hY (hX k).2
        rw [show μ k - tY - tX = μ k - (tX + tY) by ring] at h1
        rw [show μ k - tX - tY = μ k - (tX + tY) by ring] at h2
        exact hclassFn_sub h1 h2
  exact step2

end Catlin.C84

import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.Hclass
import Catlin.C84.W4b.Hcalculus

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem hclassFn_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (0 : Cn n → ℂ) ∈ HclassFn μ t :=
  ⟨0, zero_mem_Hclass μ t, by funext z; simp [Poly.toFn, Poly.zeval]⟩

private theorem hclassFn_add {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f + g ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, Hclass.add hp hq, ?_⟩
  funext z
  simp [Poly.toFn]

private theorem hclassFn_neg {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) : -f ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨(-1 : ℂ) • p, Hclass.smul (-1) hp, ?_⟩
  funext z
  simp [Poly.toFn, Poly.zeval]

private theorem hclassFn_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f g : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) (hg : g ∈ HclassFn μ t) : f - g ∈ HclassFn μ t := by
  rw [sub_eq_add_neg]
  exact hclassFn_add hf (hclassFn_neg hg)

private theorem hclassFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) {μ : Fin n → ℝ} {t : ℝ}
    {F : ι → Cn n → ℂ} (hF : ∀ i ∈ s, F i ∈ HclassFn μ t) :
    (fun z => ∑ i ∈ s, F i z) ∈ HclassFn μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hclassFn_zero μ t
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact hclassFn_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem apply_mem_HclassFn {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {w t : ℝ} {Z : CVField n} (hZ : Z ∈ HclassVF Λ.recip w)
    {f : Cn n → ℂ} (hf : f ∈ HclassFn Λ.recip t) :
    Z.apply f ∈ HclassFn Λ.recip (t - w) := by
  have hcalc := Hcalculus Λ hfin
  have hmul : ∀ s₁ s₂ : ℝ, ∀ g₁ ∈ HclassFn Λ.recip s₁, ∀ g₂ ∈ HclassFn Λ.recip s₂,
      g₁ * g₂ ∈ HclassFn Λ.recip (s₁ + s₂) := fun s₁ s₂ => (hcalc.2.1.1 s₁ s₂).2
  have hderiv : ∀ j : Fin n,
      dz j f ∈ HclassFn Λ.recip (t - Λ.recip j) ∧
      dzbar j f ∈ HclassFn Λ.recip (t - Λ.recip j) := fun j => (hcalc.2.2.1 t j).2 f hf
  have hhol : (fun z => ∑ k : Fin n, Z.coeff k z * dz k f z) ∈ HclassFn Λ.recip (t - w) := by
    refine hclassFn_sum Finset.univ fun k _ => ?_
    have hprod := hmul (Λ.recip k - w) (t - Λ.recip k) (Z.coeff k) (hZ k).1 (dz k f) (hderiv k).1
    have hwt : (Λ.recip k - w) + (t - Λ.recip k) = t - w := by ring
    rw [hwt] at hprod
    exact hprod
  have hbar : (fun z => ∑ k : Fin n, Z.coeffBar k z * dzbar k f z) ∈ HclassFn Λ.recip (t - w) := by
    refine hclassFn_sum Finset.univ fun k _ => ?_
    have hprod := hmul (Λ.recip k - w) (t - Λ.recip k)
      (Z.coeffBar k) (hZ k).2 (dzbar k f) (hderiv k).2
    have hwt : (Λ.recip k - w) + (t - Λ.recip k) = t - w := by ring
    rw [hwt] at hprod
    exact hprod
  have heq : Z.apply f =
      (fun z => ∑ k : Fin n, Z.coeff k z * dz k f z) +
      (fun z => ∑ k : Fin n, Z.coeffBar k z * dzbar k f z) := by
    funext z
    exact CVField.apply_def Z f z
  rw [heq]
  exact hclassFn_add hhol hbar

/-- [c84:aux:W4-field-weight] Weight calculus for pure-type homogeneous vector fields in
`ℋ^{\mathrm{vf}}(σ; Λ)`, their Lie brackets, and evaluations against `∂ρ` and `∂∂̄ρ`. -/
theorem fieldWeight {n : ℕ} (Λ : Weight n) (hfin : Λ.IsFinite)
    {σ τ : ℝ} {X Y : CVField n}
    (hX : X ∈ HclassVF Λ.recip σ) (hXpure : X.IsPure)
    (hY : Y ∈ HclassVF Λ.recip τ) (hYpure : Y.IsPure) :
    (∀ t : ℝ, ∀ f ∈ HclassFn Λ.recip t, X.apply f ∈ HclassFn Λ.recip (t - σ)) ∧
    X.bracket Y ∈ HclassVF Λ.recip (σ + τ) ∧
    (∀ ρ : Cn n → ℂ, ρ ∈ HclassFn Λ.recip 1 →
      CVField.d ρ (X.bracket Y) ∈ HclassFn Λ.recip (1 - σ - τ) ∧
      CVField.ddbar ρ X Y ∈ HclassFn Λ.recip (1 - σ - τ)) := by
  have _ : X.IsPure ∧ Y.IsPure := ⟨hXpure, hYpure⟩
  have hcalc := Hcalculus Λ hfin
  have hmul : ∀ s₁ s₂ : ℝ, ∀ g₁ ∈ HclassFn Λ.recip s₁, ∀ g₂ ∈ HclassFn Λ.recip s₂,
      g₁ * g₂ ∈ HclassFn Λ.recip (s₁ + s₂) := fun s₁ s₂ => (hcalc.2.1.1 s₁ s₂).2
  have hderiv : ∀ (t : ℝ) (j : Fin n), ∀ f ∈ HclassFn Λ.recip t,
      dz j f ∈ HclassFn Λ.recip (t - Λ.recip j) ∧
      dzbar j f ∈ HclassFn Λ.recip (t - Λ.recip j) := fun t j => (hcalc.2.2.1 t j).2
  -- Step 1: X maps HclassFn Λ.recip t into HclassFn Λ.recip (t - σ)
  have step1 : ∀ t : ℝ, ∀ f ∈ HclassFn Λ.recip t, X.apply f ∈ HclassFn Λ.recip (t - σ) :=
    fun _ _ hf => apply_mem_HclassFn Λ hfin hX hf
  -- Step 2: [X, Y] ∈ HclassVF Λ.recip (σ + τ)
  have step2 : X.bracket Y ∈ HclassVF Λ.recip (σ + τ) := by
    intro k
    refine ⟨?_, ?_⟩
    · have hXY : X.apply (Y.coeff k) ∈ HclassFn Λ.recip ((Λ.recip k - τ) - σ) :=
        step1 (Λ.recip k - τ) (Y.coeff k) (hY k).1
      have hYX : Y.apply (X.coeff k) ∈ HclassFn Λ.recip ((Λ.recip k - σ) - τ) :=
        apply_mem_HclassFn Λ hfin hY (hX k).1
      have hwt₁ : (Λ.recip k - τ) - σ = Λ.recip k - (σ + τ) := by ring
      have hwt₂ : (Λ.recip k - σ) - τ = Λ.recip k - (σ + τ) := by ring
      rw [hwt₁] at hXY
      rw [hwt₂] at hYX
      have heq : (X.bracket Y).coeff k = X.apply (Y.coeff k) - Y.apply (X.coeff k) := by
        funext z
        exact CVField.bracket_coeff X Y k z
      rw [heq]
      exact hclassFn_sub hXY hYX
    · have hXY : X.apply (Y.coeffBar k) ∈ HclassFn Λ.recip ((Λ.recip k - τ) - σ) :=
        step1 (Λ.recip k - τ) (Y.coeffBar k) (hY k).2
      have hYX : Y.apply (X.coeffBar k) ∈ HclassFn Λ.recip ((Λ.recip k - σ) - τ) :=
        apply_mem_HclassFn Λ hfin hY (hX k).2
      have hwt₁ : (Λ.recip k - τ) - σ = Λ.recip k - (σ + τ) := by ring
      have hwt₂ : (Λ.recip k - σ) - τ = Λ.recip k - (σ + τ) := by ring
      rw [hwt₁] at hXY
      rw [hwt₂] at hYX
      have heq : (X.bracket Y).coeffBar k = X.apply (Y.coeffBar k) - Y.apply (X.coeffBar k) := by
        funext z
        exact bracket_coeffBar X Y k z
      rw [heq]
      exact hclassFn_sub hXY hYX
  -- Step 3: ∂ρ([X, Y]) ∈ HclassFn Λ.recip (1 - σ - τ) for ρ ∈ HclassFn Λ.recip 1
  have step3 : ∀ ρ : Cn n → ℂ, ρ ∈ HclassFn Λ.recip 1 →
      CVField.d ρ (X.bracket Y) ∈ HclassFn Λ.recip (1 - σ - τ) := by
    intro ρ hρ
    have heq : CVField.d ρ (X.bracket Y) =
        fun z => ∑ k : Fin n, dz k ρ z * (X.bracket Y).coeff k z := rfl
    rw [heq]
    refine hclassFn_sum Finset.univ fun k _ => ?_
    have hρk : dz k ρ ∈ HclassFn Λ.recip (1 - Λ.recip k) := (hderiv 1 k ρ hρ).1
    have hZk : (X.bracket Y).coeff k ∈ HclassFn Λ.recip (Λ.recip k - (σ + τ)) := (step2 k).1
    have hprod := hmul (1 - Λ.recip k) (Λ.recip k - (σ + τ))
      (dz k ρ) hρk ((X.bracket Y).coeff k) hZk
    have hwt : (1 - Λ.recip k) + (Λ.recip k - (σ + τ)) = 1 - σ - τ := by ring
    rw [hwt] at hprod
    exact hprod
  -- Step 4: ∂∂̄ρ(X, Y) ∈ HclassFn Λ.recip (1 - σ - τ) for ρ ∈ HclassFn Λ.recip 1
  have step4 : ∀ ρ : Cn n → ℂ, ρ ∈ HclassFn Λ.recip 1 →
      CVField.ddbar ρ X Y ∈ HclassFn Λ.recip (1 - σ - τ) := by
    intro ρ hρ
    have heq : CVField.ddbar ρ X Y = fun z =>
        ∑ j : Fin n, ∑ k : Fin n,
          dz j (dzbar k ρ) z * (X.coeff j z * Y.coeffBar k z - Y.coeff j z * X.coeffBar k z) := by
      funext z
      exact ddbar_eq_sum ρ X Y z
    rw [heq]
    refine hclassFn_sum Finset.univ fun j _ => hclassFn_sum Finset.univ fun k _ => ?_
    have hρbar : dzbar k ρ ∈ HclassFn Λ.recip (1 - Λ.recip k) := (hderiv 1 k ρ hρ).2
    have hρjk : dz j (dzbar k ρ) ∈ HclassFn Λ.recip (1 - Λ.recip k - Λ.recip j) :=
      (hderiv (1 - Λ.recip k) j (dzbar k ρ) hρbar).1
    have hXYjk : X.coeff j * Y.coeffBar k ∈
        HclassFn Λ.recip ((Λ.recip j - σ) + (Λ.recip k - τ)) :=
      hmul (Λ.recip j - σ) (Λ.recip k - τ) (X.coeff j) (hX j).1 (Y.coeffBar k) (hY k).2
    have hYXjk : Y.coeff j * X.coeffBar k ∈
        HclassFn Λ.recip ((Λ.recip j - τ) + (Λ.recip k - σ)) :=
      hmul (Λ.recip j - τ) (Λ.recip k - σ) (Y.coeff j) (hY j).1 (X.coeffBar k) (hX k).2
    have hwt_sub : (Λ.recip j - τ) + (Λ.recip k - σ) = (Λ.recip j - σ) + (Λ.recip k - τ) := by
      ring
    rw [hwt_sub] at hYXjk
    have hdiff : X.coeff j * Y.coeffBar k - Y.coeff j * X.coeffBar k ∈
        HclassFn Λ.recip ((Λ.recip j - σ) + (Λ.recip k - τ)) :=
      hclassFn_sub hXYjk hYXjk
    have hprod := hmul (1 - Λ.recip k - Λ.recip j) ((Λ.recip j - σ) + (Λ.recip k - τ))
      (dz j (dzbar k ρ)) hρjk (X.coeff j * Y.coeffBar k - Y.coeff j * X.coeffBar k) hdiff
    have hwt : (1 - Λ.recip k - Λ.recip j) + ((Λ.recip j - σ) + (Λ.recip k - τ)) = 1 - σ - τ := by
      ring
    rw [hwt] at hprod
    exact hprod
  exact ⟨step1, step2, fun ρ hρ => ⟨step3 ρ hρ, step4 ρ hρ⟩⟩

end Catlin.C84.W4

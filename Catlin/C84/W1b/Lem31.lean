import Mathlib
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1b.AclassBasic
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

private theorem wt_single_left {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ (Pi.single k 1) 0 = μ k := by
  change (∑ i, (((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ) + ((0 : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem wt_single_right {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    wt μ 0 (Pi.single k 1) = μ k := by
  change (∑ i, (((0 : Fin n → ℕ) i : ℝ) + ((Pi.single k (1 : ℕ) : Fin n → ℕ) i : ℝ)) * μ i) = μ k
  simp [Pi.single_apply]

private theorem aclass_dz {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) (k : Fin n) :
    dz k f ∈ Aclass μ (t - μ k) := by
  refine ⟨hf.1.dz k, fun α β hlt => ?_⟩
  rw [wirt_dz k α β hf.1]
  apply hf.2
  have hadd := wt_add μ α β (Pi.single k 1) 0
  rw [add_zero, wt_single_left] at hadd
  linarith

private theorem aclass_dzbar {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ Aclass μ t) (k : Fin n) :
    dzbar k f ∈ Aclass μ (t - μ k) := by
  refine ⟨hf.1.dzbar k, fun α β hlt => ?_⟩
  rw [wirt_dzbar k α β hf.1]
  apply hf.2
  have hadd := wt_add μ α β 0 (Pi.single k 1)
  rw [add_zero, wt_single_right] at hadd
  linarith

private theorem aclass_mul {n : ℕ} {μ : Fin n → ℝ} {t₁ t₂ : ℝ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : f₁ ∈ Aclass μ t₁) (hf₂ : f₂ ∈ Aclass μ t₂) :
    f₁ * f₂ ∈ Aclass μ (t₁ + t₂) := by
  refine ⟨hf₁.1.mul hf₂.1, fun α β hlt => ?_⟩
  rw [wirt_mul α β hf₁.1 hf₂.1]
  refine Finset.sum_eq_zero fun γ hγ => Finset.sum_eq_zero fun δ hδ => ?_
  have hγle : γ ≤ α := Finset.mem_Iic.mp hγ
  have hδle : δ ≤ β := Finset.mem_Iic.mp hδ
  have hγadd : γ + (α - γ) = α := funext fun i => Nat.add_sub_of_le (hγle i)
  have hδadd : δ + (β - δ) = β := funext fun i => Nat.add_sub_of_le (hδle i)
  have hwt : wt μ γ δ + wt μ (α - γ) (β - δ) = wt μ α β := by
    have h := wt_add μ γ δ (α - γ) (β - δ)
    rwa [hγadd, hδadd, eq_comm] at h
  by_cases h1 : wt μ γ δ < t₁
  · rw [hf₁.2 γ δ h1]
    ring
  · have h2 : wt μ (α - γ) (β - δ) < t₂ := by linarith
    rw [hf₂.2 (α - γ) (β - δ) h2]
    ring

private theorem one_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) :
    (1 : Poly (Fin n)) ∈ Hclass μ 0 := by
  rw [mem_Hclass_iff, ← MvPolynomial.C_1]
  intro α β hne
  rw [Poly.zcoeff_C] at hne
  by_cases h0 : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact wt_zero μ
  · simp [h0] at hne

private theorem toFn_one_eq {n : ℕ} :
    Poly.toFn (1 : Poly (Fin n)) = (1 : Cn n → ℂ) := by
  funext z
  rw [← MvPolynomial.C_1]
  exact Poly.zeval_C 1 (fun j => z j)

private theorem toFn_mul_eq {n : ℕ} (p q : Poly (Fin n)) :
    Poly.toFn (p * q) = Poly.toFn p * Poly.toFn q := by
  funext z
  exact Poly.zeval_mul p q (fun j => z j)

private theorem one_mem_HclassFn {n : ℕ} (μ : Fin n → ℝ) :
    (1 : Cn n → ℂ) ∈ HclassFn μ 0 :=
  ⟨1, one_mem_Hclass μ, toFn_one_eq.symm⟩

private theorem hclassFn_mul {n : ℕ} {μ : Fin n → ℝ} {t₁ t₂ : ℝ} {f₁ f₂ : Cn n → ℂ}
    (hf₁ : f₁ ∈ HclassFn μ t₁) (hf₂ : f₂ ∈ HclassFn μ t₂) :
    f₁ * f₂ ∈ HclassFn μ (t₁ + t₂) := by
  obtain ⟨p₁, hp₁, rfl⟩ := hf₁
  obtain ⟨p₂, hp₂, rfl⟩ := hf₂
  exact ⟨p₁ * p₂, Hclass.mul hp₁ hp₂, (toFn_mul_eq p₁ p₂).symm⟩

/-- [c84:lem:3.1] Differentiation and multiplication rules for the weighted classes `Aclass` and `Hclass` (Catlin 1984, Lemma 3.1). -/
theorem lem31 {n : ℕ} (Λ : Weight n) :
    (∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ k : Fin n,
      dz k f ∈ Aclass Λ.recip (t - Λ.recip k) ∧
      dzbar k f ∈ Aclass Λ.recip (t - Λ.recip k)) ∧
    (∀ (t : ℝ), ∀ p ∈ Hclass Λ.recip t, ∀ k : Fin n,
      Poly.pderivZ k p ∈ Hclass Λ.recip (t - Λ.recip k) ∧
      Poly.pderivZbar k p ∈ Hclass Λ.recip (t - Λ.recip k)) ∧
    (∀ (t : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ k : Fin n,
      dz k f ∈ HclassFn Λ.recip (t - Λ.recip k) ∧
      dzbar k f ∈ HclassFn Λ.recip (t - Λ.recip k)) ∧
    (∀ (N : ℕ) (t : Fin N → ℝ) (f : Fin N → Cn n → ℂ),
      (∀ i : Fin N, f i ∈ Aclass Λ.recip (t i)) →
      (∏ i : Fin N, f i) ∈ Aclass Λ.recip (∑ i : Fin N, t i)) ∧
    (∀ (N : ℕ) (t : Fin N → ℝ) (p : Fin N → Poly (Fin n)),
      (∀ i : Fin N, p i ∈ Hclass Λ.recip (t i)) →
      (∏ i : Fin N, p i) ∈ Hclass Λ.recip (∑ i : Fin N, t i)) ∧
    (∀ (N : ℕ) (t : Fin N → ℝ) (f : Fin N → Cn n → ℂ),
      (∀ i : Fin N, f i ∈ HclassFn Λ.recip (t i)) →
      (∏ i : Fin N, f i) ∈ HclassFn Λ.recip (∑ i : Fin N, t i)) ∧
    (∀ g : Cn n → ℂ, SmoothNear g 0 →
      g ∈ Aclass Λ.recip 0 ∧
      ∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t, f * g ∈ Aclass Λ.recip t) := by
  have hbasic := Aclass.basic Λ
  -- Step 1: Differentiation lowers Aclass weight by 1 / lambda_k
  have step1 : ∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t, ∀ k : Fin n,
      dz k f ∈ Aclass Λ.recip (t - Λ.recip k) ∧
      dzbar k f ∈ Aclass Λ.recip (t - Λ.recip k) :=
    fun _ _ hf k => ⟨aclass_dz hf k, aclass_dzbar hf k⟩
  -- Step 2: Binary product in Aclass via multi-index Leibniz rule
  have step2 : ∀ (t₁ t₂ : ℝ), ∀ f₁ ∈ Aclass Λ.recip t₁, ∀ f₂ ∈ Aclass Λ.recip t₂,
      f₁ * f₂ ∈ Aclass Λ.recip (t₁ + t₂) :=
    fun _ _ _ hf₁ _ hf₂ => aclass_mul hf₁ hf₂
  -- Step 3: General N-fold product in Aclass by induction on N using Step 2
  have step3 : ∀ (N : ℕ) (t : Fin N → ℝ) (f : Fin N → Cn n → ℂ),
      (∀ i : Fin N, f i ∈ Aclass Λ.recip (t i)) →
      (∏ i : Fin N, f i) ∈ Aclass Λ.recip (∑ i : Fin N, t i) := by
    intro N
    induction N with
    | zero =>
      intro _ _ _
      rw [Fin.prod_univ_zero, Fin.sum_univ_zero]
      exact hbasic.2.2.1 0 le_rfl 1 (SmoothNear.const 1 0)
    | succ N ih =>
      intro t f hf
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      exact step2 _ _ _ (hf 0) _ (ih (fun i => t i.succ) (fun i => f i.succ) (fun i => hf i.succ))
  -- Step 4: Differentiation and N-fold products for Hclass and HclassFn
  have step4 :
      (∀ (t : ℝ), ∀ p ∈ Hclass Λ.recip t, ∀ k : Fin n,
        Poly.pderivZ k p ∈ Hclass Λ.recip (t - Λ.recip k) ∧
        Poly.pderivZbar k p ∈ Hclass Λ.recip (t - Λ.recip k)) ∧
      (∀ (t : ℝ), ∀ f ∈ HclassFn Λ.recip t, ∀ k : Fin n,
        dz k f ∈ HclassFn Λ.recip (t - Λ.recip k) ∧
        dzbar k f ∈ HclassFn Λ.recip (t - Λ.recip k)) ∧
      (∀ (N : ℕ) (t : Fin N → ℝ) (p : Fin N → Poly (Fin n)),
        (∀ i : Fin N, p i ∈ Hclass Λ.recip (t i)) →
        (∏ i : Fin N, p i) ∈ Hclass Λ.recip (∑ i : Fin N, t i)) ∧
      (∀ (N : ℕ) (t : Fin N → ℝ) (f : Fin N → Cn n → ℂ),
        (∀ i : Fin N, f i ∈ HclassFn Λ.recip (t i)) →
        (∏ i : Fin N, f i) ∈ HclassFn Λ.recip (∑ i : Fin N, t i)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ hp k
      exact ⟨hp.pderivZ k, hp.pderivZbar k⟩
    · intro _ _ hf k
      obtain ⟨p, hp, rfl⟩ := hf
      exact ⟨⟨Poly.pderivZ k p, hp.pderivZ k, Poly.dz_toFn k p⟩,
             ⟨Poly.pderivZbar k p, hp.pderivZbar k, Poly.dzbar_toFn k p⟩⟩
    · intro N
      induction N with
      | zero =>
        intro _ _ _
        rw [Fin.prod_univ_zero, Fin.sum_univ_zero]
        exact one_mem_Hclass Λ.recip
      | succ N ih =>
        intro t p hp
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        exact Hclass.mul (hp 0) (ih (fun i => t i.succ) (fun i => p i.succ) (fun i => hp i.succ))
    · intro N
      induction N with
      | zero =>
        intro _ _ _
        rw [Fin.prod_univ_zero, Fin.sum_univ_zero]
        exact one_mem_HclassFn Λ.recip
      | succ N ih =>
        intro t f hf
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        exact hclassFn_mul (hf 0) (ih (fun i => t i.succ) (fun i => f i.succ) (fun i => hf i.succ))
  -- Step 5: Smooth g lies in Aclass(0) and fg lies in Aclass(t)
  have step5 : ∀ g : Cn n → ℂ, SmoothNear g 0 →
      g ∈ Aclass Λ.recip 0 ∧
      ∀ (t : ℝ), ∀ f ∈ Aclass Λ.recip t, f * g ∈ Aclass Λ.recip t := by
    intro g hg
    have hg0 : g ∈ Aclass Λ.recip 0 := hbasic.2.2.1 0 le_rfl g hg
    refine ⟨hg0, fun t f hf => ?_⟩
    have hmul := step2 t 0 f hf g hg0
    rwa [add_zero] at hmul
  exact ⟨step1, step4.1, step4.2.1, step3, step4.2.2.1, step4.2.2.2, step5⟩

end Catlin.C84

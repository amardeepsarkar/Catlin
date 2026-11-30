import Mathlib
import Catlin.C84.W2a.Conventions

set_option autoImplicit false

open Catlin

namespace Catlin.C84.W3

private theorem term_le_wt {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 ≤ μ j)
    (α β : Fin n → ℕ) (i : Fin n) :
    ((α i : ℝ) + (β i : ℝ)) * μ i ≤ wt μ α β :=
  Finset.single_le_sum
    (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ j))
    (Finset.mem_univ i)

private theorem mu_le_wt_of_not_zero {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 ≤ μ j)
    {α β : Fin n → ℕ} {i : Fin n} (hi : ¬ (α i = 0 ∧ β i = 0)) :
    μ i ≤ wt μ α β := by
  have h1_nat : 1 ≤ α i + β i := by omega
  have h1_real : (1 : ℝ) ≤ (α i : ℝ) + (β i : ℝ) := by exact_mod_cast h1_nat
  calc
    μ i = 1 * μ i := (one_mul (μ i)).symm
    _ ≤ ((α i : ℝ) + (β i : ℝ)) * μ i := mul_le_mul_of_nonneg_right h1_real (hμ i)
    _ ≤ wt μ α β := term_le_wt hμ α β i

private theorem one_le_midxAbs_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    1 ≤ midxAbs α := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := Function.ne_iff.mp hα
  have hpos : 1 ≤ α i := Nat.pos_of_ne_zero hi
  exact hpos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- [c84:aux:W3-weight-vars] Variables, degree lower bounds, and vanishing at `0` forced by
weighted homogeneity `f ∈ ℋ(w; Λ)` for positive weights `Λ = (λ_1, …, λ_n)`. -/
theorem weightVars {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 < lam i)
    {w : ℝ} {f : Poly (Fin n)} (hf : f ∈ Hclass (fun i => 1 / lam i) w) :
    ((w < 0 → f = 0) ∧ (w = 0 → ∃ c : ℂ, f = MvPolynomial.C c)) ∧
    (W2.DependsOnZ {i : Fin n | 1 / lam i ≤ w} f ∧
      ∀ k : Fin n, w < 1 / lam k → W2.DependsOnZ {i : Fin n | lam k < lam i} f) ∧
    (∀ k : Fin n, w = 1 / lam k → W2.WithoutPureTerms f →
      W2.DependsOnZ {i : Fin n | lam k < lam i} f ∧
        ∀ α β : Fin n → ℕ, Poly.zcoeff f α β ≠ 0 → 2 ≤ midxAbs α + midxAbs β) ∧
    (∀ S : Set (Fin n), (∀ i ∈ S, 1 / lam i ≤ (1 / 3 : ℝ)) → W2.DependsOnZ S f →
      ∀ α β : Fin n → ℕ, Poly.zcoeff f α β ≠ 0 →
        3 * w ≤ ((midxAbs α + midxAbs β : ℕ) : ℝ)) ∧
    (0 < w → Poly.toFn f 0 = 0) := by
  let μ : Fin n → ℝ := fun i => 1 / lam i
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i => one_div_pos.mpr (hlam i)
  have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i => le_of_lt (hμ_pos i)
  have hwt : ∀ α β : Fin n → ℕ, Poly.zcoeff f α β ≠ 0 → wt μ α β = w :=
    mem_Hclass_iff.mp hf
  -- Step 1: Nonnegativity of weights gives (a) for w < 0, w = 0 and (e) for w > 0
  have step1 :
      ((w < 0 → f = 0) ∧ (w = 0 → ∃ c : ℂ, f = MvPolynomial.C c)) ∧
        (0 < w → Poly.toFn f 0 = 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hw
      apply Poly.ext_coeff
      intro α β
      rw [Poly.zcoeff_zero]
      by_contra hc
      linarith [hwt α β hc, wt_nonneg hμ_nonneg α β]
    · intro hw
      refine ⟨Poly.zcoeff f 0 0, Poly.ext_coeff fun α β => ?_⟩
      rw [Poly.zcoeff_C]
      by_cases h0 : α = 0 ∧ β = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp
      · simp only [h0, ↓reduceIte]
        by_contra hc
        have heq : wt μ α β = 0 := (hwt α β hc).trans hw
        exact h0 ((W2.wt_eq_zero_iff_of_pos hμ_pos α β).mp heq)
    · intro hw
      have h0 : (fun j : Fin n => (0 : Cn n) j) = 0 := by
        funext j
        simp
      change Poly.zeval f (fun j : Fin n => (0 : Cn n) j) = 0
      rw [h0, Poly.zeval_zero_eq_zcoeff]
      by_contra hc
      have heq := hwt 0 0 hc
      rw [wt_zero] at heq
      linarith
  -- Step 2: Any variable occurring in f has weight 1 / lam i ≤ w, giving (b)
  have step2 :
      W2.DependsOnZ {i : Fin n | 1 / lam i ≤ w} f ∧
        ∀ k : Fin n, w < 1 / lam k → W2.DependsOnZ {i : Fin n | lam k < lam i} f := by
    have hdep_le : W2.DependsOnZ {i : Fin n | 1 / lam i ≤ w} f := by
      intro α β hc i hi
      by_contra hnot0
      have hle : μ i ≤ wt μ α β := mu_le_wt_of_not_zero hμ_nonneg hnot0
      rw [hwt α β hc] at hle
      exact hi hle
    refine ⟨hdep_le, fun k hwk => hdep_le.mono fun i hi => ?_⟩
    have hlt : 1 / lam i < 1 / lam k := lt_of_le_of_lt hi hwk
    have hmul := (div_lt_div_iff₀ (hlam i) (hlam k)).mp hlt
    change lam k < lam i
    linarith
  -- Step 3: When w = 1 / lam k and f has no pure terms, only lam i > lam k occur and degree ≥ 2: (c)
  have step3 :
      ∀ k : Fin n, w = 1 / lam k → W2.WithoutPureTerms f →
        W2.DependsOnZ {i : Fin n | lam k < lam i} f ∧
          ∀ α β : Fin n → ℕ, Poly.zcoeff f α β ≠ 0 → 2 ≤ midxAbs α + midxAbs β := by
    intro k hw hpure
    refine ⟨?_, ?_⟩
    · intro α β hc i hi
      have hlam_ik : lam i ≤ lam k := le_of_not_gt hi
      have hμ_ki : μ k ≤ μ i := (div_le_div_iff₀ (hlam k) (hlam i)).mpr (by linarith)
      have hwt_eq : wt μ α β = μ k := (hwt α β hc).trans hw
      by_contra hnot0
      have h1_nat : 1 ≤ α i + β i := by omega
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * μ j) (Finset.mem_univ i)
      change ((α i : ℝ) + (β i : ℝ)) * μ i +
          ∑ j ∈ Finset.univ.erase i, ((α j : ℝ) + (β j : ℝ)) * μ j = wt μ α β at hsplit
      rw [hwt_eq] at hsplit
      have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ((α j : ℝ) + (β j : ℝ)) * μ j :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_nonneg j)
      have hnot2 : ¬ 2 ≤ α i + β i := by
        intro h2
        have h2_real : (2 : ℝ) ≤ (α i : ℝ) + (β i : ℝ) := by exact_mod_cast h2
        have h2μ : 2 * μ i ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
          mul_le_mul_of_nonneg_right h2_real (hμ_nonneg i)
        linarith [hμ_pos k]
      have hab1 : α i + β i = 1 := by omega
      have hab1_real : (α i : ℝ) + (β i : ℝ) = 1 := by exact_mod_cast hab1
      rw [hab1_real, one_mul] at hsplit
      have hrest0 : ∑ j ∈ Finset.univ.erase i, ((α j : ℝ) + (β j : ℝ)) * μ j = 0 := by linarith
      have hall_zero : ∀ j : Fin n, j ≠ i → α j = 0 ∧ β j = 0 := by
        intro j hji
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hj_eq := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ_nonneg l)).mp
            hrest0 j hj_mem
        have hj_sum : (α j : ℝ) + (β j : ℝ) = 0 :=
          (mul_eq_zero.mp hj_eq).resolve_right (ne_of_gt (hμ_pos j))
        have hαj : (α j : ℝ) = 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) (α j), Nat.cast_nonneg (α := ℝ) (β j)]
        have hβj : (β j : ℝ) = 0 := by
          linarith [Nat.cast_nonneg (α := ℝ) (α j), Nat.cast_nonneg (α := ℝ) (β j)]
        exact ⟨Nat.cast_eq_zero.mp hαj, Nat.cast_eq_zero.mp hβj⟩
      have hcases : (α i = 1 ∧ β i = 0) ∨ (α i = 0 ∧ β i = 1) := by omega
      rcases hcases with ⟨hαi, hβi⟩ | ⟨hαi, hβi⟩
      · have hβ0 : β = 0 := by
          funext j
          by_cases hji : j = i
          · subst hji; exact hβi
          · exact (hall_zero j hji).2
        have hα_ne : α ≠ 0 := fun h0 => by
          have := congrFun h0 i
          simp [hαi] at this
        exact hpure α β hc (Or.inl ⟨hβ0, hα_ne⟩)
      · have hα0 : α = 0 := by
          funext j
          by_cases hji : j = i
          · subst hji; exact hαi
          · exact (hall_zero j hji).1
        have hβ_ne : β ≠ 0 := fun h0 => by
          have := congrFun h0 i
          simp [hβi] at this
        exact hpure α β hc (Or.inr ⟨hα0, hβ_ne⟩)
    · intro α β hc
      have hw_pos : 0 < w := hw.symm ▸ hμ_pos k
      have hnp := (W2.withoutPureTerms_iff f).mp hpure α β hc
      have hα_ne : α ≠ 0 := by
        intro hα0
        have hβ0 : β = 0 := hnp.2 hα0
        have h0 : wt μ α β = 0 := by simp [hα0, hβ0]
        linarith [hwt α β hc]
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        exact hα_ne (hnp.1 hβ0)
      have h1α := one_le_midxAbs_of_ne_zero hα_ne
      have h1β := one_le_midxAbs_of_ne_zero hβ_ne
      omega
  -- Step 4: Variables of weight ≤ 1 / 3 force total degree ≥ 3 * w: (d)
  have step4 :
      ∀ S : Set (Fin n), (∀ i ∈ S, 1 / lam i ≤ (1 / 3 : ℝ)) → W2.DependsOnZ S f →
        ∀ α β : Fin n → ℕ, Poly.zcoeff f α β ≠ 0 →
          3 * w ≤ ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
    intro S hS hdep α β hc
    have hsum_le : wt μ α β ≤ ∑ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * (1 / 3 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · exact mul_le_mul_of_nonneg_left (hS i hi)
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · obtain ⟨hαi, hβi⟩ := hdep α β hc i hi
        simp [hαi, hβi]
    rw [hwt α β hc, ← Finset.sum_mul, Finset.sum_add_distrib] at hsum_le
    have hcast :
        (∑ i : Fin n, (α i : ℝ)) + (∑ i : Fin n, (β i : ℝ)) =
          ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
      simp [midxAbs, Nat.cast_add, Nat.cast_sum]
    rw [hcast] at hsum_le
    linarith
  exact ⟨step1.1, step2, step3, step4, step1.2⟩

end Catlin.C84.W3

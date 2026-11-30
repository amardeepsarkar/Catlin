import Mathlib
import Catlin.C84.W1a.Distinguished
import Catlin.C84.W1a.Multitype
import Catlin.C84.W1a.MultitypeExists
import Catlin.C84.W4b.Adm

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

private theorem aclass_mono_of_le {n : ℕ} {Λ₁ Λ₂ : Weight n}
    (hle : ∀ i : Fin n, Λ₁ i ≤ Λ₂ i) (t : ℝ) :
    Aclass Λ₂.recip t ⊆ Aclass Λ₁.recip t := by
  intro f hf
  refine ⟨hf.1, fun α β hlt => hf.2 α β (lt_of_le_of_lt ?_ hlt)⟩
  unfold wt
  refine Finset.sum_le_sum fun i _ => ?_
  have hrec : Λ₂.recip i ≤ Λ₁.recip i :=
    (wtRecip_le_wtRecip_iff (Λ₁.one_le i) (Λ₂.one_le i)).mpr (hle i)
  exact mul_le_mul_of_nonneg_left hrec (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- [c84:aux:W4-dominating] For any `μ ∈ adm(ℳ^v(z₀))` with `m_v < ∞` and `μ ≤ m_{v+1}`, the
constant-tail weight `Λ° = (m_1, …, m_v, μ, …, μ)` is componentwise dominated by a distinguished
weight and admits local biholomorphic coordinates `χ` with `χ(z₀) = 0` and `r_1 ∘ χ⁻¹ ∈ 𝒜(1; Λ°)`. -/
theorem dominating {n v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < n)
    {U : Set (Cn n)} {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (hr₁ : IsLocalDefining U r₁) (hz₀ : z₀ ∈ U) (hr₁0 : r₁ z₀ = 0)
    (hmv : multitype r₁ z₀ ⟨v - 1, by omega⟩ < ⊤)
    {μ : ℝ} (hμ_adm : μ ∈ adm (prefixWeight v (multitype r₁ z₀)))
    (hμ_le : (μ : WithTop ℝ) ≤ multitype r₁ z₀ ⟨v, hv2⟩) :
    let Λ₀ : Weight n := extendWeight n (prefixWeight v (multitype r₁ z₀)) hμ_adm
    (∃ Λ'' ∈ Distinguished r₁ z₀, ∀ i : Fin n, Λ₀ i ≤ Λ'' i) ∧
    (∃ (V V' : Set (Cn n)) (χ ψ : Cn n → Cn n),
      IsBiholomorphismOn V V' χ ψ ∧ z₀ ∈ V ∧ χ z₀ = 0 ∧
      (fun w => cplx r₁ (ψ w)) ∈ Aclass Λ₀.recip 1) := by
  intro Λ₀
  have hsmooth : SmoothNear r₁ z₀ := ⟨U, hr₁.isOpen, hz₀, hr₁.smooth⟩
  have hD : (Distinguished r₁ z₀).Nonempty := Distinguished.nonempty hsmooth hr₁0
  obtain ⟨M, hLUB, -, hAttain, hApproach⟩ := multitypeExists hD
  have hM_eq : multitype r₁ z₀ = M := multitype_eq_of_isLUB hLUB
  let j₀ : Fin n := ⟨v, hv2⟩
  have hΛ₀_lt : ∀ (i : Fin n), i.val < v → Λ₀ i = multitype r₁ z₀ i := by
    intro i hi
    rw [extendWeight_apply_of_lt _ hμ_adm i hi,
      prefixWeight_apply_of_lt _ ⟨i.val, hi⟩ (lt_trans hi hv2)]
  have hΛ₀_ge : ∀ (i : Fin n), v ≤ i.val → Λ₀ i = (μ : WithTop ℝ) :=
    fun i hi => extendWeight_apply_of_ge _ hμ_adm i hi
  -- Step 1: Case μ < m_{v+1} via the approach property of multitypeExists (3).
  have step1 : (μ : WithTop ℝ) < multitype r₁ z₀ j₀ →
      ∃ Λ'' ∈ Distinguished r₁ z₀, ∀ i : Fin n, Λ₀ i ≤ Λ'' i := by
    intro hlt
    have hltM : (μ : WithTop ℝ) < M j₀ := hM_eq ▸ hlt
    have hprevM : ∀ hj : 0 < j₀.val, M ⟨j₀.val - 1, by omega⟩ < ⊤ := by
      intro _
      simpa [j₀, hM_eq] using hmv
    obtain ⟨Λ'', hΛ''D, hpref, hgt⟩ := hApproach j₀ hprevM μ hltM
    refine ⟨Λ'', hΛ''D, fun i => ?_⟩
    by_cases hi : i.val < v
    · have hij₀ : i < j₀ := Fin.lt_def.mpr hi
      rw [hΛ₀_lt i hi, hM_eq, ← hpref i hij₀]
    · have hj₀i : j₀ ≤ i := Fin.le_def.mpr (not_lt.mp hi)
      rw [hΛ₀_ge i (not_lt.mp hi)]
      exact le_trans (le_of_lt hgt) (Λ''.mono hj₀i)
  -- Step 2: Case μ = m_{v+1} < ∞ via the attainment property of multitypeExists (2).
  have step2 : (μ : WithTop ℝ) = multitype r₁ z₀ j₀ →
      ∃ Λ'' ∈ Distinguished r₁ z₀, ∀ i : Fin n, Λ₀ i ≤ Λ'' i := by
    intro heq
    have hMj₀_lt : M j₀ < ⊤ := by
      rw [← hM_eq, ← heq]
      exact WithTop.coe_lt_top μ
    obtain ⟨Λ'', hΛ''D, hpref⟩ := hAttain j₀ hMj₀_lt
    refine ⟨Λ'', hΛ''D, fun i => ?_⟩
    by_cases hi : i.val < v
    · have hij₀ : i ≤ j₀ := Fin.le_def.mpr (le_of_lt hi)
      rw [hΛ₀_lt i hi, hM_eq, ← hpref i hij₀]
    · have hj₀i : j₀ ≤ i := Fin.le_def.mpr (not_lt.mp hi)
      rw [hΛ₀_ge i (not_lt.mp hi), heq, hM_eq, ← hpref j₀ le_rfl]
      exact Λ''.mono hj₀i
  have hdom : ∃ Λ'' ∈ Distinguished r₁ z₀, ∀ i : Fin n, Λ₀ i ≤ Λ'' i := by
    rcases lt_or_eq_of_le hμ_le with hlt | heq
    · exact step1 hlt
    · exact step2 heq
  -- Step 3: Componentwise domination Λ'' ≥ Λ° implies Aclass Λ'' 1 ⊆ Aclass Λ° 1.
  have step3 : ∃ (V V' : Set (Cn n)) (χ ψ : Cn n → Cn n),
      IsBiholomorphismOn V V' χ ψ ∧ z₀ ∈ V ∧ χ z₀ = 0 ∧
      (fun w => cplx r₁ (ψ w)) ∈ Aclass Λ₀.recip 1 := by
    obtain ⟨Λ'', ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, hA⟩, hle⟩ := hdom
    exact ⟨V, V', χ, ψ, hbi, hz₀V, hχ0, aclass_mono_of_le hle 1 hA⟩
  exact ⟨hdom, step3⟩

end Catlin.C84.W4

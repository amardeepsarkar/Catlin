import Catlin.C87.W7a2.Eset

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-E-members] Membership, integer representations, last-entry upper bound, and one-step `Γ'(T)` extension characterization for `E_{v+1}(Λ_v)` (Catlin 1987, §5). -/
theorem EsetMembers {n q T : ℕ} (hT : 1 ≤ T)
    {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T) (hv : Λ.length ≤ n - q) :
    (∀ ν : Fin n → ℕ, headWt Λ ν < 1 → 1 ≤ tailAbs Λ.length ν →
      let lam_ν : ℝ := (tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν)
      let rep_ν : ℕ → ℕ := fun i => if h : i < n then ν ⟨i, h⟩ else 0
      ν ⟨0, by have := hΛ.1; omega⟩ = 0 ∧
      lam_ν ∈ Eset Λ ∧
      IsEsetRep Λ lam_ν rep_ν (tailAbs Λ.length ν)) ∧
    ((2 ≤ Λ.length →
        let lam_v : ℝ := Λ.getLast (ne_nil_of_mem_GammaPrime hΛ)
        lam_v ∈ Eset Λ ∧ ∃ a : ℕ → ℕ, IsEsetRep Λ lam_v a 1) ∧
      ((T : ℝ) ∈ Eset Λ ∧ IsEsetRep Λ (T : ℝ) 0 T)) ∧
    (∀ (lam : ℝ) (a : ℕ → ℕ) (aLast : ℕ),
      IsEsetRep Λ lam a aLast → lam ≤ (T : ℝ) → aLast ≤ T) ∧
    (∀ lam : ℝ,
      Λ ++ [lam] ∈ GammaPrime n q T ↔
        lam ∈ Eset Λ ∩ Set.Icc (tildeLam Λ) (T : ℝ)) := by
  -- Step 1: λ₁ = 1 and a(ν) ≥ ν₁ force ν₁ = 0 when a(ν) < 1, and λ(ν) = b(ν) / (1 - a(ν)) has
  -- integer representation (ν₂, …, νᵥ; b(ν)).
  have step1 :
      ∀ ν : Fin n → ℕ, headWt Λ ν < 1 → 1 ≤ tailAbs Λ.length ν →
        let lam_ν : ℝ := (tailAbs Λ.length ν : ℝ) / (1 - headWt Λ ν)
        let rep_ν : ℕ → ℕ := fun i => if h : i < n then ν ⟨i, h⟩ else 0
        ν ⟨0, by have := hΛ.1; omega⟩ = 0 ∧
        lam_ν ∈ Eset Λ ∧
        IsEsetRep Λ lam_ν rep_ν (tailAbs Λ.length ν) := by
    intro ν ha hb
    have hres := isEsetRep_of_headWt_lt_one (ne_nil_of_mem_GammaPrime hΛ) hΛ.2.2.1
      (entry_pos_of_mem_GammaPrime hΛ) (by omega : Λ.length ≤ n) ha hb
    exact ⟨hres.1 (by have := hΛ.1; omega), ⟨_, _, hres.2⟩, hres.2⟩
  -- Step 2: λᵥ ∈ E_{v+1}(Λᵥ) with a_{v+1} = 1 (when v ≥ 2), and T ∈ E_{v+1}(Λᵥ) with (0, …, 0; T).
  have step2 :
      (2 ≤ Λ.length →
        let lam_v : ℝ := Λ.getLast (ne_nil_of_mem_GammaPrime hΛ)
        lam_v ∈ Eset Λ ∧ ∃ a : ℕ → ℕ, IsEsetRep Λ lam_v a 1) ∧
      ((T : ℝ) ∈ Eset Λ ∧ IsEsetRep Λ (T : ℝ) 0 T) := by
    refine ⟨fun hv2 => ?_, natCast_mem_Eset Λ hT, natCast_isEsetRep Λ hT⟩
    obtain ⟨a, hrep⟩ := getLast_isEsetRep_one_of_mem_GammaPrime hΛ hv2
    exact ⟨⟨a, 1, hrep⟩, a, hrep⟩
  -- Step 3: Nonnegativity gives a_{v+1} / λ ≤ 1, hence a_{v+1} ≤ λ ≤ T.
  have step3 :
      ∀ (lam : ℝ) (a : ℕ → ℕ) (aLast : ℕ),
        IsEsetRep Λ lam a aLast → lam ≤ (T : ℝ) → aLast ≤ T := by
    intro lam a aLast hrep hle
    exact hrep.aLast_le_of_le_nat (fun i hi _ => (entry_pos_of_mem_GammaPrime hΛ i hi).le) hle
  -- Step 4: Admissibility array correspondence, length bound, and order conditions characterize
  -- Λ ++ [λ] ∈ Γ'(T) as λ ∈ E_{v+1}(Λᵥ) ∩ [λ̃ᵥ, T].
  have step4 :
      ∀ lam : ℝ,
        Λ ++ [lam] ∈ GammaPrime n q T ↔
          lam ∈ Eset Λ ∩ Set.Icc (tildeLam Λ) (T : ℝ) := by
    intro lam
    exact append_mem_GammaPrime_iff hΛ hv lam
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C87

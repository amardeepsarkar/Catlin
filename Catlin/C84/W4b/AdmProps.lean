import Mathlib
import Catlin.C84.W4b.Adm

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-adm] Prefix closure, constant-tail extension into `Γ_{n, v+1}`, integer membership
and unboundedness, local finiteness and successor attainment, and rational-combination membership
for `adm(π)`. -/
theorem admProps {v : ℕ} (hv : 1 ≤ v) (π : Weight v) (hfin : π.IsFinite) :
    (∀ {n : ℕ} (Λ : Weight n), IsWeightTuple (ofLex (Λ.prefixTuple v))) ∧
    (∀ {μ : ℝ} (hμ : μ ∈ adm π) (n : ℕ), v + 1 ≤ n →
      IsWeightTuple (extendTuple n (⇑π) (μ : WithTop ℝ)) ∧
      (extendWeight n π hμ).InGammaNV (v + 1)) ∧
    ((∀ N : ℤ, π.toRealTuple ⟨v - 1, by omega⟩ ≤ (N : ℝ) → (N : ℝ) ∈ adm π) ∧
      ¬ BddAbove (adm π)) ∧
    ((∀ T : ℝ, (adm π ∩ Set.Icc (π.toRealTuple ⟨v - 1, by omega⟩) T).Finite) ∧
      (∀ μ ∈ adm π, IsLeast (adm π ∩ Set.Ioi μ) (succ π μ))) ∧
    (∀ (c : Fin v → ℕ) (b : ℕ), 1 ≤ b →
      (∑ i : Fin v, (c i : ℝ) * π.recip i) < 1 →
      π.toRealTuple ⟨v - 1, by omega⟩ ≤ (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) →
      (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) ∈ adm π) := by
  -- Step 1 (a): Prefix truncation Λ^v satisfies IsWeightTuple.
  have step1 : ∀ {n : ℕ} (Λ : Weight n), IsWeightTuple (ofLex (Λ.prefixTuple v)) :=
    fun Λ => isWeightTuple_prefixTuple v Λ
  -- Step 2 (b): Constant-tail extension by μ ∈ adm(π) lies in Γ_{n, v+1}.
  have step2 : ∀ {μ : ℝ} (hμ : μ ∈ adm π) (n : ℕ), v + 1 ≤ n →
      IsWeightTuple (extendTuple n (⇑π) (μ : WithTop ℝ)) ∧
      (extendWeight n π hμ).InGammaNV (v + 1) :=
    fun hμ n _ => ⟨isWeightTuple_extendTuple n hμ, extendWeight_inGammaNV π hμ⟩
  -- Step 3 (c): Every integer N ≥ λ_v lies in adm(π), hence adm(π) is unbounded above.
  have step3 : (∀ N : ℤ, π.toRealTuple ⟨v - 1, by omega⟩ ≤ (N : ℝ) → (N : ℝ) ∈ adm π) ∧
      ¬ BddAbove (adm π) :=
    ⟨fun _ hle => intCast_mem_adm_of_last_le hv hfin hle, not_bddAbove_adm hfin⟩
  -- Step 4 (d): adm(π) ∩ [λ_v, T] is finite and succ_π(μ) is the least element of adm(π) ∩ (μ, ∞).
  have step4 : (∀ T : ℝ, (adm π ∩ Set.Icc (π.toRealTuple ⟨v - 1, by omega⟩) T).Finite) ∧
      (∀ μ ∈ adm π, IsLeast (adm π ∩ Set.Ioi μ) (succ π μ)) :=
    ⟨fun T => finite_adm_inter_Icc π _ T, fun μ _ => isLeast_succ hfin μ⟩
  -- Step 5 (e): Rational combination b / (1 - ∑ c_i / λ_i) ≥ λ_v lies in adm(π).
  have step5 : ∀ (c : Fin v → ℕ) (b : ℕ), 1 ≤ b →
      (∑ i : Fin v, (c i : ℝ) * π.recip i) < 1 →
      π.toRealTuple ⟨v - 1, by omega⟩ ≤ (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) →
      (b : ℝ) / (1 - ∑ i : Fin v, (c i : ℝ) * π.recip i) ∈ adm π :=
    fun c _ hb ha hle => div_one_sub_mem_adm_of_last_le hv hfin c hb ha hle
  exact ⟨step1, step2, step3, step4, step5⟩

end Catlin.C84.W4

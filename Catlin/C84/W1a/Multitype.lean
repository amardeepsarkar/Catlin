import Mathlib
import Catlin.C84.W1a.Distinguished

/-!
# Catlin.C84.W1a.Multitype

Catlin's multitype `𝓜(z₀) = (m_1, …, m_n) ∈ Γ_n` and its prefixes `𝓜^v(z₀) = (m_1, …, m_v)`
(blueprint `c84:def:multitype`, Catlin 1984, p. 530 and p. 538).

* Defined totally via `weightSup (Distinguished r₁ z₀)`: when `𝒟(r₁, z₀)` admits a least upper
  bound in `(Γ_n, ≤)` (lexicographic linear order — proved for every nonempty subset of `Γ_n` in
  the separate lemma node `c84:aux:W1-multitype-exists`), `multitype r₁ z₀` is that unique LUB;
  if no LUB in `Γ_n` existed, `weightSup` defaults to `⊤ = (∞, …, ∞)` (on `∅`, `⊥ = (1, …, 1)` is
  the LUB of `∅`, proved in `weightSup_empty`).
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C84

variable {n : ℕ}

open Classical in
/-- Least upper bound of a subset `D ⊆ Γ_n` in `(Weight n, ≤)` (lexicographic order), defaulting
to `⊤ = (∞, …, ∞)` if no LUB in `Weight n` exists. -/
noncomputable def weightSup (D : Set (Weight n)) : Weight n :=
  if h : ∃ M : Weight n, IsLUB D M then Classical.choose h else ⊤

/-- [c84:def:multitype] Catlin's multitype `𝓜(z₀) = (m_1, …, m_n) ∈ Γ_n` of `r₁` at `z₀`: the
least upper bound in `Γ_n` (with respect to the lexicographic order) of the set
`Distinguished r₁ z₀` of distinguished weights. -/
noncomputable def multitype (r₁ : Cn n → ℝ) (z₀ : Cn n) : Weight n :=
  weightSup (Distinguished r₁ z₀)

/-- Prefix `𝓜^v(z₀) := (m_1, …, m_v) : WeightTuple v` (`c84:def:multitype`). -/
noncomputable def multitypePrefix (v : ℕ) (r₁ : Cn n → ℝ) (z₀ : Cn n) : WeightTuple v :=
  (multitype r₁ z₀).prefixTuple v

section API

theorem weightSup_isLUB {D : Set (Weight n)} (h : ∃ M : Weight n, IsLUB D M) :
    IsLUB D (weightSup D) := by
  classical
  simpa [weightSup, h] using Classical.choose_spec h

theorem weightSup_eq_of_isLUB {D : Set (Weight n)} {M : Weight n} (hM : IsLUB D M) :
    weightSup D = M :=
  (weightSup_isLUB ⟨M, hM⟩).unique hM

theorem le_weightSup {D : Set (Weight n)} (h : ∃ M : Weight n, IsLUB D M)
    {Λ : Weight n} (hΛ : Λ ∈ D) : Λ ≤ weightSup D :=
  (weightSup_isLUB h).1 hΛ

theorem weightSup_le {D : Set (Weight n)} (h : ∃ M : Weight n, IsLUB D M)
    {U : Weight n} (hU : ∀ Λ ∈ D, Λ ≤ U) : weightSup D ≤ U :=
  (weightSup_isLUB h).2 hU

theorem weightSup_of_not_exists {D : Set (Weight n)} (h : ¬ ∃ M : Weight n, IsLUB D M) :
    weightSup D = ⊤ := by
  classical
  simp [weightSup, h]

@[simp] theorem weightSup_empty : weightSup (∅ : Set (Weight n)) = ⊥ :=
  weightSup_eq_of_isLUB isLUB_empty

theorem weightSup_singleton (Λ : Weight n) : weightSup ({Λ} : Set (Weight n)) = Λ :=
  weightSup_eq_of_isLUB isLUB_singleton

theorem multitype_isLUB {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (h : ∃ M : Weight n, IsLUB (Distinguished r₁ z₀) M) :
    IsLUB (Distinguished r₁ z₀) (multitype r₁ z₀) :=
  weightSup_isLUB h

theorem multitype_eq_of_isLUB {r₁ : Cn n → ℝ} {z₀ : Cn n} {M : Weight n}
    (hM : IsLUB (Distinguished r₁ z₀) M) : multitype r₁ z₀ = M :=
  weightSup_eq_of_isLUB hM

theorem le_multitype {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (h : ∃ M : Weight n, IsLUB (Distinguished r₁ z₀) M)
    {Λ : Weight n} (hΛ : Λ ∈ Distinguished r₁ z₀) : Λ ≤ multitype r₁ z₀ :=
  le_weightSup h hΛ

theorem multitype_le {r₁ : Cn n → ℝ} {z₀ : Cn n}
    (h : ∃ M : Weight n, IsLUB (Distinguished r₁ z₀) M)
    {U : Weight n} (hU : ∀ Λ ∈ Distinguished r₁ z₀, Λ ≤ U) : multitype r₁ z₀ ≤ U :=
  weightSup_le h hU

/-- `multitype r₁ z₀` depends only on the `nhds z₀` germ of `r₁`. -/
theorem multitype_congr_of_eventuallyEq {r₁ r₂ : Cn n → ℝ} {z₀ : Cn n}
    (h : r₁ =ᶠ[nhds z₀] r₂) : multitype r₁ z₀ = multitype r₂ z₀ := by
  simp only [multitype, Distinguished.congr_of_eventuallyEq h]

end API

end Catlin.C84

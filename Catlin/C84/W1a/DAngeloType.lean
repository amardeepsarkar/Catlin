import Mathlib
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.GermConvention

/-!
# Catlin.C84.W1a.DAngeloType

D'Angelo's `q`-type `Δ_q(bΩ, z₀) ∈ [0, ∞]` (`WithTop ℝ`) and 1-type `Δ_1(f, 0)`
(blueprint `c84:aux:W1-def-dangelo`, D'Angelo, Ann. of Math. 115 (1982); Catlin 1984 (1.5)).

* Computed in `ENNReal` (`CompleteLinearOrder`, where `sSup` and `sInf` are unconditional) and
  converted order-isomorphically to `WithTop ℝ` via `ennrealToWithTopReal` so that
  `multitype r z₀ ⟨n - q, _⟩ ≤ DAngeloType r z₀ q` in `c84:thm:main-statement` (4) compares two
  values of the exact same type `WithTop ℝ`.
* Junk values: for `q = 0` or `q > n` (including `n = 0`), `DAngeloType r₁ z₀ q = ⊤`.
-/

set_option autoImplicit false

open scoped ContDiff ENNReal
open Catlin

namespace Catlin.C84

/-- Order of vanishing `ν(g) := min {a + b : ∂_t^a ∂_{t̄}^b g(0) ≠ 0} ∈ ℕ∞` at `0 ∈ ℂ`
(`c84:aux:W1-def-dangelo`). Takes value `⊤` when all Wirtinger derivatives at `0` vanish. -/
noncomputable def vanishOrder1 (g : ℂ → ℂ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ a b : ℕ,
    (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[b] g) (0 : ℂ) ≠ 0 ∧ k = ((a + b : ℕ) : ℕ∞)}

/-- Coordinatewise minimum vanishing order `ν(γ) := min_j ν(γ_j) ∈ ℕ∞` of a curve `γ : ℂ → ℂᵐ`
at `0 ∈ ℂ` (`⊤` when `m = 0`). -/
noncomputable def vanishOrderCurve {m : ℕ} (γ : ℂ → Cn m) : ℕ∞ :=
  ⨅ j : Fin m, vanishOrder1 (fun t => γ t j)

/-- `γ : (ℂ, 0) → (ℂᵐ, 0)` is a nonconstant holomorphic curve germ through `0`: holomorphic on an
open neighbourhood of `0`, satisfying `γ 0 = 0`, and not eventually `0` near `0`. -/
def IsNonconstHolCurve0 {m : ℕ} (γ : ℂ → Cn m) : Prop :=
  (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ γ U) ∧
  γ 0 = 0 ∧ ¬ (γ =ᶠ[nhds (0 : ℂ)] 0)

/-- `ENNReal`-valued 1-type `Δ_1(f, 0) := sup_γ ν(f ∘ γ) / ν(γ)` over nonconstant holomorphic
curve germs `γ : (ℂ, 0) → (ℂᵐ, 0)`. -/
noncomputable def dangeloOneENNReal {m : ℕ} (f : Cn m → ℝ) : ℝ≥0∞ :=
  ⨆ (γ : ℂ → Cn m) (_ : IsNonconstHolCurve0 γ),
    ((vanishOrder1 (fun t => (f (γ t) : ℂ)) : ℕ∞) : ℝ≥0∞) /
      ((vanishOrderCurve γ : ℕ∞) : ℝ≥0∞)

/-- D'Angelo's 1-type `Δ_1(f, 0) ∈ WithTop ℝ` (`c84:aux:W1-def-dangelo`). -/
noncomputable def dangeloOne {m : ℕ} (f : Cn m → ℝ) : WithTop ℝ :=
  ennrealToWithTopReal (dangeloOneENNReal f)

/-- `ENNReal`-valued `q`-type `Δ_q(bΩ, z₀) := inf_ι Δ_1(r₁ ∘ (z₀ + ι), 0)` over injective
`ℂ`-linear maps `ι : ℂ^{n-q+1} → ℂⁿ` (`⊤` when `q = 0` or `q > n`). -/
noncomputable def dangeloENNReal {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : ℝ≥0∞ :=
  if 1 ≤ q ∧ q ≤ n then
    ⨅ (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n) (_ : Function.Injective ι),
      dangeloOneENNReal (fun w => r₁ (z₀ + ι w))
  else ⊤

/-- [c84:aux:W1-def-dangelo] D'Angelo's `q`-type `Δ_q(bΩ, z₀) ∈ [0, ∞]` (`WithTop ℝ`) for
`1 ≤ q ≤ n`, defined as the infimum over injective `ℂ`-linear maps `ι : ℂ^{n-q+1} → ℂⁿ` of
`Δ_1(r₁ ∘ (z₀ + ι), 0)` (returning `⊤` if `q = 0` or `q > n`). -/
noncomputable def DAngeloType {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) (q : ℕ) : WithTop ℝ :=
  ennrealToWithTopReal (dangeloENNReal r₁ z₀ q)

section API

@[simp] theorem vanishOrder1_zero : vanishOrder1 (0 : ℂ → ℂ) = ⊤ := by
  have hdz : ∀ k : ℕ, (dzDir (1 : ℂ))^[k] (0 : ℂ → ℂ) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h0 : dzDir (1 : ℂ) (0 : ℂ → ℂ) = 0 := by funext x; simp [dzDir]
      simp [ih, h0]
  have hdzb : ∀ k : ℕ, (dzbarDir (1 : ℂ))^[k] (0 : ℂ → ℂ) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h0 : dzbarDir (1 : ℂ) (0 : ℂ → ℂ) = 0 := by funext x; simp [dzbarDir]
      simp [ih, h0]
  have hemp : {k : ℕ∞ | ∃ a b : ℕ,
      (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[b] (0 : ℂ → ℂ)) (0 : ℂ) ≠ 0 ∧
      k = ((a + b : ℕ) : ℕ∞)} = ∅ := by
    ext k
    simp [hdzb, hdz]
  rw [vanishOrder1, hemp, sInf_empty]

theorem vanishOrder1_eq_zero_of_ne_zero {g : ℂ → ℂ} (hg : g 0 ≠ 0) :
    vanishOrder1 g = 0 := by
  apply le_antisymm _ zero_le
  apply sInf_le
  exact ⟨0, 0, by simpa using hg, rfl⟩

theorem one_le_vanishOrder1_of_eq_zero {g : ℂ → ℂ} (hg : g 0 = 0) :
    (1 : ℕ∞) ≤ vanishOrder1 g := by
  refine le_sInf ?_
  rintro k ⟨a, b, hne, rfl⟩
  by_cases hab : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := Nat.add_eq_zero_iff.mp hab
    exact False.elim (hne (by simpa using hg))
  · have hpos : 1 ≤ a + b := Nat.pos_of_ne_zero hab
    exact_mod_cast hpos

theorem one_le_vanishOrderCurve_of_eq_zero {m : ℕ} {γ : ℂ → Cn m} (hγ0 : γ 0 = 0) :
    (1 : ℕ∞) ≤ vanishOrderCurve γ :=
  le_iInf fun j => one_le_vanishOrder1_of_eq_zero (by simp [hγ0])

theorem DAngeloType_of_lt_one {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) {q : ℕ} (hq : q < 1) :
    DAngeloType r₁ z₀ q = ⊤ := by
  have hn : ¬ (1 ≤ q ∧ q ≤ n) := fun h => by omega
  simp [DAngeloType, dangeloENNReal, hn]

theorem DAngeloType_of_gt {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) {q : ℕ} (hq : n < q) :
    DAngeloType r₁ z₀ q = ⊤ := by
  have hn : ¬ (1 ≤ q ∧ q ≤ n) := fun h => by omega
  simp [DAngeloType, dangeloENNReal, hn]

theorem DAngeloType_le_of_injective {n : ℕ} (r₁ : Cn n → ℝ) (z₀ : Cn n) {q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) (ι : Cn (n + 1 - q) →ₗ[ℂ] Cn n)
    (hι : Function.Injective ι) :
    DAngeloType r₁ z₀ q ≤ dangeloOne (fun w => r₁ (z₀ + ι w)) := by
  rw [DAngeloType, dangeloOne, ennrealToWithTopReal_le_iff]
  have hq : 1 ≤ q ∧ q ≤ n := ⟨hq1, hqn⟩
  simp only [dangeloENNReal, hq]
  exact iInf₂_le ι hι

theorem le_dangeloOne {m : ℕ} (f : Cn m → ℝ) {γ : ℂ → Cn m} (hγ : IsNonconstHolCurve0 γ) :
    ennrealToWithTopReal
      (((vanishOrder1 (fun t => (f (γ t) : ℂ)) : ℕ∞) : ℝ≥0∞) /
        ((vanishOrderCurve γ : ℕ∞) : ℝ≥0∞)) ≤
      dangeloOne f := by
  rw [dangeloOne, ennrealToWithTopReal_le_iff]
  exact le_iSup₂ (f := fun (γ : ℂ → Cn m) (_ : IsNonconstHolCurve0 γ) =>
    (((vanishOrder1 (fun t => (f (γ t) : ℂ)) : ℕ∞) : ℝ≥0∞) /
      ((vanishOrderCurve γ : ℕ∞) : ℝ≥0∞))) γ hγ

end API

end Catlin.C84

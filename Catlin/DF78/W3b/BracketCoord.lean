import Catlin.DF78.W3b.NullTangentFields

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.DF78

/-- [df78:aux:W3-bracket-coeff] Coordinate formula for the Lie bracket of real smooth vector fields and Wirtinger expansion of their action on C¹ functions. -/
theorem bracketCoord {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {X Y : CVField N} (hX_smooth : X.SmoothOn U) (hX_real : IsRealOn U X)
    (hY_smooth : Y.SmoothOn U) (hY_real : IsRealOn U Y) :
    let a : Fin N → Cn N → ℂ := fun j => X.apply (fun w => w j)
    let b : Fin N → Cn N → ℂ := fun j => Y.apply (fun w => w j)
    (∀ j : Fin N, ∀ z ∈ U,
      (X.bracket Y).apply (fun w => w j) z = X.apply (b j) z - Y.apply (a j) z) ∧
    (∀ g : Cn N → ℂ, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
      X.apply g z =
        (∑ k : Fin N, a k z * dz k g z) +
          ∑ k : Fin N, conj (a k z) * dzbar k g z) := by
  have _ := And.intro hU (And.intro hX_smooth (And.intro hY_smooth hY_real))
  intro a b
  have step1 : ∀ j : Fin N, ∀ z ∈ U,
      (X.bracket Y).apply (fun w => w j) z = X.apply (b j) z - Y.apply (a j) z := by
    intro j z _
    have ha : a j = X.coeff j := by
      funext w
      exact apply_coord_eq_hol X j w
    have hb : b j = Y.coeff j := by
      funext w
      exact apply_coord_eq_hol Y j w
    rw [apply_coord_eq_hol (X.bracket Y) j z, ha, hb]
    exact CVField.bracket_coeff X Y j z
  have step2 : ∀ g : Cn N → ℂ, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
      X.apply g z =
        (∑ k : Fin N, a k z * dz k g z) +
          ∑ k : Fin N, conj (a k z) * dzbar k g z := by
    intro g _ z hz
    rw [CVField.apply_def]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : X.coeff k z = a k z := (apply_coord_eq_hol X k z).symm
      rw [hk]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hbar : X.bar z k = a k z := by
        rw [hX_real z hz]
        exact (apply_coord_eq_hol X k z).symm
      have hk : X.coeffBar k z = conj (a k z) := congrArg (starRingEnd ℂ) hbar
      rw [hk]
  exact ⟨step1, step2⟩

end Catlin.DF78

import Mathlib
import Catlin.C87.W5a.Dbar

/-!
# Catlin.C87.W5a.FormalAdjoint

The formal adjoint `ϑ` of `∂̄` on `C^1(Ω̄, Λ^{p,q})` (Definition 15.6, Catlin 1987, p. 134):
* `IsFormalAdjoint S u w`: relational specification (`1 ≤ q ≤ n`, `u ∈ C^1(Ω̄, Λ^{p,q})`,
  `w ∈ C^0(Ω̄, Λ^{p,q-1})`, and `(u, ∂̄v) = (w, v)` for all `v ∈ C^∞(Ω̄, Λ^{p,q-1})` with
  `supp v ⊆ Ω`).
* `HasFormalAdjoint S u`: existence of such `w`.
* `formalAdjoint S u`: the `(p, q - 1)`-form `ϑ u` (`[c87:def:W5-formal-adjoint]`), returning `0`
  outside `HasFormalAdjoint S u` (in particular for `q = 0` or `q > n`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section FormalAdjoint

variable {n p q : ℕ}

/-- Relational characterization of `ϑ u = w` (`c87:def:W5-formal-adjoint`):
`1 ≤ q ≤ n`, `u ∈ C^1(Ω̄, Λ^{p,q})`, `w ∈ C^0(Ω̄, Λ^{p,q-1})`, and `(u, ∂̄v) = (w, v)` for every
`v ∈ C^∞(Ω̄, Λ^{p,q-1})` with `supportInClosure S.Ω v ⊆ S.Ω`. -/
def IsFormalAdjoint (S : Setting n) (u : PQForm n p q) (w : PQForm n p (q - 1)) : Prop :=
  1 ≤ q ∧ q ≤ n ∧ CkOnClosure 1 S.Ω u ∧ CkOnClosure 0 S.Ω w ∧
    ∀ v : PQForm n p (q - 1),
      SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
        S.l2Inner u (dbarPred S v) = S.l2Inner w v

/-- Existence of the formal adjoint `ϑ u` in the sense of `c87:def:W5-formal-adjoint`. -/
def HasFormalAdjoint (S : Setting n) (u : PQForm n p q) : Prop :=
  ∃ w : PQForm n p (q - 1), IsFormalAdjoint S u w

/-- [c87:def:W5-formal-adjoint] The formal adjoint `ϑ u ∈ C^0(Ω̄, Λ^{p,q-1})` of a form
`u ∈ C^1(Ω̄, Λ^{p,q})` (`1 ≤ q ≤ n`), uniquely determined by `(u, ∂̄v) = (ϑ u, v)` for all
`v ∈ C^∞(Ω̄, Λ^{p,q-1})` with `supp v ⊂ Ω` (returning `0` when `ϑ u` does not exist or `q = 0`). -/
noncomputable def formalAdjoint (S : Setting n) (u : PQForm n p q) : PQForm n p (q - 1) :=
  open Classical in
  if h : HasFormalAdjoint S u then h.choose else 0

theorem formalAdjoint_spec {S : Setting n} {u : PQForm n p q} (h : HasFormalAdjoint S u) :
    IsFormalAdjoint S u (formalAdjoint S u) := by
  classical
  simp only [formalAdjoint, h, ↓reduceDIte]
  exact h.choose_spec

theorem formalAdjoint_of_not_has {S : Setting n} {u : PQForm n p q} (h : ¬ HasFormalAdjoint S u) :
    formalAdjoint S u = 0 := by
  classical
  simp [formalAdjoint, h]

theorem HasFormalAdjoint.one_le {S : Setting n} {u : PQForm n p q} (h : HasFormalAdjoint S u) :
    1 ≤ q :=
  (formalAdjoint_spec h).1

theorem HasFormalAdjoint.le_dim {S : Setting n} {u : PQForm n p q} (h : HasFormalAdjoint S u) :
    q ≤ n :=
  (formalAdjoint_spec h).2.1

theorem HasFormalAdjoint.ckOnClosure_u {S : Setting n} {u : PQForm n p q}
    (h : HasFormalAdjoint S u) : CkOnClosure 1 S.Ω u :=
  (formalAdjoint_spec h).2.2.1

theorem HasFormalAdjoint.ckOnClosure_formalAdjoint {S : Setting n} {u : PQForm n p q}
    (h : HasFormalAdjoint S u) : CkOnClosure 0 S.Ω (formalAdjoint S u) :=
  (formalAdjoint_spec h).2.2.2.1

theorem formalAdjoint_ibp_compact {S : Setting n} {u : PQForm n p q} (h : HasFormalAdjoint S u)
    {v : PQForm n p (q - 1)} (hv : SmoothOnClosure S.Ω v)
    (hsupp : SupportedInClosure S.Ω S.Ω v) :
    S.l2Inner u (dbarPred S v) = S.l2Inner (formalAdjoint S u) v :=
  (formalAdjoint_spec h).2.2.2.2 v hv hsupp

/-- Degree `q = r + 1` unfolding of `IsFormalAdjoint` directly in terms of `dbar`. -/
theorem isFormalAdjoint_succ_iff {r : ℕ} (S : Setting n) (u : PQForm n p (r + 1))
    (w : PQForm n p r) :
    IsFormalAdjoint S u w ↔
      r + 1 ≤ n ∧ CkOnClosure 1 S.Ω u ∧ CkOnClosure 0 S.Ω w ∧
        ∀ v : PQForm n p r,
          SmoothOnClosure S.Ω v → SupportedInClosure S.Ω S.Ω v →
            S.l2Inner u (dbar S v) = S.l2Inner w v := by
  simp [IsFormalAdjoint]

@[simp] theorem not_hasFormalAdjoint_zero_deg (S : Setting n) (u : PQForm n p 0) :
    ¬ HasFormalAdjoint S u := by
  rintro ⟨w, h1, _⟩
  exact Nat.not_succ_le_zero 0 h1

@[simp] theorem formalAdjoint_zero_deg (S : Setting n) (u : PQForm n p 0) :
    formalAdjoint S u = 0 :=
  formalAdjoint_of_not_has (not_hasFormalAdjoint_zero_deg S u)

theorem not_hasFormalAdjoint_of_lt_deg (S : Setting n) (hq : n < q) (u : PQForm n p q) :
    ¬ HasFormalAdjoint S u := by
  rintro ⟨w, _, hqn, _⟩
  exact Nat.not_le_of_gt hq hqn

theorem formalAdjoint_of_lt_deg (S : Setting n) (hq : n < q) (u : PQForm n p q) :
    formalAdjoint S u = 0 :=
  formalAdjoint_of_not_has (not_hasFormalAdjoint_of_lt_deg S hq u)

theorem isFormalAdjoint_zero (S : Setting n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    IsFormalAdjoint S (0 : PQForm n p q) 0 :=
  ⟨hq1, hqn, CkUpToBoundary.zero 1 S.Ω Set.univ, CkUpToBoundary.zero 0 S.Ω Set.univ,
    fun _ _ _ => by simp⟩

theorem IsFormalAdjoint.add {S : Setting n} {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsFormalAdjoint S u₁ w₁) (h₂ : IsFormalAdjoint S u₂ w₂) :
    IsFormalAdjoint S (u₁ + u₂) (w₁ + w₂) := by
  obtain ⟨hq1, hqn, hu₁, hw₁, hibp₁⟩ := h₁
  obtain ⟨_, _, hu₂, hw₂, hibp₂⟩ := h₂
  refine ⟨hq1, hqn, hu₁.add hu₂, hw₁.add hw₂, fun v hv hsupp => ?_⟩
  have hv0 : CkOnClosure 0 S.Ω v := hv.ckOnClosure 0
  have hdv0 : CkOnClosure 0 S.Ω (dbarPred S v) :=
    dbarPred_ckOnClosure_zero S (hv.ckOnClosure 1)
  have hu₁0 : CkOnClosure 0 S.Ω u₁ := hu₁.of_le (by norm_num)
  have hu₂0 : CkOnClosure 0 S.Ω u₂ := hu₂.of_le (by norm_num)
  rw [S.l2Inner_add_left_of_ckOnClosure hu₁0 hu₂0 hdv0,
    S.l2Inner_add_left_of_ckOnClosure hw₁ hw₂ hv0,
    hibp₁ v hv hsupp, hibp₂ v hv hsupp]

theorem IsFormalAdjoint.smul {S : Setting n} (c : ℂ) {u : PQForm n p q}
    {w : PQForm n p (q - 1)} (h : IsFormalAdjoint S u w) :
    IsFormalAdjoint S (c • u) (c • w) := by
  obtain ⟨hq1, hqn, hu, hw, hibp⟩ := h
  refine ⟨hq1, hqn, hu.const_smul c, hw.const_smul c, fun v hv hsupp => ?_⟩
  rw [S.l2Inner_smul_left, S.l2Inner_smul_left, hibp v hv hsupp]

end FormalAdjoint

end Catlin.C87

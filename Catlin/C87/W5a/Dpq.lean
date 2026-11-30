import Mathlib
import Catlin.C87.W5a.FormalAdjoint

/-!
# Catlin.C87.W5a.Dpq

The test-form space `𝒟^{p,q}(V)` (Definition 15.21, Catlin 1987, (1.1) p. 131 and (2.2) p. 134):
* `Dpq S V p q` (`[c87:def:Dpq]`): smooth `(p,q)`-forms `u ∈ C^∞(Ω̄, Λ^{p,q})` (`1 ≤ q ≤ n`)
  supported in `V` such that `ϑu` exists (`IsFormalAdjoint S u w`) and `(u, ∂̄v) = (w, v)` for
  every `v ∈ C^∞(Ω̄, Λ^{p,q-1})` (without requiring `supp v ⊂ Ω`).
* Proved: monotonicity in `V` (`Dpq.mono`), `ℂ`-vector-space closure (`zero_mem_Dpq`,
  `add_mem_Dpq`, `smul_mem_Dpq`, `DpqSubmodule`), and equivalence with `formalAdjoint S u` under
  uniqueness (`mem_Dpq_of_formalAdjoint`, `mem_Dpq_iff_formalAdjoint`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section DpqSpace

variable {n : ℕ}

/-- [c87:def:Dpq] The space `𝒟^{p,q}(V)` (`1 ≤ q ≤ n`) of forms `u ∈ C^∞(Ω̄, Λ^{p,q})` with
`supportInClosure S.Ω u ⊆ V` such that `ϑu` exists (`w ∈ C^0(Ω̄, Λ^{p,q-1})`) and
`(u, ∂̄v) = (w, v)` for every `v ∈ C^∞(Ω̄, Λ^{p,q-1})`. -/
def Dpq (S : Setting n) (V : Set (Cn n)) (p q : ℕ) : Set (PQForm n p q) :=
  {u | 1 ≤ q ∧ q ≤ n ∧ SmoothOnClosure S.Ω u ∧ SupportedInClosure S.Ω V u ∧
    ∃ w : PQForm n p (q - 1), IsFormalAdjoint S u w ∧
      ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
        S.l2Inner u (dbarPred S v) = S.l2Inner w v}

section API

variable {S : Setting n} {V V' : Set (Cn n)} {p q : ℕ}

theorem Dpq.one_le {u : PQForm n p q} (hu : u ∈ Dpq S V p q) : 1 ≤ q := hu.1

theorem Dpq.le_dim {u : PQForm n p q} (hu : u ∈ Dpq S V p q) : q ≤ n := hu.2.1

theorem Dpq.smoothOnClosure {u : PQForm n p q} (hu : u ∈ Dpq S V p q) :
    SmoothOnClosure S.Ω u := hu.2.2.1

theorem Dpq.supportedInClosure {u : PQForm n p q} (hu : u ∈ Dpq S V p q) :
    SupportedInClosure S.Ω V u := hu.2.2.2.1

theorem Dpq.hasFormalAdjoint {u : PQForm n p q} (hu : u ∈ Dpq S V p q) :
    HasFormalAdjoint S u := by
  obtain ⟨w, hw, _⟩ := hu.2.2.2.2
  exact ⟨w, hw⟩

/-- Monotonicity `𝒟^{p,q}(V') ⊆ 𝒟^{p,q}(V)` when `V' ⊆ V` (`c87:def:Dpq`). -/
theorem Dpq.mono (hVV' : V' ⊆ V) : Dpq S V' p q ⊆ Dpq S V p q := by
  intro u ⟨hq1, hqn, hsm, hsupp, hw⟩
  exact ⟨hq1, hqn, hsm, hsupp.mono hVV', hw⟩

@[simp] theorem Dpq_zero_deg (S : Setting n) (V : Set (Cn n)) (p : ℕ) :
    Dpq S V p 0 = ∅ := by
  ext u
  simp [Dpq]

theorem Dpq_of_lt_deg (S : Setting n) (V : Set (Cn n)) (p : ℕ) {q : ℕ} (hq : n < q) :
    Dpq S V p q = ∅ := by
  ext u
  simp only [Dpq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hqn, _⟩
  exact Nat.not_le_of_gt hq hqn

/-- Construct membership in `Dpq` directly from `HasFormalAdjoint S u` and global integration by
parts with `formalAdjoint S u`. -/
theorem mem_Dpq_of_formalAdjoint {u : PQForm n p q} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hsm : SmoothOnClosure S.Ω u) (hsupp : SupportedInClosure S.Ω V u)
    (hadj : HasFormalAdjoint S u)
    (hibp : ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
      S.l2Inner u (dbarPred S v) = S.l2Inner (formalAdjoint S u) v) :
    u ∈ Dpq S V p q :=
  ⟨hq1, hqn, hsm, hsupp, formalAdjoint S u, formalAdjoint_spec hadj, hibp⟩

/-- Equivalence of `Dpq` with `formalAdjoint S u` given uniqueness of `IsFormalAdjoint` on `S.Ω`
(`pde:lem:W5-uniqueness-adjoint`). -/
theorem mem_Dpq_iff_formalAdjoint {u : PQForm n p q}
    (huniq : ∀ w₁ w₂ : PQForm n p (q - 1),
      IsFormalAdjoint S u w₁ → IsFormalAdjoint S u w₂ → Set.EqOn w₁ w₂ S.Ω) :
    u ∈ Dpq S V p q ↔
      1 ≤ q ∧ q ≤ n ∧ SmoothOnClosure S.Ω u ∧ SupportedInClosure S.Ω V u ∧
        HasFormalAdjoint S u ∧
        ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
          S.l2Inner u (dbarPred S v) = S.l2Inner (formalAdjoint S u) v := by
  constructor
  · rintro ⟨hq1, hqn, hsm, hsupp, w, hw, hibp⟩
    have hadj : HasFormalAdjoint S u := ⟨w, hw⟩
    have heq : Set.EqOn w (formalAdjoint S u) S.Ω :=
      huniq w (formalAdjoint S u) hw (formalAdjoint_spec hadj)
    refine ⟨hq1, hqn, hsm, hsupp, hadj, fun v hv => ?_⟩
    rw [hibp v hv]
    unfold Setting.l2Inner
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [heq hz]
  · rintro ⟨hq1, hqn, hsm, hsupp, hadj, hibp⟩
    exact mem_Dpq_of_formalAdjoint hq1 hqn hsm hsupp hadj hibp

/-- `0 ∈ 𝒟^{p,q}(V)` whenever `1 ≤ q ≤ n`. -/
theorem zero_mem_Dpq (S : Setting n) (V : Set (Cn n)) (p : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (0 : PQForm n p q) ∈ Dpq S V p q :=
  ⟨hq1, hqn, SmoothOnClosure.zero S.Ω, SupportedInClosure.zero S.Ω V,
    0, isFormalAdjoint_zero S hq1 hqn, fun _ _ => by simp⟩

/-- Closure of `𝒟^{p,q}(V)` under addition (`c87:def:Dpq`). -/
theorem add_mem_Dpq {u₁ u₂ : PQForm n p q}
    (h₁ : u₁ ∈ Dpq S V p q) (h₂ : u₂ ∈ Dpq S V p q) :
    u₁ + u₂ ∈ Dpq S V p q := by
  obtain ⟨hq1, hqn, hsm₁, hsupp₁, w₁, hw₁, hibp₁⟩ := h₁
  obtain ⟨_, _, hsm₂, hsupp₂, w₂, hw₂, hibp₂⟩ := h₂
  refine ⟨hq1, hqn, hsm₁.add hsm₂, hsupp₁.add hsupp₂, w₁ + w₂, hw₁.add hw₂, fun v hv => ?_⟩
  have hv0 : CkOnClosure 0 S.Ω v := hv.ckOnClosure 0
  have hdv0 : CkOnClosure 0 S.Ω (dbarPred S v) :=
    dbarPred_ckOnClosure_zero S (hv.ckOnClosure 1)
  rw [S.l2Inner_add_left_of_ckOnClosure (hsm₁.ckOnClosure 0) (hsm₂.ckOnClosure 0) hdv0,
    S.l2Inner_add_left_of_ckOnClosure hw₁.2.2.2.1 hw₂.2.2.2.1 hv0,
    hibp₁ v hv, hibp₂ v hv]

/-- Closure of `𝒟^{p,q}(V)` under complex scalar multiplication (`c87:def:Dpq`). -/
theorem smul_mem_Dpq (c : ℂ) {u : PQForm n p q} (hu : u ∈ Dpq S V p q) :
    c • u ∈ Dpq S V p q := by
  obtain ⟨hq1, hqn, hsm, hsupp, w, hw, hibp⟩ := hu
  refine ⟨hq1, hqn, hsm.const_smul c, hsupp.smul c, c • w, hw.smul c, fun v hv => ?_⟩
  rw [S.l2Inner_smul_left, S.l2Inner_smul_left, hibp v hv]

/-- `𝒟^{p,q}(V)` as a `ℂ`-submodule of `PQForm n p q` when `1 ≤ q ≤ n`. -/
def DpqSubmodule (S : Setting n) (V : Set (Cn n)) (p : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) : Submodule ℂ (PQForm n p q) where
  carrier := Dpq S V p q
  zero_mem' := zero_mem_Dpq S V p hq1 hqn
  add_mem' := add_mem_Dpq
  smul_mem' := smul_mem_Dpq

end API

end DpqSpace

end Catlin.C87

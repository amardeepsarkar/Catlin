import Mathlib
import Catlin.C87.W5a.Dbar
import Catlin.C87.W5a.FormalAdjoint

/-!
# Catlin.C87.W5a.DbarNeumann

`L²` theory of `∂̄`, its Hilbert-space adjoint `∂̄*`, and the `∂̄`-Neumann problem `□ U = f`
(Definition 15.8, Catlin 1987, p. 131):
* `IsTestFnOn Ω ψ`: scalar test functions `ψ ∈ C_c^∞(Ω)`.
* `IsWeakDbar`, `IsWeakDbarPred`, `DomDbar`, `DomDbarPred`: distributional `∂̄` in `L²_{(p,q)}(Ω)`.
* `IsDbarStar`, `DomDbarStar`, `dbarStar`: Hilbert-space adjoint `∂̄*` (`(u, ∂̄v) = (∂̄*u, v)` on
  `Dom(∂̄)`), directly supporting `pde:lem:Dpq-char` (c).
* `dbarNeumann S U f`: the `∂̄`-Neumann equation `□ U = f` (`[c87:def:W5-dbar-neumann]`) where
  `□ = ∂̄ ∂̄* + ∂̄* ∂̄` on its natural domain in `L²_{(p,q)}(Ω)`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section DbarNeumann

variable {n p q : ℕ}

/-- Smooth compactly supported scalar test function `ψ ∈ C_c^∞(Ω; ℂ)`. -/
def IsTestFnOn (Ω : Set (Cn n)) (ψ : Cn n → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- Distributional `L²` equation `∂̄ v = g` on `S.Ω` (`v ∈ L²_{(p,q)}(Ω)`, `g ∈ L²_{(p,q+1)}(Ω)`):
for every `(I, J)` and every `ψ ∈ C_c^∞(S.Ω)`,
`∫_Ω g^E_{I,J} ψ dλ = -(-1)^p ∑_{k ∈ J} ε(J; k) ∫_Ω v^E_{I, J \ {k}} (∂̄_k ψ) dλ`. -/
def IsWeakDbar (S : Setting n) (v : PQForm n p q) (g : PQForm n p (q + 1)) : Prop :=
  MemL2Form S v ∧ MemL2Form S g ∧
    ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
      IsTestFnOn S.Ω ψ →
        (∫ z in S.Ω, PQForm.coeff g I J z * ψ z) =
          -(koszulSign p *
            ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 *
                ∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)

/-- Degree `(p, q - 1) → (p, q)` distributional `∂̄`, definitionally equal to `IsWeakDbar` at
`q = r + 1`. -/
def IsWeakDbarPred (S : Setting n) (v : PQForm n p (q - 1)) (g : PQForm n p q) : Prop :=
  MemL2Form S v ∧ MemL2Form S g ∧
    ∀ (I : MultiIdx n p) (J : MultiIdx n q) (ψ : Cn n → ℂ),
      IsTestFnOn S.Ω ψ →
        (∫ z in S.Ω, PQForm.coeff g I J z * ψ z) =
          -(koszulSign p *
            ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 *
                ∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z)

@[simp] theorem isWeakDbarPred_succ {r : ℕ} (S : Setting n) (v : PQForm n p r)
    (g : PQForm n p (r + 1)) :
    IsWeakDbarPred (q := r + 1) S v g = IsWeakDbar S v g := rfl

/-- Maximal `L²` domain `Dom(∂̄) ⊆ L²_{(p,q)}(Ω)`. -/
def DomDbar (S : Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  {v | ∃ g : PQForm n p (q + 1), IsWeakDbar S v g}

/-- Maximal `L²` domain `Dom(∂̄) ⊆ L²_{(p,q-1)}(Ω)`. -/
def DomDbarPred (S : Setting n) (p q : ℕ) : Set (PQForm n p (q - 1)) :=
  {v | ∃ g : PQForm n p q, IsWeakDbarPred S v g}

/-- Hilbert-space adjoint relation `u ∈ Dom(∂̄*)` with `∂̄* u = w` (`1 ≤ q ≤ n`):
`u ∈ L²_{(p,q)}(Ω)`, `w ∈ L²_{(p,q-1)}(Ω)`, and `(u, g) = (w, v)` for every pair `(v, g)` with
`IsWeakDbarPred S v g` (which implies `|(u, ∂̄v)| = |(w, v)| ≤ ‖w‖ ‖v‖` on `Dom(∂̄)`). -/
def IsDbarStar (S : Setting n) (u : PQForm n p q) (w : PQForm n p (q - 1)) : Prop :=
  1 ≤ q ∧ q ≤ n ∧ MemL2Form S u ∧ MemL2Form S w ∧
    ∀ (v : PQForm n p (q - 1)) (g : PQForm n p q),
      IsWeakDbarPred S v g → S.l2Inner u g = S.l2Inner w v

/-- Domain `Dom(∂̄*) ⊆ L²_{(p,q)}(Ω)` of the Hilbert-space adjoint `∂̄*`. -/
def DomDbarStar (S : Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  {u | ∃ w : PQForm n p (q - 1), IsDbarStar S u w}

/-- Chosen `L²` representative of `∂̄* u` (`0` outside `DomDbarStar S p q`). -/
noncomputable def dbarStar (S : Setting n) (u : PQForm n p q) : PQForm n p (q - 1) :=
  open Classical in
  if h : u ∈ DomDbarStar S p q then h.choose else 0

theorem dbarStar_spec {S : Setting n} {u : PQForm n p q} (h : u ∈ DomDbarStar S p q) :
    IsDbarStar S u (dbarStar S u) := by
  classical
  simp only [dbarStar, h, ↓reduceDIte]
  exact h.choose_spec

/-- [c87:def:W5-dbar-neumann] The `∂̄`-Neumann problem `□ U = f` on `L²_{(p,q)}(Ω)`
(`□ = ∂̄ ∂̄* + ∂̄* ∂̄` on its natural maximal Hilbert-space domain): `U, f ∈ L²_{(p,q)}(Ω)` and
there exist `b₁, b₂ ∈ L²_{(p,q)}(Ω)` representing `∂̄ ∂̄* U` (`0` when `q = 0`) and `∂̄* ∂̄ U`
(`0` when `q ≥ n`) such that `b₁ + b₂ = f` a.e. on `(S.Ω, S.dVg)`. -/
def dbarNeumann (S : Setting n) (U f : PQForm n p q) : Prop :=
  MemL2Form S U ∧ MemL2Form S f ∧
    ∃ b₁ b₂ : PQForm n p q,
      (if 1 ≤ q then
          ∃ w₁ : PQForm n p (q - 1), IsDbarStar S U w₁ ∧ IsWeakDbarPred S w₁ b₁
        else b₁ = 0) ∧
      (if q < n then
          ∃ g₂ : PQForm n p (q + 1), IsWeakDbar S U g₂ ∧ IsDbarStar S g₂ b₂
        else b₂ = 0) ∧
      (b₁ + b₂ =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] f)

@[simp] theorem isWeakDbar_zero (S : Setting n) :
    IsWeakDbar S (0 : PQForm n p q) 0 := by
  refine ⟨MemL2Form.zero S, MemL2Form.zero S, fun I J ψ _ => ?_⟩
  simp

@[simp] theorem isWeakDbarPred_zero (S : Setting n) :
    IsWeakDbarPred S (0 : PQForm n p (q - 1)) 0 := by
  cases q with
  | zero =>
    refine ⟨MemL2Form.zero S, MemL2Form.zero S, fun I J ψ _ => ?_⟩
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    simp
  | succ r => exact isWeakDbar_zero S

theorem isDbarStar_zero (S : Setting n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    IsDbarStar S (0 : PQForm n p q) 0 :=
  ⟨hq1, hqn, MemL2Form.zero S, MemL2Form.zero S, fun _ _ _ => by simp⟩

theorem dbarNeumann_zero (S : Setting n) (hqn : q ≤ n) :
    dbarNeumann S (0 : PQForm n p q) 0 := by
  refine ⟨MemL2Form.zero S, MemL2Form.zero S, 0, 0, ?_, ?_, ?_⟩
  · split_ifs with hq1
    · exact ⟨0, isDbarStar_zero S hq1 hqn, isWeakDbarPred_zero S⟩
    · rfl
  · split_ifs with hlt
    · exact ⟨0, isWeakDbar_zero S, isDbarStar_zero S (Nat.succ_pos q) hlt⟩
    · rfl
  · filter_upwards with z
    simp

end DbarNeumann

end Catlin.C87

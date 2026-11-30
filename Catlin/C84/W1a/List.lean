import Mathlib
import Catlin.C84.W1a.Hclass

/-!
# Catlin.C84.W1a.List

Lists of vector fields, their evaluations `ℒ ω`, `ℒ ∂f`, `ℒ ∂∂̄f`, words, letter counts,
nonincreasing ordering, admissibility, `c(w)`, `c_Λ(w)`, and homogeneous lists
(blueprint `c84:def:list`, Catlin 1984 (2.1), (2.4)–(2.6), pp. 534–535 and p. 545).

Index convention:
* Blueprint indices `1, …, n` correspond to `0, …, n - 1` in `Fin n`.
* A `Word n` is `_root_.List (Fin n × Bool)`, where `(j, false)` represents `X_j` (`(1,0)`) and
  `(j, true)` represents `X̄_j` (`(0,1)`).
* Blueprint `[2, p+1]` is `1 ≤ j.val ≤ p`; blueprint `[p+2, v]` is `p + 1 ≤ j.val < v`;
  blueprint index `v + 1` (for `v ≤ n - 1`) is `⟨v, _⟩ : Fin n` (`j.val = v`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:def:list] A finite sequence `ℒ = [L¹, …, L^ℓ]` of complex vector fields on `ℂⁿ`.
(Note: inside `namespace Catlin.C84`, write `_root_.List` for Lean's polymorphic list type.) -/
abbrev List (n : ℕ) := _root_.List (CVField n)

/-- Predicate stating that `Ls` is a list of length `≥ 2` of smooth complex vector fields of pure
type on `U` (`c84:def:list` (1)). -/
def IsPureFieldList (U : Set (Cn n)) (Ls : _root_.List (CVField n)) : Prop :=
  2 ≤ Ls.length ∧ ∀ L ∈ Ls, L.SmoothOn U ∧ L.IsPure

/-- Evaluation `ℒ ω := L¹(L²(⋯ L^{ℓ-2}(ω([L^{ℓ-1}, L^ℓ])) ⋯))` of a list on a `(1,0)`/`1`-form
operator `form : CVField n → Cn n → ℂ` (`0` if `Ls.length < 2`). -/
noncomputable def evalListForm (form : CVField n → Cn n → ℂ) :
    _root_.List (CVField n) → Cn n → ℂ
  | [] => 0
  | [_] => 0
  | [X, Y] => form (X.bracket Y)
  | L :: rest => L.apply (evalListForm form rest)

/-- Evaluation `ℒ ∂f := L¹ ⋯ L^{ℓ-2}(∂f([L^{ℓ-1}, L^ℓ]))` (`c84:def:list` (1), `0` if `ℓ < 2`). -/
noncomputable def evalListD (f : Cn n → ℂ) (Ls : _root_.List (CVField n)) : Cn n → ℂ :=
  evalListForm (CVField.d f) Ls

/-- Evaluation `ℒ ∂∂̄f := L¹ ⋯ L^{ℓ-2}(∂∂̄f(L^{ℓ-1}, L^ℓ))` (`c84:def:list` (1), `0` if `ℓ < 2`). -/
noncomputable def evalListDdbar (f : Cn n → ℂ) : _root_.List (CVField n) → Cn n → ℂ
  | [] => 0
  | [_] => 0
  | [X, Y] => CVField.ddbar f X Y
  | L :: rest => L.apply (evalListDdbar f rest)

/-- A word on `ℂⁿ` (`c84:def:list` (2)): a finite sequence of pairs `(j, bar) : Fin n × Bool`,
where `j` is the 0-based field index (blueprint `j.val + 1`) and `bar = false` selects `(1,0)`
while `bar = true` selects `(0,1)` (conjugate). -/
abbrev Word (n : ℕ) := _root_.List (Fin n × Bool)

namespace Word

/-- `w` has length `≥ 2` and all letter indices lie in the 0-based range `[a, b]`
(corresponding to a blueprint `[a + 1, b + 1]`-word, `c84:def:list` (2)). -/
def IsRangeWord (a b : ℕ) (w : Word n) : Prop :=
  2 ≤ w.length ∧ ∀ x ∈ w, a ≤ x.1.val ∧ x.1.val ≤ b

/-- Count `l_k(w) := #{i : σ_i = k}` of occurrences of index `k : Fin n` in `w`
(`c84:def:list` (2)). -/
def countIdx (w : Word n) (k : Fin n) : ℕ :=
  (w.filter fun x => x.1 = k).length

/-- `w` is ordered if its letter indices are nonincreasing (`σ_1 ≥ σ_2 ≥ ⋯ ≥ σ_ℓ`,
`c84:def:list` (2)). -/
def IsOrdered (w : Word n) : Prop :=
  (w.map Prod.fst).Pairwise (· ≥ ·)

/-- Realization `ℒ(w; X)` of a word `w` from a family `X : Fin n → VField n` of `(1,0)` fields:
`(k, false) ↦ X_k`, `(k, true) ↦ X̄_k` (`c84:def:list` (2)). -/
def realize (X : Fin n → VField n) (w : Word n) : _root_.List (CVField n) :=
  w.map fun xb => if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1)

/-- Realization `ℒ(w; L_{p+2}, …, L_μ, X₀)` substituting test field `X₀` at 0-based slot `k`
(`c84:def:list` (3)). -/
noncomputable def realizeWith (L : Fin n → VField n) (k : Fin n) (X₀ : VField n)
    (w : Word n) : _root_.List (CVField n) :=
  realize (Function.update L k X₀) w

/-- `w` is a step word for target slot `k : Fin n` (blueprint `(k.val + 1)`-word, i.e.
`[p + 2, k.val + 1]`-word in 1-based notation, `c84:def:list` (3)). -/
def IsStepWord (p : ℕ) (k : Fin n) (w : Word n) : Prop :=
  w.IsRangeWord (p + 1) k.val

/-- Lower weight sum `∑_{j = p+2}^{k_bp - 1} l_j(w) / c_j` (0-based `p + 1 ≤ j.val < k.val`). -/
noncomputable def lowerWeightSum (p : ℕ) (k : Fin n) (c : Fin n → ℝ) (w : Word n) : ℝ :=
  ∑ j : Fin n, if p + 1 ≤ j.val ∧ j.val < k.val then (w.countIdx j : ℝ) / c j else 0

/-- `w` is `(k.val + 1)`-admissible (`c84:def:list` (3)): a `[p+2, k.val+1]`-word with
`l_k(w) ≥ 1` and `∑_{p+1 ≤ j.val < k.val} l_j(w) / c_j < 1`. -/
def IsAdmissible (p : ℕ) (k : Fin n) (c : Fin n → ℝ) (w : Word n) : Prop :=
  w.IsStepWord p k ∧ 1 ≤ w.countIdx k ∧ w.lowerWeightSum p k c < 1

/-- Value `c(w) := l_k(w) / (1 − ∑_{p+1 ≤ j.val < k.val} l_j(w) / c_j)` solving Catlin (2.6)
(`c84:def:list` (3)). -/
noncomputable def cVal (p : ℕ) (k : Fin n) (c : Fin n → ℝ) (w : Word n) : ℝ :=
  (w.countIdx k : ℝ) / (1 - w.lowerWeightSum p k c)

/-- Full word (`[2, v+1]`-word in 1-based indices, i.e. 0-based `1 ≤ j.val ≤ v`,
`c84:def:list` (4)). -/
def IsFullWord (v : ℕ) (w : Word n) : Prop :=
  w.IsRangeWord 1 v

/-- `Λ`-weight `c_Λ(w) := ∑_j l_j(w) / λ_j` of a word `w` with respect to reciprocal weights `μ`
(`c84:def:list` (4)). -/
def weightVal (μ : Fin n → ℝ) (w : Word n) : ℝ :=
  ∑ j : Fin n, (w.countIdx j : ℝ) * μ j

@[simp] theorem length_realize (X : Fin n → VField n) (w : Word n) :
    (realize X w).length = w.length := by
  simp [realize]

@[simp] theorem realize_nil (X : Fin n → VField n) :
    realize X ([] : Word n) = [] := rfl

@[simp] theorem realize_cons (X : Fin n → VField n) (xb : Fin n × Bool) (w : Word n) :
    realize X (xb :: w) =
      (if xb.2 then CVField.ofBar (X xb.1) else CVField.ofHol (X xb.1)) :: realize X w := rfl

@[simp] theorem realize_tail (X : Fin n → VField n) (w : Word n) :
    realize X w.tail = (realize X w).tail := by
  cases w <;> rfl

@[simp] theorem realizeWith_self (L : Fin n → VField n) (k : Fin n) (w : Word n) :
    realizeWith L k (L k) w = realize L w := by
  simp [realizeWith]

theorem isPure_of_mem_realize (X : Fin n → VField n) {w : Word n} {Z : CVField n}
    (hZ : Z ∈ realize X w) : Z.IsPure := by
  rcases _root_.List.mem_map.mp hZ with ⟨⟨j, b⟩, _, rfl⟩
  cases b
  · exact CVField.isPure_ofHol (X j)
  · exact CVField.isPure_ofBar (X j)

/-- If `w` is admissible, then `0 < c(w)`. -/
theorem cVal_pos {p : ℕ} {k : Fin n} {c : Fin n → ℝ} {w : Word n}
    (hadm : w.IsAdmissible p k c) : 0 < w.cVal p k c := by
  rcases hadm with ⟨_, hcnt, hlt⟩
  unfold cVal
  have hnum : (0 : ℝ) < (w.countIdx k : ℝ) := by
    have : (1 : ℝ) ≤ (w.countIdx k : ℝ) := by exact_mod_cast hcnt
    linarith
  exact div_pos hnum (by linarith)

/-- Catlin (2.6): for an admissible word `w`, `∑_{j < k} l_j(w)/c_j + l_k(w)/c(w) = 1`. -/
theorem lowerWeightSum_add_div_cVal_eq_one {p : ℕ} {k : Fin n} {c : Fin n → ℝ} {w : Word n}
    (hadm : w.IsAdmissible p k c) :
    w.lowerWeightSum p k c + (w.countIdx k : ℝ) / w.cVal p k c = 1 := by
  rcases hadm with ⟨_, hcnt, hlt⟩
  unfold cVal
  have hcnt_ne : (w.countIdx k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (w.countIdx k : ℝ) := by exact_mod_cast hcnt
    linarith
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hcnt_ne]
  ring

end Word

/-- A `(v+1)`-list test field `L` (at 0-based slot `k : Fin n`, blueprint `k.val + 1`) is
homogeneous relative to reciprocal weights `μ` if `L ∈ ℋ^{\mathrm{vf}}(1/λ_{k+1}; Λ)`
(`c84:def:list` (5)). -/
def IsHomogStepField (μ : Fin n → ℝ) (k : Fin n) (L : VField n) : Prop :=
  L ∈ HclassVF10 μ (μ k)

section EvalAPI

@[simp] theorem evalListForm_nil (form : CVField n → Cn n → ℂ) :
    evalListForm form [] = 0 := rfl

@[simp] theorem evalListForm_singleton (form : CVField n → Cn n → ℂ) (L : CVField n) :
    evalListForm form [L] = 0 := rfl

@[simp] theorem evalListForm_pair (form : CVField n → Cn n → ℂ) (X Y : CVField n) :
    evalListForm form [X, Y] = form (X.bracket Y) := rfl

@[simp] theorem evalListD_nil (f : Cn n → ℂ) : evalListD f [] = 0 := rfl

@[simp] theorem evalListD_singleton (f : Cn n → ℂ) (L : CVField n) :
    evalListD f [L] = 0 := rfl

@[simp] theorem evalListD_pair (f : Cn n → ℂ) (X Y : CVField n) :
    evalListD f [X, Y] = CVField.d f (X.bracket Y) := rfl

@[simp] theorem evalListDdbar_nil (f : Cn n → ℂ) : evalListDdbar f [] = 0 := rfl

@[simp] theorem evalListDdbar_singleton (f : Cn n → ℂ) (L : CVField n) :
    evalListDdbar f [L] = 0 := rfl

@[simp] theorem evalListDdbar_pair (f : Cn n → ℂ) (X Y : CVField n) :
    evalListDdbar f [X, Y] = CVField.ddbar f X Y := rfl

theorem evalListForm_cons_of_two_le (form : CVField n → Cn n → ℂ) (L : CVField n)
    {rest : _root_.List (CVField n)} (h : 2 ≤ rest.length) :
    evalListForm form (L :: rest) = L.apply (evalListForm form rest) := by
  match rest, h with
  | _ :: _ :: _, _ => rfl

theorem evalListD_cons_of_two_le (f : Cn n → ℂ) (L : CVField n)
    {rest : _root_.List (CVField n)} (h : 2 ≤ rest.length) :
    evalListD f (L :: rest) = L.apply (evalListD f rest) :=
  evalListForm_cons_of_two_le (CVField.d f) L h

theorem evalListDdbar_cons_of_two_le (f : Cn n → ℂ) (L : CVField n)
    {rest : _root_.List (CVField n)} (h : 2 ≤ rest.length) :
    evalListDdbar f (L :: rest) = L.apply (evalListDdbar f rest) := by
  match rest, h with
  | _ :: _ :: _, _ => rfl

end EvalAPI

end Catlin.C84

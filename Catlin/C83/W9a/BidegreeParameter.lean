import Catlin.C83.W9a.TangentialNorm

/-!
# Catlin.C83.W9a.BidegreeParameter

Free antiholomorphic degree parameter `0 ≤ q ≤ n` and algebraic / degree-edge identities `(B1)`–`(B3)`
for the frame-calculus lemmas of Chapter W9a (Convention 19.10, blueprint
`c83:aux:W9-bidegree-parameter`).

## Main declarations

* `Catlin.C83.W9.bidegreeParameter n p q` (`[c83:aux:W9-bidegree-parameter]`): `p ≤ n ∧ q ≤ n`
  (allowing `q = 0` as well as `1 ≤ q ≤ n`), together with `AntiholDegreeValid n q := q ≤ n` and
  shifted-degree preservation `bidegreeParameter.pred` (`(p, q - 1)`) and `bidegreeParameter.succ`
  (`(p, q + 1)`).
* `(B1)` wrappers: `card_multiIdx` (`#(MultiIdx n q) = n.choose q`), `MultiIdx.card_filter_notMem`
  (`n - q`), `MultiIdx.card_filter_mem` (`q`), `MultiIdx.sum_erase_eq_sub_smul`, and
  `FormFiber.sum_norm_sq_prependBar`.
* `(B2)` normal-index sign identities on `S : Setting n`: `S.wedgeSign_normalIdx_erase`
  (`(-1)^q` for `|L| = q + 1`), `S.wedgeSign_normalIdx_erasePred` (`(-1)^{q-1}` for `|J| = q`),
  and `S.wedgeSign_normalIdx_notMem` (`(-1)^|K|` when `S.normalIdx ∉ K`).
* `(B3)` degree-edge vanishing (`q = 0` and `q = n`) for `vartheta`, `dbar`, `dbarPred`,
  `prependBar`, `IsDbarStar`, `dbarStar`, `IsWeakDbar`, `weakDbar`, plus `√(q - 1) ≤ √n` and
  `√(q + 1) ≤ √n` (`q + 1 ≤ n`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate

namespace Catlin.C83.W9

/-! ## 1. Primary node `bidegreeParameter` (`c83:aux:W9-bidegree-parameter`) -/

/-- [c83:aux:W9-bidegree-parameter] Free bidegree parameter condition `p ≤ n ∧ q ≤ n` (`0 ≤ q ≤ n`
in `ℕ`) for the frame-calculus lemmas (`c83:aux:W9-frame-dbar` through
`c83:aux:W9-normal-algebra`), where `q` ranges freely over `0 ≤ q ≤ n` rather than fixing `1 ≤ q ≤ n`
(Convention 19.10). -/
def bidegreeParameter (n p q : ℕ) : Prop :=
  p ≤ n ∧ q ≤ n

/-- Free antiholomorphic degree bound `0 ≤ q ≤ n` (`c83:aux:W9-bidegree-parameter`). -/
def AntiholDegreeValid (n q : ℕ) : Prop :=
  q ≤ n

namespace bidegreeParameter

theorem of_validBidegree {n p q : ℕ} (h : ValidBidegree n p q) : bidegreeParameter n p q :=
  ⟨h.1, h.2.2⟩

/-- Applying a frame-calculus lemma to `(p, q - 1)`-forms (`c83:aux:W9-bidegree-parameter`). -/
theorem pred {n p q : ℕ} (h : bidegreeParameter n p q) : bidegreeParameter n p (q - 1) :=
  ⟨h.1, Nat.sub_le q 1 |>.trans h.2⟩

/-- Applying a frame-calculus lemma to `(p, q + 1)`-forms when `q < n`
(`c83:aux:W9-bidegree-parameter`). -/
theorem succ {n p q : ℕ} (hp : p ≤ n) (hq : q < n) : bidegreeParameter n p (q + 1) :=
  ⟨hp, hq⟩

end bidegreeParameter

/-! ## 2. `(B1)` Multi-index counting and `(B2)` normal-index signs -/

section B1AndB2

variable {n p q : ℕ}

/-- `(B1)` (`c83:aux:W9-bidegree-parameter`): `#(MultiIdx n q) = n.choose q`, and for each
`J : MultiIdx n q` there are `n - q` indices `j ∉ J` and `q` indices `j ∈ J`. -/
theorem bidegree_B1 (J : MultiIdx n q) :
    Fintype.card (MultiIdx n q) = n.choose q ∧
      (Finset.univ.filter (fun j : Fin n => j ∉ J.1)).card = n - q ∧
      (Finset.univ.filter (fun j : Fin n => j ∈ J.1)).card = q :=
  ⟨card_multiIdx n q, J.card_filter_notMem, J.card_filter_mem⟩

/-- `(B2)` (`c83:aux:W9-bidegree-parameter`, `c83:aux:W9-normal-algebra` Step 1): for
`L : MultiIdx n (q + 1)` with `S.normalIdx ∈ L.1`,
`wedgeSign (L.1.erase S.normalIdx) S.normalIdx = (-1)^q`. -/
theorem Setting.wedgeSign_normalIdx_erase (S : Setting n) (L : MultiIdx n (q + 1))
    (hmem : S.normalIdx ∈ L.1) :
    wedgeSign (L.1.erase S.normalIdx) S.normalIdx = (-1 : ℂ) ^ q :=
  MultiIdx.wedgeSign_last_mem S.hn L hmem

/-- `(B2)` (`c83:aux:W9-bidegree-parameter`, `c83:aux:W9-normal-algebra` Step 3): for
`J : MultiIdx n q` with `S.normalIdx ∈ J.1`,
`wedgeSign (J.1.erase S.normalIdx) S.normalIdx = (-1)^(q - 1)`. -/
theorem Setting.wedgeSign_normalIdx_erasePred (S : Setting n) (J : MultiIdx n q)
    (hmem : S.normalIdx ∈ J.1) :
    wedgeSign (J.1.erase S.normalIdx) S.normalIdx = (-1 : ℂ) ^ (q - 1) :=
  (wedgeSign_last_mem S.hn hmem).trans (by rw [J.2])

/-- `(B2)` (`c83:aux:W9-bidegree-parameter`, `c83:aux:W9-normal-algebra` Step 3): for
`K : MultiIdx n r` with `S.normalIdx ∉ K.1`, `wedgeSign K.1 S.normalIdx = (-1)^r`. -/
theorem Setting.wedgeSign_normalIdx_notMem {r : ℕ} (S : Setting n) (K : MultiIdx n r)
    (hnot : S.normalIdx ∉ K.1) :
    wedgeSign K.1 S.normalIdx = (-1 : ℂ) ^ r :=
  (wedgeSign_last_notMem S.hn hnot).trans (by rw [K.2])

end B1AndB2

/-! ## 3. `(B3)` Degree-edge (`q = 0` and `q = n`) vanishing and shifted-degree bounds -/

section B3AndBounds

variable {n p q : ℕ}

/-- `(B3)` at `q = 0` (`c83:aux:W9-bidegree-parameter`): every `u ∈ L²_{(p,0)}(Ω)` lies in
`Dom(∂̄*_g)` with `∂̄*_g u = 0` and `ϑ_g u = 0`. -/
theorem Setting.isDbarStar_zero_deg (S : Setting n) {u : PQForm n p 0} (hu : MemL2Form S u) :
    IsDbarStar S u 0 := by
  refine ⟨Nat.zero_le n, hu, ?_⟩
  simp

theorem Setting.mem_domDbarStar_zero_deg (S : Setting n) {u : PQForm n p 0} (hu : MemL2Form S u) :
    u ∈ DomDbarStar S p 0 :=
  ⟨0, S.isDbarStar_zero_deg hu⟩

@[simp] theorem Setting.dbarStar_zero_deg (S : Setting n) (u : PQForm n p 0) :
    S.dbarStar u = 0 := by
  classical
  by_cases h : u ∈ DomDbarStar S p 0
  · have hspec := S.dbarStar_spec h
    simp only [IsDbarStar, show ¬ (1 ≤ 0) by omega, ↓reduceIte] at hspec
    exact hspec.2.2
  · simp [Setting.dbarStar, h]

/-- `(B3)` at `q = n` (`c83:aux:W9-bidegree-parameter`): every `u ∈ L²_{(p,n)}(Ω)` lies in
`Dom(∂̄)` with `∂̄ u = 0`. -/
theorem Setting.isWeakDbar_top_deg (S : Setting n) {u : PQForm n p n} (hu : MemL2Form S u) :
    IsWeakDbar S u 0 := by
  refine ⟨hu, MemL2Form.zero S, fun I J => ?_⟩
  exact (isEmpty_multiIdx (Nat.lt_succ_self n)).elim J

theorem Setting.mem_domDbar_top_deg (S : Setting n) {u : PQForm n p n} (hu : MemL2Form S u) :
    u ∈ DomDbar S p n :=
  ⟨0, S.isWeakDbar_top_deg hu⟩

@[simp] theorem Setting.weakDbar_top_deg (S : Setting n) (u : PQForm n p n) :
    S.weakDbar u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_self n) (S.weakDbar u)

/-- Constant bound `√(q - 1) ≤ √n` when `q ≤ n` (`c83:aux:W9-bidegree-parameter`). -/
theorem sqrt_pred_le_sqrt_dim (hq : q ≤ n) :
    Real.sqrt ((q - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le q 1 |>.trans hq))

/-- Constant bound `√(q + 1) ≤ √n` when `q + 1 ≤ n` (`c83:aux:W9-bidegree-parameter`). -/
theorem sqrt_succ_le_sqrt_dim (hq : q + 1 ≤ n) :
    Real.sqrt ((q + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast hq)

end B3AndBounds

end Catlin.C83.W9

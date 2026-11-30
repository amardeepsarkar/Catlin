import Mathlib
import Catlin.Core.All
import Catlin.C84.W1a.List
import Catlin.C84.W1a.BoundarySystem
import Catlin.Cited.TaylorWirtinger

/-!
# Catlin.C87.W7a1.Notation

Coordinates, polydiscs, Wirtinger multi-index conventions, list weights `w_Λ(ν)`, `a(ν)`, `b(ν)`,
and terminal pairing identities for `∂∂̄f` and `𝓛 ∂∂̄f` (blueprint convention `c87:conv:W7a-notation`,
Catlin 1987, §4, p. 156 and §5 (5.1)).

* `Notation n q`: bundled dimension and form-degree bounds `2 ≤ n`, `1 ≤ q`, `q ≤ n`.
* `polydiscR n R`: open polydisc `R · 𝔻ⁿ = {z ∈ ℂⁿ : ∀ j, ‖z j‖ < R}`;
  `unitPolydisc n = polydiscR n 1` (`𝔻ⁿ`); `closedPolydiscR n R` (`P̄_R`).
* `unitMidx j`: the `j`-th unit multi-index `e_j = Pi.single j 1 : Fin n → ℕ`.
* `listRecip n Λ`: reciprocal weight vector `Fin n → ℝ` extending `Λ = (τ_1, …, τ_m)` by `τ_m⁻¹`
  on tail coordinates `i ≥ m` (`0` when `Λ = []`).
* `listWt Λ ν`: the `Λ`-weight `w_Λ(ν) = ∑_{i=1}^m ν_i / τ_i + τ_m⁻¹ ∑_{i=m+1}^n ν_i`
  (agreeing on `ν = α + β` with `Catlin.wt (listRecip n Λ) α β`).
* `headWt Λ ν` (`a(ν)`) and `tailAbs v ν` (`b(ν)`), with exact decomposition
  `listWt Λ ν = headWt Λ ν + (tailAbs Λ.length ν : ℝ) / Λ.getLast hΛ`.
* Re-exported pure-field list and `∂∂̄` conventions via `Catlin.Core.VectorField` and
  `Catlin.C84.evalListDdbar` / `Catlin.C84.Word`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C87

/-- [c87:conv:W7a-notation] Standing dimension and form-degree convention `2 ≤ n` and
`1 ≤ q ≤ n` for approximate boundary systems (Catlin 1987, §4). -/
structure Notation (n q : ℕ) : Prop where
  /-- Ambient complex dimension satisfies `2 ≤ n`. -/
  two_le_n : 2 ≤ n
  /-- Form degree satisfies `1 ≤ q`. -/
  one_le_q : 1 ≤ q
  /-- Form degree satisfies `q ≤ n`. -/
  q_le_n : q ≤ n

namespace Notation

variable {n q : ℕ}

theorem one_le_n (h : Notation n q) : 1 ≤ n :=
  Nat.le_trans (by decide : 1 ≤ 2) h.two_le_n

theorem n_pos (h : Notation n q) : 0 < n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two h.two_le_n

theorem one_le_topDim (_ : Notation n q) : 1 ≤ n - q + 1 :=
  Nat.le_add_left 1 (n - q)

theorem topDim_le_n (h : Notation n q) : n - q + 1 ≤ n := by
  have h1 := h.one_le_q
  have h2 := h.q_le_n
  omega

theorem sub_add_one_eq (h : Notation n q) : n - q + 1 = n + 1 - q := by
  have h2 := h.q_le_n
  omega

end Notation

/-! ### 1. Open and closed polydiscs `R · 𝔻ⁿ` and `𝔻ⁿ` -/

/-- The open polydisc `R · 𝔻ⁿ = {z ∈ ℂⁿ : ∀ j, ‖z j‖ < R}` (`c87:conv:W7a-notation` (1)). -/
def polydiscR (n : ℕ) (R : ℝ) : Set (Cn n) :=
  {z : Cn n | ∀ j : Fin n, ‖z j‖ < R}

/-- The open unit polydisc `𝔻ⁿ = {z ∈ ℂⁿ : ∀ j, ‖z j‖ < 1}` (`c87:conv:W7a-notation` (1)). -/
def unitPolydisc (n : ℕ) : Set (Cn n) :=
  polydiscR n 1

/-- The closed polydisc `{z ∈ ℂⁿ : ∀ j, ‖z j‖ ≤ R}` (`P̄_R` in `W7b`). -/
def closedPolydiscR (n : ℕ) (R : ℝ) : Set (Cn n) :=
  {z : Cn n | ∀ j : Fin n, ‖z j‖ ≤ R}

section PolydiscAPI

variable {n : ℕ}

@[simp] theorem mem_polydiscR {R : ℝ} {z : Cn n} :
    z ∈ polydiscR n R ↔ ∀ j : Fin n, ‖z j‖ < R := Iff.rfl

@[simp] theorem mem_unitPolydisc {z : Cn n} :
    z ∈ unitPolydisc n ↔ ∀ j : Fin n, ‖z j‖ < 1 := Iff.rfl

@[simp] theorem mem_closedPolydiscR {R : ℝ} {z : Cn n} :
    z ∈ closedPolydiscR n R ↔ ∀ j : Fin n, ‖z j‖ ≤ R := Iff.rfl

theorem unitPolydisc_eq_polydiscR_one : unitPolydisc n = polydiscR n 1 := rfl

theorem isOpen_polydiscR (R : ℝ) : IsOpen (polydiscR n R) :=
  Catlin.Cited.isOpen_polydisc R

theorem isOpen_unitPolydisc : IsOpen (unitPolydisc n) :=
  isOpen_polydiscR 1

theorem isClosed_closedPolydiscR (R : ℝ) : IsClosed (closedPolydiscR n R) := by
  have heq : closedPolydiscR n R = ⋂ j : Fin n, {z : Cn n | ‖z j‖ ≤ R} := by
    ext z; simp [closedPolydiscR]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_le (((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).continuous.norm)
      continuous_const

theorem convex_polydiscR (R : ℝ) : Convex ℝ (polydiscR n R) :=
  Catlin.Cited.convex_polydisc R

theorem convex_unitPolydisc : Convex ℝ (unitPolydisc n) :=
  convex_polydiscR 1

theorem zero_mem_polydiscR {R : ℝ} (hR : 0 < R) : (0 : Cn n) ∈ polydiscR n R :=
  fun _ => by simpa using hR

@[simp] theorem zero_mem_unitPolydisc : (0 : Cn n) ∈ unitPolydisc n :=
  zero_mem_polydiscR zero_lt_one

theorem zero_mem_polydiscR_iff {R : ℝ} :
    (0 : Cn n) ∈ polydiscR n R ↔ (0 < n → 0 < R) := by
  constructor
  · intro hz hn
    simpa using hz ⟨0, hn⟩
  · intro h j
    simpa using h (Nat.zero_lt_of_lt j.isLt)

theorem polydiscR_eq_empty_of_nonpos (hn : 0 < n) {R : ℝ} (hR : R ≤ 0) :
    polydiscR n R = ∅ := by
  ext z
  simp only [mem_polydiscR, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨⟨0, hn⟩, not_lt_of_ge (hR.trans (norm_nonneg _))⟩

@[simp] theorem polydiscR_dim_zero (R : ℝ) : polydiscR 0 R = Set.univ := by
  ext z
  simp [polydiscR]

theorem polydiscR_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    polydiscR n R₁ ⊆ polydiscR n R₂ :=
  fun _ hz j => lt_of_lt_of_le (hz j) hR

theorem unitPolydisc_subset_polydiscR {R : ℝ} (hR : 1 ≤ R) :
    unitPolydisc n ⊆ polydiscR n R :=
  polydiscR_mono hR

theorem polydiscR_subset_closedPolydiscR (R : ℝ) :
    polydiscR n R ⊆ closedPolydiscR n R :=
  fun _ hz j => (hz j).le

theorem closure_polydiscR_subset_closedPolydiscR (R : ℝ) :
    closure (polydiscR n R) ⊆ closedPolydiscR n R :=
  closure_minimal (polydiscR_subset_closedPolydiscR R) (isClosed_closedPolydiscR R)

end PolydiscAPI

/-! ### 2. Unit multi-indices and Wirtinger single-index identities -/

/-- The `j`-th unit multi-index `e_j ∈ ℕⁿ` (`c87:conv:W7a-notation` (2)). -/
def unitMidx {n : ℕ} (j : Fin n) : Fin n → ℕ :=
  Pi.single j 1

section UnitMidxAPI

variable {n : ℕ}

@[simp] theorem unitMidx_self (j : Fin n) : unitMidx j j = 1 :=
  Pi.single_eq_same j 1

theorem unitMidx_ne {j k : Fin n} (h : k ≠ j) : unitMidx j k = 0 :=
  Pi.single_eq_of_ne h 1

@[simp] theorem midxAbs_unitMidx (j : Fin n) : midxAbs (unitMidx j) = 1 := by
  simp [midxAbs, unitMidx]

@[simp] theorem midxFact_unitMidx (j : Fin n) : midxFact (unitMidx j) = 1 := by
  unfold midxFact unitMidx
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- `D^{e_j} f = ∂f / ∂z_j` holds identically without any smoothness assumption. -/
@[simp] theorem wirt_unitMidx_left (j : Fin n) (f : Cn n → ℂ) :
    wirt (unitMidx j) 0 f = dz j f := by
  have hzero : ∀ (l : _root_.List (Fin n)) (g : Cn n → ℂ),
      l.foldr (fun k h => (dzbarDir (Cn.e k))^[(0 : Fin n → ℕ) k] h) g = g := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => rw [_root_.List.foldr_cons, ih]; rfl
  have key : ∀ (l : _root_.List (Fin n)), l.Nodup →
      l.foldr (fun k g => (dzDir (Cn.e k))^[unitMidx j k] g) f =
        if j ∈ l then dz j f else f := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [_root_.List.nodup_cons] at hl
      rw [_root_.List.foldr_cons, ih hl.2]
      by_cases haj : a = j
      · subst haj
        simp [unitMidx, hl.1]
        rfl
      · have hne : j ≠ a := Ne.symm haj
        simp [unitMidx, hne]
  simp only [wirt, wirtDir, hzero]
  rw [key _ (_root_.List.nodup_finRange n),
    ite_eq_left_iff.mpr fun h => False.elim (h (_root_.List.mem_finRange j))]

/-- `D^α D̄^{e_j} f = D^α (∂f / ∂z̄_j)` holds identically without any smoothness assumption
(connecting `wirt α (unitMidx j)` and `wirt α 0 (dzbar j ·)` in `c87:def:4.1` (v-c)). -/
theorem wirt_single_bar_eq (α : Fin n → ℕ) (j : Fin n) (f : Cn n → ℂ) :
    wirt α (unitMidx j) f = wirt α 0 (dzbar j f) := by
  simp only [wirt, wirtDir]
  congr 1
  have hzero : ∀ (l : _root_.List (Fin n)) (g : Cn n → ℂ),
      l.foldr (fun k h => (dzbarDir (Cn.e k))^[(0 : Fin n → ℕ) k] h) g = g := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => rw [_root_.List.foldr_cons, ih]; rfl
  have key : ∀ (l : _root_.List (Fin n)), l.Nodup →
      l.foldr (fun k g => (dzbarDir (Cn.e k))^[unitMidx j k] g) f =
        if j ∈ l then dzbar j f else f := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [_root_.List.nodup_cons] at hl
      rw [_root_.List.foldr_cons, ih hl.2]
      by_cases haj : a = j
      · subst haj
        simp [unitMidx, hl.1]
        rfl
      · have hne : j ≠ a := Ne.symm haj
        simp [unitMidx, hne]
  rw [key _ (_root_.List.nodup_finRange n),
    ite_eq_left_iff.mpr fun h => False.elim (h (_root_.List.mem_finRange j)), hzero]

@[simp] theorem wirt_unitMidx_right (j : Fin n) (f : Cn n → ℂ) :
    wirt 0 (unitMidx j) f = dzbar j f := by
  rw [wirt_single_bar_eq, wirt_zero]

end UnitMidxAPI

/-! ### 3. List weights `w_Λ(ν)`, head weight `a(ν)`, and tail degree `b(ν)` -/

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} (l : _root_.List α) (d : α)
    (hl : l ≠ []) : l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih (_root_.List.cons_ne_nil b u)

/-- Reciprocal weight vector `μ : Fin n → ℝ` associated to a finite list `Λ = (τ_1, …, τ_m)` of
reals (`c87:conv:W7a-notation` (3)): `μ_i = τ_i⁻¹` for `i < m` and `μ_i = τ_m⁻¹` for `i ≥ m`
(with junk value `0` when `Λ = []` or when the entry is `0`). -/
noncomputable def listRecip (n : ℕ) (Λ : _root_.List ℝ) : Fin n → ℝ :=
  fun i => (Λ.getD i.val (Λ.getLastD 0))⁻¹

/-- The `Λ`-weight `w_Λ(ν) = ∑_{i=1}^m ν_i / τ_i + τ_m⁻¹ ∑_{i=m+1}^n ν_i` of a multi-index
`ν : Fin n → ℕ` (`c87:conv:W7a-notation` (3); `0` when `Λ = []`). -/
noncomputable def listWt {n : ℕ} (Λ : _root_.List ℝ) (ν : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, (ν i : ℝ) * listRecip n Λ i

/-- Head weight `a(ν) = ∑_{i=1}^v ν_i / λ_i` (Catlin's `|α + β|'` of (5.1),
`c87:conv:W7a-notation` (3); `0` when `Λ = []`). -/
noncomputable def headWt {n : ℕ} (Λ : _root_.List ℝ) (ν : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, if h : i.val < Λ.length then (ν i : ℝ) / Λ[i.val] else 0

/-- Tail total degree `b(ν) = ∑_{i=v+1}^n ν_i` at level `v` (Catlin's `|α + β|''` of (5.1),
`c87:conv:W7a-notation` (3); `0` when `v ≥ n`). -/
def tailAbs {n : ℕ} (v : ℕ) (ν : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, if v ≤ i.val then ν i else 0

section ListWeightAPI

variable {n : ℕ}

@[simp] theorem listRecip_nil (i : Fin n) : listRecip n [] i = 0 := by
  simp [listRecip]

theorem listRecip_of_lt (Λ : _root_.List ℝ) {i : Fin n} (hi : i.val < Λ.length) :
    listRecip n Λ i = (Λ[i.val]'hi)⁻¹ := by
  simp [listRecip, hi]

theorem listRecip_of_ge (Λ : _root_.List ℝ) (hΛ : Λ ≠ []) {i : Fin n} (hi : Λ.length ≤ i.val) :
    listRecip n Λ i = (Λ.getLast hΛ)⁻¹ := by
  have hget : Λ.getD i.val (Λ.getLastD 0) = Λ.getLastD 0 := by
    simp [hi]
  rw [listRecip, hget, getLastD_eq_getLast_of_ne_nil Λ 0 hΛ]

@[simp] theorem listWt_nil (ν : Fin n → ℕ) : listWt ([] : _root_.List ℝ) ν = 0 := by
  simp [listWt]

@[simp] theorem listWt_zero (Λ : _root_.List ℝ) : listWt Λ (0 : Fin n → ℕ) = 0 := by
  simp [listWt]

theorem listWt_add (Λ : _root_.List ℝ) (μ ν : Fin n → ℕ) :
    listWt Λ (μ + ν) = listWt Λ μ + listWt Λ ν := by
  simp only [listWt, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- Agreement between `listWt Λ (α + β)` (`c87:conv:W7a-notation` (3)) and `Catlin.wt` from Core. -/
theorem listWt_add_eq_wt (Λ : _root_.List ℝ) (α β : Fin n → ℕ) :
    listWt Λ (α + β) = Catlin.wt (listRecip n Λ) α β := by
  simp [listWt, Catlin.wt]

theorem listWt_nonneg {Λ : _root_.List ℝ} (hpos : ∀ x ∈ Λ, 0 ≤ x) (ν : Fin n → ℕ) :
    0 ≤ listWt Λ ν := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ?_
  by_cases hΛ : Λ = []
  · subst hΛ; simp [listRecip]
  · by_cases hi : i.val < Λ.length
    · rw [listRecip_of_lt Λ hi]
      exact inv_nonneg.mpr (hpos _ (_root_.List.getElem_mem hi))
    · rw [listRecip_of_ge Λ hΛ (Nat.le_of_not_lt hi)]
      exact inv_nonneg.mpr (hpos _ (_root_.List.getLast_mem hΛ))

@[simp] theorem headWt_nil (ν : Fin n → ℕ) : headWt ([] : _root_.List ℝ) ν = 0 := by
  simp [headWt]

@[simp] theorem headWt_zero (Λ : _root_.List ℝ) : headWt Λ (0 : Fin n → ℕ) = 0 := by
  simp [headWt]

theorem headWt_add (Λ : _root_.List ℝ) (μ ν : Fin n → ℕ) :
    headWt Λ (μ + ν) = headWt Λ μ + headWt Λ ν := by
  simp only [headWt, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < Λ.length <;> simp [hi, add_div]

@[simp] theorem tailAbs_zero_midx (v : ℕ) : tailAbs v (0 : Fin n → ℕ) = 0 := by
  simp [tailAbs]

@[simp] theorem tailAbs_zero_level (ν : Fin n → ℕ) : tailAbs 0 ν = midxAbs ν := by
  simp [tailAbs, midxAbs]

theorem tailAbs_of_ge {v : ℕ} (hv : n ≤ v) (ν : Fin n → ℕ) : tailAbs v ν = 0 := by
  unfold tailAbs
  refine Finset.sum_eq_zero fun i _ => ?_
  have : ¬ v ≤ i.val := by omega
  simp [this]

theorem tailAbs_add (v : ℕ) (μ ν : Fin n → ℕ) :
    tailAbs v (μ + ν) = tailAbs v μ + tailAbs v ν := by
  simp only [tailAbs, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : v ≤ i.val <;> simp [hi]

/-- Exact head/tail decomposition `w_{Λ_v}(ν) = a(ν) + b(ν) / λ_v` (`c87:conv:W7a-notation` (3),
Catlin (5.1)), valid unconditionally using `getLastD 0`. -/
theorem listWt_eq_headWt_add_tailAbs_getLastD (Λ : _root_.List ℝ) (ν : Fin n → ℕ) :
    listWt Λ ν = headWt Λ ν + (tailAbs Λ.length ν : ℝ) / Λ.getLastD 0 := by
  unfold listWt headWt tailAbs
  rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < Λ.length
  · have hnot : ¬ Λ.length ≤ i.val := Nat.not_le_of_lt hi
    simp [hi, hnot, listRecip_of_lt Λ hi, div_eq_mul_inv]
  · have hle : Λ.length ≤ i.val := Nat.le_of_not_lt hi
    simp [hi, hle, listRecip, div_eq_mul_inv]

/-- Nonempty-list form of `w_{Λ_v}(ν) = a(ν) + b(ν) / λ_v` (`c87:conv:W7a-notation` (3)). -/
theorem listWt_eq_headWt_add_tailAbs {Λ : _root_.List ℝ} (hΛ : Λ ≠ []) (ν : Fin n → ℕ) :
    listWt Λ ν = headWt Λ ν + (tailAbs Λ.length ν : ℝ) / Λ.getLast hΛ := by
  rw [listWt_eq_headWt_add_tailAbs_getLastD, getLastD_eq_getLast_of_ne_nil Λ 0 hΛ]

@[simp] theorem listWt_unitMidx (Λ : _root_.List ℝ) (j : Fin n) :
    listWt Λ (unitMidx j) = listRecip n Λ j := by
  unfold listWt unitMidx
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem getLastD_append_singleton {α : Type*} (l : _root_.List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => exact ih

/-- Extended-list weight decomposition `w_{(Λ_v, λ)}(ν) = a(ν) + b(ν) / λ` for any `Λ` and `λ`
(`c87:conv:W7a-notation` (3) and `c87:aux:W7b-standing` (5)). -/
theorem listWt_append_singleton (Λ : _root_.List ℝ) (lam : ℝ) (ν : Fin n → ℕ) :
    listWt (Λ ++ [lam]) ν = headWt Λ ν + (tailAbs Λ.length ν : ℝ) / lam := by
  have hget_at_len :
      ∀ (k : ℕ) (hk : k < (Λ ++ [lam]).length), k = Λ.length → (Λ ++ [lam])[k]'hk = lam := by
    rintro _ hk rfl
    simp [_root_.List.getElem_append_right le_rfl]
  unfold listWt headWt tailAbs
  rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < Λ.length
  · have hnot : ¬ Λ.length ≤ i.val := Nat.not_le_of_lt hi
    have hi' : i.val < (Λ ++ [lam]).length := by simp; omega
    simp only [hi, hnot, ↓reduceDIte, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
    rw [listRecip_of_lt (Λ ++ [lam]) hi', _root_.List.getElem_append_left hi, div_eq_mul_inv]
  · have hle : Λ.length ≤ i.val := Nat.le_of_not_lt hi
    simp only [hi, hle, ↓reduceDIte, ↓reduceIte, zero_add]
    by_cases heq : i.val = Λ.length
    · have hi' : i.val < (Λ ++ [lam]).length := by simp [heq]
      rw [listRecip_of_lt (Λ ++ [lam]) hi', hget_at_len i.val hi' heq, div_eq_mul_inv]
    · have hge' : (Λ ++ [lam]).length ≤ i.val := by simp; omega
      have hne : Λ ++ [lam] ≠ [] := by simp
      rw [listRecip_of_ge (Λ ++ [lam]) hne hge',
        ← getLastD_eq_getLast_of_ne_nil (Λ ++ [lam]) 0 hne,
        getLastD_append_singleton Λ lam 0, div_eq_mul_inv]

end ListWeightAPI

/-! ### 4. Terminal pairing identities for `∂∂̄f` on `(1,0)` and `(0,1)` vector fields -/

section TerminalPairingAPI

variable {n : ℕ}

theorem ddbar_ofHol_ofBar_sum (f : Cn n → ℂ) (L M : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofHol L) (CVField.ofBar M) z =
      ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * L.coeff j z * conj (M.coeff k z) := by
  rw [CVField.ddbar_ofHol_ofBar, leviAt_def]
  rfl

theorem ddbar_ofBar_ofHol_sum (f : Cn n → ℂ) (L M : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofBar L) (CVField.ofHol M) z =
      - ∑ j : Fin n, ∑ k : Fin n, dz j (dzbar k f) z * M.coeff j z * conj (L.coeff k z) := by
  rw [CVField.ddbar_antisymm, ddbar_ofHol_ofBar_sum]

@[simp] theorem ddbar_ofBar_ofBar (f : Cn n → ℂ) (L M : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofBar L) (CVField.ofBar M) z = 0 := by
  simp [CVField.ddbar, leviAt_def]

end TerminalPairingAPI

end Catlin.C87

import Mathlib
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.Standard.Holomorphic.FaaDiBruno

General multivariable holomorphic Faà di Bruno formula for `D^{α₀} D̄^{β₀} (f ∘ K)(w₀)` when
`K : ℂᵐ → ℂⁿ` is holomorphic on an open set `V ⊆ ℂᵐ` mapping into an open set `U ⊆ ℂⁿ`, and
`f : ℂⁿ → ℂ` is `C^N` on `U` (`|α₀| + |β₀| ≤ N`).

Serves foundational leaf `found:faa-di-bruno` (`Catlin/Cited/FaaDiBruno.lean`) and its six Chapter
W7b users (`nearIdComp`, `shear`, `thm73Transport`, `thm73Q5`, `jetTriangular`, `transfer`).

## Main definitions and results

* `midxToList α`: canonical list of coordinate directions `j : Fin m` in which `j` appears `α j`
  times (`length = midxAbs α`, sum of `Pi.single j 1` equals `α`).
* `holBlockLists n l`: recursive generator of labeled nonempty block partitions of `l`.
* `FaaDiBrunoTerm m n`, `faaTerms m n α₀ β₀`, `faaDiBrunoBound n N`: finite combinatorial index set
  and universal bound `(n + N) ^ N`.
* `faaDiBruno_formula`: exact `C^N(U)` holomorphic Faà di Bruno identity at any base point `w ∈ V`.
* `faaDiBruno_holomorphic_formula` and `faaDiBruno_holomorphic_zero`: specialization when `f` is
  holomorphic on `U`.
* Structural invariants, weight-sum identities, norm bounds, and `|α| = 1` single-block extraction
  lemmas (`faaTerms_filter_hol_length_one_sum`, `faaTerms_filter_hol_length_one_unit_anti_sum`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Standard.Holomorphic

/-! ### 1. Multi-index arithmetic, canonical direction lists, and label multi-indices -/

section MultiIndexHelpers

theorem midxAbs_eq_zero_iff {ι : Type*} [Fintype ι] {α : ι → ℕ} :
    midxAbs α = 0 ↔ α = 0 := by
  simp [midxAbs, Finset.sum_eq_zero_iff, funext_iff]

theorem midxAbs_add_eq {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    midxAbs (α + β) = midxAbs α + midxAbs β := by
  simp [midxAbs, Finset.sum_add_distrib]

theorem midxAbs_single_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    midxAbs (Pi.single j 1 : ι → ℕ) = 1 := by
  simp [midxAbs]

theorem midxAbs_add_single_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (j : ι) :
    midxAbs (α + Pi.single j 1) = midxAbs α + 1 := by
  rw [midxAbs_add_eq, midxAbs_single_nat]

theorem list_map_finRange_sum {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ((_root_.List.finRange m).map f).sum = ∑ j : Fin m, f j :=
  (Fin.sum_univ_def f).symm

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (L : _root_.List α)
    (f : α → _root_.List M) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [_root_.List.flatMap_cons, _root_.List.map_cons, _root_.List.sum_cons,
      _root_.List.sum_append, ih]

private theorem list_sum_map_le_nat {α : Type*} (L : _root_.List α) (f g : α → ℕ)
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    exact Nat.add_le_add (h a _root_.List.mem_cons_self)
      (ih fun b hb => h b (_root_.List.mem_cons_of_mem _ hb))

private theorem list_nodup_count_of_mem {α : Type*} [BEq α] [LawfulBEq α]
    {L : _root_.List α} (hnd : L.Nodup) {x : α} (hx : x ∈ L) : L.count x = 1 := by
  induction L with
  | nil => simp at hx
  | cons a tail ih =>
    rw [_root_.List.nodup_cons] at hnd
    rcases _root_.List.mem_cons.mp hx with rfl | htail
    · rw [_root_.List.count_cons_self, _root_.List.count_eq_zero.mpr hnd.1]
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ htail)
      simp only [_root_.List.count_cons, beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]
      exact ih hnd.2 htail

/-- Canonical list of coordinate directions `j : Fin m` in which each `j` occurs `α j` times. -/
def midxToList {m : ℕ} (α : Fin m → ℕ) : _root_.List (Fin m) :=
  (_root_.List.finRange m).flatMap fun j => _root_.List.replicate (α j) j

@[simp] theorem midxToList_zero {m : ℕ} :
    midxToList (0 : Fin m → ℕ) = [] := by
  simp [midxToList]

@[simp] theorem midxToList_length {m : ℕ} (α : Fin m → ℕ) :
    (midxToList α).length = midxAbs α := by
  unfold midxToList midxAbs
  rw [_root_.List.length_flatMap]
  have hmap : ((_root_.List.finRange m).map fun j => (_root_.List.replicate (α j) j).length) =
      (_root_.List.finRange m).map α := by
    refine _root_.List.map_congr_left fun j _ => ?_
    exact _root_.List.length_replicate
  rw [hmap]
  exact list_map_finRange_sum α

theorem midxToList_sum_single {m : ℕ} (α : Fin m → ℕ) :
    ((midxToList α).map fun j => (Pi.single j 1 : Fin m → ℕ)).sum = α := by
  unfold midxToList
  rw [_root_.List.map_flatMap, list_sum_flatMap]
  have hmap : ((_root_.List.finRange m).map fun j =>
        ((_root_.List.replicate (α j) j).map fun i => (Pi.single i 1 : Fin m → ℕ)).sum) =
      (_root_.List.finRange m).map fun j => α j • (Pi.single j 1 : Fin m → ℕ) := by
    refine _root_.List.map_congr_left fun j _ => ?_
    rw [_root_.List.map_replicate, _root_.List.sum_replicate]
  rw [hmap, list_map_finRange_sum]
  funext i
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

@[simp] theorem midxToList_eq_nil_iff {m : ℕ} {α : Fin m → ℕ} :
    midxToList α = [] ↔ α = 0 := by
  rw [← _root_.List.length_eq_zero_iff, midxToList_length, midxAbs_eq_zero_iff]

theorem midxAbs_list_sum_single {m : ℕ} (l : _root_.List (Fin m)) :
    midxAbs (l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum = l.length := by
  induction l with
  | nil => simp
  | cons j rest ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons, _root_.List.length_cons]
    rw [add_comm, midxAbs_add_single_nat, ih]

/-- Target coordinate count multi-index `α_r = #{b ∈ B : b.2 = r}` for a block list `B`. -/
def labelMidx {α : Type*} {n : ℕ} (B : _root_.List (α × Fin n)) : Fin n → ℕ :=
  (B.map fun b => (Pi.single b.2 1 : Fin n → ℕ)).sum

@[simp] theorem labelMidx_nil {α : Type*} {n : ℕ} :
    labelMidx ([] : _root_.List (α × Fin n)) = 0 := rfl

@[simp] theorem labelMidx_cons {α : Type*} {n : ℕ} (b : α × Fin n)
    (B : _root_.List (α × Fin n)) :
    labelMidx (b :: B) = (Pi.single b.2 1 : Fin n → ℕ) + labelMidx B := rfl

theorem labelMidx_apply {α : Type*} {n : ℕ} (B : _root_.List (α × Fin n)) (r : Fin n) :
    labelMidx B r = B.countP (fun b => decide (b.2 = r)) := by
  induction B with
  | nil => simp [labelMidx]
  | cons b tail ih =>
    rw [labelMidx_cons, Pi.add_apply, ih, _root_.List.countP_cons]
    by_cases hbr : b.2 = r
    · subst hbr
      simp [Nat.add_comm]
    · simp [hbr, eq_comm]

@[simp] theorem midxAbs_labelMidx {α : Type*} {n : ℕ} (B : _root_.List (α × Fin n)) :
    midxAbs (labelMidx B) = B.length := by
  induction B with
  | nil => simp [labelMidx]
  | cons b tail ih =>
    rw [labelMidx_cons, add_comm, midxAbs_add_single_nat, ih]
    rfl

theorem wt_labelMidx {α : Type*} {n : ℕ} (μ : Fin n → ℝ) (B : _root_.List (α × Fin n)) :
    (∑ r : Fin n, (labelMidx B r : ℝ) * μ r) = (B.map fun b => μ b.2).sum := by
  induction B with
  | nil => simp [labelMidx]
  | cons b tail ih =>
    rw [labelMidx_cons, _root_.List.map_cons, _root_.List.sum_cons, ← ih]
    have hsum : (∑ r : Fin n, ((Pi.single b.2 1 + labelMidx tail : Fin n → ℕ) r : ℝ) * μ r) =
        (∑ r : Fin n, ((Pi.single b.2 1 : Fin n → ℕ) r : ℝ) * μ r) +
          ∑ r : Fin n, (labelMidx tail r : ℝ) * μ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.cast_add, add_mul]
    rw [hsum]
    congr 1
    simp [Pi.single_apply]

end MultiIndexHelpers

/-! ### 2. Inductive labeled block decompositions -/

section BlockPartitions

/-- Insert one derivative direction `j : Fin m` into each existing block of `B` in turn. -/
def extendBlockList {m n : ℕ} (j : Fin m) :
    _root_.List ((Fin m → ℕ) × Fin n) → _root_.List (_root_.List ((Fin m → ℕ) × Fin n))
  | [] => []
  | (μ, k) :: tail =>
      ((μ + Pi.single j 1, k) :: tail) ::
        (extendBlockList j tail).map (fun tail' => (μ, k) :: tail')

/-- One differentiation step `∂_{w_j}` on a block decomposition `B`: either create a new
singleton block `(e_j, k)` for some `k : Fin n`, or augment one existing block of `B` by `e_j`. -/
def extendHolStep {m n : ℕ} (j : Fin m)
    (B : _root_.List ((Fin m → ℕ) × Fin n)) : _root_.List (_root_.List ((Fin m → ℕ) × Fin n)) :=
  ((_root_.List.finRange n).map fun k => (Pi.single j 1, k) :: B) ++ extendBlockList j B

/-- Recursive list of labeled nonempty block decompositions for a list of coordinate directions. -/
def holBlockLists {m : ℕ} (n : ℕ) :
    _root_.List (Fin m) → _root_.List (_root_.List ((Fin m → ℕ) × Fin n))
  | [] => [[]]
  | j :: rest => (holBlockLists n rest).flatMap (extendHolStep j)

@[simp] theorem holBlockLists_nil {m : ℕ} (n : ℕ) :
    holBlockLists n ([] : _root_.List (Fin m)) = [[]] := rfl

@[simp] theorem extendBlockList_singleton {m n : ℕ} (j : Fin m) (μ : Fin m → ℕ) (k : Fin n) :
    extendBlockList j [(μ, k)] = [[(μ + Pi.single j 1, k)]] := rfl

theorem extendBlockList_length {m n : ℕ} (j : Fin m) (B : _root_.List ((Fin m → ℕ) × Fin n)) :
    (extendBlockList j B).length = B.length := by
  induction B with
  | nil => simp [extendBlockList]
  | cons b tail ih =>
    rcases b with ⟨μ, k⟩
    simp [extendBlockList, ih]

theorem mem_extendBlockList_length {m n : ℕ} {j : Fin m}
    {B B' : _root_.List ((Fin m → ℕ) × Fin n)} (hB' : B' ∈ extendBlockList j B) :
    B'.length = B.length := by
  induction B generalizing B' with
  | nil => simp [extendBlockList] at hB'
  | cons b tail ih =>
    rcases b with ⟨μ, k⟩
    simp only [extendBlockList, _root_.List.mem_cons, _root_.List.mem_map] at hB'
    rcases hB' with rfl | ⟨tail', htail', rfl⟩
    · rfl
    · simp [ih htail']

theorem mem_extendBlockList_labelMidx {m n : ℕ} {j : Fin m}
    {B B' : _root_.List ((Fin m → ℕ) × Fin n)} (hB' : B' ∈ extendBlockList j B) :
    labelMidx B' = labelMidx B := by
  induction B generalizing B' with
  | nil => simp [extendBlockList] at hB'
  | cons b tail ih =>
    rcases b with ⟨μ, k⟩
    simp only [extendBlockList, _root_.List.mem_cons, _root_.List.mem_map] at hB'
    rcases hB' with rfl | ⟨tail', htail', rfl⟩
    · simp [labelMidx]
    · simp only [labelMidx_cons, ih htail']

theorem mem_extendBlockList_nonempty {m n : ℕ} {j : Fin m}
    {B B' : _root_.List ((Fin m → ℕ) × Fin n)}
    (hB : ∀ b ∈ B, b.1 ≠ 0) (hB' : B' ∈ extendBlockList j B) :
    ∀ b ∈ B', b.1 ≠ 0 := by
  induction B generalizing B' with
  | nil => simp [extendBlockList] at hB'
  | cons a tail ih =>
    rcases a with ⟨μ, k⟩
    have htail : ∀ b ∈ tail, b.1 ≠ 0 := fun b hb => hB b (_root_.List.mem_cons_of_mem _ hb)
    simp only [extendBlockList, _root_.List.mem_cons, _root_.List.mem_map] at hB'
    rcases hB' with rfl | ⟨tail', htail', rfl⟩
    · intro b hb
      simp only [_root_.List.mem_cons] at hb
      rcases hb with rfl | hb
      · intro h0
        have h0j := congrFun h0 j
        simp at h0j
      · exact htail b hb
    · intro b hb
      simp only [_root_.List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hB (μ, k) _root_.List.mem_cons_self
      · exact ih htail htail' b hb

theorem mem_extendBlockList_sum {m n : ℕ} {j : Fin m}
    {B B' : _root_.List ((Fin m → ℕ) × Fin n)} (hB' : B' ∈ extendBlockList j B) :
    (B'.map Prod.fst).sum = (B.map Prod.fst).sum + Pi.single j 1 := by
  induction B generalizing B' with
  | nil => simp [extendBlockList] at hB'
  | cons a tail ih =>
    rcases a with ⟨μ, k⟩
    simp only [extendBlockList, _root_.List.mem_cons, _root_.List.mem_map] at hB'
    rcases hB' with rfl | ⟨tail', htail', rfl⟩
    · simp only [_root_.List.map_cons, _root_.List.sum_cons]
      abel
    · simp only [_root_.List.map_cons, _root_.List.sum_cons, ih htail']
      abel

theorem extendHolStep_length {m n : ℕ} (j : Fin m)
    (B : _root_.List ((Fin m → ℕ) × Fin n)) :
    (extendHolStep j B).length = n + B.length := by
  simp [extendHolStep, extendBlockList_length]

theorem mem_holBlockLists_nonempty {m : ℕ} (n : ℕ) {l : _root_.List (Fin m)}
    {B : _root_.List ((Fin m → ℕ) × Fin n)} (hB : B ∈ holBlockLists n l) :
    ∀ b ∈ B, b.1 ≠ 0 := by
  induction l generalizing B with
  | nil =>
    simp only [holBlockLists, _root_.List.mem_singleton] at hB
    subst hB
    intro b hb
    simp at hb
  | cons j rest ih =>
    simp only [holBlockLists, _root_.List.mem_flatMap] at hB
    rcases hB with ⟨B₀, hB₀, hB'⟩
    have h0 := ih hB₀
    simp only [extendHolStep, _root_.List.mem_append, _root_.List.mem_map] at hB'
    rcases hB' with ⟨k, _, rfl⟩ | hExt
    · intro b hb
      simp only [_root_.List.mem_cons] at hb
      rcases hb with rfl | hb
      · intro hzero
        have hj := congrFun hzero j
        simp at hj
      · exact h0 b hb
    · exact mem_extendBlockList_nonempty h0 hExt

theorem mem_holBlockLists_sum {m : ℕ} (n : ℕ) {l : _root_.List (Fin m)}
    {B : _root_.List ((Fin m → ℕ) × Fin n)} (hB : B ∈ holBlockLists n l) :
    (B.map Prod.fst).sum = (l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum := by
  induction l generalizing B with
  | nil =>
    simp only [holBlockLists, _root_.List.mem_singleton] at hB
    subst hB
    simp
  | cons j rest ih =>
    simp only [holBlockLists, _root_.List.mem_flatMap] at hB
    rcases hB with ⟨B₀, hB₀, hB'⟩
    have h0 := ih hB₀
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    simp only [extendHolStep, _root_.List.mem_append, _root_.List.mem_map] at hB'
    rcases hB' with ⟨k, _, rfl⟩ | hExt
    · simp only [_root_.List.map_cons, _root_.List.sum_cons, h0]
    · rw [mem_extendBlockList_sum hExt, h0, add_comm]

theorem mem_holBlockLists_length_le {m : ℕ} (n : ℕ) {l : _root_.List (Fin m)}
    {B : _root_.List ((Fin m → ℕ) × Fin n)} (hB : B ∈ holBlockLists n l) :
    B.length ≤ l.length := by
  induction l generalizing B with
  | nil =>
    simp only [holBlockLists, _root_.List.mem_singleton] at hB
    subst hB
    simp
  | cons j rest ih =>
    simp only [holBlockLists, _root_.List.mem_flatMap] at hB
    rcases hB with ⟨B₀, hB₀, hB'⟩
    have h0 := ih hB₀
    simp only [extendHolStep, _root_.List.mem_append, _root_.List.mem_map] at hB'
    rcases hB' with ⟨k, _, rfl⟩ | hExt
    · simp only [_root_.List.length_cons]
      omega
    · rw [mem_extendBlockList_length hExt]
      simp only [_root_.List.length_cons]
      omega

theorem mem_holBlockLists_length_pos {m : ℕ} (n : ℕ) {l : _root_.List (Fin m)} (hl : l ≠ [])
    {B : _root_.List ((Fin m → ℕ) × Fin n)} (hB : B ∈ holBlockLists n l) :
    1 ≤ B.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons j rest =>
    simp only [holBlockLists, _root_.List.mem_flatMap] at hB
    rcases hB with ⟨B₀, hB₀, hB'⟩
    simp only [extendHolStep, _root_.List.mem_append, _root_.List.mem_map] at hB'
    rcases hB' with ⟨k, _, rfl⟩ | hExt
    · simp
    · rw [mem_extendBlockList_length hExt]
      by_cases hrest : rest = []
      · subst hrest
        simp only [holBlockLists_nil, _root_.List.mem_singleton] at hB₀
        subst hB₀
        simp [extendBlockList] at hExt
      · exact mem_holBlockLists_length_pos n hrest hB₀

theorem holBlockLists_length_le {m : ℕ} (n : ℕ) (l : _root_.List (Fin m)) :
    (holBlockLists n l).length ≤ (n + l.length) ^ l.length := by
  induction l with
  | nil => simp [holBlockLists]
  | cons j rest ih =>
    rw [holBlockLists, _root_.List.length_flatMap]
    have hstep : ∀ B ∈ holBlockLists n rest, (extendHolStep j B).length ≤ n + rest.length := by
      intro B hB
      rw [extendHolStep_length]
      exact Nat.add_le_add_left (mem_holBlockLists_length_le n hB) n
    calc ((holBlockLists n rest).map fun B => (extendHolStep j B).length).sum
        ≤ ((holBlockLists n rest).map fun _ => n + rest.length).sum :=
          list_sum_map_le_nat (holBlockLists n rest) _ _ hstep
      _ = (holBlockLists n rest).length * (n + rest.length) := by
          rw [_root_.List.map_const', _root_.List.sum_replicate, smul_eq_mul]
      _ ≤ (n + rest.length) ^ rest.length * (n + rest.length) :=
          Nat.mul_le_mul_right _ ih
      _ = (n + rest.length) ^ (rest.length + 1) := (pow_succ (n + rest.length) rest.length).symm
      _ ≤ (n + (j :: rest).length) ^ (j :: rest).length := by
          simp only [_root_.List.length_cons]
          exact Nat.pow_le_pow_left (by omega) _

private theorem list_flatMap_congr {α β : Type*} (L : _root_.List α) {f g : α → _root_.List β}
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a tail ih =>
    simp only [_root_.List.flatMap_cons]
    rw [h a _root_.List.mem_cons_self, ih fun b hb => h b (_root_.List.mem_cons_of_mem _ hb)]

private theorem list_flatMap_ite_nil {α β : Type*} (L : _root_.List α)
    (p : α → Bool) (f : α → _root_.List β) :
    (L.flatMap fun a => if p a then f a else []) = (L.filter p).flatMap f := by
  induction L with
  | nil => rfl
  | cons a tail ih =>
    simp only [_root_.List.flatMap_cons, _root_.List.filter_cons]
    cases hpa : p a <;> simp [ih]

theorem holBlockLists_filter_length_one {m : ℕ} (n : ℕ) :
    ∀ (l : _root_.List (Fin m)), l ≠ [] →
      (holBlockLists n l).filter (fun B => decide (B.length = 1)) =
        (_root_.List.finRange n).map fun k =>
          [((l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum, k)]
  | [], hl => absurd rfl hl
  | [j], _ => by
    simp only [holBlockLists, extendHolStep, extendBlockList, _root_.List.flatMap_cons,
      _root_.List.flatMap_nil, _root_.List.append_nil, _root_.List.map_cons,
      _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, add_zero]
    rw [_root_.List.filter_eq_self.mpr]
    intro B hB
    simp only [_root_.List.mem_map] at hB
    rcases hB with ⟨k, _, rfl⟩
    simp
  | j :: j' :: rest, _ => by
    have hrest : j' :: rest ≠ [] := by simp
    have ih := holBlockLists_filter_length_one n (j' :: rest) hrest
    rw [holBlockLists, _root_.List.filter_flatMap]
    have hstep : ∀ B ∈ holBlockLists n (j' :: rest),
        (extendHolStep j B).filter (fun B' => decide (B'.length = 1)) =
          if decide (B.length = 1) then extendBlockList j B else [] := by
      intro B hB
      rw [extendHolStep, _root_.List.filter_append]
      have h1 : (((_root_.List.finRange n).map fun k => (Pi.single j 1, k) :: B).filter
          (fun B' => decide (B'.length = 1))) = [] := by
        rw [_root_.List.filter_eq_nil_iff]
        intro B' hB'
        simp only [_root_.List.mem_map] at hB'
        rcases hB' with ⟨k, _, rfl⟩
        have hpos := mem_holBlockLists_length_pos n hrest hB
        simp only [_root_.List.length_cons, decide_eq_true_eq]
        omega
      rw [h1, _root_.List.nil_append]
      by_cases hlen : B.length = 1
      · simp only [hlen, decide_true, ↓reduceIte]
        rw [_root_.List.filter_eq_self.mpr]
        intro B' hB'
        rw [decide_eq_true_eq, mem_extendBlockList_length hB', hlen]
      · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [_root_.List.filter_eq_nil_iff]
        intro B' hB'
        rw [decide_eq_true_eq, mem_extendBlockList_length hB']
        exact hlen
    rw [list_flatMap_congr _ hstep, list_flatMap_ite_nil, ih, _root_.List.flatMap_map]
    simp only [_root_.List.map_cons, _root_.List.sum_cons, extendBlockList_singleton]
    have hflat : ∀ (S : Fin m → ℕ) (ks : _root_.List (Fin n)),
        (ks.flatMap fun x => [[(S + Pi.single j 1, x)]]) =
          ks.map fun k => [(Pi.single j 1 + S, k)] := by
      intro S ks
      induction ks with
      | nil => rfl
      | cons k ks ihk =>
        simp only [_root_.List.flatMap_cons, _root_.List.map_cons, _root_.List.singleton_append]
        rw [ihk, add_comm S (Pi.single j 1)]
    exact hflat _ (_root_.List.finRange n)

theorem holBlockLists_count_singleton {m : ℕ} (n : ℕ) {l : _root_.List (Fin m)}
    (hl : l ≠ []) (k : Fin n) :
    (holBlockLists n l).count [((l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum, k)] = 1 := by
  let S := (l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum
  have hcf : (holBlockLists n l).count [(S, k)] =
      ((holBlockLists n l).filter (fun B => decide (B.length = 1))).count [(S, k)] := by
    clear hl
    induction (holBlockLists n l) with
    | nil => simp
    | cons B tail ih =>
      by_cases hB : B = [(S, k)]
      · subst hB
        simp only [_root_.List.filter_cons, _root_.List.length_singleton, decide_true,
          ↓reduceIte, _root_.List.count_cons_self, ih]
      · cases hpb : decide (B.length = 1)
        · simp only [_root_.List.filter_cons, hpb, Bool.false_eq_true, ↓reduceIte,
            _root_.List.count_cons, beq_iff_eq, hB, Nat.add_zero, ih]
        · simp only [_root_.List.filter_cons, hpb, ↓reduceIte,
            _root_.List.count_cons, beq_iff_eq, hB, Nat.add_zero, ih]
  rw [hcf, holBlockLists_filter_length_one n l hl]
  have hnd : ((_root_.List.finRange n).map fun r : Fin n => [(S, r)]).Nodup := by
    refine (_root_.List.nodup_finRange n).map ?_
    intro r₁ r₂ hr
    simp only [_root_.List.cons.injEq, Prod.mk.injEq, and_true] at hr
    exact hr.2
  have hmem : [(S, k)] ∈ (_root_.List.finRange n).map fun r : Fin n => [(S, r)] :=
    _root_.List.mem_map.mpr ⟨k, _root_.List.mem_finRange k, rfl⟩
  exact list_nodup_count_of_mem hnd hmem

end BlockPartitions

/-! ### 3. Pure-holomorphic Wirtinger chain rule for `g ∘ K` -/

section PureHolomorphicChain

private theorem foldr_dzDir_single {m : ℕ} (j : Fin m) (f : Cn m → ℂ) :
    ∀ (l : _root_.List (Fin m)), l.Nodup →
      l.foldr (fun k g => (dzDir (Cn.e k))^[(Pi.single j 1 : Fin m → ℕ) k] g) f =
        if j ∈ l then dz j f else f
  | [], _ => by simp
  | a :: tail, hnd => by
    rw [_root_.List.nodup_cons] at hnd
    simp only [_root_.List.foldr_cons]
    by_cases hja : j = a
    · subst hja
      have ih := foldr_dzDir_single j f tail hnd.2
      simp only [hnd.1, ↓reduceIte] at ih
      rw [ih]
      simp only [Pi.single_eq_same, Function.iterate_one, _root_.List.mem_cons, true_or,
        ↓reduceIte]
      rfl
    · have ha0 : (Pi.single j (1 : ℕ) : Fin m → ℕ) a = 0 := Pi.single_eq_of_ne (Ne.symm hja) 1
      rw [ha0, Function.iterate_zero_apply, foldr_dzDir_single j f tail hnd.2]
      simp [hja]

private theorem foldr_dzbarDir_single {m : ℕ} (j : Fin m) (f : Cn m → ℂ) :
    ∀ (l : _root_.List (Fin m)), l.Nodup →
      l.foldr (fun k g => (dzbarDir (Cn.e k))^[(Pi.single j 1 : Fin m → ℕ) k] g) f =
        if j ∈ l then dzbar j f else f
  | [], _ => by simp
  | a :: tail, hnd => by
    rw [_root_.List.nodup_cons] at hnd
    simp only [_root_.List.foldr_cons]
    by_cases hja : j = a
    · subst hja
      have ih := foldr_dzbarDir_single j f tail hnd.2
      simp only [hnd.1, ↓reduceIte] at ih
      rw [ih]
      simp only [Pi.single_eq_same, Function.iterate_one, _root_.List.mem_cons, true_or,
        ↓reduceIte]
      rfl
    · have ha0 : (Pi.single j (1 : ℕ) : Fin m → ℕ) a = 0 := Pi.single_eq_of_ne (Ne.symm hja) 1
      rw [ha0, Function.iterate_zero_apply, foldr_dzbarDir_single j f tail hnd.2]
      simp [hja]

private theorem foldr_dzbarDir_zero {m : ℕ} (f : Cn m → ℂ) :
    ∀ (l : _root_.List (Fin m)),
      l.foldr (fun k g => (dzbarDir (Cn.e k))^[(0 : Fin m → ℕ) k] g) f = f
  | [] => rfl
  | _ :: tail => by
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply]
    exact foldr_dzbarDir_zero f tail

private theorem foldr_dzDir_zero {m : ℕ} (f : Cn m → ℂ) :
    ∀ (l : _root_.List (Fin m)),
      l.foldr (fun k g => (dzDir (Cn.e k))^[(0 : Fin m → ℕ) k] g) f = f
  | [] => rfl
  | _ :: tail => by
    simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply]
    exact foldr_dzDir_zero f tail

theorem wirt_split {m : ℕ} (α β : Fin m → ℕ) (f : Cn m → ℂ) :
    wirt α β f = wirt α 0 (wirt 0 β f) := by
  unfold wirt wirtDir
  rw [foldr_dzbarDir_zero, foldr_dzDir_zero]

theorem wirt_single_left {m : ℕ} (j : Fin m) (f : Cn m → ℂ) :
    wirt (Pi.single j 1) 0 f = dz j f := by
  unfold wirt wirtDir
  rw [foldr_dzbarDir_zero, foldr_dzDir_single j f _ (_root_.List.nodup_finRange m)]
  simp [_root_.List.mem_finRange]

theorem wirt_single_right {m : ℕ} (j : Fin m) (f : Cn m → ℂ) :
    wirt 0 (Pi.single j 1) f = dzbar j f := by
  unfold wirt wirtDir
  rw [foldr_dzbarDir_single j f _ (_root_.List.nodup_finRange m)]
  simp only [_root_.List.mem_finRange, ↓reduceIte]
  exact foldr_dzDir_zero (dzbar j f) _

theorem _root_.DifferentiableOn.coord_holomorphic {m n : ℕ} {V : Set (Cn m)} {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (k : Fin n) :
    DifferentiableOn ℂ (fun y => K y k) V :=
  (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp_differentiableOn hK

theorem _root_.DifferentiableOn.wirt_holomorphic {m : ℕ} {V : Set (Cn m)} (hV : IsOpen V)
    (α : Fin m → ℕ) {g : Cn m → ℂ} (hg : DifferentiableOn ℂ g V) :
    DifferentiableOn ℂ (wirt α 0 g) V := by
  unfold wirt wirtDir
  rw [foldr_dzbarDir_zero]
  have hiter : ∀ (k : Fin m) (r : ℕ) (h : Cn m → ℂ),
      DifferentiableOn ℂ h V → DifferentiableOn ℂ ((dzDir (Cn.e k))^[r] h) V := by
    intro k r
    induction r with
    | zero => intro h hh; simpa using hh
    | succ r ihr =>
      intro h hh
      rw [Function.iterate_succ_apply']
      exact (ihr h hh).dz_holomorphic hV k
  have hfold : ∀ (l : _root_.List (Fin m)) (h : Cn m → ℂ),
      DifferentiableOn ℂ h V →
        DifferentiableOn ℂ (l.foldr (fun k u => (dzDir (Cn.e k))^[α k] u) h) V := by
    intro l
    induction l with
    | nil => intro h hh; exact hh
    | cons a tail ihl =>
      intro h hh
      simp only [_root_.List.foldr_cons]
      exact hiter a (α a) _ (ihl h hh)
  exact hfold (_root_.List.finRange m) g hg

/-- Product of holomorphic derivatives `∏_{(μ, k) ∈ B} D^μ K_k(w)`. -/
noncomputable def prodK {m n : ℕ} (K : Cn m → Cn n)
    (B : _root_.List ((Fin m → ℕ) × Fin n)) (w : Cn m) : ℂ :=
  (B.map fun b => wirt b.1 0 (fun y => K y b.2) w).prod

/-- Product of antiholomorphic conjugate derivatives `∏_{(ν, k) ∈ C} conj (D^ν K_k(w))`. -/
noncomputable def antiProdK {m n : ℕ} (K : Cn m → Cn n)
    (C : _root_.List ((Fin m → ℕ) × Fin n)) (w : Cn m) : ℂ :=
  (C.map fun c => conj (wirt c.1 0 (fun y => K y c.2) w)).prod

@[simp] theorem prodK_nil {m n : ℕ} (K : Cn m → Cn n) (w : Cn m) :
    prodK K [] w = 1 := rfl

@[simp] theorem prodK_cons {m n : ℕ} (K : Cn m → Cn n) (b : (Fin m → ℕ) × Fin n)
    (B : _root_.List ((Fin m → ℕ) × Fin n)) (w : Cn m) :
    prodK K (b :: B) w = wirt b.1 0 (fun y => K y b.2) w * prodK K B w := rfl

@[simp] theorem antiProdK_nil {m n : ℕ} (K : Cn m → Cn n) (w : Cn m) :
    antiProdK K [] w = 1 := rfl

@[simp] theorem antiProdK_cons {m n : ℕ} (K : Cn m → Cn n) (c : (Fin m → ℕ) × Fin n)
    (C : _root_.List ((Fin m → ℕ) × Fin n)) (w : Cn m) :
    antiProdK K (c :: C) w = conj (wirt c.1 0 (fun y => K y c.2) w) * antiProdK K C w := rfl

theorem antiProdK_eq_conj_prodK {m n : ℕ} (K : Cn m → Cn n)
    (C : _root_.List ((Fin m → ℕ) × Fin n)) (w : Cn m) :
    antiProdK K C w = conj (prodK K C w) := by
  unfold antiProdK prodK
  rw [map_list_prod (starRingEnd ℂ), _root_.List.map_map]
  rfl

theorem prodK_holomorphic {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (B : _root_.List ((Fin m → ℕ) × Fin n)) :
    DifferentiableOn ℂ (prodK K B) V := by
  induction B with
  | nil =>
    change DifferentiableOn ℂ (fun _ : Cn m => (1 : ℂ)) V
    exact differentiableOn_const 1
  | cons b tail ih =>
    have hb : DifferentiableOn ℂ (fun y => wirt b.1 0 (fun u => K u b.2) y) V :=
      (hK.coord_holomorphic b.2).wirt_holomorphic hV b.1
    exact hb.mul ih

theorem prodK_contDiffOn {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (B : _root_.List ((Fin m → ℕ) × Fin n)) :
    ContDiffOn ℝ ∞ (prodK K B) V :=
  (prodK_holomorphic hV hK B).contDiffOn_real hV le_rfl

theorem antiProdK_contDiffOn {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (C : _root_.List ((Fin m → ℕ) × Fin n)) :
    ContDiffOn ℝ ∞ (antiProdK K C) V := by
  have hfun : antiProdK K C = fun w => conj (prodK K C w) :=
    funext (antiProdK_eq_conj_prodK K C)
  rw [hfun]
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (prodK_contDiffOn hV hK C)

private theorem list_sum_differentiableAt {m : ℕ} {ι : Type*} (L : _root_.List ι)
    (F : ι → Cn m → ℂ) {w : Cn m} (hF : ∀ a ∈ L, DifferentiableAt ℝ (F a) w) :
    DifferentiableAt ℝ (fun y => (L.map fun a => F a y).sum) w := by
  induction L with
  | nil =>
    simp only [_root_.List.map_nil, _root_.List.sum_nil]
    exact differentiableAt_const 0
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    exact (hF a _root_.List.mem_cons_self).add
      (ih fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb))

private theorem dz_list_sum {m : ℕ} {ι : Type*} (j : Fin m) (L : _root_.List ι)
    (F : ι → Cn m → ℂ) {w : Cn m} (hF : ∀ a ∈ L, DifferentiableAt ℝ (F a) w) :
    dz j (fun y => (L.map fun a => F a y).sum) w = (L.map fun a => dz j (F a) w).sum := by
  induction L with
  | nil =>
    simp only [_root_.List.map_nil, _root_.List.sum_nil]
    exact dzDir_const (Cn.e j) 0 w
  | cons a tail ih =>
    have ha : DifferentiableAt ℝ (F a) w := hF a _root_.List.mem_cons_self
    have htail : DifferentiableAt ℝ (fun y => (tail.map fun b => F b y).sum) w :=
      list_sum_differentiableAt tail F fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb)
    have ha_sum : dz j (F a + fun y => (tail.map fun b => F b y).sum) w =
        dz j (F a) w + dz j (fun y => (tail.map fun b => F b y).sum) w :=
      dz_add j ha htail
    change dz j (fun y => F a y + (tail.map fun b => F b y).sum) w = _ at ha_sum
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rw [ha_sum, ih fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb)]

theorem dz_prodK {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (j : Fin m) (B : _root_.List ((Fin m → ℕ) × Fin n))
    {w : Cn m} (hw : w ∈ V) :
    dz j (prodK K B) w = ((extendBlockList j B).map fun B' => prodK K B' w).sum := by
  induction B with
  | nil =>
    simp only [extendBlockList, _root_.List.map_nil, _root_.List.sum_nil]
    exact dzDir_const (Cn.e j) 1 w
  | cons b tail ih =>
    rcases b with ⟨μ, k⟩
    have hb_hol : DifferentiableOn ℂ (fun y => wirt μ 0 (fun u => K u k) y) V :=
      (hK.coord_holomorphic k).wirt_holomorphic hV μ
    have hb_cd : ContDiffOn ℝ ∞ (fun u => K u k) V :=
      (hK.coord_holomorphic k).contDiffOn_real hV le_rfl
    have hb_diff : DifferentiableAt ℝ (wirt μ 0 (fun u => K u k)) w :=
      (hb_hol.contDiffOn_real hV le_rfl).contDiffAt (hV.mem_nhds hw) |>.differentiableAt (by simp)
    have htail_diff : DifferentiableAt ℝ (prodK K tail) w :=
      (prodK_contDiffOn hV hK tail).contDiffAt (hV.mem_nhds hw) |>.differentiableAt (by simp)
    have hmul : dz j (fun y => wirt μ 0 (fun u => K u k) y * prodK K tail y) w =
        dz j (wirt μ 0 (fun u => K u k)) w * prodK K tail w +
          wirt μ 0 (fun u => K u k) w * dz j (prodK K tail) w :=
      dz_mul hb_diff htail_diff j
    have hdz : dz j (wirt μ 0 (fun u => K u k)) w =
        wirt (μ + Pi.single j 1) 0 (fun u => K u k) w :=
      dz_wirt_on j μ 0 hb_cd hV (by simp) hw
    have hprod_eq : prodK K ((μ, k) :: tail) =
        fun y => wirt μ 0 (fun u => K u k) y * prodK K tail y := rfl
    rw [hprod_eq, hmul, hdz, ih]
    simp only [extendBlockList, _root_.List.map_cons, _root_.List.sum_cons, _root_.List.map_map,
      Function.comp_def, prodK_cons]
    congr 1
    rw [← _root_.List.sum_map_mul_left]

private theorem list_sum_map_add {α : Type*} (L : _root_.List α) (f g : α → ℂ) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons, ih]
    ring

/-- Inductive pure-holomorphic chain rule along a direction list `l : List (Fin m)` for
`C^{l.length}(U)` functions `g`. -/
theorem wirt_comp_holomorphic_list {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U) :
    ∀ (l : _root_.List (Fin m)) (g : Cn n → ℂ),
      ContDiffOn ℝ (l.length : ℕ) g U → ∀ ⦃w : Cn m⦄, w ∈ V →
        wirt ((l.map fun j => (Pi.single j 1 : Fin m → ℕ)).sum) 0 (g ∘ K) w =
          ((holBlockLists n l).map fun B =>
            wirt (labelMidx B) 0 g (K w) * prodK K B w).sum
  | [], g, _, w, _ => by
    simp [holBlockLists, labelMidx, prodK]
  | j :: rest, g, hg, w, hw => by
    have ih := wirt_comp_holomorphic_list hV hU hK hMaps rest g
      (hg.of_le (by exact_mod_cast Nat.le_succ rest.length))
    let αr : Fin m → ℕ := (rest.map fun i => (Pi.single i 1 : Fin m → ℕ)).sum
    have hαl : ((j :: rest).map fun i => (Pi.single i 1 : Fin m → ℕ)).sum = αr + Pi.single j 1 := by
      simp only [_root_.List.map_cons, _root_.List.sum_cons, αr, add_comm]
    have hK_cd : ContDiffOn ℝ ∞ K V := hK.contDiffOn_real hV le_rfl
    have hg_ord : ContDiffOn ℝ ((rest.length + 1 : ℕ) : ℕ∞ω) g U := by
      simpa [_root_.List.length_cons] using hg
    have hgK : ContDiffOn ℝ ((rest.length + 1 : ℕ) : ℕ∞ω) (g ∘ K) V :=
      hg_ord.comp (hK_cd.of_le (by simp)) hMaps
    have hdz_lhs : wirt (αr + Pi.single j 1) 0 (g ∘ K) w =
        dz j (wirt αr 0 (g ∘ K)) w := by
      refine (dz_wirt_on j αr 0 hgK hV ?_ hw).symm
      simp [αr, midxAbs_list_sum_single]
    let Fsum : Cn m → ℂ := fun y =>
      ((holBlockLists n rest).map fun B => wirt (labelMidx B) 0 g (K y) * prodK K B y).sum
    have hev : wirt αr 0 (g ∘ K) =ᶠ[nhds w] Fsum := by
      filter_upwards [hV.mem_nhds hw] with y hy
      exact ih hy
    have hB_diff_g : ∀ B ∈ holBlockLists n rest,
        DifferentiableAt ℝ (wirt (labelMidx B) 0 g) (K w) := by
      intro B hB
      have hlen : midxAbs (labelMidx B) ≤ rest.length := by
        rw [midxAbs_labelMidx]
        exact mem_holBlockLists_length_le n hB
      have hg_cd : ContDiffOn ℝ ((1 : ℕ) + ((midxAbs (labelMidx B) + midxAbs (0 : Fin n → ℕ) : ℕ) : ℕ∞ω)) g U := by
        refine hg_ord.of_le ?_
        have hle : 1 + (midxAbs (labelMidx B) + midxAbs (0 : Fin n → ℕ)) ≤ rest.length + 1 := by
          simp only [midxAbs_zero, add_zero]
          omega
        exact_mod_cast hle
      exact ((hg_cd.wirt_of_add (labelMidx B) 0 hU).contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt
        (by simp)
    have hB_diff_term : ∀ B ∈ holBlockLists n rest,
        DifferentiableAt ℝ (fun y => wirt (labelMidx B) 0 g (K y) * prodK K B y) w := by
      intro B hB
      have h1 : DifferentiableAt ℝ ((wirt (labelMidx B) 0 g) ∘ K) w :=
        (hB_diff_g B hB).comp w ((hK.differentiableAt (hV.mem_nhds hw)).restrictScalars ℝ)
      have h2 : DifferentiableAt ℝ (prodK K B) w :=
        (prodK_contDiffOn hV hK B).contDiffAt (hV.mem_nhds hw) |>.differentiableAt (by simp)
      exact h1.mul h2
    have hterm_dz : ∀ B ∈ holBlockLists n rest,
        dz j (fun y => wirt (labelMidx B) 0 g (K y) * prodK K B y) w =
          ((extendHolStep j B).map fun B' => wirt (labelMidx B') 0 g (K w) * prodK K B' w).sum := by
      intro B hB
      have h1 : DifferentiableAt ℝ ((wirt (labelMidx B) 0 g) ∘ K) w :=
        (hB_diff_g B hB).comp w ((hK.differentiableAt (hV.mem_nhds hw)).restrictScalars ℝ)
      have h2 : DifferentiableAt ℝ (prodK K B) w :=
        (prodK_contDiffOn hV hK B).contDiffAt (hV.mem_nhds hw) |>.differentiableAt (by simp)
      change dz j (fun y => (wirt (labelMidx B) 0 g ∘ K) y * prodK K B y) w = _
      rw [dz_mul h1 h2 j]
      have hcomp : dz j ((wirt (labelMidx B) 0 g) ∘ K) w =
          ∑ k : Fin n, dz k (wirt (labelMidx B) 0 g) (K w) * dz j (fun y => K y k) w :=
        dz_comp_holomorphic (hB_diff_g B hB) (hK.differentiableAt (hV.mem_nhds hw)) j
      have hpart1 : dz j ((wirt (labelMidx B) 0 g) ∘ K) w * prodK K B w =
          (((_root_.List.finRange n).map fun k => (Pi.single j 1, k) :: B).map fun B' =>
            wirt (labelMidx B') 0 g (K w) * prodK K B' w).sum := by
        rw [hcomp, Finset.sum_mul, ← list_map_finRange_sum, _root_.List.map_map]
        congr 1
        refine _root_.List.map_congr_left fun k _ => ?_
        have hlen : midxAbs (labelMidx B) + midxAbs (0 : Fin n → ℕ) + 1 ≤ rest.length + 1 := by
          rw [midxAbs_labelMidx, midxAbs_zero, add_zero]
          exact Nat.add_le_add_right (mem_holBlockLists_length_le n hB) 1
        have hdzw : dz k (wirt (labelMidx B) 0 g) (K w) =
            wirt (labelMidx B + Pi.single k 1) 0 g (K w) :=
          dz_wirt_on k (labelMidx B) 0 hg_ord hU (by exact_mod_cast hlen) (hMaps hw)
        have hdzK : dz j (fun y => K y k) w = wirt (Pi.single j 1) 0 (fun y => K y k) w :=
          congrFun (wirt_single_left j (fun y => K y k)).symm w
        simp only [Function.comp_def, labelMidx_cons, prodK_cons, hdzw, hdzK, add_comm, mul_assoc]
      have hpart2 : wirt (labelMidx B) 0 g (K w) * dz j (prodK K B) w =
          ((extendBlockList j B).map fun B' =>
            wirt (labelMidx B') 0 g (K w) * prodK K B' w).sum := by
        rw [dz_prodK hV hK j B hw, ← _root_.List.sum_map_mul_left]
        congr 1
        refine _root_.List.map_congr_left fun B' hB' => ?_
        rw [mem_extendBlockList_labelMidx hB']
      simp only [Function.comp_apply]
      rw [hpart1, hpart2, extendHolStep, _root_.List.map_append, _root_.List.sum_append]
    rw [hαl, hdz_lhs, dz_congr_of_eventuallyEq hev j, dz_list_sum j _ _ hB_diff_term]
    have hcongr_map :
        ((holBlockLists n rest).map fun B =>
          dz j (fun y => wirt (labelMidx B) 0 g (K y) * prodK K B y) w) =
        ((holBlockLists n rest).map fun B =>
          ((extendHolStep j B).map fun B' => wirt (labelMidx B') 0 g (K w) * prodK K B' w).sum) :=
      _root_.List.map_congr_left hterm_dz
    rw [hcongr_map, holBlockLists, _root_.List.map_flatMap, list_sum_flatMap]

end PureHolomorphicChain

/-! ### 4. Antiholomorphic vanishing and full `(α₀, β₀)` holomorphic Faà di Bruno formula -/

section FullFaaDiBruno

theorem wirt_zero_holomorphic {m : ℕ} {V : Set (Cn m)} (hV : IsOpen V)
    {Φ : Cn m → ℂ} (hΦ : DifferentiableOn ℂ Φ V) {μ : Fin m → ℕ} (hμ : μ ≠ 0)
    {w : Cn m} (hw : w ∈ V) :
    wirt 0 μ Φ w = 0 := by
  have hex : ∃ j : Fin m, μ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hμ (funext h)
  rcases hex with ⟨j, hj⟩
  let μ' : Fin m → ℕ := fun i => if i = j then μ j - 1 else μ i
  have hμeq : μ = μ' + Pi.single j 1 := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [μ', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
      omega
    · simp [μ', hij]
  rw [hμeq, ← wirt_dzbar_on j 0 μ' (hΦ.contDiffOn_real hV le_rfl) hV (by simp) hw]
  have hev : dzbar j Φ =ᶠ[nhds w] (0 : Cn m → ℂ) := by
    filter_upwards [hV.mem_nhds hw] with y hy
    exact dzbar_of_differentiableAt_complex (hΦ.differentiableAt (hV.mem_nhds hy)) j
  rw [wirt_congr_of_eventuallyEq 0 μ' hev]
  clear hμeq hev
  unfold wirt wirtDir
  have hbar0 : ∀ l : _root_.List (Fin m),
      l.foldr (fun k g => (dzbarDir (Cn.e k))^[μ' k] g) (0 : Cn m → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a _ ih =>
      simp only [_root_.List.foldr_cons, ih]
      induction (μ' a) with
      | zero => rfl
      | succ _ ihk =>
        rw [Function.iterate_succ_apply', ihk]
        funext x
        simp [dzbarDir]
  have hhol0 : ∀ l : _root_.List (Fin m),
      l.foldr (fun k g => (dzDir (Cn.e k))^[(0 : Fin m → ℕ) k] g) (0 : Cn m → ℂ) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      simp only [_root_.List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply]
      exact ih
  rw [hbar0, hhol0]
  rfl

theorem wirt_antiProdK_eq_zero {m n : ℕ} {V : Set (Cn m)} (hV : IsOpen V)
    {K : Cn m → Cn n} (hK : DifferentiableOn ℂ K V)
    (C : _root_.List ((Fin m → ℕ) × Fin n)) {μ : Fin m → ℕ} (hμ : μ ≠ 0)
    {w : Cn m} (hw : w ∈ V) :
    wirt μ 0 (antiProdK K C) w = 0 := by
  have hfun : antiProdK K C = fun y => conj (prodK K C y) :=
    funext (antiProdK_eq_conj_prodK K C)
  rw [hfun, wirt_conj_on μ 0 (prodK_contDiffOn hV hK C) hV (by simp) hw]
  rw [wirt_zero_holomorphic hV (prodK_holomorphic hV hK C) hμ hw, map_zero]

private theorem list_sum_contDiffOn {m : ℕ} {ι : Type*} (L : _root_.List ι)
    (F : ι → Cn m → ℂ) {V : Set (Cn m)} {k : ℕ∞ω}
    (hF : ∀ a ∈ L, ContDiffOn ℝ k (F a) V) :
    ContDiffOn ℝ k (fun y => (L.map fun a => F a y).sum) V := by
  induction L with
  | nil =>
    simp only [_root_.List.map_nil, _root_.List.sum_nil]
    exact contDiffOn_const
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    exact (hF a _root_.List.mem_cons_self).add
      (ih fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb))

private theorem wirt_list_sum_on {m : ℕ} {ι : Type*} (α β : Fin m → ℕ) (L : _root_.List ι)
    {F : ι → Cn m → ℂ} {V : Set (Cn m)} {k : ℕ∞ω}
    (hF : ∀ a ∈ L, ContDiffOn ℝ k (F a) V) (hV : IsOpen V)
    (hk : ((midxAbs α + midxAbs β : ℕ) : ℕ∞ω) ≤ k) {w : Cn m} (hw : w ∈ V) :
    wirt α β (fun y => (L.map fun a => F a y).sum) w =
      (L.map fun a => wirt α β (F a) w).sum := by
  induction L with
  | nil =>
    simp only [_root_.List.map_nil, _root_.List.sum_nil]
    change wirt α β (0 : Cn m → ℂ) w = 0
    unfold wirt wirtDir
    have hbar0 : ∀ l : _root_.List (Fin m),
        l.foldr (fun j g => (dzbarDir (Cn.e j))^[β j] g) (0 : Cn m → ℂ) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a _ ih =>
        simp only [_root_.List.foldr_cons, ih]
        induction (β a) with
        | zero => rfl
        | succ _ ihk =>
          rw [Function.iterate_succ_apply', ihk]
          funext x; simp [dzbarDir]
    have hhol0 : ∀ l : _root_.List (Fin m),
        l.foldr (fun j g => (dzDir (Cn.e j))^[α j] g) (0 : Cn m → ℂ) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a _ ih =>
        simp only [_root_.List.foldr_cons, ih]
        induction (α a) with
        | zero => rfl
        | succ _ ihk =>
          rw [Function.iterate_succ_apply', ihk]
          funext x; simp [dzDir]
    rw [hbar0, hhol0]
    rfl
  | cons a tail ih =>
    have ha : ContDiffOn ℝ k (F a) V := hF a _root_.List.mem_cons_self
    have htail : ContDiffOn ℝ k (fun y => (tail.map fun b => F b y).sum) V :=
      list_sum_contDiffOn tail F fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb)
    have hadd := wirt_add_on α β ha htail hV hk hw
    change wirt α β (fun y => F a y + (tail.map fun b => F b y).sum) w = _ at hadd
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    rw [hadd, ih fun b hb => hF b (_root_.List.mem_cons_of_mem _ hb)]

theorem wirt_zero_right_comp_holomorphic {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    (β₀ : Fin m → ℕ) {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ (midxAbs β₀ : ℕ) f U) {w : Cn m} (hw : w ∈ V) :
    wirt 0 β₀ (f ∘ K) w =
      ((holBlockLists n (midxToList β₀)).map fun C =>
        wirt 0 (labelMidx C) f (K w) * antiProdK K C w).sum := by
  have hfconj : ContDiffOn ℝ ((midxToList β₀).length : ℕ) (fun z => conj (f z)) U := by
    rw [midxToList_length]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  have hpure := wirt_comp_holomorphic_list hV hU hK hMaps (midxToList β₀)
    (fun z => conj (f z)) hfconj hw
  rw [midxToList_sum_single] at hpure
  have hK_cd : ContDiffOn ℝ ∞ K V := hK.contDiffOn_real hV le_rfl
  have hfK : ContDiffOn ℝ (midxAbs β₀ : ℕ) (f ∘ K) V :=
    hf.comp (hK_cd.of_le (by simp)) hMaps
  have hconj_lhs : wirt 0 β₀ (f ∘ K) w = conj (wirt β₀ 0 (fun y => conj ((f ∘ K) y)) w) := by
    have h1 := conj_wirt_on 0 β₀ hfK hV (by simp) hw
    exact (congrArg conj h1).symm.trans (Complex.conj_conj _) |>.symm
  rw [hconj_lhs]
  have hcomp_conj : (fun y => conj ((f ∘ K) y)) = (fun z => conj (f z)) ∘ K := rfl
  rw [hcomp_conj, hpure, map_list_sum (starRingEnd ℂ), _root_.List.map_map]
  congr 1
  refine _root_.List.map_congr_left fun C hC => ?_
  have hlen : ((midxAbs (labelMidx C) + midxAbs (0 : Fin n → ℕ) : ℕ) : ℕ∞ω) ≤ (midxAbs β₀ : ℕ) := by
    rw [midxAbs_labelMidx, midxAbs_zero, add_zero]
    have hle := mem_holBlockLists_length_le n hC
    rw [midxToList_length] at hle
    exact_mod_cast hle
  have hconj_f : conj (wirt (labelMidx C) 0 (fun z => conj (f z)) (K w)) =
      wirt 0 (labelMidx C) f (K w) := by
    have h1 := wirt_conj_on (labelMidx C) 0 hf hU hlen (hMaps hw)
    simpa [Complex.conj_conj] using congrArg conj h1
  simp only [Function.comp_def, map_mul]
  rw [hconj_f, antiProdK_eq_conj_prodK]

private theorem wirt_comp_antiProd_mul {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) {K : Cn m → Cn n} (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    (α₀ : Fin m → ℕ) {g : Cn n → ℂ} (hg : ContDiffOn ℝ (midxAbs α₀ : ℕ) g U)
    (C : _root_.List ((Fin m → ℕ) × Fin n)) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ 0 ((g ∘ K) * antiProdK K C) w =
      wirt α₀ 0 (g ∘ K) w * antiProdK K C w := by
  have hgK : ContDiffOn ℝ (midxAbs α₀ : ℕ) (g ∘ K) V :=
    hg.comp ((hK.contDiffOn_real hV le_rfl).of_le (by simp)) hMaps
  have hAC : ContDiffOn ℝ (midxAbs α₀ : ℕ) (antiProdK K C) V :=
    (antiProdK_contDiffOn hV hK C).of_le (by simp)
  rw [wirt_mul_on α₀ 0 hgK hAC hV (by simp) hw]
  have hvan : ∀ μ ∈ Finset.Iic α₀, μ ≠ α₀ →
      ∑ κ ∈ Finset.Iic (0 : Fin m → ℕ),
        (midxChoose α₀ μ : ℂ) * (midxChoose (0 : Fin m → ℕ) κ : ℂ) *
          wirt μ κ (g ∘ K) w * wirt (α₀ - μ) (0 - κ) (antiProdK K C) w = 0 := by
    intro μ hμ hne
    have hle : μ ≤ α₀ := Finset.mem_Iic.mp hμ
    have hsub_ne : α₀ - μ ≠ 0 := by
      intro h0
      apply hne
      funext j
      have h1 := hle j
      have h2 : (α₀ - μ) j = 0 := congrFun h0 j
      simp only [Pi.sub_apply, Nat.sub_eq_zero_iff_le] at h2
      exact le_antisymm h1 h2
    have hIic0 : Finset.Iic (0 : Fin m → ℕ) = {0} := by
      ext κ
      simp [Finset.mem_Iic]
    have h00 : (0 : Fin m → ℕ) - 0 = 0 := by ext; rfl
    rw [hIic0, Finset.sum_singleton, h00, wirt_antiProdK_eq_zero hV hK C hsub_ne hw, mul_zero]
  rw [Finset.sum_eq_single α₀ (fun μ hμ hne => hvan μ hμ hne)
    (fun h => absurd (Finset.mem_Iic.mpr le_rfl) h)]
  have hIic0 : Finset.Iic (0 : Fin m → ℕ) = {0} := by
    ext κ
    simp [Finset.mem_Iic]
  rw [hIic0, Finset.sum_singleton]
  simp [midxChoose]

theorem wirt_comp_holomorphic_raw {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    (α₀ β₀ : Fin m → ℕ) {f : Cn n → ℂ}
    (hf : ContDiffOn ℝ (midxAbs α₀ + midxAbs β₀ : ℕ) f U) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w =
      ((holBlockLists n (midxToList α₀)).map fun B =>
        ((holBlockLists n (midxToList β₀)).map fun C =>
          wirt (labelMidx B) (labelMidx C) f (K w) * prodK K B w * antiProdK K C w).sum).sum := by
  have hf_beta : ContDiffOn ℝ (midxAbs β₀ : ℕ) f U :=
    hf.of_le (by exact_mod_cast Nat.le_add_left (midxAbs β₀) (midxAbs α₀))
  have hev : wirt 0 β₀ (f ∘ K) =ᶠ[nhds w] fun y =>
      ((holBlockLists n (midxToList β₀)).map fun C =>
        wirt 0 (labelMidx C) f (K y) * antiProdK K C y).sum := by
    filter_upwards [hV.mem_nhds hw] with y hy
    exact wirt_zero_right_comp_holomorphic hV hU hK hMaps β₀ hf_beta hy
  rw [wirt_split α₀ β₀ (f ∘ K), wirt_congr_of_eventuallyEq α₀ 0 hev]
  have hK_cd : ContDiffOn ℝ ∞ K V := hK.contDiffOn_real hV le_rfl
  have hC_cd : ∀ C ∈ holBlockLists n (midxToList β₀),
      ContDiffOn ℝ (midxAbs α₀ : ℕ) (wirt 0 (labelMidx C) f) U := by
    intro C hC
    have hlen : midxAbs α₀ + (midxAbs (0 : Fin n → ℕ) + midxAbs (labelMidx C)) ≤
        midxAbs α₀ + midxAbs β₀ := by
      rw [midxAbs_labelMidx, midxAbs_zero, zero_add]
      have hle := mem_holBlockLists_length_le n hC
      rw [midxToList_length] at hle
      exact Nat.add_le_add_left hle _
    have hf' : ContDiffOn ℝ ((midxAbs α₀ : ℕ∞ω) + ((midxAbs (0 : Fin n → ℕ) + midxAbs (labelMidx C) : ℕ) : ℕ∞ω)) f U :=
      hf.of_le (by exact_mod_cast hlen)
    exact hf'.wirt_of_add 0 (labelMidx C) hU
  have hC_prod_cd : ∀ C ∈ holBlockLists n (midxToList β₀),
      ContDiffOn ℝ (midxAbs α₀ : ℕ)
        (fun y => wirt 0 (labelMidx C) f (K y) * antiProdK K C y) V := by
    intro C hC
    have hgK : ContDiffOn ℝ (midxAbs α₀ : ℕ) (fun y => wirt 0 (labelMidx C) f (K y)) V :=
      (hC_cd C hC).comp (hK_cd.of_le (by simp)) hMaps
    exact hgK.mul ((antiProdK_contDiffOn hV hK C).of_le (by simp))
  rw [wirt_list_sum_on α₀ 0 _ hC_prod_cd hV (by simp) hw]
  have hC_eval : ∀ C ∈ holBlockLists n (midxToList β₀),
      wirt α₀ 0 (fun y => wirt 0 (labelMidx C) f (K y) * antiProdK K C y) w =
        ((holBlockLists n (midxToList α₀)).map fun B =>
          wirt (labelMidx B) (labelMidx C) f (K w) * prodK K B w * antiProdK K C w).sum := by
    intro C hC
    have hmul := wirt_comp_antiProd_mul hV hK hMaps α₀ (hC_cd C hC) C hw
    have hpure : wirt α₀ 0 (wirt 0 (labelMidx C) f ∘ K) w =
        ((holBlockLists n (midxToList α₀)).map fun B =>
          wirt (labelMidx B) (labelMidx C) f (K w) * prodK K B w).sum := by
      have hg_cd : ContDiffOn ℝ ((midxToList α₀).length : ℕ) (wirt 0 (labelMidx C) f) U := by
        rw [midxToList_length]
        exact hC_cd C hC
      have h1 := wirt_comp_holomorphic_list hV hU hK hMaps (midxToList α₀)
        (wirt 0 (labelMidx C) f) hg_cd hw
      rw [midxToList_sum_single] at h1
      refine h1.trans ?_
      congr 1
      refine _root_.List.map_congr_left fun B _ => ?_
      rw [← wirt_split (labelMidx B) (labelMidx C) f]
    change wirt α₀ 0 (fun y => wirt 0 (labelMidx C) f (K y) * antiProdK K C y) w = _ at hmul
    rw [hmul, hpure, _root_.List.sum_map_mul_right]
  rw [_root_.List.map_congr_left hC_eval]
  have hswap : ∀ (L₁ L₂ : _root_.List (_root_.List ((Fin m → ℕ) × Fin n)))
      (F : _root_.List ((Fin m → ℕ) × Fin n) → _root_.List ((Fin m → ℕ) × Fin n) → ℂ),
      (L₂.map fun C => (L₁.map fun B => F B C).sum).sum =
        (L₁.map fun B => (L₂.map fun C => F B C).sum).sum := by
    intro L₁ L₂ F
    induction L₁ with
    | nil => simp
    | cons B tail ih =>
      simp only [_root_.List.map_cons, _root_.List.sum_cons]
      rw [list_sum_map_add, ih]
  exact hswap _ _ _

end FullFaaDiBruno

/-! ### 5. Grouped `Finset` representation, bounds, and downstream helpers -/

section GroupedTerms

/-- Universal combinatorial bound `(n + N) ^ N` on both term count and coefficients in the
holomorphic Faà di Bruno formula for `K : ℂᵐ → ℂⁿ` at derivative order `≤ N`. -/
def faaDiBrunoBound (n N : ℕ) : ℕ := (n + N) ^ N

theorem one_le_faaDiBrunoBound (n N : ℕ) : 1 ≤ faaDiBrunoBound n N := by
  unfold faaDiBrunoBound
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Nat.one_le_pow N (n + N) (by omega)

theorem faaDiBrunoBound_pos (n N : ℕ) : 0 < faaDiBrunoBound n N :=
  one_le_faaDiBrunoBound n N

theorem faaDiBrunoBound_mono_deg {n N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    faaDiBrunoBound n N₁ ≤ faaDiBrunoBound n N₂ := by
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · simpa [faaDiBrunoBound] using one_le_faaDiBrunoBound n N₂
  · unfold faaDiBrunoBound
    exact le_trans (Nat.pow_le_pow_left (by omega) N₁)
      (Nat.pow_le_pow_right (by omega) h)

/-- Combinatorial record of one grouped term in the holomorphic Faà di Bruno expansion of
`D^{α₀} D̄^{β₀} (f ∘ K)`. -/
structure FaaDiBrunoTerm (m n : ℕ) where
  coeff : ℕ
  holBlocks : _root_.List ((Fin m → ℕ) × Fin n)
  antiBlocks : _root_.List ((Fin m → ℕ) × Fin n)
  deriving DecidableEq

namespace FaaDiBrunoTerm

/-- Target holomorphic derivative multi-index `α` (`α_r = #{b ∈ holBlocks : b.2 = r}`). -/
def α {m n : ℕ} (t : FaaDiBrunoTerm m n) : Fin n → ℕ :=
  labelMidx t.holBlocks

/-- Target antiholomorphic derivative multi-index `β` (`β_r = #{c ∈ antiBlocks : c.2 = r}`). -/
def β {m n : ℕ} (t : FaaDiBrunoTerm m n) : Fin n → ℕ :=
  labelMidx t.antiBlocks

/-- Product `∏_b D^{μ_b} K_{m_b}(w)` of holomorphic derivatives of `K`. -/
noncomputable def holProd {m n : ℕ} (t : FaaDiBrunoTerm m n) (K : Cn m → Cn n)
    (w : Cn m) : ℂ :=
  prodK K t.holBlocks w

/-- Product `∏_c conj(D^{ν_c} K_{m'_c}(w))` of antiholomorphic derivatives of `K̄`. -/
noncomputable def antiProd {m n : ℕ} (t : FaaDiBrunoTerm m n) (K : Cn m → Cn n)
    (w : Cn m) : ℂ :=
  antiProdK K t.antiBlocks w

theorem α_apply {m n : ℕ} (t : FaaDiBrunoTerm m n) (r : Fin n) :
    t.α r = t.holBlocks.countP (fun b => decide (b.2 = r)) :=
  labelMidx_apply t.holBlocks r

theorem β_apply {m n : ℕ} (t : FaaDiBrunoTerm m n) (r : Fin n) :
    t.β r = t.antiBlocks.countP (fun c => decide (c.2 = r)) :=
  labelMidx_apply t.antiBlocks r

@[simp] theorem midxAbs_α {m n : ℕ} (t : FaaDiBrunoTerm m n) :
    midxAbs t.α = t.holBlocks.length :=
  midxAbs_labelMidx t.holBlocks

@[simp] theorem midxAbs_β {m n : ℕ} (t : FaaDiBrunoTerm m n) :
    midxAbs t.β = t.antiBlocks.length :=
  midxAbs_labelMidx t.antiBlocks

theorem holProd_eq_zero_of_mem {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    {b : (Fin m → ℕ) × Fin n} (hb : b ∈ t.holBlocks)
    (hz : wirt b.1 0 (fun y => K y b.2) w = 0) :
    t.holProd K w = 0 := by
  unfold holProd prodK
  exact _root_.List.prod_eq_zero (_root_.List.mem_map.mpr ⟨b, hb, hz⟩)

theorem antiProd_eq_zero_of_mem {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    {c : (Fin m → ℕ) × Fin n} (hc : c ∈ t.antiBlocks)
    (hz : wirt c.1 0 (fun y => K y c.2) w = 0) :
    t.antiProd K w = 0 := by
  unfold antiProd antiProdK
  exact _root_.List.prod_eq_zero (_root_.List.mem_map.mpr ⟨c, hc, by simp [hz]⟩)

theorem norm_list_prod_le {α : Type*} (L : _root_.List α) (f : α → ℂ) (M : α → ℝ)
    (hM : ∀ a ∈ L, ‖f a‖ ≤ M a) :
    ‖(L.map f).prod‖ ≤ (L.map M).prod := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [_root_.List.map_cons, _root_.List.prod_cons]
    calc ‖f a * (tail.map f).prod‖
        = ‖f a‖ * ‖(tail.map f).prod‖ := norm_mul _ _
      _ ≤ M a * (tail.map M).prod :=
          mul_le_mul (hM a _root_.List.mem_cons_self)
            (ih fun b hb => hM b (_root_.List.mem_cons_of_mem _ hb))
            (norm_nonneg _)
            ((norm_nonneg _).trans (hM a _root_.List.mem_cons_self))

theorem norm_holProd_le {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    (M : (Fin m → ℕ) × Fin n → ℝ)
    (hM : ∀ b ∈ t.holBlocks, ‖wirt b.1 0 (fun y => K y b.2) w‖ ≤ M b) :
    ‖t.holProd K w‖ ≤ (t.holBlocks.map M).prod :=
  norm_list_prod_le t.holBlocks _ M hM

theorem norm_antiProd_le {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    (M : (Fin m → ℕ) × Fin n → ℝ)
    (hM : ∀ c ∈ t.antiBlocks, ‖wirt c.1 0 (fun y => K y c.2) w‖ ≤ M c) :
    ‖t.antiProd K w‖ ≤ (t.antiBlocks.map M).prod := by
  refine norm_list_prod_le t.antiBlocks _ M fun c hc => ?_
  simpa [Complex.norm_conj] using hM c hc

theorem norm_holProd_le_pow {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    {C : ℝ} (hC : ∀ b ∈ t.holBlocks, ‖wirt b.1 0 (fun y => K y b.2) w‖ ≤ C) :
    ‖t.holProd K w‖ ≤ C ^ t.holBlocks.length := by
  calc ‖t.holProd K w‖
      ≤ (t.holBlocks.map fun _ => C).prod := norm_holProd_le t (fun _ => C) hC
    _ = C ^ t.holBlocks.length := by rw [_root_.List.map_const', _root_.List.prod_replicate]

theorem norm_antiProd_le_pow {m n : ℕ} (t : FaaDiBrunoTerm m n) {K : Cn m → Cn n} {w : Cn m}
    {C : ℝ} (hC : ∀ c ∈ t.antiBlocks, ‖wirt c.1 0 (fun y => K y c.2) w‖ ≤ C) :
    ‖t.antiProd K w‖ ≤ C ^ t.antiBlocks.length := by
  calc ‖t.antiProd K w‖
      ≤ (t.antiBlocks.map fun _ => C).prod := norm_antiProd_le t (fun _ => C) hC
    _ = C ^ t.antiBlocks.length := by rw [_root_.List.map_const', _root_.List.prod_replicate]

end FaaDiBrunoTerm

/-- Finite set of grouped Faà di Bruno terms for `(α₀, β₀)` and map `K : ℂᵐ → ℂⁿ`. -/
noncomputable def faaTerms (m n : ℕ) (α₀ β₀ : Fin m → ℕ) : Finset (FaaDiBrunoTerm m n) :=
  let Lhol := holBlockLists n (midxToList α₀)
  let Lanti := holBlockLists n (midxToList β₀)
  (Lhol.toFinset ×ˢ Lanti.toFinset).image fun p =>
    ⟨Lhol.count p.1 * Lanti.count p.2, p.1, p.2⟩

private theorem list_map_sum_eq_toFinset_count {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (L : _root_.List α) (F : α → ℂ) :
    (L.map F).sum = ∑ a ∈ L.toFinset, (L.count a : ℂ) * F a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons, ih]
    by_cases hx : x ∈ xs
    · have hset : (x :: xs).toFinset = xs.toFinset := by
        ext a
        simp [hx]
      rw [hset]
      have hxmem : x ∈ xs.toFinset := _root_.List.mem_toFinset.mpr hx
      rw [← Finset.add_sum_erase xs.toFinset (fun a => (xs.count a : ℂ) * F a) hxmem]
      rw [← Finset.add_sum_erase xs.toFinset (fun a => ((x :: xs).count a : ℂ) * F a) hxmem]
      have hhead : F x + (xs.count x : ℂ) * F x = ((x :: xs).count x : ℂ) * F x := by
        rw [_root_.List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
      have htail : ∑ a ∈ xs.toFinset.erase x, (xs.count a : ℂ) * F a =
          ∑ a ∈ xs.toFinset.erase x, ((x :: xs).count a : ℂ) * F a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hax : a ≠ x := (Finset.mem_erase.mp ha).1
        rw [_root_.List.count_cons_of_ne (Ne.symm hax)]
      rw [← add_assoc, hhead, htail]
    · have hset : (x :: xs).toFinset = insert x xs.toFinset := by
        ext a
        simp
      have hxnot : x ∉ xs.toFinset := by simpa [_root_.List.mem_toFinset] using hx
      rw [hset, Finset.sum_insert hxnot]
      have hcountx : (x :: xs).count x = 1 := by
        rw [_root_.List.count_cons_self, _root_.List.count_eq_zero.mpr hx]
      rw [hcountx, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hax : a ≠ x := fun h => hxnot (h ▸ ha)
      rw [_root_.List.count_cons_of_ne (Ne.symm hax)]

private theorem faaTerms_image_injOn (m n : ℕ) (α₀ β₀ : Fin m → ℕ) :
    Set.InjOn (fun p : _root_.List ((Fin m → ℕ) × Fin n) × _root_.List ((Fin m → ℕ) × Fin n) =>
        (⟨(holBlockLists n (midxToList α₀)).count p.1 *
            (holBlockLists n (midxToList β₀)).count p.2, p.1, p.2⟩ : FaaDiBrunoTerm m n))
      (((holBlockLists n (midxToList α₀)).toFinset ×ˢ
        (holBlockLists n (midxToList β₀)).toFinset : Finset _) : Set _) := by
  intro p₁ _ p₂ _ hp
  have h1 : p₁.1 = p₂.1 := congrArg FaaDiBrunoTerm.holBlocks hp
  have h2 : p₁.2 = p₂.2 := congrArg FaaDiBrunoTerm.antiBlocks hp
  exact Prod.ext h1 h2

theorem mem_faaTerms_iff {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n} :
    t ∈ faaTerms m n α₀ β₀ ↔
      t.holBlocks ∈ holBlockLists n (midxToList α₀) ∧
      t.antiBlocks ∈ holBlockLists n (midxToList β₀) ∧
      t.coeff = (holBlockLists n (midxToList α₀)).count t.holBlocks *
        (holBlockLists n (midxToList β₀)).count t.antiBlocks := by
  unfold faaTerms
  simp only [Finset.mem_image, Finset.mem_product, _root_.List.mem_toFinset, Prod.exists]
  constructor
  · rintro ⟨B, C, ⟨hB, hC⟩, rfl⟩
    exact ⟨hB, hC, rfl⟩
  · rintro ⟨hB, hC, hc⟩
    refine ⟨t.holBlocks, t.antiBlocks, ⟨hB, hC⟩, ?_⟩
    cases t
    simp only at hc ⊢
    rw [hc]

theorem faaTerms_coeff_pos {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) : 1 ≤ t.coeff := by
  obtain ⟨hB, hC, hcoeff⟩ := mem_faaTerms_iff.mp ht
  rw [hcoeff]
  exact Nat.mul_pos (_root_.List.count_pos_iff.mpr hB) (_root_.List.count_pos_iff.mpr hC)

theorem faaTerms_coeff_le {m n N : ℕ} {α₀ β₀ : Fin m → ℕ} (hN : midxAbs α₀ + midxAbs β₀ ≤ N)
    {t : FaaDiBrunoTerm m n} (ht : t ∈ faaTerms m n α₀ β₀) :
    t.coeff ≤ faaDiBrunoBound n N := by
  obtain ⟨_, _, hcoeff⟩ := mem_faaTerms_iff.mp ht
  rw [hcoeff]
  have h1 : (holBlockLists n (midxToList α₀)).count t.holBlocks ≤
      (holBlockLists n (midxToList α₀)).length := _root_.List.count_le_length
  have h2 : (holBlockLists n (midxToList β₀)).count t.antiBlocks ≤
      (holBlockLists n (midxToList β₀)).length := _root_.List.count_le_length
  have h3 := (holBlockLists_length_le n (midxToList α₀)).trans (by rw [midxToList_length])
  have h4 := (holBlockLists_length_le n (midxToList β₀)).trans (by rw [midxToList_length])
  have hbase1 : (n + midxAbs α₀) ^ midxAbs α₀ ≤ (n + N) ^ midxAbs α₀ :=
    Nat.pow_le_pow_left (by omega) _
  have hbase2 : (n + midxAbs β₀) ^ midxAbs β₀ ≤ (n + N) ^ midxAbs β₀ :=
    Nat.pow_le_pow_left (by omega) _
  calc (holBlockLists n (midxToList α₀)).count t.holBlocks *
        (holBlockLists n (midxToList β₀)).count t.antiBlocks
      ≤ (n + midxAbs α₀) ^ midxAbs α₀ * (n + midxAbs β₀) ^ midxAbs β₀ :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ ≤ (n + N) ^ midxAbs α₀ * (n + N) ^ midxAbs β₀ := Nat.mul_le_mul hbase1 hbase2
    _ = (n + N) ^ (midxAbs α₀ + midxAbs β₀) := (pow_add _ _ _).symm
    _ ≤ faaDiBrunoBound n N := by
        unfold faaDiBrunoBound
        rcases Nat.eq_zero_or_pos (midxAbs α₀ + midxAbs β₀) with h0 | hpos
        · rw [h0, pow_zero]
          simpa [faaDiBrunoBound] using one_le_faaDiBrunoBound n N
        · exact Nat.pow_le_pow_right (by omega) hN

theorem faaTerms_card_le {m n N : ℕ} {α₀ β₀ : Fin m → ℕ} (hN : midxAbs α₀ + midxAbs β₀ ≤ N) :
    (faaTerms m n α₀ β₀).card ≤ faaDiBrunoBound n N := by
  unfold faaTerms
  have hcard : (((holBlockLists n (midxToList α₀)).toFinset ×ˢ
        (holBlockLists n (midxToList β₀)).toFinset).image fun p =>
          (⟨(holBlockLists n (midxToList α₀)).count p.1 *
            (holBlockLists n (midxToList β₀)).count p.2, p.1, p.2⟩ : FaaDiBrunoTerm m n)).card ≤
      ((holBlockLists n (midxToList α₀)).toFinset ×ˢ
        (holBlockLists n (midxToList β₀)).toFinset).card := Finset.card_image_le
  have hprod : ((holBlockLists n (midxToList α₀)).toFinset ×ˢ
        (holBlockLists n (midxToList β₀)).toFinset).card =
      (holBlockLists n (midxToList α₀)).toFinset.card *
        (holBlockLists n (midxToList β₀)).toFinset.card := Finset.card_product _ _
  have h1 : (holBlockLists n (midxToList α₀)).toFinset.card ≤
      (holBlockLists n (midxToList α₀)).length := _root_.List.toFinset_card_le _
  have h2 : (holBlockLists n (midxToList β₀)).toFinset.card ≤
      (holBlockLists n (midxToList β₀)).length := _root_.List.toFinset_card_le _
  have h3 := (holBlockLists_length_le n (midxToList α₀)).trans (by rw [midxToList_length])
  have h4 := (holBlockLists_length_le n (midxToList β₀)).trans (by rw [midxToList_length])
  have hbase1 : (n + midxAbs α₀) ^ midxAbs α₀ ≤ (n + N) ^ midxAbs α₀ :=
    Nat.pow_le_pow_left (by omega) _
  have hbase2 : (n + midxAbs β₀) ^ midxAbs β₀ ≤ (n + N) ^ midxAbs β₀ :=
    Nat.pow_le_pow_left (by omega) _
  calc _ ≤ (n + midxAbs α₀) ^ midxAbs α₀ * (n + midxAbs β₀) ^ midxAbs β₀ :=
        hcard.trans (hprod.symm ▸ Nat.mul_le_mul (h1.trans h3) (h2.trans h4))
    _ ≤ (n + N) ^ midxAbs α₀ * (n + N) ^ midxAbs β₀ := Nat.mul_le_mul hbase1 hbase2
    _ = (n + N) ^ (midxAbs α₀ + midxAbs β₀) := (pow_add _ _ _).symm
    _ ≤ faaDiBrunoBound n N := by
        unfold faaDiBrunoBound
        rcases Nat.eq_zero_or_pos (midxAbs α₀ + midxAbs β₀) with h0 | hpos
        · rw [h0, pow_zero]
          simpa [faaDiBrunoBound] using one_le_faaDiBrunoBound n N
        · exact Nat.pow_le_pow_right (by omega) hN

theorem faaTerms_holBlocks_nonempty {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) : ∀ b ∈ t.holBlocks, b.1 ≠ 0 :=
  mem_holBlockLists_nonempty n (mem_faaTerms_iff.mp ht).1

theorem faaTerms_antiBlocks_nonempty {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) : ∀ c ∈ t.antiBlocks, c.1 ≠ 0 :=
  mem_holBlockLists_nonempty n (mem_faaTerms_iff.mp ht).2.1

theorem faaTerms_holBlocks_sum {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) : (t.holBlocks.map Prod.fst).sum = α₀ := by
  rw [mem_holBlockLists_sum n (mem_faaTerms_iff.mp ht).1, midxToList_sum_single]

theorem faaTerms_antiBlocks_sum {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) : (t.antiBlocks.map Prod.fst).sum = β₀ := by
  rw [mem_holBlockLists_sum n (mem_faaTerms_iff.mp ht).2.1, midxToList_sum_single]

theorem faaTerms_midxAbs_α {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) :
    midxAbs t.α ≤ midxAbs α₀ ∧ (α₀ ≠ 0 → 1 ≤ midxAbs t.α) := by
  have hB := (mem_faaTerms_iff.mp ht).1
  rw [t.midxAbs_α]
  refine ⟨(mem_holBlockLists_length_le n hB).trans (by rw [midxToList_length]), fun hne => ?_⟩
  exact mem_holBlockLists_length_pos n (mt midxToList_eq_nil_iff.mp hne) hB

theorem faaTerms_midxAbs_β {m n : ℕ} {α₀ β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ β₀) :
    midxAbs t.β ≤ midxAbs β₀ ∧ (β₀ ≠ 0 → 1 ≤ midxAbs t.β) := by
  have hC := (mem_faaTerms_iff.mp ht).2.1
  rw [t.midxAbs_β]
  refine ⟨(mem_holBlockLists_length_le n hC).trans (by rw [midxToList_length]), fun hne => ?_⟩
  exact mem_holBlockLists_length_pos n (mt midxToList_eq_nil_iff.mp hne) hC

theorem faaTerms_anti_zero {m n : ℕ} {α₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n α₀ 0) :
    t.antiBlocks = [] ∧ t.β = 0 := by
  have hC := (mem_faaTerms_iff.mp ht).2.1
  simp only [midxToList_zero, holBlockLists_nil, _root_.List.mem_singleton] at hC
  refine ⟨hC, ?_⟩
  simp [FaaDiBrunoTerm.β, hC]

theorem faaTerms_hol_zero {m n : ℕ} {β₀ : Fin m → ℕ} {t : FaaDiBrunoTerm m n}
    (ht : t ∈ faaTerms m n 0 β₀) :
    t.holBlocks = [] ∧ t.α = 0 := by
  have hB := (mem_faaTerms_iff.mp ht).1
  simp only [midxToList_zero, holBlockLists_nil, _root_.List.mem_singleton] at hB
  refine ⟨hB, ?_⟩
  simp [FaaDiBrunoTerm.α, hB]

/-- Main `C^N(U)` holomorphic Faà di Bruno formula on open sets `V ⊆ ℂᵐ`, `U ⊆ ℂⁿ`, at an
arbitrary base point `w ∈ V`. -/
theorem faaDiBruno_formula {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {N : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ (N : ℕ) f U)
    {α₀ β₀ : Fin m → ℕ} (hord : midxAbs α₀ + midxAbs β₀ ≤ N)
    {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ β₀,
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w := by
  have hf_ord : ContDiffOn ℝ (midxAbs α₀ + midxAbs β₀ : ℕ) f U :=
    hf.of_le (by exact_mod_cast hord)
  rw [wirt_comp_holomorphic_raw hV hU hK hMaps α₀ β₀ hf_ord hw]
  let L₁ := holBlockLists n (midxToList α₀)
  let L₂ := holBlockLists n (midxToList β₀)
  have hstep1 : (L₁.map fun B => (L₂.map fun C =>
        wirt (labelMidx B) (labelMidx C) f (K w) * prodK K B w * antiProdK K C w).sum).sum =
      ∑ B ∈ L₁.toFinset, ∑ C ∈ L₂.toFinset,
        ((L₁.count B * L₂.count C : ℕ) : ℂ) *
          wirt (labelMidx B) (labelMidx C) f (K w) * prodK K B w * antiProdK K C w := by
    rw [list_map_sum_eq_toFinset_count L₁]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [list_map_sum_eq_toFinset_count L₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    push_cast
    ring
  rw [hstep1, ← Finset.sum_product']
  unfold faaTerms
  rw [Finset.sum_image (faaTerms_image_injOn m n α₀ β₀)]
  rfl

/-- Holomorphic-`f` specialization of `faaDiBruno_formula`: when `β₀ = 0`, only holomorphic
derivatives of `f` and `K` appear (`t.β = 0`, `t.antiBlocks = []`, `t.antiProd K w = 1`). -/
theorem faaDiBruno_holomorphic_formula {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f U)
    (α₀ : Fin m → ℕ) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ 0 (f ∘ K) w =
      ∑ t ∈ faaTerms m n α₀ 0,
        (t.coeff : ℂ) * wirt t.α 0 f (K w) * t.holProd K w := by
  have hf_cd : ContDiffOn ℝ (midxAbs α₀ + midxAbs (0 : Fin m → ℕ) : ℕ) f U :=
    (hf.contDiffOn_real hU le_rfl).of_le (by simp)
  rw [faaDiBruno_formula hV hU hK hMaps hf_cd le_rfl hw]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨hanti, hβ⟩ := faaTerms_anti_zero ht
  simp [hβ, FaaDiBrunoTerm.antiProd, hanti]

/-- Holomorphic-`f` vanishing when `β₀ ≠ 0`. -/
theorem faaDiBruno_holomorphic_zero {m n : ℕ} {V : Set (Cn m)} {U : Set (Cn n)}
    (hV : IsOpen V) (hU : IsOpen U) {K : Cn m → Cn n}
    (hK : DifferentiableOn ℂ K V) (hMaps : Set.MapsTo K V U)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f U)
    (α₀ : Fin m → ℕ) {β₀ : Fin m → ℕ} (hβ : β₀ ≠ 0) {w : Cn m} (hw : w ∈ V) :
    wirt α₀ β₀ (f ∘ K) w = 0 := by
  have hf_cd : ContDiffOn ℝ (midxAbs α₀ + midxAbs β₀ : ℕ) f U :=
    (hf.contDiffOn_real hU le_rfl).of_le (by simp)
  rw [faaDiBruno_formula hV hU hK hMaps hf_cd le_rfl hw]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hβpos : 1 ≤ midxAbs t.β := (faaTerms_midxAbs_β ht).2 hβ
  have htβ : t.β ≠ 0 := fun h0 => by
    rw [h0, midxAbs_zero] at hβpos
    omega
  have hfz : wirt t.α t.β f (K w) = 0 := by
    have hev : wirt 0 t.β f =ᶠ[nhds (K w)] (0 : Cn n → ℂ) := by
      filter_upwards [hU.mem_nhds (hMaps hw)] with z hz
      exact wirt_zero_holomorphic hU hf htβ hz
    rw [wirt_split t.α t.β f, wirt_congr_of_eventuallyEq t.α 0 hev]
    have h0 := wirt_list_sum_on t.α 0 ([] : _root_.List Unit) (F := fun _ => 0)
      (k := (midxAbs t.α : ℕ)) (fun _ h => by simp at h) hU (by simp) (hMaps hw)
    simp only [_root_.List.map_nil, _root_.List.sum_nil] at h0
    exact h0
  simp [hfz]

/-- Weight comparison helper for `Thm73Q5` and `Transfer`: expresses `wt μ t.α t.β`
as a sum over `t.holBlocks` and `t.antiBlocks`. -/
theorem FaaDiBrunoTerm.wt_eq_sum_blocks {m n : ℕ} {α₀ β₀ : Fin m → ℕ}
    {t : FaaDiBrunoTerm m n} (_ht : t ∈ faaTerms m n α₀ β₀)
    (μ : Fin n → ℝ) :
    wt μ t.α t.β =
      (t.holBlocks.map fun b => μ b.2).sum + (t.antiBlocks.map fun c => μ c.2).sum := by
  unfold wt FaaDiBrunoTerm.α FaaDiBrunoTerm.β
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [wt_labelMidx μ t.holBlocks, wt_labelMidx μ t.antiBlocks]

/-- Expresses `wt μ α₀ β₀` as a sum over the blocks of `t ∈ faaTerms m n α₀ β₀`. -/
theorem wt_sum_blocks {m n : ℕ} (μ : Fin m → ℝ) {α₀ β₀ : Fin m → ℕ}
    {t : FaaDiBrunoTerm m n} (ht : t ∈ faaTerms m n α₀ β₀) :
    wt μ α₀ β₀ =
      (t.holBlocks.map fun b => wt μ b.1 0).sum +
        (t.antiBlocks.map fun c => wt μ c.1 0).sum := by
  have hsum_map : ∀ (L : _root_.List ((Fin m → ℕ) × Fin n)),
      (∑ i : Fin m, ((L.map Prod.fst).sum i : ℝ) * μ i) =
        (L.map fun b => ∑ i : Fin m, (b.1 i : ℝ) * μ i).sum := by
    intro L
    induction L with
    | nil => simp
    | cons b tail ih =>
      simp only [_root_.List.map_cons, _root_.List.sum_cons, Pi.add_apply, Nat.cast_add,
        add_mul, Finset.sum_add_distrib, ih]
  unfold wt
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 := faaTerms_holBlocks_sum ht
  have h2 := faaTerms_antiBlocks_sum ht
  have h1' : (∑ i : Fin m, (α₀ i : ℝ) * μ i) = (t.holBlocks.map fun b => wt μ b.1 0).sum := by
    rw [← h1, hsum_map]
    congr 1
    refine _root_.List.map_congr_left fun b _ => ?_
    simp [wt]
  have h2' : (∑ i : Fin m, (β₀ i : ℝ) * μ i) = (t.antiBlocks.map fun c => wt μ c.1 0).sum := by
    rw [← h2, hsum_map]
    congr 1
    refine _root_.List.map_congr_left fun c _ => ?_
    simp [wt]
  simp only [h1', h2']
  simp [wt]

/-- Single-block (`|t.α| = 1`) extraction when `α₀ ≠ 0` and `β₀ = 0` (used by `JetTriangular`
Step 9). -/
theorem faaTerms_filter_hol_length_one_sum {m n : ℕ} {α₀ : Fin m → ℕ} (hα : α₀ ≠ 0)
    (K : Cn m → Cn n) (f : Cn n → ℂ) (w : Cn m) :
    ∑ t ∈ (faaTerms m n α₀ 0).filter (fun t => decide (midxAbs t.α = 1)),
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w =
      ∑ k : Fin n, dz k f (K w) * wirt α₀ 0 (fun y => K y k) w := by
  let l := midxToList α₀
  have hl : l ≠ [] := mt midxToList_eq_nil_iff.mp hα
  have hfilter : (faaTerms m n α₀ 0).filter (fun t => decide (midxAbs t.α = 1)) =
      (Finset.univ : Finset (Fin n)).image fun k => ⟨1, [(α₀, k)], []⟩ := by
    ext t
    simp only [Finset.mem_filter, mem_faaTerms_iff, midxToList_zero, holBlockLists_nil,
      _root_.List.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hB, hanti, hcoeff⟩, hlen⟩
      rw [t.midxAbs_α] at hlen
      have hmem : t.holBlocks ∈ (holBlockLists n l).filter (fun B => decide (B.length = 1)) :=
        _root_.List.mem_filter.mpr ⟨hB, decide_eq_true hlen⟩
      rw [holBlockLists_filter_length_one n l hl] at hmem
      simp only [_root_.List.mem_map, _root_.List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨k, hk⟩
      rw [midxToList_sum_single] at hk
      refine ⟨k, ?_⟩
      have hcnt1 : (holBlockLists n l).count [(α₀, k)] = 1 := by
        have h := holBlockLists_count_singleton n hl k
        rwa [midxToList_sum_single] at h
      cases t
      simp only at hk hanti hcoeff
      subst hk; subst hanti
      change _ = (holBlockLists n l).count [(α₀, k)] * ([[]] : _root_.List _).count [] at hcoeff
      rw [hcnt1] at hcoeff
      simp at hcoeff
      subst hcoeff
      rfl
    · rintro ⟨k, rfl⟩
      have hmem : [(α₀, k)] ∈ (holBlockLists n l).filter (fun B => decide (B.length = 1)) := by
        rw [holBlockLists_filter_length_one n l hl]
        refine _root_.List.mem_map.mpr ⟨k, _root_.List.mem_finRange k, ?_⟩
        rw [midxToList_sum_single]
      have hB : [(α₀, k)] ∈ holBlockLists n l := (_root_.List.mem_filter.mp hmem).1
      have hcnt1 : (holBlockLists n l).count [(α₀, k)] = 1 := by
        have h := holBlockLists_count_singleton n hl k
        rwa [midxToList_sum_single] at h
      refine ⟨⟨hB, rfl, ?_⟩, ?_⟩
      · change 1 = (holBlockLists n l).count [(α₀, k)] * ([[]] : _root_.List _).count []
        rw [hcnt1]
        simp
      · simp [FaaDiBrunoTerm.α, labelMidx, midxAbs_single_nat]
  rw [hfilter, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [FaaDiBrunoTerm.α, FaaDiBrunoTerm.β, FaaDiBrunoTerm.holProd,
      FaaDiBrunoTerm.antiProd, labelMidx, _root_.List.map_cons, _root_.List.map_nil,
      _root_.List.sum_cons, _root_.List.sum_nil, add_zero, prodK_cons, prodK_nil, mul_one,
      antiProdK_nil, Nat.cast_one, one_mul, wirt_single_left]
  · intro k₁ _ k₂ _ hk
    have h1 := congrArg FaaDiBrunoTerm.holBlocks hk
    simp only [_root_.List.cons.injEq, Prod.mk.injEq, and_true] at h1
    exact h1.2

/-- Single-block (`|t.α| = 1`) extraction when `α₀ ≠ 0` and `β₀ = Pi.single j 1` (used by
`JetTriangular` Step 12). -/
theorem faaTerms_filter_hol_length_one_unit_anti_sum {m n : ℕ} {α₀ : Fin m → ℕ} (hα : α₀ ≠ 0)
    (j : Fin m) (K : Cn m → Cn n) (f : Cn n → ℂ) (w : Cn m) :
    ∑ t ∈ (faaTerms m n α₀ (Pi.single j 1)).filter (fun t => decide (midxAbs t.α = 1)),
        (t.coeff : ℂ) * wirt t.α t.β f (K w) * t.holProd K w * t.antiProd K w =
      ∑ k : Fin n, ∑ k' : Fin n,
        dz k (dzbar k' f) (K w) * wirt α₀ 0 (fun y => K y k) w *
          conj (dz j (fun y => K y k') w) := by
  let l := midxToList α₀
  have hl : l ≠ [] := mt midxToList_eq_nil_iff.mp hα
  let lj := midxToList (Pi.single j 1 : Fin m → ℕ)
  have hlj : lj ≠ [] := by
    intro h0
    have hlen := midxToList_length (Pi.single j 1 : Fin m → ℕ)
    rw [show midxToList (Pi.single j 1 : Fin m → ℕ) = lj from rfl, h0, _root_.List.length_nil,
      midxAbs_single_nat] at hlen
    exact one_ne_zero hlen.symm
  have hanti_mem : ∀ C, C ∈ holBlockLists n lj ↔ ∃ k' : Fin n, C = [(Pi.single j 1, k')] := by
    intro C
    have hlen_le : ∀ C ∈ holBlockLists n lj, C.length ≤ 1 := fun C hC => by
      have h := mem_holBlockLists_length_le n hC
      rwa [show lj.length = 1 from by rw [midxToList_length, midxAbs_single_nat]] at h
    have hlen_pos : ∀ C ∈ holBlockLists n lj, 1 ≤ C.length := fun C hC =>
      mem_holBlockLists_length_pos n hlj hC
    constructor
    · intro hC
      have hlen1 : C.length = 1 := le_antisymm (hlen_le C hC) (hlen_pos C hC)
      have hmem : C ∈ (holBlockLists n lj).filter (fun C => decide (C.length = 1)) :=
        _root_.List.mem_filter.mpr ⟨hC, decide_eq_true hlen1⟩
      rw [holBlockLists_filter_length_one n lj hlj] at hmem
      simp only [_root_.List.mem_map, _root_.List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨k', hk'⟩
      rw [midxToList_sum_single] at hk'
      exact ⟨k', hk'.symm⟩
    · rintro ⟨k', rfl⟩
      have hmem : [(Pi.single j 1, k')] ∈
          (holBlockLists n lj).filter (fun C => decide (C.length = 1)) := by
        rw [holBlockLists_filter_length_one n lj hlj]
        refine _root_.List.mem_map.mpr ⟨k', _root_.List.mem_finRange k', ?_⟩
        rw [midxToList_sum_single]
      exact (_root_.List.mem_filter.mp hmem).1
  have hfilter :
      (faaTerms m n α₀ (Pi.single j 1)).filter (fun t => decide (midxAbs t.α = 1)) =
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image
          fun p => ⟨1, [(α₀, p.1)], [(Pi.single j 1, p.2)]⟩ := by
    ext t
    simp only [Finset.mem_filter, mem_faaTerms_iff, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨⟨hB, hC_mem, hcoeff⟩, hlen⟩
      obtain ⟨k', hC⟩ := (hanti_mem t.antiBlocks).mp hC_mem
      rw [t.midxAbs_α] at hlen
      have hmem : t.holBlocks ∈ (holBlockLists n l).filter (fun B => decide (B.length = 1)) :=
        _root_.List.mem_filter.mpr ⟨hB, decide_eq_true hlen⟩
      rw [holBlockLists_filter_length_one n l hl] at hmem
      simp only [_root_.List.mem_map, _root_.List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨k, hk⟩
      rw [midxToList_sum_single] at hk
      refine ⟨k, k', ?_⟩
      have hcnt1 : (holBlockLists n l).count [(α₀, k)] = 1 := by
        have h := holBlockLists_count_singleton n hl k
        rwa [midxToList_sum_single] at h
      have hcnt2 : (holBlockLists n lj).count [(Pi.single j 1, k')] = 1 := by
        have h := holBlockLists_count_singleton n hlj k'
        rwa [midxToList_sum_single] at h
      cases t
      simp only at hk hC hcoeff
      subst hk; subst hC
      change _ = (holBlockLists n l).count [(α₀, k)] * (holBlockLists n lj).count [(Pi.single j 1, k')] at hcoeff
      rw [hcnt1, hcnt2, mul_one] at hcoeff
      subst hcoeff
      rfl
    · rintro ⟨k, k', rfl⟩
      have hmem : [(α₀, k)] ∈ (holBlockLists n l).filter (fun B => decide (B.length = 1)) := by
        rw [holBlockLists_filter_length_one n l hl]
        refine _root_.List.mem_map.mpr ⟨k, _root_.List.mem_finRange k, ?_⟩
        rw [midxToList_sum_single]
      have hB : [(α₀, k)] ∈ holBlockLists n l := (_root_.List.mem_filter.mp hmem).1
      have hC : [(Pi.single j 1, k')] ∈ holBlockLists n lj := (hanti_mem _).mpr ⟨k', rfl⟩
      have hcnt1 : (holBlockLists n l).count [(α₀, k)] = 1 := by
        have h := holBlockLists_count_singleton n hl k
        rwa [midxToList_sum_single] at h
      have hcnt2 : (holBlockLists n lj).count [(Pi.single j 1, k')] = 1 := by
        have h := holBlockLists_count_singleton n hlj k'
        rwa [midxToList_sum_single] at h
      refine ⟨⟨hB, hC, ?_⟩, ?_⟩
      · change 1 = (holBlockLists n l).count [(α₀, k)] * (holBlockLists n lj).count [(Pi.single j 1, k')]
        rw [hcnt1, hcnt2, mul_one]
      · simp [FaaDiBrunoTerm.α, labelMidx, midxAbs_single_nat]
  rw [hfilter, Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have hwirt : wirt (Pi.single k 1) (Pi.single k' 1) f (K w) = dz k (dzbar k' f) (K w) := by
      rw [wirt_split (Pi.single k 1) (Pi.single k' 1) f, wirt_single_left, wirt_single_right]
    simp only [FaaDiBrunoTerm.α, FaaDiBrunoTerm.β, FaaDiBrunoTerm.holProd,
      FaaDiBrunoTerm.antiProd, labelMidx, _root_.List.map_cons, _root_.List.map_nil,
      _root_.List.sum_cons, _root_.List.sum_nil, add_zero, prodK_cons, prodK_nil, mul_one,
      antiProdK_cons, antiProdK_nil, Nat.cast_one, one_mul, wirt_single_left, hwirt]
  · intro p₁ _ p₂ _ hp
    have h1 := congrArg FaaDiBrunoTerm.holBlocks hp
    have h2 := congrArg FaaDiBrunoTerm.antiBlocks hp
    simp only [_root_.List.cons.injEq, Prod.mk.injEq, and_true] at h1 h2
    exact Prod.ext h1.2 h2.2

end GroupedTerms

end Catlin.Standard.Holomorphic

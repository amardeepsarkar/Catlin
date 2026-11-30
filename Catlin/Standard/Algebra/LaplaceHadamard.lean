import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Forms

/-!
# Laplace Expansion Along Complementary Minors and Hadamard's Inequality

Reusable linear-algebra infrastructure for `found:laplace-hadamard` (Horn–Johnson, *Matrix Analysis*,
2nd ed., §0.8.9 and Theorem 7.8.1) in `Catlin.Standard.Algebra` (with zero `Catlin.Cited` imports):

1. **Complementary multi-indices and head/tail coordinate embeddings:**
   `complOfAdd`, `complMultiIdx`, `complMultiIdxOfLe`, `complMultiIdxEquiv`, `headCol`, `tailCol`,
   `headMultiIdx`, and `tailMultiIdx`.
2. **Shuffle permutations and deterministic Laplace signs:**
   `splitIndexEquiv`, `splitPerm`, `sign_splitPerm_eq_pow_sub`, and the symmetric power-of-`(-1)`
   formula `sign_splitPerm_mul_eq_pow_sum` (`(-1) ^ ((∑ i ∈ I, i) + (∑ j ∈ J, j))`, invariant under
   0-based vs. 1-based indexing since `|I| = |J|`).
3. **General Laplace expansion along complementary minors (Horn–Johnson §0.8.9):**
   `det_laplace_of_add`, `det_laplace_compl` (arbitrary column multi-index `J`),
   `det_laplace_row_compl` (arbitrary row multi-index `I`), `det_laplace_head_tail` (canonical
   `J = {0, …, n - q - 1}`), and `det_laplace_head_tail_by_tailRows` (reindexed over `q`-element
   row subsets `K : MultiIdx n q`), valid over any commutative ring `R` and for all `0 ≤ q ≤ n`.
4. **Hadamard's determinant inequality (Horn–Johnson Thm. 7.8.1) and minor/column lower bounds:**
   `hadamard_col_fintype`, `hadamard_row_fintype`, `hadamard_col`, `hadamard_row`,
   `hadamard_col_real`, entrywise Hadamard bound `norm_det_le_rpow_mul_pow`, column-norm lower
   bounds `colNorm_ge_of_norm_det_ge` and `colNorm_ge_of_scaled_entry_le` (for `c87:err:W7b-p180`),
   and complementary minor extraction `exists_compl_minor_norm_ge`, `exists_tail_minor_norm_ge`, and
   `exists_scaled_tail_minor_norm_ge` (for `c87:aux:W7b-tail-disc`).
-/

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin

namespace Catlin.Standard.Algebra

/-! ### 1. Complementary multi-indices and head/tail coordinate embeddings -/

/-- Complement of `I : MultiIdx n p` as a `MultiIdx n q` when `p + q = n`. -/
def complOfAdd {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) : MultiIdx n q :=
  ⟨I.1ᶜ, by rw [MultiIdx.card_compl]; omega⟩

@[simp] theorem coe_complOfAdd {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) :
    (complOfAdd hpq I).1 = I.1ᶜ := rfl

@[simp] theorem mem_complOfAdd {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) (x : Fin n) :
    x ∈ (complOfAdd hpq I).1 ↔ x ∉ I.1 :=
  Finset.mem_compl

@[simp] theorem complOfAdd_complOfAdd {n p q : ℕ} (hpq : p + q = n)
    (hqp : q + p = n := by omega) (I : MultiIdx n p) :
    complOfAdd hqp (complOfAdd hpq I) = I := by
  apply MultiIdx.ext
  exact compl_compl I.1

/-- Involution equivalence `I ↦ Iᶜ` between `MultiIdx n p` and `MultiIdx n q` when `p + q = n`. -/
def complMultiIdxEquiv {n p q : ℕ} (hpq : p + q = n) : MultiIdx n p ≃ MultiIdx n q where
  toFun := complOfAdd hpq
  invFun := complOfAdd (by omega)
  left_inv I := complOfAdd_complOfAdd hpq (by omega) I
  right_inv K := complOfAdd_complOfAdd (by omega) hpq K

/-- Complement of `I : MultiIdx n p` as a `MultiIdx n (n - p)`. -/
def complMultiIdx {n p : ℕ} (I : MultiIdx n p) : MultiIdx n (n - p) :=
  ⟨I.1ᶜ, MultiIdx.card_compl I⟩

/-- Complement of `I : MultiIdx n (n - q)` as a `MultiIdx n q` when `q ≤ n`. -/
def complMultiIdxOfLe {n q : ℕ} (hq : q ≤ n) (I : MultiIdx n (n - q)) : MultiIdx n q :=
  complOfAdd (Nat.sub_add_cancel hq) I

@[simp] theorem coe_complMultiIdxOfLe {n q : ℕ} (hq : q ≤ n) (I : MultiIdx n (n - q)) :
    (complMultiIdxOfLe hq I).1 = I.1ᶜ := rfl

/-- Embedding of the first `n - q` indices `0, …, n - q - 1` into `Fin n` (`J = {1, …, n - q}`). -/
def headCol {n q : ℕ} (_hq : q ≤ n) : Fin (n - q) → Fin n :=
  Fin.castLE (Nat.sub_le n q)

/-- Embedding of the last `q` indices `n - q, …, n - 1` into `Fin n` (`Jᶜ = {n - q + 1, …, n}`). -/
def tailCol {n q : ℕ} (hq : q ≤ n) : Fin q → Fin n :=
  fun j => ⟨n - q + j.val, by omega⟩

@[simp] theorem headCol_val {n q : ℕ} (hq : q ≤ n) (j : Fin (n - q)) :
    (headCol hq j).val = j.val := rfl

@[simp] theorem tailCol_val {n q : ℕ} (hq : q ≤ n) (j : Fin q) :
    (tailCol hq j).val = n - q + j.val := rfl

theorem strictMono_headCol {n q : ℕ} (hq : q ≤ n) : StrictMono (headCol hq) :=
  fun _ _ h => h

theorem strictMono_tailCol {n q : ℕ} (hq : q ≤ n) : StrictMono (tailCol hq) := by
  intro i j hij
  change n - q + i.val < n - q + j.val
  omega

/-- The `MultiIdx n (n - q)` of the first `n - q` coordinates `{0, …, n - q - 1}`. -/
def headMultiIdx {n q : ℕ} (hq : q ≤ n) : MultiIdx n (n - q) :=
  MultiIdx.ofTuple (strictMono_headCol hq).injective

/-- The `MultiIdx n q` of the last `q` coordinates `{n - q, …, n - 1}`. -/
def tailMultiIdx {n q : ℕ} (hq : q ≤ n) : MultiIdx n q :=
  MultiIdx.ofTuple (strictMono_tailCol hq).injective

@[simp] theorem toTuple_headMultiIdx {n q : ℕ} (hq : q ≤ n) :
    (headMultiIdx hq).toTuple = headCol hq :=
  MultiIdx.toTuple_ofTuple_of_strictMono (strictMono_headCol hq)

@[simp] theorem toTuple_tailMultiIdx {n q : ℕ} (hq : q ≤ n) :
    (tailMultiIdx hq).toTuple = tailCol hq :=
  MultiIdx.toTuple_ofTuple_of_strictMono (strictMono_tailCol hq)

@[simp] theorem mem_headMultiIdx {n q : ℕ} (hq : q ≤ n) (x : Fin n) :
    x ∈ (headMultiIdx hq).1 ↔ x.val < n - q := by
  rw [headMultiIdx, MultiIdx.mem_ofTuple]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩

@[simp] theorem mem_tailMultiIdx {n q : ℕ} (hq : q ≤ n) (x : Fin n) :
    x ∈ (tailMultiIdx hq).1 ↔ n - q ≤ x.val := by
  rw [tailMultiIdx, MultiIdx.mem_ofTuple]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro hx
    exact ⟨⟨x.val - (n - q), by omega⟩, Fin.ext (by simp; omega)⟩

@[simp] theorem complMultiIdxOfLe_headMultiIdx {n q : ℕ} (hq : q ≤ n) :
    complMultiIdxOfLe hq (headMultiIdx hq) = tailMultiIdx hq := by
  apply MultiIdx.ext
  ext x
  simp only [coe_complMultiIdxOfLe, Finset.mem_compl, mem_headMultiIdx, mem_tailMultiIdx, not_lt]

/-! ### 2. Shuffle permutations and deterministic Laplace signs -/

/-- Canonical index splitting `Fin p ⊕ Fin q ≃ Fin n` when `p + q = n`. -/
def splitIndexEquiv {n p q : ℕ} (hpq : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hpq)

@[simp] theorem splitIndexEquiv_inl_val {n p q : ℕ} (hpq : p + q = n) (a : Fin p) :
    (splitIndexEquiv hpq (Sum.inl a)).val = a.val := rfl

@[simp] theorem splitIndexEquiv_inr_val {n p q : ℕ} (hpq : p + q = n) (b : Fin q) :
    (splitIndexEquiv hpq (Sum.inr b)).val = p + b.val := rfl

theorem splitIndexEquiv_inl_lt_inr {n p q : ℕ} (hpq : p + q = n) (a : Fin p) (b : Fin q) :
    splitIndexEquiv hpq (Sum.inl a) < splitIndexEquiv hpq (Sum.inr b) := by
  change a.val < p + b.val
  omega

@[simp] theorem splitIndexEquiv_inl_lt_inl {n p q : ℕ} (hpq : p + q = n) (a₁ a₂ : Fin p) :
    splitIndexEquiv hpq (Sum.inl a₁) < splitIndexEquiv hpq (Sum.inl a₂) ↔ a₁ < a₂ :=
  Iff.rfl

@[simp] theorem splitIndexEquiv_inr_lt_inr {n p q : ℕ} (hpq : p + q = n) (b₁ b₂ : Fin q) :
    splitIndexEquiv hpq (Sum.inr b₁) < splitIndexEquiv hpq (Sum.inr b₂) ↔ b₁ < b₂ := by
  change p + b₁.val < p + b₂.val ↔ b₁.val < b₂.val
  omega

private theorem injective_elim_toTuple_compl {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) :
    Function.Injective (Sum.elim I.toTuple (complOfAdd hpq I).toTuple) := by
  intro x y hxy
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ => exact congrArg Sum.inl (I.injective_toTuple hxy)
    | inr b₂ =>
      exfalso
      have h1 : I.toTuple a₁ ∈ I.1 := I.toTuple_mem a₁
      have h2 : (complOfAdd hpq I).toTuple b₂ ∉ I.1 :=
        (mem_complOfAdd hpq I _).mp ((complOfAdd hpq I).toTuple_mem b₂)
      change I.toTuple a₁ = (complOfAdd hpq I).toTuple b₂ at hxy
      rw [hxy] at h1
      exact h2 h1
  | inr b₁ =>
    cases y with
    | inl a₂ =>
      exfalso
      have h1 : I.toTuple a₂ ∈ I.1 := I.toTuple_mem a₂
      have h2 : (complOfAdd hpq I).toTuple b₁ ∉ I.1 :=
        (mem_complOfAdd hpq I _).mp ((complOfAdd hpq I).toTuple_mem b₁)
      change (complOfAdd hpq I).toTuple b₁ = I.toTuple a₂ at hxy
      rw [← hxy] at h1
      exact h2 h1
    | inr b₂ => exact congrArg Sum.inr ((complOfAdd hpq I).injective_toTuple hxy)

/-- The `(p, q)`-unshuffle permutation sending the first `p` positions to `I.toTuple` and the last
`q` positions to `(complOfAdd hpq I).toTuple` in increasing order. -/
noncomputable def splitPerm {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n :=
    Sum.elim I.toTuple (complOfAdd hpq I).toTuple ∘ (splitIndexEquiv hpq).symm
  have hinj : Function.Injective f :=
    (injective_elim_toTuple_compl hpq I).comp (splitIndexEquiv hpq).symm.injective
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

@[simp] theorem splitPerm_inl {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) (a : Fin p) :
    splitPerm hpq I (splitIndexEquiv hpq (Sum.inl a)) = I.toTuple a := by
  change (Sum.elim I.toTuple (complOfAdd hpq I).toTuple)
    ((splitIndexEquiv hpq).symm (splitIndexEquiv hpq (Sum.inl a))) = I.toTuple a
  simp

@[simp] theorem splitPerm_inr {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) (b : Fin q) :
    splitPerm hpq I (splitIndexEquiv hpq (Sum.inr b)) = (complOfAdd hpq I).toTuple b := by
  change (Sum.elim I.toTuple (complOfAdd hpq I).toTuple)
    ((splitIndexEquiv hpq).symm (splitIndexEquiv hpq (Sum.inr b))) = (complOfAdd hpq I).toTuple b
  simp

/-- Sum of coordinate values in `I.1` equals the sum along `I.toTuple`. -/
theorem sum_toTuple_val {n p : ℕ} (I : MultiIdx n p) :
    (∑ a : Fin p, (I.toTuple a).val) = ∑ x ∈ I.1, x.val := by
  refine Finset.sum_bij (fun a _ => I.toTuple a) (fun a _ => I.toTuple_mem a)
    (fun a₁ _ a₂ _ h => I.injective_toTuple h)
    (fun x hx => ?_) (fun _ _ => rfl)
  obtain ⟨a, rfl⟩ := (I.mem_iff_exists_toTuple x).mp hx
  exact ⟨a, Finset.mem_univ a, rfl⟩

/-- For each `a : Fin p`, the number of elements of `Iᶜ` strictly below `I.toTuple a` is
`(I.toTuple a).val - a.val`. -/
theorem card_compl_lt_toTuple {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) (a : Fin p) :
    ((Finset.univ : Finset (Fin q)).filter
      (fun b => (complOfAdd hpq I).toTuple b < I.toTuple a)).card =
      (I.toTuple a).val - a.val := by
  set x := I.toTuple a
  have hcard_I : (I.1 ∩ Finset.Iio x).card = a.val := by
    have hbij : (Finset.Iio a).card = (I.1 ∩ Finset.Iio x).card := by
      refine Finset.card_bij (fun r _ => I.toTuple r)
        (fun r hr => Finset.mem_inter.mpr
          ⟨I.toTuple_mem r, Finset.mem_Iio.mpr (I.strictMono_toTuple (Finset.mem_Iio.mp hr))⟩)
        (fun r₁ _ r₂ _ h => I.injective_toTuple h)
        (fun y hy => ?_)
      rcases Finset.mem_inter.mp hy with ⟨hyI, hyx⟩
      obtain ⟨r, rfl⟩ := (I.mem_iff_exists_toTuple y).mp hyI
      refine ⟨r, Finset.mem_Iio.mpr ?_, rfl⟩
      exact I.strictMono_toTuple.lt_iff_lt.mp (Finset.mem_Iio.mp hyx)
    rw [← hbij, Fin.card_Iio]
  have hcard_Ic : ((Finset.univ : Finset (Fin q)).filter
      (fun b => (complOfAdd hpq I).toTuple b < x)).card = (I.1ᶜ ∩ Finset.Iio x).card := by
    refine Finset.card_bij (fun b _ => (complOfAdd hpq I).toTuple b)
      (fun b hb => Finset.mem_inter.mpr
        ⟨(complOfAdd hpq I).toTuple_mem b, Finset.mem_Iio.mpr (Finset.mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ h => (complOfAdd hpq I).injective_toTuple h)
      (fun y hy => ?_)
    rcases Finset.mem_inter.mp hy with ⟨hyIc, hyx⟩
    obtain ⟨b, rfl⟩ := ((complOfAdd hpq I).mem_iff_exists_toTuple y).mp hyIc
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.mem_Iio.mp hyx⟩, rfl⟩
  have hunion : (I.1 ∩ Finset.Iio x) ∪ (I.1ᶜ ∩ Finset.Iio x) = Finset.Iio x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hdisj : Disjoint (I.1 ∩ Finset.Iio x) (I.1ᶜ ∩ Finset.Iio x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hy2).1) (Finset.mem_inter.mp hy1).1
  have hsum : (I.1 ∩ Finset.Iio x).card + (I.1ᶜ ∩ Finset.Iio x).card = x.val := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iio]
  rw [hcard_Ic]
  omega

/-- Inversion sign formula for `splitPerm hpq I`:
`(splitPerm hpq I).sign = (-1) ^ ∑ a : Fin p, ((I.toTuple a).val - a.val)`. -/
theorem sign_splitPerm_eq_pow_sub {n p q : ℕ} (hpq : p + q = n) (I : MultiIdx n p) :
    Equiv.Perm.sign (splitPerm hpq I) =
      (-1 : ℤˣ) ^ (∑ a : Fin p, ((I.toTuple a).val - a.val)) := by
  let σ := splitPerm hpq I
  let e := splitIndexEquiv hpq
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        ∏ j : Fin n, (if i < j then (if σ i < σ j then (1 : ℤˣ) else -1) else 1) := by
    intro i
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp
  refine (Finset.prod_congr rfl fun i _ => hinner i).trans ?_
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_sum_type]
  have hinr : (∏ b : Fin q, ∏ j : Fin n,
      (if e (Sum.inr b) < j then (if σ (e (Sum.inr b)) < σ j then (1 : ℤˣ) else -1) else 1)) = 1 := by
    refine Finset.prod_eq_one fun b _ => ?_
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    have h1 : (∏ a : Fin p,
        (if e (Sum.inr b) < e (Sum.inl a) then
          (if σ (e (Sum.inr b)) < σ (e (Sum.inl a)) then (1 : ℤˣ) else -1) else 1)) = 1 := by
      refine Finset.prod_eq_one fun a _ => ?_
      have hnot : ¬ (e (Sum.inr b) < e (Sum.inl a)) := not_lt_of_ge (splitIndexEquiv_inl_lt_inr hpq a b).le
      simp only [hnot, ↓reduceIte]
    have h2 : (∏ b' : Fin q,
        (if e (Sum.inr b) < e (Sum.inr b') then
          (if σ (e (Sum.inr b)) < σ (e (Sum.inr b')) then (1 : ℤˣ) else -1) else 1)) = 1 := by
      refine Finset.prod_eq_one fun b' _ => ?_
      by_cases hbb : b < b'
      · have he : e (Sum.inr b) < e (Sum.inr b') := (splitIndexEquiv_inr_lt_inr hpq b b').mpr hbb
        have hσ : σ (e (Sum.inr b)) < σ (e (Sum.inr b')) := by
          simp only [σ, e, splitPerm_inr]
          exact (complOfAdd hpq I).strictMono_toTuple hbb
        simp only [he, hσ, ↓reduceIte]
      · have he : ¬ (e (Sum.inr b) < e (Sum.inr b')) := by
          rwa [splitIndexEquiv_inr_lt_inr]
        simp only [he, ↓reduceIte]
    rw [h1, h2, mul_one]
  rw [hinr, mul_one]
  have hinl : ∀ a : Fin p,
      (∏ j : Fin n,
        (if e (Sum.inl a) < j then (if σ (e (Sum.inl a)) < σ j then (1 : ℤˣ) else -1) else 1)) =
        (-1 : ℤˣ) ^ ((I.toTuple a).val - a.val) := by
    intro a
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    have h1 : (∏ a' : Fin p,
        (if e (Sum.inl a) < e (Sum.inl a') then
          (if σ (e (Sum.inl a)) < σ (e (Sum.inl a')) then (1 : ℤˣ) else -1) else 1)) = 1 := by
      refine Finset.prod_eq_one fun a' _ => ?_
      by_cases haa : a < a'
      · have he : e (Sum.inl a) < e (Sum.inl a') := haa
        have hσ : σ (e (Sum.inl a)) < σ (e (Sum.inl a')) := by
          simp only [σ, e, splitPerm_inl]
          exact I.strictMono_toTuple haa
        simp only [he, hσ, ↓reduceIte]
      · have he : ¬ (e (Sum.inl a) < e (Sum.inl a')) := haa
        simp only [he, ↓reduceIte]
    rw [h1, one_mul]
    have h2 : (∏ b : Fin q,
        (if e (Sum.inl a) < e (Sum.inr b) then
          (if σ (e (Sum.inl a)) < σ (e (Sum.inr b)) then (1 : ℤˣ) else -1) else 1)) =
        ∏ b : Fin q, (if (complOfAdd hpq I).toTuple b < I.toTuple a then (-1 : ℤˣ) else 1) := by
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [splitIndexEquiv_inl_lt_inr hpq a b, ↓reduceIte, σ, e, splitPerm_inl, splitPerm_inr]
      have hne : I.toTuple a ≠ (complOfAdd hpq I).toTuple b := by
        intro h
        have h1' := I.toTuple_mem a
        have h2' := (mem_complOfAdd hpq I _).mp ((complOfAdd hpq I).toTuple_mem b)
        exact h2' (h ▸ h1')
      rcases lt_trichotomy (I.toTuple a) ((complOfAdd hpq I).toTuple b) with hlt | heq | hgt
      · simp only [hlt, not_lt_of_ge hlt.le, ↓reduceIte]
      · exact absurd heq hne
      · simp only [not_lt_of_ge hgt.le, hgt, ↓reduceIte]
    rw [h2, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      card_compl_lt_toTuple hpq I a]
  simp_rw [hinl, Finset.prod_pow_eq_pow_sum]

theorem val_le_toTuple_val {n p : ℕ} (I : MultiIdx n p) (a : Fin p) :
    a.val ≤ (I.toTuple a).val := by
  let g : ℕ → ℕ := fun k => if hk : k < p then (I.toTuple ⟨k, hk⟩).val else n + k
  have hg : StrictMono g := by
    intro k₁ k₂ hk
    dsimp [g]
    split_ifs with h1 h2 h2
    · exact I.strictMono_toTuple hk
    · have := (I.toTuple ⟨k₁, h1⟩).isLt; omega
    · omega
    · omega
  simpa [g, a.isLt] using hg.id_le a.val

/-- Product of two shuffle signs equals `(-1) ^ ((∑ i ∈ I, i.val) + (∑ j ∈ J, j.val))`. -/
theorem sign_splitPerm_mul_eq_pow_sum {n p q : ℕ} (hpq : p + q = n)
    (I J : MultiIdx n p) :
    Equiv.Perm.sign (splitPerm hpq I) * Equiv.Perm.sign (splitPerm hpq J) =
      (-1 : ℤˣ) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) := by
  rw [sign_splitPerm_eq_pow_sub hpq I, sign_splitPerm_eq_pow_sub hpq J]
  set u := ∑ a : Fin p, ((I.toTuple a).val - a.val)
  set v := ∑ a : Fin p, ((J.toTuple a).val - a.val)
  set c := ∑ a : Fin p, a.val
  have hu : u + c = ∑ i ∈ I.1, i.val := by
    rw [← sum_toTuple_val I, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (val_le_toTuple_val I a)
  have hv : v + c = ∑ j ∈ J.1, j.val := by
    rw [← sum_toTuple_val J, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (val_le_toTuple_val J a)
  have htot : (∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val) = (u + v) + 2 * c := by omega
  have hc_one : (-1 : ℤˣ) ^ (2 * c) = 1 := by
    rw [pow_mul]
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    rw [hsq, one_pow]
  rw [htot, pow_add, hc_one, mul_one, ← pow_add]

@[simp] theorem sign_splitPerm_headMultiIdx {n q : ℕ} (hq : q ≤ n) :
    Equiv.Perm.sign (splitPerm (Nat.sub_add_cancel hq) (headMultiIdx hq)) = 1 := by
  rw [sign_splitPerm_eq_pow_sub, toTuple_headMultiIdx]
  have hzero : (∑ a : Fin (n - q), ((headCol hq a).val - a.val)) = 0 := by
    simp [headCol]
  rw [hzero, pow_zero]

/-! ### 3. General Laplace expansion along complementary minors (Horn–Johnson §0.8.9) -/

/-- Block-diagonal permutation `(τ₁, τ₂)` on `Fin n` along `Fin p ⊕ Fin q ≃ Fin n`. -/
def blockPerm {n p q : ℕ} (hpq : p + q = n)
    (τ₁ : Equiv.Perm (Fin p)) (τ₂ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin n) :=
  (splitIndexEquiv hpq).permCongr (Equiv.Perm.sumCongr τ₁ τ₂)

@[simp] theorem blockPerm_inl {n p q : ℕ} (hpq : p + q = n)
    (τ₁ : Equiv.Perm (Fin p)) (τ₂ : Equiv.Perm (Fin q)) (a : Fin p) :
    blockPerm hpq τ₁ τ₂ (splitIndexEquiv hpq (Sum.inl a)) =
      splitIndexEquiv hpq (Sum.inl (τ₁ a)) := by
  simp [blockPerm]

@[simp] theorem blockPerm_inr {n p q : ℕ} (hpq : p + q = n)
    (τ₁ : Equiv.Perm (Fin p)) (τ₂ : Equiv.Perm (Fin q)) (b : Fin q) :
    blockPerm hpq τ₁ τ₂ (splitIndexEquiv hpq (Sum.inr b)) =
      splitIndexEquiv hpq (Sum.inr (τ₂ b)) := by
  simp [blockPerm]

@[simp] theorem sign_blockPerm {n p q : ℕ} (hpq : p + q = n)
    (τ₁ : Equiv.Perm (Fin p)) (τ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (blockPerm hpq τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  simp [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Coset decomposition `(I, τ₁, τ₂) ↦ splitPerm hpq I * blockPerm hpq τ₁ τ₂` of `S_n`. -/
noncomputable def laplacePermEquiv {n p q : ℕ} (hpq : p + q = n) :
    (Σ _ : MultiIdx n p, Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) ≃ Equiv.Perm (Fin n) := by
  let f : (Σ _ : MultiIdx n p, Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) → Equiv.Perm (Fin n) :=
    fun ⟨I, τ⟩ => splitPerm hpq I * blockPerm hpq τ.1 τ.2
  have hinj : Function.Injective f := by
    rintro ⟨I₁, τ₁, τ₂⟩ ⟨I₂, τ₁', τ₂'⟩ h
    dsimp only [f] at h
    have hI : I₁ = I₂ := by
      apply MultiIdx.ext
      ext x
      have hmem : ∀ (I : MultiIdx n p) (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin q)),
          x ∈ I.1 ↔ ∃ a : Fin p,
            (splitPerm hpq I * blockPerm hpq π₁ π₂) (splitIndexEquiv hpq (Sum.inl a)) = x := by
        intro I π₁ π₂
        rw [I.mem_iff_exists_toTuple]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨π₁.symm r, ?_⟩
          simp [Equiv.Perm.mul_apply]
        · rintro ⟨a, ha⟩
          refine ⟨π₁ a, ?_⟩
          simpa [Equiv.Perm.mul_apply] using ha
      rw [hmem I₁ τ₁ τ₂, hmem I₂ τ₁' τ₂', h]
    subst hI
    have hblk : blockPerm hpq τ₁ τ₂ = blockPerm hpq τ₁' τ₂' :=
      mul_left_cancel h
    have hτ₁ : τ₁ = τ₁' := by
      ext a
      have ha := congrArg (fun π : Equiv.Perm (Fin n) => π (splitIndexEquiv hpq (Sum.inl a))) hblk
      simp only [blockPerm_inl] at ha
      have ha' := (splitIndexEquiv hpq).injective ha
      exact congrArg Fin.val (Sum.inl.inj ha')
    have hτ₂ : τ₂ = τ₂' := by
      ext b
      have hb := congrArg (fun π : Equiv.Perm (Fin n) => π (splitIndexEquiv hpq (Sum.inr b))) hblk
      simp only [blockPerm_inr] at hb
      have hb' := (splitIndexEquiv hpq).injective hb
      exact congrArg Fin.val (Sum.inr.inj hb')
    subst hτ₁; subst hτ₂; rfl
  have hcard : Fintype.card (Σ _ : MultiIdx n p, Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, card_multiIdx, smul_eq_mul,
      Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hpq)
    have hsub : n - p = q := by omega
    rw [hsub] at hchoose
    linarith
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp] theorem laplacePermEquiv_apply {n p q : ℕ} (hpq : p + q = n)
    (I : MultiIdx n p) (τ₁ : Equiv.Perm (Fin p)) (τ₂ : Equiv.Perm (Fin q)) :
    laplacePermEquiv hpq ⟨I, (τ₁, τ₂)⟩ = splitPerm hpq I * blockPerm hpq τ₁ τ₂ := rfl

/-- **General Laplace expansion along complementary minors** (`p + q = n`, over any `CommRing R`,
Horn–Johnson §0.8.9): for any fixed column subset `J : MultiIdx n p`,
`det A = ∑_{I : MultiIdx n p} (-1)^{(∑_{i ∈ I} i) + (∑_{j ∈ J} j)} det A[I, J] det A[Iᶜ, Jᶜ]`. -/
theorem det_laplace_of_add {R : Type*} [CommRing R] {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix (Fin n) (Fin n) R) (J : MultiIdx n p) :
    A.det = ∑ I : MultiIdx n p,
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
        (A.submatrix I.toTuple J.toTuple).det *
        (A.submatrix (complOfAdd hpq I).toTuple (complOfAdd hpq J).toTuple).det := by
  let πJ := splitPerm hpq J
  let A' : Matrix (Fin n) (Fin n) R := A.submatrix id πJ
  have hA'_det : A'.det = Equiv.Perm.sign πJ • A.det := by
    have htr : A' = (A.transpose.submatrix πJ id).transpose := by ext i j; rfl
    rw [htr, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
    simp [Units.smul_def, zsmul_eq_mul]
  have hA_eq : A.det = Equiv.Perm.sign πJ • A'.det := by
    rw [hA'_det, smul_smul, Int.units_mul_self, one_smul]
  rw [hA_eq, Matrix.det_apply]
  rw [← (laplacePermEquiv hpq).sum_comp]
  rw [Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  have hterm : ∀ τ₁ : Equiv.Perm (Fin p),
      Equiv.Perm.sign πJ • ∑ τ₂ : Equiv.Perm (Fin q),
        Equiv.Perm.sign (laplacePermEquiv hpq ⟨I, (τ₁, τ₂)⟩) •
          (∏ k : Fin n, A' (laplacePermEquiv hpq ⟨I, (τ₁, τ₂)⟩ k) k) =
      ((Equiv.Perm.sign (splitPerm hpq I) * Equiv.Perm.sign πJ : ℤˣ) : R) *
        (((Equiv.Perm.sign τ₁ : ℤˣ) : R) * ∏ a : Fin p, A (I.toTuple (τ₁ a)) (J.toTuple a)) *
        (∑ τ₂ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign τ₂ : ℤˣ) : R) *
            ∏ b : Fin q, A ((complOfAdd hpq I).toTuple (τ₂ b)) ((complOfAdd hpq J).toTuple b)) := by
    intro τ₁
    rw [Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    have hprod : (∏ k : Fin n, A' (laplacePermEquiv hpq ⟨I, (τ₁, τ₂)⟩ k) k) =
        (∏ a : Fin p, A (I.toTuple (τ₁ a)) (J.toTuple a)) *
          (∏ b : Fin q, A ((complOfAdd hpq I).toTuple (τ₂ b)) ((complOfAdd hpq J).toTuple b)) := by
      rw [← (splitIndexEquiv hpq).prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_
        simp [A', πJ, Equiv.Perm.mul_apply]
      · refine Finset.prod_congr rfl fun b _ => ?_
        simp [A', πJ, Equiv.Perm.mul_apply]
    have hsign : Equiv.Perm.sign (laplacePermEquiv hpq ⟨I, (τ₁, τ₂)⟩) =
        Equiv.Perm.sign (splitPerm hpq I) * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂) := by
      rw [laplacePermEquiv_apply, Equiv.Perm.sign_mul, sign_blockPerm]
    rw [hprod, hsign]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsignIJ : ((Equiv.Perm.sign (splitPerm hpq I) * Equiv.Perm.sign πJ : ℤˣ) : R) =
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) := by
    rw [sign_splitPerm_mul_eq_pow_sum hpq I J]
    simp [Units.val_pow_eq_pow_val]
  have hdet1 : (∑ τ₁ : Equiv.Perm (Fin p),
      ((Equiv.Perm.sign τ₁ : ℤˣ) : R) * ∏ a : Fin p, A (I.toTuple (τ₁ a)) (J.toTuple a)) =
      (A.submatrix I.toTuple J.toTuple).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hdet2 : (∑ τ₂ : Equiv.Perm (Fin q),
      ((Equiv.Perm.sign τ₂ : ℤˣ) : R) *
        ∏ b : Fin q, A ((complOfAdd hpq I).toTuple (τ₂ b)) ((complOfAdd hpq J).toTuple b)) =
      (A.submatrix (complOfAdd hpq I).toTuple (complOfAdd hpq J).toTuple).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hsignIJ, hdet1, hdet2, mul_assoc]

/-- Laplace expansion along an arbitrary `(n - q)`-column subset `J : MultiIdx n (n - q)` (`q ≤ n`). -/
theorem det_laplace_compl {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (J : MultiIdx n (n - q)) :
    A.det = ∑ I : MultiIdx n (n - q),
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
        (A.submatrix I.toTuple J.toTuple).det *
        (A.submatrix (complMultiIdxOfLe hq I).toTuple (complMultiIdxOfLe hq J).toTuple).det :=
  det_laplace_of_add (Nat.sub_add_cancel hq) A J

/-- Dual Laplace expansion along an arbitrary `p`-row subset `I : MultiIdx n p` (`p ≤ n`). -/
theorem det_laplace_row_compl {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (I : MultiIdx n p) :
    A.det = ∑ J : MultiIdx n p,
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
        (A.submatrix I.toTuple J.toTuple).det *
        (A.submatrix (complOfAdd (Nat.add_sub_of_le hp) I).toTuple
          (complOfAdd (Nat.add_sub_of_le hp) J).toTuple).det := by
  have hpq : p + (n - p) = n := Nat.add_sub_of_le hp
  rw [← Matrix.det_transpose A, det_laplace_of_add hpq A.transpose I]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hcomm : (∑ j ∈ J.1, j.val) + (∑ i ∈ I.1, i.val) =
      (∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val) := Nat.add_comm _ _
  have hsub1 : (A.transpose.submatrix J.toTuple I.toTuple).det =
      (A.submatrix I.toTuple J.toTuple).det := by
    rw [← Matrix.det_transpose]; rfl
  have hsub2 : (A.transpose.submatrix (complOfAdd hpq J).toTuple (complOfAdd hpq I).toTuple).det =
      (A.submatrix (complOfAdd hpq I).toTuple (complOfAdd hpq J).toTuple).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [hcomm, hsub1, hsub2]

/-- **Canonical Laplace expansion along `J = {1, …, n - q}` (`headCol hq`) and `Jᶜ = {n - q + 1, …, n}`
(`tailCol hq`)** for `q ≤ n`, summed over `(n - q)`-row subsets `I : MultiIdx n (n - q)`. -/
theorem det_laplace_head_tail {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ I : MultiIdx n (n - q),
      (-1 : R) ^ (∑ u : Fin (n - q), ((I.toTuple u).val - u.val)) *
        (A.submatrix I.toTuple (headCol hq)).det *
        (A.submatrix (complMultiIdxOfLe hq I).toTuple (tailCol hq)).det := by
  have hpq : (n - q) + q = n := Nat.sub_add_cancel hq
  rw [det_laplace_compl hq A (headMultiIdx hq)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [toTuple_headMultiIdx, complMultiIdxOfLe_headMultiIdx, toTuple_tailMultiIdx]
  have hsign : (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ (headMultiIdx hq).1, j.val)) =
      (-1 : R) ^ (∑ u : Fin (n - q), ((I.toTuple u).val - u.val)) := by
    have h1 := sign_splitPerm_mul_eq_pow_sum hpq I (headMultiIdx hq)
    rw [sign_splitPerm_headMultiIdx hq, mul_one, sign_splitPerm_eq_pow_sub hpq I] at h1
    have h2 : ((Equiv.Perm.sign (splitPerm hpq I) : ℤˣ) : R) =
        (-1 : R) ^ (∑ u : Fin (n - q), ((I.toTuple u).val - u.val)) := by
      rw [sign_splitPerm_eq_pow_sub hpq I]
      simp [Units.val_pow_eq_pow_val]
    have h3 : (((-1 : ℤˣ) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ (headMultiIdx hq).1, j.val)) : ℤˣ) : R) =
        (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ (headMultiIdx hq).1, j.val)) := by
      simp [Units.val_pow_eq_pow_val]
    rw [← h3, ← h1, ← sign_splitPerm_eq_pow_sub hpq I, h2]
  rw [hsign]

/-- Canonical `headCol`/`tailCol` Laplace expansion reindexed over `q`-element row subsets
`K : MultiIdx n q` (`I = Kᶜ`), so `K.toTuple : Fin q → Fin n` directly indexes the `q × q` tail
minors. -/
theorem det_laplace_head_tail_by_tailRows {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ K : MultiIdx n q,
      (-1 : R) ^ (∑ u : Fin (n - q),
        (((complOfAdd (Nat.add_sub_of_le hq) K).toTuple u).val - u.val)) *
        (A.submatrix (complOfAdd (Nat.add_sub_of_le hq) K).toTuple (headCol hq)).det *
        (A.submatrix K.toTuple (tailCol hq)).det := by
  rw [det_laplace_head_tail hq A]
  rw [← (complMultiIdxEquiv (Nat.add_sub_of_le hq)).sum_comp]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hcc : complMultiIdxOfLe hq (complMultiIdxEquiv (Nat.add_sub_of_le hq) K) = K :=
    complOfAdd_complOfAdd (Nat.add_sub_of_le hq) (Nat.sub_add_cancel hq) K
  rw [hcc]
  rfl

/-! ### 4. Hadamard's inequality (Horn–Johnson Thm. 7.8.1) -/

/-- The `j`-th column of `B : Matrix (Fin m) (Fin n) ℂ` as a vector in `Cn m = EuclideanSpace ℂ (Fin m)`. -/
def colVec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) : Cn m :=
  WithLp.toLp 2 (fun i => B i j)

/-- The `i`-th row of `B : Matrix (Fin m) (Fin n) ℂ` as a vector in `Cn n = EuclideanSpace ℂ (Fin n)`. -/
def rowVec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) : Cn n :=
  WithLp.toLp 2 (fun j => B i j)

@[simp] theorem colVec_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) (i : Fin m) :
    colVec B j i = B i j := rfl

@[simp] theorem rowVec_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    rowVec B i j = B i j := rfl

theorem norm_colVec_sq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    ‖colVec B j‖ ^ 2 = ∑ i : Fin m, ‖B i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_colVec_eq_sqrt {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    ‖colVec B j‖ = Real.sqrt (∑ i : Fin m, ‖B i j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (colVec B j)), norm_colVec_sq]

theorem norm_rowVec_sq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    ‖rowVec B i‖ ^ 2 = ∑ j : Fin n, ‖B i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_rowVec_eq_sqrt {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    ‖rowVec B i‖ = Real.sqrt (∑ j : Fin n, ‖B i j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (rowVec B i)), norm_rowVec_sq]

/-- Elementary exponential AM–GM: if `f i ≥ 0` and `∑ i, f i = Fintype.card ι`, then `∏ i, f i ≤ 1`
(valid for all finite types `ι`, including `IsEmpty ι`). -/
theorem prod_le_one_of_sum_eq_card {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = (Fintype.card ι : ℝ)) :
    ∏ i : ι, f i ≤ 1 := by
  calc
    ∏ i : ι, f i ≤ ∏ i : ι, Real.exp (f i - 1) := by
      refine Finset.prod_le_prod₀ (fun i _ => hf i) (fun i _ => ?_)
      linarith [Real.add_one_le_exp (f i - 1)]
    _ = Real.exp (∑ i : ι, (f i - 1)) := (Real.exp_sum Finset.univ (fun i => f i - 1)).symm
    _ = Real.exp 0 := by
      congr 1
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sub_self]
    _ = 1 := Real.exp_zero

/-- **Hadamard's column determinant inequality** over an arbitrary finite index type `ι`
(Horn–Johnson, Theorem 7.8.1): `‖det B‖ ≤ ∏ j, √(∑ i, ‖B i j‖²)`. -/
theorem hadamard_col_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B.det‖ ≤ ∏ j : ι, Real.sqrt (∑ i : ι, ‖B i j‖ ^ 2) := by
  let d : ι → ℝ := fun j => Real.sqrt (∑ i : ι, ‖B i j‖ ^ 2)
  have hd_nn : ∀ j : ι, 0 ≤ d j := fun j => Real.sqrt_nonneg _
  by_cases hzero : ∃ j : ι, d j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hsum0 : ∑ i : ι, ‖B i j₀‖ ^ 2 = 0 := by
      have hsq : d j₀ ^ 2 = ∑ i : ι, ‖B i j₀‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      rw [hj₀, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hcol0 : ∀ i : ι, B i j₀ = 0 := by
      intro i
      have hi0 : ‖B i j₀‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖B k j₀‖)).mp hsum0 i
          (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have hdet0 : B.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0
    rw [hdet0, norm_zero]
    exact Finset.prod_nonneg fun j _ => hd_nn j
  · simp only [not_exists] at hzero
    have hd_c_ne : ∀ j : ι, (d j : ℂ) ≠ 0 :=
      fun j => Complex.ofReal_ne_zero.mpr (hzero j)
    let B_unit : Matrix ι ι ℂ := B * Matrix.diagonal (fun j => ((d j : ℂ))⁻¹)
    have hB_eq : B = B_unit * Matrix.diagonal (fun j => (d j : ℂ)) := by
      ext i j
      simp [B_unit, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hd_c_ne j)]
    have hdet_eq : ‖B.det‖ = ‖B_unit.det‖ * ∏ j : ι, d j := by
      rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hd_nn j)]
    suffices h_unit : ‖B_unit.det‖ ≤ 1 by
      rw [hdet_eq]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => hd_nn j) h_unit
    let G : Matrix ι ι ℂ := B_unit.conjTranspose * B_unit
    have hG_herm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B_unit
    have heig_nn : ∀ j : ι, 0 ≤ hG_herm.eigenvalues j :=
      Matrix.eigenvalues_conjTranspose_mul_self_nonneg B_unit
    have hG_diag : ∀ j : ι, G j j = 1 := by
      intro j
      have hBu : ∀ i : ι, B_unit i j = B i j * ((d j : ℂ))⁻¹ := fun i => by
        simp [B_unit, Matrix.mul_diagonal]
      have hGjj : G j j = ∑ i : ι, star (B i j * ((d j : ℂ))⁻¹) * (B i j * ((d j : ℂ))⁻¹) := by
        change (B_unit.conjTranspose * B_unit) j j = _
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply, hBu i]
      rw [hGjj]
      have hterm : ∀ i : ι, star (B i j * ((d j : ℂ))⁻¹) * (B i j * ((d j : ℂ))⁻¹) =
          (((‖B i j‖ ^ 2) / (d j ^ 2) : ℝ) : ℂ) := by
        intro i
        have hconj_d : star (((d j : ℂ))⁻¹) = ((d j : ℂ))⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [star_mul, hconj_d, Complex.star_def]
        have hmul : ((d j : ℂ))⁻¹ * conj (B i j) * (B i j * ((d j : ℂ))⁻¹) =
            (B i j * conj (B i j)) * (((d j : ℂ))⁻¹ * ((d j : ℂ))⁻¹) := by ring
        rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      have hsum_eq : (∑ i : ι, star (B i j * ((d j : ℂ))⁻¹) * (B i j * ((d j : ℂ))⁻¹)) =
          (((∑ i : ι, ‖B i j‖ ^ 2) / (d j ^ 2) : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum, ← Finset.sum_div]
      rw [hsum_eq]
      have hsq : d j ^ 2 = ∑ i : ι, ‖B i j‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      rw [← hsq, div_self (pow_ne_zero 2 (hzero j)), Complex.ofReal_one]
    have hsum_eig : ∑ j : ι, hG_herm.eigenvalues j = (Fintype.card ι : ℝ) := by
      have htr := hG_herm.trace_eq_sum_eigenvalues
      have htr_val : G.trace = (Fintype.card ι : ℂ) := by
        simp [Matrix.trace, Matrix.diag, hG_diag]
      have hsum_c : ((∑ j : ι, hG_herm.eigenvalues j : ℝ) : ℂ) = ((Fintype.card ι : ℝ) : ℂ) := by
        push_cast
        simpa [htr_val] using htr.symm
      exact Complex.ofReal_injective hsum_c
    have hprod_eig : ‖B_unit.det‖ ^ 2 = ∏ j : ι, hG_herm.eigenvalues j := by
      have hdetG : G.det = ((‖B_unit.det‖ ^ 2 : ℝ) : ℂ) := by
        simp only [G, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdet_eig := hG_herm.det_eq_prod_eigenvalues
      have hprod_c : ((∏ j : ι, hG_herm.eigenvalues j : ℝ) : ℂ) = ((‖B_unit.det‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        simpa [hdetG] using hdet_eig.symm
      exact (Complex.ofReal_injective hprod_c).symm
    have hsq_le : ‖B_unit.det‖ ^ 2 ≤ 1 := by
      rw [hprod_eig]
      exact prod_le_one_of_sum_eq_card heig_nn hsum_eig
    nlinarith [norm_nonneg B_unit.det]

/-- **Hadamard's row determinant inequality** over an arbitrary finite index type `ι`:
`‖det B‖ ≤ ∏ i, √(∑ j, ‖B i j‖²)`. -/
theorem hadamard_row_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B.det‖ ≤ ∏ i : ι, Real.sqrt (∑ j : ι, ‖B i j‖ ^ 2) := by
  rw [← Matrix.det_transpose B]
  exact hadamard_col_fintype B.transpose

/-- **Hadamard's column determinant inequality** on `M_k(ℂ)` in Euclidean (`Cn k`) column norms:
`‖det B‖ ≤ ∏ j, ‖colVec B j‖`. -/
theorem hadamard_col {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ‖B.det‖ ≤ ∏ j : Fin k, ‖colVec B j‖ := by
  simp_rw [norm_colVec_eq_sqrt]
  exact hadamard_col_fintype B

/-- **Hadamard's row determinant inequality** on `M_k(ℂ)` in Euclidean (`Cn k`) row norms:
`‖det B‖ ≤ ∏ i, ‖rowVec B i‖`. -/
theorem hadamard_row {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ‖B.det‖ ≤ ∏ i : Fin k, ‖rowVec B i‖ := by
  simp_rw [norm_rowVec_eq_sqrt]
  exact hadamard_row_fintype B

/-- **Hadamard's column determinant inequality** for real matrices `B : Matrix (Fin k) (Fin k) ℝ`. -/
theorem hadamard_col_real {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    |B.det| ≤ ∏ j : Fin k, Real.sqrt (∑ i : Fin k, (B i j) ^ 2) := by
  let Bc : Matrix (Fin k) (Fin k) ℂ := B.map Complex.ofReal
  have hdet : ‖Bc.det‖ = |B.det| := by
    have hmap : Bc.det = (B.det : ℂ) := (RingHom.map_det Complex.ofRealHom B).symm
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
  rw [← hdet]
  refine (hadamard_col_fintype Bc).trans_eq ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Bc, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### 5. Entrywise Hadamard bounds, column-norm lower bounds, and minor extraction -/

/-- `(√m)^m = m^{m/2}` (`Real.rpow`) for ALL `m : ℕ`, including `m = 0` (`0^0 = 1`). -/
theorem sqrt_nat_pow_eq_rpow (m : ℕ) :
    Real.sqrt (m : ℝ) ^ m = Real.rpow (m : ℝ) ((m : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1
    ring

theorem rpow_self_div_two_pos (m : ℕ) :
    0 < Real.rpow (m : ℝ) ((m : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _

/-- Entrywise Hadamard determinant bound: if `‖B i j‖ ≤ C` on `Fin m × Fin m` (`C ≥ 0`), then
`‖det B‖ ≤ m^{m/2} C^m` (valid for all `m : ℕ`, including `m = 0`). -/
theorem norm_det_le_rpow_mul_pow {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i j : Fin m, ‖B i j‖ ≤ C) :
    ‖B.det‖ ≤ Real.rpow (m : ℝ) ((m : ℝ) / 2) * C ^ m := by
  have hcol : ∀ j : Fin m, ‖colVec B j‖ ≤ Real.sqrt (m : ℝ) * C := by
    intro j
    rw [norm_colVec_eq_sqrt, ← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ i : Fin m, ‖B i j‖ ^ 2 ≤ ∑ _i : Fin m, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2
      _ = (m : ℝ) * C ^ 2 := by simp
  calc
    ‖B.det‖ ≤ ∏ j : Fin m, ‖colVec B j‖ := hadamard_col B
    _ ≤ ∏ _j : Fin m, (Real.sqrt (m : ℝ) * C) :=
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hcol j)
    _ = (Real.sqrt (m : ℝ) * C) ^ m := by simp
    _ = Real.rpow (m : ℝ) ((m : ℝ) / 2) * C ^ m := by
      rw [mul_pow, sqrt_nat_pow_eq_rpow]

/-- Hadamard single-column lower bound: if `c ≤ ‖det B‖` and the product of the remaining column
norms is `≤ P` (`P > 0`), then `c / P ≤ ‖colVec B j‖`. -/
theorem colNorm_ge_of_norm_det_ge {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ} {c P : ℝ}
    (j : Fin k) (hdet : c ≤ ‖B.det‖) (hP : 0 < P)
    (hother : ∏ l ∈ Finset.univ.erase j, ‖colVec B l‖ ≤ P) :
    c / P ≤ ‖colVec B j‖ := by
  rw [div_le_iff₀ hP]
  calc
    c ≤ ‖B.det‖ := hdet
    _ ≤ ∏ l : Fin k, ‖colVec B l‖ := hadamard_col B
    _ = ‖colVec B j‖ * ∏ l ∈ Finset.univ.erase j, ‖colVec B l‖ :=
      (Finset.mul_prod_erase Finset.univ (fun l => ‖colVec B l‖) (Finset.mem_univ j)).symm
    _ ≤ ‖colVec B j‖ * P :=
      mul_le_mul_of_nonneg_left hother (norm_nonneg _)

/-- Scaled entrywise Hadamard column-norm lower bound (`c87:err:W7b-p180`, Step 2):
if `‖B i l‖ ≤ C_star * M l` (`C_star > 0`, `M l > 0`) and `c_star * ∏ l, M l ≤ ‖det B‖` (`1 ≤ n`),
then every column `j` satisfies `(c_star / (√n * C_star)^{n - 1}) * M j ≤ ‖colVec B j‖`. -/
theorem colNorm_ge_of_scaled_entry_le {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ} {M : Fin n → ℝ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hM : ∀ l : Fin n, 0 < M l)
    (hentry : ∀ i l : Fin n, ‖B i l‖ ≤ C_star * M l)
    (hdet : c_star * (∏ l : Fin n, M l) ≤ ‖B.det‖) (j : Fin n) :
    (c_star / (Real.sqrt (n : ℝ) * C_star) ^ (n - 1)) * M j ≤ ‖colVec B j‖ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) * C_star := mul_pos (Real.sqrt_pos.mpr hn_pos) hC
  have hcol_le : ∀ l : Fin n, ‖colVec B l‖ ≤ (Real.sqrt (n : ℝ) * C_star) * M l := by
    intro l
    have hCM_nn : 0 ≤ C_star * M l := mul_nonneg hC.le (hM l).le
    rw [norm_colVec_eq_sqrt, mul_assoc, ← Real.sqrt_sq hCM_nn, ← Real.sqrt_mul hn_pos.le]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ i : Fin n, ‖B i l‖ ^ 2 ≤ ∑ _i : Fin n, (C_star * M l) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i l) 2
      _ = (n : ℝ) * (C_star * M l) ^ 2 := by simp
  let P_rest : ℝ := ∏ l ∈ Finset.univ.erase j, M l
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun l _ => hM l
  let P : ℝ := (Real.sqrt (n : ℝ) * C_star) ^ (n - 1) * P_rest
  have hP_pos : 0 < P := mul_pos (pow_pos hsqrt_pos _) hP_rest_pos
  have hcard_erase : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hother : ∏ l ∈ Finset.univ.erase j, ‖colVec B l‖ ≤ P := by
    calc
      ∏ l ∈ Finset.univ.erase j, ‖colVec B l‖
        ≤ ∏ l ∈ Finset.univ.erase j, ((Real.sqrt (n : ℝ) * C_star) * M l) :=
          Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) (fun l _ => hcol_le l)
      _ = (∏ _l ∈ Finset.univ.erase j, (Real.sqrt (n : ℝ) * C_star)) * P_rest :=
          Finset.prod_mul_distrib
      _ = P := by rw [Finset.prod_const, hcard_erase]
  have hprodM : ∏ l : Fin n, M l = M j * P_rest :=
    (Finset.mul_prod_erase Finset.univ M (Finset.mem_univ j)).symm
  have hbound := colNorm_ge_of_norm_det_ge j hdet hP_pos hother
  refine le_trans ?_ hbound
  rw [hprodM]
  have hne1 : (Real.sqrt (n : ℝ) * C_star) ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hsqrt_pos _)
  have hne2 : P_rest ≠ 0 := ne_of_gt hP_rest_pos
  dsimp [P]
  field_simp
  rfl

/-- **Complementary minor extraction via Laplace + Hadamard** along an arbitrary `q`-column subset
`J : MultiIdx n q` (`q ≤ n`): if `‖A i j‖ ≤ C_star` (`C_star > 0`) and `c_star ≤ ‖det A‖`, then
some `q × q` minor `det A[K, J]` (`K : MultiIdx n q`) has modulus at least
`c_star / (n.choose q * (n - q)^{(n - q)/2} * C_star^{n - q})`. -/
theorem exists_compl_minor_norm_ge {n q : ℕ} (hq : q ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hA : ∀ i j : Fin n, ‖A i j‖ ≤ C_star) (hdet : c_star ≤ ‖A.det‖)
    (J : MultiIdx n q) :
    ∃ K : MultiIdx n q,
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(A.submatrix K.toTuple J.toTuple).det‖ := by
  have hpq : (n - q) + q = n := Nat.sub_add_cancel hq
  have hqp : q + (n - q) = n := Nat.add_sub_of_le hq
  let Jc : MultiIdx n (n - q) := complOfAdd hqp J
  have hJc_compl : complOfAdd hpq Jc = J := complOfAdd_complOfAdd hqp hpq J
  let W : ℝ := Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) * C_star ^ (n - q)
  have hW_pos : 0 < W := mul_pos (rpow_self_div_two_pos (n - q)) (pow_pos hC (n - q))
  have hchoose_pos : 0 < (Nat.choose n q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq)
  let D : ℝ := (Nat.choose n q : ℝ) * W
  have hD_eq : (Nat.choose n q : ℝ) *
      Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) * C_star ^ (n - q) = D := by
    dsimp [D, W]; ring
  have hlap : A.det = ∑ K : MultiIdx n q,
      (-1 : ℂ) ^ ((∑ i ∈ (complOfAdd hqp K).1, i.val) + (∑ j ∈ Jc.1, j.val)) *
        (A.submatrix (complOfAdd hqp K).toTuple Jc.toTuple).det *
        (A.submatrix K.toTuple J.toTuple).det := by
    rw [det_laplace_of_add hpq A Jc, ← (complMultiIdxEquiv hqp).sum_comp]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hKc : complOfAdd hpq (complMultiIdxEquiv hqp K) = K :=
      complOfAdd_complOfAdd hqp hpq K
    rw [hKc, hJc_compl]
    rfl
  have hsum_le : ‖A.det‖ ≤ ∑ K : MultiIdx n q, W * ‖(A.submatrix K.toTuple J.toTuple).det‖ := by
    rw [hlap]
    refine (norm_sum_le Finset.univ _).trans ?_
    refine Finset.sum_le_sum fun K _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hcomp_le : ‖(A.submatrix (complOfAdd hqp K).toTuple Jc.toTuple).det‖ ≤ W :=
      norm_det_le_rpow_mul_pow _ hC.le (fun _ _ => hA _ _)
    exact mul_le_mul_of_nonneg_right hcomp_le (norm_nonneg _)
  by_contra hnot
  simp only [not_exists, not_le, hD_eq] at hnot
  have hne : (Finset.univ : Finset (MultiIdx n q)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, card_multiIdx]
    exact Nat.choose_pos hq
  have hstrict : (∑ K : MultiIdx n q, W * ‖(A.submatrix K.toTuple J.toTuple).det‖) <
      ∑ _K : MultiIdx n q, W * (c_star / D) :=
    Finset.sum_lt_sum_of_nonempty hne fun K _ => mul_lt_mul_of_pos_left (hnot K) hW_pos
  have hrhs : (∑ _K : MultiIdx n q, W * (c_star / D)) = c_star := by
    rw [Finset.sum_const, Finset.card_univ, card_multiIdx, nsmul_eq_mul]
    have hchoose_ne : (Nat.choose n q : ℝ) ≠ 0 := ne_of_gt hchoose_pos
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    dsimp [D]
    field_simp
  linarith [hdet.trans hsum_le]

/-- **Tail-column minor extraction (`c87:aux:W7b-tail-disc`, Step 3)**: if `q ≤ n`, `‖A i j‖ ≤ C_star`
(`C_star > 0`), and `c_star ≤ ‖det A‖`, then there is a strictly increasing row tuple
`i : Fin q → Fin n` whose `q × q` minor on the last `q` columns (`tailCol hq`) has modulus at least
`c_star / (n.choose q * (n - q)^{(n - q)/2} * C_star^{n - q})`. -/
theorem exists_tail_minor_norm_ge {n q : ℕ} (hq : q ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hA : ∀ i j : Fin n, ‖A i j‖ ≤ C_star) (hdet : c_star ≤ ‖A.det‖) :
    ∃ i : Fin q → Fin n, StrictMono i ∧
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(A.submatrix i (tailCol hq)).det‖ := by
  obtain ⟨K, hK⟩ := exists_compl_minor_norm_ge hq hC hA hdet (tailMultiIdx hq)
  rw [toTuple_tailMultiIdx] at hK
  exact ⟨K.toTuple, K.strictMono_toTuple, hK⟩

/-- **Scaled tail-column minor extraction (`c87:aux:W7b-tail-disc`, Step 3)**: if `B ∈ M_n(ℂ)`
satisfies `‖B i j‖ ≤ C_star * M j` (`C_star > 0`, `M j > 0`) and `c_star * ∏ j, M j ≤ ‖det B‖`,
and the last `q` scales equal `M_tail` (`∀ j, n - q ≤ j.val → M j = M_tail`), then the rescaled
tail block `(M_tail : ℂ)⁻¹ • B.submatrix id (tailCol hq)` has a strictly increasing `q × q` minor
of modulus at least `c_star / (n.choose q * (n - q)^{(n - q)/2} * C_star^{n - q})`. -/
theorem exists_scaled_tail_minor_norm_ge {n q : ℕ} (hq : q ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ} {M : Fin n → ℝ} {M_tail C_star c_star : ℝ}
    (hC : 0 < C_star) (hM : ∀ j : Fin n, 0 < M j)
    (htail : ∀ j : Fin n, n - q ≤ j.val → M j = M_tail)
    (hB : ∀ i j : Fin n, ‖B i j‖ ≤ C_star * M j)
    (hdet : c_star * (∏ j : Fin n, M j) ≤ ‖B.det‖) :
    ∃ i : Fin q → Fin n, StrictMono i ∧
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(((M_tail : ℂ)⁻¹ • B.submatrix id (tailCol hq)).submatrix i id).det‖ := by
  let A : Matrix (Fin n) (Fin n) ℂ := B * Matrix.diagonal (fun j => ((M j : ℂ))⁻¹)
  have hM_c_ne : ∀ j : Fin n, (M j : ℂ) ≠ 0 :=
    fun j => Complex.ofReal_ne_zero.mpr (ne_of_gt (hM j))
  have hA_entry : ∀ i j : Fin n, ‖A i j‖ ≤ C_star := by
    intro i j
    simp only [A, Matrix.mul_diagonal, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hM j).le]
    rw [← div_eq_mul_inv, div_le_iff₀ (hM j)]
    exact hB i j
  have hB_eq : B = A * Matrix.diagonal (fun j => (M j : ℂ)) := by
    ext i j
    simp [A, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hM_c_ne j)]
  have hA_det : c_star ≤ ‖A.det‖ := by
    have hprod_pos : 0 < ∏ j : Fin n, M j := Finset.prod_pos fun j _ => hM j
    have hdet_mul : ‖B.det‖ = ‖A.det‖ * ∏ j : Fin n, M j := by
      rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hM j).le]
    rw [hdet_mul] at hdet
    exact le_of_mul_le_mul_right hdet hprod_pos
  obtain ⟨i, hi_mono, hi_ge⟩ := exists_tail_minor_norm_ge hq hC hA_entry hA_det
  refine ⟨i, hi_mono, hi_ge.trans_eq ?_⟩
  congr 2
  ext μ ν
  simp only [A, Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, id_eq]
  have hM_eq : M (tailCol hq ν) = M_tail := htail (tailCol hq ν) (by simp)
  rw [hM_eq, mul_comm]

end Catlin.Standard.Algebra

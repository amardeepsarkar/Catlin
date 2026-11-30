import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W1a.Multitype
import Catlin.C84.W2a.Normalized
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W4a.Notation

set_option autoImplicit false

/-!
# Catlin.C84.W4a.LevelPredicate

Level statements `(6.1)_v`, `(6.2)_v`, `(6.3)_v`, `(6.4)_v`, `(2.2a)_v`, `(2.2b)_v` and the master
induction predicate `P_p(η)` (`Catlin.C84.W4.levelPredicate`, blueprint node
`c84:aux:W4-def-predicate`, Definition 10.14, Catlin 1984 §6).

Design notes:
* Every level statement is a `Prop`-valued definition quantified over all ambient dimensions `n`,
  all parameter dimensions `N ≥ 0`, and all data of rank `p` at level `v`, so that level proofs in
  `W2b`, `W3a`/`W3c`, `W4c`, `W4d`, and `W4e` can assume lower-level predicates without circularity.
* `(6.3)_v` includes W4's repaired pivot hypothesis `(3')` (`(L_j r_j)(z_0) ≠ 0`, Erratum
  `c84:aux:W4-err-63`).
* `(6.4)_v` carries W2's full non-strict statement (`λ_v ≤ λ` and
  `Λ = (λ_1, …, λ_v, λ, …, λ) ∈ Γ_{n, v+1}`, Remark `c84:aux:W4-rem-64`).
* For `η ≤ p` (in particular at the base `η = p`), the range `p + 1 ≤ v ≤ η` is empty and
  `levelPredicate p η` holds vacuously (`levelPredicate_base`).
-/

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. `(6.1)_v` and `(6.2)_v` (`c84:thm:6.1`, `c84:thm:6.2`, `(E10)`) -/

/-- Bundled hypotheses of Theorem 6.1 (and of Theorem 6.2 `(T1)`–`(T6)`) at rank `p` and level `v`
for a homogeneous boundary system `B` on `ℂⁿ` about `0` relative to `Λ` (`c84:thm:6.1`,
`c84:thm:6.2`). -/
structure Thm61Hyp {n : ℕ} (p v : ℕ) (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) : Prop where
  /-- Strictly positive codimension `v < n` (`p + 1 ≤ v ≤ n - 1`, hence `2 ≤ n`). -/
  hv : v < n
  /-- Constant-tail weight membership `Λ ∈ Γ_{n, v+1}`. -/
  inGammaNV : Λ.InGammaNV (v + 1)
  /-- `Λ` is finite and standard (`λ_1 = 1`, `λ_2 = ⋯ = λ_{p+1} = 2`, `λ_i ≥ 3` for `i ≥ p + 2`). -/
  isStandard : IsStandardWeight p Λ
  /-- `B ∈ ℋ_{p, n-v}(Λ)` (`HomogeneousSystem p v Λ`). -/
  isHomog : B ∈ HomogeneousSystem p v Λ
  /-- `B` is normalized in the sense of `(5.1)`–`(5.2)` (`c84:def:normalized`). -/
  isNormalized : Normalized p v B.toBoundaryData
  /-- `r_1` is plurisubharmonic on `ℂⁿ`. -/
  isPsh : IsPshOn Set.univ B.r1
  /-- `𝒞^v(B) = (λ_1, …, λ_v)`. -/
  commutator_eq : commutatorMultitypeV B = Λ.prefixTuple v
  /-- Every homogeneous ordered `(v + 1)`-admissible list vanishes at `0`. -/
  lists_vanish : AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData

/-- Conclusion of Theorem 6.1 at rank `p` and level `v`: for every `k ∈ {1, p + 2, …, v}`, `r_k` is
tail-free (`r_k(z) = r_k(z_1, …, z_v, 0, …, 0)` for all `z ∈ ℂⁿ`). -/
def Thm61Concl {n : ℕ} (p v : ℕ) (D : BoundaryData n) : Prop :=
  ∀ k : Fin n, IsActiveSystemIdx p v k → IsTailFree v (D.r k)

/-- Level statement `(6.1)_v` (`c84:aux:W4-def-predicate` (1)): Theorem 6.1 holds at rank `p` and
level `v` across all ambient dimensions `n`. -/
def Level61 (p v : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p v),
    Thm61Hyp p v Λ B → Thm61Concl p v B.toBoundaryData

/-- Conclusion of Theorem 6.2 at rank `p` and level `v` (form `(E10)`): for every
`k ∈ {1, p + 2, …, v}`, `r_k` vanishes identically on `A_{v+1} = {z_1 = ⋯ = z_v = 0}`. -/
def Thm62Concl {n : ℕ} (p v : ℕ) (D : BoundaryData n) : Prop :=
  ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z ∈ tailSubspace n v, D.r k z = 0

/-- Level statement `(6.2)_v` (`c84:aux:W4-def-predicate` (2)): Theorem 6.2 (form `(E10)`) holds at
rank `p` and level `v` across all ambient dimensions `n`. -/
def Level62 (p v : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p v),
    Thm61Hyp p v Λ B → Thm62Concl p v B.toBoundaryData

theorem Thm61Hyp.two_le_n {n p v : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p v}
    (h : Thm61Hyp p v Λ B) : 2 ≤ n := by
  have := B.hpv; have := h.hv; omega

theorem Thm61Hyp.normalizedSystem {n p v : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p v}
    (h : Thm61Hyp p v Λ B) : B ∈ NormalizedSystem p v Λ :=
  ⟨h.isStandard, h.isHomog, h.isPsh, h.isNormalized⟩

theorem Thm61Concl.r1 {n p v : ℕ} {D : BoundaryData n} (hn : 0 < n) (h : Thm61Concl p v D) :
    IsTailFree v (D.r ⟨0, hn⟩) :=
  h ⟨0, hn⟩ (zero_isActiveSystemIdx hn p v)

theorem Thm61Concl.rk {n p v : ℕ} {D : BoundaryData n} (h : Thm61Concl p v D)
    {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    IsTailFree v (D.r k) :=
  h k (isActiveSystemIdx_of_between hk1 hkv)

theorem thm62Concl_iff_tailProj {n p v : ℕ} {D : BoundaryData n} :
    Thm62Concl p v D ↔
      ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n, D.r k (tailProj v z) = 0 := by
  unfold Thm62Concl
  constructor
  · intro h k hk
    exact forall_tailSubspace_iff_forall_tailProj.mp (h k hk)
  · intro h k hk
    exact forall_tailSubspace_iff_forall_tailProj.mpr (h k hk)

/-! ## 2. `(6.3)_v` (`c84:thm:6.3` with pivot hypothesis `(3')`, Erratum `c84:aux:W4-err-63`) -/

/-- Build a `BoundaryData n` tuple for Theorem 6.3 from functions `r`, `(1,0)` fields `L`, weight
`Λ` (setting `c := Λ.toRealTuple`), words `w`, and `{Re, Im}` choices `useIm`. -/
noncomputable def thm63BoundaryData {n : ℕ} (r : Fin n → Cn n → ℝ) (L : Fin n → VField n)
    (Λ : Weight n) (w : Fin n → Word n) (useIm : Fin n → Bool) : BoundaryData n where
  r := r
  L := L
  c := Λ.toRealTuple
  w := w
  useIm := useIm

/-- Bundled hypotheses `(1)`, `(2)`, `(3)`, `(3')`, `(4)` of Catlin's Theorem 6.3 (with Erratum
`c84:aux:W4-err-63` supplying `(3')`) at rank `p` and level `v` (`p + 1 ≤ v ≤ n`) on an open set
`U ⊆ ℂⁿ` around `z₀` (`c84:thm:6.3`). -/
structure Thm63Hyp {n : ℕ} (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ) (Λ : Weight n)
    (D : BoundaryData n) : Prop where
  /-- Level lower bound `p + 1 ≤ v`. -/
  hpv : p + 1 ≤ v
  /-- Level upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Base point `z₀ ∈ U`. -/
  hz₀ : z₀ ∈ U
  /-- Smoothness of `r_{p+2}, …, r_v` on `U` (`r_1` smoothness is part of `r1_def`). -/
  rk_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiffOn ℝ ∞ (D.r k) U
  /-- Smoothness of `L_2, …, L_n` (`1 ≤ j.val`) on `U`. -/
  Lj_smooth : ∀ j : Fin n, 1 ≤ j.val → ContDiffOn ℝ ∞ (D.L j) U
  /-- `Λ ∈ Γ_{n, v+1}` (holds automatically for any `Λ ∈ Γ_n` when `v = n` or `v = n - 1`). -/
  inGammaNV : Λ.InGammaNV (v + 1)
  /-- `Λ` is finite with `λ_1 = 1`, `λ_2 = ⋯ = λ_{p+1} = 2`, and `λ_i ≥ 3` for `i ≥ p + 2`. -/
  isStandard : IsStandardWeight p Λ
  /-- `D.c` records `λ_{p+2}, …, λ_v` (`D.c j = Λ.toRealTuple j` for `p + 1 ≤ j.val < v`). -/
  c_eq : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → D.c j = Λ.toRealTuple j
  /-- `(1)` `r_1(z₀) = 0`. -/
  r1_zero : D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩ z₀ = 0
  /-- `(1)` `U` is open, `r_1 ∈ C^∞(U; ℝ)`, and `dr_1 ≠ 0` on `U`. -/
  r1_def : IsLocalDefining U (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩)
  /-- `(1)` `r_1` is Levi pseudoconvex near `z₀`. -/
  r1_psc : LeviPscNear U (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩) z₀
  /-- `(1)` Invertibility of `(a_{ij}(z₀))_{2 ≤ i, j ≤ p + 1}` where `a_{ij} = ∂∂̄r_1(L_i, L̄_j)`. -/
  levi_special_inv : IsUnit (Matrix.of fun (i j : Fin p) =>
    CVField.ddbar
      (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
      (CVField.ofHol (D.L ⟨i.val + 1, by omega⟩))
      (CVField.ofBar (D.L ⟨j.val + 1, by omega⟩)) z₀).det
  /-- `(1)` `a_{ij}(z₀) = 0` for `2 ≤ i, j ≤ n` whenever `i > p + 1` or `j > p + 1`. -/
  levi_nonspecial_zero_at : ∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val →
    (p + 1 ≤ i.val ∨ p + 1 ≤ j.val) →
    CVField.ddbar
      (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
      (CVField.ofHol (D.L i)) (CVField.ofBar (D.L j)) z₀ = 0
  /-- `(1)` `a_{ij} ≡ 0` on `U` whenever `2 ≤ j ≤ p + 1 < i ≤ n`. -/
  levi_mixed_zero_on : ∀ i j : Fin n, p + 1 ≤ i.val → 1 ≤ j.val → j.val ≤ p → ∀ z ∈ U,
    CVField.ddbar
      (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
      (CVField.ofHol (D.L i)) (CVField.ofBar (D.L j)) z = 0
  /-- `(2)` `L_j r_k ≡ 0` on `U` whenever `k ∈ {1, p + 2, …, v}`, `2 ≤ j ≤ n`, and `k < j`. -/
  tang_lower : ∀ k j : Fin n, IsActiveSystemIdx p v k → 1 ≤ j.val → k.val < j.val →
    ∀ z ∈ U, (D.L j).apply (cplx (D.r k)) z = 0
  /-- `(2)` `L_2(z₀), …, L_n(z₀)` are `ℂ`-linearly independent in `ℂⁿ`. -/
  fields_linIndep : LinearIndependent ℂ (fun i : {j : Fin n // 1 ≤ j.val} => D.L i.1 z₀)
  /-- `(3)` For `p + 2 ≤ j ≤ v`, `w_j` is an ordered `[p + 2, j]`-word whose first letter has index
  `j` and whose `Λ`-weight `∑_{k = p+2}^j l_k(w_j) / λ_k` equals `1`. -/
  word_props : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
    (D.w j).IsStepWord p j ∧
    (D.w j).IsOrdered ∧
    (D.w j).head?.map Prod.fst = some j ∧
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
      ((D.w j).countIdx k : ℝ) * Λ.recip k) = 1
  /-- `(3)` `(ℒ(w_j; L_{p+2}, …, L_j) ∂r_1)(z₀) ≠ 0` for `p + 2 ≤ j ≤ v`. -/
  word_eval_ne_zero : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
    evalListD
      (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
      (Word.realize D.L (D.w j)) z₀ ≠ 0
  /-- `(3)` `r_j = ε_j(ℒ(w_j'; L_{p+2}, …, L_j) ∂r_1)` on `U` for `p + 2 ≤ j ≤ v`. -/
  rj_eq : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v → ∀ z ∈ U,
    D.r j z = realPartChoice (D.useIm j)
      (evalListD
        (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
        (Word.realize D.L (D.w j).tail) z)
  /-- `(3')` Repaired pivot condition `(L_j r_j)(z₀) ≠ 0` for `p + 2 ≤ j ≤ v`
  (Erratum `c84:aux:W4-err-63`). -/
  pivot_ne_zero : ∀ j : Fin n, p + 1 ≤ j.val → j.val < v →
    (D.L j).apply (cplx (D.r j)) z₀ ≠ 0
  /-- `(4)` Every ordered `[p + 2, n]`-word `w` with `∑_{k = p+2}^n l_k(w) / λ_k < 1` satisfies
  `(ℒ(w; L_{p+2}, …, L_n) ∂r_1)(z₀) = 0`. -/
  subweight_lists_zero : ∀ w : Word n,
    w.IsRangeWord (p + 1) (n - 1) →
    w.IsOrdered →
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
      (w.countIdx k : ℝ) * Λ.recip k) < 1 →
    evalListD
      (cplx (D.r ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (le_trans hpv hvn)⟩))
      (Word.realize D.L w) z₀ = 0

/-- Conclusion of Theorem 6.3 (`c84:thm:6.3`): `D` forms a boundary system `B` of rank `p` and
codimension `n - v` for `r_1` at `z₀` on `U` with `𝒞^v(B) = (λ_1, …, λ_v)`, and if `v < n` then
`c*_{v+1}(B; z₀) ≥ λ_{v+1}`. -/
def Thm63Concl {n : ℕ} (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ) (Λ : Weight n)
    (D : BoundaryData n) : Prop :=
  ∃ B : BoundarySystem n U z₀ p v,
    B.toBoundaryData = D ∧
    commutatorMultitypeV B = Λ.prefixTuple v ∧
    ∀ hv : v < n, Λ ⟨v, hv⟩ ≤ D.cStar U p v z₀

/-- Level statement `(6.3)_v` (`c84:aux:W4-def-predicate` (3)): Theorem 6.3 holds at rank `p` and
level `v` across all ambient dimensions `n ≥ v`, open sets `U ⊆ ℂⁿ`, base points `z₀ ∈ U`, and
standard weights `Λ`. -/
def Level63 (p v : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (Λ : Weight n) (D : BoundaryData n),
    Thm63Hyp U z₀ p v Λ D → Thm63Concl U z₀ p v Λ D

/-! ### Theorem 6.3 API (automatic `v = n` weight clause and `(BS2)(b)` word consequences) -/

theorem Thm63Hyp.hn {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ} {Λ : Weight n}
    {D : BoundaryData n} (h : Thm63Hyp U z₀ p v Λ D) : 0 < n := by
  have := h.hpv; have := h.hvn; omega

/-- At top level `v = n`, `Λ.InGammaNV (n + 1)` holds automatically for every `Λ : Weight n`. -/
theorem inGammaNV_succ_self {n : ℕ} (Λ : Weight n) : Λ.InGammaNV (n + 1) := by
  intro i _ hi _
  omega

/-- Key arithmetic bridge for `c84:aux:W4-63-partI` Step 4(b): Clause `(3)` together with
`IsStandardWeight p Λ` implies that `D.w j` has length `≥ 3`, is `j`-admissible with respect to
`D.c`, and satisfies `(D.w j).cVal p j D.c = D.c j`. -/
theorem Thm63Hyp.word_bs2_b {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ} {Λ : Weight n}
    {D : BoundaryData n} (h : Thm63Hyp U z₀ p v Λ D) {j : Fin n}
    (hj1 : p + 1 ≤ j.val) (hjv : j.val < v) :
    3 ≤ (D.w j).length ∧
    (D.w j).IsOrdered ∧
    (D.w j).IsAdmissible p j D.c ∧
    (D.w j).cVal p j D.c = D.c j ∧
    evalListD (cplx (D.r ⟨0, h.hn⟩)) (Word.realize D.L (D.w j)) z₀ ≠ 0 := by
  rcases h.word_props j hj1 hjv with ⟨hstep, hord, hhead, hsum⟩
  have hcnt_pos : 1 ≤ (D.w j).countIdx j := by
    cases hw : D.w j with
    | nil => simp [hw] at hhead
    | cons xb rest =>
      have hfst : xb.1 = j := by simpa [hw] using hhead
      simp [Word.countIdx, hfst]
  have hrec_pos : 0 < Λ.recip j :=
    (Λ.isFinite_iff_recip_pos.mp h.isStandard.isFinite) j
  have hsplit :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
        ((D.w j).countIdx k : ℝ) * Λ.recip k) =
      (D.w j).lowerWeightSum p j D.c + ((D.w j).countIdx j : ℝ) * Λ.recip j := by
    have hlow : (D.w j).lowerWeightSum p j D.c =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < j.val),
          ((D.w j).countIdx k : ℝ) * Λ.recip k := by
      unfold Word.lowerWeightSum
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases Finset.mem_filter.mp hk with ⟨_, hk1, hkj⟩
      have hkv : k.val < v := lt_trans hkj hjv
      rw [h.c_eq k hk1 hkv]
      simp [Weight.toRealTuple, div_eq_mul_inv]
    rw [hlow]
    have hset : Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val) =
        insert j (Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < j.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk1, hkj⟩
        rcases eq_or_lt_of_le hkj with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hk1, hlt⟩
      · rintro (rfl | ⟨hk1, hlt⟩)
        · exact ⟨hj1, le_rfl⟩
        · exact ⟨hk1, le_of_lt hlt⟩
    have hj_notMem : j ∉ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < j.val) := by
      simp
    rw [hset, Finset.sum_insert hj_notMem, add_comm]
  have hterm_pos : 0 < ((D.w j).countIdx j : ℝ) * Λ.recip j := by
    have h1 : (1 : ℝ) ≤ ((D.w j).countIdx j : ℝ) := by exact_mod_cast hcnt_pos
    exact mul_pos (by linarith) hrec_pos
  have hlow_lt : (D.w j).lowerWeightSum p j D.c < 1 := by
    linarith
  have hadm : (D.w j).IsAdmissible p j D.c := ⟨hstep, hcnt_pos, hlow_lt⟩
  have hcval : (D.w j).cVal p j D.c = D.c j := by
    unfold Word.cVal
    have h1sub : 1 - (D.w j).lowerWeightSum p j D.c =
        ((D.w j).countIdx j : ℝ) * Λ.recip j := by linarith
    have hcnt_ne : ((D.w j).countIdx j : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ ((D.w j).countIdx j : ℝ) := by exact_mod_cast hcnt_pos
      linarith
    rw [h1sub, h.c_eq j hj1 hjv, Weight.toRealTuple, div_mul_eq_div_div, div_self hcnt_ne,
      one_div]
  have hlen3 : 3 ≤ (D.w j).length := by
    have hsum_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
        ((D.w j).countIdx k : ℝ) * Λ.recip k) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
          ((D.w j).countIdx k : ℝ) * (3 : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : p + 1 ≤ k.val := (Finset.mem_filter.mp hk).2.1
      exact mul_le_mul_of_nonneg_left (h.isStandard.recip_le_third hk1) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, ← Nat.cast_sum] at hsum_le
    have hcnt_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
        (D.w j).countIdx k) ≤ (D.w j).length := by
      have hdisj : ∀ l : Word n,
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
            Word.countIdx l k) ≤ l.length := by
        intro l
        induction l with
        | nil => simp [Word.countIdx]
        | cons x xs ih =>
          have hstep_cons : ∀ k : Fin n,
              Word.countIdx (x :: xs) k = (if x.1 = k then 1 else 0) + Word.countIdx xs k := by
            intro k
            by_cases hxk : x.1 = k <;> simp [Word.countIdx, hxk, add_comm]
          simp only [hstep_cons, Finset.sum_add_distrib, _root_.List.length_cons]
          have hhead_le : (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
              if x.1 = k then 1 else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq]
            split_ifs <;> omega
          omega
      exact hdisj (D.w j)
    have hcnt_le_real : ((∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
        (D.w j).countIdx k : ℕ) : ℝ) ≤ ((D.w j).length : ℝ) := by
      exact_mod_cast hcnt_le
    have h1_le : (1 : ℝ) ≤ ((D.w j).length : ℝ) * (3 : ℝ)⁻¹ := by
      calc (1 : ℝ) = ∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val ≤ j.val),
              ((D.w j).countIdx k : ℝ) * Λ.recip k := hsum.symm
        _ ≤ _ := hsum_le
        _ ≤ ((D.w j).length : ℝ) * (3 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcnt_le_real (by norm_num)
    have h3_le : (3 : ℝ) ≤ ((D.w j).length : ℝ) := by linarith
    exact_mod_cast h3_le
  exact ⟨hlen3, hord, hadm, hcval, h.word_eval_ne_zero j hj1 hjv⟩

/-! ## 3. `(6.4)_v` (`c84:thm:6.4`, full non-strict form `(E11)`) -/

/-- Bundled hypotheses of Theorem 6.4 (W2's full non-strict statement `(E11)` with `λ_v ≤ λ` and
`Λ = (λ_1, …, λ_v, λ, …, λ) ∈ Γ_{n, v+1}`) at rank `p` and level `v` (`c84:thm:6.4`). -/
structure Thm64Hyp {n N : ℕ} (p v : ℕ) (Λ₀ : Weight n) (ε : ℝ)
    (F : ParamFamily n N p v) (lam : ℝ) (Λ : Weight n) : Prop where
  /-- Strictly positive codimension `v < n` (`p + 1 ≤ v ≤ n - 1`). -/
  hv : v < n
  /-- Base weight `Λ₀ ∈ Γ_n` is finite and standard. -/
  isStandard : IsStandardWeight p Λ₀
  /-- Parameter weight scale `ε > 0` in `Λ* = (Λ₀; ε)`. -/
  eps_pos : 0 < ε
  /-- `F ∈ ℋ_{p, n-v}(Λ*)` (`HomogParamFamily n N p v Λ₀.recip ε`). -/
  isHomog : F ∈ HomogParamFamily n N p v Λ₀.recip ε
  /-- Non-strict lower bound `λ_v ≤ λ` (`c84:aux:W4-rem-64`). -/
  lam_ge : Λ₀.toRealTuple ⟨v - 1, by have := F.hpv; have := F.hvn; omega⟩ ≤ lam
  /-- `Λ = (λ_1, …, λ_v, λ, …, λ)` (`Λ ∈ Γ_{n, v+1}`). -/
  Λ_eq : ∀ i : Fin n, Λ i = if i.val < v then Λ₀ i else (lam : WithTop ℝ)
  /-- `(a)` For every `θ ∈ ℂᴺ`, `𝒞^v(F(θ)) = (λ_1, …, λ_v)`. -/
  slice_commutator : ∀ θ : Cn N, commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple v
  /-- `(a)` For every `θ ∈ ℂᴺ`, `c*_{v+1}(F(θ); 0) ≥ λ`. -/
  slice_cStar : ∀ θ : Cn N, (lam : WithTop ℝ) ≤ (F.slice θ).toBoundaryData.cStar Set.univ p v 0
  /-- `(b)` `F` is normalized in the sense of `(6.1)`–`(6.2)` (`c84:def:param-family` (g)). -/
  isNormalized : F.IsNormalized
  /-- `(c)` `r_1` is plurisubharmonic on `ℂⁿ × ℂᴺ` (`IsPshParam`). -/
  isPsh : IsPshParam (F.r ⟨0, F.hn⟩)

/-- Conclusion of Theorem 6.4 (`c84:thm:6.4`): for every `θ ∈ ℂᴺ`, `F(θ) ∈ 𝒜_{p, n-v}(Λ)`. -/
def Thm64Concl {n N : ℕ} (p v : ℕ) (F : ParamFamily n N p v) (Λ : Weight n) : Prop :=
  ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λ

/-- Level statement `(6.4)_v` (`c84:aux:W4-def-predicate` (4)): Theorem 6.4 (full non-strict form
`(E11)`) holds at rank `p` and level `v` across all `n ≥ v + 1` and all `N ≥ 0`. -/
def Level64 (p v : ℕ) : Prop :=
  ∀ ⦃n N : ℕ⦄ (Λ₀ : Weight n) (ε : ℝ) (F : ParamFamily n N p v) (lam : ℝ) (Λ : Weight n),
    Thm64Hyp p v Λ₀ ε F lam Λ → Thm64Concl p v F Λ

theorem Thm64Hyp.inGammaNV {n N p v : ℕ} {Λ₀ : Weight n} {ε : ℝ} {F : ParamFamily n N p v}
    {lam : ℝ} {Λ : Weight n} (h : Thm64Hyp p v Λ₀ ε F lam Λ) : Λ.InGammaNV (v + 1) := by
  intro i j hi hj
  have hni : ¬ i.val < v := by omega
  have hnj : ¬ j.val < v := by omega
  rw [h.Λ_eq i, h.Λ_eq j]
  simp [hni, hnj]

theorem Thm64Hyp.isFinite_target {n N p v : ℕ} {Λ₀ : Weight n} {ε : ℝ} {F : ParamFamily n N p v}
    {lam : ℝ} {Λ : Weight n} (h : Thm64Hyp p v Λ₀ ε F lam Λ) : Λ.IsFinite := by
  intro i
  rw [h.Λ_eq i]
  by_cases hi : i.val < v
  · simp only [hi, ↓reduceIte]
    exact h.isStandard.isFinite i
  · simp [hi]

/-- Direct instantiation of `Level64 p v` when `Λ = extendWeight n (prefixWeight v Λ₀) hlam`. -/
theorem Level64.apply_extendWeight {p v n N : ℕ} (h64 : Level64 p v)
    {Λ₀ : Weight n} (hStd : IsStandardWeight p Λ₀) {ε : ℝ} (hε : 0 < ε)
    {F : ParamFamily n N p v} (hv : v < n)
    (hHomog : F ∈ HomogParamFamily n N p v Λ₀.recip ε)
    {lam : ℝ} (hlam : lam ∈ adm (prefixWeight v Λ₀))
    (hC : ∀ θ : Cn N, commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple v)
    (hcStar : ∀ θ : Cn N, (lam : WithTop ℝ) ≤ (F.slice θ).toBoundaryData.cStar Set.univ p v 0)
    (hNorm : F.IsNormalized) (hPsh : IsPshParam (F.r ⟨0, F.hn⟩)) :
    Thm64Concl p v F (extendWeight n (prefixWeight v Λ₀) hlam) := by
  have hv0 : 0 < v := Nat.zero_lt_of_lt F.hpv
  have hle_pref : (prefixWeight v Λ₀).toRealTuple ⟨v - 1, by omega⟩ ≤ lam :=
    last_le_of_mem_adm hv0 hlam
  have hpref_eq : (prefixWeight v Λ₀).toRealTuple ⟨v - 1, by omega⟩ =
      Λ₀.toRealTuple ⟨v - 1, by omega⟩ := by
    have hlt : v - 1 < n := by omega
    simp [Weight.toRealTuple, Weight.recip, hlt]
  refine h64 Λ₀ ε F lam (extendWeight n (prefixWeight v Λ₀) hlam)
    ⟨hv, hStd, hε, hHomog, hpref_eq ▸ hle_pref, fun i => ?_, hC, hcStar, hNorm, hPsh⟩
  by_cases hi : i.val < v
  · rw [extendWeight_apply_of_lt _ hlam i hi, prefixWeight_apply_of_lt Λ₀ ⟨i.val, hi⟩ i.isLt]
    simp [hi]
  · rw [extendWeight_apply_of_ge _ hlam i (not_lt.mp hi)]
    simp [hi]

/-! ## 4. `(2.2a)_v` and `(2.2b)_v` (`c84:thm:2.2`) -/

/-- Level statement `(2.2a)_v` (`c84:aux:W4-def-predicate` (5)): for every boundary system `B` of
rank `p` and codimension `n - v` (`n ≥ v`) with `r_1` Levi pseudoconvex near `z₀`,
`𝒞^v(B) = ℳ^v(z₀)`. -/
def Level22a (p v : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (B : BoundarySystem n U z₀ p v),
    LeviPscNear U B.r1 z₀ →
    commutatorMultitypeV B = multitypePrefix v B.r1 z₀

/-- Level statement `(2.2b)_v` (`c84:aux:W4-def-predicate` (6)): for every boundary system `B` of
rank `p` and codimension `n - v ≥ 1` (`v < n`) with `r_1` Levi pseudoconvex near `z₀`,
`m_{v+1}(z₀) = c*_{v+1}(B; z₀)`. -/
def Level22b (p v : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (hv : v < n) (U : Set (Cn n)) (z₀ : Cn n) (B : BoundarySystem n U z₀ p v),
    LeviPscNear U B.r1 z₀ →
    multitype B.r1 z₀ ⟨v, hv⟩ = B.toBoundaryData.cStar U p v z₀

/-- Combining `(2.2a)_v` and `(2.2b)_v` identifies the `(v + 1)`-th commutator multitype
`𝒞^{v+1}(B)` with `ℳ^{v+1}(z₀)` (`c84:thm:2.2`). -/
theorem commutatorMultitypeSucc_eq_multitypePrefix {p v n : ℕ}
    (ha : Level22a p v) (hb : Level22b p v)
    {U : Set (Cn n)} {z₀ : Cn n} (B : BoundarySystem n U z₀ p v)
    (hpsc : LeviPscNear U B.r1 z₀) :
    commutatorMultitypeSucc B = multitypePrefix (v + 1) B.r1 z₀ := by
  have h1 := ha U z₀ B hpsc
  have hget_eq : ∀ i : Fin (v + 1),
      (commutatorMultitypeSucc B).get i = (multitypePrefix (v + 1) B.r1 z₀).get i := by
    intro i
    by_cases hi : i.val < v
    · rw [commutatorMultitypeSucc_get_of_lt B i hi]
      have hget := congrArg (fun T => WeightTuple.get T ⟨i.val, hi⟩) h1
      rw [commutatorMultitypeV_get] at hget
      have hijn : i.val < n := lt_of_lt_of_le hi B.hvn
      simpa [multitypePrefix, Weight.prefixTuple, hijn] using hget
    · have hiv : i.val = v := by omega
      have hilast : i = ⟨v, Nat.lt_succ_self v⟩ := Fin.ext hiv
      subst hilast
      rw [commutatorMultitypeSucc_last]
      by_cases hvn : v < n
      · simp only [commutatorNextEntry, hvn, ↓reduceIte]
        have h2 := hb hvn U z₀ B hpsc
        simpa [multitypePrefix, Weight.prefixTuple, hvn] using h2.symm
      · simp [commutatorNextEntry, hvn, multitypePrefix, Weight.prefixTuple]
  exact congrArg toLex (funext hget_eq)

/-! ## 5. Single-level bundle `LevelAt` and master predicate `levelPredicate` (`P_p(η)`) -/

/-- Conjunction of the six statements `(6.1)_v`, `(6.2)_v`, `(6.3)_v`, `(6.4)_v`, `(2.2a)_v`,
`(2.2b)_v` at rank `p` and a single level `v` (Definition 10.14). -/
structure LevelAt (p v : ℕ) : Prop where
  /-- `(6.1)_v` (`c84:thm:6.1`). -/
  thm61 : Level61 p v
  /-- `(6.2)_v` (`c84:thm:6.2`, form `(E10)`). -/
  thm62 : Level62 p v
  /-- `(6.3)_v` (`c84:thm:6.3` with `(3')`). -/
  thm63 : Level63 p v
  /-- `(6.4)_v` (`c84:thm:6.4`, full non-strict form `(E11)`). -/
  thm64 : Level64 p v
  /-- `(2.2a)_v` (`c84:thm:2.2` (a)). -/
  thm22a : Level22a p v
  /-- `(2.2b)_v` (`c84:thm:2.2` (b)). -/
  thm22b : Level22b p v

/-- [c84:aux:W4-def-predicate] The master induction predicate `P_p(η)` (Definition 10.14): for rank
`p : ℕ` and level bound `η : ℕ`, the conjunction of `(6.1)_v`, `(6.2)_v`, `(6.3)_v`, `(6.4)_v`,
`(2.2a)_v`, and `(2.2b)_v` (`LevelAt p v`) for all `v` with `p + 1 ≤ v` and `v ≤ η`. At `η = p`
(and for any `η ≤ p`), the index range is empty and `levelPredicate p η` holds vacuously. -/
def levelPredicate (p η : ℕ) : Prop :=
  ∀ v : ℕ, p + 1 ≤ v → v ≤ η → LevelAt p v

/-! ### Junk-level (`v ≤ p`), base (`η ≤ p`), monotonicity, projection, and step API -/

theorem level61_of_le_p {p v : ℕ} (hv : v ≤ p) : Level61 p v :=
  fun _ _ B _ => absurd B.hpv (by omega)

theorem level62_of_le_p {p v : ℕ} (hv : v ≤ p) : Level62 p v :=
  fun _ _ B _ => absurd B.hpv (by omega)

theorem level63_of_le_p {p v : ℕ} (hv : v ≤ p) : Level63 p v :=
  fun _ _ _ _ _ h => absurd h.hpv (by omega)

theorem level64_of_le_p {p v : ℕ} (hv : v ≤ p) : Level64 p v :=
  fun _ _ _ _ F _ _ _ => absurd F.hpv (by omega)

theorem level22a_of_le_p {p v : ℕ} (hv : v ≤ p) : Level22a p v :=
  fun _ _ _ B _ => absurd B.hpv (by omega)

theorem level22b_of_le_p {p v : ℕ} (hv : v ≤ p) : Level22b p v :=
  fun _ _ _ _ B _ => absurd B.hpv (by omega)

theorem levelAt_of_le_p {p v : ℕ} (hv : v ≤ p) : LevelAt p v :=
  ⟨level61_of_le_p hv, level62_of_le_p hv, level63_of_le_p hv,
   level64_of_le_p hv, level22a_of_le_p hv, level22b_of_le_p hv⟩

/-- For `η ≤ p`, `P_p(η)` is the empty conjunction (`True`). -/
theorem levelPredicate_of_le {p η : ℕ} (hη : η ≤ p) : levelPredicate p η :=
  fun _ hpv hvη => absurd hpv (by omega)

/-- Base case of the master induction (`c84:thm:induction` Step 2): `P_p(p)` holds. -/
@[simp] theorem levelPredicate_base (p : ℕ) : levelPredicate p p :=
  levelPredicate_of_le le_rfl

theorem levelPredicate.mono {p η₁ η₂ : ℕ} (h : η₁ ≤ η₂) (hP : levelPredicate p η₂) :
    levelPredicate p η₁ :=
  fun v hpv hv => hP v hpv (le_trans hv h)

theorem levelPredicate.thm61 {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level61 p v :=
  (hP v hpv hvη).thm61

theorem levelPredicate.thm62 {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level62 p v :=
  (hP v hpv hvη).thm62

theorem levelPredicate.thm63 {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level63 p v :=
  (hP v hpv hvη).thm63

theorem levelPredicate.thm64 {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level64 p v :=
  (hP v hpv hvη).thm64

theorem levelPredicate.thm22a {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level22a p v :=
  (hP v hpv hvη).thm22a

theorem levelPredicate.thm22b {p η v : ℕ} (hP : levelPredicate p η) (hpv : p + 1 ≤ v)
    (hvη : v ≤ η) : Level22b p v :=
  (hP v hpv hvη).thm22b

/-- Inductive step decomposition (`c84:aux:W4-step`): for `η ≥ p + 1`,
`P_p(η) ↔ P_p(η - 1) ∧ LevelAt p η`. -/
theorem levelPredicate_succ_iff {p η : ℕ} (hη : p + 1 ≤ η) :
    levelPredicate p η ↔ levelPredicate p (η - 1) ∧ LevelAt p η := by
  constructor
  · intro hP
    exact ⟨hP.mono (Nat.sub_le η 1), hP η hη le_rfl⟩
  · rintro ⟨hPrev, hTop⟩ v hpv hvη
    rcases eq_or_lt_of_le hvη with rfl | hlt
    · exact hTop
    · exact hPrev v hpv (by omega)

end Catlin.C84.W4

import Mathlib
import Catlin.C84.W1b.HypW
import Catlin.C84.W1a.Truncation

set_option autoImplicit false

/-!
# Catlin.C84.W1c.HypT

Standing truncation hypothesis `(T_v)` for Catlin 1984 §4 (blueprint convention `c84:conv:W1-T`,
Catlin 1984, pp. 543–548, incorporating Erratum `c84:err:W1-p544`).

* `HypT Λ B`: for a weight `Λ : Weight n` and a boundary system `B : BoundarySystem n U 0 p v`
  of rank `p` and codimension `n - v` about `0 ∈ ℂⁿ` (`p + 1 ≤ v ≤ n`), `(Λ, B)` satisfies
  `HypWv Λ B` (`HypW p Λ` together with `r_k ∈ 𝒜(1/λ_k; Λ)` for `k = 1, p + 2, …, v`, Catlin's
  (4.2)) and `Λ` is finite (`Λ.IsFinite`, i.e. `∀ i, λ_i < ∞`).
* Membership `Λ ∈ Γ_{n,v+1}` (`Λ.InGammaNV (v + 1)`) is intentionally **not** part of `HypT`: per
  convention `c84:conv:W1-T`, it is added explicitly in the results that use it (`c84:aux:W1-trunc-T`,
  `c84:aux:W1-homog-unique`, `c84:aux:W1-homog-lift`, `c84:prop:4.4`).
* Truncations `r̃_k`, `L̃_k`, `L̃`, `ℒ̃`, and `B̃_v` are given by `truncPolyR`, `truncFunR`,
  `truncSpecialField`, `truncStepField`, `truncWordList`, and `truncation` (`c84:def:truncation`).

Index convention:
* `⟨0, B.hn⟩ : Fin n` corresponds to blueprint index `1` (`r_1`, `λ_1 = 1`).
* `j : Fin n` with `1 ≤ j.val ∧ j.val ≤ p` corresponds to `2 ≤ j ≤ p + 1` (`L_j`, `λ_j = 2`).
* `k : Fin n` with `p + 1 ≤ k.val ∧ k.val < v` corresponds to `p + 2 ≤ k ≤ v` (`r_k`, `L_k`, `λ_k ≥ 3`).
* When `hv : v < n` (`v ≤ n - 1`), `⟨v, hv⟩ : Fin n` corresponds to step index `v + 1` (`λ_{v+1}`).
-/

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:conv:W1-T] Standing truncation hypothesis `(T_v)` (Catlin 1984 §4, Convention 4.1):
`Λ ∈ Γ_n` is finite and satisfies `(W)` (`c84:conv:W1-W`), and `B` (`p + 1 ≤ v ≤ n`) is a
boundary system about `0 ∈ ℂⁿ` with `r_k ∈ 𝒜(1/λ_k; Λ)` for `k = 1, p + 2, …, v` (Catlin's (4.2)).
Membership `Λ ∈ Γ_{n,v+1}` is not part of `(T_v)` and is added explicitly where used; truncations
are given by `Catlin.C84.truncation` (`c84:def:truncation`). -/
structure HypT {U : Set (Cn n)} {p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n U 0 p v) : Prop where
  /-- Standing system weight hypothesis `(W_v)` (`c84:conv:W1-W`): `(W)` at rank `p` together with
  `r_k ∈ 𝒜(1/λ_k; Λ)` for `k = 1, p + 2, …, v` (Catlin's (4.2)). -/
  hypWv : HypWv Λ B
  /-- Finiteness of the weight `Λ` (`∀ i, λ_i < ∞`, Erratum `c84:err:W1-p544`). -/
  isFinite : Λ.IsFinite

/-! ### Finite-weight, `Γ_{n,m}`, and truncation helpers -/

/-- When `m > n`, `Λ.InGammaNV m` holds vacuously for every `Λ : Weight n`. -/
theorem Weight.inGammaNV_of_gt {m : ℕ} (hm : n < m) (Λ : Weight n) : Λ.InGammaNV m := by
  intro i _ hi _
  omega

/-- Every `Λ : Weight n` satisfies `Λ.InGammaNV (n + 1)` (`Γ_{n,n+1} = Γ_n`). -/
@[simp] theorem Weight.inGammaNV_succ_self (Λ : Weight n) : Λ.InGammaNV (n + 1) :=
  Λ.inGammaNV_of_gt (Nat.lt_succ_self n)

/-- For a finite weight `Λ`, a monomial `z^α z̄^β` has `Λ`-weight `0` iff `(α, β) = (0, 0)`
(`c84:aux:W1-pi-calculus` Step 1). -/
theorem Weight.IsFinite.wt_eq_zero_iff {Λ : Weight n} (hfin : Λ.IsFinite)
    {α β : Fin n → ℕ} : wt Λ.recip α β = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro h0
    have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Weight.isFinite_iff_recip_pos Λ).mp hfin
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ((α i : ℝ) + (β i : ℝ)) * Λ.recip i :=
      fun i _ => mul_nonneg (by positivity) (le_of_lt (hpos i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
    have hsum_zero : ∀ i : Fin n, (α i : ℝ) + (β i : ℝ) = 0 := fun i =>
      (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (ne_of_gt (hpos i))
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have hi := hsum_zero i
      have ha : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ (β i : ℝ) := Nat.cast_nonneg _
      have ha0 : (α i : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp ha0
    · have hi := hsum_zero i
      have ha : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ (β i : ℝ) := Nat.cast_nonneg _
      have hb0 : (β i : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp hb0
  · rintro ⟨rfl, rfl⟩
    exact wt_zero Λ.recip

/-- When `Λ` is not finite, `truncPolyR Λ D k = 0` (the fallback value of `pi` in `Hclass.lean`). -/
theorem truncPolyR_eq_zero_of_not_isFinite {Λ : Weight n} (h : ¬ Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) : truncPolyR Λ D k = 0 :=
  pi_of_not_pos (fun hpos => h ((Weight.isFinite_iff_recip_pos Λ).mpr hpos)) _ _

/-- When `Λ` is not finite, `truncFunR Λ D k = 0` on `ℂⁿ`. -/
theorem truncFunR_eq_zero_of_not_isFinite {Λ : Weight n} (h : ¬ Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) : truncFunR Λ D k = 0 := by
  funext z
  simp [truncFunR, truncPolyR_eq_zero_of_not_isFinite h, Poly.toFn, Poly.zeval]

/-- When `Λ` is not finite, `truncSpecialField Λ D k = 0`. -/
theorem truncSpecialField_eq_zero_of_not_isFinite {Λ : Weight n} (h : ¬ Λ.IsFinite)
    (D : BoundaryData n) (k : Fin n) : truncSpecialField Λ D k = 0 := by
  have hμ : ¬ ∀ i : Fin n, 0 < Λ.recip i :=
    fun hpos => h ((Weight.isFinite_iff_recip_pos Λ).mpr hpos)
  ext z j
  change piFn Λ.recip (Λ.recip j - Λ.recip k) ((D.L k).coeff j) z = 0
  simp [piFn, pi_of_not_pos hμ, Poly.toFn, Poly.zeval]

/-- When `Λ` is not finite, `truncStepField Λ v L = 0`. -/
theorem truncStepField_eq_zero_of_not_isFinite {Λ : Weight n} (h : ¬ Λ.IsFinite)
    (v : ℕ) (L : VField n) : truncStepField Λ v L = 0 := by
  have hμ : ¬ ∀ i : Fin n, 0 < Λ.recip i :=
    fun hpos => h ((Weight.isFinite_iff_recip_pos Λ).mpr hpos)
  by_cases hv : v < n
  · ext z j
    simp only [truncStepField, hv, ↓reduceDIte]
    change piFn Λ.recip (Λ.recip j - Λ.recip ⟨v, hv⟩) (L.coeff j) z = 0
    simp [piFn, pi_of_not_pos hμ, Poly.toFn, Poly.zeval]
  · simp [truncStepField, hv]

/-- Unfolding `truncWordList` when `v < n` (`v ≤ n - 1`). -/
@[simp] theorem truncWordList_of_lt (Λ : Weight n) {v : ℕ} (hv : v < n)
    (D : BoundaryData n) (L : VField n) (w : Word n) :
    truncWordList Λ v D L w =
      Word.realizeWith (truncSpecialField Λ D) ⟨v, hv⟩ (truncStepField Λ v L) w := by
  simp [truncWordList, hv]

/-- Unfolding `truncWordList` when `n ≤ v` (in particular `v = n`). -/
@[simp] theorem truncWordList_of_ge (Λ : Weight n) {v : ℕ} (hv : n ≤ v)
    (D : BoundaryData n) (L : VField n) (w : Word n) :
    truncWordList Λ v D L w = Word.realize (truncSpecialField Λ D) w := by
  have hnot : ¬ v < n := not_lt_of_ge hv
  simp [truncWordList, hnot]

/-- For any word `w` whose letter indices are all `< v` (1-based `σ_i ≤ v`, no step letter `L`),
`truncWordList Λ v D L w = Word.realize (truncSpecialField Λ D) w` unconditionally for all `v`
(including both `v < n` and `v = n`, matching the final clause of `c84:lem:4.2`). -/
theorem truncWordList_eq_realize_of_lt_slot (Λ : Weight n) (v : ℕ)
    (D : BoundaryData n) (L : VField n) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < v) :
    truncWordList Λ v D L w = Word.realize (truncSpecialField Λ D) w := by
  by_cases hv : v < n
  · simp only [truncWordList, hv, ↓reduceDIte, Word.realizeWith, Word.realize]
    refine _root_.List.map_congr_left fun xb hxb => ?_
    have hne : xb.1 ≠ ⟨v, hv⟩ := fun heq => ne_of_lt (hw xb hxb) (congrArg Fin.val heq)
    simp [Function.update_of_ne hne]
  · simp [truncWordList, hv]

namespace HypT

variable {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n} {B : BoundarySystem n U 0 p v}

/-! ### Direct projections and dimension bounds -/

/-- Standing weight hypothesis `(W)` (`HypW p Λ`) extracted from `(T_v)`. -/
theorem hypW (h : HypT Λ B) : HypW p Λ :=
  h.hypWv.hypW

/-- Ambient dimension is positive under `(T_v)`. -/
theorem hn (h : HypT Λ B) : 0 < n :=
  h.hypW.hn

/-- `1 ≤ n` under `(T_v)`. -/
theorem one_le_n (h : HypT Λ B) : 1 ≤ n :=
  h.hn

/-- Rank-dimension bound `p + 1 ≤ n` under `(T_v)`. -/
theorem hp (h : HypT Λ B) : p + 1 ≤ n :=
  h.hypW.hp

/-- Boundary-system lower bound `p + 1 ≤ v` under `(T_v)`. -/
theorem hpv (_ : HypT Λ B) : p + 1 ≤ v :=
  B.hpv

/-- Boundary-system upper bound `v ≤ n` under `(T_v)`. -/
theorem hvn (_ : HypT Λ B) : v ≤ n :=
  B.hvn

/-- `(T_v)` has no witnesses in ambient dimension `n = 0`. -/
theorem not_zero_dim {U : Set (Cn 0)} {p v : ℕ} (Λ : Weight 0)
    (B : BoundarySystem 0 U 0 p v) : ¬ HypT Λ B :=
  fun h => HypW.not_zero_dim p Λ h.hypW

/-- `HasBaseWeights p Λ` (`λ_1 = 1`, `λ_2 = ⋯ = λ_{p+1} = 2`) under `(T_v)`. -/
theorem hasBaseWeights (h : HypT Λ B) : HasBaseWeights p Λ :=
  h.hypWv.hasBaseWeights

/-- Primary defining function `r_1 ∈ 𝒜(1/λ_1; Λ)` under `(T_v)`. -/
theorem r1_mem (h : HypT Λ B) : cplx (B.r ⟨0, B.hn⟩) ∈ Aclass Λ.recip (Λ.recip ⟨0, B.hn⟩) :=
  h.hypWv.r1_mem

/-- Primary defining function `r_1 ∈ 𝒜(1; Λ)` with explicit weight `1`. -/
theorem r1_mem_one (h : HypT Λ B) : cplx B.r1 ∈ Aclass Λ.recip 1 :=
  h.hypWv.r1_mem_one

/-- Higher defining functions `r_k ∈ 𝒜(1/λ_k; Λ)` (`p + 2 ≤ k ≤ v`) under `(T_v)`. -/
theorem rk_mem (h : HypT Λ B) :
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k) :=
  h.hypWv.rk_mem

/-- `(T_v)` implies `InAclassSystem Λ B` (Catlin's (4.2)). -/
theorem inAclassSystem (h : HypT Λ B) : InAclassSystem Λ B :=
  h.hypWv.inAclassSystem

/-- `(T_v)` implies `B ∈ AclassSystem U p v Λ` (`B ∈ 𝒜_{p,n-v}(Λ)`). -/
theorem mem_aclassSystem (h : HypT Λ B) : B ∈ AclassSystem U p v Λ :=
  h.hypWv.mem_aclassSystem

/-! ### Constructors and equivalences -/

/-- Unfolding equivalence `HypT Λ B ↔ HypWv Λ B ∧ Λ.IsFinite`. -/
theorem iff_hypWv_and_isFinite : HypT Λ B ↔ HypWv Λ B ∧ Λ.IsFinite :=
  ⟨fun h => ⟨h.hypWv, h.isFinite⟩, fun ⟨hWv, hfin⟩ => ⟨hWv, hfin⟩⟩

/-- Construct `HypT Λ B` from `Λ.IsFinite`, `HypW p Λ`, and `InAclassSystem Λ B`. -/
theorem of_inAclassSystem (hfin : Λ.IsFinite) (hW : HypW p Λ)
    (hA : InAclassSystem Λ B) : HypT Λ B :=
  ⟨HypWv.of_inAclassSystem hW hA, hfin⟩

/-- Construct `HypT Λ B` from `Λ.IsFinite`, `HypW p Λ`, and `B ∈ AclassSystem U p v Λ`. -/
theorem of_mem_aclassSystem (hfin : Λ.IsFinite) (hW : HypW p Λ)
    (hA : B ∈ AclassSystem U p v Λ) : HypT Λ B :=
  of_inAclassSystem hfin hW hA

/-- Equivalence `HypT Λ B ↔ Λ.IsFinite ∧ HypW p Λ ∧ InAclassSystem Λ B`. -/
theorem iff_inAclassSystem :
    HypT Λ B ↔ Λ.IsFinite ∧ HypW p Λ ∧ InAclassSystem Λ B :=
  ⟨fun h => ⟨h.isFinite, h.hypW, h.inAclassSystem⟩,
   fun ⟨hfin, hW, hA⟩ => of_inAclassSystem hfin hW hA⟩

/-- Equivalence `HypT Λ B ↔ Λ.IsFinite ∧ HypW p Λ ∧ B ∈ AclassSystem U p v Λ`. -/
theorem iff_mem_aclassSystem :
    HypT Λ B ↔ Λ.IsFinite ∧ HypW p Λ ∧ B ∈ AclassSystem U p v Λ :=
  iff_inAclassSystem

/-- Construct `HypT Λ B` directly from `Λ.IsFinite`, `λ_j ≥ 3` (`j ≥ p + 2`), and
`B ∈ AclassSystem U p v Λ` (as stated in `c84:prop:4.4`), extracting `p + 1 ≤ n` from `B` and
`HasBaseWeights p Λ` from `AclassSystem`. -/
theorem of_three_le_of_mem_aclassSystem (hfin : Λ.IsFinite)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → (3 : WithTop ℝ) ≤ Λ j)
    (hA : B ∈ AclassSystem U p v Λ) : HypT Λ B :=
  of_mem_aclassSystem hfin (HypW.of_hasBaseWeights (B.hpv.trans B.hvn) hA.1 h3) hA

/-- Construct `HypT Λ B` from `Λ.IsFinite`, `HypW p Λ`, `cplx B.r1 ∈ Aclass Λ.recip 1`, and
`r_k ∈ 𝒜(1/λ_k; Λ)` for `p + 2 ≤ k ≤ v`. -/
theorem of_r1_one (hfin : Λ.IsFinite) (hW : HypW p Λ)
    (hr1 : cplx B.r1 ∈ Aclass Λ.recip 1)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) :
    HypT Λ B :=
  ⟨HypWv.of_r1_one hW hr1 hrk, hfin⟩

/-- Construct `HypT Λ B` when `𝒞^v(B) = Λ^v` (`commutatorMultitypeV B = Λ.prefixTuple v`),
`3 ≤ λ_{p+2}` (if `p + 1 < n`), `Λ.IsFinite`, and the active `r_k` lie in `𝒜(1/λ_k; Λ)`. -/
theorem of_commutatorMultitypeV_eq_prefix (hfin : Λ.IsFinite)
    (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    (h3 : ∀ h : p + 1 < n, (3 : WithTop ℝ) ≤ Λ ⟨p + 1, h⟩)
    (hr1 : cplx B.r1 ∈ Aclass Λ.recip 1)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) :
    HypT Λ B :=
  of_r1_one hfin (HypW.of_commutatorMultitypeV_eq_prefix B hC h3) hr1 hrk

/-- Any homogeneous boundary system on `U` relative to a finite weight `Λ` satisfying `(W)`
satisfies `(T_v)`. -/
theorem of_mem_homogeneousSystemOn (hfin : Λ.IsFinite) (hW : HypW p Λ)
    (hH : B ∈ HomogeneousSystemOn U p v Λ) : HypT Λ B :=
  ⟨HypWv.of_mem_homogeneousSystemOn hW hH, hfin⟩

/-- Any global homogeneous boundary system `B ∈ ℋ_{p,n-v}(Λ)` with `Λ.IsFinite` and `HypW p Λ`
satisfies `(T_v)`. -/
theorem of_mem_homogeneousSystem {B : BoundarySystem n Set.univ 0 p v}
    (hfin : Λ.IsFinite) (hW : HypW p Λ) (hH : B ∈ HomogeneousSystem p v Λ) : HypT Λ B :=
  of_mem_homogeneousSystemOn hfin hW hH

/-! ### Finite-weight and reciprocal consequences under `(T_v)` -/

/-- Every entry of `Λ` is finite (`Λ i ≠ ⊤`) under `(T_v)`. -/
theorem ne_top (h : HypT Λ B) (i : Fin n) : Λ i ≠ ⊤ :=
  h.isFinite i

/-- Every entry of `Λ` satisfies `Λ i < ⊤` under `(T_v)`. -/
theorem lt_top (h : HypT Λ B) (i : Fin n) : Λ i < ⊤ :=
  lt_top_iff_ne_top.mpr (h.ne_top i)

/-- Under `(T_v)`, `Λ` is never the top weight `(∞, …, ∞)`. -/
theorem ne_topWeight (h : HypT Λ B) : Λ ≠ ⊤ :=
  fun htop => h.ne_top ⟨0, B.hn⟩ (by simp [htop])

/-- Every coordinate `j ≥ 2` (`1 ≤ j.val`) satisfies `2 ≤ λ_j` under `(T_v)`
(`c84:prop:4.4` Part D / `c84:aux:W1-psh`). -/
theorem two_le_of_one_le (h : HypT Λ B) {j : Fin n} (hj : 1 ≤ j.val) :
    (2 : WithTop ℝ) ≤ Λ j :=
  h.hypW.two_le_of_one_le hj

/-- Every reciprocal weight `1 / λ_i = Λ.recip i` is strictly positive under `(T_v)`,
discharging the finiteness hypothesis of `zcoeff_pi` in `Catlin/C84/W1a/Hclass.lean`. -/
theorem recip_pos (h : HypT Λ B) : ∀ i : Fin n, 0 < Λ.recip i :=
  (Weight.isFinite_iff_recip_pos Λ).mp h.isFinite

/-- `Λ.recip i ≠ 0` for every coordinate `i` under `(T_v)`. -/
theorem recip_ne_zero (h : HypT Λ B) (i : Fin n) : Λ.recip i ≠ 0 :=
  ne_of_gt (h.recip_pos i)

/-- Under `(T_v)`, `wt Λ.recip α β = 0 ↔ α = 0 ∧ β = 0`. -/
theorem wt_eq_zero_iff (h : HypT Λ B) {α β : Fin n → ℕ} :
    wt Λ.recip α β = 0 ↔ α = 0 ∧ β = 0 :=
  h.isFinite.wt_eq_zero_iff

/-- Under `(T_v)`, any monomial `z^α z̄^β` of `Λ`-weight `1` with positive total degree in
`(z_1, z̄_1)` has `α_1 + β_1 = 1` and vanishes in all coordinates `j ≠ 0`
(`c84:aux:W1-trunc-identities` (f) and `c84:aux:W1-psh` Step 1). -/
theorem wt_eq_one_of_pos_zero (h : HypT Λ B) {α β : Fin n → ℕ}
    (hwt : wt Λ.recip α β = 1) (h0 : 0 < α ⟨0, B.hn⟩ + β ⟨0, B.hn⟩) :
    α ⟨0, B.hn⟩ + β ⟨0, B.hn⟩ = 1 ∧
      ∀ j : Fin n, j ≠ ⟨0, B.hn⟩ → α j = 0 ∧ β j = 0 := by
  classical
  let i₀ : Fin n := ⟨0, B.hn⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * Λ.recip j) (Finset.mem_univ i₀)
  change _ = wt Λ.recip α β at hsplit
  rw [hwt, h.hypW.recip_zero B.hn, mul_one] at hsplit
  have hge1 : (1 : ℝ) ≤ (α i₀ : ℝ) + (β i₀ : ℝ) := by
    have h1 : (1 : ℕ) ≤ α i₀ + β i₀ := h0
    exact_mod_cast h1
  have hterm_nonneg : ∀ j ∈ Finset.univ.erase i₀,
      0 ≤ ((α j : ℝ) + (β j : ℝ)) * Λ.recip j :=
    fun j _ => mul_nonneg (by positivity) (Λ.recip_nonneg j)
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i₀,
      ((α j : ℝ) + (β j : ℝ)) * Λ.recip j :=
    Finset.sum_nonneg hterm_nonneg
  have h0_eq : (α i₀ : ℝ) + (β i₀ : ℝ) = 1 := by linarith
  have hrest_zero : (∑ j ∈ Finset.univ.erase i₀,
      ((α j : ℝ) + (β j : ℝ)) * Λ.recip j) = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hrest_zero
  refine ⟨?_, fun j hj => ?_⟩
  · have hcast : ((α i₀ + β i₀ : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_injective hcast
  · have hmem : j ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hj0 : (α j : ℝ) + (β j : ℝ) = 0 :=
      (mul_eq_zero.mp (hall j hmem)).resolve_right (h.recip_ne_zero j)
    have ha : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ (β j : ℝ) := Nat.cast_nonneg _
    have ha0 : (α j : ℝ) = 0 := by linarith
    have hb0 : (β j : ℝ) = 0 := by linarith
    exact ⟨Nat.cast_eq_zero.mp ha0, Nat.cast_eq_zero.mp hb0⟩

/-- Every entry of `Λ` equals the coercion of its real extraction `Λ.toRealTuple i` under `(T_v)`. -/
@[simp] theorem coe_toRealTuple (h : HypT Λ B) (i : Fin n) :
    ((Λ.toRealTuple i : ℝ) : WithTop ℝ) = Λ i :=
  Λ.coe_toRealTuple_of_ne_top (h.ne_top i)

/-- `1 ≤ Λ.toRealTuple i` for all `i` under `(T_v)`. -/
theorem one_le_toRealTuple (h : HypT Λ B) (i : Fin n) : 1 ≤ Λ.toRealTuple i :=
  Λ.one_le_toRealTuple (h.ne_top i)

/-- `0 < Λ.toRealTuple i` for all `i` under `(T_v)`. -/
theorem toRealTuple_pos (h : HypT Λ B) (i : Fin n) : 0 < Λ.toRealTuple i :=
  lt_of_lt_of_le zero_lt_one (h.one_le_toRealTuple i)

/-- `Λ.recip i = (Λ.toRealTuple i)⁻¹` for all `i` under `(T_v)`. -/
theorem recip_eq_inv_toRealTuple (_ : HypT Λ B) (i : Fin n) :
    Λ.recip i = (Λ.toRealTuple i)⁻¹ := by
  simp [Weight.toRealTuple]

/-- `Λ.toRealTuple` is monotone on `Fin n` under `(T_v)`. -/
theorem mono_toRealTuple (h : HypT Λ B) : Monotone Λ.toRealTuple := by
  intro i j hij
  rw [← WithTop.coe_le_coe, h.coe_toRealTuple i, h.coe_toRealTuple j]
  exact Λ.mono hij

/-- First real weight `Λ.toRealTuple ⟨0, hn⟩ = 1` under `(T_v)`. -/
@[simp] theorem toRealTuple_zero (h : HypT Λ B) (hn : 0 < n := B.hn) :
    Λ.toRealTuple ⟨0, hn⟩ = 1 := by
  rw [← WithTop.coe_inj, h.coe_toRealTuple ⟨0, hn⟩]
  exact h.hypW.apply_zero hn

/-- `2 ≤ Λ.toRealTuple j` for `1 ≤ j.val` (`2 ≤ j ≤ n`) under `(T_v)`. -/
theorem two_le_toRealTuple_of_one_le (h : HypT Λ B) {j : Fin n} (hj : 1 ≤ j.val) :
    2 ≤ Λ.toRealTuple j := by
  rw [← WithTop.coe_le_coe, h.coe_toRealTuple j]
  exact h.two_le_of_one_le hj

/-- Levi-block real weights `Λ.toRealTuple j = 2` (`1 ≤ j.val ≤ p`) under `(T_v)`. -/
theorem toRealTuple_of_between (h : HypT Λ B) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    Λ.toRealTuple j = 2 := by
  rw [← WithTop.coe_inj, h.coe_toRealTuple j]
  exact h.hypW.apply_of_between hj1 hjp

/-- Higher real weights `3 ≤ Λ.toRealTuple j` (`p + 1 ≤ j.val`) under `(T_v)`. -/
theorem three_le_toRealTuple (h : HypT Λ B) {j : Fin n} (hj : p + 1 ≤ j.val) :
    3 ≤ Λ.toRealTuple j := by
  rw [← WithTop.coe_le_coe, h.coe_toRealTuple j]
  exact h.hypW.three_le j hj

/-! ### Explicit `Λ ∈ Γ_{n,v+1}` helpers (`c84:aux:W1-trunc-T`, `c84:aux:W1-homog-unique`, `c84:prop:4.4`) -/

/-- Because `v ≤ n` (`B.hvn`) and `Λ.InGammaNV (n + 1)` is `True`, the guarded hypothesis
`v < n → Λ.InGammaNV (v + 1)` of `c84:prop:4.4` ("`Λ ∈ Γ_{n,v+1}` if `v ≤ n - 1`") is equivalent
to `Λ.InGammaNV (v + 1)`. -/
theorem imp_inGammaNV_succ_iff (_ : HypT Λ B) :
    (v < n → Λ.InGammaNV (v + 1)) ↔ Λ.InGammaNV (v + 1) := by
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le B.hvn with hv | rfl
    · exact h hv
    · exact Λ.inGammaNV_succ_self
  · exact fun h _ => h

/-- Under `Λ ∈ Γ_{n,v+1}` (`v < n`), all entries with `k.val ≥ v` (1-based `k ≥ v + 1`) equal
`λ_{v+1} = Λ ⟨v, hv⟩`. -/
theorem eq_step_of_ge_of_inGammaNV (_ : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) {k : Fin n} (hk : v ≤ k.val) :
    Λ k = Λ ⟨v, hv⟩ :=
  hNV k ⟨v, hv⟩ (by omega) (by simp)

/-- Under `Λ ∈ Γ_{n,v+1}` (`v < n`), every coordinate satisfies `λ_k ≤ λ_{v+1}`
(`c84:aux:W1-trunc-T` Step 2). -/
theorem le_step_of_inGammaNV (h : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) (k : Fin n) :
    Λ k ≤ Λ ⟨v, hv⟩ := by
  by_cases hkv : k.val ≤ v
  · exact Λ.mono hkv
  · exact le_of_eq (h.eq_step_of_ge_of_inGammaNV hv hNV (by omega))

/-- Under `Λ ∈ Γ_{n,v+1}` (`v < n`), `1 / λ_{v+1} ≤ 1 / λ_k` for all `k`. -/
theorem recip_step_le_of_inGammaNV (h : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) (k : Fin n) :
    Λ.recip ⟨v, hv⟩ ≤ Λ.recip k :=
  (wtRecip_le_wtRecip_iff (Λ.one_le k) (Λ.one_le ⟨v, hv⟩)).mpr
    (h.le_step_of_inGammaNV hv hNV k)

/-- Under `Λ ∈ Γ_{n,v+1}` (`v < n`), the coefficient weight `1 / λ_k - 1 / λ_{v+1}` is
nonnegative for all `k`. -/
theorem recip_sub_step_nonneg_of_inGammaNV (h : HypT Λ B) (hv : v < n)
    (hNV : Λ.InGammaNV (v + 1)) (k : Fin n) :
    0 ≤ Λ.recip k - Λ.recip ⟨v, hv⟩ :=
  sub_nonneg.mpr (h.recip_step_le_of_inGammaNV hv hNV k)

/-- Under `(T_v)` (`v < n`), `0 < 1 / λ_k - 1 / λ_{v+1} ↔ λ_k < λ_{v+1}`
(`c84:aux:W1-trunc-T` Step 2 and `c84:aux:W1-homog-unique` Steps 1–2). -/
theorem recip_sub_step_pos_iff (_ : HypT Λ B) (hv : v < n) (k : Fin n) :
    0 < Λ.recip k - Λ.recip ⟨v, hv⟩ ↔ Λ k < Λ ⟨v, hv⟩ := by
  rw [sub_pos]
  exact wtRecip_lt_wtRecip_iff (Λ.one_le k) (Λ.one_le ⟨v, hv⟩)

/-- Under `(T_v)` (`v < n`), every base/Levi index `k.val ≤ p` (`1 ≤ k ≤ p + 1`) satisfies
`λ_k < λ_{v+1}` (`λ_k ≤ 2 < 3 ≤ λ_{v+1}`, `c84:aux:W1-homog-unique` Step 2). -/
theorem lt_step_of_le_p (h : HypT Λ B) (hv : v < n) {k : Fin n} (hk : k.val ≤ p) :
    Λ k < Λ ⟨v, hv⟩ :=
  h.hypW.lt_of_le_p_of_ge hk B.hpv

/-! ### Prefix and germ invariance -/

/-- Prefix / germ transfer of `(T_v)` to `(T_η)` (`η ≤ v`) when the active defining functions
agree on a neighbourhood of `0`. -/
theorem prefix_of_eventuallyEq {U' : Set (Cn n)} {η : ℕ} (h : HypT Λ B)
    {B' : BoundarySystem n U' 0 p η} (hη : η ≤ v)
    (hr1 : B.r ⟨0, B.hn⟩ =ᶠ[nhds 0] B'.r ⟨0, B'.hn⟩)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → B.r k =ᶠ[nhds 0] B'.r k) :
    HypT Λ B' :=
  ⟨h.hypWv.prefix_of_eventuallyEq hη hr1 hrk, h.isFinite⟩

/-- Prefix transfer of `(T_v)` to `(T_η)` (`η ≤ v`) when `B'` shares the underlying
`BoundaryData` of `B`. -/
theorem prefix_of_toBoundaryData_eq {U' : Set (Cn n)} {η : ℕ} (h : HypT Λ B)
    {B' : BoundarySystem n U' 0 p η} (hη : η ≤ v)
    (hD : B'.toBoundaryData = B.toBoundaryData) :
    HypT Λ B' :=
  ⟨h.hypWv.prefix_of_toBoundaryData_eq hη hD, h.isFinite⟩

/-- Locality and inactive-slot invariance: `HypT Λ B` depends only on `Λ` and on the `nhds 0`
germs of the active defining functions `r_1` and `r_{p+2}, …, r_v`. -/
theorem congr_active_germs {U' : Set (Cn n)} {B' : BoundarySystem n U' 0 p v}
    (hr1 : B.r ⟨0, B.hn⟩ =ᶠ[nhds 0] B'.r ⟨0, B'.hn⟩)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → B.r k =ᶠ[nhds 0] B'.r k) :
    HypT Λ B ↔ HypT Λ B' :=
  ⟨fun h => h.prefix_of_eventuallyEq le_rfl hr1 hrk,
   fun h => h.prefix_of_eventuallyEq le_rfl hr1.symm fun k hk1 hkv => (hrk k hk1 hkv).symm⟩

/-! ### Bridges to `truncation` (`c84:def:truncation`) and `HomogeneousSystem` -/

/-- Under `(T_v)`, the primary polynomial truncation `truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩`
is `Π_1(cplx B.r1)`. -/
theorem truncPolyR_zero_eq (h : HypT Λ B) :
    truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩ = pi Λ.recip 1 (cplx B.r1) := by
  rw [truncPolyR, h.hypW.recip_zero B.hn]
  rfl

/-- Under `(T_v)`, the primary real truncation `r̃_1 = truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩`
is `Re(Π_1(cplx B.r1))`. -/
theorem truncFunR_zero_eq (h : HypT Λ B) (z : Cn n) :
    truncFunR Λ B.toBoundaryData ⟨0, B.hn⟩ z = (piFn Λ.recip 1 (cplx B.r1) z).re := by
  simp only [truncFunR, h.truncPolyR_zero_eq, piFn]

/-- Under `(T_v)`, every polynomial truncation `truncPolyR Λ B.toBoundaryData k` has its exact
weighted Taylor coefficients at `0` (discharging `∀ i, 0 < Λ.recip i` via `h.recip_pos`). -/
theorem zcoeff_truncPolyR (h : HypT Λ B) (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (truncPolyR Λ B.toBoundaryData k) α β =
      if wt Λ.recip α β = Λ.recip k then
        wirt α β (cplx (B.r k)) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))
      else 0 :=
  zcoeff_pi h.recip_pos (Λ.recip k) (cplx (B.r k)) α β

/-- Under `(T_v)`, each Levi-block truncated special field (`1 ≤ j.val ≤ p`, blueprint
`2 ≤ j ≤ p + 1`) is `Π^{\mathrm{vf}}_{1/2}(B.L j)`. -/
theorem truncSpecialField_of_between_eq (h : HypT Λ B) {j : Fin n}
    (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    truncSpecialField Λ B.toBoundaryData j = piVF10 Λ.recip (2 : ℝ)⁻¹ (B.L j) := by
  rw [truncSpecialField, h.hypW.recip_of_between hj1 hjp]

/-- If a global boundary system `Btilde : BoundarySystem n Set.univ 0 p v` has underlying data
`truncation Λ B.toBoundaryData` and its active real defining functions agree (after `cplx`) with
`Poly.toFn (truncPolyR Λ B.toBoundaryData k)`, then `Btilde` is homogeneous relative to `Λ` on
`ℂⁿ` (`IsHomogRelativeTo Λ Btilde`, `c84:prop:4.4` Step 8). -/
theorem isHomogRelativeTo_of_toBoundaryData_eq_truncation (_ : HypT Λ B)
    {Btilde : BoundarySystem n Set.univ 0 p v}
    (hD : Btilde.toBoundaryData = truncation Λ B.toBoundaryData)
    (hr1 : cplx (Btilde.r ⟨0, Btilde.hn⟩) =
      Poly.toFn (truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩))
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      cplx (Btilde.r k) = Poly.toFn (truncPolyR Λ B.toBoundaryData k)) :
    IsHomogRelativeTo Λ Btilde := by
  rw [isHomogRelativeTo_univ_iff]
  have h0_eq : (⟨0, Btilde.hn⟩ : Fin n) = ⟨0, B.hn⟩ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hr1, h0_eq]
    exact ⟨truncPolyR Λ B.toBoundaryData ⟨0, B.hn⟩,
      truncPolyR_mem_Hclass Λ B.toBoundaryData ⟨0, B.hn⟩, rfl⟩
  · intro k hk1 hkv
    rw [hrk k hk1 hkv]
    exact ⟨truncPolyR Λ B.toBoundaryData k, truncPolyR_mem_Hclass Λ B.toBoundaryData k, rfl⟩
  · intro i hi1 hiv
    have hL : Btilde.L = truncSpecialField Λ B.toBoundaryData := by
      have := congrArg BoundaryData.L hD
      simpa [truncation_L] using this
    rw [hL]
    exact truncSpecialField_mem_HclassVF10 Λ B.toBoundaryData i

end HypT

end Catlin.C84

import Mathlib
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1b.HypW
import Catlin.C84.W2a.ParamFamily

/-!
# Catlin.C84.W2b.Levels

Level-indexed statements of Catlin 1984, Theorems 6.1 and 6.4, and the standing level-induction
hypothesis bundle `Catlin.C84.W2.levels` of Chapter W2b (blueprint convention `c84:conv:W2-levels`,
Catlin 1984, p. 553 and §9, pp. 574–582).

* `zHead v z`: coordinate projection `(z_1, …, z_v, 0, …, 0)` setting tail coordinates `v ≤ i.val`
  (`1`-based `z_{v+1}, …, z_n`) to `0`.
* `HomogListsVanishAtZero`, `Thm61Hyp`, `Thm61Concl`, `Thm61AtRankLevel`, `Thm61AtLevel`:
  hypotheses, conclusion, rank-specific level predicate `(6.1)_η` at rank `p`, and all-rank level
  predicate for Theorem 6.1 (`c84:thm:6.1`).
* `IsTailReplacedWeight`, `Thm64Hyp`, `Thm64Concl`, `Thm64AtRankLevel`,
  `Thm64PosParamAtRankLevel`, `Thm64AtLevel`: constant-tail weight replacement
  `Λ = (λ_1, …, λ_v, λ, …, λ) ∈ Γ_{n, v+1}`, hypotheses, conclusion, rank-specific level predicate
  `(6.4)_η` at rank `p` (including the equality case `λ = λ_v`), `N ≥ 1` variant, and all-rank
  level predicate for Theorem 6.4 (`c84:thm:6.4`).
* `Catlin.C84.W2.levels p η` (`c84:conv:W2-levels`): bundles `(H1)` `p + 2 ≤ η →
  Thm64AtRankLevel p (η - 1)` (vacuous in the base case `η = p + 1`) and `(H2)`
  `Thm61AtRankLevel p η`, matching `c84:conv:W2-levels`, `c84:aux:W2-step64`, and `c84:aux:W2-I64`.

Index convention:
* Coordinates `z_1, …, z_n` correspond to `0, …, n - 1` in `Fin n`.
* Level `v = η` (`p + 1 ≤ η ≤ n - 1`, written `p + 1 ≤ η` and `η < n` to avoid `ℕ`-truncation at
  `n = 0`) is the `1`-based prefix count: `z_1, …, z_v` have `0`-based indices `i.val < v`, and
  tail coordinates `z_{v+1}, …, z_n` have `0`-based indices `v ≤ i.val` (starting at `⟨v, hvn⟩`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

/-! ## 1. Head coordinate projection `(z_1, …, z_v, 0, …, 0)` -/

/-- Coordinate projection `(z_1, …, z_v, 0, …, 0)` keeping coordinates with `0`-based index `< v`
(`1`-based `1 ≤ i ≤ v`) and zeroing tail coordinates `v ≤ i.val` (`c84:thm:6.1`,
`c84:conv:W2-levels`). -/
noncomputable abbrev zHead {n : ℕ} (v : ℕ) (z : Cn n) : Cn n :=
  projCoords {i : Fin n | i.val < v} z

@[simp] theorem zHead_apply {n : ℕ} (v : ℕ) (z : Cn n) (i : Fin n) :
    zHead v z i = if i.val < v then z i else 0 := by
  simp [zHead]

@[simp] theorem zHead_zero_left {n : ℕ} (z : Cn n) : zHead 0 z = 0 := by
  apply Cn.ext
  intro i
  simp [zHead]

@[simp] theorem zHead_zero_right {n : ℕ} (v : ℕ) : zHead v (0 : Cn n) = 0 := by
  apply Cn.ext
  intro i
  simp [zHead]

theorem zHead_of_ge {n v : ℕ} (h : n ≤ v) (z : Cn n) : zHead v z = z := by
  apply Cn.ext
  intro i
  have hi : i.val < v := lt_of_lt_of_le i.isLt h
  simp [zHead, hi]

@[simp] theorem zHead_self {n : ℕ} (z : Cn n) : zHead n z = z :=
  zHead_of_ge le_rfl z

@[simp] theorem zHead_idem {n : ℕ} (v : ℕ) (z : Cn n) :
    zHead v (zHead v z) = zHead v z := by
  apply Cn.ext
  intro i
  by_cases hi : i.val < v <;> simp [zHead, hi]

/-! ## 2. Level specification of Theorem 6.1 (`c84:thm:6.1`, `c84:conv:W2-levels`) -/

/-- Homogeneous `(v + 1)`-admissible ordered list vanishing condition of Theorem 6.1
(`c84:thm:6.1`, `c84:prop:4.4` (3), `c84:aux:W2-trunc-family` (c)): for `v < n`, every ordered
`(v + 1)`-admissible word `w` (with respect to `c_k = λ_k = Λ.toRealTuple`) and every homogeneous
`(1,0)` field `X ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)` satisfying the identities of `𝒯_{v+1}(ℬ_v)` on
`ℂⁿ` satisfies `(ℒ(w; L_{p+2}, …, L_v, X) ∂r_1)(0) = 0`. -/
def HomogListsVanishAtZero {n p v : ℕ} (hv : v < n) (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) : Prop :=
  ∀ (w : Word n) (X : VField n),
    w.IsOrdered →
    w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
    X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
    B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
    evalListD (cplx (B.r ⟨0, B.hn⟩)) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0

/-- Under `Λ.IsFinite` and `𝒞^v(B) = Λ^v`, `(v + 1)`-admissibility of a word `w` with respect to
`Λ.toRealTuple` agrees with `(v + 1)`-admissibility with respect to `B.c`. -/
theorem isAdmissible_toRealTuple_iff_c {n p v : ℕ} (hv : v < n) {Λ : Weight n}
    (hfin : Λ.IsFinite) {B : BoundarySystem n Set.univ 0 p v}
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) (w : Word n) :
    w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple ↔ w.IsAdmissible p ⟨v, hv⟩ B.c := by
  have hsum : w.lowerWeightSum p ⟨v, hv⟩ Λ.toRealTuple = w.lowerWeightSum p ⟨v, hv⟩ B.c := by
    unfold Word.lowerWeightSum
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hjp : p + 1 ≤ j.val := hj.1
      have hjv : j.val < v := hj.2
      have hget := congrArg (fun T : WeightTuple v => T.get ⟨j.val, hjv⟩) hC
      simp only [commutatorMultitypeV_get, commutatorEntry_of_between B j hjp hjv,
        Weight.prefixTuple_get_of_lt (v := v) Λ ⟨j.val, hjv⟩ j.isLt] at hget
      have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := rfl
      rw [hj_eq, ← Λ.coe_toRealTuple_of_ne_top (hfin j)] at hget
      have hcj : B.c j = Λ.toRealTuple j := WithTop.coe_inj.mp hget
      rw [hcj]
    · rfl
  simp only [Word.IsAdmissible, hsum]

theorem homogListsVanishAtZero_iff_c {n p v : ℕ} (hv : v < n) {Λ : Weight n}
    (hfin : Λ.IsFinite) {B : BoundarySystem n Set.univ 0 p v}
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) :
    HomogListsVanishAtZero hv Λ B ↔
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, hv⟩ B.c →
        IsHomogStepField Λ.recip ⟨v, hv⟩ X →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListD (cplx (B.r ⟨0, B.hn⟩)) (Word.realizeWith B.L ⟨v, hv⟩ X w) 0 = 0 := by
  unfold HomogListsVanishAtZero IsHomogStepField
  refine forall_congr' fun w => forall_congr' fun _ => imp_congr_right fun _ => ?_
  rw [isAdmissible_toRealTuple_iff_c hv hfin hC w]

/-- Bundled hypotheses of Catlin 1984, Theorem 6.1 (`c84:thm:6.1`) on a boundary system
`B : BoundarySystem n Set.univ 0 p v` and weight `Λ : Weight n` at level `v` (`p + 1 ≤ v < n`,
hence `2 ≤ n`). -/
structure Thm61Hyp {n p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) : Prop where
  /-- Level upper bound `v ≤ n - 1` (`v < n`; together with `B.hpv : p + 1 ≤ v` this gives `2 ≤ n`). -/
  hvn_lt : v < n
  /-- Standard finite weight (`Λ ∈ Γ_n` finite, `λ_1 = 1`, `λ_{2..p+1} = 2`, `λ_{≥ p+2} ≥ 3`). -/
  std : IsStandardWeight p Λ
  /-- Constant tail `Λ ∈ Γ_{n, v+1}` (`λ_{v+1} = ⋯ = λ_n`). -/
  inGammaNV : Λ.InGammaNV (v + 1)
  /-- `B ∈ ℋ_{p, n-v}(Λ)` is homogeneous relative to `Λ` on `ℂⁿ`. -/
  homog : B ∈ HomogeneousSystem p v Λ
  /-- `B` is normalized in the sense of `(5.1)`–`(5.2)` (`c84:def:normalized`). -/
  norm : Normalized p v B.toBoundaryData
  /-- `r_1` is plurisubharmonic on `ℂⁿ`. -/
  psh : IsPshOn Set.univ (B.r ⟨0, B.hn⟩)
  /-- `𝒞^v(B) = (λ_1, …, λ_v)`. -/
  ctype_eq : commutatorMultitypeV B = Λ.prefixTuple v
  /-- Every homogeneous ordered `(v + 1)`-admissible list of `B` vanishes on `∂r_1` at `0`. -/
  lists_vanish : HomogListsVanishAtZero hvn_lt Λ B

namespace Thm61Hyp

theorem two_le_n {n p v : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p v}
    (h : Thm61Hyp Λ B) : 2 ≤ n := by
  have hpv := B.hpv
  have hlt := h.hvn_lt
  omega

theorem mem_normalizedSystem {n p v : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p v}
    (h : Thm61Hyp Λ B) : B ∈ NormalizedSystem p v Λ :=
  ⟨h.std, h.homog, h.psh, h.norm⟩

theorem hypW {n p v : ℕ} {Λ : Weight n} {B : BoundarySystem n Set.univ 0 p v}
    (h : Thm61Hyp Λ B) : HypW p Λ :=
  HypW.of_hasBaseWeights (B.hpv.trans B.hvn) h.std.hasBaseWeights h.std.2.2

end Thm61Hyp

theorem thm61Hyp_iff_normalizedSystem {n p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v) :
    Thm61Hyp Λ B ↔
      ∃ hv : v < n,
        Λ.InGammaNV (v + 1) ∧
        B ∈ NormalizedSystem p v Λ ∧
        commutatorMultitypeV B = Λ.prefixTuple v ∧
        HomogListsVanishAtZero hv Λ B := by
  constructor
  · intro h
    exact ⟨h.hvn_lt, h.inGammaNV, h.mem_normalizedSystem, h.ctype_eq, h.lists_vanish⟩
  · rintro ⟨hv, hNV, ⟨hstd, hhom, hpsh, hnorm⟩, hC, hvan⟩
    exact ⟨hv, hstd, hNV, hhom, hnorm, hpsh, hC, hvan⟩

/-- Conclusion of Catlin 1984, Theorem 6.1 (`c84:thm:6.1`): for every `k ∈ {1, p+2, …, v}`,
`r_k` is independent of `z_{v+1}, …, z_n` (`r_k(z) = r_k(z_1, …, z_v, 0, …, 0)` on `ℂⁿ`). -/
def Thm61Concl {n p v : ℕ} (B : BoundarySystem n Set.univ 0 p v) : Prop :=
  (∀ z : Cn n, B.r ⟨0, B.hn⟩ z = B.r ⟨0, B.hn⟩ (zHead v z)) ∧
  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    ∀ z : Cn n, B.r k z = B.r k (zHead v z))

/-- Statement `(6.1)_η` at fixed Levi rank `p` (`c84:conv:W2-levels`, `c84:aux:W4-def-predicate`):
Theorem 6.1 holds for all ambient dimensions `n` and all boundary systems of rank `p` at level
`v = η`. -/
def Thm61AtRankLevel (p η : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p η),
    Thm61Hyp Λ B → Thm61Concl B

/-- "Theorem 6.1 at level `η`" (`c84:conv:W2-levels`): Theorem 6.1 holds for all ranks `p`,
ambient dimensions `n`, and boundary systems at level `v = η`. -/
def Thm61AtLevel (η : ℕ) : Prop :=
  ∀ p : ℕ, Thm61AtRankLevel p η

theorem Thm61AtLevel.atRank {η : ℕ} (h : Thm61AtLevel η) (p : ℕ) : Thm61AtRankLevel p η :=
  h p

theorem thm61AtRankLevel_of_le_p {p η : ℕ} (h : η ≤ p) : Thm61AtRankLevel p η := by
  intro n Λ B _
  exact False.elim (by have := B.hpv; omega)

@[simp] theorem thm61AtRankLevel_zero (p : ℕ) : Thm61AtRankLevel p 0 :=
  thm61AtRankLevel_of_le_p (Nat.zero_le p)

@[simp] theorem thm61AtLevel_zero : Thm61AtLevel 0 :=
  fun p => thm61AtRankLevel_zero p

/-! ## 3. Constant-tail weights and level specification of Theorem 6.4 (`c84:thm:6.4`) -/

/-- Predicate expressing that `Λ : Weight n` is the constant-tail weight
`(λ_1, …, λ_v, lam, …, lam)` obtained from `Λ₀ : Weight n` by keeping entries `< v` (`1`-based
`1, …, v`) and setting entries `≥ v` (`1`-based `v + 1, …, n`) to `(lam : WithTop ℝ)`
(`c84:thm:6.4`). -/
def IsTailReplacedWeight {n : ℕ} (v : ℕ) (Λ₀ : Weight n) (lam : ℝ) (Λ : Weight n) : Prop :=
  (∀ i : Fin n, i.val < v → Λ i = Λ₀ i) ∧
  (∀ i : Fin n, v ≤ i.val → Λ i = (lam : WithTop ℝ))

namespace IsTailReplacedWeight

theorem eq_of_lt {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) {i : Fin n} (hi : i.val < v) :
    Λ i = Λ₀ i :=
  h.1 i hi

theorem eq_of_ge {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) {i : Fin n} (hi : v ≤ i.val) :
    Λ i = (lam : WithTop ℝ) :=
  h.2 i hi

theorem unique {n v : ℕ} {Λ₀ Λ₁ Λ₂ : Weight n} {lam : ℝ}
    (h₁ : IsTailReplacedWeight v Λ₀ lam Λ₁) (h₂ : IsTailReplacedWeight v Λ₀ lam Λ₂) :
    Λ₁ = Λ₂ := by
  ext i
  by_cases hi : i.val < v
  · rw [h₁.eq_of_lt hi, h₂.eq_of_lt hi]
  · have hge : v ≤ i.val := not_lt.mp hi
    rw [h₁.eq_of_ge hge, h₂.eq_of_ge hge]

theorem inGammaNV {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) : Λ.InGammaNV (v + 1) := by
  intro i j hi hj
  rw [h.eq_of_ge (by omega), h.eq_of_ge (by omega)]

theorem isFinite {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) (h₀ : Λ₀.IsFinite) : Λ.IsFinite := by
  intro i
  by_cases hi : i.val < v
  · rw [h.eq_of_lt hi]
    exact h₀ i
  · rw [h.eq_of_ge (not_lt.mp hi)]
    exact WithTop.coe_ne_top

theorem prefixTuple_eq {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) : Λ.prefixTuple v = Λ₀.prefixTuple v := by
  ext i
  by_cases hi : i.val < n
  · rw [Weight.prefixTuple_get_of_lt _ i hi, Weight.prefixTuple_get_of_lt _ i hi]
    exact h.eq_of_lt (i := ⟨i.val, hi⟩) i.isLt
  · simp [Weight.prefixTuple, hi]

theorem toRealTuple_of_ge {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) {i : Fin n} (hi : v ≤ i.val) :
    Λ.toRealTuple i = lam := by
  have hcoe : Λ i = (lam : WithTop ℝ) := h.eq_of_ge hi
  have h1 : (1 : WithTop ℝ) ≤ (lam : WithTop ℝ) := hcoe ▸ Λ.one_le i
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (WithTop.coe_le_coe.mp h1)
  simp [Weight.toRealTuple, Weight.recip, hcoe]

theorem last_le {n v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) (hv1 : 1 ≤ v) (hvn : v < n) (h₀ : Λ₀.IsFinite) :
    Λ₀.toRealTuple ⟨v - 1, by omega⟩ ≤ lam := by
  let idxPrev : Fin n := ⟨v - 1, by omega⟩
  let idxNext : Fin n := ⟨v, hvn⟩
  have hle : Λ idxPrev ≤ Λ idxNext := Λ.mono (Fin.mk_le_mk.mpr (by omega))
  rw [h.eq_of_lt (show idxPrev.val < v by dsimp [idxPrev]; omega),
    h.eq_of_ge (show v ≤ idxNext.val from le_rfl),
    ← Λ₀.coe_toRealTuple_of_ne_top (h₀ idxPrev)] at hle
  exact WithTop.coe_le_coe.mp hle

theorem hasBaseWeights {n p v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) (hpv : p + 1 ≤ v) (hb : HasBaseWeights p Λ₀) :
    HasBaseWeights p Λ := by
  refine ⟨fun hn => ?_, fun j hj1 hjp => ?_⟩
  · rw [h.eq_of_lt (i := ⟨0, hn⟩) (Nat.zero_lt_of_lt hpv)]
    exact hb.1 hn
  · rw [h.eq_of_lt (by omega)]
    exact hb.2 j hj1 hjp

theorem isStandardWeight {n p v : ℕ} {Λ₀ Λ : Weight n} {lam : ℝ}
    (h : IsTailReplacedWeight v Λ₀ lam Λ) (hpv : p + 1 ≤ v) (hstd : IsStandardWeight p Λ₀)
    (h3 : 3 ≤ lam) : IsStandardWeight p Λ := by
  refine ⟨h.isFinite hstd.isFinite, h.hasBaseWeights hpv hstd.hasBaseWeights, fun j hj => ?_⟩
  by_cases hjv : j.val < v
  · rw [h.eq_of_lt hjv]
    exact hstd.three_le hj
  · rw [h.eq_of_ge (not_lt.mp hjv)]
    exact WithTop.coe_le_coe.mpr h3

end IsTailReplacedWeight

theorem isTailReplacedWeight_of_inGammaNV {n v : ℕ} (hvn : v < n) {Λ₀ Λ : Weight n}
    (hfin : Λ.IsFinite) (hNV : Λ.InGammaNV (v + 1))
    (hpref : Λ.prefixTuple v = Λ₀.prefixTuple v) :
    IsTailReplacedWeight v Λ₀ (Λ.toRealTuple ⟨v, hvn⟩) Λ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hget := congrArg (fun T : WeightTuple v => T.get ⟨i.val, hi⟩) hpref
    simpa [Weight.prefixTuple_get_of_lt _ ⟨i.val, hi⟩ i.isLt] using hget
  · rw [Λ.coe_toRealTuple_of_ne_top (hfin ⟨v, hvn⟩)]
    exact hNV i ⟨v, hvn⟩ (by omega) (show v + 1 - 1 ≤ v by omega)

/-- Bundled hypotheses of Catlin 1984, Theorem 6.4 (`c84:thm:6.4`) on an `N`-parameter family
`F : ParamFamily n N p v`, base weight `Λ₀ : Weight n`, parameter scale `ε : ℝ`, real tail entry
`lam : ℝ`, and constant-tail weight `Λ = (λ_1, …, λ_v, lam, …, lam) ∈ Γ_{n, v+1}`. -/
structure Thm64Hyp {n N p v : ℕ} (Λ₀ : Weight n) (ε lam : ℝ) (Λ : Weight n)
    (F : ParamFamily n N p v) : Prop where
  /-- Level upper bound `v ≤ n - 1` (`v < n`; `F.hpv` already supplies `p + 1 ≤ v`). -/
  hvn_lt : v < n
  /-- Standard finite base weight `Λ₀ = (λ_1, …, λ_n) ∈ Γ_n` (`λ_1 = 1`, `λ_{2..p+1} = 2`,
  `λ_{≥ p+2} ≥ 3`). -/
  std : IsStandardWeight p Λ₀
  /-- Positive parameter weight scale `0 < ε` (`Λ* = (Λ₀; ε)`). -/
  eps_pos : 0 < ε
  /-- Homogeneity `F ∈ ℋ_{p, n-v}(Λ*)`. -/
  homog : F ∈ HomogParamFamily n N p v Λ₀.recip ε
  /-- Explicit tail bound `λ_v ≤ lam` (`c84:thm:6.4`, Remark `c84:aux:W2-rem-64-hyp` (1)). -/
  lam_ge :
    Λ₀.toRealTuple
      ⟨v - 1, Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt F.hpv) Nat.zero_lt_one) hvn_lt⟩ ≤ lam
  /-- `Λ = (λ_1, …, λ_v, lam, …, lam)` (which in particular forces `Λ ∈ Γ_{n, v+1}`). -/
  tail_eq : IsTailReplacedWeight v Λ₀ lam Λ
  /-- Hypothesis `(a)`: for every `θ ∈ ℂᴺ`, `𝒞^v(F.slice θ) = (λ_1, …, λ_v)` and
  `c_{v+1}(θ) ≥ lam`. -/
  slice_ctype : ∀ θ : Cn N,
    commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple v ∧
    ((lam : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (F.slice θ)
  /-- Hypothesis `(b)`: `F` is normalized in the sense of `(6.1)`–`(6.2)`
  (`c84:def:param-family` (g), with Erratum `c84:aux:W2-err-62`). -/
  norm : F.IsNormalized
  /-- Hypothesis `(c)`: `r_1` is plurisubharmonic on `ℂⁿ × ℂᴺ`. -/
  psh : IsPshParam (F.r ⟨0, F.hn⟩)

namespace Thm64Hyp

theorem two_le_n {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ} {F : ParamFamily n N p v}
    (h : Thm64Hyp Λ₀ ε lam Λ F) : 2 ≤ n := by
  have hpv := F.hpv
  have hlt := h.hvn_lt
  omega

theorem isFinite_target {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ} {F : ParamFamily n N p v}
    (h : Thm64Hyp Λ₀ ε lam Λ F) : Λ.IsFinite :=
  h.tail_eq.isFinite h.std.isFinite

theorem inGammaNV {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ} {F : ParamFamily n N p v}
    (h : Thm64Hyp Λ₀ ε lam Λ F) : Λ.InGammaNV (v + 1) :=
  h.tail_eq.inGammaNV

theorem prefixTuple_eq {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ} {F : ParamFamily n N p v}
    (h : Thm64Hyp Λ₀ ε lam Λ F) : Λ.prefixTuple v = Λ₀.prefixTuple v :=
  h.tail_eq.prefixTuple_eq

/-- Bundled `ParamWeight n` corresponding to `Λ* = (Λ₀; ε)`. -/
noncomputable def paramWeight {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ}
    {F : ParamFamily n N p v} (h : Thm64Hyp Λ₀ ε lam Λ F) : ParamWeight n :=
  ParamWeight.ofWeight h.std.isFinite h.eps_pos

theorem mem_paramWeight_homogFamily {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ}
    {F : ParamFamily n N p v} (h : Thm64Hyp Λ₀ ε lam Λ F) :
    F ∈ h.paramWeight.homogFamily N p v := by
  simpa [paramWeight, ParamWeight.homogFamily] using h.homog

/-- When `p + 2 ≤ v` (`c84:aux:W2-step64` Step `(G11)(c)`), `Λ` automatically satisfies
`IsStandardWeight p Λ` since `lam ≥ λ_v ≥ 3`. -/
theorem isStandardWeight_target_of_ge {n N p v : ℕ} {Λ₀ Λ : Weight n} {ε lam : ℝ}
    {F : ParamFamily n N p v} (h : Thm64Hyp Λ₀ ε lam Λ F) (hv2 : p + 2 ≤ v) :
    IsStandardWeight p Λ := by
  have hlt := h.hvn_lt
  let idxPrev : Fin n := ⟨v - 1, by omega⟩
  have h3_wt : ((3 : ℝ) : WithTop ℝ) ≤ Λ₀ idxPrev :=
    h.std.three_le (show p + 1 ≤ idxPrev.val by dsimp [idxPrev]; omega)
  rw [← Λ₀.coe_toRealTuple_of_ne_top (h.std.isFinite idxPrev)] at h3_wt
  have h3_lam : 3 ≤ lam := le_trans (WithTop.coe_le_coe.mp h3_wt) h.lam_ge
  exact h.tail_eq.isStandardWeight F.hpv h.std h3_lam

end Thm64Hyp

/-- Conclusion of Catlin 1984, Theorem 6.4 (`c84:thm:6.4`): for every `θ ∈ ℂᴺ`,
`ℬ_v(θ) ∈ 𝒜_{p, n-v}(Λ)`. -/
def Thm64Concl {n N p v : ℕ} (Λ : Weight n) (F : ParamFamily n N p v) : Prop :=
  ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p v Λ

/-- Statement `(6.4)_η` at fixed Levi rank `p` (`c84:conv:W2-levels`, `c84:aux:W4-def-predicate`):
Theorem 6.4 holds for all `n`, all `N ≥ 0`, and all data of rank `p` at level `v = η`. -/
def Thm64AtRankLevel (p η : ℕ) : Prop :=
  ∀ ⦃n N : ℕ⦄ (Λ₀ : Weight n) (ε lam : ℝ) (Λ : Weight n) (F : ParamFamily n N p η),
    Thm64Hyp Λ₀ ε lam Λ F → Thm64Concl Λ F

/-- Positive-parameter (`1 ≤ N`) restriction of `Thm64AtRankLevel p η` (`c84:aux:W2-step64`). -/
def Thm64PosParamAtRankLevel (p η : ℕ) : Prop :=
  ∀ ⦃n N : ℕ⦄, 1 ≤ N →
    ∀ (Λ₀ : Weight n) (ε lam : ℝ) (Λ : Weight n) (F : ParamFamily n N p η),
      Thm64Hyp Λ₀ ε lam Λ F → Thm64Concl Λ F

/-- "Theorem 6.4 at level `η`" (`c84:conv:W2-levels`): Theorem 6.4 holds for all `n, p, N, Λ*, λ`
with `v = η` (`p + 1 ≤ η ≤ n - 1`). -/
def Thm64AtLevel (η : ℕ) : Prop :=
  ∀ p : ℕ, Thm64AtRankLevel p η

theorem Thm64AtLevel.atRank {η : ℕ} (h : Thm64AtLevel η) (p : ℕ) : Thm64AtRankLevel p η :=
  h p

theorem Thm64AtRankLevel.posParam {p η : ℕ} (h : Thm64AtRankLevel p η) :
    Thm64PosParamAtRankLevel p η :=
  fun _ _ _ Λ₀ ε lam Λ F hHyp => h Λ₀ ε lam Λ F hHyp

/-- Equivalence of `Thm64AtRankLevel p η` with the `lam`-free `Weight n` formulation quantifying
directly over `Λ ∈ Γ_{n, η+1}` finite with `Λ.prefixTuple η = Λ₀.prefixTuple η`
(`λ_η ≤ λ_{η+1}` is automatic from `Λ.mono`). -/
theorem thm64AtRankLevel_iff_weight (p η : ℕ) :
    Thm64AtRankLevel p η ↔
      ∀ ⦃n N : ℕ⦄ (hv : η < n) (Λ₀ : Weight n), IsStandardWeight p Λ₀ →
        ∀ {ε : ℝ}, 0 < ε →
        ∀ (F : ParamFamily n N p η), F ∈ HomogParamFamily n N p η Λ₀.recip ε →
        ∀ (Λ : Weight n), Λ.IsFinite → Λ.InGammaNV (η + 1) →
          Λ.prefixTuple η = Λ₀.prefixTuple η →
          (∀ θ : Cn N, commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple η ∧
            Λ ⟨η, hv⟩ ≤ commutatorNextEntry (F.slice θ)) →
          F.IsNormalized →
          IsPshParam (F.r ⟨0, F.hn⟩) →
          ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p η Λ := by
  constructor
  · intro h n N hv Λ₀ hstd ε hε F hhom Λ hfin hNV hpref hslice hnorm hpsh
    have htail : IsTailReplacedWeight η Λ₀ (Λ.toRealTuple ⟨η, hv⟩) Λ :=
      isTailReplacedWeight_of_inGammaNV hv hfin hNV hpref
    have hge : Λ₀.toRealTuple ⟨η - 1,
        Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt F.hpv) Nat.zero_lt_one) hv⟩ ≤
        Λ.toRealTuple ⟨η, hv⟩ :=
      htail.last_le (Nat.zero_lt_of_lt F.hpv) hv hstd.isFinite
    have hslice' : ∀ θ : Cn N,
        commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple η ∧
        ((Λ.toRealTuple ⟨η, hv⟩ : ℝ) : WithTop ℝ) ≤ commutatorNextEntry (F.slice θ) := by
      intro θ
      rw [Λ.coe_toRealTuple_of_ne_top (hfin ⟨η, hv⟩)]
      exact hslice θ
    exact h Λ₀ ε (Λ.toRealTuple ⟨η, hv⟩) Λ F
      ⟨hv, hstd, hε, hhom, hge, htail, hslice', hnorm, hpsh⟩
  · intro h n N Λ₀ ε lam Λ F hHyp
    refine h hHyp.hvn_lt Λ₀ hHyp.std hHyp.eps_pos F hHyp.homog Λ
      hHyp.isFinite_target hHyp.inGammaNV hHyp.prefixTuple_eq (fun θ => ?_) hHyp.norm hHyp.psh
    rw [hHyp.tail_eq.eq_of_ge (le_rfl : η ≤ (⟨η, hHyp.hvn_lt⟩ : Fin n).val)]
    exact hHyp.slice_ctype θ

theorem thm64AtRankLevel_of_le_p {p η : ℕ} (h : η ≤ p) : Thm64AtRankLevel p η := by
  intro n N Λ₀ ε lam Λ F _
  exact False.elim (by have := F.hpv; omega)

@[simp] theorem thm64AtRankLevel_zero (p : ℕ) : Thm64AtRankLevel p 0 :=
  thm64AtRankLevel_of_le_p (Nat.zero_le p)

@[simp] theorem thm64AtLevel_zero : Thm64AtLevel 0 :=
  fun p => thm64AtRankLevel_zero p

/-! ## 4. Primary convention node `Catlin.C84.W2.levels` (`c84:conv:W2-levels`) -/

/-- [c84:conv:W2-levels] Standing level-induction hypotheses at rank `p` and level `η` for the
proof of Theorem 6.4 (`c84:conv:W2-levels`, `c84:aux:W2-step64`, `c84:aux:W2-I64`):
`(H1)` if `p + 2 ≤ η`, Theorem 6.4 holds at rank `p` and level `η - 1` (vacuous in the base case
`η = p + 1`); and `(H2)` Theorem 6.1 holds at rank `p` and level `η`. -/
structure levels (p η : ℕ) : Prop where
  /-- `(H1)` Induction hypothesis on Theorem 6.4 at level `η - 1` when `p + 2 ≤ η`
  (vacuous in the base case `η = p + 1`). -/
  thm64_prev : p + 2 ≤ η → Thm64AtRankLevel p (η - 1)
  /-- `(H2)` Theorem 6.1 at level `η` (proved in §8 at stage `η` before §9). -/
  thm61_curr : Thm61AtRankLevel p η

namespace levels

/-- Base-case constructor at `η = p + 1`: no induction hypothesis on Theorem 6.4 is needed
(`c84:conv:W2-levels`). -/
theorem base {p : ℕ} (h61 : Thm61AtRankLevel p (p + 1)) : levels p (p + 1) :=
  ⟨fun h => False.elim (by omega), h61⟩

/-- Constructor from unconditional `Thm64AtRankLevel p (η - 1)` and `Thm61AtRankLevel p η`. -/
theorem of_unconditional {p η : ℕ} (h64 : Thm64AtRankLevel p (η - 1))
    (h61 : Thm61AtRankLevel p η) : levels p η :=
  ⟨fun _ => h64, h61⟩

/-- Constructor from all-rank level statements `Thm64AtLevel (η - 1)` (guarded by `p + 2 ≤ η`) and
`Thm61AtLevel η`. -/
theorem of_allRank {p η : ℕ} (h64 : p + 2 ≤ η → Thm64AtLevel (η - 1))
    (h61 : Thm61AtLevel η) : levels p η :=
  ⟨fun hge => (h64 hge).atRank p, h61.atRank p⟩

/-- Because `Thm64AtRankLevel p (η - 1)` holds vacuously whenever `η ≤ p + 1` (`η - 1 ≤ p`, so
`p + 1 ≤ η - 1` is impossible), the guarded `(H1)` in `levels p η` implies unconditional
`Thm64AtRankLevel p (η - 1)` for every `p, η : ℕ`. -/
theorem thm64_prev_unconditional {p η : ℕ} (hlvl : levels p η) :
    Thm64AtRankLevel p (η - 1) := by
  by_cases hge : p + 2 ≤ η
  · exact hlvl.thm64_prev hge
  · exact thm64AtRankLevel_of_le_p (by omega)

end levels

theorem levels_iff_unconditional {p η : ℕ} :
    levels p η ↔ Thm64AtRankLevel p (η - 1) ∧ Thm61AtRankLevel p η :=
  ⟨fun h => ⟨h.thm64_prev_unconditional, h.thm61_curr⟩,
   fun ⟨h64, h61⟩ => levels.of_unconditional h64 h61⟩

theorem levels_of_le_p {p η : ℕ} (h : η ≤ p) : levels p η :=
  ⟨fun hge => False.elim (by omega), thm61AtRankLevel_of_le_p h⟩

@[simp] theorem levels_zero (p : ℕ) : levels p 0 :=
  levels_of_le_p (Nat.zero_le p)

end Catlin.C84.W2

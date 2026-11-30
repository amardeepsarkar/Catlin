import Catlin.C87.W7ba.Standing
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.External

/-!
# Catlin.C87.W7ba.Interface1984

Bundled `Prop` specifications of the statements from Catlin 1984 (Workstreams `W1`, `W2`, `W4`)
used in Chapter `W7ba` (Proposition 7.2, `c87:aux:W7b-truncated-structure`, `c87:aux:W7b-hyp-check`,
blueprint convention `c87:aux:W7b-interface-1984`, Convention 30.8), directly reusing the locked
definitions of `Catlin.C84.W4`:

1. `StmtC84Thm63`: Theorem 6.3 (`c84:thm:6.3`) across all ranks `p` and levels `v ≥ p + 1` in
   `W4`'s repaired form `C84.W4.Level63 p v` (including pivot hypothesis `(3')`,
   Erratum `c84:aux:W4-err-63`).
2. `StmtC84Prop44`: Proposition 4.4 (`c84:prop:4.4`), reusing `C84.W4.StmtE6` directly.
3. `StmtC84Thm61`: Theorem 6.1 (`c84:thm:6.1`) across all ranks `p` and levels `v ≥ p + 1`, reusing
   `C84.W4.Level61 p v`.
4. `StmtC84Interface1987`: Proposition `c84:aux:W4-interface-for-1987`, strengthening `(6.1)_v` so
   only weight-`1` ordered `(v + 1)`-admissible homogeneous lists (`w.cVal = λ_{v+1}`) need vanish
   at `0`, stated with `evalListDdbar` (and proved equivalent to `evalListD` for ordered words of
   length `≥ 2`).
5. `StmtC84Cor35`: Corollary 3.5 (`c84:cor:3.5`), reusing `C84.W4.StmtE2` directly.
* `interface1984`: primary `Prop`-valued convention structure, with unconditionally proved
  derivation of `thm63` and `thm61` from `∀ p η, C84.W4.levelPredicate p η` (`c84:thm:induction`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Individual Catlin 1984 statements `(1)`–`(4)` of Convention 30.8 -/

/-- Item `(1)` of `c87:aux:W7b-interface-1984` (`c84:thm:6.3` with repaired pivot hypothesis `(3')`
`(L_j r_j)(z₀) ≠ 0` of Erratum `c84:aux:W4-err-63`): `C84.W4.Level63 p v` for all `p + 1 ≤ v`. -/
def StmtC84Thm63 : Prop :=
  ∀ p v : ℕ, p + 1 ≤ v → C84.W4.Level63 p v

/-- Item `(2)` of `c87:aux:W7b-interface-1984` (`c84:prop:4.4`): truncation `B̃_v` of a boundary
system `B ∈ 𝒜_{p, n-v}(Λ)` (`Λ ∈ Γ_{n, v+1}` standard, `𝒞^v(B) = Λ^v`) is a homogeneous boundary
system in `ℋ_{p, n-v}(Λ)` with `𝒞^v(B̃_v) = Λ^v`, and `r̃_1` is plurisubharmonic on `ℂⁿ` when `r_1`
is Levi pseudoconvex near `0` (reusing `C84.W4.StmtE6` verbatim). -/
def StmtC84Prop44 : Prop :=
  C84.W4.StmtE6

/-- Theorem 6.1 (`c84:thm:6.1`) across all ranks `p` and levels `v ≥ p + 1`: `C84.W4.Level61 p v`. -/
def StmtC84Thm61 : Prop :=
  ∀ p v : ℕ, p + 1 ≤ v → C84.W4.Level61 p v

/-- Weight-`1` homogeneous list-vanishing hypothesis of `c84:aux:W4-interface-for-1987` and
`c87:aux:W7b-interface-1984` `(3)`: for `v < n`, every ordered `(v + 1)`-admissible word `w` of
`Λ`-weight `1` (`w.cVal p ⟨v, hv⟩ Λ.toRealTuple = Λ.toRealTuple ⟨v, hv⟩`) and every homogeneous
`(1, 0)` field `X ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)` satisfying the identities of `𝒯_{v+1}(ℬ_v)` on
`ℂⁿ` has `(ℒ(w; L_{p+2}, …, L_v, X) ∂∂̄ r_1)(0) = 0`. -/
def WeightOneHomogListsVanishDdbar {n : ℕ} (p v : ℕ) (Λ : C84.Weight n)
    (D : C84.BoundaryData n) : Prop :=
  ∀ (hv : v < n) (w : C84.Word n) (X : VField n),
    2 ≤ w.length →
    w.IsOrdered →
    w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
    w.cVal p ⟨v, hv⟩ Λ.toRealTuple = Λ.toRealTuple ⟨v, hv⟩ →
    X ∈ C84.HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
    D.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X →
    C84.evalListDdbar (cplx (D.r ⟨0, Nat.zero_lt_of_lt hv⟩))
      (C84.Word.realizeWith D.L ⟨v, hv⟩ X w) 0 = 0

/-- Item `(3)` of `c87:aux:W7b-interface-1984` (`c84:thm:6.1` in the form
`c84:aux:W4-interface-for-1987`): for any normalized plurisubharmonic homogeneous boundary system
`B ∈ ℋ_{p, n-v}(Λ)` (`p + 1 ≤ v < n`, `Λ ∈ Γ_{n, v+1}` standard) with `𝒞^v(B) = Λ^v`, if all
weight-`1` ordered `(v + 1)`-admissible homogeneous lists vanish (`WeightOneHomogListsVanishDdbar`),
then `(a)` all homogeneous ordered `(v + 1)`-admissible lists vanish (`AllHomogAdmissibleListsVanish`)
and `(b)` every active `r_k` (`k ∈ {1, p + 2, …, v}`) is independent of `z_{v+1}, …, z_n`
(`C84.W4.Thm61Concl p v B.toBoundaryData`). -/
def StmtC84Interface1987 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (Λ : C84.Weight n) (B : C84.BoundarySystem n Set.univ 0 p v),
    p + 1 ≤ v →
    v < n →
    Λ.InGammaNV (v + 1) →
    C84.IsStandardWeight p Λ →
    B ∈ C84.HomogeneousSystem p v Λ →
    C84.Normalized p v B.toBoundaryData →
    IsPshOn Set.univ B.r1 →
    C84.commutatorMultitypeV B = Λ.prefixTuple v →
    WeightOneHomogListsVanishDdbar p v Λ B.toBoundaryData →
    C84.W4.AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData ∧
    C84.W4.Thm61Concl p v B.toBoundaryData

/-- Item `(4)` of `c87:aux:W7b-interface-1984` (`c84:cor:3.5`, reusing `C84.W4.StmtE2` verbatim;
also reproved directly in `W7ba` as `c87:aux:W7b-list-weight`). -/
def StmtC84Cor35 : Prop :=
  C84.W4.StmtE2

/-! ### 2. Primary convention node `Catlin.C87.W7b.interface1984` (`c87:aux:W7b-interface-1984`) -/

/-- [c87:aux:W7b-interface-1984] Bundled statements from Catlin 1984 (`W1`, `W2`, `W4`) used in
Chapter `W7ba` (Catlin 1987, §7, Convention 30.8). -/
structure interface1984 : Prop where
  /-- Item `(1)`: Theorem 6.3 with repaired pivot hypothesis `(3')` (`c84:thm:6.3`). -/
  thm63 : StmtC84Thm63
  /-- Item `(2)`: Proposition 4.4 on truncated boundary systems (`c84:prop:4.4`). -/
  prop44 : StmtC84Prop44
  /-- Theorem 6.1 across all levels (`c84:thm:6.1`). -/
  thm61 : StmtC84Thm61
  /-- Item `(3)`: Theorem 6.1 in the weight-`1` list form (`c84:aux:W4-interface-for-1987`). -/
  interface1987 : StmtC84Interface1987
  /-- Item `(4)`: Corollary 3.5 (`c84:cor:3.5`). -/
  cor35 : StmtC84Cor35

/-! ### 3. Master-induction extraction and `Γ'(T)` specialization API -/

/-- Master induction (`c84:thm:induction`: `∀ p η, C84.W4.levelPredicate p η`) immediately yields
`StmtC84Thm63` across all ranks `p` and levels `v ≥ p + 1`. -/
theorem stmtC84Thm63_of_levelPredicate
    (hInd : ∀ p η : ℕ, C84.W4.levelPredicate p η) : StmtC84Thm63 :=
  fun p v hpv => (hInd p v).thm63 hpv le_rfl

/-- Master induction (`c84:thm:induction`: `∀ p η, C84.W4.levelPredicate p η`) immediately yields
`StmtC84Thm61` across all ranks `p` and levels `v ≥ p + 1`. -/
theorem stmtC84Thm61_of_levelPredicate
    (hInd : ∀ p η : ℕ, C84.W4.levelPredicate p η) : StmtC84Thm61 :=
  fun p v hpv => (hInd p v).thm61 hpv le_rfl

namespace interface1984

/-- Construct `interface1984` from `c84:thm:induction`, `C84.W4.external` (`e6`, `e2`), and
`StmtC84Interface1987`. -/
theorem of_levelPredicate_and_external
    (hInd : ∀ p η : ℕ, C84.W4.levelPredicate p η)
    (hExt : C84.W4.external)
    (h1987 : StmtC84Interface1987) : interface1984 where
  thm63 := stmtC84Thm63_of_levelPredicate hInd
  prop44 := hExt.e6
  thm61 := stmtC84Thm61_of_levelPredicate hInd
  interface1987 := h1987
  cor35 := hExt.e2

/-- Apply `interface1987` with a `Γ'(T)` list weight `Λ_ext` of length `v + 1` (`λ_{2..p+1} = 2`,
`λ_{p+2} ≥ 3`) via `c84WeightOfGammaPrime`, discharging `InGammaNV (v + 1)` and `IsStandardWeight`
automatically. -/
theorem apply_interface1987_gammaPrime (hI : interface1984)
    {n q T p v : ℕ} {Λ_ext : _root_.List ℝ} (hΛ : Λ_ext ∈ GammaPrime n q T)
    (hlen : Λ_ext.length = v + 1) (hpv : p + 1 ≤ v) (hvn : v < n)
    (htwo : ∀ (i : ℕ) (hi : i < Λ_ext.length), 1 ≤ i → i ≤ p → Λ_ext[i]'hi = 2)
    (hge3 : 3 ≤ Λ_ext[p + 1]'(by omega))
    {B : C84.BoundarySystem n Set.univ 0 p v}
    (hHomog : B ∈ C84.HomogeneousSystem p v (c84WeightOfGammaPrime hΛ))
    (hNorm : C84.Normalized p v B.toBoundaryData)
    (hPsh : IsPshOn Set.univ B.r1)
    (hComm : C84.commutatorMultitypeV B = (c84WeightOfGammaPrime hΛ).prefixTuple v)
    (hLists : WeightOneHomogListsVanishDdbar p v (c84WeightOfGammaPrime hΛ) B.toBoundaryData) :
    C84.W4.Thm61Concl p v B.toBoundaryData :=
  (hI.interface1987 p v (c84WeightOfGammaPrime hΛ) B hpv hvn
    (hlen ▸ c84WeightOfGammaPrime_inGammaNV hΛ)
    (c84WeightOfGammaPrime_isStandardWeight hΛ (by omega) htwo hge3)
    hHomog hNorm hPsh hComm hLists).2

end interface1984

end Catlin.C87.W7b

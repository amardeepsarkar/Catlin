import Mathlib
import Catlin.C84.W1a.Distinguished
import Catlin.C84.W1a.Truncation
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W4a.LevelPredicate

set_option autoImplicit false

/-!
# Catlin.C84.W4a.External

Bundled `Prop` specifications `(E1)`–`(E12)` of all statements from earlier workstreams (`W1`, `W2`,
`W3`) cited by `W4`, in the exact form summarized by Convention 10.2
(`Catlin.C84.W4.external`, blueprint node `c84:aux:W4-external`, Catlin 1984 §§2–9).

Design notes:
* Individual theorem files (`Prop21.lean`, `Prop32.lean`, `Cor35.lean`, `Prop36.lean`, `Thm37.lean`,
  `Lem41.lean`, `Prop44.lean`, `Lem51.lean`, `Lem52.lean`, `Prop53.lean`, `Thm62.lean`, `Thm64.lean`,
  and W1a auxiliary lemmas) live in their respective modules.
* Convention 10.2 records the exact bundled interface `Catlin.C84.W4.external : Prop` (`StmtE1`
  through `StmtE12`), with `(E10)` and `(E11)` directly referencing `Level62` and `Level64` from
  `Catlin.C84.W4a.LevelPredicate`, and provides proved projection and specialization API (`0 sorry`).
-/

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. Auxiliary dilation-pullback, `C^∞_loc(ℂⁿ)` convergence, and Prop. 2.1 helpers -/

/-- Rescaled pullback `t^σ (Λ_t^* Z)` of a complex vector field `Z : CVField n` by the weighted
dilation `Λ_t(z) = (t^{μ_1} z_1, …, t^{μ_n} z_n)` (`c84:lem:4.1`, Convention 10.2 `(E5)`). -/
noncomputable def rescaledPullbackVF {n : ℕ} (μ : Fin n → ℝ) (σ t : ℝ) (Z : CVField n) :
    CVField n where
  hol := fun z => Cn.mk fun k =>
    ((Real.rpow t (σ - μ k) : ℝ) : ℂ) * Z.hol (weightDilation μ t z) k
  bar := fun z => Cn.mk fun k =>
    ((Real.rpow t (σ - μ k) : ℝ) : ℂ) * Z.bar (weightDilation μ t z) k

@[simp] theorem rescaledPullbackVF_one {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) (Z : CVField n) :
    rescaledPullbackVF μ σ 1 Z = Z := by
  cases Z
  simp only [rescaledPullbackVF]
  congr <;> funext z <;> apply Cn.ext <;> intro k <;> simp

/-- Convergence `F t → f` in `C^∞_loc(ℂⁿ)` as `t → 0⁺` for functions defined on shrinking balls
(`c84:lem:4.1`, Convention 10.2 `(E5)`): for every `R > 0`, `F t` is smooth on an open
neighbourhood of `closedBall 0 R` for small `t > 0`, and all real iterated Fréchet derivatives
converge uniformly on `closedBall 0 R`. -/
def TendstoCinftyLocZeroPlus {n : ℕ} (F : ℝ → Cn n → ℂ) (f : Cn n → ℂ) : Prop :=
  (∀ R : ℝ, 0 < R → ∃ tR > 0, ∀ t ∈ Set.Ioc (0 : ℝ) tR,
    ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧ ContDiffOn ℝ ∞ (F t) V) ∧
  (∀ R : ℝ, 0 < R → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ t₀ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
      ‖iteratedFDeriv ℝ m (F t) z - iteratedFDeriv ℝ m f z‖ ≤ ε)

theorem tendstoCinftyLocZeroPlus_const {n : ℕ} {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) :
    TendstoCinftyLocZeroPlus (fun _ => f) f := by
  refine ⟨fun R _ => ⟨1, zero_lt_one, fun _ _ =>
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_univ.mpr hf⟩⟩, ?_⟩
  intro R _ m ε hε
  refine ⟨1, zero_lt_one, fun _ _ z _ => ?_⟩
  simp [le_of_lt hε]

/-- Common zero locus `M^v := {z ∈ U : r_1(z) = 0, r_j(z) = 0 (p + 2 ≤ j ≤ v)}` of Proposition 2.1
(`c84:prop:2.1`). -/
def prop21Submanifold {n : ℕ} (U : Set (Cn n)) (p v : ℕ) (D : BoundaryData n) : Set (Cn n) :=
  {z ∈ U | ∀ k : Fin n, IsActiveSystemIdx p v k → D.r k z = 0}

/-- Case `(A0)` of Proposition 2.1 (1) (`c84:prop:2.1`): `leviRank > p` at `z`, and every boundary
system `B'` at `z` of length `v' ≥ p + 2` has `(c'_1, …, c'_{p+2}) < (c_1, …, c_{p+2})` (where
`c_{p+2} := c*_{p+2}(B_{p+1}; z₀)` when `v = p + 1`). -/
def Prop21CaseA0 {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (B : BoundarySystem n U₀ z₀ p v) (z : Cn n) : Prop :=
  p < leviRank B.r1 z ∧
  ∀ (U' : Set (Cn n)) (p' v' : ℕ), p + 2 ≤ v' →
    ∀ B' : BoundarySystem n U' z p' v', B'.r1 = B.r1 →
      WeightTuple.mk (fun i : Fin (p + 2) => commutatorEntry B' i.val) <
      WeightTuple.mk (fun i : Fin (p + 2) =>
        if i.val < v then commutatorEntry B i.val else commutatorNextEntry B)

/-- Case `(A1)` of Proposition 2.1 (1) (`c84:prop:2.1`): `leviRank = p` at `z`, and there is
`k ∈ {p + 2, …, v}` (`0`-based `p + 1 ≤ k.val < v`, prefix length `k.val`) such that `ℬ_{k-1}` is
a boundary system at `z` on `U` with `c*_k(ℬ_{k-1}; z) < c_k`, and every boundary system `B'` at
`z` of length `v' ≥ k` agreeing with `B` on the `(k - 1)`-prefix satisfies
`(c'_1, …, c'_k) < (c_1, …, c_k)`. -/
def Prop21CaseA1 {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (U : Set (Cn n)) (B : BoundarySystem n U₀ z₀ p v) (z : Cn n) : Prop :=
  leviRank B.r1 z = p ∧
  ∃ k : Fin n, p + 1 ≤ k.val ∧ k.val < v ∧
    B.toBoundaryData.IsSystemAt U z p k.val ∧
    B.toBoundaryData.cStar U p k.val z < ((B.c k : ℝ) : WithTop ℝ) ∧
    ∀ (U' : Set (Cn n)) (v' : ℕ), k.val + 1 ≤ v' →
      ∀ B' : BoundarySystem n U' z p v',
        B'.r ⟨0, B'.hn⟩ = B.r ⟨0, B.hn⟩ →
        (∀ j : Fin n, 1 ≤ j.val → j.val < k.val → B'.L j = B.L j) →
        (∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val →
          B'.r j = B.r j ∧ B'.c j = B.c j ∧ B'.w j = B.w j ∧ B'.useIm j = B.useIm j) →
        WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B' i.val) <
        WeightTuple.mk (fun i : Fin (k.val + 1) => commutatorEntry B i.val)

/-- Case `(B)` of Proposition 2.1 (1) (`c84:prop:2.1`): `leviRank = p` at `z`, `B` is a boundary
system at `z` on `U`, and `z ∈ M^v`. -/
def Prop21CaseB {n : ℕ} {U₀ : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (U : Set (Cn n)) (B : BoundarySystem n U₀ z₀ p v) (z : Cn n) : Prop :=
  leviRank B.r1 z = p ∧
  B.toBoundaryData.IsSystemAt U z p v ∧
  z ∈ prop21Submanifold U p v B.toBoundaryData

theorem prop21CaseA0_or_A1_of_notMem {n : ℕ} {U₀ U : Set (Cn n)} {z₀ z : Cn n} {p v : ℕ}
    {B : BoundarySystem n U₀ z₀ p v}
    (htri : Prop21CaseA0 B z ∨ Prop21CaseA1 U B z ∨ Prop21CaseB U B z)
    (hnot : z ∉ prop21Submanifold U p v B.toBoundaryData) :
    Prop21CaseA0 B z ∨ Prop21CaseA1 U B z := by
  rcases htri with h0 | h1 | hB
  · exact Or.inl h0
  · exact Or.inr h1
  · exact absurd hB.2.2 hnot

/-! ## 2. Clauses `(E1)`–`(E12)` of Convention 10.2 (`c84:aux:W4-external`) -/

/-- `(E1)` Proposition 3.2 (`c84:prop:3.2`): if `B ∈ 𝒜_{p, n-v}(Λ)` (`v < n`, `Λ ∈ Γ_{n, v+1}`
standard) and `g ∈ 𝒯_{v+1}(B)_0`, every `(1,0)` coefficient `a_l` of `g` lies in
`𝒜(1/λ_l - 1/λ_{v+1}; Λ)`. -/
def StmtE1 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (hv : v < n) (Λ : Weight n) (U : Set (Cn n))
    (B : BoundarySystem n U 0 p v) (g : GermConvention n U 0),
    IsStandardWeight p Λ →
    Λ.InGammaNV (v + 1) →
    B ∈ AclassSystem U p v Λ →
    B.toBoundaryData.IsSectionT U p v B.hn 0 g →
    ∀ l : Fin n, g.field.coeff l ∈ Aclass Λ.recip (Λ.recip l - Λ.recip ⟨v, hv⟩)

/-- Single-letter membership predicate for `(E2)` (`c84:cor:3.5`): letter `L` with assigned
reciprocal weight `σ` is either `L_k` / `L̄_k` (`2 ≤ k ≤ v`, `σ = 1/λ_k`) or `X` / `X̄` for a germ
`X ∈ 𝒯_{v+1}(B)_0` (`σ = 1/λ_{v+1}`). -/
def IsAllowedE2Letter {n : ℕ} {U : Set (Cn n)} {p v : ℕ} (hv : v < n) (Λ : Weight n)
    (B : BoundarySystem n U 0 p v) (L : CVField n) (σ : ℝ) : Prop :=
  (∃ k : Fin n, 1 ≤ k.val ∧ k.val < v ∧ σ = Λ.recip k ∧
    (L = CVField.ofHol (B.L k) ∨ L = CVField.ofBar (B.L k))) ∨
  (∃ g : GermConvention n U 0, B.toBoundaryData.IsSectionT U p v B.hn 0 g ∧
    σ = Λ.recip ⟨v, hv⟩ ∧
    (L = CVField.ofHol g.field ∨ L = CVField.ofBar g.field))

/-- `(E2)` Corollary 3.5 (`c84:cor:3.5`): under the hypotheses of `(E1)`, for any list
`Ls = [L¹, …, L^ℓ]` (`ℓ ≥ 2`) of allowed letters with weights `σ_i` (several different fields of
`𝒯_{v+1}(B)_0` allowed), `ℒ ∂r_1 ∈ 𝒜(1 - ∑_i σ_i; Λ)`. -/
def StmtE2 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (hv : v < n) (Λ : Weight n) (U : Set (Cn n))
    (B : BoundarySystem n U 0 p v) (Ls : _root_.List (CVField n)) (σ : Fin Ls.length → ℝ),
    IsStandardWeight p Λ →
    Λ.InGammaNV (v + 1) →
    B ∈ AclassSystem U p v Λ →
    2 ≤ Ls.length →
    (∀ i : Fin Ls.length, IsAllowedE2Letter hv Λ B (Ls.get i) (σ i)) →
    evalListD (cplx B.r1) Ls ∈ Aclass Λ.recip (1 - ∑ i : Fin Ls.length, σ i)

/-- `(E3)` Proposition 3.6 (`c84:prop:3.6`): if `B` is a boundary system about `0`,
`r_1 ∈ 𝒜(1; Λ)` (`Λ` standard), and `𝒞^v(B) = Λ^v`, then `r_k ∈ 𝒜(1/λ_k; Λ)` (`p + 2 ≤ k ≤ v`)
and, if `v < n`, `c*_{v+1}(B; 0) ≥ λ_{v+1}`. -/
def StmtE3 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (Λ : Weight n) (U : Set (Cn n)) (B : BoundarySystem n U 0 p v),
    IsStandardWeight p Λ →
    cplx B.r1 ∈ Aclass Λ.recip 1 →
    commutatorMultitypeV B = Λ.prefixTuple v →
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) ∧
    (∀ hv : v < n, Λ ⟨v, hv⟩ ≤ B.toBoundaryData.cStar U p v 0)

/-- `(E4)` Theorem 3.7 (`c84:thm:3.7`): for any boundary system `B` about `0` with `μ < n`,
`ℳ^{μ+1}(0) ≤ 𝒞^{μ+1}(B)` lexicographically. -/
def StmtE4 : Prop :=
  ∀ ⦃n : ℕ⦄ (p μ : ℕ) (_ : μ < n) (U : Set (Cn n)) (B : BoundarySystem n U 0 p μ),
    multitypePrefix (μ + 1) B.r1 0 ≤ commutatorMultitypeSucc B

/-- `(E5)` Lemma 4.1 (`c84:lem:4.1`) and `c84:def:truncation`: for finite standard `Λ`,
`t^{-s} g ∘ Λ_t → π_s(g)` for `g ∈ 𝒜(s; Λ)` and `t^σ Λ_t^* Z → π_σ^{\mathrm{vf}}(Z)` for
`Z ∈ 𝒱(σ; Λ)` in `C^∞_loc(ℂⁿ)` as `t → 0⁺`. -/
def StmtE5 : Prop :=
  ∀ ⦃n : ℕ⦄ (p : ℕ) (Λ : Weight n),
    IsStandardWeight p Λ →
    (∀ (s : ℝ) (g : Cn n → ℂ), g ∈ Aclass Λ.recip s →
      TendstoCinftyLocZeroPlus
        (fun t z => ((Real.rpow t (-s) : ℝ) : ℂ) * g (weightDilation Λ.recip t z))
        (piFn Λ.recip s g)) ∧
    (∀ (σ : ℝ) (Z : CVField n), Z ∈ Vclass Λ.recip σ →
      ∀ k : Fin n,
        TendstoCinftyLocZeroPlus
          (fun t => (rescaledPullbackVF Λ.recip σ t Z).coeff k)
          ((piVF Λ.recip σ Z).coeff k) ∧
        TendstoCinftyLocZeroPlus
          (fun t => (rescaledPullbackVF Λ.recip σ t Z).coeffBar k)
          ((piVF Λ.recip σ Z).coeffBar k))

/-- `(E6)` Proposition 4.4 (`c84:prop:4.4`): for `Λ ∈ Γ_{n, v+1}` standard, `B ∈ 𝒜_{p, n-v}(Λ)`,
and `𝒞^v(B) = Λ^v`, the truncation `B̃_v` (`truncation Λ B.toBoundaryData`) is a homogeneous
boundary system in `ℋ_{p, n-v}(Λ)` with `𝒞^v(B̃_v) = Λ^v` (preserving `c*_{v+1} = λ_{v+1}` when
attained); if `r_1` is Levi pseudoconvex near `0`, `r̃_1` is plurisubharmonic on `ℂⁿ`; and if
`v < n` and `c*_{v+1}(B; 0) > λ_{v+1}`, every homogeneous ordered `(v + 1)`-admissible list of
`B̃_v` vanishes at `0`. -/
def StmtE6 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (Λ : Weight n) (U : Set (Cn n)) (B : BoundarySystem n U 0 p v),
    IsStandardWeight p Λ →
    Λ.InGammaNV (v + 1) →
    B ∈ AclassSystem U p v Λ →
    commutatorMultitypeV B = Λ.prefixTuple v →
    ∃ Btilde : BoundarySystem n Set.univ 0 p v,
      Btilde.toBoundaryData = truncation Λ B.toBoundaryData ∧
      Btilde ∈ HomogeneousSystem p v Λ ∧
      commutatorMultitypeV Btilde = Λ.prefixTuple v ∧
      (∀ hv : v < n, B.toBoundaryData.cStar U p v 0 = Λ ⟨v, hv⟩ →
        Btilde.toBoundaryData.cStar Set.univ p v 0 = Λ ⟨v, hv⟩) ∧
      (LeviPscNear U B.r1 0 → IsPshOn Set.univ Btilde.r1) ∧
      (∀ hv : v < n, Λ ⟨v, hv⟩ < B.toBoundaryData.cStar U p v 0 →
        AllHomogAdmissibleListsVanish p v Λ Btilde.toBoundaryData)

/-- `(E7)` `𝒦(Λ)` (`c84:def:K-maps`), Lemma 5.1 (`c84:lem:5.1`), and Lemma 5.2 (`c84:lem:5.2`):
closure of `𝒦(Λ)` under composition and global inversion, and pullback invariance of
`ℋ_{p, n-v}(Λ)`, `𝒜_{p, n-v}(Λ)`, `𝒞`, `c*_{v+1}`, and `IsPshOn`. -/
def StmtE7 : Prop :=
  ∀ ⦃n : ℕ⦄ (p : ℕ) (Λ : Weight n),
    IsStandardWeight p Λ →
    (∀ Φ ∈ Λ.kmaps, Φ 0 = 0) ∧
    (∀ Φ' ∈ Λ.kmaps, ∀ Φ'' ∈ Λ.kmaps, (Φ' ∘ Φ'') ∈ Λ.kmaps) ∧
    (∀ Φ ∈ Λ.kmaps, Function.Bijective Φ ∧ kmapInvCn Φ ∈ Λ.kmaps) ∧
    (∀ (v : ℕ) (B : BoundarySystem n Set.univ 0 p v), B ∈ HomogeneousSystem p v Λ →
      ∀ Φ ∈ Λ.kmaps, ∃ B' : BoundarySystem n Set.univ 0 p v,
        B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
        B' ∈ HomogeneousSystem p v Λ ∧
        commutatorMultitype B' = commutatorMultitype B ∧
        (∀ _ : v < n, B'.toBoundaryData.cStar Set.univ p v 0 =
          B.toBoundaryData.cStar Set.univ p v 0) ∧
        (IsPshOn Set.univ B.r1 → IsPshOn Set.univ B'.r1)) ∧
    (∀ (v : ℕ) (U : Set (Cn n)) (B : BoundarySystem n U 0 p v), B ∈ AclassSystem U p v Λ →
      ∀ Φ ∈ Λ.kmaps, ∃ B' : BoundarySystem n (Φ ⁻¹' U) 0 p v,
        B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
        B' ∈ AclassSystem (Φ ⁻¹' U) p v Λ ∧
        commutatorMultitype B' = commutatorMultitype B ∧
        (∀ _ : v < n, B'.toBoundaryData.cStar (Φ ⁻¹' U) p v 0 =
          B.toBoundaryData.cStar U p v 0) ∧
        (IsPshOn U B.r1 → IsPshOn (Φ ⁻¹' U) B'.r1))

/-- `(E8)` `c84:def:normalized` and Proposition 5.3 (`c84:prop:5.3`): for every standard `Λ` and
`B ∈ ℋ_{p, n-v}(Λ)` with `r_1` plurisubharmonic on `ℂⁿ`, there is `Φ ∈ 𝒦(Λ)` such that `Φ^* B` is
normalized (`NormalizedSystem p v Λ`). -/
def StmtE8 : Prop :=
  ∀ ⦃n : ℕ⦄ (p v : ℕ) (Λ : Weight n) (B : BoundarySystem n Set.univ 0 p v),
    IsStandardWeight p Λ →
    B ∈ HomogeneousSystem p v Λ →
    IsPshOn Set.univ B.r1 →
    ∃ Φ ∈ Λ.kmaps, ∃ B' ∈ NormalizedSystem p v Λ,
      B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
      commutatorMultitype B' = commutatorMultitype B ∧
      (∀ _ : v < n, B'.toBoundaryData.cStar Set.univ p v 0 =
        B.toBoundaryData.cStar Set.univ p v 0)

/-- `(E9)` `c84:def:param-family`: every homogeneous `N`-parameter family `F ∈ ℋ_{p, n-v}(Λ*)`
consists of smooth boundary-system slices `F.slice θ` (`θ ∈ ℂᴺ`), and `N = 0` constant families
embed `HomogeneousSystem p v Λ` (`ParamFamily.constOfBoundarySystem`, proved in `W2a`). -/
def StmtE9 : Prop :=
  ∀ ⦃n N : ℕ⦄ (p v : ℕ) (Λ₀ : Weight n) (ε : ℝ) (F : ParamFamily n N p v),
    IsStandardWeight p Λ₀ → 0 < ε → F ∈ HomogParamFamily n N p v Λ₀.recip ε →
    ∀ θ : Cn N, (F.toParamData.sliceData θ).IsSystemAt Set.univ 0 p v

/-- `(E10)` Theorem 6.2 (`c84:thm:6.2`, owner W3) across all ranks `p` and levels `v ≥ p + 1`:
under `Thm61Hyp`, `r_k = 0` on `A_{v+1}` for all `k ∈ {1, p + 2, …, v}`. -/
def StmtE10 : Prop :=
  ∀ p v : ℕ, p + 1 ≤ v → Level62 p v

/-- `(E11)` Theorem 6.4 (`c84:thm:6.4`, owner W2) across all ranks `p` and levels `v ≥ p + 1` in
W2's full statement (`λ_v ≤ λ` and `Λ ∈ Γ_{n, v+1}`). -/
def StmtE11 : Prop :=
  ∀ p v : ℕ, p + 1 ≤ v → Level64 p v

/-- `(E12)` Bundled W1 statements used by W4 (`c84:aux:W1-multitype-exists`,
`c84:aux:W1-low-multitype`, `c84:aux:W1-biholo-invariance`, `c84:aux:W1-prefix`,
`c84:aux:W1-frames`, `c84:aux:W1-lower-lists`, `c84:aux:W1-rk-vanish`, `c84:aux:W1-extension`,
and `c84:prop:2.1`). -/
structure StmtE12 : Prop where
  /-- `c84:aux:W1-multitype-exists`: LUB existence, attainment, and approach in `Γ_n`. -/
  multitype_exists : ∀ ⦃n : ℕ⦄ (D : Set (Weight n)), D.Nonempty →
    IsLUB D (weightSup D) ∧
    (∀ j : Fin n, weightSup D j < ⊤ → ∃ Λ ∈ D, ∀ i ≤ j, Λ i = weightSup D i) ∧
    (∀ j : Fin n, (∀ i < j, weightSup D i < ⊤) → ∀ T : ℝ, (T : WithTop ℝ) < weightSup D j →
      ∃ Λ ∈ D, (∀ i < j, Λ i = weightSup D i) ∧ (T : WithTop ℝ) < Λ j)
  /-- `c84:aux:W1-low-multitype`: distinguished `(1, 2, …, 2, 3, …, 3)`, upper bound
  `(1, 2, …, 2, ∞, …, ∞)`, and initial entries `m_1 = 1`, `m_{2..p+1} = 2`, `m_{p+2} ≥ 3`. -/
  low_multitype : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (r₁ : Cn n → ℝ) (z₀ : Cn n),
    IsLocalDefining U r₁ → z₀ ∈ U → r₁ z₀ = 0 → LeviPscNear U r₁ z₀ →
    (∃ Λsharp ∈ Distinguished r₁ z₀,
      IsStandardWeight (leviRank r₁ z₀) Λsharp ∧
      ∀ i : Fin n, leviRank r₁ z₀ + 1 ≤ i.val → Λsharp i = 3) ∧
    (∀ Λ ∈ Distinguished r₁ z₀,
      Λ.toTuple ≤ WeightTuple.mk (fun i : Fin n =>
        if i.val = 0 then 1 else if i.val ≤ leviRank r₁ z₀ then 2 else ⊤)) ∧
    HasBaseWeights (leviRank r₁ z₀) (multitype r₁ z₀) ∧
    (∀ i : Fin n, leviRank r₁ z₀ + 1 ≤ i.val → (3 : WithTop ℝ) ≤ multitype r₁ z₀ i)
  /-- `c84:aux:W1-biholo-invariance`: pullback of a boundary system by a biholomorphism. -/
  biholo_invariance : ∀ ⦃n : ℕ⦄ (V U : Set (Cn n)) (Φ Ψ : Cn n → Cn n) (w₀ z₀ : Cn n)
    (p v : ℕ) (B : BoundarySystem n U z₀ p v),
    IsBiholomorphismOn V U Φ Ψ → w₀ ∈ V → Φ w₀ = z₀ →
    leviRank (B.r1 ∘ Φ) w₀ = leviRank B.r1 z₀ ∧
    ∃ B' : BoundarySystem n V w₀ p v,
      B'.toBoundaryData = B.toBoundaryData.pullback Φ ∧
      commutatorMultitype B' = commutatorMultitype B ∧
      (∀ _ : v < n, B'.toBoundaryData.cStar V p v w₀ = B.toBoundaryData.cStar U p v z₀)
  /-- `c84:aux:W1-prefix`: sub-system `ℬ_μ` (`p + 1 ≤ μ ≤ v`) on open `U' ⊆ U` around `z₀`. -/
  prefix_system : ∀ ⦃n : ℕ⦄ (U U' : Set (Cn n)) (z₀ : Cn n) (p v μ : ℕ)
    (B : BoundarySystem n U z₀ p v),
    p + 1 ≤ μ → μ ≤ v → IsOpen U' → z₀ ∈ U' → U' ⊆ U →
    B.toBoundaryData.IsSystemAt U' z₀ p μ
  /-- `c84:aux:W1-frames`: nonvanishing of special Levi det and `(L_k r_k)`, dimension `n - μ` of
  `T_{μ+1, z}`, local smooth frames of `𝒯_{μ+1}(ℬ_μ)` near `z₀`, and Levi-rank lower bound /
  null-space identification `𝒩_z = T_{p+2, z}` when `leviRank = p`. -/
  frames : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ) (B : BoundarySystem n U z₀ p v),
    ∃ U₁ : Set (Cn n), IsOpen U₁ ∧ z₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      (∀ z ∈ U₁, ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (B.L k).apply (cplx (B.r k)) z ≠ 0) ∧
      (∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v → ∀ z ∈ U₁,
        Module.finrank ℂ (B.toBoundaryData.pointwiseT p μ z) = n - μ) ∧
      (∀ (μ : ℕ), p + 1 ≤ μ → μ ≤ v → μ < n →
        ∃ X : Fin (n - μ) → VField n,
          (∀ i : Fin (n - μ), ContDiffOn ℝ ∞ (X i) U₁ ∧
            B.toBoundaryData.SatisfiesTOn p μ B.hn U₁ (X i)) ∧
          (∀ z ∈ U₁, LinearIndependent ℂ (fun i : Fin (n - μ) => X i z))) ∧
      (∀ z ∈ U₁, B.r1 z = 0 →
        p ≤ leviRank B.r1 z ∧
        (leviRank B.r1 z = p → leviNull B.r1 z = B.toBoundaryData.pointwiseT p (p + 1) z))
  /-- `c84:aux:W1-lower-lists` (a): ordered `[p + 2, v]`-words of weight `< 1` vanish at `z₀`. -/
  lower_lists : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ)
    (B : BoundarySystem n U z₀ p v) (w : Word n),
    w.IsRangeWord (p + 1) (v - 1) → w.IsOrdered →
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < v),
      (w.countIdx k : ℝ) / B.c k) < 1 →
    evalListD (cplx B.r1) (Word.realize B.L w) z₀ = 0
  /-- `c84:aux:W1-lower-lists` (b): for `v < n`, ordered `(v + 1)`-words of weight `< 1` (with
  `1 / ∞ = 0` via `wtRecip`) vanish at `z₀` for every germ `g ∈ 𝒯_{v+1}(ℬ_v)_{z₀}`. -/
  lower_lists_step : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ) (hv : v < n)
    (B : BoundarySystem n U z₀ p v) (w : Word n) (g : GermConvention n U z₀),
    w.IsStepWord p ⟨v, hv⟩ → w.IsOrdered →
    B.toBoundaryData.IsSectionT U p v B.hn z₀ g →
    w.lowerWeightSum p ⟨v, hv⟩ B.c +
      (w.countIdx ⟨v, hv⟩ : ℝ) * wtRecip (B.toBoundaryData.cStar U p v z₀) < 1 →
    evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, hv⟩ g.field w) z₀ = 0
  /-- `c84:aux:W1-rk-vanish`: `r_k(z₀) = 0` for all `k ∈ {1, p + 2, …, v}`. -/
  rk_vanish : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ)
    (B : BoundarySystem n U z₀ p v) (k : Fin n),
    IsActiveSystemIdx p v k → B.r k z₀ = 0
  /-- `c84:aux:W1-extension`: when `v < n` and `c*_{v+1}(B; z₀) < ∞`, `B` extends to `ℬ_{v+1}` on
  a shrunk neighbourhood `U₂ ⊆ U` with `c_{v+1} = c*_{v+1}(B; z₀)`. -/
  extension : ∀ ⦃n : ℕ⦄ (U : Set (Cn n)) (z₀ : Cn n) (p v : ℕ) (hv : v < n)
    (B : BoundarySystem n U z₀ p v),
    B.toBoundaryData.cStar U p v z₀ < ⊤ →
    ∃ (U₂ : Set (Cn n)) (B' : BoundarySystem n U₂ z₀ p (v + 1)),
      IsOpen U₂ ∧ z₀ ∈ U₂ ∧ U₂ ⊆ U ∧
      B'.r ⟨0, B'.hn⟩ = B.r ⟨0, B.hn⟩ ∧
      ((B'.c ⟨v, hv⟩ : ℝ) : WithTop ℝ) = B.toBoundaryData.cStar U p v z₀ ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < v → B'.L k = B.L k) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        B'.r k = B.r k ∧ B'.c k = B.c k ∧ B'.w k = B.w k ∧ B'.useIm k = B.useIm k)
  /-- `c84:prop:2.1`: full Proposition 2.1 ((1) trichotomy `(A0) / (A1) / (B)` on `U ∩ {r_1 = 0}`,
  whence `(2)` outside `M^v`, and `(3)` embedded submanifold `M^v`, CR/holomorphic dimensions, and
  `T^N_z M^v ⊆ T_{v+1, z}` with equality at `z₀`). -/
  prop21 : ∀ ⦃n : ℕ⦄ (U₀ : Set (Cn n)) (z₀ : Cn n) (p v : ℕ)
    (B : BoundarySystem n U₀ z₀ p v),
    ∃ U : Set (Cn n), IsOpen U ∧ z₀ ∈ U ∧ U ⊆ U₀ ∧
      let Mv := prop21Submanifold U p v B.toBoundaryData
      (∀ z ∈ U, B.r1 z = 0 →
        Prop21CaseA0 B z ∨ Prop21CaseA1 U B z ∨ Prop21CaseB U B z) ∧
      IsEmbeddedSubmanifoldCodim (v - p) Mv ∧
      HasCRDim Mv (n - v + p) ∧
      holomorphicDim B.r1 Mv = n - v ∧
      z₀ ∈ Mv ∧
      (∀ z ∈ Mv, nullTangent B.r1 Mv z ≤ B.toBoundaryData.pointwiseT p v z) ∧
      nullTangent B.r1 Mv z₀ = B.toBoundaryData.pointwiseT p v z₀

/-- [c84:aux:W4-external] Bundled external statements `(E1)`–`(E12)` from workstreams `W1`, `W2`,
and `W3` used across `W4a`–`W4e` (Convention 10.2). -/
structure external : Prop where
  e1 : StmtE1
  e2 : StmtE2
  e3 : StmtE3
  e4 : StmtE4
  e5 : StmtE5
  e6 : StmtE6
  e7 : StmtE7
  e8 : StmtE8
  e9 : StmtE9
  e10 : StmtE10
  e11 : StmtE11
  e12 : StmtE12

/-! ## 3. Unconditionally proved parts & specialization API -/

/-- `(E9)` holds unconditionally from `ParamFamily.slice_isSystem` (`W2a/ParamFamily.lean`). -/
theorem stmtE9_holds : StmtE9 :=
  fun _ _ _ _ _ _ F _ _ _ θ => F.slice_isSystem θ

/-- The `Φ(0) = 0` part of `(E7)` holds unconditionally from `Kmaps.map_zero` (`W2a/Kmaps.lean`). -/
theorem map_zero_of_isStandardWeight {n p : ℕ} {Λ : Weight n} (hStd : IsStandardWeight p Λ)
    {Φ : Cn n → Cn n} (hΦ : Φ ∈ Λ.kmaps) : Φ 0 = 0 :=
  Kmaps.map_zero (Λ.isFinite_iff_recip_pos.mp hStd.isFinite) hΦ

/-- Prefix truncation on the *same* open set `U` (`c84:aux:W1-prefix` for `U' = U`) holds
unconditionally from the `BoundarySystem` axioms. -/
def BoundarySystem.truncSameAmbient {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v μ : ℕ}
    (B : BoundarySystem n U z₀ p v) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) :
    BoundarySystem n U z₀ p μ where
  toBoundaryData := B.toBoundaryData
  hn := B.hn
  hpv := hpμ
  hvn := le_trans hμv B.hvn
  hz₀ := B.hz₀
  r1_def := B.r1_def
  r1_zero := B.r1_zero
  rank_eq := B.rank_eq
  rk_smooth := fun k hk1 hkμ => B.rk_smooth k hk1 (lt_of_lt_of_le hkμ hμv)
  Lj_smooth := fun j hj1 hjμ => B.Lj_smooth j hj1 (lt_of_lt_of_le hjμ hμv)
  ck_pos := fun k hk1 hkμ => B.ck_pos k hk1 (lt_of_lt_of_le hkμ hμv)
  bs1_tang := B.bs1_tang
  bs1_inv := B.bs1_inv
  bs2_a := fun k hk1 hkμ => B.bs2_a k hk1 (lt_of_lt_of_le hkμ hμv)
  bs2_b := fun k hk1 hkμ => B.bs2_b k hk1 (lt_of_lt_of_le hkμ hμv)
  bs2_c := fun k hk1 hkμ => B.bs2_c k hk1 (lt_of_lt_of_le hkμ hμv)
  bs2_d := fun k hk1 hkμ => B.bs2_d k hk1 (lt_of_lt_of_le hkμ hμv)
  bs2_e := fun k hk1 hkμ => B.bs2_e k hk1 (lt_of_lt_of_le hkμ hμv)

theorem isSystemAt_truncSameAmbient {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v μ : ℕ}
    (B : BoundarySystem n U z₀ p v) (hpμ : p + 1 ≤ μ) (hμv : μ ≤ v) :
    B.toBoundaryData.IsSystemAt U z₀ p μ :=
  ⟨BoundarySystem.truncSameAmbient B hpμ hμv, rfl⟩

/-- If `∀ η, levelPredicate p η` holds for all `p` (`c84:thm:induction`), both `(E10)` and `(E11)`
follow immediately. -/
theorem stmtE10_of_levelPredicate (h : ∀ p η : ℕ, levelPredicate p η) : StmtE10 :=
  fun p v hpv => (h p v).thm62 hpv le_rfl

theorem stmtE11_of_levelPredicate (h : ∀ p η : ℕ, levelPredicate p η) : StmtE11 :=
  fun p v hpv => (h p v).thm64 hpv le_rfl

end Catlin.C84.W4

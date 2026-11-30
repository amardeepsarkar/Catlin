import Catlin.C87.W6a.AdmissibleCoords

/-!
# Catlin.C87.W6a.GoodSet

Analytic cover data `(U', U'', μ, d)`, lowest-degree homogeneous Taylor part `d̃`, exceptional
cone `X'`, projective smoothness and tangent spaces, and the set of good chart parameters `a ∈ ℂ^{N_q}`
satisfying `(G1)`–`(G3)` (blueprint definition `c87:def:W6-good-set`; Catlin 1987, p. 142).

* `polydisc r`, `cylinderSet U' U''`, `CoverData n q V` (`found:analytic-cover` + cone estimate).
* `homogTaylorPoly m d`, `initialTaylorDeg d`, `initialTaylorPoly d`, `tildeD d`.
* `exceptionalCone V d`: `X' = {z ∈ C_0(V_q) : z_q d̃(z') = 0}`.
* `IsProjSmoothPoint Y y` and `projTangentSpace Y y` (`T_y Y ≤ ℂⁿ / ℂ y`).
* `IsGoodParam V d a` and `Catlin.C87.W6.goodSet V cd`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- Open polydisc `{w ∈ ℂᵐ : ∀ i, ‖w_i‖ < r_i}` centred at `0 ∈ ℂᵐ`. -/
def polydisc {m : ℕ} (r : Fin m → ℝ) : Set (Cn m) :=
  {w : Cn m | ∀ i : Fin m, ‖w i‖ < r i}

/-- Product open set `U' × U'' ⊆ ℂ^q × ℂ^{n - q}` viewed inside `ℂⁿ` via `(projFirst q, projRest q)`. -/
def cylinderSet {n q : ℕ} (U' : Set (Cn q)) (U'' : Set (Cn (n - q))) : Set (Cn n) :=
  {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''}

theorem isOpen_polydisc {m : ℕ} (r : Fin m → ℝ) : IsOpen (polydisc r) := by
  have heq : polydisc r = ⋂ i : Fin m, {w : Cn m | ‖w i‖ < r i} := by
    ext w; simp [polydisc]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous (fun w : Cn m => ‖(EuclideanSpace.proj (𝕜 := ℂ) i) w‖) :=
    continuous_norm.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
  exact isOpen_lt hc continuous_const

theorem zero_mem_polydisc {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) :
    (0 : Cn m) ∈ polydisc r := by
  intro i; simp [hr i]

theorem isOpen_cylinderSet {n q : ℕ} {U' : Set (Cn q)} {U'' : Set (Cn (n - q))}
    (hU' : IsOpen U') (hU'' : IsOpen U'') : IsOpen (cylinderSet U' U'') :=
  (hU'.preimage (projFirst q).continuous).inter (hU''.preimage (projRest q).continuous)

/-- Bundled local analytic-cover data `(U', U'', μ, d)` for `V_q` in admissible coordinates,
combining `found:analytic-cover` with the cone estimate on `B(0, ρ_c)` (`c87:def:W6-good-set`). -/
structure CoverData (n q : ℕ) (V : SetGerm0 n) where
  /-- Base polydisc radii `r' : Fin q → ℝ` (`U' = polydisc r'`). -/
  r' : Fin q → ℝ
  /-- Fibre polydisc radii `r'' : Fin (n - q) → ℝ` (`U'' = polydisc r''`). -/
  r'' : Fin (n - q) → ℝ
  /-- Positivity of base radii. -/
  hr'_pos : ∀ i : Fin q, 0 < r' i
  /-- Positivity of fibre radii. -/
  hr''_pos : ∀ j : Fin (n - q), 0 < r'' j
  /-- Closed analytic representative of `V_q` in `U' × U''`. -/
  repVq : Set (Cn n)
  /-- `repVq` is complex-analytic in `U' × U''`. -/
  isAnalytic_repVq : IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) repVq
  /-- `repVq` represents the germ `V_q` at `0`. -/
  germ_repVq : SetGerm.ofSet repVq = V.purePart q
  /-- Radius `ρ_c > 0` for the cone estimate. -/
  ρ_c : ℝ
  /-- Constant `C_c > 0` for the cone estimate. -/
  C_c : ℝ
  /-- `0 < ρ_c`. -/
  hρ_pos : 0 < ρ_c
  /-- `0 < C_c`. -/
  hC_pos : 0 < C_c
  /-- `U' × U'' ⊆ B(0, ρ_c)`. -/
  cyl_subset_ball : cylinderSet (polydisc r') (polydisc r'') ⊆ Metric.ball (0 : Cn n) ρ_c
  /-- Cone estimate `‖z''‖ ≤ C_c ‖z'‖` on `repVq ∩ B(0, ρ_c)`. -/
  cone_est : ∀ z ∈ repVq ∩ Metric.ball (0 : Cn n) ρ_c,
    ‖projRest q z‖ ≤ C_c * ‖projFirst q z‖
  /-- Sheet multiplicity `μ ≥ 1`. -/
  μ : ℕ
  /-- `1 ≤ μ`. -/
  hμ_pos : 1 ≤ μ
  /-- Discriminant function `d : ℂ^q → ℂ`. -/
  d : Cn q → ℂ
  /-- `d` is holomorphic on `U'`. -/
  holo_d : DifferentiableOn ℂ d (polydisc r')
  /-- `d` is not identically zero on `U'`. -/
  d_not_ident_zero : ∃ w' ∈ polydisc r', d w' ≠ 0
  /-- Clause (i): `π|_{V_q} : repVq → U'` is proper. -/
  isProper_proj :
    IsProperMap (fun x : repVq =>
      (⟨projFirst q x.1, (isAnalytic_repVq.2.1 x.2).1⟩ : polydisc r'))
  /-- Clause (i): `repVq ∩ π⁻¹(0) = {0}`. -/
  fiber_zero : repVq ∩ {z : Cn n | projFirst q z = 0} = {(0 : Cn n)}
  /-- Clause (ii): local `μ`-sheeted holomorphic graph decomposition over `U' \ {d = 0}`. -/
  local_graphs :
    ∀ w' ∈ polydisc r', d w' ≠ 0 →
      ∃ N : Set (Cn q), IsOpen N ∧ w' ∈ N ∧ N ⊆ polydisc r' \ {u : Cn q | d u = 0} ∧
        ∃ g : Fin μ → Cn q → Cn (n - q),
          (∀ l : Fin μ, DifferentiableOn ℂ (g l) N) ∧
          (∀ l : Fin μ, ∀ u ∈ N, g l u ∈ polydisc r'') ∧
          (∀ l₁ l₂ : Fin μ, l₁ ≠ l₂ → ∀ u ∈ N, g l₁ u ≠ g l₂ u) ∧
          repVq ∩ cylinderSet N (polydisc r'') =
            ⋃ l : Fin μ, {z : Cn n | ∃ u ∈ N, combineCoords u (g l u) = z}

/-- Base polydisc `U' ⊆ ℂ^q` of `cd : CoverData n q V`. -/
def CoverData.U' {n q : ℕ} {V : SetGerm0 n} (cd : CoverData n q V) : Set (Cn q) :=
  polydisc cd.r'

/-- Fibre polydisc `U'' ⊆ ℂ^{n-q}` of `cd : CoverData n q V`. -/
def CoverData.U'' {n q : ℕ} {V : SetGerm0 n} (cd : CoverData n q V) : Set (Cn (n - q)) :=
  polydisc cd.r''

/-! ### Initial homogeneous Taylor polynomial `d̃` and exceptional cone `X'` -/

/-- Finset of multi-indices `α : Fin q → ℕ` of total degree `|α| = m`. -/
def homogMidxFinset (q m : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q => Finset.range (m + 1)).filter fun α => midxAbs α = m

@[simp] theorem mem_homogMidxFinset {q m : ℕ} {α : Fin q → ℕ} :
    α ∈ homogMidxFinset q m ↔ midxAbs α = m := by
  simp only [homogMidxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ midxAbs α :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

/-- Homogeneous holomorphic Taylor polynomial of degree `m` at `0 ∈ ℂ^q` of `d : ℂ^q → ℂ`. -/
noncomputable def homogTaylorPoly {q : ℕ} (m : ℕ) (d : Cn q → ℂ) : Poly (Fin q) :=
  ∑ α ∈ homogMidxFinset q m,
    MvPolynomial.C (wirt α 0 d 0 / (midxFact α : ℂ)) * Poly.zmono α 0

/-- Lowest degree `m ∈ ℕ` for which `homogTaylorPoly m d ≠ 0` (`0` if all vanish). -/
noncomputable def initialTaylorDeg {q : ℕ} (d : Cn q → ℂ) : ℕ :=
  sInf {m : ℕ | homogTaylorPoly m d ≠ 0}

/-- Lowest-degree nonzero homogeneous polynomial in the holomorphic Taylor series of `d` at `0`
(`0` if all vanish). -/
noncomputable def initialTaylorPoly {q : ℕ} (d : Cn q → ℂ) : Poly (Fin q) :=
  homogTaylorPoly (initialTaylorDeg d) d

/-- Polynomial function `d̃ : ℂ^q → ℂ` defined by `initialTaylorPoly d` (`c87:def:W6-good-set`). -/
noncomputable def tildeD {q : ℕ} (d : Cn q → ℂ) : Cn q → ℂ :=
  Poly.toFn (initialTaylorPoly d)

/-- Exceptional cone `X' := {z ∈ C_0(V_q) : z_q d̃(z') = 0}` (`c87:def:W6-good-set`; uses `0` for
`z_q` in the degenerate out-of-range case `q = 0` or `q > n`). -/
noncomputable def exceptionalCone {n q : ℕ} (V : SetGerm0 n) (d : Cn q → ℂ) : Set (Cn n) :=
  {z ∈ tangentCone (V.purePart q) |
    (if h : 1 ≤ q ∧ q ≤ n then z ⟨q - 1, by omega⟩ else 0) * tildeD d (projFirst q z) = 0}

/-! ### Projective smooth points and tangent spaces for `(G3)` -/

/-- Holomorphic curve tangent vectors to `X ⊆ ℂⁿ` at `w ∈ ℂⁿ`. -/
def holCurveTangentSet {n : ℕ} (X : Set (Cn n)) (w : Cn n) : Set (Cn n) :=
  {v : Cn n | ∃ γ : ℂ → Cn n, DifferentiableAt ℂ γ 0 ∧ γ 0 = w ∧
    (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ X) ∧ deriv γ 0 = v}

/-- `y ∈ ℙ(ℂⁿ)` is a smooth point of `Y ⊆ ℙ(ℂⁿ)` if `y ∈ Y` and the affine cone `affineCone Y`
is an embedded complex submanifold of some dimension `d ≥ 1` at `y.rep`. -/
def IsProjSmoothPoint {n : ℕ} (Y : Set (ProjCn n)) (y : ProjCn n) : Prop :=
  y ∈ Y ∧ ∃ d : ℕ, 1 ≤ d ∧ IsComplexManifoldAt d (affineCone Y) y.rep

/-- Projective tangent space `T_y Y ≤ ℂⁿ / ℂ y` of `Y ⊆ ℙ(ℂⁿ)` at `y ∈ ℙ(ℂⁿ)`. -/
noncomputable def projTangentSpace {n : ℕ} (Y : Set (ProjCn n)) (y : ProjCn n) :
    Submodule ℂ (Cn n ⧸ y.submodule) :=
  Submodule.map y.submodule.mkQ
    (Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep))

/-- Good parameter predicate `(G1)`–`(G3)` for `a ∈ ℂ^{N_q}` with respect to `V` and discriminant
`d : ℂ^q → ℂ` (`c87:def:W6-good-set`). -/
def IsGoodParam {n q : ℕ} (V : SetGerm0 n) (d : Cn q → ℂ) (a : Cn (Nq n q)) : Prop :=
  ((planeSubspace a : Set (Cn n)) ∩ tangentCone (V.lowerPart q) ⊆ {(0 : Cn n)}) ∧
  ((planeSubspace a : Set (Cn n)) ∩ exceptionalCone (q := q) V d ⊆ {(0 : Cn n)}) ∧
  (let Ia := projOfSet (planeSubspace a : Set (Cn n)) ∩ projOfSet (tangentCone (V.purePart q))
   Ia.Finite ∧
   ∀ y ∈ Ia,
     IsProjSmoothPoint (projOfSet (tangentCone (V.purePart q))) y ∧
     projTangentSpace (projOfSet (tangentCone (V.purePart q))) y ⊓
       projTangentSpace (projOfSet (planeSubspace a : Set (Cn n))) y = ⊥)

/-- [c87:def:W6-good-set] Set of good chart parameters `a ∈ ℂ^{N_q}` satisfying `(G1)`–`(G3)` for
an analytic germ `V` of dimension `q` and cover data `cd : CoverData n q V`. -/
def goodSet {n q : ℕ} (V : SetGerm0 n) (cd : CoverData n q V) : Set (Cn (Nq n q)) :=
  {a : Cn (Nq n q) | IsGoodParam (q := q) V cd.d a}

section API

theorem mem_goodSet_iff {n q : ℕ} (V : SetGerm0 n) (cd : CoverData n q V)
    (a : Cn (Nq n q)) :
    a ∈ goodSet V cd ↔ IsGoodParam (q := q) V cd.d a := Iff.rfl

theorem homogTaylorPoly_isHolomorphic {q : ℕ} (m : ℕ) (d : Cn q → ℂ) :
    (homogTaylorPoly m d).IsHolomorphic := by
  intro α β hne
  by_contra hβ
  apply hne
  simp only [homogTaylorPoly]
  -- Every summand has β' = 0
  have hsum : ∀ γ ∈ homogMidxFinset q m,
      Poly.zcoeff (MvPolynomial.C (wirt γ 0 d 0 / (midxFact γ : ℂ)) * Poly.zmono γ 0) α β = 0 := by
    intro γ _
    simp only [Poly.zcoeff, Poly.zmono, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    have hneq : ¬ Poly.biIdx γ 0 = Poly.biIdx α β := by
      intro heq
      apply hβ
      funext i
      have hi := congrArg (fun x => x (Sum.inr i)) heq
      simpa [Poly.biIdx_inr] using hi.symm
    simp [hneq]
  simp only [Poly.zcoeff, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun γ hγ => hsum γ hγ

theorem zero_mem_exceptionalCone {n q : ℕ} {V : SetGerm0 n} (d : Cn q → ℂ)
    (hm : (V.purePart q).MemBase) :
    (0 : Cn n) ∈ exceptionalCone (q := q) V d := by
  refine ⟨zero_mem_tangentCone_of_memBase hm, ?_⟩
  split_ifs with h
  · simp
  · simp

@[simp] theorem tildeD_nonzero_const {q : ℕ} {c : ℂ} (hc : c ≠ 0) :
    tildeD (fun _ : Cn q => c) = fun _ => c := by
  have h0_set : homogMidxFinset q 0 = {(0 : Fin q → ℕ)} := by
    ext α
    simp only [mem_homogMidxFinset, Finset.mem_singleton, midxAbs]
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h; funext i; exact h i (Finset.mem_univ i)
    · rintro rfl _ _; rfl
  have hp0 : homogTaylorPoly 0 (fun _ : Cn q => c) = MvPolynomial.C c := by
    have hfs0 : Finsupp.equivFunOnFinite.symm (0 : Fin q ⊕ Fin q → ℕ) = 0 := by
      ext k; simp
    simp [homogTaylorPoly, h0_set, Poly.zmono, Poly.biIdx, hfs0]
  have hp0_ne : homogTaylorPoly 0 (fun _ : Cn q => c) ≠ 0 := by
    rw [hp0]
    intro h0
    have hval := congrArg (MvPolynomial.eval (0 : Fin q ⊕ Fin q → ℂ)) h0
    simp at hval
    exact hc hval
  have hdeg : initialTaylorDeg (fun _ : Cn q => c) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le hp0_ne)
  funext z'
  simp [tildeD, initialTaylorPoly, hdeg, hp0, Poly.toFn]

end API

end Catlin.C87.W6

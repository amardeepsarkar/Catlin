import Catlin.C87.W6a.Setting
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.C87.W6b.NormalizedFamily

Normalized families of `q`-dimensional complex manifolds `{M_σ = g_σ(B^q(0, σ))}_{σ ∈ S}` in `ℂⁿ`,
approaching a boundary point `z₀` and having order of contact `≥ η` with a defining function `r`
(blueprint definition `c87:def:3.11`; Catlin 1987, (3.11)–(3.12), p. 146).

## Main declarations

* `Catlin.C87.holJacSubmatrix` and `Catlin.C87.holJacMinor`: the `q × q` complex Jacobian
  submatrix `(∂g_{i_μ} / ∂x_ν (x))_{μ,ν}` and its determinant `det (∂g_{i_μ} / ∂x_ν (x))_{μ,ν}`
  for `g : Cn q → Cn n` and row tuple `i : Fin q → Fin n`.
* `Catlin.C87.manifoldImage g σ`: reducible abbreviation for `M_σ := g_σ(B^q(0, σ)) ⊆ ℂⁿ`.
* `Catlin.C87.IsNormalizedManifold σ g C₀ c₀`: single-scale normalization predicate at radius
  `σ > 0` with constants `(C₀, c₀)` (`1 ≤ q ≤ n`, `g` holomorphic on `B^q(0, σ)`,
  `‖dg(x)‖ ≤ C₀`, and a `q × q` minor of `dg(0)` of modulus `≥ c₀`), providing the single-scale
  interface used in `c87:thm:3.4` and `c87:def:W6-bad-sequence`.
* `Catlin.C87.normalizedFamily S g C₀ c₀`: primary blueprint node for `c87:def:3.11` (`1 ≤ q ≤ n`,
  `S ⊆ (0, ∞)`, `0 ∈ closure S`, `C₀, c₀ > 0`, holomorphy on `B^q(0, σ)`, uniform derivative
  operator-norm bound `≤ C₀`, and uniform `q × q` Jacobian minor lower bound `≥ c₀` at `0`).
* `Catlin.C87.familyApproaches S g z₀`: `g_σ(0) → z₀` as `S ∋ σ → 0` (`Filter.Tendsto` along
  `𝓝[S] 0`), with `normalizedFamily.approaches` dot-alias.
* `Catlin.C87.HasOrderOfContactGeWith S g U₀ r η C₁ σ₁` and
  `Catlin.C87.familyOrderOfContactGe S g U₀ r η`: order of contact `≥ η` inside `U₀` for `r`,
  with `normalizedFamily.orderOfContactGe` dot-alias.

## Junk values and safeguards

* `q = 0`, `q > n`, or `n = 0`: `IsNormalizedManifold` and `normalizedFamily` carry `1 ≤ q` and
  `q ≤ n` (from `c87:conv:W6-setting`), so all three out-of-range cases evaluate to `False`. In
  particular, `1 ≤ q` blocks the `q = 0` empty-matrix `det = 1` degeneracy where constant maps
  `0 ↦ z₀ ∈ bΩ` would otherwise satisfy `(i)`–`(ii)` with infinite contact order.
* `S = ∅`, `0 ∉ closure S`, `σ ≤ 0` in `S`, `C₀ ≤ 0`, or `c₀ ≤ 0`: `normalizedFamily` evaluates
  to `False`. Because `0 ∈ closure S`, `(𝓝[S] 0).NeBot` holds and `familyApproaches` determines
  `z₀` uniquely (`normalizedFamily.approaches_unique`).
* Unbounded `sSup` in `ℝ`: `HasOrderOfContactGeWith` states `sup_{x ∈ B^q(0, σ)} |r(g_σ(x))| ≤
  C₁ σ^η` via universal quantification `∀ x ∈ Metric.ball 0 σ, |r (g σ x)| ≤ C₁ * σ ^ η`, avoiding
  `ℝ`'s unbounded-`sSup = 0` junk trap while remaining provably equivalent to
  `BddAbove (...) ∧ sSup (...) ≤ C₁ * σ ^ η` for `σ > 0` (`forall_ball_abs_le_iff_sSup`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87

/-! ### `q × q` complex Jacobian submatrices and minors -/

/-- The `q × q` complex Jacobian submatrix `(∂g_{i_μ} / ∂x_ν (x))_{μ,ν}` of `g : ℂ^q → ℂ^n` at
`x ∈ ℂ^q` for row tuple `i : Fin q → Fin n` (`c87:def:3.11`, clause `(ii)`). -/
noncomputable def holJacSubmatrix {n q : ℕ} (g : Cn q → Cn n) (x : Cn q) (i : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) ℂ :=
  (holJacMatrix g x).submatrix i id

@[simp] theorem holJacSubmatrix_apply {n q : ℕ} (g : Cn q → Cn n) (x : Cn q)
    (i : Fin q → Fin n) (μ ν : Fin q) :
    holJacSubmatrix g x i μ ν = dz ν (fun y => g y (i μ)) x := rfl

/-- The `q × q` complex Jacobian minor `det (∂g_{i_μ} / ∂x_ν (x))_{μ,ν}` of `g : ℂ^q → ℂ^n` at
`x ∈ ℂ^q` for row tuple `i : Fin q → Fin n` (`c87:def:3.11`, clause `(ii)`). -/
noncomputable def holJacMinor {n q : ℕ} (g : Cn q → Cn n) (x : Cn q) (i : Fin q → Fin n) : ℂ :=
  (holJacSubmatrix g x i).det

theorem holJacMinor_eq_det {n q : ℕ} (g : Cn q → Cn n) (x : Cn q) (i : Fin q → Fin n) :
    holJacMinor g x i = (Matrix.of fun μ ν => dz ν (fun y => g y (i μ)) x).det := rfl

@[simp] theorem holJacSubmatrix_id {n : ℕ} (g : Cn n → Cn n) (x : Cn n) :
    holJacSubmatrix g x id = holJacMatrix g x := by
  ext μ ν
  rfl

@[simp] theorem holJacMinor_id {n : ℕ} (g : Cn n → Cn n) (x : Cn n) :
    holJacMinor g x id = (holJacMatrix g x).det := by
  simp [holJacMinor]

/-- The parametrized `q`-dimensional manifold image `M_σ := g_σ(B^q(0, σ)) ⊆ ℂ^n` (`c87:def:3.11`). -/
abbrev manifoldImage {n q : ℕ} (g : ℝ → Cn q → Cn n) (σ : ℝ) : Set (Cn n) :=
  g σ '' Metric.ball (0 : Cn q) σ

/-! ### Single-scale and family normalization (`c87:def:3.11`) -/

/-- Single-scale normalization predicate at radius `σ > 0` with constants `(C₀, c₀)` (`1 ≤ q ≤ n`):
`g : B^q(0, σ) → ℂ^n` is holomorphic on `B^q(0, σ)`, satisfies `‖dg(x)‖ ≤ C₀` (complex operator
norm `ℂ^q → ℂ^n`) on `B^q(0, σ)`, and has a `q × q` complex Jacobian minor at `0` of modulus
`≥ c₀` (`c87:def:3.11`, `c87:thm:3.4`, `c87:def:W6-bad-sequence`). -/
structure IsNormalizedManifold {n q : ℕ} (σ : ℝ) (g : Cn q → Cn n) (C₀ c₀ : ℝ) : Prop where
  /-- Positive manifold dimension `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Ambient dimension bound `q ≤ n`. -/
  hq_le : q ≤ n
  /-- Positive ball radius `σ > 0`. -/
  σ_pos : 0 < σ
  /-- Positive derivative operator-norm bound `C₀ > 0`. -/
  C₀_pos : 0 < C₀
  /-- Positive Jacobian minor lower bound `c₀ > 0`. -/
  c₀_pos : 0 < c₀
  /-- `g` is holomorphic on `B^q(0, σ) ⊆ ℂ^q`. -/
  holo : DifferentiableOn ℂ g (Metric.ball 0 σ)
  /-- Uniform operator-norm bound `‖dg(x)‖ ≤ C₀` for `x ∈ B^q(0, σ)`. -/
  fderiv_le : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C₀
  /-- Existence of a `q × q` Jacobian minor at `0` of modulus `≥ c₀`. -/
  exists_minor : ∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g 0 i‖

/-- [c87:def:3.11] A family `{M_σ = g_σ(B^q(0, σ))}_{σ ∈ S}` is a *normalized family of
`q`-dimensional manifolds of diameter `σ` with constants `(C₀, c₀)`* (`C₀, c₀ > 0`, `1 ≤ q ≤ n`,
`S ⊆ (0, ∞)` with `0 ∈ closure S`) if each `g_σ : B^q(0, σ) → ℂ^n` is holomorphic, `(i)`
`‖dg_σ(x)‖ ≤ C₀` on `B^q(0, σ)`, and `(ii)` some `q × q` complex Jacobian minor of `dg_σ(0)` has
modulus `≥ c₀`. -/
structure normalizedFamily {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) : Prop where
  /-- Positive manifold dimension `1 ≤ q` (`c87:conv:W6-setting`). -/
  hq_pos : 1 ≤ q
  /-- Ambient dimension bound `q ≤ n` (`c87:conv:W6-setting`). -/
  hq_le : q ≤ n
  /-- Scale set `S ⊆ (0, ∞)`. -/
  index_subset : S ⊆ Set.Ioi 0
  /-- `0` belongs to the closure of `S` in `ℝ`. -/
  zero_mem_closure : (0 : ℝ) ∈ closure S
  /-- Positivity of the derivative bound `C₀ > 0`. -/
  C₀_pos : 0 < C₀
  /-- Positivity of the Jacobian minor lower bound `c₀ > 0`. -/
  c₀_pos : 0 < c₀
  /-- For each `σ ∈ S`, `g σ` is holomorphic on the Euclidean ball `B^q(0, σ) ⊆ ℂ^q`. -/
  holo : ∀ σ ∈ S, DifferentiableOn ℂ (g σ) (Metric.ball 0 σ)
  /-- Condition `(i)`: `‖dg_σ(x)‖ ≤ C₀` for all `x ∈ B^q(0, σ)` and `σ ∈ S`. -/
  fderiv_le : ∀ σ ∈ S, ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ (g σ) x‖ ≤ C₀
  /-- Condition `(ii)`: for every `σ ∈ S`, some `q × q` minor of `dg_σ(0)` has modulus `≥ c₀`. -/
  exists_minor : ∀ σ ∈ S, ∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor (g σ) 0 i‖

/-- Existential constants wrapper: `{M_σ}_{σ ∈ S}` is a normalized family for some `(C₀, c₀)`
(Catlin's `(3.11)(iii)` with a family-dependent `c₀`, `c87:def:3.11`). -/
def IsNormalizedFamily {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n) : Prop :=
  ∃ C₀ c₀ : ℝ, normalizedFamily S g C₀ c₀

/-! ### Approaching `z₀` and order of contact `≥ η` (`c87:def:3.11`) -/

/-- The family `{M_σ}_{σ ∈ S}` *approaches* `z₀ ∈ ℂ^n` if `g_σ(0) → z₀` as `S ∋ σ → 0`
(`c87:def:3.11`). -/
def familyApproaches {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n) (z₀ : Cn n) : Prop :=
  Filter.Tendsto (fun σ : ℝ => g σ 0) (𝓝[S] (0 : ℝ)) (𝓝 z₀)

/-- Explicit-constant form of order of contact `≥ η` (`c87:def:3.11`): `C₁, σ₁ > 0` and for all
`σ ∈ S` with `σ < σ₁`, `M_σ ⊆ U₀` and `|r(g_σ(x))| ≤ C₁ σ^η` for all `x ∈ B^q(0, σ)`. -/
def HasOrderOfContactGeWith {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n)
    (U₀ : Set (Cn n)) (r : Cn n → ℝ) (η C₁ σ₁ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < σ₁ ∧
    ∀ σ ∈ S, σ < σ₁ →
      manifoldImage g σ ⊆ U₀ ∧
        ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η

/-- The family `{M_σ}_{σ ∈ S}` has *order of contact `≥ η`* with `{r = 0}` inside `U₀` if there
are `C₁, σ₁ > 0` such that `M_σ ⊆ U₀` and `sup_{x ∈ B^q(0, σ)} |r(g_σ(x))| ≤ C₁ σ^η` for all
`σ ∈ S` with `σ < σ₁` (`c87:def:3.11`). -/
def familyOrderOfContactGe {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n)
    (U₀ : Set (Cn n)) (r : Cn n → ℝ) (η : ℝ) : Prop :=
  ∃ C₁ σ₁ : ℝ, HasOrderOfContactGeWith S g U₀ r η C₁ σ₁

/-- Dot-notation alias on `normalizedFamily` for `familyApproaches S g z₀`. -/
abbrev normalizedFamily.approaches {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ : ℝ}
    (_ : normalizedFamily S g C₀ c₀) (z₀ : Cn n) : Prop :=
  familyApproaches S g z₀

/-- Dot-notation alias on `normalizedFamily` for `familyOrderOfContactGe S g U₀ r η`. -/
abbrev normalizedFamily.orderOfContactGe {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ : ℝ}
    (_ : normalizedFamily S g C₀ c₀) (U₀ : Set (Cn n)) (r : Cn n → ℝ) (η : ℝ) : Prop :=
  familyOrderOfContactGe S g U₀ r η

/-! ### API: Jacobian minors and operator norms -/

section MinorAndNormAPI

/-- Equivalence between strictly increasing tuples `i : Fin q → Fin n` and `Core` multi-indices
`I : MultiIdx n q` in the Jacobian minor bound (`c87:def:3.11` `(ii)`). -/
theorem exists_strictMono_holJacMinor_iff_multiIdx {n q : ℕ} (g : Cn q → Cn n) (x : Cn q)
    (c₀ : ℝ) :
    (∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g x i‖) ↔
      ∃ I : MultiIdx n q, c₀ ≤ ‖holJacMinor g x I.toTuple‖ := by
  constructor
  · rintro ⟨i, hi, hle⟩
    refine ⟨MultiIdx.ofTuple hi.injective, ?_⟩
    rwa [MultiIdx.toTuple_ofTuple_of_strictMono hi]
  · rintro ⟨I, hle⟩
    exact ⟨I.toTuple, I.strictMono_toTuple, hle⟩

/-- The unique strictly increasing map `Fin n → Fin n` is `id`. -/
theorem strictMono_fin_self_eq_id {n : ℕ} {i : Fin n → Fin n} (hi : StrictMono i) :
    i = id := by
  have hI : MultiIdx.ofTuple hi.injective = MultiIdx.ofTuple strictMono_id.injective := by
    apply MultiIdx.ext
    have h1 : (MultiIdx.ofTuple hi.injective).1 = Finset.univ :=
      Finset.eq_univ_of_card _
        ((MultiIdx.ofTuple hi.injective).2.trans (Fintype.card_fin n).symm)
    have h2 : (MultiIdx.ofTuple (strictMono_id (α := Fin n)).injective).1 = Finset.univ :=
      Finset.eq_univ_of_card _
        ((MultiIdx.ofTuple (strictMono_id (α := Fin n)).injective).2.trans (Fintype.card_fin n).symm)
    rw [h1, h2]
  rw [← MultiIdx.toTuple_ofTuple_of_strictMono hi, hI,
    MultiIdx.toTuple_ofTuple_of_strictMono strictMono_id]

/-- At top dimension `q = n`, the minor condition collapses to `c₀ ≤ ‖(holJacMatrix g x).det‖`. -/
theorem exists_strictMono_holJacMinor_self_iff {n : ℕ} (g : Cn n → Cn n) (x : Cn n) (c₀ : ℝ) :
    (∃ i : Fin n → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g x i‖) ↔
      c₀ ≤ ‖(holJacMatrix g x).det‖ := by
  constructor
  · rintro ⟨i, hi, hle⟩
    rwa [strictMono_fin_self_eq_id hi, holJacMinor_id] at hle
  · intro hle
    exact ⟨id, strictMono_id, by simpa using hle⟩

/-- Witnessing the minor bound via the first `q` coordinates `Fin.castLE hq` (`c87:prop:3.2` (a)). -/
theorem exists_strictMono_holJacMinor_of_castLE {n q : ℕ} (hq : q ≤ n) (g : Cn q → Cn n)
    (x : Cn q) {c₀ : ℝ} (hle : c₀ ≤ ‖holJacMinor g x (Fin.castLE hq)‖) :
    ∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor g x i‖ :=
  ⟨Fin.castLE hq, Fin.strictMono_castLE hq, hle⟩

/-- Scalar-restriction preserves the operator norm of a continuous `ℂ`-linear map `Cn q →L[ℂ] Cn n`. -/
theorem norm_restrictScalars_real_clm {n q : ℕ} (L : Cn q →L[ℂ] Cn n) :
    ‖L.restrictScalars ℝ‖ = ‖L‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => ?_
    exact L.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (L.restrictScalars ℝ)) fun v => ?_
    exact (L.restrictScalars ℝ).le_opNorm v

/-- For a map `g : ℂ^q → ℂ^n` complex-differentiable at `x`, its real and complex Fréchet
derivatives at `x` have the same operator norm. -/
theorem norm_fderiv_real_eq_norm_fderiv_complex {n q : ℕ} {g : Cn q → Cn n} {x : Cn q}
    (hg : DifferentiableAt ℂ g x) :
    ‖fderiv ℝ g x‖ = ‖fderiv ℂ g x‖ := by
  have hr : HasFDerivAt g ((fderiv ℂ g x).restrictScalars ℝ) x :=
    hg.hasFDerivAt.restrictScalars ℝ
  rw [hr.fderiv, norm_restrictScalars_real_clm]

/-- Each complex partial derivative `∂g_i / ∂x_ν (x)` is bounded in modulus by `‖fderiv ℂ g x‖`. -/
theorem norm_dz_le_norm_fderiv_complex {n q : ℕ} {g : Cn q → Cn n} {x : Cn q}
    (hg : DifferentiableAt ℂ g x) (i : Fin n) (ν : Fin q) :
    ‖dz ν (fun y => g y i) x‖ ≤ ‖fderiv ℂ g x‖ := by
  have heq : dz ν (fun y => g y i) x = (fderiv ℂ g x (Cn.e ν)) i := by
    have hmat := congrArg (fun M : Matrix (Fin n) (Fin q) ℂ => M i ν)
      (clmMatrix_fderiv_eq_holJacMatrix hg)
    simpa [clmMatrix_apply, holJacMatrix_apply] using hmat.symm
  rw [heq]
  have h1 : ‖(fderiv ℂ g x (Cn.e ν)) i‖ ≤ ‖fderiv ℂ g x (Cn.e ν)‖ :=
    PiLp.norm_apply_le (fderiv ℂ g x (Cn.e ν)) i
  have h2 : ‖fderiv ℂ g x (Cn.e ν)‖ ≤ ‖fderiv ℂ g x‖ * ‖(Cn.e ν : Cn q)‖ :=
    (fderiv ℂ g x).le_opNorm (Cn.e ν)
  have hnorm_e : ‖(Cn.e ν : Cn q)‖ = 1 := by simp [Cn.e]
  rw [hnorm_e, mul_one] at h2
  exact h1.trans h2

/-- Entrywise complex partial derivative bound implies the operator-norm bound
`‖fderiv ℂ g x‖ ≤ √(n * q) * M` (`c87:prop:3.2`, Step 10). -/
theorem norm_fderiv_complex_le_of_dz_le {n q : ℕ} {g : Cn q → Cn n} {x : Cn q}
    (hg : DifferentiableAt ℂ g x) {M : ℝ} (hM : 0 ≤ M)
    (hdz : ∀ (i : Fin n) (ν : Fin q), ‖dz ν (fun y => g y i) x‖ ≤ M) :
    ‖fderiv ℂ g x‖ ≤ Real.sqrt ((n : ℝ) * (q : ℝ)) * M := by
  have hbound_nn : 0 ≤ Real.sqrt ((n : ℝ) * (q : ℝ)) * M := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun v => ?_
  have hv_sq : ∑ ν : Fin q, ‖v ν‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hcoord_sq : ∀ i : Fin n, ‖(fderiv ℂ g x v) i‖ ^ 2 ≤ (q : ℝ) * M ^ 2 * ‖v‖ ^ 2 := by
    intro i
    have happly : (fderiv ℂ g x v) i = ∑ ν : Fin q, dz ν (fun y => g y i) x * v ν := by
      rw [clm_apply_eq_sum_clmMatrix, clmMatrix_fderiv_eq_holJacMatrix hg]
      rfl
    have htri : ‖(fderiv ℂ g x v) i‖ ≤ ∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ * ‖v ν‖ := by
      rw [happly]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ν _ => norm_mul _ _))
    have hsq1 : ‖(fderiv ℂ g x v) i‖ ^ 2 ≤
        (∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ * ‖v ν‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ * ‖v ν‖) ^ 2 ≤
        (∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ ^ 2) * (∑ ν : Fin q, ‖v ν‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hrow : ∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ ^ 2 ≤ (q : ℝ) * M ^ 2 := by
      calc ∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ ^ 2
          ≤ ∑ _ν : Fin q, M ^ 2 :=
            Finset.sum_le_sum fun ν _ => pow_le_pow_left₀ (norm_nonneg _) (hdz i ν) 2
        _ = (q : ℝ) * M ^ 2 := by simp
    calc ‖(fderiv ℂ g x v) i‖ ^ 2
        ≤ (∑ ν : Fin q, ‖dz ν (fun y => g y i) x‖ ^ 2) * (∑ ν : Fin q, ‖v ν‖ ^ 2) :=
          hsq1.trans hcs
      _ ≤ ((q : ℝ) * M ^ 2) * ‖v‖ ^ 2 := by
          rw [hv_sq]
          exact mul_le_mul_of_nonneg_right hrow (sq_nonneg ‖v‖)
      _ = (q : ℝ) * M ^ 2 * ‖v‖ ^ 2 := by ring
  have hsum_sq : ‖fderiv ℂ g x v‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) * (q : ℝ)) * M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(fderiv ℂ g x v) i‖ ^ 2
        ≤ ∑ _i : Fin n, ((q : ℝ) * M ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hcoord_sq i
      _ = ((n : ℝ) * (q : ℝ)) * (M ^ 2 * ‖v‖ ^ 2) := by simp; ring
      _ = (Real.sqrt ((n : ℝ) * (q : ℝ))) ^ 2 * (M ^ 2 * ‖v‖ ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = (Real.sqrt ((n : ℝ) * (q : ℝ)) * M * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsum_sq

/-- Convex mean-value Lipschitz bound on `B^q(0, σ)` for any holomorphic map with `‖dg‖ ≤ C₀`. -/
theorem norm_sub_le_of_fderiv_le_on_ball {n q : ℕ} {σ C₀ : ℝ} {g : Cn q → Cn n}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 σ))
    (hf : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C₀)
    {x y : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) (hy : y ∈ Metric.ball (0 : Cn q) σ) :
    ‖g x - g y‖ ≤ C₀ * ‖x - y‖ := by
  have hdiffR : DifferentiableOn ℝ g (Metric.ball 0 σ) := fun z hz =>
    ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).restrictScalars ℝ).differentiableWithinAt
  have hboundR : ∀ z ∈ Metric.ball (0 : Cn q) σ,
      ‖fderivWithin ℝ g (Metric.ball 0 σ) z‖ ≤ C₀ := by
    intro z hz
    have hdz : DifferentiableAt ℂ g z := hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, norm_fderiv_real_eq_norm_fderiv_complex hdz]
    exact hf z hz
  exact Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiffR hboundR
    (convex_ball (0 : Cn q) σ) hy hx

end MinorAndNormAPI

/-! ### API: `IsNormalizedManifold` -/

namespace IsNormalizedManifold

variable {n q : ℕ} {σ : ℝ} {g : Cn q → Cn n} {C₀ c₀ : ℝ}

theorem one_le_n (h : IsNormalizedManifold σ g C₀ c₀) : 1 ≤ n :=
  h.hq_pos.trans h.hq_le

theorem zero_mem_ball (h : IsNormalizedManifold σ g C₀ c₀) :
    (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ :=
  Metric.mem_ball_self h.σ_pos

theorem differentiableAt (h : IsNormalizedManifold σ g C₀ c₀)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    DifferentiableAt ℂ g x :=
  h.holo.differentiableAt (Metric.isOpen_ball.mem_nhds hx)

theorem contDiffOn (h : IsNormalizedManifold σ g C₀ c₀) :
    ContDiffOn ℝ ∞ g (Metric.ball 0 σ) :=
  h.holo.contDiffOn_real Metric.isOpen_ball le_rfl

theorem norm_sub_le (h : IsNormalizedManifold σ g C₀ c₀)
    {x y : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) (hy : y ∈ Metric.ball (0 : Cn q) σ) :
    ‖g x - g y‖ ≤ C₀ * ‖x - y‖ :=
  norm_sub_le_of_fderiv_le_on_ball h.holo h.fderiv_le hx hy

theorem norm_sub_apply_zero_le (h : IsNormalizedManifold σ g C₀ c₀)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    ‖g x - g 0‖ ≤ C₀ * ‖x‖ := by
  simpa using h.norm_sub_le hx h.zero_mem_ball

theorem norm_sub_apply_zero_lt (h : IsNormalizedManifold σ g C₀ c₀)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    ‖g x - g 0‖ < C₀ * σ := by
  have hx' : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  exact (h.norm_sub_apply_zero_le hx).trans_lt (mul_lt_mul_of_pos_left hx' h.C₀_pos)

theorem mono_consts (h : IsNormalizedManifold σ g C₀ c₀) {C₀' c₀' : ℝ}
    (hC₀ : C₀ ≤ C₀') (hc₀_pos : 0 < c₀') (hc₀ : c₀' ≤ c₀) :
    IsNormalizedManifold σ g C₀' c₀' where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  σ_pos := h.σ_pos
  C₀_pos := h.C₀_pos.trans_le hC₀
  c₀_pos := hc₀_pos
  holo := h.holo
  fderiv_le := fun x hx => (h.fderiv_le x hx).trans hC₀
  exists_minor := by
    obtain ⟨i, hi, hle⟩ := h.exists_minor
    exact ⟨i, hi, hc₀.trans hle⟩

theorem mono_radius (h : IsNormalizedManifold σ g C₀ c₀) {σ' : ℝ}
    (hσ'_pos : 0 < σ') (hσ' : σ' ≤ σ) :
    IsNormalizedManifold σ' g C₀ c₀ where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  σ_pos := hσ'_pos
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  holo := h.holo.mono (Metric.ball_subset_ball hσ')
  fderiv_le := fun x hx => h.fderiv_le x (Metric.ball_subset_ball hσ' hx)
  exists_minor := h.exists_minor

end IsNormalizedManifold

/-! ### API: `normalizedFamily` -/

section NormalizedFamilyAPI

/-- Unfolding characterization of `Catlin.C87.normalizedFamily`. -/
theorem normalizedFamily_iff {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) :
    normalizedFamily S g C₀ c₀ ↔
      1 ≤ q ∧ q ≤ n ∧ S ⊆ Set.Ioi 0 ∧ (0 : ℝ) ∈ closure S ∧ 0 < C₀ ∧ 0 < c₀ ∧
        (∀ σ ∈ S, DifferentiableOn ℂ (g σ) (Metric.ball 0 σ)) ∧
        (∀ σ ∈ S, ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ (g σ) x‖ ≤ C₀) ∧
        (∀ σ ∈ S, ∃ i : Fin q → Fin n, StrictMono i ∧ c₀ ≤ ‖holJacMinor (g σ) 0 i‖) := by
  constructor
  · rintro ⟨hq1, hqn, hsub, hcl, hC, hc, hhol, hf, hm⟩
    exact ⟨hq1, hqn, hsub, hcl, hC, hc, hhol, hf, hm⟩
  · rintro ⟨hq1, hqn, hsub, hcl, hC, hc, hhol, hf, hm⟩
    exact ⟨hq1, hqn, hsub, hcl, hC, hc, hhol, hf, hm⟩

/-- Equivalence between `normalizedFamily S g C₀ c₀` and `IsNormalizedManifold σ (g σ) C₀ c₀` for
every `σ ∈ S`. -/
theorem normalizedFamily_iff_forall_isNormalizedManifold {n q : ℕ}
    (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) :
    normalizedFamily S g C₀ c₀ ↔
      S ⊆ Set.Ioi 0 ∧ (0 : ℝ) ∈ closure S ∧
        ∀ σ ∈ S, IsNormalizedManifold σ (g σ) C₀ c₀ := by
  constructor
  · intro h
    refine ⟨h.index_subset, h.zero_mem_closure, fun σ hσ => ?_⟩
    exact
      { hq_pos := h.hq_pos
        hq_le := h.hq_le
        σ_pos := h.index_subset hσ
        C₀_pos := h.C₀_pos
        c₀_pos := h.c₀_pos
        holo := h.holo σ hσ
        fderiv_le := h.fderiv_le σ hσ
        exists_minor := h.exists_minor σ hσ }
  · rintro ⟨hsub, hcl, hman⟩
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hcl
      exact hcl
    obtain ⟨σ₀, hσ₀⟩ := hne
    have hm₀ := hman σ₀ hσ₀
    exact
      { hq_pos := hm₀.hq_pos
        hq_le := hm₀.hq_le
        index_subset := hsub
        zero_mem_closure := hcl
        C₀_pos := hm₀.C₀_pos
        c₀_pos := hm₀.c₀_pos
        holo := fun σ hσ => (hman σ hσ).holo
        fderiv_le := fun σ hσ => (hman σ hσ).fderiv_le
        exists_minor := fun σ hσ => (hman σ hσ).exists_minor }

/-- Degenerate case `q = 0`: no `0`-dimensional family is normalized. -/
theorem not_normalizedFamily_of_lt_one {n q : ℕ} (hq : q < 1)
    (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ := fun h => by
  have := h.hq_pos
  omega

@[simp] theorem not_normalizedFamily_zero {n : ℕ}
    (S : Set ℝ) (g : ℝ → Cn 0 → Cn n) (C₀ c₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ :=
  not_normalizedFamily_of_lt_one Nat.one_pos S g C₀ c₀

/-- Degenerate case `q > n`: no `q`-dimensional family exists when `q > n`. -/
theorem not_normalizedFamily_of_gt {n q : ℕ} (hq : n < q)
    (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ := fun h => by
  have := h.hq_le
  omega

/-- Degenerate case `n = 0`: no normalized family exists in `ℂ⁰`. -/
@[simp] theorem not_normalizedFamily_dim_zero {q : ℕ}
    (S : Set ℝ) (g : ℝ → Cn q → Cn 0) (C₀ c₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ := fun h => by
  have := h.hq_pos
  have := h.hq_le
  omega

/-- Degenerate case `S = ∅`: `0 ∉ closure ∅`. -/
@[simp] theorem not_normalizedFamily_empty {n q : ℕ}
    (g : ℝ → Cn q → Cn n) (C₀ c₀ : ℝ) :
    ¬ normalizedFamily ∅ g C₀ c₀ := fun h => by
  have hcl := h.zero_mem_closure
  simp at hcl

theorem not_normalizedFamily_of_C₀_le_zero {n q : ℕ} {C₀ : ℝ} (hC₀ : C₀ ≤ 0)
    (S : Set ℝ) (g : ℝ → Cn q → Cn n) (c₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ := fun h =>
  (not_lt_of_ge hC₀) h.C₀_pos

theorem not_normalizedFamily_of_c₀_le_zero {n q : ℕ} {c₀ : ℝ} (hc₀ : c₀ ≤ 0)
    (S : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ : ℝ) :
    ¬ normalizedFamily S g C₀ c₀ := fun h =>
  (not_lt_of_ge hc₀) h.c₀_pos

/-- Intersecting `S ⊆ (0, ∞)` with `(0, δ]` (`δ > 0`) preserves `0 ∈ closure` (`c87:aux:W6-family-F1F4`,
Step 2). -/
theorem zero_mem_closure_inter_Ioc {S : Set ℝ} (hsub : S ⊆ Set.Ioi 0)
    (hcl : (0 : ℝ) ∈ closure S) {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℝ) ∈ closure (S ∩ Set.Ioc 0 δ) := by
  rw [Metric.mem_closure_iff] at hcl ⊢
  intro ε hε
  obtain ⟨σ, hσS, hσ_dist⟩ := hcl (min ε δ) (lt_min hε hδ)
  have hσ_pos : 0 < σ := hsub hσS
  have hσ_lt : σ < min ε δ := by
    simpa [Real.dist_eq, abs_of_pos hσ_pos] using hσ_dist
  refine ⟨σ, ⟨hσS, ⟨hσ_pos, (lt_min_iff.mp hσ_lt).2.le⟩⟩, ?_⟩
  simpa [Real.dist_eq, abs_of_pos hσ_pos] using (lt_min_iff.mp hσ_lt).1

end NormalizedFamilyAPI

namespace normalizedFamily

variable {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ : ℝ}

theorem one_le_n (h : normalizedFamily S g C₀ c₀) : 1 ≤ n :=
  h.hq_pos.trans h.hq_le

theorem sigma_pos (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S) : 0 < σ :=
  h.index_subset hσ

theorem zero_notMem (h : normalizedFamily S g C₀ c₀) : (0 : ℝ) ∉ S := fun h0 =>
  lt_irrefl (0 : ℝ) (h.sigma_pos h0)

theorem nonempty_index (h : normalizedFamily S g C₀ c₀) : S.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  exact not_normalizedFamily_empty g C₀ c₀ (hempty ▸ h)

theorem nhdsWithin_neBot (h : normalizedFamily S g C₀ c₀) :
    (𝓝[S] (0 : ℝ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp h.zero_mem_closure

theorem isNormalizedFamily (h : normalizedFamily S g C₀ c₀) : IsNormalizedFamily S g :=
  ⟨C₀, c₀, h⟩

theorem manifoldAt (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S) :
    IsNormalizedManifold σ (g σ) C₀ c₀ :=
  ((normalizedFamily_iff_forall_isNormalizedManifold S g C₀ c₀).mp h).2.2 σ hσ

theorem zero_mem_ball (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S) :
    (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ :=
  (h.manifoldAt hσ).zero_mem_ball

theorem apply_zero_mem_manifoldImage (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S) :
    g σ 0 ∈ manifoldImage g σ :=
  ⟨0, h.zero_mem_ball hσ, rfl⟩

theorem norm_sub_le (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S)
    {x y : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) (hy : y ∈ Metric.ball (0 : Cn q) σ) :
    ‖g σ x - g σ y‖ ≤ C₀ * ‖x - y‖ :=
  (h.manifoldAt hσ).norm_sub_le hx hy

theorem norm_sub_apply_zero_le (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    ‖g σ x - g σ 0‖ ≤ C₀ * ‖x‖ :=
  (h.manifoldAt hσ).norm_sub_apply_zero_le hx

theorem norm_sub_apply_zero_lt (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S)
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    ‖g σ x - g σ 0‖ < C₀ * σ :=
  (h.manifoldAt hσ).norm_sub_apply_zero_lt hx

/-- Diameter bound on `M_σ = g_σ(B^q(0, σ))`: any two points in `M_σ` lie at distance `< 2 C₀ σ`. -/
theorem dist_lt_two_mul_sigma (h : normalizedFamily S g C₀ c₀) {σ : ℝ} (hσ : σ ∈ S)
    {z w : Cn n} (hz : z ∈ manifoldImage g σ) (hw : w ∈ manifoldImage g σ) :
    ‖z - w‖ < 2 * C₀ * σ := by
  rcases hz with ⟨x, hx, rfl⟩
  rcases hw with ⟨y, hy, rfl⟩
  have hx' : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : ‖y‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hxy : ‖x - y‖ < 2 * σ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := _root_.norm_sub_le x y
      _ < σ + σ := add_lt_add hx' hy'
      _ = 2 * σ := by ring
  calc ‖g σ x - g σ y‖ ≤ C₀ * ‖x - y‖ := h.norm_sub_le hσ hx hy
    _ < C₀ * (2 * σ) := mul_lt_mul_of_pos_left hxy h.C₀_pos
    _ = 2 * C₀ * σ := by ring

/-- Monotonicity of constants: enlarging `C₀` and shrinking `c₀ > 0` preserves `normalizedFamily`. -/
theorem mono_consts (h : normalizedFamily S g C₀ c₀) {C₀' c₀' : ℝ}
    (hC₀ : C₀ ≤ C₀') (hc₀_pos : 0 < c₀') (hc₀ : c₀' ≤ c₀) :
    normalizedFamily S g C₀' c₀' where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  index_subset := h.index_subset
  zero_mem_closure := h.zero_mem_closure
  C₀_pos := h.C₀_pos.trans_le hC₀
  c₀_pos := hc₀_pos
  holo := h.holo
  fderiv_le := fun σ hσ x hx => (h.fderiv_le σ hσ x hx).trans hC₀
  exists_minor := fun σ hσ => by
    obtain ⟨i, hi, hle⟩ := h.exists_minor σ hσ
    exact ⟨i, hi, hc₀.trans hle⟩

/-- Restricting to a subset `S' ⊆ S` with `0 ∈ closure S'` preserves `normalizedFamily`. -/
theorem restrict_index (h : normalizedFamily S g C₀ c₀) {S' : Set ℝ}
    (hsub : S' ⊆ S) (hcl : (0 : ℝ) ∈ closure S') :
    normalizedFamily S' g C₀ c₀ where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  index_subset := hsub.trans h.index_subset
  zero_mem_closure := hcl
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  holo := fun σ hσ => h.holo σ (hsub hσ)
  fderiv_le := fun σ hσ => h.fderiv_le σ (hsub hσ)
  exists_minor := fun σ hσ => h.exists_minor σ (hsub hσ)

/-- Truncating `S` to `S ∩ (0, δ]` (`δ > 0`) preserves `normalizedFamily` (`c87:aux:W6-family-F1F4`,
Step 2). -/
theorem inter_Ioc (h : normalizedFamily S g C₀ c₀) {δ : ℝ} (hδ : 0 < δ) :
    normalizedFamily (S ∩ Set.Ioc 0 δ) g C₀ c₀ :=
  h.restrict_index Set.inter_subset_left
    (zero_mem_closure_inter_Ioc h.index_subset h.zero_mem_closure hδ)

/-- Ambient translation `g_σ ↦ w₀ + g_σ` preserves `normalizedFamily` with the same `(C₀, c₀)`. -/
theorem add_const (h : normalizedFamily S g C₀ c₀) (w₀ : Cn n) :
    normalizedFamily S (fun σ x => w₀ + g σ x) C₀ c₀ where
  hq_pos := h.hq_pos
  hq_le := h.hq_le
  index_subset := h.index_subset
  zero_mem_closure := h.zero_mem_closure
  C₀_pos := h.C₀_pos
  c₀_pos := h.c₀_pos
  holo := fun σ hσ => (differentiableOn_const w₀).add (h.holo σ hσ)
  fderiv_le := fun σ hσ x hx => by
    have hd : DifferentiableAt ℂ (g σ) x := (h.manifoldAt hσ).differentiableAt hx
    have hf : HasFDerivAt (fun y => w₀ + g σ y) (fderiv ℂ (g σ) x) x :=
      hd.hasFDerivAt.const_add w₀
    rw [hf.fderiv]
    exact h.fderiv_le σ hσ x hx
  exists_minor := fun σ hσ => by
    obtain ⟨i, hi, hle⟩ := h.exists_minor σ hσ
    refine ⟨i, hi, ?_⟩
    have heq : holJacMinor (fun y => w₀ + g σ y) 0 i = holJacMinor (g σ) 0 i := by
      unfold holJacMinor holJacSubmatrix holJacMatrix
      congr 1
      ext μ ν
      have hd0 : DifferentiableAt ℂ (g σ) 0 :=
        (h.manifoldAt hσ).differentiableAt (h.zero_mem_ball hσ)
      have hdc : DifferentiableAt ℂ (fun y => g σ y (i μ)) 0 := by
        change DifferentiableAt ℂ ((EuclideanSpace.proj (𝕜 := ℂ) (i μ)) ∘ g σ) 0
        exact (EuclideanSpace.proj (𝕜 := ℂ) (i μ)).differentiableAt.comp 0 hd0
      have hsum : HasFDerivAt (fun y => (w₀ (i μ) : ℂ) + g σ y (i μ))
          (fderiv ℝ (fun y => g σ y (i μ)) 0) 0 :=
        ((hdc.restrictScalars ℝ).hasFDerivAt).const_add (w₀ (i μ))
      change dz ν (fun y => w₀ (i μ) + g σ y (i μ)) 0 = dz ν (fun y => g σ y (i μ)) 0
      simp only [dz, dzDir, hsum.fderiv]
    rwa [heq]

end normalizedFamily

/-! ### API: `familyApproaches` and `familyOrderOfContactGe` -/

section ApproachesAndContactAPI

/-- Metric `(ε, δ)` characterization of `familyApproaches` for `S ⊆ (0, ∞)`. -/
theorem familyApproaches_iff_metric {n q : ℕ} {S : Set ℝ} (hsub : S ⊆ Set.Ioi 0)
    (g : ℝ → Cn q → Cn n) (z₀ : Cn n) :
    familyApproaches S g z₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ σ ∈ S, σ < δ → ‖g σ 0 - z₀‖ < ε := by
  unfold familyApproaches
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  refine forall₂_congr fun σ hσ => ?_
  have hσ_pos : 0 < σ := hsub hσ
  simp [abs_of_pos hσ_pos, dist_eq_norm]

/-- Monotonicity of `familyApproaches` under shrinking the index set `S' ⊆ S`. -/
theorem familyApproaches.mono {n q : ℕ} {S S' : Set ℝ} {g : ℝ → Cn q → Cn n} {z₀ : Cn n}
    (h : familyApproaches S g z₀) (hsub : S' ⊆ S) :
    familyApproaches S' g z₀ :=
  h.mono_left (nhdsWithin_mono 0 hsub)

/-- Uniqueness of the approached point `z₀` for any `normalizedFamily`. -/
theorem normalizedFamily.approaches_unique {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n}
    {C₀ c₀ : ℝ} (h : normalizedFamily S g C₀ c₀) {z₁ z₂ : Cn n}
    (h₁ : familyApproaches S g z₁) (h₂ : familyApproaches S g z₂) :
    z₁ = z₂ := by
  have := h.nhdsWithin_neBot
  exact tendsto_nhds_unique h₁ h₂

/-- A `normalizedFamily` approaching `z₀` eventually maps every `B^q(0, σ)` into any given
neighbourhood `U ∈ 𝓝 z₀` (`M_σ ⊆ U` for `σ ∈ S`, `σ < σ₁`). -/
theorem normalizedFamily.eventually_manifoldImage_subset {n q : ℕ} {S : Set ℝ}
    {g : ℝ → Cn q → Cn n} {C₀ c₀ : ℝ} (h : normalizedFamily S g C₀ c₀)
    {z₀ : Cn n} (ha : familyApproaches S g z₀) {U : Set (Cn n)} (hU : U ∈ 𝓝 z₀) :
    ∃ σ₁ > 0, ∀ σ ∈ S, σ < σ₁ → manifoldImage g σ ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hlim⟩ :=
    (familyApproaches_iff_metric h.index_subset g z₀).mp ha (ε / 2) (half_pos hε)
  refine ⟨min δ ((ε / 2) / C₀), lt_min hδ (div_pos (half_pos hε) h.C₀_pos), ?_⟩
  intro σ hσ hσ_lt
  rintro _ ⟨x, hx, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖g σ x - g σ 0‖ < C₀ * σ := h.norm_sub_apply_zero_lt hσ hx
  have h2 : C₀ * σ < ε / 2 := by
    have hlt : σ < (ε / 2) / C₀ := (lt_min_iff.mp hσ_lt).2
    have hm := mul_lt_mul_of_pos_left hlt h.C₀_pos
    rwa [mul_div_cancel₀ _ h.C₀_pos.ne'] at hm
  have h3 : ‖g σ 0 - z₀‖ < ε / 2 := hlim σ hσ (lt_min_iff.mp hσ_lt).1
  calc ‖g σ x - z₀‖ = ‖(g σ x - g σ 0) + (g σ 0 - z₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖g σ x - g σ 0‖ + ‖g σ 0 - z₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans h2) h3
    _ = ε := add_halves ε

/-- Equivalence between the pointwise bound `∀ x ∈ B^q(0, σ), |r(g x)| ≤ B` and the guarded `ℝ`
supremum `BddAbove (...) ∧ sSup (...) ≤ B` when `σ > 0`. -/
theorem forall_ball_abs_le_iff_sSup {n q : ℕ} {σ B : ℝ} (hσ : 0 < σ)
    (g : Cn q → Cn n) (r : Cn n → ℝ) :
    (∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g x)| ≤ B) ↔
      BddAbove ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ) ∧
        sSup ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ) ≤ B := by
  constructor
  · intro h
    have hbdd : BddAbove ((fun x => |r (g x)|) '' Metric.ball (0 : Cn q) σ) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    refine ⟨hbdd, csSup_le ⟨|r (g 0)|, ⟨0, Metric.mem_ball_self hσ, rfl⟩⟩ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · rintro ⟨hbdd, hsup⟩ x hx
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsup

/-- Monotonicity of `familyOrderOfContactGe` under shrinking the index set `S' ⊆ S`. -/
theorem familyOrderOfContactGe.mono_index {n q : ℕ} {S S' : Set ℝ} {g : ℝ → Cn q → Cn n}
    {U₀ : Set (Cn n)} {r : Cn n → ℝ} {η : ℝ}
    (h : familyOrderOfContactGe S g U₀ r η) (hsub : S' ⊆ S) :
    familyOrderOfContactGe S' g U₀ r η := by
  rcases h with ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  exact ⟨C₁, σ₁, hC₁, hσ₁, fun σ hσ hlt => hbd σ (hsub hσ) hlt⟩

/-- Monotonicity of `familyOrderOfContactGe` under enlarging the neighbourhood `U₀ ⊆ U₀'`. -/
theorem familyOrderOfContactGe.mono_nhd {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n}
    {U₀ U₀' : Set (Cn n)} {r : Cn n → ℝ} {η : ℝ}
    (h : familyOrderOfContactGe S g U₀ r η) (hU : U₀ ⊆ U₀') :
    familyOrderOfContactGe S g U₀' r η := by
  rcases h with ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  refine ⟨C₁, σ₁, hC₁, hσ₁, fun σ hσ hlt => ?_⟩
  exact ⟨(hbd σ hσ hlt).1.trans hU, (hbd σ hσ hlt).2⟩

/-- Replacing the target neighbourhood `U₀` by any `V ∈ 𝓝 z₀` for a `normalizedFamily`
approaching `z₀`. -/
theorem normalizedFamily.orderOfContactGe_nhd {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n}
    {C₀ c₀ : ℝ} (h : normalizedFamily S g C₀ c₀) {z₀ : Cn n} (ha : familyApproaches S g z₀)
    {U₀ V : Set (Cn n)} {r : Cn n → ℝ} {η : ℝ} (hV : V ∈ 𝓝 z₀)
    (hc : familyOrderOfContactGe S g U₀ r η) :
    familyOrderOfContactGe S g V r η := by
  rcases hc with ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  obtain ⟨σ₂, hσ₂, hsubV⟩ := h.eventually_manifoldImage_subset ha hV
  refine ⟨C₁, min σ₁ σ₂, hC₁, lt_min hσ₁ hσ₂, fun σ hσ hlt => ?_⟩
  exact ⟨hsubV σ hσ (lt_min_iff.mp hlt).2, (hbd σ hσ (lt_min_iff.mp hlt).1).2⟩

/-- Monotonicity in the contact exponent `η`: if `S ⊆ (0, ∞)` and `η' ≤ η`, then order of contact
`≥ η` implies order of contact `≥ η'` (since `σ^η ≤ σ^η'` for `0 < σ ≤ 1`). -/
theorem familyOrderOfContactGe.mono_eta {n q : ℕ} {S : Set ℝ} (hsub : S ⊆ Set.Ioi 0)
    {g : ℝ → Cn q → Cn n} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {η η' : ℝ} (hη : η' ≤ η)
    (hc : familyOrderOfContactGe S g U₀ r η) :
    familyOrderOfContactGe S g U₀ r η' := by
  rcases hc with ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  refine ⟨C₁, min σ₁ 1, hC₁, lt_min hσ₁ zero_lt_one, fun σ hσ hlt => ?_⟩
  have hσ_pos : 0 < σ := hsub hσ
  have hσ_le_one : σ ≤ 1 := (lt_min_iff.mp hlt).2.le
  obtain ⟨himg, hsup⟩ := hbd σ hσ (lt_min_iff.mp hlt).1
  refine ⟨himg, fun x hx => (hsup x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le_one hη) hC₁.le

/-- Direct constructor for `familyOrderOfContactGe` from a uniform ball containment
`M_σ ⊆ B(z₀, C₂ σ)` and uniform contact bound on all of `S` (`c87:prop:3.2` (c)). -/
theorem familyOrderOfContactGe_of_ball_bound {n q : ℕ} {S : Set ℝ} {g : ℝ → Cn q → Cn n}
    {z₀ : Cn n} {U₀ : Set (Cn n)} {r : Cn n → ℝ} {η C₁ C₂ : ℝ}
    (hU₀ : U₀ ∈ 𝓝 z₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hball : ∀ σ ∈ S, manifoldImage g σ ⊆ Metric.ball z₀ (C₂ * σ))
    (hcontact : ∀ σ ∈ S, ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η) :
    familyOrderOfContactGe S g U₀ r η := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU₀
  refine ⟨C₁, ε / C₂, hC₁, div_pos hε hC₂, fun σ hσ hlt => ?_⟩
  have hC₂σ : C₂ * σ < ε := by
    have hm := mul_lt_mul_of_pos_left hlt hC₂
    rwa [mul_div_cancel₀ _ hC₂.ne'] at hm
  exact ⟨(hball σ hσ).trans ((Metric.ball_subset_ball hC₂σ.le).trans hεU), hcontact σ hσ⟩

/-- Equivalence between strict `< σ₁` (`c87:def:3.11`) and non-strict `≤ σ₀` (`c83:def:normalized-family`
`(F4)`) in the order-of-contact threshold. -/
theorem familyOrderOfContactGe_iff_le {n q : ℕ} (S : Set ℝ) (g : ℝ → Cn q → Cn n)
    (U₀ : Set (Cn n)) (r : Cn n → ℝ) (η : ℝ) :
    familyOrderOfContactGe S g U₀ r η ↔
      ∃ C₁ > 0, ∃ σ₀ > 0, ∀ σ ∈ S, σ ≤ σ₀ →
        manifoldImage g σ ⊆ U₀ ∧
          ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η := by
  constructor
  · rintro ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
    refine ⟨C₁, hC₁, σ₁ / 2, half_pos hσ₁, fun σ hσ hle => ?_⟩
    exact hbd σ hσ (hle.trans_lt (half_lt_self hσ₁))
  · rintro ⟨C₁, hC₁, σ₀, hσ₀, hbd⟩
    exact ⟨C₁, σ₀, hC₁, hσ₀, fun σ hσ hlt => hbd σ hσ hlt.le⟩

/-- Interface bridge to W9 (`c87:aux:W6-family-F1F4`, Steps 2–3): any `normalizedFamily`
approaching `z₀` with order of contact `≥ η` inside `Vr` restricts to `S' ⊆ S ∩ (0, 1]` with
`0 ∈ closure S'` satisfying `(F1)`–`(F4)` uniformly on all of `S'`. -/
theorem normalizedFamily.exists_subfamily_Ioc_one {n q : ℕ} {S : Set ℝ}
    {g : ℝ → Cn q → Cn n} {C₀ c₀ : ℝ} (h : normalizedFamily S g C₀ c₀)
    {z₀ : Cn n} (ha : familyApproaches S g z₀)
    {Vr : Set (Cn n)} {r : Cn n → ℝ} {η : ℝ} (hc : familyOrderOfContactGe S g Vr r η) :
    ∃ (S' : Set ℝ) (C₁ σ₀ : ℝ),
      S' ⊆ S ∧ S' ⊆ Set.Ioc 0 1 ∧ (0 : ℝ) ∈ closure S' ∧
        0 < C₁ ∧ 0 < σ₀ ∧
        normalizedFamily S' g C₀ c₀ ∧
        familyApproaches S' g z₀ ∧
        ∀ σ ∈ S', σ ≤ σ₀ →
          manifoldImage g σ ⊆ Vr ∧
            ∀ x ∈ Metric.ball (0 : Cn q) σ, |r (g σ x)| ≤ C₁ * σ ^ η := by
  rcases hc with ⟨C₁, σ₁, hC₁, hσ₁, hbd⟩
  let σ₀ : ℝ := min 1 σ₁ / 2
  have hσ₀_pos : 0 < σ₀ := half_pos (lt_min zero_lt_one hσ₁)
  let S' : Set ℝ := S ∩ Set.Ioc 0 σ₀
  have hsub_S : S' ⊆ S := Set.inter_subset_left
  have hσ₀_le_one : σ₀ ≤ 1 := (half_le_self (by positivity)).trans (min_le_left 1 σ₁)
  have hσ₀_lt_σ₁ : σ₀ < σ₁ := (half_lt_self (lt_min zero_lt_one hσ₁)).trans_le (min_le_right 1 σ₁)
  have hsub_Ioc : S' ⊆ Set.Ioc 0 1 := fun σ hσ => ⟨hσ.2.1, hσ.2.2.trans hσ₀_le_one⟩
  have hfam' : normalizedFamily S' g C₀ c₀ := h.inter_Ioc hσ₀_pos
  refine ⟨S', C₁, σ₀, hsub_S, hsub_Ioc, hfam'.zero_mem_closure, hC₁, hσ₀_pos,
    hfam', ha.mono hsub_S, ?_⟩
  intro σ hσ _
  exact hbd σ hσ.1 (hσ.2.2.trans_lt hσ₀_lt_σ₁)

end ApproachesAndContactAPI

end Catlin.C87

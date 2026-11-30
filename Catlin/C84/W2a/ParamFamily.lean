import Mathlib
import Catlin.C84.W2a.Conventions
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Normalized
import Catlin.C84.W1a.HomogeneousSystem

/-!
# Catlin.C84.W2a.ParamFamily

Parameter families of boundary systems, the classes `ℋ(t; Λ*)` and `𝒜(t; Λ*)`, homogeneous
parameter families `ℋ_{p,n-v}(Λ*)`, parameterized weighted maps `𝒦(Λ*)`, fiberwise pull-backs, and
normalized parameter families `(6.1)`–`(6.2)` (blueprint `c84:def:param-family`, Catlin 1984,
pp. 552–554, with Erratum `c84:aux:W2-err-62`).

* Builds directly on `Catlin.Core.Param` (`paramWt`, `wtParam`, `wirtParam`, `paramSlice`,
  `Poly.zcoeffParam`, `Poly.toFnParam`, `Poly.IsHolomorphicInZ`, `Poly.slice`, `Poly.equivZero`,
  `paramEquiv`) and `Catlin.C84.W2a.{Conventions,Kmaps,Normalized}`.
* In `(6.2)`, `f_1` depends only on `(z'', θ) = (z_{p+2}, …, z_n, θ)` per Erratum
  `c84:aux:W2-err-62`, while in `(6.1)` `f_k(z, θ)` (`p + 2 ≤ k ≤ v`) carries no variable
  restriction beyond `W2.WithoutPureTerms`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n N : ℕ}

/-! ## 1. Weighted classes `ℋ(t; Λ*)` and `𝒜(t; Λ*)` (`c84:def:param-family` (a)–(b)) -/

/-- Class `ℋ(t; Λ*)` (`c84:def:param-family` (a), Catlin p. 552) as a set of polynomials in
`Poly (Fin n ⊕ Fin N) = ℂ[z, z̄, θ, θ̄]`, parameterized by reciprocal `ℂⁿ`-weights `μ_i = 1 / λ_i`
and parameter scale `ε`. -/
def HclassParam (μ : Fin n → ℝ) (ε t : ℝ) : Set (Poly (Fin n ⊕ Fin N)) :=
  {p | p.IsHomog (paramWt μ ε) t}

/-- Function-level class `ℋ(t; Λ*)` of functions on `ℂⁿ × ℂᴺ` defined by a polynomial in
`HclassParam μ ε t` (`c84:def:param-family` (a)). -/
def HclassParamFn (μ : Fin n → ℝ) (ε t : ℝ) : Set (Cn n × Cn N → ℂ) :=
  {f | ∃ p ∈ HclassParam (N := N) μ ε t, f = Poly.toFnParam p}

/-- Convenience abbreviation `Ls.hclass N t` for `Ls : W2.ParamWeight n`. -/
noncomputable abbrev W2.ParamWeight.hclass (Ls : W2.ParamWeight n) (N : ℕ) (t : ℝ) :
    Set (Poly (Fin n ⊕ Fin N)) :=
  HclassParam (N := N) Ls.recip Ls.eps t

/-- Convenience abbreviation `Ls.hclassFn N t` for `Ls : W2.ParamWeight n`. -/
noncomputable abbrev W2.ParamWeight.hclassFn (Ls : W2.ParamWeight n) (N : ℕ) (t : ℝ) :
    Set (Cn n × Cn N → ℂ) :=
  HclassParamFn (N := N) Ls.recip Ls.eps t

/-- Class `𝒜(t; Λ*)` (`c84:def:param-family` (b)) of smooth complex functions near
`(0, 0) ∈ ℂⁿ × ℂᴺ` whose mixed Wirtinger derivatives `∂_z^α ∂_{z̄}^β ∂_θ^γ ∂_{θ̄}^δ f(0, 0)` vanish
whenever `wt_{Λ*}(α, β, γ, δ) < t`. -/
def AclassParam (μ : Fin n → ℝ) (ε t : ℝ) : Set (Cn n × Cn N → ℂ) :=
  {f | SmoothNear f (0, 0) ∧
    ∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
      wtParam μ ε α β γ δ < t → wirtParam α β γ δ f (0, 0) = 0}

/-- Convenience abbreviation `Ls.aclass N t` for `Ls : W2.ParamWeight n`. -/
noncomputable abbrev W2.ParamWeight.aclass (Ls : W2.ParamWeight n) (N : ℕ) (t : ℝ) :
    Set (Cn n × Cn N → ℂ) :=
  AclassParam (N := N) Ls.recip Ls.eps t

/-! ## 2. `N`-parameter families and homogeneous families (`c84:def:param-family` (c)–(d)) -/

/-- Raw data tuple of an `N`-parameter family on `ℂⁿ × ℂᴺ` (`c84:def:param-family` (c)):
functions `r_k(z, θ)`, `(1,0)` fields `L_k(z, θ) = ∑_j a^k_j(z, θ) ∂_{z_j}`, and per-slice data
`c_k(θ)`, `w_k(θ)`, `ε_k(θ)` as in `BoundaryData n`. -/
structure ParamData (n N : ℕ) where
  /-- Defining functions: `r 0 = r_1`, and `r k` (`p + 1 ≤ k.val < v`) for `r_{p+2}, …, r_v`. -/
  r : Fin n → Cn n × Cn N → ℝ
  /-- `(1,0)` vector fields `L j` (`1 ≤ j.val < v`), whose slice `paramSlice (L j) θ` has type
  `VField n`. -/
  L : Fin n → Cn n × Cn N → Cn n
  /-- Slice numbers `c_k(θ)` (`p + 1 ≤ k.val < v`). -/
  c : Cn N → Fin n → ℝ
  /-- Slice words `w_k(θ)` (`p + 1 ≤ k.val < v`). -/
  w : Cn N → Fin n → Word n
  /-- Slice choices `ε_k(θ) ∈ {Re, Im}` (`p + 1 ≤ k.val < v`). -/
  useIm : Cn N → Fin n → Bool

namespace ParamData

/-- Slice `ℬ_v(θ) : BoundaryData n` of `D : ParamData n N` at `θ ∈ ℂᴺ`
(`c84:def:param-family` (c)). -/
def sliceData (D : ParamData n N) (θ : Cn N) : BoundaryData n where
  r := fun k => paramSlice (D.r k) θ
  L := fun j => paramSlice (D.L j) θ
  c := D.c θ
  w := D.w θ
  useIm := D.useIm θ

@[simp] theorem sliceData_r (D : ParamData n N) (θ : Cn N) (k : Fin n) (z : Cn n) :
    (D.sliceData θ).r k z = D.r k (z, θ) := rfl

@[simp] theorem sliceData_L (D : ParamData n N) (θ : Cn N) (j : Fin n) (z : Cn n) :
    (D.sliceData θ).L j z = D.L j (z, θ) := rfl

@[simp] theorem sliceData_c (D : ParamData n N) (θ : Cn N) :
    (D.sliceData θ).c = D.c θ := rfl

@[simp] theorem sliceData_w (D : ParamData n N) (θ : Cn N) :
    (D.sliceData θ).w = D.w θ := rfl

@[simp] theorem sliceData_useIm (D : ParamData n N) (θ : Cn N) :
    (D.sliceData θ).useIm = D.useIm θ := rfl

/-- Constant (`θ`-independent) `N`-parameter data induced by `D : BoundaryData n`
(`c84:aux:W2-dummy-parameter`). -/
def constOfBoundaryData (N : ℕ) (D : BoundaryData n) : ParamData n N where
  r := fun k x => D.r k x.1
  L := fun j x => D.L j x.1
  c := fun _ => D.c
  w := fun _ => D.w
  useIm := fun _ => D.useIm

@[simp] theorem sliceData_constOfBoundaryData (N : ℕ) (D : BoundaryData n) (θ : Cn N) :
    (constOfBoundaryData N D).sliceData θ = D := rfl

/-- Fiberwise pull-back `Φ^* ℬ_v` of `D : ParamData n N` along `Φ : ℂⁿ × ℂᴺ → ℂⁿ`
(`c84:def:param-family` (f)). -/
noncomputable def pullback (Φ : Cn n × Cn N → Cn n) (D : ParamData n N) : ParamData n N where
  r := fun k x => D.r k (Φ x, x.2)
  L := fun j x => VField.pullback (paramSlice Φ x.2) (paramSlice (D.L j) x.2) x.1
  c := D.c
  w := D.w
  useIm := D.useIm

/-- `((Φ^* D)(θ)) = Φ_θ^*(D(θ))` holds definitionally (`c84:def:param-family` (f)). -/
@[simp] theorem sliceData_pullback (Φ : Cn n × Cn N → Cn n) (D : ParamData n N) (θ : Cn N) :
    (D.pullback Φ).sliceData θ = (D.sliceData θ).pullback (paramSlice Φ θ) := rfl

end ParamData

/-- Smoothness clauses of an `N`-parameter family (`c84:def:param-family` (c)) prior to imposing
that each slice is a boundary system. -/
def IsSmoothParamData (p v : ℕ) (D : ParamData n N) : Prop :=
  ∃ (_ : p + 1 ≤ v) (_ : v ≤ n),
    ContDiff ℝ ∞ (D.r ⟨0, by omega⟩) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiff ℝ ∞ (D.r k)) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiff ℝ ∞ (D.L j))

/-- [c84:def:param-family] An `N`-parameter family of boundary systems of rank `p` and codimension
`n − v` about the origin (`p ≥ 0`, `p + 1 ≤ v ≤ n`, Catlin 1984, pp. 552–554): smooth functions
`r_1, r_{p+2}, …, r_v` and smooth `(1,0)` fields `L_2, …, L_v` on `ℂⁿ × ℂᴺ` together with slice
tuple data such that every slice `ℬ_v(θ)` (`θ ∈ ℂᴺ`) is a boundary system of rank `p` and
codimension `n − v` for `r_1(·, θ)` at `0` on `ℂⁿ`. -/
structure ParamFamily (n N p v : ℕ) extends ParamData n N where
  /-- Ambient complex dimension is positive (`1 ≤ p + 1 ≤ v ≤ n`). -/
  hn : 0 < n
  /-- Index lower bound `p + 1 ≤ v`. -/
  hpv : p + 1 ≤ v
  /-- Index upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Joint smoothness of `r_1(z, θ)` on `ℂⁿ × ℂᴺ`. -/
  r1_smooth : ContDiff ℝ ∞ (r ⟨0, hn⟩)
  /-- Joint smoothness of `r_{p+2}, …, r_v` on `ℂⁿ × ℂᴺ`. -/
  rk_smooth : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ContDiff ℝ ∞ (r k)
  /-- Joint smoothness of `L_2, …, L_v` on `ℂⁿ × ℂᴺ`. -/
  Lj_smooth : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ContDiff ℝ ∞ (L j)
  /-- Every slice `ℬ_v(θ)` (`θ ∈ ℂᴺ`) is a boundary system of rank `p` and codimension `n − v`
  at `0` on `ℂⁿ`. -/
  slice_isSystem : ∀ θ : Cn N, (toParamData.sliceData θ).IsSystemAt Set.univ 0 p v

@[ext] theorem ParamFamily.ext {p v : ℕ} {F₁ F₂ : ParamFamily n N p v}
    (h : F₁.toParamData = F₂.toParamData) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  rfl

namespace ParamFamily

/-- The slice boundary system `ℬ_v(θ) : BoundarySystem n Set.univ 0 p v` at `θ ∈ ℂᴺ`, with
`(F.slice θ).toBoundaryData` definitionally equal to `F.toParamData.sliceData θ`. -/
def slice {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) :
    BoundarySystem n Set.univ 0 p v :=
  (F.slice_isSystem θ).toSystem

@[simp] theorem slice_toBoundaryData {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) :
    (F.slice θ).toBoundaryData = F.toParamData.sliceData θ := rfl

@[simp] theorem slice_r {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) (k : Fin n) (z : Cn n) :
    (F.slice θ).r k z = F.r k (z, θ) := rfl

@[simp] theorem slice_L {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) (j : Fin n) (z : Cn n) :
    (F.slice θ).L j z = F.L j (z, θ) := rfl

@[simp] theorem slice_c {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) :
    (F.slice θ).c = F.c θ := rfl

@[simp] theorem slice_w {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) :
    (F.slice θ).w = F.w θ := rfl

@[simp] theorem slice_useIm {p v : ℕ} (F : ParamFamily n N p v) (θ : Cn N) :
    (F.slice θ).useIm = F.useIm θ := rfl

/-- Constant (`θ`-independent) `N`-parameter family induced by `B : BoundarySystem n Set.univ 0 p v`
(`c84:aux:W2-dummy-parameter`). -/
def constOfBoundarySystem (N : ℕ) {p v : ℕ}
    (B : BoundarySystem n Set.univ 0 p v) : ParamFamily n N p v where
  toParamData := ParamData.constOfBoundaryData N B.toBoundaryData
  hn := B.hn
  hpv := B.hpv
  hvn := B.hvn
  r1_smooth := (contDiffOn_univ.mp B.r1_def.smooth).comp contDiff_fst
  rk_smooth := fun k hk1 hkv => (contDiffOn_univ.mp (B.rk_smooth k hk1 hkv)).comp contDiff_fst
  Lj_smooth := fun j hj1 hjv => (contDiffOn_univ.mp (B.Lj_smooth j hj1 hjv)).comp contDiff_fst
  slice_isSystem := fun _ => ⟨B, rfl⟩

@[simp] theorem slice_constOfBoundarySystem (N : ℕ) {p v : ℕ}
    (B : BoundarySystem n Set.univ 0 p v) (θ : Cn N) :
    (constOfBoundarySystem N B).slice θ = B := by
  ext
  rfl

end ParamFamily

/-- Homogeneity predicate `ℬ_v ∈ ℋ_{p,n-v}(Λ*)` (`c84:def:param-family` (d), Catlin (i)–(iii),
p. 553): `(i)` `r_k ∈ ℋ(1/λ_k; Λ*)` for `k ∈ {1, p+2, …, v}`; `(ii)` `a^k_j ∈ ℋ(1/λ_j − 1/λ_k; Λ*)`
for `k = 2, …, v` and `j = 1, …, n`; `(iii)` `F` is a `ParamFamily n N p v`. -/
def InHomogParamFamily {p v : ℕ} (μ : Fin n → ℝ) (ε : ℝ) (F : ParamFamily n N p v) : Prop :=
  cplx (F.r ⟨0, F.hn⟩) ∈ HclassParamFn (N := N) μ ε (μ ⟨0, F.hn⟩) ∧
  (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
    cplx (F.r k) ∈ HclassParamFn (N := N) μ ε (μ k)) ∧
  (∀ k : Fin n, 1 ≤ k.val → k.val < v → ∀ j : Fin n,
    (fun x => F.L k x j) ∈ HclassParamFn (N := N) μ ε (μ j - μ k))

/-- The set `ℋ_{p,n-v}(Λ*)` of homogeneous `N`-parameter families of boundary systems of rank `p`
and codimension `n − v` (`c84:def:param-family` (d)). -/
def HomogParamFamily (n N p v : ℕ) (μ : Fin n → ℝ) (ε : ℝ) : Set (ParamFamily n N p v) :=
  {F | InHomogParamFamily μ ε F}

/-- Convenience abbreviation `Ls.homogFamily N p v` for `Ls : W2.ParamWeight n`. -/
noncomputable abbrev W2.ParamWeight.homogFamily (Ls : W2.ParamWeight n) (N p v : ℕ) :
    Set (ParamFamily n N p v) :=
  HomogParamFamily n N p v Ls.recip Ls.eps

/-! ## 3. Parameterized weighted maps `𝒦(Λ*)` (`c84:def:param-family` (e)) -/

/-- The set `𝒦(Λ*)` (`c84:def:param-family` (e)) of maps `Φ : ℂⁿ × ℂᴺ → ℂⁿ` satisfying:
`(K1*)` each `Φ_k ∈ ℋ(1/λ_k; Λ*)` and `Φ_k` is holomorphic in `z`;
`(K2*)` `Φ(0, θ) = 0` for all `θ ∈ ℂᴺ`;
`(K3*)` `det dΦ_θ(0) ≠ 0` for all `θ ∈ ℂᴺ`, where `Φ_θ := Φ(·, θ)`. -/
def KmapsParam (μ : Fin n → ℝ) (ε : ℝ) : Set (Cn n × Cn N → Cn n) :=
  {Φ |
    (∀ k : Fin n, ∃ p ∈ HclassParam (N := N) μ ε (μ k),
      p.IsHolomorphicInZ ∧ (fun x => Φ x k) = Poly.toFnParam p) ∧
    (∀ θ : Cn N, Φ (0, θ) = 0) ∧
    (∀ θ : Cn N, (holJacMatrix (paramSlice Φ θ) 0).det ≠ 0)}

/-- Convenience abbreviation `Ls.kmaps N` for `Ls : W2.ParamWeight n`. -/
noncomputable abbrev W2.ParamWeight.kmaps (Ls : W2.ParamWeight n) (N : ℕ) :
    Set (Cn n × Cn N → Cn n) :=
  KmapsParam (N := N) Ls.recip Ls.eps

/-- Fiberwise composition `(Φ' ∘ Φ'')(w, θ) := Φ'(Φ''(w, θ), θ)` (`c84:def:param-family` (e)). -/
def kmapComp (Φ' Φ'' : Cn n × Cn N → Cn n) : Cn n × Cn N → Cn n :=
  fun x => Φ' (Φ'' x, x.2)

/-- Fiberwise inverse `Φ⁻¹(z, θ) := (Φ_θ)⁻¹(z)` (`Function.invFun (paramSlice Φ θ) z`; coincides
with the two-sided slice inverse whenever `Φ_θ` is bijective, `c84:def:param-family` (e),
`c84:lem:6.5` (ii)). -/
noncomputable def kmapInv (Φ : Cn n × Cn N → Cn n) : Cn n × Cn N → Cn n :=
  fun x => Function.invFun (paramSlice Φ x.2) x.1

/-! ## 4. Normalized families `(6.1)`–`(6.2)` and `IsPshParam` (`c84:def:param-family` (g)) -/

/-- Explicit polynomial witness `f = (f_1, …, f_v)` in `Poly (Fin n ⊕ Fin N)` for Catlin's
normalized-family equations `(6.1)`–`(6.2)` (`c84:def:param-family` (g), with Erratum
`c84:aux:W2-err-62` applied so `f_1, …, f_{p+1}` depend only on `(z'', θ)`). -/
structure NormalFormParamWitness (p v : ℕ) (D : ParamData n N) where
  /-- Index lower bound `p + 1 ≤ v` (hence `0 < n`). -/
  hpv : p + 1 ≤ v
  /-- Index upper bound `v ≤ n`. -/
  hvn : v ≤ n
  /-- Polynomials `f_1, …, f_v ∈ ℂ[z, z̄, θ, θ̄]` (`0`-indexed `i.val < v`). -/
  f : Fin n → Poly (Fin n ⊕ Fin N)
  /-- Each of `f_1, …, f_{p+1}, f_{p+2}, …, f_v` (`i.val < v`) has no pure terms in `(z, θ)`. -/
  noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f i)
  /-- `f_1, …, f_{p+1}` (`i.val ≤ p`) depend only on `(z'', θ) = (z_{p+2}, …, z_n, θ)`
  (Erratum `c84:aux:W2-err-62`). -/
  dep_base : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZParamFrom (p + 1) (f i)
  /-- Catlin `(6.1)`: `r_k(z, θ) = 2 Re z_k + f_k(z, θ)` for `p + 2 ≤ k ≤ v`. -/
  eq_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ (z : Cn n) (θ : Cn N),
    cplx (D.r k) (z, θ) = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFnParam (f k) (z, θ)
  /-- Catlin `(6.2)`:
  `r_1(z, θ) = 2 Re z_1 + ∑_{j=2}^{p+1} |z_j|² + f_1(z'', θ) + 2 Re ∑_{j=2}^{p+1} z_j f_j(z'', θ)`. -/
  eq_r1 : ∀ (z : Cn n) (θ : Cn N),
    cplx (D.r ⟨0, by omega⟩) (z, θ) =
      ((2 * (z ⟨0, by omega⟩).re +
        ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) +
      Poly.toFnParam (f ⟨0, by omega⟩) (z, θ) +
      ∑ j : Fin p,
        ((2 * (z ⟨j.val + 1, by omega⟩ *
          Poly.toFnParam (f ⟨j.val + 1, by omega⟩) (z, θ)).re : ℝ) : ℂ)

/-- Predicate stating that `D : ParamData n N` satisfies Catlin's normalized-family equations
`(6.1)`–`(6.2)` (`c84:def:param-family` (g)). -/
def IsNormalizedParam (p v : ℕ) (D : ParamData n N) : Prop :=
  Nonempty (NormalFormParamWitness p v D)

/-- Convenience projection of `IsNormalizedParam` onto `F : ParamFamily n N p v`. -/
def ParamFamily.IsNormalized {p v : ℕ} (F : ParamFamily n N p v) : Prop :=
  IsNormalizedParam p v F.toParamData

/-- `C²` plurisubharmonicity of `r : ℂⁿ × ℂᴺ → ℝ` on `ℂⁿ × ℂᴺ` (`c84:thm:6.4` (c),
`c84:prop:6.7`, `c84:aux:W2-psh-ops`), defined via `paramEquiv : ℂⁿ × ℂᴺ ≃L[ℂ] ℂⁿ⁺ᴺ`. -/
def IsPshParam (r : Cn n × Cn N → ℝ) : Prop :=
  IsPshOn Set.univ (r ∘ paramEquiv.symm)

/-! ## 5. Unfolding, closure, slice, plurisubharmonicity, and `N = 0` reduction API -/

section API

theorem mem_HclassParam_iff (μ : Fin n → ℝ) (ε t : ℝ) (p : Poly (Fin n ⊕ Fin N)) :
    p ∈ HclassParam (N := N) μ ε t ↔
      ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → wtParam μ ε α β γ δ = t :=
  Poly.isHomog_paramWt_iff μ ε t p

theorem zero_mem_HclassParam (μ : Fin n → ℝ) (ε t : ℝ) :
    (0 : Poly (Fin n ⊕ Fin N)) ∈ HclassParam (N := N) μ ε t :=
  Poly.isHomog_zero (paramWt μ ε) t

theorem HclassParam.add {μ : Fin n → ℝ} {ε t : ℝ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p ∈ HclassParam (N := N) μ ε t) (hq : q ∈ HclassParam (N := N) μ ε t) :
    p + q ∈ HclassParam (N := N) μ ε t :=
  Poly.IsHomog.add hp hq

theorem HclassParam.mul {μ : Fin n → ℝ} {ε s t : ℝ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p ∈ HclassParam (N := N) μ ε s) (hq : q ∈ HclassParam (N := N) μ ε t) :
    p * q ∈ HclassParam (N := N) μ ε (s + t) :=
  Poly.IsHomog.mul hp hq

theorem HclassParam.smul {μ : Fin n → ℝ} {ε t : ℝ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : p ∈ HclassParam (N := N) μ ε t) :
    c • p ∈ HclassParam (N := N) μ ε t := by
  rw [mem_HclassParam_iff] at hp ⊢
  intro α β γ δ hne
  apply hp α β γ δ
  intro h0
  apply hne
  simpa [Poly.zcoeffParam, Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

theorem HclassParam.slice_zero {μ : Fin n → ℝ} {ε t : ℝ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p ∈ HclassParam (N := N) μ ε t) : Poly.slice p 0 ∈ Hclass μ t :=
  Poly.IsHomog.slice_zero hp

theorem HclassParamFn.slice_zero {μ : Fin n → ℝ} {ε t : ℝ} {f : Cn n × Cn N → ℂ}
    (hf : f ∈ HclassParamFn (N := N) μ ε t) : paramSlice f 0 ∈ HclassFn μ t := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨Poly.slice p 0, HclassParam.slice_zero hp, (Poly.toFn_slice p 0).symm⟩

theorem AclassParam.mono {μ : Fin n → ℝ} {ε t' t : ℝ} (htt' : t' ≤ t) :
    AclassParam (N := N) μ ε t ⊆ AclassParam (N := N) μ ε t' :=
  fun _ hf => ⟨hf.1, fun α β γ δ hlt => hf.2 α β γ δ (lt_of_lt_of_le hlt htt')⟩

theorem zero_mem_AclassParam (μ : Fin n → ℝ) (ε t : ℝ) :
    (0 : Cn n × Cn N → ℂ) ∈ AclassParam (N := N) μ ε t := by
  refine ⟨SmoothNear.of_contDiff contDiff_const (0, 0), fun α β γ δ _ => ?_⟩
  have h0 : (0 : Cn n × Cn N → ℂ) = fun y => (0 : Cn n → ℂ) y.1 := rfl
  classical
  rw [h0, wirtParam_fst]
  by_cases hγδ : γ = 0 ∧ δ = 0
  · simp only [hγδ]
    exact (zero_mem_Aclass μ (wt μ α β + 1)).2 α β (by linarith)
  · simp [hγδ]

theorem mem_AclassParam_of_nonpos {μ : Fin n → ℝ} {ε : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hε : 0 ≤ ε) {t : ℝ} (ht : t ≤ 0)
    {f : Cn n × Cn N → ℂ} (hf : SmoothNear f (0, 0)) :
    f ∈ AclassParam (N := N) μ ε t := by
  refine ⟨hf, fun α β γ δ hlt => ?_⟩
  exact False.elim (not_lt_of_ge (le_trans ht (wtParam_nonneg hμ hε α β γ δ)) hlt)

theorem AclassParam.eval_zero_eq_zero {μ : Fin n → ℝ} {ε t : ℝ} (ht : 0 < t)
    {f : Cn n × Cn N → ℂ} (hf : f ∈ AclassParam (N := N) μ ε t) : f (0, 0) = 0 := by
  simpa using hf.2 0 0 0 0 (by simpa using ht)

/-- Construct a `ParamFamily` directly from `D : ParamData n N` whose active functions and field
coefficients are given by polynomials on `ℂⁿ × ℂᴺ` (automatically discharging joint `C^∞`
smoothness). -/
def ParamFamily.ofPolyData {p v : ℕ} (D : ParamData n N)
    (hpv : p + 1 ≤ v) (hvn : v ≤ n)
    (hr1 : ∃ P : Poly (Fin n ⊕ Fin N), cplx (D.r ⟨0, by omega⟩) = Poly.toFnParam P)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      ∃ P : Poly (Fin n ⊕ Fin N), cplx (D.r k) = Poly.toFnParam P)
    (hLj : ∀ j : Fin n, 1 ≤ j.val → j.val < v → ∀ m : Fin n,
      ∃ P : Poly (Fin n ⊕ Fin N), (fun x => D.L j x m) = Poly.toFnParam P)
    (hsys : ∀ θ : Cn N, (D.sliceData θ).IsSystemAt Set.univ 0 p v) :
    ParamFamily n N p v where
  toParamData := D
  hn := by omega
  hpv := hpv
  hvn := hvn
  r1_smooth := by
    obtain ⟨P, hP⟩ := hr1
    have heq : D.r ⟨0, by omega⟩ = fun x => (Poly.toFnParam P x).re := by
      funext x
      have hx := congrArg Complex.re (congrFun hP x)
      simpa [cplx] using hx
    rw [heq]
    exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFnParam P)
  rk_smooth := by
    intro k hk1 hkv
    obtain ⟨P, hP⟩ := hrk k hk1 hkv
    have heq : D.r k = fun x => (Poly.toFnParam P x).re := by
      funext x
      have hx := congrArg Complex.re (congrFun hP x)
      simpa [cplx] using hx
    rw [heq]
    exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFnParam P)
  Lj_smooth := by
    intro j hj1 hjv
    have hsum : D.L j = fun x => ∑ m : Fin n, (D.L j x m) • (Cn.e m : Cn n) :=
      funext fun x => Cn.eq_sum_smul_e (D.L j x)
    rw [hsum]
    refine ContDiff.sum fun m _ => ?_
    obtain ⟨P, hP⟩ := hLj j hj1 hjv m
    have hcoord : ContDiff ℝ ∞ (fun x => D.L j x m) := by
      rw [hP]
      exact Poly.contDiff_toFnParam P
    exact hcoord.smul contDiff_const
  slice_isSystem := hsys

@[simp] theorem paramSlice_kmapComp (Φ' Φ'' : Cn n × Cn N → Cn n) (θ : Cn N) :
    paramSlice (kmapComp Φ' Φ'') θ = paramSlice Φ' θ ∘ paramSlice Φ'' θ := rfl

@[simp] theorem paramSlice_kmapInv (Φ : Cn n × Cn N → Cn n) (θ : Cn N) :
    paramSlice (kmapInv Φ) θ = kmapInvCn (paramSlice Φ θ) := rfl

/-- The identity family `(z, θ) ↦ z` belongs to `𝒦(Λ*)` for every `μ` and `ε`. -/
theorem id_mem_KmapsParam (μ : Fin n → ℝ) (ε : ℝ) :
    (fun x : Cn n × Cn N => x.1) ∈ KmapsParam (N := N) μ ε := by
  refine ⟨fun k => ⟨Poly.zParam k, ?_, Poly.isHolomorphicInZ_zParam k, ?_⟩, fun _ => rfl, ?_⟩
  · simpa [HclassParam, Poly.IsHomog, Poly.zParam, Poly.z, paramWt] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt μ ε) (paramWt μ ε))
        (Sum.inl (Sum.inl k)))
  · funext x
    simp
  · intro θ
    have hjac : holJacMatrix (fun z : Cn n => z) 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext k j
      simp only [holJacMatrix_apply, Matrix.one_apply, dz_coord]
    change (holJacMatrix (fun z : Cn n => z) 0).det ≠ 0
    rw [hjac, Matrix.det_one]
    exact one_ne_zero

/-- The `θ = 0` slice of any `Φ ∈ 𝒦(Λ*)` belongs to `𝒦(Λ)`. -/
theorem KmapsParam.slice_zero_mem_Kmaps {μ : Fin n → ℝ} {ε : ℝ}
    {Φ : Cn n × Cn N → Cn n} (hΦ : Φ ∈ KmapsParam (N := N) μ ε) :
    paramSlice Φ 0 ∈ Kmaps μ := by
  rw [mem_Kmaps_iff_det_ne_zero]
  refine ⟨fun k => ?_, hΦ.2.2 0⟩
  obtain ⟨p, hp_hom, hp_hol, hp_fn⟩ := hΦ.1 k
  refine ⟨Poly.slice p 0, HclassParam.slice_zero hp_hom, hp_hol.slice 0, ?_⟩
  funext z
  rw [Poly.toFn_slice]
  exact congrFun hp_fn (z, 0)

/-- If `r` is plurisubharmonic on `ℂⁿ × ℂᴺ`, then every slice `r(·, θ)` is plurisubharmonic on
`ℂⁿ`. -/
theorem IsPshParam.slice {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) (θ : Cn N) :
    IsPshOn Set.univ (paramSlice r θ) := by
  let g : Cn n → Cn (n + N) := fun z => paramEquiv (z, θ)
  have hg_eq : g = fun z => paramEquiv (z, 0) + paramEquiv (0, θ) := by
    funext z
    dsimp [g]
    rw [← map_add]
    simp
  have hg_lin : Differentiable ℂ (fun z : Cn n => paramEquiv (z, (0 : Cn N))) := by
    let L : Cn n →L[ℂ] Cn (n + N) :=
      paramEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (Cn n) (Cn N))
    exact L.differentiable
  have hg_hol : Differentiable ℂ g := by
    rw [hg_eq]
    exact hg_lin.add (differentiable_const _)
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [← contDiffOn_univ]
    exact ((hg_hol.differentiableOn).contDiffOn_complex isOpen_univ (by decide)).restrict_scalars ℝ
  have hr_slice : paramSlice r θ = (r ∘ paramEquiv.symm) ∘ g := by
    funext z
    simp [g]
  refine ⟨?_, fun z _ ξ => ?_⟩
  · rw [hr_slice, contDiffOn_univ]
    exact (contDiffOn_univ.mp hr.1).comp hg_c2
  · have hrc2 : ContDiffAt ℝ 2 (cplx (r ∘ paramEquiv.symm)) (g z) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.1).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hfg : cplx (paramSlice r θ) = cplx (r ∘ paramEquiv.symm) ∘ g := by
      funext w
      simp [g, cplx]
    have hlev : LeviForm (paramSlice r θ) z ξ ξ =
        leviAt (cplx (r ∘ paramEquiv.symm)) (g z) (fderiv ℂ g z ξ) (fderiv ℂ g z ξ) := by
      unfold LeviForm
      rw [hfg]
      exact leviAt_comp_holomorphic isOpen_univ hg_hol.differentiableOn (Set.mem_univ z) hrc2 ξ ξ
    rw [hlev]
    exact hr.2 (g z) (Set.mem_univ _) (fderiv ℂ g z ξ)

/-! #### `N = 0` reductions (`c84:def:param-family`, final paragraph) -/

theorem mem_HclassParam_zero_iff (μ : Fin n → ℝ) (ε t : ℝ) (p : Poly (Fin n ⊕ Fin 0)) :
    p ∈ HclassParam (N := 0) μ ε t ↔ Poly.equivZero p ∈ Hclass μ t :=
  Poly.isHomog_paramWt_zero_iff μ ε t p

theorem mem_HclassParamFn_zero_iff (μ : Fin n → ℝ) (ε t : ℝ) (f : Cn n × Cn 0 → ℂ) :
    f ∈ HclassParamFn (N := 0) μ ε t ↔ paramSlice f 0 ∈ HclassFn μ t := by
  constructor
  · exact HclassParamFn.slice_zero
  · rintro ⟨q, hq, hfn⟩
    refine ⟨Poly.equivZero.symm q, ?_, ?_⟩
    · rw [mem_HclassParam_zero_iff, AlgEquiv.apply_symm_apply]
      exact hq
    · funext ⟨z, θ⟩
      rw [Poly.toFnParam_equivZero_symm, ← hfn, paramSlice_apply, Subsingleton.elim θ 0]

theorem mem_AclassParam_zero_iff (μ : Fin n → ℝ) (ε t : ℝ) (f : Cn n × Cn 0 → ℂ) :
    f ∈ AclassParam (N := 0) μ ε t ↔ paramSlice f 0 ∈ Aclass μ t := by
  constructor
  · rintro ⟨hsm, hvan⟩
    refine ⟨hsm.paramSlice, fun α β hwt => ?_⟩
    rw [← wirtParam_zero_right α β 0 0 f 0 0]
    exact hvan α β 0 0 (by simpa using hwt)
  · rintro ⟨⟨U, hU, h0, hfU⟩, hvan⟩
    refine ⟨⟨{x | x.1 ∈ U}, hU.preimage continuous_fst, h0, ?_⟩, fun α β γ δ hwt => ?_⟩
    · have heq : f = fun x : Cn n × Cn 0 => paramSlice f 0 x.1 :=
        funext fun ⟨z, θ⟩ => by rw [paramSlice_apply, Subsingleton.elim θ 0]
      rw [heq]
      exact hfU.comp contDiff_fst.contDiffOn fun _ hx => hx
    · rw [wirtParam_zero_right]
      exact hvan α β (by simpa using hwt)

theorem mem_KmapsParam_zero_iff {μ : Fin n → ℝ} (hμ : ∀ k : Fin n, 0 < μ k) (ε : ℝ)
    (Φ : Cn n × Cn 0 → Cn n) :
    Φ ∈ KmapsParam (N := 0) μ ε ↔ paramSlice Φ 0 ∈ Kmaps μ := by
  constructor
  · exact KmapsParam.slice_zero_mem_Kmaps
  · intro hΦ
    rw [mem_Kmaps_iff_det_ne_zero] at hΦ
    refine ⟨fun k => ?_, fun θ => ?_, fun θ => ?_⟩
    · obtain ⟨q, hq_hom, hq_hol, hq_fn⟩ := hΦ.1 k
      refine ⟨Poly.equivZero.symm q, ?_, ?_, ?_⟩
      · rw [mem_HclassParam_zero_iff, AlgEquiv.apply_symm_apply]
        exact hq_hom
      · rw [Poly.isHolomorphicInZ_zero_iff, AlgEquiv.apply_symm_apply]
        exact hq_hol
      · funext ⟨z, θ⟩
        rw [Poly.toFnParam_equivZero_symm, ← hq_fn, Subsingleton.elim θ 0]
    · rw [Subsingleton.elim θ 0]
      exact Kmaps.map_zero hμ (mem_Kmaps_iff_det_ne_zero.mpr hΦ)
    · rw [Subsingleton.elim θ 0]
      exact hΦ.2

theorem HclassFn_subset_Aclass (μ : Fin n → ℝ) (t : ℝ) :
    HclassFn (n := n) μ t ⊆ Aclass μ t := by
  rintro f ⟨p, hp, rfl⟩
  refine ⟨SmoothNear.of_contDiff (Poly.contDiff_toFn p) 0, fun α β hlt => ?_⟩
  have hzc0 : Poly.zcoeff p α β = 0 := by
    by_contra hne
    exact ne_of_lt hlt ((mem_Hclass_iff.mp hp) α β hne)
  have hdiv := Poly.zcoeff_eq_wirt_div p α β
  rw [hzc0] at hdiv
  have hfa : (midxFact α : ℂ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (α i)
  have hfb : (midxFact β : ℂ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (β i)
  exact (div_eq_zero_iff.mp hdiv.symm).resolve_right (mul_ne_zero hfa hfb)

/-- `N = 0` reduction `ℋ_{p,n-v}(Λ*) = ℋ_{p,n-v}(Λ)` (`c84:def:param-family`, final paragraph)
under the standing base-weight condition `HasBaseWeights p Λ` of `HomogeneousSystem`. -/
theorem mem_HomogParamFamily_zero_iff {p v : ℕ} {Λ : Weight n} (hbase : HasBaseWeights p Λ)
    (ε : ℝ) (F : ParamFamily n 0 p v) :
    F ∈ HomogParamFamily n 0 p v Λ.recip ε ↔ F.slice 0 ∈ HomogeneousSystem p v Λ := by
  constructor
  · rintro ⟨hr1, hrk, hLk⟩
    have hr1' : cplx ((F.slice 0).r ⟨0, (F.slice 0).hn⟩) ∈
        HclassFn Λ.recip (Λ.recip ⟨0, (F.slice 0).hn⟩) :=
      (mem_HclassParamFn_zero_iff Λ.recip ε _ _).mp hr1
    have hrk' : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx ((F.slice 0).r k) ∈ HclassFn Λ.recip (Λ.recip k) :=
      fun k hk1 hkv => (mem_HclassParamFn_zero_iff Λ.recip ε _ _).mp (hrk k hk1 hkv)
    have hLk' : ∀ k : Fin n, 1 ≤ k.val → k.val < v →
        (F.slice 0).L k ∈ HclassVF10 Λ.recip (Λ.recip k) :=
      fun k hk1 hkv j => (mem_HclassParamFn_zero_iff Λ.recip ε _ _).mp (hLk k hk1 hkv j)
    refine ⟨⟨hbase, HclassFn_subset_Aclass _ _ hr1',
        fun k hk1 hkv => HclassFn_subset_Aclass _ _ (hrk' k hk1 hkv)⟩,
      (isHomogRelativeTo_univ_iff Λ (F.slice 0)).mpr ⟨hr1', hrk', hLk'⟩⟩
  · rintro ⟨_, hhom⟩
    obtain ⟨hr1', hrk', hLk'⟩ := (isHomogRelativeTo_univ_iff Λ (F.slice 0)).mp hhom
    refine ⟨(mem_HclassParamFn_zero_iff Λ.recip ε _ _).mpr hr1',
      fun k hk1 hkv => (mem_HclassParamFn_zero_iff Λ.recip ε _ _).mpr (hrk' k hk1 hkv),
      fun k hk1 hkv j => (mem_HclassParamFn_zero_iff Λ.recip ε _ _).mpr (hLk' k hk1 hkv j)⟩

end API

end Catlin.C84

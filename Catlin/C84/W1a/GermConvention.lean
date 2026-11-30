import Mathlib
import Catlin.C84.W1a.Conventions

/-!
# Catlin.C84.W1a.GermConvention

Germs versus smooth objects on a fixed open set (blueprint `c84:conv:W1-germs`).

* Functions and vector fields of a boundary system live on a fixed open set `U ⊆ ℂⁿ`, shrunk
  explicitly when needed (`SmoothNear.exists_subset`, `GermConvention.shrink`).
* In the infimum `c*_{μ+1}` defining the commutator multitype, a "germ at `z` of a section of `𝒯`"
  is an unquotiented pair `(nhd, field)` (`GermConvention n U z`) with `nhd ⊆ U` open, `z ∈ nhd`,
  and `ContDiffOn ℝ ∞ field nhd`.
* Pointwise operators (`wirt`, `CVField.apply`, `CVField.applyList`) depend only on the `nhds z`
  germ (`wirt_congr_of_eventuallyEq`, `cvfield_applyList_congr_of_eventuallyEq`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:conv:W1-germs] Unquotiented germ representative of a smooth `(1,0)` vector field at `z`
inside `U`: a pair `(nhd, field)` consisting of an open neighbourhood `nhd ⊆ U` of `z` and a
`(1,0)` vector field `field : VField n` smooth (`C^∞`) on `nhd`. Two pairs are not identified. -/
structure GermConvention (n : ℕ) (U : Set (Cn n)) (z : Cn n) where
  /-- Open neighbourhood `U' ⊆ U` of `z` on which the representative is smooth. -/
  nhd : Set (Cn n)
  /-- The `(1,0)` vector field representative on `nhd`. -/
  field : VField n
  isOpen_nhd : IsOpen nhd
  mem_nhd : z ∈ nhd
  nhd_subset : nhd ⊆ U
  smooth_field : ContDiffOn ℝ ∞ field nhd

namespace GermConvention

/-- View a global smooth `(1,0)` field `L` on an open set `U ∋ z` as a `GermConvention` at `z`. -/
def ofGlobal {U : Set (Cn n)} {z : Cn n} (hU : IsOpen U) (hz : z ∈ U) (L : VField n)
    (hL : ContDiffOn ℝ ∞ L U) : GermConvention n U z where
  nhd := U
  field := L
  isOpen_nhd := hU
  mem_nhd := hz
  nhd_subset := Set.Subset.rfl
  smooth_field := hL

/-- Shrink the domain of a germ representative to `g.nhd ∩ V` for an open neighbourhood `V ∋ z`. -/
def shrink {U : Set (Cn n)} {z : Cn n} (g : GermConvention n U z) {V : Set (Cn n)}
    (hV : IsOpen V) (hzV : z ∈ V) : GermConvention n (U ∩ V) z where
  nhd := g.nhd ∩ V
  field := g.field
  isOpen_nhd := g.isOpen_nhd.inter hV
  mem_nhd := ⟨g.mem_nhd, hzV⟩
  nhd_subset := Set.inter_subset_inter g.nhd_subset Set.Subset.rfl
  smooth_field := g.smooth_field.mono Set.inter_subset_left

/-- Enlarge the ambient open set `U ⊆ U'` of a germ representative. -/
def monoAmbient {U U' : Set (Cn n)} {z : Cn n} (g : GermConvention n U z) (hUU' : U ⊆ U') :
    GermConvention n U' z where
  nhd := g.nhd
  field := g.field
  isOpen_nhd := g.isOpen_nhd
  mem_nhd := g.mem_nhd
  nhd_subset := g.nhd_subset.trans hUU'
  smooth_field := g.smooth_field

theorem smoothNear {U : Set (Cn n)} {z : Cn n} (g : GermConvention n U z) :
    SmoothNear g.field z :=
  ⟨g.nhd, g.isOpen_nhd, g.mem_nhd, g.smooth_field⟩

end GermConvention

section GermLocality

theorem dzDir_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) :
    dzDir v f x = dzDir v g x := by
  simp only [dzDir, h.fderiv_eq]

theorem dzbarDir_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) :
    dzbarDir v f x = dzbarDir v g x := by
  simp only [dzbarDir, h.fderiv_eq]

private theorem iterate_dir_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : (E → ℂ) → E → ℂ}
    (hD : ∀ {f₁ f₂ : E → ℂ} {y : E}, f₁ =ᶠ[nhds y] f₂ → D f₁ y = D f₂ y)
    (k : ℕ) {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) :
    D^[k] f =ᶠ[nhds x] D^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact ih.eventually_nhds.mono fun y hy => hD hy

theorem wirtDir_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) :
    wirtDir e α β f =ᶠ[nhds x] wirtDir e α β g := by
  have fold_eq : ∀ (l : _root_.List (Fin m)) (γ : Fin m → ℕ) (D : E → (E → ℂ) → E → ℂ)
      (_ : ∀ (v : E) {f₁ f₂ : E → ℂ} {y : E}, f₁ =ᶠ[nhds y] f₂ → D v f₁ y = D v f₂ y)
      {f₁ f₂ : E → ℂ}, f₁ =ᶠ[nhds x] f₂ →
      l.foldr (fun j h => (D (e j))^[γ j] h) f₁ =ᶠ[nhds x]
        l.foldr (fun j h => (D (e j))^[γ j] h) f₂ := by
    intro l γ D hD
    induction l with
    | nil => intro _ _ hf; exact hf
    | cons j l ih =>
      intro f₁ f₂ hf
      simp only [_root_.List.foldr_cons]
      exact iterate_dir_eventuallyEq (hD (e j)) (γ j) (ih hf)
  exact fold_eq _ α dzDir (fun v {_ _ _} hy => dzDir_congr_of_eventuallyEq v hy)
    (fold_eq _ β dzbarDir (fun v {_ _ _} hy => dzbarDir_congr_of_eventuallyEq v hy) h)

/-- Multi-index Wirtinger derivatives `D^α D̄^β f(x)` depend only on the germ of `f` at `x`. -/
theorem wirt_congr_of_eventuallyEq (α β : Fin n → ℕ) {f g : Cn n → ℂ} {x : Cn n}
    (h : f =ᶠ[nhds x] g) : wirt α β f x = wirt α β g x :=
  (wirtDir_eventuallyEq (fun j => Cn.e j) α β h).eq_of_nhds

/-- `(Z f)(x)` depends only on the germs of `Z` and `f` at `x`. -/
theorem cvfield_apply_eventuallyEq {Z₁ Z₂ : CVField n} {f₁ f₂ : Cn n → ℂ} {x : Cn n}
    (hZ : Z₁.hol =ᶠ[nhds x] Z₂.hol ∧ Z₁.bar =ᶠ[nhds x] Z₂.bar)
    (hf : f₁ =ᶠ[nhds x] f₂) :
    Z₁.apply f₁ =ᶠ[nhds x] Z₂.apply f₂ := by
  filter_upwards [hZ.1, hZ.2, hf.eventually_nhds] with y hy1 hy2 hyf
  have hdz : ∀ k, dz k f₁ y = dz k f₂ y := dz_congr_of_eventuallyEq hyf
  have hdzb : ∀ k, dzbar k f₁ y = dzbar k f₂ y := dzbar_congr_of_eventuallyEq hyf
  simp only [CVField.apply_def, CVField.coeff, VField.coeff_apply, CVField.coeffBar, hy1, hy2,
    hdz, hdzb]

theorem cvfield_applyList_congr_of_eventuallyEq (Ls : _root_.List (CVField n))
    {f g : Cn n → ℂ} {x : Cn n} (h : f =ᶠ[nhds x] g) :
    CVField.applyList Ls f x = CVField.applyList Ls g x := by
  have key : CVField.applyList Ls f =ᶠ[nhds x] CVField.applyList Ls g := by
    induction Ls with
    | nil => exact h
    | cons L Ls ih =>
      simp only [CVField.applyList_cons]
      exact cvfield_apply_eventuallyEq ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩ ih
  exact key.eq_of_nhds

end GermLocality

end Catlin.C84

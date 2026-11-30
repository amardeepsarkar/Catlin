import Mathlib
import Catlin.Core.VectorField
import Catlin.Core.Poly

/-!
# Catlin.Core.Param

The parameter space `ℂⁿ × ℂᴺ = Cn n × Cn N` for Catlin 1984 §§5–10 (blueprint `c84:conv:W2-weights`,
`c84:def:param-family`, `c84:lem:9.1`). See `Catlin/Core/Basic.lean` for index and smoothness conventions.

* Ambient space: `Cn n × Cn N`, connected to `Cn (n + N)` by the `ℂ`-linear topological isomorphism
  `paramEquiv : (Cn n × Cn N) ≃L[ℂ] Cn (n + N)` and, when `N = 0`, to `Cn n` by
  `paramZeroEquiv : Cn n ≃L[ℂ] Cn n × Cn 0`.
* Direction tuples `ez j = (Cn.e j, 0)` and `etheta l = (0, Cn.e l)` on `Cn n × Cn N`; coordinate
  Wirtinger derivatives `dzParam`, `dzbarParam`, `dtheta`, `dthetabar`; and mixed multi-index
  derivative `wirtParam α β γ δ f = wirtDir ez α β (wirtDir etheta γ δ f)`
  (`∂_z^α ∂_{z̄}^β ∂_θ^γ ∂_{θ̄}^δ f`), together with smoothness (`ContDiffOn.wirtDir`,
  `ContDiffOn.wirtParam`) and commutation (`wirtDir_comm_on`, `wirtParam_comm_on`).
* Slices `paramSlice f θ = fun z => f (z, θ)` for functions, maps, and vector-field families,
  smoothness of slices, agreement of `z`-derivatives with slice derivatives on smooth functions,
  and formal polynomial slices `Poly.slice p θ : Poly (Fin n)` (`Poly.toFn_slice`).
* Parameter reciprocal weight tuple `paramWt μ ε = Sum.elim μ (fun _ => 1 / ε)` and monomial weight
  `wtParam μ ε α β γ δ`, plus `Poly` helpers (`zParam`, `zbarParam`, `theta`, `thetabar`,
  `zcoeffParam`, `zmonoParam`, `IsHolomorphicInZ`, `renameParam`, `Poly.contDiff_toFn`,
  `Poly.contDiff_toFnParam`).
* `N = 0` reductions (`wirtParam_zero_right`, `wtParam_zero_right`, `Poly.equivZero`,
  `Poly.toFnParam_zero_right`, `Poly.isHomog_paramWt_zero_iff`).
* `CVField.ofCoeffs` and `CVField.SmoothNear` convenience helpers (`core-audit.md` §3.1).

Junk values:
* Where `f` is not real-differentiable, `fderiv ℝ f x = 0`, so `dzParam`, `dzbarParam`, `dtheta`,
  `dthetabar` evaluate to `0`. Note that `dzParam j f (z, θ) = dz j (paramSlice f θ) z` requires
  joint real differentiability of `f` at `(z, θ)` (except when `N = 0` or `f` is independent of `θ`,
  where it holds unconditionally).
* For `ε = 0`, `1 / (0 : ℝ) = 0`, so `paramWt μ 0 = Sum.elim μ 0`; blueprint applications always
  have `0 < ε`.
* For `N = 0`, `Cn 0` has a unique point `0`, `Fin 0 → ℕ` has a unique tuple `0`, and `θ`-sums and
  `θ`-derivatives vanish or act as the identity.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Smoothness, congruence, transport, and commutation of directional Wirtinger operators -/

section DirAPI

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- Restrict a complex continuous linear equivalence between arbitrary complex normed spaces to a
real continuous linear equivalence. -/
noncomputable def _root_.ContinuousLinearEquiv.restrictScalarsReal (L : E' ≃L[ℂ] E) : E' ≃L[ℝ] E :=
  { L.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := L.continuous
    continuous_invFun := L.symm.continuous }

@[simp] theorem _root_.ContinuousLinearEquiv.restrictScalarsReal_apply (L : E' ≃L[ℂ] E) (x : E') :
    L.restrictScalarsReal x = L x := rfl

@[simp] theorem _root_.ContinuousLinearEquiv.restrictScalarsReal_symm_apply
    (L : E' ≃L[ℂ] E) (y : E) :
    L.restrictScalarsReal.symm y = L.symm y := rfl

theorem dzDir_congr_of_eventuallyEq {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) (v : E) :
    dzDir v f x = dzDir v g x := by
  simp only [dzDir, h.fderiv_eq]

theorem dzbarDir_congr_of_eventuallyEq {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) (v : E) :
    dzbarDir v f x = dzbarDir v g x := by
  simp only [dzbarDir, h.fderiv_eq]

theorem dzDir_eqOn_of_isOpen {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (h : Set.EqOn f g U)
    (v : E) : Set.EqOn (dzDir v f) (dzDir v g) U := fun _ hx =>
  dzDir_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) v

theorem dzbarDir_eqOn_of_isOpen {U : Set E} (hU : IsOpen U) {f g : E → ℂ} (h : Set.EqOn f g U)
    (v : E) : Set.EqOn (dzbarDir v f) (dzbarDir v g) U := fun _ hx =>
  dzbarDir_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) v

@[simp] theorem dzDir_zero_fn (v : E) : dzDir v (0 : E → ℂ) = 0 := by
  funext x; simp [dzDir]

@[simp] theorem dzbarDir_zero_fn (v : E) : dzbarDir v (0 : E → ℂ) = 0 := by
  funext x; simp [dzbarDir]

/-- If `f` is smooth on the open set `U`, so is `∂_v f`. -/
theorem _root_.ContDiffOn.dzDir {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (v : E) : ContDiffOn ℝ ∞ (dzDir v f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ w : E, ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x w) U := fun w =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dzDir
  exact contDiffOn_const.mul ((h2 _).sub (contDiffOn_const.mul (h2 _)))

/-- If `f` is smooth on the open set `U`, so is `∂̄_v f`. -/
theorem _root_.ContDiffOn.dzbarDir {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (v : E) : ContDiffOn ℝ ∞ (dzbarDir v f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ w : E, ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x w) U := fun w =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dzbarDir
  exact contDiffOn_const.mul ((h2 _).add (contDiffOn_const.mul (h2 _)))

private structure SmoothLocalOp (U : Set E) (T : (E → ℂ) → E → ℂ) : Prop where
  eqOn : ∀ {f g : E → ℂ}, Set.EqOn f g U → Set.EqOn (T f) (T g) U
  smooth : ∀ {f : E → ℂ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (T f) U

private theorem SmoothLocalOp.id (U : Set E) : SmoothLocalOp U (fun f => f) :=
  ⟨fun h => h, fun h => h⟩

private theorem SmoothLocalOp.comp {U : Set E} {T S : (E → ℂ) → E → ℂ}
    (hT : SmoothLocalOp U T) (hS : SmoothLocalOp U S) :
    SmoothLocalOp U (fun f => T (S f)) :=
  ⟨fun h => hT.eqOn (hS.eqOn h), fun h => hT.smooth (hS.smooth h)⟩

private theorem SmoothLocalOp.iterate {U : Set E} {T : (E → ℂ) → E → ℂ}
    (hT : SmoothLocalOp U T) (k : ℕ) : SmoothLocalOp U (T^[k]) := by
  induction k with
  | zero => exact SmoothLocalOp.id U
  | succ k ih =>
    have heq : (T^[k + 1]) = fun f => T (T^[k] f) := funext fun f => Function.iterate_succ_apply' T k f
    rw [heq]
    exact hT.comp ih

private theorem SmoothLocalOp.foldr {m : ℕ} {U : Set E} {D : E → (E → ℂ) → E → ℂ}
    (hD : ∀ v, SmoothLocalOp U (D v)) (e : Fin m → E) (α : Fin m → ℕ) (l : List (Fin m)) :
    SmoothLocalOp U (fun f => l.foldr (fun j h => (D (e j))^[α j] h) f) := by
  induction l with
  | nil => exact SmoothLocalOp.id U
  | cons j l ih => exact ((hD (e j)).iterate (α j)).comp ih

private theorem SmoothLocalOp.dzDir {U : Set E} (hU : IsOpen U) (v : E) :
    SmoothLocalOp U (Catlin.dzDir v) :=
  ⟨fun h => dzDir_eqOn_of_isOpen hU h v, fun h => h.dzDir hU v⟩

private theorem SmoothLocalOp.dzbarDir {U : Set E} (hU : IsOpen U) (v : E) :
    SmoothLocalOp U (Catlin.dzbarDir v) :=
  ⟨fun h => dzbarDir_eqOn_of_isOpen hU h v, fun h => h.dzbarDir hU v⟩

private theorem SmoothLocalOp.wirtDir {m : ℕ} {U : Set E} (hU : IsOpen U) (e : Fin m → E)
    (α β : Fin m → ℕ) : SmoothLocalOp U (Catlin.wirtDir e α β) :=
  (SmoothLocalOp.foldr (SmoothLocalOp.dzDir hU) e α _).comp
    (SmoothLocalOp.foldr (SmoothLocalOp.dzbarDir hU) e β _)

theorem wirtDir_eqOn_of_isOpen {m : ℕ} {U : Set E} (hU : IsOpen U) (e : Fin m → E)
    (α β : Fin m → ℕ) {f g : E → ℂ} (h : Set.EqOn f g U) :
    Set.EqOn (wirtDir e α β f) (wirtDir e α β g) U :=
  (SmoothLocalOp.wirtDir hU e α β).eqOn h

theorem wirtDir_congr_of_eventuallyEq {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ)
    {f g : E → ℂ} {x : E} (h : f =ᶠ[nhds x] g) :
    wirtDir e α β f x = wirtDir e α β g x := by
  obtain ⟨U, hfg, hU, hx⟩ := mem_nhds_iff.mp h
  exact wirtDir_eqOn_of_isOpen hU e α β hfg hx

/-- If `f` is smooth on the open set `U`, so is `wirtDir e α β f`. -/
theorem _root_.ContDiffOn.wirtDir {m : ℕ} {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (e : Fin m → E) (α β : Fin m → ℕ) :
    ContDiffOn ℝ ∞ (wirtDir e α β f) U :=
  (SmoothLocalOp.wirtDir hU e α β).smooth hf

/-- If `f` is smooth on the open set `U ⊆ ℂⁿ`, so is `wirt α β f`. -/
theorem _root_.ContDiffOn.wirt {n : ℕ} {f : Cn n → ℂ} {U : Set (Cn n)} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (α β : Fin n → ℕ) : ContDiffOn ℝ ∞ (wirt α β f) U :=
  hf.wirtDir hU _ α β

theorem SmoothNear.dzDir {f : E → ℂ} {x : E} (hf : SmoothNear f x) (v : E) :
    SmoothNear (Catlin.dzDir v f) x := by
  obtain ⟨U, hU, hx, h⟩ := hf
  exact ⟨U, hU, hx, h.dzDir hU v⟩

theorem SmoothNear.dzbarDir {f : E → ℂ} {x : E} (hf : SmoothNear f x) (v : E) :
    SmoothNear (Catlin.dzbarDir v f) x := by
  obtain ⟨U, hU, hx, h⟩ := hf
  exact ⟨U, hU, hx, h.dzbarDir hU v⟩

theorem SmoothNear.wirtDir {m : ℕ} {f : E → ℂ} {x : E} (hf : SmoothNear f x) (e : Fin m → E)
    (α β : Fin m → ℕ) : SmoothNear (Catlin.wirtDir e α β f) x := by
  obtain ⟨U, hU, hx, h⟩ := hf
  exact ⟨U, hU, hx, h.wirtDir hU e α β⟩

theorem SmoothNear.wirt {n : ℕ} {f : Cn n → ℂ} {x : Cn n} (hf : SmoothNear f x)
    (α β : Fin n → ℕ) : SmoothNear (Catlin.wirt α β f) x :=
  hf.wirtDir _ α β

/-- Symmetry of second directional real Fréchet derivatives on an open set where `f` is smooth. -/
private theorem fderiv_dir_comm_on {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (v w : E) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : ∀ u : E, fderiv ℝ (fun y => fderiv ℝ f y u) x =
      (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) x) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hev w, hev v]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  exact hsymm.eq v w

/-- `∂_v` and `∂_w` commute on open sets where `f` is smooth. -/
theorem dzDir_comm_on {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (v w : E) : Set.EqOn (dzDir v (dzDir w f)) (dzDir w (dzDir v f)) U := by
  intro x hx
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd : ∀ u : E, DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x := fun u =>
    ((h1.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hlin : ∀ z u : E, fderiv ℝ (dzDir z f) x u =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y z) x u -
        Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • z)) x u) := by
    intro z u
    have hsub : HasFDerivAt (dzDir z f)
        ((1 / 2 : ℂ) • (fderiv ℝ (fun y => fderiv ℝ f y z) x -
          Complex.I • fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • z)) x)) x :=
      (((hd z).hasFDerivAt.sub ((hd (Complex.I • z)).hasFDerivAt.const_mul Complex.I)).const_mul
        (1 / 2 : ℂ))
    rw [hsub.fderiv]
    simp
  simp only [dzDir, hlin w, hlin v, fderiv_dir_comm_on hf hU v w hx,
    fderiv_dir_comm_on hf hU v (Complex.I • w) hx,
    fderiv_dir_comm_on hf hU (Complex.I • v) w hx,
    fderiv_dir_comm_on hf hU (Complex.I • v) (Complex.I • w) hx]
  ring

/-- `∂̄_v` and `∂̄_w` commute on open sets where `f` is smooth. -/
theorem dzbarDir_comm_on {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (v w : E) : Set.EqOn (dzbarDir v (dzbarDir w f)) (dzbarDir w (dzbarDir v f)) U := by
  intro x hx
  have hconj : ContDiffOn ℝ ∞ (fun y => conj (f y)) U :=
    Complex.conjCLE.contDiff.comp_contDiffOn hf
  have h1 := dzDir_comm_on hconj hU v w hx
  have hL : conj (dzbarDir v (dzbarDir w f) x) =
      dzDir v (dzDir w (fun y => conj (f y))) x := by
    rw [conj_dzbarDir]
    congr 1
    funext y
    exact conj_dzbarDir w f y
  have hR : conj (dzbarDir w (dzbarDir v f) x) =
      dzDir w (dzDir v (fun y => conj (f y))) x := by
    rw [conj_dzbarDir]
    congr 1
    funext y
    exact conj_dzbarDir v f y
  exact (starRingEnd ℂ).injective (by rw [hL, hR, h1])

/-- `∂_v` and `∂̄_w` commute on open sets where `f` is smooth. -/
theorem dzDir_dzbarDir_comm_on {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (v w : E) : Set.EqOn (dzDir v (dzbarDir w f)) (dzbarDir w (dzDir v f)) U := by
  intro x hx
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd : ∀ u : E, DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x := fun u =>
    ((h1.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hL : ∀ u : E, fderiv ℝ (dzbarDir w f) x u =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y w) x u +
        Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • w)) x u) := by
    intro u
    have hadd : HasFDerivAt (dzbarDir w f)
        ((1 / 2 : ℂ) • (fderiv ℝ (fun y => fderiv ℝ f y w) x +
          Complex.I • fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • w)) x)) x :=
      (((hd w).hasFDerivAt.add ((hd (Complex.I • w)).hasFDerivAt.const_mul Complex.I)).const_mul
        (1 / 2 : ℂ))
    rw [hadd.fderiv]
    simp
    ring
  have hR : ∀ u : E, fderiv ℝ (dzDir v f) x u =
      (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y v) x u -
        Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) x u) := by
    intro u
    have hsub : HasFDerivAt (dzDir v f)
        ((1 / 2 : ℂ) • (fderiv ℝ (fun y => fderiv ℝ f y v) x -
          Complex.I • fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) x)) x :=
      (((hd v).hasFDerivAt.sub ((hd (Complex.I • v)).hasFDerivAt.const_mul Complex.I)).const_mul
        (1 / 2 : ℂ))
    rw [hsub.fderiv]
    simp
  simp only [dzDir, dzbarDir, hL, hR, fderiv_dir_comm_on hf hU v w hx,
    fderiv_dir_comm_on hf hU v (Complex.I • w) hx,
    fderiv_dir_comm_on hf hU (Complex.I • v) w hx,
    fderiv_dir_comm_on hf hU (Complex.I • v) (Complex.I • w) hx]
  ring

private structure OpComm (U : Set E) (T S : (E → ℂ) → E → ℂ) : Prop where
  comm : ∀ {f : E → ℂ}, ContDiffOn ℝ ∞ f U → Set.EqOn (T (S f)) (S (T f)) U

private theorem OpComm.symm {U : Set E} {T S : (E → ℂ) → E → ℂ} (h : OpComm U T S) :
    OpComm U S T := ⟨fun hf => (h.comm hf).symm⟩

private theorem OpComm.id_right (U : Set E) (T : (E → ℂ) → E → ℂ) : OpComm U T (fun f => f) :=
  ⟨fun _ => Set.eqOn_refl _ _⟩

private theorem OpComm.comp_right {U : Set E} {T S₁ S₂ : (E → ℂ) → E → ℂ}
    (hS₁ : SmoothLocalOp U S₁) (hS₂ : SmoothLocalOp U S₂)
    (h₁ : OpComm U T S₁) (h₂ : OpComm U T S₂) :
    OpComm U T (fun f => S₁ (S₂ f)) :=
  ⟨fun hf => (h₁.comm (hS₂.smooth hf)).trans (hS₁.eqOn (h₂.comm hf))⟩

private theorem OpComm.iterate_right {U : Set E} {T S : (E → ℂ) → E → ℂ}
    (hS : SmoothLocalOp U S) (h : OpComm U T S) (k : ℕ) : OpComm U T (S^[k]) := by
  induction k with
  | zero => exact OpComm.id_right U T
  | succ k ih =>
    have heq : (S^[k + 1]) = fun f => S (S^[k] f) := funext fun f => Function.iterate_succ_apply' S k f
    rw [heq]
    exact OpComm.comp_right hS (hS.iterate k) h ih

private theorem OpComm.foldr_right {m : ℕ} {U : Set E} {T : (E → ℂ) → E → ℂ}
    {D : E → (E → ℂ) → E → ℂ} (hD : ∀ v, SmoothLocalOp U (D v))
    (h : ∀ v, OpComm U T (D v)) (e : Fin m → E) (α : Fin m → ℕ) (l : List (Fin m)) :
    OpComm U T (fun f => l.foldr (fun j g => (D (e j))^[α j] g) f) := by
  induction l with
  | nil => exact OpComm.id_right U T
  | cons j l ih =>
    exact OpComm.comp_right ((hD (e j)).iterate (α j)) (SmoothLocalOp.foldr hD e α l)
      (OpComm.iterate_right (hD (e j)) (h (e j)) (α j)) ih

private theorem OpComm.wirtDir_right {m : ℕ} {U : Set E} (hU : IsOpen U) {T : (E → ℂ) → E → ℂ}
    (hdz : ∀ v, OpComm U T (dzDir v)) (hdzbar : ∀ v, OpComm U T (dzbarDir v))
    (e : Fin m → E) (α β : Fin m → ℕ) : OpComm U T (wirtDir e α β) := by
  unfold wirtDir
  exact OpComm.comp_right
    (SmoothLocalOp.foldr (SmoothLocalOp.dzDir hU) e α _)
    (SmoothLocalOp.foldr (SmoothLocalOp.dzbarDir hU) e β _)
    (OpComm.foldr_right (SmoothLocalOp.dzDir hU) hdz e α _)
    (OpComm.foldr_right (SmoothLocalOp.dzbarDir hU) hdzbar e β _)

/-- Any two directional multi-index Wirtinger operators `wirtDir e₁ α β` and `wirtDir e₂ γ δ`
commute on open sets where `f` is smooth. -/
theorem wirtDir_comm_on {m₁ m₂ : ℕ} {f : E → ℂ} {U : Set E} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (e₁ : Fin m₁ → E) (α β : Fin m₁ → ℕ)
    (e₂ : Fin m₂ → E) (γ δ : Fin m₂ → ℕ) :
    Set.EqOn (wirtDir e₁ α β (wirtDir e₂ γ δ f)) (wirtDir e₂ γ δ (wirtDir e₁ α β f)) U := by
  have hdz : ∀ v, OpComm U (dzDir v) (wirtDir e₂ γ δ) := fun v =>
    OpComm.wirtDir_right hU (fun w => ⟨fun hg => dzDir_comm_on hg hU v w⟩)
      (fun w => ⟨fun hg => dzDir_dzbarDir_comm_on hg hU v w⟩) e₂ γ δ
  have hdzbar : ∀ v, OpComm U (dzbarDir v) (wirtDir e₂ γ δ) := fun v =>
    OpComm.wirtDir_right hU (fun w => ⟨fun hg => (dzDir_dzbarDir_comm_on hg hU w v).symm⟩)
      (fun w => ⟨fun hg => dzbarDir_comm_on hg hU v w⟩) e₂ γ δ
  exact (OpComm.wirtDir_right hU (fun v => (hdz v).symm) (fun v => (hdzbar v).symm)
    e₁ α β).symm.comm hf

/-- Transport of `dzDir` along a complex continuous linear equivalence `L : E' ≃L[ℂ] E`
(no differentiability hypothesis needed). -/
theorem dzDir_comp_cle (L : E' ≃L[ℂ] E) (u : E') (f : E → ℂ) (x : E') :
    dzDir u (f ∘ L) x = dzDir (L u) f (L x) := by
  have hfderiv : ∀ w : E', fderiv ℝ (f ∘ L) x w = fderiv ℝ f (L x) (L w) := fun w => by
    have h := L.restrictScalarsReal.comp_right_fderiv (f := f) (x := x)
    exact DFunLike.congr_fun h w
  simp only [dzDir, hfderiv, L.map_smul]

/-- Transport of `dzbarDir` along a complex continuous linear equivalence `L : E' ≃L[ℂ] E`
(no differentiability hypothesis needed). -/
theorem dzbarDir_comp_cle (L : E' ≃L[ℂ] E) (u : E') (f : E → ℂ) (x : E') :
    dzbarDir u (f ∘ L) x = dzbarDir (L u) f (L x) := by
  have hfderiv : ∀ w : E', fderiv ℝ (f ∘ L) x w = fderiv ℝ f (L x) (L w) := fun w => by
    have h := L.restrictScalarsReal.comp_right_fderiv (f := f) (x := x)
    exact DFunLike.congr_fun h w
  simp only [dzbarDir, hfderiv, L.map_smul]

private theorem iterate_comp_cle {D' : (E' → ℂ) → E' → ℂ} {D : (E → ℂ) → E → ℂ}
    (L : E' ≃L[ℂ] E) (hD : ∀ g : E → ℂ, D' (g ∘ L) = D g ∘ L) (k : ℕ) (f : E → ℂ) :
    (D'^[k]) (f ∘ L) = (D^[k] f) ∘ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD]

private theorem foldr_comp_cle {m : ℕ} {D' : E' → (E' → ℂ) → E' → ℂ}
    {D : E → (E → ℂ) → E → ℂ} (L : E' ≃L[ℂ] E)
    (hD : ∀ (u : E') (g : E → ℂ), D' u (g ∘ L) = D (L u) g ∘ L)
    (e : Fin m → E') (α : Fin m → ℕ) (l : List (Fin m)) (f : E → ℂ) :
    l.foldr (fun j h => (D' (e j))^[α j] h) (f ∘ L) =
      (l.foldr (fun j h => (D (L (e j)))^[α j] h) f) ∘ L := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih]
    exact iterate_comp_cle L (hD (e j)) (α j) _

/-- Transport of `wirtDir` along a complex continuous linear equivalence `L : E' ≃L[ℂ] E`
(no differentiability hypothesis needed). -/
theorem wirtDir_comp_cle {m : ℕ} (L : E' ≃L[ℂ] E) (e : Fin m → E') (α β : Fin m → ℕ)
    (f : E → ℂ) : wirtDir e α β (f ∘ L) = wirtDir (L ∘ e) α β f ∘ L := by
  unfold wirtDir
  rw [foldr_comp_cle (D' := dzbarDir) (D := dzbarDir) L
    (fun u g => funext fun x => dzbarDir_comp_cle L u g x) e β]
  exact foldr_comp_cle (D' := dzDir) (D := dzDir) L
    (fun u g => funext fun x => dzDir_comp_cle L u g x) e α _ _

end DirAPI

/-! ### Ambient isomorphisms for `ℂⁿ × ℂᴺ` and `N = 0` -/

section Ambient

variable {n N : ℕ}

instance Cn.instUniqueZero : Unique (Cn 0) where
  default := 0
  uniq _ := Cn.ext fun j => Fin.elim0 j

theorem Cn.eq_zero_of_zero (z : Cn 0) : z = 0 := Subsingleton.elim z 0

/-- The `ℂ`-linear topological isomorphism `(ℂⁿ × ℂᴺ) ≃L[ℂ] ℂⁿ⁺ᴺ` concatenating `(z, θ)` via
`finSumFinEquiv`. -/
noncomputable def paramEquiv : (Cn n × Cn N) ≃L[ℂ] Cn (n + N) where
  toFun x := Cn.mk fun k => Sum.elim (fun j => x.1 j) (fun l => x.2 l) (finSumFinEquiv.symm k)
  invFun y := (Cn.mk fun j => y (Fin.castAdd N j), Cn.mk fun l => y (Fin.natAdd n l))
  map_add' x y := Cn.ext fun k => by rcases h : finSumFinEquiv.symm k with j | l <;> simp [h]
  map_smul' c x := Cn.ext fun k => by rcases h : finSumFinEquiv.symm k with j | l <;> simp [h]
  left_inv x := by
    ext j
    · change Sum.elim (fun i => x.1 i) (fun l => x.2 l)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = x.1 j
      simp
    · change Sum.elim (fun i => x.1 i) (fun l => x.2 l)
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = x.2 j
      simp
  right_inv y := Cn.ext fun k => by
    have hk := finSumFinEquiv.apply_symm_apply k
    change Sum.elim (fun j => y (Fin.castAdd N j))
      (fun l => y (Fin.natAdd n l)) (finSumFinEquiv.symm k) = y k
    rcases h : finSumFinEquiv.symm k with j | l
    · rw [h] at hk; simp [← hk]
    · rw [h] at hk; simp [← hk]
  continuous_toFun := by
    have heq : (fun x : Cn n × Cn N =>
        Cn.mk fun k => Sum.elim (fun j => x.1 j) (fun l => x.2 l) (finSumFinEquiv.symm k)) =
        fun x => ∑ k : Fin (n + N),
          (Sum.elim (fun j => x.1 j) (fun l => x.2 l) (finSumFinEquiv.symm k)) • Cn.e k :=
      funext fun _ => Cn.eq_sum_smul_e _
    rw [heq]
    refine continuous_finsetSum _ fun k _ => ?_
    have hc : Continuous fun x : Cn n × Cn N =>
        Sum.elim (fun j => x.1 j) (fun l => x.2 l) (finSumFinEquiv.symm k) := by
      rcases h : finSumFinEquiv.symm k with j | l
      · simp only [Sum.elim_inl]
        exact (EuclideanSpace.proj j).continuous.comp continuous_fst
      · simp only [Sum.elim_inr]
        exact (EuclideanSpace.proj l).continuous.comp continuous_snd
    exact hc.smul continuous_const
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · have heq : (fun y : Cn (n + N) => Cn.mk fun j => y (Fin.castAdd N j)) =
          fun y => ∑ j : Fin n, y (Fin.castAdd N j) • Cn.e j :=
        funext fun _ => Cn.eq_sum_smul_e _
      rw [heq]
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((EuclideanSpace.proj (Fin.castAdd N j)).continuous).smul continuous_const
    · have heq : (fun y : Cn (n + N) => Cn.mk fun l => y (Fin.natAdd n l)) =
          fun y => ∑ l : Fin N, y (Fin.natAdd n l) • Cn.e l :=
        funext fun _ => Cn.eq_sum_smul_e _
      rw [heq]
      refine continuous_finsetSum _ fun l _ => ?_
      exact ((EuclideanSpace.proj (Fin.natAdd n l)).continuous).smul continuous_const

@[simp] theorem paramEquiv_apply_castAdd (x : Cn n × Cn N) (j : Fin n) :
    paramEquiv x (Fin.castAdd N j) = x.1 j := by
  change Sum.elim (fun i => x.1 i) (fun l => x.2 l)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = x.1 j
  simp

@[simp] theorem paramEquiv_apply_natAdd (x : Cn n × Cn N) (l : Fin N) :
    paramEquiv x (Fin.natAdd n l) = x.2 l := by
  change Sum.elim (fun i => x.1 i) (fun m => x.2 m)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr l))) = x.2 l
  simp

@[simp] theorem paramEquiv_symm_fst (y : Cn (n + N)) (j : Fin n) :
    (paramEquiv.symm y).1 j = y (Fin.castAdd N j) := rfl

@[simp] theorem paramEquiv_symm_snd (y : Cn (n + N)) (l : Fin N) :
    (paramEquiv.symm y).2 l = y (Fin.natAdd n l) := rfl

/-- The `ℂ`-linear topological isomorphism `ℂⁿ ≃L[ℂ] (ℂⁿ × ℂ⁰)` sending `z ↦ (z, 0)`. -/
noncomputable def paramZeroEquiv : Cn n ≃L[ℂ] (Cn n × Cn 0) where
  toFun z := (z, 0)
  invFun x := x.1
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim 0 x.2)
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

@[simp] theorem paramZeroEquiv_apply (z : Cn n) : paramZeroEquiv z = (z, (0 : Cn 0)) := rfl

@[simp] theorem paramZeroEquiv_symm_apply (x : Cn n × Cn 0) : paramZeroEquiv.symm x = x.1 := rfl

end Ambient

/-! ### Direction tuples and mixed Wirtinger derivatives on `ℂⁿ × ℂᴺ` -/

section ParamWirtinger

variable {n N : ℕ}

/-- The `j`-th `z`-direction `(e_j, 0)` in `ℂⁿ × ℂᴺ` (`core.md` §3.8). -/
noncomputable def ez (j : Fin n) : Cn n × Cn N := (Cn.e j, 0)

/-- The `l`-th `θ`-direction `(0, e_l)` in `ℂⁿ × ℂᴺ` (`core.md` §3.8). -/
noncomputable def etheta (l : Fin N) : Cn n × Cn N := (0, Cn.e l)

theorem ez_def (j : Fin n) : (ez j : Cn n × Cn N) = (Cn.e j, 0) := rfl

theorem etheta_def (l : Fin N) : (etheta l : Cn n × Cn N) = (0, Cn.e l) := rfl

@[simp] theorem paramEquiv_ez (j : Fin n) :
    paramEquiv (ez j : Cn n × Cn N) = Cn.e (Fin.castAdd N j) := by
  apply Cn.ext
  intro k
  have hk := finSumFinEquiv.apply_symm_apply k
  rcases h : finSumFinEquiv.symm k with i | l
  · rw [← hk, h, finSumFinEquiv_apply_left, paramEquiv_apply_castAdd, ez_def]
    simp
  · rw [← hk, h, finSumFinEquiv_apply_right, paramEquiv_apply_natAdd, ez_def]
    have hne : Fin.natAdd n l ≠ Fin.castAdd N j := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    simp [hne]

@[simp] theorem paramEquiv_etheta (l : Fin N) :
    paramEquiv (etheta l : Cn n × Cn N) = Cn.e (Fin.natAdd n l) := by
  apply Cn.ext
  intro k
  have hk := finSumFinEquiv.apply_symm_apply k
  rcases h : finSumFinEquiv.symm k with j | m
  · rw [← hk, h, finSumFinEquiv_apply_left, paramEquiv_apply_castAdd, etheta_def]
    have hne : Fin.castAdd N j ≠ Fin.natAdd n l := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    simp [hne]
  · rw [← hk, h, finSumFinEquiv_apply_right, paramEquiv_apply_natAdd, etheta_def]
    simp

@[simp] theorem paramZeroEquiv_e (j : Fin n) : paramZeroEquiv (Cn.e j) = (ez j : Cn n × Cn 0) := rfl

/-- Coordinate Wirtinger derivative `∂f/∂z_j` on `ℂⁿ × ℂᴺ`. -/
noncomputable def dzParam (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) : ℂ :=
  dzDir (ez j) f x

/-- Coordinate Wirtinger derivative `∂f/∂z̄_j` on `ℂⁿ × ℂᴺ`. -/
noncomputable def dzbarParam (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) : ℂ :=
  dzbarDir (ez j) f x

/-- Coordinate Wirtinger derivative `∂f/∂θ_l` on `ℂⁿ × ℂᴺ`. -/
noncomputable def dtheta (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) : ℂ :=
  dzDir (etheta l) f x

/-- Coordinate Wirtinger derivative `∂f/∂θ̄_l` on `ℂⁿ × ℂᴺ`. -/
noncomputable def dthetabar (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) : ℂ :=
  dzbarDir (etheta l) f x

/-- Mixed multi-index Wirtinger derivative `∂_z^α ∂_{z̄}^β ∂_θ^γ ∂_{θ̄}^δ f` on `ℂⁿ × ℂᴺ`
(blueprint `c84:def:param-family` (b), `core.md` §3.8), defined as two nested `wirtDir`. -/
noncomputable def wirtParam (α β : Fin n → ℕ) (γ δ : Fin N → ℕ)
    (f : Cn n × Cn N → ℂ) : Cn n × Cn N → ℂ :=
  wirtDir ez α β (wirtDir etheta γ δ f)

theorem wirtParam_def (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) (f : Cn n × Cn N → ℂ) :
    wirtParam α β γ δ f = wirtDir ez α β (wirtDir etheta γ δ f) := rfl

@[simp] theorem wirtParam_zero (f : Cn n × Cn N → ℂ) : wirtParam 0 0 0 0 f = f := by
  simp [wirtParam]

@[simp] theorem wirtParam_theta_zero (α β : Fin n → ℕ) (f : Cn n × Cn N → ℂ) :
    wirtParam α β 0 0 f = wirtDir ez α β f := by
  simp [wirtParam]

@[simp] theorem wirtParam_z_zero (γ δ : Fin N → ℕ) (f : Cn n × Cn N → ℂ) :
    wirtParam 0 0 γ δ f = wirtDir etheta γ δ f := by
  simp [wirtParam]

theorem _root_.ContDiffOn.wirtParam {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    ContDiffOn ℝ ∞ (wirtParam α β γ δ f) U :=
  (hf.wirtDir hU etheta γ δ).wirtDir hU ez α β

theorem SmoothNear.wirtParam {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : SmoothNear f x) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    SmoothNear (Catlin.wirtParam α β γ δ f) x :=
  (hf.wirtDir etheta γ δ).wirtDir ez α β

theorem wirtParam_eqOn_of_isOpen {U : Set (Cn n × Cn N)} (hU : IsOpen U)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) {f g : Cn n × Cn N → ℂ} (h : Set.EqOn f g U) :
    Set.EqOn (wirtParam α β γ δ f) (wirtParam α β γ δ g) U :=
  wirtDir_eqOn_of_isOpen hU ez α β (wirtDir_eqOn_of_isOpen hU etheta γ δ h)

theorem wirtParam_congr_of_eventuallyEq (α β : Fin n → ℕ) (γ δ : Fin N → ℕ)
    {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N} (h : f =ᶠ[nhds x] g) :
    wirtParam α β γ δ f x = wirtParam α β γ δ g x := by
  obtain ⟨U, hfg, hU, hx⟩ := mem_nhds_iff.mp h
  exact wirtParam_eqOn_of_isOpen hU α β γ δ hfg hx

/-- On open sets where `f` is smooth, the `z`-derivatives and `θ`-derivatives in `wirtParam`
commute. -/
theorem wirtParam_comm_on {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Set.EqOn (wirtDir ez α β (wirtDir etheta γ δ f))
      (wirtDir etheta γ δ (wirtDir ez α β f)) U :=
  wirtDir_comm_on hf hU ez α β etheta γ δ

theorem SmoothNear.wirtParam_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : SmoothNear f x) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Catlin.wirtDir ez α β (Catlin.wirtDir etheta γ δ f) x =
      Catlin.wirtDir etheta γ δ (Catlin.wirtDir ez α β f) x := by
  obtain ⟨U, hU, hx, h⟩ := hf
  exact wirtParam_comm_on h hU α β γ δ hx

/-- Bridge from `dzParam` on `ℂⁿ × ℂᴺ` to `dz` on `ℂⁿ⁺ᴺ`. -/
theorem dzParam_eq_dz_paramEquiv (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dzParam j f x = dz (Fin.castAdd N j) (f ∘ paramEquiv.symm) (paramEquiv x) := by
  have h := dzDir_comp_cle paramEquiv (ez j) (f ∘ paramEquiv.symm) x
  have hcomp : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
  rw [hcomp, paramEquiv_ez] at h
  exact h

/-- Bridge from `dzbarParam` on `ℂⁿ × ℂᴺ` to `dzbar` on `ℂⁿ⁺ᴺ`. -/
theorem dzbarParam_eq_dzbar_paramEquiv (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dzbarParam j f x = dzbar (Fin.castAdd N j) (f ∘ paramEquiv.symm) (paramEquiv x) := by
  have h := dzbarDir_comp_cle paramEquiv (ez j) (f ∘ paramEquiv.symm) x
  have hcomp : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
  rw [hcomp, paramEquiv_ez] at h
  exact h

/-- Bridge from `dtheta` on `ℂⁿ × ℂᴺ` to `dz` on `ℂⁿ⁺ᴺ`. -/
theorem dtheta_eq_dz_paramEquiv (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dtheta l f x = dz (Fin.natAdd n l) (f ∘ paramEquiv.symm) (paramEquiv x) := by
  have h := dzDir_comp_cle paramEquiv (etheta l) (f ∘ paramEquiv.symm) x
  have hcomp : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
  rw [hcomp, paramEquiv_etheta] at h
  exact h

/-- Bridge from `dthetabar` on `ℂⁿ × ℂᴺ` to `dzbar` on `ℂⁿ⁺ᴺ`. -/
theorem dthetabar_eq_dzbar_paramEquiv (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dthetabar l f x = dzbar (Fin.natAdd n l) (f ∘ paramEquiv.symm) (paramEquiv x) := by
  have h := dzbarDir_comp_cle paramEquiv (etheta l) (f ∘ paramEquiv.symm) x
  have hcomp : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
  rw [hcomp, paramEquiv_etheta] at h
  exact h

end ParamWirtinger

/-! ### Slices `z ↦ f (z, θ)` and dummy parameters -/

section Slices

variable {n N : ℕ}

/-- The slice `z ↦ f (z, θ)` of a parameter family `f : ℂⁿ × ℂᴺ → α` at `θ ∈ ℂᴺ`
(`c84:def:param-family` (c), (e), `core.md` §3.8). Reducible so that `paramSlice f θ` and
`fun z => f (z, θ)` are definitionally interchangeable; for `L : Cn n × Cn N → Cn n` its slice
`paramSlice L θ` has type `VField n`. -/
abbrev paramSlice {α : Type*} (f : Cn n × Cn N → α) (θ : Cn N) : Cn n → α :=
  fun z => f (z, θ)

@[simp] theorem paramSlice_apply {α : Type*} (f : Cn n × Cn N → α) (θ : Cn N) (z : Cn n) :
    paramSlice f θ z = f (z, θ) := rfl

@[simp] theorem paramSlice_cplx (r : Cn n × Cn N → ℝ) (θ : Cn N) :
    paramSlice (cplx r) θ = cplx (paramSlice r θ) := rfl

theorem _root_.IsOpen.paramSlice {U : Set (Cn n × Cn N)} (hU : IsOpen U) (θ : Cn N) :
    IsOpen {z : Cn n | (z, θ) ∈ U} :=
  hU.preimage (continuous_id.prodMk continuous_const)

theorem _root_.ContDiff.paramSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n × Cn N → F} {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) (θ : Cn N) :
    ContDiff ℝ k (paramSlice f θ) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

theorem _root_.ContDiffOn.paramSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n × Cn N → F} {U : Set (Cn n × Cn N)} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f U) (θ : Cn N) :
    ContDiffOn ℝ k (paramSlice f θ) {z : Cn n | (z, θ) ∈ U} :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz

theorem SmoothNear.paramSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n × Cn N → F} {z : Cn n} {θ : Cn N} (hf : SmoothNear f (z, θ)) :
    SmoothNear (Catlin.paramSlice f θ) z := by
  obtain ⟨U, hU, hzθ, h⟩ := hf
  exact ⟨{w | (w, θ) ∈ U}, hU.paramSlice θ, hzθ, h.paramSlice θ⟩

/-- When `f` is real-differentiable at `(z, θ)`, `∂f/∂z_j` at `(z, θ)` equals `∂/∂z_j` of the
slice `f(·, θ)` at `z`. -/
theorem dzParam_eq_dz_slice {f : Cn n × Cn N → ℂ} {z : Cn n} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (z, θ)) (j : Fin n) :
    dzParam j f (z, θ) = dz j (paramSlice f θ) z := by
  have hmk : HasFDerivAt (fun z' : Cn n => (z', θ))
      (ContinuousLinearMap.inl ℝ (Cn n) (Cn N)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)
  have hcomp : ∀ v : Cn n, fderiv ℝ (paramSlice f θ) z v = fderiv ℝ f (z, θ) (v, 0) := by
    intro v
    have hfd : HasFDerivAt (paramSlice f θ)
        ((fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inl ℝ (Cn n) (Cn N))) z :=
      hf.hasFDerivAt.comp z hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dzParam, dz, dzDir, ez_def, ← hcomp]
  have hI : (Complex.I • Cn.e j, (0 : Cn N)) = Complex.I • (Cn.e j, (0 : Cn N)) := by simp
  rw [hcomp (Complex.I • Cn.e j), hI]

/-- When `f` is real-differentiable at `(z, θ)`, `∂f/∂z̄_j` at `(z, θ)` equals `∂/∂z̄_j` of the
slice `f(·, θ)` at `z`. -/
theorem dzbarParam_eq_dzbar_slice {f : Cn n × Cn N → ℂ} {z : Cn n} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (z, θ)) (j : Fin n) :
    dzbarParam j f (z, θ) = dzbar j (paramSlice f θ) z := by
  have hmk : HasFDerivAt (fun z' : Cn n => (z', θ))
      (ContinuousLinearMap.inl ℝ (Cn n) (Cn N)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)
  have hcomp : ∀ v : Cn n, fderiv ℝ (paramSlice f θ) z v = fderiv ℝ f (z, θ) (v, 0) := by
    intro v
    have hfd : HasFDerivAt (paramSlice f θ)
        ((fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inl ℝ (Cn n) (Cn N))) z :=
      hf.hasFDerivAt.comp z hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dzbarParam, dzbar, dzbarDir, ez_def, ← hcomp]
  have hI : (Complex.I • Cn.e j, (0 : Cn N)) = Complex.I • (Cn.e j, (0 : Cn N)) := by simp
  rw [hcomp (Complex.I • Cn.e j), hI]

private theorem iterate_slice_eqOn {U : Set (Cn n × Cn N)} (hU : IsOpen U) (θ : Cn N)
    {DParam : (Cn n × Cn N → ℂ) → Cn n × Cn N → ℂ} {D : (Cn n → ℂ) → Cn n → ℂ}
    (hDParam : SmoothLocalOp U DParam)
    (hD : SmoothLocalOp {z : Cn n | (z, θ) ∈ U} D)
    (hstep : ∀ {g : Cn n × Cn N → ℂ}, ContDiffOn ℝ ∞ g U →
      Set.EqOn (paramSlice (DParam g) θ) (D (paramSlice g θ)) {z : Cn n | (z, θ) ∈ U})
    (k : ℕ) {f : Cn n × Cn N → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    Set.EqOn (paramSlice (DParam^[k] f) θ) (D^[k] (paramSlice f θ)) {z : Cn n | (z, θ) ∈ U} := by
  let _ := hU
  induction k with
  | zero => exact Set.eqOn_refl _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hstep ((hDParam.iterate k).smooth hf)).trans (hD.eqOn ih)

private theorem foldr_slice_eqOn {U : Set (Cn n × Cn N)} (hU : IsOpen U) (θ : Cn N)
    {DParam : Fin n → (Cn n × Cn N → ℂ) → Cn n × Cn N → ℂ}
    {D : Fin n → (Cn n → ℂ) → Cn n → ℂ}
    (hDParam : ∀ j, SmoothLocalOp U (DParam j))
    (hD : ∀ j, SmoothLocalOp {z : Cn n | (z, θ) ∈ U} (D j))
    (hstep : ∀ j {g : Cn n × Cn N → ℂ}, ContDiffOn ℝ ∞ g U →
      Set.EqOn (paramSlice (DParam j g) θ) (D j (paramSlice g θ)) {z : Cn n | (z, θ) ∈ U})
    (α : Fin n → ℕ) (l : List (Fin n)) {f : Cn n × Cn N → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    Set.EqOn (paramSlice (l.foldr (fun j h => (DParam j)^[α j] h) f) θ)
      (l.foldr (fun j h => (D j)^[α j] h) (paramSlice f θ)) {z : Cn n | (z, θ) ∈ U} := by
  induction l with
  | nil => exact Set.eqOn_refl _ _
  | cons j l ih =>
    simp only [List.foldr_cons]
    have hfl : ContDiffOn ℝ ∞ (l.foldr (fun i h => (DParam i)^[α i] h) f) U := by
      have hop : SmoothLocalOp U (fun g => l.foldr (fun i h => (DParam i)^[α i] h) g) := by
        clear ih
        induction l with
        | nil => exact SmoothLocalOp.id U
        | cons i l' ihl => exact ((hDParam i).iterate (α i)).comp ihl
      exact hop.smooth hf
    exact (iterate_slice_eqOn hU θ (hDParam j) (hD j) (hstep j) (α j) hfl).trans
      (((hD j).iterate (α j)).eqOn ih)

/-- For `f` smooth on an open set `U ⊆ ℂⁿ × ℂᴺ` and `(z, θ) ∈ U`, pure `z`-derivatives of `f`
at `(z, θ)` agree with `wirt α β` of the slice `paramSlice f θ` at `z`. -/
theorem wirtParam_theta_zero_eq_wirt_slice_on {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (α β : Fin n → ℕ) {z : Cn n} {θ : Cn N}
    (hzθ : (z, θ) ∈ U) :
    wirtParam α β 0 0 f (z, θ) = wirt α β (paramSlice f θ) z := by
  have hUθ : IsOpen {w : Cn n | (w, θ) ∈ U} := hU.paramSlice θ
  have hbar : Set.EqOn (paramSlice ((List.finRange n).foldr
        (fun j g => (dzbarDir (ez j))^[β j] g) f) θ)
      ((List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) (paramSlice f θ))
      {w : Cn n | (w, θ) ∈ U} :=
    foldr_slice_eqOn hU θ
      (fun j => SmoothLocalOp.dzbarDir hU (ez j))
      (fun j => SmoothLocalOp.dzbarDir hUθ (Cn.e j))
      (fun j _ hg w hw => dzbarParam_eq_dzbar_slice
        ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)) j)
      β _ hf
  have hbar_sm : ContDiffOn ℝ ∞
      ((List.finRange n).foldr (fun j g => (dzbarDir (ez j))^[β j] g) f) U :=
    (SmoothLocalOp.foldr (SmoothLocalOp.dzbarDir hU) ez β _).smooth hf
  have hhol := foldr_slice_eqOn hU θ
      (fun j => SmoothLocalOp.dzDir hU (ez j))
      (fun j => SmoothLocalOp.dzDir hUθ (Cn.e j))
      (fun j _ hg w hw => dzParam_eq_dz_slice
        ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)) j)
      α (List.finRange n) hbar_sm
  have htot := hhol.trans
    ((SmoothLocalOp.foldr (SmoothLocalOp.dzDir hUθ) Cn.e α _).eqOn hbar)
  rw [wirtParam_theta_zero]
  exact htot hzθ

theorem SmoothNear.wirtParam_theta_zero_eq_wirt_slice {f : Cn n × Cn N → ℂ} {z : Cn n} {θ : Cn N}
    (hf : SmoothNear f (z, θ)) (α β : Fin n → ℕ) :
    Catlin.wirtParam α β 0 0 f (z, θ) = Catlin.wirt α β (Catlin.paramSlice f θ) z := by
  obtain ⟨U, hU, hzθ, h⟩ := hf
  exact wirtParam_theta_zero_eq_wirt_slice_on h hU α β hzθ

/-- Fréchet derivative of a dummy-parameter function `x ↦ g x.1` (holds unconditionally, even
where `g` is not differentiable). -/
private theorem fderiv_comp_fst (g : Cn n → ℂ) (x : Cn n × Cn N) (v : Cn n × Cn N) :
    fderiv ℝ (fun y : Cn n × Cn N => g y.1) x v = fderiv ℝ g x.1 v.1 := by
  by_cases hg : DifferentiableAt ℝ g x.1
  · have hfst : HasFDerivAt (fun y : Cn n × Cn N => y.1)
        (ContinuousLinearMap.fst ℝ (Cn n) (Cn N)) x :=
      (ContinuousLinearMap.fst ℝ (Cn n) (Cn N)).hasFDerivAt
    have hfd : HasFDerivAt (fun y : Cn n × Cn N => g y.1)
        ((fderiv ℝ g x.1).comp (ContinuousLinearMap.fst ℝ (Cn n) (Cn N))) x :=
      hg.hasFDerivAt.comp x hfst
    exact DFunLike.congr_fun hfd.fderiv v
  · have hng : ¬DifferentiableAt ℝ (fun y : Cn n × Cn N => g y.1) x := by
      intro hd
      apply hg
      have hmk : HasFDerivAt (fun z : Cn n => (z, x.2))
          (ContinuousLinearMap.inl ℝ (Cn n) (Cn N)) x.1 :=
        (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
      have hd' : DifferentiableAt ℝ (fun y : Cn n × Cn N => g y.1) (x.1, x.2) := hd
      exact (hd'.hasFDerivAt.comp x.1 hmk).differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]
    rfl

@[simp] theorem dtheta_fst (l : Fin N) (g : Cn n → ℂ) (x : Cn n × Cn N) :
    dtheta l (fun y : Cn n × Cn N => g y.1) x = 0 := by
  simp [dtheta, dzDir, etheta_def, fderiv_comp_fst]

@[simp] theorem dthetabar_fst (l : Fin N) (g : Cn n → ℂ) (x : Cn n × Cn N) :
    dthetabar l (fun y : Cn n × Cn N => g y.1) x = 0 := by
  simp [dthetabar, dzbarDir, etheta_def, fderiv_comp_fst]

@[simp] theorem dzParam_fst (j : Fin n) (g : Cn n → ℂ) (x : Cn n × Cn N) :
    dzParam j (fun y : Cn n × Cn N => g y.1) x = dz j g x.1 := by
  simp [dzParam, dz, dzDir, ez_def, fderiv_comp_fst]

@[simp] theorem dzbarParam_fst (j : Fin n) (g : Cn n → ℂ) (x : Cn n × Cn N) :
    dzbarParam j (fun y : Cn n × Cn N => g y.1) x = dzbar j g x.1 := by
  simp [dzbarParam, dzbar, dzbarDir, ez_def, fderiv_comp_fst]

theorem wirtDir_ez_fst (α β : Fin n → ℕ) (g : Cn n → ℂ) :
    wirtDir (ez : Fin n → Cn n × Cn N) α β (fun y => g y.1) = fun y => wirt α β g y.1 := by
  have hit_bar : ∀ (j : Fin n) (k : ℕ) (h : Cn n → ℂ),
      (dzbarDir (ez j : Cn n × Cn N))^[k] (fun y => h y.1) = fun y => (dzbar j)^[k] h y.1 := by
    intro j k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext y
      exact dzbarParam_fst j _ y
  have hit_hol : ∀ (j : Fin n) (k : ℕ) (h : Cn n → ℂ),
      (dzDir (ez j : Cn n × Cn N))^[k] (fun y => h y.1) = fun y => (dz j)^[k] h y.1 := by
    intro j k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext y
      exact dzParam_fst j _ y
  have hfold_bar : ∀ (l : List (Fin n)) (h : Cn n → ℂ),
      l.foldr (fun j f => (dzbarDir (ez j : Cn n × Cn N))^[β j] f) (fun y => h y.1) =
        fun y => l.foldr (fun j f => (dzbar j)^[β j] f) h y.1 := by
    intro l h
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons, ih, hit_bar]
  have hfold_hol : ∀ (l : List (Fin n)) (h : Cn n → ℂ),
      l.foldr (fun j f => (dzDir (ez j : Cn n × Cn N))^[α j] f) (fun y => h y.1) =
        fun y => l.foldr (fun j f => (dz j)^[α j] f) h y.1 := by
    intro l h
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons, ih, hit_hol]
  unfold wirt wirtDir
  rw [hfold_bar, hfold_hol]
  rfl

private theorem iterate_zero_fn {E : Type*} {D : (E → ℂ) → E → ℂ} (h0 : D 0 = 0) (k : ℕ) :
    (D^[k]) (0 : E → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h0]

private theorem foldr_etheta_fst_zero {D : (Cn n × Cn N) → (Cn n × Cn N → ℂ) → Cn n × Cn N → ℂ}
    (h0 : ∀ v, D v 0 = 0)
    (hfst : ∀ (l : Fin N) (h : Cn n → ℂ), D (etheta l) (fun y => h y.1) = 0)
    (γ : Fin N → ℕ) (l : List (Fin N)) (h : Cn n → ℂ) (hex : ∃ i ∈ l, γ i ≠ 0) :
    l.foldr (fun i f => (D (etheta i))^[γ i] f) (fun y => h y.1) = 0 := by
  induction l with
  | nil => simp at hex
  | cons i l ih =>
    simp only [List.foldr_cons]
    by_cases hγl : ∃ m ∈ l, γ m ≠ 0
    · rw [ih hγl]
      exact iterate_zero_fn (h0 _) (γ i)
    · obtain ⟨m, hm, hm0⟩ := hex
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hml
      · have hl_eq : l.foldr (fun m' f => (D (etheta m'))^[γ m'] f) (fun y => h y.1) =
            fun y => h y.1 := by
          clear ih
          induction l with
          | nil => rfl
          | cons a l' ihl =>
            have ha0 : γ a = 0 := by
              by_contra hne
              exact hγl ⟨a, List.mem_cons_self, hne⟩
            have hl' : ¬∃ m' ∈ l', γ m' ≠ 0 := fun ⟨m', hm', hne⟩ =>
              hγl ⟨m', List.mem_cons_of_mem a hm', hne⟩
            simp [ha0, ihl hl']
        rw [hl_eq]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [hk, Function.iterate_succ_apply, hfst m h]
        exact iterate_zero_fn (h0 _) k
      · exact absurd ⟨m, hml, hm0⟩ hγl

/-- Mixed Wirtinger derivative of a dummy-parameter function `y ↦ g y.1`
(`c84:aux:W2-dummy-parameter`). -/
theorem wirtParam_fst [DecidableEq (Fin N → ℕ)] (α β : Fin n → ℕ) (γ δ : Fin N → ℕ)
    (g : Cn n → ℂ) (x : Cn n × Cn N) :
    wirtParam α β γ δ (fun y : Cn n × Cn N => g y.1) x =
      if γ = 0 ∧ δ = 0 then wirt α β g x.1 else 0 := by
  by_cases hγδ : γ = 0 ∧ δ = 0
  · obtain ⟨rfl, rfl⟩ := hγδ
    simp [wirtDir_ez_fst]
  · simp only [hγδ, ↓reduceIte]
    have hzero : wirtDir (etheta : Fin N → Cn n × Cn N) γ δ (fun y => g y.1) = 0 := by
      unfold wirtDir
      by_cases hδ : δ = 0
      · subst hδ
        have hγ : γ ≠ 0 := fun h => hγδ ⟨h, rfl⟩
        obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := Function.ne_iff.mp hγ
        have hbar_id : (List.finRange N).foldr
            (fun i f => (dzbarDir (etheta i : Cn n × Cn N))^[(0 : Fin N → ℕ) i] f)
            (fun y => g y.1) = fun y => g y.1 := by
          induction (List.finRange N) with
          | nil => rfl
          | cons a l ih =>
            rw [List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply, ih]
        rw [hbar_id]
        exact foldr_etheta_fst_zero dzDir_zero_fn
          (fun m h => funext fun y => dtheta_fst m h y) γ _ g ⟨i, List.mem_finRange i, hi⟩
      · obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := Function.ne_iff.mp hδ
        rw [foldr_etheta_fst_zero dzbarDir_zero_fn
          (fun m h => funext fun y => dthetabar_fst m h y) δ _ g ⟨i, List.mem_finRange i, hi⟩]
        induction (List.finRange N) with
        | nil => rfl
        | cons a l ih =>
          simp only [List.foldr_cons, ih]
          exact iterate_zero_fn (dzDir_zero_fn _) (γ a)
    rw [wirtParam_def, hzero]
    have hw0 : wirtDir (ez : Fin n → Cn n × Cn N) α β 0 = 0 := by
      unfold wirtDir
      have hb : ∀ l : List (Fin n),
          l.foldr (fun j f => (dzbarDir (ez j : Cn n × Cn N))^[β j] f) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => simp only [List.foldr_cons, ih, iterate_zero_fn (dzbarDir_zero_fn _)]
      have hh : ∀ l : List (Fin n),
          l.foldr (fun j f => (dzDir (ez j : Cn n × Cn N))^[α j] f) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => simp only [List.foldr_cons, ih, iterate_zero_fn (dzDir_zero_fn _)]
      rw [hb, hh]
    rw [hw0]; rfl

end Slices

/-! ### Parameter weights and polynomials on `ℂⁿ × ℂᴺ` -/

section ParamPoly

variable {n N : ℕ}

/-- Reciprocal weight tuple `Sum.elim μ (fun _ => 1 / ε)` of a parameter weight `Λ* = (Λ; ε)`
(`c84:conv:W2-weights` (3)–(4), `core.md` §3.4 & §3.8). Here `μ i = 1 / λ_i`. -/
noncomputable abbrev paramWt (μ : Fin n → ℝ) (ε : ℝ) : Fin n ⊕ Fin N → ℝ :=
  Sum.elim μ (fun _ => 1 / ε)

/-- The `Λ*`-weight `∑_i (α_i + β_i) μ_i + ∑_l (γ_l + δ_l) / ε` of the monomial
`z^α z̄^β θ^γ θ̄^δ` (`c84:conv:W2-weights` (4)). -/
noncomputable def wtParam (μ : Fin n → ℝ) (ε : ℝ) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : ℝ :=
  wt (paramWt μ ε) (Sum.elim α γ) (Sum.elim β δ)

theorem wtParam_eq (μ : Fin n → ℝ) (ε : ℝ) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    wtParam μ ε α β γ δ =
      wt μ α β + ∑ l : Fin N, ((γ l : ℝ) + (δ l : ℝ)) / ε := by
  simp only [wtParam, wt, paramWt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_one_div]

@[simp] theorem wtParam_zero (μ : Fin n → ℝ) (ε : ℝ) :
    wtParam μ ε (0 : Fin n → ℕ) 0 (0 : Fin N → ℕ) 0 = 0 := by
  simp [wtParam_eq]

theorem wtParam_comm (μ : Fin n → ℝ) (ε : ℝ) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    wtParam μ ε α β γ δ = wtParam μ ε β α δ γ := by
  simp [wtParam_eq, wt_comm, add_comm]

theorem wtParam_add (μ : Fin n → ℝ) (ε : ℝ) (α β α' β' : Fin n → ℕ) (γ δ γ' δ' : Fin N → ℕ) :
    wtParam μ ε (α + α') (β + β') (γ + γ') (δ + δ') =
      wtParam μ ε α β γ δ + wtParam μ ε α' β' γ' δ' := by
  have h1 : Sum.elim (α + α') (γ + γ') = Sum.elim α γ + Sum.elim α' γ' := by
    ext x; cases x <;> rfl
  have h2 : Sum.elim (β + β') (δ + δ') = Sum.elim β δ + Sum.elim β' δ' := by
    ext x; cases x <;> rfl
  simp only [wtParam, h1, h2, wt_add]

theorem wtParam_nonneg {μ : Fin n → ℝ} {ε : ℝ} (hμ : ∀ i, 0 ≤ μ i) (hε : 0 ≤ ε)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : 0 ≤ wtParam μ ε α β γ δ := by
  apply wt_nonneg _ (Sum.elim α γ) (Sum.elim β δ)
  intro x
  cases x with
  | inl i => exact hμ i
  | inr _ => exact div_nonneg zero_le_one hε

namespace Poly

/-- The variable `z_j` in `ℂ[z, z̄, θ, θ̄] = Poly (Fin n ⊕ Fin N)`. -/
noncomputable def zParam (j : Fin n) : Poly (Fin n ⊕ Fin N) := z (Sum.inl j)

/-- The variable `z̄_j` in `ℂ[z, z̄, θ, θ̄] = Poly (Fin n ⊕ Fin N)`. -/
noncomputable def zbarParam (j : Fin n) : Poly (Fin n ⊕ Fin N) := zbar (Sum.inl j)

/-- The variable `θ_l` in `ℂ[z, z̄, θ, θ̄] = Poly (Fin n ⊕ Fin N)`. -/
noncomputable def theta (l : Fin N) : Poly (Fin n ⊕ Fin N) := z (Sum.inr l)

/-- The variable `θ̄_l` in `ℂ[z, z̄, θ, θ̄] = Poly (Fin n ⊕ Fin N)`. -/
noncomputable def thetabar (l : Fin N) : Poly (Fin n ⊕ Fin N) := zbar (Sum.inr l)

/-- The coefficient `c_{αβγδ}(p)` of `z^α z̄^β θ^γ θ̄^δ` in `p : Poly (Fin n ⊕ Fin N)`
(`c84:conv:W2-weights` (5)). -/
noncomputable def zcoeffParam (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : ℂ :=
  zcoeff p (Sum.elim α γ) (Sum.elim β δ)

/-- The monomial `m_{αβγδ} = z^α z̄^β θ^γ θ̄^δ` in `Poly (Fin n ⊕ Fin N)`
(`c84:conv:W2-weights` (4)). -/
noncomputable def zmonoParam (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) : Poly (Fin n ⊕ Fin N) :=
  zmono (Sum.elim α γ) (Sum.elim β δ)

/-- `p ∈ ℂ[z, z̄, θ, θ̄]` is holomorphic in `z` (no `z̄_j` occurs; `θ̄_l` may occur):
`c84:conv:W2-weights` (6), `c84:def:param-family` (e) (K1*). -/
def IsHolomorphicInZ (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, zcoeffParam p α β γ δ ≠ 0 → β = 0

theorem ext_coeffParam {p q : Poly (Fin n ⊕ Fin N)}
    (h : ∀ α β γ δ, zcoeffParam p α β γ δ = zcoeffParam q α β γ δ) : p = q := by
  apply ext_coeff
  intro A B
  have hA : Sum.elim (fun j => A (Sum.inl j)) (fun l => A (Sum.inr l)) = A := by
    ext x; cases x <;> rfl
  have hB : Sum.elim (fun j => B (Sum.inl j)) (fun l => B (Sum.inr l)) = B := by
    ext x; cases x <;> rfl
  rw [← hA, ← hB]
  exact h _ _ _ _

open Classical in
theorem zcoeffParam_zmonoParam (α β α' β' : Fin n → ℕ) (γ δ γ' δ' : Fin N → ℕ) :
    zcoeffParam (zmonoParam α β γ δ) α' β' γ' δ' =
      if α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ' then 1 else 0 := by
  simp only [zcoeffParam, zmonoParam, zcoeff_zmono]
  have h1 : (Sum.elim α γ = Sum.elim α' γ') ↔ (α = α' ∧ γ = γ') := by
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun l => congrFun h (Sum.inr l)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have h2 : (Sum.elim β δ = Sum.elim β' δ') ↔ (β = β' ∧ δ = δ') := by
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun l => congrFun h (Sum.inr l)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [h1, h2]
  by_cases ha : α = α' <;> by_cases hb : β = β' <;> by_cases hc : γ = γ' <;> by_cases hd : δ = δ' <;>
    simp [ha, hb, hc, hd]

@[simp] theorem toFnParam_zParam (j : Fin n) (x : Cn n × Cn N) :
    toFnParam (zParam j) x = x.1 j := by
  simp [toFnParam, zParam]

@[simp] theorem toFnParam_zbarParam (j : Fin n) (x : Cn n × Cn N) :
    toFnParam (zbarParam j) x = conj (x.1 j) := by
  simp [toFnParam, zbarParam]

@[simp] theorem toFnParam_theta (l : Fin N) (x : Cn n × Cn N) :
    toFnParam (theta l) x = x.2 l := by
  simp [toFnParam, theta]

@[simp] theorem toFnParam_thetabar (l : Fin N) (x : Cn n × Cn N) :
    toFnParam (thetabar l) x = conj (x.2 l) := by
  simp [toFnParam, thetabar]

@[simp] theorem toFnParam_add (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    toFnParam (p + q) x = toFnParam p x + toFnParam q x := by
  simp [toFnParam]

@[simp] theorem toFnParam_mul (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    toFnParam (p * q) x = toFnParam p x * toFnParam q x := by
  simp [toFnParam]

@[simp] theorem toFnParam_C (c : ℂ) (x : Cn n × Cn N) :
    toFnParam (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) x = c := by
  simp [toFnParam]

@[simp] theorem toFnParam_zero_poly (x : Cn n × Cn N) :
    toFnParam (0 : Poly (Fin n ⊕ Fin N)) x = 0 := by
  simp [toFnParam, zeval]

@[simp] theorem toFnParam_one (x : Cn n × Cn N) :
    toFnParam (1 : Poly (Fin n ⊕ Fin N)) x = 1 := by
  simp [toFnParam, zeval]

theorem toFnParam_zmonoParam (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) (z : Cn n) (θ : Cn N) :
    toFnParam (zmonoParam α β γ δ) (z, θ) =
      (∏ j, z j ^ α j) * (∏ j, conj (z j) ^ β j) *
        (∏ l, θ l ^ γ l) * (∏ l, conj (θ l) ^ δ l) := by
  simp only [toFnParam, zmonoParam, zeval_mono, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- `p` is weighted homogeneous for `paramWt μ ε` iff every occurring monomial `z^α z̄^β θ^γ θ̄^δ`
has `wtParam μ ε α β γ δ = t` (`c84:def:param-family` (a)). -/
theorem isHomog_paramWt_iff (μ : Fin n → ℝ) (ε t : ℝ) (p : Poly (Fin n ⊕ Fin N)) :
    p.IsHomog (paramWt μ ε) t ↔
      ∀ α β γ δ, zcoeffParam p α β γ δ ≠ 0 → wtParam μ ε α β γ δ = t := by
  rw [isHomog_iff]
  constructor
  · intro h α β γ δ hc
    exact h (Sum.elim α γ) (Sum.elim β δ) hc
  · intro h A B hc
    have hA : Sum.elim (fun j => A (Sum.inl j)) (fun l => A (Sum.inr l)) = A := by
      ext x; cases x <;> rfl
    have hB : Sum.elim (fun j => B (Sum.inl j)) (fun l => B (Sum.inr l)) = B := by
      ext x; cases x <;> rfl
    rw [← hA, ← hB] at hc ⊢
    exact h _ _ _ _ hc

theorem isHomog_zmonoParam (μ : Fin n → ℝ) (ε : ℝ) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    IsHomog (paramWt μ ε) (wtParam μ ε α β γ δ) (zmonoParam α β γ δ) :=
  isHomog_zmono (paramWt μ ε) (Sum.elim α γ) (Sum.elim β δ)

theorem isHolomorphic_param_iff (p : Poly (Fin n ⊕ Fin N)) :
    p.IsHolomorphic ↔ ∀ α β γ δ, zcoeffParam p α β γ δ ≠ 0 → β = 0 ∧ δ = 0 := by
  unfold IsHolomorphic
  constructor
  · intro h α β γ δ hc
    have h0 := h (Sum.elim α γ) (Sum.elim β δ) hc
    exact ⟨funext fun j => congrFun h0 (Sum.inl j), funext fun l => congrFun h0 (Sum.inr l)⟩
  · intro h A B hc
    have hA : Sum.elim (fun j => A (Sum.inl j)) (fun l => A (Sum.inr l)) = A := by
      ext x; cases x <;> rfl
    have hB : Sum.elim (fun j => B (Sum.inl j)) (fun l => B (Sum.inr l)) = B := by
      ext x; cases x <;> rfl
    rw [← hA] at hc
    rw [← hB] at hc ⊢
    obtain ⟨hb, hd⟩ := h _ _ _ _ hc
    rw [hb, hd]
    ext x; cases x <;> rfl

theorem IsHolomorphic.isHolomorphicInZ {p : Poly (Fin n ⊕ Fin N)} (hp : p.IsHolomorphic) :
    p.IsHolomorphicInZ := fun α β γ δ hc => ((isHolomorphic_param_iff p).mp hp α β γ δ hc).1

theorem isHolomorphicInZ_C (c : ℂ) :
    IsHolomorphicInZ (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc
  simp only [zcoeffParam, zcoeff, MvPolynomial.coeff_C] at hc
  by_cases h0 : biIdx (Sum.elim α γ) (Sum.elim β δ) = 0
  · ext j
    have := congrArg (fun d => d (Sum.inr (Sum.inl j))) h0
    simpa [biIdx_inr] using this
  · simp [Ne.symm h0] at hc

private theorem isHolomorphicInZ_X {s : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)}
    (hs : ∀ k : Fin n, s ≠ Sum.inr (Sum.inl k)) :
    IsHolomorphicInZ (MvPolynomial.X s : Poly (Fin n ⊕ Fin N)) := by
  classical
  intro α β γ δ hc
  have hX1 : (MvPolynomial.X s : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single s 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (MvPolynomial.X s : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single s 1) (1 : ℂ) := by
    simpa using hX1
  rw [hX] at hc
  simp only [zcoeffParam, zcoeff, MvPolynomial.coeff_monomial] at hc
  by_cases heq : Finsupp.single s 1 = biIdx (Sum.elim α γ) (Sum.elim β δ)
  · ext k
    have hk := congrArg (fun d => d (Sum.inr (Sum.inl k))) heq
    have hne : s ≠ Sum.inr (Sum.inl k) := hs k
    simpa [Finsupp.single_apply, hne, biIdx_inr] using hk.symm
  · simp [heq] at hc

theorem isHolomorphicInZ_zParam (j : Fin n) : IsHolomorphicInZ (zParam j : Poly (Fin n ⊕ Fin N)) :=
  isHolomorphicInZ_X fun _ h => by simp at h

theorem isHolomorphicInZ_theta (l : Fin N) : IsHolomorphicInZ (theta l : Poly (Fin n ⊕ Fin N)) :=
  isHolomorphicInZ_X fun _ h => by simp at h

theorem isHolomorphicInZ_thetabar (l : Fin N) :
    IsHolomorphicInZ (thetabar l : Poly (Fin n ⊕ Fin N)) :=
  isHolomorphicInZ_X fun _ h => by simp at h

theorem IsHolomorphicInZ.add {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (hq : q.IsHolomorphicInZ) : IsHolomorphicInZ (p + q) := by
  intro α β γ δ hc
  have hadd : zcoeffParam (p + q) α β γ δ = zcoeffParam p α β γ δ + zcoeffParam q α β γ δ := by
    simp [zcoeffParam, zcoeff, AddMonoidAlgebra.coeff_add]
  by_cases h1 : zcoeffParam p α β γ δ = 0
  · exact hq α β γ δ fun h2 => hc (by rw [hadd, h1, h2, add_zero])
  · exact hp α β γ δ h1

theorem IsHolomorphicInZ.mul {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (hq : q.IsHolomorphicInZ) : IsHolomorphicInZ (p * q) := by
  classical
  intro α β γ δ hc
  simp only [zcoeffParam, zcoeff, MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = biIdx (Sum.elim α γ) (Sum.elim β δ) := by simpa using hmem
  have hp1 : p.coeff d₁ ≠ 0 := left_ne_zero_of_mul hne
  have hq2 : q.coeff d₂ ≠ 0 := right_ne_zero_of_mul hne
  have hd1 : d₁ = biIdx
      (Sum.elim (fun j => d₁ (Sum.inl (Sum.inl j))) (fun l => d₁ (Sum.inl (Sum.inr l))))
      (Sum.elim (fun j => d₁ (Sum.inr (Sum.inl j))) (fun l => d₁ (Sum.inr (Sum.inr l)))) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hd2 : d₂ = biIdx
      (Sum.elim (fun j => d₂ (Sum.inl (Sum.inl j))) (fun l => d₂ (Sum.inl (Sum.inr l))))
      (Sum.elim (fun j => d₂ (Sum.inr (Sum.inl j))) (fun l => d₂ (Sum.inr (Sum.inr l)))) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hb1 : (fun j => d₁ (Sum.inr (Sum.inl j))) = 0 :=
    hp (fun j => d₁ (Sum.inl (Sum.inl j))) (fun j => d₁ (Sum.inr (Sum.inl j)))
      (fun l => d₁ (Sum.inl (Sum.inr l))) (fun l => d₁ (Sum.inr (Sum.inr l)))
      (by rw [zcoeffParam, zcoeff, ← hd1]; exact hp1)
  have hb2 : (fun j => d₂ (Sum.inr (Sum.inl j))) = 0 :=
    hq (fun j => d₂ (Sum.inl (Sum.inl j))) (fun j => d₂ (Sum.inr (Sum.inl j)))
      (fun l => d₂ (Sum.inl (Sum.inr l))) (fun l => d₂ (Sum.inr (Sum.inr l)))
      (by rw [zcoeffParam, zcoeff, ← hd2]; exact hq2)
  ext j
  have hj := congrArg (fun d => d (Sum.inr (Sum.inl j))) hsum
  simp only [Finsupp.add_apply, biIdx_inr, Sum.elim_inl] at hj
  rw [← hj, congrFun hb1 j, congrFun hb2 j]
  rfl

/-- Algebra isomorphism `Poly (Fin n ⊕ Fin N) ≃ₐ[ℂ] Poly (Fin (n + N))` induced by `finSumFinEquiv`. -/
noncomputable def renameParam : Poly (Fin n ⊕ Fin N) ≃ₐ[ℂ] Poly (Fin (n + N)) :=
  MvPolynomial.renameEquiv ℂ (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

theorem toFn_renameParam (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    toFn (renameParam p) (paramEquiv x) = toFnParam p x := by
  simp only [toFn, toFnParam, zeval, renameParam, MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename]
  exact congrArg (fun f => MvPolynomial.eval f p)
    (funext fun s => by rcases s with (j | l) | (j | l) <;> simp)

/-- Every polynomial in `Poly (Fin n)` defines a smooth (`C^k`) function on `ℂⁿ`. -/
theorem contDiff_toFn {k : WithTop ℕ∞} (p : Poly (Fin n)) : ContDiff ℝ k (toFn p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have heq : toFn (MvPolynomial.C c : Poly (Fin n)) = fun _ => c := funext fun z => by
      simp [toFn]
    rw [heq]
    exact contDiff_const
  | add p q hp hq =>
    have heq : toFn (p + q) = fun z => toFn p z + toFn q z := funext fun z => by simp [toFn]
    rw [heq]
    exact hp.add hq
  | mul_X p s hp =>
    have heq : toFn (p * MvPolynomial.X s) = fun z => toFn p z * toFn (MvPolynomial.X s) z :=
      funext fun z => by simp [toFn]
    rw [heq]
    refine hp.mul ?_
    rcases s with j | j
    · have hj : toFn (MvPolynomial.X (Sum.inl j) : Poly (Fin n)) = fun z : Cn n => z j :=
        funext fun z => by simp [toFn, zeval]
      rw [hj]
      exact ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    · have hj : toFn (MvPolynomial.X (Sum.inr j) : Poly (Fin n)) = fun z : Cn n => conj (z j) :=
        funext fun z => by simp [toFn, zeval]
      rw [hj]
      exact Complex.conjCLE.contDiff.comp
        (((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)

/-- Every polynomial in `Poly (Fin n ⊕ Fin N)` defines a smooth (`C^k`) function on `ℂⁿ × ℂᴺ`. -/
theorem contDiff_toFnParam {k : WithTop ℕ∞} (p : Poly (Fin n ⊕ Fin N)) :
    ContDiff ℝ k (toFnParam p) := by
  have heq : toFnParam p = fun x => toFn (renameParam p) (paramEquiv x) :=
    funext fun x => (toFn_renameParam p x).symm
  rw [heq]
  exact (contDiff_toFn (renameParam p)).comp paramEquiv.restrictScalarsReal.contDiff

/-! #### Formal polynomial slice `p(·, θ) : Poly (Fin n)` -/

/-- Variable assignment for evaluating `(θ, θ̄)` at `θ ∈ ℂᴺ` while keeping `(z, z̄)` formal. -/
noncomputable def sliceVar (θ : Cn N) : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) → Poly (Fin n)
  | Sum.inl (Sum.inl j) => z j
  | Sum.inl (Sum.inr l) => MvPolynomial.C (θ l)
  | Sum.inr (Sum.inl j) => zbar j
  | Sum.inr (Sum.inr l) => MvPolynomial.C (conj (θ l))

/-- Formal polynomial slice `p ↦ p(·, θ)` as a `ℂ`-algebra homomorphism
`Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n)` (`c84:conv:W2-weights` (5)). -/
noncomputable def sliceHom (θ : Cn N) : Poly (Fin n ⊕ Fin N) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.aeval (sliceVar θ)

/-- The formal polynomial slice `p(·, θ) ∈ ℂ[z, z̄]` of `p ∈ ℂ[z, z̄, θ, θ̄]` at `θ ∈ ℂᴺ`
(`c84:conv:W2-weights` (5)). -/
noncomputable def slice (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) : Poly (Fin n) :=
  sliceHom θ p

@[simp] theorem slice_add (p q : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    slice (p + q) θ = slice p θ + slice q θ := map_add (sliceHom θ) p q

@[simp] theorem slice_mul (p q : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    slice (p * q) θ = slice p θ * slice q θ := map_mul (sliceHom θ) p q

@[simp] theorem slice_C (c : ℂ) (θ : Cn N) :
    slice (MvPolynomial.C c : Poly (Fin n ⊕ Fin N)) θ = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

@[simp] theorem slice_zero_poly (θ : Cn N) : slice (0 : Poly (Fin n ⊕ Fin N)) θ = 0 :=
  map_zero (sliceHom θ)

@[simp] theorem slice_one (θ : Cn N) : slice (1 : Poly (Fin n ⊕ Fin N)) θ = 1 :=
  map_one (sliceHom θ)

@[simp] theorem slice_zParam (j : Fin n) (θ : Cn N) : slice (zParam j) θ = z j := by
  simp [slice, sliceHom, zParam, z, sliceVar]

@[simp] theorem slice_zbarParam (j : Fin n) (θ : Cn N) : slice (zbarParam j) θ = zbar j := by
  simp [slice, sliceHom, zbarParam, zbar, sliceVar]

@[simp] theorem slice_theta (l : Fin N) (θ : Cn N) :
    slice (theta (n := n) l) θ = (MvPolynomial.C (θ l) : Poly (Fin n)) := by
  simp [slice, sliceHom, theta, z, sliceVar]

@[simp] theorem slice_thetabar (l : Fin N) (θ : Cn N) :
    slice (thetabar (n := n) l) θ = (MvPolynomial.C (conj (θ l)) : Poly (Fin n)) := by
  simp [slice, sliceHom, thetabar, zbar, sliceVar]

/-- Evaluating the formal polynomial slice `Poly.slice p θ` at `z ∈ ℂⁿ` agrees with the function
slice `paramSlice (toFnParam p) θ` (`toFnParam p (z, θ)`). -/
@[simp] theorem toFn_slice (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    toFn (slice p θ) = paramSlice (toFnParam p) θ := by
  funext w
  induction p using MvPolynomial.induction_on with
  | C c => simp [toFn]
  | add p q hp hq =>
    simp only [slice_add, toFn, zeval_add] at hp hq ⊢
    rw [hp, hq]
    simp
  | mul_X p s hp =>
    have hmul : slice (p * MvPolynomial.X s) θ = slice p θ * slice (MvPolynomial.X s) θ :=
      slice_mul _ _ _
    simp only [hmul, toFn, zeval_mul] at hp ⊢
    rw [hp]
    have hX : zeval (slice (MvPolynomial.X s) θ) (fun j => w j) =
        zeval (MvPolynomial.X s : Poly (Fin n ⊕ Fin N))
          (Sum.elim (fun j => w j) fun l => θ l) := by
      rcases s with (j | l) | (j | l) <;>
        simp [slice, sliceHom, sliceVar, zeval, z, zbar]
    rw [hX]
    simp [toFnParam]

private theorem prod_z_zbar_eq_zmono (α β : Fin n → ℕ) :
    (∏ j : Fin n, (z j : Poly (Fin n)) ^ α j) * (∏ j : Fin n, (zbar j : Poly (Fin n)) ^ β j) =
      zmono α β := by
  let f : Fin n ⊕ Fin n → ℕ := Sum.elim α β
  have hmon : ∀ (S : Finset (Fin n ⊕ Fin n)),
      (∏ s ∈ S, (MvPolynomial.X s : Poly (Fin n)) ^ f s) =
        MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s (f s)) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  have hu := hmon Finset.univ
  rw [Fintype.prod_sum_type] at hu
  have hsum : (∑ s : Fin n ⊕ Fin n, Finsupp.single s (f s)) = biIdx α β := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases t <;> rfl
  rw [hsum] at hu
  exact hu

theorem slice_zmonoParam (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) (θ : Cn N) :
    slice (zmonoParam α β γ δ) θ =
      MvPolynomial.C ((∏ l, θ l ^ γ l) * (∏ l, conj (θ l) ^ δ l)) * zmono α β := by
  have hlhs : slice (zmonoParam α β γ δ) θ =
      (MvPolynomial.aeval (sliceVar θ))
        (MvPolynomial.monomial (biIdx (Sum.elim α γ) (Sum.elim β δ)) (1 : ℂ)) := by
    unfold slice sliceHom zmonoParam zmono; rfl
  rw [hlhs, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [biIdx_inl, biIdx_inr, Sum.elim_inl, Sum.elim_inr, sliceVar, ← map_pow, ← map_prod]
  rw [← prod_z_zbar_eq_zmono, map_mul]
  ring

/-- Formula `C_{αβ}(p)(θ) = ∑_{γ,δ} c_{αβγδ}(p) θ^γ θ̄^δ` of `c84:conv:W2-weights` (5): if a
monomial `z^α z̄^β` occurs in `Poly.slice p θ`, then some `(α, β, γ, δ)`-monomial occurs in `p`. -/
theorem exists_zcoeffParam_ne_zero_of_zcoeff_slice {p : Poly (Fin n ⊕ Fin N)} {θ : Cn N}
    {α β : Fin n → ℕ} (h : zcoeff (slice p θ) α β ≠ 0) :
    ∃ γ δ : Fin N → ℕ, zcoeffParam p α β γ δ ≠ 0 := by
  classical
  by_contra hno
  have hall : ∀ γ δ : Fin N → ℕ, zcoeffParam p α β γ δ = 0 := fun γ δ =>
    Classical.not_not.mp fun hne => hno ⟨γ, δ, hne⟩
  apply h
  conv_lhs => rw [p.as_sum]
  rw [show slice (∑ x ∈ p.support, MvPolynomial.monomial x (p.coeff x)) θ =
      ∑ x ∈ p.support, slice (MvPolynomial.monomial x (p.coeff x)) θ from map_sum (sliceHom θ) _ _]
  simp only [zcoeff, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hd_idx : d = biIdx
      (Sum.elim (fun j => d (Sum.inl (Sum.inl j))) (fun l => d (Sum.inl (Sum.inr l))))
      (Sum.elim (fun j => d (Sum.inr (Sum.inl j))) (fun l => d (Sum.inr (Sum.inr l)))) := by
    ext s; rcases s with (j | l) | (j | l) <;> rfl
  have hd : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) *
        zmonoParam (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j)))
          (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l))) := by
    rw [zmonoParam, zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
  rw [hd, slice_mul, slice_C, slice_zmonoParam, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
  change (p.coeff d * _) * zcoeff (zmono _ _) α β = 0
  rw [zcoeff_zmono]
  by_cases hab : (fun j => d (Sum.inl (Sum.inl j))) = α ∧ (fun j => d (Sum.inr (Sum.inl j))) = β
  · obtain ⟨rfl, rfl⟩ := hab
    have h0 := hall (fun l => d (Sum.inl (Sum.inr l))) (fun l => d (Sum.inr (Sum.inr l)))
    have hp0 : p.coeff d = 0 := by
      simpa [zcoeffParam, zcoeff, ← hd_idx] using h0
    simp [hp0]
  · simp [hab]

/-- At `θ = 0`, the `(α, β)`-coefficient of `Poly.slice p 0` is `zcoeffParam p α β 0 0`. -/
@[simp] theorem zcoeff_slice_zero (p : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) :
    zcoeff (slice p 0) α β = zcoeffParam p α β 0 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [show slice (∑ x ∈ p.support, MvPolynomial.monomial x (p.coeff x)) 0 =
      ∑ x ∈ p.support, slice (MvPolynomial.monomial x (p.coeff x)) 0 from map_sum (sliceHom 0) _ _]
  simp only [zcoeff, MvPolynomial.coeff_sum]
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (slice (MvPolynomial.monomial d (p.coeff d)) 0).coeff (biIdx α β) =
        if d = biIdx (Sum.elim α 0) (Sum.elim β 0) then p.coeff d else 0 := by
    intro d
    let α' : Fin n → ℕ := fun j => d (Sum.inl (Sum.inl j))
    let β' : Fin n → ℕ := fun j => d (Sum.inr (Sum.inl j))
    let γ' : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
    let δ' : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
    have hd_idx : d = biIdx (Sum.elim α' γ') (Sum.elim β' δ') := by
      ext s; rcases s with (j | l) | (j | l) <;> rfl
    have hd : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.C (p.coeff d) * zmonoParam α' β' γ' δ' := by
      rw [zmonoParam, zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
    rw [hd, slice_mul, slice_C, slice_zmonoParam, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
    change (p.coeff d * ((∏ l, (0 : ℂ) ^ γ' l) * (∏ l, conj (0 : ℂ) ^ δ' l))) *
        zcoeff (zmono α' β') α β = _
    rw [zcoeff_zmono]
    have h0pow : ((∏ l, (0 : ℂ) ^ γ' l) * (∏ l, conj (0 : ℂ) ^ δ' l)) =
        if γ' = 0 ∧ δ' = 0 then 1 else 0 := by
      simp only [map_zero]
      by_cases hγδ : γ' = 0 ∧ δ' = 0
      · obtain ⟨hγ, hδ⟩ := hγδ
        simp [hγ, hδ]
      · simp only [hγδ, ↓reduceIte]
        by_cases hγ : γ' = 0
        · have hδ : δ' ≠ 0 := fun h => hγδ ⟨hγ, h⟩
          obtain ⟨l, hl⟩ := Function.ne_iff.mp hδ
          have hp0 : (∏ m, (0 : ℂ) ^ δ' m) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ l) (zero_pow hl)
          rw [hp0, mul_zero]
        · obtain ⟨l, hl⟩ := Function.ne_iff.mp hγ
          have hp0 : (∏ m, (0 : ℂ) ^ γ' m) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ l) (zero_pow hl)
          rw [hp0, zero_mul]
    rw [h0pow]
    have hd_iff : (d = biIdx (Sum.elim α 0) (Sum.elim β 0)) ↔
        ((α' = α ∧ β' = β) ∧ (γ' = 0 ∧ δ' = 0)) := by
      constructor
      · intro heq
        refine ⟨⟨funext fun j => ?_, funext fun j => ?_⟩,
          ⟨funext fun l => ?_, funext fun l => ?_⟩⟩ <;>
          { change d _ = _; rw [heq]; rfl }
      · rintro ⟨⟨hα, hβ⟩, ⟨hγ, hδ⟩⟩
        ext s
        rcases s with (j | l) | (j | l)
        · exact congrFun hα j
        · exact congrFun hγ l
        · exact congrFun hβ j
        · exact congrFun hδ l
    simp only [hd_iff]
    by_cases hab : α' = α ∧ β' = β <;> by_cases hcd : γ' = 0 ∧ δ' = 0 <;> simp [hab, hcd]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hmem : biIdx (Sum.elim α 0) (Sum.elim β 0) ∈ p.support
  · simp [hmem, zcoeffParam, zcoeff]
  · simp only [hmem, ↓reduceIte, zcoeffParam, zcoeff]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-- If `p ∈ H(t; Λ*)`, then its slice at `θ = 0` satisfies `p(·, 0) ∈ H(t; Λ)`
(`c84:aux:W2-monomial` (f)). -/
theorem IsHomog.slice_zero {μ : Fin n → ℝ} {ε t : ℝ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHomog (paramWt μ ε) t) : (slice p 0).IsHomog μ t := by
  rw [isHomog_iff]
  intro α β hc
  rw [zcoeff_slice_zero] at hc
  have h := (isHomog_paramWt_iff μ ε t p).mp hp α β 0 0 hc
  simpa [wtParam_eq] using h

/-- If `p` is holomorphic in `z`, then every slice `Poly.slice p θ` is holomorphic on `ℂⁿ`. -/
theorem IsHolomorphicInZ.slice {p : Poly (Fin n ⊕ Fin N)} (hp : p.IsHolomorphicInZ) (θ : Cn N) :
    (slice p θ).IsHolomorphic := by
  intro α β hc
  obtain ⟨γ, δ, hγδ⟩ := exists_zcoeffParam_ne_zero_of_zcoeff_slice hc
  exact hp α β γ δ hγδ

end Poly

end ParamPoly

/-! ### Reductions for `N = 0` -/

section ZeroParam

variable {n : ℕ}

@[simp] theorem wirtDir_fin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Fin 0 → E) (γ δ : Fin 0 → ℕ) (f : E → ℂ) : wirtDir e γ δ f = f := rfl

/-- When `N = 0`, `wirtParam α β γ δ f (z, θ)` reduces unconditionally (with no smoothness
hypothesis) to `wirt α β (paramSlice f 0) z`. -/
theorem wirtParam_zero_right (α β : Fin n → ℕ) (γ δ : Fin 0 → ℕ)
    (f : Cn n × Cn 0 → ℂ) (z : Cn n) (θ : Cn 0) :
    wirtParam α β γ δ f (z, θ) = wirt α β (paramSlice f 0) z := by
  have hθ : θ = 0 := Subsingleton.elim θ 0
  subst hθ
  rw [wirtParam_def, wirtDir_fin_zero]
  have h := congrFun (wirtDir_comp_cle paramZeroEquiv Cn.e α β f) z
  exact h.symm

/-- When `N = 0`, `wtParam μ ε α β γ δ` reduces to `wt μ α β` (for every `ε : ℝ`). -/
@[simp] theorem wtParam_zero_right (μ : Fin n → ℝ) (ε : ℝ)
    (α β : Fin n → ℕ) (γ δ : Fin 0 → ℕ) :
    wtParam μ ε α β γ δ = wt μ α β := by
  simp [wtParam_eq]

namespace Poly

/-- Algebra isomorphism `Poly (Fin n ⊕ Fin 0) ≃ₐ[ℂ] Poly (Fin n)` for `N = 0`. -/
noncomputable def equivZero : Poly (Fin n ⊕ Fin 0) ≃ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.renameEquiv ℂ
    (Equiv.sumCongr (Equiv.sumEmpty (Fin n) (Fin 0)) (Equiv.sumEmpty (Fin n) (Fin 0)))

/-- When `N = 0`, every formal slice `Poly.slice p θ` coincides with `Poly.equivZero p`. -/
@[simp] theorem slice_eq_equivZero (p : Poly (Fin n ⊕ Fin 0)) (θ : Cn 0) :
    slice p θ = equivZero p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [equivZero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rw [slice_mul, map_mul, hp]
    congr 1
    rcases s with (j | l) | (j | l)
    · simp [slice, sliceHom, sliceVar, equivZero, z]
    · exact Fin.elim0 l
    · simp [slice, sliceHom, sliceVar, equivZero, zbar]
    · exact Fin.elim0 l

/-- When `N = 0`, `Poly.toFnParam p (z, θ)` reduces to `Poly.toFn (Poly.equivZero p) z`. -/
@[simp] theorem toFnParam_zero_right (p : Poly (Fin n ⊕ Fin 0)) (z : Cn n) (θ : Cn 0) :
    toFnParam p (z, θ) = toFn (equivZero p) z := by
  rw [← slice_eq_equivZero p θ, toFn_slice, paramSlice_apply]

@[simp] theorem toFnParam_equivZero_symm (q : Poly (Fin n)) (z : Cn n) (θ : Cn 0) :
    toFnParam (equivZero.symm q) (z, θ) = toFn q z := by
  rw [toFnParam_zero_right, AlgEquiv.apply_symm_apply]

@[simp] theorem zcoeffParam_zero_right (p : Poly (Fin n ⊕ Fin 0))
    (α β : Fin n → ℕ) (γ δ : Fin 0 → ℕ) :
    zcoeffParam p α β γ δ = zcoeff (equivZero p) α β := by
  have hγ : γ = 0 := Subsingleton.elim γ 0
  have hδ : δ = 0 := Subsingleton.elim δ 0
  subst hγ; subst hδ
  rw [← zcoeff_slice_zero, slice_eq_equivZero]

/-- When `N = 0`, `p ∈ H(t; Λ*)` iff `Poly.equivZero p ∈ H(t; Λ)`
(`c84:def:param-family`, `c84:aux:W2-monomial` (i)). -/
theorem isHomog_paramWt_zero_iff (μ : Fin n → ℝ) (ε t : ℝ) (p : Poly (Fin n ⊕ Fin 0)) :
    p.IsHomog (paramWt μ ε) t ↔ (equivZero p).IsHomog μ t := by
  rw [isHomog_paramWt_iff, isHomog_iff]
  constructor
  · intro h α β hc
    have hc' : zcoeffParam p α β 0 0 ≠ 0 := by simpa using hc
    simpa using h α β 0 0 hc'
  · intro h α β γ δ hc
    rw [wtParam_zero_right]
    apply h α β
    simpa using hc

theorem isHolomorphicInZ_zero_iff (p : Poly (Fin n ⊕ Fin 0)) :
    p.IsHolomorphicInZ ↔ (equivZero p).IsHolomorphic := by
  unfold IsHolomorphicInZ IsHolomorphic
  constructor
  · intro h α β hc
    exact h α β 0 0 (by simpa using hc)
  · intro h α β γ δ hc
    exact h α β (by simpa using hc)

end Poly

end ZeroParam

/-! ### `CVField` convenience constructors and local smoothness (`core-audit.md` §3.1) -/

section CVFieldHelpers

variable {n : ℕ}

/-- Build a complex vector field `∑ a_k ∂/∂z_k + ∑ b_k ∂/∂z̄_k` directly from its unconjugated
`(1,0)` and `(0,1)` coefficient tuples `a` and `b` (`core-audit.md` §3.1). -/
def CVField.ofCoeffs (a b : Fin n → Cn n → ℂ) : CVField n :=
  ⟨VField.ofCoeff a, VField.ofCoeff fun k z => conj (b k z)⟩

@[simp] theorem CVField.coeff_ofCoeffs (a b : Fin n → Cn n → ℂ) (k : Fin n) :
    (CVField.ofCoeffs a b).coeff k = a k := rfl

@[simp] theorem CVField.coeffBar_ofCoeffs (a b : Fin n → Cn n → ℂ) (k : Fin n) :
    (CVField.ofCoeffs a b).coeffBar k = b k := by
  funext z
  simp [CVField.ofCoeffs, CVField.coeffBar]

/-- `Z` is smooth near `x`: there is an open neighbourhood `U ∋ x` on which `Z` is smooth
(`c84:def:A-class` (2), `core-audit.md` §3.1). -/
def CVField.SmoothNear (Z : CVField n) (x : Cn n) : Prop :=
  ∃ U : Set (Cn n), IsOpen U ∧ x ∈ U ∧ Z.SmoothOn U

theorem CVField.smoothNear_iff (Z : CVField n) (x : Cn n) :
    Z.SmoothNear x ↔ Catlin.SmoothNear Z.hol x ∧ Catlin.SmoothNear Z.bar x := by
  constructor
  · rintro ⟨U, hU, hx, hhol, hbar⟩
    exact ⟨⟨U, hU, hx, hhol⟩, ⟨U, hU, hx, hbar⟩⟩
  · rintro ⟨⟨U₁, hU₁, hx₁, hhol⟩, ⟨U₂, hU₂, hx₂, hbar⟩⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
      hhol.mono Set.inter_subset_left, hbar.mono Set.inter_subset_right⟩

theorem CVField.smoothNear_iff_coeff (Z : CVField n) (x : Cn n) :
    Z.SmoothNear x ↔
      (∀ k, Catlin.SmoothNear (Z.coeff k) x) ∧ (∀ k, Catlin.SmoothNear (Z.coeffBar k) x) := by
  rw [CVField.smoothNear_iff]
  have hcomp : ∀ L : VField n,
      Catlin.SmoothNear L x ↔ ∀ k, Catlin.SmoothNear (L.coeff k) x := by
    intro L
    constructor
    · rintro ⟨U, hU, hx, hL⟩ k
      exact ⟨U, hU, hx, (VField.contDiffOn_iff_coeff L U).mp hL k⟩
    · intro hk
      choose U hU hx hUk using hk
      refine ⟨⋂ k, U k, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hx, ?_⟩
      rw [VField.contDiffOn_iff_coeff]
      intro k
      exact (hUk k).mono (Set.iInter_subset U k)
  rw [hcomp Z.hol, hcomp Z.bar]
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  constructor
  · rintro ⟨U, hU, hx, h⟩
    exact ⟨U, hU, hx, Complex.conjCLE.contDiff.comp_contDiffOn h⟩
  · rintro ⟨U, hU, hx, h⟩
    have heq : Z.bar.coeff k = fun z => conj (Z.coeffBar k z) := by
      funext z; simp [CVField.coeffBar, VField.coeff]
    rw [heq]
    exact ⟨U, hU, hx, Complex.conjCLE.contDiff.comp_contDiffOn h⟩

end CVFieldHelpers

end Catlin

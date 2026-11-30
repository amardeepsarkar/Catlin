import Mathlib
import CConvexGromov.Foundations.DbarComplex
import Catlin.Core.Basic

/-!
# Catlin.Core.Wirtinger

Wirtinger derivatives of functions that are only real-differentiable (blueprint
`c84:conv:W1-wirtinger` (1), `c87:conv:W5-setting` (1)).

* `dzDir v f x = ½ (Df(x)v − i Df(x)(iv))` and `dzbarDir v f x = ½ (Df(x)v + i Df(x)(iv))` on any
  complex normed space, `Df` the real Fréchet derivative. `dzDir` is `ℂ`-linear in `v`, `dzbarDir` is
  conjugate-linear in `v`.
* On `ℂⁿ`: `dz j f = ∂f/∂z_j`, `dzbar j f = ∂f/∂z̄_j`; these are the operators `dPartial`, `dbarPartial`
  of CConvexGromov (`dz_eq_dPartial`, `dzbar_eq_dbarPartial`).
* `wirt α β f = D^α D̄^β f = ∏_j ∂_{z_j}^{α_j} ∏_j ∂_{z̄_j}^{β_j} f`, applied in the order written (the
  `z̄`-derivatives first, `∂_{z_1}` outermost). `wirtDir e α β` is the same for a tuple of directions
  `e : Fin m → E`; mixed derivatives in `(z, θ)` on `ℂⁿ × ℂᴺ` are two nested `wirtDir`.

Junk values: all operators are total. Where `f` is not real-differentiable, `fderiv` is `0`, hence so
are `dz`, `dzbar`. The order of the iterated derivatives matters only for functions that are not
smooth.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

section Dir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Wirtinger derivative `∂_v f (x) = ½ (Df(x)v − i Df(x)(iv))` in the direction `v`. -/
noncomputable def dzDir (v : E) (f : E → ℂ) (x : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x v - Complex.I * fderiv ℝ f x (Complex.I • v))

/-- The Wirtinger derivative `∂̄_v f (x) = ½ (Df(x)v + i Df(x)(iv))` in the direction `v`. -/
noncomputable def dzbarDir (v : E) (f : E → ℂ) (x : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v))

/-- `D^α D̄^β` along a tuple of directions `e`: `∏_j ∂_{e_j}^{α_j} ∏_j ∂̄_{e_j}^{β_j} f`, applied in the
order written. -/
noncomputable def wirtDir {m : ℕ} (e : Fin m → E) (α β : Fin m → ℕ) (f : E → ℂ) : E → ℂ :=
  (List.finRange m).foldr (fun j g => (dzDir (e j))^[α j] g)
    ((List.finRange m).foldr (fun j g => (dzbarDir (e j))^[β j] g) f)

theorem dzDir_add_dzbarDir (v : E) (f : E → ℂ) (x : E) :
    dzDir v f x + dzbarDir v f x = fderiv ℝ f x v := by
  simp only [dzDir, dzbarDir]; ring

/-- `∂_v` is additive in `v`. -/
theorem dzDir_add_dir (v w : E) (f : E → ℂ) (x : E) :
    dzDir (v + w) f x = dzDir v f x + dzDir w f x := by
  simp only [dzDir, smul_add, map_add]; ring

/-- `∂_v` is `ℂ`-homogeneous in `v`. -/
theorem dzDir_smul_dir (c : ℂ) (v : E) (f : E → ℂ) (x : E) :
    dzDir (c • v) f x = c * dzDir v f x := by
  have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  have hc' : Complex.I • (c • v) = (c.re : ℝ) • (Complex.I • v) - (c.im : ℝ) • v := by
    rw [hc, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ), smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  simp only [dzDir]
  rw [hc', hc]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `∂̄_v` is additive in `v`. -/
theorem dzbarDir_add_dir (v w : E) (f : E → ℂ) (x : E) :
    dzbarDir (v + w) f x = dzbarDir v f x + dzbarDir w f x := by
  simp only [dzbarDir, smul_add, map_add]; ring

/-- `∂̄_v` is conjugate-homogeneous in `v`. -/
theorem dzbarDir_smul_dir (c : ℂ) (v : E) (f : E → ℂ) (x : E) :
    dzbarDir (c • v) f x = conj c * dzbarDir v f x := by
  have hc : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul]
  have hc' : Complex.I • (c • v) = (c.re : ℝ) • (Complex.I • v) - (c.im : ℝ) • v := by
    rw [hc, smul_add, smul_comm Complex.I (c.re : ℝ), smul_comm Complex.I (c.im : ℝ), smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  have hconj : conj c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [dzbarDir]
  rw [hc', hc, hconj]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Conjugation exchanges `∂_v` and `∂̄_v`: `conj (∂_v f) = ∂̄_v (conj f)`. No smoothness is needed. -/
theorem conj_dzDir (v : E) (f : E → ℂ) (x : E) :
    conj (dzDir v f x) = dzbarDir v (fun y => conj (f y)) x := by
  have h : ∀ w : E, fderiv ℝ (fun y => conj (f y)) x w = conj (fderiv ℝ f x w) := by
    intro w
    have := Complex.conjCLE.comp_fderiv (f := f) (x := x)
    have h2 : fderiv ℝ (fun y => conj (f y)) x = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x) :=
      this
    rw [h2]; rfl
  simp only [dzDir, dzbarDir, h, map_mul, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

theorem conj_dzbarDir (v : E) (f : E → ℂ) (x : E) :
    conj (dzbarDir v f x) = dzDir v (fun y => conj (f y)) x := by
  have h := conj_dzDir v (fun y => conj (f y)) x
  simp only [Complex.conj_conj] at h
  rw [← h, Complex.conj_conj]

@[simp] theorem wirtDir_zero {m : ℕ} (e : Fin m → E) (f : E → ℂ) : wirtDir e 0 0 f = f := by
  have h : ∀ (l : List (Fin m)) (D : E → (E → ℂ) → E → ℂ) (g : E → ℂ),
      l.foldr (fun j g => (D (e j))^[(0 : Fin m → ℕ) j] g) g = g := by
    intro l D g
    induction l with
    | nil => rfl
    | cons a l ih => simp
  simp only [wirtDir, h]

end Dir

section Coord

variable {n : ℕ}

/-- `∂f/∂z_j = ½ (∂f/∂x_j − i ∂f/∂y_j)`. -/
noncomputable def dz (j : Fin n) (f : Cn n → ℂ) (x : Cn n) : ℂ := dzDir (Cn.e j) f x

/-- `∂f/∂z̄_j = ½ (∂f/∂x_j + i ∂f/∂y_j)`. -/
noncomputable def dzbar (j : Fin n) (f : Cn n → ℂ) (x : Cn n) : ℂ := dzbarDir (Cn.e j) f x

/-- `D^α D̄^β f = ∏_j ∂_{z_j}^{α_j} ∏_j ∂_{z̄_j}^{β_j} f` (blueprint `c84:conv:W1-wirtinger` (1)). -/
noncomputable def wirt (α β : Fin n → ℕ) (f : Cn n → ℂ) : Cn n → ℂ :=
  wirtDir (fun j => Cn.e j) α β f

theorem I_smul_e (j : Fin n) : Complex.I • (Cn.e j : Cn n) = EuclideanSpace.single j Complex.I := by
  apply Cn.ext
  intro k
  simp [Cn.e]

/-- `dz` is CConvexGromov's `dPartial`. -/
theorem dz_eq_dPartial (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    dz j f x = CConvexGromov.dPartial j f x := by
  simp only [dz, dzDir, CConvexGromov.dPartial, I_smul_e]

/-- `dzbar` is CConvexGromov's `dbarPartial`. -/
theorem dzbar_eq_dbarPartial (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    dzbar j f x = CConvexGromov.dbarPartial j f x := by
  simp only [dzbar, dzbarDir, CConvexGromov.dbarPartial, I_smul_e]

theorem Cn.eq_sum_smul_e (v : Cn n) : v = ∑ j, v j • (Cn.e j : Cn n) := by
  apply Cn.ext
  intro k
  simp [Cn.e, Pi.single_apply]

/-- `∂_v f = ∑_j (∂f/∂z_j) v_j`: the action of the `(1,0)` vector `v` on `f`. No smoothness needed. -/
theorem dzDir_eq_sum (v : Cn n) (f : Cn n → ℂ) (x : Cn n) :
    dzDir v f x = ∑ j, dz j f x * v j := by
  have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
      dzDir (∑ j ∈ s, c j • (Cn.e j : Cn n)) f x = ∑ j ∈ s, dz j f x * c j := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp [dzDir]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dzDir_add_dir, dzDir_smul_dir, ih, dz, mul_comm]
  conv_lhs => rw [Cn.eq_sum_smul_e v]
  exact key Finset.univ fun j => v j

/-- `∂̄_v f = ∑_j (∂f/∂z̄_j) conj(v_j)`: the action of the `(0,1)` vector `v̄` on `f`. -/
theorem dzbarDir_eq_sum (v : Cn n) (f : Cn n → ℂ) (x : Cn n) :
    dzbarDir v f x = ∑ j, dzbar j f x * conj (v j) := by
  have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
      dzbarDir (∑ j ∈ s, c j • (Cn.e j : Cn n)) f x = ∑ j ∈ s, dzbar j f x * conj (c j) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp [dzbarDir]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dzbarDir_add_dir, dzbarDir_smul_dir, ih, dzbar,
        mul_comm]
  conv_lhs => rw [Cn.eq_sum_smul_e v]
  exact key Finset.univ fun j => v j

/-- `conj (∂f/∂z_j) = ∂(conj f)/∂z̄_j`. -/
theorem conj_dz (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    conj (dz j f x) = dzbar j (fun y => conj (f y)) x := conj_dzDir _ f x

/-- `conj (∂f/∂z̄_j) = ∂(conj f)/∂z_j`. -/
theorem conj_dzbar (j : Fin n) (f : Cn n → ℂ) (x : Cn n) :
    conj (dzbar j f x) = dz j (fun y => conj (f y)) x := conj_dzbarDir _ f x

@[simp] theorem wirt_zero (f : Cn n → ℂ) : wirt 0 0 f = f := wirtDir_zero _ f

/-- If `f` is smooth on the open set `U`, so is `∂f/∂z_j`. -/
theorem _root_.ContDiffOn.dz {f : Cn n → ℂ} {U : Set (Cn n)} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (j : Fin n) : ContDiffOn ℝ ∞ (dz j f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ v : Cn n, ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U := fun v =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dz Catlin.dzDir
  exact contDiffOn_const.mul ((h2 _).sub (contDiffOn_const.mul (h2 _)))

/-- If `f` is smooth on the open set `U`, so is `∂f/∂z̄_j`. -/
theorem _root_.ContDiffOn.dzbar {f : Cn n → ℂ} {U : Set (Cn n)} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (j : Fin n) : ContDiffOn ℝ ∞ (dzbar j f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ v : Cn n, ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U := fun v =>
    h1.clm_apply contDiffOn_const
  unfold Catlin.dzbar Catlin.dzbarDir
  exact contDiffOn_const.mul ((h2 _).add (contDiffOn_const.mul (h2 _)))

/-- `dz`, `dzbar` at `x` depend only on the germ of `f` at `x`. -/
theorem dz_congr_of_eventuallyEq {f g : Cn n → ℂ} {x : Cn n} (h : f =ᶠ[nhds x] g) (j : Fin n) :
    dz j f x = dz j g x := by
  simp only [dz, dzDir, h.fderiv_eq]

theorem dzbar_congr_of_eventuallyEq {f g : Cn n → ℂ} {x : Cn n} (h : f =ᶠ[nhds x] g) (j : Fin n) :
    dzbar j f x = dzbar j g x := by
  simp only [dzbar, dzbarDir, h.fderiv_eq]

end Coord

end Catlin

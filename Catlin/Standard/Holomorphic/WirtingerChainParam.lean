import Mathlib
import Catlin.Core.Param
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Standard.Holomorphic.WirtingerChainParam

General Wirtinger chain rules into `ℂᵐ` and `ℂᵐ × ℂᴹ` from arbitrary complex normed spaces,
parameter-space (`ℂⁿ × ℂᴺ`) Wirtinger calculus and chain rules for `dzParam`, `dzbarParam`,
`dtheta`, and `dthetabar` (`Catlin/Core/Param.lean`), Cauchy–Riemann characterizations and
smoothness of holomorphic maps on `ℂⁿ × ℂᴺ`, `Poly.IsHolomorphicInZ` / `Poly.IsHolomorphic`
bridges, and automatic holomorphy in `(w, θ)` of fiberwise right inverses `T(Ψ(w, θ), θ) = w`.

Shared library support for `found:wirtinger-chain`, `found:wirtinger-chain-rule`, `c84:lem:9.1`
(`W2b`), `c84:aux:W3-hol-normalization` (`W3c`), and `W2a` parameter-family calculus.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Single-sum and conjugated Wirtinger chain rules into `ℂᵐ` -/

section SpaceToCnChain

private theorem fderiv_real_coord_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {F : E → Cn m} {x : E} (hF : DifferentiableAt ℝ F x) (u : E) (i : Fin m) :
    (fderiv ℝ F x u) i = fderiv ℝ (fun y => F y i) x u := by
  let projR : Cn m →L[ℝ] ℂ := (EuclideanSpace.proj i : Cn m →L[ℂ] ℂ).restrictScalars ℝ
  have hi : HasFDerivAt (fun y => F y i) (projR.comp (fderiv ℝ F x)) x :=
    projR.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hi.fderiv]
  rfl

/-- Directional Wirtinger chain rule for `∂_v (f ∘ F)` where `F : E → ℂᵐ` is defined on an
arbitrary complex normed space `E` and `f : ℂᵐ → ℂ` (`f` and `F` real-differentiable). -/
theorem dzDir_comp_cn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {F : E → Cn m} {f : Cn m → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f (F x)) (hF : DifferentiableAt ℝ F x) (v : E) :
    dzDir v (f ∘ F) x =
      ∑ i : Fin m,
        (dz i f (F x) * dzDir v (fun y => F y i) x +
          dzbar i f (F x) * dzDir v (fun y => conj (F y i)) x) := by
  have hcomp : ∀ u : E, fderiv ℝ (f ∘ F) x u =
      ∑ i : Fin m, dz i f (F x) * fderiv ℝ (fun y => F y i) x u +
      ∑ i : Fin m, dzbar i f (F x) * conj (fderiv ℝ (fun y => F y i) x u) := by
    intro u
    rw [fderiv_comp x hf hF, ContinuousLinearMap.comp_apply, ← dzDir_add_dzbarDir,
      dzDir_eq_sum, dzbarDir_eq_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [fderiv_real_coord_space hF]
    · rw [fderiv_real_coord_space hF]
  have hbar : ∀ i : Fin m,
      dzDir v (fun y => conj (F y i)) x =
        (1 / 2 : ℂ) * (conj (fderiv ℝ (fun y => F y i) x v) -
          Complex.I * conj (fderiv ℝ (fun y => F y i) x (Complex.I • v))) := by
    intro i
    rw [← conj_dzbarDir]
    simp only [dzbarDir, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  calc dzDir v (f ∘ F) x
      = (1 / 2 : ℂ) * (fderiv ℝ (f ∘ F) x v - Complex.I * fderiv ℝ (f ∘ F) x (Complex.I • v)) := rfl
    _ = ∑ i : Fin m, (dz i f (F x) * dzDir v (fun y => F y i) x +
          dzbar i f (F x) * dzDir v (fun y => conj (F y i)) x) := by
        rw [hcomp v, hcomp (Complex.I • v)]
        simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hbar i, dzDir]
        ring

/-- Directional Wirtinger chain rule for `∂̄_v (f ∘ F)` where `F : E → ℂᵐ` is defined on an
arbitrary complex normed space `E` and `f : ℂᵐ → ℂ` (`f` and `F` real-differentiable). -/
theorem dzbarDir_comp_cn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    {F : E → Cn m} {f : Cn m → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f (F x)) (hF : DifferentiableAt ℝ F x) (v : E) :
    dzbarDir v (f ∘ F) x =
      ∑ i : Fin m,
        (dz i f (F x) * dzbarDir v (fun y => F y i) x +
          dzbar i f (F x) * dzbarDir v (fun y => conj (F y i)) x) := by
  have hcomp : ∀ u : E, fderiv ℝ (f ∘ F) x u =
      ∑ i : Fin m, dz i f (F x) * fderiv ℝ (fun y => F y i) x u +
      ∑ i : Fin m, dzbar i f (F x) * conj (fderiv ℝ (fun y => F y i) x u) := by
    intro u
    rw [fderiv_comp x hf hF, ContinuousLinearMap.comp_apply, ← dzDir_add_dzbarDir,
      dzDir_eq_sum, dzbarDir_eq_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [fderiv_real_coord_space hF]
    · rw [fderiv_real_coord_space hF]
  have hbar : ∀ i : Fin m,
      dzbarDir v (fun y => conj (F y i)) x =
        (1 / 2 : ℂ) * (conj (fderiv ℝ (fun y => F y i) x v) +
          Complex.I * conj (fderiv ℝ (fun y => F y i) x (Complex.I • v))) := by
    intro i
    rw [← conj_dzDir]
    simp only [dzDir, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  calc dzbarDir v (f ∘ F) x
      = (1 / 2 : ℂ) * (fderiv ℝ (f ∘ F) x v + Complex.I * fderiv ℝ (f ∘ F) x (Complex.I • v)) := rfl
    _ = ∑ i : Fin m, (dz i f (F x) * dzbarDir v (fun y => F y i) x +
          dzbar i f (F x) * dzbarDir v (fun y => conj (F y i)) x) := by
        rw [hcomp v, hcomp (Complex.I • v)]
        simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hbar i, dzbarDir]
        ring

/-- Single-sum coordinate Wirtinger chain rule for `∂_{y_q}(f ∘ F)` on `ℂᵏ → ℂᵐ`. -/
theorem dz_comp_sum {k m : ℕ} {F : Cn k → Cn m} {f : Cn m → ℂ} {y : Cn k}
    (hf : DifferentiableAt ℝ f (F y)) (hF : DifferentiableAt ℝ F y) (q : Fin k) :
    dz q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dz q (fun w => F w i) y +
          dzbar i f (F y) * dz q (fun w => conj (F w i)) y) :=
  dzDir_comp_cn hf hF (Cn.e q)

/-- Single-sum coordinate Wirtinger chain rule for `∂_{ȳ_q}(f ∘ F)` on `ℂᵏ → ℂᵐ`. -/
theorem dzbar_comp_sum {k m : ℕ} {F : Cn k → Cn m} {f : Cn m → ℂ} {y : Cn k}
    (hf : DifferentiableAt ℝ f (F y)) (hF : DifferentiableAt ℝ F y) (q : Fin k) :
    dzbar q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dzbar q (fun w => F w i) y +
          dzbar i f (F y) * dzbar q (fun w => conj (F w i)) y) :=
  dzbarDir_comp_cn hf hF (Cn.e q)

/-- `∂_{y_q} ḡ = conj (∂_{ȳ_q} g)` (symmetric form of `conj_dzbar`). -/
theorem dz_conj_eq_conj_dzbar {k : ℕ} (q : Fin k) (g : Cn k → ℂ) (y : Cn k) :
    dz q (fun w => conj (g w)) y = conj (dzbar q g y) :=
  (conj_dzbar q g y).symm

/-- `∂_{ȳ_q} ḡ = conj (∂_{y_q} g)` (symmetric form of `conj_dz`). -/
theorem dzbar_conj_eq_conj_dz {k : ℕ} (q : Fin k) (g : Cn k → ℂ) (y : Cn k) :
    dzbar q (fun w => conj (g w)) y = conj (dz q g y) :=
  (conj_dz q g y).symm

/-- Coordinate Wirtinger chain rule for `∂_{y_q}(f ∘ F)` with `∂_{y_q} F̄_i` rewritten as
`conj (∂_{ȳ_q} F_i)`. -/
theorem dz_comp_conj {k m : ℕ} {F : Cn k → Cn m} {f : Cn m → ℂ} {y : Cn k}
    (hf : DifferentiableAt ℝ f (F y)) (hF : DifferentiableAt ℝ F y) (q : Fin k) :
    dz q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dz q (fun w => F w i) y +
          dzbar i f (F y) * conj (dzbar q (fun w => F w i) y)) := by
  rw [dz_comp_sum hf hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_conj_eq_conj_dzbar]

/-- Coordinate Wirtinger chain rule for `∂_{ȳ_q}(f ∘ F)` with `∂_{ȳ_q} F̄_i` rewritten as
`conj (∂_{y_q} F_i)`. -/
theorem dzbar_comp_conj {k m : ℕ} {F : Cn k → Cn m} {f : Cn m → ℂ} {y : Cn k}
    (hf : DifferentiableAt ℝ f (F y)) (hF : DifferentiableAt ℝ F y) (q : Fin k) :
    dzbar q (f ∘ F) y =
      ∑ i : Fin m,
        (dz i f (F y) * dzbar q (fun w => F w i) y +
          dzbar i f (F y) * conj (dz q (fun w => F w i) y)) := by
  rw [dzbar_comp_sum hf hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dzbar_conj_eq_conj_dz]

end SpaceToCnChain

/-! ### Parameter-space (`ℂⁿ × ℂᴺ`) Wirtinger calculus, commutation, and Cauchy–Riemann -/

section ParamCalculus

variable {n N : ℕ}

private theorem fderiv_comp_snd (g : Cn N → ℂ) (x : Cn n × Cn N) (v : Cn n × Cn N) :
    fderiv ℝ (fun y : Cn n × Cn N => g y.2) x v = fderiv ℝ g x.2 v.2 := by
  by_cases hg : DifferentiableAt ℝ g x.2
  · have hsnd : HasFDerivAt (fun y : Cn n × Cn N => y.2)
        (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)) x :=
      (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)).hasFDerivAt
    have hfd : HasFDerivAt (fun y : Cn n × Cn N => g y.2)
        ((fderiv ℝ g x.2).comp (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))) x :=
      hg.hasFDerivAt.comp x hsnd
    exact DFunLike.congr_fun hfd.fderiv v
  · have hng : ¬DifferentiableAt ℝ (fun y : Cn n × Cn N => g y.2) x := by
      intro hd
      apply hg
      have hmk : HasFDerivAt (fun θ : Cn N => (x.1, θ))
          (ContinuousLinearMap.inr ℝ (Cn n) (Cn N)) x.2 :=
        (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
      have hd' : DifferentiableAt ℝ (fun y : Cn n × Cn N => g y.2) (x.1, x.2) := hd
      exact (hd'.hasFDerivAt.comp x.2 hmk).differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]
    rfl

@[simp] theorem dzParam_snd (j : Fin n) (g : Cn N → ℂ) (x : Cn n × Cn N) :
    dzParam j (fun y : Cn n × Cn N => g y.2) x = 0 := by
  simp [dzParam, dzDir, ez_def, fderiv_comp_snd]

@[simp] theorem dzbarParam_snd (j : Fin n) (g : Cn N → ℂ) (x : Cn n × Cn N) :
    dzbarParam j (fun y : Cn n × Cn N => g y.2) x = 0 := by
  simp [dzbarParam, dzbarDir, ez_def, fderiv_comp_snd]

@[simp] theorem dtheta_snd (l : Fin N) (g : Cn N → ℂ) (x : Cn n × Cn N) :
    dtheta l (fun y : Cn n × Cn N => g y.2) x = dz l g x.2 := by
  simp [dtheta, dz, dzDir, etheta_def, fderiv_comp_snd]

@[simp] theorem dthetabar_snd (l : Fin N) (g : Cn N → ℂ) (x : Cn n × Cn N) :
    dthetabar l (fun y : Cn n × Cn N => g y.2) x = dzbar l g x.2 := by
  simp [dthetabar, dzbar, dzbarDir, etheta_def, fderiv_comp_snd]

@[simp] theorem dzParam_const (j : Fin n) (c : ℂ) (x : Cn n × Cn N) :
    dzParam j (fun _ => c) x = 0 :=
  dzDir_const (ez j) c x

@[simp] theorem dzbarParam_const (j : Fin n) (c : ℂ) (x : Cn n × Cn N) :
    dzbarParam j (fun _ => c) x = 0 :=
  dzbarDir_const (ez j) c x

@[simp] theorem dtheta_const (l : Fin N) (c : ℂ) (x : Cn n × Cn N) :
    dtheta l (fun _ => c) x = 0 :=
  dzDir_const (etheta l) c x

@[simp] theorem dthetabar_const (l : Fin N) (c : ℂ) (x : Cn n × Cn N) :
    dthetabar l (fun _ => c) x = 0 :=
  dzbarDir_const (etheta l) c x

@[simp] theorem dzParam_coord_fst (j k : Fin n) (x : Cn n × Cn N) :
    dzParam j (fun y : Cn n × Cn N => y.1 k) x = if k = j then 1 else 0 :=
  (dzParam_fst j (fun z : Cn n => z k) x).trans (dz_coord j k x.1)

@[simp] theorem dzbarParam_coord_fst (j k : Fin n) (x : Cn n × Cn N) :
    dzbarParam j (fun y : Cn n × Cn N => y.1 k) x = 0 :=
  (dzbarParam_fst j (fun z : Cn n => z k) x).trans (dzbar_coord j k x.1)

@[simp] theorem dtheta_coord_snd (l m : Fin N) (x : Cn n × Cn N) :
    dtheta l (fun y : Cn n × Cn N => y.2 m) x = if m = l then 1 else 0 :=
  (dtheta_snd l (fun θ : Cn N => θ m) x).trans (dz_coord l m x.2)

@[simp] theorem dthetabar_coord_snd (l m : Fin N) (x : Cn n × Cn N) :
    dthetabar l (fun y : Cn n × Cn N => y.2 m) x = 0 :=
  (dthetabar_snd l (fun θ : Cn N => θ m) x).trans (dzbar_coord l m x.2)

theorem conj_dzParam (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    conj (dzParam j f x) = dzbarParam j (fun y => conj (f y)) x :=
  conj_dzDir (ez j) f x

theorem conj_dzbarParam (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    conj (dzbarParam j f x) = dzParam j (fun y => conj (f y)) x :=
  conj_dzbarDir (ez j) f x

theorem conj_dtheta (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    conj (dtheta l f x) = dthetabar l (fun y => conj (f y)) x :=
  conj_dzDir (etheta l) f x

theorem conj_dthetabar (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    conj (dthetabar l f x) = dtheta l (fun y => conj (f y)) x :=
  conj_dzbarDir (etheta l) f x

theorem dzParam_conj (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dzParam j (fun y => conj (f y)) x = conj (dzbarParam j f x) :=
  (conj_dzbarParam j f x).symm

theorem dzbarParam_conj (j : Fin n) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dzbarParam j (fun y => conj (f y)) x = conj (dzParam j f x) :=
  (conj_dzParam j f x).symm

theorem dtheta_conj (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dtheta l (fun y => conj (f y)) x = conj (dthetabar l f x) :=
  (conj_dthetabar l f x).symm

theorem dthetabar_conj (l : Fin N) (f : Cn n × Cn N → ℂ) (x : Cn n × Cn N) :
    dthetabar l (fun y => conj (f y)) x = conj (dtheta l f x) :=
  (conj_dtheta l f x).symm

theorem dzbarParam_cplx (j : Fin n) (r : Cn n × Cn N → ℝ) (x : Cn n × Cn N) :
    dzbarParam j (cplx r) x = conj (dzParam j (cplx r) x) :=
  dzbarDir_cplx (ez j) r x

theorem dthetabar_cplx (l : Fin N) (r : Cn n × Cn N → ℝ) (x : Cn n × Cn N) :
    dthetabar l (cplx r) x = conj (dtheta l (cplx r) x) :=
  dzbarDir_cplx (etheta l) r x

theorem dzParam_congr_of_eventuallyEq {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (h : f =ᶠ[nhds x] g) (j : Fin n) :
    dzParam j f x = dzParam j g x :=
  dzDir_congr_of_eventuallyEq h (ez j)

theorem dzbarParam_congr_of_eventuallyEq {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (h : f =ᶠ[nhds x] g) (j : Fin n) :
    dzbarParam j f x = dzbarParam j g x :=
  dzbarDir_congr_of_eventuallyEq h (ez j)

theorem dtheta_congr_of_eventuallyEq {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (h : f =ᶠ[nhds x] g) (l : Fin N) :
    dtheta l f x = dtheta l g x :=
  dzDir_congr_of_eventuallyEq h (etheta l)

theorem dthetabar_congr_of_eventuallyEq {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (h : f =ᶠ[nhds x] g) (l : Fin N) :
    dthetabar l f x = dthetabar l g x :=
  dzbarDir_congr_of_eventuallyEq h (etheta l)

theorem _root_.ContDiffOn.dzParam {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (j : Fin n) :
    ContDiffOn ℝ ∞ (dzParam j f) U :=
  hf.dzDir hU (ez j)

theorem _root_.ContDiffOn.dzbarParam {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (j : Fin n) :
    ContDiffOn ℝ ∞ (dzbarParam j f) U :=
  hf.dzbarDir hU (ez j)

theorem _root_.ContDiffOn.dtheta {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (l : Fin N) :
    ContDiffOn ℝ ∞ (dtheta l f) U :=
  hf.dzDir hU (etheta l)

theorem _root_.ContDiffOn.dthetabar {f : Cn n × Cn N → ℂ} {U : Set (Cn n × Cn N)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (l : Fin N) :
    ContDiffOn ℝ ∞ (dthetabar l f) U :=
  hf.dzbarDir hU (etheta l)

theorem dzParam_add {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzParam j (fun y => f y + g y) x = dzParam j f x + dzParam j g x :=
  dzDir_add hf hg (ez j)

theorem dzbarParam_add {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzbarParam j (fun y => f y + g y) x = dzbarParam j f x + dzbarParam j g x :=
  dzbarDir_add hf hg (ez j)

theorem dtheta_add {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dtheta l (fun y => f y + g y) x = dtheta l f x + dtheta l g x :=
  dzDir_add hf hg (etheta l)

theorem dthetabar_add {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dthetabar l (fun y => f y + g y) x = dthetabar l f x + dthetabar l g x :=
  dzbarDir_add hf hg (etheta l)

theorem dzParam_sub {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzParam j (fun y => f y - g y) x = dzParam j f x - dzParam j g x :=
  dzDir_sub hf hg (ez j)

theorem dzbarParam_sub {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzbarParam j (fun y => f y - g y) x = dzbarParam j f x - dzbarParam j g x :=
  dzbarDir_sub hf hg (ez j)

theorem dtheta_sub {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dtheta l (fun y => f y - g y) x = dtheta l f x - dtheta l g x :=
  dzDir_sub hf hg (etheta l)

theorem dthetabar_sub {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dthetabar l (fun y => f y - g y) x = dthetabar l f x - dthetabar l g x :=
  dzbarDir_sub hf hg (etheta l)

theorem dzParam_const_mul {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (c : ℂ) (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    dzParam j (fun y => c * f y) x = c * dzParam j f x :=
  dzDir_const_mul c hf (ez j)

theorem dzbarParam_const_mul {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (c : ℂ) (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    dzbarParam j (fun y => c * f y) x = c * dzbarParam j f x :=
  dzbarDir_const_mul c hf (ez j)

theorem dtheta_const_mul {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (c : ℂ) (hf : DifferentiableAt ℝ f x) (l : Fin N) :
    dtheta l (fun y => c * f y) x = c * dtheta l f x :=
  dzDir_const_mul c hf (etheta l)

theorem dthetabar_const_mul {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (c : ℂ) (hf : DifferentiableAt ℝ f x) (l : Fin N) :
    dthetabar l (fun y => c * f y) x = c * dthetabar l f x :=
  dzbarDir_const_mul c hf (etheta l)

theorem dzParam_mul {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzParam j (fun y => f y * g y) x = dzParam j f x * g x + f x * dzParam j g x :=
  dzDir_mul hf hg (ez j)

theorem dzbarParam_mul {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dzbarParam j (fun y => f y * g y) x = dzbarParam j f x * g x + f x * dzbarParam j g x :=
  dzbarDir_mul hf hg (ez j)

theorem dtheta_mul {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dtheta l (fun y => f y * g y) x = dtheta l f x * g x + f x * dtheta l g x :=
  dzDir_mul hf hg (etheta l)

theorem dthetabar_mul {f g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (l : Fin N) :
    dthetabar l (fun y => f y * g y) x = dthetabar l f x * g x + f x * dthetabar l g x :=
  dzbarDir_mul hf hg (etheta l)

theorem dzParam_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (j : Fin n) :
    dzParam j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dzParam j (F i) x :=
  dzDir_finset_sum s hF (ez j)

theorem dzbarParam_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Cn n × Cn N → ℂ}
    {x : Cn n × Cn N} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (j : Fin n) :
    dzbarParam j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dzbarParam j (F i) x :=
  dzbarDir_finset_sum s hF (ez j)

theorem dtheta_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (l : Fin N) :
    dtheta l (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dtheta l (F i) x :=
  dzDir_finset_sum s hF (etheta l)

theorem dthetabar_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Cn n × Cn N → ℂ}
    {x : Cn n × Cn N} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (l : Fin N) :
    dthetabar l (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, dthetabar l (F i) x :=
  dzbarDir_finset_sum s hF (etheta l)

/-! #### Pointwise second-order commutation on `ℂⁿ × ℂᴺ` -/

theorem dzParam_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dzParam j (dzParam k f) x = dzParam k (dzParam j f) x :=
  dzDir_comm hf (ez j) (ez k)

theorem dzbarParam_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dzbarParam j (dzbarParam k f) x = dzbarParam k (dzbarParam j f) x :=
  dzbarDir_comm hf (ez j) (ez k)

theorem dtheta_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (l m : Fin N) :
    dtheta l (dtheta m f) x = dtheta m (dtheta l f) x :=
  dzDir_comm hf (etheta l) (etheta m)

theorem dthetabar_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (l m : Fin N) :
    dthetabar l (dthetabar m f) x = dthetabar m (dthetabar l f) x :=
  dzbarDir_comm hf (etheta l) (etheta m)

theorem dzParam_dzbarParam_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j k : Fin n) :
    dzParam j (dzbarParam k f) x = dzbarParam k (dzParam j f) x :=
  dzDir_dzbarDir_comm hf (ez j) (ez k)

theorem dtheta_dthetabar_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (l m : Fin N) :
    dtheta l (dthetabar m f) x = dthetabar m (dtheta l f) x :=
  dzDir_dzbarDir_comm hf (etheta l) (etheta m)

theorem dzParam_dtheta_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin n) (l : Fin N) :
    dzParam j (dtheta l f) x = dtheta l (dzParam j f) x :=
  dzDir_comm hf (ez j) (etheta l)

theorem dzParam_dthetabar_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin n) (l : Fin N) :
    dzParam j (dthetabar l f) x = dthetabar l (dzParam j f) x :=
  dzDir_dzbarDir_comm hf (ez j) (etheta l)

theorem dzbarParam_dtheta_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin n) (l : Fin N) :
    dzbarParam j (dtheta l f) x = dtheta l (dzbarParam j f) x :=
  (dzDir_dzbarDir_comm hf (etheta l) (ez j)).symm

theorem dzbarParam_dthetabar_comm {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin n) (l : Fin N) :
    dzbarParam j (dthetabar l f) x = dthetabar l (dzbarParam j f) x :=
  dzbarDir_comm hf (ez j) (etheta l)

/-! #### Smoothness and Cauchy–Riemann characterizations on `ℂⁿ × ℂᴺ` -/

/-- Any `ℂ`-differentiable map on an open subset of `ℂⁿ × ℂᴺ` into a complex Banach space is
complex `C^∞` on `V`. -/
theorem _root_.DifferentiableOn.contDiffOn_complex_param {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {V : Set (Cn n × Cn N)} {g : Cn n × Cn N → G}
    (hg : DifferentiableOn ℂ g V) (hV : IsOpen V) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℂ k g V := by
  let V' : Set (Cn (n + N)) := paramEquiv.symm ⁻¹' V
  have hV' : IsOpen V' := hV.preimage paramEquiv.symm.continuous
  have hg' : DifferentiableOn ℂ (g ∘ paramEquiv.symm) V' :=
    hg.comp paramEquiv.symm.differentiableOn fun _ hy => hy
  have hc' : ContDiffOn ℂ k (g ∘ paramEquiv.symm) V' := hg'.contDiffOn_complex hV' hk
  have heq : g = (g ∘ paramEquiv.symm) ∘ paramEquiv := funext fun x => by simp
  rw [heq]
  exact hc'.comp paramEquiv.contDiff.contDiffOn fun x hx => by simp [V', hx]

/-- Any `ℂ`-differentiable map on an open subset of `ℂⁿ × ℂᴺ` into a complex Banach space is
real `C^∞` on `V`. -/
theorem _root_.DifferentiableOn.contDiffOn_real_param {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {V : Set (Cn n × Cn N)} {g : Cn n × Cn N → G}
    (hg : DifferentiableOn ℂ g V) (hV : IsOpen V) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℝ k g V :=
  (hg.contDiffOn_complex_param hV hk).restrict_scalars ℝ

theorem dzParam_of_differentiableAt_complex {g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hg : DifferentiableAt ℂ g x) (j : Fin n) :
    dzParam j g x = fderiv ℂ g x (ez j) :=
  dzDir_of_differentiableAt_complex hg (ez j)

theorem dzbarParam_of_differentiableAt_complex {g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hg : DifferentiableAt ℂ g x) (j : Fin n) :
    dzbarParam j g x = 0 :=
  dzbarDir_of_differentiableAt_complex hg (ez j)

theorem dtheta_of_differentiableAt_complex {g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hg : DifferentiableAt ℂ g x) (l : Fin N) :
    dtheta l g x = fderiv ℂ g x (etheta l) :=
  dzDir_of_differentiableAt_complex hg (etheta l)

theorem dthetabar_of_differentiableAt_complex {g : Cn n × Cn N → ℂ} {x : Cn n × Cn N}
    (hg : DifferentiableAt ℂ g x) (l : Fin N) :
    dthetabar l g x = 0 :=
  dzbarDir_of_differentiableAt_complex hg (etheta l)

/-- Cauchy–Riemann characterization of `ℂ`-differentiability at a point of `ℂⁿ × ℂᴺ`. -/
theorem differentiableAt_complex_param_iff {f : Cn n × Cn N → ℂ} {x : Cn n × Cn N} :
    DifferentiableAt ℂ f x ↔
      DifferentiableAt ℝ f x ∧
        (∀ j : Fin n, dzbarParam j f x = 0) ∧
        (∀ l : Fin N, dthetabar l f x = 0) := by
  have hC : DifferentiableAt ℂ f x ↔ DifferentiableAt ℂ (f ∘ paramEquiv.symm) (paramEquiv x) := by
    constructor
    · intro hf
      have h1 : DifferentiableAt ℂ f (paramEquiv.symm (paramEquiv x)) := by simpa using hf
      exact h1.comp (paramEquiv x) paramEquiv.symm.differentiableAt
    · intro hf'
      have h1 := hf'.comp x paramEquiv.differentiableAt
      have heq : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
      rwa [heq] at h1
  have hR : DifferentiableAt ℝ f x ↔ DifferentiableAt ℝ (f ∘ paramEquiv.symm) (paramEquiv x) := by
    constructor
    · intro hf
      have h1 : DifferentiableAt ℝ f (paramEquiv.symm (paramEquiv x)) := by simpa using hf
      exact h1.comp (paramEquiv x) paramEquiv.symm.restrictScalarsReal.differentiableAt
    · intro hf'
      have h1 := hf'.comp x paramEquiv.restrictScalarsReal.differentiableAt
      have heq : (f ∘ paramEquiv.symm) ∘ paramEquiv = f := funext fun y => by simp
      rwa [heq] at h1
  rw [hC, differentiableAt_complex_iff_dzbar_eq_zero, ← hR]
  refine and_congr_right' ?_
  constructor
  · intro hbar
    refine ⟨fun j => ?_, fun l => ?_⟩
    · rw [dzbarParam_eq_dzbar_paramEquiv]
      exact hbar (Fin.castAdd N j)
    · rw [dthetabar_eq_dzbar_paramEquiv]
      exact hbar (Fin.natAdd n l)
  · rintro ⟨hz, hθ⟩ k
    have hk := finSumFinEquiv.apply_symm_apply k
    rcases h : finSumFinEquiv.symm k with j | l
    · rw [h, finSumFinEquiv_apply_left] at hk
      rw [← hk, ← dzbarParam_eq_dzbar_paramEquiv]
      exact hz j
    · rw [h, finSumFinEquiv_apply_right] at hk
      rw [← hk, ← dthetabar_eq_dzbar_paramEquiv]
      exact hθ l

/-- Coordinatewise `ℂ`-differentiability of a map from `ℂⁿ × ℂᴺ` into `ℂᵐ`. -/
theorem differentiableAt_complex_param_cn_iff {m : ℕ} {Φ : Cn n × Cn N → Cn m} {x : Cn n × Cn N} :
    DifferentiableAt ℂ Φ x ↔ ∀ i : Fin m, DifferentiableAt ℂ (fun y => Φ y i) x := by
  constructor
  · intro hΦ i
    exact (EuclideanSpace.proj i : Cn m →L[ℂ] ℂ).differentiableAt.comp x hΦ
  · intro hcoord
    have hsum : Φ = fun y => ∑ i : Fin m, (Φ y i) • (Cn.e i : Cn m) := by
      funext y; exact Cn.eq_sum_smul_e (Φ y)
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ => (hcoord i).smul_const (Cn.e i)

/-- On an open subset `V` of `ℂⁿ × ℂᴺ`, `f : ℂⁿ × ℂᴺ → ℂ` is holomorphic iff it is
real-differentiable on `V` and all `dzbarParam` and `dthetabar` derivatives vanish on `V`. -/
theorem differentiableOn_complex_param_iff {f : Cn n × Cn N → ℂ} {V : Set (Cn n × Cn N)}
    (hV : IsOpen V) :
    DifferentiableOn ℂ f V ↔
      DifferentiableOn ℝ f V ∧
        (∀ j : Fin n, ∀ x ∈ V, dzbarParam j f x = 0) ∧
        (∀ l : Fin N, ∀ x ∈ V, dthetabar l f x = 0) := by
  constructor
  · intro hf
    refine ⟨(hf.contDiffOn_real_param hV le_rfl).differentiableOn (by simp),
      fun j x hx => dzbarParam_of_differentiableAt_complex (hf.differentiableAt (hV.mem_nhds hx)) j,
      fun l x hx => dthetabar_of_differentiableAt_complex (hf.differentiableAt (hV.mem_nhds hx)) l⟩
  · rintro ⟨hfR, hz, hθ⟩ x hx
    exact (differentiableAt_complex_param_iff.mpr
      ⟨hfR.differentiableAt (hV.mem_nhds hx), fun j => hz j x hx, fun l => hθ l x hx⟩).differentiableWithinAt

/-- On an open subset `V` of `ℂⁿ × ℂᴺ`, `Φ : ℂⁿ × ℂᴺ → ℂᵐ` is holomorphic iff it is
real-differentiable on `V` and all `dzbarParam` and `dthetabar` derivatives of its coordinates
vanish on `V`. -/
theorem differentiableOn_complex_param_cn_iff {m : ℕ} {Φ : Cn n × Cn N → Cn m}
    {V : Set (Cn n × Cn N)} (hV : IsOpen V) :
    DifferentiableOn ℂ Φ V ↔
      DifferentiableOn ℝ Φ V ∧
        (∀ (j : Fin n) (i : Fin m), ∀ x ∈ V, dzbarParam j (fun y => Φ y i) x = 0) ∧
        (∀ (l : Fin N) (i : Fin m), ∀ x ∈ V, dthetabar l (fun y => Φ y i) x = 0) := by
  constructor
  · intro hΦ
    refine ⟨(hΦ.contDiffOn_real_param hV le_rfl).differentiableOn (by simp),
      fun j i x hx => ?_, fun l i x hx => ?_⟩
    · have hΦx := differentiableAt_complex_param_cn_iff.mp (hΦ.differentiableAt (hV.mem_nhds hx)) i
      exact dzbarParam_of_differentiableAt_complex hΦx j
    · have hΦx := differentiableAt_complex_param_cn_iff.mp (hΦ.differentiableAt (hV.mem_nhds hx)) i
      exact dthetabar_of_differentiableAt_complex hΦx l
  · rintro ⟨hΦR, hz, hθ⟩ x hx
    refine (differentiableAt_complex_param_cn_iff.mpr fun i => ?_).differentiableWithinAt
    have hΦx : DifferentiableAt ℝ Φ x := hΦR.differentiableAt (hV.mem_nhds hx)
    have hproj : DifferentiableAt ℝ (fun y => Φ y i) x :=
      ((EuclideanSpace.proj i : Cn m →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp x hΦx
    exact differentiableAt_complex_param_iff.mpr
      ⟨hproj, fun j => hz j i x hx, fun l => hθ l i x hx⟩

/-! #### `Poly` bridges on `ℂⁿ × ℂᴺ` -/

theorem Poly.dzParam_toFnParam (j : Fin n) (p : Poly (Fin n ⊕ Fin N)) :
    dzParam j (Poly.toFnParam p) =
      Poly.toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) p) :=
  Poly.dzDir_inl_toFnParam j p

theorem Poly.dzbarParam_toFnParam (j : Fin n) (p : Poly (Fin n ⊕ Fin N)) :
    dzbarParam j (Poly.toFnParam p) =
      Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) p) :=
  Poly.dzbarDir_inl_toFnParam j p

theorem Poly.dtheta_toFnParam (l : Fin N) (p : Poly (Fin n ⊕ Fin N)) :
    dtheta l (Poly.toFnParam p) =
      Poly.toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inr l)) p) :=
  Poly.dzDir_inr_toFnParam l p

theorem Poly.dthetabar_toFnParam (l : Fin N) (p : Poly (Fin n ⊕ Fin N)) :
    dthetabar l (Poly.toFnParam p) =
      Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) p) :=
  Poly.dzbarDir_inr_toFnParam l p

/-- `p : Poly (Fin n ⊕ Fin N)` is holomorphic on `ℂⁿ × ℂᴺ` iff all `dzbarParam` and `dthetabar`
derivatives of `Poly.toFnParam p` vanish identically. -/
theorem Poly.isHolomorphic_iff_dzbarParam_dthetabar (p : Poly (Fin n ⊕ Fin N)) :
    p.IsHolomorphic ↔
      (∀ j : Fin n, dzbarParam j (Poly.toFnParam p) = 0) ∧
      (∀ l : Fin N, dthetabar l (Poly.toFnParam p) = 0) :=
  Poly.isHolomorphic_param_iff_dzbarDir p

/-- `p : Poly (Fin n ⊕ Fin N)` is holomorphic in `z` (`Poly.IsHolomorphicInZ`) iff all `dzbarParam`
derivatives of `Poly.toFnParam p` vanish identically. -/
theorem Poly.isHolomorphicInZ_iff_dzbarParam (p : Poly (Fin n ⊕ Fin N)) :
    p.IsHolomorphicInZ ↔ ∀ j : Fin n, dzbarParam j (Poly.toFnParam p) = 0 := by
  have hpderiv : ∀ j : Fin n,
      dzbarParam j (Poly.toFnParam p) = 0 ↔
        ∀ A B : Fin n ⊕ Fin N → ℕ, Poly.zcoeff p A B ≠ 0 → B (Sum.inl j) = 0 := by
    intro j
    rw [Poly.dzbarParam_toFnParam, Poly.toFnParam_eq_zero_iff, Poly.pderivZbar_eq_zero_iff]
  simp only [hpderiv]
  unfold Poly.IsHolomorphicInZ Poly.zcoeffParam
  constructor
  · intro h j A B hc
    have hA : Sum.elim (fun i => A (Sum.inl i)) (fun l => A (Sum.inr l)) = A := by
      ext s; cases s <;> rfl
    have hB : Sum.elim (fun i => B (Sum.inl i)) (fun l => B (Sum.inr l)) = B := by
      ext s; cases s <;> rfl
    rw [← hA, ← hB] at hc
    exact congrFun (h _ _ _ _ hc) j
  · intro h α β γ δ hc
    funext j
    exact h j (Sum.elim α γ) (Sum.elim β δ) hc

/-- If `p : Poly (Fin n ⊕ Fin N)` is holomorphic, `Poly.toFnParam p` is `ℂ`-differentiable on
`ℂⁿ × ℂᴺ`. -/
theorem Poly.IsHolomorphic.differentiable_toFnParam {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphic) : Differentiable ℂ (Poly.toFnParam p) := by
  obtain ⟨hz, hθ⟩ := (Poly.isHolomorphic_iff_dzbarParam_dthetabar p).mp hp
  intro x
  exact differentiableAt_complex_param_iff.mpr
    ⟨((Poly.contDiff_toFnParam (k := ∞) p).contDiffAt).differentiableAt (by simp),
      fun j => congrFun (hz j) x, fun l => congrFun (hθ l) x⟩

/-- If `p : Poly (Fin n ⊕ Fin N)` is holomorphic in `z`, every slice `paramSlice (Poly.toFnParam p) θ`
is `ℂ`-differentiable on `ℂⁿ`. -/
theorem Poly.IsHolomorphicInZ.differentiable_slice {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (θ : Cn N) :
    Differentiable ℂ (paramSlice (Poly.toFnParam p) θ) := by
  rw [← Poly.toFn_slice]
  have hslice : (p.slice θ).IsHolomorphic := hp.slice θ
  have hbar := (Poly.isHolomorphic_iff_dzbar_toFn (p.slice θ)).mp hslice
  intro z
  exact differentiableAt_complex_iff_dzbar_eq_zero.mpr
    ⟨((Poly.contDiff_toFn (k := ∞) (p.slice θ)).contDiffAt).differentiableAt (by simp),
      fun j => congrFun (hbar j) z⟩

/-- If `p : Poly (Fin n ⊕ Fin N)` is holomorphic in `z` and `dthetabar l (Poly.toFnParam p)` vanishes
on a nonempty open set `V ⊆ ℂⁿ × ℂᴺ` for every `l : Fin N`, then `p` is holomorphic in `(z, θ)`. -/
theorem Poly.IsHolomorphicInZ.isHolomorphic_of_dthetabar_eqOn_zero {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) {V : Set (Cn n × Cn N)} (hV : IsOpen V) (hne : V.Nonempty)
    (hθ : ∀ l : Fin N, ∀ x ∈ V, dthetabar l (Poly.toFnParam p) x = 0) :
    p.IsHolomorphic := by
  rw [Poly.isHolomorphic_iff_dzbarParam_dthetabar]
  refine ⟨(Poly.isHolomorphicInZ_iff_dzbarParam p).mp hp, fun l => ?_⟩
  rw [Poly.dthetabar_toFnParam, Poly.toFnParam_eq_zero_iff]
  refine Poly.eq_zero_of_toFnParam_eqOn_zero hV hne fun x hx => ?_
  rw [← Poly.dthetabar_toFnParam]
  exact hθ l x hx

/-- Global version: if `p : Poly (Fin n ⊕ Fin N)` is holomorphic in `z` and
`∀ l x, dthetabar l (Poly.toFnParam p) x = 0`, then `p` is holomorphic in `(z, θ)`. -/
theorem Poly.IsHolomorphicInZ.isHolomorphic_of_dthetabar_eq_zero {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ)
    (hθ : ∀ (l : Fin N) (x : Cn n × Cn N), dthetabar l (Poly.toFnParam p) x = 0) :
    p.IsHolomorphic :=
  hp.isHolomorphic_of_dthetabar_eqOn_zero isOpen_univ Set.univ_nonempty fun l x _ => hθ l x

end ParamCalculus

/-! ### Parameter-space Wirtinger chain rules -/

section ParamChainRules

/-- Master directional chain rule into `ℂᵐ × ℂᴹ`: for `f : ℂᵐ × ℂᴹ → ℂ` and maps
`Φ : E → ℂᵐ`, `Ψ : E → ℂᴹ` on any complex normed space `E`. -/
theorem dzDir_comp_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m M : ℕ}
    {Φ : E → Cn m} {Ψ : E → Cn M} {f : Cn m × Cn M → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f (Φ x, Ψ x))
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    dzDir v (fun y => f (Φ y, Ψ y)) x =
      ∑ i : Fin m,
        (dzParam i f (Φ x, Ψ x) * dzDir v (fun y => Φ y i) x +
          dzbarParam i f (Φ x, Ψ x) * dzDir v (fun y => conj (Φ y i)) x) +
      ∑ q : Fin M,
        (dtheta q f (Φ x, Ψ x) * dzDir v (fun y => Ψ y q) x +
          dthetabar q f (Φ x, Ψ x) * dzDir v (fun y => conj (Ψ y q)) x) := by
  let G : E → Cn (m + M) := fun y => paramEquiv (Φ y, Ψ y)
  have hprod : DifferentiableAt ℝ (fun y => (Φ y, Ψ y)) x :=
    (hΦ.hasFDerivAt.prodMk hΨ.hasFDerivAt).differentiableAt
  have hG : DifferentiableAt ℝ G x :=
    paramEquiv.restrictScalarsReal.differentiableAt.comp x hprod
  have hf_symm : DifferentiableAt ℝ (f ∘ paramEquiv.symm) (G x) := by
    have h1 : DifferentiableAt ℝ f (paramEquiv.symm (G x)) := by simpa [G] using hf
    exact h1.comp (G x) paramEquiv.symm.restrictScalarsReal.differentiableAt
  have hcomp_fn : (fun y => f (Φ y, Ψ y)) = (f ∘ paramEquiv.symm) ∘ G := by
    funext y; simp [G]
  rw [hcomp_fn, dzDir_comp_cn hf_symm hG v, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hG_cast : (fun y => G y (Fin.castAdd M i)) = fun y => Φ y i :=
      funext fun y => paramEquiv_apply_castAdd (Φ y, Ψ y) i
    have hG_cast_conj : (fun y => conj (G y (Fin.castAdd M i))) = fun y => conj (Φ y i) :=
      funext fun y => congrArg (starRingEnd ℂ) (paramEquiv_apply_castAdd (Φ y, Ψ y) i)
    rw [hG_cast, hG_cast_conj, ← dzParam_eq_dz_paramEquiv, ← dzbarParam_eq_dzbar_paramEquiv]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hG_nat : (fun y => G y (Fin.natAdd m q)) = fun y => Ψ y q :=
      funext fun y => paramEquiv_apply_natAdd (Φ y, Ψ y) q
    have hG_nat_conj : (fun y => conj (G y (Fin.natAdd m q))) = fun y => conj (Ψ y q) :=
      funext fun y => congrArg (starRingEnd ℂ) (paramEquiv_apply_natAdd (Φ y, Ψ y) q)
    rw [hG_nat, hG_nat_conj, ← dtheta_eq_dz_paramEquiv, ← dthetabar_eq_dzbar_paramEquiv]

/-- Master directional conjugate chain rule into `ℂᵐ × ℂᴹ`: for `f : ℂᵐ × ℂᴹ → ℂ` and maps
`Φ : E → ℂᵐ`, `Ψ : E → ℂᴹ` on any complex normed space `E`. -/
theorem dzbarDir_comp_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m M : ℕ}
    {Φ : E → Cn m} {Ψ : E → Cn M} {f : Cn m × Cn M → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f (Φ x, Ψ x))
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    dzbarDir v (fun y => f (Φ y, Ψ y)) x =
      ∑ i : Fin m,
        (dzParam i f (Φ x, Ψ x) * dzbarDir v (fun y => Φ y i) x +
          dzbarParam i f (Φ x, Ψ x) * dzbarDir v (fun y => conj (Φ y i)) x) +
      ∑ q : Fin M,
        (dtheta q f (Φ x, Ψ x) * dzbarDir v (fun y => Ψ y q) x +
          dthetabar q f (Φ x, Ψ x) * dzbarDir v (fun y => conj (Ψ y q)) x) := by
  let G : E → Cn (m + M) := fun y => paramEquiv (Φ y, Ψ y)
  have hprod : DifferentiableAt ℝ (fun y => (Φ y, Ψ y)) x :=
    (hΦ.hasFDerivAt.prodMk hΨ.hasFDerivAt).differentiableAt
  have hG : DifferentiableAt ℝ G x :=
    paramEquiv.restrictScalarsReal.differentiableAt.comp x hprod
  have hf_symm : DifferentiableAt ℝ (f ∘ paramEquiv.symm) (G x) := by
    have h1 : DifferentiableAt ℝ f (paramEquiv.symm (G x)) := by simpa [G] using hf
    exact h1.comp (G x) paramEquiv.symm.restrictScalarsReal.differentiableAt
  have hcomp_fn : (fun y => f (Φ y, Ψ y)) = (f ∘ paramEquiv.symm) ∘ G := by
    funext y; simp [G]
  rw [hcomp_fn, dzbarDir_comp_cn hf_symm hG v, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hG_cast : (fun y => G y (Fin.castAdd M i)) = fun y => Φ y i :=
      funext fun y => paramEquiv_apply_castAdd (Φ y, Ψ y) i
    have hG_cast_conj : (fun y => conj (G y (Fin.castAdd M i))) = fun y => conj (Φ y i) :=
      funext fun y => congrArg (starRingEnd ℂ) (paramEquiv_apply_castAdd (Φ y, Ψ y) i)
    rw [hG_cast, hG_cast_conj, ← dzParam_eq_dz_paramEquiv, ← dzbarParam_eq_dzbar_paramEquiv]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hG_nat : (fun y => G y (Fin.natAdd m q)) = fun y => Ψ y q :=
      funext fun y => paramEquiv_apply_natAdd (Φ y, Ψ y) q
    have hG_nat_conj : (fun y => conj (G y (Fin.natAdd m q))) = fun y => conj (Ψ y q) :=
      funext fun y => congrArg (starRingEnd ℂ) (paramEquiv_apply_natAdd (Φ y, Ψ y) q)
    rw [hG_nat, hG_nat_conj, ← dtheta_eq_dz_paramEquiv, ← dthetabar_eq_dzbar_paramEquiv]

/-! #### Pattern A: Parameter map into `ℂᵐ` (`(w, θ) ↦ s (Φ (w, θ))`, `s : ℂᵐ → ℂ`) -/

section MapIntoCn

variable {n m N : ℕ}

theorem dzParam_comp_cn {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ} {x : Cn n × Cn N}
    (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (j : Fin n) :
    dzParam j (s ∘ Φ) x =
      ∑ i : Fin m,
        (dz i s (Φ x) * dzParam j (fun y => Φ y i) x +
          dzbar i s (Φ x) * dzParam j (fun y => conj (Φ y i)) x) :=
  dzDir_comp_cn hs hΦ (ez j)

theorem dzbarParam_comp_cn {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ} {x : Cn n × Cn N}
    (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (j : Fin n) :
    dzbarParam j (s ∘ Φ) x =
      ∑ i : Fin m,
        (dz i s (Φ x) * dzbarParam j (fun y => Φ y i) x +
          dzbar i s (Φ x) * dzbarParam j (fun y => conj (Φ y i)) x) :=
  dzbarDir_comp_cn hs hΦ (ez j)

theorem dtheta_comp_cn {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ} {x : Cn n × Cn N}
    (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (l : Fin N) :
    dtheta l (s ∘ Φ) x =
      ∑ i : Fin m,
        (dz i s (Φ x) * dtheta l (fun y => Φ y i) x +
          dzbar i s (Φ x) * dtheta l (fun y => conj (Φ y i)) x) :=
  dzDir_comp_cn hs hΦ (etheta l)

theorem dthetabar_comp_cn {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ} {x : Cn n × Cn N}
    (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (l : Fin N) :
    dthetabar l (s ∘ Φ) x =
      ∑ i : Fin m,
        (dz i s (Φ x) * dthetabar l (fun y => Φ y i) x +
          dzbar i s (Φ x) * dthetabar l (fun y => conj (Φ y i)) x) :=
  dzbarDir_comp_cn hs hΦ (etheta l)

/-- When `Φ` is holomorphic in the `w_j`-direction (`∀ i, dzbarParam j (fun y => Φ y i) x = 0`),
`∂_{w_j}(s ∘ Φ)(x) = ∑_i (∂_{ζ_i} s)(Φ x) · ∂_{w_j} Φ_i(x)` (Catlin 1984 (9.4), `c84:lem:9.1`
Step 2(e)). -/
theorem dzParam_comp_cn_of_dzbarParam_eq_zero {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ}
    {x : Cn n × Cn N} (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    {j : Fin n} (hbar : ∀ i : Fin m, dzbarParam j (fun y => Φ y i) x = 0) :
    dzParam j (s ∘ Φ) x =
      ∑ i : Fin m, dz i s (Φ x) * dzParam j (fun y => Φ y i) x := by
  rw [dzParam_comp_cn hs hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dzParam_conj, hbar i, map_zero, mul_zero, add_zero]

/-- When `Φ` is holomorphic in the `w_j`-direction (`∀ i, dzbarParam j (fun y => Φ y i) x = 0`),
`∂_{w̄_j}(s ∘ Φ)(x) = ∑_i (∂_{ζ̄_i} s)(Φ x) · conj (∂_{w_j} Φ_i(x))`. -/
theorem dzbarParam_comp_cn_of_dzbarParam_eq_zero {Φ : Cn n × Cn N → Cn m} {s : Cn m → ℂ}
    {x : Cn n × Cn N} (hs : DifferentiableAt ℝ s (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    {j : Fin n} (hbar : ∀ i : Fin m, dzbarParam j (fun y => Φ y i) x = 0) :
    dzbarParam j (s ∘ Φ) x =
      ∑ i : Fin m, dzbar i s (Φ x) * conj (dzParam j (fun y => Φ y i) x) := by
  rw [dzbarParam_comp_cn hs hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbar i, mul_zero, zero_add, dzbarParam_conj]

end MapIntoCn

/-! #### Pattern B: Fiberwise parameter map `(w, θ) ↦ f (Φ (w, θ), θ)` on `ℂⁿ × ℂᴺ` -/

section FiberMap

variable {n m N : ℕ}

/-- `∂_{w_j} (f (Φ (w, θ), θ))` on `ℂⁿ × ℂᴺ`. -/
theorem dzParam_comp_fiber {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x) (j : Fin n) :
    dzParam j (fun y => f (Φ y, y.2)) x =
      ∑ i : Fin m,
        (dzParam i f (Φ x, x.2) * dzParam j (fun y => Φ y i) x +
          dzbarParam i f (Φ x, x.2) * dzParam j (fun y => conj (Φ y i)) x) := by
  have hsnd : DifferentiableAt ℝ (fun y : Cn n × Cn N => y.2) x :=
    (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)).differentiableAt
  have h := dzDir_comp_param hf hΦ hsnd (ez j)
  change dzParam j (fun y => f (Φ y, y.2)) x = _ at h
  rw [h]
  have hzero : (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dzParam j (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dzParam j (fun y : Cn n × Cn N => conj (y.2 q)) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have h1 : dzParam j (fun y : Cn n × Cn N => y.2 q) x = 0 :=
      dzParam_snd j (fun θ : Cn N => θ q) x
    have h2 : dzParam j (fun y : Cn n × Cn N => conj (y.2 q)) x = 0 :=
      dzParam_snd j (fun θ : Cn N => conj (θ q)) x
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  change (∑ i : Fin m,
      (dzParam i f (Φ x, x.2) * dzParam j (fun y => Φ y i) x +
        dzbarParam i f (Φ x, x.2) * dzParam j (fun y => conj (Φ y i)) x)) +
    (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dzParam j (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dzParam j (fun y : Cn n × Cn N => conj (y.2 q)) x)) = _
  rw [hzero, add_zero]

/-- `∂_{w̄_j} (f (Φ (w, θ), θ))` on `ℂⁿ × ℂᴺ`. -/
theorem dzbarParam_comp_fiber {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x) (j : Fin n) :
    dzbarParam j (fun y => f (Φ y, y.2)) x =
      ∑ i : Fin m,
        (dzParam i f (Φ x, x.2) * dzbarParam j (fun y => Φ y i) x +
          dzbarParam i f (Φ x, x.2) * dzbarParam j (fun y => conj (Φ y i)) x) := by
  have hsnd : DifferentiableAt ℝ (fun y : Cn n × Cn N => y.2) x :=
    (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)).differentiableAt
  have h := dzbarDir_comp_param hf hΦ hsnd (ez j)
  change dzbarParam j (fun y => f (Φ y, y.2)) x = _ at h
  rw [h]
  have hzero : (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dzbarParam j (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) *
          dzbarParam j (fun y : Cn n × Cn N => conj (y.2 q)) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have h1 : dzbarParam j (fun y : Cn n × Cn N => y.2 q) x = 0 :=
      dzbarParam_snd j (fun θ : Cn N => θ q) x
    have h2 : dzbarParam j (fun y : Cn n × Cn N => conj (y.2 q)) x = 0 :=
      dzbarParam_snd j (fun θ : Cn N => conj (θ q)) x
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  change (∑ i : Fin m,
      (dzParam i f (Φ x, x.2) * dzbarParam j (fun y => Φ y i) x +
        dzbarParam i f (Φ x, x.2) * dzbarParam j (fun y => conj (Φ y i)) x)) +
    (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dzbarParam j (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) *
          dzbarParam j (fun y : Cn n × Cn N => conj (y.2 q)) x)) = _
  rw [hzero, add_zero]

/-- `∂_{θ_l} (f (Φ (w, θ), θ))` on `ℂⁿ × ℂᴺ`. -/
theorem dtheta_comp_fiber {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x) (l : Fin N) :
    dtheta l (fun y => f (Φ y, y.2)) x =
      dtheta l f (Φ x, x.2) +
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dtheta l (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * dtheta l (fun y => conj (Φ y i)) x) := by
  have hsnd : DifferentiableAt ℝ (fun y : Cn n × Cn N => y.2) x :=
    (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)).differentiableAt
  have h := dzDir_comp_param hf hΦ hsnd (etheta l)
  change dtheta l (fun y => f (Φ y, y.2)) x = _ at h
  rw [h]
  have hsum : (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => conj (y.2 q)) x)) =
      dtheta l f (Φ x, x.2) := by
    have hterm : ∀ q : Fin N,
        dtheta q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => y.2 q) x +
          dthetabar q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => conj (y.2 q)) x =
        if q = l then dtheta l f (Φ x, x.2) else 0 := by
      intro q
      rw [dtheta_coord_snd, dtheta_conj, dthetabar_coord_snd, map_zero, mul_zero, add_zero]
      by_cases hql : q = l
      · subst hql; simp
      · simp [hql]
    simp_rw [hterm]
    simp
  change (∑ i : Fin m,
      (dzParam i f (Φ x, x.2) * dtheta l (fun y => Φ y i) x +
        dzbarParam i f (Φ x, x.2) * dtheta l (fun y => conj (Φ y i)) x)) +
    (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dtheta l (fun y : Cn n × Cn N => conj (y.2 q)) x)) = _
  rw [hsum, add_comm]

/-- `∂_{θ̄_l} (f (Φ (w, θ), θ))` on `ℂⁿ × ℂᴺ` (`c84:lem:9.1` & `c84:aux:W3-hol-normalization`). -/
theorem dthetabar_comp_fiber {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x) (l : Fin N) :
    dthetabar l (fun y => f (Φ y, y.2)) x =
      dthetabar l f (Φ x, x.2) +
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dthetabar l (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * dthetabar l (fun y => conj (Φ y i)) x) := by
  have hsnd : DifferentiableAt ℝ (fun y : Cn n × Cn N => y.2) x :=
    (ContinuousLinearMap.snd ℝ (Cn n) (Cn N)).differentiableAt
  have h := dzbarDir_comp_param hf hΦ hsnd (etheta l)
  change dthetabar l (fun y => f (Φ y, y.2)) x = _ at h
  rw [h]
  have hsum : (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => conj (y.2 q)) x)) =
      dthetabar l f (Φ x, x.2) := by
    have hterm : ∀ q : Fin N,
        dtheta q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => y.2 q) x +
          dthetabar q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => conj (y.2 q)) x =
        if q = l then dthetabar l f (Φ x, x.2) else 0 := by
      intro q
      rw [dthetabar_coord_snd, mul_zero, zero_add, dthetabar_conj, dtheta_coord_snd]
      by_cases hql : q = l
      · subst hql; simp
      · simp [hql]
    simp_rw [hterm]
    simp
  change (∑ i : Fin m,
      (dzParam i f (Φ x, x.2) * dthetabar l (fun y => Φ y i) x +
        dzbarParam i f (Φ x, x.2) * dthetabar l (fun y => conj (Φ y i)) x)) +
    (∑ q : Fin N,
      (dtheta q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => y.2 q) x +
        dthetabar q f (Φ x, x.2) * dthetabar l (fun y : Cn n × Cn N => conj (y.2 q)) x)) = _
  rw [hsum, add_comm]

/-- `dthetabar_comp_fiber` with `∂_{θ̄_l} Φ̄_i` rewritten as `conj (∂_{θ_l} Φ_i)`. -/
theorem dthetabar_comp_fiber_conj {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ}
    {x : Cn n × Cn N} (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x)
    (l : Fin N) :
    dthetabar l (fun y => f (Φ y, y.2)) x =
      dthetabar l f (Φ x, x.2) +
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dthetabar l (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * conj (dtheta l (fun y => Φ y i) x)) := by
  rw [dthetabar_comp_fiber hf hΦ l]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dthetabar_conj]

/-- `dtheta_comp_fiber` with `∂_{θ_l} Φ̄_i` rewritten as `conj (∂_{θ̄_l} Φ_i)`. -/
theorem dtheta_comp_fiber_conj {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ}
    {x : Cn n × Cn N} (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x)
    (l : Fin N) :
    dtheta l (fun y => f (Φ y, y.2)) x =
      dtheta l f (Φ x, x.2) +
        ∑ i : Fin m,
          (dzParam i f (Φ x, x.2) * dtheta l (fun y => Φ y i) x +
            dzbarParam i f (Φ x, x.2) * conj (dthetabar l (fun y => Φ y i) x)) := by
  rw [dtheta_comp_fiber hf hΦ l]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dtheta_conj]

/-- When `f` is holomorphic at `(Φ x, x.2)`,
`∂_{θ̄_l}(f (Φ (w, θ), θ)) = ∑_i (∂_{z_i} f)(Φ x, x.2) · ∂_{θ̄_l} Φ_i(x)`. -/
theorem dthetabar_comp_fiber_of_holomorphic {Φ : Cn n × Cn N → Cn m} {f : Cn m × Cn N → ℂ}
    {x : Cn n × Cn N} (hf : DifferentiableAt ℂ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x)
    (l : Fin N) :
    dthetabar l (fun y => f (Φ y, y.2)) x =
      ∑ i : Fin m, dzParam i f (Φ x, x.2) * dthetabar l (fun y => Φ y i) x := by
  have hfR : DifferentiableAt ℝ f (Φ x, x.2) :=
    (hf.hasFDerivAt.restrictScalars ℝ).differentiableAt
  rw [dthetabar_comp_fiber hfR hΦ l, dthetabar_of_differentiableAt_complex hf l, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dzbarParam_of_differentiableAt_complex hf i, zero_mul, add_zero]

/-- When `Φ` is holomorphic in `w_j` (`∀ i, dzbarParam j (fun y => Φ y i) x = 0`),
`∂_{w_j}(f (Φ (w, θ), θ)) = ∑_i (∂_{z_i} f)(Φ x, x.2) · ∂_{w_j} Φ_i(x)`. -/
theorem dzParam_comp_fiber_of_dzbarParam_eq_zero {Φ : Cn n × Cn N → Cn m}
    {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x)
    {j : Fin n} (hbar : ∀ i : Fin m, dzbarParam j (fun y => Φ y i) x = 0) :
    dzParam j (fun y => f (Φ y, y.2)) x =
      ∑ i : Fin m, dzParam i f (Φ x, x.2) * dzParam j (fun y => Φ y i) x := by
  rw [dzParam_comp_fiber hf hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dzParam_conj, hbar i, map_zero, mul_zero, add_zero]

/-- When `Φ` is holomorphic in `w_j` (`∀ i, dzbarParam j (fun y => Φ y i) x = 0`),
`∂_{w̄_j}(f (Φ (w, θ), θ)) = ∑_i (∂_{z̄_i} f)(Φ x, x.2) · conj (∂_{w_j} Φ_i(x))`. -/
theorem dzbarParam_comp_fiber_of_dzbarParam_eq_zero {Φ : Cn n × Cn N → Cn m}
    {f : Cn m × Cn N → ℂ} {x : Cn n × Cn N}
    (hf : DifferentiableAt ℝ f (Φ x, x.2)) (hΦ : DifferentiableAt ℝ Φ x)
    {j : Fin n} (hbar : ∀ i : Fin m, dzbarParam j (fun y => Φ y i) x = 0) :
    dzbarParam j (fun y => f (Φ y, y.2)) x =
      ∑ i : Fin m, dzbarParam i f (Φ x, x.2) * conj (dzParam j (fun y => Φ y i) x) := by
  rw [dzbarParam_comp_fiber hf hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbar i, mul_zero, zero_add, dzbarParam_conj]

end FiberMap

/-! #### `θ`-slice agreements (`(z, θ)` fixed `z`) -/

section ThetaSlice

variable {n N : ℕ}

/-- When `f` is real-differentiable at `(z, θ)`, `∂f/∂θ_l` at `(z, θ)` equals `∂/∂θ_l` of the
`θ`-slice `θ' ↦ f (z, θ')` at `θ`. -/
theorem dtheta_eq_dz_thetaSlice {f : Cn n × Cn N → ℂ} {z : Cn n} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (z, θ)) (l : Fin N) :
    dtheta l f (z, θ) = dz l (fun θ' => f (z, θ')) θ := by
  have hmk : HasFDerivAt (fun θ' : Cn N => (z, θ'))
      (ContinuousLinearMap.inr ℝ (Cn n) (Cn N)) θ :=
    (hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ)
  have hcomp : ∀ v : Cn N, fderiv ℝ (fun θ' => f (z, θ')) θ v = fderiv ℝ f (z, θ) (0, v) := by
    intro v
    have hfd : HasFDerivAt (fun θ' => f (z, θ'))
        ((fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inr ℝ (Cn n) (Cn N))) θ :=
      hf.hasFDerivAt.comp θ hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dtheta, dz, dzDir, etheta_def, ← hcomp]
  have hI : ((0 : Cn n), Complex.I • Cn.e l) = Complex.I • ((0 : Cn n), Cn.e l) := by simp
  rw [hcomp (Complex.I • Cn.e l), hI]

/-- When `f` is real-differentiable at `(z, θ)`, `∂f/∂θ̄_l` at `(z, θ)` equals `∂/∂θ̄_l` of the
`θ`-slice `θ' ↦ f (z, θ')` at `θ`. -/
theorem dthetabar_eq_dzbar_thetaSlice {f : Cn n × Cn N → ℂ} {z : Cn n} {θ : Cn N}
    (hf : DifferentiableAt ℝ f (z, θ)) (l : Fin N) :
    dthetabar l f (z, θ) = dzbar l (fun θ' => f (z, θ')) θ := by
  have hmk : HasFDerivAt (fun θ' : Cn N => (z, θ'))
      (ContinuousLinearMap.inr ℝ (Cn n) (Cn N)) θ :=
    (hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ)
  have hcomp : ∀ v : Cn N, fderiv ℝ (fun θ' => f (z, θ')) θ v = fderiv ℝ f (z, θ) (0, v) := by
    intro v
    have hfd : HasFDerivAt (fun θ' => f (z, θ'))
        ((fderiv ℝ f (z, θ)).comp (ContinuousLinearMap.inr ℝ (Cn n) (Cn N))) θ :=
      hf.hasFDerivAt.comp θ hmk
    exact DFunLike.congr_fun hfd.fderiv v
  simp only [dthetabar, dzbar, dzbarDir, etheta_def, ← hcomp]
  have hI : ((0 : Cn n), Complex.I • Cn.e l) = Complex.I • ((0 : Cn n), Cn.e l) := by simp
  rw [hcomp (Complex.I • Cn.e l), hI]

end ThetaSlice

/-! #### Pattern C: `θ`-independent `z`-map `(u, θ) ↦ f (g u, θ)` (`c84:lem:9.1` Steps 3(c), 3(e)) -/

section FstMap

variable {k m N : ℕ}

/-- When the `z`-argument `g u` does not depend on `θ`,
`∂_{θ_l}(f (g u, θ)) = (∂_{θ_l} f)(g u, θ)`. -/
theorem dtheta_comp_fst_map {g : Cn k → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn k × Cn N}
    (hf : DifferentiableAt ℝ f (g x.1, x.2)) (hg : DifferentiableAt ℝ g x.1) (l : Fin N) :
    dtheta l (fun y : Cn k × Cn N => f (g y.1, y.2)) x = dtheta l f (g x.1, x.2) := by
  have hΦ : DifferentiableAt ℝ (fun y : Cn k × Cn N => g y.1) x :=
    hg.comp x (ContinuousLinearMap.fst ℝ (Cn k) (Cn N)).differentiableAt
  rw [dtheta_comp_fiber hf hΦ l]
  have hzero : (∑ i : Fin m,
      (dzParam i f (g x.1, x.2) * dtheta l (fun y : Cn k × Cn N => g y.1 i) x +
        dzbarParam i f (g x.1, x.2) * dtheta l (fun y : Cn k × Cn N => conj (g y.1 i)) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h1 : dtheta l (fun y : Cn k × Cn N => g y.1 i) x = 0 :=
      dtheta_fst l (fun u => g u i) x
    have h2 : dtheta l (fun y : Cn k × Cn N => conj (g y.1 i)) x = 0 :=
      dtheta_fst l (fun u => conj (g u i)) x
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  rw [hzero, add_zero]

/-- When the `z`-argument `g u` does not depend on `θ`,
`∂_{θ̄_l}(f (g u, θ)) = (∂_{θ̄_l} f)(g u, θ)` (`c84:lem:9.1` Step 3(c)). -/
theorem dthetabar_comp_fst_map {g : Cn k → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn k × Cn N}
    (hf : DifferentiableAt ℝ f (g x.1, x.2)) (hg : DifferentiableAt ℝ g x.1) (l : Fin N) :
    dthetabar l (fun y : Cn k × Cn N => f (g y.1, y.2)) x = dthetabar l f (g x.1, x.2) := by
  have hΦ : DifferentiableAt ℝ (fun y : Cn k × Cn N => g y.1) x :=
    hg.comp x (ContinuousLinearMap.fst ℝ (Cn k) (Cn N)).differentiableAt
  rw [dthetabar_comp_fiber hf hΦ l]
  have hzero : (∑ i : Fin m,
      (dzParam i f (g x.1, x.2) * dthetabar l (fun y : Cn k × Cn N => g y.1 i) x +
        dzbarParam i f (g x.1, x.2) *
          dthetabar l (fun y : Cn k × Cn N => conj (g y.1 i)) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h1 : dthetabar l (fun y : Cn k × Cn N => g y.1 i) x = 0 :=
      dthetabar_fst l (fun u => g u i) x
    have h2 : dthetabar l (fun y : Cn k × Cn N => conj (g y.1 i)) x = 0 :=
      dthetabar_fst l (fun u => conj (g u i)) x
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  rw [hzero, add_zero]

/-- `∂_{u_j}(f (g u, θ))` when `g` is independent of `θ`. -/
theorem dzParam_comp_fst_map {g : Cn k → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn k × Cn N}
    (hf : DifferentiableAt ℝ f (g x.1, x.2)) (hg : DifferentiableAt ℝ g x.1) (j : Fin k) :
    dzParam j (fun y : Cn k × Cn N => f (g y.1, y.2)) x =
      ∑ i : Fin m,
        (dzParam i f (g x.1, x.2) * dz j (fun u => g u i) x.1 +
          dzbarParam i f (g x.1, x.2) * dz j (fun u => conj (g u i)) x.1) := by
  have hΦ : DifferentiableAt ℝ (fun y : Cn k × Cn N => g y.1) x :=
    hg.comp x (ContinuousLinearMap.fst ℝ (Cn k) (Cn N)).differentiableAt
  rw [dzParam_comp_fiber hf hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : dzParam j (fun y : Cn k × Cn N => g y.1 i) x = dz j (fun u => g u i) x.1 :=
    dzParam_fst j (fun u => g u i) x
  have h2 : dzParam j (fun y : Cn k × Cn N => conj (g y.1 i)) x =
      dz j (fun u => conj (g u i)) x.1 :=
    dzParam_fst j (fun u => conj (g u i)) x
  rw [h1, h2]

/-- `∂_{ū_j}(f (g u, θ))` when `g` is independent of `θ`. -/
theorem dzbarParam_comp_fst_map {g : Cn k → Cn m} {f : Cn m × Cn N → ℂ} {x : Cn k × Cn N}
    (hf : DifferentiableAt ℝ f (g x.1, x.2)) (hg : DifferentiableAt ℝ g x.1) (j : Fin k) :
    dzbarParam j (fun y : Cn k × Cn N => f (g y.1, y.2)) x =
      ∑ i : Fin m,
        (dzParam i f (g x.1, x.2) * dzbar j (fun u => g u i) x.1 +
          dzbarParam i f (g x.1, x.2) * dzbar j (fun u => conj (g u i)) x.1) := by
  have hΦ : DifferentiableAt ℝ (fun y : Cn k × Cn N => g y.1) x :=
    hg.comp x (ContinuousLinearMap.fst ℝ (Cn k) (Cn N)).differentiableAt
  rw [dzbarParam_comp_fiber hf hΦ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : dzbarParam j (fun y : Cn k × Cn N => g y.1 i) x = dzbar j (fun u => g u i) x.1 :=
    dzbarParam_fst j (fun u => g u i) x
  have h2 : dzbarParam j (fun y : Cn k × Cn N => conj (g y.1 i)) x =
      dzbar j (fun u => conj (g u i)) x.1 :=
    dzbarParam_fst j (fun u => conj (g u i)) x
  rw [h1, h2]

end FstMap

/-! ### Holomorphy of fiberwise compositions and fiberwise right inverses -/

section FiberHolomorphy

/-- Pointwise holomorphy of `(w, θ) ↦ F (Φ (w, θ), θ)`. -/
theorem DifferentiableAt.comp_fiber {n m N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {F : Cn m × Cn N → G} {Φ : Cn n × Cn N → Cn m} {x : Cn n × Cn N}
    (hF : DifferentiableAt ℂ F (Φ x, x.2)) (hΦ : DifferentiableAt ℂ Φ x) :
    DifferentiableAt ℂ (fun y => F (Φ y, y.2)) x := by
  have hsnd : DifferentiableAt ℂ (fun y : Cn n × Cn N => y.2) x :=
    (ContinuousLinearMap.snd ℂ (Cn n) (Cn N)).differentiableAt
  exact hF.comp x (hΦ.hasFDerivAt.prodMk hsnd.hasFDerivAt).differentiableAt

/-- Open/set holomorphy of `(w, θ) ↦ F (Φ (w, θ), θ)`. -/
theorem DifferentiableOn.comp_fiber {n m N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {F : Cn m × Cn N → G} {Φ : Cn n × Cn N → Cn m}
    {V : Set (Cn n × Cn N)} {U : Set (Cn m × Cn N)}
    (hF : DifferentiableOn ℂ F U) (hΦ : DifferentiableOn ℂ Φ V)
    (hMaps : ∀ x ∈ V, (Φ x, x.2) ∈ U) :
    DifferentiableOn ℂ (fun y => F (Φ y, y.2)) V := by
  have hsnd : DifferentiableOn ℂ (fun y : Cn n × Cn N => y.2) V :=
    (ContinuousLinearMap.snd ℂ (Cn n) (Cn N)).differentiableOn
  exact hF.comp (hΦ.prodMk hsnd) hMaps

/-- Global holomorphy of `(w, θ) ↦ F (Φ (w, θ), θ)`. -/
theorem Differentiable.comp_fiber {n m N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {F : Cn m × Cn N → G} {Φ : Cn n × Cn N → Cn m}
    (hF : Differentiable ℂ F) (hΦ : Differentiable ℂ Φ) :
    Differentiable ℂ (fun y => F (Φ y, y.2)) :=
  fun x => DifferentiableAt.comp_fiber (hF (Φ x, x.2)) (hΦ x)

/-- Global holomorphy of `(u, θ) ↦ F (g u, θ)` (`c84:lem:9.1` Step 3(e)). -/
theorem Differentiable.comp_fst_map {k m N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {F : Cn m × Cn N → G} {g : Cn k → Cn m}
    (hF : Differentiable ℂ F) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun y : Cn k × Cn N => F (g y.1, y.2)) :=
  Differentiable.comp_fiber hF (hg.comp (ContinuousLinearMap.fst ℂ (Cn k) (Cn N)).differentiable)

/-- Pointwise fiberwise right-inverse holomorphy (`c84:lem:9.1` Step 3(d) &
`c84:aux:W3-hol-normalization` Step 6): if `T(Ψ(w, θ), θ) = w` near `x = (w₀, θ₀)`, `T` is
`ℂ`-differentiable at `(Ψ x, x.2)`, `Ψ` is `ℝ`-differentiable at `x`, `paramSlice Ψ x.2` is
`ℂ`-differentiable at `x.1` (equivalently `dzbarParam = 0` at `x`), then all `dthetabar`
derivatives of `Ψ` vanish at `x` and `Ψ` is `ℂ`-differentiable at `x`. -/
theorem dthetabar_eq_zero_of_fiber_right_inv {n N : ℕ} {T Ψ : Cn n × Cn N → Cn n}
    {x : Cn n × Cn N} (hT : DifferentiableAt ℂ T (Ψ x, x.2))
    (hΨ_real : DifferentiableAt ℝ Ψ x)
    (hΨ_zbar : ∀ (j i : Fin n), dzbarParam j (fun y => Ψ y i) x = 0)
    (hInv : (fun y : Cn n × Cn N => T (Ψ y, y.2)) =ᶠ[nhds x] Prod.fst) :
    (∀ (l : Fin N) (i : Fin n), dthetabar l (fun y => Ψ y i) x = 0) ∧
      DifferentiableAt ℂ Ψ x := by
  let w : Cn n := x.1
  let θ : Cn N := x.2
  have hx_eq : (w, θ) = x := Prod.mk.eta
  have hΨ_coord_real : ∀ i : Fin n, DifferentiableAt ℝ (fun y => Ψ y i) x := fun i =>
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp x hΨ_real
  have hΨθ : DifferentiableAt ℂ (paramSlice Ψ θ) w := by
    refine differentiableAt_complex_cn_iff.mpr fun i => ?_
    rw [differentiableAt_complex_iff_dzbar_eq_zero]
    have hinl : DifferentiableAt ℝ (fun z' : Cn n => (z', θ)) w :=
      ((ContinuousLinearMap.id ℝ (Cn n)).hasFDerivAt.prodMk (hasFDerivAt_const θ w)).differentiableAt
    have hsliceR : DifferentiableAt ℝ (fun z' : Cn n => Ψ (z', θ) i) w := by
      have h1 : DifferentiableAt ℝ (fun y => Ψ y i) (w, θ) := hx_eq.symm ▸ hΨ_coord_real i
      exact h1.comp w hinl
    refine ⟨hsliceR, fun j => ?_⟩
    have h1 : DifferentiableAt ℝ (fun y => Ψ y i) (w, θ) := hx_eq.symm ▸ hΨ_coord_real i
    rw [← dzbarParam_eq_dzbar_slice h1 j, hx_eq]
    exact hΨ_zbar j i
  have hTθ : DifferentiableAt ℂ (paramSlice T θ) (Ψ x) := by
    have hinlC : DifferentiableAt ℂ (fun z' : Cn n => (z', θ)) (Ψ x) :=
      ((ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt.prodMk
        (hasFDerivAt_const θ (Ψ x))).differentiableAt
    exact hT.comp (Ψ x) hinlC
  have hInvθ : (paramSlice T θ ∘ paramSlice Ψ θ) =ᶠ[nhds w] (id : Cn n → Cn n) := by
    have hcont : ContinuousAt (fun z' : Cn n => (z', θ)) w :=
      continuousAt_id.prodMk continuousAt_const
    have hnhds : Filter.Tendsto (fun z' : Cn n => (z', θ)) (nhds w) (nhds x) := by
      simpa [hx_eq] using hcont.tendsto
    exact hInv.comp_tendsto hnhds
  have hΨx_eq : paramSlice Ψ θ w = Ψ x := by simp [paramSlice, w, θ, hx_eq]
  have hTθ' : DifferentiableAt ℂ (paramSlice T θ) (paramSlice Ψ θ w) := hΨx_eq.symm ▸ hTθ
  have hcomp_id :
      (fderiv ℂ (paramSlice T θ) (Ψ x)).comp (fderiv ℂ (paramSlice Ψ θ) w) =
        ContinuousLinearMap.id ℂ (Cn n) := by
    have hfderiv_eq : fderiv ℂ (paramSlice T θ ∘ paramSlice Ψ θ) w =
        fderiv ℂ (fun z' : Cn n => z') w := hInvθ.fderiv_eq
    have hid_fd : fderiv ℂ (fun z' : Cn n => z') w = ContinuousLinearMap.id ℂ (Cn n) :=
      (ContinuousLinearMap.id ℂ (Cn n)).hasFDerivAt.fderiv
    rw [fderiv_comp w hTθ' hΨθ, hΨx_eq, hid_fd] at hfderiv_eq
    exact hfderiv_eq
  let A : Cn n →L[ℂ] Cn n := fderiv ℂ (paramSlice T θ) (Ψ x)
  let B : Cn n →L[ℂ] Cn n := fderiv ℂ (paramSlice Ψ θ) w
  have hB_inj : Function.Injective B := by
    intro u v huv
    have h1 := congrArg A huv
    simpa [A, B, ← ContinuousLinearMap.comp_apply, hcomp_id] using h1
  have hB_surj : Function.Surjective B :=
    LinearMap.injective_iff_surjective.mp hB_inj
  have hA_inj : Function.Injective A := by
    intro u v huv
    obtain ⟨u', rfl⟩ := hB_surj u
    obtain ⟨v', rfl⟩ := hB_surj v
    have h1 : (A.comp B) u' = (A.comp B) v' := huv
    rw [hcomp_id] at h1
    simpa using congrArg B h1
  have hdbar : ∀ (l : Fin N) (i : Fin n), dthetabar l (fun y => Ψ y i) x = 0 := by
    intro l
    let ξ : Cn n := Cn.mk fun i => dthetabar l (fun y => Ψ y i) x
    have hAξ : A ξ = 0 := by
      apply Cn.ext
      intro k
      have hTk : DifferentiableAt ℂ (fun y => T y k) (Ψ x, x.2) :=
        differentiableAt_complex_param_cn_iff.mp hT k
      have hTkR : DifferentiableAt ℝ (fun y => T y k) (Ψ x, x.2) :=
        (hTk.hasFDerivAt.restrictScalars ℝ).differentiableAt
      have hInv_k : (fun y : Cn n × Cn N => T (Ψ y, y.2) k) =ᶠ[nhds x] fun y => y.1 k :=
        hInv.mono fun y hy => congrArg (fun z : Cn n => z k) hy
      have hlhs : dthetabar l (fun y => T (Ψ y, y.2) k) x = 0 := by
        rw [dthetabar_congr_of_eventuallyEq hInv_k l]
        exact dthetabar_fst l (fun z : Cn n => z k) x
      have hrhs := dthetabar_comp_fiber_of_holomorphic hTk hΨ_real l
      rw [hlhs] at hrhs
      have hsum_eq : (A ξ) k =
          ∑ i : Fin n, dzParam i (fun y => T y k) (Ψ x, x.2) *
            dthetabar l (fun y => Ψ y i) x := by
        change (fderiv ℂ (paramSlice T θ) (Ψ x) ξ) k = _
        rw [fderiv_complex_apply_eq_sum_dz hTθ ξ k]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hslice_dz : dzParam i (fun y => T y k) (Ψ x, θ) =
            dz i (fun z' => paramSlice T θ z' k) (Ψ x) :=
          dzParam_eq_dz_slice hTkR i
        rw [← hslice_dz]
      exact hsum_eq.trans hrhs.symm
    have hξ0 : ξ = 0 := hA_inj (by rw [hAξ, map_zero])
    intro i
    have hi := congrArg (fun z : Cn n => z i) hξ0
    simpa [ξ] using hi
  refine ⟨hdbar, differentiableAt_complex_param_cn_iff.mpr fun i => ?_⟩
  exact differentiableAt_complex_param_iff.mpr
    ⟨hΨ_coord_real i, fun j => hΨ_zbar j i, fun l => hdbar l i⟩

/-- Open-set version of fiberwise right-inverse holomorphy: if `T` is holomorphic on `U`, `Ψ` is
real-differentiable on open `V` with `dzbarParam = 0` on `V`, and `T(Ψ(w, θ), θ) = w` on `V`,
then `Ψ` is holomorphic on `V`. -/
theorem differentiableOn_complex_of_fiber_right_inv {n N : ℕ}
    {V U : Set (Cn n × Cn N)} (hV : IsOpen V) (hU : IsOpen U)
    {T Ψ : Cn n × Cn N → Cn n} (hT : DifferentiableOn ℂ T U)
    (hMaps : ∀ x ∈ V, (Ψ x, x.2) ∈ U)
    (hΨ_real : DifferentiableOn ℝ Ψ V)
    (hΨ_zbar : ∀ (j i : Fin n), ∀ x ∈ V, dzbarParam j (fun y => Ψ y i) x = 0)
    (hInv : ∀ x ∈ V, T (Ψ x, x.2) = x.1) :
    DifferentiableOn ℂ Ψ V := by
  intro x hx
  have hTx : DifferentiableAt ℂ T (Ψ x, x.2) :=
    hT.differentiableAt (hU.mem_nhds (hMaps x hx))
  have hΨx : DifferentiableAt ℝ Ψ x := hΨ_real.differentiableAt (hV.mem_nhds hx)
  have hev : (fun y : Cn n × Cn N => T (Ψ y, y.2)) =ᶠ[nhds x] Prod.fst :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hx) fun y hy => hInv y hy
  exact (dthetabar_eq_zero_of_fiber_right_inv hTx hΨx
    (fun j i => hΨ_zbar j i x hx) hev).2.differentiableWithinAt

/-- Global version of fiberwise right-inverse holomorphy on `ℂⁿ × ℂᴺ`. -/
theorem differentiable_complex_of_fiber_right_inv {n N : ℕ} {T Ψ : Cn n × Cn N → Cn n}
    (hT : Differentiable ℂ T) (hΨ_real : Differentiable ℝ Ψ)
    (hΨ_zbar : ∀ (j i : Fin n) (x : Cn n × Cn N), dzbarParam j (fun y => Ψ y i) x = 0)
    (hInv : ∀ x : Cn n × Cn N, T (Ψ x, x.2) = x.1) :
    Differentiable ℂ Ψ := by
  intro x
  exact (dthetabar_eq_zero_of_fiber_right_inv (hT (Ψ x, x.2)) (hΨ_real x)
    (fun j i => hΨ_zbar j i x) (Filter.Eventually.of_forall hInv)).2

/-- Polynomial version (`c84:lem:9.1` Step 3(d), `c84:aux:W3-hol-normalization` Step 6): if
`p, q : Fin n → Poly (Fin n ⊕ Fin N)` satisfy `(p k).IsHolomorphic`, `(q i).IsHolomorphicInZ`, and
their associated maps `T, Ψ : ℂⁿ × ℂᴺ → ℂⁿ` satisfy `T (Ψ x, x.2) = x.1` for all `x`, then every
`q i` is a holomorphic polynomial in `(w, θ)`. -/
theorem Poly.isHolomorphic_of_fiber_right_inv {n N : ℕ}
    {p q : Fin n → Poly (Fin n ⊕ Fin N)}
    (hp : ∀ k : Fin n, (p k).IsHolomorphic)
    (hq : ∀ i : Fin n, (q i).IsHolomorphicInZ)
    (hInv : ∀ x : Cn n × Cn N, ∀ k : Fin n,
      Poly.toFnParam (p k) (Cn.mk (fun i => Poly.toFnParam (q i) x), x.2) = x.1 k) :
    ∀ i : Fin n, (q i).IsHolomorphic := by
  let T : Cn n × Cn N → Cn n := fun x => Cn.mk fun k => Poly.toFnParam (p k) x
  let Ψ : Cn n × Cn N → Cn n := fun x => Cn.mk fun i => Poly.toFnParam (q i) x
  have hT : Differentiable ℂ T := fun x =>
    differentiableAt_complex_param_cn_iff.mpr fun k => (hp k).differentiable_toFnParam x
  have hΨ_real : Differentiable ℝ Ψ := by
    have hsum : Ψ = fun x => ∑ i : Fin n, (Poly.toFnParam (q i) x) • (Cn.e i : Cn n) := by
      funext x; exact Cn.eq_sum_smul_e (Ψ x)
    rw [hsum]
    intro x
    exact DifferentiableAt.fun_sum fun i _ =>
      (((Poly.contDiff_toFnParam (k := ∞) (q i)).contDiffAt).differentiableAt (by simp)).smul_const
        (Cn.e i)
  have hΨ_zbar : ∀ (j i : Fin n) (x : Cn n × Cn N), dzbarParam j (fun y => Ψ y i) x = 0 := by
    intro j i x
    have h := (Poly.isHolomorphicInZ_iff_dzbarParam (q i)).mp (hq i) j
    exact congrFun h x
  have hInv' : ∀ x : Cn n × Cn N, T (Ψ x, x.2) = x.1 := fun x =>
    Cn.ext fun k => hInv x k
  intro i
  refine (hq i).isHolomorphic_of_dthetabar_eq_zero fun l x => ?_
  exact (dthetabar_eq_zero_of_fiber_right_inv (hT (Ψ x, x.2)) (hΨ_real x)
    (fun j i' => hΨ_zbar j i' x) (Filter.Eventually.of_forall hInv')).1 l i

end FiberHolomorphy

end ParamChainRules

end Catlin

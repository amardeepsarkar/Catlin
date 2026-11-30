import Mathlib
import Catlin.Core.Param

/-!
# Catlin.Sanity.CoreParam

Non-vacuity and regression examples for `Catlin.Core.Param`: each example computes a concrete
value or proves a property that a wrong direction tuple, swapped conjugation, or broken slice /
weight / `N = 0` reduction would falsify.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Sanity

open Catlin

section CoordTests

variable {n N : ℕ}

/-- Coordinate `z_j` on `ℂⁿ × ℂᴺ` satisfies `∂z_j/∂z_k = δ_{jk}` and `∂z_j/∂z̄_k = 0`. -/
theorem dzParam_coord (j k : Fin n) (x : Cn n × Cn N) :
    dzParam k (fun y : Cn n × Cn N => y.1 j) x = if j = k then 1 else 0 := by
  rw [dzParam_fst k (fun z : Cn n => z j) x]
  have hf : fderiv ℝ (fun z : Cn n => z j) x.1 =
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ : Cn n →L[ℝ] ℂ) :=
    ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).fderiv
  simp only [dz, dzDir, hf]
  by_cases h : j = k
  · subst h; simp [Cn.e]; ring_nf
  · simp [Cn.e, h]

theorem dzbarParam_coord (j k : Fin n) (x : Cn n × Cn N) :
    dzbarParam k (fun y : Cn n × Cn N => y.1 j) x = 0 := by
  rw [dzbarParam_fst k (fun z : Cn n => z j) x]
  have hf : fderiv ℝ (fun z : Cn n => z j) x.1 =
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ : Cn n →L[ℝ] ℂ) :=
    ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ).fderiv
  simp only [dzbar, dzbarDir, hf]
  by_cases h : j = k
  · subst h; simp [Cn.e]
  · simp [Cn.e, h]

/-- Coordinate `θ_l` on `ℂⁿ × ℂᴺ` satisfies `∂θ_l/∂θ_m = δ_{lm}`, `∂θ_l/∂θ̄_m = 0`, and its
`z`-derivatives vanish. -/
theorem dtheta_coord (l m : Fin N) (x : Cn n × Cn N) :
    dtheta m (fun y : Cn n × Cn N => y.2 l) x = if l = m then 1 else 0 := by
  have hf : fderiv ℝ (fun y : Cn n × Cn N => y.2 l) x =
      (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))) :=
    (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))).fderiv
  simp only [dtheta, dzDir, etheta_def, hf]
  by_cases h : l = m
  · subst h; simp [Cn.e]; ring_nf
  · simp [Cn.e, h]

theorem dthetabar_coord (l m : Fin N) (x : Cn n × Cn N) :
    dthetabar m (fun y : Cn n × Cn N => y.2 l) x = 0 := by
  have hf : fderiv ℝ (fun y : Cn n × Cn N => y.2 l) x =
      (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))) :=
    (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))).fderiv
  simp only [dthetabar, dzbarDir, etheta_def, hf]
  by_cases h : l = m
  · subst h; simp [Cn.e]
  · simp [Cn.e, h]

theorem dzParam_theta_coord (j : Fin n) (l : Fin N) (x : Cn n × Cn N) :
    dzParam j (fun y : Cn n × Cn N => y.2 l) x = 0 := by
  have hf : fderiv ℝ (fun y : Cn n × Cn N => y.2 l) x =
      (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))) :=
    (((EuclideanSpace.proj l : Cn N →L[ℂ] ℂ).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ (Cn n) (Cn N))).fderiv
  simp [dzParam, dzDir, ez_def, hf]

/-- Concrete mixed Wirtinger derivative on `ℂ² × ℂ¹`:
`∂_{z_0} ∂_{θ̄_0} (z_0 θ̄_0) = 1`, together with commutation of the `z`- and `θ̄`-derivatives. -/
example (x : Cn 2 × Cn 1) :
    let f : Cn 2 × Cn 1 → ℂ := fun y => y.1 0 * conj (y.2 0)
    wirtParam (Pi.single 0 1) 0 0 (Pi.single 0 1) f x = 1 ∧
      wirtDir ez (Pi.single 0 1) 0 (wirtDir etheta 0 (Pi.single 0 1) f) x =
        wirtDir etheta 0 (Pi.single 0 1) (wirtDir ez (Pi.single 0 1) 0 f) x := by
  intro f
  have hbar : wirtDir (etheta : Fin 1 → Cn 2 × Cn 1) 0 (Pi.single 0 1) f = fun y => y.1 0 := by
    funext y
    change dzbarDir (etheta 0) (fun w : Cn 2 × Cn 1 => w.1 0 * conj (w.2 0)) y = y.1 0
    have hd1 : HasFDerivAt (fun w : Cn 2 × Cn 1 => w.1 0)
        (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ (Cn 2) (Cn 1))) y :=
      (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (Cn 2) (Cn 1))).hasFDerivAt
    have hd2 : HasFDerivAt (fun w : Cn 2 × Cn 1 => conj (w.2 0))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).comp
            (ContinuousLinearMap.snd ℝ (Cn 2) (Cn 1)))) y :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ (Cn 2) (Cn 1)))).hasFDerivAt
    have hmul : HasFDerivAt (fun w : Cn 2 × Cn 1 => w.1 0 * conj (w.2 0)) _ y := hd1.mul hd2
    simp only [dzbarDir, etheta_def, hmul.fderiv]
    simp [Cn.e]
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨?_, ?_⟩
  · rw [wirtParam_def, hbar]
    change (dzDir (ez 0))^[1] ((dzDir (ez 1))^[0] (fun y : Cn 2 × Cn 1 => y.1 0)) x = 1
    simpa [dzParam] using dzParam_coord (0 : Fin 2) 0 x
  · have hf_eq : f = Poly.toFnParam (Poly.zParam 0 * Poly.thetabar 0) := by
      funext y; simp [f]
    have hsm : ContDiffOn ℝ ∞ f Set.univ := by
      rw [hf_eq]; exact (Poly.contDiff_toFnParam _).contDiffOn
    exact wirtParam_comm_on hsm isOpen_univ _ _ _ _ (Set.mem_univ x)

/-- Non-vacuous weighted homogeneous polynomial in `H(1; Λ*)` on `ℂ² × ℂ¹` with
`λ = (1, 2)` (`μ = (1, 1/2)`) and `ε = 4`: `z_0 + z_1 z̄_1 + θ_0² θ̄_0²` has weight `1`, and its
`θ = 0` slice lies in `H(1; Λ)` on `ℂ²`. -/
example :
    let μ : Fin 2 → ℝ := ![1, 1 / 2]
    let p : Poly (Fin 2 ⊕ Fin 1) :=
      Poly.zParam 0 + Poly.zParam 1 * Poly.zbarParam 1 +
        Poly.zmonoParam 0 0 ![2] ![2]
    p.IsHomog (paramWt μ 4) 1 ∧ (Poly.slice p 0).IsHomog μ 1 := by
  intro μ p
  have hz0 : (Poly.zParam 0 : Poly (Fin 2 ⊕ Fin 1)).IsHomog (paramWt μ 4) 1 := by
    simpa [Poly.IsHomog, Poly.zParam, Poly.z, paramWt, μ] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt μ 4) (paramWt μ 4))
        (Sum.inl (Sum.inl (0 : Fin 2))))
  have hz1 : (Poly.zParam 1 * Poly.zbarParam 1 : Poly (Fin 2 ⊕ Fin 1)).IsHomog (paramWt μ 4) 1 := by
    have h1 : (Poly.zParam 1 : Poly (Fin 2 ⊕ Fin 1)).IsHomog (paramWt μ 4) (1 / 2) := by
      simpa [Poly.IsHomog, Poly.zParam, Poly.z, paramWt, μ] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt μ 4) (paramWt μ 4))
          (Sum.inl (Sum.inl (1 : Fin 2))))
    have h2 : (Poly.zbarParam 1 : Poly (Fin 2 ⊕ Fin 1)).IsHomog (paramWt μ 4) (1 / 2) := by
      simpa [Poly.IsHomog, Poly.zbarParam, Poly.zbar, paramWt, μ] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim (paramWt μ 4) (paramWt μ 4))
          (Sum.inr (Sum.inl (1 : Fin 2))))
    have hmul := h1.mul h2
    norm_num at hmul
    exact hmul
  have hθ : (Poly.zmonoParam (n := 2) (N := 1) 0 0 ![2] ![2]).IsHomog (paramWt μ 4) 1 := by
    have hm := Poly.isHomog_zmonoParam μ 4 (0 : Fin 2 → ℕ) 0 (![2] : Fin 1 → ℕ) ![2]
    have hwt : wtParam μ 4 (0 : Fin 2 → ℕ) 0 (![2] : Fin 1 → ℕ) ![2] = 1 := by
      simp [wtParam_eq]
      norm_num
    rwa [hwt] at hm
  have hp : p.IsHomog (paramWt μ 4) 1 := (hz0.add hz1).add hθ
  exact ⟨hp, hp.slice_zero⟩

/-- A polynomial `z_1 + θ̄_0 z_0` is holomorphic in `z` (even though `θ̄_0` occurs!), its formal
slice at `θ` is holomorphic on `ℂ²`, and its slice evaluation matches `paramSlice`. -/
example (z : Cn 2) (θ : Cn 1) :
    let q : Poly (Fin 2 ⊕ Fin 1) := Poly.zParam 1 + Poly.thetabar 0 * Poly.zParam 0
    q.IsHolomorphicInZ ∧ (Poly.slice q θ).IsHolomorphic ∧
      Poly.toFn (Poly.slice q θ) z = z 1 + conj (θ 0) * z 0 := by
  intro q
  have hq : q.IsHolomorphicInZ :=
    (Poly.isHolomorphicInZ_zParam 1).add
      ((Poly.isHolomorphicInZ_thetabar 0).mul (Poly.isHolomorphicInZ_zParam 0))
  refine ⟨hq, hq.slice θ, ?_⟩
  simp [q, Poly.toFn]

/-- `N = 0` reductions: `wirtParam`, `wtParam`, `Poly.toFnParam`, and `Poly.IsHomog (paramWt μ ε)`
reduce directly to `wirt`, `wt`, `Poly.toFn`, and `Poly.IsHomog μ`. -/
example (α β : Fin n → ℕ) (γ δ : Fin 0 → ℕ) (f : Cn n × Cn 0 → ℂ) (z : Cn n) (θ : Cn 0) :
    wirtParam α β γ δ f (z, θ) = wirt α β (paramSlice f 0) z :=
  wirtParam_zero_right α β γ δ f z θ

example (μ : Fin n → ℝ) (ε t : ℝ) (p : Poly (Fin n ⊕ Fin 0)) (z : Cn n) (θ : Cn 0) :
    Poly.toFnParam p (z, θ) = Poly.toFn (Poly.equivZero p) z ∧
      (p.IsHomog (paramWt μ ε) t ↔ (Poly.equivZero p).IsHomog μ t) :=
  ⟨Poly.toFnParam_zero_right p z θ, Poly.isHomog_paramWt_zero_iff μ ε t p⟩

/-- `CVField.ofCoeffs` preserves `(0,1)` coefficients without conjugating `i` to `-i`. -/
example (k : Fin 2) (z : Cn 2) :
    (CVField.ofCoeffs (fun _ _ => (1 : ℂ)) (fun _ _ => Complex.I)).coeffBar k z = Complex.I := by
  simp

end CoordTests

end Catlin.Sanity

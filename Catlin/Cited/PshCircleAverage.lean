import Catlin.Standard.Psh.PshCircleAverage

/-!
# Catlin.Cited.PshCircleAverage

Foundational result `found:psh-circle-average` (Chapter W3 Foundations): circle averages of
plurisubharmonic polynomials — if `P(ζ, θ)` is a plurisubharmonic real polynomial on `ℂᵏ × ℂˡ`,
then its circle average
`(ζ, θ) ↦ (2π)⁻¹ ∫_{0..2π} P(e^{iφ} ζ, θ) dφ`
is a plurisubharmonic real polynomial on `ℂᵏ × ℂˡ`, obtained by keeping exactly the monomials
`ζ^α ζ̄^β θ^γ θ̄^δ` with `|α| = |β|` (`midxAbs α = midxAbs β`).

Proved completely without `sorry` or custom axioms via `Catlin.Standard.Psh.PshCircleAverage`
(using Fourier orthogonality on `[0, 2π]`, polynomial differentiation under the integral sign,
holomorphic pullback under unitary circle rotations, and convexity/closedness of `Matrix.PosSemidef`
via `Catlin.Standard.Psh.PshLimit.posSemidef_intervalIntegral`), together with weighted, full-`ℂⁿ`,
single-coordinate, and downstream `c84:aux:W3-rank-R` / `c84:aux:W3-scaling` adapters.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder Topology
open MeasureTheory Catlin

namespace Catlin.Cited

/-- [found:psh-circle-average] Circle averages of plurisubharmonic polynomials: if `P(ζ, θ)` is a
plurisubharmonic real polynomial on `ℂᵏ × ℂˡ` (`cplx r = Poly.toFnParam P`, `C84.IsPshParam r`),
then `(ζ, θ) ↦ (2π)⁻¹ ∫_{0..2π} r(e^{iφ} ζ, θ) dφ` is a plurisubharmonic real polynomial on
`ℂᵏ × ℂˡ`, represented by a formal polynomial `Q : Poly (Fin k ⊕ Fin l)` of total degree
`≤ P.totalDegree` whose `(α, β, γ, δ)`-coefficient equals `Poly.zcoeffParam P α β γ δ` if
`midxAbs α = midxAbs β` (`|α| = |β|`) and `0` otherwise.
(Each `P(e^{iφ} ·, ·)` is psh; differentiation under the integral sign for polynomials is
finite-dimensional linear algebra; the Hermitian PSD cone is convex and closed.) -/
theorem pshCircleAverage {k l : ℕ}
    {r : Cn k × Cn l → ℝ} {P : Poly (Fin k ⊕ Fin l)}
    (hr : cplx r = Poly.toFnParam P)
    (hpsh : C84.IsPshParam r) :
    let r_avg : Cn k × Cn l → ℝ := fun x =>
      (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), r (Complex.exp (Complex.I * (φ : ℂ)) • x.1, x.2)
    (∃ Q : Poly (Fin k ⊕ Fin l),
      Q.totalDegree ≤ P.totalDegree ∧
      (∀ (α β : Fin k → ℕ) (γ δ : Fin l → ℕ),
        Poly.zcoeffParam Q α β γ δ =
          if midxAbs α = midxAbs β then Poly.zcoeffParam P α β γ δ else 0) ∧
      cplx r_avg = Poly.toFnParam Q) ∧
    C84.IsPshParam r_avg := by
  dsimp only
  obtain ⟨hdeg, hcplx, hpsh_avg⟩ := Standard.Psh.isPshParam_circleAvgParam hr hpsh
  refine ⟨⟨Standard.Psh.circleAvgPolyParam P, hdeg, ?_, hcplx⟩, hpsh_avg⟩
  intro α β γ δ
  exact Standard.Psh.zcoeffParam_circleAvgPolyParam P α β γ δ

/-! ### Part 1: Fourier Orthogonality & Weighted Circle Averaging on `ℂⁿ` -/

/-- Normalized `[0, 2π]` Fourier mode orthogonality:
`(2π)⁻¹ ∫_{0..2π} exp(i m φ) dφ = 1` if `m = 0` and `0` otherwise. -/
theorem pshCircleAverage_exp_int (m : ℤ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
      if m = 0 then 1 else 0 :=
  Standard.Psh.circle_average_exp_int m

/-- Weighted circle averaging on `ℂⁿ`: for any weights `w : Fin n → ℕ`, averaging
`r(circleActByWeight w φ z)` over `φ ∈ [0, 2π]` preserves polynomiality (`circleAvgPolyByWeight w P`),
`totalDegree ≤ P.totalDegree`, `C84.IsPshOn Set.univ`, and `CConvexGromov.IsContinuousPSH Set.univ`. -/
theorem pshCircleAverage_byWeight {n : ℕ} (w : Fin n → ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (Standard.Psh.circleAvgPolyByWeight w P).totalDegree ≤ P.totalDegree ∧
      cplx (Standard.Psh.circleAvgByWeight w r) =
        Poly.toFn (Standard.Psh.circleAvgPolyByWeight w P) ∧
      C84.IsPshOn Set.univ (Standard.Psh.circleAvgByWeight w r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (Standard.Psh.circleAvgByWeight w r) :=
  Standard.Psh.isPshOn_circleAvgByWeight w hr hpsh

/-- Self-contained formal-polynomial weighted circle averaging on `ℂⁿ`. -/
theorem pshCircleAverage_byWeight_poly_re {n : ℕ} (w : Fin n → ℕ) {P : Poly (Fin n)}
    (hreal : ∀ z : Cn n, (Poly.toFn P z).im = 0)
    (hpsh : C84.IsPshOn Set.univ (fun z : Cn n => (Poly.toFn P z).re)) :
    let P_avg := Standard.Psh.circleAvgPolyByWeight w P
    let r_avg := fun z : Cn n => (Poly.toFn P_avg z).re
    P_avg.totalDegree ≤ P.totalDegree ∧
      cplx r_avg = Poly.toFn P_avg ∧
      (∀ z : Cn n, r_avg z = Standard.Psh.circleAvgByWeight w (fun y => (Poly.toFn P y).re) z) ∧
      C84.IsPshOn Set.univ r_avg ∧
      CConvexGromov.IsContinuousPSH Set.univ r_avg :=
  Standard.Psh.isPshOn_re_circleAvgPolyByWeight w hreal hpsh

/-- Differentiation under the integral sign for the complex Hessian of a polynomial under weighted
circle averaging on `ℂⁿ`. -/
theorem pshCircleAverage_byWeight_complexHessian {n : ℕ} (w : Fin n → ℕ)
    {r : Cn n → ℝ} {P : Poly (Fin n)} (hr : cplx r = Poly.toFn P)
    (z : Cn n) (a b : Fin n) :
    IntervalIntegrable
        (fun φ : ℝ =>
          DF78.complexHessian (fun y => r (Standard.Psh.circleActByWeight w φ y)) z a b)
        volume (0 : ℝ) (2 * Real.pi) ∧
      DF78.complexHessian (Standard.Psh.circleAvgByWeight w r) z a b =
        ((2 * Real.pi)⁻¹ : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            DF78.complexHessian (fun y => r (Standard.Psh.circleActByWeight w φ y)) z a b :=
  Standard.Psh.complexHessian_circleAvgByWeight w hr z a b

/-- Weighted circle averaging preserves weighted polynomial homogeneity `Poly.IsHomog μ t`. -/
theorem pshCircleAverage_byWeight_isHomog {n : ℕ} (w : Fin n → ℕ) {μ : Fin n → ℝ} {t : ℝ}
    {P : Poly (Fin n)} (hP : P.IsHomog μ t) :
    (Standard.Psh.circleAvgPolyByWeight w P).IsHomog μ t :=
  Standard.Psh.isHomog_circleAvgPolyByWeight w hP

/-! ### Part 2: Constructive Parameter-Space, Full `ℂⁿ`, and Single-Coordinate Forms -/

/-- Constructive parameter-space (`ℂᵏ × ℂˡ`, `IsPshParam`) form of `pshCircleAverage` exposing
`Standard.Psh.circleAvgParam` and `Standard.Psh.circleAvgPolyParam`. -/
theorem pshCircleAverage_param {k l : ℕ}
    {r : Cn k × Cn l → ℝ} {P : Poly (Fin k ⊕ Fin l)}
    (hr : cplx r = Poly.toFnParam P)
    (hpsh : C84.IsPshParam r) :
    (Standard.Psh.circleAvgPolyParam P).totalDegree ≤ P.totalDegree ∧
      cplx (Standard.Psh.circleAvgParam r) =
        Poly.toFnParam (Standard.Psh.circleAvgPolyParam P) ∧
      C84.IsPshParam (Standard.Psh.circleAvgParam r) :=
  Standard.Psh.isPshParam_circleAvgParam hr hpsh

/-- Self-contained formal-polynomial parameter-space version of `pshCircleAverage`. -/
theorem pshCircleAverage_param_poly_re {k l : ℕ} {P : Poly (Fin k ⊕ Fin l)}
    (hreal : ∀ x : Cn k × Cn l, (Poly.toFnParam P x).im = 0)
    (hpsh : C84.IsPshParam (fun x : Cn k × Cn l => (Poly.toFnParam P x).re)) :
    let P_avg := Standard.Psh.circleAvgPolyParam P
    let r_avg := fun x : Cn k × Cn l => (Poly.toFnParam P_avg x).re
    P_avg.totalDegree ≤ P.totalDegree ∧
      cplx r_avg = Poly.toFnParam P_avg ∧
      (∀ x : Cn k × Cn l,
        r_avg x = Standard.Psh.circleAvgParam (fun y => (Poly.toFnParam P y).re) x) ∧
      C84.IsPshParam r_avg :=
  Standard.Psh.isPshParam_re_circleAvgPolyParam hreal hpsh

/-- Complex polynomial evaluation identity for circle averaging on `ℂᵏ × ℂˡ`. -/
theorem pshCircleAverage_toFnParam {k l : ℕ} (P : Poly (Fin k ⊕ Fin l)) (x : Cn k × Cn l) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Poly.toFnParam P (Complex.exp (Complex.I * (φ : ℂ)) • x.1, x.2)) =
      Poly.toFnParam (Standard.Psh.circleAvgPolyParam P) x :=
  Standard.Psh.circle_average_toFnParam P x

/-- Full `ℂⁿ` circle average `z ↦ (2π)⁻¹ ∫_{0..2π} r(e^{iφ} z) dφ` keeping monomials with
`midxAbs α = midxAbs β` (`|α| = |β|`). -/
theorem pshCircleAverage_cn {n : ℕ} {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (Standard.Psh.circleAvgPolyCn P).totalDegree ≤ P.totalDegree ∧
      (∀ α β : Fin n → ℕ,
        Poly.zcoeff (Standard.Psh.circleAvgPolyCn P) α β =
          if midxAbs α = midxAbs β then Poly.zcoeff P α β else 0) ∧
      cplx (Standard.Psh.circleAvgCn r) = Poly.toFn (Standard.Psh.circleAvgPolyCn P) ∧
      C84.IsPshOn Set.univ (Standard.Psh.circleAvgCn r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (Standard.Psh.circleAvgCn r) :=
  Standard.Psh.isPshOn_circleAvgCn hr hpsh

/-- Single-coordinate circle average on `ℂⁿ` keeping monomials with `α i = β i`. -/
theorem pshCircleAverage_coord {n : ℕ} (i : Fin n) {r : Cn n → ℝ} {P : Poly (Fin n)}
    (hr : cplx r = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ r) :
    (Standard.Psh.circleAvgPolyCoord i P).totalDegree ≤ P.totalDegree ∧
      (∀ α β : Fin n → ℕ,
        Poly.zcoeff (Standard.Psh.circleAvgPolyCoord i P) α β =
          if α i = β i then Poly.zcoeff P α β else 0) ∧
      cplx (Standard.Psh.circleAvgCoord i r) = Poly.toFn (Standard.Psh.circleAvgPolyCoord i P) ∧
      C84.IsPshOn Set.univ (Standard.Psh.circleAvgCoord i r) ∧
      CConvexGromov.IsContinuousPSH Set.univ (Standard.Psh.circleAvgCoord i r) :=
  Standard.Psh.isPshOn_circleAvgCoord i hr hpsh

/-! ### Part 3: Downstream Caller Adapters (`c84:aux:W3-rank-R` & `c84:aux:W3-scaling`) -/

/-- `c84:aux:W3-rank-R` Step 5 adapter on `ℂ²`: if `G(u, θ)` (`z 0 = u`, `z 1 = θ`) is a real
plurisubharmonic polynomial vanishing at `u = 0`, then with
`c(θ) := (dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ])).re`, `c(θ)` is real-valued, equals
`C84.LeviForm G (Cn.mk ![0, θ]) (Cn.e 0) (Cn.e 0)`, is a polynomial in `(θ, θ̄)`, the circle
average `circleAvgFin2Coord0 G` splits as `c(θ)|u|² + Ē(u, θ)` with `Ē` of `(u, ū)`-degree `≥ 4`,
and `(u, θ) ↦ c(θ)|u|²` is plurisubharmonic on `ℂ²`. -/
theorem pshCircleAverage_fin2_quad_of_vanish_coord0
    {G : Cn 2 → ℝ} {P : Poly (Fin 2)}
    (hr : cplx G = Poly.toFn P)
    (hpsh : C84.IsPshOn Set.univ G)
    (hzero : ∀ θ : ℂ, G (Cn.mk ![0, θ]) = 0) :
    let c : ℂ → ℝ := fun θ => (dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ])).re
    (∀ θ : ℂ, (c θ : ℂ) = dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) ∧
        dz 0 (dzbar 0 (cplx G)) (Cn.mk ![0, θ]) =
          C84.LeviForm G (Cn.mk ![0, θ]) (Cn.e 0) (Cn.e 0)) ∧
      (∃ p : Poly (Fin 1), ∀ θ : ℂ, (c θ : ℂ) = Poly.zeval p (fun _ => θ)) ∧
      (∃ (E_bar : Cn 2 → ℝ) (P_E : Poly (Fin 2)),
        cplx E_bar = Poly.toFn P_E ∧
        (∀ α β : Fin 2 → ℕ, Poly.zcoeff P_E α β ≠ 0 → 4 ≤ α 0 + β 0 ∧ α 0 = β 0) ∧
        (∀ z : Cn 2, Standard.Psh.circleAvgFin2Coord0 G z = c (z 1) * ‖z 0‖ ^ 2 + E_bar z)) ∧
      C84.IsPshOn Set.univ (Standard.Psh.circleAvgFin2Coord0 G) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c (z 1) * ‖z 0‖ ^ 2) :=
  Standard.Psh.isPshOn_fin2_quad_of_vanish_coord0 hr hpsh hzero

/-- Planar circle average of a homogeneous polynomial `p : Poly (Fin 1)` of degree `m`. -/
theorem pshCircleAverage_homog_zeval {m : ℕ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p) (ζ : ℂ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Poly.zeval p (fun _ => Complex.exp (Complex.I * (φ : ℂ)) * ζ)) =
      if Even m then
        Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2) * ((‖ζ‖ ^ m : ℝ) : ℂ)
      else 0 :=
  Standard.Psh.circle_average_homog_zeval hp ζ

/-- Planar circle average of a real homogeneous polynomial `g : ℂ → ℝ` of degree `m`. -/
theorem pshCircleAverage_homog_real {m : ℕ} {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ)) (ζ : ℂ) :
    (2 * Real.pi)⁻¹ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), g (Complex.exp (Complex.I * (φ : ℂ)) * ζ)) =
      if Even m then
        (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re * ‖ζ‖ ^ m
      else 0 :=
  Standard.Psh.circle_average_homog_real hp hg ζ

/-- `c84:aux:W3-scaling` Step 8 adapter (`ℂ → ℝ`): a real homogeneous polynomial `g` of degree
`m` with `Δg ≥ 0` and `Δg ≠ 0` has `2 ≤ m`, `Even m`, and
`0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re`. -/
theorem pshCircleAverage_homog_laplacian_pos
    {m : ℕ} {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hlap_nn : ∀ ζ : ℂ, 0 ≤ Laplacian.laplacian g ζ)
    (hlap_ne : Laplacian.laplacian g ≠ 0) :
    2 ≤ m ∧ Even m ∧ 0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re :=
  Standard.Psh.even_and_diag_zcoeff_pos_of_homog_laplacian_nonneg hp hg hlap_nn hlap_ne

/-- `c84:aux:W3-scaling` Step 8 adapter (`Cn 1 → ℝ` version). -/
theorem pshCircleAverage_homog_cn1_laplacian_pos
    {m : ℕ} {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hlap_nn : ∀ z : Cn 1, 0 ≤ Laplacian.laplacian g z)
    (hlap_ne : Laplacian.laplacian g ≠ 0) :
    2 ≤ m ∧ Even m ∧ 0 < (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re :=
  Standard.Psh.even_and_diag_zcoeff_pos_of_homog_cn1_laplacian_nonneg hp hg hlap_nn hlap_ne

/-- `c84:aux:W3-scaling` Step 9 adapter on `ℂ²`: circle averaging `(ζ, θ) ↦ (Im θ)^l g(ζ)`
for `g` homogeneous of even degree `m` yields `c (Im θ)^l ‖ζ‖^m` (`c := (zcoeff p (m/2) (m/2)).re`)
and preserves `C84.IsPshOn Set.univ`. -/
theorem pshCircleAverage_fin2_im_pow_mul_norm_pow_of_homog
    {l m : ℕ} (hm : Even m) {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hpsh : C84.IsPshOn Set.univ (fun z : Cn 2 => (z 1).im ^ l * g (z 0))) :
    let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
    (∀ z : Cn 2,
      Standard.Psh.circleAvgFin2Coord0 (fun w : Cn 2 => (w 1).im ^ l * g (w 0)) z =
        c * (z 1).im ^ l * ‖z 0‖ ^ m) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c * (z 1).im ^ l * ‖z 0‖ ^ m) :=
  Standard.Psh.isPshOn_fin2_im_pow_mul_norm_pow_of_homog hm hp hg hpsh

/-- Parameter-space (`Cn 1 × Cn 1`, `IsPshParam`) counterpart of
`pshCircleAverage_fin2_im_pow_mul_norm_pow_of_homog`. -/
theorem pshCircleAverage_param_fin1_im_pow_mul_norm_pow_of_homog
    {l m : ℕ} (hm : Even m) {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hpsh : C84.IsPshParam (fun x : Cn 1 × Cn 1 => (x.2 0).im ^ l * g x.1)) :
    let c : ℝ := (Poly.zcoeff p (fun _ => m / 2) (fun _ => m / 2)).re
    (∀ x : Cn 1 × Cn 1,
      Standard.Psh.circleAvgParam (fun y : Cn 1 × Cn 1 => (y.2 0).im ^ l * g y.1) x =
        c * (x.2 0).im ^ l * ‖x.1 0‖ ^ m) ∧
      C84.IsPshParam (fun x : Cn 1 × Cn 1 => c * (x.2 0).im ^ l * ‖x.1 0‖ ^ m) ∧
      C84.IsPshOn Set.univ (fun z : Cn 2 => c * (z 1).im ^ l * ‖z 0‖ ^ m) :=
  Standard.Psh.isPshParam_fin1_im_pow_mul_norm_pow_of_homog hm hp hg hpsh

end Catlin.Cited

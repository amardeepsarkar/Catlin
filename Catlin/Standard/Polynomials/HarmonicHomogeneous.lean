import Mathlib
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Standard.Polynomials.HarmonicHomogeneous

Harmonic polynomials in the complex plane (`ℂ` and `Cn 1`), the planar identity
`Δ = 4 ∂_ζ ∂_{ζ̄}` connecting Mathlib's `Laplacian.laplacian` to Catlin's Wirtinger operators
`dz` / `dzbar` and formal partial derivatives `Poly.pderivZ` / `Poly.pderivZbar`, and the
classification of homogeneous harmonic polynomials (`found:harmonic-homogeneous`).

## Main results

* `Catlin.four_mul_dzDir_dzbarDir_eq_iteratedFDeriv`: for any `C²` function `f : E → ℂ` on a
  complex normed space `E` and direction `v : E`,
  `4 * dzDir v (dzbarDir v f) x = D²f(x)(v, v) + D²f(x)(i • v, i • v)`.
* `Catlin.laplacian_complex_eq_four_mul_dzDir_dzbarDir` and
  `Catlin.laplacian_cn1_eq_four_mul_dz_dzbar`: `Δ f = 4 ∂_ζ ∂_{ζ̄} f` on `ℂ` and on `Cn 1`,
  together with real-valued versions for `g : ℂ → ℝ` and `g : Cn 1 → ℝ`.
* `Catlin.Poly.laplacian_toFn`, `Catlin.Poly.laplacian_zeval`, and
  `Catlin.laplacian_zpow_conj_pow`: `Δ(ζ^a ζ̄^b) = 4 a b ζ^{a-1} ζ̄^{b-1}` and polynomial
  Laplacian correspondence.
* `Catlin.Poly.pderivZ_pderivZbar_eq_zero_iff`: `∂_ζ ∂_{ζ̄} p = 0` formally iff every occurring
  monomial `ζ^a ζ̄^b` has `a = 0 ∨ b = 0`.
* `Catlin.Poly.eq_hol_add_antihol_of_isHomog_harmonic`: every complex homogeneous harmonic
  polynomial `p : Poly (Fin 1)` of degree `m ≥ 1` decomposes as
  `c_{m,0} z_0^m + c_{0,m} z̄_0^m`.
* `Catlin.Poly.real_harmonic_isHomog_eq_two_zcoeff` and
  `Catlin.Poly.exists_re_pow_of_isHomog_harmonic`: every real homogeneous harmonic polynomial on
  the plane equals `Re(a ζ^m)` with `a = 2 c_{m,0}` for `m ≥ 1` (and `a = c_{0,0}` for `m = 0`),
  satisfying `p = 0 ↔ a = 0`.
* `Catlin.exists_re_pow_of_mvPoly_real_harmonic`: counterpart for real homogeneous polynomials
  `q : MvPolynomial (Fin 2) ℝ` in `(Re ζ, Im ζ)`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Isometric identification between `ℂ` and `Cn 1` -/

section Cn1Equiv

/-- Canonical embedding `ζ ↦ (ζ) ∈ Cn 1`. -/
abbrev cn1OfC (ζ : ℂ) : Cn 1 :=
  Cn.mk (fun _ => ζ)

@[simp] theorem cn1OfC_apply (ζ : ℂ) (j : Fin 1) : cn1OfC ζ j = ζ := rfl

@[simp] theorem cn1OfC_coord_zero (z : Cn 1) : cn1OfC (z 0) = z := by
  apply Cn.ext
  intro j
  rw [Subsingleton.elim j 0]

theorem cn1OfC_eq_smul_e (ζ : ℂ) : cn1OfC ζ = ζ • (Cn.e 0 : Cn 1) := by
  apply Cn.ext
  intro j
  rw [Subsingleton.elim j 0]
  simp [Cn.e]

@[simp] theorem cn1OfC_one : cn1OfC 1 = (Cn.e 0 : Cn 1) := by
  rw [cn1OfC_eq_smul_e, one_smul]

theorem cn1OfC_I : cn1OfC Complex.I = Complex.I • (Cn.e 0 : Cn 1) :=
  cn1OfC_eq_smul_e Complex.I

/-- `ℂ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℂ] Cn 1`. -/
noncomputable def cn1LinearIsometryEquiv : ℂ ≃ₗᵢ[ℂ] Cn 1 where
  toFun := cn1OfC
  map_add' _ _ := by apply Cn.ext; intro _; simp
  map_smul' _ _ := by apply Cn.ext; intro _; simp
  invFun z := z 0
  left_inv _ := rfl
  right_inv := cn1OfC_coord_zero
  norm_map' ζ := by
    change ‖cn1OfC ζ‖ = ‖ζ‖
    rw [cn1OfC_eq_smul_e, norm_smul, PiLp.norm_single, norm_one, mul_one]

/-- `ℝ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] Cn 1`. -/
noncomputable def cn1RealLinearIsometryEquiv : ℂ ≃ₗᵢ[ℝ] Cn 1 where
  toFun := cn1OfC
  map_add' _ _ := by apply Cn.ext; intro _; simp
  map_smul' _ _ := by apply Cn.ext; intro _; simp
  invFun z := z 0
  left_inv _ := rfl
  right_inv := cn1OfC_coord_zero
  norm_map' ζ := by
    change ‖cn1OfC ζ‖ = ‖ζ‖
    exact cn1LinearIsometryEquiv.norm_map' ζ

/-- Real orthonormal basis `![Cn.e 0, I • Cn.e 0]` of `Cn 1` transported from
`Complex.orthonormalBasisOneI`. -/
noncomputable def cn1OrthonormalBasis : OrthonormalBasis (Fin 2) ℝ (Cn 1) :=
  Complex.orthonormalBasisOneI.map cn1RealLinearIsometryEquiv

@[simp] theorem cn1OrthonormalBasis_zero :
    cn1OrthonormalBasis 0 = (Cn.e 0 : Cn 1) := by
  change cn1OfC (Complex.orthonormalBasisOneI 0) = Cn.e 0
  simp [cn1OfC_one]

@[simp] theorem cn1OrthonormalBasis_one :
    cn1OrthonormalBasis 1 = Complex.I • (Cn.e 0 : Cn 1) := by
  change cn1OfC (Complex.orthonormalBasisOneI 1) = Complex.I • Cn.e 0
  simp [cn1OfC_I]

@[simp] theorem Poly.toFn_cn1OfC (p : Poly (Fin 1)) (ζ : ℂ) :
    Poly.toFn p (cn1OfC ζ) = Poly.zeval p (fun _ => ζ) := rfl

theorem Poly.zeval_coord_zero (p : Poly (Fin 1)) (z : Cn 1) :
    Poly.zeval p (fun _ : Fin 1 => z 0) = Poly.toFn p z := by
  rw [← Poly.toFn_cn1OfC, cn1OfC_coord_zero]

end Cn1Equiv

/-! ### Real Laplacian `Δ` versus Wirtinger `4 ∂_ζ ∂_{ζ̄}` -/

section LaplacianWirtinger

private theorem fderiv_fderiv_apply_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y a) x ∧
      fderiv ℝ (fun y => fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y => fderiv ℝ f y a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp x hf1.hasFDerivAt
  exact ⟨hd.differentiableAt, congrArg (fun L : E →L[ℝ] ℂ => L b) hd.fderiv⟩

/-- Directional identity `4 ∂_v ∂̄_v f(x) = D²f(x)(v, v) + D²f(x)(i • v, i • v)` for any `C²`
function `f : E → ℂ` on a complex normed space `E`. -/
theorem four_mul_dzDir_dzbarDir_eq_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    4 * dzDir v (dzbarDir v f) x =
      iteratedFDeriv ℝ 2 f x ![v, v] +
        iteratedFDeriv ℝ 2 f x ![Complex.I • v, Complex.I • v] := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hexp : ∀ b : E, fderiv ℝ (dzbarDir v f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • v)) := by
    intro b
    have h1 := (fderiv_fderiv_apply_aux hf v b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_aux hf (Complex.I • v) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbarDir v f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y v) x b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_aux hf v b).2,
      (fderiv_fderiv_apply_aux hf (Complex.I • v) b).2]
  have hi1 : iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fderiv ℝ f) x v v := by
    simp [iteratedFDeriv_two_apply]
  have hi2 : iteratedFDeriv ℝ 2 f x ![Complex.I • v, Complex.I • v] =
      fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v) := by
    simp [iteratedFDeriv_two_apply]
  rw [hi1, hi2, dzDir, hexp v, hexp (Complex.I • v), hsymm.eq (Complex.I • v) v]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- On `ℂ`, `Δ f(ζ) = 4 ∂_ζ ∂_{ζ̄} f(ζ)` for any `C²` function `f : ℂ → ℂ`. -/
theorem laplacian_complex_eq_four_mul_dzDir_dzbarDir {f : ℂ → ℂ} {ζ : ℂ}
    (hf : ContDiffAt ℝ 2 f ζ) :
    Laplacian.laplacian f ζ = 4 * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) f) ζ := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) ζ
  have hw := four_mul_dzDir_dzbarDir_eq_iteratedFDeriv hf (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at hw
  exact hlap.trans hw.symm

/-- On `ℂ`, `(Δ g(ζ) : ℂ) = 4 ∂_ζ ∂_{ζ̄} (cplx g)(ζ)` for any real `C²` function `g : ℂ → ℝ`. -/
theorem laplacian_complex_real_eq_four_mul_dzDir_dzbarDir {g : ℂ → ℝ} {ζ : ℂ}
    (hg : ContDiffAt ℝ 2 g ζ) :
    (Laplacian.laplacian g ζ : ℂ) = 4 * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx g)) ζ := by
  have hcplx : ContDiffAt ℝ 2 (cplx g) ζ := Complex.ofRealCLM.contDiff.contDiffAt.comp ζ hg
  have hclm := hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change Laplacian.laplacian (cplx g) ζ = (Laplacian.laplacian g ζ : ℂ) at hclm
  rw [← hclm, laplacian_complex_eq_four_mul_dzDir_dzbarDir hcplx]

/-- On `Cn 1`, `Δ f(z) = 4 ∂_{z_0} ∂_{z̄_0} f(z)` for any `C²` function `f : Cn 1 → ℂ`. -/
theorem laplacian_cn1_eq_four_mul_dz_dzbar {f : Cn 1 → ℂ} {z : Cn 1}
    (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z = 4 * dz 0 (dzbar 0 f) z := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f cn1OrthonormalBasis) z
  simp only [Fin.sum_univ_two, cn1OrthonormalBasis_zero, cn1OrthonormalBasis_one] at hlap
  have hw := four_mul_dzDir_dzbarDir_eq_iteratedFDeriv hf (Cn.e 0)
  exact hlap.trans hw.symm

/-- On `Cn 1`, `(Δ g(z) : ℂ) = 4 ∂_{z_0} ∂_{z̄_0} (cplx g)(z)` for any real `C²` function
`g : Cn 1 → ℝ`. -/
theorem laplacian_cn1_real_eq_four_mul_dz_dzbar {g : Cn 1 → ℝ} {z : Cn 1}
    (hg : ContDiffAt ℝ 2 g z) :
    (Laplacian.laplacian g z : ℂ) = 4 * dz 0 (dzbar 0 (cplx g)) z := by
  have hcplx : ContDiffAt ℝ 2 (cplx g) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  have hclm := hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change Laplacian.laplacian (cplx g) z = (Laplacian.laplacian g z : ℂ) at hclm
  rw [← hclm, laplacian_cn1_eq_four_mul_dz_dzbar hcplx]

end LaplacianWirtinger

/-! ### Polynomial Laplacian and harmonicity in `Poly (Fin 1)` -/

namespace Poly

section PlanarLaplacian

private theorem zeval_sub_aux {ι : Type*} (p q : Poly ι) (x : ι → ℂ) :
    zeval (p - q) x = zeval p x - zeval q x := by
  simp [zeval]

private theorem zeval_smul_aux {ι : Type*} (c : ℂ) (p : Poly ι) (x : ι → ℂ) :
    zeval (c • p) x = c * zeval p x := by
  simp [zeval]

private theorem zeval_pow_aux {ι : Type*} (p : Poly ι) (k : ℕ) (x : ι → ℂ) :
    zeval (p ^ k) x = (zeval p x) ^ k := by
  simp [zeval]

/-- `∂_ζ` of `ζ ↦ p(ζ, ζ̄)` on `ℂ` corresponds to formal `Poly.pderivZ 0 p`. -/
theorem dzDir_one_zeval (p : Poly (Fin 1)) :
    dzDir (1 : ℂ) (fun w : ℂ => zeval p (fun _ => w)) =
      fun ζ : ℂ => zeval (pderivZ 0 p) (fun _ => ζ) := by
  funext ζ
  let L : ℂ →L[ℝ] Cn 1 := cn1RealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : (fun w : ℂ => zeval p (fun _ => w)) = toFn p ∘ L := rfl
  have hf : DifferentiableAt ℝ (toFn p) (L ζ) := differentiable_toFn p (L ζ)
  have hL1 : L 1 = Cn.e 0 := cn1OfC_one
  have hLI : L Complex.I = Complex.I • Cn.e 0 := cn1OfC_I
  have hfderiv : ∀ v : ℂ,
      fderiv ℝ (fun w : ℂ => zeval p (fun _ => w)) ζ v = fderiv ℝ (toFn p) (cn1OfC ζ) (L v) := by
    intro v
    rw [hcomp, fderiv_comp ζ hf L.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  calc
    dzDir (1 : ℂ) (fun w : ℂ => zeval p (fun _ => w)) ζ
      = (1 / 2 : ℂ) * (fderiv ℝ (toFn p) (cn1OfC ζ) (L 1) -
          Complex.I * fderiv ℝ (toFn p) (cn1OfC ζ) (L Complex.I)) := by
          simp only [dzDir, smul_eq_mul, mul_one, hfderiv]
    _ = dz 0 (toFn p) (cn1OfC ζ) := by
          rw [hL1, hLI]; rfl
    _ = zeval (pderivZ 0 p) (fun _ => ζ) := by
          rw [dz_toFn]; rfl

/-- `∂_{ζ̄}` of `ζ ↦ p(ζ, ζ̄)` on `ℂ` corresponds to formal `Poly.pderivZbar 0 p`. -/
theorem dzbarDir_one_zeval (p : Poly (Fin 1)) :
    dzbarDir (1 : ℂ) (fun w : ℂ => zeval p (fun _ => w)) =
      fun ζ : ℂ => zeval (pderivZbar 0 p) (fun _ => ζ) := by
  funext ζ
  let L : ℂ →L[ℝ] Cn 1 := cn1RealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : (fun w : ℂ => zeval p (fun _ => w)) = toFn p ∘ L := rfl
  have hf : DifferentiableAt ℝ (toFn p) (L ζ) := differentiable_toFn p (L ζ)
  have hL1 : L 1 = Cn.e 0 := cn1OfC_one
  have hLI : L Complex.I = Complex.I • Cn.e 0 := cn1OfC_I
  have hfderiv : ∀ v : ℂ,
      fderiv ℝ (fun w : ℂ => zeval p (fun _ => w)) ζ v = fderiv ℝ (toFn p) (cn1OfC ζ) (L v) := by
    intro v
    rw [hcomp, fderiv_comp ζ hf L.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  calc
    dzbarDir (1 : ℂ) (fun w : ℂ => zeval p (fun _ => w)) ζ
      = (1 / 2 : ℂ) * (fderiv ℝ (toFn p) (cn1OfC ζ) (L 1) +
          Complex.I * fderiv ℝ (toFn p) (cn1OfC ζ) (L Complex.I)) := by
          simp only [dzbarDir, smul_eq_mul, mul_one, hfderiv]
    _ = dzbar 0 (toFn p) (cn1OfC ζ) := by
          rw [hL1, hLI]; rfl
    _ = zeval (pderivZbar 0 p) (fun _ => ζ) := by
          rw [dzbar_toFn]; rfl

/-- On `Cn 1`, `Δ(toFn p) = 4 * toFn (∂_{z_0} ∂_{z̄_0} p)` for every `p : Poly (Fin 1)`. -/
theorem laplacian_toFn (p : Poly (Fin 1)) (z : Cn 1) :
    Laplacian.laplacian (toFn p) z = 4 * toFn (pderivZ 0 (pderivZbar 0 p)) z := by
  rw [laplacian_cn1_eq_four_mul_dz_dzbar (contDiff_toFn_real (k := 2) p).contDiffAt,
    dzbar_toFn, dz_toFn]

/-- On `ℂ`, `Δ(ζ ↦ p(ζ, ζ̄)) = 4 * (∂_ζ ∂_{ζ̄} p)(ζ, ζ̄)` for every `p : Poly (Fin 1)`. -/
theorem laplacian_zeval (p : Poly (Fin 1)) (ζ : ℂ) :
    Laplacian.laplacian (fun w : ℂ => zeval p (fun _ => w)) ζ =
      4 * zeval (pderivZ 0 (pderivZbar 0 p)) (fun _ => ζ) := by
  let L : ℂ →L[ℝ] Cn 1 := cn1RealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : (fun w : ℂ => zeval p (fun _ => w)) = toFn p ∘ L := rfl
  have hc2 : ContDiff ℝ 2 (fun w : ℂ => zeval p (fun _ => w)) := by
    rw [hcomp]
    exact (contDiff_toFn_real (k := 2) p).comp L.contDiff
  let q : Poly (Fin 1) := pderivZbar 0 p
  have h1 : dzbarDir (1 : ℂ) (fun w : ℂ => zeval p (fun _ => w)) =
      fun w : ℂ => zeval q (fun _ => w) := dzbarDir_one_zeval p
  have h2 : dzDir (1 : ℂ) (fun w : ℂ => zeval q (fun _ => w)) ζ =
      zeval (pderivZ 0 q) (fun _ => ζ) := congrFun (dzDir_one_zeval q) ζ
  rw [laplacian_complex_eq_four_mul_dzDir_dzbarDir hc2.contDiffAt, h1, h2]

/-- `Poly.zeval p (fun _ => ζ) = 0` for all `ζ : ℂ` iff `p = 0`. -/
@[simp] theorem zeval_const_eq_zero_iff {p : Poly (Fin 1)} :
    (∀ ζ : ℂ, zeval p (fun _ => ζ) = 0) ↔ p = 0 := by
  rw [← toFn_eq_zero_iff]
  constructor
  · intro h
    funext z
    rw [← zeval_coord_zero, h]
    rfl
  · intro h ζ
    rw [← toFn_cn1OfC, h]
    rfl

/-- `Δ(toFn p) = 0` iff `∂_{z_0} ∂_{z̄_0} p = 0` formally. -/
theorem laplacian_toFn_eq_zero_iff (p : Poly (Fin 1)) :
    Laplacian.laplacian (toFn p) = 0 ↔ pderivZ 0 (pderivZbar 0 p) = 0 := by
  rw [← toFn_eq_zero_iff]
  constructor
  · intro h
    funext z
    have hz : Laplacian.laplacian (toFn p) z = 0 := congrFun h z
    rw [laplacian_toFn] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro h
    funext z
    rw [laplacian_toFn, h]
    simp

/-- `dz 0 (dzbar 0 (toFn p)) = 0` iff `∂_{z_0} ∂_{z̄_0} p = 0` formally. -/
theorem dz_dzbar_toFn_eq_zero_iff (p : Poly (Fin 1)) :
    dz 0 (dzbar 0 (toFn p)) = 0 ↔ pderivZ 0 (pderivZbar 0 p) = 0 := by
  rw [dzbar_toFn, dz_toFn, toFn_eq_zero_iff]

/-- `Δ(ζ ↦ p(ζ, ζ̄)) = 0` on `ℂ` iff `∂_{z_0} ∂_{z̄_0} p = 0` formally. -/
theorem laplacian_zeval_eq_zero_iff (p : Poly (Fin 1)) :
    Laplacian.laplacian (fun ζ : ℂ => zeval p (fun _ => ζ)) = 0 ↔
      pderivZ 0 (pderivZbar 0 p) = 0 := by
  rw [← zeval_const_eq_zero_iff]
  constructor
  · intro h ζ
    have hζ : Laplacian.laplacian (fun w : ℂ => zeval p (fun _ => w)) ζ = 0 := congrFun h ζ
    rw [laplacian_zeval] at hζ
    exact (mul_eq_zero.mp hζ).resolve_left (by norm_num)
  · intro h
    funext ζ
    rw [laplacian_zeval, h]
    simp

/-- Coefficient characterization of formal harmonicity on `Poly (Fin 1)`:
`∂_{z_0} ∂_{z̄_0} p = 0` iff no occurring monomial `z_0^a z̄_0^b` has both `a ≥ 1` and `b ≥ 1`. -/
theorem pderivZ_pderivZbar_eq_zero_iff (p : Poly (Fin 1)) :
    pderivZ 0 (pderivZbar 0 p) = 0 ↔
      ∀ α β : Fin 1 → ℕ, zcoeff p α β ≠ 0 → α 0 = 0 ∨ β 0 = 0 := by
  constructor
  · intro h α β hc
    by_contra hab
    rw [not_or] at hab
    have hαpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hab.1
    have hβpos : 1 ≤ β 0 := Nat.pos_of_ne_zero hab.2
    let α' : Fin 1 → ℕ := fun _ => α 0 - 1
    let β' : Fin 1 → ℕ := fun _ => β 0 - 1
    have hα' : α' + Pi.single 0 1 = α := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [α', Nat.sub_add_cancel hαpos]
    have hβ' : β' + Pi.single 0 1 = β := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [β', Nat.sub_add_cancel hβpos]
    have hz : zcoeff (pderivZ 0 (pderivZbar 0 p)) α' β' = 0 := by
      rw [h, zcoeff_zero]
    rw [zcoeff_pderivZ, zcoeff_pderivZbar, hα', hβ'] at hz
    have ha1 : ((α' 0 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α' 0)
    have hb1 : ((β' 0 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β' 0)
    have hc0 : zcoeff p α β * ((β' 0 : ℂ) + 1) = 0 := (mul_eq_zero.mp hz).resolve_right ha1
    exact hc ((mul_eq_zero.mp hc0).resolve_right hb1)
  · intro h
    apply ext_coeff
    intro α' β'
    rw [zcoeff_pderivZ, zcoeff_pderivZbar, zcoeff_zero]
    have hc : zcoeff p (α' + Pi.single 0 1) (β' + Pi.single 0 1) = 0 := by
      by_contra hne
      rcases h _ _ hne with h1 | h2
      · simp at h1
      · simp at h2
    rw [hc, zero_mul, zero_mul]

end PlanarLaplacian

/-! ### Homogeneous harmonic polynomials in `Poly (Fin 1)` -/

section HomogeneousHarmonic

/-- Unit-weight homogeneity `IsHomog (fun _ => 1) m p` on `Poly (Fin 1)` is total degree `m`
in `(ζ, ζ̄)`. -/
theorem isHomog_one_nat_iff (m : ℕ) (p : Poly (Fin 1)) :
    IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p ↔
      ∀ α β : Fin 1 → ℕ, zcoeff p α β ≠ 0 → α 0 + β 0 = m := by
  rw [isHomog_iff]
  refine forall₂_congr fun α β => imp_congr_right fun _ => ?_
  have hwt : wt (fun _ : Fin 1 => (1 : ℝ)) α β = ((α 0 + β 0 : ℕ) : ℝ) := by
    simp [wt]
  rw [hwt]
  exact_mod_cast Iff.rfl

/-- `IsHomog (fun _ => 1) m p` on `Poly (Fin 1)` agrees with Mathlib's
`MvPolynomial.IsHomogeneous p m`. -/
theorem isHomog_one_iff_mvIsHomogeneous (m : ℕ) (p : Poly (Fin 1)) :
    IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p ↔ MvPolynomial.IsHomogeneous p m := by
  rw [isHomog_one_nat_iff]
  constructor
  · intro h d hd
    have hsurj := biIdx_surj d
    have hc : zcoeff p (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) ≠ 0 := by
      simpa [zcoeff, hsurj] using hd
    have hdeg := h _ _ hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
    simpa [Fin.sum_univ_one] using hdeg
  · intro h α β hc
    have hd : (biIdx α β).weight 1 = m := h hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at hd
    simpa [Fin.sum_univ_one, biIdx_inl, biIdx_inr] using hd

private theorem z_pow_eq_zmono (m : ℕ) :
    (z (0 : Fin 1) : Poly (Fin 1)) ^ m = zmono (fun _ => m) 0 := by
  rw [z, MvPolynomial.X_pow_eq_monomial, zmono]
  have h : Finsupp.single (Sum.inl (0 : Fin 1)) m = biIdx (fun _ : Fin 1 => m) 0 := by
    rw [← biIdx_single_inl (0 : Fin 1) m]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    simp
  rw [h]

private theorem zbar_pow_eq_zmono (m : ℕ) :
    (zbar (0 : Fin 1) : Poly (Fin 1)) ^ m = zmono 0 (fun _ => m) := by
  rw [zbar, MvPolynomial.X_pow_eq_monomial, zmono]
  have h : Finsupp.single (Sum.inr (0 : Fin 1)) m = biIdx 0 (fun _ : Fin 1 => m) := by
    rw [← biIdx_single_inr (0 : Fin 1) m]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    simp
  rw [h]

private theorem zcoeff_C_mul_z_pow (c : ℂ) (m : ℕ) (α β : Fin 1 → ℕ) :
    zcoeff (MvPolynomial.C c * (z 0 : Poly (Fin 1)) ^ m) α β =
      if α 0 = m ∧ β 0 = 0 then c else 0 := by
  classical
  rw [z_pow_eq_zmono, MvPolynomial.C_mul', zcoeff_smul, zcoeff_zmono]
  have hiff : ((fun _ : Fin 1 => m) = α ∧ (0 : Fin 1 → ℕ) = β) ↔ (α 0 = m ∧ β 0 = 0) := by
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨hα, hβ⟩
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · rw [Subsingleton.elim j 0, hα]
      · rw [Subsingleton.elim j 0, hβ]; rfl
  by_cases h : α 0 = m ∧ β 0 = 0
  · simp [hiff.mpr h, h]
  · have h' : ¬ ((fun _ : Fin 1 => m) = α ∧ (0 : Fin 1 → ℕ) = β) := fun hc => h (hiff.mp hc)
    simp [h', h]

private theorem zcoeff_C_mul_zbar_pow (c : ℂ) (m : ℕ) (α β : Fin 1 → ℕ) :
    zcoeff (MvPolynomial.C c * (zbar 0 : Poly (Fin 1)) ^ m) α β =
      if α 0 = 0 ∧ β 0 = m then c else 0 := by
  classical
  rw [zbar_pow_eq_zmono, MvPolynomial.C_mul', zcoeff_smul, zcoeff_zmono]
  have hiff : ((0 : Fin 1 → ℕ) = α ∧ (fun _ : Fin 1 => m) = β) ↔ (α 0 = 0 ∧ β 0 = m) := by
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨hα, hβ⟩
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · rw [Subsingleton.elim j 0, hα]; rfl
      · rw [Subsingleton.elim j 0, hβ]
  by_cases h : α 0 = 0 ∧ β 0 = m
  · simp [hiff.mpr h, h]
  · have h' : ¬ ((0 : Fin 1 → ℕ) = α ∧ (fun _ : Fin 1 => m) = β) := fun hc => h (hiff.mp hc)
    simp [h', h]

/-- Every complex polynomial `p : Poly (Fin 1)` homogeneous of degree `m ≥ 1` in `(ζ, ζ̄)` with
`∂_{z_0} ∂_{z̄_0} p = 0` decomposes into its pure holomorphic and antiholomorphic parts
`c_{m,0} z_0^m + c_{0,m} z̄_0^m`. -/
theorem eq_hol_add_antihol_of_isHomog_harmonic {m : ℕ} (hm : 1 ≤ m) {p : Poly (Fin 1)}
    (hhom : IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hharm : pderivZ 0 (pderivZbar 0 p) = 0) :
    p = MvPolynomial.C (zcoeff p (fun _ => m) 0) * (z 0) ^ m +
          MvPolynomial.C (zcoeff p 0 (fun _ => m)) * (zbar 0) ^ m := by
  rw [isHomog_one_nat_iff] at hhom
  rw [pderivZ_pderivZbar_eq_zero_iff] at hharm
  apply ext_coeff
  intro α β
  rw [zcoeff_add, zcoeff_C_mul_z_pow, zcoeff_C_mul_zbar_pow]
  split_ifs with h1 h2 h3
  · omega
  · rw [add_zero]
    congr 1
    · funext j; rw [Subsingleton.elim j 0, h1.1]
    · funext j; rw [Subsingleton.elim j 0, h1.2]; rfl
  · rw [zero_add]
    congr 1
    · funext j; rw [Subsingleton.elim j 0, h3.1]; rfl
    · funext j; rw [Subsingleton.elim j 0, h3.2]
  · rw [add_zero]
    by_contra hc
    have hsum := hhom α β hc
    rcases hharm α β hc with ha0 | hb0
    · exact h3 ⟨ha0, by omega⟩
    · exact h1 ⟨by omega, hb0⟩

private theorem half_add_conj_half (w : ℂ) : w / 2 + conj w / 2 = (w.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp; ring

/-- Explicit coefficient version of `found:harmonic-homogeneous` on `Poly (Fin 1)` for `1 ≤ m`:
if `p : Poly (Fin 1)` is homogeneous of degree `m ≥ 1`, real-valued (`∀ z, conj (toFn p z) =
toFn p z`), and harmonic (`∂_{z_0} ∂_{z̄_0} p = 0`), then for `a := 2 * zcoeff p (fun _ => m) 0`:
1. `p = C (a / 2) * z_0^m + C (conj a / 2) * z̄_0^m`;
2. `toFn p z = ((a * (z 0) ^ m).re : ℂ)` for all `z : Cn 1`;
3. `zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ)` for all `ζ : ℂ`;
4. `p = 0 ↔ a = 0`. -/
theorem real_harmonic_isHomog_eq_two_zcoeff {m : ℕ} (hm : 1 ≤ m) {p : Poly (Fin 1)}
    (hhom : IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hreal : ∀ z : Cn 1, conj (toFn p z) = toFn p z)
    (hharm : pderivZ 0 (pderivZbar 0 p) = 0) :
    let a : ℂ := 2 * zcoeff p (fun _ => m) 0
    p = MvPolynomial.C (a / 2) * (z 0) ^ m + MvPolynomial.C (conj a / 2) * (zbar 0) ^ m ∧
      (∀ z : Cn 1, toFn p z = ((a * (z 0) ^ m).re : ℂ)) ∧
      (∀ ζ : ℂ, zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ)) ∧
      (p = 0 ↔ a = 0) := by
  dsimp only
  set c := zcoeff p (fun _ => m) 0
  set a : ℂ := 2 * c
  have hsymm := (zcoeff_conj_symm_iff_toFn_real p isOpen_univ Set.univ_nonempty).mp
    (fun z _ => hreal z)
  have hc0m : zcoeff p 0 (fun _ => m) = conj c := hsymm (fun _ => m) 0
  have ha2 : a / 2 = c := by simp only [a]; ring
  have hca2 : conj a / 2 = conj c := by simp only [a, map_mul, map_ofNat]; ring
  have hp : p = MvPolynomial.C (a / 2) * (z 0) ^ m + MvPolynomial.C (conj a / 2) * (zbar 0) ^ m := by
    rw [ha2, hca2, ← hc0m]
    exact eq_hol_add_antihol_of_isHomog_harmonic hm hhom hharm
  have hzeval : ∀ ζ : ℂ, zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ) := by
    intro ζ
    conv_lhs => rw [hp]
    simp only [zeval_add, zeval_mul, zeval_C, zeval_pow_aux, zeval_z, zeval_zbar]
    have hmul : (a / 2) * ζ ^ m + (conj a / 2) * conj ζ ^ m =
        (a * ζ ^ m) / 2 + conj (a * ζ ^ m) / 2 := by
      simp only [map_mul, map_pow]
      ring
    rw [hmul, half_add_conj_half]
  have htoFn : ∀ z : Cn 1, toFn p z = ((a * (z 0) ^ m).re : ℂ) := by
    intro z
    rw [← zeval_coord_zero, hzeval]
  have hzero : p = 0 ↔ a = 0 := by
    constructor
    · intro hp0
      simp [a, c, hp0]
    · intro ha0
      rw [hp, ha0]
      simp
  exact ⟨hp, htoFn, hzeval, hzero⟩

/-- General degree (`m : ℕ`, including `m = 0`) classification of real homogeneous harmonic
polynomials in `Poly (Fin 1)`. -/
theorem exists_re_pow_of_isHomog_harmonic (m : ℕ) {p : Poly (Fin 1)}
    (hhom : IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hreal : ∀ z : Cn 1, conj (toFn p z) = toFn p z)
    (hharm : pderivZ 0 (pderivZbar 0 p) = 0) :
    ∃ a : ℂ,
      p = MvPolynomial.C (a / 2) * (z 0) ^ m + MvPolynomial.C (conj a / 2) * (zbar 0) ^ m ∧
      (∀ z : Cn 1, toFn p z = ((a * (z 0) ^ m).re : ℂ)) ∧
      (∀ ζ : ℂ, zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ)) ∧
      (p = 0 ↔ a = 0) := by
  by_cases hm : 1 ≤ m
  · exact ⟨2 * zcoeff p (fun _ => m) 0, real_harmonic_isHomog_eq_two_zcoeff hm hhom hreal hharm⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    let a : ℂ := zcoeff p 0 0
    have hsymm := (zcoeff_conj_symm_iff_toFn_real p isOpen_univ Set.univ_nonempty).mp
      (fun z _ => hreal z)
    have hconj : conj a = a := (hsymm 0 0).symm
    have hhom0 : ∀ α β : Fin 1 → ℕ, zcoeff p α β ≠ 0 → α 0 + β 0 = 0 :=
      (isHomog_one_nat_iff 0 p).mp (by simpa using hhom)
    have hpC : p = MvPolynomial.C a := by
      apply ext_coeff
      intro α β
      rw [zcoeff_C]
      by_cases h0 : α = 0 ∧ β = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp [a]
      · simp only [h0, ↓reduceIte]
        by_contra hc
        have hsum := hhom0 α β hc
        apply h0
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · rw [Subsingleton.elim j 0]; simp only [Pi.zero_apply]; omega
        · rw [Subsingleton.elim j 0]; simp only [Pi.zero_apply]; omega
    have hp : p = MvPolynomial.C (a / 2) * (z 0) ^ 0 +
        MvPolynomial.C (conj a / 2) * (zbar 0) ^ 0 := by
      rw [pow_zero, pow_zero, mul_one, mul_one, ← map_add, hconj, add_halves, hpC]
    have hzeval : ∀ ζ : ℂ, zeval p (fun _ => ζ) = ((a * ζ ^ 0).re : ℂ) := by
      intro ζ
      rw [hpC, zeval_C, pow_zero, mul_one, ← half_add_conj_half, hconj, add_halves]
    have htoFn : ∀ z : Cn 1, toFn p z = ((a * (z 0) ^ 0).re : ℂ) := fun z => by
      rw [← zeval_coord_zero, hzeval]
    have hzero : p = 0 ↔ a = 0 := by
      constructor
      · intro hp0; simp [a, hp0]
      · intro ha0; rw [hpC, ha0, map_zero]
    exact ⟨a, hp, htoFn, hzeval, hzero⟩

end HomogeneousHarmonic

end Poly

/-! ### Monomial Laplacian formula and real `(x, y)`-polynomial bridge -/

section MonomialAndRealXY

/-- Explicit planar Laplacian formula `Δ(ζ^a ζ̄^b) = 4 a b ζ^{a-1} ζ̄^{b-1}` on `ℂ`
(holding for all `a, b : ℕ`, with `0 - 1 = 0` multiplied by `0` when `a = 0` or `b = 0`). -/
theorem laplacian_zpow_conj_pow (a b : ℕ) (ζ : ℂ) :
    Laplacian.laplacian (fun w : ℂ => w ^ a * conj w ^ b) ζ =
      4 * (a : ℂ) * (b : ℂ) * ζ ^ (a - 1) * conj ζ ^ (b - 1) := by
  let p : Poly (Fin 1) := Poly.zmono (fun _ => a) (fun _ => b)
  have hfun : (fun w : ℂ => w ^ a * conj w ^ b) = fun w : ℂ => Poly.zeval p (fun _ => w) := by
    funext w
    simp [p, Poly.zeval_mono]
  rw [hfun, Poly.laplacian_zeval]
  have hp1 : Poly.pderivZbar 0 p =
      (b : ℂ) • Poly.zmono (fun _ => a) ((fun _ : Fin 1 => b) - Pi.single 0 1) := by
    simpa [p] using Poly.pderivZbar_zmono (0 : Fin 1) (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
  have hp2 : Poly.pderivZ 0 (Poly.pderivZbar 0 p) =
      ((b : ℂ) * (a : ℂ)) •
        Poly.zmono ((fun _ : Fin 1 => a) - Pi.single 0 1)
          ((fun _ : Fin 1 => b) - Pi.single 0 1) := by
    rw [hp1, ← MvPolynomial.C_mul']
    unfold Poly.pderivZ
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.C_mul', Poly.pderivZ_zmono, smul_smul]
  have hsub_a : ((fun _ : Fin 1 => a) - Pi.single 0 1) = fun _ : Fin 1 => a - 1 := by
    funext j; rw [Subsingleton.elim j 0]; simp
  have hsub_b : ((fun _ : Fin 1 => b) - Pi.single 0 1) = fun _ : Fin 1 => b - 1 := by
    funext j; rw [Subsingleton.elim j 0]; simp
  rw [hp2, hsub_a, hsub_b, Poly.zeval_smul_aux, Poly.zeval_mono]
  simp only [Fin.prod_univ_one]
  ring

private noncomputable def realXYVars : Fin 2 → Poly (Fin 1) :=
  ![MvPolynomial.C (1 / 2 : ℂ) * (Poly.z 0 + Poly.zbar 0),
    MvPolynomial.C (-Complex.I / 2) * (Poly.z 0 - Poly.zbar 0)]

private theorem zeval_realXYVars (i : Fin 2) (ζ : ℂ) :
    Poly.zeval (realXYVars i) (fun _ => ζ) = ((![ζ.re, ζ.im] i : ℝ) : ℂ) := by
  fin_cases i
  · change Poly.zeval (MvPolynomial.C (1 / 2 : ℂ) * (Poly.z 0 + Poly.zbar 0)) (fun _ => ζ) =
      (ζ.re : ℂ)
    rw [Poly.zeval_mul, Poly.zeval_C, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar]
    apply Complex.ext
    · simp; ring
    · simp
  · change Poly.zeval (MvPolynomial.C (-Complex.I / 2) * (Poly.z 0 - Poly.zbar 0)) (fun _ => ζ) =
      (ζ.im : ℂ)
    rw [Poly.zeval_mul, Poly.zeval_C, Poly.zeval_sub_aux, Poly.zeval_z, Poly.zeval_zbar]
    apply Complex.ext
    · simp; ring
    · simp

/-- Embed a real polynomial `q ∈ ℝ[x, y]` (`MvPolynomial (Fin 2) ℝ`) into `Poly (Fin 1)` via
`x = (ζ + ζ̄)/2` and `y = -i(ζ - ζ̄)/2`. -/
noncomputable def polyOfRealXY (q : MvPolynomial (Fin 2) ℝ) : Poly (Fin 1) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap ℝ ℂ)) realXYVars q

theorem zeval_polyOfRealXY (q : MvPolynomial (Fin 2) ℝ) (ζ : ℂ) :
    Poly.zeval (polyOfRealXY q) (fun _ => ζ) = (MvPolynomial.eval ![ζ.re, ζ.im] q : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
      simp [polyOfRealXY]
  | add q₁ q₂ h₁ h₂ =>
      unfold polyOfRealXY at h₁ h₂ ⊢
      rw [MvPolynomial.eval₂_add, Poly.zeval_add, h₁, h₂, map_add, Complex.ofReal_add]
  | mul_X q₁ i ih =>
      unfold polyOfRealXY at ih ⊢
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Poly.zeval_mul, ih, zeval_realXYVars,
        map_mul, MvPolynomial.eval_X, Complex.ofReal_mul]

theorem isHomog_polyOfRealXY {m : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : MvPolynomial.IsHomogeneous q m) :
    Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) (polyOfRealXY q) := by
  let μ : Fin 1 → ℝ := fun _ => 1
  have hz : Poly.IsHomog μ 1 (Poly.z 0 : Poly (Fin 1)) := by
    have h := Poly.isHomog_zmono μ (fun _ => 1) 0
    rwa [← Poly.z_pow_eq_zmono 1, pow_one, show wt μ (fun _ => 1) 0 = 1 by simp [wt, μ]] at h
  have hzbar : Poly.IsHomog μ 1 (Poly.zbar 0 : Poly (Fin 1)) := by
    have h := Poly.isHomog_zmono μ 0 (fun _ => 1)
    rwa [← Poly.zbar_pow_eq_zmono 1, pow_one, show wt μ 0 (fun _ => 1) = 1 by simp [wt, μ]] at h
  have hC : ∀ c : ℂ, Poly.IsHomog μ 0 (MvPolynomial.C c : Poly (Fin 1)) :=
    fun c => MvPolynomial.isWeightedHomogeneous_C _ c
  have hv0 : Poly.IsHomog μ 1 (realXYVars 0) := by
    change Poly.IsHomog μ 1 (MvPolynomial.C (1 / 2 : ℂ) * (Poly.z 0 + Poly.zbar 0))
    simpa using (hC _).mul (hz.add hzbar)
  have hv1 : Poly.IsHomog μ 1 (realXYVars 1) := by
    change Poly.IsHomog μ 1 (MvPolynomial.C (-Complex.I / 2) * (Poly.z 0 - Poly.zbar 0))
    have hneg : Poly.IsHomog μ 1 (-Poly.zbar 0 : Poly (Fin 1)) := by
      simpa using (hC (-1)).mul hzbar
    simpa [sub_eq_add_neg] using (hC _).mul (hz.add hneg)
  have hpow : ∀ (r : Poly (Fin 1)) (k : ℕ), Poly.IsHomog μ 1 r → Poly.IsHomog μ (k : ℝ) (r ^ k) := by
    intro r k hr
    induction k with
    | zero => simpa using hC 1
    | succ k ihk =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        exact ihk.mul hr
  rw [q.as_sum]
  unfold polyOfRealXY
  rw [MvPolynomial.eval₂_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_deg : d 0 + d 1 = m := by
    have hw := hq (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
    simpa [Fin.sum_univ_two] using hw
  rw [MvPolynomial.eval₂_monomial]
  have hprod : (d.prod fun i k => realXYVars i ^ k) =
      realXYVars 0 ^ (d 0) * realXYVars 1 ^ (d 1) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [hprod]
  have hmon := (hpow _ (d 0) hv0).mul (hpow _ (d 1) hv1)
  have hm_eq : (0 : ℝ) + ((d 0 : ℝ) + (d 1 : ℝ)) = (m : ℝ) := by
    exact_mod_cast (by omega : 0 + (d 0 + d 1) = m)
  rw [← hm_eq]
  exact (hC _).mul hmon

/-- Real-valued polynomial functions `g : ℂ → ℝ` agreeing with `Poly.zeval p (fun _ => ·)` are
`C^r` smooth for every `r`. -/
theorem contDiff_of_zeval_eq {k : WithTop ℕ∞} {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ)) :
    ContDiff ℝ k g := by
  let L : ℂ →L[ℝ] Cn 1 := cn1RealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hg_re : g = (Complex.reCLM ∘ Poly.toFn p) ∘ L := by
    funext w
    change g w = (Poly.zeval p (fun _ => w)).re
    have h := congrArg Complex.re (hg w)
    simpa only [Complex.ofReal_re] using h
  rw [hg_re]
  exact (Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real (k := k) p)).comp L.contDiff

/-- Real-valued polynomial functions `g : Cn 1 → ℝ` satisfying `cplx g = Poly.toFn p` are
`C^r` smooth for every `r`. -/
theorem contDiff_of_cplx_eq_toFn {k : WithTop ℕ∞} {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hg : cplx g = Poly.toFn p) :
    ContDiff ℝ k g := by
  have hg_re : g = Complex.reCLM ∘ Poly.toFn p := by
    funext z
    change g z = (Poly.toFn p z).re
    have h := congrArg Complex.re (congrFun hg z)
    simpa only [cplx_apply, Complex.ofReal_re] using h
  rw [hg_re]
  exact Complex.reCLM.contDiff.comp (Poly.contDiff_toFn_real (k := k) p)

/-- Classification of homogeneous harmonic real polynomials given as `q : MvPolynomial (Fin 2) ℝ`
in `(Re ζ, Im ζ)`. -/
theorem exists_re_pow_of_mvPoly_real_harmonic (m : ℕ) {q : MvPolynomial (Fin 2) ℝ}
    (hq : MvPolynomial.IsHomogeneous q m)
    (hlap : Laplacian.laplacian (fun ζ : ℂ => MvPolynomial.eval ![ζ.re, ζ.im] q) = 0) :
    ∃ a : ℂ,
      (∀ ζ : ℂ, MvPolynomial.eval ![ζ.re, ζ.im] q = (a * ζ ^ m).re) ∧
      (q = 0 ↔ a = 0) := by
  let p : Poly (Fin 1) := polyOfRealXY q
  let g : ℂ → ℝ := fun ζ => MvPolynomial.eval ![ζ.re, ζ.im] q
  have hgp : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ) := fun ζ => (zeval_polyOfRealXY q ζ).symm
  have hhom : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p := isHomog_polyOfRealXY hq
  have hreal : ∀ z : Cn 1, conj (Poly.toFn p z) = Poly.toFn p z := by
    intro z
    rw [← Poly.zeval_coord_zero, ← hgp]
    simp
  have hharm : Poly.pderivZ 0 (Poly.pderivZbar 0 p) = 0 := by
    rw [← Poly.laplacian_zeval_eq_zero_iff]
    funext ζ
    have hcplx : (fun w : ℂ => Poly.zeval p (fun _ => w)) = cplx g := funext fun w => (hgp w).symm
    have hg_smooth : ContDiff ℝ 2 g := contDiff_of_zeval_eq hgp
    have hclm := (hg_smooth.contDiffAt (x := ζ)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx g) ζ = (Laplacian.laplacian g ζ : ℂ) at hclm
    rw [hcplx, hclm, congrFun hlap ζ]
    simp
  obtain ⟨a, _, _, hzeval, hp0⟩ := Poly.exists_re_pow_of_isHomog_harmonic m hhom hreal hharm
  refine ⟨a, fun ζ => ?_, ?_⟩
  · have h := congrArg Complex.re (hzeval ζ)
    rw [← hgp] at h
    simpa using h
  · rw [← hp0, ← Poly.zeval_const_eq_zero_iff]
    constructor
    · rintro rfl ζ
      simp [p, ← hgp, g]
    · intro hz
      refine mvPoly_real_eq_zero_of_eval_eqOn_zero isOpen_univ Set.univ_nonempty fun x _ => ?_
      let ζ : ℂ := ⟨x 0, x 1⟩
      have hx : x = ![ζ.re, ζ.im] := by
        funext i
        fin_cases i <;> rfl
      rw [hx]
      have h := hz ζ
      rw [← hgp] at h
      exact Complex.ofReal_eq_zero.mp h

end MonomialAndRealXY

end Catlin

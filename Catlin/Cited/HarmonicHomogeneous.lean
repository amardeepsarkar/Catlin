import Catlin.Standard.Polynomials.HarmonicHomogeneous

/-!
# Catlin.Cited.HarmonicHomogeneous

Foundational result `found:harmonic-homogeneous` (Chapter W3 Foundations): a real polynomial `g`
on `ℂ`, homogeneous of degree `m ≥ 1` in `(ζ, ζ̄)`, with `Δg ≡ 0`, equals `Re(a ζ^m)` for some
`a ∈ ℂ` (Axler–Bourdon–Ramey, *Harmonic Function Theory*, Ch. 5).

Proved from Mathlib via `Catlin.Standard.Polynomials.HarmonicHomogeneous`, together with
companion forms for `ℂ → ℝ` (including `g ≠ 0 → a ≠ 0` for `c84:aux:W3-scaling` Step 7),
`Cn 1 → ℝ`, `Poly (Fin 1)` (under both `Laplacian.laplacian` and Wirtinger `dz 0 (dzbar 0 ·)`),
and `MvPolynomial (Fin 2) ℝ`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:harmonic-homogeneous] Homogeneous harmonic polynomials in the plane: a real polynomial
`g : ℂ → ℝ` on `ℂ`, homogeneous of degree `m ≥ 1` in `(ζ, ζ̄)` (represented by `p : Poly (Fin 1)`
with `Poly.IsHomog (fun _ => 1) m p` and `∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ)`), with
`Laplacian.laplacian g = 0`, equals `fun ζ => (a * ζ ^ m).re` for some `a : ℂ`.
Reference: Axler–Bourdon–Ramey, *Harmonic Function Theory*, Ch. 5. -/
theorem harmonicHomogeneous {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hlap : Laplacian.laplacian g = 0) :
    ∃ a : ℂ, ∀ ζ : ℂ, g ζ = (a * ζ ^ m).re := by
  have _ := hm
  have hreal : ∀ z : Cn 1, conj (Poly.toFn p z) = Poly.toFn p z := by
    intro z
    rw [← Poly.zeval_coord_zero, ← hg]
    simp
  have hharm : Poly.pderivZ 0 (Poly.pderivZbar 0 p) = 0 := by
    rw [← Poly.laplacian_zeval_eq_zero_iff]
    funext ζ
    have hcplx : (fun w : ℂ => Poly.zeval p (fun _ => w)) = cplx g :=
      funext fun w => (hg w).symm
    have hg_smooth : ContDiff ℝ 2 g := contDiff_of_zeval_eq hg
    have hclm := (hg_smooth.contDiffAt (x := ζ)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx g) ζ = (Laplacian.laplacian g ζ : ℂ) at hclm
    rw [hcplx, hclm, congrFun hlap ζ]
    simp
  obtain ⟨a, _, _, hzeval, _⟩ := Poly.exists_re_pow_of_isHomog_harmonic m hp hreal hharm
  refine ⟨a, fun ζ => ?_⟩
  have h := congrArg Complex.re (hzeval ζ)
  rw [← hg] at h
  simpa using h

/-- Nonzero-witness companion to `Catlin.Cited.harmonicHomogeneous` (for `c84:aux:W3-scaling`
Step 7): if moreover `g ≠ 0`, then `g = fun ζ => (a * ζ ^ m).re` with `a ≠ 0`. -/
theorem harmonicHomogeneous_ne_zero {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : ∀ ζ : ℂ, (g ζ : ℂ) = Poly.zeval p (fun _ => ζ))
    (hne : g ≠ 0) (hlap : Laplacian.laplacian g = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ ζ : ℂ, g ζ = (a * ζ ^ m).re := by
  obtain ⟨a, ha⟩ := harmonicHomogeneous hm hp hg hlap
  refine ⟨a, ?_, ha⟩
  rintro rfl
  apply hne
  funext ζ
  simpa using ha ζ

/-- `Cn 1 → ℝ` version of `Catlin.Cited.harmonicHomogeneous` (for all `m : ℕ`, under
`Laplacian.laplacian g = 0`). -/
theorem harmonicHomogeneous_cn1 {m : ℕ} {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hlap : Laplacian.laplacian g = 0) :
    ∃ a : ℂ, (∀ z : Cn 1, g z = (a * (z 0) ^ m).re) ∧ (g = 0 ↔ a = 0) := by
  have hreal : ∀ z : Cn 1, conj (Poly.toFn p z) = Poly.toFn p z := by
    intro z
    rw [← congrFun hg z]
    simp
  have hharm : Poly.pderivZ 0 (Poly.pderivZbar 0 p) = 0 := by
    rw [← Poly.laplacian_toFn_eq_zero_iff]
    funext z
    have hg_smooth : ContDiff ℝ 2 g := contDiff_of_cplx_eq_toFn hg
    have hclm := (hg_smooth.contDiffAt (x := z)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Laplacian.laplacian (cplx g) z = (Laplacian.laplacian g z : ℂ) at hclm
    rw [← hg, hclm, congrFun hlap z]
    simp
  obtain ⟨a, _, htoFn, _, hp0⟩ := Poly.exists_re_pow_of_isHomog_harmonic m hp hreal hharm
  refine ⟨a, fun z => ?_, ?_⟩
  · have h := congrArg Complex.re (htoFn z)
    rw [← congrFun hg z] at h
    simpa using h
  · rw [← hp0, ← Poly.toFn_eq_zero_iff, ← hg]
    constructor
    · rintro rfl; rfl
    · intro hc
      funext z
      exact Complex.ofReal_eq_zero.mp (congrFun hc z)

/-- `Cn 1 → ℝ` Wirtinger version of `Catlin.Cited.harmonicHomogeneous` (for all `m : ℕ`, under
`dz 0 (dzbar 0 (cplx g)) = 0`). -/
theorem harmonicHomogeneous_cn1_dz_dzbar {m : ℕ} {g : Cn 1 → ℝ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hg : cplx g = Poly.toFn p)
    (hharm : dz 0 (dzbar 0 (cplx g)) = 0) :
    ∃ a : ℂ, (∀ z : Cn 1, g z = (a * (z 0) ^ m).re) ∧ (g = 0 ↔ a = 0) := by
  have hreal : ∀ z : Cn 1, conj (Poly.toFn p z) = Poly.toFn p z := by
    intro z
    rw [← congrFun hg z]
    simp
  have hp_harm : Poly.pderivZ 0 (Poly.pderivZbar 0 p) = 0 := by
    rw [← Poly.dz_dzbar_toFn_eq_zero_iff, ← hg]
    exact hharm
  obtain ⟨a, _, htoFn, _, hp0⟩ := Poly.exists_re_pow_of_isHomog_harmonic m hp hreal hp_harm
  refine ⟨a, fun z => ?_, ?_⟩
  · have h := congrArg Complex.re (htoFn z)
    rw [← congrFun hg z] at h
    simpa using h
  · rw [← hp0, ← Poly.toFn_eq_zero_iff, ← hg]
    constructor
    · rintro rfl; rfl
    · intro hc
      funext z
      exact Complex.ofReal_eq_zero.mp (congrFun hc z)

/-- `Poly (Fin 1)` Wirtinger version of `Catlin.Cited.harmonicHomogeneous` (for all `m : ℕ`,
under `dz 0 (dzbar 0 (Poly.toFn p)) = 0`). -/
theorem harmonicHomogeneous_poly {m : ℕ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hreal : ∀ z : Cn 1, conj (Poly.toFn p z) = Poly.toFn p z)
    (hharm : dz 0 (dzbar 0 (Poly.toFn p)) = 0) :
    ∃ a : ℂ,
      p = MvPolynomial.C (a / 2) * (Poly.z 0) ^ m +
            MvPolynomial.C (conj a / 2) * (Poly.zbar 0) ^ m ∧
      (∀ z : Cn 1, Poly.toFn p z = ((a * (z 0) ^ m).re : ℂ)) ∧
      (∀ ζ : ℂ, Poly.zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ)) ∧
      (p = 0 ↔ a = 0) :=
  Poly.exists_re_pow_of_isHomog_harmonic m hp hreal
    ((Poly.dz_dzbar_toFn_eq_zero_iff p).mp hharm)

/-- `Poly (Fin 1)` real-Laplacian version of `Catlin.Cited.harmonicHomogeneous` (for all `m : ℕ`,
under `∀ z, (Poly.toFn p z).im = 0` and `Laplacian.laplacian (Poly.toFn p) = 0`). -/
theorem harmonicHomogeneous_poly_laplacian {m : ℕ} {p : Poly (Fin 1)}
    (hp : Poly.IsHomog (fun _ : Fin 1 => (1 : ℝ)) (m : ℝ) p)
    (hreal : ∀ z : Cn 1, (Poly.toFn p z).im = 0)
    (hlap : Laplacian.laplacian (Poly.toFn p) = 0) :
    ∃ a : ℂ,
      p = MvPolynomial.C (a / 2) * (Poly.z 0) ^ m +
            MvPolynomial.C (conj a / 2) * (Poly.zbar 0) ^ m ∧
      (∀ z : Cn 1, Poly.toFn p z = ((a * (z 0) ^ m).re : ℂ)) ∧
      (∀ ζ : ℂ, Poly.zeval p (fun _ => ζ) = ((a * ζ ^ m).re : ℂ)) ∧
      (p = 0 ↔ a = 0) :=
  Poly.exists_re_pow_of_isHomog_harmonic m hp
    (fun z => Complex.conj_eq_iff_im.mpr (hreal z))
    ((Poly.laplacian_toFn_eq_zero_iff p).mp hlap)

/-- `MvPolynomial (Fin 2) ℝ` version of `Catlin.Cited.harmonicHomogeneous` for real homogeneous
polynomials `q(Re ζ, Im ζ)` on `ℂ` with `Laplacian.laplacian (fun ζ => q(Re ζ, Im ζ)) = 0`. -/
theorem harmonicHomogeneous_mvPoly_real {m : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : MvPolynomial.IsHomogeneous q m)
    (hlap : Laplacian.laplacian (fun ζ : ℂ => MvPolynomial.eval ![ζ.re, ζ.im] q) = 0) :
    ∃ a : ℂ,
      (∀ ζ : ℂ, MvPolynomial.eval ![ζ.re, ζ.im] q = (a * ζ ^ m).re) ∧
      (q = 0 ↔ a = 0) :=
  exists_re_pow_of_mvPoly_real_harmonic m hq hlap

end Catlin.Cited

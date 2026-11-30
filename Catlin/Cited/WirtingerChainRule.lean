import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Holomorphic.WirtingerChainParam
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Cited.WirtingerChainRule

Foundational result `found:wirtinger-chain-rule` (Chapter W8 Foundations): `C¹` Wirtinger chain
rule for maps `F : G → G'` between open subsets `G ⊆ ℂⁿ` and `G' ⊆ ℂᵐ`, conjugation of Wirtinger
derivatives, Cauchy–Riemann characterization of holomorphy on `G`, and reality of Wirtinger
derivatives (`∂_{z̄_a} f = conj (∂_{z_a} f)`), together with reusable `C¹`/`C²` helpers for
downstream users in `W8a` (`c87:aux:W8-hol-chain`, `c87:aux:W8-real-chain`) and `W8c`
(`c87:aux:W8-permute`).

Proved from Mathlib via `Catlin.Standard.Holomorphic.WirtingerChain`,
`Catlin.Standard.Holomorphic.WirtingerChainParam`, `Catlin.Standard.Holomorphic.InverseFunction`,
and `Catlin.Standard.Holomorphic.Leibniz`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Reality, holomorphic Jacobian vector action, and coordinate permutations -/

section AuxHelpers

theorem dz_cplx_eq_conj_dzbar {n : ℕ} (a : Fin n) (r : Cn n → ℝ) (z : Cn n) :
    dz a (cplx r) z = conj (dzbar a (cplx r) z) := by
  rw [dzbar_cplx, Complex.conj_conj]

/-- Pointwise reality identity `∂_{z̄_a} f (z) = conj (∂_{z_a} f (z))` when `f` equals its complex
conjugate in a neighbourhood of `z`. -/
theorem dzbar_eq_conj_dz_of_eventuallyEq_conj {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : (fun y => conj (f y)) =ᶠ[nhds z] f) (a : Fin n) :
    dzbar a f z = conj (dz a f z) := by
  rw [conj_dz, dzbar_congr_of_eventuallyEq hf]

/-- Open-set reality identity `∂_{z̄_a} f (z) = conj (∂_{z_a} f (z))` for `f : ℂᵐ → ℂ` taking real
values (`conj (f z) = f z`) on an open set `G'`. -/
theorem dzbar_eq_conj_dz_on {m : ℕ} {G' : Set (Cn m)} (hG' : IsOpen G')
    {f : Cn m → ℂ} (hf : ∀ z ∈ G', conj (f z) = f z) {z : Cn m} (hz : z ∈ G') (a : Fin m) :
    dzbar a f z = conj (dz a f z) := by
  refine dzbar_eq_conj_dz_of_eventuallyEq_conj ?_ a
  filter_upwards [hG'.mem_nhds hz] with y hy
  exact hf y hy

/-- Action of the complex Fréchet derivative `fderiv ℂ F z₀` expressed as multiplication by the
holomorphic Jacobian matrix `holJacMatrix F z₀ = (∂_{z_j} F_i(z₀))_{i,j}`. -/
theorem fderiv_complex_eq_mk_mulVec_holJacMatrix {m n : ℕ} {F : Cn m → Cn n} {z₀ : Cn m}
    (hF : DifferentiableAt ℂ F z₀) (ξ : Cn m) :
    fderiv ℂ F z₀ ξ = Cn.mk ((holJacMatrix F z₀).mulVec (fun j => ξ j)) := by
  apply Cn.ext
  intro i
  rw [Cn.mk_apply, fderiv_complex_apply_eq_mulVec_holJacMatrix hF ξ i]

/-- Pointwise chain rule for `∂(f ∘ Φ)(w)(t)` phrased with `holJacMatrix Φ w` (`c87:aux:W8-hol-chain`). -/
theorem dAt_comp_holomorphic_holJacMatrix {m n : ℕ} {Φ : Cn m → Cn n} {f : Cn n → ℂ} {w : Cn m}
    (hf : DifferentiableAt ℝ f (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) (t : Cn m) :
    dAt (f ∘ Φ) w t = dAt f (Φ w) (Cn.mk ((holJacMatrix Φ w).mulVec (fun j => t j))) := by
  rw [dAt_comp_holomorphic hf hΦ t, fderiv_complex_eq_mk_mulVec_holJacMatrix hΦ t]

/-- Pointwise chain rule for the complex Hessian `leviAt (f ∘ Φ) w s t` phrased with
`holJacMatrix Φ w` (`c87:aux:W8-hol-chain`). -/
theorem leviAt_comp_holomorphic_holJacMatrix {m n : ℕ} {G : Set (Cn m)} (hG : IsOpen G)
    {Φ : Cn m → Cn n} (hΦ : DifferentiableOn ℂ Φ G) {w : Cn m} (hw : w ∈ G)
    {f : Cn n → ℂ} (hf : ContDiffAt ℝ 2 f (Φ w)) (s t : Cn m) :
    leviAt (f ∘ Φ) w s t =
      leviAt f (Φ w)
        (Cn.mk ((holJacMatrix Φ w).mulVec (fun j => s j)))
        (Cn.mk ((holJacMatrix Φ w).mulVec (fun j => t j))) := by
  have hΦw : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hG.mem_nhds hw)
  rw [leviAt_comp_holomorphic hG hΦ hw hf s t,
    fderiv_complex_eq_mk_mulVec_holJacMatrix hΦw s,
    fderiv_complex_eq_mk_mulVec_holJacMatrix hΦw t]

/-- Coordinate-permutation continuous `ℂ`-linear equivalence `w ↦ (w_{σ(a)})_a` on `ℂⁿ`. -/
noncomputable def coordPermCLE {n : ℕ} (σ : Equiv.Perm (Fin n)) : Cn n ≃L[ℂ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => Cn.mk fun a => w (σ a)
      invFun := fun z => Cn.mk fun a => z (σ.symm a)
      map_add' := fun u v => by apply Cn.ext; intro a; simp
      map_smul' := fun c u => by apply Cn.ext; intro a; simp
      left_inv := fun w => by apply Cn.ext; intro a; simp
      right_inv := fun z => by apply Cn.ext; intro a; simp }

@[simp] theorem coordPermCLE_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Cn n) (a : Fin n) :
    coordPermCLE σ w a = w (σ a) := rfl

theorem coordPermCLE_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (coordPermCLE σ).symm = coordPermCLE σ.symm := by
  ext w a
  rfl

/-- Coordinate Wirtinger derivative `∂_{w_m}(f ∘ A)` under a coordinate permutation
`A(w)_a = w_{σ(a)}` (`c87:aux:W8-permute`). Holds unconditionally for all `f : ℂⁿ → ℂ`. -/
theorem dz_comp_coord_perm {n : ℕ} {A : Cn n → Cn n} (σ : Equiv.Perm (Fin n))
    (hA : ∀ (w : Cn n) (a : Fin n), A w a = w (σ a)) (f : Cn n → ℂ) (w : Cn n) (m : Fin n) :
    dz m (f ∘ A) w = dz (σ.symm m) f (A w) := by
  have hAeq : A = coordPermCLE σ := by
    funext y; apply Cn.ext; intro a; exact hA y a
  subst hAeq
  by_cases hf : DifferentiableAt ℝ f (coordPermCLE σ w)
  · rw [dz_comp_holomorphic hf (coordPermCLE σ).differentiableAt m]
    have hterm : ∀ a : Fin n,
        dz a f (coordPermCLE σ w) * dz m (fun y : Cn n => coordPermCLE σ y a) w =
          if a = σ.symm m then dz a f (coordPermCLE σ w) else 0 := by
      intro a
      simp only [coordPermCLE_apply, dz_coord, ← σ.eq_symm_apply]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hnf : ¬DifferentiableAt ℝ (f ∘ coordPermCLE σ) w := by
      intro hd
      apply hf
      have heq : f = (f ∘ coordPermCLE σ) ∘ (coordPermCLE σ).symm := by
        funext z
        exact ((congrArg f ((coordPermCLE σ).apply_symm_apply z))).symm
      rw [heq]
      have hsymmR : DifferentiableAt ℝ (coordPermCLE σ).symm (coordPermCLE σ w) :=
        (((coordPermCLE σ).symm.differentiableAt).hasFDerivAt.restrictScalars ℝ).differentiableAt
      have hd' : DifferentiableAt ℝ (f ∘ coordPermCLE σ) ((coordPermCLE σ).symm (coordPermCLE σ w)) := by
        rwa [(coordPermCLE σ).symm_apply_apply w]
      exact hd'.comp (coordPermCLE σ w) hsymmR
    simp [dz, dzDir, fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf]

/-- Conjugate coordinate Wirtinger derivative `∂_{w̄_m}(f ∘ A)` under a coordinate permutation
`A(w)_a = w_{σ(a)}` (`c87:aux:W8-permute`, Step 7). Holds unconditionally for all `f : ℂⁿ → ℂ`. -/
theorem dzbar_comp_coord_perm {n : ℕ} {A : Cn n → Cn n} (σ : Equiv.Perm (Fin n))
    (hA : ∀ (w : Cn n) (a : Fin n), A w a = w (σ a)) (f : Cn n → ℂ) (w : Cn n) (m : Fin n) :
    dzbar m (f ∘ A) w = dzbar (σ.symm m) f (A w) := by
  apply (starRingEnd ℂ).injective
  rw [conj_dzbar, conj_dzbar]
  exact dz_comp_coord_perm σ hA (fun z => conj (f z)) w m

end AuxHelpers

/-! ### Real chain rules (`χ ∘ F` with `χ : ℝ → ℝ`) and `C²` complex Hessian product rules -/

section RealChainAndHessianProduct

private theorem fderiv_cplx_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (cplx g) x u = (fderiv ℝ g x u : ℂ) := by
  have hd : HasFDerivAt (cplx g) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℂ => L u) hd.fderiv

/-- Directional Wirtinger chain rule for `cplx (χ ∘ F)` with `χ : ℝ → ℝ` and `F : E → ℝ`. -/
theorem dzDir_cplx_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : ℝ → ℝ} {F : E → ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ (F x)) (hF : DifferentiableAt ℝ F x) (v : E) :
    dzDir v (cplx (χ ∘ F)) x = ((deriv χ (F x) : ℝ) : ℂ) * dzDir v (cplx F) x := by
  have hcomp : ∀ u : E,
      fderiv ℝ (cplx (χ ∘ F)) x u = ((deriv χ (F x) : ℝ) : ℂ) * fderiv ℝ (cplx F) x u := by
    intro u
    have hχF : HasFDerivAt (χ ∘ F)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ (F x))).comp (fderiv ℝ F x)) x :=
      hχ.hasDerivAt.hasFDerivAt.comp x hF.hasFDerivAt
    have hu : fderiv ℝ (χ ∘ F) x u = fderiv ℝ F x u * deriv χ (F x) := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using
        congrArg (fun L : E →L[ℝ] ℝ => L u) hχF.fderiv
    rw [fderiv_cplx_apply hχF.differentiableAt u, fderiv_cplx_apply hF u, hu, Complex.ofReal_mul,
      mul_comm]
  simp only [dzDir, hcomp v, hcomp (Complex.I • v)]
  ring

/-- Directional conjugate Wirtinger chain rule for `cplx (χ ∘ F)` with `χ : ℝ → ℝ` and `F : E → ℝ`. -/
theorem dzbarDir_cplx_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : ℝ → ℝ} {F : E → ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ (F x)) (hF : DifferentiableAt ℝ F x) (v : E) :
    dzbarDir v (cplx (χ ∘ F)) x = ((deriv χ (F x) : ℝ) : ℂ) * dzbarDir v (cplx F) x := by
  rw [dzbarDir_cplx, dzbarDir_cplx, dzDir_cplx_comp_real hχ hF v, map_mul, Complex.conj_ofReal]

theorem dz_cplx_comp_real {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : DifferentiableAt ℝ χ (F w)) (hF : DifferentiableAt ℝ F w) (a : Fin n) :
    dz a (cplx (χ ∘ F)) w = ((deriv χ (F w) : ℝ) : ℂ) * dz a (cplx F) w :=
  dzDir_cplx_comp_real hχ hF (Cn.e a)

theorem dzbar_cplx_comp_real {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : DifferentiableAt ℝ χ (F w)) (hF : DifferentiableAt ℝ F w) (a : Fin n) :
    dzbar a (cplx (χ ∘ F)) w = ((deriv χ (F w) : ℝ) : ℂ) * dzbar a (cplx F) w :=
  dzbarDir_cplx_comp_real hχ hF (Cn.e a)

theorem dAt_cplx_comp_real {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : DifferentiableAt ℝ χ (F w)) (hF : DifferentiableAt ℝ F w) (t : Cn n) :
    dAt (cplx (χ ∘ F)) w t = ((deriv χ (F w) : ℝ) : ℂ) * dAt (cplx F) w t := by
  rw [dAt_eq_dzDir, dAt_eq_dzDir, dzDir_cplx_comp_real hχ hF t]

theorem differentiableAt_dz_of_contDiffAt_two {n : ℕ} {f : Cn n → ℂ} {w : Cn n}
    (hf : ContDiffAt ℝ 2 f w) (a : Fin n) :
    DifferentiableAt ℝ (dz a f) w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) w := hf.fderiv_right (by norm_num)
  have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun z => fderiv ℝ f z v) w := fun v =>
    (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold dz dzDir
  exact ((h2 _).sub ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)

theorem differentiableAt_dzbar_of_contDiffAt_two {n : ℕ} {f : Cn n → ℂ} {w : Cn n}
    (hf : ContDiffAt ℝ 2 f w) (b : Fin n) :
    DifferentiableAt ℝ (dzbar b f) w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) w := hf.fderiv_right (by norm_num)
  have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun z => fderiv ℝ f z v) w := fun v =>
    (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold dzbar dzbarDir
  exact ((h2 _).add ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)

/-- Second-order mixed Wirtinger chain rule `(χ ∘ F)_{a b̄} = χ'(F) F_{a b̄} + χ''(F) F_a F_{b̄}`
for `χ : ℝ → ℝ` and `F : ℂⁿ → ℝ` of class `C²` (`c87:aux:W8-real-chain`, Step 1). -/
theorem dz_dzbar_cplx_comp_real {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : ContDiffAt ℝ 2 χ (F w)) (hF : ContDiffAt ℝ 2 F w) (a b : Fin n) :
    dz a (dzbar b (cplx (χ ∘ F))) w =
      ((deriv χ (F w) : ℝ) : ℂ) * dz a (dzbar b (cplx F)) w +
        ((deriv (deriv χ) (F w) : ℝ) : ℂ) * dz a (cplx F) w * dzbar b (cplx F) w := by
  have hFw_diff : DifferentiableAt ℝ F w := hF.differentiableAt (by norm_num)
  have hF_ev : ∀ᶠ y in nhds w, ContDiffAt ℝ 2 F y := hF.eventually (by simp)
  have hχ_ev : ∀ᶠ s in nhds (F w), ContDiffAt ℝ 2 χ s := hχ.eventually (by simp)
  have hboth_ev : ∀ᶠ y in nhds w, ContDiffAt ℝ 2 F y ∧ ContDiffAt ℝ 2 χ (F y) :=
    Filter.eventually_and.mpr ⟨hF_ev, hFw_diff.continuousAt.eventually hχ_ev⟩
  have hbar_ev : dzbar b (cplx (χ ∘ F)) =ᶠ[nhds w]
      fun y => cplx (deriv χ ∘ F) y * dzbar b (cplx F) y := by
    filter_upwards [hboth_ev] with y ⟨hFy, hχy⟩
    exact dzbar_cplx_comp_real (hχy.differentiableAt (by norm_num))
      (hFy.differentiableAt (by norm_num)) b
  rw [dz_congr_of_eventuallyEq hbar_ev]
  have hdχ : DifferentiableAt ℝ (deriv χ) (F w) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ χ) (F w) := hχ.fderiv_right (by norm_num)
    exact (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hdχF_cplx : DifferentiableAt ℝ (cplx (deriv χ ∘ F)) w :=
    Complex.ofRealCLM.differentiableAt.comp w (hdχ.comp w hFw_diff)
  have hFcplx2 : ContDiffAt ℝ 2 (cplx F) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hF
  have hdfbar : DifferentiableAt ℝ (dzbar b (cplx F)) w :=
    differentiableAt_dzbar_of_contDiffAt_two hFcplx2 b
  rw [dz_mul hdχF_cplx hdfbar a, dz_cplx_comp_real hdχ hFw_diff a]
  simp only [cplx_apply, Function.comp_apply]
  ring

/-- Complex Hessian chain rule for `cplx (χ ∘ F)` with `χ : ℝ → ℝ` and `F : ℂⁿ → ℝ` of class `C²`. -/
theorem leviAt_cplx_comp_real {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : ContDiffAt ℝ 2 χ (F w)) (hF : ContDiffAt ℝ 2 F w) (s t : Cn n) :
    leviAt (cplx (χ ∘ F)) w s t =
      ((deriv χ (F w) : ℝ) : ℂ) * leviAt (cplx F) w s t +
        ((deriv (deriv χ) (F w) : ℝ) : ℂ) * (dAt (cplx F) w s * conj (dAt (cplx F) w t)) := by
  simp only [leviAt_def, dAt_def, dz_dzbar_cplx_comp_real hχ hF, dzbar_cplx, map_sum, map_mul]
  have hsplit :
      ∑ a : Fin n, ∑ b : Fin n,
        (((deriv χ (F w) : ℝ) : ℂ) * dz a (dzbar b (cplx F)) w +
          ((deriv (deriv χ) (F w) : ℝ) : ℂ) * dz a (cplx F) w * conj (dz b (cplx F) w)) *
          s a * conj (t b) =
      (∑ a : Fin n, ∑ b : Fin n,
        ((deriv χ (F w) : ℝ) : ℂ) * (dz a (dzbar b (cplx F)) w * s a * conj (t b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        ((deriv (deriv χ) (F w) : ℝ) : ℂ) * (dz a (cplx F) w * s a) *
          (conj (dz b (cplx F) w) * conj (t b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit]
  congr 1
  · simp only [← Finset.mul_sum]
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Diagonal complex Hessian chain rule `H(χ ∘ F)(w; t) = χ'(F(w)) H F(w; t) + χ''(F(w)) |∂F(w)(t)|²`
in `ℂ` (`c87:aux:W8-real-chain`(a)). -/
theorem leviAt_cplx_comp_real_diag {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : ContDiffAt ℝ 2 χ (F w)) (hF : ContDiffAt ℝ 2 F w) (t : Cn n) :
    leviAt (cplx (χ ∘ F)) w t t =
      ((deriv χ (F w) : ℝ) : ℂ) * leviAt (cplx F) w t t +
        ((deriv (deriv χ) (F w) : ℝ) : ℂ) * ((‖dAt (cplx F) w t‖ : ℂ) ^ 2) := by
  rw [leviAt_cplx_comp_real hχ hF t t, Complex.mul_conj']

/-- Real-part diagonal Hessian chain rule for `χ ∘ F` (`c87:aux:W8-real-chain`(a)). -/
theorem leviAt_cplx_comp_real_re {n : ℕ} {χ : ℝ → ℝ} {F : Cn n → ℝ} {w : Cn n}
    (hχ : ContDiffAt ℝ 2 χ (F w)) (hF : ContDiffAt ℝ 2 F w) (t : Cn n) :
    (leviAt (cplx (χ ∘ F)) w t t).re =
      deriv χ (F w) * (leviAt (cplx F) w t t).re +
        deriv (deriv χ) (F w) * ‖dAt (cplx F) w t‖ ^ 2 := by
  have h := congrArg Complex.re (leviAt_cplx_comp_real_diag hχ hF t)
  simpa [← Complex.ofReal_pow] using h

/-- Hermitian symmetry `conj (H F(w)(s, t)) = H F(w)(t, s)` of the complex Hessian of a `C²`
real-valued function `F`. -/
theorem conj_leviAt_cplx {n : ℕ} {F : Cn n → ℝ} {w : Cn n}
    (hF : ContDiffAt ℝ 2 F w) (s t : Cn n) :
    conj (leviAt (cplx F) w s t) = leviAt (cplx F) w t s := by
  have hFcplx2 : ContDiffAt ℝ 2 (cplx F) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hF
  have hentry : ∀ a b : Fin n,
      conj (dz a (dzbar b (cplx F)) w) = dz b (dzbar a (cplx F)) w := by
    intro a b
    have h1 : conj (dz a (dzbar b (cplx F)) w) =
        dzbar a (fun y => conj (dzbar b (cplx F) y)) w := conj_dz a _ w
    have h2 : (fun y => conj (dzbar b (cplx F) y)) = dz b (cplx F) := by
      funext y; rw [dzbar_cplx, Complex.conj_conj]
    rw [h1, h2, ← dz_dzbar_comm hFcplx2 b a]
  simp only [leviAt_def, map_sum, map_mul, Complex.conj_conj, hentry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem leviAt_cplx_diag_eq_re {n : ℕ} {F : Cn n → ℝ} {w : Cn n}
    (hF : ContDiffAt ℝ 2 F w) (t : Cn n) :
    leviAt (cplx F) w t t = ((leviAt (cplx F) w t t).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_leviAt_cplx hF t t)).symm

/-- Second-order mixed Wirtinger product rule
`(f g)_{a b̄} = f_{a b̄} g + f_a g_{b̄} + f_{b̄} g_a + f g_{a b̄}` for `C²` functions at `w`. -/
theorem dz_dzbar_mul {n : ℕ} {f g : Cn n → ℂ} {w : Cn n}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (a b : Fin n) :
    dz a (dzbar b (fun y => f y * g y)) w =
      dz a (dzbar b f) w * g w + dz a f w * dzbar b g w +
        dzbar b f w * dz a g w + f w * dz a (dzbar b g) w := by
  have hf_ev : ∀ᶠ y in nhds w, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hg_ev : ∀ᶠ y in nhds w, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hbar_ev : dzbar b (fun y => f y * g y) =ᶠ[nhds w]
      fun y => dzbar b f y * g y + f y * dzbar b g y := by
    filter_upwards [hf_ev, hg_ev] with y hfy hgy
    exact dzbar_mul (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num)) b
  rw [dz_congr_of_eventuallyEq hbar_ev]
  have hdf : DifferentiableAt ℝ f w := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g w := hg.differentiableAt (by norm_num)
  have hdfbar : DifferentiableAt ℝ (dzbar b f) w := differentiableAt_dzbar_of_contDiffAt_two hf b
  have hdgbar : DifferentiableAt ℝ (dzbar b g) w := differentiableAt_dzbar_of_contDiffAt_two hg b
  have hp1 : DifferentiableAt ℝ (fun y => dzbar b f y * g y) w := hdfbar.mul hdg
  have hp2 : DifferentiableAt ℝ (fun y => f y * dzbar b g y) w := hdf.mul hdgbar
  have hadd : dz a (fun y => dzbar b f y * g y + f y * dzbar b g y) w =
      dz a (fun y => dzbar b f y * g y) w + dz a (fun y => f y * dzbar b g y) w :=
    dzDir_add hp1 hp2 (Cn.e a)
  rw [hadd, dz_mul hdfbar hdg a, dz_mul hdf hdgbar a]
  ring

/-- Complex Hessian product rule for `C²` real-valued functions `u, v : ℂⁿ → ℝ` (`c87:aux:W8-real-chain`(b)). -/
theorem leviAt_cplx_mul {n : ℕ} {u v : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (hv : ContDiffAt ℝ 2 v w) (s t : Cn n) :
    leviAt (cplx (fun y => u y * v y)) w s t =
      (u w : ℂ) * leviAt (cplx v) w s t +
        (v w : ℂ) * leviAt (cplx u) w s t +
        dAt (cplx u) w s * conj (dAt (cplx v) w t) +
        conj (dAt (cplx u) w t) * dAt (cplx v) w s := by
  have hu2 : ContDiffAt ℝ 2 (cplx u) w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hu
  have hv2 : ContDiffAt ℝ 2 (cplx v) w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hv
  have hfn : cplx (fun y => u y * v y) = fun y => cplx u y * cplx v y := by
    funext y; simp [cplx]
  rw [hfn]
  simp only [leviAt_def, dAt_def, dz_dzbar_mul hu2 hv2, dzbar_cplx, map_sum, map_mul]
  have hsplit :
      ∑ a : Fin n, ∑ b : Fin n,
        (dz a (dzbar b (cplx u)) w * cplx v w +
          dz a (cplx u) w * conj (dz b (cplx v) w) +
          conj (dz b (cplx u) w) * dz a (cplx v) w +
          cplx u w * dz a (dzbar b (cplx v)) w) * s a * conj (t b) =
      (∑ a : Fin n, ∑ b : Fin n,
        (u w : ℂ) * (dz a (dzbar b (cplx v)) w * s a * conj (t b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (v w : ℂ) * (dz a (dzbar b (cplx u)) w * s a * conj (t b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (dz a (cplx u) w * s a) * (conj (dz b (cplx v) w) * conj (t b))) +
      (∑ a : Fin n, ∑ b : Fin n,
        (conj (dz b (cplx u) w) * conj (t b)) * (dz a (cplx v) w * s a)) := by
    simp only [← Finset.sum_add_distrib, cplx_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit]
  congr 1
  · congr 1
    · congr 1
      · simp only [← Finset.mul_sum]
      · simp only [← Finset.mul_sum]
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
  · simp only [Finset.sum_mul, Finset.mul_sum]

/-- Diagonal complex Hessian product rule
`H(u v)(w; t) = u(w) H v(w; t) + v(w) H u(w; t) + 2 Re(∂u(w)(t) conj(∂v(w)(t)))` in `ℂ`
(`c87:aux:W8-real-chain`(b)). -/
theorem leviAt_cplx_mul_diag {n : ℕ} {u v : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (hv : ContDiffAt ℝ 2 v w) (t : Cn n) :
    leviAt (cplx (fun y => u y * v y)) w t t =
      (u w : ℂ) * leviAt (cplx v) w t t +
        (v w : ℂ) * leviAt (cplx u) w t t +
        (2 * (dAt (cplx u) w t * conj (dAt (cplx v) w t)).re : ℂ) := by
  rw [leviAt_cplx_mul hu hv t t, add_assoc]
  congr 1
  set z : ℂ := dAt (cplx u) w t * conj (dAt (cplx v) w t)
  have hz : conj (dAt (cplx u) w t) * dAt (cplx v) w t = conj z := by
    simp [z]
  rw [hz, Complex.add_conj]
  push_cast
  ring

/-- Real-part diagonal complex Hessian product rule (`c87:aux:W8-real-chain`(b)). -/
theorem leviAt_cplx_mul_re {n : ℕ} {u v : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (hv : ContDiffAt ℝ 2 v w) (t : Cn n) :
    (leviAt (cplx (fun y => u y * v y)) w t t).re =
      u w * (leviAt (cplx v) w t t).re +
        v w * (leviAt (cplx u) w t t).re +
        2 * (dAt (cplx u) w t * conj (dAt (cplx v) w t)).re := by
  have h := congrArg Complex.re (leviAt_cplx_mul_diag hu hv t)
  simpa using h

/-- Square rule `∂(u²)(w)(t) = 2 u(w) ∂u(w)(t)` (`c87:aux:W8-real-chain`(c)). -/
theorem dAt_cplx_sq {n : ℕ} {u : Cn n → ℝ} {w : Cn n}
    (hu : DifferentiableAt ℝ u w) (t : Cn n) :
    dAt (cplx (fun y => u y ^ 2)) w t = 2 * (u w : ℂ) * dAt (cplx u) w t := by
  have huc : DifferentiableAt ℝ (cplx u) w := Complex.ofRealCLM.differentiableAt.comp w hu
  have hfn : cplx (fun y => u y ^ 2) = cplx u * cplx u := by
    funext y; simp [cplx, sq]
  rw [hfn, dAt_mul huc huc t, cplx_apply]
  ring

/-- Square rule `H(u²)(w; t) = 2 u(w) H u(w; t) + 2 |∂u(w)(t)|²` in `ℂ` (`c87:aux:W8-real-chain`(c)). -/
theorem leviAt_cplx_sq_diag {n : ℕ} {u : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (t : Cn n) :
    leviAt (cplx (fun y => u y ^ 2)) w t t =
      2 * (u w : ℂ) * leviAt (cplx u) w t t + 2 * ((‖dAt (cplx u) w t‖ : ℂ) ^ 2) := by
  have hfn : (fun y => u y ^ 2) = fun y => u y * u y := by funext y; ring
  rw [hfn, leviAt_cplx_mul_diag hu hu t, Complex.mul_conj']
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  push_cast
  ring

/-- Real-part square rule `H(u²)(w; t) = 2 u(w) H u(w; t) + 2 |∂u(w)(t)|²` (`c87:aux:W8-real-chain`(c)). -/
theorem leviAt_cplx_sq_re {n : ℕ} {u : Cn n → ℝ} {w : Cn n}
    (hu : ContDiffAt ℝ 2 u w) (t : Cn n) :
    (leviAt (cplx (fun y => u y ^ 2)) w t t).re =
      2 * u w * (leviAt (cplx u) w t t).re + 2 * ‖dAt (cplx u) w t‖ ^ 2 := by
  have h := congrArg Complex.re (leviAt_cplx_sq_diag hu t)
  simpa [← Complex.ofReal_pow] using h

end RealChainAndHessianProduct

end Catlin

namespace Catlin.Cited

/-- [found:wirtinger-chain-rule] Wirtinger chain rule: for open sets `G ⊆ ℂⁿ` and `G' ⊆ ℂᵐ` and a
`C¹` map `F : G → G'`,
(1) for every `f ∈ C¹(G'; ℂ)`, `w ∈ G`, and `j : Fin n`,
    `∂_{w_j}(f ∘ F)(w) = ∑ a, ∂_{z_a} f (F w) * ∂_{w_j} F_a (w) + ∑ a, ∂_{z̄_a} f (F w) * ∂_{w_j} F̄_a (w)`
    and
    `∂_{w̄_j}(f ∘ F)(w) = ∑ a, ∂_{z_a} f (F w) * ∂_{w̄_j} F_a (w) + ∑ a, ∂_{z̄_a} f (F w) * ∂_{w̄_j} F̄_a (w)`;
(2) `∂_{w_j} F̄_a (w) = conj (∂_{w̄_j} F_a (w))` and `∂_{w̄_j} F̄_a (w) = conj (∂_{w_j} F_a (w))`;
(3) `F` is holomorphic on `G` iff `∂_{w̄_j} F_a (w) = 0` for all `a`, `j`, and `w ∈ G`;
(4) for real-valued functions (`cplx r` with `r : ℂᵐ → ℝ`, or `f : ℂᵐ → ℂ` equal to its conjugate
    on `G'`), `∂_{z̄_a} f = conj (∂_{z_a} f)`.
Reference: Hörmander, *An Introduction to Complex Analysis in Several Variables*, §1.1 and (2.1.4). -/
theorem wirtingerChainRule {n m : ℕ} {G : Set (Cn n)} {G' : Set (Cn m)}
    (hG : IsOpen G) (hG' : IsOpen G')
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) (hMaps : Set.MapsTo F G G') :
    (∀ ⦃f : Cn m → ℂ⦄, ContDiffOn ℝ 1 f G' → ∀ ⦃w : Cn n⦄, w ∈ G → ∀ j : Fin n,
      dz j (f ∘ F) w =
        ∑ a : Fin m, dz a f (F w) * dz j (fun y => F y a) w +
        ∑ a : Fin m, dzbar a f (F w) * dz j (fun y => conj (F y a)) w ∧
      dzbar j (f ∘ F) w =
        ∑ a : Fin m, dz a f (F w) * dzbar j (fun y => F y a) w +
        ∑ a : Fin m, dzbar a f (F w) * dzbar j (fun y => conj (F y a)) w) ∧
    (∀ ⦃w : Cn n⦄, w ∈ G → ∀ (j : Fin n) (a : Fin m),
      dz j (fun y => conj (F y a)) w = conj (dzbar j (fun y => F y a) w) ∧
      dzbar j (fun y => conj (F y a)) w = conj (dz j (fun y => F y a) w)) ∧
    (DifferentiableOn ℂ F G ↔
      ∀ (a : Fin m) (j : Fin n), ∀ w ∈ G, dzbar j (fun y => F y a) w = 0) ∧
    ((∀ (r : Cn m → ℝ) (z : Cn m) (a : Fin m),
        dzbar a (cplx r) z = conj (dz a (cplx r) z)) ∧
      (∀ ⦃f : Cn m → ℂ⦄, (∀ z ∈ G', conj (f z) = f z) →
        ∀ ⦃z : Cn m⦄, z ∈ G' → ∀ a : Fin m, dzbar a f z = conj (dz a f z))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf w hw j
    have hfAt : DifferentiableAt ℝ f (F w) :=
      (hf.contDiffAt (hG'.mem_nhds (hMaps hw))).differentiableAt one_ne_zero
    have hFAt : DifferentiableAt ℝ F w :=
      (hF.contDiffAt (hG.mem_nhds hw)).differentiableAt one_ne_zero
    exact ⟨dz_comp hfAt hFAt j, dzbar_comp hfAt hFAt j⟩
  · intro w _ j a
    exact ⟨dz_conj_eq_conj_dzbar j (fun y => F y a) w,
      dzbar_conj_eq_conj_dz j (fun y => F y a) w⟩
  · rw [differentiableOn_complex_iff_dzbar_eq_zero hG]
    constructor
    · rintro ⟨_, hbar⟩ a j w hw
      exact hbar j a w hw
    · intro hbar
      exact ⟨hF.differentiableOn one_ne_zero, fun j a w hw => hbar a j w hw⟩
  · exact ⟨fun r z a => dzbar_cplx a r z,
      fun f hf z hz a => dzbar_eq_conj_dz_on hG' hf hz a⟩

/-- Projection of `Catlin.Cited.wirtingerChainRule` for `∂_{w_j}(f ∘ F)`. -/
theorem wirtingerChainRule_dz {n m : ℕ} {G : Set (Cn n)} {G' : Set (Cn m)}
    (hG : IsOpen G) (hG' : IsOpen G')
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) (hMaps : Set.MapsTo F G G')
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ 1 f G') {w : Cn n} (hw : w ∈ G) (j : Fin n) :
    dz j (f ∘ F) w =
      ∑ a : Fin m, dz a f (F w) * dz j (fun y => F y a) w +
      ∑ a : Fin m, dzbar a f (F w) * dz j (fun y => conj (F y a)) w :=
  ((wirtingerChainRule hG hG' hF hMaps).1 hf hw j).1

/-- Projection of `Catlin.Cited.wirtingerChainRule` for `∂_{w̄_j}(f ∘ F)`. -/
theorem wirtingerChainRule_dzbar {n m : ℕ} {G : Set (Cn n)} {G' : Set (Cn m)}
    (hG : IsOpen G) (hG' : IsOpen G')
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) (hMaps : Set.MapsTo F G G')
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ 1 f G') {w : Cn n} (hw : w ∈ G) (j : Fin n) :
    dzbar j (f ∘ F) w =
      ∑ a : Fin m, dz a f (F w) * dzbar j (fun y => F y a) w +
      ∑ a : Fin m, dzbar a f (F w) * dzbar j (fun y => conj (F y a)) w :=
  ((wirtingerChainRule hG hG' hF hMaps).1 hf hw j).2

/-- Combined single-sum `∂_{w_j}(f ∘ F)` projection of `Catlin.Cited.wirtingerChainRule` with
`∂_{w_j} F̄_a` rewritten as `conj (∂_{w̄_j} F_a)`. -/
theorem wirtingerChainRule_dz_conj {n m : ℕ} {G : Set (Cn n)} {G' : Set (Cn m)}
    (hG : IsOpen G) (hG' : IsOpen G')
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) (hMaps : Set.MapsTo F G G')
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ 1 f G') {w : Cn n} (hw : w ∈ G) (j : Fin n) :
    dz j (f ∘ F) w =
      ∑ a : Fin m,
        (dz a f (F w) * dz j (fun y => F y a) w +
          dzbar a f (F w) * conj (dzbar j (fun y => F y a) w)) := by
  have hfAt : DifferentiableAt ℝ f (F w) :=
    (hf.contDiffAt (hG'.mem_nhds (hMaps hw))).differentiableAt one_ne_zero
  have hFAt : DifferentiableAt ℝ F w :=
    (hF.contDiffAt (hG.mem_nhds hw)).differentiableAt one_ne_zero
  exact dz_comp_conj hfAt hFAt j

/-- Combined single-sum `∂_{w̄_j}(f ∘ F)` projection of `Catlin.Cited.wirtingerChainRule` with
`∂_{w̄_j} F̄_a` rewritten as `conj (∂_{w_j} F_a)`. -/
theorem wirtingerChainRule_dzbar_conj {n m : ℕ} {G : Set (Cn n)} {G' : Set (Cn m)}
    (hG : IsOpen G) (hG' : IsOpen G')
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) (hMaps : Set.MapsTo F G G')
    {f : Cn m → ℂ} (hf : ContDiffOn ℝ 1 f G') {w : Cn n} (hw : w ∈ G) (j : Fin n) :
    dzbar j (f ∘ F) w =
      ∑ a : Fin m,
        (dz a f (F w) * dzbar j (fun y => F y a) w +
          dzbar a f (F w) * conj (dz j (fun y => F y a) w)) := by
  have hfAt : DifferentiableAt ℝ f (F w) :=
    (hf.contDiffAt (hG'.mem_nhds (hMaps hw))).differentiableAt one_ne_zero
  have hFAt : DifferentiableAt ℝ F w :=
    (hF.contDiffAt (hG.mem_nhds hw)).differentiableAt one_ne_zero
  exact dzbar_comp_conj hfAt hFAt j

/-- Standalone Cauchy–Riemann projection of `Catlin.Cited.wirtingerChainRule` for any `C¹` map
`F : ℂⁿ → ℂᵐ` on an open set `G` (requiring no target set `G'`). -/
theorem wirtingerChainRule_holomorphic_iff {n m : ℕ} {G : Set (Cn n)} (hG : IsOpen G)
    {F : Cn n → Cn m} (hF : ContDiffOn ℝ 1 F G) :
    DifferentiableOn ℂ F G ↔
      ∀ (a : Fin m) (j : Fin n), ∀ w ∈ G, dzbar j (fun y => F y a) w = 0 :=
  (wirtingerChainRule hG isOpen_univ hF (Set.mapsTo_univ F G)).2.2.1

end Catlin.Cited

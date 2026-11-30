import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.GraphData
import Catlin.Cited.PshHolomorphicPullback
import Catlin.Cited.PshHessian
import Catlin.Cited.PsdKernel

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W3

private noncomputable def polySubst {ι κ : Type*} (P : ι → Poly κ) :
    Poly ι →ₐ[ℂ] Poly κ :=
  MvPolynomial.aeval (Sum.elim P (fun i => Poly.conjPoly (P i)))

private theorem zeval_polySubst {ι κ : Type*} (P : ι → Poly κ) (q : Poly ι) (x : κ → ℂ) :
    Poly.zeval (polySubst P q) x = Poly.zeval q (fun i => Poly.zeval (P i) x) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [polySubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Poly.zeval_C, Poly.zeval_C]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Poly.zeval_add, hp₁, hp₂]
  | mul_X p₁ s ih =>
    rw [map_mul, Poly.zeval_mul, ih, Poly.zeval_mul]
    congr 1
    rw [polySubst, MvPolynomial.aeval_X]
    cases s with
    | inl i =>
      rw [Sum.elim_inl]
      change Poly.zeval (P i) x = Poly.zeval (Poly.z i) (fun j => Poly.zeval (P j) x)
      rw [Poly.zeval_z]
    | inr i =>
      rw [Sum.elim_inr, Poly.zeval_conjPoly]
      change conj (Poly.zeval (P i) x) = Poly.zeval (Poly.zbar i) (fun j => Poly.zeval (P j) x)
      rw [Poly.zeval_zbar]

private theorem zeval_sum {ι κ : Type*} (s : Finset κ) (f : κ → Poly ι) (x : ι → ℂ) :
    Poly.zeval (∑ a ∈ s, f a) x = ∑ a ∈ s, Poly.zeval (f a) x := by
  simp only [Poly.zeval, map_sum]

private theorem isRealPoly_curve_variation {N : ℕ} {r : Cn N → ℝ} (hr : DF78.IsRealPoly r)
    {γ : ℂ → Cn N}
    (hγ : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ))
    (e : Cn N) :
    DF78.IsRealPoly (fun w : Cn 2 => r (γ (w 1) + (w 0) • e)) := by
  rcases hr with ⟨pr, hpr⟩
  choose Pγ _ hPγ_eq using hγ
  let S : Fin N → Poly (Fin 2) := fun a =>
    polySubst (fun _ : Fin 1 => Poly.z (1 : Fin 2)) (Pγ a) +
      MvPolynomial.C (e a) * Poly.z (0 : Fin 2)
  refine ⟨polySubst S pr, ?_⟩
  funext w
  have hS : ∀ a : Fin N,
      Poly.zeval (S a) (fun j => w j) = (γ (w 1) + (w 0) • e) a := by
    intro a
    simp only [S, Poly.zeval_add, zeval_polySubst, Poly.zeval_mul, Poly.zeval_C, Poly.zeval_z,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hPγ_eq a (w 1)]
    ring
  change cplx r (γ (w 1) + (w 0) • e) = Poly.toFn (polySubst S pr) w
  rw [hpr, Poly.toFn, Poly.toFn, zeval_polySubst]
  congr 1
  funext a
  exact (hS a).symm

private theorem exists_poly_dAt_curve {N : ℕ} {r : Cn N → ℝ} (hr : DF78.IsRealPoly r)
    {γ : ℂ → Cn N}
    (hγ : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ))
    (e : Cn N) :
    ∃ Q : Poly (Fin 1), ∀ θ : ℂ, dAt (cplx r) (γ θ) e = Poly.zeval Q (fun _ => θ) := by
  rcases hr with ⟨pr, hpr⟩
  choose Pγ _ hPγ_eq using hγ
  refine ⟨∑ a : Fin N, polySubst Pγ (MvPolynomial.pderiv (Sum.inl a) pr) * MvPolynomial.C (e a),
    fun θ => ?_⟩
  rw [dAt_def, zeval_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Poly.zeval_mul, Poly.zeval_C, zeval_polySubst]
  congr 1
  have hdz : dz a (cplx r) (γ θ) = Poly.toFn (MvPolynomial.pderiv (Sum.inl a) pr) (γ θ) := by
    rw [hpr, Catlin.Cited.polyIdentity_dz pr a]
  rw [hdz, Poly.toFn]
  congr 1
  funext b
  exact hPγ_eq b θ

private theorem dzDir_dzbarDir_eq_zero_of_const_along {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x v : E}
    (h : ∀ c : ℂ, f (x + c • v) = f x) :
    dzDir v f x = 0 ∧ dzbarDir v f x = 0 := by
  by_cases hdf : DifferentiableAt ℝ f x
  · have hdir : ∀ c : ℂ, fderiv ℝ f x (c • v) = 0 := by
      intro c
      let γline : ℝ → E := fun t => x + (t : ℝ) • (c • v)
      have hγ : HasDerivAt γline (c • v) 0 := by
        simpa [γline] using ((hasDerivAt_id (0 : ℝ)).smul_const (c • v)).const_add x
      have hcomp : HasDerivAt (f ∘ γline) (fderiv ℝ f x (c • v)) 0 := by
        have hx0 : γline 0 = x := by simp [γline]
        have hfAt : HasFDerivAt f (fderiv ℝ f x) (γline 0) := by rw [hx0]; exact hdf.hasFDerivAt
        exact hfAt.comp_hasDerivAt 0 hγ
      have hconst : f ∘ γline = fun _ => f x := by
        funext t
        simp only [Function.comp_apply, γline]
        have hsmul : (t : ℝ) • (c • v) = ((t : ℂ) * c) • v := by
          rw [← Complex.coe_smul, smul_smul]
        rw [hsmul, h]
      rw [hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const 0 (f x))
    have h1 := hdir 1
    have hI := hdir Complex.I
    simp only [one_smul] at h1
    simp [dzDir, dzbarDir, h1, hI]
  · simp [dzDir, dzbarDir, fderiv_zero_of_not_differentiableAt hdf]

private noncomputable def embedTheta : Cn 1 →L[ℂ] Cn 2 :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (Cn.e (1 : Fin 2))

private theorem fderiv_embedTheta_e0 (u : Cn 1) :
    fderiv ℂ embedTheta u (Cn.e 0) = Cn.e 1 := by
  have hfd : fderiv ℂ (⇑embedTheta) u = embedTheta := embedTheta.hasFDerivAt.fderiv
  rw [hfd]
  simp [embedTheta, Cn.e]

private theorem dzbar0_comp_embedTheta {h : Cn 2 → ℂ} (hh : ContDiff ℝ ∞ h) (u : Cn 1) :
    dzbar 0 (h ∘ embedTheta) u = dzbar 1 h (embedTheta u) := by
  have hdiff : DifferentiableAt ℝ h (embedTheta u) :=
    hh.contDiffAt.differentiableAt (by simp)
  change dzbarDir (Cn.e 0) (h ∘ embedTheta) u = dzbarDir (Cn.e 1) h (embedTheta u)
  rw [dzbarDir_comp_holomorphic hdiff embedTheta.differentiableAt (Cn.e 0),
    fderiv_embedTheta_e0 u]

/-- [c84:aux:W3-lin-coeff-hol] Along a holomorphic polynomial curve `γ : ℂ → ℂ^N` (`N ≥ 1`) in the zero set of a plurisubharmonic real polynomial `r` on `ℂ^N`, every directional derivative `α_e(θ) = ∂r(γ(θ))(e)` is a holomorphic polynomial in `θ`. -/
theorem linCoeffHol {N : ℕ} (hN : 1 ≤ N)
    {r : Cn N → ℝ} (hr_poly : DF78.IsRealPoly r) (hr_psh : IsPshOn Set.univ r)
    {γ : ℂ → Cn N}
    (hγ_poly : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ))
    (hγ_zero : ∀ θ : ℂ, r (γ θ) = 0)
    (e : Cn N) :
    ∃ Q : Poly (Fin 1),
      Q.IsHolomorphic ∧ ∀ θ : ℂ, dAt (cplx r) (γ θ) e = Poly.zeval Q (fun _ => θ) := by
  let _ := hN
  let g : Cn 2 → ℝ := fun w => r (γ (w 1) + (w 0) • e)
  let pt : ℂ → Cn 2 := fun θ => θ • (Cn.e 1 : Cn 2)
  let α : Cn 1 → ℂ := fun u => dAt (cplx r) (γ (u 0)) e
  have hγ_diff : Differentiable ℂ γ :=
    Catlin.Standard.Psh.differentiable_curve_of_isHolomorphic_poly hγ_poly
  have hpt0 : ∀ θ : ℂ, pt θ 0 = 0 := fun θ => by simp [pt, Cn.e]
  have hpt1 : ∀ θ : ℂ, pt θ 1 = θ := fun θ => by simp [pt, Cn.e]
  have hpt_add : ∀ θ c : ℂ, pt θ + c • (Cn.e 1 : Cn 2) = pt (θ + c) :=
    fun θ c => by simp [pt, add_smul]
  -- Step 1: g(σ, θ) = r(γ(θ) + σ e) is a real polynomial on ℂ² and is plurisubharmonic.
  have step1 : DF78.IsRealPoly g ∧ IsPshOn Set.univ g :=
    ⟨isRealPoly_curve_variation hr_poly hγ_poly e,
      Catlin.Cited.pshHolomorphicPullback_curve_variation hr_psh hγ_diff (differentiable_const e)⟩
  -- Step 2: g(0, θ) = 0 for all θ, so g_{θ θ̄}(0, θ) = 0.
  have step2 : (∀ θ : ℂ, g (pt θ) = 0) ∧ (∀ θ : ℂ, dz 1 (dzbar 1 (cplx g)) (pt θ) = 0) := by
    have hg0 : ∀ θ : ℂ, g (pt θ) = 0 := by
      intro θ
      change r (γ (pt θ 1) + (pt θ 0) • e) = 0
      rw [hpt1 θ, hpt0 θ, zero_smul, add_zero]
      exact hγ_zero θ
    have hbar0 : ∀ τ : ℂ, dzbar 1 (cplx g) (pt τ) = 0 := by
      intro τ
      refine (dzDir_dzbarDir_eq_zero_of_const_along (f := cplx g) (x := pt τ) (v := Cn.e 1) ?_).2
      intro c
      rw [hpt_add τ c]
      simp [cplx, hg0]
    refine ⟨hg0, fun θ => ?_⟩
    refine (dzDir_dzbarDir_eq_zero_of_const_along
      (f := dzbar 1 (cplx g)) (x := pt θ) (v := Cn.e 1) ?_).1
    intro c
    rw [hpt_add θ c, hbar0 (θ + c), hbar0 θ]
  -- Step 3: Complex Hessian of g at (0, θ) is PSD with diagonal entry g_{θ θ̄}(0, θ) = 0, so g_{σ θ̄}(0, θ) = 0.
  have step3 : ∀ θ : ℂ, dz 0 (dzbar 1 (cplx g)) (pt θ) = 0 := by
    intro θ
    have hH_psd : (DF78.complexHessian g (pt θ)).PosSemidef :=
      Catlin.Cited.pshHessian_posSemidef_univ_of_isPshOn step1.2 (pt θ)
    have h11 : DF78.complexHessian g (pt θ) 1 1 = 0 := step2.2 θ
    exact (Catlin.Cited.psdKernel_fin2_of_diag11 hH_psd h11).1
  -- Step 4: g_σ(0, θ) = α_e(θ) by chain rule, so ∂_{θ̄} α_e ≡ 0 by Step 3.
  have step4 : (∀ θ : ℂ, dz 0 (cplx g) (pt θ) = dAt (cplx r) (γ θ) e) ∧ dzbar 0 α = 0 := by
    let p0 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 0
    let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
    let F : Cn 2 → Cn N := fun w => γ (w 1) + (w 0) • e
    have hF : Differentiable ℂ F :=
      (hγ_diff.comp p1.differentiable).add (p0.differentiable.smul (differentiable_const e))
    have hcplx_r : ContDiff ℝ ∞ (cplx r) :=
      Complex.ofRealCLM.contDiff.comp hr_poly.contDiff
    have hg_σ : ∀ θ : ℂ, dz 0 (cplx g) (pt θ) = dAt (cplx r) (γ θ) e := by
      intro θ
      have hF_pt : F (pt θ) = γ θ := by
        change γ (pt θ 1) + (pt θ 0) • e = γ θ
        rw [hpt1 θ, hpt0 θ, zero_smul, add_zero]
      have hray : HasDerivAt (fun t : ℂ => F (pt θ + t • Cn.e 0)) e 0 := by
        have hlin : (fun t : ℂ => F (pt θ + t • Cn.e 0)) = fun t : ℂ => γ θ + t • e := by
          funext t
          have h0 : (pt θ + t • (Cn.e 0 : Cn 2)) 0 = t := by simp [hpt0 θ, Cn.e]
          have h1 : (pt θ + t • (Cn.e 0 : Cn 2)) 1 = θ := by simp [hpt1 θ, Cn.e]
          dsimp only [F]
          rw [h0, h1]
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add (γ θ)
      have hcomp : HasDerivAt (fun t : ℂ => F (pt θ + t • Cn.e 0))
          (fderiv ℂ F (pt θ) (Cn.e 0)) 0 := by
        have hline : HasDerivAt (fun t : ℂ => pt θ + t • (Cn.e 0 : Cn 2)) (Cn.e 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Cn.e 0 : Cn 2)).const_add (pt θ)
        have hF0 : HasFDerivAt F (fderiv ℂ F (pt θ)) (pt θ + (0 : ℂ) • (Cn.e 0 : Cn 2)) := by
          simpa using (hF (pt θ)).hasFDerivAt
        exact hF0.comp_hasDerivAt 0 hline
      have hfd : fderiv ℂ F (pt θ) (Cn.e 0) = e := hcomp.unique hray
      have hdz : dzDir (Cn.e 0) ((cplx r) ∘ F) (pt θ) =
          dzDir (fderiv ℂ F (pt θ) (Cn.e 0)) (cplx r) (F (pt θ)) :=
        dzDir_comp_holomorphic (hcplx_r.differentiable (by simp) (F (pt θ))) (hF (pt θ)) (Cn.e 0)
      change dzDir (Cn.e 0) ((cplx r) ∘ F) (pt θ) = _
      rw [hdz, hfd, hF_pt, ← dAt_eq_dzDir]
    refine ⟨hg_σ, ?_⟩
    have hcplx_g : ContDiff ℝ ∞ (cplx g) :=
      Complex.ofRealCLM.contDiff.comp step1.1.contDiff
    have hdz0_smooth : ContDiff ℝ ∞ (dz 0 (cplx g)) :=
      contDiffOn_univ.mp (hcplx_g.contDiffOn.dz isOpen_univ 0)
    have hα_eq : α = (dz 0 (cplx g)) ∘ embedTheta :=
      funext fun v => (hg_σ (v 0)).symm
    rw [congrArg (dzbar 0) hα_eq]
    funext u
    rw [dzbar0_comp_embedTheta hdz0_smooth u]
    have hc2 : ContDiffAt ℝ 2 (cplx g) (embedTheta u) :=
      hcplx_g.contDiffAt.of_le (by simp)
    rw [← dz_dzbar_comm hc2 0 1]
    exact step3 (u 0)
  -- Step 5: α_e is a polynomial in (θ, θ̄) with ∂_{θ̄} α_e ≡ 0, hence a holomorphic polynomial.
  have step5 : ∃ Q : Poly (Fin 1),
      Q.IsHolomorphic ∧ ∀ θ : ℂ, dAt (cplx r) (γ θ) e = Poly.zeval Q (fun _ => θ) := by
    obtain ⟨Q, hQ_eval⟩ := exists_poly_dAt_curve hr_poly hγ_poly e
    have hQ_toFn : Poly.toFn Q = α := by
      funext u
      rw [Poly.toFn]
      have hj : (fun j : Fin 1 => u j) = (fun _ : Fin 1 => u 0) :=
        funext fun j => congrArg u (Subsingleton.elim j 0)
      rw [hj]
      exact (hQ_eval (u 0)).symm
    have hQ_hol : Q.IsHolomorphic := by
      rw [Poly.isHolomorphic_iff_dzbar_toFn]
      intro j
      rw [Subsingleton.elim j 0, hQ_toFn]
      exact step4.2
    exact ⟨Q, hQ_hol, hQ_eval⟩
  exact step5

end Catlin.C84.W3

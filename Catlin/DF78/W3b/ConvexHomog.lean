import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

namespace Catlin.DF78

private lemma contDiff_mvPolyEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq =>
    have heq : (fun x => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q :=
      funext fun x => map_add _ _ _
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun x => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i :=
      funext fun x => by simp
    rw [heq]
    exact hp.mul (contDiff_apply ℝ ℝ i)

private lemma eval_smul_of_isHomogeneous {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous k) (c : ℝ) (v : Fin d → ℝ) :
    MvPolynomial.eval (c • v) p = c ^ k * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i ∈ m.support, m i) = k := by
    have h := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  calc p.coeff m * ∏ i ∈ m.support, (c • v) i ^ m i
      = p.coeff m * ∏ i ∈ m.support, (c ^ m i * v i ^ m i) := by
        refine congrArg (p.coeff m * ·) (Finset.prod_congr rfl fun i _ => ?_)
        simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    _ = p.coeff m * ((∏ i ∈ m.support, c ^ m i) * ∏ i ∈ m.support, v i ^ m i) := by
        rw [Finset.prod_mul_distrib]
    _ = p.coeff m * (c ^ (∑ i ∈ m.support, m i) * ∏ i ∈ m.support, v i ^ m i) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = c ^ k * (p.coeff m * ∏ i ∈ m.support, v i ^ m i) := by
        rw [hdeg]; ring

private lemma convexOn_line_of_posSemidef_hess {d : ℕ} {P : (Fin d → ℝ) → ℝ}
    (hP_cd : ContDiff ℝ (⊤ : ℕ∞) P)
    (hHess : ∀ v : Fin d → ℝ,
      (Matrix.of fun a b : Fin d =>
        fderiv ℝ (fun w : Fin d → ℝ => fderiv ℝ P w (Pi.single b (1 : ℝ)))
          v (Pi.single a (1 : ℝ))).PosSemidef)
    (v u : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => P (v + t • u)) := by
  have hP_diff : Differentiable ℝ P := hP_cd.differentiable (by simp)
  have hDf_diff : Differentiable ℝ (fderiv ℝ P) :=
    (hP_cd.fderiv_right (m := 1) (by simp)).differentiable (by decide)
  let g : ℝ → ℝ := fun t => P (v + t • u)
  let g₁ : ℝ → ℝ := fun t => fderiv ℝ P (v + t • u) u
  let Hfn : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun w a b =>
    fderiv ℝ (fun y : Fin d → ℝ => fderiv ℝ P y (Pi.single b (1 : ℝ))) w (Pi.single a (1 : ℝ))
  let g₂ : ℝ → ℝ := fun t => ∑ b : Fin d, u b * ∑ a : Fin d, u a * Hfn (v + t • u) a b
  have hγ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => v + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add v
  have hg₁ : ∀ x : ℝ, HasDerivAt g (g₁ x) x := fun x =>
    (hP_diff (v + x • u)).hasFDerivAt.comp_hasDerivAt x (hγ x)
  have hu_decomp : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' u
  have hg₁_eq : g₁ = fun t => ∑ b : Fin d, u b * fderiv ℝ P (v + t • u) (Pi.single b (1 : ℝ)) := by
    ext t
    dsimp [g₁]
    rw [congrArg (fderiv ℝ P (v + t • u)) hu_decomp]
    simp [map_sum, map_smul, smul_eq_mul]
  have hφ_diff : ∀ (b : Fin d) (w : Fin d → ℝ),
      DifferentiableAt ℝ (fun y : Fin d → ℝ => fderiv ℝ P y (Pi.single b (1 : ℝ))) w :=
    fun b w => (hDf_diff w).clm_apply (differentiableAt_const _)
  have hg₂ : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := fun x => by
    rw [hg₁_eq]
    have hfun_eq :
        (∑ b : Fin d, fun t : ℝ => u b * fderiv ℝ P (v + t • u) (Pi.single b (1 : ℝ))) =
          fun t => ∑ b : Fin d, u b * fderiv ℝ P (v + t • u) (Pi.single b (1 : ℝ)) := by
      ext t
      simp [Finset.sum_apply]
    have hsum : HasDerivAt
        (fun t => ∑ b : Fin d, u b * fderiv ℝ P (v + t • u) (Pi.single b (1 : ℝ)))
        (∑ b : Fin d, u b *
          fderiv ℝ (fun y : Fin d → ℝ => fderiv ℝ P y (Pi.single b (1 : ℝ))) (v + x • u) u) x := by
      rw [← hfun_eq]
      refine HasDerivAt.sum fun b _ => ?_
      have hb := (hφ_diff b (v + x • u)).hasFDerivAt.comp_hasDerivAt x (hγ x)
      exact hb.const_mul (u b)
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (u b * ·) ?_
    rw [congrArg (fderiv ℝ (fun y : Fin d → ℝ => fderiv ℝ P y (Pi.single b (1 : ℝ))) (v + x • u)) hu_decomp]
    simp [map_sum, map_smul, smul_eq_mul, Hfn]
  have hg₂_nonneg : ∀ x : ℝ, 0 ≤ g₂ x := fun x => by
    have hpsd := (hHess (v + x • u)).dotProduct_mulVec_nonneg u
    have hquad : g₂ x = dotProduct (star u) (Matrix.mulVec (Matrix.of (Hfn (v + x • u))) u) := by
      dsimp [g₂, dotProduct, Matrix.mulVec]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp
      ring
    rw [hquad]
    exact hpsd
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr fun x => (hg₁ x).continuousAt).continuousOn
    (fun x _ => (hg₁ x).hasDerivWithinAt)
    (fun x _ => (hg₂ x).hasDerivWithinAt)
    (fun x _ => hg₂_nonneg x)

private lemma convexBoundedConst_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {C : ℝ} (hC : ∀ s : ℝ, f s ≤ C) (s₁ s₂ : ℝ) : f s₁ ≤ f s₂ := by
  by_contra! hlt
  have h21 : 0 < f s₁ - f s₂ := sub_pos.mpr hlt
  have hC2 : 0 < C - f s₂ := sub_pos.mpr (hlt.trans_le (hC s₁))
  have hle : f s₁ - f s₂ ≤ C - f s₂ := sub_le_sub_right (hC s₁) _
  set t : ℝ := (f s₁ - f s₂) / (2 * (C - f s₂))
  have ht_pos : 0 < t := div_pos h21 (mul_pos two_pos hC2)
  have ht_le : t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hC2) two_pos]
    linarith
  have ht1 : t < 1 := ht_le.trans_lt (by norm_num)
  set s : ℝ := s₂ + (s₁ - s₂) / t
  have hs : (1 - t) * s₂ + t * s = s₁ := by
    dsimp [s]
    field_simp [ht_pos.ne']
    ring
  have hconv := hf.2 (Set.mem_univ s₂) (Set.mem_univ s) (sub_nonneg.mpr ht1.le) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hs] at hconv
  have hbound : (1 - t) * f s₂ + t * f s ≤ (1 - t) * f s₂ + t * C :=
    add_le_add_right (mul_le_mul_of_nonneg_left (hC s) ht_pos.le) _
  have hdiff : f s₁ - f s₂ ≤ t * (C - f s₂) := by linarith
  have ht_mul : t * (C - f s₂) = (f s₁ - f s₂) / 2 := by
    dsimp [t]
    field_simp [hC2.ne']
  linarith

private lemma convexBoundedConst {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {C : ℝ} (hC : ∀ s : ℝ, f s ≤ C) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  le_antisymm (convexBoundedConst_le hf hC s₁ s₂) (convexBoundedConst_le hf hC s₂ s₁)

/-- [df78:aux:W3-convex] Nonnegativity, translation invariance, linear zero locus, and directional derivative characterizations for homogeneous polynomials with positive semidefinite Hessian. -/
theorem convexHomog {d k : ℕ} (hk : 2 ≤ k) {P : (Fin d → ℝ) → ℝ}
    (hP : ∃ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous k ∧
      ∀ v : Fin d → ℝ, P v = MvPolynomial.eval v p)
    (hHess : ∀ v : Fin d → ℝ,
      (Matrix.of fun a b : Fin d =>
        fderiv ℝ (fun w : Fin d → ℝ => fderiv ℝ P w (Pi.single b (1 : ℝ)))
          v (Pi.single a (1 : ℝ))).PosSemidef) :
    let K : Set (Fin d → ℝ) := {ξ | P ξ = 0}
    (∀ v : Fin d → ℝ, 0 ≤ P v) ∧
    (∀ (v : Fin d → ℝ), ∀ ξ ∈ K, P (v + ξ) = P v) ∧
    (∃ S : Submodule ℝ (Fin d → ℝ), (S : Set (Fin d → ℝ)) = K) ∧
    (∀ ξ ∈ K,
      (∀ v : Fin d → ℝ, fderiv ℝ P v ξ = 0) ∧
      (∀ v : Fin d → ℝ,
        (Matrix.of fun a b : Fin d =>
          fderiv ℝ (fun w : Fin d → ℝ => fderiv ℝ P w (Pi.single b (1 : ℝ)))
            v (Pi.single a (1 : ℝ))).mulVec ξ = 0)) ∧
    (∀ ζ : Fin d → ℝ, (∀ v : Fin d → ℝ, 0 ≤ fderiv ℝ P v ζ) → ζ ∈ K) ∧
    (∀ ζ : Fin d → ℝ, (∀ v : Fin d → ℝ, fderiv ℝ P v ζ = 0) → ζ ∈ K) := by
  intro K
  rcases hP with ⟨p, hp_hom, hp_eq⟩
  have hP_eq : P = fun v => MvPolynomial.eval v p := funext hp_eq
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P := by
    rw [hP_eq]
    exact contDiff_mvPolyEval p
  have hP_diff : Differentiable ℝ P := hP_cd.differentiable (by simp)
  have hDf_diff : Differentiable ℝ (fderiv ℝ P) :=
    (hP_cd.fderiv_right (m := 1) (by simp)).differentiable (by decide)
  have hP_homog : ∀ (c : ℝ) (v : Fin d → ℝ), P (c • v) = c ^ k * P v := fun c v => by
    rw [hp_eq (c • v), hp_eq v]
    exact eval_smul_of_isHomogeneous hp_hom c v
  have hP_zero : P 0 = 0 := by
    have h0 := hP_homog 0 0
    have hk_ne : k ≠ 0 := by omega
    simpa [zero_pow hk_ne] using h0
  have step1 : ConvexOn ℝ Set.univ P := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hc : P (x + b • (y - x)) ≤ a * P x + b * P y := by
      simpa using (convexOn_line_of_posSemidef_hess hP_cd hHess x (y - x)).2
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have harg : x + b • (y - x) = a • x + b • y := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hab * x i
    rwa [harg] at hc
  have step2 : ∀ v : Fin d → ℝ, 0 ≤ P v := by
    intro v
    have hline := convexOn_line_of_posSemidef_hess hP_cd hHess 0 v
    have h1 : HasDerivAt (fun t : ℝ => P (0 + t • v)) (fderiv ℝ P 0 v) 0 := by
      have hγ : HasDerivAt (fun t : ℝ => 0 + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add 0
      exact (hP_diff 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hfderiv_zero : fderiv ℝ P 0 v = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => P (0 + t • v)) 0 0 := by
        have heq : (fun t : ℝ => P (0 + t • v)) = fun t : ℝ => t ^ k * P v := by
          ext t
          simp [hP_homog t v]
        rw [heq]
        have hk1 : k - 1 ≠ 0 := by omega
        simpa [zero_pow hk1] using (hasDerivAt_pow k (0 : ℝ)).mul_const (P v)
      exact h1.unique h2
    have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one h1
    simp only [slope_def_field, zero_add, one_smul, zero_smul, hP_zero, sub_zero, div_one,
      hfderiv_zero] at hslope
    exact hslope
  have step3 : ∀ (v : Fin d → ℝ), ∀ ξ ∈ K, ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ σ : ℝ,
      P (v + σ • ξ) ≤ (θ⁻¹) ^ (k - 1) * P v := by
    intro v ξ hξ θ hθ σ
    have hξ0 : P ξ = 0 := hξ
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    have hθ1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
    have hdecomp : v + σ • ξ = θ • (θ⁻¹ • v) + (1 - θ) • ((σ * (1 - θ)⁻¹) • ξ) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hθ0, hθ1]
    have hconv := step1.2 (Set.mem_univ (θ⁻¹ • v)) (Set.mem_univ ((σ * (1 - θ)⁻¹) • ξ))
      hθ.1.le (sub_nonneg.mpr hθ.2.le) (by ring)
    rw [← hdecomp] at hconv
    simp only [smul_eq_mul, hP_homog] at hconv
    rw [hξ0, mul_zero, mul_zero, add_zero] at hconv
    have hpow : θ * ((θ⁻¹) ^ k * P v) = (θ⁻¹) ^ (k - 1) * P v := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      calc θ * ((θ⁻¹) ^ k * P v)
          = θ * ((θ⁻¹) ^ ((k - 1) + 1) * P v) := by rw [← hk_eq]
        _ = (θ * θ⁻¹) * (θ⁻¹) ^ (k - 1) * P v := by rw [pow_succ]; ring
        _ = (θ⁻¹) ^ (k - 1) * P v := by rw [mul_inv_cancel₀ hθ0, one_mul]
    exact hconv.trans_eq hpow
  have step4 : ∀ (v : Fin d → ℝ), ∀ ξ ∈ K, P (v + ξ) = P v := by
    intro v ξ hξ
    have hf_conv : ConvexOn ℝ Set.univ (fun σ : ℝ => P (v + σ • ξ)) :=
      convexOn_line_of_posSemidef_hess hP_cd hHess v ξ
    have hf_bdd : ∀ σ : ℝ, P (v + σ • ξ) ≤ ((1 / 2 : ℝ)⁻¹) ^ (k - 1) * P v := fun σ =>
      step3 v ξ hξ (1 / 2) ⟨by norm_num, by norm_num⟩ σ
    simpa using convexBoundedConst hf_conv hf_bdd 1 0
  have step5 : ∃ S : Submodule ℝ (Fin d → ℝ), (S : Set (Fin d → ℝ)) = K := by
    refine ⟨{
      carrier := K
      zero_mem' := hP_zero
      add_mem' := fun {ξ η} hξ hη => by
        change P (ξ + η) = 0
        rw [step4 ξ η hη, hξ]
      smul_mem' := fun c {ξ} hξ => by
        change P (c • ξ) = 0
        rw [hP_homog c ξ, show P ξ = 0 from hξ, mul_zero]
    }, rfl⟩
  have step6 : ∀ ξ ∈ K,
      (∀ v : Fin d → ℝ, fderiv ℝ P v ξ = 0) ∧
      (∀ v : Fin d → ℝ,
        (Matrix.of fun a b : Fin d =>
          fderiv ℝ (fun w : Fin d → ℝ => fderiv ℝ P w (Pi.single b (1 : ℝ)))
            v (Pi.single a (1 : ℝ))).mulVec ξ = 0) := by
    intro ξ hξ
    have hξ0 : P ξ = 0 := hξ
    have hderiv_zero : ∀ v : Fin d → ℝ, fderiv ℝ P v ξ = 0 := by
      intro v
      have hconst : (fun σ : ℝ => P (v + σ • ξ)) = fun _ => P v := by
        ext σ
        have hσξ : σ • ξ ∈ K := by
          change P (σ • ξ) = 0
          rw [hP_homog σ ξ, hξ0, mul_zero]
        exact step4 v (σ • ξ) hσξ
      have h1 : HasDerivAt (fun σ : ℝ => P (v + σ • ξ)) (fderiv ℝ P v ξ) 0 := by
        have hγ : HasDerivAt (fun σ : ℝ => v + σ • ξ) ξ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add v
        exact (hP_diff v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
      have h2 : HasDerivAt (fun σ : ℝ => P (v + σ • ξ)) 0 0 := by
        rw [hconst]
        exact hasDerivAt_const 0 (P v)
      exact h1.unique h2
    refine ⟨hderiv_zero, fun v => ?_⟩
    ext a
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    let φ : Fin d → (Fin d → ℝ) → ℝ := fun b w => fderiv ℝ P w (Pi.single b (1 : ℝ))
    have hφ_diff : ∀ b : Fin d, DifferentiableAt ℝ (φ b) v :=
      fun b => (hDf_diff v).clm_apply (differentiableAt_const _)
    have hξ_decomp : ξ = ∑ b : Fin d, ξ b • Pi.single b (1 : ℝ) := pi_eq_sum_univ' ξ
    have hsum_zero : (fun w : Fin d → ℝ => ∑ b : Fin d, ξ b • φ b w) = fun _ => (0 : ℝ) := by
      ext w
      have hlin : (∑ b : Fin d, ξ b • φ b w) = fderiv ℝ P w ξ := by
        rw [congrArg (fderiv ℝ P w) hξ_decomp]
        simp [φ, map_sum, map_smul]
      rw [hlin, hderiv_zero w]
    have hfun_eq : (∑ b : Fin d, fun w => ξ b • φ b w) = fun w => ∑ b : Fin d, ξ b • φ b w := by
      ext w
      simp [Finset.sum_apply]
    have hfderiv_sum :
        fderiv ℝ (fun w : Fin d → ℝ => ∑ b : Fin d, ξ b • φ b w) v =
          ∑ b : Fin d, ξ b • fderiv ℝ (φ b) v := by
      rw [← hfun_eq]
      exact (HasFDerivAt.sum fun b _ => (hφ_diff b).hasFDerivAt.const_smul (ξ b)).fderiv
    have hzero : (∑ b : Fin d, ξ b • fderiv ℝ (φ b) v) (Pi.single a (1 : ℝ)) = 0 := by
      rw [← hfderiv_sum, hsum_zero, (hasFDerivAt_const (0 : ℝ) v).fderiv]
      rfl
    simpa [φ, sum_apply, smul_apply, smul_eq_mul, mul_comm] using hzero
  have step7 : ∀ ζ : Fin d → ℝ, (∀ v : Fin d → ℝ, fderiv ℝ P v ζ = 0) → ζ ∈ K := by
    intro ζ hζ
    let g : ℝ → ℝ := fun σ => P (σ • ζ)
    have hg_deriv : ∀ σ : ℝ, HasDerivAt g (fderiv ℝ P (σ • ζ) ζ) σ := fun σ => by
      have hγ : HasDerivAt (fun t : ℝ => t • ζ) ζ σ := by
        simpa using (hasDerivAt_id σ).smul_const ζ
      exact (hP_diff (σ • ζ)).hasFDerivAt.comp_hasDerivAt σ hγ
    have hg_diff : Differentiable ℝ g := fun σ => (hg_deriv σ).differentiableAt
    have hg_deriv_zero : ∀ σ : ℝ, deriv g σ = 0 := fun σ => by
      rw [(hg_deriv σ).deriv, hζ (σ • ζ)]
    have h10 := is_const_of_deriv_eq_zero hg_diff hg_deriv_zero 1 0
    change P ζ = 0
    simpa [g, hP_zero] using h10
  have step8 : ∀ ζ : Fin d → ℝ, (∀ v : Fin d → ℝ, 0 ≤ fderiv ℝ P v ζ) → ζ ∈ K := by
    intro ζ hζ
    let g : ℝ → ℝ := fun σ => P (σ • ζ)
    have hg_deriv : ∀ σ : ℝ, HasDerivAt g (fderiv ℝ P (σ • ζ) ζ) σ := fun σ => by
      have hγ : HasDerivAt (fun t : ℝ => t • ζ) ζ σ := by
        simpa using (hasDerivAt_id σ).smul_const ζ
      exact (hP_diff (σ • ζ)).hasFDerivAt.comp_hasDerivAt σ hγ
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg (fun σ => (hg_deriv σ).differentiableAt) fun σ => by
        rw [(hg_deriv σ).deriv]
        exact hζ (σ • ζ)
    change P ζ = 0
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hneg1 : g (-1) = P ζ := by
        dsimp [g]
        rw [hP_homog (-1) ζ, hk_even.neg_one_pow, one_mul]
      have h0 : g 0 = 0 := by simp [g, hP_zero]
      have h1 : g 1 = P ζ := by simp [g]
      have hle : P ζ ≤ 0 := hneg1 ▸ h0 ▸ hg_mono (by norm_num : (-1 : ℝ) ≤ 0)
      have hge : 0 ≤ P ζ := h0 ▸ h1 ▸ hg_mono (by norm_num : (0 : ℝ) ≤ 1)
      exact le_antisymm hle hge
    · have hneg : P (-ζ) = -P ζ := by
        calc P (-ζ) = P ((-1 : ℝ) • ζ) := by simp
          _ = (-1 : ℝ) ^ k * P ζ := hP_homog (-1) ζ
          _ = -P ζ := by rw [hk_odd.neg_one_pow]; ring
      have h1 : 0 ≤ P ζ := step2 ζ
      have h2 : 0 ≤ -P ζ := hneg ▸ step2 (-ζ)
      linarith
  exact ⟨step2, step4, step5, step6, step8, step7⟩

end Catlin.DF78

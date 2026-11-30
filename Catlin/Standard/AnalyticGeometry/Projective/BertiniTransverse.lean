import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim

/-!
# Catlin.Standard.AnalyticGeometry.Projective.BertiniTransverse

Proof of `found:projective-generic` part (b) (Bertini–Kleiman generic transverse finite smooth
intersection for pure `(n - m)`-dimensional projective algebraic sets, Mumford Ch. 5 §A, Harris
Lect. 18) via the singular locus disjointness bound from `IncidenceVariety`, `ProjectiveElimination`,
and Sard's theorem (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) on
`Grassmannian.graphChart`.

Supporting infrastructure for `pf-p10-proj-coreB` and `rm-projectiveGeneric_core_b`.
Does not import `GenericDisjoint`.

## Main declarations

* `isCompact_univ_projCn`, `bertini_case_m_eq_n`, `bertini_case_m_eq_one`.
* `projectiveGeneric_core_b_std` (target of `pf-p10-proj-coreB` / `rm-projectiveGeneric_core_b`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.AnalyticGeometry.Projective.AlgSmoothDimBridge
open Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety
open Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim
open Catlin.Standard.Calculus

namespace Catlin.Standard.AnalyticGeometry.Projective.BertiniTransverse

private lemma mem_projOfSet_gr_iff {m n : ℕ} (S : Gr m n) (y : ProjCn n) :
    y ∈ projOfSet (S : Set (Cn n)) ↔ y.rep ∈ S.subspace := by
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  exact mem_projOfSet_of_cone hcone y

/-! ### Private Helpers: Compactness, Continuity of `ProjCn.mk`, and Isolation -/

private lemma cn_eq_sum_smul_e {n : ℕ} (v : Cn n) :
    v = ∑ j : Fin n, v j • (Cn.e j : Cn n) := by
  apply Cn.ext
  intro k
  simp [Cn.e]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

private lemma differentiableAt_cn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : E → Fin m → ℂ} {x : E} (hf : ∀ j, DifferentiableAt ℂ (fun y => f y j) x) :
    DifferentiableAt ℂ (fun y => Cn.mk (f y)) x := by
  have heq : (fun y => Cn.mk (f y)) = fun y => ∑ j : Fin m, (f y j) • (Cn.e j : Cn m) := by
    ext y i
    simp [Finset.sum_apply, Cn.e, Pi.single_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ => (hf j).smul_const (Cn.e j : Cn m)

private lemma starProjection_span_singleton_unit {n : ℕ} {u : Cn n} (hu : ‖u‖ = 1) :
    (Submodule.span ℂ ({u} : Set (Cn n))).starProjection =
      ContinuousLinearMap.smulRightL ℂ (Cn n) (Cn n) (innerSL ℂ u) u := by
  refine ContinuousLinearMap.ext fun w => ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Submodule.span ℂ ({u} : Set (Cn n))) ?_ ?_
  · exact Submodule.mem_span_singleton.mpr ⟨inner ℂ u w, rfl⟩
  · intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    change inner ℂ (w - inner ℂ u w • u) (c • u) = 0
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu]
    simp [inner_conj_symm]

private lemma continuous_projCn_mk_of_continuous_ne_zero {X : Type*} [TopologicalSpace X] {n : ℕ}
    {g : X → Cn n} (hg : Continuous g) (hne : ∀ x, g x ≠ 0) :
    Continuous (fun x => ProjCn.mk (g x) (hne x)) := by
  rw [continuous_induced_rng]
  let u : X → Cn n := fun x => ((‖g x‖ : ℂ)⁻¹) • g x
  have hnorm_ne : ∀ x, (‖g x‖ : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))
  have hu_cont : Continuous u :=
    ((Complex.continuous_ofReal.comp hg.norm).inv₀ hnorm_ne).smul hg
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))
  have hu_ne : ∀ x, u x ≠ 0 := fun x h0 => by
    have := hu_norm x
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hsub_eq : ∀ x, (ProjCn.mk (g x) (hne x)).submodule =
      Submodule.span ℂ ({u x} : Set (Cn n)) := fun x => by
    have hmk : ProjCn.mk (u x) (hu_ne x) = ProjCn.mk (g x) (hne x) := by
      rw [ProjCn.mem_submodule_iff]
      have hgx : g x ∈ (ProjCn.mk (g x) (hne x)).submodule :=
        (ProjCn.mem_submodule_iff (hne x)).mp rfl
      exact Submodule.smul_mem _ _ hgx
    rw [← hmk]
    change Projectivization.submodule (Projectivization.mk ℂ (u x) (hu_ne x)) = _
    rw [Projectivization.submodule_mk]
  have hfun : ((fun y : ProjCn n => subspaceProj y.submodule) ∘
      fun x => ProjCn.mk (g x) (hne x)) =
      fun x => ContinuousLinearMap.smulRightL ℂ (Cn n) (Cn n) (innerSL ℂ (u x)) (u x) := by
    funext x
    change (ProjCn.mk (g x) (hne x)).submodule.starProjection = _
    rw [hsub_eq x, starProjection_span_singleton_unit (hu_norm x)]
  rw [hfun]
  exact ((ContinuousLinearMap.smulRightL ℂ (Cn n) (Cn n)).continuous.comp
    ((innerSL ℂ).continuous.comp hu_cont)).clm_apply hu_cont

private lemma continuous_subspaceProj_projCn {n : ℕ} :
    Continuous (fun y : ProjCn n => subspaceProj y.submodule) :=
  continuous_induced_dom

/-! ### Compactness and boundary dimension cases -/

theorem isCompact_univ_projCn (n : ℕ) : IsCompact (Set.univ : Set (ProjCn n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : (Set.univ : Set (ProjCn 0)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun y _ => y.rep_nonzero (Cn.ext fun i => Fin.elim0 i)
    rw [hemp]
    exact isCompact_empty
  · have hsp : IsCompact (Metric.sphere (0 : Cn n) 1) := isCompact_sphere (0 : Cn n) 1
    have : CompactSpace (Metric.sphere (0 : Cn n) 1) := isCompact_iff_compactSpace.mp hsp
    have hne : ∀ v : Metric.sphere (0 : Cn n) 1, (v : Cn n) ≠ 0 := fun v h0 => by
      have hv := v.2
      simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv
      exact zero_ne_one hv
    let φ : Metric.sphere (0 : Cn n) 1 → ProjCn n := fun v => ProjCn.mk (v : Cn n) (hne v)
    have hφ_cont : Continuous φ :=
      continuous_projCn_mk_of_continuous_ne_zero continuous_subtype_val hne
    have hrange : Set.range φ = Set.univ := by
      ext y
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      have hynorm : ‖y.rep‖ ≠ 0 := norm_ne_zero_iff.mpr y.rep_nonzero
      let v : Cn n := ((‖y.rep‖ : ℂ)⁻¹) • y.rep
      have hv_sp : v ∈ Metric.sphere (0 : Cn n) 1 := by
        simp only [v, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact inv_mul_cancel₀ hynorm
      refine ⟨⟨v, hv_sp⟩, ?_⟩
      dsimp only [φ]
      rw [ProjCn.mem_submodule_iff]
      have hrep : y.rep ∈ y.submodule := (ProjCn.mem_submodule_iff y.rep_nonzero).mp y.mk_rep
      exact Submodule.smul_mem _ _ hrep
    rw [← hrange]
    exact isCompact_range hφ_cont

private lemma finite_of_closed_isolated_cone {n : ℕ} {T : Set (ProjCn n)} (hT_cl : IsClosed T)
    (hiso : ∀ y₀ ∈ T, ∃ (k : Fin n) (ε : ℝ), y₀.rep k ≠ 0 ∧ 0 < ε ∧
      ∀ w : Cn n, w ∈ Metric.ball y₀.rep ε → w k = y₀.rep k → w ∈ affineCone T → w = y₀.rep) :
    T.Finite := by
  classical
  have hT_comp : IsCompact T := (isCompact_univ_projCn n).of_isClosed_subset hT_cl (Set.subset_univ _)
  have hopen_iso : ∀ y₀ ∈ T, ∃ U : Set (ProjCn n), IsOpen U ∧ y₀ ∈ U ∧ T ∩ U ⊆ {y₀} := by
    intro y₀ hy₀
    obtain ⟨k, ε, hk0, hε, hball⟩ := hiso y₀ hy₀
    let g : ProjCn n → Cn n := fun y => subspaceProj y.submodule y₀.rep
    have hg_cont : Continuous g :=
      (ContinuousLinearMap.apply ℂ (Cn n) y₀.rep).continuous.comp continuous_subspaceProj_projCn
    have hg_y₀ : g y₀ = y₀.rep :=
      Submodule.starProjection_eq_self_iff.mpr ((ProjCn.mem_submodule_iff y₀.rep_nonzero).mp y₀.mk_rep)
    let ratio : ProjCn n → Cn n := fun y => (y₀.rep k / g y k) • g y
    have hratio_cont : ContinuousAt ratio y₀ := by
      have hgk_cont : ContinuousAt (fun y => g y k) y₀ :=
        (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).continuous.continuousAt.comp hg_cont.continuousAt
      have hgk_ne : g y₀ k ≠ 0 := by rwa [hg_y₀]
      exact ((continuousAt_const.div hgk_cont hgk_ne).smul hg_cont.continuousAt)
    have hratio_y₀ : ratio y₀ = y₀.rep := by
      simp only [ratio, hg_y₀, div_self hk0, one_smul]
    let U₁ : Set (ProjCn n) := {y | g y k ≠ 0}
    let U₂ : Set (ProjCn n) := ratio ⁻¹' Metric.ball y₀.rep ε
    have hU₁_open : IsOpen U₁ :=
      isClosed_singleton.isOpen_compl.preimage
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).continuous.comp hg_cont)
    have hU₁_mem : y₀ ∈ U₁ := by change g y₀ k ≠ 0; rwa [hg_y₀]
    have hU₂_nhds : U₂ ∈ 𝓝 y₀ := hratio_cont.preimage_mem_nhds (by
      rw [hratio_y₀]; exact Metric.ball_mem_nhds y₀.rep hε)
    obtain ⟨U₃, hU₃_sub, hU₃_open, hy₀_U₃⟩ := mem_nhds_iff.mp hU₂_nhds
    refine ⟨U₁ ∩ U₃, hU₁_open.inter hU₃_open, ⟨hU₁_mem, hy₀_U₃⟩, fun y ⟨hyT, hyU₁, hyU₃⟩ => ?_⟩
    have hgy_ne : g y ≠ 0 := fun h0 => hyU₁ (by simp [h0])
    have hw_ne : ratio y ≠ 0 := smul_ne_zero (div_ne_zero hk0 hyU₁) hgy_ne
    have hgy_sub : g y ∈ y.submodule := Submodule.starProjection_apply_mem y.submodule y₀.rep
    have hw_sub : ratio y ∈ y.submodule := Submodule.smul_mem _ _ hgy_sub
    have hw_mk : ProjCn.mk (ratio y) hw_ne = y := (ProjCn.mem_submodule_iff hw_ne).mpr hw_sub
    have hw_cone : ratio y ∈ affineCone T := ⟨hw_ne, hw_mk.symm ▸ hyT⟩
    have hw_k : ratio y k = y₀.rep k := by
      simp only [ratio, PiLp.smul_apply, smul_eq_mul]
      exact div_mul_cancel₀ (y₀.rep k) hyU₁
    have hw_ball : ratio y ∈ Metric.ball y₀.rep ε := hU₃_sub hyU₃
    have hw_eq : ratio y = y₀.rep := hball (ratio y) hw_ball hw_k hw_cone
    rw [← hw_mk]
    simp_rw [hw_eq]
    exact y₀.mk_rep
  let U : ∀ y₀ : ProjCn n, Set (ProjCn n) := fun y₀ =>
    if h : y₀ ∈ T then (hopen_iso y₀ h).choose else ∅
  have hU_open : ∀ y₀, IsOpen (U y₀) := fun y₀ => by
    by_cases h : y₀ ∈ T
    · simp only [U, h, ↓reduceDIte]; exact (hopen_iso y₀ h).choose_spec.1
    · simp only [U, h, ↓reduceDIte]; exact isOpen_empty
  have hT_cov : T ⊆ ⋃ y₀ ∈ T, U y₀ := fun y₀ hy₀ =>
    Set.mem_iUnion₂.mpr ⟨y₀, hy₀, by simp only [U, hy₀, ↓reduceDIte]; exact (hopen_iso y₀ hy₀).choose_spec.2.1⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    hT_comp.elim_finite_subcover_image (fun y₀ _ => hU_open y₀) hT_cov
  refine Set.Finite.subset ht_fin fun y hyT => ?_
  obtain ⟨y₀, hy₀t, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyT)
  have hy₀T : y₀ ∈ T := ht_sub hy₀t
  simp only [U, hy₀T, ↓reduceDIte] at hyU
  have heq : y = y₀ := (hopen_iso y₀ hy₀T).choose_spec.2.2 ⟨hyT, hyU⟩
  exact heq ▸ hy₀t

/-! ### Private Helpers: Polynomial Derivatives and Cone Geometry -/

private lemma fderiv_mvPolynomial_e {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z : Cn n) (j : Fin n) :
    fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z (Cn.e j) =
      MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (MvPolynomial.C a)) = fun _ => a := by
      funext w; simp
    rw [hc, fderiv_const_apply, MvPolynomial.pderiv_C]
    simp
  | add p q hp hq =>
    have ha : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (p + q)) =
        fun w => MvPolynomial.eval (fun i => w i) p + MvPolynomial.eval (fun i => w i) q := by
      funext w; simp
    have hdp : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z :=
      (Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn p).differentiableAt
    have hdq : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) q) z :=
      (Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn q).differentiableAt
    rw [ha, fderiv_fun_add hdp hdq]
    simp [hp, hq]
  | mul_X q k hq =>
    have hm : (fun w : Cn n => MvPolynomial.eval (fun i => w i) (q * MvPolynomial.X k)) =
        fun w => MvPolynomial.eval (fun i => w i) q * w k := by
      funext w; simp
    have hdq : DifferentiableAt ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) q) z :=
      (Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn q).differentiableAt
    have hdk : DifferentiableAt ℂ (fun w : Cn n => w k) z :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt
    have hfk : fderiv ℂ (fun w : Cn n => w k) z = (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) :=
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).fderiv
    rw [hm, fderiv_fun_mul hdq hdk]
    simp only [add_apply, smul_apply, hq, hfk,
      MvPolynomial.pderiv_mul, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_X, Pi.single_apply]
    rw [show (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) (Cn.e j) = (Cn.e j) k from rfl, Cn.e_apply]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj]; ring

private lemma fderiv_mvPolynomial_apply {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (z v : Cn n) :
    fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) p) z v =
      ∑ j : Fin n, MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv j p) * v j := by
  conv_lhs => rw [cn_eq_sum_smul_e v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, fderiv_mvPolynomial_e, smul_eq_mul, mul_comm]

private lemma fderiv_mvPolynomial_mk_apply {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (z v : Cn n) (a : Fin s) :
    (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s => MvPolynomial.eval (fun j => w j) (f b)) z v) a =
      fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) z v := by
  let F : Cn n → Cn s := fun w => Cn.mk fun b : Fin s => MvPolynomial.eval (fun j => w j) (f b)
  have hF_diff : DifferentiableAt ℂ F z :=
    differentiableAt_cn_mk fun b =>
      (Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn (f b)).differentiableAt
  have hcomp : HasFDerivAt (fun w : Cn n => (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ) (F w))
      ((EuclideanSpace.proj a : Cn s →L[ℂ] ℂ).comp (fderiv ℂ F z)) z :=
    (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ).hasFDerivAt.comp z hF_diff.hasFDerivAt
  have heq : (fun w : Cn n => (EuclideanSpace.proj a : Cn s →L[ℂ] ℂ) (F w)) =
      fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a) := rfl
  rw [heq] at hcomp
  exact (congrArg (fun L : Cn n →L[ℂ] ℂ => L v) hcomp.fderiv).symm

private lemma eq_empty_of_isProjectiveAlgebraicSet_projDimWithBot_lt_zero {n : ℕ}
    {W : Set (ProjCn n)} (hW : IsProjectiveAlgebraicSet W)
    (hdim : projDimWithBot W < (0 : WithBot ℕ)) : W = ∅ := by
  by_contra hne
  obtain ⟨y, hyW⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hcoord : ∃ k : Fin n, y.rep k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact y.rep_nonzero (Cn.ext hall)
  obtain ⟨k, hk⟩ := hcoord
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval fun j => Polynomial.C (y.rep j) * Polynomial.X
  have hφ_surj : Function.Surjective φ := fun p => by
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1),
      MvPolynomial.C (p.coeff i) * (MvPolynomial.C (y.rep k)⁻¹ * MvPolynomial.X k) ^ i, ?_⟩
    have hXk : φ (MvPolynomial.C (y.rep k)⁻¹) * φ (MvPolynomial.X k) = Polynomial.X := by
      simp only [φ, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X]
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk, Polynomial.C_1, one_mul]
    simp only [map_sum, map_mul, map_pow]
    simp_rw [hXk]
    simp only [φ, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      (Polynomial.as_sum_range' p _ (Nat.lt_succ_self _)).symm
  have hcone_le : coneVanishingIdeal W ≤ RingHom.ker φ.toRingHom := by
    intro f hf
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    apply Polynomial.funext
    intro c
    rw [Polynomial.eval_zero]
    have hev : (φ f).eval c = MvPolynomial.eval (fun j => (c • y.rep) j) f := by
      change (Polynomial.aeval c) (φ f) = MvPolynomial.eval (fun j => c * y.rep j) f
      rw [← AlgHom.comp_apply]
      have hcomp : (Polynomial.aeval c).comp φ = MvPolynomial.aeval (fun j => c * y.rep j) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_X]
        rw [mul_comm]
      rw [hcomp, MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    rw [hev]
    have hmem_cone : c • y.rep ∈ insert (0 : Cn n) (affineCone W) := by
      by_cases hc : c = 0
      · subst hc; left; simp
      · right; exact (affineCone_smul_iff W hc y.rep).mpr ⟨y.rep_nonzero, by simpa using hyW⟩
    exact hf (fun j => (c • y.rep) j) hmem_cone
  let Q : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker φ.toRingHom
  have hQ_prime : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hcone_le
  have : P.IsPrime := hP.1.1
  have hQ_dim_ge : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Q) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ_surj)]
    let P₀ : Ideal ℂ[X] := ⊥
    let P₁ : Ideal ℂ[X] := Ideal.span {Polynomial.X}
    have hP₁_prime : P₁.IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    have hlt : (⟨P₀, inferInstance⟩ : PrimeSpectrum ℂ[X]) < ⟨P₁, hP₁_prime⟩ := by
      refine lt_of_le_of_ne bot_le fun hEq => ?_
      have hP_eq : P₁ = P₀ := (congrArg PrimeSpectrum.asIdeal hEq).symm
      have hX : Polynomial.X ∈ P₀ := hP_eq ▸ Ideal.subset_span (Set.mem_singleton Polynomial.X)
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
    let L : LTSeries (PrimeSpectrum ℂ[X]) :=
      { length := 1
        toFun := ![⟨P₀, inferInstance⟩, ⟨P₁, hP₁_prime⟩]
        step := fun i => by fin_cases i; exact hlt }
    exact Order.LTSeries.length_le_krullDim L
  have hP_dim_ge : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P) :=
    hQ_dim_ge.trans (Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (Ideal.quotientMap Q (RingHom.id _) (fun x hx => hPQ hx)))
      (RingHom.strictMono_comap_of_surjective (Ideal.quotientMap_surjective Function.surjective_id)))
  obtain ⟨dP, hdP, _⟩ := dim_eq_trdeg_of_fg_domain (A := MvPolynomial (Fin n) ℂ ⧸ P)
  have hdP_ge : 1 ≤ dP := by
    have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ (dP : WithBot ℕ∞) := hP_dim_ge.trans_eq hdP
    exact_mod_cast h1
  have h0_le : (0 : WithBot ℕ) ≤ projDimWithBot W := by
    rw [projDimWithBot_eq_algebraic_dim hW]
    refine le_trans (WithBot.coe_le_coe.mpr (Nat.zero_le (dP - 1))) ?_
    refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨P, hP, dP, hdP_ge, hdP, rfl⟩
    rintro _ ⟨P', hP', d', _, hd', rfl⟩
    have : P'.IsPrime := hP'.1.1
    have hle : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P') ≤
        ringKrullDim (MvPolynomial (Fin n) ℂ) :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk P'))
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
    rw [hd', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field ℂ, Nat.card_fin, zero_add] at hle
    have hdn : d' ≤ n := by exact_mod_cast hle
    exact_mod_cast (by omega : d' - 1 ≤ n)
  exact not_lt_of_ge h0_le hdim

private lemma submodule_le_ker_fderiv_of_mem {n s : ℕ} {Y : Set (ProjCn n)} {y : ProjCn n}
    (hy : y ∈ Y) {f : Fin s → MvPolynomial (Fin n) ℂ}
    (htan : Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
      LinearMap.ker (fderiv ℂ (fun z : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap) :
    y.submodule ≤ LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap := by
  let yP : Projectivization ℂ (Cn n) := y
  change Projectivization.submodule yP ≤ _
  rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem, ← htan]
  refine Submodule.subset_span ?_
  refine ⟨fun t : ℂ => (1 + t) • y.rep, by fun_prop, by simp, ?_, ?_⟩
  · have hcont : ContinuousAt (fun t : ℂ => (1 + t)) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hne : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 := hcont.eventually_ne (by simp)
    refine hne.mono fun t ht => (affineCone_smul_iff Y ht y.rep).mpr ⟨y.rep_nonzero, by simpa using hy⟩
  · have h1 : HasDerivAt (fun t : ℂ => y.rep + t • y.rep) y.rep 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y.rep).const_add y.rep
    have heq : (fun t : ℂ => (1 + t) • y.rep) = fun t : ℂ => y.rep + t • y.rep := by
      funext t; rw [add_smul, one_smul]
    rw [heq]
    exact h1.deriv

private lemma ker_fderiv_mvPoly_smul_eq {n s : ℕ} {f : Fin s → MvPolynomial (Fin n) ℂ}
    {d : Fin s → ℕ} (hhom : ∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a)
    {c : ℂ} (hc : c ≠ 0) (z : Cn n) :
    LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) (c • z)).toLinearMap =
    LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap := by
  have hev_eq : ∀ (a : Fin s) (v : Cn n),
      fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) (c • z) v =
        c ^ (d a - 1) * fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) z v := by
    intro a v
    have hhom_a := (hhom a).1
    have hd_a := (hhom a).2
    have hdiff : Differentiable ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) :=
      Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn (f a)
    let sc : Cn n →L[ℂ] Cn n := c • ContinuousLinearMap.id ℂ (Cn n)
    have hcomp1 : HasFDerivAt
        (fun w : Cn n => MvPolynomial.eval (fun j => (c • w) j) (f a))
        ((fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) (c • z)).comp sc) z :=
      (hdiff (c • z)).hasFDerivAt.comp z sc.hasFDerivAt
    have hfun : (fun w : Cn n => MvPolynomial.eval (fun j => (c • w) j) (f a)) =
        fun w : Cn n => c ^ (d a) * MvPolynomial.eval (fun j => w j) (f a) := by
      funext w; exact isHomogeneous_eval_smul hhom_a c w
    have hcomp2 : HasFDerivAt
        (fun w : Cn n => MvPolynomial.eval (fun j => (c • w) j) (f a))
        (c ^ (d a) • fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun j => w j) (f a)) z) z := by
      rw [hfun]
      exact (hdiff z).hasFDerivAt.const_smul (c ^ (d a))
    have hfd := congrArg (fun L : Cn n →L[ℂ] ℂ => L v) (hcomp1.unique hcomp2)
    simp only [ContinuousLinearMap.comp_apply, sc, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hfd
    have hpow : c ^ (d a) = c * c ^ (d a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_a, pow_add, pow_one, mul_comm]
    rw [hpow, mul_assoc] at hfd
    exact mul_left_cancel₀ hc hfd
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor <;> intro hv <;> apply Cn.ext <;> intro a
  · have ha := congrArg (fun u : Cn s => u a) hv
    rw [fderiv_mvPolynomial_mk_apply, hev_eq a v] at ha
    rw [fderiv_mvPolynomial_mk_apply]
    exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hc)
  · have ha := congrArg (fun u : Cn s => u a) hv
    rw [fderiv_mvPolynomial_mk_apply] at ha
    simp only [fderiv_mvPolynomial_mk_apply, hev_eq a v, ha, PiLp.zero_apply, mul_zero]

private lemma projTangentSpace_inf_eq_bot_of_finrank_lt_two {n m : ℕ}
    {Y : Set (ProjCn n)} (S : Gr m n) {y : ProjCn n}
    (hyS : y ∈ projOfSet (S : Set (Cn n)))
    {A : Submodule ℂ (Cn n)} (hyA : y.submodule ≤ A)
    (hTY : projTangentSpace Y y = Submodule.map y.submodule.mkQ A)
    (hfin : Module.finrank ℂ ↥(S.subspace ⊓ A) < 2) :
    projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
  have hy_sub_S : y.submodule ≤ S.subspace := by
    have hy_rep : y.rep ∈ S.subspace := (mem_projOfSet_gr_iff S y).mp hyS
    let yP : Projectivization ℂ (Cn n) := y
    change Projectivization.submodule yP ≤ S.subspace
    rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    exact hy_rep
  have hy_fin : Module.finrank ℂ y.submodule = 1 := by
    let yP : Projectivization ℂ (Cn n) := y
    change Module.finrank ℂ (Projectivization.submodule yP) = 1
    rw [Projectivization.submodule_eq]
    exact finrank_span_singleton yP.rep_nonzero
  have hle_inf : y.submodule ≤ S.subspace ⊓ A := le_inf hy_sub_S hyA
  have hfin_ge : 1 ≤ Module.finrank ℂ ↥(S.subspace ⊓ A) := by
    rw [← hy_fin]
    exact Submodule.finrank_mono hle_inf
  have hinf_eq : S.subspace ⊓ A = y.submodule :=
    (Submodule.eq_of_le_of_finrank_eq hle_inf (by omega)).symm
  rw [hTY, projTangentSpace_projOfSet_gr S hyS, eq_bot_iff]
  rintro w ⟨⟨a, ha, rfl⟩, ⟨b, hb, hmk⟩⟩
  have hsub_mem : a - b ∈ y.submodule := by
    rw [← Submodule.ker_mkQ y.submodule, LinearMap.mem_ker, map_sub, hmk, sub_self]
  have ha_S : a ∈ S.subspace := by
    have := S.subspace.add_mem (hy_sub_S hsub_mem) hb
    simpa [sub_add_cancel] using this
  have ha_inf : a ∈ S.subspace ⊓ A := ⟨ha_S, ha⟩
  rw [hinf_eq] at ha_inf
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ha_inf

/-! ### Private Helpers: Cone Slicing and Transverse Isolation -/

private noncomputable def dropCoordCLM {n : ℕ} (k : Fin n) : Cn n →L[ℂ] Cn (n - 1) :=
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Cn.mk (fun i : Fin (n - 1) => z (e.symm ((e k).succAbove i)))
      map_add' := fun _ _ => Cn.ext fun _ => by simp
      map_smul' := fun _ _ => Cn.ext fun _ => by simp }

private noncomputable def insertZeroCLM {n : ℕ} (k : Fin n) : Cn (n - 1) →L[ℂ] Cn n :=
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  LinearMap.toContinuousLinearMap
    { toFun := insertCoord k 0
      map_add' := fun _ _ => by
        apply Cn.ext; intro j
        simp only [insertCoord, PiLp.add_apply, Cn.mk_apply]
        rcases eq_or_ne (e j) (e k) with hjk | hne
        · have hj : j = k := e.injective hjk; subst hj; simp
        · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
          have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
              (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
          rw [heq]; simp
      map_smul' := fun _ _ => by
        apply Cn.ext; intro j
        simp only [insertCoord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Cn.mk_apply]
        rcases eq_or_ne (e j) (e k) with hjk | hne
        · have hj : j = k := e.injective hjk; subst hj; simp
        · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
          have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
              (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
          rw [heq]; simp }

private noncomputable def coord1InvCLM : ℂ →L[ℂ] Cn 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => Cn.mk (fun _ => c)
      map_add' := fun _ _ => Cn.ext fun _ => by simp
      map_smul' := fun _ _ => Cn.ext fun _ => by simp }

private lemma insertCoord_eq_smul_add {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) :
    insertCoord k c z' = c • (Cn.e k : Cn n) + insertZeroCLM k z' := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext; intro j
  simp only [insertCoord, insertZeroCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cn.mk_apply]
  rcases eq_or_ne (e j) (e k) with hjk | hne
  · have hj : j = k := e.injective hjk; subst hj; simp [Cn.e]
  · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
    have hjk_ne : j ≠ k := fun h => hne (by rw [h])
    have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
        (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
    rw [heq]; simp [Cn.e, hjk_ne]

private lemma dropCoordCLM_insertCoord {n : ℕ} (k : Fin n) (c : ℂ) (z' : Cn (n - 1)) :
    dropCoordCLM k (insertCoord k c z') = z' := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext; intro i
  simp only [dropCoordCLM, insertCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Cn.mk_apply]
  change Fin.insertNth (α := fun _ => ℂ) (e k) c (fun r => z' r)
    (e (e.symm ((e k).succAbove i))) = z' i
  rw [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]

private lemma insertCoord_dropCoordCLM {n : ℕ} (k : Fin n) (z : Cn n) :
    insertCoord k (z k) (dropCoordCLM k z) = z := by
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by have := Fin.pos k; omega)
  apply Cn.ext; intro j
  simp only [dropCoordCLM, insertCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Cn.mk_apply]
  rcases eq_or_ne (e j) (e k) with hjk | hne
  · have hj : j = k := e.injective hjk; subst hj; simp
  · obtain ⟨i, hij⟩ := Fin.exists_succAbove_eq hne
    have heq : (finCongr (by have := Fin.pos k; omega) j : Fin (n - 1 + 1)) =
        (finCongr (by have := Fin.pos k; omega) k).succAbove i := hij.symm
    rw [heq, Fin.insertNth_apply_succAbove]
    have hj_eq : j = e.symm ((e k).succAbove i) := by rw [hij, Equiv.symm_apply_apply]
    rw [hj_eq]

private lemma insertCoord_one_ne_zero {n : ℕ} (k : Fin n) (z' : Cn (n - 1)) :
    insertCoord k 1 z' ≠ 0 := by
  intro h0
  have hk := congrArg (fun w : Cn n => w k) h0
  simp [insertCoord, Fin.insertNth_apply_same] at hk

private lemma insertCoord_one_apply_same {n : ℕ} (k : Fin n) (z' : Cn (n - 1)) :
    insertCoord k 1 z' k = 1 := by
  simp [insertCoord, Fin.insertNth_apply_same]

private lemma slice_isComplexManifoldAt_of_cone {n r : ℕ} (k : Fin n) (z₀' : Cn (n - 1))
    {X : Set (Cn n)} (hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    (hman : IsComplexManifoldAt (r + 1) X (insertCoord k 1 z₀')) :
    IsComplexManifoldAt r {z' : Cn (n - 1) | insertCoord k 1 z' ∈ X} z₀' := by
  classical
  let p : Cn n := insertCoord k 1 z₀'
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft⟩ := hman
  have hp_mem : p ∈ φ '' O := himg.symm ▸ ⟨hpX, hpW⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := hp_mem
  have hψp : ψ p = u₀ := by rw [← hu₀_eq]; exact hleft u₀ hu₀O
  let pk : Cn n →L[ℂ] ℂ := EuclideanSpace.proj k
  let h_k : Cn (r + 1) → ℂ := pk ∘ φ
  have hh_k : DifferentiableOn ℂ h_k O := pk.differentiable.comp_differentiableOn hφ
  have hh_k_at : DifferentiableAt ℂ h_k u₀ := hh_k.differentiableAt (hOo.mem_nhds hu₀O)
  let L : Cn (r + 1) →L[ℂ] ℂ := fderiv ℂ h_k u₀
  have hL_ne : L ≠ 0 := by
    have hγ_cont : ContinuousAt (fun c : ℂ => c • p) 1 :=
      (continuous_id.smul continuous_const).continuousAt
    have hW_nhd : ∀ᶠ c : ℂ in 𝓝 1, c • p ∈ W :=
      hγ_cont.eventually (by simpa using hWo.mem_nhds hpW)
    have h_ev : (fun c : ℂ => h_k (ψ (c • p))) =ᶠ[𝓝 1] id := by
      filter_upwards [hW_nhd, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with c hcW hc0
      have hcpX : c • p ∈ X := hcone c hc0 p hpX
      have hcp_img : c • p ∈ φ '' O := himg.symm ▸ ⟨hcpX, hcW⟩
      obtain ⟨u, huO, hu_eq⟩ := hcp_img
      have hψφ : ψ (c • p) = u := by rw [← hu_eq]; exact hleft u huO
      have hφψ : φ (ψ (c • p)) = c • p := by rw [hψφ, hu_eq]
      dsimp only [h_k, Function.comp_apply, id_eq]
      change (φ (ψ (c • p))) k = c
      rw [hφψ]
      simp [p, insertCoord, Fin.insertNth_apply_same]
    have hψ_at : DifferentiableAt ℂ ψ ((1 : ℂ) • p) := by
      rw [one_smul]; exact hψ.differentiableAt (hWo.mem_nhds hpW)
    have hγ_at : DifferentiableAt ℂ (fun c : ℂ => c • p) (1 : ℂ) :=
      differentiableAt_id.smul_const p
    have hψγ_at : DifferentiableAt ℂ (fun c : ℂ => ψ (c • p)) (1 : ℂ) :=
      DifferentiableAt.comp (1 : ℂ) hψ_at hγ_at
    have hh_k_at' : HasFDerivAt h_k L (ψ ((1 : ℂ) • p)) := by
      rw [one_smul, hψp]; exact hh_k_at.hasFDerivAt
    have hf1 : HasFDerivAt (fun c : ℂ => h_k (ψ (c • p)))
        (L.comp (fderiv ℂ (fun c : ℂ => ψ (c • p)) (1 : ℂ))) (1 : ℂ) :=
      hh_k_at'.comp (1 : ℂ) hψγ_at.hasFDerivAt
    have hf2 : HasFDerivAt (fun c : ℂ => h_k (ψ (c • p))) (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) :=
      (hasFDerivAt_id (1 : ℂ)).congr_of_eventuallyEq h_ev
    have heq := hf1.unique hf2
    have hval := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hval
    intro hL0; rw [hL0] at hval; simp at hval
  have hex_j₀ : ∃ j₀ : Fin (r + 1), L (Cn.e j₀) ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hL_ne; apply ContinuousLinearMap.ext; intro v
    rw [cn_eq_sum_smul_e v, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hnone j, smul_zero]
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let E₁ : Cn 1 →L[ℂ] Cn (r + 1) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 1)) (Cn.e j₀)
  let E : Cn 1 × Cn r →L[ℂ] Cn (r + 1) :=
    (E₁.comp (ContinuousLinearMap.fst ℂ (Cn 1) (Cn r))) +
      ((insertZeroCLM j₀).comp (ContinuousLinearMap.snd ℂ (Cn 1) (Cn r)))
  have hE_eq : ∀ (t : Cn 1) (u' : Cn r), E (t, u') = insertCoord j₀ (t 0) u' := fun t u' => by
    change (t 0) • (Cn.e j₀ : Cn (r + 1)) + insertZeroCLM j₀ u' = insertCoord j₀ (t 0) u'
    exact (insertCoord_eq_smul_add j₀ (t 0) u').symm
  let t₀ : Cn 1 := coord1InvCLM (u₀ j₀)
  let u₀' : Cn r := dropCoordCLM j₀ u₀
  have hEu₀ : E (t₀, u₀') = u₀ := by
    rw [hE_eq]
    have ht₀0 : t₀ 0 = u₀ j₀ := by simp [t₀, coord1InvCLM]
    rw [ht₀0]
    exact insertCoord_dropCoordCLM j₀ u₀
  let Ω : Set (Cn 1 × Cn r) := E ⁻¹' O
  have hΩ_open : IsOpen Ω := hOo.preimage E.continuous
  have h0_mem : (t₀, u₀') ∈ Ω := by change E (t₀, u₀') ∈ O; rwa [hEu₀]
  let F : Cn 1 × Cn r → Cn 1 := fun q => coord1InvCLM (h_k (E q) - 1)
  have hF_diff : DifferentiableOn ℂ F Ω :=
    coord1InvCLM.differentiable.comp_differentiableOn
      ((hh_k.comp E.differentiable.differentiableOn (fun _ hq => hq)).sub_const 1)
  have hku₀ : h_k u₀ = 1 := by
    dsimp only [h_k, Function.comp_apply]
    change (φ u₀) k = 1
    rw [hu₀_eq]
    simp [p, insertCoord, Fin.insertNth_apply_same]
  have hF0 : F (t₀, u₀') = 0 := by dsimp only [F]; rw [hEu₀, hku₀, sub_self, map_zero]
  have hfderiv_F : fderiv ℂ (fun t => F (t, u₀')) t₀ = coord1InvCLM.comp (L.comp E₁) := by
    have h_eu_eq : (fun t : Cn 1 => E (t, u₀')) = fun t => E₁ t + insertZeroCLM j₀ u₀' := by
      ext t i; simp [E]
    have h1 : HasFDerivAt (fun t : Cn 1 => E (t, u₀')) E₁ t₀ := by
      rw [h_eu_eq]; exact E₁.hasFDerivAt.add_const (insertZeroCLM j₀ u₀')
    have hh_k_E : HasFDerivAt h_k L (E (t₀, u₀')) := by rw [hEu₀]; exact hh_k_at.hasFDerivAt
    have h2 : HasFDerivAt (fun t : Cn 1 => h_k (E (t, u₀')) - 1) (L.comp E₁) t₀ :=
      (hh_k_E.comp t₀ h1).sub_const 1
    exact (coord1InvCLM.hasFDerivAt.comp t₀ h2).fderiv
  have hBij : Function.Bijective (fderiv ℂ (fun t => F (t, u₀')) t₀) := by
    rw [hfderiv_F]
    constructor
    · intro t₁ t₂ ht
      have h0 := congrArg (fun w : Cn 1 => w 0) ht
      simp only [ContinuousLinearMap.comp_apply, E₁, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, map_smul, smul_eq_mul, coord1InvCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply] at h0
      exact Cn.ext fun i => by rw [Fin.fin_one_eq_zero i, mul_right_cancel₀ hj₀ h0]
    · intro w
      refine ⟨coord1InvCLM (w 0 / L (Cn.e j₀)), Cn.ext fun i => ?_⟩
      rw [Fin.fin_one_eq_zero i]
      simp only [ContinuousLinearMap.comp_apply, E₁, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, map_smul, smul_eq_mul, coord1InvCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Cn.mk_apply]
      exact div_mul_cancel₀ (w 0) hj₀
  obtain ⟨ε, σ, t_star, _, hσ, hsub, ht_diff, _, ht_maps, _, ht_iff, _⟩ :=
    Catlin.Standard.Holomorphic.holomorphic_implicit_function_cn hΩ_open h0_mem hF_diff hF0 hBij
  let O' : Set (Cn r) := Metric.ball u₀' σ
  let W_u : Set (Cn (r + 1)) :=
    {u | coord1InvCLM (u j₀) ∈ Metric.ball t₀ ε ∧ dropCoordCLM j₀ u ∈ O'}
  have hW_u_open : IsOpen W_u :=
    (Metric.isOpen_ball.preimage (coord1InvCLM.continuous.comp (EuclideanSpace.proj j₀).continuous)).inter
      (Metric.isOpen_ball.preimage (dropCoordCLM j₀).continuous)
  let W_n : Set (Cn n) := W ∩ ψ ⁻¹' W_u
  have hW_n_open : IsOpen W_n := hψ.continuousOn.isOpen_inter_preimage hWo hW_u_open
  let inc : Cn (n - 1) → Cn n := fun z' => insertCoord k 1 z'
  have hinc_eq : inc = fun z' => (Cn.e k : Cn n) + insertZeroCLM k z' := by
    ext z' j
    have h := insertCoord_eq_smul_add k 1 z'
    rw [one_smul] at h
    exact congrArg (fun w : Cn n => w j) h
  have hinc_cont : Continuous inc := by
    rw [hinc_eq]; exact continuous_const.add (insertZeroCLM k).continuous
  have hinc_diff : Differentiable ℂ inc := by
    rw [hinc_eq]; exact (differentiable_const _).add (insertZeroCLM k).differentiable
  let W' : Set (Cn (n - 1)) := inc ⁻¹' W_n
  have hW'_open : IsOpen W' := hW_n_open.preimage hinc_cont
  have hz₀'W' : z₀' ∈ W' := by
    refine ⟨hpW, ?_, ?_⟩
    · change coord1InvCLM (ψ p j₀) ∈ Metric.ball t₀ ε
      rw [hψp]; exact Metric.mem_ball_self (by positivity)
    · change dropCoordCLM j₀ (ψ p) ∈ O'
      rw [hψp]; exact Metric.mem_ball_self hσ
  let φ' : Cn r → Cn (n - 1) := fun u' => dropCoordCLM k (φ (E (t_star u', u')))
  let ψ' : Cn (n - 1) → Cn r := fun z' => dropCoordCLM j₀ (ψ (inc z'))
  have hφ'_diff : DifferentiableOn ℂ φ' O' := by
    have hE_diff : DifferentiableOn ℂ (fun u' => E (t_star u', u')) O' :=
      E.differentiable.comp_differentiableOn (ht_diff.prodMk differentiableOn_id)
    have hE_maps : Set.MapsTo (fun u' => E (t_star u', u')) O' O := fun u' hu' =>
      hsub (Set.mk_mem_prod (ht_maps hu') hu')
    exact (dropCoordCLM k).differentiable.comp_differentiableOn (hφ.comp hE_diff hE_maps)
  have hψ'_diff : DifferentiableOn ℂ ψ' W' :=
    (dropCoordCLM j₀).differentiable.comp_differentiableOn
      (hψ.comp hinc_diff.differentiableOn (fun _ hz' => hz'.1))
  have hφ_inc : ∀ u' ∈ O', inc (φ' u') = φ (E (t_star u', u')) := fun u' hu' => by
    have hF_zero : F (t_star u', u') = 0 := (ht_iff u' hu' (t_star u') (ht_maps hu')).mpr rfl
    have hk_eq : h_k (E (t_star u', u')) = 1 := by
      have h0 := congrArg (fun w : Cn 1 => w 0) hF_zero
      simp only [F, coord1InvCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Cn.mk_apply, PiLp.zero_apply] at h0
      exact sub_eq_zero.mp h0
    dsimp only [inc, φ']
    have h1 := insertCoord_dropCoordCLM k (φ (E (t_star u', u')))
    change insertCoord k 1 (dropCoordCLM k (φ (E (t_star u', u')))) = φ (E (t_star u', u'))
    conv_lhs => rw [← hk_eq]
    exact h1
  refine ⟨hpX, W', O', φ', ψ', hW'_open, hz₀'W', Metric.isOpen_ball, hφ'_diff, hψ'_diff, ?_, ?_⟩
  · ext z'
    constructor
    · rintro ⟨u', hu', rfl⟩
      have hE_memO : E (t_star u', u') ∈ O := hsub (Set.mk_mem_prod (ht_maps hu') hu')
      have hφ_XW : φ (E (t_star u', u')) ∈ X ∩ W := himg ▸ ⟨E (t_star u', u'), hE_memO, rfl⟩
      have hinc_eq' := hφ_inc u' hu'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change inc (φ' u') ∈ X; rw [hinc_eq']; exact hφ_XW.1
      · rw [hinc_eq']; exact hφ_XW.2
      · rw [hinc_eq', hleft _ hE_memO]
        have hE_coord : (E (t_star u', u')) j₀ = (t_star u') 0 := by
          rw [hE_eq]; simp [insertCoord, Fin.insertNth_apply_same]
        have hc_eq : coord1InvCLM ((t_star u') 0) = t_star u' :=
          Cn.ext fun i => by rw [Fin.fin_one_eq_zero i]; simp [coord1InvCLM]
        rw [hE_coord, hc_eq]; exact ht_maps hu'
      · rw [hinc_eq', hleft _ hE_memO, hE_eq, dropCoordCLM_insertCoord]; exact hu'
    · rintro ⟨hz'X, hz'W, hz't, hz'u⟩
      have hinc_mem : inc z' ∈ X ∩ W := ⟨hz'X, hz'W⟩
      rw [← himg] at hinc_mem
      obtain ⟨u, huO, hu_eq⟩ := hinc_mem
      have hψ_eq : ψ (inc z') = u := by rw [← hu_eq]; exact hleft u huO
      rw [hψ_eq] at hz't hz'u
      let t : Cn 1 := coord1InvCLM (u j₀)
      let u' : Cn r := dropCoordCLM j₀ u
      have hE_tu' : E (t, u') = u := by
        rw [hE_eq]
        have ht0 : t 0 = u j₀ := by simp [t, coord1InvCLM]
        rw [ht0]; exact insertCoord_dropCoordCLM j₀ u
      have hku : h_k u = 1 := by
        dsimp only [h_k, Function.comp_apply]; change (φ u) k = 1; rw [hu_eq]
        simp [inc, insertCoord, Fin.insertNth_apply_same]
      have hF_tu' : F (t, u') = 0 := by
        dsimp only [F]; rw [hE_tu', hku, sub_self, map_zero]
      have ht_eq : t = t_star u' := (ht_iff u' hz'u t hz't).mp hF_tu'
      refine ⟨u', hz'u, ?_⟩
      dsimp only [φ']
      rw [← ht_eq, hE_tu', hu_eq]
      exact dropCoordCLM_insertCoord k 1 z'
  · intro u' hu'
    have hE_memO : E (t_star u', u') ∈ O := hsub (Set.mk_mem_prod (ht_maps hu') hu')
    dsimp only [ψ']
    rw [hφ_inc u' hu', hleft _ hE_memO, hE_eq, dropCoordCLM_insertCoord]

private lemma isolated_in_proj_inter_of_transverse {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)}
    {S : Gr m n} {y₀ : ProjCn n} (hy₀S : y₀ ∈ projOfSet (S : Set (Cn n))) (hy₀Y : y₀ ∈ Y)
    {s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ)
    (hfin_ker : Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep).toLinearMap) =
      n - m + 1)
    (idx : Fin (m - 1) → Fin s)
    (hsurj : Function.Surjective (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun r : Fin (m - 1) => MvPolynomial.eval (fun j => z j) (f (idx r))) y₀.rep))
    (hcut : {z : Cn n | ∀ r : Fin (m - 1), MvPolynomial.eval (fun j => z j) (f (idx r)) = 0} =ᶠ[𝓝 y₀.rep]
      affineCone Y)
    (htrans : S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep).toLinearMap =
      y₀.submodule) :
    ∃ (k : Fin n) (ε : ℝ), y₀.rep k ≠ 0 ∧ 0 < ε ∧
      ∀ w : Cn n, w ∈ Metric.ball y₀.rep ε → w k = y₀.rep k →
        w ∈ affineCone (projOfSet (S : Set (Cn n)) ∩ Y) → w = y₀.rep := by
  classical
  have hcoord : ∃ k : Fin n, y₀.rep k ≠ 0 := by
    by_contra hall; push Not at hall; exact y₀.rep_nonzero (Cn.ext hall)
  obtain ⟨k, hk0⟩ := hcoord
  obtain ⟨ℓ, hS_eq⟩ := AnalyticGerms.submodule_eq_iInf_ker_linear S.subspace S.finrank_eq
  let Df := (fderiv ℂ (fun z : Cn n =>
    Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep).toLinearMap
  let Didx := (fderiv ℂ (fun z : Cn n =>
    Cn.mk fun r : Fin (m - 1) => MvPolynomial.eval (fun j => z j) (f (idx r))) y₀.rep).toLinearMap
  have hker_le : LinearMap.ker Df ≤ LinearMap.ker Didx := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply Cn.ext; intro r
    have h1 := congrArg (fun u : Cn s => u (idx r)) hv
    change (fderiv ℂ (fun z : Cn n => Cn.mk fun a => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep v)
      (idx r) = 0 at h1
    rw [fderiv_mvPolynomial_mk_apply] at h1
    change (fderiv ℂ (fun z : Cn n => Cn.mk fun r' => MvPolynomial.eval (fun j => z j) (f (idx r')))
      y₀.rep v) r = 0
    rwa [fderiv_mvPolynomial_mk_apply]
  have hfin_Didx : Module.finrank ℂ (LinearMap.ker Didx) = n - m + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Didx
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at hrn
    omega
  have hker_eq : LinearMap.ker Didx = LinearMap.ker Df :=
    (Submodule.eq_of_le_of_finrank_eq hker_le (by rw [hfin_ker, hfin_Didx])).symm
  let e_split : (Fin (m - 1) ⊕ (Fin (n - m) ⊕ Fin 1)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let G_coord : Fin n → Cn n → ℂ := fun t z =>
    match e_split.symm t with
    | Sum.inl r => MvPolynomial.eval (fun j => z j) (f (idx r))
    | Sum.inr (Sum.inl j) => ℓ j z
    | Sum.inr (Sum.inr _) => z k - y₀.rep k
  let G_cn : Cn n → Cn n := fun z => Cn.mk fun t => G_coord t z
  have hG_coord_diff : ∀ t : Fin n, Differentiable ℂ (G_coord t) := fun t => by
    dsimp only [G_coord]
    cases e_split.symm t with
    | inl r => exact Catlin.Standard.Holomorphic.differentiable_mvPolynomial_cn (f (idx r))
    | inr s =>
      cases s with
      | inl j => exact (ℓ j).toContinuousLinearMap.differentiable
      | inr _ => exact (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.sub (differentiable_const _)
  have hG_cn_diff : Differentiable ℂ G_cn := fun z =>
    differentiableAt_cn_mk fun t => hG_coord_diff t z
  have hG_cn_coord : ∀ (z v : Cn n) (t : Fin n),
      (fderiv ℂ G_cn z v) t = fderiv ℂ (G_coord t) z v := fun z v t => by
    have hcomp : HasFDerivAt (fun w : Cn n => (EuclideanSpace.proj t : Cn n →L[ℂ] ℂ) (G_cn w))
        ((EuclideanSpace.proj t : Cn n →L[ℂ] ℂ).comp (fderiv ℂ G_cn z)) z :=
      (EuclideanSpace.proj t : Cn n →L[ℂ] ℂ).hasFDerivAt.comp z (hG_cn_diff z).hasFDerivAt
    have heq : (fun w : Cn n => (EuclideanSpace.proj t : Cn n →L[ℂ] ℂ) (G_cn w)) = G_coord t := rfl
    rw [heq] at hcomp
    exact (congrArg (fun L : Cn n →L[ℂ] ℂ => L v) hcomp.fderiv).symm
  have hy₀_cone : y₀.rep ∈ affineCone Y := ⟨y₀.rep_nonzero, by simpa using hy₀Y⟩
  have hy₀_cut : ∀ r : Fin (m - 1), MvPolynomial.eval (fun j => y₀.rep j) (f (idx r)) = 0 :=
    (hcut.self_of_nhds).mpr hy₀_cone
  have hy₀_S : y₀.rep ∈ S.subspace := (mem_projOfSet_gr_iff S y₀).mp hy₀S
  have hy₀_ℓ : ∀ j : Fin (n - m), ℓ j y₀.rep = 0 := by
    have hmem : y₀.rep ∈ (S.subspace : Set (Cn n)) := hy₀_S
    rw [hS_eq] at hmem
    exact hmem
  have hG_cn0 : G_cn y₀.rep = 0 := by
    apply Cn.ext
    intro t
    change G_coord t y₀.rep = 0
    dsimp only [G_coord]
    cases e_split.symm t with
    | inl r => exact hy₀_cut r
    | inr s =>
      cases s with
      | inl j => exact hy₀_ℓ j
      | inr _ => exact sub_self _
  have hG_inj : Function.Injective (fderiv ℂ G_cn y₀.rep) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_coord : ∀ t : Fin n, fderiv ℂ (G_coord t) y₀.rep v = 0 := fun t => by
      rw [← hG_cn_coord, hv, PiLp.zero_apply]
    have hv₁ : fderiv ℂ (fun z : Cn n => Cn.mk fun r : Fin (m - 1) =>
        MvPolynomial.eval (fun j => z j) (f (idx r))) y₀.rep v = 0 := by
      apply Cn.ext; intro r
      rw [fderiv_mvPolynomial_mk_apply]
      have htr := hv_coord (e_split (Sum.inl r))
      have heq_fn : G_coord (e_split (Sum.inl r)) =
          fun z : Cn n => MvPolynomial.eval (fun j => z j) (f (idx r)) := by
        funext z; simp [G_coord]
      rwa [heq_fn] at htr
    have hv_Df : v ∈ LinearMap.ker Df := by
      rw [← hker_eq]; exact hv₁
    have hv_S : v ∈ S.subspace := by
      change v ∈ (S.subspace : Set (Cn n))
      rw [hS_eq]
      intro j
      have htj := hv_coord (e_split (Sum.inr (Sum.inl j)))
      have heq_fn : G_coord (e_split (Sum.inr (Sum.inl j))) =
          fun z : Cn n => (ℓ j).toContinuousLinearMap z := by
        funext z; simp [G_coord]
      rw [heq_fn, ContinuousLinearMap.fderiv] at htj
      exact htj
    have hv_k : v k = 0 := by
      have htk := hv_coord (e_split (Sum.inr (Sum.inr 0)))
      have heq_fn : G_coord (e_split (Sum.inr (Sum.inr 0))) =
          fun z : Cn n => (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) z - y₀.rep k := by
        funext z; simp [G_coord]
      have h3 : HasFDerivAt (G_coord (e_split (Sum.inr (Sum.inr 0))))
          (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) y₀.rep := by
        rw [heq_fn]; exact (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).hasFDerivAt.sub_const (y₀.rep k)
      rw [h3.fderiv] at htk
      exact htk
    have hv_sub : v ∈ y₀.submodule := htrans ▸ ⟨hv_S, hv_Df⟩
    let yP : Projectivization ℂ (Cn n) := y₀
    have hvP : v ∈ Projectivization.submodule yP := hv_sub
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hvP
    obtain ⟨c, hc⟩ := hvP
    have hv_eq : v = c • y₀.rep := hc.symm
    rw [hv_eq] at hv_k ⊢
    have hck : c * y₀.rep k = 0 := by simpa [PiLp.smul_apply, smul_eq_mul] using hv_k
    have hc0 : c = 0 := (mul_eq_zero.mp hck).resolve_right hk0
    simp [hc0]
  have hG_bij : Function.Bijective (fderiv ℂ G_cn y₀.rep) :=
    ⟨hG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℂ G_cn y₀.rep).toLinearMap)).mp hG_inj⟩
  let F_ift : Cn n × Cn 0 → Cn n := fun p => G_cn p.1
  have hF_ift_diff : DifferentiableOn ℂ F_ift Set.univ :=
    (hG_cn_diff.comp differentiable_fst).differentiableOn
  have hF_ift_bij : Function.Bijective (fderiv ℂ (fun t => F_ift (t, (0 : Cn 0))) y₀.rep) :=
    hG_bij
  obtain ⟨ε₁, σ₁, t_star, hε₁, hσ₁, _, _, _, _, ht_zero, ht_iff, _⟩ :=
    Catlin.Standard.Holomorphic.holomorphic_implicit_function_cn isOpen_univ
      (Set.mem_univ (y₀.rep, (0 : Cn 0))) hF_ift_diff hG_cn0 hF_ift_bij
  obtain ⟨V_cut, hV_cut_mem, hV_cut_eq⟩ := Filter.eventually_iff_exists_mem.mp hcut
  obtain ⟨ε₂, hε₂, hball_V⟩ := Metric.mem_nhds_iff.mp hV_cut_mem
  refine ⟨k, min ε₁ ε₂, hk0, lt_min hε₁ hε₂, fun w hw_ball hw_k hw_cone => ?_⟩
  have hw_ball₁ : w ∈ Metric.ball y₀.rep ε₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hw_ball
  have hw_ball₂ : w ∈ Metric.ball y₀.rep ε₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hw_ball
  have hw_V : w ∈ V_cut := hball_V hw_ball₂
  obtain ⟨hw_ne, hw_SY⟩ := hw_cone
  have hw_Y : w ∈ affineCone Y := ⟨hw_ne, (by simpa using hw_SY.2 : ProjCn.mk w hw_ne ∈ Y)⟩
  have hw_S : w ∈ S.subspace := by
    have hcone_S : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
      fun c _ z hz => S.subspace.smul_mem c hz
    have hmem : w ∈ affineCone (projOfSet (S : Set (Cn n))) :=
      ⟨hw_ne, (by simpa using hw_SY.1 : ProjCn.mk w hw_ne ∈ projOfSet (S : Set (Cn n)))⟩
    rw [affineCone_projOfSet_of_cone hcone_S] at hmem
    exact hmem.1
  have hw_cut : ∀ r : Fin (m - 1), MvPolynomial.eval (fun j => w j) (f (idx r)) = 0 :=
    (hV_cut_eq w hw_V).mpr hw_Y
  have hw_ℓ : ∀ j : Fin (n - m), ℓ j w = 0 := by
    change w ∈ (S.subspace : Set (Cn n)) at hw_S
    rw [hS_eq] at hw_S
    exact hw_S
  have hw_G : G_cn w = 0 := by
    apply Cn.ext; intro t
    change G_coord t w = 0
    dsimp only [G_coord]
    cases e_split.symm t with
    | inl r => exact hw_cut r
    | inr s =>
      cases s with
      | inl j => exact hw_ℓ j
      | inr _ => exact sub_eq_zero.mpr hw_k
  have hw_F : F_ift (w, (0 : Cn 0)) = 0 := hw_G
  have hw_eq := (ht_iff 0 (Metric.mem_ball_self hσ₁) w hw_ball₁).mp hw_F
  exact hw_eq.trans ht_zero

/-! ### Boundary dimension cases -/

theorem bertini_case_m_eq_n {n : ℕ} (hn1 : 1 ≤ n)
    {Y : Set (ProjCn n)} (hY : IsPureProjAlgebraicSet 0 Y) (S : Gr n n) :
    (projOfSet (S : Set (Cn n)) ∩ Y).Finite ∧
      ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
        projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
  classical
  have hS_top : S.subspace = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [S.finrank_eq]; simp [Cn])
  obtain ⟨Y_sing, hY_sing_alg, hY_sing_dim, hgen_all, hreg⟩ := exists_singularLocus_of_pure hY
  have hY_sing_empty : Y_sing = ∅ :=
    eq_empty_of_isProjectiveAlgebraicSet_projDimWithBot_lt_zero hY_sing_alg hY_sing_dim
  have hpt : ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
      projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
    intro y ⟨_, hyY⟩
    have hy_nsing : y ∉ Y_sing := by rw [hY_sing_empty]; exact Set.notMem_empty y
    obtain ⟨hsmooth, _, ⟨P, ⟨hP, hyP⟩, _⟩, hP_data⟩ := hreg y hyY hy_nsing
    obtain ⟨s, f, d, hhom, hspan⟩ := hgen_all P hP
    obtain ⟨_, htan, hfin_ker, _, _, _⟩ := hP_data P hP hyP f d (fun a => (hhom a).1) hspan
    refine ⟨hsmooth, ?_⟩
    have hy_sub_ker := submodule_le_ker_fderiv_of_mem hyY htan
    have hy_fin : Module.finrank ℂ y.submodule = 1 := by
      let yP : Projectivization ℂ (Cn n) := y
      change Module.finrank ℂ (Projectivization.submodule yP) = 1
      rw [Projectivization.submodule_eq]
      exact finrank_span_singleton yP.rep_nonzero
    have hker_eq : LinearMap.ker (fderiv ℂ (fun z : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap =
        y.submodule :=
      (Submodule.eq_of_le_of_finrank_eq hy_sub_ker (by rw [hy_fin, hfin_ker, zero_add])).symm
    have hTY_bot : projTangentSpace Y y = ⊥ := by
      unfold projTangentSpace
      rw [htan, hker_eq]
      simp
    rw [hTY_bot, bot_inf_eq]
  refine ⟨?_, hpt⟩
  refine finite_of_closed_isolated_cone ((isProjectiveAlgebraicSet_projOfSet_gr S).inter hY.1).isClosed ?_
  intro y₀ ⟨hy₀S, hy₀Y⟩
  have hy₀_nsing : y₀ ∉ Y_sing := by rw [hY_sing_empty]; exact Set.notMem_empty y₀
  obtain ⟨_, _, ⟨P, ⟨hP, hy₀P⟩, _⟩, hP_data⟩ := hreg y₀ hy₀Y hy₀_nsing
  obtain ⟨s, f, d, hhom, hspan⟩ := hgen_all P hP
  obtain ⟨_, htan, hfin_ker, idx, hsurj, hcut⟩ := hP_data P hP hy₀P f d (fun a => (hhom a).1) hspan
  have hy₀_sub_ker := submodule_le_ker_fderiv_of_mem hy₀Y htan
  have hy₀_fin : Module.finrank ℂ y₀.submodule = 1 := by
    let yP : Projectivization ℂ (Cn n) := y₀
    change Module.finrank ℂ (Projectivization.submodule yP) = 1
    rw [Projectivization.submodule_eq]
    exact finrank_span_singleton yP.rep_nonzero
  have hker_eq : LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep).toLinearMap =
      y₀.submodule :=
    (Submodule.eq_of_le_of_finrank_eq hy₀_sub_ker (by rw [hy₀_fin, hfin_ker, zero_add])).symm
  have htrans : S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun z : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y₀.rep).toLinearMap =
      y₀.submodule := by
    rw [hS_top, top_inf_eq, hker_eq]
  exact isolated_in_proj_inter_of_transverse hn1 le_rfl hy₀S hy₀Y f
    (by simpa [Nat.sub_self, zero_add] using hfin_ker) idx hsurj hcut htrans

theorem bertini_case_m_eq_one {n : ℕ} (hn1 : 1 ≤ n)
    {Y : Set (ProjCn n)} (hY : IsPureProjAlgebraicSet (n - 1) Y) (S : Gr 1 n) :
    (projOfSet (S : Set (Cn n)) ∩ Y).Finite ∧
      ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
        projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
  obtain ⟨hY_alg, hY_ne, _⟩ := isPureProjAlgebraicSet_iff_minimalPrimes_dim.mp hY
  have hcone_dim : (SetGerm.ofSet (insert (0 : Cn n) (affineCone Y)) : SetGerm0 n).dimWithBot =
      ((n - 1 + 1 : ℕ) : WithBot ℕ) := hY.2.1.2
  rw [dimWithBot_insert_zero_affineCone hY_ne] at hcone_dim
  have hY_dim : projDimWithBot Y = ((n - 1 : ℕ) : WithBot ℕ) := by
    have h1 : projDimWithBot Y + 1 = ((n - 1 : ℕ) : WithBot ℕ) + 1 :=
      hcone_dim.trans (by rw [Nat.cast_add, Nat.cast_one])
    refine le_antisymm (le_of_not_gt fun hgt => ?_) (le_of_not_gt fun hlt => ?_)
    · exact (WithBot.add_lt_add_right (by simp : (1 : WithBot ℕ) ≠ ⊥) hgt).ne' h1
    · exact (WithBot.add_lt_add_right (by simp : (1 : WithBot ℕ) ≠ ⊥) hlt).ne h1
  have hY_univ : Y = Set.univ :=
    eq_univ_of_isProjectiveAlgebraicSet_projDimWithBot_eq_pred hn1 hY_alg hY_dim
  have hpos : 0 < Module.finrank ℂ S.subspace := by rw [S.finrank_eq]; exact Nat.zero_lt_one
  obtain ⟨⟨v₀, hv₀S⟩, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv₀ : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hS_span : S.subspace = Submodule.span ℂ ({v₀} : Set (Cn n)) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv₀S
    · rw [finrank_span_singleton hv₀, S.finrank_eq]
  have hS_sing : projOfSet (S : Set (Cn n)) = {ProjCn.mk v₀ hv₀} := by
    ext y
    rw [mem_projOfSet_gr_iff]
    change y.rep ∈ S.subspace ↔ y = ProjCn.mk v₀ hv₀
    rw [hS_span]
    constructor
    · intro hy
      symm
      rw [ProjCn.mem_submodule_iff]
      let yP : Projectivization ℂ (Cn n) := y
      change v₀ ∈ Projectivization.submodule yP
      rw [Projectivization.submodule_eq]
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, hc⟩ := hy
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact y.rep_nonzero hc.symm
      refine Submodule.mem_span_singleton.mpr ⟨c⁻¹, ?_⟩
      change c⁻¹ • y.rep = v₀
      rw [← hc, inv_smul_smul₀ hc0]
    · rintro rfl
      let pP : ProjCn n := ProjCn.mk v₀ hv₀
      have hspan_eq : Projectivization.submodule pP = Submodule.span ℂ ({v₀} : Set (Cn n)) :=
        Projectivization.submodule_mk v₀ hv₀
      exact hspan_eq ▸ (ProjCn.mem_submodule_iff pP.rep_nonzero).mp pP.mk_rep
  refine ⟨?_, ?_⟩
  · rw [hS_sing, hY_univ, Set.inter_univ]
    exact Set.finite_singleton _
  · intro y ⟨hyS, _⟩
    have htop : projOfSet ((Gr.top n : Gr n n) : Set (Cn n)) = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => ⟨z.rep, z.rep_nonzero, trivial, z.mk_rep⟩⟩
    have hsmooth : IsProjSmoothPoint Y y := by
      rw [hY_univ, ← htop]
      exact isProjSmoothPoint_projOfSet_gr hn1 (Gr.top n) (htop ▸ Set.mem_univ y)
    refine ⟨hsmooth, ?_⟩
    rw [projTangentSpace_projOfSet_gr_one S hyS, inf_bot_eq]

/-! ### Private Helpers: Zariski Closedness of Non-Transverse Locus -/

private lemma span_cols_eq_top_of_rows_linearIndependent {m n : ℕ}
    (u : Fin m → Cn n) (hu : LinearIndependent ℂ u) :
    Submodule.span ℂ (Set.range fun k : Fin n => fun i : Fin m => u i k) = ⊤ := by
  classical
  let cols : Fin n → (Fin m → ℂ) := fun k i => u i k
  let W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range cols)
  by_contra hne
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot; rw [hbot] at hW'; exact hne (by simpa using hW'.codisjoint.eq_top)
  obtain ⟨z, hzW', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  obtain ⟨i₀, hzi₀⟩ : ∃ i₀ : Fin m, z i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz0 (funext hall)
  let projW' : (Fin m → ℂ) →ₗ[ℂ] W' :=
    (LinearMap.snd ℂ W W').comp (Submodule.prodEquivOfIsCompl W W' hW').symm.toLinearMap
  let ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => (projW' x : Fin m → ℂ) i₀
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hℓ_W : ∀ w ∈ W, ℓ w = 0 := by
    intro w hw
    have hcoe : (w : Fin m → ℂ) = Submodule.prodEquivOfIsCompl W W' hW' (⟨w, hw⟩, 0) := by
      simp [Submodule.coe_prodEquivOfIsCompl']
    have h0 : projW' w = 0 := by
      change ((Submodule.prodEquivOfIsCompl W W' hW').symm w).2 = 0
      rw [hcoe, (Submodule.prodEquivOfIsCompl W W' hW').symm_apply_apply]
    simp [ℓ, h0]
  have hℓ_z : ℓ z ≠ 0 := by
    have hcoe : z = Submodule.prodEquivOfIsCompl W W' hW' (0, ⟨z, hzW'⟩) := by
      simp [Submodule.coe_prodEquivOfIsCompl']
    have hz_proj : projW' z = ⟨z, hzW'⟩ := by
      change ((Submodule.prodEquivOfIsCompl W W' hW').symm z).2 = ⟨z, hzW'⟩
      conv_lhs => rw [hcoe, (Submodule.prodEquivOfIsCompl W W' hW').symm_apply_apply]
    simpa [ℓ, hz_proj] using hzi₀
  let c : Fin m → ℂ := fun i => ℓ (Pi.single i 1)
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hℓ_z
    have hz_sum : z = ∑ i : Fin m, z i • Pi.single i (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, smul_eq_mul, show ℓ (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply, mul_zero]
  have hlin : ∑ i : Fin m, c i • u i = 0 := by
    apply Cn.ext; intro k; simp only [PiLp.zero_apply]
    have hcol_sum : cols k = ∑ i : Fin m, u i k • Pi.single i (1 : ℂ) := by
      ext i; simp [cols, Finset.sum_apply, Pi.single_apply]
    have h0 := hℓ_W (cols k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [hcol_sum, map_sum] at h0
    simpa [c, smul_eq_mul, mul_comm] using h0
  exact hc_ne (funext fun i => Fintype.linearIndependent_iff.mp hu c hlin i)

private lemma mem_span_iff_all_minors_zero {m n : ℕ} (v : Fin m → Cn n)
    (hv : LinearIndependent ℂ v) (x : Cn n) :
    x ∈ Submodule.span ℂ (Set.range v) ↔
      ∀ col : Fin (m + 1) → Fin n,
        (Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v x i (col c)).det = 0 := by
  classical
  constructor
  · intro hx col
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i col_idx =>
        Fin.snoc (α := fun _ => Cn n) v (∑ j : Fin m, c j • v j) i (col col_idx)
    let w : Fin (m + 1) → ℂ := Fin.snoc c (-1)
    have hw_ne : w ≠ 0 := by
      intro hw0; have := congrFun hw0 (Fin.last m); simp [w] at this
    have hmul : M.transpose.mulVec w = 0 := by
      ext col_idx
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Pi.zero_apply, Fin.sum_univ_succAbove _ (Fin.last m)]
      have hsnoc_last : w (Fin.last m) = -1 := by simp [w]
      have h2 : Fin.snoc (α := fun _ => Cn n) v (∑ r : Fin m, c r • v r) (Fin.last m)
            (col col_idx) * (-1) =
          - ∑ r : Fin m, c r * v r (col col_idx) := by simp [Finset.sum_apply]
      have hcast : ∀ i : Fin m,
          Fin.snoc (α := fun _ => Cn n) v (∑ r : Fin m, c r • v r)
              ((Fin.last m).succAbove i) (col col_idx) *
            w ((Fin.last m).succAbove i) =
          v i (col col_idx) * c i := by
        intro i
        have hidx : (Fin.last m).succAbove i = Fin.castSucc i := by
          simp [Fin.succAbove, Fin.castSucc_lt_last]
        rw [hidx]; simp [w]
      simp_rw [hcast]; rw [hsnoc_last, h2]; simp_rw [mul_comm (v _ _) (c _)]; ring
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩
  · intro hall
    by_contra hx
    let u : Fin (m + 1) → Cn n := Fin.snoc (α := fun _ => Cn n) v x
    have hu : LinearIndependent ℂ u := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      have hlast0 : c (Fin.last m) = 0 := by
        by_contra hne
        have hx_eq : x = ∑ j : Fin m, (-(c (Fin.last m))⁻¹ * c (Fin.castSucc j)) • v j := by
          have h1 : c (Fin.last m) • x = - ∑ j : Fin m, c (Fin.castSucc j) • v j := by
            rw [eq_neg_iff_add_eq_zero, add_comm]; simp [u] at hc; exact hc
          calc x = (c (Fin.last m))⁻¹ • (c (Fin.last m) • x) := by rw [inv_smul_smul₀ hne]
            _ = (c (Fin.last m))⁻¹ • (- ∑ j : Fin m, c (Fin.castSucc j) • v j) := by rw [h1]
            _ = ∑ j : Fin m, (-(c (Fin.last m))⁻¹ * c (Fin.castSucc j)) • v j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, neg_mul, neg_smul]
        exact hx (hx_eq ▸ Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last, hlast0, zero_smul, add_zero] at hc
      intro i
      refine Fin.lastCases hlast0 (fun j => ?_) i
      exact Fintype.linearIndependent_iff.mp hv (fun j => c (Fin.castSucc j)) hc j
    let cols : Fin n → (Fin (m + 1) → ℂ) := fun k i => u i k
    have hspan : Submodule.span ℂ (Set.range cols) = ⊤ :=
      span_cols_eq_top_of_rows_linearIndependent u hu
    obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ cols
    have : Finite κ := Finite.of_injective a ha_inj
    let : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = Fintype.card (Fin (m + 1)) := by
      rw [← finrank_span_eq_card ha_li, ha_span, hspan, finrank_top, Module.finrank_pi ℂ]
    let e : Fin (m + 1) ≃ κ := Fintype.equivOfCardEq hcard.symm
    let col : Fin (m + 1) → Fin n := fun c => a (e c)
    have hcol_li : LinearIndependent ℂ (fun c : Fin (m + 1) => cols (col c)) :=
      ha_li.comp e e.injective
    have hdet0 := hall col
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v x i (col c)
    obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 : ∑ c : Fin (m + 1), w c • cols (col c) = 0 := by
      ext i; have hi := congrFun hmul i
      simpa [M, cols, Matrix.mulVec, dotProduct, u, mul_comm] using hi
    exact hw_ne (funext fun c => Fintype.linearIndependent_iff.mp hcol_li w hsum0 c)

private lemma finrank_ker_toLin_ge_two_iff_all_minors_zero {s m : ℕ} (hm2 : 2 ≤ m)
    (M : Matrix (Fin s) (Fin m) ℂ) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) ↔
      ∀ (α : Fin (m - 1) → Fin s) (β : Fin (m - 1) → Fin m),
        (M.submatrix α β).det = 0 := by
  classical
  constructor
  · intro hker α β
    by_contra hdet
    have hli_sub : LinearIndependent ℂ (M.submatrix α β).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hli_cols : LinearIndependent ℂ (fun k : Fin (m - 1) => fun a : Fin s => M a (β k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli_sub c
      ext r
      have hr := congrFun hc (α r)
      simpa [Matrix.col, Matrix.submatrix_apply] using hr
    let cols : Fin m → (Fin s → ℂ) := fun j a => M a j
    have hcols_range : ∀ k : Fin (m - 1), cols (β k) ∈ LinearMap.range (Matrix.toLin' M) :=
      fun k => ⟨Pi.single (β k) 1, by
        ext a; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols]
        rw [Finset.sum_eq_single (β k) (fun x _ hx => by simp [hx]) (by simp)]
        simp⟩
    have hdim_range : m - 1 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) := by
      calc m - 1 = Fintype.card (Fin (m - 1)) := (Fintype.card_fin (m - 1)).symm
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun k => cols (β k))) :=
            (finrank_span_eq_card hli_cols).symm
        _ ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) := by
            refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
            rintro _ ⟨k, rfl⟩; exact hcols_range k
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    rw [Module.finrank_pi ℂ, Fintype.card_fin] at hrn
    omega
  · intro hall
    by_contra hlt
    push Not at hlt
    have hker_le : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) ≤ 1 := by omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    rw [Module.finrank_pi ℂ, Fintype.card_fin] at hrn
    have hdim_range : m - 1 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) := by omega
    let cols : Fin m → (Fin s → ℂ) := fun j a => M a j
    have hrange_eq : LinearMap.range (Matrix.toLin' M) = Submodule.span ℂ (Set.range cols) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : (Matrix.toLin' M) v = ∑ j : Fin m, v j • cols j := by
          ext a; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols, mul_comm]
        rw [hv]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        exact ⟨Pi.single j 1, by
          ext a; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols]
          rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]; simp⟩
    obtain ⟨κ₁, a₁, ha₁_inj, ha₁_span, ha₁_li⟩ := exists_linearIndependent' ℂ cols
    have : Finite κ₁ := Finite.of_injective a₁ ha₁_inj
    let : Fintype κ₁ := Fintype.ofFinite κ₁
    have hcard₁ : m - 1 ≤ Fintype.card κ₁ := by
      rw [← finrank_span_eq_card ha₁_li, ha₁_span, ← hrange_eq]; exact hdim_range
    let β : Fin (m - 1) → Fin m := fun k => a₁ ((Fintype.equivFin κ₁).symm (Fin.castLE hcard₁ k))
    have hβ_li : LinearIndependent ℂ (fun k : Fin (m - 1) => cols (β k)) :=
      ha₁_li.comp _ ((Fintype.equivFin κ₁).symm.injective.comp (Fin.castLE_injective hcard₁))
    let M₁ : Matrix (Fin s) (Fin (m - 1)) ℂ := M.submatrix id β
    have hM₁_inj : Function.Injective (Matrix.toLin' M₁) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
      rw [LinearMap.mem_ker] at hu; ext k
      have hsum0 : ∑ i : Fin (m - 1), u i • cols (β i) = 0 := by
        ext a; have ha := congrFun hu a
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, cols, mul_comm] using ha
      exact Fintype.linearIndependent_iff.mp hβ_li u hsum0 k
    have hM₁T_rank : M₁.transpose.rank = m - 1 := by
      rw [Matrix.rank_transpose,
        Matrix.rank_eq_finrank_range_toLin M₁ (Pi.basisFun ℂ (Fin s)) (Pi.basisFun ℂ (Fin (m - 1))),
        Matrix.toLin_eq_toLin', LinearMap.finrank_range_of_inj hM₁_inj, Module.finrank_pi ℂ,
        Fintype.card_fin]
    let rows : Fin s → (Fin (m - 1) → ℂ) := fun a k => M a (β k)
    have hrange_T : LinearMap.range (Matrix.toLin' M₁.transpose) = Submodule.span ℂ (Set.range rows) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : (Matrix.toLin' M₁.transpose) v = ∑ a : Fin s, v a • rows a := by
          ext k; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, rows, mul_comm]
        rw [hv]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
        exact ⟨Pi.single a 1, by
          ext k; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M₁, rows]
          rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]; simp⟩
    have hdim_T : m - 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range rows)) := by
      rw [← hrange_T, ← Matrix.toLin_eq_toLin',
        ← Matrix.rank_eq_finrank_range_toLin M₁.transpose (Pi.basisFun ℂ (Fin (m - 1))) (Pi.basisFun ℂ (Fin s)),
        hM₁T_rank]
    obtain ⟨κ₂, a₂, ha₂_inj, ha₂_span, ha₂_li⟩ := exists_linearIndependent' ℂ rows
    have : Finite κ₂ := Finite.of_injective a₂ ha₂_inj
    let : Fintype κ₂ := Fintype.ofFinite κ₂
    have hcard₂ : m - 1 ≤ Fintype.card κ₂ := by
      rw [← finrank_span_eq_card ha₂_li, ha₂_span]; exact hdim_T
    let α : Fin (m - 1) → Fin s := fun r => a₂ ((Fintype.equivFin κ₂).symm (Fin.castLE hcard₂ r))
    have hα_li : LinearIndependent ℂ (fun r : Fin (m - 1) => rows (α r)) :=
      ha₂_li.comp _ ((Fintype.equivFin κ₂).symm.injective.comp (Fin.castLE_injective hcard₂))
    obtain ⟨u, hu_ne, hu_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (hall α β)
    have hsum0 : ∑ r : Fin (m - 1), u r • rows (α r) = 0 := by
      ext k; have hk := congrFun hu_vec k
      simpa [Matrix.vecMul, dotProduct, rows, Matrix.submatrix_apply] using hk
    exact hu_ne (funext fun r => Fintype.linearIndependent_iff.mp hα_li u hsum0 r)

private def critLocus {n m s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) : Set (Gr m n) :=
  {S : Gr m n | ∃ y ∈ projOfSet (S : Set (Cn n)) ∩
      projOfSet (mvZeroLocusCn (Ideal.span (Set.range f))),
    2 ≤ Module.finrank ℂ ↥(S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) y.rep).toLinearMap)}

private lemma isZariskiClosed_critLocus {n m s : ℕ} (hm2 : 2 ≤ m)
    (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ)
    (hhom : ∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a) :
    ProjectiveGeneric.IsZariskiClosed (critLocus (m := m) f) := by
  classical
  let Idx := Fin s ⊕ (Fin (m + 1) → Fin n) ⊕ ((Fin (m - 1) → Fin s) × (Fin (m - 1) → Fin m))
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let lw : Fin n ⊕ (Fin m × Fin n) → ℕ := Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)
  let minorMat : (Fin (m + 1) → Fin n) →
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ) :=
    fun col => Matrix.of fun i c =>
      Fin.snoc (α := fun _ => MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ)
        (fun j : Fin m => MvPolynomial.X (Sum.inr (j, col c)))
        (MvPolynomial.X (Sum.inl (col c))) i
  let jacMat : (Fin (m - 1) → Fin s) → (Fin (m - 1) → Fin m) →
      Matrix (Fin (m - 1)) (Fin (m - 1)) (MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ) :=
    fun α β => Matrix.of fun r c =>
      ∑ k : Fin n,
        MvPolynomial.rename Sum.inl (MvPolynomial.pderiv k (f (α r))) *
          MvPolynomial.X (Sum.inr (β c, k))
  let F_idx : Idx → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ := fun idx =>
    match idx with
    | Sum.inl a => MvPolynomial.rename Sum.inl (f a)
    | Sum.inr (Sum.inl col) => (minorMat col).det
    | Sum.inr (Sum.inr (α, β)) => (jacMat α β).det
  let d_idx : Idx → ℕ := fun idx =>
    match idx with
    | Sum.inl a => d a
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (α, _)) => ∑ r : Fin (m - 1), (d (α r) - 1)
  let F : Fin (Fintype.card Idx) → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ :=
    fun idx => F_idx (eIdx.symm idx)
  let d_F : Fin (Fintype.card Idx) → ℕ := fun idx => d_idx (eIdx.symm idx)
  have hrename_wt : ∀ {g : MvPolynomial (Fin n) ℂ} {deg : ℕ}, g.IsHomogeneous deg →
      (MvPolynomial.rename Sum.inl g : MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ).IsWeightedHomogeneous lw deg := by
    intro g deg hg
    have hg' : g.IsWeightedHomogeneous 1 deg := hg
    generalize hq : g = q at hg'
    clear hq
    induction hg' using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simp [MvPolynomial.isWeightedHomogeneous_zero]
    | add p₁ p₂ _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
    | monomial s_m r hs =>
      rw [MvPolynomial.rename_monomial]
      refine MvPolynomial.isWeightedHomogeneous_monomial lw _ r ?_
      rw [Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (fun a => zero_smul ℕ (lw a))
          (fun a b₁ b₂ => add_smul b₁ b₂ (lw a))]
      rw [← hs, Finsupp.weight_apply]
      simp [lw, Finsupp.sum]
  have hF_hom : ∀ idx, (F idx).IsWeightedHomogeneous lw (d_F idx) := by
    intro idx
    rcases hidx : eIdx.symm idx with a | (col | ⟨α, β⟩)
    · simp only [F, d_F, F_idx, d_idx, hidx]
      exact hrename_wt (hhom a).1
    · simp only [F, d_F, F_idx, d_idx, hidx]
      rw [Matrix.det_apply]
      refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun σ _ => ?_
      let i₀ : Fin (m + 1) := σ.symm (Fin.last m)
      have hprod : (∏ i : Fin (m + 1), (minorMat col) (σ i) i).IsWeightedHomogeneous lw 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hlast : ((minorMat col) (σ i₀) i₀).IsWeightedHomogeneous lw 1 := by
          have hσ : σ i₀ = Fin.last m := σ.apply_symm_apply _
          simp only [minorMat, Matrix.of_apply, hσ, Fin.snoc_last]
          exact MvPolynomial.isWeightedHomogeneous_X ℂ lw (Sum.inl (col i₀))
        have hrest : (∏ i ∈ Finset.univ.erase i₀, (minorMat col) (σ i) i).IsWeightedHomogeneous lw 0 := by
          rw [show (0 : ℕ) = ∑ _i ∈ Finset.univ.erase i₀, (0 : ℕ) by simp]
          refine MvPolynomial.IsWeightedHomogeneous.prod (Finset.univ.erase i₀)
            (fun i => (minorMat col) (σ i) i) (fun _ => 0) fun i hi => ?_
          have hne : σ i ≠ Fin.last m := fun heq =>
            (Finset.ne_of_mem_erase hi) (σ.injective (heq.trans (σ.apply_symm_apply _).symm))
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
          simp only [minorMat, Matrix.of_apply, ← hj, Fin.snoc_castSucc]
          exact MvPolynomial.isWeightedHomogeneous_X ℂ lw (Sum.inr (j, col i))
        simpa using hlast.mul hrest
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · simpa [hsign] using hprod
      · simpa [hsign] using hprod.neg
    · simp only [F, d_F, F_idx, d_idx, hidx]
      rw [Matrix.det_apply]
      refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun σ _ => ?_
      have hentry : ∀ c : Fin (m - 1),
          ((jacMat α β) (σ c) c).IsWeightedHomogeneous lw (d (α (σ c)) - 1) := fun c => by
        refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ
          (fun k => MvPolynomial.rename Sum.inl (MvPolynomial.pderiv k (f (α (σ c)))) *
            MvPolynomial.X (Sum.inr (β c, k)))
          (d (α (σ c)) - 1) fun k _ => ?_
        have h1 : (MvPolynomial.rename Sum.inl (MvPolynomial.pderiv k (f (α (σ c)))) :
            MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ).IsWeightedHomogeneous lw (d (α (σ c)) - 1) :=
          hrename_wt (hhom (α (σ c))).1.pderiv
        have h2 : (MvPolynomial.X (Sum.inr (β c, k)) :
            MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℂ).IsWeightedHomogeneous lw 0 :=
          MvPolynomial.isWeightedHomogeneous_X ℂ lw (Sum.inr (β c, k))
        simpa using h1.mul h2
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
        (fun c : Fin (m - 1) => (jacMat α β) (σ c) c) (fun c => d (α (σ c)) - 1)
        fun c _ => hentry c
      have hdeg : (∑ c : Fin (m - 1), (d (α (σ c)) - 1)) = ∑ r : Fin (m - 1), (d (α r) - 1) :=
        Equiv.sum_comp σ fun r => d (α r) - 1
      rw [hdeg] at hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · simpa [hsign] using hprod
      · simpa [hsign] using hprod.neg
  refine ProjectiveElimination.projective_elimination_closed_gr F d_F hF_hom (critLocus (m := m) f) ?_
  intro S v hv hvS
  have hspan : Submodule.span ℂ (Set.range v) = S.subspace := span_range_frame_eq S hv hvS
  have hcone_S : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ (S : Set (Cn n)), c • z ∈ (S : Set (Cn n)) :=
    fun c _ z hz => S.subspace.smul_mem c hz
  have hcone_P : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ mvZeroLocusCn (Ideal.span (Set.range f)),
      c • z ∈ mvZeroLocusCn (Ideal.span (Set.range f)) := fun c hc z hz g hg => by
    have hsm : g ∈ Ideal.span (Set.range f) := hg
    refine Submodule.span_induction (fun g hg => ?_) (by simp)
      (fun _ _ _ _ hp₁ hp₂ => by rw [map_add, hp₁, hp₂, add_zero])
      (fun _ _ _ hp => by rw [smul_eq_mul, map_mul, hp, mul_zero]) hsm
    rcases hg with ⟨a, rfl⟩
    rw [isHomogeneous_eval_smul (hhom a).1 c z]
    have hza : MvPolynomial.eval (fun j => z j) (f a) = 0 := hz (f a) (Ideal.subset_span ⟨a, rfl⟩)
    rw [hza, mul_zero]
  let eS : (Fin m → ℂ) ≃ₗ[ℂ] S.subspace :=
    { toFun := fun u => ⟨∑ j : Fin m, u j • v j,
        by rw [← hspan]; exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      invFun := fun z => fun j => (Module.Basis.span hv).repr ⟨z.1, hspan.symm ▸ z.2⟩ j
      left_inv := fun u => by
        ext j
        dsimp only
        have h1 : (⟨∑ i : Fin m, u i • v i, Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Submodule.span ℂ (Set.range v)) =
            ∑ i : Fin m, u i • Module.Basis.span hv i := by
          apply Subtype.ext; simp [Module.Basis.span_apply]
        change ((Module.Basis.span hv).repr ⟨∑ i : Fin m, u i • v i, _⟩) j = u j
        rw [h1]
        simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      right_inv := fun z => by
        apply Subtype.ext
        have hsum := (Module.Basis.span hv).sum_repr ⟨z.1, hspan.symm ▸ z.2⟩
        have hval := congrArg Subtype.val hsum
        simpa [Module.Basis.span_apply] using hval
      map_add' := fun u₁ u₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c u => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  let mkSubEquiv : ∀ y : ProjCn n,
      LinearMap.ker (Matrix.toLin' (Matrix.of fun a j =>
          fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) (f a)) y.rep (v j))) ≃ₗ[ℂ]
        ↥(S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
          Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) y.rep).toLinearMap) :=
    fun y =>
      let M_eval : Matrix (Fin s) (Fin m) ℂ :=
        Matrix.of fun a j =>
          fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) (f a)) y.rep (v j)
      { toFun := fun p => ⟨(eS p.1).1, (eS p.1).2, by
          change fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s =>
            MvPolynomial.eval (fun j => w j) (f b)) y.rep (eS p.1).1 = 0
          apply Cn.ext; intro a
          change (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s =>
            MvPolynomial.eval (fun j => w j) (f b)) y.rep (∑ j : Fin m, p.1 j • v j)) a = 0
          rw [fderiv_mvPolynomial_mk_apply, map_sum]
          have ha := congrFun (LinearMap.mem_ker.mp p.2) a
          rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
          rw [← ha]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.of_apply, smul_eq_mul, mul_comm]⟩
        invFun := fun q => ⟨eS.symm ⟨q.1, q.2.1⟩, by
          rw [LinearMap.mem_ker]; ext a
          have hsum : ∑ j : Fin m, (eS.symm ⟨q.1, q.2.1⟩ j) • v j = q.1 := by
            have := congrArg Subtype.val (eS.apply_symm_apply ⟨q.1, q.2.1⟩)
            simpa [eS] using this
          have ha := congrArg (fun u : Cn s => u a) (LinearMap.mem_ker.mp q.2.2)
          change (fderiv ℂ (fun w : Cn n => Cn.mk fun b : Fin s =>
            MvPolynomial.eval (fun j => w j) (f b)) y.rep q.1) a = 0 at ha
          rw [fderiv_mvPolynomial_mk_apply, ← hsum, map_sum] at ha
          rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, ← ha]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.of_apply, smul_eq_mul, mul_comm]⟩
        left_inv := fun p => Subtype.ext (eS.symm_apply_apply p.1)
        right_inv := fun q => by
          apply Subtype.ext
          change (eS (eS.symm ⟨q.1, q.2.1⟩)).1 = q.1
          exact congrArg Subtype.val (eS.apply_symm_apply ⟨q.1, q.2.1⟩)
        map_add' := fun p₁ p₂ => by
          apply Subtype.ext
          change (eS (p₁.1 + p₂.1)).1 = (eS p₁.1).1 + (eS p₂.1).1
          exact congrArg Subtype.val (eS.map_add p₁.1 p₂.1)
        map_smul' := fun c p => by
          apply Subtype.ext
          change (eS (c • p.1)).1 = c • (eS p.1).1
          exact congrArg Subtype.val (eS.map_smul c p.1) }
  constructor
  · rintro ⟨y, ⟨hyS, hyP⟩, hfin⟩
    refine ⟨y, fun idx => ?_⟩
    let env : Fin n ⊕ (Fin m × Fin n) → ℂ :=
      Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2)
    rcases hidx : eIdx.symm idx with a | (col | ⟨α, β⟩)
    · simp only [F, F_idx, hidx, MvPolynomial.eval_rename]
      have harg : env ∘ Sum.inl = fun i => y.rep i := by ext i; simp [env]
      rw [harg]
      exact (mem_projOfSet_of_cone hcone_P y).mp hyP (f a) (Ideal.subset_span ⟨a, rfl⟩)
    · simp only [F, F_idx, hidx]
      rw [RingHom.map_det (MvPolynomial.eval env), RingHom.mapMatrix_apply]
      have hmat : (minorMat col).map (MvPolynomial.eval env) =
          Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v y.rep i (col c) := by
        ext i c; refine Fin.lastCases ?_ ?_ i
        · simp [minorMat, env]
        · intro j; simp [minorMat, env]
      rw [hmat]
      have hy_rep_S : y.rep ∈ Submodule.span ℂ (Set.range v) := by
        rw [hspan]; exact (mem_projOfSet_of_cone hcone_S y).mp hyS
      exact (mem_span_iff_all_minors_zero v hv y.rep).mp hy_rep_S col
    · simp only [F, F_idx, hidx]
      rw [RingHom.map_det (MvPolynomial.eval env), RingHom.mapMatrix_apply]
      let M_eval : Matrix (Fin s) (Fin m) ℂ :=
        Matrix.of fun a j =>
          fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) (f a)) y.rep (v j)
      have hmat : (jacMat α β).map (MvPolynomial.eval env) = M_eval.submatrix α β := by
        ext r c
        simp only [Matrix.map_apply, jacMat, Matrix.of_apply, map_sum, map_mul,
          MvPolynomial.eval_rename, MvPolynomial.eval_X, Matrix.submatrix_apply, M_eval]
        have harg : env ∘ Sum.inl = fun i => y.rep i := funext fun i => by simp [env]
        rw [harg]
        exact (fderiv_mvPolynomial_apply (f (α r)) y.rep (v (β c))).symm
      rw [hmat]
      rw [← (mkSubEquiv y).finrank_eq] at hfin
      exact (finrank_ker_toLin_ge_two_iff_all_minors_zero hm2 M_eval).mp hfin α β
  · rintro ⟨y, hy⟩
    let env : Fin n ⊕ (Fin m × Fin n) → ℂ :=
      Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2)
    have hyP : y ∈ projOfSet (mvZeroLocusCn (Ideal.span (Set.range f))) := by
      rw [mem_projOfSet_of_cone hcone_P]
      intro g hg
      refine Submodule.span_induction (fun g hg => ?_) (by simp)
        (fun _ _ _ _ hp₁ hp₂ => by rw [map_add, hp₁, hp₂, add_zero])
        (fun _ _ _ hp => by rw [smul_eq_mul, map_mul, hp, mul_zero]) hg
      rcases hg with ⟨a, rfl⟩
      have hidx := hy (eIdx (Sum.inl a))
      simp only [F, F_idx, Equiv.symm_apply_apply, MvPolynomial.eval_rename] at hidx
      have harg : (Sum.elim (fun i => y.rep i) (fun p : Fin m × Fin n => v p.1 p.2) ∘ Sum.inl) =
          fun i => y.rep i := rfl
      rwa [harg] at hidx
    have hyS : y ∈ projOfSet (S : Set (Cn n)) := by
      rw [mem_projOfSet_of_cone hcone_S]
      change y.rep ∈ S.subspace
      rw [← hspan, mem_span_iff_all_minors_zero v hv y.rep]
      intro col
      have hidx := hy (eIdx (Sum.inr (Sum.inl col)))
      simp only [F, F_idx, Equiv.symm_apply_apply] at hidx
      rw [RingHom.map_det (MvPolynomial.eval env), RingHom.mapMatrix_apply] at hidx
      have hmat : (minorMat col).map (MvPolynomial.eval env) =
          Matrix.of fun i c : Fin (m + 1) => Fin.snoc (α := fun _ => Cn n) v y.rep i (col c) := by
        ext i c; refine Fin.lastCases ?_ ?_ i
        · simp [minorMat, env]
        · intro j; simp [minorMat, env]
      rwa [← hmat]
    let M_eval : Matrix (Fin s) (Fin m) ℂ :=
      Matrix.of fun a j =>
        fderiv ℂ (fun w : Cn n => MvPolynomial.eval (fun i => w i) (f a)) y.rep (v j)
    have hminors : ∀ (α : Fin (m - 1) → Fin s) (β : Fin (m - 1) → Fin m),
        (M_eval.submatrix α β).det = 0 := fun α β => by
      have hidx := hy (eIdx (Sum.inr (Sum.inr (α, β))))
      simp only [F, F_idx, Equiv.symm_apply_apply] at hidx
      rw [RingHom.map_det (MvPolynomial.eval env), RingHom.mapMatrix_apply] at hidx
      have hmat : (jacMat α β).map (MvPolynomial.eval env) = M_eval.submatrix α β := by
        ext r c
        simp only [Matrix.map_apply, jacMat, Matrix.of_apply, map_sum, map_mul,
          MvPolynomial.eval_rename, MvPolynomial.eval_X, Matrix.submatrix_apply, M_eval]
        have harg : env ∘ Sum.inl = fun i => y.rep i := funext fun i => by simp [env]
        rw [harg]
        exact (fderiv_mvPolynomial_apply (f (α r)) y.rep (v (β c))).symm
      rwa [← hmat]
    have hfin_ker := (finrank_ker_toLin_ge_two_iff_all_minors_zero hm2 M_eval).mpr hminors
    refine ⟨y, ⟨hyS, hyP⟩, ?_⟩
    rwa [← (mkSubEquiv y).finrank_eq]

/-! ### Private Helpers: Sard's Lemma on `Gr(m, n)` Graph Chart -/

private noncomputable def complProjP {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) :
    Cn n →L[ℂ] P :=
  (ContinuousLinearMap.fst ℂ P Q).comp
    (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def complProjQ {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) :
    Cn n →L[ℂ] Q :=
  (ContinuousLinearMap.snd ℂ P Q).comp
    (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma complProj_add_eq {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q) (z : Cn n) :
    (complProjP hPQ z : Cn n) + (complProjQ hPQ z : Cn n) = z := by
  have h := (Submodule.prodEquivOfIsCompl P Q hPQ).apply_symm_apply z
  have hcoe := Submodule.coe_prodEquivOfIsCompl' P Q hPQ
    ((Submodule.prodEquivOfIsCompl P Q hPQ).symm z)
  exact hcoe.symm.trans h

private lemma complProjP_add {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q)
    (p : P) (q : Q) : complProjP hPQ ((p : Cn n) + (q : Cn n)) = p := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change ((Submodule.prodEquivOfIsCompl P Q hPQ).symm ((p : Cn n) + (q : Cn n))).1 = p
  rw [hcoe]
  exact congrArg Prod.fst ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

private lemma complProjQ_add {n : ℕ} {P Q : Submodule ℂ (Cn n)} (hPQ : IsCompl P Q)
    (p : P) (q : Q) : complProjQ hPQ ((p : Cn n) + (q : Cn n)) = q := by
  have hcoe : (p : Cn n) + (q : Cn n) = Submodule.prodEquivOfIsCompl P Q hPQ (p, q) :=
    (Submodule.coe_prodEquivOfIsCompl' P Q hPQ (p, q)).symm
  change ((Submodule.prodEquivOfIsCompl P Q hPQ).symm ((p : Cn n) + (q : Cn n))).2 = q
  rw [hcoe]
  exact congrArg Prod.snd ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (p, q))

private noncomputable def chartMatEquiv (m k : ℕ) : Cn (m * k) ≃L[ℂ] (Fin m → Cn k) :=
  ({ toFun := fun x j => Cn.mk fun r => x (finProdFinEquiv (j, r))
     invFun := fun M => Cn.mk fun idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
     left_inv := fun x => Cn.ext fun idx =>
       congrArg (fun i => x i) (finProdFinEquiv.apply_symm_apply idx)
     right_inv := fun M => funext fun j => Cn.ext fun r => by simp
     map_add' := fun _ _ => funext fun _ => Cn.ext fun _ => rfl
     map_smul' := fun _ _ => funext fun _ => Cn.ext fun _ => rfl } :
    Cn (m * k) ≃ₗ[ℂ] (Fin m → Cn k)).toContinuousLinearEquiv

private noncomputable def chartEquiv {n m : ℕ} (_hmn : m ≤ n)
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (_hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m)) :
    Cn (m * (n - m)) ≃L[ℂ] (P_sub →L[ℂ] Q.subspace) :=
  ((chartMatEquiv m (n - m)).toLinearEquiv.trans
    { toFun := fun M => (bP.constr ℂ fun j => eQ.symm (M j)).toContinuousLinearMap
      invFun := fun A j => eQ (A (bP j))
      left_inv := fun M => funext fun j => by simp
      right_inv := fun A => ContinuousLinearMap.coe_inj.mp (bP.ext fun j => by simp)
      map_add' := fun M₁ M₂ => ContinuousLinearMap.coe_inj.mp (bP.ext fun j => by
        simp [Finset.sum_add_distrib])
      map_smul' := fun c M => ContinuousLinearMap.coe_inj.mp (bP.ext fun j => by simp) }).toContinuousLinearEquiv

private lemma chartEquiv_apply_basis {n m : ℕ} (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m))
    (x : Cn (m * (n - m))) (j : Fin m) :
    eQ (chartEquiv hmn Q P_sub hPQ bP eQ x (bP j)) = chartMatEquiv m (n - m) x j := by
  change eQ ((bP.constr ℂ fun j' => eQ.symm (chartMatEquiv m (n - m) x j')) (bP j)) = _
  simp

private noncomputable def splitDomFunEquiv {m : ℕ} (hm1 : 1 ≤ m) (k : ℕ) (j₀ : Fin m) :
    (Fin m → Cn k) ≃L[ℂ] ((Fin (m - 1) → Cn k) × Cn k) :=
  let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let j₀' : Fin ((m - 1) + 1) := em j₀
  ({ toFun := fun M => (fun r => M (em.symm (j₀'.succAbove r)), M j₀)
     invFun := fun p j => Fin.insertNth (α := fun _ => Cn k) j₀' p.2 p.1 (em j)
     left_inv := fun M => funext fun j => by
       dsimp only
       rcases eq_or_ne (em j) j₀' with h | hne
       · have hj : j = j₀ := em.injective h
         subst hj
         simp [j₀']
       · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
         rw [← hr, Fin.insertNth_apply_succAbove]
         congr 1
         exact em.symm_apply_eq.mpr hr
     right_inv := fun ⟨A', a⟩ => Prod.ext (funext fun r => by
       dsimp only
       rw [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove])
       (by dsimp only; simp [j₀'])
     map_add' := fun _ _ => Prod.ext rfl rfl
     map_smul' := fun _ _ => Prod.ext rfl rfl } :
    (Fin m → Cn k) ≃ₗ[ℂ] ((Fin (m - 1) → Cn k) × Cn k)).toContinuousLinearEquiv

private noncomputable def splitDomEquiv {m : ℕ} (hm1 : 1 ≤ m) (k : ℕ) (j₀ : Fin m) :
    Cn (m * k) ≃L[ℂ] ((Fin (m - 1) → Cn k) × Cn k) :=
  (chartMatEquiv m k).trans (splitDomFunEquiv hm1 k j₀)

private lemma chartMatEquiv_splitDom_symm_self {m : ℕ} (hm1 : 1 ≤ m) (k : ℕ) (j₀ : Fin m)
    (A' : Fin (m - 1) → Cn k) (a : Cn k) :
    chartMatEquiv m k ((splitDomEquiv hm1 k j₀).symm (A', a)) j₀ = a := by
  have h := ContinuousLinearEquiv.apply_symm_apply (splitDomEquiv hm1 k j₀) (A', a)
  exact congrArg Prod.snd h

private lemma chartMatEquiv_splitDom_symm_succAbove {m : ℕ} (hm1 : 1 ≤ m) (k : ℕ) (j₀ : Fin m)
    (A' : Fin (m - 1) → Cn k) (a : Cn k) (r : Fin (m - 1)) :
    chartMatEquiv m k ((splitDomEquiv hm1 k j₀).symm (A', a))
      ((finCongr (by omega) : Fin m ≃ Fin ((m - 1) + 1)).symm
        ((finCongr (by omega) j₀).succAbove r)) = A' r := by
  have h := ContinuousLinearEquiv.apply_symm_apply (splitDomEquiv hm1 k j₀) (A', a)
  exact congrFun (congrArg Prod.fst h) r

private lemma chartEquiv_splitDom_eval {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m))
    (j₀ : Fin m) (A' : Fin (m - 1) → Cn (n - m)) (a : Cn (n - m)) (p : P_sub) :
    let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
    let j_sub : Fin (m - 1) → Fin m := fun r => em.symm ((em j₀).succAbove r)
    eQ (chartEquiv hmn Q P_sub hPQ bP eQ ((splitDomEquiv hm1 (n - m) j₀).symm (A', a)) p) =
      bP.coord j₀ p • a + ∑ r : Fin (m - 1), bP.coord (j_sub r) p • A' r := by
  intro em j_sub
  have hp : p = ∑ j : Fin m, bP.coord j p • bP j := (bP.sum_repr p).symm
  conv_lhs => rw [hp, map_sum, map_sum]
  rw [← Equiv.sum_comp em.symm, Fin.sum_univ_succAbove _ (em j₀)]
  simp only [em.symm_apply_apply, map_smul]
  rw [chartEquiv_apply_basis, chartMatEquiv_splitDom_symm_self]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chartEquiv_apply_basis]
  change bP.coord (j_sub r) p •
      chartMatEquiv m (n - m) ((splitDomEquiv hm1 (n - m) j₀).symm (A', a)) (j_sub r) =
    bP.coord (j_sub r) p • A' r
  rw [chartMatEquiv_splitDom_symm_succAbove]

private noncomputable def sardSliceMap {n m : ℕ} (hm1 : 1 ≤ m)
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m))
    (k : Fin n) (φ : Cn (n - m) → Cn (n - 1)) (j₀ : Fin m) :
    Cn (m * (n - m)) → Cn (m * (n - m)) := fun x =>
  let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let j_sub : Fin (m - 1) → Fin m := fun r => em.symm ((em j₀).succAbove r)
  let p_split := splitDomEquiv hm1 (n - m) j₀ x
  let A' := p_split.1
  let u := p_split.2
  let z := insertCoord k 1 (φ u)
  let zP := complProjP hPQ z
  let zQ := complProjQ hPQ z
  let c := bP.coord j₀ zP
  let a := c⁻¹ • (eQ zQ - ∑ r : Fin (m - 1), bP.coord (j_sub r) zP • A' r)
  (splitDomEquiv hm1 (n - m) j₀).symm (A', a)

private lemma sardSliceMap_exists_ker_vec {n m s : ℕ} (hmn : m < n)
    {Y Y_sing : Set (ProjCn n)}
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (P : Ideal (MvPolynomial (Fin n) ℂ))
    (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ)
    (hhom : ∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a)
    (hreg : ∀ y ∈ Y, y ∉ Y_sing → y.rep ∈ mvZeroLocusCn P →
      Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
        LinearMap.ker (fderiv ℂ (fun z : Cn n =>
          Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap ∧
      Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap) =
        n - m + 1)
    (k : Fin n) (O : Set (Cn (n - m))) (φ : Cn (n - m) → Cn (n - 1))
    (W : Set (Cn (n - 1))) (ψ : Cn (n - 1) → Cn (n - m))
    (hOo : IsOpen O) (hWo : IsOpen W) (hφ_diff : DifferentiableOn ℂ φ O)
    (hleft : ∀ u ∈ O, ψ (φ u) = u) (hψ_diff : DifferentiableOn ℂ ψ W)
    (hφ_W : ∀ u ∈ O, φ u ∈ W)
    (hφ_Y : ∀ u ∈ O, insertCoord k 1 (φ u) ∈ affineCone Y)
    (hφ_nsing : ∀ u ∈ O, ProjCn.mk (insertCoord k 1 (φ u)) (insertCoord_one_ne_zero k (φ u)) ∉ Y_sing)
    (hφ_P : ∀ u ∈ O, insertCoord k 1 (φ u) ∈ mvZeroLocusCn P)
    (hcone_P : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ mvZeroLocusCn P, c • z ∈ mvZeroLocusCn P)
    (A : P_sub →L[ℂ] Q.subspace) {u : Cn (n - m)} (huO : u ∈ O)
    (hxcrit : 2 ≤ Module.finrank ℂ ↥((Grassmannian.graphChart (le_of_lt hmn) Q P_sub hPQ A).subspace ⊓
      LinearMap.ker (fderiv ℂ (fun w : Cn n => Cn.mk fun a : Fin s =>
        MvPolynomial.eval (fun j => w j) (f a)) (insertCoord k 1 (φ u))).toLinearMap)) :
    ∃ (η : Cn (n - m)) (v : Cn n),
      v ∈ (Grassmannian.graphChart (le_of_lt hmn) Q P_sub hPQ A).subspace ∧
      v ≠ 0 ∧ fderiv ℂ (fun w : Cn (n - m) => insertCoord k 1 (φ w)) u η = v := by
  classical
  let ζ : Cn (n - m) → Cn n := fun w => insertCoord k 1 (φ w)
  have hζ_eq : ζ = fun w => (Cn.e k : Cn n) + insertZeroCLM k (φ w) := by
    funext w
    have h := insertCoord_eq_smul_add k 1 (φ w)
    rwa [one_smul] at h
  have hζ_diff : DifferentiableOn ℂ ζ O := by
    rw [hζ_eq]
    exact (differentiableOn_const _).add ((insertZeroCLM k).differentiable.comp_differentiableOn hφ_diff)
  let z : Cn n := ζ u
  let S : Gr m n := Grassmannian.graphChart (le_of_lt hmn) Q P_sub hPQ A
  let y : ProjCn n := ProjCn.mk z (insertCoord_one_ne_zero k (φ u))
  have hyY : y ∈ Y := (hφ_Y u huO).2
  have hy_nsing : y ∉ Y_sing := hφ_nsing u huO
  have hzc : ∃ c_y : ℂ, c_y ≠ 0 ∧ z = c_y • y.rep := by
    have hz_sub : z ∈ y.submodule := (ProjCn.mem_submodule_iff (insertCoord_one_ne_zero k (φ u))).mp rfl
    let yP : Projectivization ℂ (Cn n) := y
    have hzP : z ∈ Projectivization.submodule yP := hz_sub
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hzP
    obtain ⟨c_y, hc_y⟩ := hzP
    refine ⟨c_y, ?_, hc_y.symm⟩
    rintro rfl; simp at hc_y; exact insertCoord_one_ne_zero k (φ u) hc_y.symm
  obtain ⟨c_y, hc_y0, hzy_eq⟩ := hzc
  have hy_rep_P : y.rep ∈ mvZeroLocusCn P := by
    have hinv : c_y⁻¹ • z = y.rep := by rw [hzy_eq, inv_smul_smul₀ hc_y0]
    rw [← hinv]
    exact hcone_P c_y⁻¹ (inv_ne_zero hc_y0) z (hφ_P u huO)
  obtain ⟨htan_y, hfin_y⟩ := hreg y hyY hy_nsing hy_rep_P
  have hker_eq_y : LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap =
      LinearMap.ker (fderiv ℂ (fun w : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) y.rep).toLinearMap := by
    rw [hzy_eq]
    exact ker_fderiv_mvPoly_smul_eq hhom hc_y0 y.rep
  let K_z := LinearMap.ker (fderiv ℂ (fun w : Cn n =>
    Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap
  have hfin_Kz : Module.finrank ℂ K_z = n - m + 1 := by
    change Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun w : Cn n =>
      Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap) = n - m + 1
    rw [hker_eq_y]
    exact hfin_y
  have hz_Kz : z ∈ K_z := by
    change z ∈ LinearMap.ker _
    rw [hker_eq_y]
    have hy_sub := submodule_le_ker_fderiv_of_mem hyY htan_y
    exact hy_sub ((ProjCn.mem_submodule_iff (insertCoord_one_ne_zero k (φ u))).mp rfl)
  let proj_k : Cn n →L[ℂ] ℂ := EuclideanSpace.proj k
  let proj_k_S : ↥(S.subspace ⊓ K_z) →ₗ[ℂ] ℂ := proj_k.toLinearMap.comp (S.subspace ⊓ K_z).subtype
  have hker_proj_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker proj_k_S) := by
    have hfin_ge : 2 ≤ Module.finrank ℂ ↥(S.subspace ⊓ K_z) := hxcrit
    have hrn := LinearMap.finrank_range_add_finrank_ker proj_k_S
    have hle1 : Module.finrank ℂ (LinearMap.range proj_k_S) ≤ 1 := by
      calc Module.finrank ℂ (LinearMap.range proj_k_S) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℂ
    omega
  obtain ⟨⟨⟨v, hvS, hvKz⟩, hvk⟩, hv_ne0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ (LinearMap.ker proj_k_S))
  have hv0 : v ≠ 0 := fun h => hv_ne0 (Subtype.ext (Subtype.ext h))
  have hvk0 : v k = 0 := hvk
  have hζ_at : DifferentiableAt ℂ ζ u := hζ_diff.differentiableAt (hOo.mem_nhds huO)
  have hDζ_inj : Function.Injective (fderiv ℂ ζ u) := by
    have hψ_at : DifferentiableAt ℂ ψ (φ u) := hψ_diff.differentiableAt (hWo.mem_nhds (hφ_W u huO))
    have hcomp_ev : (fun w => ψ (dropCoordCLM k (ζ w))) =ᶠ[𝓝 u] id := by
      refine Filter.eventually_of_mem (hOo.mem_nhds huO) fun w hw => ?_
      change ψ (dropCoordCLM k (insertCoord k 1 (φ w))) = w
      rw [dropCoordCLM_insertCoord, hleft w hw]
    have hchain : HasFDerivAt (fun w => ψ (dropCoordCLM k (ζ w)))
        ((fderiv ℂ ψ (φ u)).comp ((dropCoordCLM k).comp (fderiv ℂ ζ u))) u := by
      have h1 : HasFDerivAt (fun w => dropCoordCLM k (ζ w))
          ((dropCoordCLM k).comp (fderiv ℂ ζ u)) u :=
        (dropCoordCLM k).hasFDerivAt.comp u hζ_at.hasFDerivAt
      have h2 : HasFDerivAt ψ (fderiv ℂ ψ (φ u)) (dropCoordCLM k (ζ u)) := by
        change HasFDerivAt ψ (fderiv ℂ ψ (φ u)) (dropCoordCLM k (insertCoord k 1 (φ u)))
        rw [dropCoordCLM_insertCoord]
        exact hψ_at.hasFDerivAt
      exact h2.comp u h1
    have hid := ((hasFDerivAt_id u).congr_of_eventuallyEq hcomp_ev).unique hchain
    intro η₁ η₂ hη
    have h1 := congrArg (fun L : Cn (n - m) →L[ℂ] Cn (n - m) => L η₁) hid
    have h2 := congrArg (fun L : Cn (n - m) →L[ℂ] Cn (n - m) => L η₂) hid
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
    rw [hη] at h1
    exact h1.trans h2.symm
  have hDζ_range_le : LinearMap.range (fderiv ℂ ζ u).toLinearMap ≤
      K_z ⊓ LinearMap.ker proj_k.toLinearMap := by
    rintro _ ⟨η, rfl⟩
    refine ⟨?_, ?_⟩
    · change fderiv ℂ ζ u η ∈ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => w j) (f a)) z).toLinearMap
      rw [hker_eq_y, ← htan_y]
      have hc_inv : c_y⁻¹ • fderiv ℂ ζ u η ∈ holCurveTangentSet (affineCone Y) y.rep := by
        refine ⟨fun t : ℂ => c_y⁻¹ • ζ (u + t • η), ?_, ?_, ?_, ?_⟩
        · have hline : DifferentiableAt ℂ (fun t : ℂ => u + t • η) 0 :=
            (differentiableAt_const u).add (differentiableAt_id.smul_const η)
          have hζ_at0 : DifferentiableAt ℂ ζ (u + (0 : ℂ) • η) := by simpa using hζ_at
          exact ((hζ_at0.comp 0 hline).const_smul c_y⁻¹)
        · simp only [zero_smul, add_zero]
          change c_y⁻¹ • z = y.rep
          rw [hzy_eq, inv_smul_smul₀ hc_y0]
        · have hcont : ContinuousAt (fun t : ℂ => u + t • η) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          have hnhd : ∀ᶠ t : ℂ in 𝓝 0, u + t • η ∈ O :=
            hcont.eventually (by simpa using hOo.mem_nhds huO)
          exact hnhd.mono fun t ht => (affineCone_smul_iff Y (inv_ne_zero hc_y0) _).mpr (hφ_Y _ ht)
        · have hline : HasDerivAt (fun t : ℂ => u + t • η) η 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add u
          have hζ_at0 : HasFDerivAt ζ (fderiv ℂ ζ u) (u + (0 : ℂ) • η) := by
            simpa using hζ_at.hasFDerivAt
          have hcomp := (hζ_at0.comp_hasDerivAt 0 hline).const_smul c_y⁻¹
          exact hcomp.deriv
      simpa [smul_inv_smul₀ hc_y0] using Submodule.smul_mem _ c_y (Submodule.subset_span hc_inv)
    · change proj_k (fderiv ℂ ζ u η) = 0
      have hconst : (fun w : Cn (n - m) => proj_k (ζ w)) = fun _ => 1 := funext fun w =>
        insertCoord_one_apply_same k (φ w)
      have h1 : HasFDerivAt (fun w : Cn (n - m) => proj_k (ζ w)) (proj_k.comp (fderiv ℂ ζ u)) u :=
        proj_k.hasFDerivAt.comp u hζ_at.hasFDerivAt
      have h2 : HasFDerivAt (fun w : Cn (n - m) => proj_k (ζ w)) (0 : Cn (n - m) →L[ℂ] ℂ) u := by
        rw [hconst]; exact hasFDerivAt_const 1 u
      exact congrArg (fun L : Cn (n - m) →L[ℂ] ℂ => L η) (h1.unique h2)
  have hDζ_range_eq : LinearMap.range (fderiv ℂ ζ u).toLinearMap =
      K_z ⊓ LinearMap.ker proj_k.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq hDζ_range_le ?_
    have hfin_lhs : Module.finrank ℂ (LinearMap.range (fderiv ℂ ζ u).toLinearMap) = n - m := by
      rw [LinearMap.finrank_range_of_inj hDζ_inj, finrank_euclideanSpace_fin]
    have hfin_rhs : Module.finrank ℂ ↥(K_z ⊓ LinearMap.ker proj_k.toLinearMap) = n - m := by
      let pK : K_z →ₗ[ℂ] ℂ := proj_k.toLinearMap.comp K_z.subtype
      have hpK_surj : Function.Surjective pK := fun α => ⟨⟨α • z, K_z.smul_mem α hz_Kz⟩, by
        change α * z k = α
        have hzk1 : z k = 1 := insertCoord_one_apply_same k (φ u)
        rw [hzk1, mul_one]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker pK
      rw [LinearMap.range_eq_top.mpr hpK_surj, finrank_top, Module.finrank_self ℂ, hfin_Kz] at hrn
      let e_ker : LinearMap.ker pK ≃ₗ[ℂ] ↥(K_z ⊓ LinearMap.ker proj_k.toLinearMap) :=
        { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
          invFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [← e_ker.finrank_eq]
      omega
    rw [hfin_lhs, hfin_rhs]
  have hv_range : v ∈ LinearMap.range (fderiv ℂ ζ u).toLinearMap := by
    rw [hDζ_range_eq]; exact ⟨hvKz, hvk0⟩
  obtain ⟨η, hηv⟩ := hv_range
  exact ⟨η, v, hvS, hv0, hηv⟩

private lemma sardSliceMap_deriv_kill_aux {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m))
    (k : Fin n) (O : Set (Cn (n - m))) (φ : Cn (n - m) → Cn (n - 1))
    (hOo : IsOpen O) (hφ_diff : DifferentiableOn ℂ φ O) (j₀ : Fin m)
    {x : Cn (m * (n - m))}
    (huO : (splitDomEquiv hm1 (n - m) j₀ x).2 ∈ O)
    (hcu0 : bP.coord j₀ (complProjP hPQ (insertCoord k 1 (φ (splitDomEquiv hm1 (n - m) j₀ x).2))) ≠ 0)
    (hΦ_at_x : HasFDerivAt (sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀)
      (fderiv ℂ (sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀) x) x)
    (η : Cn (n - m)) (v : Cn n)
    (hvS : v ∈ (Grassmannian.graphChart (le_of_lt hmn) Q P_sub hPQ
      (chartEquiv hmn.le Q P_sub hPQ bP eQ (sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀ x))).subspace)
    (hv0 : v ≠ 0)
    (hηv : fderiv ℂ (fun w : Cn (n - m) => insertCoord k 1 (φ w))
      (splitDomEquiv hm1 (n - m) j₀ x).2 η = v) :
    ((fderiv ℂ (sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀) x).restrictScalars ℝ).det = 0 := by
  classical
  let E := Cn (m * (n - m))
  let Φ := sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀
  let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let j_sub : Fin (m - 1) → Fin m := fun r => em.symm ((em j₀).succAbove r)
  let πP : Cn n →L[ℂ] P_sub := complProjP hPQ
  let πQ : Cn n →L[ℂ] Q.subspace := complProjQ hPQ
  let ζ : Cn (n - m) → Cn n := fun w => insertCoord k 1 (φ w)
  have hζ_eq : ζ = fun w => (Cn.e k : Cn n) + insertZeroCLM k (φ w) := by
    funext w
    have h := insertCoord_eq_smul_add k 1 (φ w)
    rwa [one_smul] at h
  have hζ_diff : DifferentiableOn ℂ ζ O := by
    rw [hζ_eq]
    exact (differentiableOn_const _).add ((insertZeroCLM k).differentiable.comp_differentiableOn hφ_diff)
  let c_fn : Cn (n - m) → ℂ := fun w => bP.coord j₀ (πP (ζ w))
  let coord_sub : Fin (m - 1) → Cn (n - m) → ℂ := fun r w => bP.coord (j_sub r) (πP (ζ w))
  have hc_fn_diff : DifferentiableOn ℂ c_fn O :=
    ((bP.coord j₀).toContinuousLinearMap.comp πP).differentiable.comp_differentiableOn hζ_diff
  have hcoord_sub_diff : ∀ r : Fin (m - 1), DifferentiableOn ℂ (coord_sub r) O := fun r =>
    ((bP.coord (j_sub r)).toContinuousLinearMap.comp πP).differentiable.comp_differentiableOn hζ_diff
  have hq_diff : DifferentiableOn ℂ (fun w => eQ (πQ (ζ w))) O :=
    (eQ.toContinuousLinearMap.comp πQ).differentiable.comp_differentiableOn hζ_diff
  let A' := (splitDomEquiv hm1 (n - m) j₀ x).1
  let u := (splitDomEquiv hm1 (n - m) j₀ x).2
  let A : P_sub →L[ℂ] Q.subspace := chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x)
  have hζ_at : DifferentiableAt ℂ ζ u := hζ_diff.differentiableAt (hOo.mem_nhds huO)
  let ξ : E := (splitDomEquiv hm1 (n - m) j₀).symm (0, η)
  have hξ0 : ξ ≠ 0 := fun h0 => by
    have h0' := congrArg (fun x' => (splitDomEquiv hm1 (n - m) j₀ x').2) h0
    simp only [ξ, ContinuousLinearEquiv.apply_symm_apply] at h0'
    rw [h0'] at hηv
    simp at hηv
    exact hv0 hηv.symm
  have hΦ_ξ : fderiv ℂ Φ x ξ = 0 := by
    let γ : Cn (n - m) → E := fun w => (splitDomEquiv hm1 (n - m) j₀).symm (A', w)
    have hγ_u : γ u = x := (splitDomEquiv hm1 (n - m) j₀).symm_apply_apply x
    have hγ_diff : HasFDerivAt γ
        ((splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℂ (Fin (m - 1) → Cn (n - m)) (Cn (n - m)))) u :=
      (splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.hasFDerivAt.comp u
        (hasFDerivAt_prodMk_right A' u)
    have hΦ_at : HasFDerivAt Φ (fderiv ℂ Φ x) (γ u) := hγ_u.symm ▸ hΦ_at_x
    have h₁ : HasFDerivAt (Φ ∘ γ)
        ((fderiv ℂ Φ x).comp ((splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℂ (Fin (m - 1) → Cn (n - m)) (Cn (n - m))))) u :=
      hΦ_at.comp u hγ_diff
    let g : Cn (n - m) → Cn (n - m) := fun w =>
      (c_fn w)⁻¹ • (eQ (πQ (ζ w)) - ∑ r : Fin (m - 1), coord_sub r w • A' r)
    have hΦγ_eq : (Φ ∘ γ) = fun w => (splitDomEquiv hm1 (n - m) j₀).symm (A', g w) := by
      funext w
      dsimp only [Function.comp_apply, Φ, sardSliceMap, γ]
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have hg_diff : DifferentiableAt ℂ g u := by
      have hc_at := hc_fn_diff.differentiableAt (hOo.mem_nhds huO)
      have hq_at := hq_diff.differentiableAt (hOo.mem_nhds huO)
      have hsum_at : DifferentiableAt ℂ (fun w => ∑ r : Fin (m - 1), coord_sub r w • A' r) u :=
        DifferentiableAt.fun_sum fun r _ =>
          ((hcoord_sub_diff r).differentiableAt (hOo.mem_nhds huO)).smul_const (A' r)
      exact (hc_at.inv hcu0).smul (hq_at.sub hsum_at)
    have hg_deriv : fderiv ℂ g u η = 0 := by
      let H_lhs : Cn (n - m) → Cn (n - m) := fun w => c_fn w • (g w - g u)
      let H_rhs : Cn (n - m) → Cn (n - m) := fun w => eQ (πQ (ζ w)) - eQ (A (πP (ζ w)))
      have hΦx_eq : Φ x = (splitDomEquiv hm1 (n - m) j₀).symm (A', g u) := rfl
      have hA_eq : A = chartEquiv hmn.le Q P_sub hPQ bP eQ
          ((splitDomEquiv hm1 (n - m) j₀).symm (A', g u)) :=
        congrArg (chartEquiv hmn.le Q P_sub hPQ bP eQ) hΦx_eq
      have h_ev : H_lhs =ᶠ[𝓝 u] H_rhs := by
        have hc_ne_nhd : ∀ᶠ w in 𝓝 u, c_fn w ≠ 0 :=
          (hc_fn_diff.continuousOn.continuousAt (hOo.mem_nhds huO)).eventually_ne hcu0
        filter_upwards [hOo.mem_nhds huO, hc_ne_nhd] with w _ hcw0
        have h1 : c_fn w • g w = eQ (πQ (ζ w)) - ∑ r : Fin (m - 1), coord_sub r w • A' r := by
          dsimp only [g]; rw [smul_smul, mul_inv_cancel₀ hcw0, one_smul]
        have h2 : eQ (A (πP (ζ w))) =
            c_fn w • g u + ∑ r : Fin (m - 1), coord_sub r w • A' r := by
          rw [hA_eq]
          exact chartEquiv_splitDom_eval hm1 hmn.le Q P_sub hPQ bP eQ j₀ A' (g u) (πP (ζ w))
        dsimp only [H_lhs, H_rhs]
        rw [smul_sub, h1, h2]
        abel
      have hL_at : HasFDerivAt H_lhs
          ((c_fn u • fderiv ℂ g u) +
            (fderiv ℂ c_fn u).smulRight (g u - g u)) u :=
        (hc_fn_diff.differentiableAt (hOo.mem_nhds huO)).hasFDerivAt.smul
          (hg_diff.hasFDerivAt.sub_const (g u))
      have hL_simp : fderiv ℂ H_lhs u η = c_fn u • fderiv ℂ g u η := by
        rw [hL_at.fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, sub_self, smul_zero, add_zero]
      have hR_at : HasFDerivAt H_rhs
          ((eQ.toContinuousLinearMap.comp (πQ - A.comp πP)).comp (fderiv ℂ ζ u)) u := by
        have hlin : H_rhs = fun w => (eQ.toContinuousLinearMap.comp (πQ - A.comp πP)) (ζ w) := by
          funext w; exact (map_sub eQ _ _).symm
        rw [hlin]
        exact (eQ.toContinuousLinearMap.comp (πQ - A.comp πP)).hasFDerivAt.comp u hζ_at.hasFDerivAt
      have hR_eq : fderiv ℂ H_rhs u η = 0 := by
        rw [hR_at.fderiv]
        have hηv' : fderiv ℂ ζ u η = v := hηv
        simp only [ContinuousLinearMap.comp_apply, sub_apply, hηv']
        obtain ⟨p_v, hp_v⟩ := (Grassmannian.mem_graphChart_iff hmn.le Q P_sub hPQ A v).mp hvS
        have hP_v : πP v = p_v := by rw [hp_v]; exact complProjP_add hPQ p_v (A p_v)
        have hQ_v : πQ v = A p_v := by rw [hp_v]; exact complProjQ_add hPQ p_v (A p_v)
        rw [hQ_v, hP_v, sub_self, map_zero]
      have hLR : fderiv ℂ H_lhs u η = fderiv ℂ H_rhs u η :=
        congrArg (fun L : Cn (n - m) →L[ℂ] Cn (n - m) => L η) h_ev.fderiv_eq
      rw [hL_simp, hR_eq] at hLR
      exact (smul_eq_zero.mp hLR).resolve_left hcu0
    have hpair_at : HasFDerivAt (fun w : Cn (n - m) => (A', g w))
        ((ContinuousLinearMap.inr ℂ (Fin (m - 1) → Cn (n - m)) (Cn (n - m))).comp
          (fderiv ℂ g u)) u :=
      ((hasFDerivAt_const A' u).prodMk hg_diff.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl)
    have h₂ : HasFDerivAt (Φ ∘ γ)
        ((splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inr ℂ (Fin (m - 1) → Cn (n - m)) (Cn (n - m))).comp
            (fderiv ℂ g u))) u := by
      rw [hΦγ_eq]
      exact (splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.hasFDerivAt.comp u hpair_at
    have huniq := congrArg (fun L : Cn (n - m) →L[ℂ] E => L η) (h₁.unique h₂)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hg_deriv,
      map_zero] at huniq
    exact huniq
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  have hmem : ξ ∈ LinearMap.ker ((fderiv ℂ Φ x).restrictScalars ℝ).toLinearMap := by
    change fderiv ℂ Φ x ξ = 0; exact hΦ_ξ
  rw [hbot, Submodule.mem_bot] at hmem
  exact hξ0 hmem

private lemma sard_null_of_slice_chart {n m s : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    {Y Y_sing : Set (ProjCn n)}
    (Q : Gr (n - m) n) (P_sub : Submodule ℂ (Cn n)) (hPQ : IsCompl P_sub Q.subspace)
    (bP : Module.Basis (Fin m) ℂ P_sub) (eQ : Q.subspace ≃L[ℂ] Cn (n - m))
    (P : Ideal (MvPolynomial (Fin n) ℂ))
    (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ)
    (hhom : ∀ a : Fin s, (f a).IsHomogeneous (d a) ∧ 1 ≤ d a)
    (hreg : ∀ y ∈ Y, y ∉ Y_sing → y.rep ∈ mvZeroLocusCn P →
      Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
        LinearMap.ker (fderiv ℂ (fun z : Cn n =>
          Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap ∧
      Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
        Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap) =
        n - m + 1)
    (k : Fin n) (O : Set (Cn (n - m))) (φ : Cn (n - m) → Cn (n - 1))
    (W : Set (Cn (n - 1))) (ψ : Cn (n - 1) → Cn (n - m))
    (hOo : IsOpen O) (hWo : IsOpen W) (hφ_diff : DifferentiableOn ℂ φ O)
    (hleft : ∀ u ∈ O, ψ (φ u) = u) (hψ_diff : DifferentiableOn ℂ ψ W)
    (hφ_W : ∀ u ∈ O, φ u ∈ W)
    (hφ_Y : ∀ u ∈ O, insertCoord k 1 (φ u) ∈ affineCone Y)
    (hφ_nsing : ∀ u ∈ O, ProjCn.mk (insertCoord k 1 (φ u)) (insertCoord_one_ne_zero k (φ u)) ∉ Y_sing)
    (hφ_P : ∀ u ∈ O, insertCoord k 1 (φ u) ∈ mvZeroLocusCn P)
    (hcone_P : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ mvZeroLocusCn P, c • z ∈ mvZeroLocusCn P)
    (j₀ : Fin m) :
    let E := Cn (m * (n - m))
    let gChart := Grassmannian.graphChart (le_of_lt hmn) Q P_sub hPQ
    let Φ := sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀
    let D_open : Set E := {x : E | (splitDomEquiv hm1 (n - m) j₀ x).2 ∈ O ∧
      bP.coord j₀ (complProjP hPQ (insertCoord k 1 (φ (splitDomEquiv hm1 (n - m) j₀ x).2))) ≠ 0}
    let s_crit : Set E := {x ∈ D_open |
      2 ≤ Module.finrank ℂ ↥((gChart (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x))).subspace ⊓
        LinearMap.ker (fderiv ℂ (fun w : Cn n => Cn.mk fun a : Fin s =>
          MvPolynomial.eval (fun j => w j) (f a))
          (insertCoord k 1 (φ (splitDomEquiv hm1 (n - m) j₀ x).2))).toLinearMap)}
    MeasureTheory.Measure.addHaar (Φ '' s_crit) = 0 := by
  classical
  intro E gChart Φ D_open s_crit
  let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
  let j_sub : Fin (m - 1) → Fin m := fun r => em.symm ((em j₀).succAbove r)
  let πP : Cn n →L[ℂ] P_sub := complProjP hPQ
  let πQ : Cn n →L[ℂ] Q.subspace := complProjQ hPQ
  let ζ : Cn (n - m) → Cn n := fun u => insertCoord k 1 (φ u)
  have hζ_eq : ζ = fun u => (Cn.e k : Cn n) + insertZeroCLM k (φ u) := by
    funext u
    have h := insertCoord_eq_smul_add k 1 (φ u)
    rwa [one_smul] at h
  have hζ_diff : DifferentiableOn ℂ ζ O := by
    rw [hζ_eq]
    exact (differentiableOn_const _).add ((insertZeroCLM k).differentiable.comp_differentiableOn hφ_diff)
  let c_fn : Cn (n - m) → ℂ := fun u => bP.coord j₀ (πP (ζ u))
  let coord_sub : Fin (m - 1) → Cn (n - m) → ℂ := fun r u => bP.coord (j_sub r) (πP (ζ u))
  have hc_fn_diff : DifferentiableOn ℂ c_fn O :=
    ((bP.coord j₀).toContinuousLinearMap.comp πP).differentiable.comp_differentiableOn hζ_diff
  have hcoord_sub_diff : ∀ r : Fin (m - 1), DifferentiableOn ℂ (coord_sub r) O := fun r =>
    ((bP.coord (j_sub r)).toContinuousLinearMap.comp πP).differentiable.comp_differentiableOn hζ_diff
  have hq_diff : DifferentiableOn ℂ (fun u => eQ (πQ (ζ u))) O :=
    (eQ.toContinuousLinearMap.comp πQ).differentiable.comp_differentiableOn hζ_diff
  have hD_open : IsOpen D_open := by
    let p₂ : E →L[ℂ] Cn (n - m) :=
      (ContinuousLinearMap.snd ℂ _ _).comp (splitDomEquiv hm1 (n - m) j₀).toContinuousLinearMap
    have hO_pre : IsOpen (p₂ ⁻¹' O) := hOo.preimage p₂.continuous
    have hc_cont : ContinuousOn (c_fn ∘ p₂) (p₂ ⁻¹' O) :=
      hc_fn_diff.continuousOn.comp p₂.continuous.continuousOn (fun _ hx => hx)
    have hne_open : IsOpen {x : p₂ ⁻¹' O | (c_fn ∘ p₂) x.1 ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage (continuousOn_iff_continuous_domRestrict.mp hc_cont)
    have himg : Subtype.val '' {x : p₂ ⁻¹' O | (c_fn ∘ p₂) x.1 ≠ 0} = D_open := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_preimage,
        Function.comp_apply, exists_and_right, exists_eq_right, D_open]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [← himg]
    exact hO_pre.isOpenMap_subtype_val _ hne_open
  have hΦ_diff : DifferentiableOn ℂ Φ D_open := fun x hxD => by
    let p₁ : E →L[ℂ] (Fin (m - 1) → Cn (n - m)) :=
      (ContinuousLinearMap.fst ℂ _ _).comp (splitDomEquiv hm1 (n - m) j₀).toContinuousLinearMap
    let p₂ : E →L[ℂ] Cn (n - m) :=
      (ContinuousLinearMap.snd ℂ _ _).comp (splitDomEquiv hm1 (n - m) j₀).toContinuousLinearMap
    have huO : p₂ x ∈ O := hxD.1
    have hcu0 : c_fn (p₂ x) ≠ 0 := hxD.2
    have hc_at : DifferentiableAt ℂ (fun y => c_fn (p₂ y)) x :=
      (hc_fn_diff.differentiableAt (hOo.mem_nhds huO)).comp x p₂.differentiableAt
    have hq_at : DifferentiableAt ℂ (fun y => eQ (πQ (ζ (p₂ y)))) x :=
      (hq_diff.differentiableAt (hOo.mem_nhds huO)).comp x p₂.differentiableAt
    have hsum_at : DifferentiableAt ℂ (fun y =>
        ∑ r : Fin (m - 1), coord_sub r (p₂ y) • p₁ y r) x := by
      refine DifferentiableAt.fun_sum fun r _ => ?_
      have hcr := ((hcoord_sub_diff r).differentiableAt (hOo.mem_nhds huO)).comp x p₂.differentiableAt
      have hp1r : DifferentiableAt ℂ (fun y => p₁ y r) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m - 1) => Cn (n - m)) r).comp
          p₁).differentiableAt
      exact hcr.smul hp1r
    have ha_at : DifferentiableAt ℂ (fun y =>
        (c_fn (p₂ y))⁻¹ • (eQ (πQ (ζ (p₂ y))) -
          ∑ r : Fin (m - 1), coord_sub r (p₂ y) • p₁ y r)) x :=
      (hc_at.inv hcu0).smul (hq_at.sub hsum_at)
    have hpair_at : DifferentiableAt ℂ (fun y => (p₁ y,
        (c_fn (p₂ y))⁻¹ • (eQ (πQ (ζ (p₂ y))) -
          ∑ r : Fin (m - 1), coord_sub r (p₂ y) • p₁ y r))) x :=
      p₁.differentiableAt.prodMk ha_at
    exact ((splitDomEquiv hm1 (n - m) j₀).symm.toContinuousLinearMap.differentiableAt.comp x
      hpair_at).differentiableWithinAt
  have hΦ_deriv_kill : ∀ x ∈ s_crit, ((fderiv ℂ Φ x).restrictScalars ℝ).det = 0 := fun x hx => by
    obtain ⟨η, v, hvS, hv0, hηv⟩ := sardSliceMap_exists_ker_vec hmn Q P_sub hPQ P f d hhom hreg
      k O φ W ψ hOo hWo hφ_diff hleft hψ_diff hφ_W hφ_Y hφ_nsing hφ_P hcone_P
      (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x)) hx.1.1 hx.2
    exact sardSliceMap_deriv_kill_aux hm1 hmn Q P_sub hPQ bP eQ k O φ hOo hφ_diff j₀
      hx.1.1 hx.1.2 (hΦ_diff.differentiableAt (hD_open.mem_nhds hx.1)).hasFDerivAt
      η v hvS hv0 hηv
  exact MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    MeasureTheory.Measure.addHaar
    (fun x hx => ((hΦ_diff.differentiableAt (hD_open.mem_nhds hx.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hΦ_deriv_kill

private lemma exists_good_plane_not_mem_sing_union_crit {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n)
    {Y Y_sing : Set (ProjCn n)}
    (hY_alg : IsProjectiveAlgebraicSet Y)
    (hY_sing_cl : IsClosed Y_sing)
    {Z_sing : Set (Gr m n)} (hZ_sing : ProjectiveGeneric.IsProperZariskiClosed Z_sing)
    (hZ_sing_def : ∀ S : Gr m n, S ∉ Z_sing → projOfSet (S : Set (Cn n)) ∩ Y_sing = ∅)
    (S_min_fin : Finset (Ideal (MvPolynomial (Fin n) ℂ)))
    (hS_min_eq : ∀ P, P ∈ S_min_fin ↔ P ∈ (coneVanishingIdeal Y).minimalPrimes)
    (s₀ : S_min_fin → ℕ)
    (f₀ : ∀ P : S_min_fin, Fin (s₀ P) → MvPolynomial (Fin n) ℂ)
    (d₀ : ∀ P : S_min_fin, Fin (s₀ P) → ℕ)
    (hf₀_hom : ∀ (P : S_min_fin) (a : Fin (s₀ P)), (f₀ P a).IsHomogeneous (d₀ P a) ∧ 1 ≤ d₀ P a)
    (hf₀_span : ∀ P : S_min_fin, P.1 = Ideal.span (Set.range (f₀ P)))
    (hreg : ∀ y ∈ Y, y ∉ Y_sing →
      IsComplexManifoldAt (n - m + 1) (affineCone Y) y.rep ∧
      (∀ P ∈ (coneVanishingIdeal Y).minimalPrimes, y.rep ∈ mvZeroLocusCn P →
        ∀ {s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
          (∀ a : Fin s, (f a).IsHomogeneous (d a)) →
          P = Ideal.span (Set.range f) →
          {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =ᶠ[𝓝 y.rep]
            affineCone Y ∧
          Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
            LinearMap.ker (fderiv ℂ (fun z : Cn n =>
              Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap ∧
          Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
            Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap) =
            n - m + 1)) :
    ∃ S₀ : Gr m n, S₀ ∉ Z_sing ∧ ∀ P : S_min_fin, S₀ ∉ critLocus (m := m) (f₀ P) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let Q : Gr (n - m) n := Gr.stdPlane (Nat.sub_le n m)
  let P_sub : Submodule ℂ (Cn n) := Q.subspaceᗮ
  have hPQ : IsCompl P_sub Q.subspace := (Submodule.isCompl_orthogonal Q.subspace).symm
  let gChart := Grassmannian.graphChart hmn.le Q P_sub hPQ
  let bP : Module.Basis (Fin m) ℂ P_sub :=
    Module.finBasisOfFinrankEq ℂ P_sub (Grassmannian.finrank_of_isCompl hmn.le Q hPQ)
  let bQ : Module.Basis (Fin (n - m)) ℂ Q.subspace :=
    Module.finBasisOfFinrankEq ℂ Q.subspace Q.finrank_eq
  let eQ : Q.subspace ≃L[ℂ] Cn (n - m) :=
    (bQ.equivFun.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n - m) => ℂ)).symm.toLinearEquiv).toContinuousLinearEquiv
  let E := Cn (m * (n - m))
  let eChart : E ≃L[ℂ] (P_sub →L[ℂ] Q.subspace) := chartEquiv hmn.le Q P_sub hPQ bP eQ
  have hG_sing : Grassmannian.IsZariskiClosed hmn.le Z_sing :=
    isZariskiClosed_grassmannian_of_proj hmn.le hZ_sing.1
  obtain ⟨_, _, hchart_prop⟩ := Grassmannian.zariskiClosed_ne_univ_prop hmn.le hG_sing hZ_sing.2
  obtain ⟨f_sing, _, hf_sing_ne, hf_sing_vanish⟩ := hchart_prop Q P_sub hPQ
  have hex_A₀ : ∃ A₀ : P_sub →L[ℂ] Q.subspace, f_sing A₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hf_sing_ne (funext hnone)
  obtain ⟨A₀, hA₀⟩ := hex_A₀
  let U₀_E : Set E := eChart ⁻¹' (gChart ⁻¹' Z_singᶜ)
  have hU₀_open : IsOpen U₀_E :=
    hG_sing.isClosed.isOpen_compl.preimage
      ((Grassmannian.continuous_graphChart hmn.le Q P_sub hPQ).comp eChart.continuous)
  have hU₀_ne : U₀_E.Nonempty := ⟨eChart.symm A₀, fun hmem => hA₀ (by
    change gChart (eChart (eChart.symm A₀)) ∈ Z_sing at hmem
    rw [eChart.apply_symm_apply] at hmem
    exact hf_sing_vanish hmem)⟩
  let μ := (MeasureTheory.Measure.addHaar : MeasureTheory.Measure E)
  have hμ_pos : 0 < μ U₀_E := hU₀_open.measure_pos μ hU₀_ne
  have hP_null : ∀ P : S_min_fin,
      μ (U₀_E ∩ eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P))) = 0 := by
    intro P
    have hcone_P : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ mvZeroLocusCn P.1, c • z ∈ mvZeroLocusCn P.1 := by
      intro c hc z hz g hg
      rw [hf₀_span P] at hg
      refine Submodule.span_induction (fun g hg' => ?_) (by simp)
        (fun _ _ _ _ hp₁ hp₂ => by rw [map_add, hp₁, hp₂, add_zero])
        (fun _ _ _ hp => by rw [smul_eq_mul, map_mul, hp, mul_zero]) hg
      rcases hg' with ⟨a, rfl⟩
      rw [isHomogeneous_eval_smul (hf₀_hom P a).1 c z]
      have hza : MvPolynomial.eval (fun j => z j) (f₀ P a) = 0 :=
        hz (f₀ P a) (hf₀_span P ▸ Ideal.subset_span ⟨a, rfl⟩)
      rw [hza, mul_zero]
    have hcone_Y : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ affineCone Y, c • z ∈ affineCone Y :=
      fun _ hc z hz => (affineCone_smul_iff Y hc z).mpr hz
    have hreg_P : ∀ y ∈ Y, y ∉ Y_sing → y.rep ∈ mvZeroLocusCn P.1 →
        Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
          LinearMap.ker (fderiv ℂ (fun z : Cn n =>
            Cn.mk fun a : Fin (s₀ P) => MvPolynomial.eval (fun j => z j) (f₀ P a)) y.rep).toLinearMap ∧
        Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
          Cn.mk fun a : Fin (s₀ P) => MvPolynomial.eval (fun j => z j) (f₀ P a)) y.rep).toLinearMap) =
          n - m + 1 := by
      intro y hyY hy_nsing hyP
      obtain ⟨_, htan, hfin⟩ :=
        (hreg y hyY hy_nsing).2 P.1 ((hS_min_eq P.1).mp P.2) hyP (f₀ P) (d₀ P)
          (fun a => (hf₀_hom P a).1) (hf₀_span P)
      exact ⟨htan, hfin⟩
    have h_k_null : ∀ k : Fin n,
        ∃ (T : Set (Cn (n - 1))) (s_piece : Cn (n - 1) → Fin m → Set E),
          T.Countable ∧
          (∀ z' ∈ T, ∀ j₀ : Fin m, μ (s_piece z' j₀) = 0) ∧
          ∀ y_E ∈ U₀_E ∩ eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P)),
            ∀ y ∈ projOfSet (gChart (eChart y_E) : Set (Cn n)) ∩
                projOfSet (mvZeroLocusCn (Ideal.span (Set.range (f₀ P)))),
              2 ≤ Module.finrank ℂ ↥((gChart (eChart y_E)).subspace ⊓
                LinearMap.ker (fderiv ℂ (fun w : Cn n => Cn.mk fun a : Fin (s₀ P) =>
                  MvPolynomial.eval (fun j => w j) (f₀ P a)) y.rep).toLinearMap) →
              y.rep k ≠ 0 →
              ∃ z' ∈ T, ∃ j₀ : Fin m, y_E ∈ s_piece z' j₀ := by
      intro k
      let inc : Cn (n - 1) → Cn n := fun w' => insertCoord k 1 w'
      have hinc_eq : inc = fun w' => (Cn.e k : Cn n) + insertZeroCLM k w' := by
        ext w' j
        have h := insertCoord_eq_smul_add k 1 w'
        rw [one_smul] at h
        exact congrArg (fun w : Cn n => w j) h
      have hinc_cont : Continuous inc := by
        rw [hinc_eq]; exact continuous_const.add (insertZeroCLM k).continuous
      let U_sing : Set (Cn (n - 1)) :=
        {w' : Cn (n - 1) | ProjCn.mk (inc w') (insertCoord_one_ne_zero k w') ∉ Y_sing}
      have hU_sing_open : IsOpen U_sing :=
        hY_sing_cl.isOpen_compl.preimage
          (continuous_projCn_mk_of_continuous_ne_zero hinc_cont (insertCoord_one_ne_zero k))
      let V_good : Set (Cn (n - 1)) :=
        {z' : Cn (n - 1) |
          inc z' ∈ affineCone Y ∧
          ProjCn.mk (inc z') (insertCoord_one_ne_zero k z') ∉ Y_sing ∧
          inc z' ∈ mvZeroLocusCn P.1}
      have hex_chart : ∀ z' ∈ V_good, ∃ (W : Set (Cn (n - 1))) (O : Set (Cn (n - m)))
          (φ : Cn (n - m) → Cn (n - 1)) (ψ : Cn (n - 1) → Cn (n - m)),
          IsOpen W ∧ z' ∈ W ∧ IsOpen O ∧ DifferentiableOn ℂ φ O ∧ DifferentiableOn ℂ ψ W ∧
          φ '' O = {w' | inc w' ∈ affineCone Y} ∩ W ∧ (∀ u ∈ O, ψ (φ u) = u) ∧
          (∀ u ∈ O, φ u ∈ W) ∧ (∀ u ∈ O, inc (φ u) ∈ affineCone Y) ∧
          (∀ u ∈ O, ProjCn.mk (inc (φ u)) (insertCoord_one_ne_zero k (φ u)) ∉ Y_sing) ∧
          (∀ u ∈ O, inc (φ u) ∈ mvZeroLocusCn P.1) := by
        intro z' ⟨hz_cone, hz_nsing, hz_P⟩
        let y : ProjCn n := ProjCn.mk (inc z') (insertCoord_one_ne_zero k z')
        have hyY : y ∈ Y := hz_cone.2
        have hzc : ∃ c_y : ℂ, c_y ≠ 0 ∧ inc z' = c_y • y.rep := by
          have hz_sub : inc z' ∈ y.submodule :=
            (ProjCn.mem_submodule_iff (insertCoord_one_ne_zero k z')).mp rfl
          let yP : Projectivization ℂ (Cn n) := y
          have hzP : inc z' ∈ Projectivization.submodule yP := hz_sub
          rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hzP
          obtain ⟨c_y, hc_y⟩ := hzP
          refine ⟨c_y, ?_, hc_y.symm⟩
          rintro rfl; simp at hc_y; exact insertCoord_one_ne_zero k z' hc_y.symm
        obtain ⟨c_y, hc_y0, hzy_eq⟩ := hzc
        have hy_rep_P : y.rep ∈ mvZeroLocusCn P.1 := by
          have hinv : c_y⁻¹ • inc z' = y.rep := by rw [hzy_eq, inv_smul_smul₀ hc_y0]
          rw [← hinv]
          exact hcone_P c_y⁻¹ (inv_ne_zero hc_y0) (inc z') hz_P
        obtain ⟨hman_rep, hreg_y⟩ := hreg y hyY hz_nsing
        have hman_z : IsComplexManifoldAt (n - m + 1) (affineCone Y) (inc z') := by
          rw [hzy_eq]
          exact (isComplexManifoldAt_smul_iff hc_y0 (fun w => affineCone_smul_iff Y hc_y0 w)
            y.rep).mp hman_rep
        have hslice := slice_isComplexManifoldAt_of_cone k z' hcone_Y hman_z
        obtain ⟨_, W₀, O₀, φ₀, ψ₀, hW₀o, hz'W₀, hO₀o, hφ₀, hψ₀, himg₀, hleft₀⟩ := hslice
        obtain ⟨heq_f_cone, _, _⟩ :=
          hreg_y P.1 ((hS_min_eq P.1).mp P.2) hy_rep_P (f₀ P) (d₀ P)
            (fun a => (hf₀_hom P a).1) (hf₀_span P)
        have hP_eq_f : {w : Cn n | ∀ a : Fin (s₀ P), MvPolynomial.eval (fun j => w j) (f₀ P a) = 0} =
            mvZeroLocusCn P.1 := by
          ext w
          simp only [mvZeroLocusCn, Set.mem_ofPred_eq]
          rw [hf₀_span P]
          constructor
          · intro hw g hg
            refine Submodule.span_induction (fun g hg' => ?_) (by simp)
              (fun _ _ _ _ hp₁ hp₂ => by simp [hp₁, hp₂])
              (fun _ _ _ hp => by simp [smul_eq_mul, hp]) hg
            rcases hg' with ⟨a, rfl⟩
            exact hw a
          · intro hw a
            exact hw (f₀ P a) (Ideal.subset_span ⟨a, rfl⟩)
        rw [hP_eq_f] at heq_f_cone
        have heq_z : mvZeroLocusCn P.1 =ᶠ[𝓝 (inc z')] affineCone Y := by
          have hsc : Filter.Tendsto (fun w : Cn n => c_y⁻¹ • w) (𝓝 (inc z')) (𝓝 y.rep) := by
            have h0 : c_y⁻¹ • inc z' = y.rep := by rw [hzy_eq, inv_smul_smul₀ hc_y0]
            rw [← h0]
            exact (continuous_id.const_smul c_y⁻¹).continuousAt
          have hev := hsc.eventually heq_f_cone
          refine hev.mono fun w hw => ?_
          have hL : (c_y⁻¹ • w ∈ mvZeroLocusCn P.1) = (w ∈ mvZeroLocusCn P.1) := propext ⟨fun h => by
            have := hcone_P c_y hc_y0 _ h; rwa [smul_inv_smul₀ hc_y0] at this,
            fun h => hcone_P c_y⁻¹ (inv_ne_zero hc_y0) _ h⟩
          have hR : (c_y⁻¹ • w ∈ affineCone Y) = (w ∈ affineCone Y) :=
            propext (affineCone_smul_iff Y (inv_ne_zero hc_y0) w)
          change (c_y⁻¹ • w ∈ mvZeroLocusCn P.1) = (c_y⁻¹ • w ∈ affineCone Y) at hw
          rwa [hL, hR] at hw
        obtain ⟨V_P, hV_P_mem, hV_P_eq⟩ := Filter.eventually_iff_exists_mem.mp heq_z
        obtain ⟨U_P₀, hU_P₀_sub, hU_P₀_open, hz_U_P₀⟩ := mem_nhds_iff.mp hV_P_mem
        let U_P : Set (Cn (n - 1)) := inc ⁻¹' U_P₀
        have hU_P_open : IsOpen U_P := hU_P₀_open.preimage hinc_cont
        have hz'_U_P : z' ∈ U_P := hz_U_P₀
        let U_shr : Set (Cn (n - 1)) := U_sing ∩ U_P
        have hU_shr_open : IsOpen U_shr := hU_sing_open.inter hU_P_open
        have hz'_U_shr : z' ∈ U_shr := ⟨hz_nsing, hz'_U_P⟩
        let W : Set (Cn (n - 1)) := W₀ ∩ U_shr
        let O : Set (Cn (n - m)) := {u ∈ O₀ | φ₀ u ∈ U_shr}
        have hWo : IsOpen W := hW₀o.inter hU_shr_open
        have hOo : IsOpen O := hφ₀.continuousOn.isOpen_inter_preimage hO₀o hU_shr_open
        refine ⟨W, O, φ₀, ψ₀, hWo, ⟨hz'W₀, hz'_U_shr⟩, hOo,
          hφ₀.mono (fun _ hu => hu.1), hψ₀.mono Set.inter_subset_left, ?_,
          fun u hu => hleft₀ u hu.1, ?_, ?_, ?_, ?_⟩
        · ext w'
          constructor
          · rintro ⟨u, ⟨huO₀, huU⟩, rfl⟩
            have hφ_XW : φ₀ u ∈ {w' | inc w' ∈ affineCone Y} ∩ W₀ := by
              rw [← himg₀]; exact ⟨u, huO₀, rfl⟩
            exact ⟨hφ_XW.1, hφ_XW.2, huU⟩
          · rintro ⟨hw'_cone, hw'W₀, hw'U⟩
            have hw'_mem : w' ∈ {w' | inc w' ∈ affineCone Y} ∩ W₀ := ⟨hw'_cone, hw'W₀⟩
            rw [← himg₀] at hw'_mem
            obtain ⟨u, huO₀, rfl⟩ := hw'_mem
            exact ⟨u, ⟨huO₀, hw'U⟩, rfl⟩
        · intro u ⟨huO₀, huU⟩
          have hφ_XW : φ₀ u ∈ {w' | inc w' ∈ affineCone Y} ∩ W₀ := by
            rw [← himg₀]; exact ⟨u, huO₀, rfl⟩
          exact ⟨hφ_XW.2, huU⟩
        · intro u ⟨huO₀, _⟩
          have hφ_XW : φ₀ u ∈ {w' | inc w' ∈ affineCone Y} ∩ W₀ := by
            rw [← himg₀]; exact ⟨u, huO₀, rfl⟩
          exact hφ_XW.1
        · intro u ⟨_, huU⟩
          exact huU.1
        · intro u ⟨huO₀, huU⟩
          have hφ_XW : φ₀ u ∈ {w' | inc w' ∈ affineCone Y} ∩ W₀ := by
            rw [← himg₀]; exact ⟨u, huO₀, rfl⟩
          exact (hV_P_eq (inc (φ₀ u)) (hU_P₀_sub huU.2)).mpr hφ_XW.1
      let W_fn : Cn (n - 1) → Set (Cn (n - 1)) := fun z' =>
        if h : z' ∈ V_good then (hex_chart z' h).choose else ∅
      have hW_open : ∀ z', IsOpen (W_fn z') := fun z' => by
        by_cases h : z' ∈ V_good
        · simp only [W_fn, h, ↓reduceDIte]
          exact (hex_chart z' h).choose_spec.choose_spec.choose_spec.choose_spec.1
        · simp only [W_fn, h, ↓reduceDIte]; exact isOpen_empty
      obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable W_fn hW_open
      let s_piece : Cn (n - 1) → Fin m → Set E := fun z' j₀ =>
        if h : z' ∈ V_good then
          let φ := (hex_chart z' h).choose_spec.choose_spec.choose
          let Φ := sardSliceMap hm1 Q P_sub hPQ bP eQ k φ j₀
          let O := (hex_chart z' h).choose_spec.choose
          let D_open : Set E := {x : E | (splitDomEquiv hm1 (n - m) j₀ x).2 ∈ O ∧
            bP.coord j₀ (complProjP hPQ (insertCoord k 1 (φ (splitDomEquiv hm1 (n - m) j₀ x).2))) ≠ 0}
          let s_crit : Set E := {x ∈ D_open |
            2 ≤ Module.finrank ℂ ↥((gChart (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x))).subspace ⊓
              LinearMap.ker (fderiv ℂ (fun w : Cn n => Cn.mk fun a : Fin (s₀ P) =>
                MvPolynomial.eval (fun j => w j) (f₀ P a))
                (insertCoord k 1 (φ (splitDomEquiv hm1 (n - m) j₀ x).2))).toLinearMap)}
          Φ '' s_crit
        else ∅
      refine ⟨T ∩ V_good, s_piece, hT_count.mono Set.inter_subset_left, ?_, ?_⟩
      · intro z' ⟨_, hz'⟩ j₀
        simp only [s_piece, hz', ↓reduceDIte]
        have hspec := (hex_chart z' hz').choose_spec.choose_spec.choose_spec.choose_spec
        exact sard_null_of_slice_chart hm1 hmn Q P_sub hPQ bP eQ P.1 (f₀ P) (d₀ P) (hf₀_hom P)
          hreg_P k _ _ _ _ hspec.2.2.1 hspec.1 hspec.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.1
          hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.2.1
          hspec.2.2.2.2.2.2.2.2.2.2 hcone_P j₀
      · intro y_E ⟨hy_E_U₀, _⟩ y ⟨hyS, hyP⟩ hfin_ge hy_k
        let A := eChart y_E
        let S := gChart A
        have hS_nsing : S ∉ Z_sing := hy_E_U₀
        rw [← hf₀_span P] at hyP
        have hyP_cone : y.rep ∈ mvZeroLocusCn P.1 :=
          (mem_projOfSet_of_cone hcone_P y).mp hyP
        have hy_cone : y.rep ∈ insert (0 : Cn n) (affineCone Y) := by
          obtain ⟨kY, P_Y, _, _, hXeq⟩ := hY_alg.isHomogAlgebraicSet_insert_zero_affineCone
          rw [hXeq]
          intro i
          refine hyP_cone (P_Y i) (((hS_min_eq P.1).mp P.2).1.2 ?_)
          intro z₀ hz₀
          rw [hXeq] at hz₀
          exact hz₀ i
        have hyY : y ∈ Y := by
          rcases hy_cone with h0 | hy_ac
          · exact absurd h0 y.rep_nonzero
          · simpa only [affineCone, Set.mem_ofPred_eq, y.mk_rep] using hy_ac.2
        let z : Cn n := (y.rep k)⁻¹ • y.rep
        let z' : Cn (n - 1) := dropCoordCLM k z
        have hz_eq : inc z' = z := by
          dsimp only [inc, z']
          have hzk1 : z k = 1 := by simp [z, inv_mul_cancel₀ hy_k]
          have h1 := insertCoord_dropCoordCLM k z
          rwa [hzk1] at h1
        have hz_cone : inc z' ∈ affineCone Y := by
          rw [hz_eq]
          exact (affineCone_smul_iff Y (inv_ne_zero hy_k) y.rep).mpr ⟨y.rep_nonzero, by simpa using hyY⟩
        have hz_mk : ProjCn.mk (inc z') (insertCoord_one_ne_zero k z') = y := by
          rw [ProjCn.mem_submodule_iff]
          rw [hz_eq]
          exact Submodule.smul_mem _ _ ((ProjCn.mem_submodule_iff y.rep_nonzero).mp y.mk_rep)
        have hy_nsing : y ∉ Y_sing := by
          intro hy_sing
          have h_emp := hZ_sing_def S hS_nsing
          exact (Set.ext_iff.mp h_emp y).mp ⟨hyS, hy_sing⟩
        have hz_P : inc z' ∈ mvZeroLocusCn P.1 := by
          rw [hz_eq]
          exact hcone_P (y.rep k)⁻¹ (inv_ne_zero hy_k) y.rep hyP_cone
        have hz'_good : z' ∈ V_good := ⟨hz_cone, hz_mk.symm ▸ hy_nsing, hz_P⟩
        have hz'_mem_cov : z' ∈ ⋃ w' : Cn (n - 1), W_fn w' := by
          refine Set.mem_iUnion.mpr ⟨z', ?_⟩
          simp only [W_fn, hz'_good, ↓reduceDIte]
          exact (hex_chart z' hz'_good).choose_spec.choose_spec.choose_spec.choose_spec.2.1
        rw [← hT_cov] at hz'_mem_cov
        obtain ⟨w', hw'T, hz'Ww'⟩ := Set.mem_iUnion₂.mp hz'_mem_cov
        have hw'_good : w' ∈ V_good := by
          by_contra hnot
          simp only [W_fn, hnot, ↓reduceDIte, Set.mem_empty_iff_false] at hz'Ww'
        have hz'W : z' ∈ (hex_chart w' hw'_good).choose := by
          simpa only [W_fn, hw'_good, ↓reduceDIte] using hz'Ww'
        have himg_w' :=
          (hex_chart w' hw'_good).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
        have hzw' : z' ∈ {u' | inc u' ∈ affineCone Y} ∩ (hex_chart w' hw'_good).choose :=
          ⟨hz_cone, hz'W⟩
        rw [← himg_w'] at hzw'
        obtain ⟨u, huO, hφu_eq⟩ := hzw'
        have hz_sub_S : z ∈ S.subspace :=
          S.subspace.smul_mem _ ((mem_projOfSet_gr_iff S y).mp hyS)
        have hzP_ne : complProjP hPQ z ≠ 0 := by
          intro h0
          obtain ⟨p_z, hp_z⟩ := (Grassmannian.mem_graphChart_iff hmn.le Q P_sub hPQ A z).mp hz_sub_S
          have hP_eq : complProjP hPQ z = p_z := by rw [hp_z]; exact complProjP_add hPQ p_z (A p_z)
          rw [hP_eq] at h0
          have hz0 : z = 0 := by simp [hp_z, h0]
          rw [← hz_eq] at hz0
          exact insertCoord_one_ne_zero k z' hz0
        have hex_j₀ : ∃ j₀ : Fin m, bP.coord j₀ (complProjP hPQ z) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hzP_ne
          rw [← bP.sum_repr (complProjP hPQ z)]
          simp only [← Module.Basis.coord_apply]
          simp [hall]
        obtain ⟨j₀, hj₀⟩ := hex_j₀
        let em : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
        let j_sub : Fin (m - 1) → Fin m := fun r => em.symm ((em j₀).succAbove r)
        let A' : Fin (m - 1) → Cn (n - m) := fun r => eQ (A (bP (j_sub r)))
        let x : E := (splitDomEquiv hm1 (n - m) j₀).symm (A', u)
        let Φ := sardSliceMap hm1 Q P_sub hPQ bP eQ k
          (hex_chart w' hw'_good).choose_spec.choose_spec.choose j₀
        have hΦx_eq : Φ x = y_E := by
          have hx_split : splitDomEquiv hm1 (n - m) j₀ x = (A', u) :=
            ContinuousLinearEquiv.apply_symm_apply _ _
          have hζu : insertCoord k 1 ((hex_chart w' hw'_good).choose_spec.choose_spec.choose u) = z := by
            change inc ((hex_chart w' hw'_good).choose_spec.choose_spec.choose u) = z
            rw [hφu_eq, hz_eq]
          obtain ⟨p_z, hp_z⟩ := (Grassmannian.mem_graphChart_iff hmn.le Q P_sub hPQ A z).mp hz_sub_S
          have hzP_eq : complProjP hPQ z = p_z := by rw [hp_z]; exact complProjP_add hPQ p_z (A p_z)
          have hzQ_eq : complProjQ hPQ z = A p_z := by rw [hp_z]; exact complProjQ_add hPQ p_z (A p_z)
          have hzQ_AP : complProjQ hPQ z = A (complProjP hPQ z) := by rw [hzQ_eq, hzP_eq]
          have hP_decomp : complProjP hPQ z =
              bP.coord j₀ (complProjP hPQ z) • bP j₀ +
                ∑ r : Fin (m - 1), bP.coord (j_sub r) (complProjP hPQ z) • bP (j_sub r) := by
            conv_lhs =>
              rw [← bP.sum_repr (complProjP hPQ z)]
              simp only [← Module.Basis.coord_apply]
            have hsum_em : ∑ j : Fin m, bP.coord j (complProjP hPQ z) • bP j =
                ∑ i : Fin ((m - 1) + 1), bP.coord (em.symm i) (complProjP hPQ z) • bP (em.symm i) :=
              Fintype.sum_equiv em (fun j => bP.coord j (complProjP hPQ z) • bP j)
                (fun i => bP.coord (em.symm i) (complProjP hPQ z) • bP (em.symm i))
                (fun j => by simp)
            rw [hsum_em, Fin.sum_univ_succAbove _ (em j₀)]
            simp only [Equiv.symm_apply_apply, j_sub]
          have ha_eq : (bP.coord j₀ (complProjP hPQ z))⁻¹ •
              (eQ (complProjQ hPQ z) -
                ∑ r : Fin (m - 1), bP.coord (j_sub r) (complProjP hPQ z) • A' r) = eQ (A (bP j₀)) := by
            have heQ_lin : eQ (complProjQ hPQ z) =
                bP.coord j₀ (complProjP hPQ z) • eQ (A (bP j₀)) +
                  ∑ r : Fin (m - 1), bP.coord (j_sub r) (complProjP hPQ z) • A' r := by
              rw [hzQ_AP]
              conv_lhs => rw [hP_decomp]
              simp only [map_add, map_sum, map_smul, A']
            rw [heQ_lin, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hj₀, one_smul]
          have hΦ_val : Φ x = (splitDomEquiv hm1 (n - m) j₀).symm (A', eQ (A (bP j₀))) := by
            dsimp only [Φ, sardSliceMap]
            rw [hx_split]
            dsimp only
            rw [hζu]
            change (splitDomEquiv hm1 (n - m) j₀).symm (A',
              (bP.coord j₀ (complProjP hPQ z))⁻¹ •
                (eQ (complProjQ hPQ z) -
                  ∑ r : Fin (m - 1), bP.coord (j_sub r) (complProjP hPQ z) • A' r)) = _
            rw [ha_eq]
          have hchart_eq : chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x) = A := by
            apply ContinuousLinearMap.coe_inj.mp
            apply bP.ext
            intro j
            change (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x)) (bP j) = A (bP j)
            apply eQ.injective
            rw [chartEquiv_apply_basis, hΦ_val]
            by_cases hj : j = j₀
            · subst hj
              rw [chartMatEquiv_splitDom_symm_self]
            · have hij : em j ≠ em j₀ := fun h => hj (em.injective h)
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
              have hj_sub : j_sub r = j := by
                dsimp only [j_sub]; rw [hr, em.symm_apply_apply]
              rw [← hj_sub, chartMatEquiv_splitDom_symm_succAbove]
          exact eChart.injective hchart_eq
        refine ⟨w', ⟨hw'T, hw'_good⟩, j₀, ?_⟩
        simp only [s_piece, hw'_good, ↓reduceDIte]
        refine ⟨x, ⟨?_, ?_⟩, hΦx_eq⟩
        · refine ⟨?_, ?_⟩
          · change (splitDomEquiv hm1 (n - m) j₀ x).2 ∈ (hex_chart w' hw'_good).choose_spec.choose
            rw [ContinuousLinearEquiv.apply_symm_apply]
            exact huO
          · change bP.coord j₀ (complProjP hPQ (inc
              ((hex_chart w' hw'_good).choose_spec.choose_spec.choose
                (splitDomEquiv hm1 (n - m) j₀ x).2))) ≠ 0
            rw [ContinuousLinearEquiv.apply_symm_apply, hφu_eq, hz_eq]
            exact hj₀
        · have hx2 : (splitDomEquiv hm1 (n - m) j₀ x).2 = u := by
            rw [ContinuousLinearEquiv.apply_symm_apply]
          have hΦ_eq_S : gChart (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x)) = S := by
            rw [hΦx_eq]
          change 2 ≤ Module.finrank ℂ ↥((gChart (chartEquiv hmn.le Q P_sub hPQ bP eQ (Φ x))).subspace ⊓
            LinearMap.ker (fderiv ℂ (fun w : Cn n => Cn.mk fun a : Fin (s₀ P) =>
              MvPolynomial.eval (fun j => w j) (f₀ P a))
              (inc ((hex_chart w' hw'_good).choose_spec.choose_spec.choose
                (splitDomEquiv hm1 (n - m) j₀ x).2))).toLinearMap)
          rw [hΦ_eq_S, hx2, hφu_eq, hz_eq]
          dsimp only [z]
          rw [ker_fderiv_mvPoly_smul_eq (hf₀_hom P) (inv_ne_zero hy_k) y.rep]
          exact hfin_ge
    let T_k : Fin n → Set (Cn (n - 1)) := fun k => (h_k_null k).choose
    let s_k : ∀ k : Fin n, Cn (n - 1) → Fin m → Set E := fun k => (h_k_null k).choose_spec.choose
    have hcov_P : U₀_E ∩ eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P)) ⊆
        ⋃ k : Fin n, ⋃ z' ∈ T_k k, ⋃ j₀ : Fin m, s_k k z' j₀ := by
      intro y_E hy_E
      obtain ⟨y, hy_mem, hfin_ge⟩ := hy_E.2
      have hk_ex : ∃ k : Fin n, y.rep k ≠ 0 := by
        by_contra hall; push Not at hall; exact y.rep_nonzero (Cn.ext hall)
      obtain ⟨k, hy_k⟩ := hk_ex
      obtain ⟨z', hz'T, j₀, hj₀⟩ :=
        (h_k_null k).choose_spec.choose_spec.2.2 y_E hy_E y hy_mem hfin_ge hy_k
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨z', hz'T, Set.mem_iUnion.mpr ⟨j₀, hj₀⟩⟩⟩
    have hnull_k : ∀ k : Fin n, μ (⋃ z' ∈ T_k k, ⋃ j₀ : Fin m, s_k k z' j₀) = 0 := fun k => by
      rw [MeasureTheory.measure_biUnion_null_iff (h_k_null k).choose_spec.choose_spec.1]
      intro z' hz'
      rw [MeasureTheory.measure_iUnion_null_iff]
      intro j₀
      exact (h_k_null k).choose_spec.choose_spec.2.1 z' hz' j₀
    exact MeasureTheory.measure_mono_null hcov_P
      ((MeasureTheory.measure_iUnion_null_iff).mpr hnull_k)
  have hunion_null : μ (U₀_E ∩ ⋃ P : S_min_fin, eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P))) = 0 := by
    rw [Set.inter_iUnion, MeasureTheory.measure_iUnion_null_iff]
    exact hP_null
  have hex_good : ∃ y_E ∈ U₀_E,
      y_E ∉ ⋃ P : S_min_fin, eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P)) := by
    by_contra hnone
    push Not at hnone
    have hsub : U₀_E ⊆ U₀_E ∩ ⋃ P : S_min_fin, eChart ⁻¹' (gChart ⁻¹' critLocus (m := m) (f₀ P)) :=
      fun y_E hy => ⟨hy, hnone y_E hy⟩
    have h0 : μ U₀_E = 0 := MeasureTheory.measure_mono_null hsub hunion_null
    exact hμ_pos.ne' h0
  obtain ⟨y_E, hy_E_U₀, hy_E_ncrit⟩ := hex_good
  refine ⟨gChart (eChart y_E), hy_E_U₀, fun P hP_crit => ?_⟩
  exact hy_E_ncrit (Set.mem_iUnion.mpr ⟨P, hP_crit⟩)

/-! ### Core (b): Bertini–Kleiman transversality -/

/-- Standard-library theorem discharging `Catlin.Cited.projectiveGeneric_core_b`:
for a pure `(n - m)`-dimensional projective algebraic set `Y ⊆ ℙ(ℂⁿ)` (`1 ≤ m ≤ n`), outside a
`ProjectiveGeneric.IsProperZariskiClosed` subset `Z ⊆ Gr(m, n)`, the intersection `ℙ(S) ∩ Y` is
finite and consists solely of smooth points of `Y` at which `T_y Y ⊓ T_y ℙ(S) = ⊥`. -/
theorem projectiveGeneric_core_b_std {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsPureProjAlgebraicSet (n - m) Y) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      {S : Gr m n | ¬ ((projOfSet (S : Set (Cn n)) ∩ Y).Finite ∧
        ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
          projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥)} ⊆ Z := by
  classical
  by_cases hm_n : m = n
  · subst hm_n
    refine ⟨∅, ProjectiveGeneric.isProperZariskiClosed_empty hmn, fun S hS => ?_⟩
    rw [Nat.sub_self] at hY
    exact False.elim (hS (bertini_case_m_eq_n hm1 hY S))
  · by_cases hm_one : m = 1
    · subst hm_one
      refine ⟨∅, ProjectiveGeneric.isProperZariskiClosed_empty hmn, fun S hS => ?_⟩
      exact False.elim (hS (bertini_case_m_eq_one hmn hY S))
    · have hm2 : 2 ≤ m := by omega
      have hmn_lt : m < n := lt_of_le_of_ne hmn hm_n
      obtain ⟨Y_sing, hY_sing_alg, hY_sing_dim, hgen_all, hreg⟩ := exists_singularLocus_of_pure hY
      let Z_sing : Set (Gr m n) := {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y_sing).Nonempty}
      have hY_sing_dim_lt :
          projDimWithBot Y_sing + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) := by
        have h1 : projDimWithBot Y_sing + ((m - 1 : ℕ) : WithBot ℕ) <
            ((n - m : ℕ) : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) :=
          WithBot.add_lt_add_right (by simp) hY_sing_dim
        have h2 : ((n - m : ℕ) : WithBot ℕ) + ((m - 1 : ℕ) : WithBot ℕ) =
            ((n - 1 : ℕ) : WithBot ℕ) := by
          rw [← Nat.cast_add, show n - m + (m - 1) = n - 1 by omega]
        exact h1.trans_eq h2
      have hZ_sing : ProjectiveGeneric.IsProperZariskiClosed Z_sing :=
        isProperZariskiClosed_inter_nonempty_of_dim_lt hm1 hmn_lt.le hY_sing_alg hY_sing_dim_lt
      have hZ_sing_def : ∀ S : Gr m n, S ∉ Z_sing → projOfSet (S : Set (Cn n)) ∩ Y_sing = ∅ :=
        fun _ hS => Set.not_nonempty_iff_eq_empty.mp hS
      have hS_min_fin : (coneVanishingIdeal Y).minimalPrimes.Finite :=
        Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
      let S_min_fin : Finset (Ideal (MvPolynomial (Fin n) ℂ)) := hS_min_fin.toFinset
      have hS_min_eq : ∀ P, P ∈ S_min_fin ↔ P ∈ (coneVanishingIdeal Y).minimalPrimes :=
        fun P => hS_min_fin.mem_toFinset
      let s₀ : S_min_fin → ℕ := fun P => (hgen_all P.1 ((hS_min_eq P.1).mp P.2)).choose
      let f₀ : ∀ P : S_min_fin, Fin (s₀ P) → MvPolynomial (Fin n) ℂ :=
        fun P => (hgen_all P.1 ((hS_min_eq P.1).mp P.2)).choose_spec.choose
      let d₀ : ∀ P : S_min_fin, Fin (s₀ P) → ℕ :=
        fun P => (hgen_all P.1 ((hS_min_eq P.1).mp P.2)).choose_spec.choose_spec.choose
      have hf₀_hom : ∀ (P : S_min_fin) (a : Fin (s₀ P)), (f₀ P a).IsHomogeneous (d₀ P a) ∧ 1 ≤ d₀ P a :=
        fun P => (hgen_all P.1 ((hS_min_eq P.1).mp P.2)).choose_spec.choose_spec.choose_spec.1
      have hf₀_span : ∀ P : S_min_fin, P.1 = Ideal.span (Set.range (f₀ P)) :=
        fun P => (hgen_all P.1 ((hS_min_eq P.1).mp P.2)).choose_spec.choose_spec.choose_spec.2
      have hreg_sard : ∀ y ∈ Y, y ∉ Y_sing →
          IsComplexManifoldAt (n - m + 1) (affineCone Y) y.rep ∧
          (∀ P ∈ (coneVanishingIdeal Y).minimalPrimes, y.rep ∈ mvZeroLocusCn P →
            ∀ {s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℂ) (d : Fin s → ℕ),
              (∀ a : Fin s, (f a).IsHomogeneous (d a)) →
              P = Ideal.span (Set.range f) →
              {z : Cn n | ∀ a : Fin s, MvPolynomial.eval (fun j => z j) (f a) = 0} =ᶠ[𝓝 y.rep]
                affineCone Y ∧
              Submodule.span ℂ (holCurveTangentSet (affineCone Y) y.rep) =
                LinearMap.ker (fderiv ℂ (fun z : Cn n =>
                  Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap ∧
              Module.finrank ℂ (LinearMap.ker (fderiv ℂ (fun z : Cn n =>
                Cn.mk fun a : Fin s => MvPolynomial.eval (fun j => z j) (f a)) y.rep).toLinearMap) =
                n - m + 1) := by
        intro y hyY hy_nsing
        obtain ⟨_, hman, _, hP_data⟩ := hreg y hyY hy_nsing
        refine ⟨hman, fun P hP hyP {s} f d hf hd => ?_⟩
        obtain ⟨h1, h2, h3, _⟩ := hP_data P hP hyP f d hf hd
        exact ⟨h1, h2, h3⟩
      obtain ⟨S₀, hS₀_sing, hS₀_crit⟩ := exists_good_plane_not_mem_sing_union_crit hm2 hmn_lt
        hY.1 hY_sing_alg.isClosed hZ_sing hZ_sing_def S_min_fin hS_min_eq
        s₀ f₀ d₀ hf₀_hom hf₀_span hreg_sard
      let Z : Set (Gr m n) := Z_sing ∪ ⋃ P : S_min_fin, critLocus (m := m) (f₀ P)
      have hZ_union_cl : ∀ t : Finset S_min_fin,
          ProjectiveGeneric.IsZariskiClosed (⋃ P ∈ t, critLocus (m := m) (f₀ P)) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simpa using ProjectiveGeneric.isZariskiClosed_empty m n
        | @insert P t _ ih =>
          rw [Finset.set_biUnion_insert]
          exact (isZariskiClosed_critLocus hm2 (f₀ P) (d₀ P) (hf₀_hom P)).union ih
      have hZ_crit_cl : ProjectiveGeneric.IsZariskiClosed
          (⋃ P : S_min_fin, critLocus (m := m) (f₀ P)) := by
        have heq : (⋃ P : S_min_fin, critLocus (m := m) (f₀ P)) =
            ⋃ P ∈ (Finset.univ : Finset S_min_fin), critLocus (m := m) (f₀ P) := by
          ext S; simp
        rw [heq]
        exact hZ_union_cl Finset.univ
      have hZ_prop : ProjectiveGeneric.IsProperZariskiClosed Z := by
        refine ⟨hZ_sing.1.union hZ_crit_cl, fun hUniv => ?_⟩
        have hmem : S₀ ∈ Z := hUniv ▸ Set.mem_univ S₀
        rcases hmem with h1 | h2
        · exact hS₀_sing h1
        · obtain ⟨P, hP⟩ := Set.mem_iUnion.mp h2
          exact hS₀_crit P hP
      refine ⟨Z, hZ_prop, fun S hS_not_mem => ?_⟩
      by_contra hS_notZ
      have hS_nsing : S ∉ Z_sing := fun h => hS_notZ (Or.inl h)
      have hS_ncrit : ∀ P : S_min_fin, S ∉ critLocus (m := m) (f₀ P) :=
        fun P h => hS_notZ (Or.inr (Set.mem_iUnion.mpr ⟨P, h⟩))
      apply hS_not_mem
      have hpt : ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
          projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥ := by
        intro y ⟨hyS, hyY⟩
        have hy_nsing : y ∉ Y_sing := fun hy_sing =>
          (Set.ext_iff.mp (hZ_sing_def S hS_nsing) y).mp ⟨hyS, hy_sing⟩
        obtain ⟨hsmooth, _, ⟨P, ⟨hP_min, hyP⟩, _⟩, hP_data⟩ := hreg y hyY hy_nsing
        let P' : S_min_fin := ⟨P, (hS_min_eq P).mpr hP_min⟩
        obtain ⟨_, htan, hfin_ker, _⟩ :=
          hP_data P hP_min hyP (f₀ P') (d₀ P') (fun a => (hf₀_hom P' a).1) (hf₀_span P')
        refine ⟨hsmooth, ?_⟩
        have hy_zero : y ∈ projOfSet (mvZeroLocusCn (Ideal.span (Set.range (f₀ P')))) := by
          rw [← hf₀_span P']
          exact ⟨y.rep, y.rep_nonzero, hyP, y.mk_rep⟩
        have hfin_lt : Module.finrank ℂ ↥(S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
            Cn.mk fun a : Fin (s₀ P') => MvPolynomial.eval (fun j => w j) (f₀ P' a)) y.rep).toLinearMap) < 2 := by
          by_contra hge
          push Not at hge
          exact hS_ncrit P' ⟨y, ⟨hyS, hy_zero⟩, hge⟩
        exact projTangentSpace_inf_eq_bot_of_finrank_lt_two S hyS
          (submodule_le_ker_fderiv_of_mem hyY htan) (by unfold projTangentSpace; rw [htan]) hfin_lt
      refine ⟨?_, hpt⟩
      refine finite_of_closed_isolated_cone ((isProjectiveAlgebraicSet_projOfSet_gr S).inter hY.1).isClosed ?_
      intro y₀ ⟨hy₀S, hy₀Y⟩
      have hy₀_nsing : y₀ ∉ Y_sing := fun hy_sing =>
        (Set.ext_iff.mp (hZ_sing_def S hS_nsing) y₀).mp ⟨hy₀S, hy_sing⟩
      obtain ⟨_, _, ⟨P, ⟨hP_min, hy₀P⟩, _⟩, hP_data⟩ := hreg y₀ hy₀Y hy₀_nsing
      let P' : S_min_fin := ⟨P, (hS_min_eq P).mpr hP_min⟩
      obtain ⟨_, htan, hfin_ker, idx₀, hsurj₀, hcut₀⟩ :=
        hP_data P hP_min hy₀P (f₀ P') (d₀ P') (fun a => (hf₀_hom P' a).1) (hf₀_span P')
      have hy₀_zero : y₀ ∈ projOfSet (mvZeroLocusCn (Ideal.span (Set.range (f₀ P')))) := by
        rw [← hf₀_span P']
        exact ⟨y₀.rep, y₀.rep_nonzero, hy₀P, y₀.mk_rep⟩
      have hfin_lt : Module.finrank ℂ ↥(S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
          Cn.mk fun a : Fin (s₀ P') => MvPolynomial.eval (fun j => w j) (f₀ P' a)) y₀.rep).toLinearMap) < 2 := by
        by_contra hge
        push Not at hge
        exact hS_ncrit P' ⟨y₀, ⟨hy₀S, hy₀_zero⟩, hge⟩
      have hy₀_sub_S : y₀.submodule ≤ S.subspace := by
        have hy₀_rep : y₀.rep ∈ S.subspace := (mem_projOfSet_gr_iff S y₀).mp hy₀S
        let yP : Projectivization ℂ (Cn n) := y₀
        change Projectivization.submodule yP ≤ S.subspace
        rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
        exact hy₀_rep
      have hy₀_sub_ker := submodule_le_ker_fderiv_of_mem hy₀Y htan
      have hy₀_fin : Module.finrank ℂ y₀.submodule = 1 := by
        let yP : Projectivization ℂ (Cn n) := y₀
        change Module.finrank ℂ (Projectivization.submodule yP) = 1
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton yP.rep_nonzero
      have hle_inf : y₀.submodule ≤ S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
          Cn.mk fun a : Fin (s₀ P') => MvPolynomial.eval (fun j => w j) (f₀ P' a)) y₀.rep).toLinearMap :=
        le_inf hy₀_sub_S hy₀_sub_ker
      have hfin_inf_ge : 1 ≤ Module.finrank ℂ ↥(S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
          Cn.mk fun a : Fin (s₀ P') => MvPolynomial.eval (fun j => w j) (f₀ P' a)) y₀.rep).toLinearMap) := by
        rw [← hy₀_fin]
        exact Submodule.finrank_mono hle_inf
      have htrans : S.subspace ⊓ LinearMap.ker (fderiv ℂ (fun w : Cn n =>
          Cn.mk fun a : Fin (s₀ P') => MvPolynomial.eval (fun j => w j) (f₀ P' a)) y₀.rep).toLinearMap =
          y₀.submodule :=
        (Submodule.eq_of_le_of_finrank_eq hle_inf (by omega)).symm
      let ec : Fin (m - 1) ≃ Fin (n - (n - m + 1)) := finCongr (by omega)
      let idx : Fin (m - 1) → Fin (s₀ P') := fun r => idx₀ (ec r)
      have hsurj : Function.Surjective (fderiv ℂ (fun z : Cn n =>
          Cn.mk fun r : Fin (m - 1) => MvPolynomial.eval (fun j => z j) (f₀ P' (idx r))) y₀.rep) := by
        intro y_sub
        let y₀_sub : Cn (n - (n - m + 1)) := Cn.mk fun r' => y_sub (ec.symm r')
        obtain ⟨v, hv⟩ := hsurj₀ y₀_sub
        refine ⟨v, Cn.ext fun r => ?_⟩
        rw [fderiv_mvPolynomial_mk_apply]
        have hv_r := congrArg (fun u : Cn (n - (n - m + 1)) => u (ec r)) hv
        rw [fderiv_mvPolynomial_mk_apply] at hv_r
        change fderiv ℂ (fun z : Cn n => MvPolynomial.eval (fun j => z j) (f₀ P' (idx₀ (ec r))))
          y₀.rep v = y_sub (ec.symm (ec r)) at hv_r
        simpa [idx] using hv_r
      have hcut : {z : Cn n | ∀ r : Fin (m - 1), MvPolynomial.eval (fun j => z j) (f₀ P' (idx r)) = 0} =ᶠ[𝓝 y₀.rep]
          affineCone Y := by
        have heq_set : {z : Cn n | ∀ r : Fin (m - 1), MvPolynomial.eval (fun j => z j) (f₀ P' (idx r)) = 0} =
            {z : Cn n | ∀ r' : Fin (n - (n - m + 1)), MvPolynomial.eval (fun j => z j) (f₀ P' (idx₀ r')) = 0} := by
          ext z
          exact ⟨fun hz r' => by simpa [idx] using hz (ec.symm r'), fun hz r => hz (ec r)⟩
        rw [heq_set]
        exact hcut₀
      exact isolated_in_proj_inter_of_transverse hm1 hmn_lt.le hy₀S hy₀Y (f₀ P') hfin_ker idx hsurj hcut htrans

end Catlin.Standard.AnalyticGeometry.Projective.BertiniTransverse

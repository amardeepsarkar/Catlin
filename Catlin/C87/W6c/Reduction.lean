import Catlin.C87.W6c.BadSequence
import Catlin.C87.W6c.BoundaryShift
import Catlin.C87.W6c.RestrictTruncate
import Catlin.C87.W6c.Decomp
import Catlin.C87.W6c.FiniteJet
import Catlin.C87.W6c.NormalCorrection
import Catlin.C87.W6a.Invariance
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.CurveGerm
import Catlin.Cited.Grassmannian
import Catlin.Cited.CompactnessNorms
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.W4JetComposition
import Catlin.Standard.Holomorphic.FaaDiBruno

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.Standard.Calculus Catlin.Standard.Holomorphic

namespace Catlin.C87.W6

/-! ### Private helpers for `Catlin.C87.W6.reduction` -/

private lemma ord_linear_ray {n : ℕ} {w : Cn n} (hw : w ≠ 0) :
    ord (fun ζ : ℂ => ζ • w) = 1 := by
  rw [ord_cn_eq]
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    apply hw
    apply Cn.ext
    intro i
    exact Classical.not_not.mp fun hi => h ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hex
  apply le_antisymm
  · refine le_trans (iInf_le _ i₀) ?_
    have heq : (fun ζ : ℂ => (ζ • w) i₀) = fun ζ : ℂ => ζ ^ 1 * w i₀ := by
      funext ζ; simp [pow_one, smul_eq_mul]
    change ord (fun ζ : ℂ => (ζ • w) i₀) ≤ 1
    rw [heq, ord_pow_mul_of_ne_zero isOpen_univ (Set.mem_univ 0) (differentiableOn_const (w i₀)) hi₀ 1]
    simp
  · refine le_iInf fun i => one_le_ordScalar_of_eq_zero (by simp)

private lemma enatCast_le_cast {a b : ℕ∞} (h : a ≤ b) :
    ((a : ℕ∞) : ℝ≥0∞) ≤ ((b : ℕ∞) : ℝ≥0∞) := by
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique h
    subst hb; exact le_rfl
  | coe a =>
    cases b with
    | top => exact le_top
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp h
      exact_mod_cast hab

private lemma fderiv_cplx_apply {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (v : Cn n) :
    fderiv ℝ (cplx r) 0 v = ((fderiv ℝ r 0 v : ℝ) : ℂ) := by
  have hr_diff : DifferentiableAt ℝ r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0U)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (cplx r) (Complex.ofRealCLM.comp (fderiv ℝ r 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hr_diff.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

private lemma finrank_holTangent_eq {n : ℕ} (hn : 1 ≤ n) {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) :
    Module.finrank ℂ (holTangent r 0) = n - 1 := by
  let dAtLin : Cn n →ₗ[ℂ] ℂ :=
    { toFun := fun ξ => dAt (cplx r) 0 ξ
      map_add' := fun ξ η => by simp [dAt_def, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        simp only [dAt_def, RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hker : LinearMap.ker dAtLin = holTangent r 0 := rfl
  have hex_v : ∃ v : Cn n, fderiv ℝ r 0 v ≠ 0 := by
    by_contra h
    apply hr.dr_ne 0 h0U
    ext v
    exact Classical.not_not.mp fun hv => h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex_v
  have hdv : dAtLin v ≠ 0 := by
    change dAt (cplx r) 0 v ≠ 0
    rw [dAt_eq_dzDir]
    intro h0
    have hre : (dzDir v (cplx r) 0).re = (1 / 2 : ℝ) * fderiv ℝ r 0 v := by
      simp only [dzDir, fderiv_cplx_apply hr h0U]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [h0, Complex.zero_re] at hre
    exact hv (by linarith)
  have hrange : LinearMap.range dAtLin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (dAtLin v)⁻¹) • v, ?_⟩
    simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hdv]
  have hrk := LinearMap.finrank_range_add_finrank_ker dAtLin
  rw [hrange, finrank_top, hker] at hrk
  have hfin : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  rw [hfin] at hrk
  have hfinC : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  rw [hfinC] at hrk
  omega

private lemma exists_subspace_le_finrank_eq {n q : ℕ} (H : Submodule ℂ (Cn n))
    (hq : q ≤ Module.finrank ℂ H) :
    ∃ P : Submodule ℂ (Cn n), P ≤ H ∧ Module.finrank ℂ P = q := by
  let b := Module.finBasis ℂ H
  let incl : Fin q → Fin (Module.finrank ℂ H) := fun i => ⟨i.val, by omega⟩
  have hincl : Function.Injective incl := fun i j hij => Fin.ext (Fin.mk.inj hij)
  let v : Fin q → Cn n := fun i => (b (incl i) : Cn n)
  have hli : LinearIndependent ℂ v :=
    (b.linearIndependent.comp incl hincl).map' H.subtype H.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (b (incl i)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma dzDir_ray_eq {n : ℕ} {U₀ : Set (Cn n)} {r : Cn n → ℝ}
    (hr : IsLocalDefining U₀ r) (h0U : (0 : Cn n) ∈ U₀) (w : Cn n) :
    dzDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = dAt (cplx r) 0 w ∧
    dzbarDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = conj (dAt (cplx r) 0 w) := by
  have hr_diff : DifferentiableAt ℝ r 0 :=
    (hr.smooth.contDiffAt (hr.isOpen.mem_nhds h0U)).differentiableAt (by simp)
  have hcplx_diff : DifferentiableAt ℝ (cplx r) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 hr_diff
  let rayL : ℂ →L[ℝ] Cn n := ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ
  have h1 : rayL (1 : ℂ) = w := by simp [rayL]
  have hI : rayL (Complex.I : ℂ) = Complex.I • w := by simp [rayL]
  have h0_ray : rayL (0 : ℂ) = 0 := map_zero rayL
  have hcplx_at : HasFDerivAt (cplx r) (fderiv ℝ (cplx r) 0) (rayL 0) := by
    rw [h0_ray]
    exact hcplx_diff.hasFDerivAt
  have hfderiv : fderiv ℝ (cplx r ∘ ⇑rayL) 0 =
      (fderiv ℝ (cplx r) 0).comp rayL :=
    (hcplx_at.comp (0 : ℂ) (rayL.hasFDerivAt (x := (0 : ℂ)))).fderiv
  have heq : (fun ζ : ℂ => cplx r (ζ • w)) = cplx r ∘ ⇑rayL := rfl
  have hdz : dzDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = dAt (cplx r) 0 w := by
    rw [dAt_eq_dzDir, heq]
    simp only [dzDir, hfderiv, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_one, h1, hI]
  have hconj : conj (dzDir w (cplx r) 0) = dzbarDir w (cplx r) 0 := by
    rw [conj_dzDir]
    congr 1
    funext y
    exact Complex.conj_ofReal (r y)
  have hdzbar : dzbarDir (1 : ℂ) (fun ζ : ℂ => cplx r (ζ • w)) 0 = conj (dAt (cplx r) 0 w) := by
    rw [dAt_eq_dzDir, hconj, heq]
    simp only [dzbarDir, hfderiv, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_one, h1, hI]
  exact ⟨hdz, hdzbar⟩

private theorem two_le_Dq_of_lt {n q : ℕ} (S : thm34Setting n q) (hlt : q < n) :
    (2 : ℝ≥0∞) ≤ Catlin.C87.Dq S.r 0 q := by
  have hn : 1 ≤ n := S.n_pos
  have hq1 : 1 ≤ q := S.hq_pos
  have hr := S.isDefiningOn.toIsLocalDefining
  have h0U := S.zero_mem_U₀
  have hr0 := S.r_zero
  have hfinH : Module.finrank ℂ (holTangent S.r 0) = n - 1 := finrank_holTangent_eq hn hr h0U
  have step2 : ∃ P_gr : Gr q n,
      P_gr.subspace ≤ holTangent S.r 0 ∧
      IsOpen {S₀ : Gr (n + 1 - q) n |
        Module.finrank ℂ ↥(S₀.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n} ∧
      Dense {S₀ : Gr (n + 1 - q) n |
        Module.finrank ℂ ↥(S₀.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n} ∧
      ∀ S₀ : Gr (n + 1 - q) n,
        Module.finrank ℂ ↥(S₀.subspace ⊓ P_gr.subspace) = (n + 1 - q) + q - n →
        ∃ (L : Gr 1 n) (w : Cn n),
          w ≠ 0 ∧ w ∈ L.subspace ∧ w ∈ P_gr.subspace ∧
          (SetGerm.ofSet (P_gr : Set (Cn n)) : SetGerm0 n) ⊓ SetGerm.ofSet (S₀ : Set (Cn n)) =
            SetGerm.ofSet (L : Set (Cn n)) ∧
          IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) ∧
          ord (fun ζ : ℂ => ζ • w) = 1 := by
    obtain ⟨P, hPH, hPfin⟩ := exists_subspace_le_finrank_eq (q := q) (holTangent S.r 0) (by omega)
    let P_gr : Gr q n := ⟨P, hPfin⟩
    have hUP := Catlin.Cited.grassmannian.2.2.2.2.1 P_gr (by omega : n ≤ (n + 1 - q) + q)
    refine ⟨P_gr, hPH, hUP.1, hUP.2.1, fun S₀ hS₀ => ?_⟩
    have hdim1 : Module.finrank ℂ ↥(P_gr.subspace ⊓ S₀.subspace) = 1 := by
      rw [inf_comm] at hS₀
      omega
    let L : Gr 1 n := ⟨P_gr.subspace ⊓ S₀.subspace, hdim1⟩
    have hL_pos : 0 < Module.finrank ℂ L.subspace := by rw [L.finrank_eq]; exact one_pos
    obtain ⟨⟨w, hwL⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hL_pos
    have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hspanL : Submodule.span ℂ ({w} : Set (Cn n)) = L.subspace :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
        (by rw [finrank_span_singleton hw0, L.finrank_eq])
    have hVS : (SetGerm.ofSet (P_gr : Set (Cn n)) : SetGerm0 n) ⊓ SetGerm.ofSet (S₀ : Set (Cn n)) =
        SetGerm.ofSet (L : Set (Cn n)) := by
      change SetGerm.ofSet (P_gr.subspace : Set (Cn n)) ⊓ SetGerm.ofSet (S₀.subspace : Set (Cn n)) =
        SetGerm.ofSet (L.subspace : Set (Cn n))
      rw [← SetGerm.ofSet_inter]
      rfl
    have hγ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) (fun ζ : ℂ => ζ • w) := by
      have hray := isBranchParam_linear_ray hw0
      change IsBranchParam (SetGerm.ofSet (L.subspace : Set (Cn n))) (fun ζ : ℂ => ζ • w)
      rw [← hspanL]
      exact hray
    exact ⟨L, w, hw0, hwL, hwL.1, hVS, hγ, ord_linear_ray hw0⟩
  obtain ⟨P_gr, hPH, hUP_open, hUP_dense, hslice⟩ := step2
  let V_P : SetGerm n 0 := SetGerm.ofSet (P_gr : Set (Cn n))
  have hVP : V_P.IsVarietyGerm q := SetGerm.isVarietyGerm_gr P_gr
  have step3 : (2 : ℝ≥0∞) ≤ varietyContactAt q S.r 0 V_P := by
    rw [varietyContactAt, shiftedDefining_zero_base, SetGerm.subBase_zero, varietyContact]
    by_cases hgen : ∃ c : ℝ≥0∞,
        HasGenericValueOn {S₀ : Gr (n + 1 - q) n | admissiblePlane V_P S₀}
          (sliceContact (cplx S.r) V_P) c
    · simp only [genericValOn, hgen, ↓reduceDIte]
      have hspec : HasGenericValueOn {S₀ : Gr (n + 1 - q) n | admissiblePlane V_P S₀}
          (sliceContact (cplx S.r) V_P) (Classical.choose hgen) := Classical.choose_spec hgen
      obtain ⟨U₁, _, hU₁d, _, hU₁eq⟩ := hspec
      have : Nonempty (Gr (n + 1 - q) n) := Gr.nonempty_of_le (by omega)
      obtain ⟨S₀, hSU_P, hSU₁⟩ := hU₁d.inter_open_nonempty _ hUP_open hUP_dense.nonempty
      have hSc : sliceContact (cplx S.r) V_P S₀ = Classical.choose hgen := hU₁eq S₀ hSU₁
      obtain ⟨L, w, _, _, hwP, hVS, hγ, hord_γ⟩ := hslice S₀ hSU_P
      let γ : ℂ → Cn n := fun ζ => ζ • w
      have hS_slice : sliceContact (cplx S.r) V_P S₀ =
          componentContact (cplx S.r) (SetGerm.ofSet (L : Set (Cn n))) :=
        sliceContact_of_inter_eq_line (cplx S.r) L hVS
      have hwH : w ∈ holTangent S.r 0 := hPH hwP
      have hdz0 : dAt (cplx S.r) 0 w = 0 := (mem_holTangent S.r 0 w).mp hwH
      obtain ⟨hdz_ray, hdzbar_ray⟩ := dzDir_ray_eq hr h0U w
      have hord_r : (2 : ℕ∞) ≤ ord (cplx S.r ∘ γ) := by
        change (2 : ℕ∞) ≤ ordScalar (fun ζ : ℂ => cplx S.r (ζ • w))
        rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, le_ordScalar_iff]
        intro u k huk
        match u, k with
        | 0, 0 => simp [cplx, hr0]
        | 1, 0 => simpa [hdz0] using hdz_ray
        | 0, 1 => simpa [hdz0] using hdzbar_ray
        | u + 2, _ => omega
        | _, k + 2 => omega
        | 1, 1 => omega
      have hratio : (2 : ℝ≥0∞) ≤ branchContactRatio (cplx S.r) γ := by
        unfold branchContactRatio
        have hord_r' : (2 : ℝ≥0∞) ≤ ((ord (cplx S.r ∘ γ) : ℕ∞) : ℝ≥0∞) := by
          have := enatCast_le_cast hord_r
          simpa using this
        have hord_γ' : ((ord γ : ℕ∞) : ℝ≥0∞) = 1 := by rw [show ord γ = 1 from hord_γ]; simp
        rw [hord_γ', div_one]
        exact hord_r'
      have hcomp_ge : branchContactRatio (cplx S.r) γ ≤
          componentContact (cplx S.r) (SetGerm.ofSet (L : Set (Cn n))) :=
        le_iSup₂ (f := fun (g : ℂ → Cn n) (_ : IsBranchParam (SetGerm.ofSet (L : Set (Cn n))) g) =>
          branchContactRatio (cplx S.r) g) γ hγ
      rw [← hS_slice, hSc] at hcomp_ge
      exact hratio.trans hcomp_ge
    · simp [genericValOn, hgen]
  exact step3.trans (Catlin.C87.le_Dq_of_isVarietyGerm hq1 (by omega) S.r 0 hVP)

private theorem one_le_N {n q : ℕ} (S : thm34Setting n q) : 1 ≤ S.N := by
  rcases eq_or_lt_of_le S.hq_le with hq | hlt
  · exact S.one_le_N_of_eq hq
  · exact S.one_le_N_of_two_le_Dq fun _ => two_le_Dq_of_lt S hlt

private theorem exists_lipschitz_r {n q : ℕ} (S : thm34Setting n q)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_U₀ : Metric.closedBall (0 : Cn n) ρ₁ ⊆ S.U₀) :
    ∃ L_r : ℝ, 0 ≤ L_r ∧
      ∀ ⦃z₁ z₂ : Cn n⦄,
        z₁ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        z₂ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        |S.r z₁ - S.r z₂| ≤ L_r * ‖z₁ - z₂‖ := by
  have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ S.r) S.U₀ :=
    S.smooth_r.fderiv_of_isOpen S.isOpen_U₀ (by simp)
  have hcont : ContinuousOn (fun z : Cn n => ‖fderiv ℝ S.r z‖)
      (Metric.closedBall (0 : Cn n) ρ₁) :=
    (hfderiv_smooth.continuousOn.mono hρ₁_U₀).norm
  obtain ⟨L_r, hL_r⟩ :=
    (isCompact_closedBall (0 : Cn n) ρ₁).exists_bound_of_continuousOn hcont
  have hL_r_bound : ∀ z ∈ Metric.closedBall (0 : Cn n) ρ₁, ‖fderiv ℝ S.r z‖ ≤ L_r := by
    intro z hz
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL_r z hz
  have hL_r_nn : 0 ≤ L_r :=
    le_trans (norm_nonneg _) (hL_r_bound 0 (Metric.mem_closedBall_self hρ₁.le))
  refine ⟨L_r, hL_r_nn, fun z₁ z₂ hz₁ hz₂ => ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.closedBall (0 : Cn n) ρ₁)
    (fun z hz =>
      (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds (hρ₁_U₀ hz))).differentiableAt (by simp))
    hL_r_bound (convex_closedBall (0 : Cn n) ρ₁) hz₁ hz₂
  simpa [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using hmvt

private theorem rank_eq_of_submatrix_det_ne_zero {n q : ℕ}
    (A : Matrix (Fin n) (Fin q) ℂ) (ι : Fin q → Fin n)
    (hdet : (A.submatrix ι id).det ≠ 0) :
    A.rank = q := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hsub : (A.submatrix ι id).mulVec v = 0 := by
      ext μ
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      exact congrFun hv (ι μ)
    have hdetU : IsUnit (A.submatrix ι id).det := isUnit_iff_ne_zero.mpr hdet
    calc v = ((A.submatrix ι id)⁻¹ * A.submatrix ι id).mulVec v := by
          rw [Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec]
      _ = (A.submatrix ι id)⁻¹.mulVec ((A.submatrix ι id).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hsub, Matrix.mulVec_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hker0 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hdom : Module.finrank ℂ (Fin q → ℂ) = q := by
    rw [Module.finrank_pi, Fintype.card_fin]
  change Module.finrank ℂ (LinearMap.range A.mulVecLin) = q
  omega

private theorem finrank_range_matrixToCLM {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℂ) :
    Module.finrank ℂ ↥(LinearMap.range (matrixToCLM A).toLinearMap) = A.rank := by
  let e_n : (Fin n → ℂ) ≃ₗ[ℂ] Cn n := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let e_q : Cn q ≃ₗ[ℂ] (Fin q → ℂ) := WithLp.linearEquiv 2 ℂ (Fin q → ℂ)
  have hmap : (matrixToCLM A).toLinearMap =
      e_n.toLinearMap.comp (A.mulVecLin.comp e_q.toLinearMap) := rfl
  have hrange1 : LinearMap.range (A.mulVecLin.comp e_q.toLinearMap) = LinearMap.range A.mulVecLin :=
    LinearMap.range_comp_of_range_eq_top A.mulVecLin e_q.range
  have hrange2 : LinearMap.range (matrixToCLM A).toLinearMap =
      Submodule.map e_n.toLinearMap (LinearMap.range A.mulVecLin) := by
    rw [hmap, LinearMap.range_comp, hrange1]
  rw [hrange2]
  exact e_n.finrank_map_eq (LinearMap.range A.mulVecLin)

private theorem matrixToCLM_mul_eq {l m n : ℕ} (B : Matrix (Fin n) (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin l) ℂ) :
    matrixToCLM (B * A) = (matrixToCLM B).comp (matrixToCLM A) := by
  have h : clmMatrix ((matrixToCLM B).comp (matrixToCLM A)) = B * A := by
    rw [clmMatrix_comp, clmMatrix_matrixToCLM, clmMatrix_matrixToCLM]
  rw [← h, matrixToCLM_clmMatrix]

private theorem norm_linearIsometry_comp_le {m n : ℕ} (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    (L : Cn m →L[ℂ] Cn n) :
    ‖U.toLinearIsometry.toContinuousLinearMap.comp L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => ?_
  change ‖U (L v)‖ ≤ ‖L‖ * ‖v‖
  rw [U.norm_map]
  exact L.le_opNorm v

private theorem tendsto_rpow_const_at_zero {p : ℝ} (hp : 0 < p) {f : ℕ → ℝ}
    (_hf_nonneg : ∀ k, 0 ≤ f k) (hf_lim : Filter.Tendsto f Filter.atTop (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun k => (f k) ^ p) Filter.atTop (𝓝 (0 : ℝ)) := by
  have hcont : ContinuousAt (fun t : ℝ => t ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hlim := hcont.tendsto.comp hf_lim
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hlim

private noncomputable def linearTransformPolys {n q : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n → Poly (Fin q)) : Fin n → Poly (Fin q) :=
  fun i => ∑ m : Fin n, MvPolynomial.C (M i m) * p m

private theorem linearTransformPolys_isHolomorphic {n q : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {p : Fin n → Poly (Fin q)} (hp : ∀ m : Fin n, Poly.IsHolomorphic (p m)) (i : Fin n) :
    Poly.IsHolomorphic (linearTransformPolys M p i) := by
  intro α β hc
  unfold linearTransformPolys Poly.zcoeff at hc
  rw [MvPolynomial.coeff_sum] at hc
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [MvPolynomial.coeff_C_mul] at hm
  exact hp m α β (right_ne_zero_of_mul hm)

private theorem linearTransformPolys_totalDegree_lt {n q : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {p : Fin n → Poly (Fin q)} {d : ℕ} (hd : 0 < d)
    (hp : ∀ m : Fin n, (p m).totalDegree < d) (i : Fin n) :
    (linearTransformPolys M p i).totalDegree < d := by
  unfold linearTransformPolys
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
  rw [Finset.sup_lt_iff hd]
  intro m _
  have hmul : (MvPolynomial.C (M i m) * p m).totalDegree ≤ (p m).totalDegree := by
    calc (MvPolynomial.C (M i m) * p m).totalDegree
        ≤ (MvPolynomial.C (M i m)).totalDegree + (p m).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (p m).totalDegree := by simp
  exact lt_of_le_of_lt hmul (hp m)

private theorem linearTransformPolys_toFn {n q : ℕ} (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    (p : Fin n → Poly (Fin q)) (x : Cn q) :
    (Cn.mk fun i => Poly.toFn (linearTransformPolys (clmMatrix U.toLinearIsometry.toContinuousLinearMap) p i) x) =
      U (Cn.mk fun m => Poly.toFn (p m) x) := by
  apply Cn.ext
  intro i
  simp only [linearTransformPolys, Poly.toFn, Poly.zeval, map_sum, map_mul,
    MvPolynomial.eval_C]
  symm
  exact clm_apply_eq_sum_clmMatrix U.toLinearIsometry.toContinuousLinearMap
    (Cn.mk fun m => Poly.toFn (p m) x) i

private theorem wirt_comp_eq_of_jet_eq {n q K_deg : ℕ} (h_w : Poly (Fin n))
    {g₁ g₂ : Cn q → Cn n} {w : Cn n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball (0 : Cn q) ρ))
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball (0 : Cn q) ρ))
    (hg₁0 : g₁ 0 = w) (hg₂0 : g₂ 0 = w)
    (hjet : ∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β ≤ K_deg →
      wirt α β (fun x => g₁ x i - g₂ x i) 0 = 0) :
    ∀ α : Fin q → ℕ, midxAbs α ≤ K_deg →
      wirt α 0 (fun x => Poly.toFn h_w (g₁ x)) 0 = wirt α 0 (fun x => Poly.toFn h_w (g₂ x)) 0 := by
  let f : Cn n → ℂ := fun z => Poly.toFn h_w (w + z)
  have hf : SmoothNear f 0 :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
      ((contDiff_poly_toFn h_w).comp (contDiff_const.add contDiff_id)).contDiffOn⟩
  let G₁ : Cn q → Cn n := fun x => g₁ x - w
  let G₂ : Cn q → Cn n := fun x => g₂ x - w
  have hG₁_cd : ContDiffOn ℝ ∞ G₁ (Metric.ball (0 : Cn q) ρ) :=
    (hg₁.contDiffOn_real Metric.isOpen_ball le_rfl).sub contDiffOn_const
  have hG₂_cd : ContDiffOn ℝ ∞ G₂ (Metric.ball (0 : Cn q) ρ) :=
    (hg₂.contDiffOn_real Metric.isOpen_ball le_rfl).sub contDiffOn_const
  have hG₁ : SmoothNear G₁ 0 := ⟨Metric.ball 0 ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, hG₁_cd⟩
  have hG₂ : SmoothNear G₂ 0 := ⟨Metric.ball 0 ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, hG₂_cd⟩
  have hG₁0 : G₁ 0 = 0 := sub_eq_zero.mpr hg₁0
  have hG₂0 : G₂ 0 = 0 := sub_eq_zero.mpr hg₂0
  have hT : ∀ i : Fin n,
      wirtTaylorPoly K_deg (fun x => G₁ x i) 0 = wirtTaylorPoly K_deg (fun x => G₂ x i) 0 := by
    intro i
    rw [wirtTaylorPoly_eq_iff]
    intro α β hαβ
    have hcd₁ : ContDiffOn ℝ (K_deg : ℕ) (fun x => G₁ x i) (Metric.ball (0 : Cn q) ρ) :=
      (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        hG₁_cd).of_le (by simp)
    have hcd₂ : ContDiffOn ℝ (K_deg : ℕ) (fun x => G₂ x i) (Metric.ball (0 : Cn q) ρ) :=
      (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        hG₂_cd).of_le (by simp)
    have hcd₁' : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (fun x => G₁ x i) (Metric.ball (0 : Cn q) ρ) :=
      hcd₁.of_le (by exact_mod_cast hαβ)
    have hcd₂' : ContDiffOn ℝ (midxAbs α + midxAbs β : ℕ) (fun x => G₂ x i) (Metric.ball (0 : Cn q) ρ) :=
      hcd₂.of_le (by exact_mod_cast hαβ)
    have hwsub := Catlin.Standard.Calculus.wirt_sub hcd₁' hcd₂' Metric.isOpen_ball (Metric.mem_ball_self hρ)
    have hsub_eq : (fun x : Cn q => G₁ x i - G₂ x i) = fun x => g₁ x i - g₂ x i := by
      funext x
      change (g₁ x i - w i) - (g₂ x i - w i) = g₁ x i - g₂ x i
      ring
    rw [hsub_eq, hjet i α β hαβ] at hwsub
    exact sub_eq_zero.mp hwsub.symm
  have hcomp := wirtTaylorPoly_comp_eq_of_smoothNear_right hf hG₁ hG₂ hG₁0 hG₂0 K_deg hT
  have hfg₁ : f ∘ G₁ = fun x => Poly.toFn h_w (g₁ x) := by
    funext x
    simp [f, G₁, add_sub_cancel]
  have hfg₂ : f ∘ G₂ = fun x => Poly.toFn h_w (g₂ x) := by
    funext x
    simp [f, G₂, add_sub_cancel]
  rw [hfg₁, hfg₂, wirtTaylorPoly_eq_iff] at hcomp
  intro α hα
  exact hcomp α 0 (by simpa [midxAbs_zero] using hα)

private theorem step1_boundary_shift {n q : ℕ} (S : thm34Setting n q)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hbad : badSequence S σ g) :
    ∃ (ρ_bs A_shift : ℝ) (g₁ : ℕ → Cn q → Cn n),
      0 < ρ_bs ∧
      Metric.closedBall (0 : Cn n) ρ_bs ⊆ S.U₀ ∧
      0 < A_shift ∧
      Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        g₁ k 0 ∈ frontier S.Ω ∩ S.U₀ ∧
        DifferentiableOn ℂ (g₁ k) (Metric.ball (0 : Cn q) (σ k)) ∧
        Set.MapsTo (g₁ k) (Metric.ball (0 : Cn q) (σ k)) (Metric.ball (0 : Cn n) (ρ_bs / 2)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (σ k), fderiv ℂ (g₁ k) x = fderiv ℂ (g k) x) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g₁ k) x‖ ≤ S.C₀) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (σ k), |S.r (g₁ k x)| ≤ A_shift * (σ k) ^ ((2 * S.N : ℝ) + S.η₀)) := by
  obtain ⟨e_hat, ρ₁_bs, c₁_bs, he_norm, hρ₁_bs_pos, hc₁_bs_pos, hshift⟩ := boundaryShift S
  obtain ⟨ρ₀_U₀, hρ₀_U₀_pos, hball_U₀⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ 0 S.zero_mem_U₀
  let ρ_bs : ℝ := min ρ₁_bs (ρ₀_U₀ / 2)
  have hρ_bs_pos : 0 < ρ_bs := lt_min hρ₁_bs_pos (half_pos hρ₀_U₀_pos)
  have hρ_bs_le_ρ₁ : ρ_bs ≤ ρ₁_bs := min_le_left _ _
  have hρ_bs_cb_U₀ : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S.U₀ :=
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hρ₀_U₀_pos))).trans
      hball_U₀
  obtain ⟨L_r, hL_r_nn, hL_r_lip⟩ := exists_lipschitz_r S hρ_bs_pos hρ_bs_cb_U₀
  let A_shift : ℝ := 1 + L_r / c₁_bs
  have hA_shift_pos : 0 < A_shift := by positivity
  have hexp_shift_pos : 0 < (2 * S.N : ℝ) + S.η₀ := by
    have := S.η₀_pos
    positivity
  have htend_inv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
    have hlim : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    refine hlim.congr fun k => ?_
    push_cast
    rw [one_div]
  have htend_σ_pow :
      Filter.Tendsto (fun k : ℕ => (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs)
        Filter.atTop (𝓝 (0 : ℝ)) := by
    have h1 := tendsto_rpow_const_at_zero hexp_shift_pos hbad.σ_nonneg hbad.tendsto_σ
    simpa using h1.div_const c₁_bs
  have hev_step1 : ∀ᶠ k : ℕ in Filter.atTop,
      1 / ((k : ℝ) + 1) < ρ_bs / 4 ∧
      (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs < ρ_bs / 4 :=
    (htend_inv.eventually (gt_mem_nhds (by positivity))).and
      (htend_σ_pow.eventually (gt_mem_nhds (by positivity)))
  have hstep1_exists : ∀ k : ℕ,
      1 / ((k : ℝ) + 1) < ρ_bs / 4 →
      (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs < ρ_bs / 4 →
      ∃ τ : ℝ,
        |τ| ≤ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs ∧
        g k 0 + τ • e_hat ∈ frontier S.Ω ∩ S.U₀ := by
    intro k hk_inv _
    have hg0_ball : g k 0 ∈ Metric.ball (0 : Cn n) ρ₁_bs := by
      have h0 : g k 0 ∈ Metric.ball (0 : Cn n) (1 / ((k : ℝ) + 1)) := hbad.eval_zero_mem_ball k
      exact Metric.ball_subset_ball (by linarith) h0
    obtain ⟨τ, hτ_le, hτ_mem⟩ := hshift (g k 0) hg0_ball
    have hr0_le : |S.r (g k 0)| ≤ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) :=
      hbad.abs_r_le_two_mul_N_add_η₀ k (hbad.zero_mem_ball k)
    refine ⟨τ, hτ_le.trans (div_le_div_of_nonneg_right hr0_le hc₁_bs_pos.le), hτ_mem⟩
  classical
  let τ : ℕ → ℝ := fun k =>
    if hk : 1 / ((k : ℝ) + 1) < ρ_bs / 4 ∧ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs < ρ_bs / 4 then
      Classical.choose (hstep1_exists k hk.1 hk.2)
    else 0
  let g₁ : ℕ → Cn q → Cn n := fun k x => g k x + τ k • e_hat
  have hg₁_props : ∀ᶠ k : ℕ in Filter.atTop,
      |τ k| ≤ (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs ∧
      g₁ k 0 ∈ frontier S.Ω ∩ S.U₀ ∧
      DifferentiableOn ℂ (g₁ k) (Metric.ball (0 : Cn q) (σ k)) ∧
      Set.MapsTo (g₁ k) (Metric.ball (0 : Cn q) (σ k)) (Metric.ball (0 : Cn n) (ρ_bs / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), fderiv ℂ (g₁ k) x = fderiv ℂ (g k) x) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g₁ k) x‖ ≤ S.C₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), |S.r (g₁ k x)| ≤ A_shift * (σ k) ^ ((2 * S.N : ℝ) + S.η₀)) := by
    filter_upwards [hev_step1] with k hk
    have hspec := Classical.choose_spec (hstep1_exists k hk.1 hk.2)
    have hτ_eq : τ k = Classical.choose (hstep1_exists k hk.1 hk.2) :=
      dite_eq_left_of_eq_true (eq_true hk)
    rw [← hτ_eq] at hspec
    have hτ_lt : |τ k| < ρ_bs / 4 := hspec.1.trans_lt hk.2
    have hholo₁ : DifferentiableOn ℂ (g₁ k) (Metric.ball (0 : Cn q) (σ k)) :=
      (hbad.holo k).add (differentiableOn_const (τ k • e_hat))
    have hmaps₁ : Set.MapsTo (g₁ k) (Metric.ball (0 : Cn q) (σ k)) (Metric.ball (0 : Cn n) (ρ_bs / 2)) := by
      intro x hx
      have hgx : ‖g k x‖ < 1 / ((k : ℝ) + 1) := by
        simpa [Metric.mem_ball, dist_zero_right] using hbad.mapsTo_ball k hx
      have htri : ‖g₁ k x‖ ≤ ‖g k x‖ + ‖τ k • e_hat‖ := norm_add_le _ _
      have hτnorm : ‖τ k • e_hat‖ = |τ k| := by
        rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hfderiv₁ : ∀ x ∈ Metric.ball (0 : Cn q) (σ k), fderiv ℂ (g₁ k) x = fderiv ℂ (g k) x := by
      intro x _
      change fderiv ℂ (fun y => g k y + τ k • e_hat) x = fderiv ℂ (g k) x
      exact fderiv_add_const (τ k • e_hat)
    have hnorm₁ : ∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g₁ k) x‖ ≤ S.C₀ := by
      intro x hx
      rw [hfderiv₁ x hx]
      exact hbad.norm_fderiv_le k x hx
    have hr₁ : ∀ x ∈ Metric.ball (0 : Cn q) (σ k),
        |S.r (g₁ k x)| ≤ A_shift * (σ k) ^ ((2 * S.N : ℝ) + S.η₀) := by
      intro x hx
      have hgx_cb : g k x ∈ Metric.closedBall (0 : Cn n) ρ_bs := by
        have hgx : ‖g k x‖ < 1 / ((k : ℝ) + 1) := by
          simpa [Metric.mem_ball, dist_zero_right] using hbad.mapsTo_ball k hx
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hk.1]
      have hg₁x_cb : g₁ k x ∈ Metric.closedBall (0 : Cn n) ρ_bs :=
        Metric.closedBall_subset_closedBall (half_le_self hρ_bs_pos.le)
          (Metric.ball_subset_closedBall (hmaps₁ hx))
      have hlip := hL_r_lip hg₁x_cb hgx_cb
      have hdiff_norm : ‖g₁ k x - g k x‖ = |τ k| := by
        have : g₁ k x - g k x = τ k • e_hat := by dsimp [g₁]; abel
        rw [this, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      have habs_tri : |S.r (g₁ k x)| ≤ |S.r (g₁ k x) - S.r (g k x)| + |S.r (g k x)| := by
        simpa using abs_add_le (S.r (g₁ k x) - S.r (g k x)) (S.r (g k x))
      have hrk := hbad.abs_r_le_two_mul_N_add_η₀ k hx
      calc |S.r (g₁ k x)|
          ≤ |S.r (g₁ k x) - S.r (g k x)| + |S.r (g k x)| := habs_tri
        _ ≤ L_r * |τ k| + (σ k) ^ ((2 * S.N : ℝ) + S.η₀) := by
            gcongr; simpa [hdiff_norm] using hlip
        _ ≤ L_r * ((σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs) + (σ k) ^ ((2 * S.N : ℝ) + S.η₀) := by
            gcongr; exact hspec.1
        _ = A_shift * (σ k) ^ ((2 * S.N : ℝ) + S.η₀) := by dsimp [A_shift]; ring
    exact ⟨hspec.1, hspec.2, hholo₁, hmaps₁, hfderiv₁, hnorm₁, hr₁⟩
  have hev_w_tend : Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_tend : Filter.Tendsto
        (fun k : ℕ => ‖g k 0‖ + (σ k) ^ ((2 * S.N : ℝ) + S.η₀) / c₁_bs)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      have hg0_norm : Filter.Tendsto (fun k : ℕ => ‖g k 0‖) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hbad.tendsto_eval_zero
      simpa using hg0_norm.add htend_σ_pow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Filter.Eventually.of_forall fun k => norm_nonneg _) ?_
    filter_upwards [hg₁_props] with k hk
    have htri : ‖g₁ k 0‖ ≤ ‖g k 0‖ + ‖τ k • e_hat‖ := norm_add_le _ _
    have hτnorm : ‖τ k • e_hat‖ = |τ k| := by
      rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    linarith [hk.1]
  exact ⟨ρ_bs, A_shift, g₁, hρ_bs_pos, hρ_bs_cb_U₀, hA_shift_pos, hev_w_tend,
    hg₁_props.mono fun k hk => hk.2⟩

private theorem step2_truncation {n q : ℕ} (S : thm34Setting n q)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hbad : badSequence S σ g)
    {ρ_bs A_shift : ℝ} (hρ_bs_pos : 0 < ρ_bs)
    (hρ_bs_cb_U₀ : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S.U₀)
    (hA_shift_pos : 0 < A_shift) {g₁ : ℕ → Cn q → Cn n}
    (hg₁_props : ∀ᶠ k : ℕ in Filter.atTop,
      g₁ k 0 ∈ frontier S.Ω ∩ S.U₀ ∧
      DifferentiableOn ℂ (g₁ k) (Metric.ball (0 : Cn q) (σ k)) ∧
      Set.MapsTo (g₁ k) (Metric.ball (0 : Cn q) (σ k)) (Metric.ball (0 : Cn n) (ρ_bs / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), fderiv ℂ (g₁ k) x = fderiv ℂ (g k) x) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), ‖fderiv ℂ (g₁ k) x‖ ≤ S.C₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (σ k), |S.r (g₁ k x)| ≤ A_shift * (σ k) ^ ((2 * S.N : ℝ) + S.η₀))) :
    ∃ (M₁ : ℕ) (A₁ C₂ : ℝ) (s : ℕ → ℝ) (p₂ : ℕ → Fin n → Poly (Fin q)) (g₂ : ℕ → Cn q → Cn n),
      let η₁ : ℝ := S.η₀ / 2
      2 ≤ M₁ ∧
      1 < A₁ ∧
      0 < C₂ ∧
      (∀ k : ℕ, 0 < s k) ∧
      Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ∀ x : Cn q, g₂ k x = Cn.mk fun i => Poly.toFn (p₂ k i) x) ∧
      Filter.Tendsto
        (fun k : ℕ => C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁) ∧
        g₂ k 0 = g₁ k 0 ∧
        fderiv ℂ (g₂ k) 0 = fderiv ℂ (g k) 0 ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s k), |S.r (g₂ k x)| ≤ C₂ * (s k) ^ ((2 * S.N : ℝ) + η₁)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s k),
          ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ ≤
            C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀) ∧
        Set.MapsTo (g₂ k) (Metric.ball (0 : Cn q) (s k)) (Metric.ball (g₁ k 0) (2 * S.C₀ * s k)) := by
  let η₁ : ℝ := S.η₀ / 2
  let A₁ : ℝ := ((2 * S.N : ℝ) + S.η₀) / ((2 * S.N : ℝ) + η₁)
  have hE₀₁_pos : 0 < (2 * S.N : ℝ) + η₁ := by
    have := S.η₀_pos
    dsimp [η₁]; positivity
  have hA₁_gt_one : 1 < A₁ := by
    dsimp [A₁]
    rw [one_lt_div hE₀₁_pos]
    dsimp [η₁]
    linarith [S.η₀_pos]
  have hA₁_pos : 0 < A₁ := zero_lt_one.trans hA₁_gt_one
  let M₁ : ℕ := ⌈max (max (2 : ℝ) 2) ((A₁ * ((2 * S.N : ℝ) + η₁) - 1) / (A₁ - 1))⌉₊
  have hM₁_bound : max (max (2 : ℝ) 2) ((A₁ * ((2 * S.N : ℝ) + η₁) - 1) / (A₁ - 1)) ≤ (M₁ : ℝ) :=
    Nat.le_ceil _
  have hM₁_ge_two : 2 ≤ M₁ := by
    have h1 : (2 : ℝ) ≤ (M₁ : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hM₁_bound)
    exact_mod_cast h1
  obtain ⟨C₂, σ_star₂, hC₂_pos, hσ_star₂_pos, hrt₂⟩ :=
    restrictTruncate S hρ_bs_pos hρ_bs_cb_U₀ S.η₀_mem_Ioc S.one_le_C₀ hA_shift_pos 2 hM₁_bound
  let s : ℕ → ℝ := fun k => (σ k) ^ A₁
  let p₂ : ℕ → Fin n → Poly (Fin q) := fun k i => wirtTaylorPoly (M₁ - 1) (fun y => g₁ k y i) 0
  let g₂ : ℕ → Cn q → Cn n := fun k x => Cn.mk fun i => Poly.toFn (p₂ k i) x
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k => Real.rpow_pos_of_pos (hbad.σ_pos k) _
  have hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_rpow_const_at_zero hA₁_pos hbad.σ_nonneg hbad.tendsto_σ
  have hev_step2_in : ∀ᶠ k : ℕ in Filter.atTop, σ k ∈ Set.Ioc (0 : ℝ) σ_star₂ := by
    filter_upwards [hbad.tendsto_σ.eventually (gt_mem_nhds hσ_star₂_pos)] with k hk
    exact ⟨hbad.σ_pos k, hk.le⟩
  have hpow_M₁_pos : 0 < (A₁ - 1) * ((M₁ : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_ge_two
      linarith
    exact mul_pos (sub_pos.mpr hA₁_gt_one) (by linarith)
  have hpow_A₁_pos : 0 < A₁ - 1 := sub_pos.mpr hA₁_gt_one
  have hev_dg₂_tend :
      Filter.Tendsto
        (fun k : ℕ => C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) := by
    have h1 := (tendsto_rpow_const_at_zero hpow_M₁_pos hbad.σ_nonneg hbad.tendsto_σ).const_mul C₂
    have h2 := (tendsto_rpow_const_at_zero hpow_A₁_pos hbad.σ_nonneg hbad.tendsto_σ).const_mul C₂
    simpa using h1.add h2
  have hev_step2 : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁) ∧
      g₂ k 0 = g₁ k 0 ∧
      fderiv ℂ (g₂ k) 0 = fderiv ℂ (g k) 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), |S.r (g₂ k x)| ≤ C₂ * (s k) ^ ((2 * S.N : ℝ) + η₁)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k),
        ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ ≤
          C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀) ∧
      Set.MapsTo (g₂ k) (Metric.ball (0 : Cn q) (s k)) (Metric.ball (g₁ k 0) (2 * S.C₀ * s k)) := by
    filter_upwards [hg₁_props, hev_step2_in,
      hev_dg₂_tend.eventually (gt_mem_nhds S.C₀_pos)] with k hg₁k hσk hsmall
    obtain ⟨_, hholo₁, hmaps₁, hfderiv₁, hnorm₁, hr₁⟩ := hg₁k
    have hrt := hrt₂ (σ k) hσk (g₁ k) hholo₁ hmaps₁ hnorm₁ hr₁
    obtain ⟨hp_hol, ⟨hg0_eq, hfd0_eq, _⟩, ⟨_, hr_bd⟩, ⟨hfd_diff₁, hfd_diff₂⟩, hmaps₂⟩ := hrt
    have hfd₁_0 : fderiv ℂ (g₁ k) 0 = fderiv ℂ (g k) 0 := hfderiv₁ 0 (hbad.zero_mem_ball k)
    have hp_lt : ∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁ := by
      intro i
      exact ⟨(hp_hol i).1, lt_of_le_of_lt (hp_hol i).2 (Nat.sub_lt (by omega) zero_lt_one)⟩
    have hfd_sub : ∀ x ∈ Metric.ball (0 : Cn q) (s k),
        ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ ≤
          C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1) := by
      intro x hx
      have htri : ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g₁ k) 0‖ ≤
          ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g₁ k) x‖ + ‖fderiv ℂ (g₁ k) x - fderiv ℂ (g₁ k) 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hsum : ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g₁ k) 0‖ ≤
          C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1) := by
        dsimp only [η₁, A₁]
        exact htri.trans (add_le_add (hfd_diff₁ x hx) (hfd_diff₂ x hx))
      rwa [hfd₁_0] at hsum
    have hfd_2C0 : ∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀ := by
      intro x hx
      have htri : ‖fderiv ℂ (g₂ k) x‖ ≤
          ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ + ‖fderiv ℂ (g k) 0‖ := by
        simpa using norm_add_le (fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0) (fderiv ℂ (g k) 0)
      linarith [hfd_sub x hx, hsmall, hbad.norm_fderiv_zero_le k]
    exact ⟨hp_lt, hg0_eq, hfd0_eq.trans hfd₁_0, hr_bd, hfd_sub, hfd_2C0, hmaps₂⟩
  exact ⟨M₁, A₁, C₂, s, p₂, g₂, hM₁_ge_two, hA₁_gt_one, hC₂_pos, hs_pos, hs_tendsto,
    fun _ _ => rfl, hev_dg₂_tend, hev_step2⟩

private theorem step3_finite_jet {n q : ℕ} (S : thm34Setting n q)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (_hbad : badSequence S σ g)
    (hN_ge1 : 1 ≤ S.N) {M₁ : ℕ} {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    {s : ℕ → ℝ} (hs_pos : ∀ k : ℕ, 0 < s k)
    (hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)))
    {g₁ : ℕ → Cn q → Cn n} (hev_w_tend : Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hg₁_mem : ∀ᶠ k : ℕ in Filter.atTop, g₁ k 0 ∈ frontier S.Ω ∩ S.U₀)
    {p₂ : ℕ → Fin n → Poly (Fin q)} {g₂ : ℕ → Cn q → Cn n}
    (hg₂_eq : ∀ k : ℕ, ∀ x : Cn q, g₂ k x = Cn.mk fun i => Poly.toFn (p₂ k i) x)
    (hg₂_step : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁) ∧
      g₂ k 0 = g₁ k 0 ∧
      fderiv ℂ (g₂ k) 0 = fderiv ℂ (g k) 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), |S.r (g₂ k x)| ≤ C₂ * (s k) ^ ((2 * S.N : ℝ) + S.η₀ / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀)) :
    ∀ (j : Fin q),
      Filter.Tendsto (fun k : ℕ => dAt (cplx S.r) (g₁ k 0) (fderiv ℂ (g k) 0 (Cn.e j)))
        Filter.atTop (𝓝 (0 : ℂ)) := by
  let η₁ : ℝ := S.η₀ / 2
  obtain ⟨ρ_D0, C_D0, L_K0, h0, F0, G0, hDecomp0_raw⟩ := decomp S
  have hDecomp0 :
      let d_K : ℕ := ((midxLe (Fin n) (2 * S.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let J : Cn n → Cn n → ℂ := fun w z =>
        Poly.toFn (wirtTaylorPoly (2 * S.K) (cplx S.r) w) (z - w)
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h0 w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F0 w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G0 w j) z
      0 < ρ_D0 ∧ 0 < C_D0 ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D0,
        Poly.IsHolomorphic (h0 w) ∧ (h0 w).totalDegree ≤ 2 * S.K ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (F0 w j) ∧ (F0 w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ j : Fin d_K, Poly.IsHolomorphic (G0 w j) ∧ (G0 w j).totalDegree ≤ 2 * S.K - 1) ∧
        (∀ z : Cn n,
          J w z = ((S.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D0 → ‖cplx S.r z - J w z‖ ≤ C_D0 * ‖z - w‖ ^ (2 * S.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S.r) w ξ) ∧
        (∀ g₀ : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g₀ V) →
          g₀ 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S.K →
            wirt α 0 (fun x => J w (g₀ x)) 0 = wirt α 0 (fun x => hw w (g₀ x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S.K →
            wirt α β (fun x => J w (g₀ x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g₀ x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g₀ x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h0 w) α β) (Metric.closedBall (0 : Cn n) ρ_D0)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F0 w j) α β) (Metric.closedBall (0 : Cn n) ρ_D0)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G0 w j) α β) (Metric.closedBall (0 : Cn n) ρ_D0)) :=
    ⟨hDecomp0_raw.1, hDecomp0_raw.2.1, hDecomp0_raw.2.2.2⟩
  have hη₁_Ioc : η₁ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨half_pos S.η₀_pos, (half_le_self S.η₀_pos.le).trans S.η₀_le_one⟩
  have h2C0_ge1 : 1 ≤ 2 * S.C₀ := by linarith [S.one_le_C₀]
  obtain ⟨C₃, ρ_J, hC₃_pos, hρ_J_pos, hfj⟩ :=
    finiteJet S hDecomp0 M₁ h2C0_ge1 hC₂_pos hη₁_Ioc
  intro j
  have hexp_fj : 0 < (2 * S.N : ℝ) + η₁ - 1 := by
    have : (1 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast hN_ge1
    have := hη₁_Ioc.1
    linarith
  have hbound_tend :
      Filter.Tendsto (fun k : ℕ => C₃ * (s k) ^ ((2 * S.N : ℝ) + η₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) := by
    have h1 := tendsto_rpow_const_at_zero hexp_fj (fun k => (hs_pos k).le) hs_tendsto
    simpa using h1.const_mul C₃
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Filter.Eventually.of_forall fun k => norm_nonneg _) ?_
  filter_upwards [hg₁_mem, hg₂_step,
    hs_tendsto.eventually (gt_mem_nhds hρ_J_pos),
    hev_w_tend.eventually (Metric.ball_mem_nhds (0 : Cn n) hρ_J_pos)] with
    k hw_mem hk₂ hsk_lt hwk_ball
  obtain ⟨hp_lt, hg₂0, hfd₂0, hr₂_bd, hfd₂_2C0⟩ := hk₂
  have hg₂0_ball : g₂ k 0 ∈ Metric.ball (0 : Cn n) ρ_J := by rwa [hg₂0]
  have hfj_k := (hfj (s k) ⟨hs_pos k, hsk_lt.le⟩ (g₂ k)
    ⟨p₂ k, hp_lt, fun x _ => hg₂_eq k x⟩ hg₂0_ball hfd₂_2C0 hr₂_bd).1
  have hmidx_j : midxAbs (Pi.single j (1 : ℕ)) = 1 := by simp [midxAbs]
  have hα_ord : midxAbs (Pi.single j (1 : ℕ)) + midxAbs (0 : Fin q → ℕ) ≤ 2 * S.N := by
    rw [hmidx_j, midxAbs_zero]
    omega
  have hfj_j := hfj_k (Pi.single j 1) 0 hα_ord
  have hwirt_eq : wirt (Pi.single j 1) 0 (fun x => cplx S.r (g₂ k x)) 0 =
      dAt (cplx S.r) (g₁ k 0) (fderiv ℂ (g k) 0 (Cn.e j)) := by
    rw [wirt_single_left]
    change dz j (cplx S.r ∘ g₂ k) 0 = _
    rw [dz, ← dAt_eq_dzDir]
    have hr_diff : DifferentiableAt ℝ (cplx S.r) (g₂ k 0) := by
      rw [hg₂0]
      exact ((S.smooth_r.cplx).contDiffAt (S.isOpen_U₀.mem_nhds hw_mem.2)).differentiableAt
        (by simp)
    have hg₂_diff : DifferentiableAt ℂ (g₂ k) 0 := by
      have hg_fn : g₂ k = fun x => Cn.mk fun i => Poly.toFn (p₂ k i) x := funext (hg₂_eq k)
      rw [hg_fn]
      have hcoord : ∀ i : Fin n, DifferentiableAt ℂ (fun x => Poly.toFn (p₂ k i) x) 0 := fun i =>
        (hp_lt i).1.differentiable_toFn 0
      exact differentiableAt_complex_cn_iff.mpr hcoord
    rw [dAt_comp_holomorphic hr_diff hg₂_diff (Cn.e j), hg₂0, hfd₂0]
  rw [hwirt_eq, hmidx_j, midxAbs_zero] at hfj_j
  simpa using hfj_j

private theorem step4_subseq {n q : ℕ} (S : thm34Setting n q)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hbad : badSequence S σ g)
    {g₁ : ℕ → Cn q → Cn n}
    (hev_w_tend : Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hev_step3 : ∀ (j : Fin q),
      Filter.Tendsto (fun k : ℕ => dAt (cplx S.r) (g₁ k 0) (fderiv ℂ (g k) 0 (Cn.e j)))
        Filter.atTop (𝓝 (0 : ℂ))) :
    ∃ (φ₁ : ℕ → ℕ) (A : Matrix (Fin n) (Fin q) ℂ),
      StrictMono φ₁ ∧
      Filter.Tendsto (fun k => holJacMatrix (g (φ₁ k)) 0) Filter.atTop (𝓝 A) ∧
      ‖matrixToCLM A‖ ≤ S.C₀ ∧
      A.rank = q ∧
      (∀ v : Cn q, dAt (cplx S.r) 0 (matrixToCLM A v) = 0) := by
  have hminor : ∀ k : ℕ, ∃ ι : Fin q → Fin n,
      StrictMono ι ∧ S.c₀ ≤ ‖((holJacMatrix (g k) 0).submatrix ι id).det‖ :=
    fun k => hbad.minor_ge k
  classical
  let ι_seq : ℕ → (Fin q → Fin n) := fun k => Classical.choose (hminor k)
  have hι_seq : ∀ k : ℕ,
      StrictMono (ι_seq k) ∧ S.c₀ ≤ ‖((holJacMatrix (g k) 0).submatrix (ι_seq k) id).det‖ :=
    fun k => Classical.choose_spec (hminor k)
  obtain ⟨ι₀, φ₀, hφ₀_mono, hι₀_eq⟩ := Catlin.Cited.compactnessNorms_finite_subseq ι_seq
  have hM_bound : ∀ k : ℕ, ‖matrixToCLM (holJacMatrix (g (φ₀ k)) 0)‖ ≤ S.C₀ := by
    intro k
    rw [← clmMatrix_fderiv_eq_holJacMatrix (hbad.differentiableAt_zero (φ₀ k)), matrixToCLM_clmMatrix]
    exact hbad.norm_fderiv_zero_le (φ₀ k)
  obtain ⟨A, ψ, hψ_mono, hA_lim, hA_norm_le⟩ :=
    Catlin.Cited.compactnessNorms_matrix_subseq hM_bound
  let φ₁ : ℕ → ℕ := φ₀ ∘ ψ
  have hφ₁_mono : StrictMono φ₁ := hφ₀_mono.comp hψ_mono
  have hA_det_ge : S.c₀ ≤ ‖(A.submatrix ι₀ id).det‖ := by
    have hcont : Continuous fun M : Matrix (Fin n) (Fin q) ℂ => ‖(M.submatrix ι₀ id).det‖ := by
      refine Continuous.norm ?_
      change Continuous (fun M : Matrix (Fin n) (Fin q) ℂ => (M.submatrix ι₀ id).det)
      exact Continuous.matrix_det (continuous_matrix fun i j => (continuous_apply j).comp
        ((continuous_apply (ι₀ i)).comp continuous_id))
    have htend : Filter.Tendsto (fun k => ‖((holJacMatrix (g (φ₁ k)) 0).submatrix ι₀ id).det‖)
        Filter.atTop (𝓝 ‖(A.submatrix ι₀ id).det‖) :=
      (hcont.continuousAt.tendsto).comp hA_lim
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun k => ?_)
    have hk := (hι_seq (φ₁ k)).2
    have hsub : ι_seq (φ₁ k) = ι₀ := hι₀_eq (ψ k)
    rwa [hsub] at hk
  have hA_det_ne : (A.submatrix ι₀ id).det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hA_det_ge
    linarith [S.c₀_pos]
  have hA_rank : A.rank = q := rank_eq_of_submatrix_det_ne_zero A ι₀ hA_det_ne
  have hA_tan : ∀ v : Cn q, dAt (cplx S.r) 0 (matrixToCLM A v) = 0 := by
    have hA_basis : ∀ j : Fin q, dAt (cplx S.r) 0 (matrixToCLM A (Cn.e j)) = 0 := by
      intro j
      have htend_seq : Filter.Tendsto
          (fun k => dAt (cplx S.r) (g₁ (φ₁ k) 0) (fderiv ℂ (g (φ₁ k)) 0 (Cn.e j)))
          Filter.atTop (𝓝 (0 : ℂ)) :=
        (hev_step3 j).comp hφ₁_mono.tendsto_atTop
      have htend_lim : Filter.Tendsto
          (fun k => dAt (cplx S.r) (g₁ (φ₁ k) 0) (fderiv ℂ (g (φ₁ k)) 0 (Cn.e j)))
          Filter.atTop (𝓝 (dAt (cplx S.r) 0 (matrixToCLM A (Cn.e j)))) := by
        have heq_fn :
            (fun k => dAt (cplx S.r) (g₁ (φ₁ k) 0) (fderiv ℂ (g (φ₁ k)) 0 (Cn.e j))) =
            (fun k => ∑ i : Fin n, dz i (cplx S.r) (g₁ (φ₁ k) 0) * holJacMatrix (g (φ₁ k)) 0 i j) := by
          funext k
          rw [dAt_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [fderiv_complex_coord (hbad.differentiableAt_zero (φ₁ k)), holJacMatrix_apply]
          rfl
        have hgoal_eq : dAt (cplx S.r) 0 (matrixToCLM A (Cn.e j)) =
            ∑ i : Fin n, dz i (cplx S.r) 0 * A i j := by
          rw [dAt_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [matrixToCLM_apply]
        rw [heq_fn, hgoal_eq]
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        have hdz_cont : ContinuousAt (dz i (cplx S.r)) 0 :=
          ((S.smooth_r.cplx).dz S.isOpen_U₀ i).continuousOn.continuousAt
            (S.isOpen_U₀.mem_nhds S.zero_mem_U₀)
        have h1 : Filter.Tendsto (fun k => dz i (cplx S.r) (g₁ (φ₁ k) 0)) Filter.atTop
            (𝓝 (dz i (cplx S.r) 0)) :=
          hdz_cont.tendsto.comp (hev_w_tend.comp hφ₁_mono.tendsto_atTop)
        have hcont_ij : Continuous (fun M : Matrix (Fin n) (Fin q) ℂ => M i j) :=
          (continuous_apply j).comp (continuous_apply i)
        have h2 : Filter.Tendsto (fun k => holJacMatrix (g (φ₁ k)) 0 i j) Filter.atTop (𝓝 (A i j)) :=
          hcont_ij.continuousAt.tendsto.comp hA_lim
        exact h1.mul h2
      exact tendsto_nhds_unique htend_lim htend_seq
    intro v
    rw [Cn.eq_sum_smul_e v, map_sum]
    simp only [map_smul]
    have hsum_apply : ∀ i : Fin n,
        (∑ j : Fin q, v j • matrixToCLM A (Cn.e j)) i =
          ∑ j : Fin q, v j * (matrixToCLM A (Cn.e j)) i := by
      intro i
      change (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) (∑ j : Fin q, v j • matrixToCLM A (Cn.e j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    simp only [dAt_def, hsum_apply]
    calc (∑ i : Fin n, dz i (cplx S.r) 0 * ∑ j : Fin q, v j * (matrixToCLM A (Cn.e j)) i)
        = ∑ j : Fin q, v j * dAt (cplx S.r) 0 (matrixToCLM A (Cn.e j)) := by
          simp only [dAt_def, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hA_basis]
  exact ⟨φ₁, A, hφ₁_mono, hA_lim, hA_norm_le, hA_rank, hA_tan⟩

private theorem step5_unitary {n q : ℕ} (S : thm34Setting n q) (A : Matrix (Fin n) (Fin q) ℂ)
    (hA_rank : A.rank = q) (hA_tan : ∀ v : Cn q, dAt (cplx S.r) 0 (matrixToCLM A v) = 0)
    (hqn : q ≤ n - 1) :
    ∃ (U : Cn n ≃ₗᵢ[ℂ] Cn n)
      (hDq' : Catlin.C87.Dq (S.r ∘ U.symm) 0 q = Catlin.C87.Dq S.r 0 q)
      (c : ℂ) (B_inf : Matrix (Fin q) (Fin q) ℂ),
      let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
      let A_inf : Matrix (Fin n) (Fin q) ℂ :=
        clmMatrix U.toLinearIsometry.toContinuousLinearMap * A
      c ≠ 0 ∧
      (∀ ξ : Cn n,
        dAt (cplx S'.r) 0 ξ = c * ξ ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩) ∧
      IsUnit B_inf ∧
      A_inf = Matrix.of (fun i j => if h : i.val < q then B_inf ⟨i.val, h⟩ j else 0) := by
  let H : Submodule ℂ (Cn n) := holTangent S.r 0
  have hfinH : Module.finrank ℂ H = n - 1 :=
    finrank_holTangent_eq S.n_pos S.isDefiningOn.toIsLocalDefining S.zero_mem_U₀
  have hfinCn : Module.finrank ℂ (Cn n) = n := by simp [Cn, CConvexGromov.Cn]
  have hfinH_orth : Module.finrank ℂ Hᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal H
    rw [hfinH, hfinCn] at hsum
    have hn1 : 1 ≤ n := S.n_pos
    omega
  let bH' : OrthonormalBasis (Fin 1) ℂ Hᗮ :=
    (stdOrthonormalBasis ℂ Hᗮ).reindex (finCongr hfinH_orth)
  let f_last : Cn n := (bH' 0 : Cn n)
  have hf_last_mem : f_last ∈ Hᗮ := (bH' 0).2
  have hf_last_norm : ‖f_last‖ = 1 := bH'.orthonormal.1 0
  have hf_last_ne : f_last ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hf_last_norm
    norm_num at hf_last_norm
  let W : Submodule ℂ (Cn n) := LinearMap.range (matrixToCLM A).toLinearMap
  have hfinW : Module.finrank ℂ W = q := by
    rw [finrank_range_matrixToCLM, hA_rank]
  have hWH : W ≤ H := by
    rintro _ ⟨v, rfl⟩
    exact hA_tan v
  let bW : OrthonormalBasis (Fin q) ℂ W :=
    (stdOrthonormalBasis ℂ W).reindex (finCongr hfinW)
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩
  let s_idx : Set (Fin n) := {i : Fin n | i.val < q ∨ i = i_last}
  let v_basis : Fin n → Cn n := fun i =>
    if hi : i.val < q then (bW ⟨i.val, hi⟩ : Cn n)
    else if i = i_last then f_last
    else 0
  have hv_ortho : Orthonormal ℂ (s_idx.domRestrict v_basis) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      change ‖v_basis i‖ = 1
      rcases hi with hiq | rfl
      · simp only [v_basis, hiq, ↓reduceDIte]
        exact bW.orthonormal.1 _
      · have hnot : ¬ (i_last.val < q) := by dsimp [i_last]; omega
        simp only [v_basis, hnot, ↓reduceDIte, ↓reduceIte, hf_last_norm]
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change inner ℂ (v_basis i) (v_basis j) = 0
      rcases hi with hiq | rfl <;> rcases hj with hjq | rfl
      · simp only [v_basis, hiq, hjq, ↓reduceDIte]
        have hne : (⟨i.val, hiq⟩ : Fin q) ≠ ⟨j.val, hjq⟩ := fun heq =>
          hij (Subtype.ext (Fin.ext (Fin.mk.inj heq)))
        exact bW.orthonormal.2 hne
      · have hnot : ¬ (i_last.val < q) := by dsimp [i_last]; omega
        simp only [v_basis, hiq, hnot, ↓reduceDIte, ↓reduceIte]
        have hmemH : (bW ⟨i.val, hiq⟩ : Cn n) ∈ H := hWH (bW ⟨i.val, hiq⟩).2
        exact hf_last_mem _ hmemH
      · have hnot : ¬ (i_last.val < q) := by dsimp [i_last]; omega
        simp only [v_basis, hnot, hjq, ↓reduceDIte, ↓reduceIte]
        have hmemH : (bW ⟨j.val, hjq⟩ : Cn n) ∈ H := hWH (bW ⟨j.val, hjq⟩).2
        exact inner_eq_zero_symm.mp (hf_last_mem _ hmemH)
      · exact False.elim (hij rfl)
  have hcard : Module.finrank ℂ (Cn n) = Fintype.card (Fin n) := by
    rw [hfinCn, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let b₀ : OrthonormalBasis (Fin n) ℂ (Cn n) := EuclideanSpace.basisFun (Fin n) ℂ
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := b.equiv b₀ (Equiv.refl _)
  have hDq' : Catlin.C87.Dq (S.r ∘ U.symm) 0 q = Catlin.C87.Dq S.r 0 q :=
    invariance.2.1 S.smoothNear_r U.toContinuousLinearEquiv q
  let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
  let M_U : Matrix (Fin n) (Fin n) ℂ := clmMatrix U.toLinearIsometry.toContinuousLinearMap
  let A_inf : Matrix (Fin n) (Fin q) ℂ := M_U * A
  let c : ℂ := dAt (cplx S.r) 0 f_last
  let B_inf : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun i j => A_inf ⟨i.val, lt_of_lt_of_le i.isLt S.hq_le⟩ j
  have hb_last : b i_last = f_last := by
    have hmem : i_last ∈ s_idx := Or.inr rfl
    have hnot : ¬ (i_last.val < q) := by dsimp [i_last]; omega
    simpa [v_basis, hnot] using hb i_last hmem
  have hb_lt_q : ∀ i : Fin n, (hi : i.val < q) → b i = (bW ⟨i.val, hi⟩ : Cn n) := by
    intro i hi
    have hmem : i ∈ s_idx := Or.inl hi
    simpa [v_basis, hi] using hb i hmem
  have hH_orth_span : Hᗮ = Submodule.span ℂ ({f_last} : Set (Cn n)) :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf_last_mem))
      (by rw [finrank_span_singleton hf_last_ne, hfinH_orth])).symm
  have hb_mem_H : ∀ i : Fin n, i ≠ i_last → b i ∈ H := by
    intro i hi
    have hbi_orth : b i ∈ Hᗮᗮ := by
      rw [hH_orth_span, Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, ← hb_last, b.orthonormal.2 hi.symm, mul_zero]
    have hclosed : IsClosed (H : Set (Cn n)) := H.closed_of_finiteDimensional
    rw [Submodule.orthogonal_orthogonal_eq_closure, hclosed.submodule_topologicalClosure_eq] at hbi_orth
    exact hbi_orth
  have hU_b : ∀ i : Fin n, U (b i) = (Cn.e i : Cn n) := by
    intro i
    dsimp [U]
    rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
    exact EuclideanSpace.basisFun_apply (Fin n) ℂ i
  have hU_symm_e : ∀ i : Fin n, U.symm (Cn.e i) = b i := by
    intro i
    rw [← hU_b i, U.symm_apply_apply]
  have hc_ne : c ≠ 0 := by
    intro h0
    have hfH : f_last ∈ H := (mem_holTangent S.r 0 f_last).mpr h0
    have h0_eq : f_last = 0 := Submodule.disjoint_def.mp H.orthogonal_disjoint f_last hfH hf_last_mem
    exact hf_last_ne h0_eq
  have hdr' : ∀ ξ : Cn n, dAt (cplx S'.r) 0 ξ = c * ξ i_last := by
    intro ξ
    have hr_diff : DifferentiableAt ℝ (cplx S.r) (U.symm 0) := by
      rw [map_zero]
      exact ((S.smooth_r.cplx).contDiffAt (S.isOpen_U₀.mem_nhds S.zero_mem_U₀)).differentiableAt
        (by simp)
    have hU_diff : DifferentiableAt ℂ U.symm 0 :=
      U.symm.toContinuousLinearEquiv.differentiableAt
    have hfd_U : fderiv ℂ (fun z => U.symm z) 0 =
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      U.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
    change dAt ((cplx S.r) ∘ U.symm) 0 ξ = c * ξ i_last
    rw [dAt_comp_holomorphic hr_diff hU_diff ξ, map_zero, hfd_U]
    change dAt (cplx S.r) 0 (U.symm ξ) = c * ξ i_last
    have hξ_sum : U.symm ξ = ∑ i : Fin n, ξ i • b i := by
      conv_lhs => rw [Cn.eq_sum_smul_e ξ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hU_symm_e i]
    rw [hξ_sum]
    have hsum_dAt : dAt (cplx S.r) 0 (∑ i : Fin n, ξ i • b i) =
        ∑ i : Fin n, ξ i * dAt (cplx S.r) 0 (b i) := by
      have hcoord : ∀ k : Fin n, (∑ i : Fin n, ξ i • b i) k = ∑ i : Fin n, ξ i * b i k := by
        intro k
        change (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) (∑ i : Fin n, ξ i • b i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      simp only [dAt_def, hcoord, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_dAt]
    have hzero_other : ∀ i : Fin n, i ≠ i_last → ξ i * dAt (cplx S.r) 0 (b i) = 0 := by
      intro i hi
      have hmem : b i ∈ H := hb_mem_H i hi
      change b i ∈ holTangent S.r 0 at hmem
      rw [mem_holTangent] at hmem
      rw [hmem, mul_zero]
    rw [Finset.sum_eq_single i_last (fun i _ hi => hzero_other i hi) (fun h => absurd (Finset.mem_univ _) h)]
    rw [hb_last, mul_comm]
  have hA_inf_bottom : ∀ (i : Fin n) (j : Fin q), ¬ (i.val < q) → A_inf i j = 0 := by
    intro i j hi_ge
    have hW_span : W = Submodule.span ℂ (Set.range fun k : Fin q => b ⟨k.val, lt_of_lt_of_le k.isLt S.hq_le⟩) := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [hb_lt_q ⟨k.val, lt_of_lt_of_le k.isLt S.hq_le⟩ k.isLt]
        exact (bW k).2
      · have hinj : Function.Injective (fun k : Fin q => (⟨k.val, lt_of_lt_of_le k.isLt S.hq_le⟩ : Fin n)) :=
          fun k₁ k₂ h => Fin.ext (Fin.mk.inj h)
        have hli : LinearIndependent ℂ (fun k : Fin q => b ⟨k.val, lt_of_lt_of_le k.isLt S.hq_le⟩) :=
          b.toBasis.linearIndependent.comp _ hinj
        rw [finrank_span_eq_card hli, Fintype.card_fin, hfinW]
    have hwj_mem : matrixToCLM A (Cn.e j) ∈ W := ⟨Cn.e j, rfl⟩
    have horth : inner ℂ (b i) (matrixToCLM A (Cn.e j)) = 0 := by
      have hbi_orth : b i ∈ Wᗮ := by
        rw [hW_span, Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
          (fun α _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hu
        rintro _ ⟨k, rfl⟩
        have hne : (⟨k.val, lt_of_lt_of_le k.isLt S.hq_le⟩ : Fin n) ≠ i := fun h => by
          have := congrArg Fin.val h
          dsimp at this
          omega
        exact b.orthonormal.2 hne
      exact inner_eq_zero_symm.mp (hbi_orth _ hwj_mem)
    have hAij_eq : A_inf i j = (U (matrixToCLM A (Cn.e j))) i := by
      have hm : matrixToCLM A_inf = U.toLinearIsometry.toContinuousLinearMap.comp (matrixToCLM A) :=
        (matrixToCLM_mul_eq M_U A).trans (by rw [matrixToCLM_clmMatrix])
      have h1 := congrArg (fun L : Cn q →L[ℂ] Cn n => (L (Cn.e j)) i) hm
      simpa [matrixToCLM_apply] using h1
    have hcoord_inner : (U (matrixToCLM A (Cn.e j))) i = inner ℂ (Cn.e i : Cn n) (U (matrixToCLM A (Cn.e j))) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cn.e, Pi.single_apply]
    rw [hAij_eq, hcoord_inner, ← hU_b i, U.inner_map_map, horth]
  have hA_inf_eq :
      A_inf = Matrix.of (fun i j => if h : i.val < q then B_inf ⟨i.val, h⟩ j else 0) := by
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact hA_inf_bottom i j h
  have hB_inf_unit : IsUnit B_inf := by
    have hinj : Function.Injective B_inf.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hAinf_v : A_inf.mulVec v = 0 := by
        ext i
        by_cases hi : i.val < q
        · have hrow : A_inf.mulVec v i = B_inf.mulVec v ⟨i.val, hi⟩ := by
            simp only [Matrix.mulVec, dotProduct, B_inf, Matrix.of_apply]
          rw [hrow]
          exact congrFun hv ⟨i.val, hi⟩
        · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hA_inf_bottom i j hi, zero_mul]
      have hAv : matrixToCLM A (Cn.mk v) = 0 := by
        apply U.injective
        rw [map_zero]
        have hm : U (matrixToCLM A (Cn.mk v)) = matrixToCLM A_inf (Cn.mk v) := by
          have hm0 : matrixToCLM A_inf = U.toLinearIsometry.toContinuousLinearMap.comp (matrixToCLM A) :=
            (matrixToCLM_mul_eq M_U A).trans (by rw [matrixToCLM_clmMatrix])
          exact (congrArg (fun L : Cn q →L[ℂ] Cn n => L (Cn.mk v)) hm0).symm
        rw [hm]
        apply Cn.ext
        intro i
        simpa [matrixToCLM_apply, Matrix.mulVec, dotProduct] using congrFun hAinf_v i
      have hinjA : Function.Injective (matrixToCLM A).toLinearMap := by
        rw [← LinearMap.ker_eq_bot]
        have hrk := LinearMap.finrank_range_add_finrank_ker (matrixToCLM A).toLinearMap
        rw [finrank_range_matrixToCLM, hA_rank] at hrk
        have hdom : Module.finrank ℂ (Cn q) = q := by simp [Cn, CConvexGromov.Cn]
        rw [hdom] at hrk
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hv0 : Cn.mk v = 0 := hinjA (by simpa using hAv)
      funext j
      exact congrArg (fun u : Cn q => u j) hv0
    have hsurj : Function.Surjective B_inf.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    classical
    have hex : ∀ j : Fin q, ∃ w : Fin q → ℂ, B_inf.mulVec w = Pi.single j 1 :=
      fun j => hsurj (Pi.single j 1)
    let C_inv : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => Classical.choose (hex j) i
    have hmul_one : B_inf * C_inv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hspec := congrFun (Classical.choose_spec (hex j)) i
      simpa [Matrix.mulVec, dotProduct, C_inv, Pi.single_apply, eq_comm] using hspec
    have hdet_mul : B_inf.det * C_inv.det = 1 := by
      have h := congrArg Matrix.det hmul_one
      rwa [Matrix.det_mul, Matrix.det_one] at h
    have hdet_ne : B_inf.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet_mul
      exact zero_ne_one hdet_mul
    exact (Matrix.isUnit_iff_isUnit_det B_inf).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  exact ⟨U, hDq', c, B_inf, hc_ne, hdr', hB_inf_unit, hA_inf_eq⟩

private theorem step6_prepare {n q : ℕ} (S S' : thm34Setting n q)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    (hS'_r : ∀ z : Cn n, S'.r z = S.r (U.symm z))
    (hS'_Ω : S'.Ω = U.toHomeomorph '' S.Ω)
    (hS'_U₀ : S'.U₀ = U '' S.U₀)
    (hS'_N : S'.N = S.N)
    (hS'_η₀ : S'.η₀ = S.η₀)
    (hS'_C₀ : S'.C₀ = S.C₀)
    {ρ_bs : ℝ} (hρ_bs_cb_U₀ : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S.U₀)
    {M₁ : ℕ} {A₁ C₂ : ℝ}
    {σ s : ℕ → ℝ} (hs_pos : ∀ k : ℕ, 0 < s k)
    (hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)))
    {g₁ : ℕ → Cn q → Cn n}
    (hev_w_tend : Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hg₁_mem : ∀ᶠ k : ℕ in Filter.atTop, g₁ k 0 ∈ frontier S.Ω ∩ S.U₀)
    {p₂ : ℕ → Fin n → Poly (Fin q)} {g₂ : ℕ → Cn q → Cn n}
    (hg₂_eq : ∀ k : ℕ, ∀ x : Cn q, g₂ k x = Cn.mk fun i => Poly.toFn (p₂ k i) x)
    {g : ℕ → Cn q → Cn n}
    (hev_step2 : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁) ∧
      g₂ k 0 = g₁ k 0 ∧
      fderiv ℂ (g₂ k) 0 = fderiv ℂ (g k) 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), |S.r (g₂ k x)| ≤ C₂ * (s k) ^ ((2 * S.N : ℝ) + S.η₀ / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k),
        ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ ≤
          C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀) ∧
      Set.MapsTo (g₂ k) (Metric.ball (0 : Cn q) (s k)) (Metric.ball (g₁ k 0) (2 * S.C₀ * s k)))
    {φ₁ : ℕ → ℕ} (hφ₁_mono : StrictMono φ₁) :
    Metric.closedBall (0 : Cn n) ρ_bs ⊆ S'.U₀ ∧
    ∃ (s' : ℕ → ℝ) (p₂' : ℕ → Fin n → Poly (Fin q)) (g₂' : ℕ → Cn q → Cn n),
      (∀ k : ℕ, 0 < s' k) ∧
      Filter.Tendsto s' Filter.atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ∀ x : Cn q, g₂' k x = Cn.mk fun i => Poly.toFn (p₂' k i) x) ∧
      Filter.Tendsto (fun k : ℕ => g₂' k 0) Filter.atTop (𝓝 (0 : Cn n)) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        (∀ i : Fin n, Poly.IsHolomorphic (p₂' k i) ∧ (p₂' k i).totalDegree < M₁) ∧
        g₂' k 0 ∈ frontier S'.Ω ∩ S'.U₀ ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 2 * S'.C₀) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₂' k x)| ≤ C₂ * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
          ‖fderiv ℂ (g₂' k) x - U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)‖ ≤
            C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1)) ∧
        Set.MapsTo (g₂' k) (Metric.ball (0 : Cn q) (s' k)) (Metric.ball (g₂' k 0) (2 * S'.C₀ * s' k))) := by
  have hρ_bs_cb_U₀' : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S'.U₀ := by
    intro z hz
    have hUz : U.symm z ∈ Metric.closedBall (0 : Cn n) ρ_bs := by
      simpa [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
    rw [hS'_U₀]
    exact ⟨U.symm z, hρ_bs_cb_U₀ hUz, U.apply_symm_apply z⟩
  let M_U : Matrix (Fin n) (Fin n) ℂ := clmMatrix U.toLinearIsometry.toContinuousLinearMap
  let s' : ℕ → ℝ := fun k => s (φ₁ k)
  let p₂' : ℕ → Fin n → Poly (Fin q) := fun k => linearTransformPolys M_U (p₂ (φ₁ k))
  let g₂' : ℕ → Cn q → Cn n := fun k x => U (g₂ (φ₁ k) x)
  have hs'_pos : ∀ k : ℕ, 0 < s' k := fun k => hs_pos (φ₁ k)
  have hs'_tendsto : Filter.Tendsto s' Filter.atTop (𝓝 (0 : ℝ)) :=
    hs_tendsto.comp hφ₁_mono.tendsto_atTop
  have hg₂'_eq_poly : ∀ k : ℕ, ∀ x : Cn q, g₂' k x = Cn.mk fun i => Poly.toFn (p₂' k i) x := by
    intro k x
    dsimp [g₂', p₂']
    rw [hg₂_eq (φ₁ k) x]
    exact (linearTransformPolys_toFn U (p₂ (φ₁ k)) x).symm
  have hev_g₂'0_tend : Filter.Tendsto (fun k : ℕ => g₂' k 0) Filter.atTop (𝓝 (0 : Cn n)) := by
    have hev_eq : (fun k : ℕ => g₂' k 0) =ᶠ[Filter.atTop] fun k => U (g₁ (φ₁ k) 0) := by
      filter_upwards [hφ₁_mono.tendsto_atTop.eventually hev_step2] with k hk
      dsimp [g₂']
      rw [hk.2.1]
    rw [Filter.tendsto_congr' hev_eq]
    simpa [Function.comp_def, map_zero] using
      (U.continuous.continuousAt.tendsto).comp (hev_w_tend.comp hφ₁_mono.tendsto_atTop)
  have hev_g₂'_props : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂' k i) ∧ (p₂' k i).totalDegree < M₁) ∧
      g₂' k 0 ∈ frontier S'.Ω ∩ S'.U₀ ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 2 * S'.C₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₂' k x)| ≤ C₂ * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        ‖fderiv ℂ (g₂' k) x - U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)‖ ≤
          C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1)) ∧
      Set.MapsTo (g₂' k) (Metric.ball (0 : Cn q) (s' k)) (Metric.ball (g₂' k 0) (2 * S'.C₀ * s' k)) := by
    filter_upwards [hφ₁_mono.tendsto_atTop.eventually hg₁_mem,
      hφ₁_mono.tendsto_atTop.eventually hev_step2] with k hw_mem hk₂
    obtain ⟨hp_lt, hg₂0, _, hr₂_bd, hfd₂_sub, hfd₂_2C0, hmaps₂⟩ := hk₂
    have hm1_pos : 0 < M₁ := by
      by_contra h0
      have hlt : M₁ = 0 := by omega
      have := (hp_lt ⟨0, S.n_pos⟩).2
      omega
    have hp'_lt : ∀ i : Fin n, Poly.IsHolomorphic (p₂' k i) ∧ (p₂' k i).totalDegree < M₁ := fun i =>
      ⟨linearTransformPolys_isHolomorphic M_U (fun m => (hp_lt m).1) i,
       linearTransformPolys_totalDegree_lt M_U hm1_pos (fun m => (hp_lt m).2) i⟩
    have hg₂'0_mem : g₂' k 0 ∈ frontier S'.Ω ∩ S'.U₀ := by
      have hU_front : U (g₁ (φ₁ k) 0) ∈ frontier S'.Ω := by
        rw [hS'_Ω, ← U.toHomeomorph.image_frontier S.Ω]
        exact ⟨g₁ (φ₁ k) 0, hw_mem.1, rfl⟩
      have hU_U₀ : U (g₁ (φ₁ k) 0) ∈ S'.U₀ := by
        rw [hS'_U₀]
        exact ⟨g₁ (φ₁ k) 0, hw_mem.2, rfl⟩
      simpa [g₂', hg₂0] using And.intro hU_front hU_U₀
    have hfd_g₂' : ∀ x : Cn q,
        fderiv ℂ (g₂' k) x = U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g₂ (φ₁ k)) x) := by
      intro x
      have hg₂_diff : DifferentiableAt ℂ (g₂ (φ₁ k)) x := by
        have hg_fn : g₂ (φ₁ k) = fun y => Cn.mk fun i => Poly.toFn (p₂ (φ₁ k) i) y :=
          funext (hg₂_eq (φ₁ k))
        rw [hg_fn]
        have hcoord : ∀ i : Fin n, DifferentiableAt ℂ (fun y => Poly.toFn (p₂ (φ₁ k) i) y) x := fun i =>
          (hp_lt i).1.differentiable_toFn x
        exact differentiableAt_complex_cn_iff.mpr hcoord
      exact (U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hg₂_diff.hasFDerivAt).fderiv
    have hfd_norm : ∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 2 * S'.C₀ := by
      intro x hx
      rw [hfd_g₂' x, hS'_C₀]
      exact (norm_linearIsometry_comp_le U _).trans (hfd₂_2C0 x hx)
    have hr'_bd : ∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        |S'.r (g₂' k x)| ≤ C₂ * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2) := by
      intro x hx
      have heq_r : S'.r (g₂' k x) = S.r (g₂ (φ₁ k) x) := by
        dsimp [g₂']
        rw [hS'_r, U.symm_apply_apply]
      rw [heq_r, hS'_N, hS'_η₀]
      exact hr₂_bd x hx
    have hfd_sub' : ∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        ‖fderiv ℂ (g₂' k) x - U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)‖ ≤
          C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1) := by
      intro x hx
      rw [hfd_g₂' x, ← ContinuousLinearMap.comp_sub]
      exact (norm_linearIsometry_comp_le U _).trans (hfd₂_sub x hx)
    have hmaps' : Set.MapsTo (g₂' k) (Metric.ball (0 : Cn q) (s' k))
        (Metric.ball (g₂' k 0) (2 * S'.C₀ * s' k)) := by
      intro x hx
      have hdist : dist (g₂' k x) (g₂' k 0) = dist (g₂ (φ₁ k) x) (g₁ (φ₁ k) 0) := by
        dsimp [g₂']
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, U.norm_map, hg₂0]
      rw [Metric.mem_ball, hdist, hS'_C₀]
      exact hmaps₂ hx
    exact ⟨hp'_lt, hg₂'0_mem, hfd_norm, hr'_bd, hfd_sub', hmaps'⟩
  exact ⟨hρ_bs_cb_U₀', s', p₂', g₂', hs'_pos, hs'_tendsto, hg₂'_eq_poly, hev_g₂'0_tend, hev_g₂'_props⟩

private theorem step6_apply_nc {n q : ℕ} (S' : thm34Setting n q)
    {c : ℂ} (hc_ne : c ≠ 0)
    (hdr' : ∀ ξ : Cn n, dAt (cplx S'.r) 0 ξ = c * ξ ⟨n - 1, Nat.sub_lt S'.n_pos Nat.one_pos⟩)
    {ρ_D C_D : ℝ} {h : Cn n → Poly (Fin n)}
    {F G :
      Cn n →
        Fin (((midxLe (Fin n) (2 * S'.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card) →
          Poly (Fin n)}
    (hDecomp :
      let d_K : ℕ := ((midxLe (Fin n) (2 * S'.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let J : Cn n → Cn n → ℂ := fun w z =>
        Poly.toFn (wirtTaylorPoly (2 * S'.K) (cplx S'.r) w) (z - w)
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
      0 < ρ_D ∧ 0 < C_D ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S'.K ∧
        (∀ j : Fin d_K,
          Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S'.K - 1) ∧
        (∀ j : Fin d_K,
          Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S'.K - 1) ∧
        (∀ z : Cn n,
          J w z =
            ((S'.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D →
          ‖cplx S'.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S'.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S'.r) w ξ) ∧
        (∀ g₀ : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g₀ V) →
          g₀ 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S'.K →
            wirt α 0 (fun x => J w (g₀ x)) 0 = wirt α 0 (fun x => hw w (g₀ x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S'.K →
            wirt α β (fun x => J w (g₀ x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g₀ x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g₀ x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β)
          (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β)
          (Metric.closedBall (0 : Cn n) ρ_D)))
    {M₁ : ℕ} {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    {s' : ℕ → ℝ} (hs'_pos : ∀ k : ℕ, 0 < s' k)
    (hs'_tendsto : Filter.Tendsto s' Filter.atTop (𝓝 (0 : ℝ)))
    {p₂' : ℕ → Fin n → Poly (Fin q)} {g₂' : ℕ → Cn q → Cn n}
    (hg₂'_eq_poly : ∀ k : ℕ, ∀ x : Cn q, g₂' k x = Cn.mk fun i => Poly.toFn (p₂' k i) x)
    (hev_g₂'0_tend : Filter.Tendsto (fun k : ℕ => g₂' k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hev_g₂'_nc : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂' k i) ∧ (p₂' k i).totalDegree < M₁) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 2 * S'.C₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₂' k x)| ≤ C₂ * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2))) :
    ∃ (C_N ρ_N : ℝ) (g₃ : ℕ → Cn q → Cn n),
      0 < C_N ∧ 0 < ρ_N ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
        g₃ k 0 = g₂' k 0 ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖g₃ k x - g₂' k x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
          ‖fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2 - 1)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₃ k x)| ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
        (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
          wirt α 0 (fun x => Poly.toFn (h (g₂' k 0)) (g₃ k x)) 0 = 0) := by
  let η₁ : ℝ := S'.η₀ / 2
  have hη₁_Ioc : η₁ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨half_pos S'.η₀_pos, (half_le_self S'.η₀_pos.le).trans S'.η₀_le_one⟩
  obtain ⟨C_N, ρ_N, hC_N_pos, hρ_N_pos, hnc⟩ :=
    normalCorrection S' hc_ne hdr' hDecomp M₁ hC₂_pos hη₁_Ioc
  let step6_cond : ℕ → Prop := fun k =>
    s' k ∈ Set.Ioc (0 : ℝ) ρ_N ∧
    (∀ i : Fin n, Poly.IsHolomorphic (p₂' k i) ∧ (p₂' k i).totalDegree < M₁) ∧
    g₂' k 0 ∈ Metric.ball (0 : Cn n) ρ_N ∧
    (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 3 * S'.C₀) ∧
    (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₂' k x)| ≤ C₂ * (s' k) ^ ((2 * S'.N : ℝ) + η₁))
  have hstep6_ex : ∀ k : ℕ, step6_cond k →
      ∃ g' : Cn q → Cn n,
        DifferentiableOn ℂ g' (Metric.ball (0 : Cn q) (s' k)) ∧
        g' 0 = g₂' k 0 ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖g' x - g₂' k x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
          ‖fderiv ℂ g' x - fderiv ℂ (g₂' k) x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁ - 1)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g' x)| ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁)) ∧
        (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
          wirt α 0 (fun x => Poly.toFn (h (g₂' k 0)) (g' x)) 0 = 0) := by
    intro k hk
    exact hnc (s' k) hk.1 (g₂' k) ⟨p₂' k, hk.2.1, fun x _ => hg₂'_eq_poly k x⟩
      hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
  classical
  let g₃ : ℕ → Cn q → Cn n := fun k =>
    if hk : step6_cond k then Classical.choose (hstep6_ex k hk) else fun _ => 0
  have hev_step6 : ∀ᶠ k : ℕ in Filter.atTop,
      DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
      g₃ k 0 = g₂' k 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖g₃ k x - g₂' k x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        ‖fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁ - 1)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₃ k x)| ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁)) ∧
      (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (g₂' k 0)) (g₃ k x)) 0 = 0) := by
    filter_upwards [hev_g₂'_nc, hs'_tendsto.eventually (gt_mem_nhds hρ_N_pos),
      hev_g₂'0_tend.eventually (Metric.ball_mem_nhds (0 : Cn n) hρ_N_pos)] with k hk₂' hsk_lt h0_ball
    have hcond : step6_cond k :=
      ⟨⟨hs'_pos k, hsk_lt.le⟩, hk₂'.1, h0_ball,
        fun x hx => (hk₂'.2.1 x hx).trans (by linarith [S'.C₀_nonneg]), hk₂'.2.2⟩
    have hg₃_eq : g₃ k = Classical.choose (hstep6_ex k hcond) :=
      dite_eq_left_of_eq_true (eq_true hcond)
    rw [hg₃_eq]
    exact Classical.choose_spec (hstep6_ex k hcond)
  exact ⟨C_N, ρ_N, g₃, hC_N_pos, hρ_N_pos, hev_step6⟩

private theorem step7_estimates {n q : ℕ} (S' : thm34Setting n q) (hN'_ge1 : 1 ≤ S'.N)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n) {A : Matrix (Fin n) (Fin q) ℂ}
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hg_diff : ∀ k : ℕ, DifferentiableAt ℂ (g k) 0)
    {φ₁ : ℕ → ℕ} (hφ₁_mono : StrictMono φ₁)
    (hA_lim : Filter.Tendsto (fun k => holJacMatrix (g (φ₁ k)) 0) Filter.atTop (𝓝 A))
    (hA_norm_le : ‖matrixToCLM A‖ ≤ S'.C₀)
    {ρ_bs : ℝ} (hρ_bs_pos : 0 < ρ_bs)
    (hρ_bs_cb_U₀' : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S'.U₀)
    {M₁ : ℕ} {A₁ C₂ : ℝ}
    (hev_dg₂_tend : Filter.Tendsto
      (fun k : ℕ => C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1))
      Filter.atTop (𝓝 (0 : ℝ)))
    {s' : ℕ → ℝ} (hs'_pos : ∀ k : ℕ, 0 < s' k)
    (hs'_tendsto : Filter.Tendsto s' Filter.atTop (𝓝 (0 : ℝ)))
    {g₂' : ℕ → Cn q → Cn n}
    (hev_g₂'0_tend : Filter.Tendsto (fun k : ℕ => g₂' k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hev_g₂'_props : ∀ᶠ k : ℕ in Filter.atTop,
      g₂' k 0 ∈ frontier S'.Ω ∩ S'.U₀ ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₂' k) x‖ ≤ 2 * S'.C₀) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        ‖fderiv ℂ (g₂' k) x - U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)‖ ≤
          C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1)) ∧
      Set.MapsTo (g₂' k) (Metric.ball (0 : Cn q) (s' k)) (Metric.ball (g₂' k 0) (2 * S'.C₀ * s' k)))
    {C_N : ℝ} (hC_N_pos : 0 < C_N) {g₃ : ℕ → Cn q → Cn n}
    (h : Cn n → Poly (Fin n))
    (hev_step6 : ∀ᶠ k : ℕ in Filter.atTop,
      DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
      g₃ k 0 = g₂' k 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖g₃ k x - g₂' k x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k),
        ‖fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x‖ ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2 - 1)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s' k), |S'.r (g₃ k x)| ≤ C_N * (s' k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 2)) ∧
      (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (g₂' k 0)) (g₃ k x)) 0 = 0)) :
    let A_inf : Matrix (Fin n) (Fin q) ℂ :=
      clmMatrix U.toLinearIsometry.toContinuousLinearMap * A
    ∃ (M₂ : ℕ) (C_hat A₂ : ℝ) (E_seq : ℕ → ℝ) (ρ_raw : ℕ → ℝ)
      (p_hat_raw : ℕ → Fin n → Poly (Fin q)) (g_hat_raw : ℕ → Cn q → Cn n) (w_raw : ℕ → Cn n),
      2 * S'.N + 1 ≤ M₂ ∧ 0 < C_hat ∧ 1 < A₂ ∧
      Filter.Tendsto E_seq Filter.atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ρ_raw k = (s' k) ^ A₂) ∧
      (∀ k : ℕ, w_raw k = g₂' k 0) ∧
      (∀ k : ℕ, ∀ x : Cn q, g_hat_raw k x = Cn.mk fun i => Poly.toFn (p_hat_raw k i) x) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        s' k ≤ 1 ∧
        (∀ i : Fin n, Poly.IsHolomorphic (p_hat_raw k i) ∧ (p_hat_raw k i).totalDegree < M₂) ∧
        g_hat_raw k 0 = w_raw k ∧
        w_raw k ∈ frontier S'.Ω ∧
        (∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M₂ →
          wirt α β (fun x => g_hat_raw k x i - g₃ k x i) 0 = 0) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k),
          |S'.r (g_hat_raw k x)| ≤ C_hat * (ρ_raw k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 4)) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf‖ ≤ E_seq k) ∧
        (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x‖ ≤ 3 * S'.C₀) ∧
        DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
        g₃ k 0 = w_raw k ∧
        (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
          wirt α 0 (fun x => Poly.toFn (h (w_raw k)) (g₃ k x)) 0 = 0)) := by
  let M_U : Matrix (Fin n) (Fin n) ℂ := clmMatrix U.toLinearIsometry.toContinuousLinearMap
  let A_inf : Matrix (Fin n) (Fin q) ℂ := M_U * A
  let η₁ : ℝ := S'.η₀ / 2
  have hη₁_Ioc : η₁ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨half_pos S'.η₀_pos, (half_le_self S'.η₀_pos.le).trans S'.η₀_le_one⟩
  let η : ℝ := S'.η₀ / 4
  have hη_eq : η₁ / 2 = η := by dsimp [η, η₁]; ring
  let A₂ : ℝ := ((2 * S'.N : ℝ) + η₁) / ((2 * S'.N : ℝ) + η₁ / 2)
  have hE₀₂_pos : 0 < (2 * S'.N : ℝ) + η₁ / 2 := by
    have hN_nn : (0 : ℝ) ≤ (2 * S'.N : ℝ) := by positivity
    linarith [hη₁_Ioc.1]
  have hA₂_gt_one : 1 < A₂ := by
    dsimp [A₂]
    rw [one_lt_div hE₀₂_pos]
    linarith [hη₁_Ioc.1]
  have hM₂_ex : ∃ M₂ : ℕ, 2 ≤ M₂ ∧ 2 * S'.N + 1 ≤ M₂ ∧
      max (max ((2 * S'.N + 1 : ℕ) : ℝ) 2)
        ((A₂ * ((2 * S'.N : ℝ) + η₁ / 2) - 1) / (A₂ - 1)) ≤ (M₂ : ℝ) := by
    let M₂₀ : ℕ := ⌈max (max ((2 * S'.N + 1 : ℕ) : ℝ) 2)
      ((A₂ * ((2 * S'.N : ℝ) + η₁ / 2) - 1) / (A₂ - 1))⌉₊
    have hM₂₀ : max (max ((2 * S'.N + 1 : ℕ) : ℝ) 2)
        ((A₂ * ((2 * S'.N : ℝ) + η₁ / 2) - 1) / (A₂ - 1)) ≤ (M₂₀ : ℝ) := Nat.le_ceil _
    refine ⟨M₂₀, ?_, ?_, hM₂₀⟩
    · exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hM₂₀)
    · exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hM₂₀)
  obtain ⟨M₂, hM₂_ge_two, hM₂_ge_N, hM₂_bound⟩ := hM₂_ex
  have h3C₀_ge1 : 1 ≤ 3 * S'.C₀ := by linarith [S'.one_le_C₀]
  obtain ⟨C_hat, σ_star_hat, hC_hat_pos, hσ_star_hat_pos, hrt_hat⟩ :=
    restrictTruncate S' hρ_bs_pos hρ_bs_cb_U₀' hη₁_Ioc h3C₀_ge1 hC_N_pos (2 * S'.N + 1) hM₂_bound
  let ρ_raw : ℕ → ℝ := fun k => (s' k) ^ A₂
  let p_hat_raw : ℕ → Fin n → Poly (Fin q) := fun k i => wirtTaylorPoly (M₂ - 1) (fun y => g₃ k y i) 0
  let g_hat_raw : ℕ → Cn q → Cn n := fun k x => Cn.mk fun i => Poly.toFn (p_hat_raw k i) x
  let w_raw : ℕ → Cn n := fun k => g₂' k 0
  let E_seq : ℕ → ℝ := fun k =>
    C_hat * (s' k) ^ ((A₂ - 1) * ((M₂ : ℝ) - 1)) +
    C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁ - 1) +
    (C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1)) +
    ‖U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0) - matrixToCLM A_inf‖
  have hpow_M₂_pos : 0 < (A₂ - 1) * ((M₂ : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge_two
      linarith
    exact mul_pos (sub_pos.mpr hA₂_gt_one) (by linarith)
  have hexp_N_pos : 0 < (2 * S'.N : ℝ) + η₁ := by
    have hN_nn : (0 : ℝ) ≤ (2 * S'.N : ℝ) := by positivity
    linarith [hη₁_Ioc.1]
  have hexp_N1_pos : 0 < (2 * S'.N : ℝ) + η₁ - 1 := by
    have : (1 : ℝ) ≤ (S'.N : ℝ) := by exact_mod_cast hN'_ge1
    linarith [hη₁_Ioc.1]
  have htend_E : Filter.Tendsto E_seq Filter.atTop (𝓝 (0 : ℝ)) := by
    have ht1 : Filter.Tendsto (fun k : ℕ => C_hat * (s' k) ^ ((A₂ - 1) * ((M₂ : ℝ) - 1)))
        Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_rpow_const_at_zero hpow_M₂_pos (fun k => (hs'_pos k).le) hs'_tendsto).const_mul C_hat
    have ht2 : Filter.Tendsto (fun k : ℕ => C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_rpow_const_at_zero hexp_N1_pos (fun k => (hs'_pos k).le) hs'_tendsto).const_mul C_N
    have ht3 : Filter.Tendsto
        (fun k : ℕ => C₂ * (σ (φ₁ k)) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ (φ₁ k)) ^ (A₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) :=
      hev_dg₂_tend.comp hφ₁_mono.tendsto_atTop
    have ht4 : Filter.Tendsto
        (fun k : ℕ => ‖U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0) - matrixToCLM A_inf‖)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      have hclm_lim : Filter.Tendsto (fun k => matrixToCLM (holJacMatrix (g (φ₁ k)) 0))
          Filter.atTop (𝓝 (matrixToCLM A)) :=
        (Catlin.Standard.Algebra.continuous_matrixToCLM.continuousAt.tendsto).comp hA_lim
      have hsub0 : Filter.Tendsto
          (fun k => matrixToCLM (holJacMatrix (g (φ₁ k)) 0) - matrixToCLM A)
          Filter.atTop (𝓝 (0 : Cn q →L[ℂ] Cn n)) := by
        have hlim0 := hclm_lim.sub (tendsto_const_nhds (x := matrixToCLM A))
        rwa [sub_self] at hlim0
      have hsub_lim : Filter.Tendsto (fun k => ‖fderiv ℂ (g (φ₁ k)) 0 - matrixToCLM A‖)
          Filter.atTop (𝓝 (0 : ℝ)) := by
        have h0 := tendsto_zero_iff_norm_tendsto_zero.mp hsub0
        refine h0.congr fun k => ?_
        rw [← clmMatrix_fderiv_eq_holJacMatrix (hg_diff (φ₁ k)), matrixToCLM_clmMatrix]
      have hm0 : matrixToCLM A_inf =
          U.toLinearIsometry.toContinuousLinearMap.comp (matrixToCLM A) :=
        (matrixToCLM_mul_eq M_U A).trans (by rw [matrixToCLM_clmMatrix])
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub_lim
        (fun k => norm_nonneg _) (fun k => ?_)
      rw [hm0, ← ContinuousLinearMap.comp_sub]
      exact norm_linearIsometry_comp_le U _
    simpa [E_seq] using ((ht1.add ht2).add ht3).add ht4
  have htend_maps3 :
      Filter.Tendsto
        (fun k : ℕ => C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁) + 2 * S'.C₀ * s' k + ‖g₂' k 0‖)
        Filter.atTop (𝓝 (0 : ℝ)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁)) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_rpow_const_at_zero hexp_N_pos (fun k => (hs'_pos k).le) hs'_tendsto).const_mul C_N
    have h2 : Filter.Tendsto (fun k : ℕ => 2 * S'.C₀ * s' k) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using hs'_tendsto.const_mul (2 * S'.C₀)
    have h3 : Filter.Tendsto (fun k : ℕ => ‖g₂' k 0‖) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hev_g₂'0_tend
    simpa using (h1.add h2).add h3
  have hev_step7 : ∀ᶠ k : ℕ in Filter.atTop,
      s' k ≤ 1 ∧
      (∀ i : Fin n, Poly.IsHolomorphic (p_hat_raw k i) ∧ (p_hat_raw k i).totalDegree < M₂) ∧
      g_hat_raw k 0 = w_raw k ∧
      w_raw k ∈ frontier S'.Ω ∧
      (∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M₂ →
        wirt α β (fun x => g_hat_raw k x i - g₃ k x i) 0 = 0) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), |S'.r (g_hat_raw k x)| ≤ C_hat * (ρ_raw k) ^ ((2 * S'.N : ℝ) + η)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf‖ ≤ E_seq k) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x‖ ≤ 3 * S'.C₀) ∧
      DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
      g₃ k 0 = w_raw k ∧
      (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (w_raw k)) (g₃ k x)) 0 = 0) := by
    have htend_cN_fd : Filter.Tendsto (fun k : ℕ => C_N * (s' k) ^ ((2 * S'.N : ℝ) + η₁ - 1))
        Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_rpow_const_at_zero hexp_N1_pos (fun k => (hs'_pos k).le) hs'_tendsto).const_mul C_N
    filter_upwards [hev_g₂'_props, hev_step6,
      hs'_tendsto.eventually (gt_mem_nhds (lt_min one_pos hσ_star_hat_pos)),
      htend_maps3.eventually (gt_mem_nhds (by positivity : 0 < ρ_bs / 2)),
      htend_cN_fd.eventually (gt_mem_nhds S'.C₀_pos),
      htend_E.eventually (gt_mem_nhds S'.C₀_pos)] with
      k hk₂' hk₆ hsk_min hmaps3_lt hfd_small hE_small
    obtain ⟨h0_mem, hfd₂'_2C0, hfd₂'_sub, hmaps₂'⟩ := hk₂'
    obtain ⟨hg₃_diff, hg₃0, hg₃_diff_norm, hg₃_fd_norm, hr₃_bd, hhw_vanish⟩ := hk₆
    have hsk_le_1 : s' k ≤ 1 := (hsk_min.trans_le (min_le_left _ _)).le
    have hsk_in : s' k ∈ Set.Ioc (0 : ℝ) σ_star_hat :=
      ⟨hs'_pos k, (hsk_min.trans_le (min_le_right _ _)).le⟩
    have hmaps₃ : Set.MapsTo (g₃ k) (Metric.ball (0 : Cn q) (s' k)) (Metric.ball (0 : Cn n) (ρ_bs / 2)) := by
      intro x hx
      have htri1 : ‖g₃ k x‖ ≤ ‖g₃ k x - g₂' k x‖ + ‖g₂' k x‖ := by
        simpa using norm_add_le (g₃ k x - g₂' k x) (g₂' k x)
      have htri2 : ‖g₂' k x‖ ≤ ‖g₂' k x - g₂' k 0‖ + ‖g₂' k 0‖ := by
        simpa using norm_add_le (g₂' k x - g₂' k 0) (g₂' k 0)
      have hdiff2 : ‖g₂' k x - g₂' k 0‖ < 2 * S'.C₀ * s' k := by
        simpa [Metric.mem_ball, dist_eq_norm] using hmaps₂' hx
      rw [Metric.mem_ball, dist_zero_right]
      linarith [htri1, htri2, hdiff2, hg₃_diff_norm x hx, hmaps3_lt]
    have hfd₃_le : ∀ x ∈ Metric.ball (0 : Cn q) (s' k), ‖fderiv ℂ (g₃ k) x‖ ≤ 3 * S'.C₀ := by
      intro x hx
      have htri : ‖fderiv ℂ (g₃ k) x‖ ≤
          ‖fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x‖ + ‖fderiv ℂ (g₂' k) x‖ := by
        simpa using norm_add_le (fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x) (fderiv ℂ (g₂' k) x)
      linarith [htri, hg₃_fd_norm x hx, hfd₂'_2C0 x hx, hfd_small]
    have hrt := hrt_hat (s' k) hsk_in (g₃ k) hg₃_diff hmaps₃ hfd₃_le hr₃_bd
    obtain ⟨hp_hat_hol, ⟨hg_hat0, _, hvanish_hat⟩, ⟨_, hr_hat_bd⟩, ⟨hfd_hat_diff, _⟩, _⟩ := hrt
    have hp_hat_lt : ∀ i : Fin n, Poly.IsHolomorphic (p_hat_raw k i) ∧ (p_hat_raw k i).totalDegree < M₂ :=
      fun i => ⟨(hp_hat_hol i).1, lt_of_le_of_lt (hp_hat_hol i).2 (Nat.sub_lt (by omega) zero_lt_one)⟩
    have hρ_le_s' : ρ_raw k ≤ s' k := by
      dsimp [ρ_raw]
      calc (s' k) ^ A₂ ≤ (s' k) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (hs'_pos k) hsk_le_1 hA₂_gt_one.le
        _ = s' k := Real.rpow_one _
    have hfd_hat_E : ∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k),
        ‖fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf‖ ≤ E_seq k := by
      intro x hx
      have hx_s' : x ∈ Metric.ball (0 : Cn q) (s' k) := Metric.ball_subset_ball hρ_le_s' hx
      have h1 := hfd_hat_diff x hx
      have h2 := hg₃_fd_norm x hx_s'
      have h3 := hfd₂'_sub x hx_s'
      have htri : ‖fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf‖ ≤
          ‖fderiv ℂ (g_hat_raw k) x - fderiv ℂ (g₃ k) x‖ +
          ‖fderiv ℂ (g₃ k) x - fderiv ℂ (g₂' k) x‖ +
          ‖fderiv ℂ (g₂' k) x - U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)‖ +
          ‖U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0) - matrixToCLM A_inf‖ := by
        have t1 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℂ (g_hat_raw k) x)
          (U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0)) (matrixToCLM A_inf)
        have t2 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℂ (g_hat_raw k) x)
          (fderiv ℂ (g₂' k) x) (U.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℂ (g (φ₁ k)) 0))
        have t3 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℂ (g_hat_raw k) x)
          (fderiv ℂ (g₃ k) x) (fderiv ℂ (g₂' k) x)
        linarith
      dsimp [E_seq]
      linarith
    have hfd_hat_3C0 : ∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x‖ ≤ 3 * S'.C₀ := by
      intro x hx
      have hE := hfd_hat_E x hx
      have hAinf_norm : ‖matrixToCLM A_inf‖ ≤ S'.C₀ := by
        have hm0 : matrixToCLM A_inf = U.toLinearIsometry.toContinuousLinearMap.comp (matrixToCLM A) :=
          (matrixToCLM_mul_eq M_U A).trans (by rw [matrixToCLM_clmMatrix])
        rw [hm0]
        exact (norm_linearIsometry_comp_le U (matrixToCLM A)).trans hA_norm_le
      have htri := norm_add_le (fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf) (matrixToCLM A_inf)
      have heq : (fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf) + matrixToCLM A_inf = fderiv ℂ (g_hat_raw k) x :=
        sub_add_cancel _ _
      rw [heq] at htri
      linarith [hE, hE_small, hAinf_norm]
    have hr_hat_bd' : ∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k),
        |S'.r (g_hat_raw k x)| ≤ C_hat * (ρ_raw k) ^ ((2 * S'.N : ℝ) + η) := by
      intro x hx
      rw [← hη_eq]
      exact hr_hat_bd x hx
    exact ⟨hsk_le_1, hp_hat_lt, hg_hat0.trans hg₃0, h0_mem.1, hvanish_hat, hr_hat_bd',
      hfd_hat_E, hfd_hat_3C0, hg₃_diff, hg₃0, hhw_vanish⟩
  exact ⟨M₂, C_hat, A₂, E_seq, ρ_raw, p_hat_raw, g_hat_raw, w_raw,
    hM₂_ge_N, hC_hat_pos, hA₂_gt_one, htend_E, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, hev_step7⟩

private theorem step8_conclude {n q : ℕ} (S' : thm34Setting n q)
    (A_inf : Matrix (Fin n) (Fin q) ℂ)
    {s' : ℕ → ℝ} (hs'_pos : ∀ k : ℕ, 0 < s' k)
    (hs'_tendsto : Filter.Tendsto s' Filter.atTop (𝓝 (0 : ℝ)))
    {g₂' : ℕ → Cn q → Cn n}
    (hev_g₂'0_tend : Filter.Tendsto (fun k : ℕ => g₂' k 0) Filter.atTop (𝓝 (0 : Cn n)))
    {g₃ : ℕ → Cn q → Cn n} (h : Cn n → Poly (Fin n))
    {M₂ : ℕ} {C_hat A₂ : ℝ} {E_seq ρ_raw : ℕ → ℝ}
    {p_hat_raw : ℕ → Fin n → Poly (Fin q)} {g_hat_raw : ℕ → Cn q → Cn n} {w_raw : ℕ → Cn n}
    (hM₂_ge_N : 2 * S'.N + 1 ≤ M₂) (hC_hat_pos : 0 < C_hat) (hA₂_gt_one : 1 < A₂)
    (htend_E : Filter.Tendsto E_seq Filter.atTop (𝓝 (0 : ℝ)))
    (hρ_raw_eq : ∀ k : ℕ, ρ_raw k = (s' k) ^ A₂)
    (hw_raw_eq : ∀ k : ℕ, w_raw k = g₂' k 0)
    (hg_hat_raw_eq : ∀ k : ℕ, ∀ x : Cn q, g_hat_raw k x = Cn.mk fun i => Poly.toFn (p_hat_raw k i) x)
    (hev_step7 : ∀ᶠ k : ℕ in Filter.atTop,
      s' k ≤ 1 ∧
      (∀ i : Fin n, Poly.IsHolomorphic (p_hat_raw k i) ∧ (p_hat_raw k i).totalDegree < M₂) ∧
      g_hat_raw k 0 = w_raw k ∧
      w_raw k ∈ frontier S'.Ω ∧
      (∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M₂ →
        wirt α β (fun x => g_hat_raw k x i - g₃ k x i) 0 = 0) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k),
        |S'.r (g_hat_raw k x)| ≤ C_hat * (ρ_raw k) ^ ((2 * S'.N : ℝ) + S'.η₀ / 4)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x - matrixToCLM A_inf‖ ≤ E_seq k) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (ρ_raw k), ‖fderiv ℂ (g_hat_raw k) x‖ ≤ 3 * S'.C₀) ∧
      DifferentiableOn ℂ (g₃ k) (Metric.ball (0 : Cn q) (s' k)) ∧
      g₃ k 0 = w_raw k ∧
      (∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (w_raw k)) (g₃ k x)) 0 = 0)) :
    ∃ (ρ : ℕ → ℝ) (M₂' : ℕ) (g_hat : ℕ → Cn q → Cn n) (w : ℕ → Cn n) (C : ℝ),
      let η : ℝ := S'.η₀ / 4
      (∀ k : ℕ, 0 < ρ k) ∧
      Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)) ∧
      0 < C ∧
      (∀ k : ℕ,
        ∃ p : Fin n → Poly (Fin q),
          (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M₂') ∧
          ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
            g_hat k x = Cn.mk fun i => Poly.toFn (p i) x) ∧
      (∀ k : ℕ, g_hat k 0 = w k ∧ w k ∈ frontier S'.Ω) ∧
      Filter.Tendsto w Filter.atTop (𝓝 (0 : Cn n)) ∧
      Filter.Tendsto
        (fun k =>
          sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
            Metric.ball (0 : Cn q) (ρ k)))
        Filter.atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
        |S'.r (g_hat k x)| ≤ C * (ρ k) ^ ((2 * S'.N : ℝ) + η)) ∧
      (∀ k : ℕ, ∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (w k)) (g_hat k x)) 0 = 0) ∧
      (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
        ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * S'.C₀) := by
  have hA₂_pos : 0 < A₂ := zero_lt_one.trans hA₂_gt_one
  obtain ⟨K_tail, hK_tail⟩ := Filter.eventually_atTop.mp hev_step7
  let ρ : ℕ → ℝ := fun k => ρ_raw (k + K_tail)
  let g_hat : ℕ → Cn q → Cn n := fun k => g_hat_raw (k + K_tail)
  let w : ℕ → Cn n := fun k => w_raw (k + K_tail)
  refine ⟨ρ, M₂, g_hat, w, C_hat, ?_, ?_, hC_hat_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [ρ]
    rw [hρ_raw_eq]
    exact Real.rpow_pos_of_pos (hs'_pos (k + K_tail)) A₂
  · have hlim_pow : Filter.Tendsto (fun k => (s' (k + K_tail)) ^ A₂) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_rpow_const_at_zero hA₂_pos (fun k => (hs'_pos (k + K_tail)).le)
        (hs'_tendsto.comp (Filter.tendsto_add_atTop_nat K_tail))
    refine hlim_pow.congr fun k => ?_
    dsimp [ρ]
    exact (hρ_raw_eq (k + K_tail)).symm
  · intro k
    exact ⟨p_hat_raw (k + K_tail), (hK_tail (k + K_tail) (Nat.le_add_left K_tail k)).2.1,
      fun x _ => hg_hat_raw_eq (k + K_tail) x⟩
  · intro k
    have hk := hK_tail (k + K_tail) (Nat.le_add_left K_tail k)
    exact ⟨hk.2.2.1, hk.2.2.2.1⟩
  · refine hev_g₂'0_tend.comp (Filter.tendsto_add_atTop_nat K_tail) |>.congr fun k => ?_
    dsimp [w]
    exact (hw_raw_eq (k + K_tail)).symm
  · have hE_tend : Filter.Tendsto (fun k => E_seq (k + K_tail)) Filter.atTop (𝓝 (0 : ℝ)) :=
      htend_E.comp (Filter.tendsto_add_atTop_nat K_tail)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tend ?_ ?_
    · intro k
      have hk_pos : 0 < ρ k := by
        dsimp [ρ]
        rw [hρ_raw_eq]
        exact Real.rpow_pos_of_pos (hs'_pos (k + K_tail)) A₂
      have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) (ρ k) := Metric.mem_ball_self hk_pos
      have hbdd : BddAbove ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
          Metric.ball (0 : Cn q) (ρ k)) := by
        refine ⟨E_seq (k + K_tail), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (hK_tail (k + K_tail) (Nat.le_add_left K_tail k)).2.2.2.2.2.2.1 x hx
      exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
    · intro k
      have hk_pos : 0 < ρ k := by
        dsimp [ρ]
        rw [hρ_raw_eq]
        exact Real.rpow_pos_of_pos (hs'_pos (k + K_tail)) A₂
      have hne : ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
          Metric.ball (0 : Cn q) (ρ k)).Nonempty :=
        ⟨_, ⟨0, Metric.mem_ball_self hk_pos, rfl⟩⟩
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hK_tail (k + K_tail) (Nat.le_add_left K_tail k)).2.2.2.2.2.2.1 x hx
  · intro k x hx
    exact (hK_tail (k + K_tail) (Nat.le_add_left K_tail k)).2.2.2.2.2.1 x hx
  · intro k α hα
    have hk := hK_tail (k + K_tail) (Nat.le_add_left K_tail k)
    have hρk_pos : 0 < ρ k := by
      dsimp [ρ]
      rw [hρ_raw_eq]
      exact Real.rpow_pos_of_pos (hs'_pos (k + K_tail)) A₂
    have hρ_le_s' : ρ k ≤ s' (k + K_tail) := by
      dsimp [ρ]
      rw [hρ_raw_eq]
      calc (s' (k + K_tail)) ^ A₂ ≤ (s' (k + K_tail)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (hs'_pos (k + K_tail)) hk.1 hA₂_gt_one.le
        _ = s' (k + K_tail) := Real.rpow_one _
    have hg_hat_diff : DifferentiableOn ℂ (g_hat k) (Metric.ball (0 : Cn q) (ρ k)) := by
      have hg_fn : g_hat k = fun x => Cn.mk fun i => Poly.toFn (p_hat_raw (k + K_tail) i) x :=
        funext (hg_hat_raw_eq (k + K_tail))
      rw [hg_fn]
      intro x _
      have hp_hol := hk.2.1
      have hcoord : ∀ i : Fin n, DifferentiableAt ℂ (fun y => Poly.toFn (p_hat_raw (k + K_tail) i) y) x :=
        fun i => (hp_hol i).1.differentiable_toFn x
      exact (differentiableAt_complex_cn_iff.mpr hcoord).differentiableWithinAt
    have hg₃_diff : DifferentiableOn ℂ (g₃ (k + K_tail)) (Metric.ball (0 : Cn q) (ρ k)) :=
      hk.2.2.2.2.2.2.2.2.1.mono (Metric.ball_subset_ball hρ_le_s')
    have hjet : ∀ (i : Fin n) (α' β' : Fin q → ℕ), midxAbs α' + midxAbs β' ≤ 2 * S'.N →
        wirt α' β' (fun x => g_hat k x i - g₃ (k + K_tail) x i) 0 = 0 := by
      intro i α' β' hord
      exact hk.2.2.2.2.1 i α' β' (lt_of_le_of_lt hord (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hM₂_ge_N))
    have hcomp := wirt_comp_eq_of_jet_eq (h (w k)) hρk_pos hg_hat_diff hg₃_diff
      hk.2.2.1 hk.2.2.2.2.2.2.2.2.2.1 hjet α hα
    rw [hcomp]
    exact hk.2.2.2.2.2.2.2.2.2.2 α hα
  · intro k x hx
    exact (hK_tail (k + K_tail) (Nat.le_add_left K_tail k)).2.2.2.2.2.2.2.1 x hx

private theorem step6_to_9 {n q : ℕ} (S : thm34Setting n q) (hN_ge1 : 1 ≤ S.N)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hbad : badSequence S σ g)
    {ρ_bs : ℝ} (hρ_bs_pos : 0 < ρ_bs)
    (hρ_bs_cb_U₀ : Metric.closedBall (0 : Cn n) ρ_bs ⊆ S.U₀)
    {M₁ : ℕ} {A₁ C₂ : ℝ} (hC₂_pos : 0 < C₂)
    {s : ℕ → ℝ} (hs_pos : ∀ k : ℕ, 0 < s k)
    (hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 (0 : ℝ)))
    {g₁ : ℕ → Cn q → Cn n} (hev_w_tend : Filter.Tendsto (fun k : ℕ => g₁ k 0) Filter.atTop (𝓝 (0 : Cn n)))
    (hg₁_mem : ∀ᶠ k : ℕ in Filter.atTop, g₁ k 0 ∈ frontier S.Ω ∩ S.U₀)
    {p₂ : ℕ → Fin n → Poly (Fin q)} {g₂ : ℕ → Cn q → Cn n}
    (hg₂_eq : ∀ k : ℕ, ∀ x : Cn q, g₂ k x = Cn.mk fun i => Poly.toFn (p₂ k i) x)
    (hev_dg₂_tend : Filter.Tendsto
      (fun k : ℕ => C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1))
      Filter.atTop (𝓝 (0 : ℝ)))
    (hev_step2 : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ i : Fin n, Poly.IsHolomorphic (p₂ k i) ∧ (p₂ k i).totalDegree < M₁) ∧
      g₂ k 0 = g₁ k 0 ∧
      fderiv ℂ (g₂ k) 0 = fderiv ℂ (g k) 0 ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), |S.r (g₂ k x)| ≤ C₂ * (s k) ^ ((2 * S.N : ℝ) + S.η₀ / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k),
        ‖fderiv ℂ (g₂ k) x - fderiv ℂ (g k) 0‖ ≤
          C₂ * (σ k) ^ ((A₁ - 1) * ((M₁ : ℝ) - 1)) + C₂ * (σ k) ^ (A₁ - 1)) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) (s k), ‖fderiv ℂ (g₂ k) x‖ ≤ 2 * S.C₀) ∧
      Set.MapsTo (g₂ k) (Metric.ball (0 : Cn q) (s k)) (Metric.ball (g₁ k 0) (2 * S.C₀ * s k)))
    {φ₁ : ℕ → ℕ} (hφ₁_mono : StrictMono φ₁)
    {A : Matrix (Fin n) (Fin q) ℂ}
    (hA_lim : Filter.Tendsto (fun k => holJacMatrix (g (φ₁ k)) 0) Filter.atTop (𝓝 A))
    (hA_norm_le : ‖matrixToCLM A‖ ≤ S.C₀)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n)
    (hDq' : Catlin.C87.Dq (S.r ∘ U.symm) 0 q = Catlin.C87.Dq S.r 0 q)
    {c : ℂ} (hc_ne : c ≠ 0)
    (hdr' : ∀ ξ : Cn n,
      dAt (cplx (S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)).r) 0 ξ =
        c * ξ ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩)
    {ρ_D C_D : ℝ} {h : Cn n → Poly (Fin n)}
    {F G :
      Cn n →
        Fin (((midxLe (Fin n) (2 * (S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)).K - 1)).filter
          fun μ => 1 ≤ midxAbs μ).card) →
          Poly (Fin n)}
    (hDecomp :
      let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
      let d_K : ℕ := ((midxLe (Fin n) (2 * S'.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
      let J : Cn n → Cn n → ℂ := fun w z =>
        Poly.toFn (wirtTaylorPoly (2 * S'.K) (cplx S'.r) w) (z - w)
      let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
      let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
      let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
      0 < ρ_D ∧ 0 < C_D ∧
      (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
        Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S'.K ∧
        (∀ j : Fin d_K,
          Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S'.K - 1) ∧
        (∀ j : Fin d_K,
          Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S'.K - 1) ∧
        (∀ z : Cn n,
          J w z =
            ((S'.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ z : Cn n, ‖z - w‖ ≤ ρ_D →
          ‖cplx S'.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S'.K + 1)) ∧
        hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
        (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S'.r) w ξ) ∧
        (∀ g₀ : Cn q → Cn n,
          (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g₀ V) →
          g₀ 0 = w →
          (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S'.K →
            wirt α 0 (fun x => J w (g₀ x)) 0 = wirt α 0 (fun x => hw w (g₀ x)) 0) ∧
          (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
            midxAbs α + midxAbs β ≤ 2 * S'.K →
            wirt α β (fun x => J w (g₀ x)) 0 =
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Fw w (g₀ x) j) 0) -
              hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g₀ x) j) 0)
                (Cn.mk fun j => wirt β 0 (fun x => Gw w (g₀ x) j) 0)))) ∧
      (∀ α β : Fin n → ℕ,
        ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (F w j) α β)
          (Metric.closedBall (0 : Cn n) ρ_D)) ∧
      (∀ (j : Fin d_K) (α β : Fin n → ℕ),
        ContinuousOn (fun w => Poly.zcoeff (G w j) α β)
          (Metric.closedBall (0 : Cn n) ρ_D))) :
    let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
    let A_inf : Matrix (Fin n) (Fin q) ℂ :=
      clmMatrix U.toLinearIsometry.toContinuousLinearMap * A
    ∃ (ρ : ℕ → ℝ) (M₂ : ℕ) (g_hat : ℕ → Cn q → Cn n) (w : ℕ → Cn n) (C : ℝ),
      let η : ℝ := S'.η₀ / 4
      (∀ k : ℕ, 0 < ρ k) ∧
      Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)) ∧
      0 < C ∧
      (∀ k : ℕ,
        ∃ p : Fin n → Poly (Fin q),
          (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M₂) ∧
          ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
            g_hat k x = Cn.mk fun i => Poly.toFn (p i) x) ∧
      (∀ k : ℕ, g_hat k 0 = w k ∧ w k ∈ frontier S'.Ω) ∧
      Filter.Tendsto w Filter.atTop (𝓝 (0 : Cn n)) ∧
      Filter.Tendsto
        (fun k =>
          sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
            Metric.ball (0 : Cn q) (ρ k)))
        Filter.atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
        |S'.r (g_hat k x)| ≤ C * (ρ k) ^ ((2 * S'.N : ℝ) + η)) ∧
      (∀ k : ℕ, ∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
        wirt α 0 (fun x => Poly.toFn (h (w k)) (g_hat k x)) 0 = 0) ∧
      (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
        ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * S'.C₀) := by
  let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
  let A_inf : Matrix (Fin n) (Fin q) ℂ :=
    clmMatrix U.toLinearIsometry.toContinuousLinearMap * A
  have hD_eq : S'.D = S.D := by
    simp [thm34Setting.D, S', thm34Setting.mapLinearIsometryEquiv, hDq']
  have hN_eq : S'.N = S.N := by simp [thm34Setting.N, hD_eq]
  have hN'_ge1 : 1 ≤ S'.N := by rw [hN_eq]; exact hN_ge1
  have hS'_r : ∀ z : Cn n, S'.r z = S.r (U.symm z) := fun _ => rfl
  have hS'_Ω : S'.Ω = U.toHomeomorph '' S.Ω := rfl
  have hS'_U₀ : S'.U₀ = U '' S.U₀ := rfl
  have hS'_η₀ : S'.η₀ = S.η₀ := rfl
  have hS'_C₀ : S'.C₀ = S.C₀ := rfl
  obtain ⟨hρ_bs_cb_U₀', s', p₂', g₂', hs'_pos, hs'_tendsto, hg₂'_eq_poly, hev_g₂'0_tend, hev_g₂'_props⟩ :=
    step6_prepare S S' U hS'_r hS'_Ω hS'_U₀ hN_eq hS'_η₀ hS'_C₀
      hρ_bs_cb_U₀ hs_pos hs_tendsto hev_w_tend hg₁_mem hg₂_eq hev_step2 hφ₁_mono
  obtain ⟨C_N, ρ_N, g₃, hC_N_pos, _, hev_step6⟩ :=
    step6_apply_nc S' hc_ne hdr' hDecomp hC₂_pos hs'_pos hs'_tendsto hg₂'_eq_poly hev_g₂'0_tend
      (hev_g₂'_props.mono fun _ hk => ⟨hk.1, hk.2.2.1, hk.2.2.2.1⟩)
  obtain ⟨M₂, C_hat, A₂, E_seq, ρ_raw, p_hat_raw, g_hat_raw, w_raw,
      hM₂_ge_N, hC_hat_pos, hA₂_gt_one, htend_E, hρ_raw_eq, hw_raw_eq, hg_hat_raw_eq, hev_step7⟩ :=
    step7_estimates S' hN'_ge1 U hbad.differentiableAt_zero hφ₁_mono hA_lim hA_norm_le
      hρ_bs_pos hρ_bs_cb_U₀' hev_dg₂_tend hs'_pos hs'_tendsto hev_g₂'0_tend
      (hev_g₂'_props.mono fun _ hk => ⟨hk.2.1, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩)
      hC_N_pos h hev_step6
  exact step8_conclude S' A_inf hs'_pos hs'_tendsto hev_g₂'0_tend h
    hM₂_ge_N hC_hat_pos hA₂_gt_one htend_E hρ_raw_eq hw_raw_eq hg_hat_raw_eq hev_step7

/-- [c87:prop:W6-reduction] Reduction of a contradiction sequence `(σ_k, g_k)`: (A) subsequential rank-`q` tangential Jacobian limit `A`; (B) for `q ≤ n - 1`, unitary alignment and polynomial maps `ĝ_k` satisfying `(R1)`–`(R5)`. -/
theorem reduction {n q : ℕ} (S : thm34Setting n q)
    {σ : ℕ → ℝ} {g : ℕ → Cn q → Cn n} (hbad : badSequence S σ g) :
    ∃ (φ₁ : ℕ → ℕ) (A : Matrix (Fin n) (Fin q) ℂ),
      StrictMono φ₁ ∧
      Filter.Tendsto (fun k => holJacMatrix (g (φ₁ k)) 0) Filter.atTop (𝓝 A) ∧
      A.rank = q ∧
      (∀ v : Cn q, dAt (cplx S.r) 0 (matrixToCLM A v) = 0) ∧
      (q ≤ n - 1 →
        ∃ (U : Cn n ≃ₗᵢ[ℂ] Cn n)
          (hDq' : Catlin.C87.Dq (S.r ∘ U.symm) 0 q = Catlin.C87.Dq S.r 0 q)
          (c : ℂ) (B_inf : Matrix (Fin q) (Fin q) ℂ),
          let S' : thm34Setting n q := S.mapLinearIsometryEquiv U (hDq'.trans_lt S.Dq_lt_top)
          let A_inf : Matrix (Fin n) (Fin q) ℂ :=
            clmMatrix U.toLinearIsometry.toContinuousLinearMap * A
          let d_K : ℕ := ((midxLe (Fin n) (2 * S'.K - 1)).filter fun μ => 1 ≤ midxAbs μ).card
          c ≠ 0 ∧
          (∀ ξ : Cn n,
            dAt (cplx S'.r) 0 ξ = c * ξ ⟨n - 1, Nat.sub_lt S.n_pos Nat.one_pos⟩) ∧
          IsUnit B_inf ∧
          A_inf = Matrix.of (fun i j => if h : i.val < q then B_inf ⟨i.val, h⟩ j else 0) ∧
          ∀ {ρ_D C_D : ℝ} {h : Cn n → Poly (Fin n)} {F G : Cn n → Fin d_K → Poly (Fin n)},
            (let J : Cn n → Cn n → ℂ := fun w z =>
                Poly.toFn (wirtTaylorPoly (2 * S'.K) (cplx S'.r) w) (z - w)
              let hw : Cn n → Cn n → ℂ := fun w z => Poly.toFn (h w) z
              let Fw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (F w j) z
              let Gw : Cn n → Cn n → Cn d_K := fun w z => Cn.mk fun j => Poly.toFn (G w j) z
              0 < ρ_D ∧ 0 < C_D ∧
              (∀ w ∈ Metric.closedBall (0 : Cn n) ρ_D,
                Poly.IsHolomorphic (h w) ∧ (h w).totalDegree ≤ 2 * S'.K ∧
                (∀ j : Fin d_K,
                  Poly.IsHolomorphic (F w j) ∧ (F w j).totalDegree ≤ 2 * S'.K - 1) ∧
                (∀ j : Fin d_K,
                  Poly.IsHolomorphic (G w j) ∧ (G w j).totalDegree ≤ 2 * S'.K - 1) ∧
                (∀ z : Cn n,
                  J w z =
                    ((S'.r w + 2 * (hw w z).re + ‖Fw w z‖ ^ 2 - ‖Gw w z‖ ^ 2 : ℝ) : ℂ)) ∧
                (∀ z : Cn n, ‖z - w‖ ≤ ρ_D →
                  ‖cplx S'.r z - J w z‖ ≤ C_D * ‖z - w‖ ^ (2 * S'.K + 1)) ∧
                hw w w = 0 ∧ Fw w w = 0 ∧ Gw w w = 0 ∧
                (∀ ξ : Cn n, dAt (hw w) w ξ = dAt (cplx S'.r) w ξ) ∧
                (∀ g₀ : Cn q → Cn n,
                  (∃ V : Set (Cn q), IsOpen V ∧ (0 : Cn q) ∈ V ∧ DifferentiableOn ℂ g₀ V) →
                  g₀ 0 = w →
                  (∀ α : Fin q → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ 2 * S'.K →
                    wirt α 0 (fun x => J w (g₀ x)) 0 = wirt α 0 (fun x => hw w (g₀ x)) 0) ∧
                  (∀ α β : Fin q → ℕ, 1 ≤ midxAbs α → 1 ≤ midxAbs β →
                    midxAbs α + midxAbs β ≤ 2 * S'.K →
                    wirt α β (fun x => J w (g₀ x)) 0 =
                      hermInner (Cn.mk fun j => wirt α 0 (fun x => Fw w (g₀ x) j) 0)
                        (Cn.mk fun j => wirt β 0 (fun x => Fw w (g₀ x) j) 0) -
                      hermInner (Cn.mk fun j => wirt α 0 (fun x => Gw w (g₀ x) j) 0)
                        (Cn.mk fun j => wirt β 0 (fun x => Gw w (g₀ x) j) 0)))) ∧
              (∀ α β : Fin n → ℕ,
                ContinuousOn (fun w => Poly.zcoeff (h w) α β) (Metric.closedBall (0 : Cn n) ρ_D)) ∧
              (∀ (j : Fin d_K) (α β : Fin n → ℕ),
                ContinuousOn (fun w => Poly.zcoeff (F w j) α β)
                  (Metric.closedBall (0 : Cn n) ρ_D)) ∧
              (∀ (j : Fin d_K) (α β : Fin n → ℕ),
                ContinuousOn (fun w => Poly.zcoeff (G w j) α β)
                  (Metric.closedBall (0 : Cn n) ρ_D))) →
            ∃ (ρ : ℕ → ℝ) (M₂ : ℕ) (g_hat : ℕ → Cn q → Cn n) (w : ℕ → Cn n) (C : ℝ),
              let η : ℝ := S'.η₀ / 4
              (∀ k : ℕ, 0 < ρ k) ∧
              Filter.Tendsto ρ Filter.atTop (𝓝 (0 : ℝ)) ∧
              0 < C ∧
              (∀ k : ℕ,
                ∃ p : Fin n → Poly (Fin q),
                  (∀ i : Fin n, Poly.IsHolomorphic (p i) ∧ (p i).totalDegree < M₂) ∧
                  ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
                    g_hat k x = Cn.mk fun i => Poly.toFn (p i) x) ∧
              (∀ k : ℕ, g_hat k 0 = w k ∧ w k ∈ frontier S'.Ω) ∧
              Filter.Tendsto w Filter.atTop (𝓝 (0 : Cn n)) ∧
              Filter.Tendsto
                (fun k =>
                  sSup ((fun x => ‖fderiv ℂ (g_hat k) x - matrixToCLM A_inf‖) ''
                    Metric.ball (0 : Cn q) (ρ k)))
                Filter.atTop (𝓝 (0 : ℝ)) ∧
              (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
                |S'.r (g_hat k x)| ≤ C * (ρ k) ^ ((2 * S'.N : ℝ) + η)) ∧
              (∀ k : ℕ, ∀ α : Fin q → ℕ, midxAbs α ≤ 2 * S'.N →
                wirt α 0 (fun x => Poly.toFn (h (w k)) (g_hat k x)) 0 = 0) ∧
              (∀ k : ℕ, ∀ x ∈ Metric.ball (0 : Cn q) (ρ k),
                ‖fderiv ℂ (g_hat k) x‖ ≤ 3 * S'.C₀)) := by
  have hN_ge1 : 1 ≤ S.N := one_le_N S
  obtain ⟨ρ_bs, A_shift, g₁, hρ_bs_pos, hρ_bs_cb_U₀, hA_shift_pos, hev_w_tend, hg₁_props⟩ :=
    step1_boundary_shift S hbad
  obtain ⟨M₁, A₁, C₂, s, p₂, g₂, _, _, hC₂_pos, hs_pos, hs_tendsto,
      hg₂_eq, hev_dg₂_tend, hev_step2⟩ :=
    step2_truncation S hbad hρ_bs_pos hρ_bs_cb_U₀ hA_shift_pos hg₁_props
  have hev_step3 := step3_finite_jet S hbad hN_ge1 hC₂_pos hs_pos hs_tendsto hev_w_tend
    (hg₁_props.mono fun _ hk => hk.1) hg₂_eq
    (hev_step2.mono fun _ hk => ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.2.1⟩)
  obtain ⟨φ₁, A, hφ₁_mono, hA_lim, hA_norm_le, hA_rank, hA_tan⟩ :=
    step4_subseq S hbad hev_w_tend hev_step3
  refine ⟨φ₁, A, hφ₁_mono, hA_lim, hA_rank, hA_tan, fun hqn => ?_⟩
  obtain ⟨U, hDq', c, B_inf, hc_ne, hdr', hB_inf_unit, hA_inf_eq⟩ :=
    step5_unitary S A hA_rank hA_tan hqn
  refine ⟨U, hDq', c, B_inf, hc_ne, hdr', hB_inf_unit, hA_inf_eq, ?_⟩
  intro ρ_D C_D h F G hDecomp
  exact step6_to_9 S hN_ge1 hbad hρ_bs_pos hρ_bs_cb_U₀ hC₂_pos hs_pos
    hs_tendsto hev_w_tend (hg₁_props.mono fun _ hk => hk.1) hg₂_eq hev_dg₂_tend hev_step2
    hφ₁_mono hA_lim hA_norm_le U hDq' hc_ne hdr' hDecomp

end Catlin.C87.W6

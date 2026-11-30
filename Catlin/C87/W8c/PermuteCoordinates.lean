import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C87.W5a.FormalAdjointUnique
import Catlin.C87.W6a.Dq
import Catlin.C87.W6a.Invariance
import Catlin.C87.W8a.HolChain
import Catlin.Cited.HermitianExterior
import Catlin.Cited.ChangeOfVariables
import Catlin.Cited.WirtingerChainRule
import Catlin.Cited.LeviPseudoconvexDomain

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87.W8

/-! ### Private helpers for `c87:aux:W8-permute` -/

section Helpers

open scoped ContDiff

@[simp] private theorem permCoord_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Cn n) :
    Cn.permCoord σ (Cn.permCoord σ.symm w) = w :=
  Cn.ext fun a => by simp [Cn.permCoord]

private noncomputable def permLIE_C {n : ℕ} (σ : Equiv.Perm (Fin n)) : Cn n ≃ₗᵢ[ℂ] Cn n where
  toFun := Cn.permCoord σ
  invFun := Cn.permCoord σ.symm
  map_add' x y := Cn.ext fun a => by simp [Cn.permCoord]
  map_smul' c x := Cn.ext fun a => by simp [Cn.permCoord]
  left_inv x := Cn.ext fun a => by simp [Cn.permCoord]
  right_inv x := Cn.ext fun a => by simp [Cn.permCoord]
  norm_map' x := by
    have hsq : ‖Cn.permCoord σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp σ fun a => ‖x a‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def permLIE_R {n : ℕ} (σ : Equiv.Perm (Fin n)) : Cn n ≃ₗᵢ[ℝ] Cn n where
  toFun := permLIE_C σ
  invFun := (permLIE_C σ).symm
  map_add' x y := (permLIE_C σ).map_add x y
  map_smul' c x := (permLIE_C σ).map_smul (c : ℂ) x
  left_inv := (permLIE_C σ).left_inv
  right_inv := (permLIE_C σ).right_inv
  norm_map' := (permLIE_C σ).norm_map

private theorem permMatrix_transpose_mul_G_mul_permMatrix_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) (j k : Fin n) :
    ((Catlin.Cited.permMatrix σ).transpose * M * Catlin.Cited.permMatrix σ) j k =
      M (σ.symm j) (σ.symm k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Catlin.Cited.permMatrix, Matrix.of_apply]
  rw [Fintype.sum_eq_single (σ.symm k)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    rw [Fintype.sum_eq_single (σ.symm j)]
    · simp
    · intro a ha
      have hne : j ≠ σ a := fun h => ha (by rw [h, σ.symm_apply_apply])
      simp [hne]
  · intro b hb
    have hne : k ≠ σ b := fun h => hb (by rw [h, σ.symm_apply_apply])
    simp [hne]

private theorem permMatrix_mulVec_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Cn n) :
    Cn.mk ((Catlin.Cited.permMatrix σ).mulVec v.ofLp) = Cn.permCoord σ v := by
  apply Cn.ext
  intro a
  simp only [Cn.permCoord_apply, Matrix.mulVec, dotProduct,
    Catlin.Cited.permMatrix, Matrix.of_apply]
  rw [Fintype.sum_eq_single (σ a)]
  · simp
  · intro b hb
    simp [hb]

private theorem metricInnerAt_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) (X Y : Cn n) :
    metricInnerAt ((Catlin.Cited.permMatrix σ).transpose * M * Catlin.Cited.permMatrix σ) X Y =
      metricInnerAt M (Cn.permCoord σ X) (Cn.permCoord σ Y) := by
  unfold metricInnerAt
  simp_rw [permMatrix_transpose_mul_G_mul_permMatrix_apply]
  rw [← Equiv.sum_comp σ.symm
    (fun a => ∑ b : Fin n, M a b * Cn.permCoord σ X a * starRingEnd ℂ (Cn.permCoord σ Y b))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ.symm
    (fun b => M (σ.symm j) b * Cn.permCoord σ X (σ.symm j) * starRingEnd ℂ (Cn.permCoord σ Y b))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Cn.permCoord_apply]

private theorem holJacMatrix_coordPermCLE {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Cn n) :
    matrixToCLM (holJacMatrix (coordPermCLE σ : Cn n → Cn n) w) =
      (coordPermCLE σ : Cn n →L[ℂ] Cn n) := by
  have hDiff : DifferentiableAt ℂ (coordPermCLE σ : Cn n → Cn n) w :=
    (coordPermCLE σ).differentiableAt
  rw [← clmMatrix_fderiv_eq_holJacMatrix hDiff, matrixToCLM_clmMatrix]
  exact (coordPermCLE σ).toContinuousLinearMap.fderiv

private noncomputable def permSetting {n : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) : Catlin.C87.Setting n where
  hn := S.hn
  Ω := Cn.permCoord σ ⁻¹' S.Ω
  isOpen_Ω := S.isOpen_Ω.preimage (coordPermCLE σ).continuous
  isBounded_Ω := by
    have himg : (permLIE_R σ).symm '' S.Ω = Cn.permCoord σ ⁻¹' S.Ω := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        change Cn.permCoord σ (Cn.permCoord σ.symm z) ∈ S.Ω
        simpa using hz
      · intro hw
        refine ⟨Cn.permCoord σ w, hw, ?_⟩
        change (permLIE_R σ).symm (permLIE_R σ w) = w
        exact (permLIE_R σ).symm_apply_apply w
    rw [← himg]
    exact (permLIE_R σ).symm.lipschitz.isBounded_image S.isBounded_Ω
  r := S.r ∘ Cn.permCoord σ
  isDef := by
    refine ⟨S.isDef.smooth.comp ((coordPermCLE σ).restrictScalars ℝ).contDiff,
      fun w => S.isDef.mem_iff (Cn.permCoord σ w), fun w => ?_, fun w hw => ?_⟩
    · have hfr : frontier (Cn.permCoord σ ⁻¹' S.Ω) = Cn.permCoord σ ⁻¹' frontier S.Ω :=
        ((coordPermCLE σ).toHomeomorph.preimage_frontier S.Ω).symm
      rw [hfr]
      exact S.isDef.frontier_iff (Cn.permCoord σ w)
    · have hfr : frontier (Cn.permCoord σ ⁻¹' S.Ω) = Cn.permCoord σ ⁻¹' frontier S.Ω :=
        ((coordPermCLE σ).toHomeomorph.preimage_frontier S.Ω).symm
      rw [hfr] at hw
      let A_R : Cn n →L[ℝ] Cn n := ((coordPermCLE σ).restrictScalars ℝ : Cn n →L[ℝ] Cn n)
      have hdr : DifferentiableAt ℝ S.r (Cn.permCoord σ w) :=
        S.isDef.smooth.differentiable (by simp) _
      have hfd : fderiv ℝ (S.r ∘ Cn.permCoord σ) w =
          (fderiv ℝ S.r (Cn.permCoord σ w)).comp A_R :=
        (hdr.hasFDerivAt.comp w A_R.hasFDerivAt).fderiv
      rw [hfd]
      intro h0
      apply S.isDef.fderiv_ne (Cn.permCoord σ w) hw
      ext v
      have hv := DFunLike.congr_fun h0 ((coordPermCLE σ).symm v)
      simpa [A_R] using hv
  Nhd := Cn.permCoord σ ⁻¹' S.Nhd
  isOpen_Nhd := S.isOpen_Nhd.preimage (coordPermCLE σ).continuous
  closure_sub := by
    have hcl : closure (Cn.permCoord σ ⁻¹' S.Ω) = Cn.permCoord σ ⁻¹' closure S.Ω :=
      ((coordPermCLE σ).toHomeomorph.preimage_closure S.Ω).symm
    intro w hw
    rw [hcl] at hw
    exact S.closure_sub hw
  G := fun w =>
    (Catlin.Cited.permMatrix σ).transpose * S.G (Cn.permCoord σ w) * Catlin.Cited.permMatrix σ
  smooth_G j k := by
    have heq :
        (fun w => ((Catlin.Cited.permMatrix σ).transpose * S.G (Cn.permCoord σ w) *
          Catlin.Cited.permMatrix σ) j k) =
        fun w => S.G (Cn.permCoord σ w) (σ.symm j) (σ.symm k) := by
      funext w
      exact permMatrix_transpose_mul_G_mul_permMatrix_apply (S.G (Cn.permCoord σ w)) σ j k
    rw [heq]
    exact (S.smooth_G (σ.symm j) (σ.symm k)).comp
      ((coordPermCLE σ).restrictScalars ℝ).contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  posDef_G w hw :=
    Catlin.Standard.Algebra.posDef_perm_congruence (S.posDef_G (Cn.permCoord σ w) hw) σ

@[simp] private theorem formFiber_pullbackPerm_zero {n p q : ℕ} (σ : Equiv.Perm (Fin n)) :
    FormFiber.pullbackPerm σ (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I' J'
  rw [FormFiber.coeff_pullbackPerm]
  simp [FormFiber.tupleCoeff, tupleExt_eq]

private theorem formFiber_pullbackPerm_add {n p q : ℕ} (σ : Equiv.Perm (Fin n))
    (f₁ f₂ : FormFiber n p q) :
    FormFiber.pullbackPerm σ (f₁ + f₂) =
      FormFiber.pullbackPerm σ f₁ + FormFiber.pullbackPerm σ f₂ := by
  apply FormFiber.ext
  intro I' J'
  have hI : Function.Injective (σ.symm ∘ I'.toTuple) := σ.symm.injective.comp I'.injective_toTuple
  have hJ : Function.Injective (σ.symm ∘ J'.toTuple) := σ.symm.injective.comp J'.injective_toTuple
  simp only [FormFiber.coeff_add, FormFiber.coeff_pullbackPerm, FormFiber.tupleCoeff,
    tupleExt_eq, hI, hJ, ↓reduceDIte]
  ring

private theorem formFiber_pullbackPerm_smul {n p q : ℕ} (σ : Equiv.Perm (Fin n))
    (c : ℂ) (f : FormFiber n p q) :
    FormFiber.pullbackPerm σ (c • f) = c • FormFiber.pullbackPerm σ f := by
  apply FormFiber.ext
  intro I' J'
  have hI : Function.Injective (σ.symm ∘ I'.toTuple) := σ.symm.injective.comp I'.injective_toTuple
  have hJ : Function.Injective (σ.symm ∘ J'.toTuple) := σ.symm.injective.comp J'.injective_toTuple
  simp only [FormFiber.coeff_smul, FormFiber.coeff_pullbackPerm, FormFiber.tupleCoeff,
    tupleExt_eq, hI, hJ, ↓reduceDIte]
  ring

private noncomputable def pullbackPermCLM {n p q : ℕ} (σ : Equiv.Perm (Fin n)) :
    FormFiber n p q →L[ℝ] FormFiber n p q :=
  LinearMap.mkContinuous
    { toFun := FormFiber.pullbackPerm σ
      map_add' := formFiber_pullbackPerm_add σ
      map_smul' := fun c f => by
        simpa using formFiber_pullbackPerm_smul σ (c : ℂ) f }
    1
    (fun f => by
      change ‖FormFiber.pullbackPerm σ f‖ ≤ 1 * ‖f‖
      rw [one_mul, FormFiber.norm_pullbackPerm])

@[simp] private theorem pqForm_pullbackPerm_zero {n p q : ℕ} (σ : Equiv.Perm (Fin n)) :
    PQForm.pullbackPerm σ (0 : PQForm n p q) = 0 := by
  funext w
  exact formFiber_pullbackPerm_zero σ

@[simp] private theorem pqForm_pullbackPerm_apply_symm {n p q : ℕ}
    (σ : Equiv.Perm (Fin n)) (u' : PQForm n p q) :
    PQForm.pullbackPerm σ (PQForm.pullbackPerm σ.symm u') = u' := by
  simpa using PQForm.pullbackPerm_symm_apply σ.symm u'

private theorem ckUpToBoundary_pullbackPerm {n p q : ℕ} {k : WithTop ℕ∞}
    {Ω U : Set (Cn n)} (σ : Equiv.Perm (Fin n)) {u : PQForm n p q}
    (hu : CkUpToBoundary k Ω U u) :
    CkUpToBoundary k (Cn.permCoord σ ⁻¹' Ω) (Cn.permCoord σ ⁻¹' U) (PQForm.pullbackPerm σ u) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hu
  let A_R : Cn n →L[ℝ] Cn n := ((coordPermCLE σ).restrictScalars ℝ : Cn n →L[ℝ] Cn n)
  have hcl : closure (Cn.permCoord σ ⁻¹' Ω) = Cn.permCoord σ ⁻¹' closure Ω :=
    ((coordPermCLE σ).toHomeomorph.preimage_closure Ω).symm
  refine ⟨Cn.permCoord σ ⁻¹' U', PQForm.pullbackPerm σ g,
    hU'.preimage (coordPermCLE σ).continuous, ?_, ?_, ?_⟩
  · intro w hw
    rw [hcl] at hw
    exact hsub ⟨hw.1, hw.2⟩
  · have hcomp : PQForm.pullbackPerm σ g = fun w => pullbackPermCLM σ (g (A_R w)) := rfl
    rw [hcomp]
    exact (pullbackPermCLM σ).contDiff.comp_contDiffOn
      (hg.comp A_R.contDiff.contDiffOn (Set.mapsTo_preimage _ _))
  · intro w hw
    rw [hcl] at hw
    exact congrArg (FormFiber.pullbackPerm σ) (heq ⟨hw.1, hw.2⟩)

private theorem supportInClosure_pullbackPerm {n p q : ℕ} (Ω : Set (Cn n))
    (σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    supportInClosure (Cn.permCoord σ ⁻¹' Ω) (PQForm.pullbackPerm σ u) =
      Cn.permCoord σ ⁻¹' supportInClosure Ω u := by
  unfold supportInClosure
  have hcl : closure (Cn.permCoord σ ⁻¹' Ω) = Cn.permCoord σ ⁻¹' closure Ω :=
    ((coordPermCLE σ).toHomeomorph.preimage_closure Ω).symm
  have hset : {w ∈ closure (Cn.permCoord σ ⁻¹' Ω) | PQForm.pullbackPerm σ u w ≠ 0} =
      Cn.permCoord σ ⁻¹' {z ∈ closure Ω | u z ≠ 0} := by
    ext w
    rw [hcl]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, PQForm.pullbackPerm]
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (FormFiber.pullbackPerm σ.symm) h
      simpa [formFiber_pullbackPerm_zero] using h1
    · rw [h, formFiber_pullbackPerm_zero]
  rw [hset]
  exact ((coordPermCLE σ).toHomeomorph.preimage_closure _).symm

private theorem supportedInClosure_pullbackPerm {n p q : ℕ} {Ω V : Set (Cn n)}
    (σ : Equiv.Perm (Fin n)) {u : PQForm n p q} (hu : SupportedInClosure Ω V u) :
    SupportedInClosure (Cn.permCoord σ ⁻¹' Ω) (Cn.permCoord σ ⁻¹' V)
      (PQForm.pullbackPerm σ u) := by
  unfold SupportedInClosure
  rw [supportInClosure_pullbackPerm]
  exact Set.preimage_mono hu

private theorem dzbar_const_mul_uncond {n : ℕ} (k : Fin n) (c : ℂ) (f : Cn n → ℂ) (x : Cn n) :
    dzbar k (fun y => c * f y) x = c * dzbar k f x := by
  by_cases hc : c = 0
  · subst hc
    simp [dzbar, dzbarDir]
  · by_cases hf : DifferentiableAt ℝ f x
    · exact dzbarDir_const_mul c hf (Cn.e k)
    · have hcf : ¬ DifferentiableAt ℝ (fun y => c * f y) x := by
        intro h
        apply hf
        have heq : f = fun y => c⁻¹ * (c * f y) := by
          funext y
          simp [hc]
        rw [heq]
        exact h.const_mul c⁻¹
      simp [dzbar, dzbarDir, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hcf]

private theorem hasC1ExtAt_comp_coord_perm {n : ℕ} (Ω : Set (Cn n))
    (σ : Equiv.Perm (Fin n)) (f : Cn n → ℂ) (w : Cn n) :
    HasC1ExtAt (Cn.permCoord σ ⁻¹' Ω) (f ∘ Cn.permCoord σ) w ↔
      HasC1ExtAt Ω f (Cn.permCoord σ w) := by
  have hcl : closure (Cn.permCoord σ ⁻¹' Ω) = Cn.permCoord σ ⁻¹' closure Ω :=
    ((coordPermCLE σ).toHomeomorph.preimage_closure Ω).symm
  have hA_R : ContDiff ℝ 1 (Cn.permCoord σ) :=
    ((coordPermCLE σ).restrictScalars ℝ).contDiff
  have hAinv_R : ContDiff ℝ 1 (Cn.permCoord σ.symm) :=
    ((coordPermCLE σ.symm).restrictScalars ℝ).contDiff
  constructor
  · rintro ⟨hw, U', g, hU', hwU', hg, heq⟩
    rw [hcl] at hw
    refine ⟨hw, Cn.permCoord σ.symm ⁻¹' U', g ∘ Cn.permCoord σ.symm,
      hU'.preimage (coordPermCLE σ.symm).continuous, by simpa using hwU',
      hg.comp hAinv_R.contDiffOn (Set.mapsTo_preimage _ _), fun z hz => ?_⟩
    have h1 : Cn.permCoord σ.symm z ∈ U' ∩ closure (Cn.permCoord σ ⁻¹' Ω) := by
      refine ⟨hz.1, ?_⟩
      rw [hcl]
      change Cn.permCoord σ (Cn.permCoord σ.symm z) ∈ closure Ω
      simpa using hz.2
    have h2 := heq h1
    change g (Cn.permCoord σ.symm z) = f (Cn.permCoord σ (Cn.permCoord σ.symm z)) at h2
    simpa using h2
  · rintro ⟨hw, U', g, hU', hwU', hg, heq⟩
    refine ⟨by rw [hcl]; exact hw, Cn.permCoord σ ⁻¹' U', g ∘ Cn.permCoord σ,
      hU'.preimage (coordPermCLE σ).continuous, hwU',
      hg.comp hA_R.contDiffOn (Set.mapsTo_preimage _ _), fun y hy => ?_⟩
    rw [hcl] at hy
    exact heq ⟨hy.1, hy.2⟩

private theorem dzbarClosure_comp_coord_perm {n : ℕ} (Ω : Set (Cn n)) (hΩ : IsOpen Ω)
    (σ : Equiv.Perm (Fin n)) (f : Cn n → ℂ) (w : Cn n) (m : Fin n) :
    dzbarClosure (Cn.permCoord σ ⁻¹' Ω) m (f ∘ Cn.permCoord σ) w =
      dzbarClosure Ω (σ.symm m) f (Cn.permCoord σ w) := by
  classical
  by_cases h : HasC1ExtAt Ω f (Cn.permCoord σ w)
  · obtain ⟨hwcl, U', g, hU', hwU', hg, heq⟩ := h
    have hΩ' : IsOpen (Cn.permCoord σ ⁻¹' Ω) := hΩ.preimage (coordPermCLE σ).continuous
    have hU'' : IsOpen (Cn.permCoord σ ⁻¹' U') := hU'.preimage (coordPermCLE σ).continuous
    have hcl : closure (Cn.permCoord σ ⁻¹' Ω) = Cn.permCoord σ ⁻¹' closure Ω :=
      ((coordPermCLE σ).toHomeomorph.preimage_closure Ω).symm
    have hA_R : ContDiff ℝ 1 (Cn.permCoord σ) :=
      ((coordPermCLE σ).restrictScalars ℝ).contDiff
    have hg' : ContDiffOn ℝ 1 (g ∘ Cn.permCoord σ) (Cn.permCoord σ ⁻¹' U') :=
      hg.comp hA_R.contDiffOn (Set.mapsTo_preimage _ _)
    have heq' : Set.EqOn (g ∘ Cn.permCoord σ) (f ∘ Cn.permCoord σ)
        ((Cn.permCoord σ ⁻¹' U') ∩ closure (Cn.permCoord σ ⁻¹' Ω)) := by
      intro y hy
      rw [hcl] at hy
      exact heq ⟨hy.1, hy.2⟩
    have hwcl' : w ∈ closure (Cn.permCoord σ ⁻¹' Ω) := by rw [hcl]; exact hwcl
    rw [dzbarClosure_eq_of_ext hΩ' hU'' hg' heq' m hwU' hwcl',
      dzbarClosure_eq_of_ext hΩ hU' hg heq (σ.symm m) hwU' hwcl]
    exact dzbar_comp_coord_perm (A := Cn.permCoord σ) σ (fun _ _ => rfl) g w m
  · have h' : ¬ HasC1ExtAt (Cn.permCoord σ ⁻¹' Ω) (f ∘ Cn.permCoord σ) w := by
      rwa [hasC1ExtAt_comp_coord_perm]
    simp only [dzbarClosure, fderivClosure, h, h', ↓reduceDIte]
    change dzbar m (f ∘ Cn.permCoord σ) w = dzbar (σ.symm m) f (Cn.permCoord σ w)
    exact dzbar_comp_coord_perm (A := Cn.permCoord σ) σ (fun _ _ => rfl) f w m

private theorem dzbarClosure_const_mul {n : ℕ} (Ω : Set (Cn n)) (hΩ : IsOpen Ω)
    (k : Fin n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    dzbarClosure Ω k (fun y => c * f y) z = c * dzbarClosure Ω k f z := by
  classical
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : Cn n => (0 : ℂ) * f y) = 0 := by funext y; simp
    rw [h0, dzbarClosure_zero hΩ k z, zero_mul]
  · by_cases h : HasC1ExtAt Ω f z
    · obtain ⟨hzcl, U', g, hU', hzU', hg, heq⟩ := h
      have hcg : ContDiffOn ℝ 1 (fun y => c * g y) U' := contDiffOn_const.mul hg
      have hceq : Set.EqOn (fun y => c * g y) (fun y => c * f y) (U' ∩ closure Ω) :=
        fun y hy => congrArg (c * ·) (heq hy)
      rw [dzbarClosure_eq_of_ext hΩ hU' hcg hceq k hzU' hzcl,
        dzbarClosure_eq_of_ext hΩ hU' hg heq k hzU' hzcl,
        dzbar_const_mul_uncond]
    · have hnot : ¬ HasC1ExtAt Ω (fun y => c * f y) z := by
        rintro ⟨hzcl, U', g, hU', hzU', hg, heq⟩
        apply h
        refine ⟨hzcl, U', fun y => c⁻¹ * g y, hU', hzU', contDiffOn_const.mul hg, fun y hy => ?_⟩
        change c⁻¹ * g y = f y
        rw [heq hy]
        simp [hc]
      simp only [dzbarClosure, fderivClosure, h, hnot, ↓reduceDIte]
      change dzbar k (fun y => c * f y) z = c * dzbar k f z
      exact dzbar_const_mul_uncond k c f z

private noncomputable def dbarWith {n p q : ℕ}
    (D : Fin n → (Cn n → ℂ) → Cn n → ℂ) (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * D k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

private theorem dbarWith_pullbackPerm {n p q : ℕ} (σ : Equiv.Perm (Fin n))
    (D' D : Fin n → (Cn n → ℂ) → Cn n → ℂ)
    (hD_mul : ∀ k c f x, D k (fun y => c * f y) x = c * D k f x)
    (hD_perm : ∀ f w m, D' m (f ∘ Cn.permCoord σ) w = D (σ.symm m) f (Cn.permCoord σ w))
    (u : PQForm n p q) :
    dbarWith D' (PQForm.pullbackPerm σ u) = PQForm.pullbackPerm σ (dbarWith D u) := by
  apply PQForm.ext
  intro I' J'
  funext w
  let I₀ := MultiIdx.mapPerm σ.symm I'
  let L := MultiIdx.mapPerm σ.symm J'
  have hI_inj : Function.Injective (σ.symm ∘ I'.toTuple) :=
    σ.symm.injective.comp I'.injective_toTuple
  have hJ_inj : Function.Injective (σ.symm ∘ J'.toTuple) :=
    σ.symm.injective.comp J'.injective_toTuple
  have hofI : MultiIdx.ofTuple hI_inj = I₀ := MultiIdx.ofTuple_comp_perm_left σ.symm I' hI_inj
  have hofJ : MultiIdx.ofTuple hJ_inj = L := MultiIdx.ofTuple_comp_perm_left σ.symm J' hJ_inj
  have hmL : ∀ m ∈ J'.1, σ.symm m ∈ L.1 := fun m hm =>
    (MultiIdx.mem_mapPerm σ.symm J' (σ.symm m)).mpr (by simpa using hm)
  have hterm : ∀ m ∈ J'.1.attach,
      wedgeSign J'.1 m.1 *
          D' m.1 (PQForm.coeff (PQForm.pullbackPerm σ u) I' (MultiIdx.erase J' m.1 m.2)) w =
        tupleSign (σ.symm ∘ I'.toTuple) * tupleSign (σ.symm ∘ J'.toTuple) *
          (wedgeSign L.1 (σ.symm m.1) *
            D (σ.symm m.1)
              (PQForm.coeff u I₀ (MultiIdx.erase L (σ.symm m.1) (hmL m.1 m.2)))
              (Cn.permCoord σ w)) := by
    intro m _
    have hEm_inj : Function.Injective (σ.symm ∘ (MultiIdx.erase J' m.1 m.2).toTuple) :=
      σ.symm.injective.comp (MultiIdx.erase J' m.1 m.2).injective_toTuple
    have hofEm : MultiIdx.ofTuple hEm_inj = MultiIdx.erase L (σ.symm m.1) (hmL m.1 m.2) := by
      rw [MultiIdx.ofTuple_comp_perm_left]
      apply MultiIdx.ext
      ext x
      simp only [MultiIdx.mem_mapPerm, MultiIdx.coe_erase, Finset.mem_erase, Equiv.symm_symm, L]
      exact ⟨fun ⟨hne, hx⟩ => ⟨fun h => hne (by rw [h, σ.apply_symm_apply]), hx⟩,
        fun ⟨hne, hx⟩ => ⟨fun h => hne (by rw [← h, σ.symm_apply_apply]), hx⟩⟩
    have hcoeff :
        PQForm.coeff (PQForm.pullbackPerm σ u) I' (MultiIdx.erase J' m.1 m.2) =
          (fun y => (tupleSign (σ.symm ∘ I'.toTuple) *
            tupleSign (σ.symm ∘ (MultiIdx.erase J' m.1 m.2).toTuple)) *
            PQForm.coeff u I₀ (MultiIdx.erase L (σ.symm m.1) (hmL m.1 m.2)) y) ∘
            Cn.permCoord σ := by
      funext y
      change FormFiber.coeff (FormFiber.pullbackPerm σ (u (Cn.permCoord σ y)))
        I' (MultiIdx.erase J' m.1 m.2) = _
      rw [FormFiber.coeff_pullbackPerm]
      simp only [Function.comp_apply, PQForm.coeff_apply, FormFiber.coeff_apply,
        FormFiber.tupleCoeff, tupleExt_eq, hI_inj, hEm_inj, ↓reduceDIte, hofI, hofEm]
    rw [hcoeff, hD_perm, hD_mul]
    have hsign := wedgeSign_mul_tupleSign_erase σ J' m.2
    linear_combination
      tupleSign (σ.symm ∘ I'.toTuple) *
        D (σ.symm m.1) (PQForm.coeff u I₀ (MultiIdx.erase L (σ.symm m.1) (hmL m.1 m.2)))
          (Cn.permCoord σ w) * hsign
  simp only [dbarWith, PQForm.coeff_ofCoeff]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij :
      (∑ m ∈ J'.1.attach, wedgeSign L.1 (σ.symm m.1) *
        D (σ.symm m.1) (PQForm.coeff u I₀ (MultiIdx.erase L (σ.symm m.1) (hmL m.1 m.2)))
          (Cn.permCoord σ w)) =
      ∑ k ∈ L.1.attach, wedgeSign L.1 k.1 *
        D k.1 (PQForm.coeff u I₀ (MultiIdx.erase L k.1 k.2)) (Cn.permCoord σ w) := by
    refine Finset.sum_bij (fun m _ => ⟨σ.symm m.1, hmL m.1 m.2⟩)
      (fun _ _ => Finset.mem_attach L.1 _)
      (fun m₁ _ m₂ _ h => Subtype.ext (σ.symm.injective (Subtype.mk.inj h)))
      (fun k _ => ⟨⟨σ k.1, by
          have hk := k.2
          rw [MultiIdx.mem_mapPerm] at hk
          simpa using hk⟩,
        Finset.mem_attach J'.1 _, Subtype.ext (by simp)⟩)
      (fun _ _ => rfl)
  rw [hbij]
  change koszulSign p * (tupleSign (σ.symm ∘ I'.toTuple) * tupleSign (σ.symm ∘ J'.toTuple) *
      ∑ k ∈ L.1.attach, wedgeSign L.1 k.1 *
        D k.1 (PQForm.coeff u I₀ (MultiIdx.erase L k.1 k.2)) (Cn.permCoord σ w)) =
    FormFiber.coeff (FormFiber.pullbackPerm σ (dbarWith D u (Cn.permCoord σ w))) I' J'
  rw [FormFiber.coeff_pullbackPerm]
  simp only [FormFiber.tupleCoeff, tupleExt_eq, hI_inj, hJ_inj, ↓reduceDIte, hofI, hofJ]
  change koszulSign p * (tupleSign (σ.symm ∘ I'.toTuple) * tupleSign (σ.symm ∘ J'.toTuple) *
      ∑ k ∈ L.1.attach, wedgeSign L.1 k.1 *
        D k.1 (PQForm.coeff u I₀ (MultiIdx.erase L k.1 k.2)) (Cn.permCoord σ w)) =
    tupleSign (σ.symm ∘ I'.toTuple) * tupleSign (σ.symm ∘ J'.toTuple) *
      (koszulSign p * ∑ k ∈ L.1.attach, wedgeSign L.1 k.1 *
        D k.1 (PQForm.coeff u I₀ (MultiIdx.erase L k.1 k.2)) (Cn.permCoord σ w))
  ring

private theorem dbar_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    dbar (permSetting S σ) (PQForm.pullbackPerm σ u) = PQForm.pullbackPerm σ (dbar S u) :=
  dbarWith_pullbackPerm σ (dzbarClosure (permSetting S σ).Ω) (dzbarClosure S.Ω)
    (fun k c f x => dzbarClosure_const_mul S.Ω S.isOpen_Ω k c f x)
    (fun f w m => dzbarClosure_comp_coord_perm S.Ω S.isOpen_Ω σ f w m) u

private theorem dbarPred_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) (v : PQForm n p (q - 1)) :
    dbarPred (permSetting S σ) (PQForm.pullbackPerm σ v) =
      PQForm.pullbackPerm σ (dbarPred S v) := by
  cases q with
  | zero => simp
  | succ r => exact dbar_pullbackPerm S σ v

private theorem measurePreserving_dVg {n : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) :
    MeasureTheory.MeasurePreserving (permLIE_R σ).toHomeomorph (permSetting S σ).dVg S.dVg := by
  let e := (permLIE_R σ).toHomeomorph
  have hmp_vol : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_of_norm_eq
      (permLIE_R σ).toContinuousLinearEquiv (permLIE_R σ).norm_map
  refine ⟨e.continuous.measurable, MeasureTheory.Measure.ext fun s hs => ?_⟩
  rw [MeasureTheory.Measure.map_apply e.continuous.measurable hs]
  simp only [Setting.dVg]
  rw [MeasureTheory.withDensity_apply _ (hs.preimage e.continuous.measurable),
    MeasureTheory.withDensity_apply _ hs]
  have hkap : (fun w => ENNReal.ofReal ((permSetting S σ).kappa w)) =
      fun w => ENNReal.ofReal (S.kappa (e w)) := by
    funext w
    simp only [Setting.kappa, metricDensity, permSetting,
      Catlin.Standard.Algebra.det_perm_congruence]
    rfl
  rw [hkap]
  exact hmp_vol.setLIntegral_comp_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun z => ENNReal.ofReal (S.kappa z)) s

private theorem l2Inner_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) (u v : PQForm n p q) :
    (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u) (PQForm.pullbackPerm σ v) =
      S.l2Inner u v := by
  let S' := permSetting S σ
  let e := (permLIE_R σ).toHomeomorph
  have hmp : MeasureTheory.MeasurePreserving e S'.dVg S.dVg := measurePreserving_dVg S σ
  have hΩ_eq : S'.Ω = e ⁻¹' S.Ω := rfl
  unfold Setting.l2Inner
  rw [hΩ_eq]
  have hcongr :
      (fun w => S'.fiberInner w (PQForm.pullbackPerm σ u w) (PQForm.pullbackPerm σ v w)) =ᶠ[
        MeasureTheory.ae (S'.dVg.restrict (e ⁻¹' S.Ω))]
      fun w => S.fiberInner (e w) (u (e w)) (v (e w)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem S'.isOpen_Ω.measurableSet] with w hw
    have hwNhd : e w ∈ S.Nhd := S.sub_Nhd hw
    exact (Catlin.Cited.hermitianExterior_pullbackPerm (S.isUnit_det_G hwNhd) σ
      (u (e w)) (v (e w))).1
  rw [MeasureTheory.integral_congr_ae hcongr]
  exact hmp.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun z => S.fiberInner z (u z) (v z)) S.Ω

private theorem l2NormSq_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) (u : PQForm n p q) :
    (permSetting S σ).l2NormSq (PQForm.pullbackPerm σ u) = S.l2NormSq u := by
  let S' := permSetting S σ
  let e := (permLIE_R σ).toHomeomorph
  have hmp : MeasureTheory.MeasurePreserving e S'.dVg S.dVg := measurePreserving_dVg S σ
  have hΩ_eq : S'.Ω = e ⁻¹' S.Ω := rfl
  unfold Setting.l2NormSq
  rw [hΩ_eq]
  have hcongr :
      (fun w => S'.fiberNormSq w (PQForm.pullbackPerm σ u w)) =ᶠ[
        MeasureTheory.ae (S'.dVg.restrict (e ⁻¹' S.Ω))]
      fun w => S.fiberNormSq (e w) (u (e w)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem S'.isOpen_Ω.measurableSet] with w hw
    have hwNhd : e w ∈ S.Nhd := S.sub_Nhd hw
    exact (Catlin.Cited.hermitianExterior_pullbackPerm (S.isUnit_det_G hwNhd) σ
      (u (e w)) (u (e w))).2.1
  rw [MeasureTheory.integral_congr_ae hcongr]
  exact hmp.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun z => S.fiberNormSq z (u z)) S.Ω

private theorem isFormalAdjoint_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (h : IsFormalAdjoint S u w) :
    IsFormalAdjoint (permSetting S σ) (PQForm.pullbackPerm σ u) (PQForm.pullbackPerm σ w) := by
  obtain ⟨hq1, hqn, hu, hw, hibp⟩ := h
  refine ⟨hq1, hqn, ?_, ?_, fun v' hv' hsupp' => ?_⟩
  · exact ckUpToBoundary_pullbackPerm σ hu
  · exact ckUpToBoundary_pullbackPerm σ hw
  · let v : PQForm n p (q - 1) := PQForm.pullbackPerm σ.symm v'
    have hv_sm : SmoothOnClosure S.Ω v := by
      have h1 := ckUpToBoundary_pullbackPerm σ.symm hv'
      have hpre : Cn.permCoord σ.symm ⁻¹' (permSetting S σ).Ω = S.Ω := by
        ext z
        simp [permSetting, Cn.permCoord]
      simpa [SmoothOnClosure, SmoothUpToBoundary, hpre] using h1
    have hsupp : SupportedInClosure S.Ω S.Ω v := by
      have h1 := supportedInClosure_pullbackPerm σ.symm hsupp'
      have hpre : Cn.permCoord σ.symm ⁻¹' (permSetting S σ).Ω = S.Ω := by
        ext z
        simp [permSetting, Cn.permCoord]
      simpa [hpre] using h1
    have hv_eq : PQForm.pullbackPerm σ v = v' := pqForm_pullbackPerm_apply_symm σ v'
    calc (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u) (dbarPred (permSetting S σ) v')
        = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u)
            (dbarPred (permSetting S σ) (PQForm.pullbackPerm σ v)) := by rw [hv_eq]
      _ = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u)
            (PQForm.pullbackPerm σ (dbarPred S v)) := by rw [dbarPred_pullbackPerm]
      _ = S.l2Inner u (dbarPred S v) := l2Inner_pullbackPerm S σ u (dbarPred S v)
      _ = S.l2Inner w v := hibp v hv_sm hsupp
      _ = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ w) (PQForm.pullbackPerm σ v) :=
          (l2Inner_pullbackPerm S σ w v).symm
      _ = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ w) v' := by rw [hv_eq]

private theorem mem_Dpq_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) {V : Set (Cn n)} {u : PQForm n p q}
    (hu : u ∈ Dpq S V p q) :
    PQForm.pullbackPerm σ u ∈ Dpq (permSetting S σ) (Cn.permCoord σ ⁻¹' V) p q := by
  obtain ⟨hq1, hqn, hsm, hsupp, w, hw, hibp⟩ := hu
  refine ⟨hq1, hqn, ?_, supportedInClosure_pullbackPerm σ hsupp,
    PQForm.pullbackPerm σ w, isFormalAdjoint_pullbackPerm S σ hw, fun v' hv' => ?_⟩
  · exact ckUpToBoundary_pullbackPerm σ hsm
  · let v : PQForm n p (q - 1) := PQForm.pullbackPerm σ.symm v'
    have hv_sm : SmoothOnClosure S.Ω v := by
      have h1 := ckUpToBoundary_pullbackPerm σ.symm hv'
      have hpre : Cn.permCoord σ.symm ⁻¹' (permSetting S σ).Ω = S.Ω := by
        ext z
        simp [permSetting, Cn.permCoord]
      simpa [SmoothOnClosure, SmoothUpToBoundary, hpre] using h1
    have hv_eq : PQForm.pullbackPerm σ v = v' := pqForm_pullbackPerm_apply_symm σ v'
    calc (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u) (dbarPred (permSetting S σ) v')
        = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ u)
            (PQForm.pullbackPerm σ (dbarPred S v)) := by rw [← hv_eq, dbarPred_pullbackPerm]
      _ = S.l2Inner u (dbarPred S v) := l2Inner_pullbackPerm S σ u (dbarPred S v)
      _ = S.l2Inner w v := hibp v hv_sm
      _ = (permSetting S σ).l2Inner (PQForm.pullbackPerm σ w) v' := by
          rw [← hv_eq, l2Inner_pullbackPerm]

private theorem energyE_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    (σ : Equiv.Perm (Fin n)) {V : Set (Cn n)} {u : PQForm n p q}
    (hu : u ∈ Dpq S V p q) :
    energyE (permSetting S σ) (PQForm.pullbackPerm σ u) = energyE S u := by
  let S' := permSetting S σ
  have hdbar : S'.l2NormSq (dbar S' (PQForm.pullbackPerm σ u)) = S.l2NormSq (dbar S u) := by
    rw [dbar_pullbackPerm, l2NormSq_pullbackPerm]
  have hadj_u : HasFormalAdjoint S u := Dpq.hasFormalAdjoint hu
  have his_adj : IsFormalAdjoint S' (PQForm.pullbackPerm σ u)
      (PQForm.pullbackPerm σ (formalAdjoint S u)) :=
    isFormalAdjoint_pullbackPerm S σ (formalAdjoint_spec hadj_u)
  have hadj_u' : HasFormalAdjoint S' (PQForm.pullbackPerm σ u) := ⟨_, his_adj⟩
  have heq_adj : Set.EqOn (formalAdjoint S' (PQForm.pullbackPerm σ u))
      (PQForm.pullbackPerm σ (formalAdjoint S u)) (closure S'.Ω) :=
    formalAdjointUnique S' (formalAdjoint_spec hadj_u') his_adj
  have hadj_norm : S'.l2NormSq (formalAdjoint S' (PQForm.pullbackPerm σ u)) =
      S.l2NormSq (formalAdjoint S u) := by
    have hsub : S'.l2NormSq (formalAdjoint S' (PQForm.pullbackPerm σ u)) =
        S'.l2NormSq (PQForm.pullbackPerm σ (formalAdjoint S u)) := by
      unfold Setting.l2NormSq
      refine MeasureTheory.setIntegral_congr_fun S'.isOpen_Ω.measurableSet fun w hw => ?_
      rw [heq_adj (subset_closure hw)]
    rw [hsub, l2NormSq_pullbackPerm]
  have hu_norm : S'.l2NormSq (PQForm.pullbackPerm σ u) = S.l2NormSq u :=
    l2NormSq_pullbackPerm S σ u
  rw [energyE_eq, energyE_eq, hdbar, hadj_norm, hu_norm]

private noncomputable def pullbackChart {n : ℕ} (S : Catlin.C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S.Ω) (σ : Equiv.Perm (Fin n))
    (chart' : BoundaryChart (permSetting S σ) (Cn.permCoord σ.symm z₀)) :
    BoundaryChart S z₀ :=
  let S' := permSetting S σ
  let A := Cn.permCoord σ
  let Ainv := Cn.permCoord σ.symm
  let W := A '' chart'.W
  let V := A '' chart'.V
  let Φ := chart'.Φ ∘ Ainv
  let Φinv := A ∘ chart'.Φinv
  let L : Fin n → VField n := fun j z => A (chart'.L j (Ainv z))
  have hW_pre : W = Ainv ⁻¹' chart'.W := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [A, Ainv] using hw
    · intro hz
      exact ⟨Ainv z, hz, permCoord_apply_symm σ z⟩
  have hV_pre : V = Ainv ⁻¹' chart'.V := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [A, Ainv] using hw
    · intro hz
      exact ⟨Ainv z, hz, permCoord_apply_symm σ z⟩
  have himg_eq : Φ '' W = chart'.Φ '' chart'.W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hW_pre] at hz
      exact ⟨Ainv z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨A w, ⟨w, hw, rfl⟩, by simp [Φ, A, Ainv]⟩
  have hA_R : ContDiff ℝ ∞ A := ((coordPermCLE σ).restrictScalars ℝ).contDiff
  have hAinv_R : ContDiff ℝ ∞ Ainv := ((coordPermCLE σ.symm).restrictScalars ℝ).contDiff
  have hW_open : IsOpen W := by
    rw [hW_pre]
    exact chart'.isOpen_W.preimage (coordPermCLE σ.symm).continuous
  have hW_sub : W ⊆ S.Nhd := by
    rintro z ⟨w, hw, rfl⟩
    exact chart'.W_sub hw
  have hL_smooth : ∀ j : Fin n, ContDiffOn ℝ ∞ (L j) W := by
    intro j
    have hcomp : L j = A ∘ chart'.L j ∘ Ainv := rfl
    rw [hcomp]
    exact hA_R.contDiffOn.comp
      ((chart'.adapted.smooth_L j).comp hAinv_R.contDiffOn fun z hz => by rw [hW_pre] at hz; exact hz)
      (fun _ _ => Set.mem_univ _)
  have hL_apply : ∀ (j : Fin n) (w : Cn n),
      (L j).apply (cplx S.r) (A w) = (chart'.L j).apply (cplx S'.r) w := by
    intro j w
    simp only [VField.apply_def, L, A, Ainv, Cn.permCoord_symm_apply, Cn.permCoord_apply]
    rw [← Equiv.sum_comp σ.symm
      (fun a => chart'.L j w (σ a) * dz a (cplx S.r) (Cn.permCoord σ w))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdz : dz (σ.symm b) (cplx S.r) (Cn.permCoord σ w) = dz b (cplx S'.r) w :=
      (dz_comp_coord_perm (A := Cn.permCoord σ) σ (fun _ _ => rfl) (cplx S.r) w b).symm
    simp only [Equiv.apply_symm_apply, hdz]
  have hclV_eq : closure V = A '' closure chart'.V := by
    have h := (coordPermCLE σ).toHomeomorph.image_closure chart'.V
    exact h.symm
  { W := W
    V := V
    Φ := Φ
    Φinv := Φinv
    L := L
    hz₀ := hz₀
    isOpen_W := hW_open
    W_sub := hW_sub
    isOpen_image := by rw [himg_eq]; exact chart'.isOpen_image
    smooth_Φ := chart'.smooth_Φ.comp hAinv_R.contDiffOn fun z hz => by rw [hW_pre] at hz; exact hz
    smooth_Φinv := by
      rw [himg_eq]
      exact hA_R.contDiffOn.comp chart'.smooth_Φinv (fun _ _ => Set.mem_univ _)
    left_inv := by
      rintro z ⟨w, hw, rfl⟩
      simp only [Φinv, Φ, Function.comp_apply, A, Ainv, Cn.permCoord_symm_apply,
        chart'.left_inv w hw]
    last_eq_r := by
      rintro z ⟨w, hw, rfl⟩
      simp only [Φ, Function.comp_apply, A, Ainv, Cn.permCoord_symm_apply,
        chart'.last_eq_r w hw]
      rfl
    adapted :=
      { isOpen_W := hW_open
        W_sub := hW_sub
        smooth_L := hL_smooth
        orthonormal := by
          rintro z ⟨w, hw, rfl⟩
          intro a b
          simp only [L, A, Ainv, Cn.permCoord_symm_apply]
          change metricInnerAt (S.G (A w)) (A (chart'.L a w)) (A (chart'.L b w)) = _
          rw [← metricInnerAt_perm (S.G (A w)) σ (chart'.L a w) (chart'.L b w)]
          exact chart'.adapted.orthonormal w hw a b
        tangential := by
          rintro j hj z ⟨w, hw, rfl⟩
          rw [hL_apply j w]
          exact chart'.adapted.tangential j hj w hw
        normal_im := by
          rintro z ⟨w, hw, rfl⟩
          rw [hL_apply S.normalIdx w]
          exact chart'.adapted.normal_im w hw
        normal_pos := by
          rintro z ⟨w, hw, rfl⟩
          rw [hL_apply S.normalIdx w]
          exact chart'.adapted.normal_pos w hw }
    isOpen_V := by
      rw [hV_pre]
      exact chart'.isOpen_V.preimage (coordPermCLE σ.symm).continuous
    z₀_mem_V := by
      rw [hV_pre]
      exact chart'.z₀_mem_V
    compact_clV := by
      rw [hclV_eq]
      exact chart'.compact_clV.image (coordPermCLE σ).continuous
    clV_sub_W := by
      rw [hclV_eq]
      exact Set.image_mono chart'.clV_sub_W }

private theorem chartCoeff_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S.Ω) (σ : Equiv.Perm (Fin n))
    (chart' : BoundaryChart (permSetting S σ) (Cn.permCoord σ.symm z₀))
    (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    chartCoeff (pullbackChart S hz₀ σ chart') u I J =
      chartCoeff chart' (PQForm.pullbackPerm σ u) I J := by
  have himg_eq :
      (pullbackChart S hz₀ σ chart').Φ '' (pullbackChart S hz₀ σ chart').W =
        chart'.Φ '' chart'.W := by
    ext y
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by simp [pullbackChart]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Cn.permCoord σ w, ⟨w, hw, rfl⟩, by simp [pullbackChart]⟩
  funext y
  classical
  simp only [chartCoeff, himg_eq]
  split_ifs with hy
  · have hΦinv : (pullbackChart S hz₀ σ chart').Φinv y = Cn.permCoord σ (chart'.Φinv y) := rfl
    rw [hΦinv]
    have hL : ∀ j : Fin n,
        (pullbackChart S hz₀ σ chart').L j (Cn.permCoord σ (chart'.Φinv y)) =
          Cn.mk ((Catlin.Cited.permMatrix σ).mulVec (chart'.L j (chart'.Φinv y)).ofLp) := by
      intro j
      rw [permMatrix_mulVec_eq]
      simp [pullbackChart]
    have hfc := Catlin.Cited.hermitianExterior_frameCoeff_pullbackPerm σ hL
      (u (Cn.permCoord σ (chart'.Φinv y)))
    exact (congrArg (fun f : FormFiber n p q => FormFiber.coeff f I J) hfc).symm
  · rfl

private theorem tangentialSobolev_pullbackPerm {n p q : ℕ} (S : Catlin.C87.Setting n)
    {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω) (σ : Equiv.Perm (Fin n))
    (chart' : BoundaryChart (permSetting S σ) (Cn.permCoord σ.symm z₀))
    (ε : ℝ) (u : PQForm n p q) :
    tangentialSobolev (pullbackChart S hz₀ σ chart') ε u =
      tangentialSobolev chart' ε (PQForm.pullbackPerm σ u) := by
  unfold tangentialSobolev
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [chartCoeff_pullbackPerm]

end Helpers

/-- [c87:aux:W8-permute] Pulling `(Ω, r, G, z₀)` back along a coordinate permutation `A(w)_a = w_{σ(a)}` preserves `Setting`, Levi pseudoconvexity, `D_q`, and subelliptic estimates with the same constant while permuting `∂_{w_b} r'(z₀') = r_{σ⁻¹(b)}(z₀)`. -/
theorem permuteCoordinates {n : ℕ} (S : Catlin.C87.Setting n) {z₀ : Cn n}
    (hz₀ : z₀ ∈ frontier S.Ω) (σ : Equiv.Perm (Fin n)) :
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if b = σ a then 1 else 0
    let A : Cn n → Cn n := fun w => Cn.mk fun a => w (σ a)
    let Ω' : Set (Cn n) := A ⁻¹' S.Ω
    let r' : Cn n → ℝ := S.r ∘ A
    let Nhd' : Set (Cn n) := A ⁻¹' S.Nhd
    let G' : Cn n → Matrix (Fin n) (Fin n) ℂ := fun w => P.transpose * S.G (A w) * P
    let z₀' : Cn n := Cn.mk fun b => z₀ (σ.symm b)
    ∃ S' : Catlin.C87.Setting n,
      S'.Ω = Ω' ∧ S'.r = r' ∧ S'.Nhd = Nhd' ∧ S'.G = G' ∧
      (z₀' ∈ frontier S'.Ω ∧
        (IsLeviPseudoconvex S.Ω → IsLeviPseudoconvex S'.Ω) ∧
        (∀ b : Fin n, dz b (cplx S'.r) z₀' = dz (σ.symm b) (cplx S.r) z₀)) ∧
      (∀ q : ℕ, Dq S'.r z₀' q = Dq S.r z₀ q) ∧
      (∀ {p q : ℕ} {ε : ℝ},
        (∀ (chart' : BoundaryChart S' z₀') {C : ℝ},
          p ≤ n → 1 ≤ q → q ≤ n → 0 < ε → 0 < C →
          (∀ u' ∈ Dpq S' chart'.V p q,
            tangentialSobolev chart' ε u' ≤ ENNReal.ofReal (C * energyE S' u')) →
          ∃ chart : BoundaryChart S z₀,
            ∀ u ∈ Dpq S chart.V p q,
              tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * energyE S u)) ∧
        (SubellipticEstimate S' z₀' p q ε → SubellipticEstimate S z₀ p q ε)) := by
  intro P A Ω' r' Nhd' G' z₀'
  let S' : Catlin.C87.Setting n := permSetting S σ
  -- Step 1: Permutation matrix P and coordinate-permutation linear isometry A = coordPermCLE σ.
  have step1 : A (Cn.permCoord σ.symm z₀) = z₀ ∧
      (∀ w, A w = Cn.permCoord σ w) ∧
      P = Catlin.Cited.permMatrix σ :=
    ⟨Cn.ext fun a => by simp [A, Cn.permCoord], fun _ => rfl, rfl⟩
  -- Step 2: S' satisfies Setting n, with z₀' ∈ frontier S'.Ω.
  have step2 : S'.Ω = Ω' ∧ S'.r = r' ∧ S'.Nhd = Nhd' ∧ S'.G = G' ∧ z₀' ∈ frontier S'.Ω := by
    have hfr : frontier (Cn.permCoord σ ⁻¹' S.Ω) = Cn.permCoord σ ⁻¹' frontier S.Ω :=
      ((coordPermCLE σ).toHomeomorph.preimage_frontier S.Ω).symm
    have hz₀' : z₀' ∈ frontier S'.Ω := by
      change Cn.permCoord σ.symm z₀ ∈ frontier (Cn.permCoord σ ⁻¹' S.Ω)
      rw [hfr]
      simpa [Cn.permCoord] using hz₀
    exact ⟨rfl, rfl, rfl, rfl, hz₀'⟩
  -- Step 3: Holomorphic chain rule and coordinate Wirtinger derivatives of r' = S.r ∘ A.
  have step3 :
      (∀ b : Fin n, dz b (cplx S'.r) z₀' = dz (σ.symm b) (cplx S.r) z₀) ∧
      (∀ (w : Cn n) (s t : Cn n),
        dReal S'.r w t = dReal S.r (A w) (A t) ∧
        hessian S'.r w s t = hessian S.r (A w) (A s) (A t)) := by
    refine ⟨fun b => ?_, fun w s t => ?_⟩
    · have hdz := dz_comp_coord_perm (A := Cn.permCoord σ) σ (fun _ _ => rfl) (cplx S.r) z₀' b
      have hAz : Cn.permCoord σ z₀' = z₀ := step1.1
      rw [hAz] at hdz
      exact hdz
    · have hΦ : DifferentiableOn ℂ (coordPermCLE σ : Cn n → Cn n) Set.univ :=
        (coordPermCLE σ).differentiable.differentiableOn
      have hf : ContDiffOn ℝ 2 S.r Set.univ := S.isDef.smooth.contDiffOn.of_le (by simp)
      have hc := W8.holChain isOpen_univ isOpen_univ hΦ (Set.mapsTo_univ _ _) hf (Set.mem_univ w) s t
      rw [holJacMatrix_coordPermCLE σ w] at hc
      exact hc
  -- Step 4: Preservation of Levi pseudoconvexity via Step 3 and found:levi-pseudoconvex-domain.
  have step4 : IsLeviPseudoconvex S.Ω → IsLeviPseudoconvex S'.Ω := by
    intro hlevi
    have hpsc : ∀ p' ∈ frontier S'.Ω, LeviPscAt S'.r p' := by
      intro p' hp'
      have hfr : frontier (Cn.permCoord σ ⁻¹' S.Ω) = Cn.permCoord σ ⁻¹' frontier S.Ω :=
        ((coordPermCLE σ).toHomeomorph.preimage_frontier S.Ω).symm
      have hap' : A p' ∈ frontier S.Ω := by
        have hp'' : p' ∈ frontier (Cn.permCoord σ ⁻¹' S.Ω) := hp'
        rw [hfr] at hp''
        exact hp''
      have hlevi_ap := Catlin.Cited.leviPseudoconvexDomain_leviPscAt_of_isDefiningFunction
        hlevi S.isDef hap'
      intro t ht
      have ht' : dReal S.r (A p') (A t) = 0 := by
        rw [← (step3.2 p' t t).1]
        exact ht
      have hnonneg := hlevi_ap (A t) ht'
      have hhess := congrArg Complex.re (step3.2 p' t t).2
      change (leviAt (cplx S'.r) p' t t).re = (leviAt (cplx S.r) (A p') (A t) (A t)).re at hhess
      linarith
    exact Catlin.Cited.leviPseudoconvexDomain_isLeviPseudoconvex_of_definingFunction_leviPscAt
      S'.isOpen_Ω S'.isDef hpsc
  -- Step 5: Equality of Catlin's q-type D_q via c87:aux:W6-invariance(b).
  have step5 : ∀ q : ℕ, Dq S'.r z₀' q = Dq S.r z₀ q := by
    intro q
    rw [Dq_eq_Dq_shiftedDefining S'.r z₀' q, Dq_eq_Dq_shiftedDefining S.r z₀ q]
    have hsm : SmoothNear (W6.shiftedDefining S.r z₀) 0 :=
      SmoothNear.of_contDiff (S.isDef.smooth.comp (contDiff_const.add contDiff_id)) 0
    let Λ : Cn n ≃L[ℂ] Cn n := (coordPermCLE σ).symm
    have hshift : W6.shiftedDefining S'.r z₀' = W6.shiftedDefining S.r z₀ ∘ Λ.symm := by
      funext w
      have hadd : Cn.permCoord σ (z₀' + w) = z₀ + Λ.symm w := Cn.ext fun a => by
        simp [Λ, coordPermCLE_symm, z₀', Cn.permCoord]
      change S.r (Cn.permCoord σ (z₀' + w)) = S.r (z₀ + Λ.symm w)
      rw [hadd]
    rw [hshift]
    exact W6.invariance.2.1 hsm Λ q
  -- Steps 6–14: Subelliptic estimates via pullback of forms, charts, and energy/Sobolev invariance.
  refine ⟨S', step2.1, step2.2.1, step2.2.2.1, step2.2.2.2.1,
    ⟨step2.2.2.2.2, step4, step3.1⟩, step5, fun {p q ε} => ?_⟩
  have step6 : ∀ (u : PQForm n p q),
      SmoothOnClosure S.Ω u → SmoothOnClosure S'.Ω (PQForm.pullbackPerm σ u) :=
    fun u hu => ckUpToBoundary_pullbackPerm σ hu
  have step7 : ∀ (u : PQForm n p q),
      dbar S' (PQForm.pullbackPerm σ u) = PQForm.pullbackPerm σ (dbar S u) :=
    fun u => dbar_pullbackPerm S σ u
  have step8 : ∀ (w : Cn n) (hw : w ∈ S'.Nhd) (f h : FormFiber n p q),
      S'.fiberInner w (FormFiber.pullbackPerm σ f) (FormFiber.pullbackPerm σ h) =
        S.fiberInner (A w) f h :=
    fun _ hw f h =>
      (Catlin.Cited.hermitianExterior_pullbackPerm (S.isUnit_det_G hw) σ f h).1
  have step9 : ∀ (u v : PQForm n p q),
      S'.l2Inner (PQForm.pullbackPerm σ u) (PQForm.pullbackPerm σ v) = S.l2Inner u v ∧
      S'.l2NormSq (PQForm.pullbackPerm σ u) = S.l2NormSq u :=
    fun u v => ⟨l2Inner_pullbackPerm S σ u v, l2NormSq_pullbackPerm S σ u⟩
  have step10 : ∀ (u : PQForm n p q) (w : PQForm n p (q - 1)),
      IsFormalAdjoint S u w →
      IsFormalAdjoint S' (PQForm.pullbackPerm σ u) (PQForm.pullbackPerm σ w) :=
    fun _ _ h => isFormalAdjoint_pullbackPerm S σ h
  have step11 : ∀ {V : Set (Cn n)} {u : PQForm n p q},
      u ∈ Dpq S V p q →
      PQForm.pullbackPerm σ u ∈ Dpq S' (A ⁻¹' V) p q ∧
        energyE S' (PQForm.pullbackPerm σ u) = energyE S u :=
    fun hu => ⟨mem_Dpq_pullbackPerm S σ hu, energyE_pullbackPerm S σ hu⟩
  let step12 : BoundaryChart S' z₀' → BoundaryChart S z₀ :=
    fun chart' => pullbackChart S hz₀ σ chart'
  have step13 : ∀ (chart' : BoundaryChart S' z₀') (u : PQForm n p q),
      tangentialSobolev (step12 chart') ε u = tangentialSobolev chart' ε (PQForm.pullbackPerm σ u) :=
    fun chart' u => tangentialSobolev_pullbackPerm S hz₀ σ chart' ε u
  have step14 :
      ∀ (chart' : BoundaryChart S' z₀') {C : ℝ},
        p ≤ n → 1 ≤ q → q ≤ n → 0 < ε → 0 < C →
        (∀ u' ∈ Dpq S' chart'.V p q,
          tangentialSobolev chart' ε u' ≤ ENNReal.ofReal (C * energyE S' u')) →
        ∃ chart : BoundaryChart S z₀,
          ∀ u ∈ Dpq S chart.V p q,
            tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * energyE S u) := by
    intro chart' C _ _ _ _ _ hest'
    have _ := step6
    have _ := step7
    have _ := step8
    have _ := step9
    have _ := step10
    refine ⟨step12 chart', fun u hu => ?_⟩
    have hpreV : A ⁻¹' (step12 chart').V = chart'.V := by
      ext w
      constructor
      · rintro ⟨y, hy, heq⟩
        have h : y = w := Cn.ext fun a => by
          have h0 := congrArg (fun z : Cn n => z (σ.symm a)) heq
          simpa [A, Cn.permCoord] using h0
        exact h ▸ hy
      · intro hw
        exact ⟨w, hw, rfl⟩
    obtain ⟨hu', henergy⟩ := step11 hu
    rw [hpreV] at hu'
    rw [step13 chart' u, ← henergy]
    exact hest' (PQForm.pullbackPerm σ u) hu'
  refine ⟨step14, ?_⟩
  rintro ⟨_, hp, hq1, hqn, hε, chart', C, hC, hest'⟩
  obtain ⟨chart, hest⟩ := step14 chart' hp hq1 hqn hε hC hest'
  exact ⟨hz₀, hp, hq1, hqn, hε, chart, C, hC, hest⟩

end Catlin.C87.W8

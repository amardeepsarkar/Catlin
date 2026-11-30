import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.DbarFrame
import Catlin.C87.W5b.IbpChart

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private noncomputable def adjCLM {n p r : ℕ} :
    (FormFiber n p r →L[ℂ] FormFiber n p (r + 1)) →L[ℝ]
    (FormFiber n p (r + 1) →L[ℂ] FormFiber n p r) where
  toFun A := A.adjoint
  map_add' A B := map_add ContinuousLinearMap.adjoint A B
  map_smul' c A := by
    simp only [RingHom.id_apply]
    change (c • A).adjoint = c • A.adjoint
    have h1 : (c : ℝ) • A = ((c : ℂ) • A) := by
      ext x; simp [Complex.real_smul]
    rw [h1, map_smulₛₗ]
    ext x; simp [Complex.real_smul, Complex.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

private noncomputable def annihilateBarCoeffCLM {n p r : ℕ} (j : Fin n) :
    FormFiber n p (r + 1) →L[ℂ] FormFiber n p r :=
  LinearMap.toContinuousLinearMap
    { toFun := annihilateBarCoeff j
      map_add' := fun a b => by
        apply FormFiber.ext
        intro I K
        by_cases hj : j ∈ K.1
        · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_mem _ hj]
        · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_notMem _ hj, mul_add]
      map_smul' := fun c a => by
        apply FormFiber.ext
        intro I K
        by_cases hj : j ∈ K.1
        · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_mem _ hj]
        · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_notMem _ hj]
          ring }

private noncomputable def divAdjointCLM {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (z : Cn n) :
    FormFiber n p (r + 1) →L[ℂ] FormFiber n p r :=
  -∑ j : Fin n, divFrame S chart j z • annihilateBarCoeffCLM j

private lemma contDiffOn_divAdjointCLM {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ContDiffOn ℝ ∞ (divAdjointCLM S chart (p := p) (r := r)) chart.W :=
  ContDiffOn.neg (ContDiffOn.sum fun j _ => (contDiffOn_divFrame S chart j).smul contDiffOn_const)

private lemma coeff_divAdjointCLM {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (z : Cn n) (c : FormFiber n p (r + 1))
    (I : MultiIdx n p) (K : MultiIdx n r) :
    FormFiber.coeff (divAdjointCLM S chart z c) I K =
      -koszulSign p * ∑ j : Fin n, divFrame S chart j z * FormFiber.prependBar c I j K := by
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → FormFiber n p r),
      FormFiber.coeff (∑ j ∈ s, F j) I K = ∑ j ∈ s, FormFiber.coeff (F j) I K := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
  unfold divAdjointCLM
  rw [neg_apply, sum_apply, FormFiber.coeff_neg, hsum Finset.univ, neg_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, FormFiber.coeff_smul]
  change divFrame S chart j z * FormFiber.coeff (annihilateBarCoeff j c) I K = _
  simp only [annihilateBarCoeff, FormFiber.coeff_ofCoeff]
  ring

private lemma orthoInner_eq_inner {n p r : ℕ} (a b : FormFiber n p r) :
    orthoInner a b = inner ℂ b a := by
  unfold orthoInner
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [RCLike.inner_apply]
  rfl

private lemma fiberInner_adjoint_eq {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀)
    (T₀ : Cn n → (FormFiber n p r →L[ℂ] FormFiber n p (r + 1)))
    (u : PQForm n p (r + 1)) (v : PQForm n p r) {z : Cn n} (hz : z ∈ chart.W) :
    S.fiberInner z (u z)
        (ofFormFrameCoeff chart.L (fun w => T₀ w (formFrameCoeff chart.L v w)) z) =
      S.fiberInner z
        (ofFormFrameCoeff chart.L (fun w => (T₀ w).adjoint (formFrameCoeff chart.L u w)) z)
        (v z) := by
  have horth := chart.adapted.orthonormal z hz
  have hdet := horth.det_frameMatrix_ne_zero
  unfold Setting.fiberInner
  rw [fiberMetricInner_eq_orthoInner_frameCoeff horth,
    fiberMetricInner_eq_orthoInner_frameCoeff horth]
  change orthoInner (formFrameCoeff chart.L u z)
      (frameCoeff (fun a => chart.L a z)
        (ofFrameCoeff (fun a => chart.L a z) (T₀ z (formFrameCoeff chart.L v z)))) =
    orthoInner
      (frameCoeff (fun a => chart.L a z)
        (ofFrameCoeff (fun a => chart.L a z) ((T₀ z).adjoint (formFrameCoeff chart.L u z))))
      (formFrameCoeff chart.L v z)
  rw [frameCoeff_ofFrameCoeff hdet, frameCoeff_ofFrameCoeff hdet,
    orthoInner_eq_inner, orthoInner_eq_inner,
    ← inner_conj_symm, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

private lemma supportedInClosure_formFrameCoeffPrependBar {n p q : ℕ} (S : Setting n)
    (L : Fin n → VField n) (V : Set (Cn n)) {u : PQForm n p q}
    (hsupp : SupportedInClosure S.Ω V u)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) :
    SupportedInClosure S.Ω V (formFrameCoeffPrependBar L u I j K) := by
  refine (closure_mono ?_).trans hsupp
  rintro z ⟨hzcl, hne⟩
  refine ⟨hzcl, fun hu0 => hne ?_⟩
  cases q with
  | zero =>
    simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
  | succ r =>
    by_cases hj : j ∈ K.1
    · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
        FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
    · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
        FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]

private lemma supportedInClosure_ofFormFrameCoeff_clm {n p q₁ q₂ : ℕ} (S : Setting n)
    (L : Fin n → VField n) (V : Set (Cn n))
    (M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂)) {u : PQForm n p q₁}
    (hsupp : SupportedInClosure S.Ω V u) :
    SupportedInClosure S.Ω V (ofFormFrameCoeff L (fun z => M z (formFrameCoeff L u z))) := by
  refine (closure_mono ?_).trans hsupp
  rintro z ⟨hzcl, hne⟩
  refine ⟨hzcl, fun hu0 => hne ?_⟩
  simp [ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]

private lemma supportInClosure_dbar_subset {n p q : ℕ} (S : Setting n) (v : PQForm n p q) :
    supportInClosure S.Ω (dbar S v) ⊆ supportInClosure S.Ω v := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω v)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  let U' : Set (Cn n) := (supportInClosure S.Ω v)ᶜ
  have hU' : IsOpen U' := (isClosed_supportInClosure S.Ω v).isOpen_compl
  have heq : Set.EqOn (0 : PQForm n p q) v (U' ∩ closure S.Ω) := fun w hw =>
    (eq_zero_of_notMem_supportInClosure hw.2 hw.1).symm
  have hd := dbar_eq_dbarCoord_of_ext S hU' contDiffOn_const heq ⟨hnot, hzcl⟩
  have hz0 : dbarCoord (0 : PQForm n p q) z = 0 := by
    apply FormFiber.ext
    intro I J
    simp [dbarCoord, dzbar, PQForm.ofCoeff]
  exact hd.trans hz0

private lemma supportInClosure_vfieldApplyBarClosure_subset {n : ℕ} (S : Setting n)
    (L : VField n) (f : Cn n → ℂ) :
    supportInClosure S.Ω (vfieldApplyBarClosure S.Ω L f) ⊆ supportInClosure S.Ω f := by
  have heq : vfieldApplyBarClosure S.Ω L f = cvfieldApplyClosure S.Ω (CVField.ofBar L) f :=
    (cvfieldApplyClosure_ofBar S.Ω L f).symm
  rw [heq]
  exact supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar L) f

private lemma supportInClosure_vfieldApplyClosure_subset {n : ℕ} (S : Setting n)
    (L : VField n) (f : Cn n → ℂ) :
    supportInClosure S.Ω (vfieldApplyClosure S.Ω L f) ⊆ supportInClosure S.Ω f := by
  have heq : vfieldApplyClosure S.Ω L f = cvfieldApplyClosure S.Ω (CVField.ofHol L) f :=
    (cvfieldApplyClosure_ofHol S.Ω L f).symm
  rw [heq]
  exact supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofHol L) f

private lemma supportInClosure_deltaScalar_subset {n : ℕ} (S : Setting n)
    (L : Fin n → VField n) (φ : Cn n → ℝ) (j : Fin n) (f : Cn n → ℂ) :
    supportInClosure S.Ω (deltaScalar S L φ j f) ⊆ supportInClosure S.Ω f := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω f)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  have hf0 : f z = 0 := eq_zero_of_notMem_supportInClosure hzcl hnot
  have hnotL : z ∉ supportInClosure S.Ω (vfieldApplyClosure S.Ω (L j) f) := fun hm =>
    hnot (supportInClosure_vfieldApplyClosure_subset S (L j) f hm)
  have hL0 : vfieldApplyClosure S.Ω (L j) f z = 0 :=
    eq_zero_of_notMem_supportInClosure hzcl hnotL
  simp [deltaScalar, hf0, hL0]

private lemma supportedInClosure_mul_left {n : ℕ} (Ω V : Set (Cn n)) (a : Cn n → ℂ)
    {b : Cn n → ℂ} (hb : SupportedInClosure Ω V b) :
    SupportedInClosure Ω V (fun z => a z * b z) :=
  (supportInClosure_mul_subset Ω a b).trans (Set.inter_subset_right.trans hb)

private lemma supportedInClosure_mul_right {n : ℕ} (Ω V : Set (Cn n)) {a : Cn n → ℂ}
    (ha : SupportedInClosure Ω V a) (b : Cn n → ℂ) :
    SupportedInClosure Ω V (fun z => a z * b z) :=
  (supportInClosure_mul_subset Ω a b).trans (Set.inter_subset_left.trans ha)

private lemma supportedInClosure_finset_sum {n : ℕ} {α G : Type*} [AddCommMonoid G]
    (Ω V : Set (Cn n)) (s : Finset α) (F : α → Cn n → G)
    (hF : ∀ a ∈ s, SupportedInClosure Ω V (F a)) :
    SupportedInClosure Ω V (fun z => ∑ a ∈ s, F a z) := by
  have hcl : IsClosed (⋃ a ∈ s, supportInClosure Ω (F a)) :=
    s.finite_toSet.isClosed_biUnion fun a _ => isClosed_supportInClosure Ω (F a)
  refine (closure_minimal ?_ hcl).trans (Set.iUnion₂_subset hF)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
  exact hne (Finset.sum_eq_zero fun a ha => eq_zero_of_notMem_supportInClosure hzcl (hnot a ha))

private lemma ckUpToBoundary_cplx {n : ℕ} {Ω U : Set (Cn n)} {φ : Cn n → ℝ}
    (hφ : CkUpToBoundary 1 Ω U φ) :
    CkUpToBoundary 1 Ω U (cplx φ) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hφ
  refine ⟨U', cplx g, hU', hsub, Complex.ofRealCLM.contDiff.comp_contDiffOn hg, ?_⟩
  intro z hz
  simp [cplx, heq hz]

private lemma ckUpToBoundary_formFrameCoeffPrependBar {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {u : PQForm n p (r + 1)}
    (hu : FormCkUpToBoundary 1 S.Ω chart.W u)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r) :
    CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffPrependBar chart.L u I j K) := by
  have hcu : FormCkUpToBoundary 1 S.Ω chart.W (formFrameCoeff chart.L u) :=
    (formCkUpToBoundary_iff 1 S.Ω chart.W _).mpr
      (ckUpToBoundary_formFrameCoeff (by simp) chart.isOpen_W chart.adapted.smooth_L
        ((formCkUpToBoundary_iff 1 S.Ω chart.W u).mp hu))
  by_cases hj : j ∈ K.1
  · have h0 : formFrameCoeffPrependBar chart.L u I j K = 0 := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_mem _ hj]
    rw [h0]
    exact CkUpToBoundary.zero 1 S.Ω chart.W
  · have h1 : formFrameCoeffPrependBar chart.L u I j K =
        wedgeSign K.1 j • formFrameCoeffIJ chart.L u I (MultiIdx.insert j K hj) := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
    rw [h1]
    exact (hcu I (MultiIdx.insert j K hj)).const_smul (wedgeSign K.1 j)

private lemma ckUpToBoundary_zero_vfieldApplyBarClosure {n : ℕ} (S : Setting n) {W : Set (Cn n)}
    (hW : IsOpen W) {L : VField n} (hL : ContDiffOn ℝ ∞ L W) {f : Cn n → ℂ}
    (hf : CkUpToBoundary 1 S.Ω W f) :
    CkUpToBoundary 0 S.Ω W (vfieldApplyBarClosure S.Ω L f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hsub'' : W ∩ closure S.Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hg1 : ContDiffOn ℝ 1 g U'' := hg.mono Set.inter_subset_right
  have heq'' : Set.EqOn g f (U'' ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  refine ⟨U'', L.applyBar g, hU'', hsub'', ?_, fun z hz => ?_⟩
  · rw [contDiffOn_zero]
    have hfderiv : ContinuousOn (fun z => fderiv ℝ g z) U'' :=
      hg1.continuousOn_fderiv_of_isOpen hU'' le_rfl
    have heq_b : L.applyBar g = fun z => ∑ a : Fin n, conj (L z a) * dzbar a g z := rfl
    rw [heq_b]
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    have hLa : ContinuousOn (fun z => conj (L z a)) U'' :=
      Complex.conjCLE.continuous.comp_continuousOn
        (((contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL.mono Set.inter_subset_left) a).continuousOn)
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U'' :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfderiv
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U'' :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfderiv
    have hdzb : ContinuousOn (dzbar a g) U'' := by
      have heqd : dzbar a g =
          fun z => (1 / 2 : ℂ) * (fderiv ℝ g z (Cn.e a) +
            Complex.I * fderiv ℝ g z (Complex.I • Cn.e a)) := rfl
      rw [heqd]
      exact continuousOn_const.mul (he1.add (continuousOn_const.mul he2))
    exact hLa.mul hdzb
  · exact (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU'' L hg1 heq'' (hsub'' hz) hz.2).symm

private lemma ckUpToBoundary_zero_vfieldApplyClosure {n : ℕ} (S : Setting n) {W : Set (Cn n)}
    (hW : IsOpen W) {L : VField n} (hL : ContDiffOn ℝ ∞ L W) {f : Cn n → ℂ}
    (hf : CkUpToBoundary 1 S.Ω W f) :
    CkUpToBoundary 0 S.Ω W (vfieldApplyClosure S.Ω L f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hsub'' : W ∩ closure S.Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hg1 : ContDiffOn ℝ 1 g U'' := hg.mono Set.inter_subset_right
  have heq'' : Set.EqOn g f (U'' ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  refine ⟨U'', L.apply g, hU'', hsub'', ?_, fun z hz => ?_⟩
  · rw [contDiffOn_zero]
    have hfderiv : ContinuousOn (fun z => fderiv ℝ g z) U'' :=
      hg1.continuousOn_fderiv_of_isOpen hU'' le_rfl
    have heq_a : L.apply g = fun z => ∑ a : Fin n, L z a * dz a g z := rfl
    rw [heq_a]
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    have hLa : ContinuousOn (fun z => L z a) U'' :=
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (hL.mono Set.inter_subset_left) a).continuousOn
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U'' :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfderiv
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U'' :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfderiv
    have hdz : ContinuousOn (dz a g) U'' := by
      have heqd : dz a g =
          fun z => (1 / 2 : ℂ) * (fderiv ℝ g z (Cn.e a) -
            Complex.I * fderiv ℝ g z (Complex.I • Cn.e a)) := rfl
      rw [heqd]
      exact continuousOn_const.mul (he1.sub (continuousOn_const.mul he2))
    exact hLa.mul hdz
  · exact (vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU'' L hg1 heq'' (hsub'' hz) hz.2).symm

private lemma ckUpToBoundary_zero_deltaScalar {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} (hφ : CkUpToBoundary 1 S.Ω chart.W φ)
    (j : Fin n) {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f) :
    CkUpToBoundary 0 S.Ω chart.W (deltaScalar S chart.L φ j f) := by
  have h1 : CkUpToBoundary 0 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) f) :=
    ckUpToBoundary_zero_vfieldApplyClosure S chart.isOpen_W (chart.adapted.smooth_L j) hf
  have h2 : CkUpToBoundary 0 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) (cplx φ)) :=
    ckUpToBoundary_zero_vfieldApplyClosure S chart.isOpen_W (chart.adapted.smooth_L j)
      (ckUpToBoundary_cplx hφ)
  have hf0 : CkUpToBoundary 0 S.Ω chart.W f := hf.of_le (by simp)
  obtain ⟨U₁, g₁, hU₁, hsub₁, hg₁, heq₁⟩ := h1
  obtain ⟨U₂, g₂, hU₂, hsub₂, hg₂, heq₂⟩ := h2
  obtain ⟨U₃, g₃, hU₃, hsub₃, hg₃, heq₃⟩ := hf0
  refine ⟨U₁ ∩ U₂ ∩ U₃, fun z => g₁ z - g₂ z * g₃ z, (hU₁.inter hU₂).inter hU₃,
    fun z hz => ⟨⟨hsub₁ hz, hsub₂ hz⟩, hsub₃ hz⟩, ?_, ?_⟩
  · rw [contDiffOn_zero] at hg₁ hg₂ hg₃ ⊢
    exact (hg₁.mono fun z hz => hz.1.1).sub
      ((hg₂.mono fun z hz => hz.1.2).mul (hg₃.mono fun z hz => hz.2))
  · intro z hz
    simp only [deltaScalar, heq₁ hz, heq₂ hz, heq₃ hz]

private lemma continuousOn_ofFormFrameCoeff_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {c : PQForm n p q}
    (hc : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ContinuousOn (PQForm.coeff c I J) (chart.W ∩ closure S.Ω)) :
    ContinuousOn (ofFormFrameCoeff chart.L c) (chart.W ∩ closure S.Ω) := by
  rw [← contDiffOn_zero (𝕜 := ℝ),
    show ContDiffOn ℝ 0 (ofFormFrameCoeff chart.L c) (chart.W ∩ closure S.Ω) ↔
      ∀ IJ : FormIdx n p q,
        ContDiffOn ℝ 0 (PQForm.coeff (ofFormFrameCoeff chart.L c) IJ.1 IJ.2)
          (chart.W ∩ closure S.Ω) from contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  rw [contDiffOn_zero]
  have hInv : ∀ (a i : Fin n),
      ContinuousOn (fun z => dualCoframeMatrix chart.L z a i) (chart.W ∩ closure S.Ω) :=
    fun a i => ((chart.adapted.contDiffOn_dualCoframeMatrix a i).mono Set.inter_subset_left).continuousOn
  have hdet1 : ∀ I' : MultiIdx n p,
      ContinuousOn (fun z => ((dualCoframeMatrix chart.L z).submatrix I'.toTuple I.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
    intro I'
    have heq : (fun z => ((dualCoframeMatrix chart.L z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, dualCoframeMatrix chart.L z (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun r _ => hInv _ _)
  have hdet2 : ∀ J' : MultiIdx n q,
      ContinuousOn
        (fun z => (((dualCoframeMatrix chart.L z).map conj).submatrix J'.toTuple J.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
    intro J'
    have heq : (fun z => (((dualCoframeMatrix chart.L z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (dualCoframeMatrix chart.L z (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun r _ =>
        Complex.conjCLE.continuous.comp_continuousOn (hInv _ _))
  have hcoeff : PQForm.coeff (ofFormFrameCoeff chart.L c) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff c I' J' z *
          ((dualCoframeMatrix chart.L z).submatrix I'.toTuple I.toTuple).det *
          (((dualCoframeMatrix chart.L z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hcoeff]
  exact continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun J' _ =>
      ((hc I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma continuousOn_formFrameCoeff_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {u : PQForm n p q}
    (hu : ContinuousOn u (chart.W ∩ closure S.Ω)) :
    ContinuousOn (formFrameCoeff chart.L u) (chart.W ∩ closure S.Ω) := by
  rw [← contDiffOn_zero (𝕜 := ℝ),
    show ContDiffOn ℝ 0 (formFrameCoeff chart.L u) (chart.W ∩ closure S.Ω) ↔
      ∀ IJ : FormIdx n p q,
        ContDiffOn ℝ 0 (PQForm.coeff (formFrameCoeff chart.L u) IJ.1 IJ.2)
          (chart.W ∩ closure S.Ω) from contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  rw [contDiffOn_zero]
  have hLa : ∀ (a i : Fin n),
      ContinuousOn (fun z => chart.L a z i) (chart.W ∩ closure S.Ω) := fun a i =>
    (((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L a) i).mono
      Set.inter_subset_left).continuousOn
  have huIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n q),
      ContinuousOn (PQForm.coeff u I' J') (chart.W ∩ closure S.Ω) := fun I' J' =>
    (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I', J')).comp_continuousOn hu
  have hdet1 : ∀ I' : MultiIdx n p,
      ContinuousOn
        (fun z => ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
    intro I'
    have heq : (fun z => ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, chart.L (I.toTuple r) z (I'.toTuple (σ r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun r _ => hLa _ _)
  have hdet2 : ∀ J' : MultiIdx n q,
      ContinuousOn
        (fun z => (((frameMatrix fun a => chart.L a z).map conj).submatrix J'.toTuple J.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
    intro J'
    have heq : (fun z => (((frameMatrix fun a => chart.L a z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (chart.L (J.toTuple r) z (J'.toTuple (σ r))) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun r _ =>
        Complex.conjCLE.continuous.comp_continuousOn (hLa _ _))
  have hc : PQForm.coeff (formFrameCoeff chart.L u) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z *
          ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det *
          (((frameMatrix fun a => chart.L a z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hc]
  exact continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun J' _ =>
      ((huIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma continuousOn_ofFormFrameCoeff_clm_W {n p q₁ q₂ : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀)
    {M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂)}
    (hM : ContDiffOn ℝ ∞ M chart.W)
    {u : PQForm n p q₁} (hu : ContinuousOn u (chart.W ∩ closure S.Ω)) :
    ContinuousOn (ofFormFrameCoeff chart.L (fun z => M z (formFrameCoeff chart.L u z)))
      (chart.W ∩ closure S.Ω) := by
  have hMc : ContinuousOn (fun z => M z (formFrameCoeff chart.L u z)) (chart.W ∩ closure S.Ω) :=
    (hM.continuousOn.mono Set.inter_subset_left).clm_apply (continuousOn_formFrameCoeff_W S chart hu)
  refine continuousOn_ofFormFrameCoeff_W S chart fun I J => ?_
  exact (PiLp.continuous_apply 2 (fun _ : FormIdx n p q₂ => ℂ) (I, J)).comp_continuousOn hMc

private lemma continuousOn_frameOpA_W {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {v : PQForm n p r}
    (hv : FormCkUpToBoundary 1 S.Ω chart.W v) :
    ContinuousOn ((frameOps S chart p r).A v) (chart.W ∩ closure S.Ω) := by
  have hv_fc : FormCkUpToBoundary 1 S.Ω chart.W (formFrameCoeff chart.L v) :=
    (formCkUpToBoundary_iff 1 S.Ω chart.W _).mpr
      (ckUpToBoundary_formFrameCoeff (by simp) chart.isOpen_W chart.adapted.smooth_L
        ((formCkUpToBoundary_iff 1 S.Ω chart.W v).mp hv))
  refine continuousOn_ofFormFrameCoeff_W S chart fun I J => ?_
  have hsum : PQForm.coeff (frameOpACoeff S chart.L v) I J =
      fun z => ∑ j : Fin n,
        if hj : j ∈ J.1 then
          koszulSign p * wedgeSign J.1 j *
            vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I (MultiIdx.erase J j hj)) z
        else 0 := by
    funext z
    have h1 : ∀ s : Finset (Fin n),
        FormFiber.coeff (∑ j ∈ s, createBarCoeff j
          (applyFormFrameCoeff S chart.L (CVField.ofBar (chart.L j)) v z)) I J =
          ∑ j ∈ s, FormFiber.coeff (createBarCoeff j
            (applyFormFrameCoeff S chart.L (CVField.ofBar (chart.L j)) v z)) I J := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
    change FormFiber.coeff (frameOpACoeff S chart.L v z) I J = _
    rw [frameOpACoeff, h1 Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.1
    · rw [createBarCoeff_coeff_of_mem j _ I hj]
      simp only [hj, ↓reduceDIte]
      congr 1
      change cvfieldApplyClosure S.Ω (CVField.ofBar (chart.L j))
        (formFrameCoeffIJ chart.L v I (MultiIdx.erase J j hj)) z = _
      rw [cvfieldApplyClosure_ofBar]
    · rw [createBarCoeff_coeff_of_notMem j _ I hj]
      simp only [hj, ↓reduceDIte]
  rw [hsum]
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  by_cases hj : j ∈ J.1
  · simp only [hj, ↓reduceDIte]
    exact continuousOn_const.mul
      (ckUpToBoundary_zero_vfieldApplyBarClosure S chart.isOpen_W (chart.adapted.smooth_L j)
        (hv_fc I (MultiIdx.erase J j hj))).continuousOn
  · simp only [hj, ↓reduceDIte]
    exact continuousOn_const

private lemma continuousOn_frameOpB_W {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (hφ : CkUpToBoundary 1 S.Ω chart.W φ)
    {u : PQForm n p (r + 1)} (hu : FormCkUpToBoundary 1 S.Ω chart.W u) :
    ContinuousOn (frameOpB S chart.L φ u) (chart.W ∩ closure S.Ω) := by
  refine continuousOn_ofFormFrameCoeff_W S chart fun I K => ?_
  have hfn : PQForm.coeff (frameOpBCoeff S chart.L φ u) I K =
      fun z => -koszulSign p * ∑ j : Fin n,
        deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) z := by
    funext z
    have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → FormFiber n p r),
        FormFiber.coeff (∑ j ∈ s, F j) I K = ∑ j ∈ s, FormFiber.coeff (F j) I K := by
      intro s F
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
    change FormFiber.coeff (frameOpBCoeff S chart.L φ u z) I K = _
    simp only [frameOpBCoeff, FormFiber.coeff_neg, hsum Finset.univ, annihilateBarCoeff,
      FormFiber.coeff_ofCoeff, prependBar_deltaFormCoeff, ← Finset.mul_sum, neg_mul]
  rw [hfn]
  refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ => ?_)
  exact (ckUpToBoundary_zero_deltaScalar S chart hφ j
    (ckUpToBoundary_formFrameCoeffPrependBar S chart hu I j K)).continuousOn

private lemma continuousOn_fiberInner_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {u v : PQForm n p q}
    (hu : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hv : ContinuousOn v (chart.W ∩ closure S.Ω)) :
    ContinuousOn (fun z => S.fiberInner z (u z) (v z)) (chart.W ∩ closure S.Ω) := by
  unfold Setting.fiberInner fiberMetricInner
  refine continuousOn_finsetSum Finset.univ fun I _ =>
    continuousOn_finsetSum Finset.univ fun I' _ =>
    continuousOn_finsetSum Finset.univ fun J _ =>
    continuousOn_finsetSum Finset.univ fun J' _ => ?_
  have hsub : chart.W ∩ closure S.Ω ⊆ S.Nhd := Set.inter_subset_right.trans S.closure_sub
  have hdet1 : ContinuousOn
      (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
      (chart.W ∩ closure S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (S.G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun a _ =>
        ((S.contDiffOn_inv_G _ _).mono hsub).continuousOn)
  have hdet2 : ContinuousOn
      (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
      (chart.W ∩ closure S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (S.G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun b _ =>
        ((S.contDiffOn_inv_G _ _).mono hsub).continuousOn)
  have huIJ : ContinuousOn (PQForm.coeff u I J) (chart.W ∩ closure S.Ω) :=
    (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I, J)).comp_continuousOn hu
  have hvIJ : ContinuousOn (fun z => conj (PQForm.coeff v I' J' z)) (chart.W ∩ closure S.Ω) :=
    Complex.conjCLE.continuous.comp_continuousOn
      ((PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I', J')).comp_continuousOn hv)
  exact ((hdet1.mul hdet2).mul huIJ).mul hvIJ

private lemma supportInClosure_norm_cplx {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (Cn n)) (f : Cn n → E) :
    supportInClosure Ω (fun z => (‖f z‖ : ℂ)) = supportInClosure Ω f := by
  unfold supportInClosure
  congr 1
  ext z
  simp [Complex.ofReal_eq_zero, norm_eq_zero]

private lemma integrableOn_weightedInner_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {u v : PQForm n p q}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hu : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hv : ContinuousOn v (chart.W ∩ closure S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V u ∨ SupportedInClosure S.Ω chart.V v) :
    MeasureTheory.IntegrableOn
      (fun z => S.fiberInner z (u z) (v z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hexp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) (chart.W ∩ closure S.Ω) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)
  have hcontW : ContinuousOn
      (fun z => S.fiberInner z (u z) (v z) * (Real.exp (-φ z) : ℂ)) (chart.W ∩ closure S.Ω) :=
    (continuousOn_fiberInner_W S chart hu hv).mul hexp
  rcases hsupp with hsu | hsv
  · refine continuousOn_closure_of_continuousOn_W S chart
      (P := fun z => (‖u z‖ : ℂ))
      (by rwa [SupportedInClosure, supportInClosure_norm_cplx])
      (fun z _ h0 => by
        have hu0 : u z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
        simp [Setting.fiberInner, hu0])
      hcontW
  · refine continuousOn_closure_of_continuousOn_W S chart
      (P := fun z => (‖v z‖ : ℂ))
      (by rwa [SupportedInClosure, supportInClosure_norm_cplx])
      (fun z _ h0 => by
        have hv0 : v z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
        simp [Setting.fiberInner, hv0])
      hcontW

private lemma weightedInner_add_left_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (u₁ u₂ v : PQForm n p q)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hu₁ : ContinuousOn u₁ (chart.W ∩ closure S.Ω))
    (hu₂ : ContinuousOn u₂ (chart.W ∩ closure S.Ω))
    (hv : ContinuousOn v (chart.W ∩ closure S.Ω))
    (hsupp₁ : SupportedInClosure S.Ω chart.V u₁ ∨ SupportedInClosure S.Ω chart.V v)
    (hsupp₂ : SupportedInClosure S.Ω chart.V u₂ ∨ SupportedInClosure S.Ω chart.V v) :
    S.weightedInner φ (u₁ + u₂) v = S.weightedInner φ u₁ v + S.weightedInner φ u₂ v := by
  unfold Setting.weightedInner
  have hfn : (fun z => S.fiberInner z ((u₁ + u₂) z) (v z) * (Real.exp (-φ z) : ℂ)) =
      (fun z => S.fiberInner z (u₁ z) (v z) * (Real.exp (-φ z) : ℂ)) +
        (fun z => S.fiberInner z (u₂ z) (v z) * (Real.exp (-φ z) : ℂ)) := by
    funext z
    simp only [Pi.add_apply, Setting.fiberInner, fiberMetricInner_add_left]
    ring
  rw [hfn]
  exact MeasureTheory.integral_add
    (integrableOn_weightedInner_W S chart hφ hu₁ hv hsupp₁)
    (integrableOn_weightedInner_W S chart hφ hu₂ hv hsupp₂)

private lemma weightedInner_add_right_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (u v₁ v₂ : PQForm n p q)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hu : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hv₁ : ContinuousOn v₁ (chart.W ∩ closure S.Ω))
    (hv₂ : ContinuousOn v₂ (chart.W ∩ closure S.Ω))
    (hsupp₁ : SupportedInClosure S.Ω chart.V u ∨ SupportedInClosure S.Ω chart.V v₁)
    (hsupp₂ : SupportedInClosure S.Ω chart.V u ∨ SupportedInClosure S.Ω chart.V v₂) :
    S.weightedInner φ u (v₁ + v₂) = S.weightedInner φ u v₁ + S.weightedInner φ u v₂ := by
  unfold Setting.weightedInner
  have hfn : (fun z => S.fiberInner z (u z) ((v₁ + v₂) z) * (Real.exp (-φ z) : ℂ)) =
      (fun z => S.fiberInner z (u z) (v₁ z) * (Real.exp (-φ z) : ℂ)) +
        (fun z => S.fiberInner z (u z) (v₂ z) * (Real.exp (-φ z) : ℂ)) := by
    funext z
    simp only [Pi.add_apply, Setting.fiberInner, fiberMetricInner_add_right]
    ring
  rw [hfn]
  exact MeasureTheory.integral_add
    (integrableOn_weightedInner_W S chart hφ hu hv₁ hsupp₁)
    (integrableOn_weightedInner_W S chart hφ hu hv₂ hsupp₂)

private lemma integrableOn_scalarWeighted_cont_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {f h : Cn n → ℂ}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hf : ContinuousOn f (chart.W ∩ closure S.Ω))
    (hh : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V f ∨ SupportedInClosure S.Ω chart.V h) :
    MeasureTheory.IntegrableOn
      (fun z => f z * conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hexp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) (chart.W ∩ closure S.Ω) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)
  have hconj : ContinuousOn (fun z => conj (h z)) (chart.W ∩ closure S.Ω) :=
    Complex.conjCLE.continuous.comp_continuousOn hh
  have hcontW := (hf.mul hconj).mul hexp
  have hsupp_prod : SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z)) := by
    rcases hsupp with hsf | hsh
    · exact SupportedInClosure.mul_conj_of_left hsf h
    · exact SupportedInClosure.mul_conj_of_right f hsh
  exact continuousOn_closure_of_continuousOn_W S chart hsupp_prod
    (fun z _ h0 => by rw [h0, zero_mul]) hcontW

private lemma weightedInner_eq_sum_scalarWeightedInner {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (u v : PQForm n p q)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hu : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hv : ContinuousOn v (chart.W ∩ closure S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V u ∨ SupportedInClosure S.Ω chart.V v) :
    S.weightedInner φ u v =
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n q,
        S.scalarWeightedInner φ (formFrameCoeffIJ chart.L u I K)
          (formFrameCoeffIJ chart.L v I K) := by
  have hu_fc := continuousOn_formFrameCoeff_W S chart hu
  have hv_fc := continuousOn_formFrameCoeff_W S chart hv
  have hint : ∀ (I : MultiIdx n p) (K : MultiIdx n q),
      MeasureTheory.IntegrableOn
        (fun z => formFrameCoeffIJ chart.L u I K z *
          conj (formFrameCoeffIJ chart.L v I K z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
    intro I K
    have hc1 : ContinuousOn (formFrameCoeffIJ chart.L u I K) (chart.W ∩ closure S.Ω) :=
      (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I, K)).comp_continuousOn hu_fc
    have hc2 : ContinuousOn (formFrameCoeffIJ chart.L v I K) (chart.W ∩ closure S.Ω) :=
      (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I, K)).comp_continuousOn hv_fc
    have hsp : SupportedInClosure S.Ω chart.V (formFrameCoeffIJ chart.L u I K) ∨
        SupportedInClosure S.Ω chart.V (formFrameCoeffIJ chart.L v I K) := by
      rcases hsupp with hsu | hsv
      · exact Or.inl ((supportInClosure_formFrameCoeffIJ_subset chart.L u I K S.Ω).trans hsu)
      · exact Or.inr ((supportInClosure_formFrameCoeffIJ_subset chart.L v I K S.Ω).trans hsv)
    exact integrableOn_scalarWeighted_cont_W S chart hφ hc1 hc2 hsp
  have hsum_int : ∀ I : MultiIdx n p,
      (∑ K : MultiIdx n q,
        S.scalarWeightedInner φ (formFrameCoeffIJ chart.L u I K)
          (formFrameCoeffIJ chart.L v I K)) =
        ∫ z in S.Ω, (∑ K : MultiIdx n q,
          formFrameCoeffIJ chart.L u I K z *
            conj (formFrameCoeffIJ chart.L v I K z) * (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
    intro I
    unfold Setting.scalarWeightedInner
    exact (MeasureTheory.integral_finsetSum Finset.univ fun K _ => hint I K).symm
  simp_rw [hsum_int]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
    MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hint I K]
  unfold Setting.weightedInner
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  by_cases hzW : z ∈ chart.W
  · have horth := chart.adapted.orthonormal z hzW
    unfold Setting.fiberInner
    rw [fiberMetricInner_eq_orthoInner_frameCoeff horth]
    change orthoInner (formFrameCoeff chart.L u z) (formFrameCoeff chart.L v z) *
        (Real.exp (-φ z) : ℂ) = _
    unfold orthoInner
    simp only [Finset.sum_mul]
    rfl
  · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
    have hcl : z ∈ closure S.Ω := subset_closure hz
    rcases hsupp with hsu | hsv
    · have hu0 : u z = 0 := hsu.eq_zero_outside hcl hzV
      have hfc0 : ∀ I K, formFrameCoeffIJ chart.L u I K z = 0 := fun I K => by
        simp [formFrameCoeffIJ, formFrameCoeff, hu0, frameCoeff_zero]
      simp [Setting.fiberInner, hu0, hfc0]
    · have hv0 : v z = 0 := hsv.eq_zero_outside hcl hzV
      have hfc0 : ∀ I K, formFrameCoeffIJ chart.L v I K z = 0 := fun I K => by
        simp [formFrameCoeffIJ, formFrameCoeff, hv0, frameCoeff_zero]
      simp [Setting.fiberInner, hv0, hfc0]

private lemma integrableOn_boundarySlice_of_continuousOn_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {F : Cn n → ℂ}
    (hF : ContinuousOn F (chart.W ∩ frontier S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V F) :
    MeasureTheory.IntegrableOn
      (fun x => F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ))
      (chartBoundarySlice chart) := by
  let K₀ : Set (TangentialSpace (2 * n - 1)) :=
    {x | (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V}
  have hK₀_closed : IsClosed K₀ :=
    chart.isCompact_image_clV.isClosed.preimage (continuous_id.prodMk continuous_const)
  have hK₀_sub_fst : K₀ ⊆ Prod.fst '' (chart.Φ '' closure chart.V) := fun x hx =>
    ⟨(x, 0), hx, rfl⟩
  have hK₀_compact : IsCompact K₀ :=
    (chart.isCompact_image_clV.image continuous_fst).of_isClosed_subset hK₀_closed hK₀_sub_fst
  have hK₀_sub_slice : K₀ ⊆ chartBoundarySlice chart := fun x hx =>
    Set.image_mono chart.clV_sub_W hx
  have hcont_K₀ : ContinuousOn
      (fun x => F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ)) K₀ := by
    have hΦinv_cont : ContinuousOn (fun x : TangentialSpace (2 * n - 1) => chart.Φinv (x, 0)) K₀ :=
      chart.smooth_Φinv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => hK₀_sub_slice hx
    have hmaps : Set.MapsTo (fun x : TangentialSpace (2 * n - 1) => chart.Φinv (x, 0)) K₀
        (chart.W ∩ frontier S.Ω) := fun x hx =>
      Φinv_mem_W_inter_frontier_of_mem_slice chart (hK₀_sub_slice hx)
    have hkappa_cont : ContinuousOn
        (fun x : TangentialSpace (2 * n - 1) => (kappaChart S chart (x, 0) : ℂ)) K₀ :=
      Complex.continuous_ofReal.comp_continuousOn
        ((contDiffOn_kappaChart S chart).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx => hK₀_sub_slice hx)
    exact (hF.comp hΦinv_cont hmaps).mul hkappa_cont
  have hint_K₀ : MeasureTheory.IntegrableOn
      (fun x => F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ)) K₀ :=
    hcont_K₀.integrableOn_compact hK₀_compact
  refine hint_K₀.of_ae_sdiff_eq_zero (isOpen_chartBoundarySlice chart).nullMeasurableSet ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hx_slice : x ∈ chartBoundarySlice chart := hx.1
  have hx_notK₀ : x ∉ K₀ := hx.2
  have hmem := Φinv_mem_W_inter_frontier_of_mem_slice chart hx_slice
  have hnotV : chart.Φinv (x, 0) ∉ chart.V := by
    intro hV
    apply hx_notK₀
    change (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V
    rw [← chart.right_inv hx_slice]
    exact Set.mem_image_of_mem chart.Φ (subset_closure hV)
  have hF0 : F (chart.Φinv (x, 0)) = 0 :=
    hsupp.eq_zero_outside (frontier_subset_closure hmem.2) hnotV
  simp [hF0]

private lemma boundaryIntegral_finset_sum {n : ℕ} {α : Type*} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (s : Finset α) (F : α → Cn n → ℂ)
    (hF : ∀ a ∈ s, ContinuousOn (F a) (chart.W ∩ frontier S.Ω))
    (hsupp : ∀ a ∈ s, SupportedInClosure S.Ω chart.V (F a)) :
    (∑ a ∈ s, boundaryIntegral S chart (F a)) =
      boundaryIntegral S chart (fun z => ∑ a ∈ s, F a z) := by
  unfold boundaryIntegral
  have hint : ∀ a ∈ s, MeasureTheory.IntegrableOn
      (fun x => F a (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ))
      (chartBoundarySlice chart) := fun a ha =>
    integrableOn_boundarySlice_of_continuousOn_W S chart (hF a ha) (hsupp a ha)
  rw [← MeasureTheory.integral_finsetSum s hint]
  refine MeasureTheory.setIntegral_congr_fun (isOpen_chartBoundarySlice chart).measurableSet
    fun x _ => ?_
  rw [Finset.sum_mul]

/-- [pde:lem:green] Weighted Green's formula `(u, ∂̄ v)_φ = (B_φ u + S_0 u, v)_φ + (-1)^p ∫_{bΩ} ν_r ∑' u_{I,nK} conj(v_{I,K}) e^{-φ} dσ` and weight-difference identity `‖(B_φ - B_0) u‖_φ^2 = G_φ(u)`. -/
theorem greenFrame {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q) :
    let ops := frameOps S chart p q
    (∃ S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)),
      ContDiffOn ℝ ∞ S₀ chart.W ∧
      ∀ (φ : Cn n → ℝ) (u : PQForm n p q) (v : PQForm n p (q - 1)),
        CkUpToBoundary 1 S.Ω chart.W φ →
        FormCkUpToBoundary 1 S.Ω chart.W u →
        FormCkUpToBoundary 1 S.Ω chart.W v →
        (SupportedInClosure S.Ω chart.V u ∨ SupportedInClosure S.Ω chart.V v) →
          S.weightedInner φ u (dbarPred S v) =
            S.weightedInner φ
                (ops.B φ u +
                  ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))) v +
              koszulSign p *
                ops.bdryIntegral (fun z =>
                  (nu_r S chart.L z : ℂ) *
                    (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                      formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                        conj (formFrameCoeffIJ chart.L v I K z)) *
                    (Real.exp (-φ z) : ℂ))) ∧
    (∀ (φ : Cn n → ℝ) (u : PQForm n p q),
      CkUpToBoundary 1 S.Ω chart.W φ →
      FormCkUpToBoundary 1 S.Ω chart.W u →
        (∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)), ∀ z ∈ chart.W,
          formFrameCoeffIJ chart.L (ops.B φ u - ops.B 0 u) I K z =
            koszulSign p *
              ∑ j : Fin n,
                vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
                  formFrameCoeffPrependBar chart.L u I j K z) ∧
        (SupportedInClosure S.Ω chart.V u →
          S.weightedNormSq φ (ops.B φ u - ops.B 0 u) =
            ∫ z in S.Ω,
              (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                ‖∑ j : Fin n,
                  vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
                    formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) *
                Real.exp (-φ z) ∂S.dVg)) := by
  rcases q with _ | r
  · exact absurd hst.hq_pos (by omega)
  intro ops
  obtain ⟨T₀, hT₀_sm, hT₀_eq⟩ := dbarFrame S chart hst.hp_le (Nat.le_of_succ_le hst.hq_le)
  let D : Cn n → (FormFiber n p (r + 1) →L[ℂ] FormFiber n p (r + 1 - 1)) := divAdjointCLM S chart
  let T₀_adj : Cn n → (FormFiber n p (r + 1) →L[ℂ] FormFiber n p (r + 1 - 1)) :=
    fun z => (T₀ z).adjoint
  let S₀ : Cn n → (FormFiber n p (r + 1) →L[ℂ] FormFiber n p (r + 1 - 1)) :=
    fun z => D z + T₀_adj z
  have hD_sm : ContDiffOn ℝ ∞ D chart.W := contDiffOn_divAdjointCLM S chart
  have hT₀_adj_sm : ContDiffOn ℝ ∞ T₀_adj chart.W :=
    (adjCLM (n := n) (p := p) (r := r)).contDiff.comp_contDiffOn hT₀_sm
  refine ⟨⟨S₀, hD_sm.add hT₀_adj_sm, ?_⟩, ?_⟩
  · intro φ u v hφ hu hv hsupp
    have hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω) := hφ.continuousOn
    have hu_cont : ContinuousOn u (chart.W ∩ closure S.Ω) :=
      ((formCkUpToBoundary_iff 1 S.Ω chart.W u).mp hu).continuousOn
    have hv_cont : ContinuousOn v (chart.W ∩ closure S.Ω) :=
      ((formCkUpToBoundary_iff 1 S.Ω chart.W v).mp hv).continuousOn
    have hv_ck : FormCkUpToBoundary 1 S.Ω chart.W (formFrameCoeff chart.L v) :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W _).mpr
        (ckUpToBoundary_formFrameCoeff (by simp) chart.isOpen_W chart.adapted.smooth_L
          ((formCkUpToBoundary_iff 1 S.Ω chart.W v).mp hv))
    let T₀_form : PQForm n p (r + 1) :=
      ofFormFrameCoeff chart.L (fun z => T₀ z (formFrameCoeff chart.L v z))
    let T₀_adj_form : PQForm n p (r + 1 - 1) :=
      ofFormFrameCoeff chart.L (fun z => T₀_adj z (formFrameCoeff chart.L u z))
    let D_form : PQForm n p (r + 1 - 1) :=
      ofFormFrameCoeff chart.L (fun z => D z (formFrameCoeff chart.L u z))
    have hAv_cont : ContinuousOn ((frameOps S chart p r).A v) (chart.W ∩ closure S.Ω) :=
      continuousOn_frameOpA_W S chart hv
    have hT₀_cont : ContinuousOn T₀_form (chart.W ∩ closure S.Ω) :=
      continuousOn_ofFormFrameCoeff_clm_W S chart hT₀_sm hv_cont
    have hT₀_adj_cont : ContinuousOn T₀_adj_form (chart.W ∩ closure S.Ω) :=
      continuousOn_ofFormFrameCoeff_clm_W S chart hT₀_adj_sm hu_cont
    have hD_cont : ContinuousOn D_form (chart.W ∩ closure S.Ω) :=
      continuousOn_ofFormFrameCoeff_clm_W S chart hD_sm hu_cont
    have hB_cont : ContinuousOn (ops.B φ u) (chart.W ∩ closure S.Ω) :=
      continuousOn_frameOpB_W S chart φ hφ hu
    have hAv_supp : SupportedInClosure S.Ω chart.V u ∨
        SupportedInClosure S.Ω chart.V ((frameOps S chart p r).A v) := by
      rcases hsupp with hsu | hsv
      · exact Or.inl hsu
      · exact Or.inr ((supportInClosure_frameOpA_subset S chart.L v).trans hsv)
    have hT₀_supp : SupportedInClosure S.Ω chart.V u ∨
        SupportedInClosure S.Ω chart.V T₀_form := by
      rcases hsupp with hsu | hsv
      · exact Or.inl hsu
      · exact Or.inr (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀ hsv)
    have hT₀_adj_supp : SupportedInClosure S.Ω chart.V T₀_adj_form ∨
        SupportedInClosure S.Ω chart.V v := by
      rcases hsupp with hsu | hsv
      · exact Or.inl (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀_adj hsu)
      · exact Or.inr hsv
    have hD_supp : SupportedInClosure S.Ω chart.V D_form ∨
        SupportedInClosure S.Ω chart.V v := by
      rcases hsupp with hsu | hsv
      · exact Or.inl (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V D hsu)
      · exact Or.inr hsv
    have hB_supp : SupportedInClosure S.Ω chart.V (ops.B φ u) ∨
        SupportedInClosure S.Ω chart.V v := by
      rcases hsupp with hsu | hsv
      · exact Or.inl ((supportInClosure_frameOpB_subset S chart.L φ u).trans hsu)
      · exact Or.inr hsv
    have step1 : S.weightedInner φ u (dbar S v) =
        S.weightedInner φ u ((frameOps S chart p r).A v) +
          S.weightedInner φ T₀_adj_form v := by
      have heq_dbar : S.weightedInner φ u (dbar S v) =
          S.weightedInner φ u ((frameOps S chart p r).A v + T₀_form) := by
        unfold Setting.weightedInner
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzW : z ∈ chart.W
        · rw [hT₀_eq v hv ⟨hzW, subset_closure hz⟩]
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hz
          rcases hsupp with hsu | hsv
          · have hu0 : u z = 0 := hsu.eq_zero_outside hcl hzV
            simp [Setting.fiberInner, hu0]
          · have hdb0 : dbar S v z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_dbar_subset S v).trans hsv) hcl hzV
            have hA0 : ((frameOps S chart p r).A v) z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_frameOpA_subset S chart.L v).trans hsv) hcl hzV
            have hT0 : T₀_form z = 0 :=
              (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀ hsv).eq_zero_outside
                hcl hzV
            have hsum0 : ((frameOps S chart p r).A v + T₀_form) z = 0 := by
              rw [Pi.add_apply, hA0, hT0, add_zero]
            simp only [Setting.fiberInner, hdb0, hsum0, fiberMetricInner_zero_right]
      have hsplit : S.weightedInner φ u ((frameOps S chart p r).A v + T₀_form) =
          S.weightedInner φ u ((frameOps S chart p r).A v) + S.weightedInner φ u T₀_form :=
        weightedInner_add_right_W S chart φ u _ T₀_form hφ_cont hu_cont hAv_cont hT₀_cont
          hAv_supp hT₀_supp
      have hadj : S.weightedInner φ u T₀_form = S.weightedInner φ T₀_adj_form v := by
        unfold Setting.weightedInner
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzW : z ∈ chart.W
        · rw [fiberInner_adjoint_eq S chart T₀ u v hzW]
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hz
          rcases hsupp with hsu | hsv
          · have hu0 : u z = 0 := hsu.eq_zero_outside hcl hzV
            have hTa0 : T₀_adj_form z = 0 :=
              (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀_adj hsu).eq_zero_outside
                hcl hzV
            simp [Setting.fiberInner, hu0, hTa0]
          · have hv0 : v z = 0 := hsv.eq_zero_outside hcl hzV
            have hT0 : T₀_form z = 0 :=
              (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀ hsv).eq_zero_outside
                hcl hzV
            simp [Setting.fiberInner, hv0, hT0]
      rw [heq_dbar, hsplit, hadj]
    have step2 : S.weightedInner φ u ((frameOps S chart p r).A v) =
        koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          S.scalarWeightedInner φ (formFrameCoeffPrependBar chart.L u I j K)
            (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K)) := by
      have hint_term : ∀ (j : Fin n) (I : MultiIdx n p) (K : MultiIdx n r),
          MeasureTheory.IntegrableOn
            (fun z => formFrameCoeffPrependBar chart.L u I j K z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K) z) *
              (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
        intro j I K
        refine integrableOn_scalarWeighted_of_ckUpToBoundary S chart (hφ.of_le (by simp))
          ((ckUpToBoundary_formFrameCoeffPrependBar S chart hu I j K).of_le (by simp))
          (ckUpToBoundary_zero_vfieldApplyBarClosure S chart.isOpen_W (chart.adapted.smooth_L j)
            (hv_ck I K)) ?_
        rcases hsupp with hsu | hsv
        · exact SupportedInClosure.mul_conj_of_left
            (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I j K) _
        · exact SupportedInClosure.mul_conj_of_right _
            ((supportInClosure_vfieldApplyBarClosure_subset S (chart.L j) _).trans
              ((supportInClosure_formFrameCoeffIJ_subset chart.L v I K S.Ω).trans hsv))
      have hsumK : ∀ (j : Fin n) (I : MultiIdx n p),
          (∑ K : MultiIdx n r,
            S.scalarWeightedInner φ (formFrameCoeffPrependBar chart.L u I j K)
              (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K))) =
            ∫ z in S.Ω, (∑ K : MultiIdx n r,
              formFrameCoeffPrependBar chart.L u I j K z *
                conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K) z) *
                (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
        intro j I
        unfold Setting.scalarWeightedInner
        exact (MeasureTheory.integral_finsetSum Finset.univ fun K _ => hint_term j I K).symm
      have hsumIK : ∀ j : Fin n,
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
            S.scalarWeightedInner φ (formFrameCoeffPrependBar chart.L u I j K)
              (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K))) =
            ∫ z in S.Ω, (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
              formFrameCoeffPrependBar chart.L u I j K z *
                conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K) z) *
                (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
        intro j
        simp_rw [hsumK j]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hint_term j I K).symm
      simp_rw [hsumIK]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun I _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hint_term j I K,
        ← MeasureTheory.integral_const_mul]
      unfold Setting.weightedInner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      by_cases hzW : z ∈ chart.W
      · change S.fiberInner z (u z) (frameOpA S chart.L v z) * (Real.exp (-φ z) : ℂ) = _
        rw [fiberInner_frameOpA_right chart.adapted u v hzW]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ =>
          Finset.sum_congr rfl fun K _ => by ring
      · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
        have hcl : z ∈ closure S.Ω := subset_closure hz
        rcases hsupp with hsu | hsv
        · have hu0 : u z = 0 := hsu.eq_zero_outside hcl hzV
          have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := fun I j K => by
            by_cases hj : j ∈ K.1
            · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
                frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
            · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
                frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
          simp [Setting.fiberInner, hu0, hp0]
        · have hAv0 : frameOpA S chart.L v z = 0 :=
            SupportedInClosure.eq_zero_outside
              ((supportInClosure_frameOpA_subset S chart.L v).trans hsv) hcl hzV
          have hLb0 : ∀ j I K,
              vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K) z = 0 :=
            fun j I K =>
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_vfieldApplyBarClosure_subset S (chart.L j) _).trans
                  ((supportInClosure_formFrameCoeffIJ_subset chart.L v I K S.Ω).trans hsv))
                hcl hzV
          change S.fiberInner z (u z) (frameOpA S chart.L v z) * (Real.exp (-φ z) : ℂ) = _
          simp [Setting.fiberInner, hAv0, hLb0]
    have step3 : ∀ (j : Fin n) (I : MultiIdx n p) (K : MultiIdx n r),
        S.scalarWeightedInner φ (formFrameCoeffPrependBar chart.L u I j K)
            (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L v I K)) =
          -(S.scalarWeightedInner φ
              (deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K))
              (formFrameCoeffIJ chart.L v I K)) -
            S.scalarWeightedInner φ
              (fun z => divFrame S chart j z * formFrameCoeffPrependBar chart.L u I j K z)
              (formFrameCoeffIJ chart.L v I K) +
            if j = S.normalIdx then
              boundaryIntegral S chart (fun z =>
                (nu_r S chart.L z : ℂ) *
                  formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                  conj (formFrameCoeffIJ chart.L v I K z) *
                  (Real.exp (-φ z) : ℂ))
            else 0 := by
      intro j I K
      let f : Cn n → ℂ := formFrameCoeffPrependBar chart.L u I j K
      let h : Cn n → ℂ := formFrameCoeffIJ chart.L v I K
      have hf_ck : CkUpToBoundary 1 S.Ω chart.W f :=
        ckUpToBoundary_formFrameCoeffPrependBar S chart hu I j K
      have hh_ck : CkUpToBoundary 1 S.Ω chart.W h := hv_ck I K
      have hfh_supp : SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z)) := by
        rcases hsupp with hsupp_u | hsupp_v
        · exact SupportedInClosure.mul_conj_of_left
            (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsupp_u I j K) h
        · exact SupportedInClosure.mul_conj_of_right f
            ((supportInClosure_formFrameCoeffIJ_subset chart.L v I K S.Ω).trans hsupp_v)
      obtain ⟨_, hibp2, hibp_van⟩ := (ibpChart S chart).2 φ f h hφ hf_ck hh_ck hfh_supp j
      have hlin : S.scalarWeightedInner φ f (vfieldApplyBarClosure S.Ω (chart.L j) h) =
          -(S.scalarWeightedInner φ (deltaScalar S chart.L φ j f) h) -
            S.scalarWeightedInner φ (fun z => divFrame S chart j z * f z) h +
            boundaryIntegral S chart (fun z =>
              (chart.L j).apply (cplx S.r) z * f z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
        linear_combination hibp2
      rw [hlin]
      congr 1
      by_cases hj : j = S.normalIdx
      · subst hj
        simp only [↓reduceIte]
        refine boundaryIntegral_congr_frontier S chart fun z hz => ?_
        rw [chart.adapted.apply_normal_eq_nu_r hz.1]
      · simp only [hj, ↓reduceIte]
        exact (hibp_van hj).2
    have step4 : S.weightedInner φ u ((frameOps S chart p r).A v) =
        S.weightedInner φ (ops.B φ u) v + S.weightedInner φ D_form v +
          koszulSign p *
            ops.bdryIntegral (fun z =>
              (nu_r S chart.L z : ℂ) *
                (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
                  formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                    conj (formFrameCoeffIJ chart.L v I K z)) *
                (Real.exp (-φ z) : ℂ)) := by
      let δ_inner : Fin n → MultiIdx n p → MultiIdx n r → ℂ := fun j I K =>
        S.scalarWeightedInner φ
          (deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K))
          (formFrameCoeffIJ chart.L (v : PQForm n p r) I K)
      let d_inner : Fin n → MultiIdx n p → MultiIdx n r → ℂ := fun j I K =>
        S.scalarWeightedInner φ
          (fun z => divFrame S chart j z * formFrameCoeffPrependBar chart.L u I j K z)
          (formFrameCoeffIJ chart.L (v : PQForm n p r) I K)
      let B_fn : MultiIdx n p → MultiIdx n r → Cn n → ℂ := fun I K z =>
        (nu_r S chart.L z : ℂ) *
          formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
          conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
          (Real.exp (-φ z) : ℂ)
      have hsub_sum : S.weightedInner φ u ((frameOps S chart p r).A v) =
          (-koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, δ_inner j I K) +
            (-koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, d_inner j I K) +
            koszulSign p * ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
              boundaryIntegral S chart (B_fn I K) := by
        rw [step2]
        simp_rw [step3]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have hbdry_collapse : (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
            if j = S.normalIdx then boundaryIntegral S chart (B_fn I K) else 0) =
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, boundaryIntegral S chart (B_fn I K) := by
          rw [Finset.sum_eq_single S.normalIdx]
          · simp
          · intro j _ hj
            simp [hj]
          · simp
        rw [hbdry_collapse]
        ring
      have hB_eq_sum : S.weightedInner φ (ops.B φ u : PQForm n p r) (v : PQForm n p r) =
          -koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, δ_inner j I K := by
        rw [weightedInner_eq_sum_scalarWeightedInner S chart φ (ops.B φ u : PQForm n p r)
          (v : PQForm n p r) hφ_cont hB_cont hv_cont hB_supp]
        have hswap : (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, δ_inner j I K) =
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, δ_inner j I K := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        have hint_δ : ∀ j : Fin n, MeasureTheory.IntegrableOn
            (fun z => deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) z *
              conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
              (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
          intro j
          refine integrableOn_scalarWeighted_of_ckUpToBoundary S chart (hφ.of_le (by simp))
            (ckUpToBoundary_zero_deltaScalar S chart hφ j
              (ckUpToBoundary_formFrameCoeffPrependBar S chart hu I j K))
            ((hv_ck I K).of_le (by simp)) ?_
          rcases hsupp with hsu | hsv
          · exact SupportedInClosure.mul_conj_of_left
              ((supportInClosure_deltaScalar_subset S chart.L φ j _).trans
                (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I j K)) _
          · exact SupportedInClosure.mul_conj_of_right _
              ((supportInClosure_formFrameCoeffIJ_subset chart.L (v : PQForm n p r) I K S.Ω).trans hsv)
        have hsum_δ : (∑ j : Fin n, δ_inner j I K) =
            ∫ z in S.Ω, (∑ j : Fin n,
              deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) z *
                conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
                (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
          unfold δ_inner Setting.scalarWeightedInner
          exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_δ j).symm
        rw [hsum_δ, ← MeasureTheory.integral_const_mul]
        unfold Setting.scalarWeightedInner
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzW : z ∈ chart.W
        · change formFrameCoeffIJ chart.L (frameOpB S chart.L φ u) I K z *
              conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
              (Real.exp (-φ z) : ℂ) = _
          rw [formFrameCoeffIJ_frameOpB chart.adapted φ u I K hzW]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hz
          rcases hsupp with hsu | hsv
          · have hB0 : formFrameCoeffIJ chart.L (ops.B φ u : PQForm n p r) I K z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_formFrameCoeffIJ_subset chart.L (ops.B φ u : PQForm n p r) I K S.Ω).trans
                  ((supportInClosure_frameOpB_subset S chart.L φ u).trans hsu)) hcl hzV
            have hδ0 : ∀ j,
                deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) z = 0 :=
              fun j => SupportedInClosure.eq_zero_outside
                ((supportInClosure_deltaScalar_subset S chart.L φ j _).trans
                  (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I j K)) hcl hzV
            simp [hB0, hδ0]
          · have hv0 : formFrameCoeffIJ chart.L (v : PQForm n p r) I K z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_formFrameCoeffIJ_subset chart.L (v : PQForm n p r) I K S.Ω).trans hsv)
                hcl hzV
            simp [hv0]
      have hD_eq_sum : S.weightedInner φ D_form v =
          -koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, d_inner j I K := by
        rw [weightedInner_eq_sum_scalarWeightedInner S chart φ (D_form : PQForm n p r)
          (v : PQForm n p r) hφ_cont hD_cont hv_cont hD_supp]
        have hswap : (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, d_inner j I K) =
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, d_inner j I K := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        have hint_d : ∀ j : Fin n, MeasureTheory.IntegrableOn
            (fun z => (divFrame S chart j z * formFrameCoeffPrependBar chart.L u I j K z) *
              conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
              (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
          intro j
          have hd_cont : ContinuousOn (divFrame S chart j) (chart.W ∩ closure S.Ω) :=
            ((contDiffOn_divFrame S chart j).mono Set.inter_subset_left).continuousOn
          have hf_cont : ContinuousOn (formFrameCoeffPrependBar chart.L u I j K)
              (chart.W ∩ closure S.Ω) :=
            (ckUpToBoundary_formFrameCoeffPrependBar S chart hu I j K).continuousOn
          have hh_cont : ContinuousOn (formFrameCoeffIJ chart.L (v : PQForm n p r) I K)
              (chart.W ∩ closure S.Ω) := (hv_ck I K).continuousOn
          refine integrableOn_scalarWeighted_cont_W S chart hφ_cont (hd_cont.mul hf_cont) hh_cont ?_
          rcases hsupp with hsu | hsv
          · exact Or.inl (supportedInClosure_mul_left S.Ω chart.V _
              (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I j K))
          · exact Or.inr
              ((supportInClosure_formFrameCoeffIJ_subset chart.L (v : PQForm n p r) I K S.Ω).trans hsv)
        have hsum_d : (∑ j : Fin n, d_inner j I K) =
            ∫ z in S.Ω, (∑ j : Fin n,
              (divFrame S chart j z * formFrameCoeffPrependBar chart.L u I j K z) *
                conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) *
                (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
          unfold d_inner Setting.scalarWeightedInner
          exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_d j).symm
        rw [hsum_d, ← MeasureTheory.integral_const_mul]
        unfold Setting.scalarWeightedInner
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzW : z ∈ chart.W
        · have hdet := (chart.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
          have hfc_D : formFrameCoeffIJ chart.L (D_form : PQForm n p r) I K z =
              FormFiber.coeff (D z (formFrameCoeff chart.L u z)) I K := by
            change FormFiber.coeff (frameCoeff (fun a => chart.L a z)
                (ofFrameCoeff (fun a => chart.L a z) (D z (formFrameCoeff chart.L u z)))) I K = _
            rw [frameCoeff_ofFrameCoeff hdet]
          rw [hfc_D]
          change FormFiber.coeff (divAdjointCLM S chart z (formFrameCoeff chart.L u z)) I K *
              conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) * (Real.exp (-φ z) : ℂ) = _
          rw [coeff_divAdjointCLM]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (-koszulSign p * (divFrame S chart j z *
              formFrameCoeffPrependBar chart.L u I j K z)) *
              conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z) * (Real.exp (-φ z) : ℂ) = _
          ring
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hz
          rcases hsupp with hsu | hsv
          · have hD0 : formFrameCoeffIJ chart.L (D_form : PQForm n p r) I K z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_formFrameCoeffIJ_subset chart.L (D_form : PQForm n p r) I K S.Ω).trans
                  (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V D hsu)) hcl hzV
            have hf0 : ∀ j, formFrameCoeffPrependBar chart.L u I j K z = 0 := fun j =>
              (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I j K).eq_zero_outside
                hcl hzV
            simp [hD0, hf0]
          · have hv0 : formFrameCoeffIJ chart.L (v : PQForm n p r) I K z = 0 :=
              SupportedInClosure.eq_zero_outside
                ((supportInClosure_formFrameCoeffIJ_subset chart.L (v : PQForm n p r) I K S.Ω).trans hsv)
                hcl hzV
            simp [hv0]
      have hB_cont_fn : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
          ContinuousOn (B_fn I K) (chart.W ∩ frontier S.Ω) := by
        intro I K
        have hsub_fr : chart.W ∩ frontier S.Ω ⊆ chart.W ∩ closure S.Ω :=
          Set.inter_subset_inter_right chart.W frontier_subset_closure
        have hnu : ContinuousOn (fun z => (nu_r S chart.L z : ℂ)) (chart.W ∩ frontier S.Ω) :=
          Complex.continuous_ofReal.comp_continuousOn
            ((chart.adapted.contDiffOn_nu_r.mono Set.inter_subset_left).continuousOn)
        have hu_fr : ContinuousOn (formFrameCoeffPrependBar chart.L u I S.normalIdx K)
            (chart.W ∩ frontier S.Ω) :=
          (ckUpToBoundary_formFrameCoeffPrependBar S chart hu I S.normalIdx K).continuousOn.mono hsub_fr
        have hv_fr : ContinuousOn (fun z => conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z))
            (chart.W ∩ frontier S.Ω) :=
          Complex.conjCLE.continuous.comp_continuousOn ((hv_ck I K).continuousOn.mono hsub_fr)
        have hexp_fr : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) (chart.W ∩ frontier S.Ω) :=
          Complex.continuous_ofReal.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hφ_cont.mono hsub_fr).neg)
        exact ((hnu.mul hu_fr).mul hv_fr).mul hexp_fr
      have hB_supp_fn : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
          SupportedInClosure S.Ω chart.V (B_fn I K) := by
        intro I K
        rcases hsupp with hsu | hsv
        · refine supportedInClosure_mul_right S.Ω chart.V ?_ _
          refine supportedInClosure_mul_right S.Ω chart.V ?_ _
          exact supportedInClosure_mul_left S.Ω chart.V _
            (supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsu I S.normalIdx K)
        · refine supportedInClosure_mul_right S.Ω chart.V ?_ _
          refine supportedInClosure_mul_left S.Ω chart.V _ ?_
          have hconj_supp : SupportedInClosure S.Ω chart.V
              (fun z => conj (formFrameCoeffIJ chart.L (v : PQForm n p r) I K z)) := by
            refine (closure_mono ?_).trans
              ((supportInClosure_formFrameCoeffIJ_subset chart.L (v : PQForm n p r) I K S.Ω).trans hsv)
            rintro z ⟨hzcl, hne⟩
            exact ⟨hzcl, fun h0 => hne (by simp [h0])⟩
          exact hconj_supp
      have hbdry_sum : (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          boundaryIntegral S chart (B_fn I K)) =
          ops.bdryIntegral (fun z =>
            (nu_r S chart.L z : ℂ) *
              (∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
                formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                  conj (formFrameCoeffIJ chart.L v I K z)) *
              (Real.exp (-φ z) : ℂ)) := by
        have hinner : ∀ I : MultiIdx n p,
            (∑ K : MultiIdx n r, boundaryIntegral S chart (B_fn I K)) =
              boundaryIntegral S chart (fun z => ∑ K : MultiIdx n r, B_fn I K z) := fun I =>
          boundaryIntegral_finset_sum S chart Finset.univ (B_fn I)
            (fun K _ => hB_cont_fn I K) (fun K _ => hB_supp_fn I K)
        simp_rw [hinner]
        rw [boundaryIntegral_finset_sum S chart Finset.univ
          (fun I z => ∑ K : MultiIdx n r, B_fn I K z)
          (fun I _ => continuousOn_finsetSum Finset.univ fun K _ => hB_cont_fn I K)
          (fun I _ => supportedInClosure_finset_sum S.Ω chart.V Finset.univ (B_fn I)
            fun K _ => hB_supp_fn I K)]
        dsimp only [ops]
        rw [frameOps_bdryIntegral]
        refine boundaryIntegral_congr_frontier S chart fun z _ => ?_
        simp only [B_fn, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => by ring
      rw [hsub_sum, ← hB_eq_sum, ← hD_eq_sum, hbdry_sum]
    have hS₀_split : ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)) =
        D_form + T₀_adj_form := by
      funext z
      change ofFrameCoeff (fun a => chart.L a z)
          ((D z + T₀_adj z) (formFrameCoeff chart.L u z)) = _
      rw [add_apply, ofFrameCoeff_add]
      rfl
    have hDT_cont : ContinuousOn (D_form + T₀_adj_form) (chart.W ∩ closure S.Ω) :=
      hD_cont.add hT₀_adj_cont
    have hDT_supp : SupportedInClosure S.Ω chart.V (D_form + T₀_adj_form) ∨
        SupportedInClosure S.Ω chart.V v := by
      rcases hsupp with hsu | hsv
      · exact Or.inl ((supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V D hsu).add
          (supportedInClosure_ofFormFrameCoeff_clm S chart.L chart.V T₀_adj hsu))
      · exact Or.inr hsv
    have hcombine : S.weightedInner φ
          (ops.B φ u +
            ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))) v =
        S.weightedInner φ (ops.B φ u) v + S.weightedInner φ D_form v +
          S.weightedInner φ T₀_adj_form v := by
      rw [hS₀_split,
        weightedInner_add_left_W S chart φ (ops.B φ u) (D_form + T₀_adj_form) v
          hφ_cont hB_cont hDT_cont hv_cont hB_supp hDT_supp,
        weightedInner_add_left_W S chart φ D_form T₀_adj_form v
          hφ_cont hD_cont hT₀_adj_cont hv_cont hD_supp hT₀_adj_supp]
      ring
    change S.weightedInner φ u (dbar S v) =
      S.weightedInner φ
        (ops.B φ u + ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))) v + _
    rw [step1, step4, hcombine, add_right_comm _ _ (S.weightedInner φ T₀_adj_form v)]
    rfl
  · intro φ u hφ hu
    refine ⟨?_, ?_⟩
    · intro I K z hz
      exact formFrameCoeffIJ_frameOpB_sub_zero chart.adapted φ u I K hz
    · intro hsupp_u
      unfold Setting.weightedNormSq
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      by_cases hzW : z ∈ chart.W
      · have horth := chart.adapted.orthonormal z hzW
        unfold Setting.fiberNormSq
        rw [fiberMetricNormSq_eq_norm_sq_frameCoeff horth, FormFiber.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
        have hB_eq : ops.B φ u - ops.B 0 u = frameOpB S chart.L φ u - frameOpB S chart.L 0 u := rfl
        change ‖formFrameCoeffIJ chart.L (ops.B φ u - ops.B 0 u) I K z‖ ^ 2 = _
        rw [hB_eq, formFrameCoeffIJ_frameOpB_sub_zero chart.adapted φ u I K hzW, norm_mul,
          show ‖koszulSign p‖ = 1 by simp [koszulSign], one_mul]
      · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
        have hcl : z ∈ closure S.Ω := subset_closure hz
        have hBφ_supp : SupportedInClosure S.Ω chart.V (ops.B φ u) :=
          (supportInClosure_frameOpB_subset S chart.L φ u).trans hsupp_u
        have hB0_supp : SupportedInClosure S.Ω chart.V (ops.B 0 u) :=
          (supportInClosure_frameOpB_subset S chart.L 0 u).trans hsupp_u
        have hBφ : (ops.B φ u) z = 0 := hBφ_supp.eq_zero_outside hcl hzV
        have hB0 : (ops.B 0 u) z = 0 := hB0_supp.eq_zero_outside hcl hzV
        have hu0 : u z = 0 := hsupp_u.eq_zero_outside hcl hzV
        have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := fun I j K => by
          by_cases hj : j ∈ K.1
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
              frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
              frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
        simp [Setting.fiberNormSq, hBφ, hB0, hp0]

end Catlin.C87

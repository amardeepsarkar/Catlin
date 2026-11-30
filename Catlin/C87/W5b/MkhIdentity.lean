import Catlin.C87.W5a.Q
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.Car
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.IbpChart
import Catlin.C87.W5b.WeightedCommutator
import Catlin.C87.W5b.LeviFrame
import Catlin.C87.W5b.TangentialVanish
import Catlin.C87.W5b.FrameBracket
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-! ### Private helpers for `mkhIdentity` -/

section Helpers

private lemma orthoInner_symm {n p q : ℕ} (a b : FormFiber n p q) :
    orthoInner a b = conj (orthoInner b a) := by
  unfold orthoInner
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

private lemma orthoInner_self_eq_norm_sq {n p q : ℕ} (a : FormFiber n p q) :
    orthoInner a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold orthoInner
  simp only [h, FormFiber.norm_sq_eq, Complex.ofReal_sum]

private lemma fiberMetricInner_symm_of_orthonormal {n p q : ℕ}
    {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (f h : FormFiber n p q) :
    fiberMetricInner G h f = conj (fiberMetricInner G f h) := by
  rw [fiberMetricInner_eq_orthoInner_frameCoeff hL, fiberMetricInner_eq_orthoInner_frameCoeff hL]
  exact orthoInner_symm _ _

private lemma fiberMetricInner_self_of_orthonormal {n p q : ℕ}
    {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (f : FormFiber n p q) :
    fiberMetricInner G f f = (fiberMetricNormSq G f : ℂ) := by
  rw [fiberMetricNormSq, fiberMetricInner_eq_orthoInner_frameCoeff hL, orthoInner_self_eq_norm_sq,
    Complex.ofReal_re]

private lemma fiberMetricInner_createBar_right {n p q : ℕ}
    {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (j : Fin n) (f : FormFiber n p (q + 1)) (g : FormFiber n p q) :
    fiberMetricInner G f (createBar L j g) = fiberMetricInner G (annihilateBar L j f) g := by
  rw [fiberMetricInner_symm_of_orthonormal hL (createBar L j g) f,
    fiberMetricInner_createBar_left hL j g f,
    fiberMetricInner_symm_of_orthonormal hL, Complex.conj_conj]

private lemma fiberMetricInner_sum_left {n p q : ℕ} {α : Type*}
    (G : Matrix (Fin n) (Fin n) ℂ) (s : Finset α)
    (F : α → FormFiber n p q) (h : FormFiber n p q) :
    fiberMetricInner G (∑ a ∈ s, F a) h = ∑ a ∈ s, fiberMetricInner G (F a) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, fiberMetricInner_add_left, ih, Finset.sum_insert ha]

private lemma fiberMetricInner_sum_right {n p q : ℕ} {α : Type*}
    (G : Matrix (Fin n) (Fin n) ℂ) (f : FormFiber n p q)
    (s : Finset α) (H : α → FormFiber n p q) :
    fiberMetricInner G f (∑ a ∈ s, H a) = ∑ a ∈ s, fiberMetricInner G f (H a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, fiberMetricInner_add_right, ih, Finset.sum_insert ha]

private lemma formFrameCoeffPrependBar_applyFormBar {n p r : ℕ} {S : Setting n}
    {W : Set (Cn n)} {L : Fin n → VField n} (h : AdaptedFrame S W L)
    (u : PQForm n p (r + 1)) (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n r)
    {z : Cn n} (hz : z ∈ W) :
    formFrameCoeffPrependBar L (applyFormBar S L j u) I k K z =
      vfieldApplyBarClosure S.Ω (L j) (formFrameCoeffPrependBar L u I k K) z := by
  by_cases hk : k ∈ K.1
  · have h0 : formFrameCoeffPrependBar L u I k K = 0 := by
      funext w
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_mem _ hk]
    rw [h0, vfieldApplyBarClosure_zero S.isOpen_Ω]
    simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
      prependCoeff_succ, formCoeffExt_of_mem _ hk]
  · have hu_eq : formFrameCoeffPrependBar L u I k K =
        fun w => wedgeSign K.1 k * formFrameCoeffIJ L u I (MultiIdx.insert k K hk) w := by
      funext w
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_notMem _ hk, formFrameCoeffIJ]
    have hLbar : formFrameCoeffPrependBar L (applyFormBar S L j u) I k K z =
        wedgeSign K.1 k * formFrameCoeffIJ L (applyFormBar S L j u) I (MultiIdx.insert k K hk) z := by
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_notMem _ hk, formFrameCoeffIJ]
    rw [hLbar]
    unfold applyFormBar
    rw [formFrameCoeffIJ_applyFormFrame h _ u I (MultiIdx.insert k K hk) hz,
      cvfieldApplyClosure_ofBar, hu_eq, vfieldApplyBarClosure_const_mul S.isOpen_Ω]

private lemma ckUpToBoundary_cplx_of {n : ℕ} {k : WithTop ℕ∞} {Ω U : Set (Cn n)}
    {φ : Cn n → ℝ} (hφ : CkUpToBoundary k Ω U φ) :
    CkUpToBoundary k Ω U (cplx φ) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hφ
  refine ⟨U', cplx g, hU', hsub, Complex.ofRealCLM.contDiff.comp_contDiffOn hg, ?_⟩
  intro z hz
  simp [cplx, heq hz]

private lemma ckUpToBoundary_mul {n : ℕ} {k : WithTop ℕ∞} {Ω U : Set (Cn n)}
    {f g : Cn n → ℂ} (hf : CkUpToBoundary k Ω U f) (hg : CkUpToBoundary k Ω U g) :
    CkUpToBoundary k Ω U (fun z => f z * g z) := by
  obtain ⟨U₁, g₁, hU₁, hsub₁, hg₁, heq₁⟩ := hf
  obtain ⟨U₂, g₂, hU₂, hsub₂, hg₂, heq₂⟩ := hg
  refine ⟨U₁ ∩ U₂, fun z => g₁ z * g₂ z, hU₁.inter hU₂, Set.subset_inter hsub₁ hsub₂,
    (hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right), ?_⟩
  intro z hz
  simp [heq₁ hz, heq₂ hz]

private lemma ckUpToBoundary_vfieldApplyClosure {n : ℕ} {k l : WithTop ℕ∞}
    (hkl : k + 1 ≤ l) (h1l : 1 ≤ l) (hl : l ≤ ∞)
    {Ω W : Set (Cn n)} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary l Ω W f) :
    CkUpToBoundary k Ω W (vfieldApplyClosure Ω L f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hsub'' : W ∩ closure Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hg_sub : ContDiffOn ℝ l g U'' := hg.mono Set.inter_subset_right
  have heq'' : Set.EqOn g f (U'' ∩ closure Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hg1 : ContDiffOn ℝ 1 g U'' := hg_sub.of_le h1l
  have hk_inf : k ≤ ∞ := (le_trans (le_add_of_nonneg_right bot_le) hkl).trans hl
  refine ⟨U'', L.apply g, hU'', hsub'', ?_, fun z hz => ?_⟩
  · have hfd : ContDiffOn ℝ k (fderiv ℝ g) U'' := hg_sub.fderiv_of_isOpen hU'' hkl
    have heq_a : L.apply g = fun z => ∑ a : Fin n, L z a * dz a g z := rfl
    rw [heq_a]
    refine ContDiffOn.sum fun a _ => ?_
    have hLa : ContDiffOn ℝ k (fun z => L z a) U'' :=
      (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).of_le hk_inf
    have he1 : ContDiffOn ℝ k (fun z => fderiv ℝ g z (Cn.e a)) U'' :=
      hfd.clm_apply contDiffOn_const
    have he2 : ContDiffOn ℝ k (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U'' :=
      hfd.clm_apply contDiffOn_const
    have hdz : ContDiffOn ℝ k (dz a g) U'' :=
      contDiffOn_const.mul (he1.sub (contDiffOn_const.mul he2))
    exact hLa.mul hdz
  · exact (vfieldApplyClosure_eq_of_ext hΩ hU'' L hg1 heq'' (hsub'' hz) hz.2).symm

private lemma ckUpToBoundary_vfieldApplyBarClosure {n : ℕ} {k l : WithTop ℕ∞}
    (hkl : k + 1 ≤ l) (h1l : 1 ≤ l) (hl : l ≤ ∞)
    {Ω W : Set (Cn n)} (hΩ : IsOpen Ω) (hW : IsOpen W)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary l Ω W f) :
    CkUpToBoundary k Ω W (vfieldApplyBarClosure Ω L f) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := hW.inter hU'
  have hsub'' : W ∩ closure Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hg_sub : ContDiffOn ℝ l g U'' := hg.mono Set.inter_subset_right
  have heq'' : Set.EqOn g f (U'' ∩ closure Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hg1 : ContDiffOn ℝ 1 g U'' := hg_sub.of_le h1l
  have hk_inf : k ≤ ∞ := (le_trans (le_add_of_nonneg_right bot_le) hkl).trans hl
  refine ⟨U'', L.applyBar g, hU'', hsub'', ?_, fun z hz => ?_⟩
  · have hfd : ContDiffOn ℝ k (fderiv ℝ g) U'' := hg_sub.fderiv_of_isOpen hU'' hkl
    have heq_b : L.applyBar g = fun z => ∑ a : Fin n, conj (L z a) * dzbar a g z := rfl
    rw [heq_b]
    refine ContDiffOn.sum fun a _ => ?_
    have hLa : ContDiffOn ℝ k (fun z => conj (L z a)) U'' :=
      Complex.conjCLE.contDiff.comp_contDiffOn
        ((((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).of_le hk_inf)
    have he1 : ContDiffOn ℝ k (fun z => fderiv ℝ g z (Cn.e a)) U'' :=
      hfd.clm_apply contDiffOn_const
    have he2 : ContDiffOn ℝ k (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U'' :=
      hfd.clm_apply contDiffOn_const
    have hdzb : ContDiffOn ℝ k (dzbar a g) U'' :=
      contDiffOn_const.mul (he1.add (contDiffOn_const.mul he2))
    exact hLa.mul hdzb
  · exact (vfieldApplyBarClosure_eq_of_ext hΩ hU'' L hg1 heq'' (hsub'' hz) hz.2).symm

private lemma ckUpToBoundary_deltaScalar_one {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} (hφ : CkUpToBoundary 2 S.Ω chart.W φ)
    (j : Fin n) {f : Cn n → ℂ} (hf : CkUpToBoundary 2 S.Ω chart.W f) :
    CkUpToBoundary 1 S.Ω chart.W (deltaScalar S chart.L φ j f) := by
  have h1 : CkUpToBoundary 1 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) f) :=
    ckUpToBoundary_vfieldApplyClosure (by norm_num) (by norm_num) (by norm_num)
      S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L j) hf
  have h2 : CkUpToBoundary 1 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) (cplx φ)) :=
    ckUpToBoundary_vfieldApplyClosure (by norm_num) (by norm_num) (by norm_num)
      S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L j) (ckUpToBoundary_cplx_of hφ)
  have hf1 : CkUpToBoundary 1 S.Ω chart.W f := hf.of_le (by norm_num)
  exact h1.sub (ckUpToBoundary_mul h2 hf1)

private lemma smoothUpToBoundary_formFrameCoeffPrependBar {n p r : ℕ} (S : Setting n)
    {z₀ : Cn n} (chart : BoundaryChart S z₀) {u : PQForm n p (r + 1)}
    (hu : SmoothOnClosure S.Ω u) (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r) :
    SmoothUpToBoundary S.Ω chart.W (formFrameCoeffPrependBar chart.L u I j K) := by
  have hcu : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
    smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
      (hu.mono_set (Set.subset_univ chart.W))
  have hcuIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n (r + 1)),
      SmoothUpToBoundary S.Ω chart.W (formFrameCoeffIJ chart.L u I' J') :=
    (formSmoothUpToBoundary_iff S.Ω chart.W _).mpr hcu
  by_cases hj : j ∈ K.1
  · have h0 : formFrameCoeffPrependBar chart.L u I j K = 0 := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_mem _ hj]
    rw [h0]
    exact CkUpToBoundary.zero ∞ S.Ω chart.W
  · have h1 : formFrameCoeffPrependBar chart.L u I j K =
        wedgeSign K.1 j • formFrameCoeffIJ chart.L u I (MultiIdx.insert j K hj) := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
    rw [h1]
    exact (hcuIJ I (MultiIdx.insert j K hj)).const_smul (wedgeSign K.1 j)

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

private lemma supportedInClosure_vfieldApplyBarClosure {n : ℕ} (S : Setting n)
    (L : VField n) (V : Set (Cn n)) {f : Cn n → ℂ} (hf : SupportedInClosure S.Ω V f) :
    SupportedInClosure S.Ω V (vfieldApplyBarClosure S.Ω L f) := by
  have heq : vfieldApplyBarClosure S.Ω L f = cvfieldApplyClosure S.Ω (CVField.ofBar L) f := by
    funext z; rw [cvfieldApplyClosure_ofBar]
  rw [heq]
  exact (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar L) f).trans hf

private lemma supportedInClosure_deltaScalar {n : ℕ} (S : Setting n)
    (L : Fin n → VField n) (φ : Cn n → ℝ) (j : Fin n) (V : Set (Cn n))
    {f : Cn n → ℂ} (hf : SupportedInClosure S.Ω V f) :
    SupportedInClosure S.Ω V (deltaScalar S L φ j f) := by
  refine (closure_minimal ?_ (isClosed_supportInClosure S.Ω f)).trans hf
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  have hf0 : f z = 0 := eq_zero_of_notMem_supportInClosure hzcl hnot
  have hv0 : vfieldApplyClosure S.Ω (L j) f z = 0 := by
    simp [vfieldApplyClosure,
      dzClosure_eq_zero_of_notMem_supportInClosure S.isOpen_Ω _ hzcl hnot]
  simp [deltaScalar, hf0, hv0]

private lemma supportedInClosure_mul_right {n : ℕ} {Ω V : Set (Cn n)}
    (a : Cn n → ℂ) {f : Cn n → ℂ} (hf : SupportedInClosure Ω V f) :
    SupportedInClosure Ω V (fun z => a z * f z) :=
  (supportInClosure_mul_subset Ω a f).trans (Set.inter_subset_right.trans hf)

private lemma supportedInClosure_mul_left {n : ℕ} {Ω V : Set (Cn n)}
    {f : Cn n → ℂ} (hf : SupportedInClosure Ω V f) (b : Cn n → ℂ) :
    SupportedInClosure Ω V (fun z => f z * b z) :=
  (supportInClosure_mul_subset Ω f b).trans (Set.inter_subset_left.trans hf)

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

private lemma differentiableAt_of_ckUpToBoundary_mem_open {n : ℕ} {Ω W : Set (Cn n)}
    (hΩ : IsOpen Ω) (hW : IsOpen W) {f : Cn n → ℂ} (hf : CkUpToBoundary 1 Ω W f)
    {z : Cn n} (hzW : z ∈ W) (hzΩ : z ∈ Ω) :
    DifferentiableAt ℝ f z := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  have hzU' : z ∈ U' := hsub ⟨hzW, subset_closure hzΩ⟩
  have hgd : DifferentiableAt ℝ g z :=
    (hg.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds hzU')
  have hfg : f =ᶠ[nhds z] g := by
    filter_upwards [((hW.inter hU').inter hΩ).mem_nhds ⟨⟨hzW, hzU'⟩, hzΩ⟩] with w hw
    exact (heq ⟨hw.1.1, subset_closure hw.2⟩).symm
  exact hgd.congr_of_eventuallyEq hfg

private lemma deltaScalar_mul_left_eq_on_W_inter_Ω {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (j : Fin n)
    {a f : Cn n → ℂ} (ha : ContDiffOn ℝ ∞ a chart.W) (hf : CkUpToBoundary 1 S.Ω chart.W f)
    {z : Cn n} (hzW : z ∈ chart.W) (hzΩ : z ∈ S.Ω) :
    deltaScalar S chart.L φ j (fun w => a w * f w) z =
      a z * deltaScalar S chart.L φ j f z + (chart.L j).apply a z * f z := by
  have had : DifferentiableAt ℝ a z :=
    (ha.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hzW)
  have hfd : DifferentiableAt ℝ f z :=
    differentiableAt_of_ckUpToBoundary_mem_open S.isOpen_Ω chart.isOpen_W hf hzW hzΩ
  rw [deltaScalar_eq_of_mem_open S _ _ _ _ hzΩ, deltaScalar_eq_of_mem_open S _ _ _ _ hzΩ]
  have hmul : (chart.L j).apply (fun w => a w * f w) z =
      (chart.L j).apply a z * f z + a z * (chart.L j).apply f z :=
    (chart.L j).apply_mul had hfd
  rw [hmul]
  ring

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

private lemma scalarWeightedInner_add_left_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (f₁ f₂ h : Cn n → ℂ)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hf₁ : ContinuousOn f₁ (chart.W ∩ closure S.Ω))
    (hf₂ : ContinuousOn f₂ (chart.W ∩ closure S.Ω))
    (hh : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hs₁ : SupportedInClosure S.Ω chart.V f₁ ∨ SupportedInClosure S.Ω chart.V h)
    (hs₂ : SupportedInClosure S.Ω chart.V f₂ ∨ SupportedInClosure S.Ω chart.V h) :
    S.scalarWeightedInner φ (fun z => f₁ z + f₂ z) h =
      S.scalarWeightedInner φ f₁ h + S.scalarWeightedInner φ f₂ h := by
  unfold Setting.scalarWeightedInner
  have hfn : (fun z => (f₁ z + f₂ z) * conj (h z) * (Real.exp (-φ z) : ℂ)) =
      (fun z => f₁ z * conj (h z) * (Real.exp (-φ z) : ℂ)) +
        (fun z => f₂ z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
    funext z; simp only [Pi.add_apply]; ring
  rw [hfn]
  exact MeasureTheory.integral_add
    (integrableOn_scalarWeighted_cont_W S chart hφ hf₁ hh hs₁)
    (integrableOn_scalarWeighted_cont_W S chart hφ hf₂ hh hs₂)

private lemma scalarWeightedInner_sub_left_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (f₁ f₂ h : Cn n → ℂ)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hf₁ : ContinuousOn f₁ (chart.W ∩ closure S.Ω))
    (hf₂ : ContinuousOn f₂ (chart.W ∩ closure S.Ω))
    (hh : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hs₁ : SupportedInClosure S.Ω chart.V f₁ ∨ SupportedInClosure S.Ω chart.V h)
    (hs₂ : SupportedInClosure S.Ω chart.V f₂ ∨ SupportedInClosure S.Ω chart.V h) :
    S.scalarWeightedInner φ (fun z => f₁ z - f₂ z) h =
      S.scalarWeightedInner φ f₁ h - S.scalarWeightedInner φ f₂ h := by
  unfold Setting.scalarWeightedInner
  have hfn : (fun z => (f₁ z - f₂ z) * conj (h z) * (Real.exp (-φ z) : ℂ)) =
      (fun z => f₁ z * conj (h z) * (Real.exp (-φ z) : ℂ)) -
        (fun z => f₂ z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
    funext z; simp only [Pi.sub_apply]; ring
  rw [hfn]
  exact MeasureTheory.integral_sub
    (integrableOn_scalarWeighted_cont_W S chart hφ hf₁ hh hs₁)
    (integrableOn_scalarWeighted_cont_W S chart hφ hf₂ hh hs₂)

private lemma scalarWeightedInner_finset_sum_left_W {n : ℕ} {α : Type*} (S : Setting n)
    {z₀ : Cn n} (chart : BoundaryChart S z₀) (φ : Cn n → ℝ)
    (s : Finset α) (F : α → Cn n → ℂ) (h : Cn n → ℂ)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hF : ∀ a ∈ s, ContinuousOn (F a) (chart.W ∩ closure S.Ω))
    (hh : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hs : ∀ a ∈ s, SupportedInClosure S.Ω chart.V (F a) ∨ SupportedInClosure S.Ω chart.V h) :
    S.scalarWeightedInner φ (fun z => ∑ a ∈ s, F a z) h =
      ∑ a ∈ s, S.scalarWeightedInner φ (F a) h := by
  unfold Setting.scalarWeightedInner
  have hfn : (fun z => (∑ a ∈ s, F a z) * conj (h z) * (Real.exp (-φ z) : ℂ)) =
      fun z => ∑ a ∈ s, (F a z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
    funext z; simp only [Finset.sum_mul]
  rw [hfn]
  exact MeasureTheory.integral_finsetSum s fun a ha =>
    integrableOn_scalarWeighted_cont_W S chart hφ (hF a ha) hh (hs a ha)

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

private lemma continuousOn_leviMatrixClosureAt_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} (hφ : CkUpToBoundary 2 S.Ω chart.W φ)
    (j k : Fin n) :
    ContinuousOn (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k)
      (chart.W ∩ closure S.Ω) := by
  obtain ⟨Uφ, gφ, hUφ, hsub, hgφ, heqφ⟩ := hφ
  let U := chart.W ∩ Uφ
  have hU : IsOpen U := chart.isOpen_W.inter hUφ
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub hz⟩
  have hgφ_c : ContDiffOn ℝ 2 (cplx gφ) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hgφ.mono Set.inter_subset_right)
  have heqφ_c : Set.EqOn (cplx gφ) (cplx φ) (U ∩ closure S.Ω) := fun z hz =>
    congrArg (fun r : ℝ => (r : ℂ)) (heqφ ⟨hz.1.1, hz.2⟩)
  have hdzb_cont : ∀ b : Fin n, ContDiffOn ℝ 1 (dzbar b (cplx gφ)) U := fun b => by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (cplx gφ)) U :=
      hgφ_c.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h1 : ContDiffOn ℝ 1 (fun z => fderiv ℝ (cplx gφ) z (Cn.e b)) U :=
      hfd.clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ 1 (fun z => fderiv ℝ (cplx gφ) z (Complex.I • Cn.e b)) U :=
      hfd.clm_apply contDiffOn_const
    exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul h2))
  have hdzb_eq : ∀ b : Fin n,
      Set.EqOn (dzbar b (cplx gφ)) (dzbarClosure S.Ω b (cplx φ)) (U ∩ closure S.Ω) := fun b _ hw =>
    (dzbarClosure_eq_of_ext S.isOpen_Ω hU (hgφ_c.of_le (by norm_num)) heqφ_c b hw.1 hw.2).symm
  have hdd_cont : ∀ a b : Fin n,
      ContinuousOn (fun z => dzClosure S.Ω a (dzbarClosure S.Ω b (cplx φ)) z)
        (chart.W ∩ closure S.Ω) := by
    intro a b
    have hcont : ContinuousOn (dz a (dzbar b (cplx gφ))) (chart.W ∩ closure S.Ω) := by
      have hfd : ContinuousOn (fderiv ℝ (dzbar b (cplx gφ))) U :=
        (hdzb_cont b).continuousOn_fderiv_of_isOpen hU le_rfl
      have h1 : ContinuousOn (fun z => fderiv ℝ (dzbar b (cplx gφ)) z (Cn.e a)) U :=
        (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
      have h2 : ContinuousOn (fun z => fderiv ℝ (dzbar b (cplx gφ)) z (Complex.I • Cn.e a)) U :=
        (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
      exact (continuousOn_const.mul (h1.sub (continuousOn_const.mul h2))).mono hsubU
    refine hcont.congr fun z hz => ?_
    exact dzClosure_eq_of_ext S.isOpen_Ω hU (hdzb_cont b) (hdzb_eq b) a (hsubU hz) hz.2
  have hL_cont : ∀ m c : Fin n, ContinuousOn (fun z => chart.L m z c) (chart.W ∩ closure S.Ω) :=
    fun m c => (((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L m) c).mono
      Set.inter_subset_left).continuousOn
  simp only [leviMatrixClosureAt, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun a _ =>
    continuousOn_finsetSum Finset.univ fun b _ => ?_
  exact ((hdd_cont a b).mul (hL_cont j a)).mul
    (Complex.conjCLE.continuous.comp_continuousOn (hL_cont k b))

private lemma leviMatrixClosureAt_eq_leviMatrixAt_of_mem_open {n : ℕ} (S : Setting n)
    {z₀ : Cn n} (chart : BoundaryChart S z₀) {φ : Cn n → ℝ}
    (hφ : CkUpToBoundary 2 S.Ω chart.W φ) {z : Cn n} (hzW : z ∈ chart.W) (hzΩ : z ∈ S.Ω) :
    leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z =
      leviMatrixAt φ (fun a => chart.L a z) z ∧
    (leviMatrixAt φ (fun a => chart.L a z) z).IsHermitian := by
  obtain ⟨Uφ, gφ, hUφ, hsub, hgφ, heqφ⟩ := hφ
  let O := chart.W ∩ (Uφ ∩ S.Ω)
  have hO : IsOpen O := chart.isOpen_W.inter (hUφ.inter S.isOpen_Ω)
  have hzO : z ∈ O := ⟨hzW, hsub ⟨hzW, subset_closure hzΩ⟩, hzΩ⟩
  have hφ_ev : cplx φ =ᶠ[nhds z] cplx gφ := by
    filter_upwards [hO.mem_nhds hzO] with w hw
    exact congrArg (fun r : ℝ => (r : ℂ)) (heqφ ⟨hw.1, subset_closure hw.2.2⟩).symm
  have hgφ_at : ContDiffAt ℝ 2 (cplx gφ) z :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hgφ).contDiffAt (hUφ.mem_nhds hzO.2.1)
  have hφ_at : ContDiffAt ℝ 2 (cplx φ) z := hgφ_at.congr_of_eventuallyEq hφ_ev
  have hdz_eq : ∀ a b : Fin n,
      dzClosure S.Ω a (dzbarClosure S.Ω b (cplx φ)) z = dz a (dzbar b (cplx φ)) z := by
    intro a b
    rw [dzClosure_eq_of_mem_open S.isOpen_Ω a _ hzΩ]
    have hdzb_ev : dzbarClosure S.Ω b (cplx φ) =ᶠ[nhds z] dzbar b (cplx φ) := by
      filter_upwards [S.isOpen_Ω.mem_nhds hzΩ] with w hw
      exact dzbarClosure_eq_of_mem_open S.isOpen_Ω b (cplx φ) hw
    exact dz_congr_of_eventuallyEq hdzb_ev a
  constructor
  · ext j k
    simp only [leviMatrixClosureAt, leviMatrixAt, Matrix.of_apply, leviAt_def]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdz_eq a b]
  · exact isHermitian_leviMatrixAt (fun a b => dz_dzbar_comm hφ_at b a) _

private lemma HqOfMatrix_eq_cplx_sum_of_isHermitian {n p r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : FormFiber n p (r + 1)) :
    ((HqOfMatrix A c : ℝ) : ℂ) =
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
        A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K) := by
  let S : ℂ := ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
    A j k * FormFiber.prependBar c I j K * conj (FormFiber.prependBar c I k K)
  have hconj : conj S = S := by
    dsimp only [S]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hjk : conj (A j k) = A k j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq k) j
    simp only [map_mul, Complex.conj_conj, hjk]
    ring
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simpa [S] using him.symm

end Helpers

/-- [pde:thm:mkh] Exact weighted moving-frame Morrey–Kohn–Hörmander identity `‖A u‖_φ^2 + ‖B_φ u‖_φ^2 = 𝔅_φ(u) + ∫_Ω H_q(φ)(u) e^{-φ} dV_g + 𝔏_φ(u) + ℜ_φ(u)` for forms supported in `V` with vanishing normal boundary components. -/
theorem mkhIdentity {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    {φ : Cn n → ℝ} (hφ : CkUpToBoundary 2 S.Ω chart.W φ)
    {u : PQForm n p q} (hu : SmoothOnClosure S.Ω u)
    (hsupp : SupportedInClosure S.Ω chart.V u)
    (hbdry : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
        formFrameCoeffIJ chart.L u I J z = 0) :
    let ops := frameOps S chart p q
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j k m z =>
      ∑ a : Fin n,
        dualCoframeMatrix chart.L z m a *
          ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L k))).hol z a
    let uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ :=
      fun I j K => formFrameCoeffPrependBar chart.L u I j K
    let L_φ : ℂ :=
      ops.bdryIntegral (fun z =>
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
            leviMatrixInFrame S.r chart.L z j k *
              uPrepend I j K z * conj (uPrepend I k K z)) *
          (Real.exp (-φ z) : ℂ))
    let R_a : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
          (uPrepend I k K)
    let R_b : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ops.divBar k z * uPrepend I j K z)
          (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K))
    let R_c : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
            uPrepend I j K z)
          (uPrepend I k K)
    let R_d : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
            uPrepend I j K z)
          (uPrepend I k K)
    let R_e : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => α j k m z * uPrepend I j K z)
          (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K))
    let R_f : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
          (uPrepend I k K)
    let R_φ : ℂ := R_a + R_b + R_c + R_d + R_e + R_f
    ((S.weightedNormSq φ (ops.A u) : ℂ) + (S.weightedNormSq φ (ops.B φ u) : ℂ)) =
      (BChartWeighted S chart φ u : ℂ) +
        ((∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) +
        L_φ + R_φ := by
  rcases q with _ | r
  · exact absurd hst.hq_pos (by omega)
  intro ops α uPrepend L_φ R_a R_b R_c R_d R_e R_f R_φ
  have hφ1 : CkUpToBoundary 1 S.Ω chart.W φ := hφ.of_le (by norm_num)
  have hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω) := hφ1.continuousOn
  have huPrepend_smooth : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      SmoothUpToBoundary S.Ω chart.W (uPrepend I j K) :=
    fun I j K => smoothUpToBoundary_formFrameCoeffPrependBar S chart hu I j K
  have huPrepend_ck3 : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      CkUpToBoundary 3 S.Ω chart.W (uPrepend I j K) :=
    fun I j K => (huPrepend_smooth I j K).ckUpToBoundary 3
  have huPrepend_ck2 : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      CkUpToBoundary 2 S.Ω chart.W (uPrepend I j K) :=
    fun I j K => (huPrepend_smooth I j K).ckUpToBoundary 2
  have huPrepend_ck1 : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      CkUpToBoundary 1 S.Ω chart.W (uPrepend I j K) :=
    fun I j K => (huPrepend_smooth I j K).ckUpToBoundary 1
  have huPrepend_cont : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      ContinuousOn (uPrepend I j K) (chart.W ∩ closure S.Ω) :=
    fun I j K => (huPrepend_ck1 I j K).continuousOn
  have huPrepend_supp : ∀ (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r),
      SupportedInClosure S.Ω chart.V (uPrepend I j K) :=
    fun I j K => supportedInClosure_formFrameCoeffPrependBar S chart.L chart.V hsupp I j K
  have hLbar_uPrepend_ck1 : ∀ (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n r),
      CkUpToBoundary 1 S.Ω chart.W (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) :=
    fun I j k K => ckUpToBoundary_vfieldApplyBarClosure (by norm_num) (by norm_num) (by norm_num)
      S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L k) (huPrepend_ck2 I j K)
  have hLbar_uPrepend_cont : ∀ (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n r),
      ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))
        (chart.W ∩ closure S.Ω) :=
    fun I j k K => (hLbar_uPrepend_ck1 I j k K).continuousOn
  have hLbar_uPrepend_supp : ∀ (I : MultiIdx n p) (j k : Fin n) (K : MultiIdx n r),
      SupportedInClosure S.Ω chart.V (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) :=
    fun I j k K => supportedInClosure_vfieldApplyBarClosure S (chart.L k) chart.V (huPrepend_supp I j K)
  have hdelta_ck1 : ∀ (I : MultiIdx n p) (j m : Fin n) (K : MultiIdx n r),
      CkUpToBoundary 1 S.Ω chart.W (deltaScalar S chart.L φ m (uPrepend I j K)) :=
    fun I j m K => ckUpToBoundary_deltaScalar_one S chart hφ m (huPrepend_ck2 I j K)
  have hdelta_cont : ∀ (I : MultiIdx n p) (j m : Fin n) (K : MultiIdx n r),
      ContinuousOn (deltaScalar S chart.L φ m (uPrepend I j K)) (chart.W ∩ closure S.Ω) :=
    fun I j m K => (hdelta_ck1 I j m K).continuousOn
  have hdelta_supp : ∀ (I : MultiIdx n p) (j m : Fin n) (K : MultiIdx n r),
      SupportedInClosure S.Ω chart.V (deltaScalar S chart.L φ m (uPrepend I j K)) :=
    fun I j m K => supportedInClosure_deltaScalar S chart.L φ m chart.V (huPrepend_supp I j K)
  have hdiv_cont : ∀ j : Fin n, ContinuousOn (ops.div j) (chart.W ∩ closure S.Ω) := fun j =>
    ((contDiffOn_divFrame S chart j).mono Set.inter_subset_left).continuousOn
  have hdivBar_cont : ∀ k : Fin n, ContinuousOn (ops.divBar k) (chart.W ∩ closure S.Ω) := fun k =>
    ((contDiffOn_divFrameBar S chart k).mono Set.inter_subset_left).continuousOn
  have hdivBar_ck1 : ∀ k : Fin n, CkUpToBoundary 1 S.Ω chart.W (ops.divBar k) := fun k =>
    (CkUpToBoundary.of_contDiffOn chart.isOpen_W Set.inter_subset_left
      (contDiffOn_divFrameBar S chart k)).of_le (by norm_num)
  have hα_smooth : ∀ j k m : Fin n, ContDiffOn ℝ ∞ (α j k m) chart.W :=
    (frameBracket chart.adapted).1
  have hα_cont : ∀ j k m : Fin n, ContinuousOn (α j k m) (chart.W ∩ closure S.Ω) := fun j k m =>
    ((hα_smooth j k m).mono Set.inter_subset_left).continuousOn
  have hα_ck1 : ∀ j k m : Fin n, CkUpToBoundary 1 S.Ω chart.W (α j k m) := fun j k m =>
    (CkUpToBoundary.of_contDiffOn chart.isOpen_W Set.inter_subset_left
      (hα_smooth j k m)).of_le (by norm_num)
  have hL_divBar_cont : ∀ j k : Fin n,
      ContinuousOn ((chart.L j).apply (ops.divBar k)) (chart.W ∩ closure S.Ω) := by
    intro j k
    have heq : (chart.L j).apply (ops.divBar k) =
        fun z => ∑ a : Fin n, chart.L j z a * dz a (ops.divBar k) z := rfl
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    have hLa : ContDiffOn ℝ ∞ (fun z => chart.L j z a) chart.W :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a
    have hdz : ContDiffOn ℝ ∞ (dz a (ops.divBar k)) chart.W :=
      (contDiffOn_divFrameBar S chart k).dz chart.isOpen_W a
    exact ((hLa.mul hdz).mono Set.inter_subset_left).continuousOn
  have hL_α_cont : ∀ j k m : Fin n,
      ContinuousOn ((chart.L m).apply (α j k m)) (chart.W ∩ closure S.Ω) := by
    intro j k m
    have heq : (chart.L m).apply (α j k m) =
        fun z => ∑ a : Fin n, chart.L m z a * dz a (α j k m) z := rfl
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    have hLa : ContDiffOn ℝ ∞ (fun z => chart.L m z a) chart.W :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L m) a
    have hdz : ContDiffOn ℝ ∞ (dz a (α j k m)) chart.W :=
      (hα_smooth j k m).dz chart.isOpen_W a
    exact ((hLa.mul hdz).mono Set.inter_subset_left).continuousOn
  let T₁ : MultiIdx n p → MultiIdx n r → Fin n → Fin n → ℂ := fun I K j k =>
    S.scalarWeightedInner φ
      (deltaScalar S chart.L φ j (uPrepend I j K))
      (deltaScalar S chart.L φ k (uPrepend I k K))
  let T₂ : MultiIdx n p → MultiIdx n r → Fin n → Fin n → ℂ := fun I K j k =>
    S.scalarWeightedInner φ
      (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))
      (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K))
  -- Step 1: pointwise CAR identity for `|∑_j ē_j Φ_j|^2`
  have step1 :
      ∀ {G : Matrix (Fin n) (Fin n) ℂ} {L : Fin n → Cn n}, IsOrthonormalAt G L →
        ∀ Φ : Fin n → FormFiber n p (r + 1),
          (fiberMetricNormSq G (∑ j : Fin n, createBar L j (Φ j)) : ℂ) =
            ∑ j : Fin n, (fiberMetricNormSq G (Φ j) : ℂ) -
              ∑ j : Fin n, ∑ k : Fin n,
                fiberMetricInner G (annihilateBar L k (Φ j)) (annihilateBar L j (Φ k)) := by
    intro G L hL Φ
    rw [← fiberMetricInner_self_of_orthonormal hL,
      fiberMetricInner_sum_left, Finset.sum_congr rfl fun j _ =>
        fiberMetricInner_sum_right G (createBar L j (Φ j)) Finset.univ _]
    have hterm : ∀ j k : Fin n,
        fiberMetricInner G (createBar L j (Φ j)) (createBar L k (Φ k)) =
          (if j = k then fiberMetricInner G (Φ j) (Φ k) else 0) -
            fiberMetricInner G (annihilateBar L k (Φ j)) (annihilateBar L j (Φ k)) := by
      intro j k
      rw [fiberMetricInner_createBar_right hL k (createBar L j (Φ j)) (Φ k)]
      let e₁ : FormFiber n p (r + 1) := annihilateBar L k (createBar L j (Φ j))
      let e₂ : FormFiber n p (r + 1) := createBar L j (annihilateBar L k (Φ j))
      have hcar : e₁ + e₂ = if j = k then Φ j else 0 :=
        (car.2.1 hL hst.hp_le j k).2 hst.hq_le (Φ j)
      have hsub : e₁ = (if j = k then Φ j else 0) - e₂ := eq_sub_of_add_eq hcar
      change fiberMetricInner G e₁ (Φ k) = _
      rw [hsub, fiberMetricInner_sub_left]
      have hadj : fiberMetricInner G e₂ (Φ k) =
          fiberMetricInner G (annihilateBar L k (Φ j)) (annihilateBar L j (Φ k)) :=
        fiberMetricInner_createBar_left hL j _ (Φ k)
      rw [hadj]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq Finset.univ j (fun k => fiberMetricInner G (Φ j) (Φ k))]
    simp [fiberMetricInner_self_of_orthonormal hL]
  -- Step 2: `‖A u‖_φ^2 = B_{𝒱,φ}(u) - ∑_{I,K,j,k} T₂`
  have step2 :
      (S.weightedNormSq φ (ops.A u) : ℂ) =
        (BChartWeighted S chart φ u : ℂ) -
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₂ I K j k := by
    have hcu : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
      smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
        (hu.mono_set (Set.subset_univ chart.W))
    have hcuIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)),
        CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffIJ chart.L u I J) := fun I J =>
      CkUpToBoundary.of_le ((formSmoothUpToBoundary_iff S.Ω chart.W _).mpr hcu I J) (by norm_num)
    have hB_cont : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)) (j : Fin n),
        ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J))
          (chart.W ∩ closure S.Ω) := fun I J j =>
      (ckUpToBoundary_vfieldApplyBarClosure (k := (0 : WithTop ℕ∞))
        (by norm_num) (by norm_num) (by norm_num)
        S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L j) (hcuIJ I J)).continuousOn
    have hB_supp : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)) (j : Fin n),
        SupportedInClosure S.Ω chart.V
          (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J)) :=
      fun I J j => supportedInClosure_vfieldApplyBarClosure S (chart.L j) chart.V
        ((supportInClosure_formFrameCoeffIJ_subset chart.L u I J S.Ω).trans hsupp)
    have hint_B : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)) (j : Fin n),
        MeasureTheory.IntegrableOn
          (fun z => vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
            (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      fun I J j => integrableOn_scalarWeighted_cont_W S chart hφ_cont (hB_cont I J j)
        (hB_cont I J j) (Or.inl (hB_supp I J j))
    have hint_T₂ : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        MeasureTheory.IntegrableOn
          (fun z => vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      fun I K j k => integrableOn_scalarWeighted_cont_W S chart hφ_cont
        (hLbar_uPrepend_cont I j k K) (hLbar_uPrepend_cont I k j K)
        (Or.inl (hLbar_uPrepend_supp I j k K))
    have hB_eq : (BChartWeighted S chart φ u : ℂ) =
        ∫ z in S.Ω,
          (∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
              (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
      rw [BChartWeighted_eq_sum_vfieldApplyBarClosure]
      simp only [Complex.ofReal_sum]
      simp_rw [← scalarWeightedInner_self]
      unfold Setting.scalarWeightedInner
      have h1 : ∀ I J, (∑ j : Fin n,
          ∫ z in S.Ω, vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ j : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I J =>
        (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_B I J j).symm
      have h2 : ∀ I, (∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
          ∫ z in S.Ω, vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I => by
        simp_rw [h1 I]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun J _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hint_B I J j).symm
      simp_rw [h2]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun J _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hint_B I J j).symm
    have hT₂_eq : (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₂ I K j k) =
        ∫ z in S.Ω,
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
      unfold T₂ Setting.scalarWeightedInner
      have h1 : ∀ I K j, (∑ k : Fin n,
          ∫ z in S.Ω, vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ k : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K j =>
        (MeasureTheory.integral_finsetSum Finset.univ fun k _ => hint_T₂ I K j k).symm
      have h2 : ∀ I K, (∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ j : Fin n, ∑ k : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K => by
        simp_rw [h1 I K]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₂ I K j k).symm
      have h3 : ∀ I, (∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I => by
        simp_rw [h2 I]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₂ I K j k).symm
      simp_rw [h3]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₂ I K j k).symm
    have hint_B_all : MeasureTheory.IntegrableOn
        (fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
          vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
            (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      MeasureTheory.integrable_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun J _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hint_B I J j
    have hint_T₂_all : MeasureTheory.IntegrableOn
        (fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
            conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      MeasureTheory.integrable_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₂ I K j k
    rw [hB_eq, hT₂_eq, ← MeasureTheory.integral_sub hint_B_all hint_T₂_all]
    unfold Setting.weightedNormSq
    have hcast : ((∫ z in S.Ω, S.fiberNormSq z (ops.A u z) * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) =
        ∫ z in S.Ω, ((S.fiberNormSq z (ops.A u z) * Real.exp (-φ z) : ℝ) : ℂ) ∂S.dVg :=
      integral_ofReal.symm
    rw [hcast]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzW : z ∈ chart.W
    · have horth := chart.adapted.orthonormal z hzW
      have hA_eq : ops.A u z =
          ∑ j : Fin n, createBar (fun a => chart.L a z) j (applyFormBar S chart.L j u z) :=
        frameOpA_eq_sum_createBar chart.adapted u hzW
      have hs1 := step1 horth (fun j => applyFormBar S chart.L j u z)
      change ((fiberMetricNormSq (S.G z) (ops.A u z) * Real.exp (-φ z) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, hA_eq, hs1, sub_mul]
      have hterm1 : (∑ j : Fin n, (fiberMetricNormSq (S.G z) (applyFormBar S chart.L j u z) : ℂ)) *
          (Real.exp (-φ z) : ℂ) =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) *
              (Real.exp (-φ z) : ℂ) := by
        have hpt : ∀ j : Fin n,
            (fiberMetricNormSq (S.G z) (applyFormBar S chart.L j u z) : ℂ) =
              ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
                vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
                  conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) := by
          intro j
          rw [fiberMetricNormSq_eq_norm_sq_frameCoeff horth, FormFiber.norm_sq_eq,
            Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          have hnorm : ((‖FormFiber.coeff (frameCoeff (fun a => chart.L a z)
              (applyFormBar S chart.L j u z)) I J‖ ^ 2 : ℝ) : ℂ) =
              formFrameCoeffIJ chart.L (applyFormBar S chart.L j u) I J z *
                conj (formFrameCoeffIJ chart.L (applyFormBar S chart.L j u) I J z) := by
            rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]; rfl
          rw [hnorm]
          unfold applyFormBar
          rw [formFrameCoeffIJ_applyFormFrame chart.adapted _ u I J hzW,
            cvfieldApplyClosure_ofBar]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        have hswap : ∀ I : MultiIdx n p,
            (∑ j : Fin n, ∑ J : MultiIdx n (r + 1),
              vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z)) =
            ∑ J : MultiIdx n (r + 1), ∑ j : Fin n,
              vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z) :=
          fun I => Finset.sum_comm
        simp_rw [hswap, Finset.sum_mul]
      have hterm2 : (∑ j : Fin n, ∑ k : Fin n,
          fiberMetricInner (S.G z)
            (annihilateBar (fun a => chart.L a z) k (applyFormBar S chart.L j u z))
            (annihilateBar (fun a => chart.L a z) j (applyFormBar S chart.L k u z))) *
          (Real.exp (-φ z) : ℂ) =
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
              conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ) := by
        have hpt : ∀ j k : Fin n,
            fiberMetricInner (S.G z)
              (annihilateBar (fun a => chart.L a z) k (applyFormBar S chart.L j u z))
              (annihilateBar (fun a => chart.L a z) j (applyFormBar S chart.L k u z)) =
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
              vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z) := by
          intro j k
          rw [fiberMetricInner_eq_orthoInner_frameCoeff horth]
          unfold orthoInner
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
          have hc1 := (car.1 horth hst.hp_le k).1 hst.hq_pos hst.hq_le
            (applyFormBar S chart.L j u z) I K
          have hc2 := (car.1 horth hst.hp_le j).1 hst.hq_pos hst.hq_le
            (applyFormBar S chart.L k u z) I K
          change FormFiber.coeff (frameCoeff (fun a => chart.L a z)
            (annihilateBar (fun a => chart.L a z) k (applyFormBar S chart.L j u z))) I K *
            conj (FormFiber.coeff (frameCoeff (fun a => chart.L a z)
              (annihilateBar (fun a => chart.L a z) j (applyFormBar S chart.L k u z))) I K) = _
          rw [hc1, hc2]
          have hp1 : framePrependBar (fun a => chart.L a z) (applyFormBar S chart.L j u z) I k K =
              vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z :=
            formFrameCoeffPrependBar_applyFormBar chart.adapted u I j k K hzW
          have hp2 : framePrependBar (fun a => chart.L a z) (applyFormBar S chart.L k u z) I j K =
              vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z :=
            formFrameCoeffPrependBar_applyFormBar chart.adapted u I k j K hzW
          rw [hp1, hp2]
          have hks : koszulSign p * conj (koszulSign p) = 1 := by
            rw [conj_koszulSign]; exact koszulSign_mul_self p
          calc (koszulSign p * vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) *
                conj (koszulSign p * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
              = (koszulSign p * conj (koszulSign p)) *
                  (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                    conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) := by
                  rw [map_mul]; ring
            _ = _ := by rw [hks, one_mul]
        simp_rw [hpt]
        have hswap_jk : ∀ I K,
            (∑ j : Fin n, ∑ k : Fin n,
              vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) =
            ∑ j : Fin n, ∑ k : Fin n,
              vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z) :=
          fun I K => Finset.sum_comm
        calc (∑ j : Fin n, ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
              vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) *
              (Real.exp (-φ z) : ℂ)
            = (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ k : Fin n, ∑ K : MultiIdx n r,
                vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                  conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) *
                (Real.exp (-φ z) : ℂ) := by
                congr 1
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = (∑ I : MultiIdx n p, ∑ j : Fin n, ∑ K : MultiIdx n r, ∑ k : Fin n,
                vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                  conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) *
                (Real.exp (-φ z) : ℂ) := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
                vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K) z *
                  conj (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)) *
                (Real.exp (-φ z) : ℂ) := by
                congr 1
                refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
          _ = _ := by
                simp_rw [hswap_jk, Finset.sum_mul]
      rw [hterm1, hterm2]
    · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
      have hcl : z ∈ closure S.Ω := subset_closure hz
      have hA_supp : SupportedInClosure S.Ω chart.V (ops.A u) :=
        (supportInClosure_frameOpA_subset S chart.L u).trans hsupp
      have hA0 : (ops.A u) z = 0 := hA_supp.eq_zero_outside hcl hzV
      have hB0 : ∀ I J j,
          vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J) z = 0 :=
        fun I J j => (hB_supp I J j).eq_zero_outside hcl hzV
      have hL0 : ∀ I j k K,
          vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z = 0 :=
        fun I j k K => (hLbar_uPrepend_supp I j k K).eq_zero_outside hcl hzV
      simp [Setting.fiberNormSq, hA0, hB0, hL0]
  -- Step 3: `‖B_φ u‖_φ^2 = ∑_{I,K,j,k} T₁`
  have step3 :
      (S.weightedNormSq φ (ops.B φ u) : ℂ) =
        ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₁ I K j k := by
    have hint_T₁ : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        MeasureTheory.IntegrableOn
          (fun z => deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      fun I K j k => integrableOn_scalarWeighted_cont_W S chart hφ_cont
        (hdelta_cont I j j K) (hdelta_cont I k k K) (Or.inl (hdelta_supp I j j K))
    have hsum_T₁ : (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₁ I K j k) =
        ∫ z in S.Ω,
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            deltaScalar S chart.L φ j (uPrepend I j K) z *
              conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
      unfold T₁ Setting.scalarWeightedInner
      have h1 : ∀ I K j, (∑ k : Fin n,
          ∫ z in S.Ω, deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ k : Fin n, deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K j =>
        (MeasureTheory.integral_finsetSum Finset.univ fun k _ => hint_T₁ I K j k).symm
      have h2 : ∀ I K, (∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ j : Fin n, ∑ k : Fin n, deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K => by
        simp_rw [h1 I K]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₁ I K j k).symm
      have h3 : ∀ I, (∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, deltaScalar S chart.L φ j (uPrepend I j K) z *
            conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
            (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            deltaScalar S chart.L φ j (uPrepend I j K) z *
              conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
              (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I => by
        simp_rw [h2 I]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₁ I K j k).symm
      simp_rw [h3]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_T₁ I K j k).symm
    rw [hsum_T₁]
    unfold Setting.weightedNormSq
    have hcast : ((∫ z in S.Ω, S.fiberNormSq z (ops.B φ u z) * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) =
        ∫ z in S.Ω, ((S.fiberNormSq z (ops.B φ u z) * Real.exp (-φ z) : ℝ) : ℂ) ∂S.dVg :=
      integral_ofReal.symm
    rw [hcast]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzW : z ∈ chart.W
    · have horth := chart.adapted.orthonormal z hzW
      unfold Setting.fiberNormSq
      rw [fiberMetricNormSq_eq_norm_sq_frameCoeff horth, FormFiber.norm_sq_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hnorm : ((‖FormFiber.coeff (frameCoeff (fun a => chart.L a z) (ops.B φ u z)) I K‖ ^ 2 :
          ℝ) : ℂ) =
          formFrameCoeffIJ chart.L (ops.B φ u) I K z *
            conj (formFrameCoeffIJ chart.L (ops.B φ u) I K z) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        rfl
      rw [hnorm]
      have hBcoeff : formFrameCoeffIJ chart.L (ops.B φ u) I K z =
          -koszulSign p * ∑ j : Fin n, deltaScalar S chart.L φ j (uPrepend I j K) z :=
        formFrameCoeffIJ_frameOpB chart.adapted φ u I K hzW
      rw [hBcoeff]
      have hks : (-koszulSign p) * conj (-koszulSign p) = 1 := by
        simp only [map_neg, conj_koszulSign, neg_mul_neg]
        exact koszulSign_mul_self p
      calc ((-koszulSign p * ∑ j : Fin n, deltaScalar S chart.L φ j (uPrepend I j K) z) *
            conj (-koszulSign p * ∑ k : Fin n, deltaScalar S chart.L φ k (uPrepend I k K) z)) *
            (Real.exp (-φ z) : ℂ)
          = ((-koszulSign p) * conj (-koszulSign p)) *
              ((∑ j : Fin n, deltaScalar S chart.L φ j (uPrepend I j K) z) *
                ∑ k : Fin n, conj (deltaScalar S chart.L φ k (uPrepend I k K) z)) *
              (Real.exp (-φ z) : ℂ) := by
              rw [map_mul, map_sum]; ring
        _ = ∑ j : Fin n, ∑ k : Fin n,
              deltaScalar S chart.L φ j (uPrepend I j K) z *
                conj (deltaScalar S chart.L φ k (uPrepend I k K) z) *
                (Real.exp (-φ z) : ℂ) := by
              rw [hks, one_mul, Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
    · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
      have hcl : z ∈ closure S.Ω := subset_closure hz
      have hB_supp : SupportedInClosure S.Ω chart.V (ops.B φ u) :=
        (supportInClosure_frameOpB_subset S chart.L φ u).trans hsupp
      have hB0 : (ops.B φ u) z = 0 := hB_supp.eq_zero_outside hcl hzV
      have hd0 : ∀ I K j, deltaScalar S chart.L φ j (uPrepend I j K) z = 0 := fun I K j =>
        (hdelta_supp I j j K).eq_zero_outside hcl hzV
      simp [Setting.fiberNormSq, hB0, hd0]
  -- Step 4: boundary vanishing of `u_{nK}` and tangential `L̄_k u_{nK}` on `W ∩ bΩ`
  have step4 :
      (∀ (I : MultiIdx n p) (K : MultiIdx n r), ∀ z ∈ chart.W ∩ frontier S.Ω,
        uPrepend I S.normalIdx K z = 0) ∧
      (∀ (I : MultiIdx n p) (K : MultiIdx n r) (k : Fin n), k ≠ S.normalIdx →
        ∀ z ∈ chart.W ∩ frontier S.Ω,
          vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I S.normalIdx K) z = 0) := by
    have hvan : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
        ∀ z ∈ chart.W ∩ frontier S.Ω, uPrepend I S.normalIdx K z = 0 := by
      intro I K z hz
      by_cases hn : S.normalIdx ∈ K.1
      · simp [uPrepend, formFrameCoeffPrependBar, FormFiber.prependBar,
          prependCoeff_succ, formCoeffExt_of_mem _ hn]
      · have hmem : S.normalIdx ∈ (MultiIdx.insert S.normalIdx K hn).1 :=
          MultiIdx.mem_insert_self S.normalIdx K hn
        have hIJ := hbdry I (MultiIdx.insert S.normalIdx K hn) hmem z hz
        have heq : uPrepend I S.normalIdx K z =
            wedgeSign K.1 S.normalIdx *
              formFrameCoeffIJ chart.L u I (MultiIdx.insert S.normalIdx K hn) z := by
          simp [uPrepend, formFrameCoeffPrependBar, FormFiber.prependBar,
            prependCoeff_succ, formCoeffExt_of_notMem _ hn, formFrameCoeffIJ]
        rw [heq, hIJ, mul_zero]
    refine ⟨hvan, fun I K k hk z hz => ?_⟩
    exact (tangentialVanish S chart (huPrepend_ck1 I S.normalIdx K) (hvan I K) k hk z hz).2
  -- Step 5: IBP identity for `T₁`
  have step5 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        T₁ I K j k =
          -S.scalarWeightedInner φ
            (vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)))
            (uPrepend I k K) -
          S.scalarWeightedInner φ
            (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
            (uPrepend I k K) := by
    intro I K j k
    have hibp := (ibpChart S chart).2 φ
      (deltaScalar S chart.L φ j (uPrepend I j K)) (uPrepend I k K)
      hφ1 (hdelta_ck1 I j j K) (huPrepend_ck1 I k K)
      (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K)) k
    have hbdry1 : boundaryIntegral S chart
        (fun z => (chart.L k).applyBar (cplx S.r) z *
          deltaScalar S chart.L φ j (uPrepend I j K) z *
          conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) = 0 := by
      by_cases hk : k = S.normalIdx
      · subst hk
        refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
        rw [step4.1 I K z hz, map_zero, mul_zero, zero_mul]
      · exact (hibp.2.2 hk).1
    have h1 := hibp.1
    rw [hbdry1] at h1
    change S.scalarWeightedInner φ (deltaScalar S chart.L φ j (uPrepend I j K))
        (deltaScalar S chart.L φ k (uPrepend I k K)) = _
    change S.scalarWeightedInner φ
        (vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)))
        (uPrepend I k K) +
      S.scalarWeightedInner φ (deltaScalar S chart.L φ j (uPrepend I j K))
        (deltaScalar S chart.L φ k (uPrepend I k K)) +
      S.scalarWeightedInner φ
        (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
        (uPrepend I k K) = 0 at h1
    linear_combination h1
  -- Step 6: IBP identity for `T₂`
  have step6 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        T₂ I K j k =
          -S.scalarWeightedInner φ
            (deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)))
            (uPrepend I k K) -
          S.scalarWeightedInner φ
            (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
            (uPrepend I k K) := by
    intro I K j k
    have hibp := (ibpChart S chart).2 φ
      (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) (uPrepend I k K)
      hφ1 (hLbar_uPrepend_ck1 I j k K) (huPrepend_ck1 I k K)
      (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K)) j
    have hbdry2 : boundaryIntegral S chart
        (fun z => (chart.L j).apply (cplx S.r) z *
          vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z *
          conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) = 0 := by
      by_cases hj : j = S.normalIdx
      · subst hj
        refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
        by_cases hk : k = S.normalIdx
        · subst hk
          rw [step4.1 I K z hz, map_zero, mul_zero, zero_mul]
        · rw [step4.2 I K k hk z hz, mul_zero, zero_mul, zero_mul]
      · exact (hibp.2.2 hj).2
    have h2 := hibp.2.1
    rw [hbdry2] at h2
    change S.scalarWeightedInner φ
        (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))
        (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K)) = _
    change S.scalarWeightedInner φ
        (deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)))
        (uPrepend I k K) +
      S.scalarWeightedInner φ
        (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))
        (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K)) +
      S.scalarWeightedInner φ
        (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
        (uPrepend I k K) = 0 at h2
    linear_combination h2
  -- Step 7: difference `T₁ - T₂`
  have step7 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        T₁ I K j k - T₂ I K j k =
          S.scalarWeightedInner φ
            (fun z =>
              deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) z -
              vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)) z)
            (uPrepend I k K) +
          S.scalarWeightedInner φ
            (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
            (uPrepend I k K) -
          S.scalarWeightedInner φ
            (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
            (uPrepend I k K) := by
    intro I K j k
    have hδL_cont : ContinuousOn
        (deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)))
        (chart.W ∩ closure S.Ω) :=
      (ckUpToBoundary_deltaScalar_one S chart hφ j
        (ckUpToBoundary_vfieldApplyBarClosure (k := (2 : WithTop ℕ∞)) (l := (3 : WithTop ℕ∞))
          (by norm_num) (by norm_num) (by norm_num)
          S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L k) (huPrepend_ck3 I j K))).continuousOn
    have hLδ_cont : ContinuousOn
        (vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)))
        (chart.W ∩ closure S.Ω) :=
      (ckUpToBoundary_vfieldApplyBarClosure (k := (0 : WithTop ℕ∞)) (l := (1 : WithTop ℕ∞))
        (by norm_num) (by norm_num) (by norm_num)
        S.isOpen_Ω chart.isOpen_W (chart.adapted.smooth_L k)
        (ckUpToBoundary_deltaScalar_one S chart hφ j (huPrepend_ck2 I j K))).continuousOn
    rw [scalarWeightedInner_sub_left_W S chart φ _ _ (uPrepend I k K)
      hφ_cont hδL_cont hLδ_cont (huPrepend_cont I k K)
      (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K)),
      step5 I K j k, step6 I K j k]
    ring
  -- Step 8: IBP rewrite of `-(d̄_k δ_j u_{jK}, u_{kK})_φ`
  have step8 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        -S.scalarWeightedInner φ
            (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
            (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
              uPrepend I j K z)
            (uPrepend I k K) +
          S.scalarWeightedInner φ
            (fun z => ops.divBar k z * uPrepend I j K z)
            (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K)) := by
    intro I K j k
    let f : Cn n → ℂ := fun z => ops.divBar k z * uPrepend I j K z
    have hf_ck1 : CkUpToBoundary 1 S.Ω chart.W f :=
      ckUpToBoundary_mul (hdivBar_ck1 k) (huPrepend_ck1 I j K)
    have hf_supp : SupportedInClosure S.Ω chart.V f :=
      supportedInClosure_mul_right (ops.divBar k) (huPrepend_supp I j K)
    have hibp := (ibpChart S chart).2 φ f (uPrepend I k K)
      hφ1 hf_ck1 (huPrepend_ck1 I k K) (SupportedInClosure.mul_conj_of_left hf_supp _) j
    have hbdry2 : boundaryIntegral S chart
        (fun z => (chart.L j).apply (cplx S.r) z * f z *
          conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) = 0 := by
      by_cases hj : j = S.normalIdx
      · subst hj
        refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
        simp [f, step4.1 I K z hz]
      · exact (hibp.2.2 hj).2
    have h2 := hibp.2.1
    rw [hbdry2] at h2
    have hδf_eq : S.scalarWeightedInner φ (deltaScalar S chart.L φ j f) (uPrepend I k K) =
        S.scalarWeightedInner φ
          (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
          (uPrepend I k K) +
        S.scalarWeightedInner φ
          (fun z => (chart.L j).apply (ops.divBar k) z * uPrepend I j K z)
          (uPrepend I k K) := by
      have hcongr : S.scalarWeightedInner φ (deltaScalar S chart.L φ j f) (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z +
              (chart.L j).apply (ops.divBar k) z * uPrepend I j K z)
            (uPrepend I k K) := by
        refine scalarWeightedInner_congr_W S chart
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (fun _ _ => rfl) (fun z hz => ?_) (fun _ _ => rfl)
        exact deltaScalar_mul_left_eq_on_W_inter_Ω S chart φ j
          (contDiffOn_divFrameBar S chart k) (huPrepend_ck1 I j K) hz.1 hz.2
      rw [hcongr]
      exact scalarWeightedInner_add_left_W S chart φ _ _ (uPrepend I k K)
        hφ_cont ((hdivBar_cont k).mul (hdelta_cont I j j K))
        ((hL_divBar_cont j k).mul (huPrepend_cont I j K)) (huPrepend_cont I k K)
        (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    have hdiv_eq : S.scalarWeightedInner φ (fun z => divFrame S chart j z * f z) (uPrepend I k K) =
        S.scalarWeightedInner φ (fun z => (ops.div j z * ops.divBar k z) * uPrepend I j K z)
          (uPrepend I k K) := by
      refine scalarWeightedInner_congr_W S chart
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (fun _ _ => rfl) (fun z _ => ?_) (fun _ _ => rfl)
      change ops.div j z * (ops.divBar k z * uPrepend I j K z) = _
      ring
    have hcomb_eq : S.scalarWeightedInner φ
        (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
          uPrepend I j K z) (uPrepend I k K) =
        S.scalarWeightedInner φ
          (fun z => (chart.L j).apply (ops.divBar k) z * uPrepend I j K z) (uPrepend I k K) +
        S.scalarWeightedInner φ
          (fun z => (ops.div j z * ops.divBar k z) * uPrepend I j K z) (uPrepend I k K) := by
      have hcongr : S.scalarWeightedInner φ
          (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
            uPrepend I j K z) (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => (chart.L j).apply (ops.divBar k) z * uPrepend I j K z +
              (ops.div j z * ops.divBar k z) * uPrepend I j K z) (uPrepend I k K) := by
        refine scalarWeightedInner_congr_W S chart
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (fun _ _ => rfl) (fun z _ => add_mul _ _ _) (fun _ _ => rfl)
      rw [hcongr]
      exact scalarWeightedInner_add_left_W S chart φ _ _ (uPrepend I k K)
        hφ_cont ((hL_divBar_cont j k).mul (huPrepend_cont I j K))
        (((hdiv_cont j).mul (hdivBar_cont k)).mul (huPrepend_cont I j K))
        (huPrepend_cont I k K)
        (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    rw [hδf_eq, hdiv_eq] at h2
    rw [hcomb_eq]
    linear_combination -h2
  -- Step 9: weighted commutator expansion of `([δ_j, L̄_k] u_{jK}, u_{kK})_φ`
  have step9 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        S.scalarWeightedInner φ
            (fun z =>
              deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) z -
              vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)) z)
            (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z)
            (uPrepend I k K) +
          ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z)
              (uPrepend I k K) -
          ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
              (uPrepend I k K) := by
    intro I K j k
    have hwc := weightedCommutator S chart.adapted hφ (huPrepend_ck2 I j K) j k
    dsimp only at hwc
    let f₁ : Cn n → ℂ :=
      fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z
    let f₂ : Cn n → ℂ :=
      fun z => ∑ m : Fin n, α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z
    let f₃ : Cn n → ℂ :=
      fun z => ∑ m : Fin n, conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z
    have hcongr : S.scalarWeightedInner φ
        (fun z =>
          deltaScalar S chart.L φ j (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) z -
          vfieldApplyBarClosure S.Ω (chart.L k) (deltaScalar S chart.L φ j (uPrepend I j K)) z)
        (uPrepend I k K) =
        S.scalarWeightedInner φ (fun z => (f₁ z + f₂ z) - f₃ z) (uPrepend I k K) := by
      refine scalarWeightedInner_congr_W S chart
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (fun _ _ => rfl) (fun z hz => ?_) (fun _ _ => rfl)
      exact hwc z ⟨hz.1, subset_closure hz.2⟩
    have hlevi_cont : ContinuousOn f₁ (chart.W ∩ closure S.Ω) :=
      (continuousOn_leviMatrixClosureAt_W S chart hφ j k).mul (huPrepend_cont I j K)
    have hsum1_cont : ContinuousOn f₂ (chart.W ∩ closure S.Ω) :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        (hα_cont j k m).mul (hdelta_cont I j m K)
    have hsum2_cont : ContinuousOn f₃ (chart.W ∩ closure S.Ω) :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        (Complex.conjCLE.continuous.comp_continuousOn (hα_cont k j m)).mul
          (hLbar_uPrepend_cont I j m K)
    have hs1 := scalarWeightedInner_sub_left_W S chart φ (fun z => f₁ z + f₂ z) f₃
      (uPrepend I k K) hφ_cont (hlevi_cont.add hsum1_cont) hsum2_cont (huPrepend_cont I k K)
      (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    have hs2 := scalarWeightedInner_add_left_W S chart φ f₁ f₂ (uPrepend I k K) hφ_cont
      hlevi_cont hsum1_cont (huPrepend_cont I k K)
      (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    have hs3 := scalarWeightedInner_finset_sum_left_W S chart φ Finset.univ
      (fun m z => α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z)
      (uPrepend I k K) hφ_cont (fun m _ => (hα_cont j k m).mul (hdelta_cont I j m K))
      (huPrepend_cont I k K) (fun m _ => Or.inr (huPrepend_supp I k K))
    have hs4 := scalarWeightedInner_finset_sum_left_W S chart φ Finset.univ
      (fun m z => conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
      (uPrepend I k K) hφ_cont
      (fun m _ => (Complex.conjCLE.continuous.comp_continuousOn (hα_cont k j m)).mul
        (hLbar_uPrepend_cont I j m K))
      (huPrepend_cont I k K) (fun m _ => Or.inr (huPrepend_supp I k K))
    rw [hcongr, hs1, hs2, hs3, hs4]
  -- Step 10: IBP for `(α^m_{jk} δ_m u_{jK}, u_{kK})_φ`
  have step10 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k m : Fin n),
        S.scalarWeightedInner φ
            (fun z => α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z)
            (uPrepend I k K) =
          -S.scalarWeightedInner φ
            (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
              uPrepend I j K z)
            (uPrepend I k K) -
          S.scalarWeightedInner φ
            (fun z => α j k m z * uPrepend I j K z)
            (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K)) +
          ops.bdryIntegral (fun z =>
            (chart.L m).apply (cplx S.r) z * (α j k m z * uPrepend I j K z) *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := by
    intro I K j k m
    let f : Cn n → ℂ := fun z => α j k m z * uPrepend I j K z
    have hf_ck1 : CkUpToBoundary 1 S.Ω chart.W f :=
      ckUpToBoundary_mul (hα_ck1 j k m) (huPrepend_ck1 I j K)
    have hf_supp : SupportedInClosure S.Ω chart.V f :=
      supportedInClosure_mul_right (α j k m) (huPrepend_supp I j K)
    have hibp := (ibpChart S chart).2 φ f (uPrepend I k K)
      hφ1 hf_ck1 (huPrepend_ck1 I k K) (SupportedInClosure.mul_conj_of_left hf_supp _) m
    have h2 := hibp.2.1
    have hδf_eq : S.scalarWeightedInner φ (deltaScalar S chart.L φ m f) (uPrepend I k K) =
        S.scalarWeightedInner φ
          (fun z => α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z)
          (uPrepend I k K) +
        S.scalarWeightedInner φ
          (fun z => (chart.L m).apply (α j k m) z * uPrepend I j K z)
          (uPrepend I k K) := by
      have hcongr : S.scalarWeightedInner φ (deltaScalar S chart.L φ m f) (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => α j k m z * deltaScalar S chart.L φ m (uPrepend I j K) z +
              (chart.L m).apply (α j k m) z * uPrepend I j K z)
            (uPrepend I k K) := by
        refine scalarWeightedInner_congr_W S chart
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (fun _ _ => rfl) (fun z hz => ?_) (fun _ _ => rfl)
        exact deltaScalar_mul_left_eq_on_W_inter_Ω S chart φ m
          (hα_smooth j k m) (huPrepend_ck1 I j K) hz.1 hz.2
      rw [hcongr]
      exact scalarWeightedInner_add_left_W S chart φ _ _ (uPrepend I k K)
        hφ_cont ((hα_cont j k m).mul (hdelta_cont I j m K))
        ((hL_α_cont j k m).mul (huPrepend_cont I j K)) (huPrepend_cont I k K)
        (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    have hdiv_eq : S.scalarWeightedInner φ (fun z => divFrame S chart m z * f z) (uPrepend I k K) =
        S.scalarWeightedInner φ (fun z => (ops.div m z * α j k m z) * uPrepend I j K z)
          (uPrepend I k K) := by
      refine scalarWeightedInner_congr_W S chart
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
        (fun _ _ => rfl) (fun z _ => ?_) (fun _ _ => rfl)
      change ops.div m z * (α j k m z * uPrepend I j K z) = _
      ring
    have hcomb_eq : S.scalarWeightedInner φ
        (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
          uPrepend I j K z) (uPrepend I k K) =
        S.scalarWeightedInner φ
          (fun z => (chart.L m).apply (α j k m) z * uPrepend I j K z) (uPrepend I k K) +
        S.scalarWeightedInner φ
          (fun z => (ops.div m z * α j k m z) * uPrepend I j K z) (uPrepend I k K) := by
      have hcongr : S.scalarWeightedInner φ
          (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
            uPrepend I j K z) (uPrepend I k K) =
          S.scalarWeightedInner φ
            (fun z => (chart.L m).apply (α j k m) z * uPrepend I j K z +
              (ops.div m z * α j k m z) * uPrepend I j K z) (uPrepend I k K) := by
        refine scalarWeightedInner_congr_W S chart
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (SupportedInClosure.mul_conj_of_right _ (huPrepend_supp I k K))
          (fun _ _ => rfl) (fun z _ => add_mul _ _ _) (fun _ _ => rfl)
      rw [hcongr]
      exact scalarWeightedInner_add_left_W S chart φ _ _ (uPrepend I k K)
        hφ_cont ((hL_α_cont j k m).mul (huPrepend_cont I j K))
        (((hdiv_cont m).mul (hα_cont j k m)).mul (huPrepend_cont I j K))
        (huPrepend_cont I k K)
        (Or.inr (huPrepend_supp I k K)) (Or.inr (huPrepend_supp I k K))
    rw [hδf_eq, hdiv_eq] at h2
    rw [hcomb_eq]
    dsimp only [ops]
    rw [frameOps_bdryIntegral]
    linear_combination h2
  -- Step 11: evaluation of the boundary term in Step 10
  have step11 :
      ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        (∑ m : Fin n,
          ops.bdryIntegral (fun z =>
            (chart.L m).apply (cplx S.r) z * (α j k m z * uPrepend I j K z) *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))) =
        if j ≠ S.normalIdx ∧ k ≠ S.normalIdx then
          ops.bdryIntegral (fun z =>
            leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
        else 0 := by
    intro I K j k
    dsimp only [ops]
    simp only [frameOps_bdryIntegral]
    rw [Finset.sum_eq_single S.normalIdx]
    · by_cases hj : j = S.normalIdx
      · subst hj
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
        simp [step4.1 I K z hz]
      · by_cases hk : k = S.normalIdx
        · subst hk
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
          simp [step4.1 I K z hz]
        · simp only [hj, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          refine boundaryIntegral_congr_frontier S chart fun z hz => ?_
          have hnr := chart.adapted.apply_normal_eq_nu_r hz.1
          have hlevi := (leviFrame chart.adapted).1 j k hj hk z hz.1
          dsimp only at hlevi
          rw [hnr]
          calc (nu_r S chart.L z : ℂ) * (α j k S.normalIdx z * uPrepend I j K z) *
                conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)
              = ((nu_r S chart.L z : ℂ) * α j k S.normalIdx z) * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) := by ring
            _ = _ := by rw [← hlevi]
    · intro m _ hm
      refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
      rw [chart.adapted.tangential m hm z hz.1, zero_mul, zero_mul, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ S.normalIdx) hnot
  -- Step 12: identification of the Levi–Hessian term with `∫_Ω H_q(φ)(u) e^{-φ} dV_g`
  have step12 :
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z)
          (uPrepend I k K)) =
        ((∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) := by
    have hint : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        MeasureTheory.IntegrableOn
          (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z *
            conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
      fun I K j k => integrableOn_scalarWeighted_cont_W S chart hφ_cont
        ((continuousOn_leviMatrixClosureAt_W S chart hφ j k).mul (huPrepend_cont I j K))
        (huPrepend_cont I k K) (Or.inr (huPrepend_supp I k K))
    have hsum_int :
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          S.scalarWeightedInner φ
            (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z)
            (uPrepend I k K)) =
          ∫ z in S.Ω,
            (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
              leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z *
                conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
      unfold Setting.scalarWeightedInner
      have h1 : ∀ I K j, (∑ k : Fin n,
          ∫ z in S.Ω, leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k *
            uPrepend I j K z * conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ k : Fin n,
            leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K j =>
        (MeasureTheory.integral_finsetSum Finset.univ fun k _ => hint I K j k).symm
      have h2 : ∀ I K, (∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k *
            uPrepend I j K z * conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ j : Fin n, ∑ k : Fin n,
            leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I K => by
        simp_rw [h1 I K]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint I K j k).symm
      have h3 : ∀ I, (∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          ∫ z in S.Ω, leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k *
            uPrepend I j K z * conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg) =
          ∫ z in S.Ω, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z *
              conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ) ∂S.dVg := fun I => by
        simp_rw [h2 I]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint I K j k).symm
      simp_rw [h3]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun K _ =>
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint I K j k).symm
    have hcast : ((∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) =
        ∫ z in S.Ω, ((HqForm φ chart.L u z * Real.exp (-φ z) : ℝ) : ℂ) ∂S.dVg :=
      integral_ofReal.symm
    rw [hsum_int, hcast]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzW : z ∈ chart.W
    · obtain ⟨hmat, hherm⟩ := leviMatrixClosureAt_eq_leviMatrixAt_of_mem_open S chart hφ hzW hz
      have hHq : ((HqForm φ chart.L u z : ℝ) : ℂ) =
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            leviMatrixAt φ (fun a => chart.L a z) z j k * uPrepend I j K z *
              conj (uPrepend I k K z) := by
        change ((HqOfMatrix (leviMatrixAt φ (fun a => chart.L a z) z)
          (frameCoeff (fun a => chart.L a z) (u z)) : ℝ) : ℂ) = _
        exact HqOfMatrix_eq_cplx_sum_of_isHermitian hherm _
      rw [Complex.ofReal_mul, hHq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmat]
    · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
      have hcl : z ∈ closure S.Ω := subset_closure hz
      have hu0 : u z = 0 := hsupp.eq_zero_outside hcl hzV
      have hp0 : ∀ I j K, uPrepend I j K z = 0 := fun I j K =>
        (huPrepend_supp I j K).eq_zero_outside hcl hzV
      have hHq0 : HqForm φ chart.L u z = 0 := by
        change Hq φ (fun a => chart.L a z) z (u z) = 0
        rw [hu0, Hq_zero_right]
      simp [hp0, hHq0]
  -- Step 13: sum Steps 7–11 over `I, K, j, k` and combine with Steps 2–3 and Step 12
  have step13 :
      ((S.weightedNormSq φ (ops.A u) : ℂ) + (S.weightedNormSq φ (ops.B φ u) : ℂ)) =
        (BChartWeighted S chart φ u : ℂ) +
          ((∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) +
          L_φ + R_φ := by
    have hcomb_term : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
        T₁ I K j k - T₂ I K j k =
          S.scalarWeightedInner φ
            (fun z => leviMatrixClosureAt S.Ω φ (fun a => chart.L a z) z j k * uPrepend I j K z)
            (uPrepend I k K) +
          (if j ≠ S.normalIdx ∧ k ≠ S.normalIdx then
            ops.bdryIntegral (fun z =>
              leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
          else 0) +
          S.scalarWeightedInner φ
            (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
            (uPrepend I k K) +
          S.scalarWeightedInner φ
            (fun z => ops.divBar k z * uPrepend I j K z)
            (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K)) +
          S.scalarWeightedInner φ
            (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
              uPrepend I j K z)
            (uPrepend I k K) -
          ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
                uPrepend I j K z)
              (uPrepend I k K) -
          ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => α j k m z * uPrepend I j K z)
              (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K)) -
          ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
              (uPrepend I k K) := by
      intro I K j k
      rw [step7 I K j k,
        sub_eq_add_neg _ (S.scalarWeightedInner φ
          (fun z => ops.divBar k z * deltaScalar S chart.L φ j (uPrepend I j K) z)
          (uPrepend I k K)),
        step8 I K j k, step9 I K j k]
      simp_rw [step10 I K j k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
      rw [step11 I K j k]
      ring
    have hsum_comb :
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
          (T₁ I K j k - T₂ I K j k)) =
          ((∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg : ℝ) : ℂ) + L_φ + R_φ := by
      simp_rw [hcomb_term]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [step12]
      have hL_eq :
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            if j ≠ S.normalIdx ∧ k ≠ S.normalIdx then
              ops.bdryIntegral (fun z =>
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
            else 0) = L_φ := by
        have hjk_erase : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
            (∑ j : Fin n, ∑ k : Fin n,
              if j ≠ S.normalIdx ∧ k ≠ S.normalIdx then
                ops.bdryIntegral (fun z =>
                  leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                    conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
              else 0) =
            ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
              boundaryIntegral S chart (fun z =>
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := by
          intro I K
          have h1 : ∀ j : Fin n,
              (∑ k : Fin n,
                if j ≠ S.normalIdx ∧ k ≠ S.normalIdx then
                  ops.bdryIntegral (fun z =>
                    leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                      conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
                else 0) =
              if j ≠ S.normalIdx then
                ∑ k ∈ Finset.univ.erase S.normalIdx,
                  boundaryIntegral S chart (fun z =>
                    leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                      conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
              else 0 := by
            intro j
            by_cases hj : j = S.normalIdx
            · simp [hj]
            · simp only [hj, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
              rw [← Finset.sum_filter]
              have hflt : (Finset.univ.filter fun k : Fin n => k ≠ S.normalIdx) =
                  Finset.univ.erase S.normalIdx := by
                ext k; simp [and_comm]
              rw [hflt]
              rfl
          simp_rw [h1]
          rw [← Finset.sum_filter]
          have hflt : (Finset.univ.filter fun j : Fin n => j ≠ S.normalIdx) =
              Finset.univ.erase S.normalIdx := by
            ext j; simp [and_comm]
          rw [hflt]
        simp_rw [hjk_erase]
        have hlevi_cont : ∀ j k : Fin n,
            ContinuousOn (fun z => leviMatrixInFrame S.r chart.L z j k)
              (chart.W ∩ frontier S.Ω) := by
          intro j k
          simp only [leviMatrixInFrame, leviMatrixAt, Matrix.of_apply, leviAt_def]
          refine continuousOn_finsetSum Finset.univ fun a _ =>
            continuousOn_finsetSum Finset.univ fun b _ => ?_
          have hddr : ContDiffOn ℝ ∞ (dz a (dzbar b (cplx S.r))) chart.W :=
            ((Complex.ofRealCLM.contDiff.comp S.isDef.smooth).contDiffOn.dzbar
              chart.isOpen_W b).dz chart.isOpen_W a
          have hLa : ContDiffOn ℝ ∞ (fun z => chart.L j z a) chart.W :=
            (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a
          have hLb : ContDiffOn ℝ ∞ (fun z => chart.L k z b) chart.W :=
            (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L k) b
          exact ((((hddr.continuousOn.mono Set.inter_subset_left).mul
            (hLa.continuousOn.mono Set.inter_subset_left)).mul
            (Complex.conjCLE.continuous.comp_continuousOn
              (hLb.continuousOn.mono Set.inter_subset_left))))
        have hexp_cont : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ))
            (chart.W ∩ frontier S.Ω) :=
          Complex.continuous_ofReal.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn
              (hφ_cont.neg.mono fun z hz => ⟨hz.1, frontier_subset_closure hz.2⟩))
        have hsub_fr : chart.W ∩ frontier S.Ω ⊆ chart.W ∩ closure S.Ω := fun z hz =>
          ⟨hz.1, frontier_subset_closure hz.2⟩
        have hterm_cont : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
            ContinuousOn (fun z =>
              leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))
              (chart.W ∩ frontier S.Ω) := fun I K j k =>
          (((hlevi_cont j k).mul ((huPrepend_cont I j K).mono hsub_fr)).mul
            (Complex.conjCLE.continuous.comp_continuousOn ((huPrepend_cont I k K).mono hsub_fr))).mul
            hexp_cont
        have hterm_supp : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j k : Fin n),
            SupportedInClosure S.Ω chart.V (fun z =>
              leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := fun I K j k =>
          supportedInClosure_mul_left
            (supportedInClosure_mul_left
              (supportedInClosure_mul_right _ (huPrepend_supp I j K)) _) _
        have h1 : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (j : Fin n),
            (∑ k ∈ Finset.univ.erase S.normalIdx,
              boundaryIntegral S chart (fun z =>
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))) =
            boundaryIntegral S chart (fun z =>
              ∑ k ∈ Finset.univ.erase S.normalIdx,
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := fun I K j =>
          boundaryIntegral_finset_sum S chart _ _ (fun k _ => hterm_cont I K j k)
            (fun k _ => hterm_supp I K j k)
        have h2 : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
            (∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
              boundaryIntegral S chart (fun z =>
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))) =
            boundaryIntegral S chart (fun z =>
              ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := fun I K => by
          simp_rw [h1 I K]
          exact boundaryIntegral_finset_sum S chart _ _
            (fun j _ => continuousOn_finsetSum _ fun k _ => hterm_cont I K j k)
            (fun j _ => supportedInClosure_finset_sum S.Ω chart.V _ _
              fun k _ => hterm_supp I K j k)
        have h3 : ∀ (I : MultiIdx n p),
            (∑ K : MultiIdx n r, ∑ j ∈ Finset.univ.erase S.normalIdx,
                ∑ k ∈ Finset.univ.erase S.normalIdx,
              boundaryIntegral S chart (fun z =>
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ))) =
            boundaryIntegral S chart (fun z =>
              ∑ K : MultiIdx n r, ∑ j ∈ Finset.univ.erase S.normalIdx,
                ∑ k ∈ Finset.univ.erase S.normalIdx,
                leviMatrixInFrame S.r chart.L z j k * uPrepend I j K z *
                  conj (uPrepend I k K z) * (Real.exp (-φ z) : ℂ)) := fun I => by
          simp_rw [h2 I]
          exact boundaryIntegral_finset_sum S chart _ _
            (fun K _ => continuousOn_finsetSum _ fun j _ =>
              continuousOn_finsetSum _ fun k _ => hterm_cont I K j k)
            (fun K _ => supportedInClosure_finset_sum S.Ω chart.V _ _ fun j _ =>
              supportedInClosure_finset_sum S.Ω chart.V _ _ fun k _ => hterm_supp I K j k)
        simp_rw [h3]
        rw [boundaryIntegral_finset_sum S chart _ _
          (fun I _ => continuousOn_finsetSum _ fun K _ =>
            continuousOn_finsetSum _ fun j _ =>
              continuousOn_finsetSum _ fun k _ => hterm_cont I K j k)
          (fun I _ => supportedInClosure_finset_sum S.Ω chart.V _ _ fun K _ =>
            supportedInClosure_finset_sum S.Ω chart.V _ _ fun j _ =>
              supportedInClosure_finset_sum S.Ω chart.V _ _ fun k _ => hterm_supp I K j k)]
        change boundaryIntegral S chart _ = ops.bdryIntegral _
        rw [frameOps_bdryIntegral]
        refine boundaryIntegral_congr_frontier S chart fun z _ => ?_
        simp only [Finset.sum_mul]
        rfl
      have hRa :
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            S.scalarWeightedInner φ
              (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
              (uPrepend I k K)) = R_a := rfl
      have hRb :
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            S.scalarWeightedInner φ
              (fun z => ops.divBar k z * uPrepend I j K z)
              (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K))) = R_b := rfl
      have hRc :
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
            S.scalarWeightedInner φ
              (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
                uPrepend I j K z)
              (uPrepend I k K)) = R_c := rfl
      have hRd :
          (-∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
                uPrepend I j K z)
              (uPrepend I k K)) = R_d := rfl
      have hRe :
          (-∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => α j k m z * uPrepend I j K z)
              (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K))) = R_e := rfl
      have hRf :
          (-∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            S.scalarWeightedInner φ
              (fun z => conj (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
              (uPrepend I k K)) = R_f := rfl
      rw [hL_eq, hRa, hRb, hRc,
        neg_eq_iff_eq_neg.mp hRd, neg_eq_iff_eq_neg.mp hRe, neg_eq_iff_eq_neg.mp hRf]
      dsimp only [R_φ]
      ring
    calc ((S.weightedNormSq φ (ops.A u) : ℂ) + (S.weightedNormSq φ (ops.B φ u) : ℂ))
        = (BChartWeighted S chart φ u : ℂ) +
            ((∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₁ I K j k) -
              (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n, T₂ I K j k)) := by
            rw [step2, step3]; ring
      _ = (BChartWeighted S chart φ u : ℂ) +
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
              (T₁ I K j k - T₂ I K j k) := by
            simp only [Finset.sum_sub_distrib]
      _ = _ := by rw [hsum_comb]; ring
  exact step13

end Catlin.C87

import Catlin.C87.W5a.Q
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5a.HqEigen
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.BasicWeighted
import Catlin.C87.W5b.HessianFrame
import Catlin.C87.W5b.DpqChar

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section Thm21Helpers

private lemma cn_sum_apply_aux {n : ℕ} (s : Finset (Fin n)) (v : Fin n → Cn n) (j : Fin n) :
    (∑ l ∈ s, v l) j = ∑ l ∈ s, v l j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private lemma Hq_eq_of_isOrthonormalAt {n p q : ℕ} (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {G : Matrix (Fin n) (Fin n) ℂ} {L L' : Fin n → Cn n}
    (hL : IsOrthonormalAt G L) (hL' : IsOrthonormalAt G L')
    {lam : Cn n → ℝ} {z : Cn n}
    (hlam : ∃ U₀ : Set (Cn n), IsOpen U₀ ∧ z ∈ U₀ ∧ ContDiffOn ℝ 2 lam U₀)
    (f : FormFiber n p q) :
    Hq lam L' z f = Hq lam L z f := by
  let M : Matrix (Fin n) (Fin n) ℂ := frameMatrix L
  let M' : Matrix (Fin n) (Fin n) ℂ := frameMatrix L'
  have hM_det : M.det ≠ 0 := hL.det_frameMatrix_ne_zero
  let A : Matrix (Fin n) (Fin n) ℂ := M⁻¹ * M'
  let U : Matrix (Fin n) (Fin n) ℂ := A.transpose
  have hMA : M * A = M' := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det.isUnit, Matrix.one_mul]
  have hL'_eq : ∀ a : Fin n, L' a = ∑ j : Fin n, U a j • L j := by
    intro a
    apply Cn.ext
    intro i
    rw [cn_sum_apply_aux]
    have hMA_ia : (M * A) i a = M' i a := congrFun (congrFun hMA i) a
    change M' i a = ∑ j : Fin n, (U a j • L j) i
    rw [← hMA_ia, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change M i j * A j a = U a j * L j i
    dsimp only [U, M, frameMatrix, Matrix.transpose_apply]
    ring
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hmL : M.transpose * G * M.map conj = 1 := (isOrthonormalAt_iff_matrix G L).mp hL
    have hmL' : M'.transpose * G * M'.map conj = 1 := (isOrthonormalAt_iff_matrix G L').mp hL'
    have htr : M'.transpose = U * M.transpose := by
      rw [← hMA, Matrix.transpose_mul]
    have hconj : M'.map conj = (M.map conj) * (A.map conj) := by
      rw [← hMA, Matrix.map_mul]
    have hUconj : U.conjTranspose = A.map conj := by
      ext i j
      rfl
    rw [hUconj]
    calc U * A.map conj
        = U * 1 * A.map conj := by rw [Matrix.mul_one]
      _ = U * (M.transpose * G * M.map conj) * A.map conj := by rw [hmL]
      _ = (U * M.transpose) * G * (M.map conj * A.map conj) := by
          simp only [Matrix.mul_assoc]
      _ = M'.transpose * G * M'.map conj := by rw [← htr, ← hconj]
      _ = 1 := hmL'
  exact ((HqEigen hp hq1 hqn hL hlam).1 U L' hU_mem hL'_eq).1 f

private lemma leviMatrixAt_congr_of_eventuallyEq {n : ℕ} {lam₁ lam₂ : Cn n → ℝ} {z : Cn n}
    (h : lam₁ =ᶠ[nhds z] lam₂) (L : Fin n → Cn n) :
    leviMatrixAt lam₁ L z = leviMatrixAt lam₂ L z := by
  obtain ⟨O, hO_eq, hO_open, hzO⟩ := eventually_nhds_iff.mp h
  have hdzbar : ∀ b : Fin n, dzbar b (cplx lam₁) =ᶠ[nhds z] dzbar b (cplx lam₂) := by
    intro b
    filter_upwards [hO_open.mem_nhds hzO] with w hw
    have hcplx : cplx lam₁ =ᶠ[nhds w] cplx lam₂ := by
      filter_upwards [hO_open.mem_nhds hw] with y hy
      exact congrArg (fun r : ℝ => (r : ℂ)) (hO_eq y hy)
    exact dzbar_congr_of_eventuallyEq hcplx b
  ext j k
  simp only [leviMatrixAt, Matrix.of_apply, leviAt_def]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dz_congr_of_eventuallyEq (hdzbar b) a]

private lemma Hq_congr_of_eventuallyEq {n p q : ℕ} {lam₁ lam₂ : Cn n → ℝ} {z : Cn n}
    (h : lam₁ =ᶠ[nhds z] lam₂) (L : Fin n → Cn n) (f : FormFiber n p q) :
    Hq lam₁ L z f = Hq lam₂ L z f := by
  simp only [Hq, leviMatrixAt_congr_of_eventuallyEq h L]

private lemma leviMatrixClosureAt_eq_leviMatrixAt_of_mem_open {n : ℕ} (S : Setting n)
    (lam : Cn n → ℝ) (L : Fin n → Cn n) {z : Cn n} (hzΩ : z ∈ S.Ω) :
    leviMatrixClosureAt S.Ω lam L z = leviMatrixAt lam L z := by
  have hdzbar : ∀ b : Fin n, dzbarClosure S.Ω b (cplx lam) =ᶠ[nhds z] dzbar b (cplx lam) := by
    intro b
    filter_upwards [S.isOpen_Ω.mem_nhds hzΩ] with w hw
    exact dzbarClosure_eq_of_mem_open S.isOpen_Ω b (cplx lam) hw
  ext j k
  simp only [leviMatrixClosureAt, leviMatrixAt, Matrix.of_apply, leviAt_def]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dzClosure_eq_of_mem_open S.isOpen_Ω a _ hzΩ, dz_congr_of_eventuallyEq (hdzbar b) a]

private lemma HqClosure_eq_Hq_of_mem_open {n p q : ℕ} (S : Setting n)
    (lam : Cn n → ℝ) (L : Fin n → Cn n) {z : Cn n} (hzΩ : z ∈ S.Ω) (f : FormFiber n p q) :
    HqClosure S lam L z f = Hq lam L z f := by
  simp only [HqClosure, Hq, leviMatrixClosureAt_eq_leviMatrixAt_of_mem_open S lam L hzΩ]

private lemma fderiv_ofReal_comp' {n : ℕ} {ψ : ℝ → ℝ} {lam : Cn n → ℝ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) (v : Cn n) :
    fderiv ℝ (fun y => (ψ (lam y) : ℂ)) z v =
      ((deriv ψ (lam z) : ℝ) : ℂ) * fderiv ℝ (cplx lam) z v := by
  have h1 : HasFDerivAt (fun y => ψ (lam y)) (deriv ψ (lam z) • fderiv ℝ lam z) z :=
    hψ.hasDerivAt.comp_hasFDerivAt z hlam.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (ψ (lam y) : ℂ))
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (deriv ψ (lam z) • fderiv ℝ lam z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (cplx lam) ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ lam z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hlam.hasFDerivAt
  rw [h2.fderiv, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change ((deriv ψ (lam z) * fderiv ℝ lam z v : ℝ) : ℂ) =
    ((deriv ψ (lam z) : ℝ) : ℂ) * ((fderiv ℝ lam z v : ℝ) : ℂ)
  exact Complex.ofReal_mul _ _

private lemma dz_ofReal_comp' {n : ℕ} {ψ : ℝ → ℝ} {lam : Cn n → ℝ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) (a : Fin n) :
    dz a (fun y => (ψ (lam y) : ℂ)) z =
      ((deriv ψ (lam z) : ℝ) : ℂ) * dz a (cplx lam) z := by
  simp only [dz, dzDir, fderiv_ofReal_comp' hψ hlam]
  ring

private lemma vfieldApply_ofReal_comp' {n : ℕ} (L : VField n) {ψ : ℝ → ℝ} {lam : Cn n → ℝ}
    {z : Cn n} (hψ : DifferentiableAt ℝ ψ (lam z)) (hlam : DifferentiableAt ℝ lam z) :
    L.apply (cplx (ψ ∘ lam)) z = ((deriv ψ (lam z) : ℝ) : ℂ) * L.apply (cplx lam) z := by
  simp only [VField.apply_def, Function.comp_def]
  simp_rw [dz_ofReal_comp' hψ hlam]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma vfieldApply_congr_of_eventuallyEq {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) : L.apply f z = L.apply g z := by
  simp only [VField.apply_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dz_congr_of_eventuallyEq h a]

private lemma continuousOn_vfieldApplyClosure_of_ck1' {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) (hL : ContDiffOn ℝ ∞ L chart.W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f) :
    ContinuousOn (vfieldApplyClosure S.Ω L f) (chart.W ∩ closure S.Ω) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U := chart.W ∩ U'
  have hU : IsOpen U := chart.isOpen_W.inter hU'
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub hz⟩
  have hgU : ContDiffOn ℝ 1 g U := hg.mono Set.inter_subset_right
  have heqU : Set.EqOn g f (U ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hcont_g : ContinuousOn (L.apply g) (chart.W ∩ closure S.Ω) := by
    have hfd : ContinuousOn (fderiv ℝ g) U := hgU.continuousOn_fderiv_of_isOpen hU le_rfl
    have heq_a : L.apply g = fun z => ∑ a : Fin n, L z a * dz a g z := rfl
    rw [heq_a]
    refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mono hsubU
    have hLa : ContinuousOn (fun z => L z a) U :=
      (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).continuousOn
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
    have hdz : ContinuousOn (dz a g) U :=
      continuousOn_const.mul (he1.sub (continuousOn_const.mul he2))
    exact hLa.mul hdz
  refine hcont_g.congr fun z hz => ?_
  exact vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU L hgU heqU (hsubU hz) hz.2

private lemma continuousOn_vfieldApplyBarClosure_of_ck1' {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) (hL : ContDiffOn ℝ ∞ L chart.W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f) :
    ContinuousOn (vfieldApplyBarClosure S.Ω L f) (chart.W ∩ closure S.Ω) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U := chart.W ∩ U'
  have hU : IsOpen U := chart.isOpen_W.inter hU'
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub hz⟩
  have hgU : ContDiffOn ℝ 1 g U := hg.mono Set.inter_subset_right
  have heqU : Set.EqOn g f (U ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hcont_g : ContinuousOn (L.applyBar g) (chart.W ∩ closure S.Ω) := by
    have hfd : ContinuousOn (fderiv ℝ g) U := hgU.continuousOn_fderiv_of_isOpen hU le_rfl
    have heq_b : L.applyBar g = fun z => ∑ a : Fin n, conj (L z a) * dzbar a g z := rfl
    rw [heq_b]
    refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mono hsubU
    have hLa : ContinuousOn (fun z => conj (L z a)) U :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).continuousOn)
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
    have hdzb : ContinuousOn (dzbar a g) U :=
      continuousOn_const.mul (he1.add (continuousOn_const.mul he2))
    exact hLa.mul hdzb
  refine hcont_g.congr fun z hz => ?_
  exact vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU L hgU heqU (hsubU hz) hz.2

private lemma continuousOn_leviMatrixInFrame_of_contDiffOn {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {U : Set (Cn n)} (hU : IsOpen U)
    (hsub : chart.W ∩ closure S.Ω ⊆ U) {g : Cn n → ℝ} (hg : ContDiffOn ℝ 2 g U)
    (j k : Fin n) :
    ContinuousOn (fun z => leviMatrixInFrame g chart.L z j k) (chart.W ∩ closure S.Ω) := by
  have hgc : ContDiffOn ℝ 2 (cplx g) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hg
  have hdzb : ∀ b : Fin n, ContDiffOn ℝ 1 (dzbar b (cplx g)) U := fun b => by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (cplx g)) U :=
      hgc.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h1 : ContDiffOn ℝ 1 (fun z => fderiv ℝ (cplx g) z (Cn.e b)) U :=
      hfd.clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ 1 (fun z => fderiv ℝ (cplx g) z (Complex.I • Cn.e b)) U :=
      hfd.clm_apply contDiffOn_const
    exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul h2))
  have hdd : ∀ a b : Fin n, ContinuousOn (dz a (dzbar b (cplx g))) (chart.W ∩ closure S.Ω) := by
    intro a b
    have hfd : ContinuousOn (fderiv ℝ (dzbar b (cplx g))) U :=
      (hdzb b).continuousOn_fderiv_of_isOpen hU le_rfl
    have h1 : ContinuousOn (fun z => fderiv ℝ (dzbar b (cplx g)) z (Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
    have h2 : ContinuousOn (fun z => fderiv ℝ (dzbar b (cplx g)) z (Complex.I • Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
    exact (continuousOn_const.mul (h1.sub (continuousOn_const.mul h2))).mono hsub
  have hL : ∀ m c : Fin n, ContinuousOn (fun z => chart.L m z c) (chart.W ∩ closure S.Ω) :=
    fun m c => (((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L m) c).mono
      Set.inter_subset_left).continuousOn
  simp only [leviMatrixInFrame, leviMatrixAt, Matrix.of_apply, leviAt_def]
  refine continuousOn_finsetSum Finset.univ fun a _ =>
    continuousOn_finsetSum Finset.univ fun b _ => ?_
  exact ((hdd a b).mul (hL j a)).mul
    (Complex.conjCLE.continuous.comp_continuousOn (hL k b))

private lemma continuousOn_formFrameCoeffPrependBar {n p r : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {u : PQForm n p (r + 1)} (hu : SmoothOnClosure S.Ω u)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n r) :
    ContinuousOn (formFrameCoeffPrependBar chart.L u I j K) (chart.W ∩ closure S.Ω) := by
  have hcu : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
    smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
      (hu.mono_set (Set.subset_univ chart.W))
  have hcuIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n (r + 1)),
      CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffIJ chart.L u I' J') := fun I' J' =>
    CkUpToBoundary.of_le ((formSmoothUpToBoundary_iff S.Ω chart.W _).mpr hcu I' J') (by norm_num)
  by_cases hj : j ∈ K.1
  · have h0 : formFrameCoeffPrependBar chart.L u I j K = 0 := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_mem _ hj]
    rw [h0]
    exact continuousOn_const
  · have h1 : formFrameCoeffPrependBar chart.L u I j K =
        fun z => wedgeSign K.1 j • formFrameCoeffIJ chart.L u I (MultiIdx.insert j K hj) z := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
        prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
    rw [h1]
    exact (hcuIJ I (MultiIdx.insert j K hj)).continuousOn.const_smul (wedgeSign K.1 j)

private lemma continuousOn_HqForm_of_contDiffOn {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {U : Set (Cn n)} (hU : IsOpen U)
    (hsub : chart.W ∩ closure S.Ω ⊆ U) {g : Cn n → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {u : PQForm n p q} (hu : SmoothOnClosure S.Ω u) :
    ContinuousOn (HqForm g chart.L u) (chart.W ∩ closure S.Ω) := by
  cases q with
  | zero =>
    have h0 : HqForm g chart.L u = 0 := by
      funext z
      simp [HqForm, HqInFrame]
    rw [h0]
    exact continuousOn_const
  | succ r =>
    have hmat := continuousOn_leviMatrixInFrame_of_contDiffOn S chart hU hsub hg
    have hpre := fun I j K => continuousOn_formFrameCoeffPrependBar S chart hu I j K
    change ContinuousOn (fun z =>
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n r, ∑ j : Fin n, ∑ k : Fin n,
        leviMatrixInFrame g chart.L z j k * formFrameCoeffPrependBar chart.L u I j K z *
          conj (formFrameCoeffPrependBar chart.L u I k K z)).re) (chart.W ∩ closure S.Ω)
    refine Complex.reCLM.continuous.comp_continuousOn ?_
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun K _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun k _ => ?_
    exact ((hmat j k).mul (hpre I j K)).mul
      (Complex.conjCLE.continuous.comp_continuousOn (hpre I k K))

private lemma supportInClosure_dbar_subset' {n p q : ℕ} (S : Setting n) (v : PQForm n p q) :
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

private lemma supportedInClosure_vfieldApplyBarClosure' {n : ℕ} (S : Setting n)
    (L : VField n) (V : Set (Cn n)) {f : Cn n → ℂ} (hf : SupportedInClosure S.Ω V f) :
    SupportedInClosure S.Ω V (vfieldApplyBarClosure S.Ω L f) := by
  have heq : vfieldApplyBarClosure S.Ω L f = cvfieldApplyClosure S.Ω (CVField.ofBar L) f := by
    funext z; rw [cvfieldApplyClosure_ofBar]
  rw [heq]
  exact (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar L) f).trans hf

private lemma integrableOn_weightedNormSq_of_ck0 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    {w : PQForm n p q} (hw_cont : CkOnClosure 0 S.Ω w)
    (hw_supp : SupportedInClosure S.Ω chart.V w) :
    MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (w z) * Real.exp (-φ z)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hnorm_cont : ContinuousOn (fun z => S.fiberNormSq z (w z)) (closure S.Ω) :=
    Complex.reCLM.continuous.comp_continuousOn
      (S.continuousOn_fiberInner_of_continuousOn hw_cont.continuousOn hw_cont.continuousOn)
  have hexp : ContinuousOn (fun z => Real.exp (-φ z)) (chart.W ∩ closure S.Ω) :=
    Real.continuous_exp.comp_continuousOn hφ.neg
  have hcontW : ContinuousOn (fun z => S.fiberNormSq z (w z) * Real.exp (-φ z))
      (chart.W ∩ closure S.Ω) :=
    (hnorm_cont.mono Set.inter_subset_right).mul hexp
  have hsupp_cplx : SupportedInClosure S.Ω chart.V (fun z => (‖w z‖ : ℂ)) := by
    refine (closure_mono ?_).trans hw_supp
    rintro z ⟨hzcl, hne⟩
    refine ⟨hzcl, fun hw0 => hne ?_⟩
    simp [hw0]
  exact continuousOn_closure_of_continuousOn_W S chart hsupp_cplx
    (fun z _ h0 => by
      have hw0 : w z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
      simp [Setting.fiberNormSq, hw0])
    hcontW

end Thm21Helpers

/-- [c87:thm:2.1] Repaired Theorem 2.1: `∫_Ω H_q(λ)(u) dV_g + B_𝒱(u) ≤ C_1 Q(u, u) + C_2 ‖u‖^2` with universal `C_1 = 24 e^{1 + e/6}` and weight-independent `C_2 = 6 e^{1 + e/6} C_0(𝒱, n, p, q)` when `H_q(λ)(z, u(z)) ≥ 0` on `V ∩ Ω̄`. -/
theorem thm21 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    (hpsc : LeviPseudoconvexOn S chart.W) :
    let C₁ : ℝ := 24 * Real.exp (1 + Real.exp 1 / 6)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      let C₂ : ℝ := 6 * Real.exp (1 + Real.exp 1 / 6) * C₀
      ∀ (lam : Cn n → ℝ), CkUpToBoundary 2 S.Ω chart.W lam →
        (∀ z ∈ chart.V ∩ closure S.Ω, |lam z| ≤ 1) →
        ∀ u ∈ Dpq S chart.V p q,
          (∀ z ∈ chart.V ∩ closure S.Ω,
            0 ≤ HqClosure S lam (canonicalFrame (S.G z)) z (u z)) →
          (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) + BChart S chart u ≤
            C₁ * Q S u + C₂ * S.l2NormSq u := by
  intro C₁
  obtain ⟨C₀, hC₀_nonneg, hbw⟩ := (basicWeighted S chart hst hpsc).2
  refine ⟨C₀, hC₀_nonneg, ?_⟩
  intro C₂ lam hlam hlam_bound u hu hpos
  let θ : ℝ → ℝ := fun t => (1 / 6 : ℝ) * Real.exp t
  let φ : Cn n → ℝ := θ ∘ lam
  let Γ_lam : Cn n → ℝ := fun z =>
    ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
      ‖∑ j : Fin n,
        vfieldApplyClosure S.Ω (chart.L j) (cplx lam) z *
          formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2
  let G_φ : (Cn n → ℝ) → PQForm n p q → ℝ := fun ψ v =>
    ∫ z in S.Ω,
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        ‖∑ j : Fin n,
          vfieldApplyClosure S.Ω (chart.L j) (cplx ψ) z *
            formFrameCoeffPrependBar chart.L v I j K z‖ ^ 2) *
        Real.exp (-ψ z) ∂S.dVg
  obtain ⟨U', g, hU', hsub', hg_cd, hg_eq⟩ := hlam
  let U : Set (Cn n) := chart.W ∩ U'
  have hU_open : IsOpen U := chart.isOpen_W.inter hU'
  have hUW : U ⊆ chart.W := Set.inter_subset_left
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub' hz⟩
  have hgU : ContDiffOn ℝ 2 g U := hg_cd.mono Set.inter_subset_right
  have hstep_deriv : ∀ t : ℝ, deriv θ t = θ t ∧ deriv (deriv θ) t = θ t := by
    have h1 : deriv θ = θ := by
      ext t
      exact ((Real.hasDerivAt_exp t).const_mul (1 / 6 : ℝ)).deriv
    intro t
    have h2 : deriv (deriv θ) t = θ t := by
      rw [h1]
      exact congrFun h1 t
    exact ⟨congrFun h1 t, h2⟩
  have hθ_cd : ContDiff ℝ 2 θ :=
    contDiff_const.mul Real.contDiff_exp
  have step1 :
      ContDiff ℝ 2 θ ∧
      (∀ t : ℝ, deriv θ t = θ t ∧ deriv (deriv θ) t = θ t) ∧
      CkUpToBoundary 2 S.Ω chart.W φ ∧
      (∀ z : Cn n, 0 ≤ φ z) ∧
      (∀ z ∈ chart.V ∩ closure S.Ω,
        Real.exp (-1) / 6 ≤ φ z ∧ φ z ≤ Real.exp 1 / 6) := by
    refine ⟨hθ_cd, hstep_deriv, ?_, ?_, ?_⟩
    · exact ⟨U, θ ∘ g, hU_open, hsubU, hθ_cd.comp_contDiffOn hgU,
        fun z hz => by simp [φ, hg_eq hz]⟩
    · intro z
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    · intro z hz
      have hbd := abs_le.mp (hlam_bound z hz)
      have hlo : Real.exp (-1) ≤ Real.exp (lam z) := Real.exp_le_exp.mpr hbd.1
      have hhi : Real.exp (lam z) ≤ Real.exp 1 := Real.exp_le_exp.mpr hbd.2
      dsimp only [φ, θ, Function.comp_apply]
      constructor <;> linarith
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp : SupportedInClosure S.Ω chart.V u := Dpq.supportedInClosure hu
  have step2 :
      (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
          (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
        2 * S.weightedNormSq φ (dbar S u) +
          4 * S.weightedNormSq φ (formalAdjoint S u) +
          2 * G_φ φ u +
          C₀ * S.weightedNormSq φ u := by
    have hbdry := (DpqChar S chart hst hu_sm hu_supp).1.mp hu
    exact hbw φ step1.2.2.1 u hu_sm hu_supp hbdry
  have hHq_lam_eq : ∀ z ∈ chart.V ∩ S.Ω, HqForm g chart.L u z = S.HqForm lam u z := by
    intro z hz
    have hzW : z ∈ chart.W := chart.V_sub_W hz.1
    have hzΩ : z ∈ S.Ω := hz.2
    have hzU : z ∈ U := hsubU ⟨hzW, subset_closure hzΩ⟩
    have hO : IsOpen (U ∩ S.Ω) := hU_open.inter S.isOpen_Ω
    have hglam : g =ᶠ[nhds z] lam := by
      filter_upwards [hO.mem_nhds ⟨hzU, hzΩ⟩] with w hw
      exact hg_eq ⟨hUW hw.1, subset_closure hw.2⟩
    have h1 := Hq_eq_of_isOrthonormalAt hst.hp_le hst.hq_pos hst.hq_le
      (isOrthonormalAt_canonicalFrame (S.posDef_G z (S.sub_Nhd hzΩ)))
      (chart.adapted.orthonormal z hzW) ⟨U, hU_open, hzU, hgU⟩ (u z)
    have h2 := Hq_congr_of_eventuallyEq hglam (canonicalFrame (S.G z)) (u z)
    exact h1.trans h2
  have step3 :
      (∀ z ∈ chart.V ∩ S.Ω,
        HqForm φ chart.L u z =
          deriv θ (lam z) * S.HqForm lam u z + deriv (deriv θ) (lam z) * Γ_lam z) ∧
      (∀ z ∈ chart.V ∩ S.Ω,
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n,
            vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
              formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) =
          (deriv θ (lam z)) ^ 2 * Γ_lam z) ∧
      G_φ φ u =
        ∫ z in S.Ω, (deriv θ (lam z)) ^ 2 * Γ_lam z * Real.exp (-φ z) ∂S.dVg := by
    have hpt1 : ∀ z ∈ chart.V ∩ S.Ω,
        HqForm φ chart.L u z =
          deriv θ (lam z) * S.HqForm lam u z + deriv (deriv θ) (lam z) * Γ_lam z := by
      intro z hz
      have hzW : z ∈ chart.W := chart.V_sub_W hz.1
      have hzΩ : z ∈ S.Ω := hz.2
      have hzU : z ∈ U := hsubU ⟨hzW, subset_closure hzΩ⟩
      have hO : IsOpen (U ∩ S.Ω) := hU_open.inter S.isOpen_Ω
      have hφθg : φ =ᶠ[nhds z] θ ∘ g := by
        filter_upwards [hO.mem_nhds ⟨hzU, hzΩ⟩] with w hw
        simp only [φ, Function.comp_apply, hg_eq ⟨hUW hw.1, subset_closure hw.2⟩]
      have hglam : g =ᶠ[nhds z] lam := by
        filter_upwards [hO.mem_nhds ⟨hzU, hzΩ⟩] with w hw
        exact hg_eq ⟨hUW hw.1, subset_closure hw.2⟩
      have hHqφ : HqForm φ chart.L u z = HqForm (θ ∘ g) chart.L u z :=
        Hq_congr_of_eventuallyEq hφθg (fun a => chart.L a z) (u z)
      have hchain := ((hessianFrame chart.adapted hU_open hUW).2.2 hgU hθ_cd).2 u z hzU
      have hgz : g z = lam z := hg_eq ⟨hzW, subset_closure hzΩ⟩
      have hΓ : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n,
            (chart.L j).apply (cplx g) z * formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) =
          Γ_lam z := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcplx : cplx g =ᶠ[nhds z] cplx lam := by
          filter_upwards [hglam] with w hw
          exact congrArg (fun r : ℝ => (r : ℂ)) hw
        rw [vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) (cplx lam) hzΩ,
          vfieldApply_congr_of_eventuallyEq (chart.L j) hcplx]
      rw [hHqφ, hchain, hgz, hHq_lam_eq z hz, hΓ]
    have hpt2 : ∀ z ∈ chart.V ∩ S.Ω,
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n,
            vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
              formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) =
          (deriv θ (lam z)) ^ 2 * Γ_lam z := by
      intro z hz
      have hzW : z ∈ chart.W := chart.V_sub_W hz.1
      have hzΩ : z ∈ S.Ω := hz.2
      have hzU : z ∈ U := hsubU ⟨hzW, subset_closure hzΩ⟩
      have hO : IsOpen (U ∩ S.Ω) := hU_open.inter S.isOpen_Ω
      have hφθg : φ =ᶠ[nhds z] θ ∘ g := by
        filter_upwards [hO.mem_nhds ⟨hzU, hzΩ⟩] with w hw
        simp only [φ, Function.comp_apply, hg_eq ⟨hUW hw.1, subset_closure hw.2⟩]
      have hglam : g =ᶠ[nhds z] lam := by
        filter_upwards [hO.mem_nhds ⟨hzU, hzΩ⟩] with w hw
        exact hg_eq ⟨hUW hw.1, subset_closure hw.2⟩
      have hθ_diff : DifferentiableAt ℝ θ (g z) :=
        (hθ_cd.differentiable (by norm_num)).differentiableAt
      have hg_diff : DifferentiableAt ℝ g z :=
        (hgU.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hzU)
      have hgz : g z = lam z := hg_eq ⟨hzW, subset_closure hzΩ⟩
      have hv : ∀ j : Fin n,
          vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z =
            ((deriv θ (lam z) : ℝ) : ℂ) * vfieldApplyClosure S.Ω (chart.L j) (cplx lam) z := by
        intro j
        have hcplx1 : cplx φ =ᶠ[nhds z] cplx (θ ∘ g) := by
          filter_upwards [hφθg] with w hw
          exact congrArg (fun r : ℝ => (r : ℂ)) hw
        have hcplx2 : cplx g =ᶠ[nhds z] cplx lam := by
          filter_upwards [hglam] with w hw
          exact congrArg (fun r : ℝ => (r : ℂ)) hw
        rw [vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) (cplx φ) hzΩ,
          vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) (cplx lam) hzΩ,
          vfieldApply_congr_of_eventuallyEq (chart.L j) hcplx1,
          vfieldApply_ofReal_comp' (chart.L j) hθ_diff hg_diff,
          vfieldApply_congr_of_eventuallyEq (chart.L j) hcplx2, hgz]
      simp only [Γ_lam, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
      have hsum : (∑ j : Fin n,
          vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
            formFrameCoeffPrependBar chart.L u I j K z) =
          ((deriv θ (lam z) : ℝ) : ℂ) * ∑ j : Fin n,
            vfieldApplyClosure S.Ω (chart.L j) (cplx lam) z *
              formFrameCoeffPrependBar chart.L u I j K z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv j, mul_assoc]
      rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine ⟨hpt1, hpt2, ?_⟩
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
    by_cases hzV : z ∈ chart.V
    · rw [hpt2 z ⟨hzV, hzΩ⟩]
    · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
      have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := by
        intro I j K
        cases q with
        | zero => simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
        | succ r =>
          by_cases hj : j ∈ K.1
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
              FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
              FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
      simp [Γ_lam, hp0]
  have hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω) :=
    step1.2.2.1.continuousOn
  have hΓ_cont : ContinuousOn Γ_lam (chart.W ∩ closure S.Ω) := by
    have hlam1 : CkUpToBoundary 1 S.Ω chart.W (cplx lam) := by
      refine ⟨U, cplx g, hU_open, hsubU,
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hgU).of_le (by norm_num),
        fun z hz => congrArg (fun r : ℝ => (r : ℂ)) (hg_eq hz)⟩
    have hL_cont : ∀ j : Fin n,
        ContinuousOn (vfieldApplyClosure S.Ω (chart.L j) (cplx lam)) (chart.W ∩ closure S.Ω) :=
      fun j => continuousOn_vfieldApplyClosure_of_ck1' S chart (chart.L j)
        (chart.adapted.smooth_L j) hlam1
    have hpre_cont : ∀ I j K,
        ContinuousOn (formFrameCoeffPrependBar chart.L u I j K) (chart.W ∩ closure S.Ω) := by
      intro I j K
      cases q with
      | zero => exact continuousOn_const
      | succ r => exact continuousOn_formFrameCoeffPrependBar S chart hu_sm I j K
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun K _ => ?_
    refine (continuousOn_finsetSum Finset.univ fun j _ =>
      (hL_cont j).mul (hpre_cont I j K)).norm.pow 2
  have hsupp_cplx_u : SupportedInClosure S.Ω chart.V (fun z => (‖u z‖ : ℂ)) := by
    refine (closure_mono ?_).trans hu_supp
    rintro z ⟨hzcl, hne⟩
    refine ⟨hzcl, fun hu0 => hne ?_⟩
    simp [hu0]
  have hΓ_zero : ∀ z ∈ closure S.Ω, (‖u z‖ : ℂ) = 0 → Γ_lam z = 0 := by
    intro z _ h0
    have hu0 : u z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := by
      intro I j K
      cases q with
      | zero => simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
      | succ r =>
        by_cases hj : j ∈ K.1
        · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
            FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
        · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
            FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
    simp [Γ_lam, hp0]
  have hHq_g_cont : ContinuousOn (HqForm g chart.L u) (chart.W ∩ closure S.Ω) :=
    continuousOn_HqForm_of_contDiffOn S chart hU_open hsubU hgU hu_sm
  have hHq_g_zero : ∀ z ∈ closure S.Ω, (‖u z‖ : ℂ) = 0 → HqForm g chart.L u z = 0 := by
    intro z _ h0
    have hu0 : u z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    change Hq g (fun a => chart.L a z) z (u z) = 0
    rw [hu0, Hq_zero_right]
  have hint_Hq_lam_w : MeasureTheory.IntegrableOn
      (fun z => deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z)) S.Ω S.dVg := by
    have hcont : ContinuousOn (fun z => φ z * HqForm g chart.L u z * Real.exp (-φ z)) (closure S.Ω) :=
      continuousOn_closure_of_continuousOn_W S chart hsupp_cplx_u
        (fun z hz h0 => by simp [hHq_g_zero z hz h0])
        ((hφ_cont.mul hHq_g_cont).mul (Real.continuous_exp.comp_continuousOn hφ_cont.neg))
    refine (S.integrableOn_of_continuousOn_closure hcont).congr_fun ?_ S.isOpen_Ω.measurableSet
    intro z hzΩ
    dsimp only
    have hder : deriv θ (lam z) = φ z := (step1.2.1 (lam z)).1
    by_cases hzV : z ∈ chart.V
    · rw [hder, hHq_lam_eq z ⟨hzV, hzΩ⟩]
    · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
      have h1 : S.HqForm lam u z = 0 := by
        change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
        rw [hu0, Hq_zero_right]
      have h2 : HqForm g chart.L u z = 0 := by
        change Hq g (fun a => chart.L a z) z (u z) = 0
        rw [hu0, Hq_zero_right]
      simp [h1, h2]
  have hint_Γ2 : MeasureTheory.IntegrableOn
      (fun z => (deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2) * Γ_lam z *
        Real.exp (-φ z)) S.Ω S.dVg := by
    have hcont : ContinuousOn
        (fun z => (φ z - 2 * (φ z) ^ 2) * Γ_lam z * Real.exp (-φ z)) (closure S.Ω) :=
      continuousOn_closure_of_continuousOn_W S chart hsupp_cplx_u
        (fun z hz h0 => by simp [hΓ_zero z hz h0])
        (((hφ_cont.sub (continuousOn_const.mul (hφ_cont.pow 2))).mul hΓ_cont).mul
          (Real.continuous_exp.comp_continuousOn hφ_cont.neg))
    refine (S.integrableOn_of_continuousOn_closure hcont).congr_fun ?_ S.isOpen_Ω.measurableSet
    intro z _
    dsimp only
    rw [(step1.2.1 (lam z)).1, (step1.2.1 (lam z)).2]
    dsimp only [φ, Function.comp_apply]
  have hint_Γ_sq : MeasureTheory.IntegrableOn
      (fun z => (deriv θ (lam z)) ^ 2 * Γ_lam z * Real.exp (-φ z)) S.Ω S.dVg := by
    have hcont : ContinuousOn (fun z => (φ z) ^ 2 * Γ_lam z * Real.exp (-φ z)) (closure S.Ω) :=
      continuousOn_closure_of_continuousOn_W S chart hsupp_cplx_u
        (fun z hz h0 => by simp [hΓ_zero z hz h0])
        (((hφ_cont.pow 2).mul hΓ_cont).mul (Real.continuous_exp.comp_continuousOn hφ_cont.neg))
    refine (S.integrableOn_of_continuousOn_closure hcont).congr_fun ?_ S.isOpen_Ω.measurableSet
    intro z _
    dsimp only
    rw [(step1.2.1 (lam z)).1]
    dsimp only [φ, Function.comp_apply]
  have hint_Hq_φ_w : MeasureTheory.IntegrableOn
      (fun z => HqForm φ chart.L u z * Real.exp (-φ z)) S.Ω S.dVg := by
    have hsum := hint_Hq_lam_w.add (hint_Γ2.add (hint_Γ_sq.const_mul 2))
    refine hsum.congr_fun ?_ S.isOpen_Ω.measurableSet
    intro z hzΩ
    simp only [Pi.add_apply]
    by_cases hzV : z ∈ chart.V
    · rw [step3.1 z ⟨hzV, hzΩ⟩]
      ring
    · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
      have hHq0 : HqForm φ chart.L u z = 0 := by
        change Hq φ (fun a => chart.L a z) z (u z) = 0
        rw [hu0, Hq_zero_right]
      have hS0 : S.HqForm lam u z = 0 := by
        change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
        rw [hu0, Hq_zero_right]
      have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := by
        intro I j K
        cases q with
        | zero => simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
        | succ r =>
          by_cases hj : j ∈ K.1
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
              FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
          · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
              FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
      simp [hHq0, hS0, Γ_lam, hp0]
  have step4 :
      (∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg) +
          (∫ z in S.Ω,
            (deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2) * Γ_lam z *
              Real.exp (-φ z) ∂S.dVg) +
          (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
        2 * S.weightedNormSq φ (dbar S u) +
          4 * S.weightedNormSq φ (formalAdjoint S u) +
          C₀ * S.weightedNormSq φ u := by
    have hsplit :
        (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) - 2 * G_φ φ u =
          (∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg) +
            (∫ z in S.Ω,
              (deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2) * Γ_lam z *
                Real.exp (-φ z) ∂S.dVg) := by
      rw [step3.2.2, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub hint_Hq_φ_w (hint_Γ_sq.const_mul 2),
        ← MeasureTheory.integral_add hint_Hq_lam_w hint_Γ2]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzV : z ∈ chart.V
      · rw [step3.1 z ⟨hzV, hzΩ⟩]
        ring
      · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
        have hHq0 : HqForm φ chart.L u z = 0 := by
          change Hq φ (fun a => chart.L a z) z (u z) = 0
          rw [hu0, Hq_zero_right]
        have hS0 : S.HqForm lam u z = 0 := by
          change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
          rw [hu0, Hq_zero_right]
        have hp0 : ∀ I j K, formFrameCoeffPrependBar chart.L u I j K z = 0 := by
          intro I j K
          cases q with
          | zero => simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
          | succ r =>
            by_cases hj : j ∈ K.1
            · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
                frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
            · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0,
                frameCoeff_zero, FormFiber.prependBar, prependCoeff_succ,
                formCoeffExt_of_notMem _ hj]
        simp [hHq0, hS0, Γ_lam, hp0]
    linarith [step2]
  have step5 :
      0 ≤ (∫ z in S.Ω,
        (deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2) * Γ_lam z *
          Real.exp (-φ z) ∂S.dVg) ∧
      (∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg) +
          (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
        2 * S.weightedNormSq φ (dbar S u) +
          4 * S.weightedNormSq φ (formalAdjoint S u) +
          C₀ * S.weightedNormSq φ u := by
    have hnonneg :
        0 ≤ ∫ z in S.Ω,
          (deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2) * Γ_lam z *
            Real.exp (-φ z) ∂S.dVg := by
      refine MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzV : z ∈ chart.V
      · have hbd := (step1.2.2.2.2 z ⟨hzV, subset_closure hzΩ⟩).2
        have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h12 : 0 ≤ 1 - 2 * φ z := by linarith
        have hfac : deriv (deriv θ) (lam z) - 2 * (deriv θ (lam z)) ^ 2 = φ z * (1 - 2 * φ z) := by
          rw [(step1.2.1 (lam z)).1, (step1.2.1 (lam z)).2]
          dsimp only [φ, Function.comp_apply]
          ring
        have hΓ_nonneg : 0 ≤ Γ_lam z :=
          Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun K _ => sq_nonneg _
        rw [hfac]
        exact mul_nonneg (mul_nonneg (mul_nonneg (step1.2.2.2.1 z) h12) hΓ_nonneg)
          (Real.exp_pos _).le
      · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
        have hΓ0 : Γ_lam z = 0 := hΓ_zero z (subset_closure hzΩ) (by simp [hu0])
        simp [hΓ0]
    exact ⟨hnonneg, by linarith [step4]⟩
  have step6 :
      (Real.exp (-1 - Real.exp 1 / 6) / 6 * (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) ≤
        ∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg) ∧
      (Real.exp (-(Real.exp 1 / 6)) * BChart S chart u ≤ BChartWeighted S chart φ u) ∧
      (S.weightedNormSq φ (dbar S u) ≤ S.l2NormSq (dbar S u) ∧
        S.weightedNormSq φ (formalAdjoint S u) ≤ S.l2NormSq (formalAdjoint S u) ∧
        S.weightedNormSq φ u ≤ S.l2NormSq u) := by
    have hint_Hq_lam : MeasureTheory.IntegrableOn (fun z => S.HqForm lam u z) S.Ω S.dVg := by
      have hcont : ContinuousOn (HqForm g chart.L u) (closure S.Ω) :=
        continuousOn_closure_of_continuousOn_W S chart hsupp_cplx_u hHq_g_zero hHq_g_cont
      refine (S.integrableOn_of_continuousOn_closure hcont).congr_fun ?_ S.isOpen_Ω.measurableSet
      intro z hzΩ
      dsimp only
      by_cases hzV : z ∈ chart.V
      · exact hHq_lam_eq z ⟨hzV, hzΩ⟩
      · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
        have h1 : S.HqForm lam u z = 0 := by
          change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
          rw [hu0, Hq_zero_right]
        have h2 : HqForm g chart.L u z = 0 := by
          change Hq g (fun a => chart.L a z) z (u z) = 0
          rw [hu0, Hq_zero_right]
        rw [h1, h2]
    have hHq_ineq :
        Real.exp (-1 - Real.exp 1 / 6) / 6 * (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) ≤
          ∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hint_Hq_lam.const_mul _) hint_Hq_lam_w
        S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzV : z ∈ chart.V
      · have hpos_z : 0 ≤ S.HqForm lam u z := by
          dsimp only [Setting.HqForm, Setting.Hq, HqMetric]
          rw [← HqClosure_eq_Hq_of_mem_open S lam (canonicalFrame (S.G z)) hzΩ (u z)]
          exact hpos z ⟨hzV, subset_closure hzΩ⟩
        have hbd := step1.2.2.2.2 z ⟨hzV, subset_closure hzΩ⟩
        have hexp_ge : Real.exp (-(Real.exp 1 / 6)) ≤ Real.exp (-φ z) :=
          Real.exp_le_exp.mpr (neg_le_neg hbd.2)
        have hcoef : Real.exp (-1 - Real.exp 1 / 6) / 6 ≤ deriv θ (lam z) * Real.exp (-φ z) := by
          rw [(step1.2.1 (lam z)).1]
          have heq : Real.exp (-1 - Real.exp 1 / 6) / 6 =
              (Real.exp (-1) / 6) * Real.exp (-(Real.exp 1 / 6)) := by
            rw [sub_eq_add_neg, Real.exp_add]
            ring
          rw [heq]
          exact mul_le_mul hbd.1 hexp_ge (Real.exp_pos _).le (step1.2.2.2.1 z)
        calc Real.exp (-1 - Real.exp 1 / 6) / 6 * S.HqForm lam u z
            ≤ (deriv θ (lam z) * Real.exp (-φ z)) * S.HqForm lam u z :=
              mul_le_mul_of_nonneg_right hcoef hpos_z
          _ = deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) := by ring
      · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
        have hS0 : S.HqForm lam u z = 0 := by
          change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
          rw [hu0, Hq_zero_right]
        simp [hS0]
    have hB_ineq : Real.exp (-(Real.exp 1 / 6)) * BChart S chart u ≤ BChartWeighted S chart φ u := by
      rw [BChart_eq_sum_vfieldApplyBarClosure, BChartWeighted_eq_sum_vfieldApplyBarClosure]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
        Finset.sum_le_sum fun j _ => ?_
      let f := vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J)
      have hcu : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
        smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
          (hu_sm.mono_set (Set.subset_univ chart.W))
      have hcuIJ : CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffIJ chart.L u I J) :=
        CkUpToBoundary.of_le ((formSmoothUpToBoundary_iff S.Ω chart.W _).mpr hcu I J) (by norm_num)
      have hf_cont : ContinuousOn f (chart.W ∩ closure S.Ω) :=
        continuousOn_vfieldApplyBarClosure_of_ck1' S chart (chart.L j)
          (chart.adapted.smooth_L j) hcuIJ
      have hf_supp : SupportedInClosure S.Ω chart.V f :=
        supportedInClosure_vfieldApplyBarClosure' S (chart.L j) chart.V
          ((supportInClosure_formFrameCoeffIJ_subset chart.L u I J S.Ω).trans hu_supp)
      have hf_cont_cl : ContinuousOn (fun z => ‖f z‖ ^ 2) (closure S.Ω) :=
        continuousOn_closure_of_continuousOn_W S chart hf_supp
          (fun z _ h0 => by simp [h0]) (hf_cont.norm.pow 2)
      have hf_w_cont_cl : ContinuousOn (fun z => ‖f z‖ ^ 2 * Real.exp (-φ z)) (closure S.Ω) :=
        continuousOn_closure_of_continuousOn_W S chart hf_supp
          (fun z _ h0 => by simp [h0])
          ((hf_cont.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ_cont.neg))
      have hint_f := S.integrableOn_of_continuousOn_closure hf_cont_cl
      have hint_fw := S.integrableOn_of_continuousOn_closure hf_w_cont_cl
      unfold Setting.scalarNormSq Setting.scalarWeightedNormSq
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hint_f.const_mul _) hint_fw
        S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      by_cases hzV : z ∈ chart.V
      · have hbd := step1.2.2.2.2 z ⟨hzV, subset_closure hzΩ⟩
        have hexp_ge : Real.exp (-(Real.exp 1 / 6)) ≤ Real.exp (-φ z) :=
          Real.exp_le_exp.mpr (neg_le_neg hbd.2)
        calc Real.exp (-(Real.exp 1 / 6)) * ‖f z‖ ^ 2
            = ‖f z‖ ^ 2 * Real.exp (-(Real.exp 1 / 6)) := mul_comm _ _
          _ ≤ ‖f z‖ ^ 2 * Real.exp (-φ z) :=
              mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      · have hf0 : f z = 0 := hf_supp.eq_zero_outside (subset_closure hzΩ) hzV
        change Real.exp (-(Real.exp 1 / 6)) * ‖f z‖ ^ 2 ≤ ‖f z‖ ^ 2 * Real.exp (-φ z)
        simp [hf0]
    have hnorm_le : ∀ {r' : ℕ} (w : PQForm n p r'),
        CkOnClosure 0 S.Ω w → SupportedInClosure S.Ω chart.V w →
        S.weightedNormSq φ w ≤ S.l2NormSq w := by
      intro r' w hw_ck hw_supp
      have hint_w : MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (w z) * Real.exp (-φ z))
          S.Ω S.dVg := integrableOn_weightedNormSq_of_ck0 S chart hφ_cont hw_ck hw_supp
      have hint_l2 : MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (w z)) S.Ω S.dVg :=
        (MemL2Form.of_ckOnClosure S hw_ck).2
      refine MeasureTheory.setIntegral_mono_on hint_w hint_l2 S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      have hfn_nonneg : 0 ≤ S.fiberNormSq z (w z) :=
        fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hzΩ)) (w z)
      have hexp_le : Real.exp (-φ z) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (step1.2.2.2.1 z))
      calc S.fiberNormSq z (w z) * Real.exp (-φ z)
          ≤ S.fiberNormSq z (w z) * 1 := mul_le_mul_of_nonneg_left hexp_le hfn_nonneg
        _ = S.fiberNormSq z (w z) := mul_one _
    have hdbar_ck : CkOnClosure 0 S.Ω (dbar S u) :=
      dbar_ckOnClosure_zero S (hu_sm.ckOnClosure 1)
    have hdbar_supp : SupportedInClosure S.Ω chart.V (dbar S u) :=
      (supportInClosure_dbar_subset' S u).trans hu_supp
    have hfa := (formalAdjointFrame S chart hst).1 u hu_sm hu_supp
    have hfa_ck : CkOnClosure 0 S.Ω (formalAdjoint S u) := hfa.2.1.ckOnClosure 0
    have hfa_supp : SupportedInClosure S.Ω chart.V (formalAdjoint S u) := hfa.2.2.trans hu_supp
    exact ⟨hHq_ineq, hB_ineq,
      hnorm_le (dbar S u) hdbar_ck hdbar_supp,
      hnorm_le (formalAdjoint S u) hfa_ck hfa_supp,
      hnorm_le u (hu_sm.ckOnClosure 0) hu_supp⟩
  have step7 :
      (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) + BChart S chart u ≤
        C₁ * Q S u + C₂ * S.l2NormSq u := by
    let c_star : ℝ := Real.exp (-1 - Real.exp 1 / 6) / 6
    have hc_pos : 0 < c_star := div_pos (Real.exp_pos _) (by norm_num)
    have hc_le_B : c_star ≤ Real.exp (-(Real.exp 1 / 6)) / 2 := by
      dsimp only [c_star]
      have heq : Real.exp (-1 - Real.exp 1 / 6) =
          Real.exp (-1) * Real.exp (-(Real.exp 1 / 6)) := by
        rw [sub_eq_add_neg, Real.exp_add]
      have hexp_m1 : Real.exp (-1) ≤ 3 :=
        (Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 0)).trans (by norm_num)
      rw [heq]
      nlinarith [Real.exp_pos (-(Real.exp 1 / 6))]
    have hB_half : c_star * BChart S chart u ≤ (1 / 2 : ℝ) * BChartWeighted S chart φ u := by
      calc c_star * BChart S chart u
          ≤ (Real.exp (-(Real.exp 1 / 6)) / 2) * BChart S chart u :=
            mul_le_mul_of_nonneg_right hc_le_B (BChart_nonneg S chart u)
        _ = (1 / 2 : ℝ) * (Real.exp (-(Real.exp 1 / 6)) * BChart S chart u) := by ring
        _ ≤ (1 / 2 : ℝ) * BChartWeighted S chart φ u :=
            mul_le_mul_of_nonneg_left step6.2.1 (by norm_num)
    have hlhs : c_star * ((∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) + BChart S chart u) ≤
        2 * S.weightedNormSq φ (dbar S u) +
          4 * S.weightedNormSq φ (formalAdjoint S u) +
          C₀ * S.weightedNormSq φ u := by
      have h1 : c_star * (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) ≤
          ∫ z in S.Ω, deriv θ (lam z) * S.HqForm lam u z * Real.exp (-φ z) ∂S.dVg := step6.1
      have h2 := step5.2
      linarith
    have hrhs :
        2 * S.weightedNormSq φ (dbar S u) +
          4 * S.weightedNormSq φ (formalAdjoint S u) +
          C₀ * S.weightedNormSq φ u ≤
        4 * Q S u + C₀ * S.l2NormSq u := by
      have hQ : Q S u = S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u) := rfl
      have hdb0 : 0 ≤ S.l2NormSq (dbar S u) := S.l2NormSq_nonneg _
      have h1 := step6.2.2.1
      have h2 := step6.2.2.2.1
      have h3 := step6.2.2.2.2
      nlinarith
    have hcomb : c_star * ((∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) + BChart S chart u) ≤
        4 * Q S u + C₀ * S.l2NormSq u := hlhs.trans hrhs
    have hinv : c_star⁻¹ = 6 * Real.exp (1 + Real.exp 1 / 6) := by
      dsimp only [c_star]
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
      have hneg : -(-1 - Real.exp 1 / 6) = 1 + Real.exp 1 / 6 := by ring
      rw [hneg]
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
    calc (∫ z in S.Ω, S.HqForm lam u z ∂S.dVg) + BChart S chart u
        ≤ c_star⁻¹ * (4 * Q S u + C₀ * S.l2NormSq u) := hmul
      _ = C₁ * Q S u + C₂ * S.l2NormSq u := by
          rw [hinv]
          dsimp only [C₁, C₂]
          ring
  exact step7

end Catlin.C87

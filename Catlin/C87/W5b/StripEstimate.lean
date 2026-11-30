import Catlin.C87.W5a.Q
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5a.HqEigen
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.Thm21
import Catlin.C87.W5d.OneSidedC2

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section StripEstimateHelpers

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

private lemma integrableOn_HqForm_of_ck2 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (hst : standingChart S chart p q)
    {lam : Cn n → ℝ} (hlam : CkUpToBoundary 2 S.Ω chart.W lam)
    {u : PQForm n p q} (hu : u ∈ Dpq S chart.V p q) :
    MeasureTheory.IntegrableOn (fun z => S.HqForm lam u z) S.Ω S.dVg := by
  obtain ⟨U', g, hU', hsub', hg_cd, hg_eq⟩ := hlam
  let U : Set (Cn n) := chart.W ∩ U'
  have hU_open : IsOpen U := chart.isOpen_W.inter hU'
  have hUW : U ⊆ chart.W := Set.inter_subset_left
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub' hz⟩
  have hgU : ContDiffOn ℝ 2 g U := hg_cd.mono Set.inter_subset_right
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp : SupportedInClosure S.Ω chart.V u := Dpq.supportedInClosure hu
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
  have hsupp_cplx_u : SupportedInClosure S.Ω chart.V (fun z => (‖u z‖ : ℂ)) := by
    refine (closure_mono ?_).trans hu_supp
    rintro z ⟨hzcl, hne⟩
    refine ⟨hzcl, fun hu0 => hne ?_⟩
    simp [hu0]
  have hHq_g_zero : ∀ z ∈ closure S.Ω, (‖u z‖ : ℂ) = 0 → HqForm g chart.L u z = 0 := by
    intro z _ h0
    have hu0 : u z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
    change Hq g (fun a => chart.L a z) z (u z) = 0
    rw [hu0, Hq_zero_right]
  have hcont : ContinuousOn (HqForm g chart.L u) (closure S.Ω) :=
    continuousOn_closure_of_continuousOn_W S chart hsupp_cplx_u hHq_g_zero
      (continuousOn_HqForm_of_contDiffOn S chart hU_open hsubU hgU hu_sm)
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

end StripEstimateHelpers

/-- [c87:cor:W5-strip] Catlin's strip estimate (2.8): `c δ^{-2ε} ∫_{S_δ} |u|_g^2 dV_g + B_𝒱(u) ≤ C_1 Q(u, u) + C_2 ‖u‖^2` for `u ∈ 𝒟^{p,q}(V)` with `(λ, c, ε, δ)`-independent constants `C_1, C_2` from Theorem 2.1. -/
theorem stripEstimate {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    (hpsc : LeviPseudoconvexOn S chart.W) :
    let C₁ : ℝ := 24 * Real.exp (1 + Real.exp 1 / 6)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      let C₂ : ℝ := 6 * Real.exp (1 + Real.exp 1 / 6) * C₀
      ∀ {c ε δ : ℝ}, 0 < c → 0 < ε → 0 < δ →
        ∀ (lam : Cn n → ℝ), CkUpToBoundary 2 S.Ω chart.W lam →
          (∀ z ∈ chart.V ∩ closure S.Ω, |lam z| ≤ 1) →
          (∀ z ∈ chart.V ∩ closure S.Ω, ∀ f : FormFiber n p q,
            0 ≤ HqClosure S lam (canonicalFrame (S.G z)) z f) →
          (∀ z ∈ chart.V ∩ S.strip δ, ∀ f : FormFiber n p q,
            c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.Hq lam z f) →
          ∀ u ∈ Dpq S chart.V p q,
            c * δ ^ (-(2 * ε)) * (∫ z in S.strip δ, S.fiberNormSq z (u z) ∂S.dVg) +
                BChart S chart u ≤
              C₁ * Q S u + C₂ * S.l2NormSq u := by
  intro C₁
  obtain ⟨C₀, hC₀_nonneg, hthm21⟩ := thm21 S chart hst hpsc
  refine ⟨C₀, hC₀_nonneg, ?_⟩
  intro C₂ c ε δ hc hε hδ lam hlam hlam_bd hHq_nonneg hHq_strip u hu
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp : SupportedInClosure S.Ω chart.V u := Dpq.supportedInClosure hu
  have step1 : ∀ z ∈ S.Ω,
      (S.strip δ).indicator (fun z => c * δ ^ (-(2 * ε)) * S.fiberNormSq z (u z)) z ≤
        S.HqForm lam u z := by
    intro z hzΩ
    by_cases hzV : z ∈ chart.V
    · by_cases hzS : z ∈ S.strip δ
      · rw [Set.indicator_of_mem hzS]
        exact hHq_strip z ⟨hzV, hzS⟩ (u z)
      · rw [Set.indicator_of_notMem hzS]
        have hpos : 0 ≤ HqClosure S lam (canonicalFrame (S.G z)) z (u z) :=
          hHq_nonneg z ⟨hzV, subset_closure hzΩ⟩ (u z)
        have heq1 : oneSidedHq S.Ω lam (canonicalFrame (S.G z)) z (u z) =
            HqClosure S lam (canonicalFrame (S.G z)) z (u z) :=
          oneSidedHq_eq_HqClosure_of_ckUpToBoundary S chart.isOpen_W hlam
            (canonicalFrame (S.G z)) ⟨chart.V_sub_W hzV, subset_closure hzΩ⟩ (u z)
        have heq2 : oneSidedHq S.Ω lam (canonicalFrame (S.G z)) z (u z) =
            S.HqForm lam u z :=
          oneSidedHq_eq_Hq_of_mem_open lam (canonicalFrame (S.G z)) hzΩ (u z)
        linarith
    · have hu0 : u z = 0 := hu_supp.eq_zero_outside (subset_closure hzΩ) hzV
      have hS0 : S.HqForm lam u z = 0 := by
        change Hq lam (canonicalFrame (S.G z)) z (u z) = 0
        rw [hu0, Hq_zero_right]
      have hnorm0 : S.fiberNormSq z (u z) = 0 := by
        change fiberMetricNormSq (S.G z) (u z) = 0
        rw [hu0]
        exact (fiberMetricNormSq_eq_zero_iff (S.posDef_G z (S.sub_Nhd hzΩ)) 0).mpr rfl
      by_cases hzS : z ∈ S.strip δ
      · rw [Set.indicator_of_mem hzS, hnorm0, mul_zero, hS0]
      · rw [Set.indicator_of_notMem hzS, hS0]
  have step2 :
      c * δ ^ (-(2 * ε)) * (∫ z in S.strip δ, S.fiberNormSq z (u z) ∂S.dVg) +
          BChart S chart u ≤
        C₁ * Q S u + C₂ * S.l2NormSq u := by
    have h21 := hthm21 lam hlam hlam_bd u hu (fun z hz => hHq_nonneg z hz (u z))
    have hu_l2 : MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (u z)) S.Ω S.dVg :=
      (MemL2Form.of_ckOnClosure S (hu_sm.ckOnClosure 0)).2
    have hint_ind : MeasureTheory.IntegrableOn
        ((S.strip δ).indicator (fun z => c * δ ^ (-(2 * ε)) * S.fiberNormSq z (u z)))
        S.Ω S.dVg :=
      (hu_l2.const_mul _).indicator (S.isOpen_strip δ).measurableSet
    have hint_Hq : MeasureTheory.IntegrableOn (fun z => S.HqForm lam u z) S.Ω S.dVg :=
      integrableOn_HqForm_of_ck2 S chart hst hlam hu
    have hint_eq :
        c * δ ^ (-(2 * ε)) * (∫ z in S.strip δ, S.fiberNormSq z (u z) ∂S.dVg) =
          ∫ z in S.Ω,
            (S.strip δ).indicator (fun z => c * δ ^ (-(2 * ε)) * S.fiberNormSq z (u z)) z ∂S.dVg := by
      rw [← MeasureTheory.integral_const_mul,
        MeasureTheory.setIntegral_indicator (S.isOpen_strip δ).measurableSet,
        Set.inter_eq_self_of_subset_right (S.strip_subset_Ω δ)]
    have hmono :
        ∫ z in S.Ω,
            (S.strip δ).indicator (fun z => c * δ ^ (-(2 * ε)) * S.fiberNormSq z (u z)) z ∂S.dVg ≤
          ∫ z in S.Ω, S.HqForm lam u z ∂S.dVg :=
      MeasureTheory.setIntegral_mono_on hint_ind hint_Hq S.isOpen_Ω.measurableSet step1
    linarith
  exact step2

end Catlin.C87

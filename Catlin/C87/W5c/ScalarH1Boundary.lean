import Catlin.C87.W5a.Forms
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.IbpChart
import Catlin.C87.W5b.FrameBracket
import Catlin.C87.W5c.FourierCommutator
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket
import Catlin.Standard.Holomorphic.Leibniz

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C87

section Helpers

open scoped ContDiff ComplexConjugate Topology Laplacian SchwartzMap
open MeasureTheory

/-- Inverse-frame expansion coefficient `c_{μj}(y)` expressing `∂_{y_μ}` in `{L_j, L̄_j}`. -/
private noncomputable def invFrameCoeff {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (μ : Fin (2 * n)) (j : Fin n) (y : ChartSpace n) : ℂ :=
  ∑ a : Fin n,
    dualCoframeMatrix chart.L (chart.Φinv y) j a * (fderiv ℝ chart.Φinv y (chartBasisVec n μ)) a

/-- Gradient constant `C_grad = 4 n^2 M_c^2 / κ_min`. -/
private noncomputable def gradConst {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : ℝ :=
  let p₀ : Fin (2 * n) × Fin n := (⟨0, by have := S.hn; omega⟩, ⟨0, S.hn⟩)
  let M_c : ℝ :=
    (Finset.univ : Finset (Fin (2 * n) × Fin n)).sup' ⟨p₀, Finset.mem_univ p₀⟩
      (fun p => chartCoeffSupNorm S chart (invFrameCoeff chart p.1 p.2))
  4 * (n : ℝ) ^ 2 * M_c ^ 2 / kappaMin S chart

private lemma gradConst_nonneg {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : 0 ≤ gradConst S chart := by
  unfold gradConst
  exact div_nonneg (by positivity) (kappaMin_pos S chart).le

private lemma le_gradConst_Mc {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (μ : Fin (2 * n)) (j : Fin n) :
    let p₀ : Fin (2 * n) × Fin n := (⟨0, by have := S.hn; omega⟩, ⟨0, S.hn⟩)
    let M_c : ℝ :=
      (Finset.univ : Finset (Fin (2 * n) × Fin n)).sup' ⟨p₀, Finset.mem_univ p₀⟩
        (fun p => chartCoeffSupNorm S chart (invFrameCoeff chart p.1 p.2))
    chartCoeffSupNorm S chart (invFrameCoeff chart μ j) ≤ M_c := by
  intro p₀ M_c
  exact Finset.le_sup'
    (fun p : Fin (2 * n) × Fin n => chartCoeffSupNorm S chart (invFrameCoeff chart p.1 p.2))
    (Finset.mem_univ (μ, j))

/-- Frame-bracket structure coefficient `α^m_{jk}(z)`. -/
private noncomputable def bracketCoeff {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (j k m : Fin n) (z : Cn n) : ℂ :=
  ∑ a : Fin n,
    dualCoframeMatrix chart.L z m a *
      ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L k))).hol z a

/-- Commutator-and-divergence constant `K = n M_α + M_d`. -/
private noncomputable def commDivConst {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : ℝ :=
  let jm₀ : Fin n × Fin n := (⟨0, S.hn⟩, ⟨0, S.hn⟩)
  let M_α : ℝ :=
    (Finset.univ : Finset (Fin n × Fin n)).sup' ⟨jm₀, Finset.mem_univ jm₀⟩
      (fun jm => coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2))
  let M_d : ℝ :=
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
      (fun j => coeffSupNorm S chart (divFrame S chart j))
  (n : ℝ) * M_α + M_d

private lemma commDivConst_nonneg {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : 0 ≤ commDivConst S chart := by
  unfold commDivConst
  dsimp only
  set jm₀ : Fin n × Fin n := (⟨0, S.hn⟩, ⟨0, S.hn⟩)
  have hMα : 0 ≤
      (Finset.univ : Finset (Fin n × Fin n)).sup' ⟨jm₀, Finset.mem_univ jm₀⟩
        (fun jm => coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2)) :=
    (coeffSupNorm_nonneg S chart _).trans
      (Finset.le_sup' (fun jm : Fin n × Fin n =>
        coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2)) (Finset.mem_univ jm₀))
  have hMd : 0 ≤
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
        (fun j => coeffSupNorm S chart (divFrame S chart j)) :=
    (coeffSupNorm_nonneg S chart _).trans
      (Finset.le_sup' (fun j : Fin n => coeffSupNorm S chart (divFrame S chart j))
        (Finset.mem_univ ⟨0, S.hn⟩))
  positivity

private lemma le_commDivConst_parts {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    let jm₀ : Fin n × Fin n := (⟨0, S.hn⟩, ⟨0, S.hn⟩)
    let M_α : ℝ :=
      (Finset.univ : Finset (Fin n × Fin n)).sup' ⟨jm₀, Finset.mem_univ jm₀⟩
        (fun jm => coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2))
    let M_d : ℝ :=
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
        (fun j => coeffSupNorm S chart (divFrame S chart j))
    commDivConst S chart = (n : ℝ) * M_α + M_d ∧
    (∀ j m : Fin n, coeffSupNorm S chart (bracketCoeff chart j j m) ≤ M_α) ∧
    (∀ j : Fin n, coeffSupNorm S chart (divFrame S chart j) ≤ M_d) := by
  intro jm₀ M_α M_d
  refine ⟨rfl, fun j m => ?_, fun j => ?_⟩
  · exact Finset.le_sup'
      (fun jm : Fin n × Fin n => coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2))
      (Finset.mem_univ (j, m))
  · exact Finset.le_sup'
      (fun j' : Fin n => coeffSupNorm S chart (divFrame S chart j'))
      (Finset.mem_univ j)

/-- Boundary slice cutoff `χ_b ∈ C_c^∞({x : (x, 0) ∈ Φ(W)})` equal to `1` on
`{x : (x, 0) ∈ Φ(closure V)}`. -/
private lemma exists_boundaryCutoff {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ∃ χ_b : TangentialSpace (2 * n - 1) → ℝ,
      ContDiff ℝ ∞ χ_b ∧
      HasCompactSupport χ_b ∧
      tsupport χ_b ⊆ chartBoundarySlice chart ∧
      (∀ x : TangentialSpace (2 * n - 1), 0 ≤ χ_b x ∧ χ_b x ≤ 1) ∧
      ∀ x : TangentialSpace (2 * n - 1),
        (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V → χ_b x = 1 := by
  let Kb : Set (TangentialSpace (2 * n - 1)) :=
    {x | (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V}
  have hKb_closed : IsClosed Kb :=
    chart.isCompact_image_clV.isClosed.preimage (continuous_id.prodMk continuous_const)
  have hKb_sub_fst : Kb ⊆ Prod.fst '' (chart.Φ '' closure chart.V) :=
    fun x hx => ⟨(x, (0 : ℝ)), hx, rfl⟩
  have hKb_comp : IsCompact Kb :=
    (chart.isCompact_image_clV.image continuous_fst).of_isClosed_subset hKb_closed hKb_sub_fst
  have hKb_sub : Kb ⊆ chartBoundarySlice chart :=
    fun _ hx => Set.image_mono chart.clV_sub_W hx
  obtain ⟨χ_b, hsm, hsupp, hts, hbd, Vb, -, hKVb, hV1⟩ :=
    Catlin.Cited.smoothUrysohn.1 hKb_comp (isOpen_chartBoundarySlice chart) hKb_sub
  exact ⟨χ_b, hsm, hsupp, hts, hbd, fun x hx => hV1 x (hKVb hx)⟩

/-- Smooth compactly supported tangential multiplier weight `ψ_α` on `ℝ^{2n-1}`. -/
private noncomputable def bdryWeight {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (χ_b : TangentialSpace (2 * n - 1) → ℝ)
    (α : Fin (2 * n - 1)) (x : TangentialSpace (2 * n - 1)) : ℂ :=
  let μ : Fin (2 * n) := ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
  (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
    (kappaChart S chart (x, 0) : ℂ) *
    starRingEnd ℂ (ellCoeff chart S.normalIdx μ (x, 0) -
      starRingEnd ℂ (ellCoeff chart S.normalIdx μ (x, 0)))

private noncomputable def bdryAlphaConst {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (χ_b : TangentialSpace (2 * n - 1) → ℝ)
    (α : Fin (2 * n - 1)) : ℝ :=
  fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 / 4 : ℝ)) *
    ∫ ζ : TangentialSpace (2 * n - 1),
      japaneseBracket ζ ^ ((1 / 2 : ℝ)) * ‖fourierIntegralRd (bdryWeight S chart χ_b α) ζ‖

private lemma bdryAlphaConst_nonneg {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (χ_b : TangentialSpace (2 * n - 1) → ℝ)
    (α : Fin (2 * n - 1)) : 0 ≤ bdryAlphaConst S chart χ_b α :=
  mul_nonneg (mul_nonneg (fourierScale_pos _).le (by positivity))
    (MeasureTheory.integral_nonneg fun ζ =>
      mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) _).le (norm_nonneg _))

private lemma volume_snd_eq_zero {d : ℕ} :
    (volume : Measure (TangentialSpace d × ℝ)) {y : TangentialSpace d × ℝ | y.2 = 0} = 0 := by
  have h : {y : TangentialSpace d × ℝ | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma halfSpaceClosed_ae_eq_open {d : ℕ} :
    (halfSpaceClosed d : Set (TangentialSpace d × ℝ)) =ᵐ[volume] halfSpaceOpen d := by
  refine Filter.Eventually.mono (compl_mem_ae_iff.mpr volume_snd_eq_zero) ?_
  intro y hy
  have hy0 : y.2 ≠ 0 := hy
  simp only [mem_halfSpaceClosed_iff, mem_halfSpaceOpen_iff]
  exact propext ⟨fun h => lt_of_le_of_ne h hy0, le_of_lt⟩

private lemma le_chartCoeffSupNorm_of_continuousOn {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {G : ChartSpace n → E}
    (hG : ContinuousOn G (standingChartCompactSet S chart))
    {y : ChartSpace n} (hy : y ∈ standingChartCompactSet S chart) :
    ‖G y‖ ≤ chartCoeffSupNorm S chart G := by
  have hz : chart.Φinv y ∈ standingCompactSet S chart := by
    rw [← image_Φinv_standingChartCompactSet S chart]
    exact ⟨y, hy, rfl⟩
  have hcont : ContinuousOn (chartUnidentify chart G) (standingCompactSet S chart) := by
    have hsub : standingCompactSet S chart ⊆ chart.W := standingCompactSet_subset_W S chart
    have hΦ : ContinuousOn chart.Φ (standingCompactSet S chart) :=
      chart.smooth_Φ.continuousOn.mono hsub
    have hmap : Set.MapsTo chart.Φ (standingCompactSet S chart) (standingChartCompactSet S chart) := by
      intro w hw
      rw [← image_Φ_standingCompactSet S chart]
      exact ⟨w, hw, rfl⟩
    exact hG.comp hΦ hmap
  have hle := le_coeffSupNorm_of_continuousOn S chart hcont hz
  rw [coeffSupNorm_chartUnidentify] at hle
  have hyW : y ∈ chart.Φ '' chart.W := standingChartCompactSet_subset_image_W S chart hy
  simpa [chartUnidentify, chart.right_inv hyW] using hle

private lemma contDiffOn_invFrameCoeff {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (μ : Fin (2 * n)) (j : Fin n) :
    ContDiffOn ℝ ∞ (invFrameCoeff chart μ j) (chart.Φ '' chart.W) := by
  unfold invFrameCoeff
  refine ContDiffOn.sum fun a _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun y => dualCoframeMatrix chart.L (chart.Φinv y) j a)
      (chart.Φ '' chart.W) :=
    (chart.adapted.contDiffOn_dualCoframeMatrix j a).comp chart.smooth_Φinv chart.mapsTo_Φinv
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ chart.Φinv) (chart.Φ '' chart.W) :=
    chart.smooth_Φinv.fderiv_of_isOpen chart.isOpen_image le_rfl
  have h2 : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ chart.Φinv y (chartBasisVec n μ)) a)
      (chart.Φ '' chart.W) :=
    ((EuclideanSpace.proj a : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hfderiv.clm_apply contDiffOn_const)
  exact h1.mul h2

private lemma fderiv_eq_dzDir_add_dzbarDir {n : ℕ} (f : Cn n → ℂ) (z u : Cn n) :
    fderiv ℝ f z u = dzDir u f z + dzbarDir u f z := by
  have hu : u = ∑ a : Fin n,
      ((u a).re • (Cn.e a : Cn n) + (u a).im • (Complex.I • (Cn.e a : Cn n))) := by
    apply Cn.ext
    intro k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Cn.e,
      PiLp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp [Complex.re_add_im]
    · intro a _ hak
      simp [hak.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hlhs : fderiv ℝ f z u = ∑ a : Fin n,
      (((u a).re : ℂ) * fderiv ℝ f z (Cn.e a) +
        ((u a).im : ℂ) * fderiv ℝ f z (Complex.I • (Cn.e a : Cn n))) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, (fderiv ℝ f z).map_smul, (fderiv ℝ f z).map_smul,
      Complex.real_smul, Complex.real_smul]
  rw [hlhs, dzDir_eq_sum, dzbarDir_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set x : ℝ := (u a).re
  set y : ℝ := (u a).im
  have hua : u a = (x : ℂ) + Complex.I * (y : ℂ) := by
    simpa [x, y, mul_comm] using (Complex.re_add_im (u a)).symm
  have hconja : starRingEnd ℂ (u a) = (x : ℂ) - Complex.I * (y : ℂ) := by
    rw [hua]
    simp [Complex.conj_I]
    ring
  rw [hconja, hua]
  simp only [dz, dzbar, dzDir, dzbarDir]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma partialChart_eq_invFrameCoeff_sum {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (μ : Fin (2 * n)) {wTilde : ChartSpace n → ℂ}
    {y : ChartSpace n} (hw : DifferentiableAt ℝ wTilde (chart.Φ (chart.Φinv y)))
    (hy : y ∈ chart.Φ '' chart.W) :
    let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
    let z := chart.Φinv y
    partialChart μ wTilde y =
      ∑ j : Fin n, invFrameCoeff chart μ j y * (chart.L j).apply g z +
        ∑ j : Fin n, starRingEnd ℂ (invFrameCoeff chart μ j y) * (chart.L j).applyBar g z := by
  intro g z
  have hz : z ∈ chart.W := chart.mapsTo_Φinv hy
  have hdiffΦ : DifferentiableAt ℝ chart.Φ z :=
    (chart.smooth_Φ.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hz)
  have hdiffΦinv : DifferentiableAt ℝ chart.Φinv y :=
    (chart.smooth_Φinv.differentiableOn (by simp)).differentiableAt (chart.isOpen_image.mem_nhds hy)
  have hev : (chart.Φ ∘ chart.Φinv) =ᶠ[𝓝 y] id := by
    filter_upwards [chart.isOpen_image.mem_nhds hy] with y' hy'
    exact chart.right_inv hy'
  have hcomp_id : (fderiv ℝ chart.Φ z).comp (fderiv ℝ chart.Φinv y) =
      ContinuousLinearMap.id ℝ (ChartSpace n) := by
    change (fderiv ℝ chart.Φ (chart.Φinv y)).comp (fderiv ℝ chart.Φinv y) = _
    rw [← fderiv_comp y hdiffΦ hdiffΦinv, hev.fderiv_eq, fderiv_id]
  let u : Cn n := fderiv ℝ chart.Φinv y (chartBasisVec n μ)
  have hΦu : fderiv ℝ chart.Φ z u = chartBasisVec n μ := by
    have h := congrArg (fun T : ChartSpace n →L[ℝ] ChartSpace n => T (chartBasisVec n μ)) hcomp_id
    simpa [u, ContinuousLinearMap.comp_apply] using h
  have hg_fderiv : fderiv ℝ g z u = partialChart μ wTilde y := by
    have hcomp_g : fderiv ℝ g z = (fderiv ℝ wTilde (chart.Φ z)).comp (fderiv ℝ chart.Φ z) :=
      fderiv_comp z hw hdiffΦ
    have hgu := congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp_g
    rw [ContinuousLinearMap.comp_apply, chart.right_inv hy, hΦu] at hgu
    exact hgu
  have hu_exp : u = ∑ j : Fin n, invFrameCoeff chart μ j y • chart.L j z := by
    have hdet := (chart.adapted.orthonormal z hz).det_frameMatrix_ne_zero
    have key : (frameMatrix fun j => chart.L j z) * dualCoframeMatrix chart.L z = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    apply Cn.ext
    intro i
    have key' : ∀ a, ∑ j : Fin n, chart.L j z i * dualCoframeMatrix chart.L z j a =
        (1 : Matrix (Fin n) (Fin n) ℂ) i a :=
      fun a => by rw [← key, Matrix.mul_apply]; rfl
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    symm
    calc ∑ j : Fin n, (invFrameCoeff chart μ j y • chart.L j z) i
        = ∑ j : Fin n, (∑ a : Fin n, dualCoframeMatrix chart.L z j a * u a) * chart.L j z i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [invFrameCoeff, u, z]
      _ = ∑ a : Fin n, (∑ j : Fin n, chart.L j z i * dualCoframeMatrix chart.L z j a) * u a := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      _ = u i := by
            simp only [key', Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
  have hdz_sum : dzDir u g z =
      ∑ j : Fin n, invFrameCoeff chart μ j y * (chart.L j).apply g z := by
    conv_lhs => rw [hu_exp]
    have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
        dzDir (∑ j ∈ s, c j • chart.L j z) g z = ∑ j ∈ s, c j * (chart.L j).apply g z := by
      classical
      intro s c
      induction s using Finset.induction_on with
      | empty => simp [dzDir]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dzDir_add_dir, dzDir_smul_dir, ih,
          VField.apply_eq_dzDir]
    exact key Finset.univ _
  have hdzbar_sum : dzbarDir u g z =
      ∑ j : Fin n, starRingEnd ℂ (invFrameCoeff chart μ j y) * (chart.L j).applyBar g z := by
    conv_lhs => rw [hu_exp]
    have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
        dzbarDir (∑ j ∈ s, c j • chart.L j z) g z =
          ∑ j ∈ s, starRingEnd ℂ (c j) * (chart.L j).applyBar g z := by
      classical
      intro s c
      induction s using Finset.induction_on with
      | empty => simp [dzbarDir]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dzbarDir_add_dir, dzbarDir_smul_dir, ih,
          VField.applyBar_eq_dzbarDir]
    exact key Finset.univ _
  rw [← hg_fderiv, fderiv_eq_dzDir_add_dzbarDir, hdz_sum, hdzbar_sum]

/-- Continuous-on-`closure Ω` + `S.Ω`-agreement gives `AEStronglyMeasurable` and `IntegrableOn ‖·‖^2`. -/
private lemma scalar_meas_and_int_of_continuousOn_closure {n : ℕ} (S : Setting n)
    {f f_cl : Cn n → ℂ} (hcont : ContinuousOn f_cl (closure S.Ω))
    (heq : Set.EqOn f f_cl S.Ω) :
    AEStronglyMeasurable f (S.dVg.restrict S.Ω) ∧
      IntegrableOn (fun z => ‖f z‖ ^ 2) S.Ω S.dVg := by
  have hm_cl : AEStronglyMeasurable f_cl (S.dVg.restrict S.Ω) :=
    (hcont.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hae : f_cl =ᵐ[S.dVg.restrict S.Ω] f :=
    (ae_restrict_iff' S.isOpen_Ω.measurableSet).2 (Filter.Eventually.of_forall fun z hz => (heq hz).symm)
  have hm : AEStronglyMeasurable f (S.dVg.restrict S.Ω) := hm_cl.congr hae
  have hint_cl : IntegrableOn (fun z => ‖f_cl z‖ ^ 2) S.Ω S.dVg :=
    S.integrableOn_of_continuousOn_closure (hcont.norm.pow 2)
  have hint : IntegrableOn (fun z => ‖f z‖ ^ 2) S.Ω S.dVg :=
    hint_cl.congr_fun (fun z hz => by rw [heq hz]) S.isOpen_Ω.measurableSet
  exact ⟨hm, hint⟩

private lemma continuousOn_closure_of_W_and_K {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ chart.V) {f f_W : Cn n → ℂ}
    (hf_W_cont : ContinuousOn f_W (chart.W ∩ closure S.Ω))
    (hf_W_eq : Set.EqOn f f_W (chart.W ∩ closure S.Ω))
    (hf_K0 : ∀ z ∈ closure S.Ω, z ∉ K → f z = 0) :
    ContinuousOn f (closure S.Ω) := by
  intro z hzcl
  by_cases hzW : z ∈ chart.W
  · have hmem : chart.W ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
      Filter.inter_mem (nhdsWithin_le_nhds (chart.isOpen_W.mem_nhds hzW)) self_mem_nhdsWithin
    have hc := (hf_W_cont z ⟨hzW, hzcl⟩).mono_of_mem_nhdsWithin hmem
    have hev : f =ᶠ[nhdsWithin z (closure S.Ω)] f_W := by
      filter_upwards [hmem] with w hw
      exact hf_W_eq hw
    exact hc.congr_of_eventuallyEq hev (hf_W_eq ⟨hzW, hzcl⟩)
  · have hzK : z ∉ K := fun hm => hzW (chart.V_sub_W (hK_sub hm))
    have hmem : Kᶜ ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
      Filter.inter_mem (nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hzK))
        self_mem_nhdsWithin
    have hev : f =ᶠ[nhdsWithin z (closure S.Ω)] 0 := by
      filter_upwards [hmem] with w hw
      exact hf_K0 w hw.2 hw.1
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (hf_K0 z hzcl hzK)

/-- Setup properties for `wAmb` and its frame derivatives `L_j wAmb`, `L̄_j wAmb`. -/
private lemma wAmb_setup {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
    (ContDiffOn ℝ ∞ g chart.W ∧
      Set.EqOn g wAmb (chart.W ∩ closure S.Ω) ∧
      (∀ z, z ∉ K → wAmb z = 0) ∧
      SupportedInClosure S.Ω chart.V wAmb ∧
      CkUpToBoundary 1 S.Ω chart.W wAmb ∧
      AEStronglyMeasurable wAmb (S.dVg.restrict S.Ω) ∧
      IntegrableOn (fun z => ‖wAmb z‖ ^ 2) S.Ω S.dVg) ∧
    (∀ j : Fin n,
      ContDiffOn ℝ ∞ ((chart.L j).apply g) chart.W ∧
      ContDiffOn ℝ ∞ ((chart.L j).applyBar g) chart.W ∧
      SupportedInClosure S.Ω chart.V ((chart.L j).apply wAmb) ∧
      SupportedInClosure S.Ω chart.V ((chart.L j).applyBar wAmb) ∧
      CkUpToBoundary 1 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) wAmb) ∧
      CkUpToBoundary 1 S.Ω chart.W (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) ∧
      AEStronglyMeasurable ((chart.L j).apply wAmb) (S.dVg.restrict S.Ω) ∧
      IntegrableOn (fun z => ‖(chart.L j).apply wAmb z‖ ^ 2) S.Ω S.dVg ∧
      AEStronglyMeasurable ((chart.L j).applyBar wAmb) (S.dVg.restrict S.Ω) ∧
      IntegrableOn (fun z => ‖(chart.L j).applyBar wAmb z‖ ^ 2) S.Ω S.dVg) := by
  classical
  intro wAmb g
  have hg_sm : ContDiffOn ℝ ∞ g chart.W :=
    (wTilde.smooth ⊤).comp_contDiffOn chart.smooth_Φ
  have hg_eq : Set.EqOn g wAmb (chart.W ∩ closure S.Ω) := by
    intro z hz
    have hzcl : (chart.Φ z).2 ≤ 0 := by
      rw [chart.last_eq_r z hz.1]
      exact (S.mem_closure_iff z).mp hz.2
    show wTilde (chart.Φ z) = if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    simp only [hz, ↓reduceIte]
    exact hwTilde hzcl
  have hwAmb_zero_K : ∀ z, z ∉ K → wAmb z = 0 := by
    intro z hzK
    show (if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0) = 0
    split_ifs with hz
    · have hzcl : (chart.Φ z).2 ≤ 0 := by
        rw [chart.last_eq_r z hz.1]
        exact (S.mem_closure_iff z).mp hz.2
      apply hw_zero (chart.Φ z) hzcl
      rintro ⟨z', hz'K, hzz'⟩
      exact hzK (by rw [← chart.injOn_Φ (chart.V_sub_W (hK_sub hz'K)) hz.1 hzz']; exact hz'K)
    · rfl
  have hwAmb_supp : SupportedInClosure S.Ω chart.V wAmb :=
    (closure_minimal (fun z hz => by_contra fun hzK => hz.2 (hwAmb_zero_K z hzK))
      hK_comp.isClosed).trans hK_sub
  have hwAmb_ev0 : ∀ {z : Cn n}, z ∉ K → wAmb =ᶠ[𝓝 z] 0 := by
    intro z hzK
    filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with z' hz'
    exact hwAmb_zero_K z' hz'
  have hwAmb_ck1 : CkUpToBoundary 1 S.Ω chart.W wAmb :=
    ⟨chart.W, g, chart.isOpen_W, Set.inter_subset_left, hg_sm.of_le (by simp), hg_eq⟩
  have hwAmb_cont : ContinuousOn wAmb (closure S.Ω) :=
    continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
      (hg_sm.continuousOn.mono Set.inter_subset_left) (fun z hz => (hg_eq hz).symm)
      (fun z _ hzK => hwAmb_zero_K z hzK)
  have hwAmb_L2 := scalar_meas_and_int_of_continuousOn_closure S hwAmb_cont (fun _ _ => rfl)
  refine ⟨⟨hg_sm, hg_eq, hwAmb_zero_K, hwAmb_supp, hwAmb_ck1, hwAmb_L2.1, hwAmb_L2.2⟩, fun j => ?_⟩
  have hLj_g_sm : ContDiffOn ℝ ∞ ((chart.L j).apply g) chart.W :=
    ContDiffOn.sum fun a _ =>
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a).mul
        (hg_sm.dz chart.isOpen_W a)
  have hLbarj_g_sm : ContDiffOn ℝ ∞ ((chart.L j).applyBar g) chart.W :=
    ContDiffOn.sum fun a _ =>
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
        ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a)).mul
        (hg_sm.dzbar chart.isOpen_W a)
  have hLj_supp : SupportedInClosure S.Ω chart.V ((chart.L j).apply wAmb) := by
    refine (closure_minimal (fun z hz => ?_) hK_comp.isClosed).trans hK_sub
    by_contra hzK
    apply hz.2
    simp only [VField.apply_def, dz, dzDir, (hwAmb_ev0 hzK).fderiv_eq]
    simp
  have hLbarj_supp : SupportedInClosure S.Ω chart.V ((chart.L j).applyBar wAmb) := by
    refine (closure_minimal (fun z hz => ?_) hK_comp.isClosed).trans hK_sub
    by_contra hzK
    apply hz.2
    simp only [VField.applyBar_def, dzbar, dzbarDir, (hwAmb_ev0 hzK).fderiv_eq]
    simp
  have hLj_cl_ck1 : CkUpToBoundary 1 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) wAmb) :=
    ⟨chart.W, (chart.L j).apply g, chart.isOpen_W, Set.inter_subset_left,
      hLj_g_sm.of_le (by simp),
      fun z hz => (vfieldApplyClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hz.2).symm⟩
  have hLbarj_cl_ck1 : CkUpToBoundary 1 S.Ω chart.W (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) :=
    ⟨chart.W, (chart.L j).applyBar g, chart.isOpen_W, Set.inter_subset_left,
      hLbarj_g_sm.of_le (by simp),
      fun z hz => (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hz.2).symm⟩
  have hLj_cont_cl : ContinuousOn (vfieldApplyClosure S.Ω (chart.L j) wAmb) (closure S.Ω) := by
    refine continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
      (hLj_g_sm.continuousOn.mono Set.inter_subset_left) ?_ ?_
    · intro z hz
      exact vfieldApplyClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hz.2
    · intro z hzcl hzK
      have hf0 : vfieldApplyClosure S.Ω (chart.L j) wAmb z = (chart.L j).apply (0 : Cn n → ℂ) z :=
        vfieldApplyClosure_eq_of_ext S.isOpen_Ω hK_comp.isClosed.isOpen_compl (chart.L j)
          contDiffOn_const (fun w' hw' => (hwAmb_zero_K w' hw'.1).symm) hzK hzcl
      rw [hf0]
      simp [VField.apply_def, dz, dzDir]
  have hLj_L2 := scalar_meas_and_int_of_continuousOn_closure S hLj_cont_cl
    (fun z hz => (vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz).symm)
  have hLbarj_cont_cl : ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) (closure S.Ω) := by
    refine continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
      (hLbarj_g_sm.continuousOn.mono Set.inter_subset_left) ?_ ?_
    · intro z hz
      exact vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hz.2
    · intro z hzcl hzK
      have hf0 : vfieldApplyBarClosure S.Ω (chart.L j) wAmb z =
          (chart.L j).applyBar (0 : Cn n → ℂ) z :=
        vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hK_comp.isClosed.isOpen_compl (chart.L j)
          contDiffOn_const (fun w' hw' => (hwAmb_zero_K w' hw'.1).symm) hzK hzcl
      rw [hf0]
      simp [VField.applyBar_def, dzbar, dzbarDir]
  have hLbarj_L2 := scalar_meas_and_int_of_continuousOn_closure S hLbarj_cont_cl
    (fun z hz => (vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz).symm)
  exact ⟨hLj_g_sm, hLbarj_g_sm, hLj_supp, hLbarj_supp, hLj_cl_ck1, hLbarj_cl_ck1,
    hLj_L2.1, hLj_L2.2, hLbarj_L2.1, hLbarj_L2.2⟩

private lemma step1_proof {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    ∫⁻ y in halfSpaceClosed (2 * n - 1),
      ENNReal.ofReal
        ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) ≤
    ENNReal.ofReal
      (gradConst S chart * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
        ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb))) := by
  classical
  intro wAmb
  obtain ⟨⟨hg_sm, hg_eq, -, -, -, -, -⟩, hLprops⟩ :=
    wAmb_setup S chart wTilde hwTilde hK_comp hK_sub hw_zero
  let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
  have hccm := (chartCoeffMem S chart (SmoothOnClosure.zero (F := FormFiber n 0 0) S.Ω)
    (SupportedInClosure.zero _ _)).2.2.2
  have hΦK_comp : IsCompact (chart.Φ '' K) :=
    hK_comp.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono (hK_sub.trans chart.V_sub_W))
  set M_c : ℝ :=
    (Finset.univ : Finset (Fin (2 * n) × Fin n)).sup'
      ⟨(⟨0, by have := S.hn; omega⟩, ⟨0, S.hn⟩), Finset.mem_univ _⟩
      (fun p => chartCoeffSupNorm S chart (invFrameCoeff chart p.1 p.2))
  have hMc_nn : 0 ≤ M_c :=
    (chartCoeffSupNorm_nonneg S chart _).trans
      (le_gradConst_Mc S chart ⟨0, by have := S.hn; omega⟩ ⟨0, S.hn⟩)
  let indL : Fin n → ChartSpace n → ℂ := fun j =>
    Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
      (chartIdentify chart ((chart.L j).apply wAmb))
  let indLbar : Fin n → ChartSpace n → ℂ := fun j =>
    Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
      (chartIdentify chart ((chart.L j).applyBar wAmb))
  have hpt : ∀ y ∈ halfSpaceOpen (2 * n - 1),
      ENNReal.ofReal
        ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) ≤
      ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) *
        ∑ j : Fin n,
          (ENNReal.ofReal (‖indL j y‖ ^ 2) + ENNReal.ofReal (‖indLbar j y‖ ^ 2)) := by
    intro y hy_open
    by_cases hyK : y ∈ chart.Φ '' K
    · have hyW : y ∈ chart.Φ '' chart.W :=
        (Set.image_mono (hK_sub.trans chart.V_sub_W)) hyK
      have hy_st : y ∈ standingChartCompactSet S chart :=
        ⟨Set.image_mono (hK_sub.trans subset_closure) hyK, halfSpaceOpen_subset_closed (2 * n - 1) hy_open⟩
      have hw_ev : w =ᶠ[𝓝 y] wTilde := by
        filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy_open] with y' hy'
        exact (hwTilde (halfSpaceOpen_subset_closed (2 * n - 1) hy')).symm
      have hsplit_sum :
          (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2 =
            ∑ μ : Fin (2 * n), ‖partialChart μ wTilde y‖ ^ 2 := by
        let e : Fin (2 * n) ≃ Fin ((2 * n - 1) + 1) := finCongr (by have := S.hn; omega)
        symm
        rw [Fintype.sum_equiv e (fun μ => ‖partialChart μ wTilde y‖ ^ 2)
            (fun μ' => ‖partialChart (e.symm μ') wTilde y‖ ^ 2) (fun μ => by simp),
          Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun α _ => ?_
          have hlt : α.val < 2 * n - 1 := α.isLt
          simp [e, partialChart, partialTangential, tangentialUnit, chartBasisVec, hlt,
            hw_ev.fderiv_eq]
        · simp [e, partialChart, partialNormal, chartBasisVec, hw_ev.fderiv_eq]
      have hzW : chart.Φinv y ∈ chart.W := chart.mapsTo_Φinv hyW
      have hzΩ : chart.Φinv y ∈ S.Ω := by
        rw [S.isDef.mem_iff, chart.r_Φinv hyW]
        exact hy_open
      have hLg_eq : ∀ j : Fin n, (chart.L j).apply g (chart.Φinv y) =
          (chart.L j).apply wAmb (chart.Φinv y) := by
        intro j
        have hev : g =ᶠ[𝓝 (chart.Φinv y)] wAmb := by
          filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w' hw'
          exact hg_eq ⟨hw'.1, subset_closure hw'.2⟩
        simp only [VField.apply_def, dz_congr_of_eventuallyEq hev]
      have hLbarg_eq : ∀ j : Fin n, (chart.L j).applyBar g (chart.Φinv y) =
          (chart.L j).applyBar wAmb (chart.Φinv y) := by
        intro j
        have hev : g =ᶠ[𝓝 (chart.Φinv y)] wAmb := by
          filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w' hw'
          exact hg_eq ⟨hw'.1, subset_closure hw'.2⟩
        simp only [VField.applyBar_def, dzbar_congr_of_eventuallyEq hev]
      have hμ_bound : ∀ μ : Fin (2 * n),
          ‖partialChart μ wTilde y‖ ^ 2 ≤
            2 * (n : ℝ) * M_c ^ 2 * ∑ j : Fin n,
              (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2) := by
        intro μ
        have hy_rw : chart.Φ (chart.Φinv y) = y := chart.right_inv hyW
        have hw_diff : DifferentiableAt ℝ wTilde (chart.Φ (chart.Φinv y)) := by
          rw [hy_rw]; exact wTilde.differentiableAt
        have hexp := partialChart_eq_invFrameCoeff_sum chart μ hw_diff hyW
        have hc_le : ∀ j : Fin n, ‖invFrameCoeff chart μ j y‖ ≤ M_c := fun j =>
          (le_chartCoeffSupNorm_of_continuousOn S chart
            ((contDiffOn_invFrameCoeff chart μ j).continuousOn.mono
              (standingChartCompactSet_subset_image_W S chart)) hy_st).trans
            (le_gradConst_Mc S chart μ j)
        have hnorm_le : ‖partialChart μ wTilde y‖ ≤
            M_c * ∑ j : Fin n,
              (‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖) := by
          rw [hexp]
          calc ‖∑ j : Fin n, invFrameCoeff chart μ j y * (chart.L j).apply g (chart.Φinv y) +
                  ∑ j : Fin n, starRingEnd ℂ (invFrameCoeff chart μ j y) *
                    (chart.L j).applyBar g (chart.Φinv y)‖
              ≤ ∑ j : Fin n, ‖invFrameCoeff chart μ j y * (chart.L j).apply g (chart.Φinv y)‖ +
                  ∑ j : Fin n, ‖starRingEnd ℂ (invFrameCoeff chart μ j y) *
                    (chart.L j).applyBar g (chart.Φinv y)‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
            _ = ∑ j : Fin n, (‖invFrameCoeff chart μ j y‖ * ‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                  ‖invFrameCoeff chart μ j y‖ * ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [norm_mul, RCLike.norm_conj, hLg_eq j, hLbarg_eq j]
            _ ≤ ∑ j : Fin n, (M_c * ‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                  M_c * ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖) := by
                refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
                · exact mul_le_mul_of_nonneg_right (hc_le j) (norm_nonneg _)
                · exact mul_le_mul_of_nonneg_right (hc_le j) (norm_nonneg _)
            _ = M_c * ∑ j : Fin n,
                  (‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                    ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
        have hsq1 : ‖partialChart μ wTilde y‖ ^ 2 ≤
            (M_c * ∑ j : Fin n,
              (‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n =>
          ‖(chart.L j).apply wAmb (chart.Φinv y)‖ + ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖)
        simp only [Finset.card_fin] at hcs
        have hsq2 : ∑ j : Fin n, (‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
              ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖) ^ 2 ≤
            2 * ∑ j : Fin n, (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
              ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [sq_nonneg (‖(chart.L j).apply wAmb (chart.Φinv y)‖ -
            ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖)]
        calc ‖partialChart μ wTilde y‖ ^ 2
            ≤ M_c ^ 2 * (∑ j : Fin n, (‖(chart.L j).apply wAmb (chart.Φinv y)‖ +
                ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖)) ^ 2 := by
                rwa [mul_pow] at hsq1
          _ ≤ M_c ^ 2 * ((n : ℝ) * (2 * ∑ j : Fin n,
                (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                  ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2))) := by
                gcongr
                exact hcs.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
          _ = 2 * (n : ℝ) * M_c ^ 2 * ∑ j : Fin n,
                (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                  ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2) := by ring
      have htot : (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2 ≤
          4 * (n : ℝ) ^ 2 * M_c ^ 2 * ∑ j : Fin n,
            (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
              ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2) := by
        rw [hsplit_sum]
        calc ∑ μ : Fin (2 * n), ‖partialChart μ wTilde y‖ ^ 2
            ≤ ∑ _μ : Fin (2 * n), (2 * (n : ℝ) * M_c ^ 2 * ∑ j : Fin n,
                (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                  ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2)) :=
              Finset.sum_le_sum fun μ _ => hμ_bound μ
          _ = 4 * (n : ℝ) ^ 2 * M_c ^ 2 * ∑ j : Fin n,
                (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                  ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul,
                Nat.cast_ofNat]
              ring
      have hymem : y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) :=
        ⟨hyW, halfSpaceOpen_subset_closed (2 * n - 1) hy_open⟩
      calc ENNReal.ofReal
            ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2)
          ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2 * ∑ j : Fin n,
              (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2 +
                ‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2)) := ENNReal.ofReal_le_ofReal htot
        _ = ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) * ∑ j : Fin n,
              (ENNReal.ofReal (‖(chart.L j).apply wAmb (chart.Φinv y)‖ ^ 2) +
                ENNReal.ofReal (‖(chart.L j).applyBar wAmb (chart.Φinv y)‖ ^ 2)) := by
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
              congr 1
              refine Finset.sum_congr rfl fun j _ =>
                ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
        _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [indL, indLbar, Set.indicator_of_mem hymem, chartIdentify_apply]
    · have hw_ev0 : w =ᶠ[𝓝 y] 0 := by
        have ho : IsOpen (halfSpaceOpen (2 * n - 1) \ chart.Φ '' K) :=
          (isOpen_halfSpaceOpen (2 * n - 1)).sdiff hΦK_comp.isClosed
        filter_upwards [ho.mem_nhds ⟨hy_open, hyK⟩] with y' hy'
        exact hw_zero y' (halfSpaceOpen_subset_closed (2 * n - 1) hy'.1) hy'.2
      have hzero : (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
          ‖partialNormal w y‖ ^ 2 = 0 := by
        simp [partialTangential, partialNormal, hw_ev0.fderiv_eq]
      rw [hzero, ENNReal.ofReal_zero]
      exact bot_le
  have hae_ind : ∀ (f_W : Cn n → ℂ) (f : Cn n → ℂ),
      ContinuousOn f_W chart.W →
      Set.EqOn f f_W (chart.W ∩ S.Ω) →
      AEMeasurable (fun y => ENNReal.ofReal
          (‖Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
            (chartIdentify chart f) y‖ ^ 2))
        (MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))) := by
    intro f_W f hfW_cont hfeq
    let U : Set (ChartSpace n) := chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1)
    have hU_open : IsOpen U := chart.isOpen_image.inter (isOpen_halfSpaceOpen (2 * n - 1))
    have hcont_U : ContinuousOn (fun y => ENNReal.ofReal (‖f_W (chart.Φinv y)‖ ^ 2)) U := by
      have hcomp : ContinuousOn (fun y => f_W (chart.Φinv y)) U :=
        hfW_cont.comp (chart.smooth_Φinv.continuousOn.mono Set.inter_subset_left)
          (fun y hy => chart.mapsTo_Φinv hy.1)
      exact ENNReal.continuous_ofReal.comp_continuousOn (hcomp.norm.pow 2)
    have hae_U : AEMeasurable
        (Set.indicator U (fun y => ENNReal.ofReal (‖f_W (chart.Φinv y)‖ ^ 2)))
        (MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))) := by
      have h1 : AEMeasurable (fun y => ENNReal.ofReal (‖f_W (chart.Φinv y)‖ ^ 2))
          ((MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))).restrict U) :=
        hcont_U.aemeasurable hU_open.measurableSet
      rw [aemeasurable_indicator_iff hU_open.measurableSet]
      exact h1
    refine hae_U.congr ((MeasureTheory.ae_restrict_iff' (isOpen_halfSpaceOpen (2 * n - 1)).measurableSet).2 ?_)
    refine Filter.Eventually.of_forall fun y hy_open => ?_
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · have hyU : y ∈ U := ⟨hyW, hy_open⟩
      have hymem : y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) :=
        ⟨hyW, halfSpaceOpen_subset_closed (2 * n - 1) hy_open⟩
      have hzW : chart.Φinv y ∈ chart.W := chart.mapsTo_Φinv hyW
      have hzΩ : chart.Φinv y ∈ S.Ω := by
        rw [S.isDef.mem_iff, chart.r_Φinv hyW]
        exact hy_open
      dsimp only
      rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hymem, chartIdentify_apply,
        hfeq ⟨hzW, hzΩ⟩]
    · have hyU : y ∉ U := fun h => hyW h.1
      have hymem : y ∉ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) := fun h => hyW h.1
      dsimp only
      rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hymem, norm_zero, sq, mul_zero,
        ENNReal.ofReal_zero]
  have hae_L : ∀ j : Fin n, AEMeasurable
      (fun y => ENNReal.ofReal (‖indL j y‖ ^ 2))
      (MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))) := fun j =>
    hae_ind ((chart.L j).apply g) ((chart.L j).apply wAmb) (hLprops j).1.continuousOn
      (fun z hz => by
        have hnb : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds hz] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        simp only [VField.apply_def, dz_congr_of_eventuallyEq hnb])
  have hae_Lbar : ∀ j : Fin n, AEMeasurable
      (fun y => ENNReal.ofReal (‖indLbar j y‖ ^ 2))
      (MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))) := fun j =>
    hae_ind ((chart.L j).applyBar g) ((chart.L j).applyBar wAmb) (hLprops j).2.1.continuousOn
      (fun z hz => by
        have hnb : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds hz] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        simp only [VField.applyBar_def, dzbar_congr_of_eventuallyEq hnb])
  have hL_flat : ∀ j : Fin n,
      flatNormSqENN (indL j) ≤
        ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).apply wAmb)) := by
    intro j
    have hj := hLprops j
    have hbd := (hccm ((chart.L j).apply wAmb) hj.2.2.2.2.2.2.1 hj.2.2.2.2.2.2.2.1 hj.2.2.1).1
    have hmul := mul_le_mul_of_nonneg_left hbd (zero_le : 0 ≤ ENNReal.ofReal (kappaMin S chart)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le),
      inv_mul_cancel₀ (kappaMin_pos S chart).ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le)] at hmul
    exact hmul
  have hLbar_flat : ∀ j : Fin n,
      flatNormSqENN (indLbar j) ≤
        ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).applyBar wAmb)) := by
    intro j
    have hj := hLprops j
    have hbd := (hccm ((chart.L j).applyBar wAmb) hj.2.2.2.2.2.2.2.2.1 hj.2.2.2.2.2.2.2.2.2 hj.2.2.2.1).1
    have hmul := mul_le_mul_of_nonneg_left hbd (zero_le : 0 ≤ ENNReal.ofReal (kappaMin S chart)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le),
      inv_mul_cancel₀ (kappaMin_pos S chart).ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le)] at hmul
    exact hmul
  have hopen_sub : halfSpaceOpen (2 * n - 1) ⊆ halfSpaceClosed (2 * n - 1) :=
    halfSpaceOpen_subset_closed (2 * n - 1)
  calc ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2)
      = ∫⁻ y in halfSpaceOpen (2 * n - 1),
          ENNReal.ofReal
            ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) :=
        MeasureTheory.setLIntegral_congr halfSpaceClosed_ae_eq_open
    _ ≤ ∫⁻ y in halfSpaceOpen (2 * n - 1),
          ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) *
            ∑ j : Fin n,
              (ENNReal.ofReal (‖indL j y‖ ^ 2) + ENNReal.ofReal (‖indLbar j y‖ ^ 2)) :=
        MeasureTheory.setLIntegral_mono' (isOpen_halfSpaceOpen (2 * n - 1)).measurableSet hpt
    _ = ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) *
          ∑ j : Fin n,
            ((∫⁻ y in halfSpaceOpen (2 * n - 1), ENNReal.ofReal (‖indL j y‖ ^ 2)) +
              (∫⁻ y in halfSpaceOpen (2 * n - 1), ENNReal.ofReal (‖indLbar j y‖ ^ 2))) := by
        have hae_pair : ∀ j : Fin n,
            AEMeasurable (fun y => ENNReal.ofReal (‖indL j y‖ ^ 2) + ENNReal.ofReal (‖indLbar j y‖ ^ 2))
              (MeasureTheory.volume.restrict (halfSpaceOpen (2 * n - 1))) :=
          fun j => (hae_L j).add (hae_Lbar j)
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [MeasureTheory.lintegral_finsetSum' _ (fun j _ => hae_pair j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact MeasureTheory.lintegral_add_left' (hae_L j) _
    _ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) *
          ∑ j : Fin n, (flatNormSqENN (indL j) + flatNormSqENN (indLbar j)) := by
        gcongr with j
        · exact MeasureTheory.lintegral_mono_set hopen_sub
        · exact MeasureTheory.lintegral_mono_set hopen_sub
    _ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2 * M_c ^ 2) *
          ∑ j : Fin n,
            (ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).apply wAmb)) +
              ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).applyBar wAmb))) := by
        gcongr with j
        · exact hL_flat j
        · exact hLbar_flat j
    _ = ENNReal.ofReal
          (gradConst S chart * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
            ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb))) := by
        have hk_nn : 0 ≤ (kappaMin S chart)⁻¹ := inv_nonneg.mpr (kappaMin_pos S chart).le
        have hL_nn : ∀ j : Fin n, 0 ≤ S.scalarNormSq ((chart.L j).apply wAmb) := fun _ =>
          MeasureTheory.integral_nonneg fun _ => sq_nonneg _
        have hB_nn : ∀ j : Fin n, 0 ≤ S.scalarNormSq ((chart.L j).applyBar wAmb) := fun _ =>
          MeasureTheory.integral_nonneg fun _ => sq_nonneg _
        have hpair : ∀ j : Fin n,
            ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).apply wAmb)) +
              ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).applyBar wAmb)) =
            ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).apply wAmb) +
              (kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).applyBar wAmb)) := fun j =>
          (ENNReal.ofReal_add (mul_nonneg hk_nn (hL_nn j)) (mul_nonneg hk_nn (hB_nn j))).symm
        simp_rw [hpair]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => add_nonneg
            (mul_nonneg hk_nn (hL_nn j)) (mul_nonneg hk_nn (hB_nn j))),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hfin : ∑ j : Fin n, ((kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).apply wAmb) +
              (kappaMin S chart)⁻¹ * S.scalarNormSq ((chart.L j).applyBar wAmb)) =
            (kappaMin S chart)⁻¹ * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
              ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
        rw [hfin]
        unfold gradConst
        change 4 * (n : ℝ) ^ 2 * M_c ^ 2 * _ = (4 * (n : ℝ) ^ 2 * M_c ^ 2 / kappaMin S chart) * _
        ring

private lemma step2_proof {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0)
    (j : Fin n) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    (S.scalarNormSq ((chart.L j).apply wAmb) : ℂ) -
      (S.scalarNormSq ((chart.L j).applyBar wAmb) : ℂ) =
    -(S.scalarInner wAmb (fun z =>
        ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)) -
      S.scalarInner (fun z => divFrame S chart j z * wAmb z)
        (vfieldApplyClosure S.Ω (chart.L j) wAmb) +
      S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
        (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) +
      (boundaryIntegral S chart (fun z =>
          (chart.L j).apply (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
        boundaryIntegral S chart (fun z =>
          (chart.L j).applyBar (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z))) := by
  classical
  intro wAmb
  obtain ⟨⟨hg_sm, hg_eq, -, hwAmb_supp, hwAmb_ck1, -, -⟩, hLprops⟩ :=
    wAmb_setup S chart wTilde hwTilde hK_comp hK_sub hw_zero
  let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
  have hwAmb_supp' : SupportedInClosure S.Ω chart.V wAmb := hwAmb_supp
  have hj := hLprops j
  let h1 := vfieldApplyClosure S.Ω (chart.L j) wAmb
  let h2 := vfieldApplyBarClosure S.Ω (chart.L j) wAmb
  have hφ0 : CkUpToBoundary 1 S.Ω chart.W (0 : Cn n → ℝ) := CkUpToBoundary.zero 1 S.Ω chart.W
  have hδ0 : ∀ f : Cn n → ℂ, deltaScalar S chart.L 0 j f = vfieldApplyClosure S.Ω (chart.L j) f := by
    intro f
    funext z
    have h0 : cplx (0 : Cn n → ℝ) = 0 := rfl
    simp [deltaScalar, h0, vfieldApplyClosure_zero S.isOpen_Ω]
  have hibp := (ibpChart S chart).2
  have eq1 := (hibp 0 wAmb h1 hφ0 hwAmb_ck1 hj.2.2.2.2.1
    (SupportedInClosure.mul_conj_of_left hwAmb_supp' h1) j).2.1
  have eq2 := (hibp 0 wAmb h2 hφ0 hwAmb_ck1 hj.2.2.2.2.2.1
    (SupportedInClosure.mul_conj_of_left hwAmb_supp' h2) j).1
  simp only [scalarWeightedInner_zero_weight, hδ0, Pi.zero_apply, neg_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one] at eq1 eq2
  have hnorm1 : S.scalarInner h1 h1 = (S.scalarNormSq ((chart.L j).apply wAmb) : ℂ) := by
    rw [← scalarWeightedInner_zero_weight S h1 h1, scalarWeightedInner_self,
      scalarWeightedNormSq_congr_open S (fun _ _ => rfl)
        (fun z hz => vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz),
      scalarWeightedNormSq_zero_weight]
  have hnorm2 : S.scalarInner h2 h2 = (S.scalarNormSq ((chart.L j).applyBar wAmb) : ℂ) := by
    rw [← scalarWeightedInner_zero_weight S h2 h2, scalarWeightedInner_self,
      scalarWeightedNormSq_congr_open S (fun _ _ => rfl)
        (fun z hz => vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz),
      scalarWeightedNormSq_zero_weight]
  have h1_ck0 : CkUpToBoundary 0 S.Ω chart.W (vfieldApplyBarClosure S.Ω (chart.L j) h1) := by
    have hsm : ContDiffOn ℝ ∞ ((chart.L j).applyBar ((chart.L j).apply g)) chart.W :=
      ContDiffOn.sum fun a _ =>
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a)).mul
          (hj.1.dzbar chart.isOpen_W a)
    refine ⟨chart.W, (chart.L j).applyBar ((chart.L j).apply g), chart.isOpen_W,
      Set.inter_subset_left, hsm.of_le (by simp), fun z hz => ?_⟩
    exact (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
      (hj.1.of_le (by simp))
      (fun w' hw' => (vfieldApplyClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hw'.1 hw'.2).symm) hz.1 hz.2).symm
  have h2_ck0 : CkUpToBoundary 0 S.Ω chart.W (vfieldApplyClosure S.Ω (chart.L j) h2) := by
    have hsm : ContDiffOn ℝ ∞ ((chart.L j).apply ((chart.L j).applyBar g)) chart.W :=
      ContDiffOn.sum fun a _ =>
        ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a).mul
          (hj.2.1.dz chart.isOpen_W a)
    refine ⟨chart.W, (chart.L j).apply ((chart.L j).applyBar g), chart.isOpen_W,
      Set.inter_subset_left, hsm.of_le (by simp), fun z hz => ?_⟩
    exact (vfieldApplyClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
      (hj.2.1.of_le (by simp))
      (fun w' hw' => (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L j)
        (hg_sm.of_le (by simp)) hg_eq hw'.1 hw'.2).symm) hz.1 hz.2).symm
  have hint1 : IntegrableOn
      (fun z => wAmb z * starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) h1 z)) S.Ω S.dVg := by
    have h := integrableOn_scalarWeighted_of_ckUpToBoundary S chart
      (CkUpToBoundary.zero 0 S.Ω chart.W) (hwAmb_ck1.of_le (by simp)) h1_ck0
      (SupportedInClosure.mul_conj_of_left hwAmb_supp' _)
    simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] using h
  have hint2 : IntegrableOn
      (fun z => wAmb z * starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) h2 z)) S.Ω S.dVg := by
    have h := integrableOn_scalarWeighted_of_ckUpToBoundary S chart
      (CkUpToBoundary.zero 0 S.Ω chart.W) (hwAmb_ck1.of_le (by simp)) h2_ck0
      (SupportedInClosure.mul_conj_of_left hwAmb_supp' _)
    simpa only [Pi.zero_apply, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] using h
  have hcomm_eq :
      S.scalarInner wAmb (vfieldApplyBarClosure S.Ω (chart.L j) h1) -
        S.scalarInner wAmb (vfieldApplyClosure S.Ω (chart.L j) h2) =
      S.scalarInner wAmb (fun z =>
        ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z) := by
    unfold Setting.scalarInner
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    dsimp only
    by_cases hzW : z ∈ chart.W
    · have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
      have hwAmb_sm : ContDiffOn ℝ ∞ wAmb (chart.W ∩ S.Ω) :=
        (hg_sm.mono Set.inter_subset_left).congr fun w' hw' => (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
      have hbar_sm : (CVField.ofBar (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
        ⟨contDiffOn_const, (chart.adapted.smooth_L j).mono Set.inter_subset_left⟩
      have hhol_sm : (CVField.ofHol (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
        ⟨(chart.adapted.smooth_L j).mono Set.inter_subset_left, contDiffOn_const⟩
      have hbr := CVField.SmoothOn.bracket_apply hbar_sm hhol_sm hwAmb_sm hWΩ_open ⟨hzW, hz⟩
      simp only [CVField.apply_ofBar, CVField.apply_ofHol] at hbr
      have h1_ev : h1 =ᶠ[𝓝 z] (chart.L j).apply wAmb := by
        filter_upwards [S.isOpen_Ω.mem_nhds hz] with w' hw'
        exact vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hw'
      have h2_ev : h2 =ᶠ[𝓝 z] (chart.L j).applyBar wAmb := by
        filter_upwards [S.isOpen_Ω.mem_nhds hz] with w' hw'
        exact vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hw'
      have h1_val : vfieldApplyBarClosure S.Ω (chart.L j) h1 z =
          (chart.L j).applyBar ((chart.L j).apply wAmb) z := by
        rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) h1 hz]
        simp only [VField.applyBar_def, dzbar_congr_of_eventuallyEq h1_ev]
      have h2_val : vfieldApplyClosure S.Ω (chart.L j) h2 z =
          (chart.L j).apply ((chart.L j).applyBar wAmb) z := by
        rw [vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) h2 hz]
        simp only [VField.apply_def, dz_congr_of_eventuallyEq h2_ev]
      rw [h1_val, h2_val, hbr, map_sub]
      ring
    · have hz_zero : wAmb z = 0 := hwAmb_supp.eq_zero_outside (subset_closure hz)
        (fun hzV => hzW (chart.V_sub_W hzV))
      simp [hz_zero]
  rw [hnorm1] at eq1
  rw [hnorm2] at eq2
  linear_combination eq1 - eq2 - hcomm_eq

private lemma step3_tangential_proof {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (w : ChartSpace n → ℂ) (j : Fin n) (hj : j ≠ S.normalIdx) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    boundaryIntegral S chart (fun z =>
        (chart.L j).apply (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
      boundaryIntegral S chart (fun z =>
        (chart.L j).applyBar (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)) = 0 := by
  intro wAmb
  have h1 : boundaryIntegral S chart (fun z =>
      (chart.L j).apply (cplx S.r) z * wAmb z *
        starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) = 0 :=
    boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => by
      simp [chart.adapted.tangential j hj z hz.1]
  have h2 : boundaryIntegral S chart (fun z =>
      (chart.L j).applyBar (cplx S.r) z * wAmb z *
        starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)) = 0 :=
    boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => by
      simp [chart.adapted.applyBar_tangential hj hz.1]
  rw [h1, h2, sub_zero]

private lemma bdryWeight_smooth_supp {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {χ_b : TangentialSpace (2 * n - 1) → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ_b) (hχ_supp : HasCompactSupport χ_b)
    (hχ_sub : tsupport χ_b ⊆ chartBoundarySlice chart) (α : Fin (2 * n - 1)) :
    ContDiff ℝ ∞ (bdryWeight S chart χ_b α) ∧
      HasCompactSupport (bdryWeight S chart χ_b α) := by
  let μ : Fin (2 * n) := ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
  let U := chartBoundarySlice chart
  have hU : IsOpen U := isOpen_chartBoundarySlice chart
  have hpair_sm : ContDiffOn ℝ ∞ (fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ))) U :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmap : Set.MapsTo (fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ))) U
      (chart.Φ '' chart.W) := fun _ hx => hx
  have hnu : ContDiffOn ℝ ∞ (fun x => (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((chart.adapted.contDiffOn_nu_r.comp chart.smooth_Φinv chart.mapsTo_Φinv).comp hpair_sm hmap)
  have hkap : ContDiffOn ℝ ∞ (fun x => (kappaChart S chart (x, 0) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_kappaChart S chart).comp hpair_sm hmap)
  have hell : ContDiffOn ℝ ∞ (fun x => ellCoeff chart S.normalIdx μ (x, 0)) U :=
    (contDiffOn_ellCoeff chart S.normalIdx μ).comp hpair_sm hmap
  have hτ : ContDiffOn ℝ ∞ (fun x => starRingEnd ℂ
      (ellCoeff chart S.normalIdx μ (x, 0) - starRingEnd ℂ (ellCoeff chart S.normalIdx μ (x, 0)))) U :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
      (hell.sub ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hell))
  have hχc : ContDiff ℝ ∞ (fun x => (χ_b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_sm
  have hsm_U : ContDiffOn ℝ ∞ (bdryWeight S chart χ_b α) U :=
    (((hχc.contDiffOn.mul hnu).mul hkap).mul hτ)
  have hsm : ContDiff ℝ ∞ (bdryWeight S chart χ_b α) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ_b
    · exact hsm_U.contDiffAt (hU.mem_nhds (hχ_sub hx))
    · have hev : bdryWeight S chart χ_b α =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with x' hx'
        simp [bdryWeight, hx']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsupp : HasCompactSupport (bdryWeight S chart χ_b α) :=
    ((hχ_supp.comp_left Complex.ofReal_zero).mul_right.mul_right).mul_right
  exact ⟨hsm, hsupp⟩

private lemma boundaryTrace_smooth_supp {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0) :
    ContDiff ℝ ∞ (boundaryTrace w) ∧ HasCompactSupport (boundaryTrace w) := by
  have hw_eq : boundaryTrace w = fun x => wTilde (x, (0 : ℝ)) := by
    funext x
    exact (hwTilde (show ((x, (0 : ℝ)) : ChartSpace n) ∈ halfSpaceClosed (2 * n - 1) from
      by simp [halfSpaceClosed])).symm
  have hsm : ContDiff ℝ ∞ (boundaryTrace w) := by
    rw [hw_eq]
    exact (wTilde.smooth ⊤).comp (contDiff_id.prodMk contDiff_const)
  have hΦK : IsCompact (chart.Φ '' K) :=
    hK_comp.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono (hK_sub.trans chart.V_sub_W))
  have hK0 : IsCompact (Prod.fst '' (chart.Φ '' K)) := hΦK.image continuous_fst
  have hsupp : HasCompactSupport (boundaryTrace w) := by
    refine HasCompactSupport.of_support_subset_isCompact hK0 ?_
    intro x hx
    have hx_mem : (x, (0 : ℝ)) ∈ chart.Φ '' K := by
      by_contra hnot
      exact hx (hw_zero (x, (0 : ℝ)) (by simp [halfSpaceClosed]) hnot)
    exact ⟨(x, (0 : ℝ)), hx_mem, rfl⟩
  exact ⟨hsm, hsupp⟩

private lemma step3_normal_proof {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0)
    {χ_b : TangentialSpace (2 * n - 1) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ_b)
    (hχ_supp : HasCompactSupport χ_b) (hχ_sub : tsupport χ_b ⊆ chartBoundarySlice chart)
    (hχ_one : ∀ x : TangentialSpace (2 * n - 1),
      (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V → χ_b x = 1) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    boundaryIntegral S chart (fun z =>
        (chart.L S.normalIdx).apply (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L S.normalIdx) wAmb z)) -
      boundaryIntegral S chart (fun z =>
        (chart.L S.normalIdx).applyBar (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L S.normalIdx) wAmb z)) =
    ∑ α : Fin (2 * n - 1),
      ∫ x : TangentialSpace (2 * n - 1),
        bdryWeight S chart χ_b α x * boundaryTrace w x *
          starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1)) := by
  classical
  intro wAmb
  obtain ⟨⟨hg_sm, hg_eq, -, -, -, -, -⟩, hLprops⟩ :=
    wAmb_setup S chart wTilde hwTilde hK_comp hK_sub hw_zero
  let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
  have hg_eq' : Set.EqOn g wAmb (chart.W ∩ closure S.Ω) := hg_eq
  obtain ⟨hwb_sm, hwb_supp⟩ := boundaryTrace_smooth_supp chart wTilde hwTilde hK_comp hK_sub hw_zero
  have hχ_wb : ∀ x : TangentialSpace (2 * n - 1),
      (χ_b x : ℂ) * boundaryTrace w x = boundaryTrace w x := by
    intro x
    by_cases hx : boundaryTrace w x = 0
    · simp [hx]
    · have hxK : (x, (0 : ℝ)) ∈ chart.Φ '' K := by
        by_contra hnot
        exact hx (hw_zero (x, (0 : ℝ)) (by simp [halfSpaceClosed]) hnot)
      have hx_clV : (x, (0 : ℝ)) ∈ chart.Φ '' closure chart.V :=
        Set.image_mono (hK_sub.trans subset_closure) hxK
      rw [hχ_one x hx_clV, Complex.ofReal_one, one_mul]
  let U := chartBoundarySlice chart
  have hU : IsOpen U := isOpen_chartBoundarySlice chart
  have hpair_sm : ContDiffOn ℝ ∞ (fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ))) U :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmap : Set.MapsTo (fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ))) U
      (chart.Φ '' chart.W) := fun _ hx => hx
  have hsmooth_ext : ∀ (A_W : Cn n → ℂ), ContDiffOn ℝ ∞ A_W chart.W →
      ∃ H : TangentialSpace (2 * n - 1) → ℂ,
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        ∀ x ∈ U, H x = (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
          (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
          starRingEnd ℂ (A_W (chart.Φinv (x, 0))) := by
    intro A_W hAW
    let H : TangentialSpace (2 * n - 1) → ℂ := fun x =>
      (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
        (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
        starRingEnd ℂ (A_W (chart.Φinv (x, 0)))
    refine ⟨H, ?_, ?_, fun _ _ => rfl⟩
    · have hnu : ContDiffOn ℝ ∞ (fun x => (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((chart.adapted.contDiffOn_nu_r.comp chart.smooth_Φinv chart.mapsTo_Φinv).comp hpair_sm hmap)
      have hkap : ContDiffOn ℝ ∞ (fun x => (kappaChart S chart (x, 0) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_kappaChart S chart).comp hpair_sm hmap)
      have hA : ContDiffOn ℝ ∞ (fun x => starRingEnd ℂ (A_W (chart.Φinv (x, 0)))) U :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          ((hAW.comp chart.smooth_Φinv chart.mapsTo_Φinv).comp hpair_sm hmap)
      have hχc : ContDiff ℝ ∞ (fun x => (χ_b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_sm
      have hsm_U : ContDiffOn ℝ ∞ H U :=
        ((((hχc.contDiffOn.mul hnu).mul hkap).mul hwb_sm.contDiffOn).mul hA)
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ tsupport χ_b
      · exact hsm_U.contDiffAt (hU.mem_nhds (hχ_sub hx))
      · have hev : H =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with x' hx'
          simp [H, hx']
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact (((hχ_supp.comp_left Complex.ofReal_zero).mul_right.mul_right).mul_right).mul_right
  obtain ⟨H₁, hH₁_sm, hH₁_supp, hH₁_eq⟩ :=
    hsmooth_ext ((chart.L S.normalIdx).apply g) (hLprops S.normalIdx).1
  obtain ⟨H₂, hH₂_sm, hH₂_supp, hH₂_eq⟩ :=
    hsmooth_ext ((chart.L S.normalIdx).applyBar g) (hLprops S.normalIdx).2.1
  have hb1 : boundaryIntegral S chart (fun z =>
        (chart.L S.normalIdx).apply (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L S.normalIdx) wAmb z)) =
      ∫ x in U, H₁ x := by
    refine MeasureTheory.setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    dsimp only
    have hz := Φinv_mem_W_inter_frontier_of_mem_slice chart hx
    have hzcl : chart.Φinv (x, 0) ∈ closure S.Ω := frontier_subset_closure hz.2
    have hw_val : wAmb (chart.Φinv (x, 0)) = boundaryTrace w x := by
      rw [← hg_eq' ⟨hz.1, hzcl⟩]
      have hw_eq := hwTilde (show ((x, (0 : ℝ)) : ChartSpace n) ∈ halfSpaceClosed (2 * n - 1) from
        by simp [halfSpaceClosed])
      dsimp only [g, boundaryTrace]
      rw [chart.right_inv hx]
      exact hw_eq
    have hv_val : vfieldApplyClosure S.Ω (chart.L S.normalIdx) wAmb (chart.Φinv (x, 0)) =
        (chart.L S.normalIdx).apply g (chart.Φinv (x, 0)) :=
      vfieldApplyClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L S.normalIdx)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hzcl
    rw [hH₁_eq x hx, chart.adapted.apply_normal_eq_nu_r hz.1, hw_val, hv_val]
    calc (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) * boundaryTrace w x *
          starRingEnd ℂ ((chart.L S.normalIdx).apply g (chart.Φinv (x, 0))) *
          (kappaChart S chart (x, 0) : ℂ)
        = (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) * (kappaChart S chart (x, 0) : ℂ) *
            ((χ_b x : ℂ) * boundaryTrace w x) *
            starRingEnd ℂ ((chart.L S.normalIdx).apply g (chart.Φinv (x, 0))) := by
            rw [hχ_wb x]; ring
      _ = _ := by ring
  have hb2 : boundaryIntegral S chart (fun z =>
        (chart.L S.normalIdx).applyBar (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L S.normalIdx) wAmb z)) =
      ∫ x in U, H₂ x := by
    refine MeasureTheory.setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    dsimp only
    have hz := Φinv_mem_W_inter_frontier_of_mem_slice chart hx
    have hzcl : chart.Φinv (x, 0) ∈ closure S.Ω := frontier_subset_closure hz.2
    have hw_val : wAmb (chart.Φinv (x, 0)) = boundaryTrace w x := by
      rw [← hg_eq' ⟨hz.1, hzcl⟩]
      have hw_eq := hwTilde (show ((x, (0 : ℝ)) : ChartSpace n) ∈ halfSpaceClosed (2 * n - 1) from
        by simp [halfSpaceClosed])
      dsimp only [g, boundaryTrace]
      rw [chart.right_inv hx]
      exact hw_eq
    have hv_val : vfieldApplyBarClosure S.Ω (chart.L S.normalIdx) wAmb (chart.Φinv (x, 0)) =
        (chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0)) :=
      vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω chart.isOpen_W (chart.L S.normalIdx)
        (hg_sm.of_le (by simp)) hg_eq hz.1 hzcl
    rw [hH₂_eq x hx, chart.adapted.applyBar_normal hz.1, hw_val, hv_val]
    calc (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) * boundaryTrace w x *
          starRingEnd ℂ ((chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0))) *
          (kappaChart S chart (x, 0) : ℂ)
        = (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) * (kappaChart S chart (x, 0) : ℂ) *
            ((χ_b x : ℂ) * boundaryTrace w x) *
            starRingEnd ℂ ((chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0))) := by
            rw [hχ_wb x]; ring
      _ = _ := by ring
  let term : Fin (2 * n - 1) → TangentialSpace (2 * n - 1) → ℂ := fun α x =>
    bdryWeight S chart χ_b α x * boundaryTrace w x *
      starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))
  have hterm_int : ∀ α : Fin (2 * n - 1), Integrable (term α) volume := by
    intro α
    obtain ⟨hψ_sm, hψ_supp⟩ := bdryWeight_smooth_supp S chart hχ_sm hχ_supp hχ_sub α
    have hderiv_sm : ContDiff ℝ ∞
        (fun x => starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp
        (((contDiff_infty_iff_fderiv.mp hwb_sm).2).clm_apply contDiff_const)
    have hsm : ContDiff ℝ ∞ (term α) := ((hψ_sm.mul hwb_sm).mul hderiv_sm)
    have hsupp : HasCompactSupport (term α) := (hψ_supp.mul_right).mul_right
    exact hsm.continuous.integrable_of_hasCompactSupport hsupp
  have hdiff_on_U : ∀ x ∈ U, H₁ x - H₂ x = ∑ α : Fin (2 * n - 1), term α x := by
    intro x hx
    rw [hH₁_eq x hx, hH₂_eq x hx]
    have hL_chain : (chart.L S.normalIdx).apply g (chart.Φinv (x, 0)) =
        ∑ μ : Fin (2 * n), ellCoeff chart S.normalIdx μ (x, 0) * partialChart μ wTilde (x, 0) :=
      ellCoeff_pushforward_chain_rule chart S.normalIdx hx wTilde.differentiableAt
    have hLbar_chain : (chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0)) =
        ∑ μ : Fin (2 * n),
          starRingEnd ℂ (ellCoeff chart S.normalIdx μ (x, 0)) * partialChart μ wTilde (x, 0) := by
      have hc := cvfieldChartCoeff_pushforward_chain_rule chart
        (CVField.ofBar (chart.L S.normalIdx)) hx wTilde.differentiableAt
      change (chart.L S.normalIdx).applyBar (chartUnidentify chart ⇑wTilde) (chart.Φinv (x, 0)) = _
      simpa only [CVField.apply_ofBar, cvfieldChartCoeff_ofBar, vfieldChartCoeff_frame] using hc
    have hsub_chain :
        (chart.L S.normalIdx).apply g (chart.Φinv (x, 0)) -
          (chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0)) =
        ∑ α : Fin (2 * n - 1),
          (ellCoeff chart S.normalIdx ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ (x, 0) -
            starRingEnd ℂ (ellCoeff chart S.normalIdx
              ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ (x, 0))) *
            fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1) := by
      rw [hL_chain, hLbar_chain, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      let e : Fin (2 * n) ≃ Fin ((2 * n - 1) + 1) := finCongr (by have := S.hn; omega)
      rw [Fintype.sum_equiv e _ (fun μ' =>
          (ellCoeff chart S.normalIdx (e.symm μ') (x, 0) -
            starRingEnd ℂ (ellCoeff chart S.normalIdx (e.symm μ') (x, 0))) *
            partialChart (e.symm μ') wTilde (x, 0))
        (fun μ => by simp), Fin.sum_univ_castSucc]
      have hlast_idx : e.symm (Fin.last (2 * n - 1)) = chartNormalIdx S.hn := by
        apply Fin.ext; rfl
      have hlast : (ellCoeff chart S.normalIdx (e.symm (Fin.last (2 * n - 1))) (x, 0) -
          starRingEnd ℂ (ellCoeff chart S.normalIdx (e.symm (Fin.last (2 * n - 1))) (x, 0))) *
          partialChart (e.symm (Fin.last (2 * n - 1))) wTilde (x, 0) = 0 := by
        rw [hlast_idx, ellCoeff_normal_eq_nu_r chart hx, Complex.conj_ofReal, sub_self, zero_mul]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun α _ => ?_
      have he_idx : e.symm (Fin.castSucc α) =
          ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ := by
        apply Fin.ext; rfl
      have hderiv_eq : partialChart ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
          wTilde (x, 0) = fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1) := by
        have hwb_eq : boundaryTrace w = fun x' => wTilde (x', (0 : ℝ)) := by
          funext x'
          exact (hwTilde (show ((x', (0 : ℝ)) : ChartSpace n) ∈ halfSpaceClosed (2 * n - 1) from
            by simp [halfSpaceClosed])).symm
        have hcomp : fderiv ℝ (fun x' => wTilde (x', (0 : ℝ))) x =
            (fderiv ℝ wTilde (x, (0 : ℝ))).comp (ContinuousLinearMap.inl ℝ _ ℝ) :=
          (wTilde.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (0 : ℝ))).fderiv
        rw [hwb_eq, hcomp]
        have hlt : α.val < 2 * n - 1 := α.isLt
        simp [partialChart, chartBasisVec, hlt]
      rw [he_idx, hderiv_eq]
    calc (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
          (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
          starRingEnd ℂ ((chart.L S.normalIdx).apply g (chart.Φinv (x, 0))) -
        (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
          (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
          starRingEnd ℂ ((chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0)))
        = (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
            (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
            starRingEnd ℂ ((chart.L S.normalIdx).apply g (chart.Φinv (x, 0)) -
              (chart.L S.normalIdx).applyBar g (chart.Φinv (x, 0))) := by
            rw [map_sub]; ring
      _ = (χ_b x : ℂ) * (nu_r S chart.L (chart.Φinv (x, 0)) : ℂ) *
            (kappaChart S chart (x, 0) : ℂ) * boundaryTrace w x *
            ∑ α : Fin (2 * n - 1),
              starRingEnd ℂ (ellCoeff chart S.normalIdx
                ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ (x, 0) -
                starRingEnd ℂ (ellCoeff chart S.normalIdx
                  ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ (x, 0))) *
              starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1)) := by
            rw [hsub_chain, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun α _ => map_mul _ _ _
      _ = ∑ α : Fin (2 * n - 1), term α x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            dsimp only [term, bdryWeight]
            ring
  have hdiff_compl : ∀ x ∉ U, (∑ α : Fin (2 * n - 1), term α x) = 0 := by
    intro x hx
    have hxts : x ∉ tsupport χ_b := fun hm => hx (hχ_sub hm)
    have hχ0 : χ_b x = 0 := image_eq_zero_of_notMem_tsupport hxts
    simp [term, bdryWeight, hχ0]
  rw [hb1, hb2, ← MeasureTheory.integral_sub
    (hH₁_sm.continuous.integrable_of_hasCompactSupport hH₁_supp).integrableOn
    (hH₂_sm.continuous.integrable_of_hasCompactSupport hH₂_supp).integrableOn,
    MeasureTheory.setIntegral_congr_fun hU.measurableSet hdiff_on_U,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hdiff_compl,
    MeasureTheory.integral_finsetSum _ (fun α _ => hterm_int α)]

private lemma schwartz_bessel_memLp {d : ℕ} (S_f : 𝓢(TangentialSpace d, ℂ)) (t : ℝ) :
    ∃ hm : MemLp (fun ξ : TangentialSpace d =>
        ((japaneseBracket ξ ^ t : ℝ) : ℂ) * (fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) ξ)
      2 volume,
    sobolevNormSqL2 t (S_f.toLp 2 volume) ≠ ⊤ ∧
    ‖hm.toLp _‖ ^ 2 = (sobolevNormSqL2 t (S_f.toLp 2 volume)).toReal := by
  let F : 𝓢(TangentialSpace d, ℂ) := fourierSchwartz d S_f
  have hae : (fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) =ᵐ[volume] ⇑F := by
    rw [toLp_fourierSchwartz]
    exact F.coeFn_toLp 2 volume
  let N : ℕ := ⌈((d : ℝ) + 2 * t) / 2⌉₊ + 1
  have hN : (d : ℝ) + 2 * t < 2 * (N : ℝ) := by
    have hceil := Nat.le_ceil (((d : ℝ) + 2 * t) / 2)
    push_cast [N]
    linarith
  let H : 𝓢(TangentialSpace d, ℂ) := (fun g : 𝓢(TangentialSpace d, ℂ) => g - Δ g)^[N] S_f
  let A : ℝ := fourierScale d * ∫ x : TangentialSpace d, ‖H x‖
  have hA : ∀ ζ : TangentialSpace d, (1 + ‖ζ‖ ^ 2) ^ N * ‖F ζ‖ ≤ A := by
    intro ζ
    have hpow := Catlin.Cited.fourierL2_one_sub_laplacian_pow_schwartz S_f N ζ
    have hbd := Catlin.Cited.fourierL2_le_L1_schwartz H ζ
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖F ζ‖
        = ‖(((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ N) * F ζ‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖fourierSchwartz d H ζ‖ := by rw [hpow]
      _ ≤ A := hbd
  have hdec := (Catlin.Cited.integrabilityBracket_tangential_decay_of_pow_le hN
    F.continuous.aestronglyMeasurable hA).1
  let B : ℝ := fourierScale d * ∫ x : TangentialSpace d, ‖S_f x‖
  have hB : ∀ ζ : TangentialSpace d, ‖F ζ‖ ≤ B :=
    fun ζ => Catlin.Cited.fourierL2_le_L1_schwartz S_f ζ
  have hB_nn : 0 ≤ B := mul_nonneg (fourierScale_pos d).le (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
  have hint_sq : Integrable
      (fun ξ : TangentialSpace d => japaneseBracket ξ ^ (2 * t) * ‖F ξ‖ ^ 2) volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : TangentialSpace d => japaneseBracket ξ ^ (2 * t) * ‖F ξ‖ ^ 2) volume := by
      refine Continuous.aestronglyMeasurable ?_
      refine (((continuous_const (y := (1 : ℝ)).add (continuous_norm.pow 2)).sqrt).rpow_const
        (fun ξ => Or.inl (by simpa only [Pi.add_apply, Pi.pow_apply, japaneseBracket] using
          (japaneseBracket_pos ξ).ne'))).mul (F.continuous.norm.pow 2)
    refine (hdec.const_mul B).mono' hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    have hJ : 0 ≤ japaneseBracket ξ ^ (2 * t) := (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
    rw [Real.norm_of_nonneg (mul_nonneg hJ (sq_nonneg _))]
    calc japaneseBracket ξ ^ (2 * t) * ‖F ξ‖ ^ 2
        = (japaneseBracket ξ ^ (2 * t) * ‖F ξ‖) * ‖F ξ‖ := by ring
      _ ≤ (japaneseBracket ξ ^ (2 * t) * ‖F ξ‖) * B :=
          mul_le_mul_of_nonneg_left (hB ξ) (mul_nonneg hJ (norm_nonneg _))
      _ = B * (japaneseBracket ξ ^ (2 * t) * ‖F ξ‖) := by ring
  have hint_ae : Integrable (fun ξ : TangentialSpace d =>
      ‖((japaneseBracket ξ ^ t : ℝ) : ℂ) *
        (fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) ξ‖ ^ 2) volume := by
    refine hint_sq.congr ?_
    filter_upwards [hae] with ξ hξ
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hJ t).le,
      mul_pow, ← Real.rpow_two (japaneseBracket ξ ^ t), ← Real.rpow_mul hJ.le]
    congr 2
    ring
  have haesm : AEStronglyMeasurable (fun ξ : TangentialSpace d =>
      ((japaneseBracket ξ ^ t : ℝ) : ℂ) *
        (fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) ξ) volume := by
    have hJm : Measurable (fun ξ : TangentialSpace d => ((japaneseBracket ξ ^ t : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.measurable.comp ?_
      exact (((continuous_const.add (continuous_norm.pow 2)).sqrt).measurable).pow_const t
    exact hJm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hm : MemLp (fun ξ : TangentialSpace d =>
      ((japaneseBracket ξ ^ t : ℝ) : ℂ) *
        (fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) ξ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm haesm).mpr hint_ae
  have hsob_eq : sobolevNormSqL2 t (S_f.toLp 2 volume) =
      ENNReal.ofReal (∫ ξ : TangentialSpace d, japaneseBracket ξ ^ (2 * t) * ‖F ξ‖ ^ 2) := by
    unfold sobolevNormSqL2
    have hcongr : (fun ξ : TangentialSpace d => ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) *
        ‖(fourier d (S_f.toLp 2 volume) : TangentialSpace d → ℂ) ξ‖ ^ 2)) =ᵐ[volume]
        fun ξ => ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) * ‖F ξ‖ ^ 2) := by
      filter_upwards [hae] with ξ hξ
      rw [hξ]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun ξ =>
        mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le (sq_nonneg _))]
  have hfin : sobolevNormSqL2 t (S_f.toLp 2 volume) ≠ ⊤ := by
    rw [hsob_eq]
    exact ENNReal.ofReal_ne_top
  have hnorm_eq : ‖hm.toLp _‖ ^ 2 = (sobolevNormSqL2 t (S_f.toLp 2 volume)).toReal := by
    rw [hsob_eq, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun ξ =>
      mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le (sq_nonneg _))]
    have h1 : ‖hm.toLp _‖ ^ 2 = RCLike.re (inner ℂ (hm.toLp _) (hm.toLp _)) :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (hm.toLp _)
    rw [h1, MeasureTheory.L2.inner_def]
    change Complex.reCLM (∫ ξ, inner ℂ ((hm.toLp _ : TangentialSpace d → ℂ) ξ)
      ((hm.toLp _ : TangentialSpace d → ℂ) ξ)) = _
    rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner _ _)]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, hae] with ξ hξ1 hξ2
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    change RCLike.re (inner ℂ ((hm.toLp _ : TangentialSpace d → ℂ) ξ)
      ((hm.toLp _ : TangentialSpace d → ℂ) ξ)) = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξ1, hξ2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hJ t).le, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hJ.le]
    congr 2
    ring
  exact ⟨hm, hfin, hnorm_eq⟩

private lemma step4_proof {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0)
    {χ_b : TangentialSpace (2 * n - 1) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ_b)
    (hχ_supp : HasCompactSupport χ_b) (hχ_sub : tsupport χ_b ⊆ chartBoundarySlice chart) :
    sobolevNormSqFn (1 / 2) (boundaryTrace w) ≠ ⊤ ∧
    ∀ α : Fin (2 * n - 1),
      ‖∫ x : TangentialSpace (2 * n - 1),
          bdryWeight S chart χ_b α x * boundaryTrace w x *
            starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))‖ ≤
        bdryAlphaConst S chart χ_b α * sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
  obtain ⟨hwb_sm, hwb_supp⟩ := boundaryTrace_smooth_supp chart wTilde hwTilde hK_comp hK_sub hw_zero
  let S_wb : 𝓢(TangentialSpace (2 * n - 1), ℂ) := hwb_supp.toSchwartzMap hwb_sm
  have hwb_mem : MemLp (boundaryTrace w) 2 volume := S_wb.memLp 2 volume
  have hS_wb_toLp : hwb_mem.toLp (boundaryTrace w) = S_wb.toLp 2 volume := rfl
  obtain ⟨_, hwb_L2_fin, _⟩ := schwartz_bessel_memLp S_wb (1 / 2)
  have hwb_fin : sobolevNormSqFn (1 / 2) (boundaryTrace w) ≠ ⊤ := by
    classical
    unfold sobolevNormSqFn
    split_ifs with hm
    · rw [hS_wb_toLp]
      exact hwb_L2_fin
    · exact absurd hwb_mem hm
  refine ⟨hwb_fin, fun α => ?_⟩
  obtain ⟨hψ_sm, hψ_supp⟩ := bdryWeight_smooth_supp S chart hχ_sm hχ_supp hχ_sub α
  let u : TangentialSpace (2 * n - 1) → ℂ := fun x => bdryWeight S chart χ_b α x * boundaryTrace w x
  have hu_sm : ContDiff ℝ ∞ u := hψ_sm.mul hwb_sm
  have hu_supp : HasCompactSupport u := hψ_supp.mul_right
  let S_u : 𝓢(TangentialSpace (2 * n - 1), ℂ) := hu_supp.toSchwartzMap hu_sm
  let v : TangentialSpace (2 * n - 1) → ℂ :=
    fun x => fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1)
  have hv_sm : ContDiff ℝ ∞ v := ((contDiff_infty_iff_fderiv.mp hwb_sm).2).clm_apply contDiff_const
  have hv_supp : HasCompactSupport v := hwb_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single α 1)
  let S_v : 𝓢(TangentialSpace (2 * n - 1), ℂ) := hv_supp.toSchwartzMap hv_sm
  obtain ⟨hU_mem, _, hU_norm⟩ := schwartz_bessel_memLp S_u (1 / 2)
  obtain ⟨hV_mem, _, hV_norm⟩ := schwartz_bessel_memLp S_v (-(1 / 2))
  have hplan := Catlin.Cited.fourierL2_plancherel_integral (S_u.toLp 2 volume) (S_v.toLp 2 volume)
  have hLHS : (∫ x : TangentialSpace (2 * n - 1),
        bdryWeight S chart χ_b α x * boundaryTrace w x *
          starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))) =
      ∫ x : TangentialSpace (2 * n - 1),
        (S_u.toLp 2 volume : TangentialSpace (2 * n - 1) → ℂ) x *
          starRingEnd ℂ ((S_v.toLp 2 volume : TangentialSpace (2 * n - 1) → ℂ) x) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [S_u.coeFn_toLp 2 volume, S_v.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have hRHS : (∫ ξ : TangentialSpace (2 * n - 1),
        (fourier (2 * n - 1) (S_u.toLp 2 volume) : TangentialSpace (2 * n - 1) → ℂ) ξ *
          starRingEnd ℂ ((fourier (2 * n - 1) (S_v.toLp 2 volume) :
            TangentialSpace (2 * n - 1) → ℂ) ξ)) =
      inner ℂ (hV_mem.toLp _) (hU_mem.toLp _) := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hU_mem.coeFn_toLp, hV_mem.coeFn_toLp] with ξ hξU hξV
    rw [hξU, hξV, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hcancel : japaneseBracket ξ ^ (1 / 2 : ℝ) * japaneseBracket ξ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.rpow_neg hJ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hJ _).ne']
    calc (fourier (2 * n - 1) (S_u.toLp 2 volume) : TangentialSpace (2 * n - 1) → ℂ) ξ *
          starRingEnd ℂ ((fourier (2 * n - 1) (S_v.toLp 2 volume) :
            TangentialSpace (2 * n - 1) → ℂ) ξ)
        = ((japaneseBracket ξ ^ (1 / 2 : ℝ) * japaneseBracket ξ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((fourier (2 * n - 1) (S_u.toLp 2 volume) : TangentialSpace (2 * n - 1) → ℂ) ξ *
              starRingEnd ℂ ((fourier (2 * n - 1) (S_v.toLp 2 volume) :
                TangentialSpace (2 * n - 1) → ℂ) ξ)) := by rw [hcancel, Complex.ofReal_one, one_mul]
      _ = _ := by rw [Complex.ofReal_mul]; ring
  have hCS : ‖∫ x : TangentialSpace (2 * n - 1),
        bdryWeight S chart χ_b α x * boundaryTrace w x *
          starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))‖ ≤
      ‖hV_mem.toLp _‖ * ‖hU_mem.toLp _‖ := by
    rw [hLHS, hplan, hRHS]
    exact norm_inner_le_norm (hV_mem.toLp _) (hU_mem.toLp _)
  have hU_mul : S_u.toLp 2 volume = mulL2 (bdryWeight S chart χ_b α) (S_wb.toLp 2 volume) := by
    symm
    refine Catlin.Cited.mulL2_eq_of_ae ?_
    filter_upwards [S_u.coeFn_toLp 2 volume, S_wb.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
    rfl
  have hfc := (fourierCommutator hψ_sm hψ_supp (S_wb.toLp 2 volume)).2.2 (1 / 2 : ℝ)
  rw [← hU_mul] at hfc
  have hsob_u : sobolevNormSqL2 (1 / 2) (S_u.toLp 2 volume) ≤
      ENNReal.ofReal (bdryAlphaConst S chart χ_b α ^ 2) *
        sobolevNormSqL2 (1 / 2) (S_wb.toLp 2 volume) := by
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
    have hdiv : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    simpa only [habs, hdiv, bdryAlphaConst] using hfc
  have hU_sq : ‖hU_mem.toLp _‖ ^ 2 ≤
      bdryAlphaConst S chart χ_b α ^ 2 * sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
    have hwb_real_eq : sobolevNormSqReal (1 / 2) (boundaryTrace w) =
        (sobolevNormSqL2 (1 / 2) (S_wb.toLp 2 volume)).toReal := by
      unfold sobolevNormSqReal sobolevNormSqFn
      split_ifs with hm
      · rw [hS_wb_toLp]
      · exact absurd hwb_mem hm
    rw [hU_norm, hwb_real_eq]
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwb_L2_fin) hsob_u
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hle
    exact hle
  have hU_le : ‖hU_mem.toLp _‖ ≤
      bdryAlphaConst S chart χ_b α * Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w)) := by
    calc ‖hU_mem.toLp _‖ = Real.sqrt (‖hU_mem.toLp _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (bdryAlphaConst S chart χ_b α ^ 2 * sobolevNormSqReal (1 / 2) (boundaryTrace w)) :=
          Real.sqrt_le_sqrt hU_sq
      _ = bdryAlphaConst S chart χ_b α * Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (bdryAlphaConst_nonneg S chart χ_b α)]
  have hsob_v : sobolevNormSqL2 (-(1 / 2)) (S_v.toLp 2 volume) ≤
      sobolevNormSqL2 (1 / 2) (S_wb.toLp 2 volume) := by
    have hae_v : (fourier (2 * n - 1) (S_v.toLp 2 volume) : TangentialSpace (2 * n - 1) → ℂ) =ᵐ[volume]
        fourierIntegralRd v := by
      rw [toLp_fourierSchwartz]
      filter_upwards [(fourierSchwartz (2 * n - 1) S_v).coeFn_toLp 2 volume] with ξ hξ
      rw [hξ, fourierSchwartz_apply_eq_integral]
      rfl
    have hae_wb : (fourier (2 * n - 1) (S_wb.toLp 2 volume) : TangentialSpace (2 * n - 1) → ℂ) =ᵐ[volume]
        fourierIntegralRd (boundaryTrace w) := by
      rw [toLp_fourierSchwartz]
      filter_upwards [(fourierSchwartz (2 * n - 1) S_wb).coeFn_toLp 2 volume] with ξ hξ
      rw [hξ, fourierSchwartz_apply_eq_integral]
      rfl
    unfold sobolevNormSqL2
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [hae_v, hae_wb] with ξ hξv hξwb
    rw [hξv, hξwb, Catlin.Cited.fourierL2_deriv_compactSupport hwb_sm hwb_supp α ξ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hξα : ‖Complex.I * (ξ α : ℂ)‖ ≤ japaneseBracket ξ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ξ α).trans (norm_le_japaneseBracket ξ)
    have hmul : ‖Complex.I * (ξ α : ℂ) * fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2 ≤
        japaneseBracket ξ ^ 2 * ‖fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξα 2) (sq_nonneg _)
    calc japaneseBracket ξ ^ (2 * -(1 / 2 : ℝ)) *
          ‖Complex.I * (ξ α : ℂ) * fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2
        ≤ japaneseBracket ξ ^ (2 * -(1 / 2 : ℝ)) *
            (japaneseBracket ξ ^ 2 * ‖fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hJ _).le
      _ = (japaneseBracket ξ ^ (-1 : ℝ) * japaneseBracket ξ ^ (2 : ℝ)) *
            ‖fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2 := by
          norm_num [Real.rpow_two]; ring
      _ = japaneseBracket ξ ^ (2 * (1 / 2 : ℝ)) * ‖fourierIntegralRd (boundaryTrace w) ξ‖ ^ 2 := by
          rw [← Real.rpow_add hJ]; norm_num
  have hV_sq : ‖hV_mem.toLp _‖ ^ 2 ≤ sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
    have hwb_real_eq : sobolevNormSqReal (1 / 2) (boundaryTrace w) =
        (sobolevNormSqL2 (1 / 2) (S_wb.toLp 2 volume)).toReal := by
      unfold sobolevNormSqReal sobolevNormSqFn
      split_ifs with hm
      · rw [hS_wb_toLp]
      · exact absurd hwb_mem hm
    rw [hV_norm, hwb_real_eq]
    exact ENNReal.toReal_mono hwb_L2_fin hsob_v
  have hV_le : ‖hV_mem.toLp _‖ ≤ Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w)) := by
    calc ‖hV_mem.toLp _‖ = Real.sqrt (‖hV_mem.toLp _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w)) := Real.sqrt_le_sqrt hV_sq
  calc ‖∫ x : TangentialSpace (2 * n - 1),
        bdryWeight S chart χ_b α x * boundaryTrace w x *
          starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))‖
      ≤ ‖hV_mem.toLp _‖ * ‖hU_mem.toLp _‖ := hCS
    _ ≤ Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w)) *
          (bdryAlphaConst S chart χ_b α * Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w))) :=
        mul_le_mul hV_le hU_le (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = bdryAlphaConst S chart χ_b α *
          (Real.sqrt (sobolevNormSqReal (1 / 2) (boundaryTrace w))) ^ 2 := by ring
    _ = bdryAlphaConst S chart χ_b α * sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
        rw [Real.sq_sqrt (by unfold sobolevNormSqReal; exact ENNReal.toReal_nonneg)]

private lemma integral_mul_norm_le {n : ℕ} (S : Setting n) {f₁ f₂ : Cn n → ℂ}
    (hm₁ : AEStronglyMeasurable f₁ (S.dVg.restrict S.Ω))
    (hf₁ : IntegrableOn (fun z => ‖f₁ z‖ ^ 2) S.Ω S.dVg)
    (hm₂ : AEStronglyMeasurable f₂ (S.dVg.restrict S.Ω))
    (hf₂ : IntegrableOn (fun z => ‖f₂ z‖ ^ 2) S.Ω S.dVg) :
    ∫ z in S.Ω, ‖f₁ z‖ * ‖f₂ z‖ ∂S.dVg ≤
      Real.sqrt (S.scalarNormSq f₁) * Real.sqrt (S.scalarNormSq f₂) := by
  have h1 : MemLp (fun z => ‖f₁ z‖) 2 (S.dVg.restrict S.Ω) :=
    (memLp_two_iff_integrable_sq_norm hm₁.norm).mpr
      (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hf₁)
  have h2 : MemLp (fun z => ‖f₂ z‖) 2 (S.dVg.restrict S.Ω) :=
    (memLp_two_iff_integrable_sq_norm hm₂.norm).mpr
      (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hf₂)
  have hinn : (∫ z in S.Ω, ‖f₁ z‖ * ‖f₂ z‖ ∂S.dVg) =
      inner ℝ (h1.toLp _) (h2.toLp _) := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, mul_comm]
    rfl
  have hnorm_sq : ∀ {f : Cn n → ℂ} (h : MemLp (fun z => ‖f z‖) 2 (S.dVg.restrict S.Ω)),
      ‖h.toLp _‖ = Real.sqrt (S.scalarNormSq f) := by
    intro f h
    have hsq : ‖h.toLp _‖ ^ 2 = S.scalarNormSq f := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), MeasureTheory.L2.inner_def]
      unfold Setting.scalarNormSq
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply]
      simp [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc (∫ z in S.Ω, ‖f₁ z‖ * ‖f₂ z‖ ∂S.dVg)
      = inner ℝ (h1.toLp _) (h2.toLp _) := hinn
    _ ≤ |inner ℝ (h1.toLp _) (h2.toLp _)| := le_abs_self _
    _ ≤ ‖h1.toLp _‖ * ‖h2.toLp _‖ := abs_real_inner_le_norm (h1.toLp _) (h2.toLp _)
    _ = Real.sqrt (S.scalarNormSq f₁) * Real.sqrt (S.scalarNormSq f₂) := by
        rw [hnorm_sq h1, hnorm_sq h2]

private lemma step5_proof {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0)
    (χ_b : TangentialSpace (2 * n - 1) → ℝ)
    (hstep2 : let wAmb : Cn n → ℂ := open Classical in
        fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
      ∀ j : Fin n,
        (S.scalarNormSq ((chart.L j).apply wAmb) : ℂ) -
          (S.scalarNormSq ((chart.L j).applyBar wAmb) : ℂ) =
        -(S.scalarInner wAmb (fun z =>
            ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)) -
          S.scalarInner (fun z => divFrame S chart j z * wAmb z)
            (vfieldApplyClosure S.Ω (chart.L j) wAmb) +
          S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
            (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) +
          (boundaryIntegral S chart (fun z =>
              (chart.L j).apply (cplx S.r) z * wAmb z *
                starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
            boundaryIntegral S chart (fun z =>
              (chart.L j).applyBar (cplx S.r) z * wAmb z *
                starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z))))
    (hstep3_tan : let wAmb : Cn n → ℂ := open Classical in
        fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
      ∀ j : Fin n, j ≠ S.normalIdx →
        boundaryIntegral S chart (fun z =>
            (chart.L j).apply (cplx S.r) z * wAmb z *
              starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
          boundaryIntegral S chart (fun z =>
            (chart.L j).applyBar (cplx S.r) z * wAmb z *
              starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)) = 0)
    (hstep3_norm : let wAmb : Cn n → ℂ := open Classical in
        fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
      boundaryIntegral S chart (fun z =>
          (chart.L S.normalIdx).apply (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L S.normalIdx) wAmb z)) -
        boundaryIntegral S chart (fun z =>
          (chart.L S.normalIdx).applyBar (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L S.normalIdx) wAmb z)) =
      ∑ α : Fin (2 * n - 1),
        ∫ x : TangentialSpace (2 * n - 1),
          bdryWeight S chart χ_b α x * boundaryTrace w x *
            starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1)))
    (hstep4 : ∀ α : Fin (2 * n - 1),
      ‖∫ x : TangentialSpace (2 * n - 1),
          bdryWeight S chart χ_b α x * boundaryTrace w x *
            starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))‖ ≤
        bdryAlphaConst S chart χ_b α * sobolevNormSqReal (1 / 2) (boundaryTrace w)) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    ∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb) ≤
      ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) +
        (∑ α : Fin (2 * n - 1), bdryAlphaConst S chart χ_b α) *
          sobolevNormSqReal (1 / 2) (boundaryTrace w) +
        commDivConst S chart * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n,
            (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
  classical
  intro wAmb
  obtain ⟨⟨hg_sm, hg_eq, hwAmb_zero_K, hwAmb_supp, -, hwAmb_m, hwAmb_int⟩, hLprops⟩ :=
    wAmb_setup S chart wTilde hwTilde hK_comp hK_sub hw_zero
  let g : Cn n → ℂ := fun z => wTilde (chart.Φ z)
  have hg_eq' : Set.EqOn g wAmb (chart.W ∩ closure S.Ω) := hg_eq
  have hwAmb_zero_K' : ∀ z, z ∉ K → wAmb z = 0 := hwAmb_zero_K
  have hwAmb_supp' : SupportedInClosure S.Ω chart.V wAmb := hwAmb_supp
  obtain ⟨hK_eq, hMα_bd, hMd_bd⟩ := le_commDivConst_parts S chart
  set M_α : ℝ :=
    (Finset.univ : Finset (Fin n × Fin n)).sup' ⟨(⟨0, S.hn⟩, ⟨0, S.hn⟩), Finset.mem_univ _⟩
      (fun jm => coeffSupNorm S chart (bracketCoeff chart jm.1 jm.1 jm.2))
  set M_d : ℝ :=
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
      (fun j => coeffSupNorm S chart (divFrame S chart j))
  have hMα_nn : 0 ≤ M_α := (coeffSupNorm_nonneg S chart _).trans (hMα_bd ⟨0, S.hn⟩ ⟨0, S.hn⟩)
  have hMd_nn : 0 ≤ M_d := (coeffSupNorm_nonneg S chart _).trans (hMd_bd ⟨0, S.hn⟩)
  have hfb := frameBracket chart.adapted
  have hdiv_cont_W : ∀ j : Fin n, ContinuousOn (divFrame S chart j) chart.W := fun j =>
    (contDiffOn_divFrameChart S chart j).continuousOn.comp chart.smooth_Φ.continuousOn
      (fun z hz => ⟨z, hz, rfl⟩)
  have hdiv_cont : ∀ j : Fin n, ContinuousOn (divFrame S chart j) (standingCompactSet S chart) :=
    fun j => (hdiv_cont_W j).mono (standingCompactSet_subset_W S chart)
  have hprod_int : ∀ m : Fin n,
      IntegrableOn (fun z => ‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖) S.Ω S.dVg ∧
      IntegrableOn (fun z => ‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖) S.Ω S.dVg := by
    intro m
    have hm := hLprops m
    have h1 : MemLp (fun z => ‖wAmb z‖) 2 (S.dVg.restrict S.Ω) :=
      (memLp_two_iff_integrable_sq_norm hwAmb_m.norm).mpr
        (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hwAmb_int)
    have h2 : MemLp (fun z => ‖(chart.L m).apply wAmb z‖) 2 (S.dVg.restrict S.Ω) :=
      (memLp_two_iff_integrable_sq_norm hm.2.2.2.2.2.2.1.norm).mpr
        (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hm.2.2.2.2.2.2.2.1)
    have h3 : MemLp (fun z => ‖(chart.L m).applyBar wAmb z‖) 2 (S.dVg.restrict S.Ω) :=
      (memLp_two_iff_integrable_sq_norm hm.2.2.2.2.2.2.2.2.1.norm).mpr
        (by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hm.2.2.2.2.2.2.2.2.2)
    exact ⟨h1.integrable_mul h2, h1.integrable_mul h3⟩
  have hCS_L : ∀ m : Fin n,
      ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖ ∂S.dVg ≤
        Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) :=
    fun m => integral_mul_norm_le S hwAmb_m hwAmb_int
      (hLprops m).2.2.2.2.2.2.1 (hLprops m).2.2.2.2.2.2.2.1
  have hCS_Lbar : ∀ m : Fin n,
      ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖ ∂S.dVg ≤
        Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb)) :=
    fun m => integral_mul_norm_le S hwAmb_m hwAmb_int
      (hLprops m).2.2.2.2.2.2.2.2.1 (hLprops m).2.2.2.2.2.2.2.2.2
  have hbr_bound : ∀ j : Fin n,
      ‖S.scalarInner wAmb (fun z =>
          ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖ ≤
        M_α * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
            Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
    intro j
    have hpt : ∀ z ∈ S.Ω,
        ‖wAmb z * starRingEnd ℂ
          (((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖ ≤
        ∑ m : Fin n, (M_α * (‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖) +
          M_α * (‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖)) := by
      intro z hz
      by_cases hzK : z ∈ K
      · have hzW : z ∈ chart.W := chart.V_sub_W (hK_sub hzK)
        have hz_st : z ∈ standingCompactSet S chart := ⟨hK_sub hzK |> subset_closure, subset_closure hz⟩
        have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
        have hev_g : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [hWΩ_open.mem_nhds ⟨hzW, hz⟩] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        have hL_eq_g : ∀ m : Fin n, (chart.L m).apply wAmb z = (chart.L m).apply g z := fun m => by
          simp only [VField.apply_def, dz_congr_of_eventuallyEq hev_g]
        have hLbar_eq_g : ∀ m : Fin n, (chart.L m).applyBar wAmb z = (chart.L m).applyBar g z := fun m => by
          simp only [VField.applyBar_def, dzbar_congr_of_eventuallyEq hev_g]
        have hanti : ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z =
            -(((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L j))).apply g z) := by
          have hbar_sm : (CVField.ofBar (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
            ⟨contDiffOn_const, (chart.adapted.smooth_L j).mono Set.inter_subset_left⟩
          have hhol_sm : (CVField.ofHol (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
            ⟨(chart.adapted.smooth_L j).mono Set.inter_subset_left, contDiffOn_const⟩
          have hev_app : ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z =
              ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply g z := by
            simp only [CVField.apply_def, dz_congr_of_eventuallyEq hev_g,
              dzbar_congr_of_eventuallyEq hev_g]
          have hbr1 := CVField.SmoothOn.bracket_apply hbar_sm hhol_sm
            (hg_sm.mono Set.inter_subset_left) hWΩ_open ⟨hzW, hz⟩
          have hbr2 := CVField.SmoothOn.bracket_apply hhol_sm hbar_sm
            (hg_sm.mono Set.inter_subset_left) hWΩ_open ⟨hzW, hz⟩
          rw [hev_app, hbr1, hbr2]
          ring
        have hfb_z := hfb.2 j j z hzW
        have hhol_app : ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L j))).hol.apply g z =
            ∑ m : Fin n, bracketCoeff chart j j m z * (chart.L m).apply g z := by
          rw [VField.apply_eq_dzDir]
          rw [hfb_z.1]
          have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
              dzDir (∑ m ∈ s, c m • chart.L m z) g z = ∑ m ∈ s, c m * (chart.L m).apply g z := by
            intro s c
            induction s using Finset.induction_on with
            | empty => simp [dzDir]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, dzDir_add_dir, dzDir_smul_dir, ih,
                VField.apply_eq_dzDir]
          exact key Finset.univ _
        have hbar_app : ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L j))).bar.applyBar g z =
            -∑ m : Fin n, starRingEnd ℂ (bracketCoeff chart j j m z) * (chart.L m).applyBar g z := by
          rw [VField.applyBar_eq_dzbarDir]
          rw [hfb_z.2]
          have key : ∀ (s : Finset (Fin n)) (c : Fin n → ℂ),
              dzbarDir (∑ m ∈ s, c m • chart.L m z) g z =
                ∑ m ∈ s, starRingEnd ℂ (c m) * (chart.L m).applyBar g z := by
            intro s c
            induction s using Finset.induction_on with
            | empty => simp [dzbarDir]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, dzbarDir_add_dir, dzbarDir_smul_dir, ih,
                VField.applyBar_eq_dzbarDir]
          rw [← neg_one_smul ℂ, dzbarDir_smul_dir, map_neg, map_one, neg_one_mul, key Finset.univ _]
          rfl
        have hexp_br :
            ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z =
            -∑ m : Fin n, bracketCoeff chart j j m z * (chart.L m).apply wAmb z +
              ∑ m : Fin n, starRingEnd ℂ (bracketCoeff chart j j m z) * (chart.L m).applyBar wAmb z := by
          rw [hanti, CVField.apply, hhol_app, hbar_app]
          simp only [hL_eq_g, hLbar_eq_g]
          ring
        have hα_le : ∀ m : Fin n, ‖bracketCoeff chart j j m z‖ ≤ M_α := fun m =>
          (le_coeffSupNorm_of_contDiffOn_W S chart (hfb.1 j j m) hz_st).trans (hMα_bd j m)
        rw [hexp_br, norm_mul, RCLike.norm_conj]
        calc ‖wAmb z‖ * ‖-∑ m : Fin n, bracketCoeff chart j j m z * (chart.L m).apply wAmb z +
                ∑ m : Fin n, starRingEnd ℂ (bracketCoeff chart j j m z) *
                  (chart.L m).applyBar wAmb z‖
            ≤ ‖wAmb z‖ * (∑ m : Fin n, ‖bracketCoeff chart j j m z * (chart.L m).apply wAmb z‖ +
                ∑ m : Fin n, ‖starRingEnd ℂ (bracketCoeff chart j j m z) *
                  (chart.L m).applyBar wAmb z‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (norm_add_le _ _).trans
                (add_le_add (by rw [norm_neg]; exact norm_sum_le _ _) (norm_sum_le _ _))
          _ ≤ ∑ m : Fin n, (M_α * (‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖) +
                M_α * (‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_le_sum fun m _ => ?_
              simp only [norm_mul, RCLike.norm_conj]
              have hm1 : ‖bracketCoeff chart j j m z‖ * ‖(chart.L m).apply wAmb z‖ ≤
                  M_α * ‖(chart.L m).apply wAmb z‖ :=
                mul_le_mul_of_nonneg_right (hα_le m) (norm_nonneg _)
              have hm2 : ‖bracketCoeff chart j j m z‖ * ‖(chart.L m).applyBar wAmb z‖ ≤
                  M_α * ‖(chart.L m).applyBar wAmb z‖ :=
                mul_le_mul_of_nonneg_right (hα_le m) (norm_nonneg _)
              nlinarith [norm_nonneg (wAmb z)]
      · rw [hwAmb_zero_K' z hzK, zero_mul, norm_zero]
        exact Finset.sum_nonneg fun m _ => by positivity
    let F_br : Cn n → ℂ := fun z =>
      (chart.L j).applyBar ((chart.L j).apply g) z -
        (chart.L j).apply ((chart.L j).applyBar g) z
    have hF_br_cont : ContinuousOn F_br chart.W := by
      have h1 : ContDiffOn ℝ ∞ ((chart.L j).applyBar ((chart.L j).apply g)) chart.W :=
        ContDiffOn.sum fun a _ =>
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
            ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a)).mul
            ((hLprops j).1.dzbar chart.isOpen_W a)
      have h2 : ContDiffOn ℝ ∞ ((chart.L j).apply ((chart.L j).applyBar g)) chart.W :=
        ContDiffOn.sum fun a _ =>
          ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a).mul
            ((hLprops j).2.1.dz chart.isOpen_W a)
      exact (h1.sub h2).continuousOn
    let br_cl : Cn n → ℂ := fun z =>
      if z ∈ chart.W ∩ closure S.Ω then g z * starRingEnd ℂ (F_br z) else 0
    have hbr_cl_cont : ContinuousOn br_cl (closure S.Ω) :=
      continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
        (f_W := fun z => g z * starRingEnd ℂ (F_br z))
        ((hg_sm.continuousOn.mono Set.inter_subset_left).mul
          (Complex.continuous_conj.comp_continuousOn (hF_br_cont.mono Set.inter_subset_left)))
        (fun z hz => by simp only [br_cl, hz, ↓reduceIte])
        (fun z _ hzK => by
          by_cases hz : z ∈ chart.W ∩ closure S.Ω
          · have hzw : wAmb z = g z := (hg_eq' hz).symm
            dsimp only [br_cl]
            split_ifs
            rw [← hzw, hwAmb_zero_K' z hzK, zero_mul]
          · dsimp only [br_cl]; split_ifs; rfl)
    have hbr_eq_open : ∀ z ∈ S.Ω,
        wAmb z * starRingEnd ℂ
          (((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z) =
          br_cl z := by
      intro z hz
      by_cases hzW : z ∈ chart.W
      · have hz_cl : z ∈ chart.W ∩ closure S.Ω := ⟨hzW, subset_closure hz⟩
        have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
        have hev_g : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [hWΩ_open.mem_nhds ⟨hzW, hz⟩] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        have hbr_wg : ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z =
            ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply g z := by
          simp only [CVField.apply_def, dz_congr_of_eventuallyEq hev_g,
            dzbar_congr_of_eventuallyEq hev_g]
        have hbar_sm : (CVField.ofBar (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
          ⟨contDiffOn_const, (chart.adapted.smooth_L j).mono Set.inter_subset_left⟩
        have hhol_sm : (CVField.ofHol (chart.L j)).SmoothOn (chart.W ∩ S.Ω) :=
          ⟨(chart.adapted.smooth_L j).mono Set.inter_subset_left, contDiffOn_const⟩
        have hbr_g : ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply g z =
            F_br z := by
          have hbr := CVField.SmoothOn.bracket_apply hbar_sm hhol_sm
            (hg_sm.mono Set.inter_subset_left) hWΩ_open ⟨hzW, hz⟩
          simpa only [CVField.apply_ofBar, CVField.apply_ofHol, F_br] using hbr
        rw [hbr_wg, hbr_g, ← hg_eq' hz_cl]
        simp only [br_cl, hz_cl, ↓reduceIte]
      · have hz0 : wAmb z = 0 := hwAmb_supp'.eq_zero_outside (subset_closure hz)
          (fun hzV => hzW (chart.V_sub_W hzV))
        have hnz : z ∉ chart.W ∩ closure S.Ω := fun h => hzW h.1
        dsimp only [br_cl]
        rw [hz0, zero_mul]
        split_ifs
        rfl
    have hbr_norm_int : IntegrableOn (fun z =>
        ‖wAmb z * starRingEnd ℂ
          (((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖)
        S.Ω S.dVg :=
      (S.integrableOn_of_continuousOn_closure hbr_cl_cont.norm).congr_fun
        (fun z hz => by rw [hbr_eq_open z hz]) S.isOpen_Ω.measurableSet
    let rhs_term : Fin n → Cn n → ℝ := fun m z =>
      M_α * (‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖) +
        M_α * (‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖)
    have hrhs_int : ∀ m : Fin n, IntegrableOn (rhs_term m) S.Ω S.dVg := fun m =>
      ((hprod_int m).1.const_mul M_α).add ((hprod_int m).2.const_mul M_α)
    have hint_rhs : IntegrableOn (fun z => ∑ m : Fin n, rhs_term m z) S.Ω S.dVg :=
      MeasureTheory.integrable_finsetSum _ fun m _ => hrhs_int m
    calc ‖S.scalarInner wAmb (fun z =>
            ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖
        ≤ ∫ z in S.Ω, ‖wAmb z * starRingEnd ℂ
            (((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖ ∂S.dVg :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in S.Ω, ∑ m : Fin n, rhs_term m z ∂S.dVg :=
          MeasureTheory.setIntegral_mono_on hbr_norm_int hint_rhs S.isOpen_Ω.measurableSet hpt
      _ = ∑ m : Fin n, (M_α * ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L m).apply wAmb z‖ ∂S.dVg +
            M_α * ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L m).applyBar wAmb z‖ ∂S.dVg) := by
          rw [MeasureTheory.integral_finsetSum _ fun m _ => hrhs_int m]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MeasureTheory.integral_add ((hprod_int m).1.const_mul M_α) ((hprod_int m).2.const_mul M_α),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ ∑ m : Fin n,
            (M_α * (Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb))) +
              M_α * (Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb)))) := by
          refine Finset.sum_le_sum fun m _ => add_le_add
            (mul_le_mul_of_nonneg_left (hCS_L m) hMα_nn)
            (mul_le_mul_of_nonneg_left (hCS_Lbar m) hMα_nn)
      _ = M_α * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
  have hdiv_bound : ∀ j : Fin n,
      ‖S.scalarInner (fun z => divFrame S chart j z * wAmb z)
          (vfieldApplyClosure S.Ω (chart.L j) wAmb)‖ ≤
        M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).apply wAmb)) := by
    intro j
    let div_cl : Cn n → ℂ := fun z =>
      if z ∈ chart.W ∩ closure S.Ω then
        divFrame S chart j z * g z * starRingEnd ℂ ((chart.L j).apply g z)
      else 0
    have hdiv_cl_cont : ContinuousOn div_cl (closure S.Ω) :=
      continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
        (f_W := fun z => divFrame S chart j z * g z * starRingEnd ℂ ((chart.L j).apply g z))
        ((((hdiv_cont_W j).mono Set.inter_subset_left).mul
          (hg_sm.continuousOn.mono Set.inter_subset_left)).mul
          (Complex.continuous_conj.comp_continuousOn
            ((hLprops j).1.continuousOn.mono Set.inter_subset_left)))
        (fun z hz => by simp only [div_cl, hz, ↓reduceIte])
        (fun z _ hzK => by
          by_cases hz : z ∈ chart.W ∩ closure S.Ω
          · have hzw : wAmb z = g z := (hg_eq' hz).symm
            dsimp only [div_cl]
            split_ifs
            rw [← hzw, hwAmb_zero_K' z hzK, mul_zero, zero_mul]
          · dsimp only [div_cl]; split_ifs; rfl)
    have hdiv_eq_open : ∀ z ∈ S.Ω,
        divFrame S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z) = div_cl z := by
      intro z hz
      rw [vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz]
      by_cases hzW : z ∈ chart.W
      · have hz_cl : z ∈ chart.W ∩ closure S.Ω := ⟨hzW, subset_closure hz⟩
        have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
        have hev_g : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [hWΩ_open.mem_nhds ⟨hzW, hz⟩] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        have hL_eq : (chart.L j).apply wAmb z = (chart.L j).apply g z := by
          simp only [VField.apply_def, dz_congr_of_eventuallyEq hev_g]
        rw [← hg_eq' hz_cl, hL_eq]
        simp only [div_cl, hz_cl, ↓reduceIte]
      · have hz0 : wAmb z = 0 := hwAmb_supp'.eq_zero_outside (subset_closure hz)
          (fun hzV => hzW (chart.V_sub_W hzV))
        have hnz : z ∉ chart.W ∩ closure S.Ω := fun h => hzW h.1
        dsimp only [div_cl]
        rw [hz0, mul_zero, zero_mul]
        split_ifs
        rfl
    have hdiv_norm_int : IntegrableOn (fun z =>
        ‖divFrame S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)‖) S.Ω S.dVg :=
      (S.integrableOn_of_continuousOn_closure hdiv_cl_cont.norm).congr_fun
        (fun z hz => by rw [hdiv_eq_open z hz]) S.isOpen_Ω.measurableSet
    have hpt_div : ∀ z ∈ S.Ω,
        ‖divFrame S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)‖ ≤
          M_d * (‖wAmb z‖ * ‖(chart.L j).apply wAmb z‖) := by
      intro z hz
      rw [vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz]
      by_cases hzK : z ∈ K
      · have hz_st : z ∈ standingCompactSet S chart := ⟨subset_closure (hK_sub hzK), subset_closure hz⟩
        have hd_le : ‖divFrame S chart j z‖ ≤ M_d :=
          (le_coeffSupNorm_of_continuousOn S chart (hdiv_cont j) hz_st).trans (hMd_bd j)
        rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_right hd_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · rw [hwAmb_zero_K' z hzK, mul_zero, zero_mul, norm_zero]
        positivity
    calc ‖S.scalarInner (fun z => divFrame S chart j z * wAmb z)
            (vfieldApplyClosure S.Ω (chart.L j) wAmb)‖
        ≤ ∫ z in S.Ω, ‖divFrame S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)‖ ∂S.dVg :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in S.Ω, M_d * (‖wAmb z‖ * ‖(chart.L j).apply wAmb z‖) ∂S.dVg :=
          MeasureTheory.setIntegral_mono_on hdiv_norm_int ((hprod_int j).1.const_mul M_d)
            S.isOpen_Ω.measurableSet hpt_div
      _ = M_d * ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L j).apply wAmb z‖ ∂S.dVg :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ M_d * (Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).apply wAmb))) :=
          mul_le_mul_of_nonneg_left (hCS_L j) hMd_nn
      _ = M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).apply wAmb)) := by
          ring
  have hdivbar_bound : ∀ j : Fin n,
      ‖S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
          (vfieldApplyBarClosure S.Ω (chart.L j) wAmb)‖ ≤
        M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).applyBar wAmb)) := by
    intro j
    let divbar_cl : Cn n → ℂ := fun z =>
      if z ∈ chart.W ∩ closure S.Ω then
        divFrameBar S chart j z * g z * starRingEnd ℂ ((chart.L j).applyBar g z)
      else 0
    have hdivbar_cont_W : ContinuousOn (divFrameBar S chart j) chart.W := by
      have hfn : divFrameBar S chart j = fun z => starRingEnd ℂ (divFrame S chart j z) := by
        funext z; exact divFrameBar_apply S chart j z
      rw [hfn]
      exact Complex.continuous_conj.comp_continuousOn (hdiv_cont_W j)
    have hdivbar_cl_cont : ContinuousOn divbar_cl (closure S.Ω) :=
      continuousOn_closure_of_W_and_K S chart hK_comp hK_sub
        (f_W := fun z => divFrameBar S chart j z * g z * starRingEnd ℂ ((chart.L j).applyBar g z))
        ((((hdivbar_cont_W).mono Set.inter_subset_left).mul
          (hg_sm.continuousOn.mono Set.inter_subset_left)).mul
          (Complex.continuous_conj.comp_continuousOn
            ((hLprops j).2.1.continuousOn.mono Set.inter_subset_left)))
        (fun z hz => by simp only [divbar_cl, hz, ↓reduceIte])
        (fun z _ hzK => by
          by_cases hz : z ∈ chart.W ∩ closure S.Ω
          · have hzw : wAmb z = g z := (hg_eq' hz).symm
            dsimp only [divbar_cl]
            split_ifs
            rw [← hzw, hwAmb_zero_K' z hzK, mul_zero, zero_mul]
          · dsimp only [divbar_cl]; split_ifs; rfl)
    have hdivbar_eq_open : ∀ z ∈ S.Ω,
        divFrameBar S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z) = divbar_cl z := by
      intro z hz
      rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz]
      by_cases hzW : z ∈ chart.W
      · have hz_cl : z ∈ chart.W ∩ closure S.Ω := ⟨hzW, subset_closure hz⟩
        have hWΩ_open : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
        have hev_g : wAmb =ᶠ[𝓝 z] g := by
          filter_upwards [hWΩ_open.mem_nhds ⟨hzW, hz⟩] with w' hw'
          exact (hg_eq ⟨hw'.1, subset_closure hw'.2⟩).symm
        have hLbar_eq : (chart.L j).applyBar wAmb z = (chart.L j).applyBar g z := by
          simp only [VField.applyBar_def, dzbar_congr_of_eventuallyEq hev_g]
        rw [← hg_eq' hz_cl, hLbar_eq]
        simp only [divbar_cl, hz_cl, ↓reduceIte]
      · have hz0 : wAmb z = 0 := hwAmb_supp'.eq_zero_outside (subset_closure hz)
          (fun hzV => hzW (chart.V_sub_W hzV))
        have hnz : z ∉ chart.W ∩ closure S.Ω := fun h => hzW h.1
        dsimp only [divbar_cl]
        rw [hz0, mul_zero, zero_mul]
        split_ifs
        rfl
    have hdivbar_norm_int : IntegrableOn (fun z =>
        ‖divFrameBar S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)‖) S.Ω S.dVg :=
      (S.integrableOn_of_continuousOn_closure hdivbar_cl_cont.norm).congr_fun
        (fun z hz => by rw [hdivbar_eq_open z hz]) S.isOpen_Ω.measurableSet
    have hpt_divbar : ∀ z ∈ S.Ω,
        ‖divFrameBar S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)‖ ≤
          M_d * (‖wAmb z‖ * ‖(chart.L j).applyBar wAmb z‖) := by
      intro z hz
      rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω (chart.L j) wAmb hz]
      by_cases hzK : z ∈ K
      · have hz_st : z ∈ standingCompactSet S chart := ⟨subset_closure (hK_sub hzK), subset_closure hz⟩
        have hd_le : ‖divFrameBar S chart j z‖ ≤ M_d := by
          rw [divFrameBar_apply, RCLike.norm_conj]
          exact (le_coeffSupNorm_of_continuousOn S chart (hdiv_cont j) hz_st).trans (hMd_bd j)
        rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_right hd_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · rw [hwAmb_zero_K' z hzK, mul_zero, zero_mul, norm_zero]
        positivity
    calc ‖S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
            (vfieldApplyBarClosure S.Ω (chart.L j) wAmb)‖
        ≤ ∫ z in S.Ω, ‖divFrameBar S chart j z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)‖ ∂S.dVg :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z in S.Ω, M_d * (‖wAmb z‖ * ‖(chart.L j).applyBar wAmb z‖) ∂S.dVg :=
          MeasureTheory.setIntegral_mono_on hdivbar_norm_int ((hprod_int j).2.const_mul M_d)
            S.isOpen_Ω.measurableSet hpt_divbar
      _ = M_d * ∫ z in S.Ω, ‖wAmb z‖ * ‖(chart.L j).applyBar wAmb z‖ ∂S.dVg :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ M_d * (Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).applyBar wAmb))) :=
          mul_le_mul_of_nonneg_left (hCS_Lbar j) hMd_nn
      _ = M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).applyBar wAmb)) := by
          ring
  let bdry : Fin n → ℂ := fun j =>
    boundaryIntegral S chart (fun z =>
        (chart.L j).apply (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
      boundaryIntegral S chart (fun z =>
        (chart.L j).applyBar (cplx S.r) z * wAmb z *
          starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z))
  have hj_re : ∀ j : Fin n,
      S.scalarNormSq ((chart.L j).apply wAmb) ≤
        S.scalarNormSq ((chart.L j).applyBar wAmb) +
          (M_α * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb)))) +
          (M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).apply wAmb)) +
            M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).applyBar wAmb))) +
          (bdry j).re := by
    intro j
    have hre := congr_arg Complex.re (hstep2 j)
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    have h1 : -(S.scalarInner wAmb (fun z =>
        ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)).re ≤
        ‖S.scalarInner wAmb (fun z =>
          ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : -(S.scalarInner (fun z => divFrame S chart j z * wAmb z)
        (vfieldApplyClosure S.Ω (chart.L j) wAmb)).re ≤
        ‖S.scalarInner (fun z => divFrame S chart j z * wAmb z)
          (vfieldApplyClosure S.Ω (chart.L j) wAmb)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h3 : (S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
        (vfieldApplyBarClosure S.Ω (chart.L j) wAmb)).re ≤
        ‖S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
          (vfieldApplyBarClosure S.Ω (chart.L j) wAmb)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h4 : (boundaryIntegral S chart (fun z =>
          (chart.L j).apply (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z))).re -
        (boundaryIntegral S chart (fun z =>
          (chart.L j).applyBar (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z))).re =
        (bdry j).re := (Complex.sub_re _ _).symm
    linarith [hbr_bound j, hdiv_bound j, hdivbar_bound j]
  have hsum_le :
      ∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb) ≤
        ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) +
          (n : ℝ) * M_α * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) +
          M_d * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) +
          (∑ j : Fin n, bdry j).re := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ => hj_re j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hconst :
        ∑ _j : Fin n, (M_α * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
            Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb)))) =
          (n : ℝ) * M_α * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hdiv_sum :
        ∑ j : Fin n, (M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).apply wAmb)) +
            M_d * Real.sqrt (S.scalarNormSq wAmb) * Real.sqrt (S.scalarNormSq ((chart.L j).applyBar wAmb))) =
          M_d * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
              Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hbdry_re : (∑ j : Fin n, (bdry j).re) = (∑ j : Fin n, bdry j).re := by
      rw [Complex.re_sum]
    linarith [hsum, hconst, hdiv_sum, hbdry_re]
  have hbdry_sum_bound :
      (∑ j : Fin n, bdry j).re ≤
        (∑ α : Fin (2 * n - 1), bdryAlphaConst S chart χ_b α) *
          sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
    have hsum_bdry : ∑ j : Fin n, bdry j = bdry S.normalIdx :=
      Finset.sum_eq_single S.normalIdx (fun j _ hj => hstep3_tan j hj)
        (fun h => absurd (Finset.mem_univ _) h)
    have hnorm_bdry : ‖bdry S.normalIdx‖ ≤
        (∑ α : Fin (2 * n - 1), bdryAlphaConst S chart χ_b α) *
          sobolevNormSqReal (1 / 2) (boundaryTrace w) := by
      dsimp only [bdry]
      rw [hstep3_norm, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => hstep4 α)
    rw [hsum_bdry]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hnorm_bdry
  have hK_mul :
      (n : ℝ) * M_α * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
            Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) +
        M_d * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
            Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) =
        commDivConst S chart * Real.sqrt (S.scalarNormSq wAmb) *
          ∑ m : Fin n, (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
            Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) := by
    rw [hK_eq]
    ring
  linarith [hsum_le, hbdry_sum_bound, hK_mul]

private lemma hflat_proof {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {w : ChartSpace n → ℂ} (wTilde : SchwartzMap (ChartSpace n) ℂ)
    (hwTilde : IsSchwartzExtOnHalfSpace w wTilde)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ chart.V)
    (hw_zero : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0) :
    let wAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    ∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2) ≤
      ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq wAmb) := by
  classical
  intro wAmb
  obtain ⟨⟨-, -, -, hwAmb_supp, -, hwAmb_m, hwAmb_int⟩, -⟩ :=
    wAmb_setup S chart wTilde hwTilde hK_comp hK_sub hw_zero
  have hccm := (chartCoeffMem S chart (SmoothOnClosure.zero (F := FormFiber n 0 0) S.Ω)
    (SupportedInClosure.zero _ _)).2.2.2
  have hbd := (hccm wAmb hwAmb_m hwAmb_int hwAmb_supp).1
  have hflat_eq :
      flatNormSqENN (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
        (chartIdentify chart wAmb)) =
      ∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2) := by
    refine MeasureTheory.setLIntegral_congr_fun (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
      fun y hy => ?_
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · have hy_mem : y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) := ⟨hyW, hy⟩
      have hzW : chart.Φinv y ∈ chart.W := chart.mapsTo_Φinv hyW
      have hzcl : chart.Φinv y ∈ closure S.Ω :=
        (S.mem_closure_iff (chart.Φinv y)).2 (by rw [chart.r_Φinv hyW]; exact hy)
      have hw_eq : wAmb (chart.Φinv y) = w y := by
        change (if chart.Φinv y ∈ chart.W ∩ closure S.Ω then w (chart.Φ (chart.Φinv y)) else 0) = w y
        simp only [hzW, hzcl, Set.mem_inter_iff, and_self, ↓reduceIte, chart.right_inv hyW]
      simp only [Set.indicator_of_mem hy_mem, chartIdentify_apply, hw_eq]
    · have hyK : y ∉ chart.Φ '' K := fun hm => hyW (Set.image_mono (hK_sub.trans chart.V_sub_W) hm)
      rw [Set.indicator_of_notMem (fun h => hyW h.1), hw_zero y hy hyK]
  rw [hflat_eq] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd (zero_le : 0 ≤ ENNReal.ofReal (kappaMin S chart)⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le),
    inv_mul_cancel₀ (kappaMin_pos S chart).ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (kappaMin_pos S chart).le)] at hmul
  exact hmul

private lemma hsplit_proof {n : ℕ} {w : ChartSpace n → ℂ}
    (wTilde : SchwartzMap (ChartSpace n) ℂ) (hwTilde : IsSchwartzExtOnHalfSpace w wTilde) :
    ∫⁻ y in halfSpaceClosed (2 * n - 1),
      ENNReal.ofReal
        (‖w y‖ ^ 2 +
          (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
          ‖partialNormal w y‖ ^ 2) ≤
    (∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2)) +
    ∫⁻ y in halfSpaceClosed (2 * n - 1),
      ENNReal.ofReal
        ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
          ‖partialNormal w y‖ ^ 2) := by
  have hcongr_eq :
      ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          (‖w y‖ ^ 2 +
            (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2) =
      ∫⁻ y in halfSpaceClosed (2 * n - 1),
        (ENNReal.ofReal (‖w y‖ ^ 2) +
          ENNReal.ofReal
            ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
              ‖partialNormal w y‖ ^ 2)) := by
    refine MeasureTheory.setLIntegral_congr_fun (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
      fun y _ => ?_
    rw [add_assoc, ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  have hae_meas : AEMeasurable (fun y => ENNReal.ofReal (‖w y‖ ^ 2))
      (MeasureTheory.volume.restrict (halfSpaceClosed (2 * n - 1))) := by
    have hm : Measurable fun y : ChartSpace n => ENNReal.ofReal (‖wTilde y‖ ^ 2) :=
      (wTilde.continuous.norm.pow 2).measurable.ennreal_ofReal
    refine hm.aemeasurable.congr ?_
    refine (MeasureTheory.ae_restrict_iff' (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet).2 ?_
    exact Filter.Eventually.of_forall fun y hy => by
      have hwy : wTilde y = w y := hwTilde hy
      dsimp only
      rw [hwy]
  rw [hcongr_eq, MeasureTheory.lintegral_add_left' hae_meas]

private lemma step6_absorb {n : ℕ} (K_const C_b W : ℝ) (L_sq B_sq : Fin n → ℝ)
    (hL_nn : ∀ m, 0 ≤ L_sq m) (hB_nn : ∀ m, 0 ≤ B_sq m) (hW_nn : 0 ≤ W)
    (h5 : ∑ j : Fin n, L_sq j ≤ ∑ j : Fin n, B_sq j + C_b +
      K_const * Real.sqrt W * ∑ m : Fin n, (Real.sqrt (L_sq m) + Real.sqrt (B_sq m))) :
    ∑ j : Fin n, L_sq j ≤ 3 * ∑ j : Fin n, B_sq j + 2 * C_b +
      2 * (n : ℝ) * K_const ^ 2 * W := by
  let c : ℝ := K_const * Real.sqrt W
  have hterm : ∀ m : Fin n,
      c * (Real.sqrt (L_sq m) + Real.sqrt (B_sq m)) ≤
        (1 / 2 : ℝ) * L_sq m + (1 / 2 : ℝ) * B_sq m + K_const ^ 2 * W := by
    intro m
    set a := Real.sqrt (L_sq m)
    set b := Real.sqrt (B_sq m)
    have ha2 : a ^ 2 = L_sq m := Real.sq_sqrt (hL_nn m)
    have hb2 : b ^ 2 = B_sq m := Real.sq_sqrt (hB_nn m)
    have hc2 : c ^ 2 = K_const ^ 2 * W := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt hW_nn]
    nlinarith [sq_nonneg (a - c), sq_nonneg (b - c)]
  have hsum : c * ∑ m : Fin n, (Real.sqrt (L_sq m) + Real.sqrt (B_sq m)) ≤
      (1 / 2 : ℝ) * ∑ m : Fin n, L_sq m + (1 / 2 : ℝ) * ∑ m : Fin n, B_sq m +
        (n : ℝ) * K_const ^ 2 * W := by
    rw [Finset.mul_sum]
    calc ∑ m : Fin n, c * (Real.sqrt (L_sq m) + Real.sqrt (B_sq m))
        ≤ ∑ m : Fin n, ((1 / 2 : ℝ) * L_sq m + (1 / 2 : ℝ) * B_sq m + K_const ^ 2 * W) :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = (1 / 2 : ℝ) * ∑ m : Fin n, L_sq m + (1 / 2 : ℝ) * ∑ m : Fin n, B_sq m +
            (n : ℝ) * K_const ^ 2 * W := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          ring
  linarith

private lemma step7_combine {n : ℕ} (C_grad C_b K_const kMinInv T Lsum B W : ℝ)
    (hCgrad : 0 ≤ C_grad) (hCb : 0 ≤ C_b) (_hK : 0 ≤ K_const) (hk : 0 ≤ kMinInv)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (h6 : Lsum ≤ 3 * B + 2 * C_b * T + 2 * (n : ℝ) * K_const ^ 2 * W) :
    C_grad * (Lsum + B) + kMinInv * W ≤
      (4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) + kMinInv) * (T + (B + W)) := by
  have h1 : Lsum + B ≤ 4 * B + 2 * C_b * T + 2 * (n : ℝ) * K_const ^ 2 * W := by linarith
  have h2 : 4 * B + 2 * C_b * T + 2 * (n : ℝ) * K_const ^ 2 * W ≤
      4 * (1 + C_b + (n : ℝ) * K_const ^ 2) * (T + (B + W)) := by
    have hnK : 0 ≤ (n : ℝ) * K_const ^ 2 := by positivity
    nlinarith [mul_nonneg hCb hB, mul_nonneg hCb hW, mul_nonneg hnK hT, mul_nonneg hnK hB]
  have h3 : C_grad * (Lsum + B) ≤
      4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) * (T + (B + W)) := by
    calc C_grad * (Lsum + B)
        ≤ C_grad * (4 * (1 + C_b + (n : ℝ) * K_const ^ 2) * (T + (B + W))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hCgrad
      _ = 4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) * (T + (B + W)) := by ring
  have h4 : kMinInv * W ≤ kMinInv * (T + (B + W)) := by
    gcongr
    linarith
  calc C_grad * (Lsum + B) + kMinInv * W
      ≤ 4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) * (T + (B + W)) +
          kMinInv * (T + (B + W)) := add_le_add h3 h4
    _ = (4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) + kMinInv) * (T + (B + W)) := by ring

end Helpers

/-- [pde:lem:scalar-H1] Scalar `H^1(H_-)` boundary estimate `∫_{H_-} (|w|^2 + |∇_x w|^2 + |∂_r w|^2) dy ≤ C_H (‖w_b‖_{H^{1/2}}^2 + ∑_j ‖L̄_j w‖^2 + ‖w‖^2)` for `w ∈ 𝒞` supported in `V`. -/
theorem scalarH1Boundary {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ w ∈ ClassC (2 * n - 1),
        (∃ K : Set (Cn n), IsCompact K ∧ K ⊆ chart.V ∧
          ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → w y = 0) →
        let wAmb : Cn n → ℂ := open Classical in
          fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
        (∫⁻ y in halfSpaceClosed (2 * n - 1),
          ENNReal.ofReal
            (‖w y‖ ^ 2 +
              (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
              ‖partialNormal w y‖ ^ 2)) ≤
          ENNReal.ofReal C_H *
            (sobolevNormSqFn (1 / 2) (boundaryTrace w) +
              ENNReal.ofReal
                ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) +
                  S.scalarNormSq wAmb)) := by
  classical
  obtain ⟨χ_b, hχ_sm, hχ_supp, hχ_sub, _, hχ_one⟩ := exists_boundaryCutoff chart
  set C_grad := gradConst S chart
  set C_b := ∑ α : Fin (2 * n - 1), bdryAlphaConst S chart χ_b α
  set K_const := commDivConst S chart
  have hCgrad_nn : 0 ≤ C_grad := gradConst_nonneg S chart
  have hCb_nn : 0 ≤ C_b := Finset.sum_nonneg fun α _ => bdryAlphaConst_nonneg S chart χ_b α
  have hK_nn : 0 ≤ K_const := commDivConst_nonneg S chart
  set C_H := 4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) + (kappaMin S chart)⁻¹
  have hk_inv_pos : 0 < (kappaMin S chart)⁻¹ := inv_pos.mpr (kappaMin_pos S chart)
  have hCH_pos : 0 < C_H := by
    have h1 : 0 ≤ 4 * C_grad * (1 + C_b + (n : ℝ) * K_const ^ 2) := by positivity
    linarith
  refine ⟨C_H, hCH_pos, ?_⟩
  intro w hw hsupp wAmb
  obtain ⟨wTilde, hwTilde⟩ := hw
  obtain ⟨K, hK_comp, hK_sub, hw_zero⟩ := hsupp
  -- Step 1: gradient bound in terms of L_j and L̄_j.
  have step1 :
      ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) ≤
      ENNReal.ofReal
        (C_grad * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
          ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb))) :=
    step1_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero
  -- Step 2: IBP identity for ‖L_j w‖² - ‖L̄_j w‖².
  have step2 : ∀ j : Fin n,
      (S.scalarNormSq ((chart.L j).apply wAmb) : ℂ) -
        (S.scalarNormSq ((chart.L j).applyBar wAmb) : ℂ) =
      -(S.scalarInner wAmb (fun z =>
          ((CVField.ofBar (chart.L j)).bracket (CVField.ofHol (chart.L j))).apply wAmb z)) -
        S.scalarInner (fun z => divFrame S chart j z * wAmb z)
          (vfieldApplyClosure S.Ω (chart.L j) wAmb) +
        S.scalarInner (fun z => divFrameBar S chart j z * wAmb z)
          (vfieldApplyBarClosure S.Ω (chart.L j) wAmb) +
        (boundaryIntegral S chart (fun z =>
            (chart.L j).apply (cplx S.r) z * wAmb z *
              starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
          boundaryIntegral S chart (fun z =>
            (chart.L j).applyBar (cplx S.r) z * wAmb z *
              starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z))) :=
    fun j => step2_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero j
  -- Step 3: boundary term vanishes for j ≠ n and reduces to ∑_α ∫ ψ_α w_b conj(∂_α w_b) for j = n.
  have step3_tangential : ∀ j : Fin n, j ≠ S.normalIdx →
      boundaryIntegral S chart (fun z =>
          (chart.L j).apply (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L j) wAmb z)) -
        boundaryIntegral S chart (fun z =>
          (chart.L j).applyBar (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L j) wAmb z)) = 0 :=
    fun j hj => step3_tangential_proof S chart w j hj
  have step3_normal :
      boundaryIntegral S chart (fun z =>
          (chart.L S.normalIdx).apply (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyClosure S.Ω (chart.L S.normalIdx) wAmb z)) -
        boundaryIntegral S chart (fun z =>
          (chart.L S.normalIdx).applyBar (cplx S.r) z * wAmb z *
            starRingEnd ℂ (vfieldApplyBarClosure S.Ω (chart.L S.normalIdx) wAmb z)) =
      ∑ α : Fin (2 * n - 1),
        ∫ x : TangentialSpace (2 * n - 1),
          bdryWeight S chart χ_b α x * boundaryTrace w x *
            starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1)) :=
    step3_normal_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero hχ_sm hχ_supp hχ_sub hχ_one
  -- Step 4: H^{1/2} × H^{-1/2} duality bound on the boundary integral.
  have hstep4_pair := step4_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero hχ_sm hχ_supp hχ_sub
  have hwb_fin : sobolevNormSqFn (1 / 2) (boundaryTrace w) ≠ ⊤ := hstep4_pair.1
  have step4 : ∀ α : Fin (2 * n - 1),
      ‖∫ x : TangentialSpace (2 * n - 1),
          bdryWeight S chart χ_b α x * boundaryTrace w x *
            starRingEnd ℂ (fderiv ℝ (boundaryTrace w) x (EuclideanSpace.single α 1))‖ ≤
        bdryAlphaConst S chart χ_b α * sobolevNormSqReal (1 / 2) (boundaryTrace w) :=
    hstep4_pair.2
  -- Step 5: bracket + divergence bound.
  have step5 :
      ∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb) ≤
        ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) +
          C_b * sobolevNormSqReal (1 / 2) (boundaryTrace w) +
          K_const * Real.sqrt (S.scalarNormSq wAmb) *
            ∑ m : Fin n,
              (Real.sqrt (S.scalarNormSq ((chart.L m).apply wAmb)) +
                Real.sqrt (S.scalarNormSq ((chart.L m).applyBar wAmb))) :=
    step5_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero χ_b step2 step3_tangential
      step3_normal step4
  -- Step 6: Young's inequality absorption.
  have step6 :
      ∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb) ≤
        3 * ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) +
          2 * C_b * sobolevNormSqReal (1 / 2) (boundaryTrace w) +
          2 * (n : ℝ) * K_const ^ 2 * S.scalarNormSq wAmb := by
    have hL_nn' : ∀ m : Fin n, 0 ≤ S.scalarNormSq ((chart.L m).apply wAmb) := fun _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hB_nn' : ∀ m : Fin n, 0 ≤ S.scalarNormSq ((chart.L m).applyBar wAmb) := fun _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hW_nn' : 0 ≤ S.scalarNormSq wAmb :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    simpa [mul_assoc] using step6_absorb K_const (C_b * sobolevNormSqReal (1 / 2) (boundaryTrace w))
      (S.scalarNormSq wAmb) (fun m => S.scalarNormSq ((chart.L m).apply wAmb))
      (fun m => S.scalarNormSq ((chart.L m).applyBar wAmb)) hL_nn' hB_nn' hW_nn' step5
  -- Step 7: flat L² bound + combination.
  have hflat :
      ∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2) ≤
        ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq wAmb) :=
    hflat_proof S chart wTilde hwTilde hK_comp hK_sub hw_zero
  have hsplit :
      ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          (‖w y‖ ^ 2 +
            (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2) ≤
      (∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2)) +
      ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2) :=
    hsplit_proof wTilde hwTilde
  have hL_nn : 0 ≤ ∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb) :=
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) :=
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hW_nn : 0 ≤ S.scalarNormSq wAmb :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hT_nn : 0 ≤ sobolevNormSqReal (1 / 2) (boundaryTrace w) := ENNReal.toReal_nonneg
  have hsum_step6 := step7_combine (n := n) C_grad C_b K_const (kappaMin S chart)⁻¹
    (sobolevNormSqReal (1 / 2) (boundaryTrace w))
    (∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb))
    (∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb))
    (S.scalarNormSq wAmb)
    hCgrad_nn hCb_nn hK_nn hk_inv_pos.le hT_nn hB_nn hW_nn step6
  calc ∫⁻ y in halfSpaceClosed (2 * n - 1),
        ENNReal.ofReal
          (‖w y‖ ^ 2 +
            (∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2)
      ≤ (∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖w y‖ ^ 2)) +
          ∫⁻ y in halfSpaceClosed (2 * n - 1),
            ENNReal.ofReal
              ((∑ α : Fin (2 * n - 1), ‖partialTangential α w y‖ ^ 2) +
                ‖partialNormal w y‖ ^ 2) := hsplit
    _ ≤ ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq wAmb) +
          ENNReal.ofReal
            (C_grad * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
              ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb))) :=
          add_le_add hflat step1
    _ = ENNReal.ofReal
          (C_grad * ((∑ j : Fin n, S.scalarNormSq ((chart.L j).apply wAmb)) +
              ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) +
            (kappaMin S chart)⁻¹ * S.scalarNormSq wAmb) := by
          rw [add_comm, ← ENNReal.ofReal_add (mul_nonneg hCgrad_nn (add_nonneg hL_nn hB_nn))
            (mul_nonneg hk_inv_pos.le hW_nn)]
    _ ≤ ENNReal.ofReal
          (C_H * (sobolevNormSqReal (1 / 2) (boundaryTrace w) +
            ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) +
              S.scalarNormSq wAmb))) := ENNReal.ofReal_le_ofReal hsum_step6
    _ = ENNReal.ofReal C_H *
          (sobolevNormSqFn (1 / 2) (boundaryTrace w) +
            ENNReal.ofReal
              ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) +
                S.scalarNormSq wAmb)) := by
          rw [ENNReal.ofReal_mul hCH_pos.le,
            ENNReal.ofReal_add hT_nn (add_nonneg hB_nn hW_nn),
            show ENNReal.ofReal (sobolevNormSqReal (1 / 2) (boundaryTrace w)) =
              sobolevNormSqFn (1 / 2) (boundaryTrace w) from ENNReal.ofReal_toReal hwb_fin]

end Catlin.C87

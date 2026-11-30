import Catlin.C87.W5b.FrameOps
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Calculus.HalfSpaceDivergence
import Catlin.Standard.Calculus.ZeroSetFDeriv

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate ContDiff

namespace Catlin.C87

/-! ### Private helpers for `ibpChart` -/

/-- Half-space divergence theorem (textbook: Fubini + FTC on `ℝ` and on `(-∞, 0]`). For `g` that
is `C^1` on an open `U` containing `K ∩ H̄_-` (`K` compact) and vanishes on `H̄_- \ K`, the
tangential derivatives integrate to `0` over `H_-^∘` and the normal one to `∫ g(x, 0) dx`. -/
private lemma halfSpace_divergence {d : ℕ} (g : TangentialSpace d × ℝ → ℂ)
    (U K : Set (TangentialSpace d × ℝ)) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ∩ halfSpaceClosed d ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hzero : ∀ y ∈ halfSpaceClosed d, y ∉ K → g y = 0) :
    (∀ α : Fin d, MeasureTheory.IntegrableOn (partialTangential α g) (halfSpaceOpen d) ∧
        ∫ y in halfSpaceOpen d, partialTangential α g y = 0) ∧
      MeasureTheory.IntegrableOn (partialNormal g) (halfSpaceOpen d) ∧
      ∫ y in halfSpaceOpen d, partialNormal g y = ∫ x, g (x, 0) :=
  Catlin.Standard.Calculus.HalfSpaceDivergence.halfSpace_divergence g U K hU hK hKU hg hzero

private lemma sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The real coordinate isomorphism `ℂⁿ ≃ ℝ^{2n-1} × ℝ` preserves the Euclidean norm. -/
private lemma cnToChart_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(cnToChartCLE hn v).1‖ ^ 2 + ‖(cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  set g : ℕ → ℝ := fun m => if h : m / 2 < n then
      (if m % 2 = 0 then (v ⟨m / 2, h⟩).re ^ 2 else (v ⟨m / 2, h⟩).im ^ 2) else 0 with hg
  have h1 : ‖(cnToChartCLE hn v).1‖ ^ 2 = ∑ m ∈ Finset.range (2 * n - 1), g m := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : α.val / 2 < n := by have := α.isLt; omega
    simp only [hg, dif_pos hα]
    by_cases hm : α.val % 2 = 0
    · simp [cnToChartCLE, cnToChartLinearEquiv, hm, sq_abs]
    · simp [cnToChartCLE, cnToChartLinearEquiv, hm, sq_abs]
  have h2 : ‖(cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : (2 * n - 1) / 2 < n := by omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simp only [hg, dif_pos hlt, if_neg hodd, hk]
    simp [cnToChartCLE, cnToChartLinearEquiv, sq_abs]
  have h3 : ‖v‖ ^ 2 = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => g (2 * k) + g (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : (2 * k.val) / 2 < n := by have := k.isLt; omega
    have hk2 : (2 * k.val + 1) / 2 < n := by have := k.isLt; omega
    have he1 : (⟨(2 * k.val) / 2, hk1⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have he2 : (⟨(2 * k.val + 1) / 2, hk2⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have hm1 : (2 * k.val) % 2 = 0 := by omega
    have hm2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    simp only [hg, dif_pos hk1, dif_pos hk2, he1, he2, if_pos hm1, if_neg hm2]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2, h3, ← Finset.sum_range_succ, show 2 * n - 1 + 1 = 2 * n by omega,
    sum_range_two_mul_eq]

/-- Chart change of variables (`pde:conv:W5-chart-identification`, `found:change-of-variables`):
for `I` vanishing on `Ω \ W`,
`∫_Ω I dV_g = ∫_{Φ(W) ∩ H_-^∘} I(Φ⁻¹ y) κ_𝒱(y) dy`. -/
private lemma integral_Ω_eq_chart {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (I : Cn n → ℂ) (hI : ∀ z ∈ S.Ω, z ∉ chart.W → I z = 0) :
    (∫ z in S.Ω, I z ∂S.dVg) =
      ∫ y in chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
        I (chart.Φinv y) * (kappaChart S chart y : ℂ) := by
  have hmp : MeasureTheory.MeasurePreserving (cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (cnToChart_norm_sq S.hn)
  have hWΩ : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hκmeas : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict (chart.W ∩ S.Ω)) := by
    have hc : ContinuousOn S.kappa (chart.W ∩ S.Ω) :=
      S.contDiffOn_kappa.continuousOn.mono fun z hz => chart.W_sub hz.1
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hWΩ
  have hκnn : ∀ x ∈ chart.W ∩ S.Ω, 0 ≤ S.kappa x := fun x hx =>
    (S.kappa_pos (chart.W_sub hx.1)).le
  haveI : (MeasureTheory.volume : MeasureTheory.Measure (ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace (2 * n - 1))).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)
  have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_complex
    (μE := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
    (μF := (MeasureTheory.volume : MeasureTheory.Measure (ChartSpace n)))
    (cnToChartCLE S.hn) hmp chart.isOpen_image (chart.smooth_Φinv.differentiableOn (by simp))
    chart.mapsTo_Φ chart.mapsTo_Φinv chart.left_inv (fun y hy => chart.right_inv hy)
    hWΩ Set.inter_subset_left hκmeas hκnn I
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero S.isOpen_Ω.measurableSet
      Set.inter_subset_right (fun z hz => hI z hz.1 fun hzW => hz.2 ⟨hzW, hz.1⟩)]
  have himg : chart.Φ '' (chart.W ∩ S.Ω) = chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1) :=
    chart.image_inter_Ω
  rw [← himg]
  exact hcov

/-- Normal chart coefficient of a `(1,0)` field: `L^{2n}(y) = (L r)(Φ⁻¹ y)` on `Φ(W)`. -/
private lemma vfieldChartCoeff_normal_eq_apply_r {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) {y : ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) :
    vfieldChartCoeff chart L (chartNormalIdx S.hn) y = L.apply (cplx S.r) (chart.Φinv y) := by
  dsimp only [vfieldChartCoeff]
  set z := chart.Φinv y
  have hz : z ∈ chart.W := chart.mapsTo_Φinv hy
  have hdiffΦ : DifferentiableAt ℝ chart.Φ z :=
    (chart.smooth_Φ.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hz)
  have hev : (Prod.snd ∘ chart.Φ) =ᶠ[nhds z] S.r := by
    filter_upwards [chart.isOpen_W.mem_nhds hz] with w hw
    exact chart.last_eq_r w hw
  have hsnd : ∀ u : Cn n, (fderiv ℝ chart.Φ z u).2 = fderiv ℝ S.r z u := by
    intro u
    have hcomp : fderiv ℝ (Prod.snd ∘ chart.Φ) z =
        (ContinuousLinearMap.snd ℝ (TangentialSpace (2 * n - 1)) ℝ).comp (fderiv ℝ chart.Φ z) :=
      hdiffΦ.hasFDerivAt.snd.fderiv
    rw [hev.fderiv_eq] at hcomp
    exact (congrArg (fun T : Cn n →L[ℝ] ℝ => T u) hcomp).symm
  have hfcplx : ∀ u : Cn n, fderiv ℝ (cplx S.r) z u = (fderiv ℝ S.r z u : ℂ) := by
    intro u
    have hdiffr : DifferentiableAt ℝ S.r z := S.isDef.smooth.differentiable (by simp) z
    have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffr
    rw [Complex.ofRealCLM.fderiv] at hcomp
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
  simp only [chartCoordCLM_normal, hsnd, VField.apply_eq_dzDir, dzDir, hfcplx]

/-- Normal chart coefficient of a complex field: `X^{2n}(y) = (X r)(Φ⁻¹ y)` on `Φ(W)`. -/
private lemma cvfieldChartCoeff_normal_eq_apply_r {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (X : CVField n) {y : ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) :
    cvfieldChartCoeff chart X (chartNormalIdx S.hn) y = X.apply (cplx S.r) (chart.Φinv y) := by
  have hc : (fun w => conj (cplx S.r w)) = cplx S.r := by funext w; simp [cplx]
  have hbar := VField.conj_apply X.bar (cplx S.r) (chart.Φinv y)
  rw [hc] at hbar
  rw [cvfieldChartCoeff, vfieldChartCoeff_normal_eq_apply_r chart X.hol hy,
    vfieldChartCoeff_normal_eq_apply_r chart X.bar hy, hbar]
  rfl

/-- Steps 1–3 of `pde:lem:ibp`: the first identity. -/
private lemma ibp_first_identity {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (X : CVField n) (F : Cn n → ℂ) (hX : X.SmoothOn chart.W)
    (hF : CkUpToBoundary 1 S.Ω chart.W F) (hsupp : SupportedInClosure S.Ω chart.V F) :
    (∫ z in S.Ω, (cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z) ∂S.dVg) =
      boundaryIntegral S chart (fun z => X.apply (cplx S.r) z * F z) := by
  classical
  obtain ⟨U', g, hU', hWU', hg, hgF⟩ := hF
  set I : Cn n → ℂ := fun z => cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z
    with hIdef
  set νn : Fin (2 * n) := chartNormalIdx S.hn
  set K : Set (ChartSpace n) := chart.Φ '' supportInClosure S.Ω F
  -- `G_μ := X^μ (g ∘ Φ⁻¹) κ_𝒱` on `Φ(W)`, extended by `0`.
  set G : Fin (2 * n) → ChartSpace n → ℂ := fun μ y =>
    if y ∈ chart.Φ '' chart.W then
      cvfieldChartCoeff chart X μ y * g (chart.Φinv y) * (kappaChart S chart y : ℂ)
    else 0 with hGdef
  have hsuppW : supportInClosure S.Ω F ⊆ chart.W := hsupp.trans chart.V_sub_W
  have hnotsupp : ∀ z, z ∉ chart.W → z ∉ supportInClosure S.Ω F := fun z hzW hm => hzW (hsuppW hm)
  have hKW : K ⊆ chart.Φ '' chart.W := Set.image_mono hsuppW
  have hK : IsCompact K :=
    (isCompact_supportInClosure S.isBounded_Ω F).image_of_continuousOn
      (chart.smooth_Φ.continuousOn.mono hsuppW)
  have hGzero : ∀ μ : Fin (2 * n), ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ K → G μ y = 0 := by
    intro μ y hy hyK
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · obtain ⟨z, hzW, rfl⟩ := hyW
      have hzcl : z ∈ closure S.Ω := by
        rw [S.mem_closure_iff z, ← chart.last_eq_r z hzW]
        exact hy
      have hzs : z ∉ supportInClosure S.Ω F := fun hm => hyK ⟨z, hm, rfl⟩
      have hF0 : F z = 0 := eq_zero_of_notMem_supportInClosure hzcl hzs
      have hg0 : g z = 0 := (hgF ⟨hzW, hzcl⟩).trans hF0
      simp [hGdef, chart.left_inv z hzW, hg0]
    · simp only [hGdef]
      exact if_neg hyW
  -- Step 1 (product rule): `(XF + (div X) F) κ_𝒱 = ∑_μ ∂_μ G_μ` on `Φ(W) ∩ H_-^∘`, and the right
  -- side vanishes on `H_-^∘ \ Φ(W)`.
  have step1 : ∀ y ∈ chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
      I (chart.Φinv y) * (kappaChart S chart y : ℂ) = ∑ μ : Fin (2 * n), partialChart μ (G μ) y := by
    rintro y ⟨hyW, hyH⟩
    have hzW : chart.Φinv y ∈ chart.W := chart.mapsTo_Φinv hyW
    have hzΩ : chart.Φinv y ∈ S.Ω := by
      rw [S.isDef.mem_iff, chart.r_Φinv hyW]; exact hyH
    have hzcl : chart.Φinv y ∈ closure S.Ω := subset_closure hzΩ
    have hzU' : chart.Φinv y ∈ U' := hWU' ⟨hzW, hzcl⟩
    have hgdiff : DifferentiableAt ℝ (chartIdentify chart g) y := by
      have hgz : DifferentiableAt ℝ g (chart.Φinv y) :=
        (hg.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds hzU')
      have hΦinv : DifferentiableAt ℝ chart.Φinv y :=
        (chart.smooth_Φinv.differentiableOn (by simp)).differentiableAt
          (chart.isOpen_image.mem_nhds hyW)
      exact hgz.comp y hΦinv
    have hprod := chart_divergence_product_rule S chart hX hyW hgdiff
    have hext : chartUnidentify chart (chartIdentify chart g) =ᶠ[nhds (chart.Φinv y)] g := by
      filter_upwards [chart.isOpen_W.mem_nhds hzW] with w hw
      exact chartUnidentify_chartIdentify chart g hw
    have happly : X.apply (chartUnidentify chart (chartIdentify chart g)) (chart.Φinv y) =
        X.apply g (chart.Φinv y) := by
      simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
        hext.fderiv_eq]
    have h1 : cvfieldApplyClosure S.Ω X F (chart.Φinv y) = X.apply g (chart.Φinv y) :=
      cvfieldApplyClosure_eq_of_ext S.isOpen_Ω (hU'.inter chart.isOpen_W) X
        (hg.mono Set.inter_subset_left) (fun w hw => hgF ⟨hw.1.2, hw.2⟩) ⟨hzU', hzW⟩ hzcl
    have h2 : divCVField S chart X (chart.Φinv y) = divCVFieldChart S chart X y := by
      show divCVFieldChart S chart X (chart.Φ (chart.Φinv y)) = _
      rw [chart.right_inv hyW]
    have h3 : F (chart.Φinv y) = chartIdentify chart g y := (hgF ⟨hzW, hzcl⟩).symm
    have hI : I (chart.Φinv y) =
        X.apply (chartUnidentify chart (chartIdentify chart g)) (chart.Φinv y) +
          divCVFieldChart S chart X y * chartIdentify chart g y := by
      show cvfieldApplyClosure S.Ω X F (chart.Φinv y) + divCVField S chart X (chart.Φinv y) *
        F (chart.Φinv y) = _
      rw [h1, h2, h3, happly]
    rw [hI, hprod]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hev : G μ =ᶠ[nhds y] fun y' => cvfieldChartCoeff chart X μ y' *
        chartIdentify chart g y' * (kappaChart S chart y' : ℂ) := by
      filter_upwards [chart.isOpen_image.mem_nhds hyW] with y' hy'
      simp only [hGdef]
      exact if_pos hy'
    rw [partialChart, partialChart, hev.fderiv_eq]
  have step1_out : ∀ y ∈ halfSpaceOpen (2 * n - 1), y ∉ chart.Φ '' chart.W →
      ∑ μ : Fin (2 * n), partialChart μ (G μ) y = 0 := by
    intro y hy hyW
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hev : G μ =ᶠ[nhds y] fun _ => (0 : ℂ) := by
      filter_upwards [((isOpen_halfSpaceOpen (2 * n - 1)).sdiff hK.isClosed).mem_nhds
        ⟨hy, fun hyK => hyW (hKW hyK)⟩] with y' hy'
      exact hGzero μ y' (halfSpaceOpen_subset_closed _ hy'.1) hy'.2
    rw [partialChart, hev.fderiv_eq]
    simp
  have step1_reg : ∀ μ : Fin (2 * n), ∃ U : Set (ChartSpace n), IsOpen U ∧
      K ∩ halfSpaceClosed (2 * n - 1) ⊆ U ∧ ContDiffOn ℝ 1 (G μ) U := by
    intro μ
    refine ⟨chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' U',
      chart.smooth_Φinv.continuousOn.isOpen_inter_preimage chart.isOpen_image hU', ?_, ?_⟩
    · rintro y ⟨⟨z, hz, rfl⟩, -⟩
      have hzW := hsuppW hz
      refine ⟨⟨z, hzW, rfl⟩, ?_⟩
      show chart.Φinv (chart.Φ z) ∈ U'
      rw [chart.left_inv z hzW]
      exact hWU' ⟨hzW, supportInClosure_subset_closure S.Ω F hz⟩
    · have h1 : ContDiffOn ℝ 1 (cvfieldChartCoeff chart X μ)
          (chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' U') :=
        ((contDiffOn_cvfieldChartCoeff chart hX μ).of_le (by simp)).mono Set.inter_subset_left
      have h2 : ContDiffOn ℝ 1 (fun y => g (chart.Φinv y))
          (chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' U') :=
        hg.comp ((chart.smooth_Φinv.of_le (by simp)).mono Set.inter_subset_left) fun y hy => hy.2
      have h3 : ContDiffOn ℝ 1 (fun y => (kappaChart S chart y : ℂ))
          (chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' U') :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((contDiffOn_kappaChart S chart).of_le (by simp)).mono Set.inter_subset_left)
      refine ((h1.mul h2).mul h3).congr fun y hy => ?_
      simp only [hGdef]
      exact if_pos hy.1
  -- Step 2 (Fubini + FTC): tangential terms integrate to `0`, the normal one to `∫ G_{2n}(x,0) dx`.
  have step2 : (∀ μ : Fin (2 * n), MeasureTheory.IntegrableOn (partialChart μ (G μ))
        (halfSpaceOpen (2 * n - 1))) ∧
      (∀ μ : Fin (2 * n), μ ≠ νn → ∫ y in halfSpaceOpen (2 * n - 1), partialChart μ (G μ) y = 0) ∧
      ∫ y in halfSpaceOpen (2 * n - 1), partialChart νn (G νn) y = ∫ x, G νn (x, 0) := by
    have hpt : ∀ (μ : Fin (2 * n)) (hμ : μ.val < 2 * n - 1),
        partialChart μ (G μ) = partialTangential ⟨μ.val, hμ⟩ (G μ) := by
      intro μ hμ
      funext y
      simp [partialChart, partialTangential, chartBasisVec, tangentialUnit, hμ]
    have hpn : partialChart νn (G νn) = partialNormal (G νn) := by
      funext y
      simp [partialChart, partialNormal, chartBasisVec, νn, chartNormalIdx]
    have hnorm : ∀ μ : Fin (2 * n), ¬ μ.val < 2 * n - 1 → μ = νn := fun μ hμ =>
      Fin.ext (by have := μ.isLt; simp only [νn, chartNormalIdx]; omega)
    refine ⟨fun μ => ?_, fun μ hμ => ?_, ?_⟩
    · obtain ⟨U, hU, hKU, hGU⟩ := step1_reg μ
      have hD := halfSpace_divergence (G μ) U K hU hK hKU hGU (hGzero μ)
      by_cases hlt : μ.val < 2 * n - 1
      · rw [hpt μ hlt]; exact (hD.1 ⟨μ.val, hlt⟩).1
      · have hμn := hnorm μ hlt
        subst hμn
        rw [hpn]; exact hD.2.1
    · have hlt : μ.val < 2 * n - 1 := by
        by_contra hlt; exact hμ (hnorm μ hlt)
      obtain ⟨U, hU, hKU, hGU⟩ := step1_reg μ
      have hD := halfSpace_divergence (G μ) U K hU hK hKU hGU (hGzero μ)
      rw [hpt μ hlt]; exact (hD.1 ⟨μ.val, hlt⟩).2
    · obtain ⟨U, hU, hKU, hGU⟩ := step1_reg νn
      have hD := halfSpace_divergence (G νn) U K hU hK hKU hGU (hGzero νn)
      rw [hpn]; exact hD.2.2
  -- Step 3: change of variables, and `X^{2n} = Xr` on the boundary slice.
  have step3a : (∫ z in S.Ω, I z ∂S.dVg) =
      ∫ y in chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
        I (chart.Φinv y) * (kappaChart S chart y : ℂ) :=
    integral_Ω_eq_chart S chart I fun z hz hzW => by
      have hcl : z ∈ closure S.Ω := subset_closure hz
      have h1 : F z = 0 := eq_zero_of_notMem_supportInClosure hcl (hnotsupp z hzW)
      have h2 : cvfieldApplyClosure S.Ω X F z = 0 := eq_zero_of_notMem_supportInClosure hcl
        (fun hm => hnotsupp z hzW (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω X F hm))
      simp [hIdef, h1, h2]
  have step3b : (∫ x, G νn (x, 0)) = boundaryIntegral S chart (fun z => X.apply (cplx S.r) z * F z) := by
    unfold boundaryIntegral
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := chartBoundarySlice chart) (fun x hx => by simp only [hGdef]; exact if_neg hx)]
    refine MeasureTheory.setIntegral_congr_fun (isOpen_chartBoundarySlice chart).measurableSet
      fun x hx => ?_
    have hmem := Φinv_mem_W_inter_frontier_of_mem_slice chart hx
    have hgx : g (chart.Φinv (x, 0)) = F (chart.Φinv (x, 0)) :=
      hgF ⟨hmem.1, frontier_subset_closure hmem.2⟩
    have hx' : ((x, (0 : ℝ)) : ChartSpace n) ∈ chart.Φ '' chart.W := hx
    simp only [hGdef]
    rw [if_pos hx', cvfieldChartCoeff_normal_eq_apply_r chart X hx', hgx]
  have step3c : (∫ y in chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
        I (chart.Φinv y) * (kappaChart S chart y : ℂ)) =
      ∫ y in halfSpaceOpen (2 * n - 1), partialChart νn (G νn) y := by
    have hmeasW : MeasurableSet (chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1)) :=
      (chart.isOpen_image.inter (isOpen_halfSpaceOpen _)).measurableSet
    rw [MeasureTheory.setIntegral_congr_fun hmeasW step1,
      ← MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_halfSpaceOpen _).measurableSet Set.inter_subset_right
        (fun y hy => step1_out y hy.1 fun hyW => hy.2 ⟨hyW, hy.1⟩),
      MeasureTheory.integral_finsetSum _ fun μ _ => step2.1 μ]
    rw [Finset.sum_eq_single νn (fun μ _ hμ => step2.2.1 μ hμ) (by simp)]
  change (∫ z in S.Ω, I z ∂S.dVg) = _
  rw [step3a, step3c, step2.2.2, step3b]

/-! ### Private helpers for Steps 4–5 -/

/-- Product rule for the directional Wirtinger derivative `∂_v`. -/
private lemma dzDir_mul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E → ℂ}
    {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : E) :
    dzDir v (fun w => a w * b w) x = dzDir v a x * b x + a x * dzDir v b x := by
  have hm : fderiv ℝ (fun w => a w * b w) x = a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
    fderiv_mul ha hb
  simp only [dzDir, hm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Product rule for the directional Wirtinger derivative `∂̄_v`. -/
private lemma dzbarDir_mul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E → ℂ}
    {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : E) :
    dzbarDir v (fun w => a w * b w) x = dzbarDir v a x * b x + a x * dzbarDir v b x := by
  have hm : fderiv ℝ (fun w => a w * b w) x = a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
    fderiv_mul ha hb
  simp only [dzbarDir, hm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_exp_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun w => ((Real.exp (-g w) : ℝ) : ℂ)) x u =
      -((Real.exp (-g x) : ℝ) : ℂ) * fderiv ℝ (cplx g) x u := by
  have h1 : HasFDerivAt (fun w => Real.exp (-g w)) (Real.exp (-g x) • -(fderiv ℝ g x)) x :=
    hg.hasFDerivAt.neg.exp
  have h2 : HasFDerivAt (fun w => ((Real.exp (-g w) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (-g x) • -(fderiv ℝ g x))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (cplx g) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h2.fderiv, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

private lemma dzDir_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    dzDir v (fun w => ((Real.exp (-g w) : ℝ) : ℂ)) x =
      -((Real.exp (-g x) : ℝ) : ℂ) * dzDir v (cplx g) x := by
  simp only [dzDir, fderiv_exp_neg_apply hg]
  ring

private lemma dzbarDir_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    dzbarDir v (fun w => ((Real.exp (-g w) : ℝ) : ℂ)) x =
      -((Real.exp (-g x) : ℝ) : ℂ) * dzbarDir v (cplx g) x := by
  simp only [dzbarDir, fderiv_exp_neg_apply hg]
  ring

/-- `L f (z)` and `L̄ f (z)` only depend on the germ of `f` at `z`. -/
private lemma vfield_germ {n : ℕ} (L : VField n) {f g : Cn n → ℂ} {z : Cn n}
    (h : f =ᶠ[nhds z] g) :
    f z = g z ∧ L.apply f z = L.apply g z ∧ L.applyBar f z = L.applyBar g z := by
  refine ⟨h.eq_of_nhds, ?_, ?_⟩ <;>
    simp only [VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir, h.fderiv_eq]

private lemma vfield_apply_eq_zero_of_fderiv {n : ℕ} (L : VField n) {f : Cn n → ℂ} {z : Cn n}
    (h : fderiv ℝ f z = 0) : L.apply f z = 0 ∧ L.applyBar f z = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir, h]

private lemma conj_vfield_applyBar {n : ℕ} (L : VField n) (g : Cn n → ℂ) (z : Cn n) :
    conj (L.applyBar g z) = L.apply (fun y => conj (g y)) z := by
  have h := VField.conj_apply L (fun y => conj (g y)) z
  simp only [Complex.conj_conj] at h
  rw [← h, Complex.conj_conj]

private lemma continuousOn_vfield_apply {n : ℕ} {L : VField n} {g : Cn n → ℂ} {U : Set (Cn n)}
    (hU : IsOpen U) (hL : ContinuousOn L U) (hg : ContDiffOn ℝ 1 g U) :
    ContinuousOn (L.apply g) U ∧ ContinuousOn (L.applyBar g) U := by
  have hd : ContinuousOn (fun z => fderiv ℝ g z) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have h1 : ContinuousOn (fun z => fderiv ℝ g z (L z)) U := hd.clm_apply hL
  have h2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • L z)) U :=
    hd.clm_apply ((hL.const_smul Complex.I).congr fun _ _ => rfl)
  have e1 : L.apply g = fun z => (1 / 2 : ℂ) *
      (fderiv ℝ g z (L z) - Complex.I * fderiv ℝ g z (Complex.I • L z)) :=
    funext fun z => by rw [VField.apply_eq_dzDir]; rfl
  have e2 : L.applyBar g = fun z => (1 / 2 : ℂ) *
      (fderiv ℝ g z (L z) + Complex.I * fderiv ℝ g z (Complex.I • L z)) :=
    funext fun z => by rw [VField.applyBar_eq_dzbarDir]; rfl
  refine ⟨?_, ?_⟩
  · rw [e1]; exact continuousOn_const.mul (h1.sub (continuousOn_const.mul h2))
  · rw [e2]; exact continuousOn_const.mul (h1.add (continuousOn_const.mul h2))

/-- A function equal on `K ∩ Ω` to a function continuous on a compact `K ⊆ Ω̄`, and a.e. zero on
`Ω \ K`, is `dV_g`-integrable on `Ω`. -/
private lemma integrableOn_Ω_of_compact {n : ℕ} (S : Setting n) {K : Set (Cn n)}
    (hK : IsCompact K) (hKcl : K ⊆ closure S.Ω) {A E : Cn n → ℂ} (hE : ContinuousOn E K)
    (hAE : ∀ z ∈ K ∩ S.Ω, A z = E z)
    (hA0 : ∀ᵐ z ∂(S.dVg.restrict S.Ω), z ∉ K → A z = 0) :
    MeasureTheory.IntegrableOn A S.Ω S.dVg := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hΩm : MeasurableSet S.Ω := S.isOpen_Ω.measurableSet
  have hEK : MeasureTheory.IntegrableOn E K S.dVg := by
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hE.norm).bddAbove
    have : MeasureTheory.IsFiniteMeasure (S.dVg.restrict K) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (MeasureTheory.measure_mono hKcl) S.dVg_closure_lt_top⟩
    exact MeasureTheory.Integrable.of_bound (hE.aestronglyMeasurable hKm) B
      (Filter.eventually_of_mem (MeasureTheory.self_mem_ae_restrict hKm)
        fun z hz => hB ⟨z, hz, rfl⟩)
  have hAK : MeasureTheory.IntegrableOn A (K ∩ S.Ω) S.dVg :=
    (hEK.mono_set Set.inter_subset_left).congr_fun (fun z hz => (hAE z hz).symm)
      (hKm.inter hΩm)
  refine hAK.of_ae_sdiff_eq_zero hΩm.nullMeasurableSet ?_
  rw [MeasureTheory.ae_restrict_iff' hΩm] at hA0
  filter_upwards [hA0] with z hz hz'
  exact hz hz'.1 fun hzK => hz'.2 ⟨hzK, hz'.1⟩

/-- Off the support of `f h̄ e^{-φ}`, given `f = 0 ⇒ Df = 0` and `h = 0 ⇒ Dh = 0` at `z`, every
integrand of Steps 4–5 vanishes at `z`. -/
private lemma ibp_terms_vanish {n : ℕ} (L : VField n) (φ : Cn n → ℝ) (d : Cn n → ℂ)
    (f h : Cn n → ℂ) {z : Cn n}
    (hfh : f z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0)
    (hdf : f z = 0 → fderiv ℝ f z = 0) (hdh : h z = 0 → fderiv ℝ h z = 0) :
    L.applyBar f z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0 ∧
    f z * conj (L.apply h z - L.apply (cplx φ) z * h z) * (Real.exp (-φ z) : ℂ) = 0 ∧
    d z * f z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0 ∧
    (L.apply f z - L.apply (cplx φ) z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ) = 0 ∧
    f z * conj (L.applyBar h z) * (Real.exp (-φ z) : ℂ) = 0 := by
  have he : ((Real.exp (-φ z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hor : f z = 0 ∨ h z = 0 := by
    rcases mul_eq_zero.1 hfh with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simpa using h2)
    · exact absurd h1 he
  rcases hor with h0 | h0
  · have hz := vfield_apply_eq_zero_of_fderiv L (hdf h0)
    simp [h0, hz.1, hz.2]
  · have hz := vfield_apply_eq_zero_of_fderiv L (hdh h0)
    simp [h0, hz.1, hz.2]

/-- Step 4 pointwise: `L̄(f h̄ e^{-φ}) + d̄ f h̄ e^{-φ} = (L̄f) h̄ e^{-φ} + f conj(δh) e^{-φ} + d̄ f h̄ e^{-φ}`
at a point where `f, h, φ` agree near `z` with functions differentiable at `z`. -/
private lemma ibp_pointwise_bar {n : ℕ} (L : VField n) (d : Cn n → ℂ) (φ gφ : Cn n → ℝ)
    (f h gf gh : Cn n → ℂ) {z : Cn n}
    (hf : f =ᶠ[nhds z] gf) (hh : h =ᶠ[nhds z] gh) (hφ : φ =ᶠ[nhds z] gφ)
    (hgf : DifferentiableAt ℝ gf z) (hgh : DifferentiableAt ℝ gh z)
    (hgφ : DifferentiableAt ℝ gφ z) :
    L.applyBar f z * conj (h z) * (Real.exp (-φ z) : ℂ) +
        f z * conj (L.apply h z - L.apply (cplx φ) z * h z) * (Real.exp (-φ z) : ℂ) +
        d z * f z * conj (h z) * (Real.exp (-φ z) : ℂ) =
      L.applyBar (fun w => f w * conj (h w) * (Real.exp (-φ w) : ℂ)) z +
        d z * (f z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
  have hF : (fun w => f w * conj (h w) * (Real.exp (-φ w) : ℂ)) =ᶠ[nhds z]
      fun w => gf w * conj (gh w) * (Real.exp (-gφ w) : ℂ) := by
    filter_upwards [hf, hh, hφ] with w h1 h2 h3
    rw [h1, h2, h3]
  have hcφ : cplx φ =ᶠ[nhds z] cplx gφ := by
    filter_upwards [hφ] with w hw
    simp only [cplx, hw]
  have hconj : DifferentiableAt ℝ (fun w => conj (gh w)) z :=
    Complex.conjCLE.differentiableAt.comp z hgh
  have hE : DifferentiableAt ℝ (fun w => ((Real.exp (-gφ w) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hgφ.neg.exp
  have hfg : DifferentiableAt ℝ (fun w => gf w * conj (gh w)) z := hgf.mul hconj
  have hcc : (fun w => conj (cplx gφ w)) = cplx gφ := funext fun w => Complex.conj_ofReal _
  rw [(vfield_germ L hf).2.2, (vfield_germ L hh).2.1, (vfield_germ L hcφ).2.1,
    (vfield_germ L hF).2.2, (vfield_germ L hf).1, (vfield_germ L hh).1, hφ.eq_of_nhds,
    map_sub, map_mul, VField.conj_apply, VField.conj_apply, hcc]
  simp only [VField.applyBar_eq_dzbarDir]
  rw [dzbarDir_mul' hfg hE, dzbarDir_mul' hgf hconj, dzbarDir_exp_neg hgφ]
  ring

/-- Step 5 pointwise: `L(f h̄ e^{-φ}) + d f h̄ e^{-φ} = (δf) h̄ e^{-φ} + f conj(L̄h) e^{-φ} + d f h̄ e^{-φ}`. -/
private lemma ibp_pointwise_hol {n : ℕ} (L : VField n) (d : Cn n → ℂ) (φ gφ : Cn n → ℝ)
    (f h gf gh : Cn n → ℂ) {z : Cn n}
    (hf : f =ᶠ[nhds z] gf) (hh : h =ᶠ[nhds z] gh) (hφ : φ =ᶠ[nhds z] gφ)
    (hgf : DifferentiableAt ℝ gf z) (hgh : DifferentiableAt ℝ gh z)
    (hgφ : DifferentiableAt ℝ gφ z) :
    (L.apply f z - L.apply (cplx φ) z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ) +
        f z * conj (L.applyBar h z) * (Real.exp (-φ z) : ℂ) +
        d z * f z * conj (h z) * (Real.exp (-φ z) : ℂ) =
      L.apply (fun w => f w * conj (h w) * (Real.exp (-φ w) : ℂ)) z +
        d z * (f z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
  have hF : (fun w => f w * conj (h w) * (Real.exp (-φ w) : ℂ)) =ᶠ[nhds z]
      fun w => gf w * conj (gh w) * (Real.exp (-gφ w) : ℂ) := by
    filter_upwards [hf, hh, hφ] with w h1 h2 h3
    rw [h1, h2, h3]
  have hcφ : cplx φ =ᶠ[nhds z] cplx gφ := by
    filter_upwards [hφ] with w hw
    simp only [cplx, hw]
  have hconj : DifferentiableAt ℝ (fun w => conj (gh w)) z :=
    Complex.conjCLE.differentiableAt.comp z hgh
  have hE : DifferentiableAt ℝ (fun w => ((Real.exp (-gφ w) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hgφ.neg.exp
  have hfg : DifferentiableAt ℝ (fun w => gf w * conj (gh w)) z := hgf.mul hconj
  rw [(vfield_germ L hf).2.1, (vfield_germ L hh).2.2, (vfield_germ L hcφ).2.1,
    (vfield_germ L hF).2.1, (vfield_germ L hf).1, (vfield_germ L hh).1, hφ.eq_of_nhds,
    conj_vfield_applyBar]
  simp only [VField.apply_eq_dzDir]
  rw [dzDir_mul' hfg hE, dzDir_mul' hgf hconj, dzDir_exp_neg hgφ]
  ring

/-- [pde:lem:ibp] Integration by parts in an admissible boundary chart for smooth complex vector fields `X` on `W` and weighted frame derivatives `L̄_j`, `δ_j`. -/
theorem ibpChart {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    (∀ (X : CVField n) (F : Cn n → ℂ),
      X.SmoothOn chart.W →
      CkUpToBoundary 1 S.Ω chart.W F →
      SupportedInClosure S.Ω chart.V F →
        (∫ z in S.Ω, (cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z) ∂S.dVg) =
          boundaryIntegral S chart (fun z => X.apply (cplx S.r) z * F z) ∧
        ((∀ z ∈ chart.W ∩ frontier S.Ω, F z = 0) →
          (∫ z in S.Ω, (cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z) ∂S.dVg) = 0)) ∧
    (∀ (φ : Cn n → ℝ) (f h : Cn n → ℂ),
      CkUpToBoundary 1 S.Ω chart.W φ →
      CkUpToBoundary 1 S.Ω chart.W f →
      CkUpToBoundary 1 S.Ω chart.W h →
      SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z)) →
      ∀ j : Fin n,
        let bdry₁ : ℂ :=
          boundaryIntegral S chart
            (fun z => (chart.L j).applyBar (cplx S.r) z * f z * conj (h z) * (Real.exp (-φ z) : ℂ))
        let bdry₂ : ℂ :=
          boundaryIntegral S chart
            (fun z => (chart.L j).apply (cplx S.r) z * f z * conj (h z) * (Real.exp (-φ z) : ℂ))
        S.scalarWeightedInner φ (vfieldApplyBarClosure S.Ω (chart.L j) f) h +
            S.scalarWeightedInner φ f (deltaScalar S chart.L φ j h) +
            S.scalarWeightedInner φ (fun z => divFrameBar S chart j z * f z) h = bdry₁ ∧
        S.scalarWeightedInner φ (deltaScalar S chart.L φ j f) h +
            S.scalarWeightedInner φ f (vfieldApplyBarClosure S.Ω (chart.L j) h) +
            S.scalarWeightedInner φ (fun z => divFrame S chart j z * f z) h = bdry₂ ∧
        (j ≠ S.normalIdx → bdry₁ = 0 ∧ bdry₂ = 0)) := by
  -- Steps 1–3: the first identity.
  have hfirst : ∀ (X : CVField n) (F : Cn n → ℂ), X.SmoothOn chart.W →
      CkUpToBoundary 1 S.Ω chart.W F → SupportedInClosure S.Ω chart.V F →
      (∫ z in S.Ω, (cvfieldApplyClosure S.Ω X F z + divCVField S chart X z * F z) ∂S.dVg) =
        boundaryIntegral S chart (fun z => X.apply (cplx S.r) z * F z) :=
    fun X F hX hF hsupp => ibp_first_identity S chart X F hX hF hsupp
  refine ⟨fun X F hX hF hsupp => ⟨hfirst X F hX hF hsupp, fun hvan => ?_⟩, ?_⟩
  · rw [hfirst X F hX hF hsupp]
    exact boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => by simp [hvan z hz]
  · intro φ f h hφ hf hh hsupp j bdry₁ bdry₂
    set F : Cn n → ℂ := fun z => f z * conj (h z) * (Real.exp (-φ z) : ℂ) with hFdef
    have hFC1 : CkUpToBoundary 1 S.Ω chart.W F := by
      obtain ⟨U₁, gφ, hU₁, hW₁, hgφ, hgφeq⟩ := hφ
      obtain ⟨U₂, gf, hU₂, hW₂, hgf, hgfeq⟩ := hf
      obtain ⟨U₃, gh, hU₃, hW₃, hgh, hgheq⟩ := hh
      refine ⟨U₁ ∩ U₂ ∩ U₃, fun z => gf z * conj (gh z) * (Real.exp (-gφ z) : ℂ),
        (hU₁.inter hU₂).inter hU₃, fun z hz => ⟨⟨hW₁ hz, hW₂ hz⟩, hW₃ hz⟩, ?_, ?_⟩
      · have h1 : ContDiffOn ℝ 1 gf (U₁ ∩ U₂ ∩ U₃) := hgf.mono fun z hz => hz.1.2
        have h2 : ContDiffOn ℝ 1 (fun z => conj (gh z)) (U₁ ∩ U₂ ∩ U₃) :=
          Complex.conjCLE.contDiff.comp_contDiffOn (hgh.mono fun z hz => hz.2)
        have h3 : ContDiffOn ℝ 1 (fun z => (Real.exp (-gφ z) : ℂ)) (U₁ ∩ U₂ ∩ U₃) :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn
            (Real.contDiff_exp.comp_contDiffOn (hgφ.mono fun z hz => hz.1.1).neg)
        exact (h1.mul h2).mul h3
      · intro z hz
        simp only [hFdef, hgφeq hz, hgfeq hz, hgheq hz]
    have hFsupp : SupportedInClosure S.Ω chart.V F := by
      refine subset_trans (closure_mono ?_) hsupp
      rintro z ⟨hz, hne⟩
      refine ⟨hz, fun h0 => hne ?_⟩
      change f z * conj (h z) * _ = 0
      rw [show f z * conj (h z) = 0 from h0, zero_mul]
    have hLbar : (CVField.ofBar (chart.L j)).SmoothOn chart.W :=
      ⟨contDiffOn_const, chart.adapted.smooth_L j⟩
    have hL : (CVField.ofHol (chart.L j)).SmoothOn chart.W :=
      ⟨chart.adapted.smooth_L j, contDiffOn_const⟩
    -- Extensions, supports, and the a.e. vanishing of `Df` on `{f = 0}` (resp. `Dh` on `{h = 0}`).
    obtain ⟨U₁, gφ, hU₁, hW₁, hgφ, hgφeq⟩ := hφ
    obtain ⟨U₂, gf, hU₂, hW₂, hgf, hgfeq⟩ := hf
    obtain ⟨U₃, gh, hU₃, hW₃, hgh, hgheq⟩ := hh
    set K : Set (Cn n) := supportInClosure S.Ω F with hKdef
    have hKc : IsCompact K := isCompact_supportInClosure S.isBounded_Ω F
    have hKcl : K ⊆ closure S.Ω := supportInClosure_subset_closure S.Ω F
    have hKW : K ⊆ chart.W := Set.Subset.trans hFsupp chart.V_sub_W
    set O : Set (Cn n) := U₁ ∩ U₂ ∩ U₃ ∩ chart.W with hOdef
    have hO : IsOpen O := ((hU₁.inter hU₂).inter hU₃).inter chart.isOpen_W
    have hKO : K ⊆ O := fun z hz => by
      have hzW := hKW hz
      have hzc : z ∈ chart.W ∩ closure S.Ω := ⟨hzW, hKcl hz⟩
      exact ⟨⟨⟨hW₁ hzc, hW₂ hzc⟩, hW₃ hzc⟩, hzW⟩
    have hgerm : ∀ z ∈ S.Ω, z ∈ chart.W →
        f =ᶠ[nhds z] gf ∧ h =ᶠ[nhds z] gh ∧ φ =ᶠ[nhds z] gφ := by
      intro z hz hzW
      have hmem : chart.W ∩ S.Ω ∈ nhds z :=
        (chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hz⟩
      refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [hmem] with w hw
      · exact (hgfeq ⟨hw.1, subset_closure hw.2⟩).symm
      · exact (hgheq ⟨hw.1, subset_closure hw.2⟩).symm
      · exact (hgφeq ⟨hw.1, subset_closure hw.2⟩).symm
    have hdiff : ∀ z ∈ O, DifferentiableAt ℝ gf z ∧ DifferentiableAt ℝ gh z ∧
        DifferentiableAt ℝ gφ z := fun z hz =>
      ⟨(hgf.differentiableOn (by simp)).differentiableAt (hU₂.mem_nhds hz.1.1.2),
        (hgh.differentiableOn (by simp)).differentiableAt (hU₃.mem_nhds hz.1.2),
        (hgφ.differentiableOn (by simp)).differentiableAt (hU₁.mem_nhds hz.1.1.1)⟩
    have hdv : MeasureTheory.Measure.AbsolutelyContinuous S.dVg
        (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) :=
      MeasureTheory.withDensity_absolutelyContinuous _ _
    have hac : MeasureTheory.Measure.AbsolutelyContinuous (S.dVg.restrict S.Ω)
        (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) :=
      MeasureTheory.Measure.restrict_le_self.absolutelyContinuous.trans hdv
    have hΩm : MeasurableSet S.Ω := S.isOpen_Ω.measurableSet
    have haeΩ : ∀ᵐ z ∂(S.dVg.restrict S.Ω), z ∈ S.Ω ∧
        (f z = 0 → fderiv ℝ f z = 0) ∧ (h z = 0 → fderiv ℝ h z = 0) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hΩm,
        Catlin.Standard.Calculus.ZeroSetFDeriv.ae_fderiv_eq_zero_of_eq_zero_of_absolutelyContinuous
          hac f,
        Catlin.Standard.Calculus.ZeroSetFDeriv.ae_fderiv_eq_zero_of_eq_zero_of_absolutelyContinuous
          hac h] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hF0 : ∀ z ∈ S.Ω, z ∉ K → f z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0 :=
      fun z hz hzK => (eq_zero_of_notMem_supportInClosure (f := F) (subset_closure hz) hzK : F z = 0)
    have hR0 : ∀ (X : CVField n) (z : Cn n), z ∈ S.Ω → z ∉ K →
        cvfieldApplyClosure S.Ω X F z = 0 :=
      fun X z hz hzK => eq_zero_of_notMem_supportInClosure (subset_closure hz)
        fun hm => hzK (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω X F hm)
    -- Continuity of the extended integrands on `O ⊇ K`.
    have hLc : ContinuousOn (chart.L j) O :=
      (chart.adapted.smooth_L j).continuousOn.mono Set.inter_subset_right
    have hcf := continuousOn_vfield_apply hO hLc (hgf.mono fun z hz => hz.1.1.2)
    have hch := continuousOn_vfield_apply hO hLc (hgh.mono fun z hz => hz.1.2)
    have hcplx : ContDiffOn ℝ 1 (cplx gφ) O :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hgφ).mono fun z hz => hz.1.1.1
    have hcφ := continuousOn_vfield_apply hO hLc hcplx
    have hgfc : ContinuousOn gf O := hgf.continuousOn.mono fun z hz => hz.1.1.2
    have hghc' : ContinuousOn gh O := hgh.continuousOn.mono fun z hz => hz.1.2
    have hghc : ContinuousOn (fun z => conj (gh z)) O :=
      Complex.continuous_conj.comp_continuousOn hghc'
    have hec : ContinuousOn (fun z => ((Real.exp (-gφ z) : ℝ) : ℂ)) O :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).comp_continuousOn
        (hgφ.continuousOn.mono fun z hz => hz.1.1.1).neg
    have hdbc : ContinuousOn (divFrameBar S chart j) O :=
      (contDiffOn_divFrameBar S chart j).continuousOn.mono Set.inter_subset_right
    have hdc : ContinuousOn (divFrame S chart j) O :=
      (contDiffOn_divFrame S chart j).continuousOn.mono Set.inter_subset_right
    have hcφgerm : ∀ z, φ =ᶠ[nhds z] gφ → cplx φ =ᶠ[nhds z] cplx gφ := fun z g3 => by
      filter_upwards [g3] with w hw
      simp only [cplx, hw]
    have hdivbar : divCVField S chart (CVField.ofBar (chart.L j)) = divFrameBar S chart j := by
      unfold divCVField divFrameBar
      rw [show divCVFieldChart S chart (CVField.ofBar (chart.L j)) = divFrameBarChart S chart j from
        funext (divCVFieldChart_ofBar_frame S chart j)]
    have hdivhol : divCVField S chart (CVField.ofHol (chart.L j)) = divFrame S chart j := by
      unfold divCVField divFrame
      rw [show divCVFieldChart S chart (CVField.ofHol (chart.L j)) = divFrameChart S chart j from
        funext (divCVFieldChart_ofHol_frame S chart j)]
    -- Integrability of the five integrands of Steps 4–5 on `Ω`.
    have hA : MeasureTheory.IntegrableOn (fun z => vfieldApplyBarClosure S.Ω (chart.L j) f z *
        conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
      refine integrableOn_Ω_of_compact S hKc hKcl
        (E := fun z => (chart.L j).applyBar gf z * conj (gh z) * (Real.exp (-gφ z) : ℂ))
        (((hcf.2.mul hghc).mul hec).mono hKO) (fun z hz => ?_) ?_
      · obtain ⟨g1, g2, g3⟩ := hgerm z hz.2 (hKW hz.1)
        beta_reduce
        rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz.2,
          (vfield_germ (chart.L j) g1).2.2, (vfield_germ (chart.L j) g2).1, g3.eq_of_nhds]
      · filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩ hzK
        beta_reduce
        rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]
        exact (ibp_terms_vanish (chart.L j) φ (divFrameBar S chart j) f h (hF0 z hz hzK)
          hdf hdh).1
    have hB : MeasureTheory.IntegrableOn (fun z => f z *
        conj (deltaScalar S chart.L φ j h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
      refine integrableOn_Ω_of_compact S hKc hKcl
        (E := fun z => gf z *
          conj ((chart.L j).apply gh z - (chart.L j).apply (cplx gφ) z * gh z) *
            (Real.exp (-gφ z) : ℂ))
        (((hgfc.mul (Complex.continuous_conj.comp_continuousOn
          (hch.1.sub (hcφ.1.mul hghc')))).mul hec).mono hKO) (fun z hz => ?_) ?_
      · obtain ⟨g1, g2, g3⟩ := hgerm z hz.2 (hKW hz.1)
        beta_reduce
        rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz.2, (vfield_germ (chart.L j) g2).2.1,
          (vfield_germ (chart.L j) (hcφgerm z g3)).2.1, (vfield_germ (chart.L j) g1).1,
          (vfield_germ (chart.L j) g2).1, g3.eq_of_nhds]
      · filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩ hzK
        beta_reduce
        rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz]
        exact (ibp_terms_vanish (chart.L j) φ (divFrameBar S chart j) f h (hF0 z hz hzK)
          hdf hdh).2.1
    have hC : ∀ d : Cn n → ℂ, ContinuousOn d O →
        MeasureTheory.IntegrableOn (fun z => d z * f z *
          conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
      intro d hd
      refine integrableOn_Ω_of_compact S hKc hKcl
        (E := fun z => d z * gf z * conj (gh z) * (Real.exp (-gφ z) : ℂ))
        ((((hd.mul hgfc).mul hghc).mul hec).mono hKO) (fun z hz => ?_) ?_
      · obtain ⟨g1, g2, g3⟩ := hgerm z hz.2 (hKW hz.1)
        beta_reduce
        rw [g1.eq_of_nhds, g2.eq_of_nhds, g3.eq_of_nhds]
      · filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩ hzK
        exact (ibp_terms_vanish (chart.L j) φ d f h (hF0 z hz hzK) hdf hdh).2.2.1
    have hD : MeasureTheory.IntegrableOn (fun z => deltaScalar S chart.L φ j f z *
        conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
      refine integrableOn_Ω_of_compact S hKc hKcl
        (E := fun z => ((chart.L j).apply gf z - (chart.L j).apply (cplx gφ) z * gf z) *
          conj (gh z) * (Real.exp (-gφ z) : ℂ))
        ((((hcf.1.sub (hcφ.1.mul hgfc)).mul hghc).mul hec).mono hKO) (fun z hz => ?_) ?_
      · obtain ⟨g1, g2, g3⟩ := hgerm z hz.2 (hKW hz.1)
        beta_reduce
        rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz.2, (vfield_germ (chart.L j) g1).2.1,
          (vfield_germ (chart.L j) (hcφgerm z g3)).2.1, (vfield_germ (chart.L j) g1).1,
          (vfield_germ (chart.L j) g2).1, g3.eq_of_nhds]
      · filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩ hzK
        beta_reduce
        rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz]
        exact (ibp_terms_vanish (chart.L j) φ (divFrame S chart j) f h (hF0 z hz hzK)
          hdf hdh).2.2.2.1
    have hE : MeasureTheory.IntegrableOn (fun z => f z *
        conj (vfieldApplyBarClosure S.Ω (chart.L j) h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
      refine integrableOn_Ω_of_compact S hKc hKcl
        (E := fun z => gf z * conj ((chart.L j).applyBar gh z) * (Real.exp (-gφ z) : ℂ))
        (((hgfc.mul (Complex.continuous_conj.comp_continuousOn hch.2)).mul hec).mono hKO)
        (fun z hz => ?_) ?_
      · obtain ⟨g1, g2, g3⟩ := hgerm z hz.2 (hKW hz.1)
        beta_reduce
        rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz.2,
          (vfield_germ (chart.L j) g2).2.2, (vfield_germ (chart.L j) g1).1, g3.eq_of_nhds]
      · filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩ hzK
        beta_reduce
        rw [vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]
        exact (ibp_terms_vanish (chart.L j) φ (divFrame S chart j) f h (hF0 z hz hzK)
          hdf hdh).2.2.2.2
    -- Step 4: `X = L̄_j`, `L̄_j F = (L̄_j f) h̄ e^{-φ} + f conj(δ_j h) e^{-φ}`.
    have step4 : S.scalarWeightedInner φ (vfieldApplyBarClosure S.Ω (chart.L j) f) h +
        S.scalarWeightedInner φ f (deltaScalar S chart.L φ j h) +
        S.scalarWeightedInner φ (fun z => divFrameBar S chart j z * f z) h =
        ∫ z in S.Ω, (cvfieldApplyClosure S.Ω (CVField.ofBar (chart.L j)) F z +
          divCVField S chart (CVField.ofBar (chart.L j)) z * F z) ∂S.dVg := by
      rw [hdivbar, cvfieldApplyClosure_ofBar]
      have hAB : MeasureTheory.IntegrableOn (fun z =>
          vfieldApplyBarClosure S.Ω (chart.L j) f z * conj (h z) * (Real.exp (-φ z) : ℂ) +
            f z * conj (deltaScalar S chart.L φ j h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg :=
        hA.add hB
      calc _ = ∫ z in S.Ω, (vfieldApplyBarClosure S.Ω (chart.L j) f z * conj (h z) *
              (Real.exp (-φ z) : ℂ) +
            f z * conj (deltaScalar S chart.L φ j h z) * (Real.exp (-φ z) : ℂ) +
            divFrameBar S chart j z * f z * conj (h z) * (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
            rw [MeasureTheory.integral_add hAB (hC _ hdbc), MeasureTheory.integral_add hA hB]
            all_goals rfl
        _ = _ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩
            rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz,
              vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz,
              vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]
            by_cases hzK : z ∈ K
            · obtain ⟨g1, g2, g3⟩ := hgerm z hz (hKW hzK)
              obtain ⟨d1, d2, d3⟩ := hdiff z (hKO hzK)
              exact ibp_pointwise_bar (chart.L j) (divFrameBar S chart j) φ gφ f h gf gh
                g1 g2 g3 d1 d2 d3
            · have hv := ibp_terms_vanish (chart.L j) φ (divFrameBar S chart j) f h
                (hF0 z hz hzK) hdf hdh
              have hR := hR0 (CVField.ofBar (chart.L j)) z hz hzK
              rw [cvfieldApplyClosure_ofBar,
                vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz] at hR
              have hFz : F z = 0 := hF0 z hz hzK
              rw [hv.1, hv.2.1, hv.2.2.1, hR, hFz]
              simp
    -- Step 5: `X = L_j`, `L_j F = (δ_j f) h̄ e^{-φ} + f conj(L̄_j h) e^{-φ}`.
    have step5 : S.scalarWeightedInner φ (deltaScalar S chart.L φ j f) h +
        S.scalarWeightedInner φ f (vfieldApplyBarClosure S.Ω (chart.L j) h) +
        S.scalarWeightedInner φ (fun z => divFrame S chart j z * f z) h =
        ∫ z in S.Ω, (cvfieldApplyClosure S.Ω (CVField.ofHol (chart.L j)) F z +
          divCVField S chart (CVField.ofHol (chart.L j)) z * F z) ∂S.dVg := by
      rw [hdivhol, cvfieldApplyClosure_ofHol]
      have hDE : MeasureTheory.IntegrableOn (fun z =>
          deltaScalar S chart.L φ j f z * conj (h z) * (Real.exp (-φ z) : ℂ) +
            f z * conj (vfieldApplyBarClosure S.Ω (chart.L j) h z) * (Real.exp (-φ z) : ℂ))
          S.Ω S.dVg :=
        hD.add hE
      calc _ = ∫ z in S.Ω, (deltaScalar S chart.L φ j f z * conj (h z) * (Real.exp (-φ z) : ℂ) +
            f z * conj (vfieldApplyBarClosure S.Ω (chart.L j) h z) * (Real.exp (-φ z) : ℂ) +
            divFrame S chart j z * f z * conj (h z) * (Real.exp (-φ z) : ℂ)) ∂S.dVg := by
            rw [MeasureTheory.integral_add hDE (hC _ hdc), MeasureTheory.integral_add hD hE]
            all_goals rfl
        _ = _ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [haeΩ] with z ⟨hz, hdf, hdh⟩
            rw [deltaScalar_eq_of_mem_open S _ _ _ _ hz,
              vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω _ _ hz,
              vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]
            by_cases hzK : z ∈ K
            · obtain ⟨g1, g2, g3⟩ := hgerm z hz (hKW hzK)
              obtain ⟨d1, d2, d3⟩ := hdiff z (hKO hzK)
              exact ibp_pointwise_hol (chart.L j) (divFrame S chart j) φ gφ f h gf gh
                g1 g2 g3 d1 d2 d3
            · have hv := ibp_terms_vanish (chart.L j) φ (divFrame S chart j) f h
                (hF0 z hz hzK) hdf hdh
              have hR := hR0 (CVField.ofHol (chart.L j)) z hz hzK
              rw [cvfieldApplyClosure_ofHol,
                vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω _ _ hz] at hR
              have hFz : F z = 0 := hF0 z hz hzK
              rw [hv.2.2.2.1, hv.2.2.2.2, hv.2.2.1, hR, hFz]
              simp
    -- Step 6: for `j < n`, `L_j r = L̄_j r = 0` on `W`.
    have step6 : j ≠ S.normalIdx → bdry₁ = 0 ∧ bdry₂ = 0 := by
      intro hj
      refine ⟨boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_,
        boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_⟩
      · simp [chart.adapted.applyBar_tangential hj hz.1]
      · simp [chart.adapted.tangential j hj z hz.1]
    refine ⟨?_, ?_, step6⟩
    · rw [step4, hfirst _ F hLbar hFC1 hFsupp]
      refine boundaryIntegral_congr_frontier S chart fun z _ => ?_
      simp only [CVField.apply_ofBar, hFdef]
      ring
    · rw [step5, hfirst _ F hL hFC1 hFsupp]
      refine boundaryIntegral_congr_frontier S chart fun z _ => ?_
      simp only [CVField.apply_ofHol, hFdef]
      ring

end Catlin.C87

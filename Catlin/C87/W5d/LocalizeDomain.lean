import Catlin.C87.W5d.Thm22Setup
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.C87.W5b.DpqChar
import Catlin.Cited.TangentialMultiplier

set_option autoImplicit false

open Catlin
open scoped ContDiff SchwartzMap

namespace Catlin.C87

/-- [pde:lem:W5-localize] For every `u ∈ 𝒟^{p,q}(V_0)` and `k ≥ 0` in the setup of Theorem 2.2, the localized dyadic piece `v_k` belongs to `𝒟^{p,q}(V_1)` and its chart coefficients equal `η P_k a_{I,J} ∈ 𝒞`. -/
theorem localizeDomain {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q) (k : ℕ) :
    setup.v k u ∈ Dpq S setup.V₁ p q ∧
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        chartCoeff setup.chart₁ (setup.v k u) I J = setup.localizedChartCoeff k u I J ∧
        setup.localizedChartCoeff k u I J ∈ ClassC (2 * n - 1) := by
  classical
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp : SupportedInClosure S.Ω setup.chartPrime.V u := Dpq.supportedInClosure hu
  have hmem := (chartCoeffMem S setup.chartPrime hu_sm hu_supp).1.2
  have ha_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      chartCoeff setup.chartStar u I J ∈ ClassC (2 * n - 1) := fun I J => (hmem I J).2.1
  -- Step 1: `P_k a_{I,J} ∈ 𝒞` and `η P_k a_{I,J} ∈ 𝒞` vanishes outside `tsupport η ⊆ Φ(V₁)`,
  -- so `v_k ∈ C^∞(Ω̄, Λ^{p,q})` is supported in `V₁` and its chart coefficients in `𝒱₁` equal `η P_k a_{I,J}`.
  have hPk_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) ∈ ClassC (2 * n - 1) :=
    fun I J => Catlin.Cited.dyadic_P_tan_mem_classC setup.dyadicCutoff k (ha_classC I J)
  have hex_wTilde : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∃ wTilde : 𝓢(ChartSpace n, ℂ),
        HasCompactSupport (wTilde : ChartSpace n → ℂ) ∧
        tsupport (wTilde : ChartSpace n → ℂ) ⊆ tsupport setup.η ∧
        IsSchwartzExtOnHalfSpace (setup.localizedChartCoeff k u I J) wTilde :=
    fun I J => Catlin.Cited.real_ccInf_mul_classC_ext setup.smooth_η setup.compactSupport_η
      (hPk_classC I J)
  let wTilde : MultiIdx n p → MultiIdx n q → 𝓢(ChartSpace n, ℂ) :=
    fun I J => (hex_wTilde I J).choose
  have hwTilde_tsupp : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      tsupport (wTilde I J : ChartSpace n → ℂ) ⊆ tsupport setup.η :=
    fun I J => (hex_wTilde I J).choose_spec.2.1
  have hwTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (setup.localizedChartCoeff k u I J) (wTilde I J) :=
    fun I J => (hex_wTilde I J).choose_spec.2.2
  have hloc_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      setup.localizedChartCoeff k u I J ∈ ClassC (2 * n - 1) :=
    fun I J => ⟨wTilde I J, hwTilde_ext I J⟩
  have step1 :
      SmoothOnClosure S.Ω (setup.v k u) ∧
      SupportedInClosure S.Ω setup.V₁ (setup.v k u) ∧
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        chartCoeff setup.chart₁ (setup.v k u) I J = setup.localizedChartCoeff k u I J ∧
        setup.localizedChartCoeff k u I J ∈ ClassC (2 * n - 1) := by
    let K : Set (Cn n) := setup.Φinv '' tsupport setup.η
    have htsupp_sub_W : tsupport setup.η ⊆ setup.Φ '' setup.W :=
      setup.tsupport_η_sub.trans (Set.image_mono setup.V₁_sub_W)
    have hK_comp : IsCompact K :=
      setup.compactSupport_η.image_of_continuousOn
        (setup.chartStar.smooth_Φinv.continuousOn.mono htsupp_sub_W)
    have hK_sub_W : K ⊆ setup.W := by
      rintro _ ⟨y, hy, rfl⟩
      exact setup.chartStar.mapsTo_Φinv (htsupp_sub_W hy)
    let cExt : Cn n → FormFiber n p q := fun z =>
      FormFiber.ofCoeff fun I J => (wTilde I J : ChartSpace n → ℂ) (setup.Φ z)
    let g : PQForm n p q := fun z =>
      if z ∈ setup.W then ofFrameCoeff (fun j => setup.L j z) (cExt z) else 0
    have hg_W : ContDiffOn ℝ ∞ (ofFormFrameCoeff setup.L cExt) setup.W := by
      refine contDiffOn_ofFormFrameCoeff le_rfl setup.chartStar.adapted Set.Subset.rfl ?_
      rw [show ContDiffOn ℝ ∞ cExt setup.W ↔
          ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff cExt IJ.1 IJ.2) setup.W from
        contDiffOn_piLp (𝕜 := ℝ) 2]
      rintro ⟨I, J⟩
      have heq_coeff : PQForm.coeff cExt I J =
          fun z => (wTilde I J : ChartSpace n → ℂ) (setup.Φ z) := by
        funext z
        simp [cExt, PQForm.coeff]
      rw [heq_coeff]
      exact ((wTilde I J).smooth ⊤).comp_contDiffOn setup.chartStar.smooth_Φ
    have hg_cd : ContDiff ℝ ∞ g := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzW : z ∈ setup.W
      · have hev : ofFormFrameCoeff setup.L cExt =ᶠ[nhds z] g := by
          filter_upwards [setup.chartStar.isOpen_W.mem_nhds hzW] with w hw
          simp [g, ofFormFrameCoeff, hw]
        exact (hg_W.contDiffAt (setup.chartStar.isOpen_W.mem_nhds hzW)).congr_of_eventuallyEq
          hev.symm
      · have hzK : z ∈ Kᶜ := fun hmem => hzW (hK_sub_W hmem)
        have hK_open : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
        have hev : (0 : PQForm n p q) =ᶠ[nhds z] g := by
          filter_upwards [hK_open.mem_nhds hzK] with w hw
          by_cases hwW : w ∈ setup.W
          · have hw_not_tsupp : setup.Φ w ∉ tsupport setup.η := by
              intro hmem
              apply hw
              refine ⟨setup.Φ w, hmem, ?_⟩
              exact setup.chartStar.left_inv w hwW
            have hc0 : cExt w = 0 := by
              apply FormFiber.ext
              intro I J
              have hnot : setup.Φ w ∉ tsupport (wTilde I J : ChartSpace n → ℂ) :=
                fun hm => hw_not_tsupp (hwTilde_tsupp I J hm)
              simp [cExt, image_eq_zero_of_notMem_tsupport hnot]
            simp [g, hwW, hc0, ofFrameCoeff_zero]
          · simp [g, hwW]
        exact contDiffAt_const.congr_of_eventuallyEq hev.symm
    have hg_eq : Set.EqOn g (setup.v k u) (closure S.Ω) := by
      intro z hzcl
      by_cases hzW : z ∈ setup.W
      · have hz_half : setup.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
          change (setup.Φ z).2 ≤ 0
          rw [setup.chartStar.last_eq_r z hzW]
          exact (S.mem_closure_iff z).mp hzcl
        have hc_eq : cExt z = FormFiber.ofCoeff
            (fun I J => setup.localizedChartCoeff k u I J (setup.Φ z)) := by
          apply FormFiber.ext
          intro I J
          simp [cExt]
          exact hwTilde_ext I J hz_half
        simp [g, thm22Setup.v, hzW, hc_eq]
      · simp [g, thm22Setup.v, hzW]
    have hv_sm : SmoothOnClosure S.Ω (setup.v k u) :=
      (SmoothOnClosure.of_contDiff S.Ω hg_cd).congr fun z hz => hg_eq hz.2
    have hv_supp : SupportedInClosure S.Ω setup.V₁ (setup.v k u) :=
      setup.supportedInClosure_v_V₁ k u
    have hcoeff_eq : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        chartCoeff setup.chart₁ (setup.v k u) I J = setup.localizedChartCoeff k u I J := by
      intro I J
      funext y
      by_cases hy : y ∈ halfSpaceClosed (2 * n - 1)
      · exact setup.chartCoeff_v_eq_on_halfSpaceClosed k u I J hy
      · have hy2 : ¬ y.2 ≤ 0 := hy
        have hLHS : chartCoeff setup.chart₁ (setup.v k u) I J y = 0 := by
          simp [chartCoeff, hy2]
        have hslice0 : (fun x' : TangentialSpace (2 * n - 1) =>
            chartCoeff setup.chartStar u I J (x', y.2)) = 0 := by
          funext x'
          simp [chartCoeff, hy2]
        have hP0 : setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y = 0 := by
          rw [← Prod.eta y, DyadicCutoff.P_tan_apply, hslice0]
          simp [DyadicCutoff.P_fn, dyadicMultiplierFn, fourierMultiplierFn,
            fourierIntegralRd, fourierInvIntegralRd]
        rw [hLHS]
        simp [thm22Setup.localizedChartCoeff, hP0]
    exact ⟨hv_sm, hv_supp, fun I J => ⟨hcoeff_eq I J, hloc_classC I J⟩⟩
  -- Step 2: If `S.normalIdx ∈ J`, then `a_{I,J}(·, 0) ≡ 0`, hence `(P_k a_{I,J})(·, 0) = 0`
  -- and `η P_k a_{I,J} = 0` at `r = 0`, so `v_k` satisfies the `𝒟`-boundary condition in `𝒱₁`.
  have step2 :
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ setup.chart₁.W ∩ frontier S.Ω,
          formFrameCoeffIJ setup.chart₁.L (setup.v k u) I J z = 0 := by
    have hu_condB :=
      (DpqChar S setup.chartPrime setup.standingPrime hu_sm hu_supp).1.mp hu
    intro I J hmem z hz
    have ha_trace0 : ∀ x : TangentialSpace (2 * n - 1),
        chartCoeff setup.chartStar u I J (x, 0) = 0 := by
      intro x
      by_cases hxW : (x, (0 : ℝ)) ∈ setup.Φ '' setup.W
      · have hwW : setup.Φinv (x, 0) ∈ setup.W := setup.chartStar.mapsTo_Φinv hxW
        have hΦw : setup.Φ (setup.Φinv (x, 0)) = (x, 0) := setup.chartStar.right_inv hxW
        have hrw : S.r (setup.Φinv (x, 0)) = 0 := by
          rw [← setup.chartStar.last_eq_r _ hwW]
          exact congrArg Prod.snd hΦw
        have hwfr : setup.Φinv (x, 0) ∈ frontier S.Ω :=
          (S.isDef.frontier_iff _).mpr hrw
        have hcoeff0 : formFrameCoeffIJ setup.L u I J (setup.Φinv (x, 0)) = 0 :=
          hu_condB I J hmem (setup.Φinv (x, 0)) ⟨hwW, hwfr⟩
        simp [chartCoeff, hxW, hcoeff0]
      · simp [chartCoeff, hxW]
    have hPk_trace0 : ∀ x : TangentialSpace (2 * n - 1),
        setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) (x, 0) = 0 := by
      intro x
      change tangentialMultiplierFn (setup.dyadicCutoff.symbol (2 * n - 1) k)
        (chartCoeff setup.chartStar u I J) (x, 0) = 0
      exact Catlin.Cited.boundaryTrace_tangentialMultiplierFn_eq_zero _ ha_trace0 x
    have hloc_trace0 : ∀ x : TangentialSpace (2 * n - 1),
        setup.localizedChartCoeff k u I J (x, 0) = 0 := by
      intro x
      simp [thm22Setup.localizedChartCoeff, hPk_trace0 x]
    have hzW : z ∈ setup.W := hz.1
    have hz2 : (setup.Φ z).2 = 0 := by
      rw [setup.chartStar.last_eq_r z hzW]
      exact (S.isDef.frontier_iff z).mp hz.2
    have hΦz_pair : setup.Φ z = ((setup.Φ z).1, 0) := Prod.ext rfl hz2
    change formFrameCoeffIJ setup.L (setup.v k u) I J z = 0
    rw [setup.formFrameCoeffIJ_v_on_W k u I J hzW, hΦz_pair]
    exact hloc_trace0 (setup.Φ z).1
  -- Step 3: By Lemma `pde:lem:Dpq-char` applied to `𝒱₁`, `v_k ∈ 𝒟^{p,q}(V₁)`.
  have step3 : setup.v k u ∈ Dpq S setup.V₁ p q :=
    (DpqChar S setup.chart₁ setup.standing₁ step1.1 step1.2.1).1.mpr step2
  exact ⟨step3, step1.2.2⟩

end Catlin.C87

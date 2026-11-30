import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5a.SmoothUpToBoundary
import Catlin.C83.W9a.Subelliptic
import Catlin.Cited.W9Seeley
import Catlin.Cited.SmoothUrysohn

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin

namespace Catlin.C83.W9

private noncomputable def extChartPush {n : ℕ} {S87 : C87.Setting n} {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  open Classical in if y ∈ chart.Φ '' chart.W then f (chart.Φinv y) else 0

private lemma extChartPush_eq_of_mem {n : ℕ} {S87 : C87.Setting n} {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ) {y : C87.ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) :
    extChartPush chart f y = f (chart.Φinv y) := by
  dsimp only [extChartPush]
  split_ifs
  rfl

private lemma extChartPush_eq_zero_of_notMem {n : ℕ} {S87 : C87.Setting n} {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ) {y : C87.ChartSpace n}
    (hy : y ∉ chart.Φ '' chart.W) :
    extChartPush chart f y = 0 := by
  dsimp only [extChartPush]
  split_ifs
  rfl

private lemma smoothOnClosureW9_exists_derivs {n : ℕ} (S87 : C87.Setting n) {f : Cn n → ℂ}
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (j : ℕ) :
    ∃ Dj : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cn n) ℂ,
      ContinuousOn Dj (closure S87.Ω) ∧
      ∀ z ∈ S87.Ω, Dj z = iteratedFDeriv ℝ j f z := by
  cases j with
  | zero =>
    refine ⟨fun z => (continuousMultilinearCurryFin0 ℝ (Cn n) ℂ).symm (f z), ?_, ?_⟩
    · exact (continuousMultilinearCurryFin0 ℝ (Cn n) ℂ).symm.continuous.comp_continuousOn
        hf_smooth.continuousOn
    · intro z _
      rfl
  | succ j' =>
    obtain ⟨Dj, hDj_cont, hDj_eq⟩ := (hf_smooth (j' + 1)).2.2 (j' + 1) (by omega) le_rfl
    refine ⟨Dj, ?_, fun z hz => hDj_eq z ⟨Set.mem_univ z, hz⟩⟩
    simpa [Set.univ_inter] using hDj_cont

private noncomputable def smoothExtSeries {n : ℕ} (S87 : C87.Setting n) {f : Cn n → ℂ}
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (z : Cn n) :
    FormalMultilinearSeries ℝ (Cn n) ℂ :=
  fun j => (smoothOnClosureW9_exists_derivs S87 hf_smooth j).choose z

private lemma smoothExtSeries_continuousOn {n : ℕ} (S87 : C87.Setting n) {f : Cn n → ℂ}
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (j : ℕ) :
    ContinuousOn (fun z => smoothExtSeries S87 hf_smooth z j) (closure S87.Ω) :=
  (smoothOnClosureW9_exists_derivs S87 hf_smooth j).choose_spec.1

private lemma smoothExtSeries_eq {n : ℕ} (S87 : C87.Setting n) {f : Cn n → ℂ}
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (j : ℕ) {z : Cn n} (hz : z ∈ S87.Ω) :
    smoothExtSeries S87 hf_smooth z j = ftaylorSeries ℝ f z j :=
  (smoothOnClosureW9_exists_derivs S87 hf_smooth j).choose_spec.2 z hz

private noncomputable def chartPushDeriv {n : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ)
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (m : ℕ) (y : C87.ChartSpace n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) ℂ :=
  (smoothExtSeries S87 hf_smooth (chart.Φinv y)).taylorComp (ftaylorSeries ℝ chart.Φinv y) m

private lemma chartPushDeriv_continuousOn {n : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ)
    (hf_smooth : SmoothOnClosureW9 S87.Ω f) (m : ℕ) :
    ContinuousOn (chartPushDeriv S87 chart f hf_smooth m)
      ({y : C87.ChartSpace n | y.2 ≤ 0} ∩ chart.Φ '' chart.W) := by
  have hMaps_cl : Set.MapsTo chart.Φinv ({y : C87.ChartSpace n | y.2 ≤ 0} ∩ chart.Φ '' chart.W)
      (closure S87.Ω) := by
    intro y hy
    have hr : S87.r (chart.Φinv y) ≤ 0 := by
      rw [chart.r_Φinv hy.2]
      exact hy.1
    exact (S87.mem_closure_iff (chart.Φinv y)).mpr hr
  change ContinuousOn
    (fun y => ∑ c : OrderedFinpartition m,
      (smoothExtSeries S87 hf_smooth (chart.Φinv y)).compAlongOrderedFinpartition
        (ftaylorSeries ℝ chart.Φinv y) c)
    ({y : C87.ChartSpace n | y.2 ≤ 0} ∩ chart.Φ '' chart.W)
  refine continuousOn_finsetSum Finset.univ fun c _ => ?_
  let B := c.compAlongOrderedFinpartitionL ℝ (C87.ChartSpace n) (Cn n) ℂ
  change ContinuousOn
    ((fun p : ((Cn n) [×c.length]→L[ℝ] ℂ) ×
        (∀ i : Fin c.length, (C87.ChartSpace n) [×c.partSize i]→L[ℝ] Cn n) => B p.1 p.2) ∘
      fun y => (smoothExtSeries S87 hf_smooth (chart.Φinv y) c.length,
        fun i => ftaylorSeries ℝ chart.Φinv y (c.partSize i)))
    ({y : C87.ChartSpace n | y.2 ≤ 0} ∩ chart.Φ '' chart.W)
  refine B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
  · exact (smoothExtSeries_continuousOn S87 hf_smooth c.length).comp
      (chart.smooth_Φinv.continuousOn.mono Set.inter_subset_right) hMaps_cl
  · refine continuousOn_pi.2 fun i => ?_
    exact (ContinuousOn.continuousOn_iteratedFDeriv chart.smooth_Φinv chart.isOpen_image
      (WithTop.coe_le_coe.mpr le_top)).mono Set.inter_subset_right

/-- [c83:aux:W9-smooth-extension] Any function `f` on `Ω̄` smooth in `Ω` whose interior partial derivatives all extend continuously to `Ω̄` and which vanishes outside a compact subset of `V ∩ Ω̄` in an admissible boundary chart extends to `G ∈ C^∞(ℂⁿ)` agreeing with `f` on `Ω̄`. -/
theorem smoothExtension {n : ℕ} (S87 : C87.Setting n) {z₀ : Cn n}
    (chart : C87.BoundaryChart S87 z₀) (f : Cn n → ℂ)
    (hf_smooth : SmoothOnClosureW9 S87.Ω f)
    (hf_supp : VanishesOutsideCompactInClosure S87.Ω chart.V f) :
    (∃ G : Cn n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G f (closure S87.Ω)) ∧
      C87.SmoothOnClosure S87.Ω f := by
  classical
  obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hf_supp
  let H₀ : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | y.2 < 0}
  let H₁ : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | y.2 ≤ 0}
  let U_W : Set (C87.ChartSpace n) := chart.Φ '' chart.W
  let K' : Set (C87.ChartSpace n) := chart.Φ '' K
  let F : C87.ChartSpace n → ℂ := extChartPush chart f
  have hH₀_open : IsOpen H₀ := isOpen_lt continuous_snd continuous_const
  have hK_sub_W : K ⊆ chart.W := hK_sub.trans (Set.inter_subset_left.trans chart.V_sub_W)
  have hK'_comp : IsCompact K' :=
    hK_comp.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono hK_sub_W)
  have hK'_closed : IsClosed K' := hK'_comp.isClosed
  have hK'_sub_UW : K' ⊆ U_W := Set.image_mono hK_sub_W
  have hMaps_cl : Set.MapsTo chart.Φinv (H₁ ∩ U_W) (closure S87.Ω) := by
    intro y hy
    have hr : S87.r (chart.Φinv y) ≤ 0 := by
      rw [chart.r_Φinv hy.2]
      exact hy.1
    exact (S87.mem_closure_iff (chart.Φinv y)).mpr hr
  have hMaps_int : Set.MapsTo chart.Φinv (H₀ ∩ U_W) S87.Ω := by
    intro y hy
    have hr : S87.r (chart.Φinv y) < 0 := by
      rw [chart.r_Φinv hy.2]
      exact hy.1
    exact (S87.isDef.mem_iff (chart.Φinv y)).mpr hr
  -- Step 1: `F = f ∘ Φ⁻¹` on `Φ(W) ∩ H₁` and `F = 0` on `H₁ \ Φ(K)`.
  have step1 : (∀ y ∈ U_W, F y = f (chart.Φinv y)) ∧
      (∀ y ∈ H₁, y ∉ K' → F y = 0) := by
    refine ⟨fun y hy => extChartPush_eq_of_mem chart f hy, fun y hyH₁ hyK' => ?_⟩
    by_cases hyW : y ∈ U_W
    · rw [show F y = f (chart.Φinv y) from extChartPush_eq_of_mem chart f hyW]
      have hzcl : chart.Φinv y ∈ closure S87.Ω := hMaps_cl ⟨hyH₁, hyW⟩
      have hznotK : chart.Φinv y ∉ K := by
        intro hzK
        apply hyK'
        exact ⟨chart.Φinv y, hzK, chart.right_inv hyW⟩
      exact hK_van (chart.Φinv y) hzcl hznotK
    · exact extChartPush_eq_zero_of_notMem chart f hyW
  -- Step 2: `F` is `C^∞` on `H₀`.
  have step2 : ContDiffOn ℝ ∞ F H₀ := by
    have h1 : ContDiffOn ℝ ∞ F (H₀ ∩ U_W) := by
      have hfΩ : ContDiffOn ℝ ∞ f S87.Ω := by
        simpa [Set.univ_inter] using hf_smooth.contDiffOn_inter
      have hcomp : ContDiffOn ℝ ∞ (f ∘ chart.Φinv) (H₀ ∩ U_W) :=
        hfΩ.comp (chart.smooth_Φinv.mono Set.inter_subset_right) hMaps_int
      exact hcomp.congr fun y hy => step1.1 y hy.2
    have h2 : ContDiffOn ℝ ∞ F (H₀ ∩ K'ᶜ) := by
      refine (contDiffOn_const (c := (0 : ℂ))).congr fun y hy => ?_
      exact step1.2 y (show y.2 ≤ 0 from le_of_lt hy.1) hy.2
    have hcov : H₀ = (H₀ ∩ U_W) ∪ (H₀ ∩ K'ᶜ) := by
      ext y
      constructor
      · intro hy
        by_cases hyK' : y ∈ K'
        · exact Or.inl ⟨hy, hK'_sub_UW hyK'⟩
        · exact Or.inr ⟨hy, hyK'⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    rw [hcov]
    exact h1.union_of_isOpen h2 (hH₀_open.inter chart.isOpen_image)
      (hH₀_open.inter hK'_closed.isOpen_compl)
  -- Step 3: `F` and every partial derivative of `F|_{H₀}` extend continuously to `H₁`.
  have hF_cont : ContinuousOn F H₁ := by
    intro y hyH₁
    have hfcl : ContinuousOn f (closure S87.Ω) := hf_smooth.continuousOn
    by_cases hyW : y ∈ U_W
    · have hcomp : ContinuousOn (f ∘ chart.Φinv) (H₁ ∩ U_W) :=
        hfcl.comp (chart.smooth_Φinv.continuousOn.mono Set.inter_subset_right) hMaps_cl
      have hcwa : ContinuousWithinAt (f ∘ chart.Φinv) H₁ y :=
        (continuousWithinAt_inter (chart.isOpen_image.mem_nhds hyW)).mp
          (hcomp.continuousWithinAt ⟨hyH₁, hyW⟩)
      have hev : F =ᶠ[𝓝[H₁] y] (f ∘ chart.Φinv) := by
        filter_upwards [inter_mem_nhdsWithin H₁ (chart.isOpen_image.mem_nhds hyW)] with w hw
        exact step1.1 w hw.2
      exact hcwa.congr_of_eventuallyEq hev (step1.1 y hyW)
    · have hyK' : y ∉ K' := fun h => hyW (hK'_sub_UW h)
      have hev : F =ᶠ[𝓝[H₁] y] fun _ => (0 : ℂ) := by
        filter_upwards [inter_mem_nhdsWithin H₁ (hK'_closed.isOpen_compl.mem_nhds hyK')] with w hw
        exact step1.2 w hw.1 hw.2
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (step1.2 y hyH₁ hyK')
  have step3 : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : C87.ChartSpace n →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) ℂ,
        ContinuousOn Dm H₁ ∧
        ∀ y : C87.ChartSpace n, y.2 < 0 → Dm y = iteratedFDeriv ℝ m F y := by
    intro m hm1
    let Dm₁ := chartPushDeriv S87 chart f hf_smooth m
    have hDm₁_cont : ContinuousOn Dm₁ (H₁ ∩ U_W) :=
      chartPushDeriv_continuousOn S87 chart f hf_smooth m
    have hDm₁_eq : ∀ y ∈ H₀ ∩ U_W, Dm₁ y = iteratedFDeriv ℝ m F y := by
      intro y hy
      have hΦinv_at : ContDiffAt ℝ ∞ chart.Φinv y :=
        chart.smooth_Φinv.contDiffAt (chart.isOpen_image.mem_nhds hy.2)
      have hzΩ : chart.Φinv y ∈ S87.Ω := hMaps_int hy
      have hfΩ : ContDiffOn ℝ ∞ f S87.Ω := by
        simpa [Set.univ_inter] using hf_smooth.contDiffOn_inter
      have hf_at : ContDiffAt ℝ ∞ f (chart.Φinv y) :=
        hfΩ.contDiffAt (S87.isOpen_Ω.mem_nhds hzΩ)
      have hcomp := iteratedFDeriv_comp (i := m) hf_at hΦinv_at (WithTop.coe_le_coe.mpr le_top)
      have hq_fun : smoothExtSeries S87 hf_smooth (chart.Φinv y) = ftaylorSeries ℝ f (chart.Φinv y) :=
        funext fun j => smoothExtSeries_eq S87 hf_smooth j hzΩ
      have hF_ev : F =ᶠ[𝓝 y] (f ∘ chart.Φinv) := by
        filter_upwards [chart.isOpen_image.mem_nhds hy.2] with w hw
        exact step1.1 w hw
      rw [(hF_ev.iteratedFDeriv ℝ m).eq_of_nhds, hcomp]
      change (smoothExtSeries S87 hf_smooth (chart.Φinv y)).taylorComp (ftaylorSeries ℝ chart.Φinv y) m = _
      rw [hq_fun]
    have hDm₁_zero : ∀ w ∈ H₁ ∩ U_W, w ∉ K' → Dm₁ w = 0 := by
      intro w hw hwK'
      have hU_open : IsOpen (U_W \ K') := chart.isOpen_image.sdiff hK'_closed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w ⟨hw.2, hwK'⟩
      let γ : ℝ → C87.ChartSpace n := fun t => (w.1, w.2 - t)
      have hγ_cont : Continuous γ :=
        continuous_const.prodMk (continuous_const.sub continuous_id)
      have hγ_mem : ∀ t ∈ Set.Ioo (0 : ℝ) δ, γ t ∈ U_W \ K' ∧ γ t ∈ H₀ := by
        intro t ht
        have hdist : dist (γ t) w < δ := by
          rw [Prod.dist_eq]
          simp only [γ, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos ht.1]
          exact max_lt hδ ht.2
        have hw2 : w.2 ≤ 0 := hw.1
        refine ⟨hball hdist, ?_⟩
        change w.2 - t < 0
        linarith [hw2, ht.1]
      have hγ_tend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[H₁ ∩ U_W] w) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hγ0 : γ 0 = w := by ext <;> simp [γ]
          have hγ_nhds : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 w) := by
            simpa [hγ0] using hγ_cont.continuousAt (x := (0 : ℝ)) |>.tendsto
          exact hγ_nhds.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          obtain ⟨htU, htH₀⟩ := hγ_mem t ht
          exact ⟨show (γ t).2 ≤ 0 from le_of_lt htH₀, htU.1⟩
      have hDm₁_tend : Filter.Tendsto (Dm₁ ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (Dm₁ w)) :=
        ((hDm₁_cont w hw).tendsto).comp hγ_tend
      have hDm₁_ev0 : (Dm₁ ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        obtain ⟨htU, htH₀⟩ := hγ_mem t ht
        rw [Function.comp_apply, hDm₁_eq (γ t) ⟨htH₀, htU.1⟩]
        have hF_ev0 : F =ᶠ[𝓝 (γ t)] (0 : C87.ChartSpace n → ℂ) := by
          filter_upwards [(hH₀_open.sdiff hK'_closed).mem_nhds ⟨htH₀, htU.2⟩] with u hu
          exact step1.2 u (show u.2 ≤ 0 from le_of_lt hu.1) hu.2
        rw [(hF_ev0.iteratedFDeriv ℝ m).eq_of_nhds]
        have h0 : (0 : C87.ChartSpace n → ℂ) = fun _ => 0 := rfl
        rw [h0]
        exact congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : ℂ)) (γ t)
      have h0_tend : Filter.Tendsto (Dm₁ ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' hDm₁_ev0.symm
      exact tendsto_nhds_unique hDm₁_tend h0_tend
    let Dm : C87.ChartSpace n →
        ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) ℂ :=
      fun y => if y ∈ U_W then Dm₁ y else 0
    refine ⟨Dm, ?_, ?_⟩
    · intro y hyH₁
      by_cases hyW : y ∈ U_W
      · have hcwa : ContinuousWithinAt Dm₁ H₁ y :=
          (continuousWithinAt_inter (chart.isOpen_image.mem_nhds hyW)).mp
            (hDm₁_cont.continuousWithinAt ⟨hyH₁, hyW⟩)
        have hev : Dm =ᶠ[𝓝[H₁] y] Dm₁ := by
          filter_upwards [inter_mem_nhdsWithin H₁ (chart.isOpen_image.mem_nhds hyW)] with w hw
          have hwW : w ∈ U_W := hw.2
          change (if w ∈ U_W then Dm₁ w else 0) = Dm₁ w
          split_ifs
          rfl
        have hself : Dm y = Dm₁ y := by
          change (if y ∈ U_W then Dm₁ y else 0) = Dm₁ y
          split_ifs
          rfl
        exact hcwa.congr_of_eventuallyEq hev hself
      · have hyK' : y ∉ K' := fun h => hyW (hK'_sub_UW h)
        have hDm_zero : ∀ w ∈ H₁ ∩ K'ᶜ, Dm w = 0 := by
          intro w hw
          change (if w ∈ U_W then Dm₁ w else 0) = 0
          split_ifs with hwW
          · exact hDm₁_zero w ⟨hw.1, hwW⟩ hw.2
          · rfl
        have hev : Dm =ᶠ[𝓝[H₁] y] fun _ => 0 := by
          filter_upwards [inter_mem_nhdsWithin H₁ (hK'_closed.isOpen_compl.mem_nhds hyK')] with w hw
          exact hDm_zero w hw
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (hDm_zero y ⟨hyH₁, hyK'⟩)
    · intro y hyH₀
      by_cases hyW : y ∈ U_W
      · change (if y ∈ U_W then Dm₁ y else 0) = iteratedFDeriv ℝ m F y
        split_ifs
        exact hDm₁_eq y ⟨hyH₀, hyW⟩
      · have hyK' : y ∉ K' := fun h => hyW (hK'_sub_UW h)
        change (if y ∈ U_W then Dm₁ y else 0) = iteratedFDeriv ℝ m F y
        split_ifs
        have hF_ev0 : F =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℂ) := by
          filter_upwards [(hH₀_open.sdiff hK'_closed).mem_nhds ⟨hyH₀, hyK'⟩] with w hw
          exact step1.2 w (show w.2 ≤ 0 from le_of_lt hw.1) hw.2
        rw [(hF_ev0.iteratedFDeriv ℝ m).eq_of_nhds]
        have h0 : (0 : C87.ChartSpace n → ℂ) = fun _ => 0 := rfl
        rw [h0]
        exact (congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : ℂ)) y).symm
  -- Step 4: Apply half-space Seeley extension to obtain `F̃ ∈ C^∞(ℝ^{2n})` agreeing with `F` on `H₁`.
  have step4 : ∃ Ftilde : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ Ftilde ∧ Set.EqOn Ftilde F H₁ :=
    Catlin.Cited.w9Seeley (2 * n - 1) step2 hF_cont step3
  obtain ⟨Ftilde, hFtilde_cd, hFtilde_eq⟩ := step4
  -- Step 5: Cut off with `χ ∈ C_c^∞(Φ(W))` equal to `1` near `Φ(K)` and define `G` globally.
  have step5_chi : ∃ χ : C87.ChartSpace n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U_W ∧
      ∃ V' : Set (C87.ChartSpace n), IsOpen V' ∧ K' ⊆ V' ∧ ∀ y ∈ V', χ y = 1 := by
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, V', hV'_open, hK'_V', hχ_one⟩ :=
      Catlin.Cited.smoothUrysohn_chartSpace hK'_comp chart.isOpen_image hK'_sub_UW
    exact ⟨χ, hχ_cd, hχ_cs, hχ_ts, V', hV'_open, hK'_V', hχ_one⟩
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, V', _, hK'_V', hχ_one⟩ := step5_chi
  let K_cn : Set (Cn n) := chart.Φinv '' tsupport χ
  let G : Cn n → ℂ := fun z =>
    if z ∈ chart.W then (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z) else 0
  have step5 : ContDiff ℝ ∞ G := by
    have hK_cn_comp : IsCompact K_cn :=
      hχ_cs.isCompact.image_of_continuousOn (chart.smooth_Φinv.continuousOn.mono hχ_ts)
    have hK_cn_sub_W : K_cn ⊆ chart.W := by
      rintro z ⟨y, hy, rfl⟩
      exact chart.mapsTo_Φinv (hχ_ts hy)
    have hcov : chart.W ∪ K_cnᶜ = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hz : z ∈ K_cn
      · exact Or.inl (hK_cn_sub_W hz)
      · exact Or.inr hz
    have hG_W : ContDiffOn ℝ ∞ G chart.W := by
      have hχ_c : ContDiff ℝ ∞ (fun y : C87.ChartSpace n => (χ y : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hχ_cd
      have hprod : ContDiffOn ℝ ∞ (fun z => (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z)) chart.W :=
        (hχ_c.comp_contDiffOn chart.smooth_Φ).mul (hFtilde_cd.comp_contDiffOn chart.smooth_Φ)
      refine hprod.congr fun z hz => ?_
      change (if z ∈ chart.W then (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z) else 0) = _
      split_ifs
      rfl
    have hG_compl : ContDiffOn ℝ ∞ G K_cnᶜ := by
      refine (contDiffOn_const (c := (0 : ℂ))).congr fun z hz => ?_
      change (if z ∈ chart.W then (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z) else 0) = 0
      split_ifs with hzW
      · have hnot : chart.Φ z ∉ tsupport χ := by
          intro hmem
          apply hz
          exact ⟨chart.Φ z, hmem, chart.left_inv z hzW⟩
        have hχ0 : χ (chart.Φ z) = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [hχ0]
      · rfl
    exact contDiff_of_contDiffOn_union_of_isOpen hG_W hG_compl hcov
      chart.isOpen_W hK_cn_comp.isClosed.isOpen_compl
  -- Step 6: `G = f` on `closure Ω`, hence `f ∈ C^∞(Ω̄)`.
  have step6 : Set.EqOn G f (closure S87.Ω) := by
    intro z hzcl
    by_cases hzW : z ∈ chart.W
    · have hyW : chart.Φ z ∈ U_W := ⟨z, hzW, rfl⟩
      have hyH₁ : chart.Φ z ∈ H₁ := by
        change (chart.Φ z).2 ≤ 0
        rw [chart.last_eq_r z hzW]
        exact (S87.mem_closure_iff z).mp hzcl
      have hFt : Ftilde (chart.Φ z) = f z := by
        rw [hFtilde_eq hyH₁, step1.1 (chart.Φ z) hyW, chart.left_inv z hzW]
      change (if z ∈ chart.W then (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z) else 0) = f z
      split_ifs
      rw [hFt]
      by_cases hzK : z ∈ K
      · have hχ1 : χ (chart.Φ z) = 1 := hχ_one (chart.Φ z) (hK'_V' ⟨z, hzK, rfl⟩)
        simp [hχ1]
      · rw [hK_van z hzcl hzK, mul_zero]
    · have hznotK : z ∉ K := fun hzK => hzW (hK_sub_W hzK)
      change (if z ∈ chart.W then (χ (chart.Φ z) : ℂ) * Ftilde (chart.Φ z) else 0) = f z
      split_ifs
      exact (hK_van z hzcl hznotK).symm
  refine ⟨⟨G, step5, step6⟩, ?_⟩
  exact (C87.SmoothOnClosure.of_contDiff S87.Ω step5).congr fun z hz => step6 hz.2

end Catlin.C83.W9

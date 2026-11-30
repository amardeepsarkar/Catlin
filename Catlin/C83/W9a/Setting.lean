import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.DbarNeumann
import Catlin.C87.W5a.ChartIdentify

/-!
# Catlin.C83.W9a.Setting

Standing domain, local defining function, Levi pseudoconvexity, Hermitian metric, `(p,q)`-forms,
`L²` spaces, `∂̄` / `∂̄*_g` / `ϑ_g` operators, quadratic forms `Q` and `Q₁`, and boundary
smoothness conventions for Chapters W9a–W9c (Convention 19.3, blueprint `c83:aux:W9-setting`).

## Main declarations

* `Catlin.C83.W9.Setting n` (`[c83:aux:W9-setting]`): bundles `1 ≤ n`, bounded open `Ω ⊂ ℂⁿ`
  with `C^∞` boundary (`CConvexGromov.HasSmoothBoundary Ω`) and `Ω ⊆ B_D(0)` (`D > 0`), boundary
  point `z₀ ∈ frontier Ω`, local defining function `r ∈ C^∞(V_r; ℝ)` (`IsDefiningOn Ω V_r r`,
  `z₀ ∈ V_r`), Levi pseudoconvexity (`IsLeviPseudoconvex Ω`), and smooth
  positive-definite Hermitian metric matrix `G` on an open `Nhd ⊇ closure Ω`.
* Volume density `Setting.kappa z = 2^n * det G(z)` and measure `Setting.dVg`, matching
  `dV_g = i^n ω_1 ∧ ω̄_1 ∧ ⋯ ∧ ω_n ∧ ω̄_n = 2^n det G dλ` (`c83:aux:W9-setting` (4) and
  `c83:aux:W9-def-equiv` Step 5, so `‖u‖_{g, W9}² = 2^n ‖u‖_{g, W5}²`).
* Metric and Euclidean `L²` inner products and norms (`Setting.l2Inner`, `Setting.l2NormSq`,
  `Setting.l2Norm`, `Setting.euclidL2Inner`, `Setting.euclidL2NormSq`, `Setting.euclidL2Norm`,
  `MemL2Form`), `ℂ`-linear in the first slot (`c83:aux:W9-setting` (5)).
* Boundary-limit derivatives `fderivLim`, `dzLim`, `dzbarLim`, classical `Setting.dbar` and
  explicit local differential formal adjoint `Setting.vartheta` (`ϑ_g`), maximal distributional
  `IsWeakDbar` / `DomDbar` / `Setting.weakDbar`, Hilbert-space adjoint `IsDbarStar` /
  `DomDbarStar` / `Setting.dbarStar` (`∂̄*_g`), and quadratic forms `Setting.Q` and `Setting.Q1`
  on `Dom(∂̄) ∩ Dom(∂̄*_g)` (`c83:aux:W9-setting` (6)–(7)).
* Interior-derivative-extension smoothness `CkUpToBoundaryW9`, `SmoothUpToBoundaryW9`,
  `SmoothOnClosureW9`, and half-space counterparts `CkOnHalfSpaceW9`, `SmoothOnHalfSpaceW9`
  (`c83:aux:W9-setting` (10)), with proved compatibility with `C87.SmoothUpToBoundary`.
* Bridge `Setting.ofC87` converting a `C87.Setting n` into `W9.Setting n` with proved `2^n`
  scaling of `kappa`, `dVg`, `l2Inner`, and `l2NormSq`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal Topology

namespace Catlin.C83.W9

/-! ## 1. Standing setting (`c83:aux:W9-setting`) and local defining API -/

/-- Fixed bidegree validity `0 ≤ p ≤ n` and `1 ≤ q ≤ n` (`c83:aux:W9-setting` (9)). -/
def ValidBidegree (n p q : ℕ) : Prop :=
  p ≤ n ∧ 1 ≤ q ∧ q ≤ n

/-- [c83:aux:W9-setting] Standing domain, local defining function at `z₀ ∈ bΩ`, Levi
pseudoconvexity, and smooth Hermitian metric for Chapters W9a–W9c (Convention 19.3). -/
structure Setting (n : ℕ) where
  /-- Dimension `n ≥ 1` (`c83:aux:W9-setting` (1)). -/
  hn : 1 ≤ n
  /-- Open domain `Ω ⊂ ℂⁿ` (`c83:aux:W9-setting` (1)). -/
  Ω : Set (Cn n)
  isOpen_Ω : IsOpen Ω
  /-- `Ω` has `C^∞` boundary (`c83:aux:W9-setting` (1)). -/
  hasSmoothBoundary_Ω : CConvexGromov.HasSmoothBoundary Ω
  /-- Radius `D > 0` with `Ω ⊆ B_D(0)` (`c83:aux:W9-setting` (1)). -/
  D : ℝ
  D_pos : 0 < D
  Ω_sub_ball : Ω ⊆ Metric.ball 0 D
  /-- Reference boundary point `z₀ ∈ bΩ` (`c83:aux:W9-setting` (2)). -/
  z₀ : Cn n
  hz₀ : z₀ ∈ frontier Ω
  /-- Open neighbourhood `V_r ∋ z₀` carrying the local defining function `r`
  (`c83:aux:W9-setting` (2)). -/
  Vr : Set (Cn n)
  z₀_mem_Vr : z₀ ∈ Vr
  /-- Local defining function `r ∈ C^∞(V_r; ℝ)` with `Ω ∩ V_r = {r < 0}` and `dr ≠ 0` on `V_r`
  (`c83:aux:W9-setting` (2)). -/
  r : Cn n → ℝ
  isDefining_r : IsDefiningOn Ω Vr r
  /-- Levi pseudoconvexity of `Ω` at every boundary point (`c83:aux:W9-setting` (3)). -/
  pseudoconvex_Ω : IsLeviPseudoconvex Ω
  /-- Open neighbourhood `Nhd ⊇ closure Ω` carrying the smooth Hermitian metric `g`
  (`c83:aux:W9-setting` (4)). -/
  Nhd : Set (Cn n)
  isOpen_Nhd : IsOpen Nhd
  closure_sub_Nhd : closure Ω ⊆ Nhd
  /-- Hermitian positive-definite metric matrix `G(z) = (g_z(∂_j, ∂_k))_{j,k}` on `T^{1,0}_z`
  (`c83:aux:W9-setting` (4)). -/
  G : Cn n → Matrix (Fin n) (Fin n) ℂ
  smooth_G : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd
  posDef_G : ∀ z ∈ Nhd, (G z).PosDef

section DefiningHelpers

variable {n : ℕ}

/-- Every domain admitting a global smooth defining function (`IsDefiningFunction Ω r`) has
`C^∞` boundary (`CConvexGromov.HasSmoothBoundary Ω`). -/
theorem hasSmoothBoundary_of_isDefiningFunction {Ω : Set (Cn n)} {r : Cn n → ℝ}
    (h : IsDefiningFunction Ω r) : CConvexGromov.HasSmoothBoundary Ω := by
  intro p hp
  exact ⟨r, Set.univ, Filter.univ_mem, h.smooth.contDiffOn,
    fun x _ => h.mem_iff x, h.fderiv_ne p hp⟩

/-- On an open domain `Ω`, a local defining function `r` on `Vr` (`IsDefiningOn Ω Vr r`) satisfies
`z ∈ frontier Ω ↔ r z = 0` for every `z ∈ Vr`. -/
theorem isDefiningOn_mem_frontier_iff {Ω Vr : Set (Cn n)} {r : Cn n → ℝ}
    (hΩ : IsOpen Ω) (hr : IsDefiningOn Ω Vr r) {z : Cn n} (hz : z ∈ Vr) :
    z ∈ frontier Ω ↔ r z = 0 := by
  rw [frontier, Set.mem_sdiff, hΩ.interior_eq]
  constructor
  · rintro ⟨hzcl, hnot⟩
    have hnot_lt : ¬ r z < 0 := fun hlt => hnot ((hr.mem_iff z hz).mpr hlt)
    have hle : r z ≤ 0 := by
      by_contra hnot_le
      have hgt : 0 < r z := lt_of_not_ge hnot_le
      have hcont : ContinuousAt r z :=
        (hr.smooth.continuousOn).continuousAt (hr.isOpen.mem_nhds hz)
      have hev : Vr ∩ {w | 0 < r w} ∈ 𝓝 z :=
        Filter.inter_mem (hr.isOpen.mem_nhds hz) (hcont.eventually (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hev
      obtain ⟨w, hwU, hwΩ⟩ := mem_closure_iff.mp hzcl U hUopen hzU
      obtain ⟨hwVr, hrw_pos⟩ := hUsub hwU
      exact lt_asymm hrw_pos ((hr.mem_iff w hwVr).mp hwΩ)
    exact le_antisymm hle (not_lt.mp hnot_lt)
  · intro hrz
    refine ⟨?_, fun hzΩ => (lt_irrefl (0 : ℝ)) (hrz ▸ (hr.mem_iff z hz).mp hzΩ)⟩
    have hdr_ne : fderiv ℝ r z ≠ 0 := hr.dr_ne z hz
    have hex_v : ∃ v : Cn n, fderiv ℝ r z v < 0 := by
      have hex_ne : ∃ w : Cn n, fderiv ℝ r z w ≠ 0 := by
        by_contra hall
        exact hdr_ne (ContinuousLinearMap.ext fun w => not_ne_iff.mp fun hne => hall ⟨w, hne⟩)
      obtain ⟨w, hw⟩ := hex_ne
      rcases lt_trichotomy (fderiv ℝ r z w) 0 with hlt | heq | hgt
      · exact ⟨w, hlt⟩
      · exact False.elim (hw heq)
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    obtain ⟨v, hv_lt⟩ := hex_v
    have hdiff : DifferentiableAt ℝ r z :=
      (hr.smooth.differentiableOn (by simp)).differentiableAt (hr.isOpen.mem_nhds hz)
    let γ : ℝ → Cn n := fun t => z + t • v
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = z := by simp [γ]
    have hderiv : HasDerivAt (r ∘ γ) (fderiv ℝ r z v) 0 := by
      have h1 : HasDerivAt γ v 0 := by
        simpa [γ, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
      have hf0 : HasFDerivAt r (fderiv ℝ r z) (γ 0) := by
        rw [hγ0]
        exact hdiff.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 h1
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (r ∘ γ) 0 t < 0 := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ne_of_gt ht))
      exact ht.eventually (isOpen_Iio.mem_nhds hv_lt)
    have hVr_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ Vr := by
      have ht : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 z) := hγ0 ▸ hγ_cont.continuousAt.tendsto
      exact (ht.eventually (hr.isOpen.mem_nhds hz)).filter_mono nhdsWithin_le_nhds
    rw [mem_closure_iff]
    intro W hW hzW
    have hW_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ W := by
      have ht : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 z) := hγ0 ▸ hγ_cont.continuousAt.tendsto
      exact (ht.eventually (hW.mem_nhds hzW)).filter_mono nhdsWithin_le_nhds
    have hcomb := hslope.and (hVr_ev.and (hW_ev.and self_mem_nhdsWithin))
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t, hsl, htVr, htW, ht_pos⟩ := hcomb.exists
    refine ⟨γ t, htW, (hr.mem_iff (γ t) htVr).mpr ?_⟩
    have ht_pos' : (0 : ℝ) < t := ht_pos
    simp only [slope_def_field, Function.comp_apply, hγ0, hrz, sub_zero,
      div_lt_iff₀ ht_pos'] at hsl
    simpa using hsl

/-- On an open domain `Ω`, `z ∈ closure Ω ↔ r z ≤ 0` for every `z ∈ Vr`. -/
theorem isDefiningOn_mem_closure_iff {Ω Vr : Set (Cn n)} {r : Cn n → ℝ}
    (hΩ : IsOpen Ω) (hr : IsDefiningOn Ω Vr r) {z : Cn n} (hz : z ∈ Vr) :
    z ∈ closure Ω ↔ r z ≤ 0 := by
  rw [closure_eq_interior_union_frontier, hΩ.interior_eq, Set.mem_union,
    hr.mem_iff z hz, isDefiningOn_mem_frontier_iff hΩ hr hz, le_iff_lt_or_eq]

end DefiningHelpers

/-! ## 2. Metric, volume form (`κ = 2^n det G`), and `L²` / Euclidean norms -/

section ExteriorSharpFlat

variable {n p q : ℕ}

/-- Metric raising map `♯_g : Λ^{p,q}_z → Λ^{p,q}_z` such that
`fiberMetricInner G f h = orthoInner f (metricSharp G h)`. -/
noncomputable def metricSharp (G : Matrix (Fin n) (Fin n) ℂ) (h : FormFiber n p q) :
    FormFiber n p q :=
  C87.exteriorMap (G⁻¹).transpose (G⁻¹) h

/-- Metric lowering map `♭_g : Λ^{p,q}_z → Λ^{p,q}_z`, inverse to `metricSharp G` when `IsUnit G`. -/
noncomputable def metricFlat (G : Matrix (Fin n) (Fin n) ℂ) (c : FormFiber n p q) :
    FormFiber n p q :=
  C87.exteriorMap G.transpose G c

theorem fiberMetricInner_eq_orthoInner_metricSharp {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h : FormFiber n p q) :
    C87.fiberMetricInner G f h = C87.orthoInner f (metricSharp G h) := by
  have hGi : (G⁻¹).IsHermitian := by
    change (G⁻¹).conjTranspose = G⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hG.eq]
  have hGiT : ((G⁻¹).transpose).IsHermitian := by
    ext j k
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hGi k) j
  unfold C87.fiberMetricInner C87.orthoInner metricSharp C87.exteriorMap
  simp only [FormFiber.coeff_ofCoeff, map_sum, map_mul,
    C87.conj_det_submatrix_of_isHermitian hGi,
    C87.conj_det_submatrix_of_isHermitian hGiT]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J' _ => ?_
  ring

theorem metricSharp_metricFlat {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (c : FormFiber n p q) :
    metricSharp G (metricFlat G c) = c := by
  unfold metricSharp metricFlat
  rw [C87.exteriorMap_comp]
  have h1 : G.transpose * (G⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hG, Matrix.transpose_one]
  have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  rw [h1, h2, C87.exteriorMap_one]

theorem metricFlat_metricSharp {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det)
    (h : FormFiber n p q) :
    metricFlat G (metricSharp G h) = h := by
  unfold metricSharp metricFlat
  rw [C87.exteriorMap_comp]
  have h1 : (G⁻¹).transpose * G.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv G hG, Matrix.transpose_one]
  have h2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  rw [h1, h2, C87.exteriorMap_one]

@[simp] theorem metricSharp_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    metricSharp G (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [metricSharp, C87.exteriorMap]

@[simp] theorem metricFlat_zero (G : Matrix (Fin n) (Fin n) ℂ) :
    metricFlat G (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [metricFlat, C87.exteriorMap]

end ExteriorSharpFlat

/-! ## 3. Boundary-limit derivatives and W9 Convention `(10)` smoothness -/

section BoundaryLimitAndSmoothness

variable {n : ℕ}

/-- Existence of a limit of `fderiv ℝ f` along `𝓝[Ω] z` at `z ∈ closure Ω`. -/
def HasInteriorFDerivLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Cn n)) (f : Cn n → F) (z : Cn n) : Prop :=
  z ∈ closure Ω ∧ ∃ L : Cn n →L[ℝ] F, Filter.Tendsto (fderiv ℝ f) (𝓝[Ω] z) (𝓝 L)

/-- Boundary-limit Fréchet derivative on `closure Ω`: evaluates the continuous limit of
`fderiv ℝ f` from `Ω` when `HasInteriorFDerivLimit Ω f z` holds, and falls back to `fderiv ℝ f z`
otherwise. Agrees with `fderiv ℝ f z` on `Ω` and on any open set where `f` is `C^1`, with
continuous boundary extensions under W9 Convention `(10)`, and with `C87.fderivClosure` under
`C87.HasC1ExtAt`. -/
noncomputable def fderivLim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Cn n)) (f : Cn n → F) (z : Cn n) : Cn n →L[ℝ] F :=
  open Classical in
  if h : HasInteriorFDerivLimit Ω f z then h.2.choose else fderiv ℝ f z

/-- Holomorphic Wirtinger derivative `∂_j` evaluated via `fderivLim Ω`. -/
noncomputable def dzLim (Ω : Set (Cn n)) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderivLim Ω f z (Cn.e j) - Complex.I * fderivLim Ω f z (Complex.I • Cn.e j))

/-- Antiholomorphic Wirtinger derivative `∂̄_j` evaluated via `fderivLim Ω`. -/
noncomputable def dzbarLim (Ω : Set (Cn n)) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (1 / 2 : ℂ) * (fderivLim Ω f z (Cn.e j) + Complex.I * fderivLim Ω f z (Complex.I • Cn.e j))

theorem fderivLim_eq_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Cn n)} {f : Cn n → F} {z : Cn n} (hzcl : z ∈ closure Ω)
    {L : Cn n →L[ℝ] F} (ht : Filter.Tendsto (fderiv ℝ f) (𝓝[Ω] z) (𝓝 L)) :
    fderivLim Ω f z = L := by
  classical
  have h : HasInteriorFDerivLimit Ω f z := ⟨hzcl, L, ht⟩
  simp only [fderivLim, h, ↓reduceDIte]
  have : (𝓝[Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
  exact tendsto_nhds_unique h.2.choose_spec ht

theorem fderivLim_eq_of_mem_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (f : Cn n → F) {z : Cn n} (hz : z ∈ Ω) :
    fderivLim Ω f z = fderiv ℝ f z := by
  classical
  by_cases h : HasInteriorFDerivLimit Ω f z
  · let L := h.2.choose
    have ht : Filter.Tendsto (fderiv ℝ f) (𝓝[Ω] z) (𝓝 L) := h.2.choose_spec
    simp only [fderivLim, h, ↓reduceDIte]
    change L = fderiv ℝ f z
    have hnhds : 𝓝[Ω] z = 𝓝 z := nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)
    rw [hnhds] at ht
    exact tendsto_nhds_unique (ht.mono_left (pure_le_nhds z)) (tendsto_pure_nhds (fderiv ℝ f) z)
  · simp [fderivLim, h]

theorem dzLim_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (f : Cn n → ℂ)
    {z : Cn n} (hz : z ∈ Ω) : dzLim Ω j f z = dz j f z := by
  simp only [dzLim, dz, dzDir, fderivLim_eq_of_mem_open hΩ f hz]

theorem dzbarLim_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (f : Cn n → ℂ)
    {z : Cn n} (hz : z ∈ Ω) : dzbarLim Ω j f z = dzbar j f z := by
  simp only [dzbarLim, dzbar, dzbarDir, fderivLim_eq_of_mem_open hΩ f hz]

theorem fderivLim_eq_of_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U') {f g : Cn n → F}
    (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    fderivLim Ω f z = fderiv ℝ g z := by
  have hc : ContinuousAt (fderiv ℝ g) z :=
    (hg.continuousOn_fderiv_of_isOpen hU' le_rfl).continuousAt (hU'.mem_nhds hzU')
  have hev : fderiv ℝ g =ᶠ[𝓝[Ω] z] fderiv ℝ f := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ω ∩ U', inter_mem_nhdsWithin Ω (hU'.mem_nhds hzU'), fun w hw => ?_⟩
    have hloc : g =ᶠ[𝓝 w] f := by
      filter_upwards [(hΩ.inter hU').mem_nhds hw] with y hy
      exact heq ⟨hy.2, subset_closure hy.1⟩
    exact hloc.fderiv_eq
  exact fderivLim_eq_of_tendsto hzcl ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

theorem fderivLim_eq_fderivClosure_of_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U') {f g : Cn n → F}
    (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    fderivLim Ω f z = C87.fderivClosure Ω f z := by
  rw [fderivLim_eq_of_ext hΩ hU' hg heq hzU' hzcl,
    C87.fderivClosure_eq_of_ext hΩ hU' hg heq hzU' hzcl]

theorem fderivLim_eq_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U') {f : Cn n → F}
    (hf : ContDiffOn ℝ 1 f U') {z : Cn n} (hz : z ∈ U') :
    fderivLim Ω f z = fderiv ℝ f z := by
  classical
  by_cases hzcl : z ∈ closure Ω
  · exact fderivLim_eq_of_ext hΩ hU' hf (fun _ _ => rfl) hz hzcl
  · have hnot : ¬ HasInteriorFDerivLimit Ω f z := fun h => hzcl h.1
    simp [fderivLim, hnot]

theorem dzLim_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U') (j : Fin n) {z : Cn n} (hz : z ∈ U') :
    dzLim Ω j f z = dz j f z := by
  simp only [dzLim, dz, dzDir, fderivLim_eq_of_contDiffOn hΩ hU' hf hz]

theorem dzbarLim_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U') (j : Fin n) {z : Cn n} (hz : z ∈ U') :
    dzbarLim Ω j f z = dzbar j f z := by
  simp only [dzbarLim, dzbar, dzbarDir, fderivLim_eq_of_contDiffOn hΩ hU' hf hz]

@[simp] theorem dzLim_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (z : Cn n) :
    dzLim Ω j 0 z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0, dzLim_eq_of_contDiffOn hΩ isOpen_univ contDiffOn_const j (Set.mem_univ z)]
  simp [dz, dzDir]

@[simp] theorem dzbarLim_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (j : Fin n) (z : Cn n) :
    dzbarLim Ω j 0 z = 0 := by
  have h0 : (0 : Cn n → ℂ) = fun _ => 0 := rfl
  rw [h0, dzbarLim_eq_of_contDiffOn hΩ isOpen_univ contDiffOn_const j (Set.mem_univ z)]
  simp [dzbar, dzbarDir]

/-- W9 Convention `(10)` finite-order `C^k` regularity on `O ∩ closure I` (`k : ℕ`):
`f` is `C^k` on the interior slice `O ∩ I`, continuous on `O ∩ closure I` (so `f` itself is the
extension of order `0`), and for each `1 ≤ m ≤ k`, `iteratedFDeriv ℝ m f` extends continuously
from `O ∩ I` to `O ∩ closure I`. -/
def CkInterClosureW9 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (I O : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ k f (O ∩ I) ∧
    ContinuousOn f (O ∩ closure I) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ Dm : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F,
        ContinuousOn Dm (O ∩ closure I) ∧
        ∀ x ∈ O ∩ I, Dm x = iteratedFDeriv ℝ m f x

/-- W9 Convention `(10)` `C^k` smoothness up to the boundary on `O ∩ Ω̄` (`c83:aux:W9-setting` (10)). -/
def CkUpToBoundaryW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (Ω O : Set (Cn n)) (f : Cn n → F) : Prop :=
  CkInterClosureW9 k Ω O f

/-- W9 Convention `(10)` `C^∞` smoothness up to the boundary on `O ∩ Ω̄`: `f|_{O ∩ Ω}` is `C^∞`
and every derivative extends continuously to `O ∩ Ω̄` (`c83:aux:W9-setting` (10)). -/
def SmoothUpToBoundaryW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω O : Set (Cn n)) (f : Cn n → F) : Prop :=
  ∀ k : ℕ, CkUpToBoundaryW9 k Ω O f

/-- Global (`O = ℂⁿ`) W9 `C^k(Ω̄)` regularity. -/
def CkOnClosureW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (Ω : Set (Cn n)) (f : Cn n → F) : Prop :=
  CkUpToBoundaryW9 k Ω Set.univ f

/-- Global (`O = ℂⁿ`) W9 `C^∞(Ω̄)` regularity (`c83:aux:W9-setting` (10)). -/
def SmoothOnClosureW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Cn n)) (f : Cn n → F) : Prop :=
  SmoothUpToBoundaryW9 Ω Set.univ f

/-- W9 Convention `(10)` `C^k` regularity on `U ∩ {t ≤ 0}` in half-space chart coordinates
(`c83:aux:W9-green-scalar`). -/
def CkOnHalfSpaceW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set (C87.ChartSpace n)) (f : C87.ChartSpace n → F) : Prop :=
  CkInterClosureW9 k (C87.halfSpaceOpen (2 * n - 1)) U f

/-- W9 Convention `(10)` `C^∞` regularity on `U ∩ {t ≤ 0}` in half-space chart coordinates
(`c83:aux:W9-setting` (10)). -/
def SmoothOnHalfSpaceW9 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (C87.ChartSpace n)) (f : C87.ChartSpace n → F) : Prop :=
  ∀ k : ℕ, CkOnHalfSpaceW9 k U f

theorem SmoothUpToBoundaryW9.contDiffOn_inter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} {f : Cn n → F} (h : SmoothUpToBoundaryW9 Ω O f) :
    ContDiffOn ℝ ∞ f (O ∩ Ω) :=
  contDiffOn_infty.mpr fun k => (h k).1

theorem SmoothUpToBoundaryW9.continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} {f : Cn n → F} (h : SmoothUpToBoundaryW9 Ω O f) :
    ContinuousOn f (O ∩ closure Ω) :=
  (h 0).2.1

theorem SmoothOnClosureW9.continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Cn n)} {f : Cn n → F} (h : SmoothOnClosureW9 Ω f) :
    ContinuousOn f (closure Ω) := by
  simpa using SmoothUpToBoundaryW9.continuousOn h

theorem CkInterClosureW9.mono_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O O' : Set E} {f : E → F}
    (h : CkInterClosureW9 k I O f) (hsub : O' ⊆ O) :
    CkInterClosureW9 k I O' f := by
  obtain ⟨hcd, hcont, hder⟩ := h
  refine ⟨hcd.mono (Set.inter_subset_inter_left I hsub),
    hcont.mono (Set.inter_subset_inter_left (closure I) hsub), fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
  exact ⟨Dm, hDm_cont.mono (Set.inter_subset_inter_left (closure I) hsub),
    fun x hx => hDm_eq x ⟨hsub hx.1, hx.2⟩⟩

theorem SmoothUpToBoundaryW9.mono_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O O' : Set (Cn n)} {f : Cn n → F} (h : SmoothUpToBoundaryW9 Ω O f) (hsub : O' ⊆ O) :
    SmoothUpToBoundaryW9 Ω O' f :=
  fun k => (h k).mono_open hsub

theorem CkInterClosureW9.zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (I O : Set E) :
    CkInterClosureW9 k I O (0 : E → F) := by
  refine ⟨contDiffOn_const, continuousOn_const, fun m _ _ => ⟨0, continuousOn_const, fun x _ => ?_⟩⟩
  have h0 : (0 : E → F) = fun _ => 0 := rfl
  rw [h0, iteratedFDeriv_const_of_ne (by omega)]

@[simp] theorem SmoothUpToBoundaryW9.zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω O : Set (Cn n)) : SmoothUpToBoundaryW9 Ω O (0 : Cn n → F) :=
  fun k => CkInterClosureW9.zero k Ω O

@[simp] theorem SmoothOnClosureW9.zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Cn n)) : SmoothOnClosureW9 Ω (0 : Cn n → F) :=
  SmoothUpToBoundaryW9.zero Ω Set.univ

/-- W5's restriction-based `CkUpToBoundary` implies W9's interior-derivative-extension
`CkUpToBoundaryW9` whenever `IsOpen Ω` and `IsOpen O` (`c83:aux:W9-smooth-extension` easy direction). -/
theorem CkUpToBoundaryW9.of_c87 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f : Cn n → F}
    (h : C87.CkUpToBoundary (k : WithTop ℕ∞) Ω O f) :
    CkUpToBoundaryW9 k Ω O f := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := h
  have hOΩ_sub : O ∩ Ω ⊆ U' :=
    (Set.inter_subset_inter_right O subset_closure).trans hsub
  have hOΩ_open : IsOpen (O ∩ Ω) := hO.inter hΩ
  have heq_int : Set.EqOn g f (O ∩ Ω) := fun x hx => heq ⟨hx.1, subset_closure hx.2⟩
  refine ⟨(hg.mono hOΩ_sub).congr heq_int.symm,
    (hg.continuousOn.mono hsub).congr heq.symm,
    fun m _ hmk => ⟨iteratedFDeriv ℝ m g, ?_, ?_⟩⟩
  · have hm : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
    exact (ContinuousOn.continuousOn_iteratedFDeriv hg hU' hm).mono hsub
  · intro x hx
    have hloc : g =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ Ω, hOΩ_open.mem_nhds hx, fun y hy => heq_int hy⟩
    exact (hloc.iteratedFDeriv ℝ m).self_of_nhds

/-- W5's `SmoothUpToBoundary` implies W9's `SmoothUpToBoundaryW9` when `IsOpen Ω` and `IsOpen O`. -/
theorem SmoothUpToBoundaryW9.of_c87 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hΩ : IsOpen Ω) (hO : IsOpen O) {f : Cn n → F}
    (h : C87.SmoothUpToBoundary Ω O f) :
    SmoothUpToBoundaryW9 Ω O f :=
  fun k => CkUpToBoundaryW9.of_c87 hΩ hO (h.ckUpToBoundary (k : ℕ∞))

theorem SmoothOnClosureW9.of_c87 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {f : Cn n → F}
    (h : C87.SmoothOnClosure Ω f) :
    SmoothOnClosureW9 Ω f :=
  SmoothUpToBoundaryW9.of_c87 hΩ isOpen_univ h

end BoundaryLimitAndSmoothness

/-! ## 4. Derived operators, `L²` spaces, `Q`, `Q₁`, and `C87` bridge on `Setting` -/

namespace Setting

variable {n : ℕ} (S : Setting n)

/-- `Ω` is bounded since `Ω ⊆ B_D(0)` (`c83:aux:W9-setting` (1)). -/
theorem isBounded_Ω : Bornology.IsBounded S.Ω :=
  Metric.isBounded_ball.subset S.Ω_sub_ball

/-- `closure Ω` is compact in `ℂⁿ`. -/
theorem isCompact_closure : IsCompact (closure S.Ω) :=
  S.isBounded_Ω.isCompact_closure

theorem sub_Nhd : S.Ω ⊆ S.Nhd :=
  subset_closure.trans S.closure_sub_Nhd

theorem frontier_sub_Nhd : frontier S.Ω ⊆ S.Nhd :=
  frontier_subset_closure.trans S.closure_sub_Nhd

theorem mem_frontier_iff_of_mem_Vr {z : Cn n} (hz : z ∈ S.Vr) :
    z ∈ frontier S.Ω ↔ S.r z = 0 :=
  isDefiningOn_mem_frontier_iff S.isOpen_Ω S.isDefining_r hz

theorem mem_closure_iff_of_mem_Vr {z : Cn n} (hz : z ∈ S.Vr) :
    z ∈ closure S.Ω ↔ S.r z ≤ 0 :=
  isDefiningOn_mem_closure_iff S.isOpen_Ω S.isDefining_r hz

@[simp] theorem r_z₀ : S.r S.z₀ = 0 :=
  (S.mem_frontier_iff_of_mem_Vr S.z₀_mem_Vr).mp S.hz₀

/-- The `0`-based normal index `⟨n - 1, _⟩ : Fin n` corresponding to blueprint index `n`. -/
def normalIdx : Fin n :=
  ⟨n - 1, Nat.sub_lt S.hn Nat.one_pos⟩

@[simp] theorem val_normalIdx : S.normalIdx.val = n - 1 := rfl

theorem lt_normalIdx_iff (j : Fin n) : j.val < n - 1 ↔ j ≠ S.normalIdx := by
  have hj := j.isLt
  constructor
  · intro hlt h; subst h; exact Nat.lt_irrefl _ hlt
  · intro hne
    have hv : j.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
    omega

/-- Pointwise Hermitian metric `g_z(X, Y)` on `T^{1,0}_z` (`ℂ`-linear in `X`). -/
def metricAt (z : Cn n) (X Y : Cn n) : ℂ :=
  C87.metricInnerAt (S.G z) X Y

/-- Pointwise squared metric norm `|X|_{g_z}²` on `T^{1,0}_z`. -/
def metricNormSq (z : Cn n) (X : Cn n) : ℝ :=
  C87.metricNormSqAt (S.G z) X

/-- Pointwise metric norm `|X|_{g_z}` on `T^{1,0}_z`. -/
noncomputable def metricNorm (z : Cn n) (X : Cn n) : ℝ :=
  C87.metricNormAt (S.G z) X

/-- Pointwise induced metric inner product `⟨f, h⟩_g` on `Λ^{p,q}_z` (`ℂ`-linear in `f`,
`c83:aux:W9-setting` (4)). -/
noncomputable def fiberInner {p q : ℕ} (z : Cn n) (f h : FormFiber n p q) : ℂ :=
  C87.fiberMetricInner (S.G z) f h

/-- Pointwise squared metric norm `|f|_g² = Re⟨f, f⟩_g` on `Λ^{p,q}_z`. -/
noncomputable def fiberNormSq {p q : ℕ} (z : Cn n) (f : FormFiber n p q) : ℝ :=
  C87.fiberMetricNormSq (S.G z) f

/-- Pointwise metric norm `|f|_g` on `Λ^{p,q}_z`. -/
noncomputable def fiberNorm {p q : ℕ} (z : Cn n) (f : FormFiber n p q) : ℝ :=
  C87.fiberMetricNorm (S.G z) f

/-- Volume density `κ(z) = 2^n det G(z)` of `dV_g = i^n ω_1 ∧ ω̄_1 ∧ ⋯ ∧ ω_n ∧ ω̄_n = κ dλ`
(`c83:aux:W9-setting` (4), `c83:aux:W9-def-equiv` Step 5). -/
noncomputable def kappa (z : Cn n) : ℝ :=
  (2 : ℝ) ^ n * C87.metricDensity (S.G z)

/-- Volume measure `dV_g = κ dλ` (`c83:aux:W9-setting` (4)). -/
noncomputable def dVg : MeasureTheory.Measure (Cn n) :=
  MeasureTheory.volume.withDensity fun z => ENNReal.ofReal (S.kappa z)

theorem isHermitian_G {z : Cn n} (hz : z ∈ S.Nhd) : (S.G z).IsHermitian :=
  (S.posDef_G z hz).isHermitian

theorem det_G_ne_zero {z : Cn n} (hz : z ∈ S.Nhd) : (S.G z).det ≠ 0 := by
  rw [C87.det_eq_metricDensity (S.posDef_G z hz)]
  exact Complex.ofReal_ne_zero.mpr (C87.metricDensity_pos (S.posDef_G z hz)).ne'

theorem isUnit_det_G {z : Cn n} (hz : z ∈ S.Nhd) : IsUnit (S.G z).det :=
  (S.det_G_ne_zero hz).isUnit

theorem kappa_pos {z : Cn n} (hz : z ∈ S.Nhd) : 0 < S.kappa z :=
  mul_pos (by positivity) (C87.metricDensity_pos (S.posDef_G z hz))

private def toMetricC87 : C87.Setting n where
  hn := S.hn
  Ω := ∅
  isOpen_Ω := isOpen_empty
  isBounded_Ω := Bornology.isBounded_empty
  r := fun _ => 1
  isDef :=
    { smooth := contDiff_const
      mem_iff := fun _ => ⟨False.elim, fun h => absurd h (by norm_num)⟩
      frontier_iff := fun _ => by
        rw [frontier_empty]
        exact ⟨False.elim, fun h => absurd h one_ne_zero⟩
      fderiv_ne := fun _ hzf => by
        rw [frontier_empty] at hzf
        exact False.elim hzf }
  Nhd := S.Nhd
  isOpen_Nhd := S.isOpen_Nhd
  closure_sub := by rw [closure_empty]; exact Set.empty_subset _
  G := S.G
  smooth_G := S.smooth_G
  posDef_G := S.posDef_G

theorem contDiffOn_det_G : ContDiffOn ℝ ∞ (fun z => (S.G z).det) S.Nhd :=
  S.toMetricC87.contDiffOn_det_G

theorem contDiffOn_kappa : ContDiffOn ℝ ∞ S.kappa S.Nhd :=
  contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn S.contDiffOn_det_G)

theorem continuousOn_kappa_closure : ContinuousOn S.kappa (closure S.Ω) :=
  (S.contDiffOn_kappa.mono S.closure_sub_Nhd).continuousOn

theorem contDiffOn_inv_G (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ j k) S.Nhd :=
  S.toMetricC87.contDiffOn_inv_G j k

/-- `L²` inner product `(u, w)_g = ∫_Ω ⟨u, w⟩_g dV_g`, `ℂ`-linear in `u` (`c83:aux:W9-setting` (5)). -/
noncomputable def l2Inner {p q : ℕ} (u w : PQForm n p q) : ℂ :=
  ∫ z in S.Ω, S.fiberInner z (u z) (w z) ∂S.dVg

/-- Squared `L²` norm `‖u‖_g² = ∫_Ω |u|_g² dV_g` (`c83:aux:W9-setting` (5)). -/
noncomputable def l2NormSq {p q : ℕ} (u : PQForm n p q) : ℝ :=
  ∫ z in S.Ω, S.fiberNormSq z (u z) ∂S.dVg

/-- `L²` norm `‖u‖_g = √(‖u‖_g²)` (`c83:aux:W9-setting` (5)). -/
noncomputable def l2Norm {p q : ℕ} (u : PQForm n p q) : ℝ :=
  Real.sqrt (S.l2NormSq u)

/-- Scalar `L²(Ω, dV_g)` inner product. -/
noncomputable def scalarInner (f h : Cn n → ℂ) : ℂ :=
  ∫ z in S.Ω, f z * conj (h z) ∂S.dVg

/-- Scalar `L²(Ω, dV_g)` squared norm. -/
noncomputable def scalarNormSq (f : Cn n → ℂ) : ℝ :=
  ∫ z in S.Ω, ‖f z‖ ^ 2 ∂S.dVg

/-- Scalar `L²(Ω, dV_g)` norm. -/
noncomputable def scalarNorm (f : Cn n → ℂ) : ℝ :=
  Real.sqrt (S.scalarNormSq f)

/-- Euclidean `L²(Ω, dλ)` inner product on `(p,q)`-forms (`c83:aux:W9-setting` (5)). -/
noncomputable def euclidL2Inner {p q : ℕ} (u w : PQForm n p q) : ℂ :=
  ∫ z in S.Ω, C87.orthoInner (u z) (w z)

/-- Euclidean `L²(Ω, dλ)` squared norm `‖u‖_E² = ∫_Ω |u|_E² dλ` (`c83:aux:W9-setting` (5)). -/
noncomputable def euclidL2NormSq {p q : ℕ} (u : PQForm n p q) : ℝ :=
  ∫ z in S.Ω, ‖u z‖ ^ 2

/-- Euclidean `L²(Ω, dλ)` norm `‖u‖_E` (`c83:aux:W9-setting` (5)). -/
noncomputable def euclidL2Norm {p q : ℕ} (u : PQForm n p q) : ℝ :=
  Real.sqrt (S.euclidL2NormSq u)

/-- Scalar Euclidean `L²(Ω, dλ)` squared norm `∫_Ω |f|² dλ` (`c83:aux:W9-holo-h`). -/
noncomputable def scalarEuclidL2NormSq (f : Cn n → ℂ) : ℝ :=
  ∫ z in S.Ω, ‖f z‖ ^ 2

/-- Scalar Euclidean `L²(Ω, dλ)` norm `‖f‖_{L²(Ω, dλ)}` (`c83:aux:W9-holo-h`). -/
noncomputable def scalarEuclidL2Norm (f : Cn n → ℂ) : ℝ :=
  Real.sqrt (S.scalarEuclidL2NormSq f)

@[simp] theorem l2Inner_zero_left {p q : ℕ} (w : PQForm n p q) :
    S.l2Inner 0 w = 0 := by
  simp [l2Inner, fiberInner]

@[simp] theorem l2Inner_zero_right {p q : ℕ} (u : PQForm n p q) :
    S.l2Inner u 0 = 0 := by
  simp [l2Inner, fiberInner]

@[simp] theorem l2NormSq_zero {p q : ℕ} :
    S.l2NormSq (0 : PQForm n p q) = 0 := by
  simp [l2NormSq, fiberNormSq]

@[simp] theorem l2Norm_zero {p q : ℕ} :
    S.l2Norm (0 : PQForm n p q) = 0 := by
  simp [l2Norm]

theorem l2NormSq_nonneg {p q : ℕ} (u : PQForm n p q) : 0 ≤ S.l2NormSq u := by
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)

theorem l2Norm_nonneg {p q : ℕ} (u : PQForm n p q) : 0 ≤ S.l2Norm u :=
  Real.sqrt_nonneg _

theorem euclidL2NormSq_nonneg {p q : ℕ} (u : PQForm n p q) : 0 ≤ S.euclidL2NormSq u :=
  MeasureTheory.integral_nonneg fun z => sq_nonneg ‖u z‖

theorem l2Inner_smul_left {p q : ℕ} (c : ℂ) (u w : PQForm n p q) :
    S.l2Inner (c • u) w = c * S.l2Inner u w := by
  unfold l2Inner fiberInner
  have h : (fun z => C87.fiberMetricInner (S.G z) ((c • u) z) (w z)) =
      fun z => c * C87.fiberMetricInner (S.G z) (u z) (w z) :=
    funext fun z => C87.fiberMetricInner_smul_left (S.G z) c (u z) (w z)
  rw [h, MeasureTheory.integral_const_mul]

theorem l2Inner_smul_right {p q : ℕ} (c : ℂ) (u w : PQForm n p q) :
    S.l2Inner u (c • w) = conj c * S.l2Inner u w := by
  unfold l2Inner fiberInner
  have h : (fun z => C87.fiberMetricInner (S.G z) (u z) ((c • w) z)) =
      fun z => conj c * C87.fiberMetricInner (S.G z) (u z) (w z) :=
    funext fun z => C87.fiberMetricInner_smul_right (S.G z) c (u z) (w z)
  rw [h, MeasureTheory.integral_const_mul]

theorem l2Inner_symm {p q : ℕ} (u w : PQForm n p q) :
    S.l2Inner w u = conj (S.l2Inner u w) := by
  unfold l2Inner fiberInner
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  exact C87.fiberMetricInner_symm (S.isHermitian_G (S.sub_Nhd hz)) (u z) (w z)

/-- Classical / boundary-limit `∂̄` operator on `(p,q)`-forms (`c83:aux:W9-setting` (6)). -/
noncomputable def dbar {p q : ℕ} (u : PQForm n p q) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z

/-- Degree `(p, q - 1) → (p, q)` companion of `Setting.dbar`, `rfl`-equal to `dbar` at `q = r + 1`
and `0` at `q = 0`. -/
noncomputable def dbarPred {p q : ℕ} (v : PQForm n p (q - 1)) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p *
      ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbarLim S.Ω k.1 (PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2)) z

/-- Explicit first-order differential formal adjoint `ϑ_g u` of `∂̄` (`c83:aux:W9-setting` (6)),
defined locally on `ℂⁿ` (with smooth coefficients on `S.Nhd`, agreeing with continuous boundary
limits on `closure S.Ω` via `dzLim S.Ω`, and vanishing at `q = 0` and `q > n`). -/
noncomputable def vartheta {p q : ℕ} (u : PQForm n p q) : PQForm n p (q - 1) :=
  let tildeH : PQForm n p q := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (u z)
  fun z =>
    ((S.kappa z)⁻¹ : ℂ) •
      metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p *
            ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z)

@[simp] theorem dbarPred_succ {p r : ℕ} (v : PQForm n p r) :
    S.dbarPred (q := r + 1) v = S.dbar v := rfl

@[simp] theorem dbarPred_zero_deg {p : ℕ} (v : PQForm n p (0 - 1)) :
    S.dbarPred (q := 0) v = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  have hJ : J = default := Subsingleton.elim J default
  subst hJ
  change koszulSign p *
    (∑ k ∈ (default : MultiIdx n 0).1.attach,
      wedgeSign (default : MultiIdx n 0).1 k.1 *
        dzbarLim S.Ω k.1 (PQForm.coeff v I (MultiIdx.erasePred default k.1 k.2)) z) = 0
  simp

@[simp] theorem dbar_top {p : ℕ} (u : PQForm n p n) : S.dbar u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_self n) (S.dbar u)

@[simp] theorem dbar_zero {p q : ℕ} : S.dbar (0 : PQForm n p q) = 0 := by
  apply PQForm.ext
  intro I J
  funext z
  change koszulSign p *
    (∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 *
        dzbarLim S.Ω k.1 (PQForm.coeff (0 : PQForm n p q) I (MultiIdx.erase J k.1 k.2)) z) = 0
  have h0 : ∀ K : MultiIdx n q, PQForm.coeff (0 : PQForm n p q) I K = 0 := fun _ => rfl
  simp [h0, dzbarLim_zero S.isOpen_Ω]

theorem dbar_eq_dbarCoord_of_mem_open {p q : ℕ} (u : PQForm n p q) {z : Cn n} (hz : z ∈ S.Ω) :
    S.dbar u z = C87.dbarCoord u z := by
  apply FormFiber.ext
  intro I J
  simp only [FormFiber.coeff, dbar, C87.dbarCoord, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dzbarLim_eq_of_mem_open S.isOpen_Ω _ _ hz]

@[simp] theorem vartheta_zero {p q : ℕ} : S.vartheta (0 : PQForm n p q) = 0 := by
  have hH : (fun w => (S.kappa w : ℂ) • metricSharp (S.G w) ((0 : PQForm n p q) w)) =
      (0 : PQForm n p q) :=
    funext fun w => by rw [Pi.zero_apply, metricSharp_zero, smul_zero]
  have hcoeff : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (k : Fin n),
      PQForm.prependBar (0 : PQForm n p q) I k K = 0 := by
    intro I K k
    funext w
    cases q with
    | zero => rfl
    | succ r =>
      by_cases hk : k ∈ K.1
      · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, Pi.zero_apply,
          formCoeffExt_of_mem _ hk]
      · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, Pi.zero_apply,
          formCoeffExt_of_notMem _ hk, FormFiber.coeff_zero, mul_zero]
  unfold vartheta
  dsimp only
  rw [hH]
  funext z
  have hinner : (FormFiber.ofCoeff fun I K =>
      -koszulSign p *
        ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar (0 : PQForm n p q) I k K) z :
      FormFiber n p (q - 1)) = 0 := by
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
    have hsum : (∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar (0 : PQForm n p q) I k K) z) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hcoeff I K k, dzLim_zero S.isOpen_Ω]
    rw [hsum, mul_zero]
  rw [hinner, metricFlat_zero, smul_zero]
  rfl

@[simp] theorem vartheta_zero_deg {p : ℕ} (u : PQForm n p 0) : S.vartheta u = 0 := by
  unfold vartheta
  dsimp only
  funext z
  let tildeH : PQForm n p 0 := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
  have hcoeff : ∀ (I : MultiIdx n p) (K : MultiIdx n 0) (k : Fin n),
      PQForm.prependBar tildeH I k K = 0 := by
    intro I K k
    rfl
  have hinner : (FormFiber.ofCoeff fun I K =>
      -koszulSign p *
        ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z :
        FormFiber n p (0 - 1)) = 0 := by
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
    have hsum : (∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hcoeff I K k, dzLim_zero S.isOpen_Ω]
    rw [hsum, mul_zero]
  rw [hinner, metricFlat_zero, smul_zero]
  rfl

theorem vartheta_of_lt_deg {p q : ℕ} (hq : n < q) (u : PQForm n p q) : S.vartheta u = 0 := by
  rw [PQForm.eq_zero_of_lt_right hq u]
  exact S.vartheta_zero

/-- Total classical energy `‖∂̄u‖_g² + ‖ϑ_g u‖_g² + ‖u‖_g²` on smooth forms (`c83:aux:W9-subelliptic`). -/
noncomputable def classicalEnergy {p q : ℕ} (u : PQForm n p q) : ℝ :=
  S.l2NormSq (S.dbar u) + S.l2NormSq (S.vartheta u) + S.l2NormSq u

@[simp] theorem classicalEnergy_zero {p q : ℕ} :
    S.classicalEnergy (0 : PQForm n p q) = 0 := by
  simp [classicalEnergy]

theorem classicalEnergy_nonneg {p q : ℕ} (u : PQForm n p q) : 0 ≤ S.classicalEnergy u :=
  add_nonneg (add_nonneg (S.l2NormSq_nonneg _) (S.l2NormSq_nonneg _)) (S.l2NormSq_nonneg u)

end Setting

/-! ## 5. `L²_{(p,q)}(Ω)`, maximal `∂̄`, Hilbert adjoint `∂̄*_g`, and `Q`, `Q₁` -/

section MaximalOperatorsAndQ

variable {n p q : ℕ}

/-- Membership in `L²_{(p,q)}(Ω, dV_g)` (`c83:aux:W9-setting` (5)). -/
def MemL2Form (S : Setting n) (u : PQForm n p q) : Prop :=
  MeasureTheory.AEStronglyMeasurable u (S.dVg.restrict S.Ω) ∧
    MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (u z)) S.Ω S.dVg

/-- Membership in Euclidean `L²_{(p,q)}(Ω, dλ)` (`c83:aux:W9-setting` (5)). -/
def MemEuclidL2Form (S : Setting n) (u : PQForm n p q) : Prop :=
  MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) ∧
    MeasureTheory.IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω MeasureTheory.volume

@[simp] theorem MemL2Form.zero (S : Setting n) : MemL2Form S (0 : PQForm n p q) := by
  refine ⟨MeasureTheory.aestronglyMeasurable_const, ?_⟩
  simp [Setting.fiberNormSq]

/-- Maximal distributional `∂̄ u = g` in `L²_{(p,q)}(Ω)` (`c83:aux:W9-setting` (6)). -/
def IsWeakDbar (S : Setting n) (u : PQForm n p q) (g : PQForm n p (q + 1)) : Prop :=
  MemL2Form S u ∧ MemL2Form S g ∧
    ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
      C87.IsTestFnOn S.Ω ψ →
        (∫ z in S.Ω, PQForm.coeff g I J z * ψ z) =
          -(koszulSign p *
            ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 *
                ∫ z in S.Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)

/-- Degree `(p, q - 1) → (p, q)` maximal distributional `∂̄`, `rfl`-equal to `IsWeakDbar` at
`q = r + 1`. -/
def IsWeakDbarPred (S : Setting n) (v : PQForm n p (q - 1)) (g : PQForm n p q) : Prop :=
  MemL2Form S v ∧ MemL2Form S g ∧
    ∀ (I : MultiIdx n p) (J : MultiIdx n q) (ψ : Cn n → ℂ),
      C87.IsTestFnOn S.Ω ψ →
        (∫ z in S.Ω, PQForm.coeff g I J z * ψ z) =
          -(koszulSign p *
            ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 *
                ∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z)

@[simp] theorem isWeakDbarPred_succ {r : ℕ} (S : Setting n) (v : PQForm n p r)
    (g : PQForm n p (r + 1)) :
    IsWeakDbarPred (q := r + 1) S v g = IsWeakDbar S v g := rfl

/-- Maximal domain `Dom(∂̄) ⊆ L²_{(p,q)}(Ω)` (`c83:aux:W9-setting` (6)). -/
def DomDbar (S : Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  {u | ∃ g : PQForm n p (q + 1), IsWeakDbar S u g}

/-- Chosen `L²` representative of the distributional `∂̄ u` (`0` outside `DomDbar S p q`). -/
noncomputable def Setting.weakDbar (S : Setting n) (u : PQForm n p q) : PQForm n p (q + 1) :=
  open Classical in
  if h : u ∈ DomDbar S p q then h.choose else 0

theorem Setting.weakDbar_spec {S : Setting n} {u : PQForm n p q} (h : u ∈ DomDbar S p q) :
    IsWeakDbar S u (S.weakDbar u) := by
  classical
  simp only [Setting.weakDbar, h, ↓reduceDIte]
  exact h.choose_spec

/-- Hilbert-space adjoint relation `u ∈ Dom(∂̄*_g)` with `∂̄*_g u = w` (`0 ≤ q ≤ n`,
`c83:aux:W9-setting` (6), `c83:aux:W9-bidegree-parameter` `(B3)`): for `1 ≤ q ≤ n`,
`u ∈ L²_{(p,q)}(Ω)`, `w ∈ L²_{(p,q-1)}(Ω)`, and `(∂̄ v, u)_g = (v, w)_g` for all `(v, g)` with
`IsWeakDbarPred S v g`; for `q = 0`, `u ∈ L²_{(p,0)}(Ω)` and `w = 0`. -/
def IsDbarStar (S : Setting n) (u : PQForm n p q) (w : PQForm n p (q - 1)) : Prop :=
  q ≤ n ∧ MemL2Form S u ∧
    if 1 ≤ q then
      MemL2Form S w ∧
        ∀ (v : PQForm n p (q - 1)) (g : PQForm n p q),
          IsWeakDbarPred S v g → S.l2Inner g u = S.l2Inner v w
    else
      w = 0

/-- Domain `Dom(∂̄*_g) ⊆ L²_{(p,q)}(Ω)` (`c83:aux:W9-setting` (6)). -/
def DomDbarStar (S : Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  {u | ∃ w : PQForm n p (q - 1), IsDbarStar S u w}

/-- Chosen `L²` representative of `∂̄*_g u` (`0` outside `DomDbarStar S p q`). -/
noncomputable def Setting.dbarStar (S : Setting n) (u : PQForm n p q) : PQForm n p (q - 1) :=
  open Classical in
  if h : u ∈ DomDbarStar S p q then h.choose else 0

theorem Setting.dbarStar_spec {S : Setting n} {u : PQForm n p q} (h : u ∈ DomDbarStar S p q) :
    IsDbarStar S u (S.dbarStar u) := by
  classical
  simp only [Setting.dbarStar, h, ↓reduceDIte]
  exact h.choose_spec

/-- Distributional formal-adjoint relation `ϑ_g v = h` on `Ω` (`c83:aux:W9-W`, `found:W9-elliptic`):
`(∂̄ ϕ, v)_g = (ϕ, h)_g` for all smooth compactly supported forms `ϕ ∈ C_c^∞(Ω, Λ^{p,q-1})`. -/
def IsWeakVartheta (S : Setting n) (v : PQForm n p q) (h : PQForm n p (q - 1)) : Prop :=
  ∀ ϕ : PQForm n p (q - 1),
    ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ S.Ω →
      S.l2Inner (S.dbarPred ϕ) v = S.l2Inner ϕ h

/-- Intersection domain `Dom(∂̄) ∩ Dom(∂̄*_g)` (`c83:aux:W9-setting` (7)). -/
def DomQ (S : Setting n) (p q : ℕ) : Set (PQForm n p q) :=
  DomDbar S p q ∩ DomDbarStar S p q

/-- Sesquilinear form `Q(u, w) = (∂̄ u, ∂̄ w)_g + (∂̄*_g u, ∂̄*_g w)_g` on `Dom(∂̄) ∩ Dom(∂̄*_g)`
(`c83:aux:W9-setting` (7)). -/
noncomputable def Setting.Q (S : Setting n) (u w : PQForm n p q) : ℂ :=
  S.l2Inner (S.weakDbar u) (S.weakDbar w) + S.l2Inner (S.dbarStar u) (S.dbarStar w)

/-- Sesquilinear form `Q₁(u, w) = Q(u, w) + (u, w)_g` on `Dom(∂̄) ∩ Dom(∂̄*_g)`
(`c83:aux:W9-setting` (7), `c83:aux:W9-W`, `found:W9-kohn-nirenberg`). -/
noncomputable def Setting.Q1 (S : Setting n) (u w : PQForm n p q) : ℂ :=
  S.Q u w + S.l2Inner u w

/-- Real quadratic form `Q(u, u) = ‖∂̄ u‖_g² + ‖∂̄*_g u‖_g²`. -/
noncomputable def Setting.QDiag (S : Setting n) (u : PQForm n p q) : ℝ :=
  S.l2NormSq (S.weakDbar u) + S.l2NormSq (S.dbarStar u)

/-- Real quadratic form `Q₁(u, u) = Q(u, u) + ‖u‖_g²`. -/
noncomputable def Setting.Q1Diag (S : Setting n) (u : PQForm n p q) : ℝ :=
  S.QDiag u + S.l2NormSq u

@[simp] theorem isWeakDbar_zero (S : Setting n) :
    IsWeakDbar S (0 : PQForm n p q) 0 := by
  refine ⟨MemL2Form.zero S, MemL2Form.zero S, fun I J ψ _ => ?_⟩
  have h0L : (fun z => PQForm.coeff (0 : PQForm n p (q + 1)) I J z * ψ z) = fun _ => 0 :=
    funext fun z => zero_mul (ψ z)
  have h0R : ∀ k ∈ J.1.attach,
      (∫ z in S.Ω, PQForm.coeff (0 : PQForm n p q) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        0 := by
    intro k _
    have hfn :
        (fun z => PQForm.coeff (0 : PQForm n p q) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          fun _ => 0 := funext fun _ => zero_mul _
    rw [hfn, MeasureTheory.integral_zero]
  rw [h0L, MeasureTheory.integral_zero,
    Finset.sum_eq_zero fun k hk => by rw [h0R k hk, mul_zero], mul_zero, neg_zero]

theorem isDbarStar_zero (S : Setting n) (hqn : q ≤ n) :
    IsDbarStar S (0 : PQForm n p q) 0 := by
  refine ⟨hqn, MemL2Form.zero S, ?_⟩
  split_ifs with hq1
  · exact ⟨MemL2Form.zero S, fun _ _ _ => by rw [S.l2Inner_zero_right, S.l2Inner_zero_right]⟩
  · rfl

theorem zero_mem_domQ (S : Setting n) (hqn : q ≤ n) :
    (0 : PQForm n p q) ∈ DomQ S p q :=
  ⟨⟨0, isWeakDbar_zero S⟩, ⟨0, isDbarStar_zero S hqn⟩⟩

end MaximalOperatorsAndQ

/-! ## 6. Bridge from `Catlin.C87.Setting` (`W5a`) with exact `2^n` volume factor -/

section BridgeC87

variable {n : ℕ}

/-- Construct a `W9.Setting n` from a `C87.Setting n` (`c83:aux:W9-def-equiv`, `c87:thm:3.3` Step 2)
given `D > 0` with `S87.Ω ⊆ B_D(0)`, `z₀ ∈ frontier S87.Ω`, a local defining function `(Vr, r)` at
`z₀`, and global Levi pseudoconvexity `IsLeviPseudoconvex S87.Ω`. -/
def Setting.ofC87 (S87 : C87.Setting n) (D : ℝ) (hD : 0 < D)
    (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D) (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω) :
    Setting n where
  hn := S87.hn
  Ω := S87.Ω
  isOpen_Ω := S87.isOpen_Ω
  hasSmoothBoundary_Ω := hasSmoothBoundary_of_isDefiningFunction S87.isDef
  D := D
  D_pos := hD
  Ω_sub_ball := hΩ_sub
  z₀ := z₀
  hz₀ := hz₀
  Vr := Vr
  z₀_mem_Vr := hz₀_Vr
  r := r
  isDefining_r := hr
  pseudoconvex_Ω := hpsc
  Nhd := S87.Nhd
  isOpen_Nhd := S87.isOpen_Nhd
  closure_sub_Nhd := S87.closure_sub
  G := S87.G
  smooth_G := S87.smooth_G
  posDef_G := S87.posDef_G

theorem Setting.kappa_ofC87 (S87 : C87.Setting n) (D : ℝ) (hD : 0 < D)
    (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D) (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω) (z : Cn n) :
    (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc).kappa z =
      (2 : ℝ) ^ n * S87.kappa z := rfl

theorem Setting.dVg_ofC87 (S87 : C87.Setting n) (D : ℝ) (hD : 0 < D)
    (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D) (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω) :
    (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc).dVg =
      ENNReal.ofReal ((2 : ℝ) ^ n) • S87.dVg := by
  change MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal ((2 : ℝ) ^ n * S87.kappa z)) =
    ENNReal.ofReal ((2 : ℝ) ^ n) •
      MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (S87.kappa z))
  have hfn : (fun z => ENNReal.ofReal ((2 : ℝ) ^ n * S87.kappa z)) =
      ENNReal.ofReal ((2 : ℝ) ^ n) • fun z => ENNReal.ofReal (S87.kappa z) :=
    funext fun z => ENNReal.ofReal_mul (by positivity)
  rw [hfn, MeasureTheory.withDensity_smul' _ _ ENNReal.ofReal_ne_top]

/-- Exact `2^n` relation between W9's and W5's `L²` inner products (`c83:aux:W9-def-equiv` Step 5). -/
theorem Setting.l2Inner_ofC87 {p q : ℕ} (S87 : C87.Setting n) (D : ℝ) (hD : 0 < D)
    (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D) (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (u w : PQForm n p q) :
    (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc).l2Inner u w =
      ((2 : ℝ) ^ n : ℂ) * S87.l2Inner u w := by
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
  change ∫ z in S87.Ω, S87.fiberInner z (u z) (w z) ∂S.dVg =
    ((2 : ℝ) ^ n : ℂ) * ∫ z in S87.Ω, S87.fiberInner z (u z) (w z) ∂S87.dVg
  rw [Setting.dVg_ofC87, MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  exact congrArg (· * ∫ z in S87.Ω, S87.fiberInner z (u z) (w z) ∂S87.dVg)
    (Complex.ofReal_pow 2 n)

/-- Exact `2^n` relation between W9's and W5's `L²` squared norms:
`‖u‖_{g, W9}² = 2^n ‖u‖_{g, W5}²` (`c83:aux:W9-def-equiv` Step 5). -/
theorem Setting.l2NormSq_ofC87 {p q : ℕ} (S87 : C87.Setting n) (D : ℝ) (hD : 0 < D)
    (hΩ_sub : S87.Ω ⊆ Metric.ball 0 D) (z₀ : Cn n) (hz₀ : z₀ ∈ frontier S87.Ω)
    (Vr : Set (Cn n)) (hz₀_Vr : z₀ ∈ Vr) (r : Cn n → ℝ)
    (hr : IsDefiningOn S87.Ω Vr r) (hpsc : IsLeviPseudoconvex S87.Ω)
    (u : PQForm n p q) :
    (Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc).l2NormSq u =
      (2 : ℝ) ^ n * S87.l2NormSq u := by
  let S := Setting.ofC87 S87 D hD hΩ_sub z₀ hz₀ Vr hz₀_Vr r hr hpsc
  change ∫ z in S87.Ω, S87.fiberNormSq z (u z) ∂S.dVg =
    (2 : ℝ) ^ n * ∫ z in S87.Ω, S87.fiberNormSq z (u z) ∂S87.dVg
  rw [Setting.dVg_ofC87, MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end BridgeC87

end Catlin.C83.W9

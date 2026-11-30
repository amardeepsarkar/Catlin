import Catlin.Standard.FourierSobolev.KN.CommutatorQ1

/-!
# Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2

Fixed-`δ` `L²(Ω, dV_g)` facts for the localized tangential Bessel operator
`T = TangentialBesselOp.locFormTanBessel S sys r δ m χ` and its metric adjoint
`CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ` (`lib-p10-kn-tanBesselFixedDeltaL2`).

## Main statements

* `locFormTanBessel_l2_package` (F1): at fixed `δ > 0`, `T` maps `L²` boundedly into `L²` and is
  linear up to `dV_g`-null sets on `Ω`.
* `tanBesselMetricAdjoint_l2_package` (F1*): the same for the metric adjoint.
* `locFormTanBessel_tildeCoeff_tendsto` (F3): `L²` continuity of the chart coefficients
  `(T u)~_{IJ}` along `L²`-convergent sequences.
* `tangentialNormSq_le_of_tendsto_coeff` (F4): lower semicontinuity of `|||·|||_s²` under `L²`
  convergence of all chart coefficients.

At fixed `δ > 0` the multiplier `Λ_tan^{r,δ,m}` is `L²(H₋)`-bounded (bounded symbol) and, by its
symmetry `tanBesselL2_symm_halfSpace`, linear up to null sets; `T` is a composition of cutoffs,
the chart change of variables `Ψ` on `tsupport χ` and this multiplier. F4 uses
`tanBesselReg_bounds` (part 2): `|||f|||_s² = sup_{δ>0} ‖Λ_tan^{s,δ,m} f‖²_{L²(H₋)}`, a supremum of
`L²`-continuous functionals.

The chart-`L²` helpers below are verbatim private copies of the `Helpers` section of
`Catlin/Standard/FourierSobolev/KN/CommutatorQ1.lean` (where they are private), except that
`memLp_tildeCoeff_of_compact_cutoff` is restated with the constant `k0` chosen uniformly in `v`.
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta

section Helpers

private lemma halfSpaceOpen_eq (n : ℕ) :
    C83.W9.HalfSpaceOpen n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) := by
  ext y
  simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]

private lemma measurableSet_halfSpaceOpen (n : ℕ) :
    MeasurableSet (C83.W9.HalfSpaceOpen n) := by
  rw [halfSpaceOpen_eq]
  exact MeasurableSet.univ.prod measurableSet_Iio

private lemma volume_restrict_halfSpaceOpen (n : ℕ) :
    (volume : Measure (C87.ChartSpace n)).restrict (C83.W9.HalfSpaceOpen n) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))) := by
  rw [halfSpaceOpen_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma memLp_sq_norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ a : α, ‖f a‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
    eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ℂ} (hf : MemLp f p μ) :
    MemLp (fun a => starRingEnd ℂ (f a)) p μ :=
  MemLp.of_le_mul (c := 1) hf (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a => by simp)

private lemma cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (z : Cn n) :
    ‖(C87.cnToChartCLE hn z).1‖ ^ 2 + ‖(C87.cnToChartCLE hn z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  let term : ℕ → ℝ := fun α =>
    if h : α / 2 < n then
      if α % 2 = 0 then (z.ofLp ⟨α / 2, h⟩).re else (z.ofLp ⟨α / 2, h⟩).im
    else 0
  have hterm_even : ∀ k : ℕ, (hk : k < n) → term (2 * k) = (z.ofLp ⟨k, hk⟩).re := by
    intro k hk
    have hdiv : (2 * k) / 2 = k := by omega
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [term, hdiv, hk, hmod]
  have hterm_odd : ∀ k : ℕ, (hk : k < n) → term (2 * k + 1) = (z.ofLp ⟨k, hk⟩).im := by
    intro k hk
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [term, hdiv, hk, hmod]
  have hc_sq : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    calc w.re ^ 2 + w.im ^ 2 = Complex.normSq w := by simp [Complex.normSq_apply, sq]
      _ = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have h1 : ‖(C87.cnToChartCLE hn z).1‖ ^ 2 = ∑ α ∈ Finset.range (2 * n - 1), term α ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun α => term α ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hdiv : i.1 / 2 < n := by omega
    change ((if i.1 % 2 = 0 then (z.ofLp ⟨i.1 / 2, hdiv⟩).re else (z.ofLp ⟨i.1 / 2, hdiv⟩).im)) ^ 2 =
      term i.1 ^ 2
    simp only [term, hdiv, ↓reduceDIte]
  have h2 : ‖(C87.cnToChartCLE hn z).2‖ ^ 2 = (z.ofLp ⟨n - 1, by omega⟩).im ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have h2n : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hpair : ∀ k : ℕ, k ≤ m →
      (∑ α ∈ Finset.range (2 * k), term α ^ 2) =
        ∑ j ∈ Finset.range k,
          (if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ m := by omega
      have hk_lt : k < m + 1 := by omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih hk_le, Finset.sum_range_succ, dite_eq_left hk_lt]
      rw [hterm_even k hk_lt, hterm_odd k hk_lt, add_assoc, hc_sq]
  rw [h1, h2, h2n, Finset.sum_range_succ, hpair m le_rfl, hterm_even m (Nat.lt_succ_self m)]
  have hlast_eq : (∑ j ∈ Finset.range m, if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0) +
      ((z.ofLp ⟨m, Nat.lt_succ_self m⟩).re ^ 2 + (z.ofLp ⟨m + 1 - 1, by omega⟩).im ^ 2) =
      ∑ j ∈ Finset.range (m + 1), if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0 := by
    rw [Finset.sum_range_succ, dite_eq_left (Nat.lt_succ_self m)]
    congr 1
    exact hc_sq (z.ofLp ⟨m, Nat.lt_succ_self m⟩)
  have hnorm_z : ‖z‖ ^ 2 = ∑ j ∈ Finset.range (m + 1),
      if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0 := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Fin.sum_univ_eq_sum_range (fun j => if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  calc (∑ j ∈ Finset.range m, if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0) +
        (z.ofLp ⟨m, Nat.lt_succ_self m⟩).re ^ 2 +
        (z.ofLp ⟨m + 1 - 1, by omega⟩).im ^ 2
      = (∑ j ∈ Finset.range m, if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0) +
        ((z.ofLp ⟨m, Nat.lt_succ_self m⟩).re ^ 2 +
          (z.ofLp ⟨m + 1 - 1, by omega⟩).im ^ 2) := by ring
    _ = ∑ j ∈ Finset.range (m + 1), if hj : j < m + 1 then ‖z.ofLp ⟨j, hj⟩‖ ^ 2 else 0 := hlast_eq
    _ = ‖z‖ ^ 2 := hnorm_z.symm

private lemma measurePreserving_cnToChartCLE {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (C87.cnToChartCLE hn) volume volume :=
  Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq
    (C87.cnToChartCLE hn) (cnToChartCLE_norm_sq hn)

private lemma isAddHaar_chartSpace (n : ℕ) :
    (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsAddLeftInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance }

private lemma frameMatrix_det_ne_zero {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc) :
    (C87.frameMatrix (fun a => sys.L a z)).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private lemma ofCoeff_smul_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (c : ℂ) (f : PQForm n p q) (z : Cn n) :
    c • (sys.ofCoeff f z) = sys.ofCoeff (fun w => c • f w) z := by
  change c • C87.ofFrameCoeff (fun a => sys.L a z) (f z) =
    C87.ofFrameCoeff (fun a => sys.L a z) (c • f z)
  dsimp [C87.ofFrameCoeff]
  exact (Standard.Algebra.exteriorMap_smul _ _ c (f z)).symm

private lemma coeffIJ_ofCoeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff c) I J z = (c z).coeff I J := by
  change (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))).coeff I J = (c z).coeff I J
  rw [C87.frameCoeff_ofFrameCoeff (frameMatrix_det_ne_zero sys hz)]

private lemma coeffIJ_ofCoeff_pqForm {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff (PQForm.ofCoeff c)) I J z = c I J z := by
  rw [coeffIJ_ofCoeff sys hz]
  exact congrFun (PQForm.coeff_ofCoeff c I J) z

private lemma formFiber_ext_coeff {n p q : ℕ} {f g : FormFiber n p q}
    (h : ∀ I J, f.coeff I J = g.coeff I J) : f = g := by
  ext ⟨I, J⟩
  exact h I J

private lemma ofCoeff_eq_of_eq_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {f g : PQForm n p q} {z : Cn n} (h : f z = g z) :
    sys.ofCoeff f z = sys.ofCoeff g z := by
  change C87.ofFrameCoeff (fun a => sys.L a z) (f z) =
    C87.ofFrameCoeff (fun a => sys.L a z) (g z)
  rw [h]

private lemma ofCoeff_zero_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {f : PQForm n p q} {z : Cn n} (hz : f z = 0) :
    sys.ofCoeff f z = 0 := by
  change C87.ofFrameCoeff (fun a => sys.L a z) (f z) = 0
  rw [hz]
  exact Standard.Algebra.exteriorMap_zero _ _

private lemma ofCoeff_pqForm_eq_zero_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    {z : Cn n} (hc : ∀ I J, c I J z = 0) :
    sys.ofCoeff (PQForm.ofCoeff c) z = 0 := by
  refine ofCoeff_zero_at sys (formFiber_ext_coeff fun I J => ?_)
  change (PQForm.ofCoeff c).coeff I J z = (0 : FormFiber n p q).coeff I J
  rw [PQForm.coeff_ofCoeff, hc I J]
  rfl

private lemma coframeCoeff_smul {n p q : ℕ} (om : Fin n → Cn n) (c : ℂ) (f : FormFiber n p q) :
    C83.W9.coframeCoeff om (c • f) = c • C83.W9.coframeCoeff om f := by
  unfold C83.W9.coframeCoeff
  exact C87.frameCoeff_smul _ c f

private lemma vanishesNormalAt_smul {n p q : ℕ} {S : C83.W9.Setting n} {z : Cn n}
    (c : ℂ) {f : FormFiber n p q} (hf : C83.W9.VanishesNormalAt S z f) :
    C83.W9.VanishesNormalAt S z (c • f) := by
  intro om hom I J hJ
  rw [coframeCoeff_smul, FormFiber.coeff_smul, hf om hom I J hJ, mul_zero]

private lemma eventuallyEq_iteratedFDeriv_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  induction m generalizing x with
  | zero => ext _; simp [hfg.eq_of_nhds]
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    exact Filter.EventuallyEq.fderiv_eq ((eventually_eventually_nhds.mpr hfg).mono fun y hy => ih hy)

private lemma ckInterClosureW9_add {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Df + Dg, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hxf : ContDiffAt ℝ m f x := (hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  have hxg : ContDiffAt ℝ m g x := (hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  rw [Pi.add_apply, hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hxf hxg]

private lemma ckInterClosureW9_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {u : E → F}
    (hu : C83.W9.CkInterClosureW9 (k + 1) I O u) :
    ∃ u₁ : E → (E →L[ℝ] F), C83.W9.CkInterClosureW9 k I O u₁ ∧
      ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hu.2.2 1 (by omega) (by omega)
  let u₁ : E → (E →L[ℝ] F) := fun y => continuousMultilinearCurryFin1 ℝ E F (D₁ y)
  have hu₁_eq : ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
    intro x hx
    dsimp [u₁]
    rw [hD₁_eq x hx]
    ext v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hu₁_cd : ContDiffOn ℝ k u₁ (O ∩ I) := by
    have hfd_cd : ContDiffOn ℝ k (fderiv ℝ u) (O ∩ I) := by
      rw [(hO.inter hI).contDiffOn_iff]
      intro x hx
      exact (hu.1.contDiffAt ((hO.inter hI).mem_nhds hx)).fderiv_right
        (by norm_cast : (k : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞))
    exact hfd_cd.congr fun x hx => hu₁_eq x hx
  have hu₁_cont : ContinuousOn u₁ (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD₁_cont
  refine ⟨u₁, ⟨hu₁_cd, hu₁_cont, fun m hm1 hmk => ?_⟩, hu₁_eq⟩
  obtain ⟨Dm₁, hDm₁_cont, hDm₁_eq⟩ := hu.2.2 (m + 1) (by omega) (by omega)
  let Dm : E → E [×m]→L[ℝ] (E →L[ℝ] F) := fun y =>
    continuousMultilinearCurryRightEquiv' ℝ m E F (Dm₁ y)
  refine ⟨Dm, (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm₁_cont,
    fun x hx => ?_⟩
  dsimp [Dm]
  rw [hDm₁_eq x hx, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hev : fderiv ℝ u =ᶠ[𝓝 x] u₁ := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hu₁_eq z hz).symm⟩
  exact eventuallyEq_iteratedFDeriv_eq m hev

private lemma ckInterClosureW9_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ) :
    ∀ {G₁ G₂ G₃ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {g₁ : E → G₁} {g₂ : E → G₂},
      ContDiffOn ℝ ∞ g₁ O → C83.W9.CkInterClosureW9 k I O g₂ →
      C83.W9.CkInterClosureW9 k I O (fun y => B (g₁ y) (g₂ y)) := by
  induction k with
  | zero =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      B.continuous₂.comp_continuousOn ((hg₁.continuousOn.mono Set.inter_subset_left).prodMk hg₂.2.1)
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) := by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact B.continuous₂.comp_continuousOn
        ((hg₁.continuousOn.mono Set.inter_subset_left).prodMk (contDiffOn_zero.mp hg₂.1))
    exact ⟨hcd0, hcont, fun m hm1 hm0 => absurd (hm1.trans hm0) (by decide)⟩
  | succ k ih =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) :=
      ((B.contDiff.comp_contDiffOn (hg₁.mono Set.inter_subset_left)).of_le
        (WithTop.coe_le_coe.mpr le_top)).clm_apply hg₂.1
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      (B.continuous.comp_continuousOn (hg₁.continuousOn.mono Set.inter_subset_left)).clm_apply hg₂.2.1
    obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv hI hO hg₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : (E →L[ℝ] G₁) →L[ℝ] G₂ →L[ℝ] (E →L[ℝ] G₃) :=
      ((ContinuousLinearMap.compL ℝ E G₁ G₃).flip).bilinearComp
        (ContinuousLinearMap.id ℝ (E →L[ℝ] G₁)) B.flip
    have ht1 : C83.W9.CkInterClosureW9 k I O (fun y => B₁ (g₁ y) (u₁ y)) :=
      ih B₁ hg₁ hu₁_ck
    have ht2 : C83.W9.CkInterClosureW9 k I O (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y)) :=
      ih B₂ (hg₁.fderiv_of_isOpen hO le_rfl)
        ⟨hg₂.1.of_le (by norm_cast; omega), hg₂.2.1, fun m hm1 hmk => hg₂.2.2 m hm1 (by omega)⟩
    have hsum := ckInterClosureW9_add hI hO ht1 ht2
    let D_sum : E → E →L[ℝ] G₃ :=
      (fun y => B₁ (g₁ y) (u₁ y)) + (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y))
    have hD_sum_eq : ∀ x ∈ O ∩ I, D_sum x = fderiv ℝ (fun y => B (g₁ y) (g₂ y)) x := by
      intro x hx
      have hg₁_da : DifferentiableAt ℝ g₁ x :=
        (hg₁.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx.1)
      have hg₂_da : DifferentiableAt ℝ g₂ x :=
        (hg₂.1.differentiableOn (by norm_cast)).differentiableAt ((hO.inter hI).mem_nhds hx)
      have hfd1 : HasFDerivAt (fun y => B (g₁ y)) (B.comp (fderiv ℝ g₁ x)) x :=
        (B.hasFDerivAt).comp x hg₁_da.hasFDerivAt
      have hfd_tot := hfd1.clm_apply hg₂_da.hasFDerivAt
      rw [hfd_tot.fderiv]
      ext v
      dsimp [D_sum, B₁, B₂]
      rw [hu₁_eq x hx]
      simp
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    rcases m with _ | m'
    · exact absurd hm1 (by omega)
    · by_cases hm0 : m' = 0
      · subst hm0
        refine ⟨fun y => (continuousMultilinearCurryFin1 ℝ E G₃).symm (D_sum y),
          (continuousMultilinearCurryFin1 ℝ E G₃).symm.continuous.comp_continuousOn hsum.2.1,
          fun x hx => ?_⟩
        dsimp only
        rw [hD_sum_eq x hx]
        symm
        rw [← (continuousMultilinearCurryFin1 ℝ E G₃).symm_apply_apply (iteratedFDeriv ℝ 1 _ x)]
        congr 1
        ext v
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rfl
      · have hm'_ge1 : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        obtain ⟨Dm', hDm'_cont, hDm'_eq⟩ := hsum.2.2 m' hm'_ge1 (by omega)
        refine ⟨fun y => (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm (Dm' y),
          (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm.continuous.comp_continuousOn hDm'_cont,
          fun x hx => ?_⟩
        dsimp only
        rw [hDm'_eq x hx, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        congr 1
        have hev : fderiv ℝ (fun y => B (g₁ y) (g₂ y)) =ᶠ[𝓝 x] D_sum :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hD_sum_eq z hz).symm⟩
        exact eventuallyEq_iteratedFDeriv_eq m' hev.symm

private noncomputable def realSmulCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ →L[ℝ] E →L[ℝ] E :=
  LinearMap.mkContinuous₂ (LinearMap.lsmul ℝ E) 1 fun r v => by
    rw [one_mul, LinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]

private lemma smoothOnClosureW9_smul_real {n p q : ℕ} (S : C83.W9.Setting n)
    {η : Cn n → ℝ} (hη : ContDiff ℝ ∞ η) {u : PQForm n p q}
    (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (fun z => (η z : ℂ) • u z) := by
  have heq : (fun z => (η z : ℂ) • u z) = fun z =>
      realSmulCLM (FormFiber n p q) (η z) (u z) := by
    ext z i
    simp [realSmulCLM, Complex.real_smul]
  rw [heq]
  intro k
  exact ckInterClosureW9_bilinear S.isOpen_Ω isOpen_univ k
    (realSmulCLM (FormFiber n p q)) hη.contDiffOn (hu k)

private lemma contDiff_tildeKappa_cutoff_helpers {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {ψ : Cn n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ U) :
    open Classical in
    let κ_mul : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z * sys.tildeKappa (sys.Ψ z) else 0
    let κ_div : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z / sys.tildeKappa (sys.Ψ z) else 0
    ContDiff ℝ ∞ κ_mul ∧ HasCompactSupport κ_mul ∧ tsupport κ_mul ⊆ U ∧
    ContDiff ℝ ∞ κ_div ∧ HasCompactSupport κ_div ∧ tsupport κ_div ⊆ U := by
  open Classical in
  intro κ_mul κ_div
  let W : Set (Cn n) := (tsupport ψ)ᶜ
  have hW : IsOpen W := (isClosed_tsupport ψ).isOpen_compl
  have hcover : sys.Uc ∪ W = Set.univ := by
    ext z
    by_cases hz : z ∈ tsupport ψ
    · simp [hU_sub (hψ_sub hz)]
    · simp [W, hz]
  have hcontDiff_cover : ∀ (f : Cn n → ℝ), ContDiffOn ℝ ∞ f sys.Uc → ContDiffOn ℝ ∞ f W →
      ContDiff ℝ ∞ f := by
    intro f hf1 hf2
    rw [← contDiffOn_univ, ← hcover]
    exact ((sys.isOpen_Uc.union hW).contDiffOn_iff).mpr fun z hz => by
      rcases hz with hzU | hzW
      · exact (hf1.contDiffAt (sys.isOpen_Uc.mem_nhds hzU)).contDiffWithinAt
      · exact (hf2.contDiffAt (hW.mem_nhds hzW)).contDiffWithinAt
  have htk_cd : ContDiffOn ℝ ∞ (fun z => sys.tildeKappa (sys.Ψ z)) sys.Uc :=
    sys.contDiffOn_tildeKappa.comp sys.smooth_Ψ (Set.mapsTo_image sys.Ψ sys.Uc)
  have htk_ne : ∀ z ∈ sys.Uc, sys.tildeKappa (sys.Ψ z) ≠ 0 := fun z hz =>
    (sys.tildeKappa_pos ⟨z, hz, rfl⟩).ne'
  have hmul_cd : ContDiff ℝ ∞ κ_mul := by
    refine hcontDiff_cover κ_mul ?_ ?_
    · exact ((hψ_cd.contDiffOn).mul htk_cd).congr fun z hz => by simp [κ_mul, hz]
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun z hz => ?_
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [κ_mul, hψ0]
  have hdiv_cd : ContDiff ℝ ∞ κ_div := by
    refine hcontDiff_cover κ_div ?_ ?_
    · exact ((hψ_cd.contDiffOn).div htk_cd htk_ne).congr fun z hz => by simp [κ_div, hz]
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun z hz => ?_
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [κ_div, hψ0]
  have hmul_ts : tsupport κ_mul ⊆ tsupport ψ :=
    closure_minimal (fun z hz => by
      by_contra hnot
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by simp [κ_mul, hψ0])) (isClosed_tsupport ψ)
  have hdiv_ts : tsupport κ_div ⊆ tsupport ψ :=
    closure_minimal (fun z hz => by
      by_contra hnot
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by simp [κ_div, hψ0])) (isClosed_tsupport ψ)
  have hmul_cs : HasCompactSupport κ_mul :=
    hψ_cs.of_isClosed_subset (isClosed_tsupport κ_mul) hmul_ts
  have hdiv_cs : HasCompactSupport κ_div :=
    hψ_cs.of_isClosed_subset (isClosed_tsupport κ_div) hdiv_ts
  exact ⟨hmul_cd, hmul_cs, hmul_ts.trans hψ_sub, hdiv_cd, hdiv_cs, hdiv_ts.trans hψ_sub⟩

private lemma dpqW9_smul_real_cutoff {n p q : ℕ} {S : C83.W9.Setting n}
    {V : Set (Cn n)} {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    {φ : PQForm n p q} (hφ : φ ∈ C83.W9.DpqW9 S V p q) :
    (fun z => (η z : ℂ) • φ z) ∈ C83.W9.DpqW9 S V p q := by
  rcases hφ with ⟨hq1, hqn, hφ_sm, ⟨K, hK_comp, hK_sub, hK_van⟩, hφ_bc⟩
  refine ⟨hq1, hqn, smoothOnClosureW9_smul_real S hη_cd hφ_sm,
    ⟨K, hK_comp, hK_sub, fun z hzΩ hzK => ?_⟩,
    fun z hz => vanishesNormalAt_smul (η z : ℂ) (hφ_bc z hz)⟩
  dsimp only
  rw [hK_van z hzΩ hzK, smul_zero]

private lemma continuous_frameCoeff_coeff {n p q : ℕ} (I : MultiIdx n p) (J : MultiIdx n q) :
    Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
      (C87.frameCoeff pr.1 pr.2).coeff I J := by
  change Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
    ∑ I', ∑ J', pr.2.coeff I' J' *
      ((C87.frameMatrix pr.1).submatrix I'.toTuple I.toTuple).det *
      (((C87.frameMatrix pr.1).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det
  refine continuous_finsetSum _ fun I' _ => continuous_finsetSum _ fun J' _ => ?_
  have hc : Continuous fun pr : (Fin n → Cn n) × FormFiber n p q => pr.2.coeff I' J' :=
    (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I', J')).comp continuous_snd
  have hm1 : Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
      ((C87.frameMatrix pr.1).submatrix I'.toTuple I.toTuple).det := by
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    change Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
      (pr.1 (I.toTuple b)).ofLp (I'.toTuple a)
    have h1 : Continuous fun pr : (Fin n → Cn n) × FormFiber n p q => pr.1 (I.toTuple b) :=
      (continuous_apply (I.toTuple b)).comp continuous_fst
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (I'.toTuple a)).comp h1
  have hm2 : Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
      (((C87.frameMatrix pr.1).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det := by
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    change Continuous fun pr : (Fin n → Cn n) × FormFiber n p q =>
      starRingEnd ℂ ((pr.1 (J.toTuple b)).ofLp (J'.toTuple a))
    have h1 : Continuous fun pr : (Fin n → Cn n) × FormFiber n p q => pr.1 (J.toTuple b) :=
      (continuous_apply (J.toTuple b)).comp continuous_fst
    exact continuous_star.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (J'.toTuple a)).comp h1)
  exact (hc.mul hm1).mul hm2

private lemma continuousOn_kappa {n : ℕ} (S : C83.W9.Setting n) :
    ContinuousOn S.kappa (closure S.Ω) := by
  have hG_cont : Continuous fun z : S.Nhd => S.G z.1 := continuous_matrix fun j k =>
    continuousOn_iff_continuous_domRestrict.mp (S.smooth_G j k).continuousOn
  have hdet : ContinuousOn (fun z => (S.G z).det) S.Nhd :=
    continuousOn_iff_continuous_domRestrict.mpr (Continuous.matrix_det hG_cont)
  have hre : ContinuousOn (fun z => (S.G z).det.re) (closure S.Ω) :=
    Complex.continuous_re.comp_continuousOn (hdet.mono S.closure_sub_Nhd)
  unfold C83.W9.Setting.kappa C87.metricDensity
  exact continuousOn_const.mul hre

private lemma aesm_tildeCoeff_of_compact_cutoff {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) {v : PQForm n p q} (hv : C83.W9.MemL2Form S v)
    (hv_van : ∀ z ∈ S.Ω, z ∉ K → v z = 0) :
    ∀ I J, MeasureTheory.AEStronglyMeasurable (C83.W9.tildeCoeff sys v I J) MeasureTheory.volume := by
  classical
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hInj_Uc : Set.InjOn sys.Ψ sys.Uc := fun z₁ hz₁ z₂ hz₂ h => by
    have := congrArg sys.Ψinv h
    rwa [sys.left_inv z₁ hz₁, sys.left_inv z₂ hz₂] at this
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hΨS₀_eq_inv : ∀ y ∈ sys.Ψ '' S₀, Function.invFunOn sys.Ψ S₀ y = sys.Ψinv y := by
    rintro y ⟨z, hz, rfl⟩
    have hy_mem : sys.Ψ z ∈ sys.Ψ '' S₀ := ⟨z, hz, rfl⟩
    have hinv_mem : Function.invFunOn sys.Ψ S₀ (sys.Ψ z) ∈ S₀ := Function.invFunOn_mem hy_mem
    have hinv_eq : sys.Ψ (Function.invFunOn sys.Ψ S₀ (sys.Ψ z)) = sys.Ψ z :=
      Function.invFunOn_eq hy_mem
    rw [hInj_Uc (hS₀_sub hinv_mem) (hS₀_sub hz) hinv_eq, sys.left_inv z (hS₀_sub hz)]
  have hΨ_img_S₀ : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hΨ_van : ∀ I J y, y ∈ C83.W9.HalfSpaceOpen n → y ∉ sys.Ψ '' (S.Ω ∩ K) →
      C83.W9.tildeCoeff sys v I J y = 0 := by
    intro I J y hyH hy_not
    unfold C83.W9.tildeCoeff
    split_ifs with hcond
    · rcases hcond with ⟨⟨z, hzUc, hzΨ⟩, _⟩
      have hz_inv : sys.Ψinv y = z := by rw [← hzΨ, sys.left_inv z hzUc]
      have hzΩ : z ∈ S.Ω := by
        rw [S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r z hzUc, hzΨ]
        exact hyH
      have hz_notK : z ∉ K := fun hzK => hy_not ⟨z, ⟨hzΩ, hzK⟩, hzΨ⟩
      have hv0 : v (sys.Ψinv y) = 0 := by rw [hz_inv]; exact hv_van z hzΩ hz_notK
      change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (v (sys.Ψinv y))).coeff I J = 0
      rw [hv0, ← zero_smul ℂ (0 : FormFiber n p q), C87.frameCoeff_smul, zero_smul]
      simp [FormFiber.coeff]
    · rfl
  have hae_vol : AEStronglyMeasurable v (volume.restrict S₀) := by
    have hac : volume.restrict S.Ω ≪ S.dVg.restrict S.Ω :=
      Measure.AbsolutelyContinuous.mk fun s _ hs0 => by
        have h1 : ∀ᵐ z ∂(S.dVg.restrict S.Ω), z ∉ s := ae_iff.mpr (by simpa using hs0)
        rw [W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S] at h1
        simpa [ae_iff] using h1
    exact (hv.1.mono_ac hac).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hcoeff_meas : ∀ I J,
      AEStronglyMeasurable (fun z => sys.coeffIJ v I J z) (volume.restrict S₀) := by
    intro I J
    change AEStronglyMeasurable (fun z =>
      ∑ I', ∑ J', (v z).coeff I' J' *
        ((C87.frameMatrix (fun a => sys.L a z)).submatrix I'.toTuple I.toTuple).det *
        (((C87.frameMatrix (fun a => sys.L a z)).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det)
      (volume.restrict S₀)
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun I' _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun J' _ => ?_
    have hc : AEStronglyMeasurable (fun z => (v z).coeff I' J') (volume.restrict S₀) :=
      (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I', J')).comp_aestronglyMeasurable hae_vol
    have hL_cont : ∀ a, Continuous (fun z : S₀ => sys.L a z.1) := fun a =>
      continuousOn_iff_continuous_domRestrict.mp ((sys.smooth_L a).continuousOn.mono hS₀_sub)
    have hm1 : AEStronglyMeasurable (fun z =>
        ((C87.frameMatrix (fun a => sys.L a z)).submatrix I'.toTuple I.toTuple).det)
        (volume.restrict S₀) := by
      have hmat : Continuous fun z : S₀ =>
          (C87.frameMatrix (fun a => sys.L a z.1)).submatrix I'.toTuple I.toTuple :=
        continuous_matrix fun a b =>
          (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (I'.toTuple a)).comp (hL_cont (I.toTuple b))
      have hdet_on : ContinuousOn (fun z =>
          ((C87.frameMatrix (fun a => sys.L a z)).submatrix I'.toTuple I.toTuple).det) S₀ :=
        continuousOn_iff_continuous_domRestrict.mpr (Continuous.matrix_det hmat)
      exact hdet_on.aestronglyMeasurable hS₀_meas
    have hm2 : AEStronglyMeasurable (fun z =>
        (((C87.frameMatrix (fun a => sys.L a z)).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det)
        (volume.restrict S₀) := by
      have hmat : Continuous fun z : S₀ =>
          ((C87.frameMatrix (fun a => sys.L a z.1)).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple :=
        continuous_matrix fun a b => continuous_star.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (J'.toTuple a)).comp (hL_cont (J.toTuple b)))
      have hdet_on : ContinuousOn (fun z =>
          (((C87.frameMatrix (fun a => sys.L a z)).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det) S₀ :=
        continuousOn_iff_continuous_domRestrict.mpr (Continuous.matrix_det hmat)
      exact hdet_on.aestronglyMeasurable hS₀_meas
    exact (hc.mul hm1).mul hm2
  intro I J
  let e := C87.cnToChartCLE S.hn
  let Φ₀ : C87.ChartSpace n → C87.ChartSpace n := fun x => sys.Ψ (e.symm x)
  let Ψ₀ : C87.ChartSpace n → C87.ChartSpace n := fun y => e (sys.Ψinv y)
  let W₀ : Set (C87.ChartSpace n) := e '' sys.Uc
  let S₀' : Set (C87.ChartSpace n) := e '' S₀
  have hW₀ : IsOpen W₀ := e.toHomeomorph.isOpenMap _ sys.isOpen_Uc
  have hS₀'_meas : MeasurableSet S₀' :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS₀_meas
  have hS₀'_sub : S₀' ⊆ W₀ := Set.image_mono hS₀_sub
  have hS₀'_pre : e.symm ⁻¹' S₀ = S₀' := by
    ext x
    constructor
    · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  have hmp_symm : MeasurePreserving e.symm (volume.restrict S₀') (volume.restrict S₀) := by
    have h1 := (MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
      (measurePreserving_cnToChartCLE S.hn)).restrict_preimage hS₀_meas
    simpa [hS₀'_pre] using h1
  have hF_meas : AEStronglyMeasurable (fun x => sys.coeffIJ v I J (e.symm x))
      (volume.restrict S₀') :=
    (hcoeff_meas I J).comp_measurePreserving hmp_symm
  have hΦ₀ : DifferentiableOn ℝ Φ₀ W₀ :=
    (sys.smooth_Ψ.differentiableOn (by simp)).comp e.symm.differentiable.differentiableOn
      (by rintro x ⟨z, hz, rfl⟩; simpa using hz)
  have hΨ₀ : ContinuousOn Ψ₀ (Φ₀ '' W₀) := by
    have himg : Φ₀ '' W₀ = sys.Ψ '' sys.Uc := by
      ext y; constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [Φ₀]⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨e z, ⟨z, hz, rfl⟩, by simp [Φ₀]⟩
    rw [himg]
    exact e.continuous.comp_continuousOn sys.smooth_Ψinv.continuousOn
  have hInj₀ : Set.InjOn Φ₀ W₀ := by
    rintro x₁ ⟨z₁, hz₁, rfl⟩ x₂ ⟨z₂, hz₂, rfl⟩ h
    simp only [Φ₀, ContinuousLinearEquiv.symm_apply_apply] at h ⊢
    rw [hInj_Uc hz₁ hz₂ h]
  have hLeft₀ : ∀ x ∈ W₀, Ψ₀ (Φ₀ x) = x := by
    rintro x ⟨z, hz, rfl⟩
    simp [Φ₀, Ψ₀, hLeft z hz]
  have := isAddHaar_chartSpace n
  have hpw := Catlin.Standard.Calculus.ChangeOfVariables.aestronglyMeasurable_piecewise_invFunOn
    volume hW₀ hΦ₀ hΨ₀ hInj₀ hLeft₀ hS₀'_meas hS₀'_sub hF_meas
  have himg_S₀ : Φ₀ '' S₀' = sys.Ψ '' S₀ := by
    ext w; constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [Φ₀]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨e z, ⟨z, hz, rfl⟩, by simp [Φ₀]⟩
  have hpw2 : AEStronglyMeasurable (fun y : C87.ChartSpace n =>
      if y ∈ sys.Ψ '' S₀ then sys.coeffIJ v I J (Function.invFunOn sys.Ψ S₀ y) else 0) volume := by
    refine hpw.congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ sys.Ψ '' S₀
    · have hy' : y ∈ Φ₀ '' S₀' := himg_S₀.symm ▸ hy
      simp only [hy, hy', ↓reduceIte]
      rcases hy with ⟨z, hz, rfl⟩
      have hy_mem : sys.Ψ z ∈ sys.Ψ '' S₀ := ⟨z, hz, rfl⟩
      have hzW : e z ∈ W₀ := ⟨z, hS₀_sub hz, rfl⟩
      have hinv1 : Function.invFunOn Φ₀ S₀' (sys.Ψ z) ∈ S₀' := Function.invFunOn_mem hy'
      have hinv1_eq : Φ₀ (Function.invFunOn Φ₀ S₀' (sys.Ψ z)) = sys.Ψ z := Function.invFunOn_eq hy'
      have hinv2 : Function.invFunOn sys.Ψ S₀ (sys.Ψ z) ∈ S₀ := Function.invFunOn_mem hy_mem
      have hinv2_eq : sys.Ψ (Function.invFunOn sys.Ψ S₀ (sys.Ψ z)) = sys.Ψ z := Function.invFunOn_eq hy_mem
      have h_e1 := hInj₀ (hS₀'_sub hinv1) hzW (by simpa [Φ₀] using hinv1_eq)
      have h_z2 := hInj_Uc (hS₀_sub hinv2) (hS₀_sub hz) hinv2_eq
      rw [h_e1, h_z2]
      simp
    · have hy' : y ∉ Φ₀ '' S₀' := fun h => hy (himg_S₀ ▸ h)
      simp [hy, hy']
  have hslice_eq : (fun y : C87.ChartSpace n =>
      if y ∈ sys.Ψ '' S₀ then sys.coeffIJ v I J (Function.invFunOn sys.Ψ S₀ y) else 0) =ᵐ[volume]
      C83.W9.tildeCoeff sys v I J := by
    have hnull : volume {y : C87.ChartSpace n | y.2 = 0} = 0 := by
      rw [Measure.volume_eq_prod]
      have heq : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
        ext y; simp
      rw [heq, Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [Set.mem_ofPred_eq] at hy ⊢
    by_contra hy0
    apply hy
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hyH : y ∈ C83.W9.HalfSpaceOpen n := hlt
      by_cases hyimg : y ∈ sys.Ψ '' S₀
      · have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hyimg
        simp [hyimg, hΨS₀_eq_inv y hyimg, C83.W9.tildeCoeff, hyUc, hlt.le]
      · simp [hyimg, hΨ_van I J y hyH hyimg]
    · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => not_le.mpr (hΨ_img_S₀ h) hgt.le
      have hnotle : ¬ y.2 ≤ 0 := not_le.mpr hgt
      simp [C83.W9.tildeCoeff, hy_not_img, hnotle]
  exact hpw2.congr hslice_eq

private lemma memLp_tildeCoeff_of_compact_cutoff {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ k0 : ℝ, 0 < k0 ∧
      (∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y) ∧
      ∀ v : PQForm n p q, C83.W9.MemL2Form S v → (∀ z ∈ S.Ω, z ∉ K → v z = 0) →
      (∀ I J,
        MeasureTheory.MemLp (C83.W9.tildeCoeff sys v I J) 2
          (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        MeasureTheory.MemLp (C83.W9.tildeCoeff sys v I J) 2 MeasureTheory.volume ∧
        ∀ y ∈ C83.W9.HalfSpaceOpen n, y ∉ sys.Ψ '' (S.Ω ∩ K) →
          C83.W9.tildeCoeff sys v I J y = 0) ∧
      ∑ a : FormIdx n p q,
        (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) ≤
          ENNReal.ofReal k0⁻¹ * ENNReal.ofReal (S.l2NormSq v) := by
  classical
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hImg_sub : sys.Ψ '' (closure S.Ω ∩ K) ⊆ sys.Ψ '' sys.Uc := Set.image_mono hKcl_sub
  obtain ⟨k0, hk0_pos, hk0⟩ : ∃ k0 : ℝ, 0 < k0 ∧
      ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y := by
    by_cases hne : (sys.Ψ '' (closure S.Ω ∩ K)).Nonempty
    · obtain ⟨y₀, hy₀, hy₀_min⟩ :=
        hImg_comp.exists_isMinOn hne (sys.contDiffOn_tildeKappa.continuousOn.mono hImg_sub)
      exact ⟨sys.tildeKappa y₀, sys.tildeKappa_pos (hImg_sub hy₀), fun y hy => hy₀_min hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hne⟩
  refine ⟨k0, hk0_pos, hk0, fun v hv hv_van => ?_⟩
  have hΨ_van : ∀ I J y, y ∈ C83.W9.HalfSpaceOpen n → y ∉ sys.Ψ '' (S.Ω ∩ K) →
      C83.W9.tildeCoeff sys v I J y = 0 := by
    intro I J y hyH hy_not
    unfold C83.W9.tildeCoeff
    split_ifs with hcond
    · rcases hcond with ⟨⟨z, hzUc, hzΨ⟩, _⟩
      have hz_inv : sys.Ψinv y = z := by rw [← hzΨ, sys.left_inv z hzUc]
      have hzΩ : z ∈ S.Ω := by
        rw [S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r z hzUc, hzΨ]
        exact hyH
      have hz_notK : z ∉ K := fun hzK => hy_not ⟨z, ⟨hzΩ, hzK⟩, hzΨ⟩
      have hv0 : v (sys.Ψinv y) = 0 := by rw [hz_inv]; exact hv_van z hzΩ hz_notK
      change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (v (sys.Ψinv y))).coeff I J = 0
      rw [hv0, ← zero_smul ℂ (0 : FormFiber n p q), C87.frameCoeff_smul, zero_smul]
      simp [FormFiber.coeff]
    · rfl
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩
    rwa [sys.left_inv z hz]
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  obtain ⟨κ₀, _, hκ₀_pos, _, hκ_bdd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  obtain ⟨c₁, _, hc₁_pos, _, hc_bdd⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
  have hκ_nonneg : ∀ z ∈ S₀, 0 ≤ S.kappa z := fun z hz =>
    le_trans hκ₀_pos.le (hκ_bdd z (subset_closure hz.1)).1
  have hΨ_img_S₀ : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  have htc_meas : ∀ I J, AEStronglyMeasurable (C83.W9.tildeCoeff sys v I J) volume :=
    aesm_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv hv_van
  have hsum_int_S₀ : IntegrableOn (fun z => S.fiberNormSq z (v z)) S₀ S.dVg :=
    hv.2.mono_set Set.inter_subset_left
  have hsum_eq_S₀ : ∀ z ∈ S₀,
      S.fiberNormSq z (v z) = ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2 := by
    intro z hz
    rw [C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq_eq_norm_sq_frameCoeff
      (sys.orthonormal_L (hS₀_sub hz)), EuclideanSpace.norm_sq_eq]
    rfl
  have hint_sum_S₀ : IntegrableOn
      (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2) S₀ S.dVg :=
    hsum_int_S₀.congr_fun (fun z hz => hsum_eq_S₀ z hz) hS₀_meas
  have hint_sum_img : IntegrableOn
      (fun y => sys.tildeKappa y *
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) (sys.Ψ '' S₀) volume := by
    have := isAddHaar_chartSpace n
    have h1 := (Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
      (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
      sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
      (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2)).mp hint_sum_S₀
    refine h1.congr_fun (fun y hy => ?_) hΨ_img_meas
    have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
    have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
    change sys.tildeKappa y * _ = _
    simp only [C83.W9.tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]
  have hint_real_img : IntegrableOn
      (fun y => ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
      (sys.Ψ '' S₀) volume := by
    have haesm_sum : AEStronglyMeasurable
        (fun y => ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
        (volume.restrict (sys.Ψ '' S₀)) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
        ((htc_meas a.1 a.2).norm.pow 2).restrict)
    refine (hint_sum_img.const_mul k0⁻¹).mono' haesm_sum ?_
    filter_upwards [ae_restrict_mem hΨ_img_meas] with y hy
    have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ K) :=
      Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy
    have hκ_ge := hk0 y hy_cl
    have hsum_nn : 0 ≤ ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hsum_nn]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hsum_nn (by rw [inv_mul_eq_div, one_le_div hk0_pos]; exact hκ_ge)
  have hbound_real :
      (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) ≤
        k0⁻¹ * S.l2NormSq v := by
    have h1 : (∫ y in sys.Ψ '' S₀,
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) ≤
        k0⁻¹ * (∫ y in sys.Ψ '' S₀,
          sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_real_img (hint_sum_img.const_mul k0⁻¹) hΨ_img_meas fun y hy => ?_
      have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ K) :=
        Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy
      have hsum_nn : 0 ≤ ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hsum_nn (by rw [inv_mul_eq_div, one_le_div hk0_pos]; exact hk0 y hy_cl)
    have h2 : (∫ y in sys.Ψ '' S₀,
        sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) =
        ∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg := by
      have := isAddHaar_chartSpace n
      have hch := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_real
        (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
        sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
        (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
        (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2)
      rw [← setIntegral_congr_fun hS₀_meas fun z hz => hsum_eq_S₀ z hz] at hch
      rw [C83.W9.Setting.dVg, hch]
      refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
      have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
      have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
      change sys.tildeKappa y * _ = _
      simp only [C83.W9.tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]
      change sys.tildeKappa y * _ = _ * (sys.tildeKappa y)
      ring
    have h3 : (∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg) ≤ S.l2NormSq v := by
      rw [C83.W9.Setting.l2NormSq]
      refine setIntegral_mono_set hv.2 ?_ Set.inter_subset_left.eventuallyLE
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      exact le_trans (mul_nonneg hc₁_pos.le (sq_nonneg _)) (hc_bdd z (subset_closure hz) (v z)).1
    exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hk0_pos.le))
  have h_enorm_eq :
      (∑ a : FormIdx n p q,
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) =
      ENNReal.ofReal
        (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_real_img
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← lintegral_finsetSum' Finset.univ fun a _ =>
      ((htc_meas a.1 a.2).enorm.pow_const 2).restrict]
    have hcongr : (∫⁻ y in C83.W9.HalfSpaceOpen n,
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) =
        ∫⁻ y in sys.Ψ '' S₀,
          ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2 := by
      rw [← lintegral_indicator (measurableSet_halfSpaceOpen n),
        ← lintegral_indicator hΨ_img_meas]
      refine lintegral_congr fun y => ?_
      by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
      · by_cases hyimg : y ∈ sys.Ψ '' S₀
        · simp [hyH, hyimg]
        · have h0 : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys v a.1 a.2 y = 0 := fun a =>
            hΨ_van a.1 a.2 y hyH hyimg
          simp [hyH, hyimg, h0]
      · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
        simp [hyH, hy_not_img]
    rw [hcongr]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_int_H :
      (∑ a : FormIdx n p q,
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) ≤
      ENNReal.ofReal k0⁻¹ * ENNReal.ofReal (S.l2NormSq v) :=
    h_enorm_eq.trans_le ((ENNReal.ofReal_le_ofReal hbound_real).trans_eq
      (ENNReal.ofReal_mul (inv_nonneg.mpr hk0_pos.le)))
  refine ⟨fun I J => ?_, hsum_int_H⟩
  have hlt_H : (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) < ⊤ := by
    let g : FormIdx n p q → ℝ≥0∞ := fun a =>
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2
    have hnn : ∀ a : FormIdx n p q, (0 : ℝ≥0∞) ≤ g a := fun _ => by simp
    have h1 : g (I, J) ≤ ∑ a : FormIdx n p q, g a :=
      Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ (I, J))
    exact lt_of_le_of_lt (h1.trans hsum_int_H)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hmem_H : MemLp (C83.W9.tildeCoeff sys v I J) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (htc_meas I J).restrict).mpr (by simpa using hlt_H)
  have hlt_vol : (∫⁻ y : C87.ChartSpace n, ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) < ⊤ := by
    have hnull : volume {y : C87.ChartSpace n | y.2 = 0} = 0 := by
      rw [Measure.volume_eq_prod]
      have heq : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext y; simp
      rw [heq, Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]
    have hae_eq : (fun y : C87.ChartSpace n => ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) =ᵐ[volume]
        (C83.W9.HalfSpaceOpen n).indicator
          (fun y : C87.ChartSpace n => ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy => ?_) hnull
      simp only [Set.mem_ofPred_eq] at hy ⊢
      by_contra hy0
      apply hy
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hyH : y ∈ C83.W9.HalfSpaceOpen n := hlt
        simp [hyH]
      · have hnotH : y ∉ C83.W9.HalfSpaceOpen n := not_lt.mpr hgt.le
        have hnotle : ¬ y.2 ≤ 0 := not_le.mpr hgt
        simp [hnotH, C83.W9.tildeCoeff, hnotle]
    rw [lintegral_congr_ae hae_eq, lintegral_indicator (measurableSet_halfSpaceOpen n)]
    exact hlt_H
  have hmem_vol : MemLp (C83.W9.tildeCoeff sys v I J) 2 volume :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (htc_meas I J)).mpr (by simpa using hlt_vol)
  exact ⟨hmem_H, hmem_vol, hΨ_van I J⟩

private lemma tanRegSymbol_norm_le {d : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (ξ : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ‖ ≤ max 1 (δ ^ (-(t / 2))) := by
  have heq : TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ =
      ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) := by
    unfold TangentialBesselOp.tanRegSymbol
    norm_cast
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set q : ℝ := 1 + ‖ξ‖ ^ 2
  have hq1 : 1 ≤ q := by dsimp [q]; linarith [sq_nonneg ‖ξ‖]
  have hdq1 : 1 ≤ 1 + δ * q := by linarith [mul_nonneg hδ.le (by linarith : 0 ≤ q)]
  by_cases ht : t ≤ 0
  · have h1 : q ^ (t / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
    have h2 : (1 + δ * q) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdq1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hmul : q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ)) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (by positivity) zero_le_one
    linarith [le_max_left (1 : ℝ) (δ ^ (-(t / 2)))]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have h_m : (1 + δ * q) ^ (-(m : ℝ)) ≤ (1 + δ * q) ^ (-(t / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hdq1 (by linarith)
    have hq_le : q ≤ δ⁻¹ * (1 + δ * q) := by
      rw [mul_add, inv_mul_cancel_left₀ hδ.ne']
      linarith [inv_nonneg.mpr hδ.le]
    have hq_pow : q ^ (t / 2) ≤ δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2) := by
      calc q ^ (t / 2)
          ≤ (δ⁻¹ * (1 + δ * q)) ^ (t / 2) :=
            Real.rpow_le_rpow (by linarith) hq_le (by linarith)
        _ = (δ⁻¹) ^ (t / 2) * (1 + δ * q) ^ (t / 2) :=
            Real.mul_rpow (inv_nonneg.mpr hδ.le) (by linarith)
        _ = δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2) := by
            rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
    calc q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ))
        ≤ (δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2)) * (1 + δ * q) ^ (-(t / 2)) :=
          mul_le_mul hq_pow h_m (by positivity) (by positivity)
      _ = δ ^ (-(t / 2)) * ((1 + δ * q) ^ (t / 2) * (1 + δ * q) ^ (-(t / 2))) := by ring
      _ = δ ^ (-(t / 2)) * (1 + δ * q) ^ ((t / 2) + (-(t / 2))) := by
          rw [← Real.rpow_add (by linarith)]
      _ = δ ^ (-(t / 2)) := by simp
      _ ≤ max 1 (δ ^ (-(t / 2))) := le_max_right _ _

private lemma dbarMeasureE_eq_smul (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    FourierSobolev.dbarMeasureE E =
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E) • (volume : Measure E) :=
  rfl

private lemma fourierInvHat_eq_fourierHat_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E → ℂ) (x : E) :
    FourierSobolev.fourierInvHat g x =
      FourierSobolev.fourierHat
        (fun η => (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) * g (-η)) x := by
  unfold FourierSobolev.fourierInvHat FourierSobolev.fourierHat
  rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  rw [← integral_neg_eq_self (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * g ξ) volume]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [Complex.real_smul]
  rw [inner_neg_right, real_inner_comm x η]
  push_cast
  ring_nf

private lemma lintegral_enorm_sq_fourierInvHat_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg1 : Integrable g (FourierSobolev.dbarMeasureE E))
    (hg2 : MemLp g 2 (FourierSobolev.dbarMeasureE E)) :
    MemLp (FourierSobolev.fourierInvHat g) 2 (volume : Measure E) ∧
      ∫⁻ x : E, ‖FourierSobolev.fourierInvHat g x‖ₑ ^ 2 ∂volume =
        ∫⁻ ξ : E, ‖g ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE E) := by
  let c : ℝ := (2 * Real.pi)⁻¹ ^ Module.finrank ℝ E
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let g_sym : E → ℂ := fun η => (c : ℂ) * g (-η)
  have hinv_eq : FourierSobolev.fourierInvHat g = FourierSobolev.fourierHat g_sym :=
    funext fun x => fourierInvHat_eq_fourierHat_neg g x
  have hg1_vol : Integrable g (volume : Measure E) := by
    rw [dbarMeasureE_eq_smul] at hg1
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp hg1
  have hg1_neg : Integrable (fun η => g (-η)) (volume : Measure E) :=
    ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_emb
      (Homeomorph.neg E).measurableEmbedding).mpr hg1_vol
  have hg_sym1 : Integrable g_sym (volume : Measure E) := hg1_neg.const_mul (c : ℂ)
  have hg2_vol : MemLp g 2 (volume : Measure E) :=
    FourierSobolev.memLp_volume_of_memLp_dbar E hg2
  have hg2_neg : MemLp (fun η => g (-η)) 2 (volume : Measure E) :=
    hg2_vol.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
  have hg_sym2 : MemLp g_sym 2 (volume : Measure E) := hg2_neg.const_mul (c : ℂ)
  have hmem_dbar : MemLp (FourierSobolev.fourierInvHat g) 2 (FourierSobolev.dbarMeasureE E) := by
    rw [hinv_eq]
    exact FourierSobolev.memLp_two_fourierHat_of_integrable hg_sym1 hg_sym2
  have hmem_vol : MemLp (FourierSobolev.fourierInvHat g) 2 (volume : Measure E) :=
    FourierSobolev.memLp_volume_of_memLp_dbar E hmem_dbar
  refine ⟨hmem_vol, ?_⟩
  have hpl := FourierSobolev.plancherel_norm_sq_of_integrable hg_sym1 hg_sym2
  rw [← hinv_eq] at hpl
  have h_lhs : ∫ η : E, ‖g_sym η‖ ^ 2 ∂volume =
      c * ∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) := by
    have hpt : (fun η : E => ‖g_sym η‖ ^ 2) = fun η => c ^ 2 * ‖g (-η)‖ ^ 2 := by
      ext η
      dsimp [g_sym]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
    rw [hpt, integral_const_mul, integral_neg_eq_self (fun η : E => ‖g η‖ ^ 2) volume]
    rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
    ring
  have h_rhs : ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) =
      c * ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume := by
    rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  rw [h_lhs, h_rhs] at hpl
  have heq_real : ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume =
      ∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) :=
    (mul_left_cancel₀ hc_pos.ne' hpl).symm
  have h_int_inv : Integrable (fun x : E => ‖FourierSobolev.fourierInvHat g x‖ ^ 2) volume :=
    hmem_vol.norm.integrable_sq
  have h_int_g : Integrable (fun ξ : E => ‖g ξ‖ ^ 2) (FourierSobolev.dbarMeasureE E) :=
    hg2.norm.integrable_sq
  have hL : ∫⁻ x : E, ‖FourierSobolev.fourierInvHat g x‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_inv (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hR : ∫⁻ ξ : E, ‖g ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE E) =
      ENNReal.ofReal (∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_g (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hL, hR, heq_real]

private lemma memLp_tanBesselL2_halfSpace {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (TangentialBesselOp.tanBesselL2 t δ m f) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ≤
        ENNReal.ofReal ((max (1 : ℝ) (δ ^ (-(t / 2)))) ^ 2) *
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let Cδ : ℝ := max (1 : ℝ) (δ ^ (-(t / 2)))
  have hCδ_pos : 0 < Cδ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let fR : C87.ChartSpace n → ℂ := fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0
  have hfR_ind : fR = (C83.W9.HalfSpaceOpen n).indicator f := by
    ext w
    by_cases hw : w.2 < 0
    · have hwH : w ∈ C83.W9.HalfSpaceOpen n := hw
      simp [fR, hw, hwH]
    · have hwH : w ∉ C83.W9.HalfSpaceOpen n := hw
      simp [fR, hw, hwH]
  have hfR_mem : MemLp fR 2 volume := by
    rw [hfR_ind]
    exact (memLp_indicator_iff_restrict (measurableSet_halfSpaceOpen n)).mpr hf
  have hfR_lint : ∫⁻ y : C87.ChartSpace n, ‖fR y‖ₑ ^ 2 =
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
    rw [hfR_ind]
    have heq : (fun y => ‖(C83.W9.HalfSpaceOpen n).indicator f y‖ₑ ^ 2) =
        (C83.W9.HalfSpaceOpen n).indicator (fun y => ‖f y‖ₑ ^ 2) := by
      ext y
      by_cases hy : y ∈ C83.W9.HalfSpaceOpen n <;> simp [hy]
    rw [heq, lintegral_indicator (measurableSet_halfSpaceOpen n)]
  have hf_lt : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top |> fun h => by simpa using h
  have h_on_H : ∀ y ∈ C83.W9.HalfSpaceOpen n,
      TangentialBesselOp.tanBesselL2 t δ m f y =
        TangentialBesselOp.tanBesselOnRegion t δ m (Set.Iio 0) f y := fun y hy => by
    have hy_lt : y.2 < 0 := hy
    simp [TangentialBesselOp.tanBesselL2, hy_lt]
  classical
  by_cases h1 :
      MeasureTheory.AEStronglyMeasurable fR volume ∧
        ∀ r ∈ Set.Iio (0 : ℝ),
          Integrable (fun x' => f (x', r)) volume ∧
            Integrable (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', r)) ξ)
              (FourierSobolev.dbarMeasureE E)
  · have h_eq_H : ∀ y ∈ C83.W9.HalfSpaceOpen n,
        TangentialBesselOp.tanBesselL2 t δ m f y =
          FourierSobolev.fourierInvHat
            (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1 := fun y hy => by
      rw [h_on_H y hy]
      unfold TangentialBesselOp.tanBesselOnRegion
      exact dite_eq_left (c := _) h1
    let f₀ : C87.ChartSpace n → ℂ := h1.1.mk fR
    have hf₀_sm : StronglyMeasurable f₀ := h1.1.stronglyMeasurable_mk
    have hf₀_ae : f₀ =ᵐ[volume] fR := h1.1.ae_eq_mk.symm
    have hf₀_slice_ae : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio 0)),
        (fun x' : E => f₀ (x', r)) =ᵐ[volume] (fun x' : E => f (x', r)) := by
      have hf₀_prod : f₀ =ᵐ[(volume : Measure E).prod (volume : Measure ℝ)] fR := by
        simpa [Measure.volume_eq_prod] using hf₀_ae
      have hswap : (f₀ ∘ Prod.swap) =ᵐ[(volume : Measure ℝ).prod (volume : Measure E)]
          (fR ∘ Prod.swap) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hf₀_prod
      have hae_r := Measure.ae_ae_of_ae_prod hswap
      filter_upwards [ae_restrict_of_ae hae_r, ae_restrict_mem measurableSet_Iio] with r hr_eq hr_neg
      have hr_lt : r < 0 := hr_neg
      filter_upwards [hr_eq] with x' hx'
      simpa [fR, hr_lt] using hx'
    let hat₀ : ℝ × E → ℂ := fun p =>
      FourierSobolev.fourierHat (fun x' => f₀ (x', p.1)) p.2
    have hhat₀_meas : AEStronglyMeasurable hat₀
        ((volume.restrict (Set.Iio 0)).prod (volume : Measure E)) := by
      let integrand : (ℝ × E) × E → ℂ := fun q =>
        Complex.exp (-Complex.I * ↑(inner ℝ q.2 q.1.2)) * f₀ (q.2, q.1.1)
      have hint_meas : AEStronglyMeasurable integrand
          (((volume.restrict (Set.Iio 0)).prod (volume : Measure E)).prod (volume : Measure E)) := by
        have hcont_exp : Continuous fun q : (ℝ × E) × E =>
            Complex.exp (-Complex.I * ↑(inner ℝ q.2 q.1.2)) := by
          fun_prop
        have hf₀_comp : StronglyMeasurable fun q : (ℝ × E) × E => f₀ (q.2, q.1.1) :=
          hf₀_sm.comp_measurable (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).measurable
        exact (hcont_exp.stronglyMeasurable.mul hf₀_comp).aestronglyMeasurable
      simpa [hat₀, integrand, FourierSobolev.fourierHat, real_inner_comm] using
        hint_meas.integral_prod_right'
    let hat₁ : ℝ × E → ℂ := hhat₀_meas.mk hat₀
    have hhat₁_sm : StronglyMeasurable hat₁ := hhat₀_meas.stronglyMeasurable_mk
    have hhat₁_ae : hat₁ =ᵐ[(volume.restrict (Set.Iio 0)).prod (volume : Measure E)] hat₀ :=
      hhat₀_meas.ae_eq_mk.symm
    have hsym_cont : Continuous (TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m) :=
      (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m).1.continuous
    have hinv_meas : AEStronglyMeasurable
        (fun y : C87.ChartSpace n =>
          FourierSobolev.fourierInvHat (fun ξ =>
            TangentialBesselOp.tanRegSymbol t δ m ξ * hat₁ (y.2, ξ)) y.1)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
      rw [volume_restrict_halfSpaceOpen]
      let integrand2 : (E × ℝ) × E → ℂ := fun q =>
        Complex.exp (Complex.I * ↑(inner ℝ q.1.1 q.2)) *
          (TangentialBesselOp.tanRegSymbol t δ m q.2 * hat₁ (q.1.2, q.2))
      have hint2_meas : AEStronglyMeasurable integrand2
          (((volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio 0))).prod
            (FourierSobolev.dbarMeasureE E)) := by
        have hc1 : Continuous fun q : (E × ℝ) × E =>
            Complex.exp (Complex.I * ↑(inner ℝ q.1.1 q.2)) *
              TangentialBesselOp.tanRegSymbol t δ m q.2 := by
          refine (Complex.continuous_exp.comp ?_).mul (hsym_cont.comp continuous_snd)
          exact continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.comp continuous_fst).inner continuous_snd))
        have h2 : StronglyMeasurable fun q : (E × ℝ) × E => hat₁ (q.1.2, q.2) :=
          hhat₁_sm.comp_measurable ((continuous_snd.comp continuous_fst).prodMk continuous_snd).measurable
        refine ((hc1.stronglyMeasurable).mul h2).aestronglyMeasurable.congr ?_
        filter_upwards with q
        dsimp [integrand2]
        ring
      exact hint2_meas.integral_prod_right'
    have hae_r_inv : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio 0)),
        (fun ξ : E => hat₁ (r, ξ)) =ᵐ[FourierSobolev.dbarMeasureE E]
          FourierSobolev.fourierHat (fun x' => f (x', r)) := by
      have hae_hat₁ := Measure.ae_ae_of_ae_prod hhat₁_ae
      filter_upwards [hf₀_slice_ae, hae_hat₁] with r hr_f hr_hat
      have hhat0_eq : (fun ξ => hat₀ (r, ξ)) = FourierSobolev.fourierHat (fun x' => f (x', r)) := by
        ext ξ
        exact integral_congr_ae (hr_f.mono fun x' hx' => by simp [hx'])
      rw [← hhat0_eq]
      exact FourierSobolev.ae_eq_dbarMeasureE_iff.mpr hr_hat
    have htan_meas : AEStronglyMeasurable (TangentialBesselOp.tanBesselL2 t δ m f)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
      refine hinv_meas.congr ?_
      rw [volume_restrict_halfSpaceOpen]
      have hprod_ae : ∀ᵐ y : C87.ChartSpace n
          ∂((volume : Measure E).prod (volume.restrict (Set.Iio 0))),
          FourierSobolev.fourierInvHat (fun ξ =>
            TangentialBesselOp.tanRegSymbol t δ m ξ * hat₁ (y.2, ξ)) y.1 =
          FourierSobolev.fourierInvHat (fun ξ =>
            TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1 := by
        have hlift := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure ℝ).restrict (Set.Iio 0))).ae hae_r_inv
        filter_upwards [hlift] with y hy
        refine integral_congr_ae (Filter.Eventually.mono hy fun ξ hξ => ?_)
        change Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
            (TangentialBesselOp.tanRegSymbol t δ m ξ * hat₁ (y.2, ξ)) =
          Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
            (TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ)
        have hξ' : hat₁ (y.2, ξ) = FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ := hξ
        rw [hξ']
      have hae_H : ∀ᵐ y : C87.ChartSpace n
          ∂((volume : Measure E).prod (volume.restrict (Set.Iio 0))), y ∈ C83.W9.HalfSpaceOpen n := by
        rw [← volume_restrict_halfSpaceOpen]
        exact ae_restrict_mem (measurableSet_halfSpaceOpen n)
      filter_upwards [hprod_ae, hae_H] with y hy_eq hyH
      rw [hy_eq, h_eq_H y hyH]
    have hf_slice_mem : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio 0)),
        MemLp (fun x' : E => f (x', r)) 2 volume := by
      have hf₀_prod_eq : (∫⁻ r : ℝ, ∫⁻ x' : E, ‖f₀ (x', r)‖ₑ ^ 2 ∂volume ∂volume) =
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
        have hm_f₀ : AEMeasurable (fun y : E × ℝ => ‖f₀ y‖ₑ ^ 2) ((volume : Measure E).prod volume) :=
          hf₀_sm.aestronglyMeasurable.enorm.pow_const 2
        have hcongr_f₀ : (∫⁻ y : C87.ChartSpace n, ‖f₀ y‖ₑ ^ 2) =
            ∫⁻ y : C87.ChartSpace n, ‖fR y‖ₑ ^ 2 :=
          lintegral_congr_ae (hf₀_ae.mono fun y hy => by simp [hy])
        rw [← hfR_lint, ← hcongr_f₀]
        have hvol_eq : (∫⁻ y : C87.ChartSpace n, ‖f₀ y‖ₑ ^ 2) =
            ∫⁻ y : E × ℝ, ‖f₀ y‖ₑ ^ 2 ∂((volume : Measure E).prod volume) := by
          rw [Measure.volume_eq_prod]
        rw [hvol_eq]
        exact (lintegral_prod_symm _ hm_f₀).symm
      have hr_fin : ∀ᵐ r : ℝ ∂volume, (∫⁻ x' : E, ‖f₀ (x', r)‖ₑ ^ 2 ∂volume) < ⊤ := by
        refine ae_lt_top' ?_ (hf₀_prod_eq.trans_lt hf_lt).ne
        have hm_swap : Measurable (fun q : ℝ × E => ‖f₀ (q.2, q.1)‖ₑ ^ 2) :=
          ((hf₀_sm.measurable.comp (continuous_snd.prodMk continuous_fst).measurable).enorm.pow_const 2)
        exact (hm_swap.lintegral_prod_right').aemeasurable
      filter_upwards [hf₀_slice_ae, ae_restrict_of_ae hr_fin, ae_restrict_mem measurableSet_Iio]
        with r hr_eq hr_lt _
      have haesm_r : AEStronglyMeasurable (fun x' : E => f (x', r)) volume :=
        (hf₀_sm.comp_measurable (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable.congr hr_eq
      refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) haesm_r).mpr ?_
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      have hcongr : (∫⁻ x' : E, ‖f (x', r)‖ₑ ^ (2 : ℕ)) = ∫⁻ x' : E, ‖f₀ (x', r)‖ₑ ^ (2 : ℕ) :=
        lintegral_congr_ae (hr_eq.mono fun x' hx' => by dsimp only at hx' ⊢; rw [hx'])
      rw [hcongr]
      exact hr_lt
    have h_lint_le : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
      have hm_tan : AEMeasurable (fun y => ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2)
          ((volume : Measure E).prod (volume.restrict (Set.Iio 0))) := by
        rw [← volume_restrict_halfSpaceOpen]
        exact htan_meas.enorm.pow_const 2
      have hm_f : AEMeasurable (fun y => ‖f y‖ₑ ^ 2)
          ((volume : Measure E).prod (volume.restrict (Set.Iio 0))) := by
        rw [← volume_restrict_halfSpaceOpen]
        exact hf.aestronglyMeasurable.enorm.pow_const 2
      rw [volume_restrict_halfSpaceOpen, lintegral_prod_symm _ hm_tan, lintegral_prod_symm _ hm_f,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hf_slice_mem, ae_restrict_mem measurableSet_Iio] with r hr_mem hr_neg
      obtain ⟨hr1, hr2⟩ := h1.2 r hr_neg
      have hhat_mem : MemLp (FourierSobolev.fourierHat (fun x' => f (x', r))) 2
          (FourierSobolev.dbarMeasureE E) :=
        FourierSobolev.memLp_two_fourierHat_of_integrable hr1 hr_mem
      have hprod_mem : MemLp (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
          FourierSobolev.fourierHat (fun x' => f (x', r)) ξ) 2 (FourierSobolev.dbarMeasureE E) := by
        refine MemLp.of_le_mul (c := Cδ) hhat_mem
          (hsym_cont.aestronglyMeasurable.mul hhat_mem.aestronglyMeasurable) ?_
        filter_upwards with ξ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (tanRegSymbol_norm_le t m hm hδ ξ) (norm_nonneg _)
      obtain ⟨_, hinv_eq⟩ := lintegral_enorm_sq_fourierInvHat_eq hr2 hprod_mem
      have hL_congr : (∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 t δ m f (x', r)‖ₑ ^ 2) =
          ∫⁻ x' : E, ‖FourierSobolev.fourierInvHat (fun ξ =>
            TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', r)) ξ) x'‖ₑ ^ 2 := by
        refine lintegral_congr fun x' => ?_
        rw [h_eq_H (x', r) hr_neg]
      rw [hL_congr, hinv_eq]
      have hpl := FourierSobolev.plancherel_norm_sq_of_integrable hr1 hr_mem
      have h_norm_pl : (∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ₑ ^ 2
          ∂(FourierSobolev.dbarMeasureE E)) = ∫⁻ x' : E, ‖f (x', r)‖ₑ ^ 2 := by
        have h1_int := hhat_mem.norm.integrable_sq
        have h2_int := hr_mem.norm.integrable_sq
        have hL' : (∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ₑ ^ 2
            ∂(FourierSobolev.dbarMeasureE E)) =
            ENNReal.ofReal (∫ ξ : E, ‖FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ ^ 2
              ∂(FourierSobolev.dbarMeasureE E)) := by
          rw [ofReal_integral_eq_lintegral_ofReal h1_int (Filter.Eventually.of_forall fun _ => by positivity)]
          refine lintegral_congr fun ξ => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        have hR' : (∫⁻ x' : E, ‖f (x', r)‖ₑ ^ 2) = ENNReal.ofReal (∫ x' : E, ‖f (x', r)‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal h2_int (Filter.Eventually.of_forall fun _ => by positivity)]
          refine lintegral_congr fun x' => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hL', hR', hpl]
      calc (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol t δ m ξ *
            FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ₑ ^ 2
            ∂(FourierSobolev.dbarMeasureE E))
          ≤ ∫⁻ ξ : E, ENNReal.ofReal (Cδ ^ 2) *
              ‖FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ₑ ^ 2
              ∂(FourierSobolev.dbarMeasureE E) := by
            refine lintegral_mono fun ξ => ?_
            rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hCδ_pos.le]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (tanRegSymbol_norm_le t m hm hδ ξ)
        _ = ENNReal.ofReal (Cδ ^ 2) *
              ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => f (x', r)) ξ‖ₑ ^ 2
                ∂(FourierSobolev.dbarMeasureE E) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Cδ ^ 2) * ∫⁻ x' : E, ‖f (x', r)‖ₑ ^ 2 := by rw [h_norm_pl]
    refine ⟨(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
        htan_meas).mpr (by simpa using lt_of_le_of_lt h_lint_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)),
      h_lint_le⟩
  · have h_eq_global : ∀ y ∈ C83.W9.HalfSpaceOpen n,
        TangentialBesselOp.tanBesselL2 t δ m f y =
          TangentialBesselOp.chartBesselL2Global t δ m fR y := fun y hy => by
      rw [h_on_H y hy]
      unfold TangentialBesselOp.tanBesselOnRegion
      exact dite_eq_right (c := _) h1
    let gLp : ChartSobolev.ChartLp2 n → ℂ := fun p => fR p.ofLp
    have hmp_toLp : MeasurePreserving (ChartSobolev.chartToLp2CLE n) volume volume :=
      WithLp.volume_preserving_toLp E ℝ
    have hmp_ofLp : MeasurePreserving (ChartSobolev.chartToLp2CLE n).symm volume volume :=
      MeasurePreserving.symm (ChartSobolev.chartToLp2CLE n).toHomeomorph.toMeasurableEquiv hmp_toLp
    have hgLp_mem : MemLp gLp 2 volume :=
      hfR_mem.comp_measurePreserving hmp_ofLp
    let uHat := FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (hgLp_mem.toLp gLp)
    let mulFn : ChartSobolev.ChartLp2 n → ℂ := fun η =>
      TangentialBesselOp.tanRegSymbol t δ m η.ofLp.1 * (uHat : ChartSobolev.ChartLp2 n → ℂ) η
    have hsym_cont : Continuous (TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m) :=
      (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m).1.continuous
    have hmul_meas : AEStronglyMeasurable mulFn (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) :=
      (hsym_cont.comp (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable uHat)
    have hmul_mem : MemLp mulFn 2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) := by
      refine MemLp.of_le_mul (c := Cδ) (Lp.memLp uHat) hmul_meas ?_
      filter_upwards with η
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (tanRegSymbol_norm_le t m hm hδ η.ofLp.1) (norm_nonneg _)
    let G := (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm (hmul_mem.toLp mulFn)
    have hG_chart : ∀ y : C87.ChartSpace n,
        TangentialBesselOp.chartBesselL2Global t δ m fR y =
          (G : ChartSobolev.ChartLp2 n → ℂ) ((ChartSobolev.chartToLp2CLE n) y) := fun y => by
      unfold TangentialBesselOp.chartBesselL2Global
      rw [dite_eq_left hgLp_mem, dite_eq_left hmul_mem]
    have hchart_mem : MemLp (TangentialBesselOp.chartBesselL2Global t δ m fR) 2 volume := by
      have heq : TangentialBesselOp.chartBesselL2Global t δ m fR =
          fun y => (G : ChartSobolev.ChartLp2 n → ℂ) ((ChartSobolev.chartToLp2CLE n) y) :=
        funext hG_chart
      rw [heq]
      exact (Lp.memLp G).comp_measurePreserving hmp_toLp
    have hG_lint_le : ∫⁻ y : C87.ChartSpace n, ‖TangentialBesselOp.chartBesselL2Global t δ m fR y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
      have h1' : ∫⁻ y : C87.ChartSpace n, ‖TangentialBesselOp.chartBesselL2Global t δ m fR y‖ₑ ^ 2 =
          ENNReal.ofReal (‖G‖ ^ 2) := by
        have hcomp : ∫⁻ y : C87.ChartSpace n, ‖TangentialBesselOp.chartBesselL2Global t δ m fR y‖ₑ ^ 2 =
            ∫⁻ p : ChartSobolev.ChartLp2 n, ‖(G : ChartSobolev.ChartLp2 n → ℂ) p‖ₑ ^ 2 := by
          simp_rw [hG_chart]
          exact hmp_toLp.lintegral_comp_emb (ChartSobolev.chartToLp2CLE n).toHomeomorph.measurableEmbedding
            (fun p => ‖(G : ChartSobolev.ChartLp2 n → ℂ) p‖ₑ ^ 2)
        rw [hcomp, ← memLp_sq_norm_toLp (Lp.memLp G), Lp.toLp_coeFn]
      have hG_norm : ‖G‖ ^ 2 ≤ Cδ ^ 2 * ‖hgLp_mem.toLp gLp‖ ^ 2 := by
        have hG_eq : ‖G‖ = ‖hmul_mem.toLp mulFn‖ :=
          (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm.norm_map _
        have hu_eq : ‖uHat‖ = ‖hgLp_mem.toLp gLp‖ :=
          (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).norm_map _
        have h_lint : ENNReal.ofReal (‖hmul_mem.toLp mulFn‖ ^ 2) ≤
            ENNReal.ofReal (Cδ ^ 2 * ‖uHat‖ ^ 2) := by
          have huHat_sq : ENNReal.ofReal (‖uHat‖ ^ 2) =
              ∫⁻ η : ChartSobolev.ChartLp2 n, ‖(uHat : ChartSobolev.ChartLp2 n → ℂ) η‖ₑ ^ 2
                ∂(FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) := by
            rw [← memLp_sq_norm_toLp (Lp.memLp uHat), Lp.toLp_coeFn]
          rw [memLp_sq_norm_toLp hmul_mem, ENNReal.ofReal_mul (sq_nonneg Cδ), huHat_sq]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun η => ?_
          rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hCδ_pos.le]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (tanRegSymbol_norm_le t m hm hδ η.ofLp.1)
        have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg Cδ) (sq_nonneg ‖uHat‖))).mp h_lint
        rwa [hG_eq, ← hu_eq]
      have hgLp_lint : ENNReal.ofReal (‖hgLp_mem.toLp gLp‖ ^ 2) =
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
        rw [memLp_sq_norm_toLp hgLp_mem, ← hfR_lint]
        exact hmp_ofLp.lintegral_comp_emb (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding
          (fun y => ‖fR y‖ₑ ^ 2)
      rw [h1']
      exact (ENNReal.ofReal_le_ofReal hG_norm).trans (by
        rw [ENNReal.ofReal_mul (sq_nonneg Cδ), hgLp_lint])
    have h_tan_restrict_mem : MemLp (TangentialBesselOp.tanBesselL2 t δ m f) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (hchart_mem.restrict (C83.W9.HalfSpaceOpen n)).ae_eq
        (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy => (h_eq_global y hy).symm)
    have h_lint_le : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 := by
      have hcongr : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 =
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.chartBesselL2Global t δ m fR y‖ₑ ^ 2 :=
        setLIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => by rw [h_eq_global y hy]
      rw [hcongr]
      exact (setLIntegral_le_lintegral _ _).trans hG_lint_le
    exact ⟨h_tan_restrict_mem, h_lint_le⟩

private lemma continuous_tildeKappa_mul_cutoff {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_sub : tsupport χ ⊆ U) :
    open Classical in
    ContDiff ℝ ∞ (fun z => if z ∈ sys.Uc then sys.tildeKappa (sys.Ψ z) * χ z else 0) := by
  open Classical in
  let W : Set (Cn n) := (tsupport χ)ᶜ
  have hW : IsOpen W := (isClosed_tsupport χ).isOpen_compl
  have hcover : sys.Uc ∪ W = Set.univ := by
    ext z
    by_cases hz : z ∈ tsupport χ
    · simp [hU_sub (hχ_sub hz)]
    · simp [W, hz]
  rw [← contDiffOn_univ, ← hcover]
  refine ((sys.isOpen_Uc.union hW).contDiffOn_iff).mpr fun z hz => ?_
  have htk_cd : ContDiffOn ℝ ∞ (fun z => sys.tildeKappa (sys.Ψ z)) sys.Uc :=
    sys.contDiffOn_tildeKappa.comp sys.smooth_Ψ (Set.mapsTo_image sys.Ψ sys.Uc)
  rcases hz with hzU | hzW
  · exact (((htk_cd.mul hχ_cd.contDiffOn).congr fun w hw => by simp [hw]).contDiffAt
      (sys.isOpen_Uc.mem_nhds hzU)).contDiffWithinAt
  · exact (((contDiffOn_const (c := (0 : ℝ))).congr fun w hw => by
      have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [hχ0]).contDiffAt (hW.mem_nhds hzW)).contDiffWithinAt

end Helpers

section FrameInverse

-- Verbatim copy from `TangentialBesselOp.lean` (private there).
private lemma contDiffOn_inv_frameMatrix_entry {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix (fun a => sys.L a z))⁻¹ i j) sys.Uc := by
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix (fun a => sys.L a z)
  have hA : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => A z r c) sys.Uc := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L c) r
  have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) sys.Uc := by
    have heq : (fun z => (A z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin n, A z (σ r) r := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hA _ _)
  have hdet_inv : ContDiffOn ℝ ∞ (fun z => ((A z).det)⁻¹) sys.Uc := by
    rw [sys.isOpen_Uc.contDiffOn_iff]
    intro z hz
    exact (hdet.contDiffAt (sys.isOpen_Uc.mem_nhds hz)).inv
      (sys.orthonormal_L hz).det_frameMatrix_ne_zero
  have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate i j) sys.Uc := by
    have heq : (fun z => (A z).adjugate i j) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin n, if σ r = j then Pi.single i (1 : ℂ) r else A z (σ r) r := by
      funext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [Units.smul_def, zsmul_eq_mul, Matrix.updateRow_apply]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => ?_)
    by_cases hr : σ r = j
    · simp only [hr, ↓reduceIte]
      exact contDiffOn_const
    · simp only [hr, ↓reduceIte]
      exact hA _ _
  have hinv : (fun z => (A z)⁻¹ i j) = fun z => ((A z).det)⁻¹ * (A z).adjugate i j := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv]
  exact hdet_inv.mul hadj


end FrameInverse

/-! ## Fixed-`δ` helpers -/

section FixedDeltaHelpers

open TangentialBesselOp

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma volume_chart_last_eq_zero (n : ℕ) :
    (volume : Measure (C87.ChartSpace n)) {y : C87.ChartSpace n | y.2 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have heq : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext y; simp
  rw [heq, Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]

/-- At fixed `δ > 0`, `Λ_tan^{t,δ,m}` is linear up to null sets on `L²(H₋)` (by its symmetry). -/
private lemma tanBesselL2_sub_ae {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) {δ : ℝ}
    (hδ : 0 < δ) {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    tanBesselL2 t δ m (f - g) =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      tanBesselL2 t δ m f - tanBesselL2 t δ m g := by
  have hΛf := (memLp_tanBesselL2_halfSpace t m hm hδ hf).1
  have hΛg := (memLp_tanBesselL2_halfSpace t m hm hδ hg).1
  have hΛfg := (memLp_tanBesselL2_halfSpace t m hm hδ (hf.sub hg)).1
  set D : C87.ChartSpace n → ℂ :=
    tanBesselL2 t δ m (f - g) - (tanBesselL2 t δ m f - tanBesselL2 t δ m g) with hD
  have hDm : MemLp D 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := hΛfg.sub (hΛf.sub hΛg)
  have hΛD := (memLp_tanBesselL2_halfSpace t m hm hδ hDm).1
  have hcD := memLp_conj hDm
  have hcΛD := memLp_conj hΛD
  have hI1 : Integrable (fun y => tanBesselL2 t δ m (f - g) y * starRingEnd ℂ (D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hΛfg.integrable_mul hcD
  have hI2 : Integrable (fun y => tanBesselL2 t δ m f y * starRingEnd ℂ (D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hΛf.integrable_mul hcD
  have hI3 : Integrable (fun y => tanBesselL2 t δ m g y * starRingEnd ℂ (D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hΛg.integrable_mul hcD
  have hJ1 : Integrable (fun y => (f - g) y * starRingEnd ℂ (tanBesselL2 t δ m D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := (hf.sub hg).integrable_mul hcΛD
  have hJ2 : Integrable (fun y => f y * starRingEnd ℂ (tanBesselL2 t δ m D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hf.integrable_mul hcΛD
  have hJ3 : Integrable (fun y => g y * starRingEnd ℂ (tanBesselL2 t δ m D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hg.integrable_mul hcΛD
  have hsymm : ∀ h : C87.ChartSpace n → ℂ,
      MemLp h 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ∫ y in C83.W9.HalfSpaceOpen n, tanBesselL2 t δ m h y * starRingEnd ℂ (D y) =
        ∫ y in C83.W9.HalfSpaceOpen n, h y * starRingEnd ℂ (tanBesselL2 t δ m D y) :=
    fun h hh => tanBesselL2_symm_halfSpace t m hm hδ hh hDm
  have hzero : ∫ y in C83.W9.HalfSpaceOpen n, D y * starRingEnd ℂ (D y) = 0 := by
    have e1 : (fun y => D y * starRingEnd ℂ (D y)) =
        fun y => tanBesselL2 t δ m (f - g) y * starRingEnd ℂ (D y) -
          (tanBesselL2 t δ m f y * starRingEnd ℂ (D y) -
            tanBesselL2 t δ m g y * starRingEnd ℂ (D y)) := by
      funext y
      simp only [hD, Pi.sub_apply]
      ring
    have i1 : ∫ y in C83.W9.HalfSpaceOpen n, (tanBesselL2 t δ m (f - g) y * starRingEnd ℂ (D y) -
          (tanBesselL2 t δ m f y * starRingEnd ℂ (D y) -
            tanBesselL2 t δ m g y * starRingEnd ℂ (D y))) =
        (∫ y in C83.W9.HalfSpaceOpen n, tanBesselL2 t δ m (f - g) y * starRingEnd ℂ (D y)) -
          ∫ y in C83.W9.HalfSpaceOpen n, (tanBesselL2 t δ m f y * starRingEnd ℂ (D y) -
            tanBesselL2 t δ m g y * starRingEnd ℂ (D y)) :=
      integral_sub hI1 (hI2.sub hI3)
    have i2 : ∫ y in C83.W9.HalfSpaceOpen n, (tanBesselL2 t δ m f y * starRingEnd ℂ (D y) -
            tanBesselL2 t δ m g y * starRingEnd ℂ (D y)) =
        (∫ y in C83.W9.HalfSpaceOpen n, tanBesselL2 t δ m f y * starRingEnd ℂ (D y)) -
          ∫ y in C83.W9.HalfSpaceOpen n, tanBesselL2 t δ m g y * starRingEnd ℂ (D y) :=
      integral_sub hI2 hI3
    have j1 : ∫ y in C83.W9.HalfSpaceOpen n, ((f - g) y * starRingEnd ℂ (tanBesselL2 t δ m D y) -
          (f y * starRingEnd ℂ (tanBesselL2 t δ m D y) -
            g y * starRingEnd ℂ (tanBesselL2 t δ m D y))) =
        (∫ y in C83.W9.HalfSpaceOpen n, (f - g) y * starRingEnd ℂ (tanBesselL2 t δ m D y)) -
          ∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (tanBesselL2 t δ m D y) -
            g y * starRingEnd ℂ (tanBesselL2 t δ m D y)) :=
      integral_sub hJ1 (hJ2.sub hJ3)
    have j2 : ∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (tanBesselL2 t δ m D y) -
            g y * starRingEnd ℂ (tanBesselL2 t δ m D y)) =
        (∫ y in C83.W9.HalfSpaceOpen n, f y * starRingEnd ℂ (tanBesselL2 t δ m D y)) -
          ∫ y in C83.W9.HalfSpaceOpen n, g y * starRingEnd ℂ (tanBesselL2 t δ m D y) :=
      integral_sub hJ2 hJ3
    rw [e1, i1, i2, hsymm _ (hf.sub hg), hsymm _ hf, hsymm _ hg, ← j2, ← j1]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.zero_apply]
    ring
  have hDD : Integrable (fun y => D y * starRingEnd ℂ (D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hDm.integrable_mul hcD
  have hre : ∀ y, (D y * starRingEnd ℂ (D y)).re = Complex.normSq (D y) := fun y => by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have hint : Integrable (fun y => Complex.normSq (D y))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    refine hDD.re.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [RCLike.re_to_complex]
    exact hre y
  have hreal : ∫ y in C83.W9.HalfSpaceOpen n, Complex.normSq (D y) = 0 := by
    have h1 := integral_re hDD
    simp only [RCLike.re_to_complex, hre, hzero, Complex.zero_re] at h1
    exact h1
  have hnn : 0 ≤ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)] fun y => Complex.normSq (D y) :=
    Filter.Eventually.of_forall fun y => Complex.normSq_nonneg _
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hreal
  filter_upwards [hae] with y hy
  have h0 : D y = 0 := Complex.normSq_eq_zero.mp hy
  have h2 : tanBesselL2 t δ m (f - g) y - (tanBesselL2 t δ m f y - tanBesselL2 t δ m g y) = 0 :=
    h0
  simp only [Pi.sub_apply]
  linear_combination h2

/-- At fixed `δ > 0`, `f ↦ ‖Λ_tan^{t,δ,m} f‖²_{L²(H₋)}` is continuous along `L²(H₋)` convergence. -/
private lemma tendsto_lintegral_tanBesselL2 {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : ℕ → C87.ChartSpace n → ℂ} {f₀ : C87.ChartSpace n → ℂ}
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hf₀ : MemLp f₀ 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hconv : Tendsto (fun k => ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2) atTop
      (𝓝 0)) :
    Tendsto (fun k => ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m (f k) y‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m f₀ y‖ₑ ^ 2)) := by
  have hΛ : ∀ k, MemLp (tanBesselL2 t δ m (f k)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun k => (memLp_tanBesselL2_halfSpace t m hm hδ (hf k)).1
  have hΛ₀ : MemLp (tanBesselL2 t δ m f₀) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (memLp_tanBesselL2_halfSpace t m hm hδ hf₀).1
  set Cδ : ℝ := max (1 : ℝ) (δ ^ (-(t / 2))) with hCδ
  have hdiff : ∀ k, ‖(hΛ k).toLp _ - hΛ₀.toLp _‖ ^ 2 ≤
      (ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2).toReal := by
    intro k
    have hsub : (hΛ k).toLp _ - hΛ₀.toLp _ = ((hΛ k).sub hΛ₀).toLp _ :=
      ((hΛ k).toLp_sub hΛ₀).symm
    have h1 : ENNReal.ofReal (‖(hΛ k).toLp _ - hΛ₀.toLp _‖ ^ 2) =
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖(tanBesselL2 t δ m (f k) - tanBesselL2 t δ m f₀) y‖ₑ ^ 2 := by
      rw [hsub]
      exact memLp_sq_norm_toLp _
    have h2 : ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖(tanBesselL2 t δ m (f k) - tanBesselL2 t δ m f₀) y‖ₑ ^ 2 =
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m (f k - f₀) y‖ₑ ^ 2 :=
      lintegral_congr_ae ((tanBesselL2_sub_ae t m hm hδ (hf k) hf₀).mono fun y hy => by
        dsimp only
        rw [hy])
    have h3 := (memLp_tanBesselL2_halfSpace t m hm hδ ((hf k).sub hf₀)).2
    have hfin : ENNReal.ofReal (Cδ ^ 2) *
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2 ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      have he : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2 =
          eLpNorm (f k - f₀) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ^ 2 :=
        lintegral_enorm_sq_eq_eLpNorm_sq ((hf k).sub hf₀).aestronglyMeasurable
      rw [he]
      exact ENNReal.pow_ne_top ((hf k).sub hf₀).eLpNorm_ne_top
    calc ‖(hΛ k).toLp _ - hΛ₀.toLp _‖ ^ 2
        = (ENNReal.ofReal (‖(hΛ k).toLp _ - hΛ₀.toLp _‖ ^ 2)).toReal :=
          (ENNReal.toReal_ofReal (sq_nonneg _)).symm
      _ ≤ _ := ENNReal.toReal_mono hfin (h1.trans_le (h2.trans_le h3))
  have hto : Tendsto (fun k => (ENNReal.ofReal (Cδ ^ 2) *
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2).toReal) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => ENNReal.ofReal (Cδ ^ 2) *
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f k y - f₀ y‖ₑ ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    rwa [ENNReal.toReal_zero] at h1
  have hsq : Tendsto (fun k => ‖(hΛ k).toLp _ - hΛ₀.toLp _‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hdiff hto
  have hnorm : Tendsto (fun k => ‖(hΛ k).toLp _ - hΛ₀.toLp _‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have hAconv : Tendsto (fun k => (hΛ k).toLp _) atTop (𝓝 (hΛ₀.toLp _)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hfinal := ENNReal.tendsto_ofReal ((hAconv.norm).pow 2)
  rw [← memLp_sq_norm_toLp hΛ₀]
  exact hfinal.congr fun k => memLp_sq_norm_toLp (hΛ k)

private lemma finset_sum_iSup_le {α ι : Type*} [DecidableEq α] [Nonempty ι] (s : Finset α)
    (F : α → ι → ℝ≥0∞) : ∀ c b : ℝ≥0∞, (∀ j : α → ι, c + ∑ a ∈ s, F a (j a) ≤ b) →
      c + ∑ a ∈ s, ⨆ i, F a i ≤ b := by
  induction s using Finset.induction_on with
  | empty =>
    intro c b h
    simpa using h fun _ => Classical.arbitrary ι
  | insert x t hx ih =>
    intro c b h
    rw [Finset.sum_insert hx, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun i => ih (c + F x i) b fun j => ?_
    have hj := h (Function.update j x i)
    rw [Finset.sum_insert hx, Function.update_self] at hj
    have hsum : ∑ a ∈ t, F a (Function.update j x i a) = ∑ a ∈ t, F a (j a) :=
      Finset.sum_congr rfl fun a ha => by
        rw [Function.update_of_ne (by rintro rfl; exact hx ha)]
    rw [hsum, ← add_assoc] at hj
    exact hj

private lemma coeffIJ_sub' {n p q : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    (u w : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    sys.coeffIJ (u - w) I J z = sys.coeffIJ u I J z - sys.coeffIJ w I J z := by
  change (C87.frameCoeff (fun a => sys.L a z) (u z - w z)).coeff I J =
    (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J -
      (C87.frameCoeff (fun a => sys.L a z) (w z)).coeff I J
  rw [sub_eq_add_neg, C87.frameCoeff_add, ← neg_one_smul ℂ (w z), C87.frameCoeff_smul,
    FormFiber.coeff_add, FormFiber.coeff_smul]
  ring

private lemma tildeCoeff_sub' {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u w : PQForm n p q) (I : MultiIdx n p)
    (J : MultiIdx n q) :
    C83.W9.tildeCoeff sys (u - w) I J =
      C83.W9.tildeCoeff sys u I J - C83.W9.tildeCoeff sys w I J := by
  funext y
  simp only [C83.W9.tildeCoeff, Pi.sub_apply]
  split_ifs
  · exact coeffIJ_sub' sys u w I J _
  · simp

private lemma tildeCoeff_smul_sub {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χ : Cn n → ℝ) (u w : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u - w) z) I J =
      C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J -
        C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • w z) I J := by
  rw [← tildeCoeff_sub']
  congr 1
  funext z
  simp [smul_sub]

private lemma eq_of_coeffIJ_eq {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {u w : PQForm n p q} {z : Cn n} (hz : z ∈ sys.Uc)
    (h : ∀ I J, sys.coeffIJ u I J z = sys.coeffIJ w I J z) : u z = w z := by
  have hfc : C87.frameCoeff (fun a => sys.L a z) (u z) =
      C87.frameCoeff (fun a => sys.L a z) (w z) :=
    formFiber_ext_coeff fun I J => h I J
  rw [← C87.ofFrameCoeff_frameCoeff (frameMatrix_det_ne_zero sys hz) (u z), hfc,
    C87.ofFrameCoeff_frameCoeff (frameMatrix_det_ne_zero sys hz)]

private lemma l2NormSq_smul_le {n p q : ℕ} {S : C83.W9.Setting n} {ζ : Cn n → ℝ}
    (hζ : Continuous ζ) {M : ℝ} (hM : ∀ z, |ζ z| ≤ M) {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) :
    S.l2NormSq (fun z => (ζ z : ℂ) • u z) ≤ M ^ 2 * S.l2NormSq u := by
  have hζu : C83.W9.MemL2Form S (fun z => (ζ z : ℂ) • u z) :=
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hζ).continuousOn) hu
  unfold C83.W9.Setting.l2NormSq
  rw [← integral_const_mul]
  refine setIntegral_mono_on hζu.2 (hu.2.const_mul _) S.isOpen_Ω.measurableSet fun z hz => ?_
  have hfib : S.fiberNormSq z ((ζ z : ℂ) • u z) = ζ z ^ 2 * S.fiberNormSq z (u z) := by
    unfold C83.W9.Setting.fiberNormSq C87.fiberMetricNormSq
    rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hfib]
  have hnn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : ζ z ^ 2 ≤ M ^ 2 := by
    have := hM z
    nlinarith [abs_nonneg (ζ z), sq_abs (ζ z)]
  exact mul_le_mul_of_nonneg_right hsq hnn

/-- Pushforward of `volume|_{S₀}` under the chart `Ψ` is absolutely continuous. -/
private lemma map_Ψ_restrict_ac {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {S₀ : Set (Cn n)} (hS₀_meas : MeasurableSet S₀) (hS₀_sub : S₀ ⊆ sys.Uc) :
    (volume.restrict S₀).map sys.Ψ ≪ volume.restrict (sys.Ψ '' S₀) := by
  have hΨ_aem : AEMeasurable sys.Ψ (volume.restrict S₀) :=
    (sys.smooth_Ψ.continuousOn.mono hS₀_sub).aemeasurable hS₀_meas
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩
    rwa [sys.left_inv z hz]
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply_of_aemeasurable hΨ_aem hN]
  have hnm : NullMeasurableSet (sys.Ψ ⁻¹' N) (volume.restrict S₀) := hΨ_aem.nullMeasurable hN
  rw [← lintegral_indicator_one₀ hnm]
  have := isAddHaar_chartSpace n
  rw [Catlin.Standard.Calculus.ChangeOfVariables.lintegral_equiv_eq_lintegral_inv
    (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
    sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub]
  have hN0' : ∀ᵐ y ∂(volume.restrict (sys.Ψ '' S₀)), y ∉ N := by
    rw [ae_iff]
    simpa using hN0
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hN0', ae_restrict_mem hΨ_img_meas] with y hyN hy
  have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
  have hnot : sys.Ψinv y ∉ sys.Ψ ⁻¹' N := by
    simp only [Set.mem_preimage, hRight y hyUc]
    exact hyN
  simp [Set.indicator_of_notMem hnot]

private lemma ae_comp_Ψ {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {S₀ : Set (Cn n)} (hS₀_meas : MeasurableSet S₀) (hS₀_sub : S₀ ⊆ sys.Uc)
    {P : C87.ChartSpace n → Prop} (h : ∀ᵐ y ∂(volume.restrict (sys.Ψ '' S₀)), P y) :
    ∀ᵐ z ∂(volume.restrict S₀), P (sys.Ψ z) :=
  ae_of_ae_map ((sys.smooth_Ψ.continuousOn.mono hS₀_sub).aemeasurable hS₀_meas)
    ((map_Ψ_restrict_ac sys hS₀_meas hS₀_sub).ae_le h)

private lemma aesm_comp_Ψ {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {S₀ : Set (Cn n)} (hS₀_meas : MeasurableSet S₀) (hS₀_sub : S₀ ⊆ sys.Uc)
    {g : C87.ChartSpace n → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (sys.Ψ '' S₀))) :
    AEStronglyMeasurable (fun z => g (sys.Ψ z)) (volume.restrict S₀) :=
  (hg.mono_ac (map_Ψ_restrict_ac sys hS₀_meas hS₀_sub)).comp_aemeasurable
    ((sys.smooth_Ψ.continuousOn.mono hS₀_sub).aemeasurable hS₀_meas)

/-- Measurability of the frame reconstruction `sys.ofCoeff` on a measurable subset of `U_c`. -/
private lemma aesm_sysOfCoeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {S₀ : Set (Cn n)} (hS₀_meas : MeasurableSet S₀)
    (hS₀_sub : S₀ ⊆ sys.Uc) (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    (hc : ∀ I J, AEStronglyMeasurable (c I J) (volume.restrict S₀)) :
    AEStronglyMeasurable (sys.ofCoeff (PQForm.ofCoeff c)) (volume.restrict S₀) := by
  classical
  let eBasis : MultiIdx n p → MultiIdx n q → FormFiber n p q := fun I J =>
    FormFiber.ofCoeff fun I' J' => if I' = I ∧ J' = J then (1 : ℂ) else 0
  have hexp : ∀ f : FormFiber n p q,
      f = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, f.coeff I J • eBasis I J := by
    intro f
    apply FormFiber.ext
    intro I₀ J₀
    have hsum : ∀ {α : Type} (s : Finset α) (g : α → FormFiber n p q),
        (∑ i ∈ s, g i).coeff I₀ J₀ = ∑ i ∈ s, (g i).coeff I₀ J₀ := by
      intro α s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [FormFiber.coeff]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, FormFiber.coeff_add, ih]
    rw [hsum]
    simp_rw [hsum]
    have hterm : ∀ I J, (f.coeff I J • eBasis I J).coeff I₀ J₀ =
        if I = I₀ then (if J = J₀ then f.coeff I J else 0) else 0 := fun I J => by
      simp only [FormFiber.coeff_smul, eBasis, FormFiber.coeff_ofCoeff]
      by_cases hI : I = I₀
      · subst hI
        by_cases hJ : J = J₀
        · subst hJ; simp
        · have hJ' : J₀ ≠ J := fun h => hJ h.symm
          simp [hJ, hJ']
      · have hI' : I₀ ≠ I := fun h => hI h.symm
        simp [hI, hI']
    simp_rw [hterm]
    simp
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => (C87.frameMatrix (fun a => sys.L a z))⁻¹
  have hA : ∀ i j, ContinuousOn (fun z => A z i j) S₀ := fun i j =>
    ((contDiffOn_inv_frameMatrix_entry sys i j).continuousOn).mono hS₀_sub
  have hdet : ∀ {r : ℕ} (f g : Fin r → Fin n),
      AEStronglyMeasurable (fun z => ((A z).submatrix f g).det) (volume.restrict S₀) := by
    intro r f g
    refine ContinuousOn.aestronglyMeasurable ?_ hS₀_meas
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    exact continuousOn_iff_continuous_domRestrict.mp (hA (f a) (g b))
  have hdetc : ∀ {r : ℕ} (f g : Fin r → Fin n),
      AEStronglyMeasurable (fun z => (((A z).map (starRingEnd ℂ)).submatrix f g).det)
        (volume.restrict S₀) := by
    intro r f g
    refine ContinuousOn.aestronglyMeasurable ?_ hS₀_meas
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    exact continuous_star.comp (continuousOn_iff_continuous_domRestrict.mp (hA (f a) (g b)))
  have hcoeff : ∀ I J, AEStronglyMeasurable
      (fun z => (sys.ofCoeff (PQForm.ofCoeff c) z).coeff I J) (volume.restrict S₀) := by
    intro I J
    have heq : (fun z => (sys.ofCoeff (PQForm.ofCoeff c) z).coeff I J) = fun z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, c I' J' z *
          ((A z).submatrix I'.toTuple I.toTuple).det *
          (((A z).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det := by
      funext z
      change (C87.ofFrameCoeff (fun a => sys.L a z) (PQForm.ofCoeff c z)).coeff I J = _
      simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
      rw [show (PQForm.ofCoeff c z).coeff I' J' = c I' J' z from
        congrFun (PQForm.coeff_ofCoeff c I' J') z]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun I' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun J' _ => ((hc I' J').mul (hdet _ _)).mul (hdetc _ _)
  have hfun : sys.ofCoeff (PQForm.ofCoeff c) = fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      (sys.ofCoeff (PQForm.ofCoeff c) z).coeff I J • eBasis I J :=
    funext fun z => hexp _
  rw [hfun]
  exact Finset.aestronglyMeasurable_fun_sum _ fun I _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun J _ => (hcoeff I J).smul_const _

open Classical in
/-- Chart extension `y ↦ 1_{Ψ(U_c) ∩ {t ≤ 0}}(y) χ(Ψ⁻¹ y) G(y)`: measurability and `L²` bound. -/
private lemma chartExt_props {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {χ : Cn n → ℝ} (hχc : Continuous χ) {M : ℝ} (hM : ∀ z, |χ z| ≤ M)
    {G : C87.ChartSpace n → ℂ}
    (hG : AEStronglyMeasurable G (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    AEStronglyMeasurable (fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        (χ (sys.Ψinv y) : ℂ) * G y else 0) volume ∧
    ∫⁻ y, ‖(if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then (χ (sys.Ψinv y) : ℂ) * G y else 0)‖ₑ ^ 2 ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 := by
  set ind : C87.ChartSpace n → ℂ :=
    (sys.Ψ '' sys.Uc).indicator (fun y => (χ (sys.Ψinv y) : ℂ)) with hind
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) := measurableSet_halfSpaceOpen n
  have hae : (fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then (χ (sys.Ψinv y) : ℂ) * G y else 0)
      =ᵐ[volume] (C83.W9.HalfSpaceOpen n).indicator (fun y => ind y * G y) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) (volume_chart_last_eq_zero n)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    by_contra hy0
    apply hy
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hyH : y ∈ C83.W9.HalfSpaceOpen n := hlt
      rw [Set.indicator_of_mem hyH]
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · simp [hind, hyU, hlt.le]
      · simp [hind, hyU]
    · have hnotH : y ∉ C83.W9.HalfSpaceOpen n := not_lt.mpr hgt.le
      rw [Set.indicator_of_notMem hnotH]
      simp [not_le.mpr hgt]
  have hindm : AEStronglyMeasurable ind volume := by
    refine (aestronglyMeasurable_indicator_iff sys.isOpen_image.measurableSet).mpr ?_
    exact ((Complex.continuous_ofReal.comp hχc).comp_continuousOn
      sys.smooth_Ψinv.continuousOn).aestronglyMeasurable sys.isOpen_image.measurableSet
  have hm' : AEStronglyMeasurable (fun y => ind y * G y)
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := hindm.restrict.mul hG
  have hm : AEStronglyMeasurable (fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
      (χ (sys.Ψinv y) : ℂ) * G y else 0) volume :=
    ((aestronglyMeasurable_indicator_iff hH_meas).mpr hm').congr hae.symm
  refine ⟨hm, ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hpt : ∀ y, ‖ind y * G y‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) * ‖G y‖ₑ ^ 2 := by
    intro y
    have hb : ‖ind y‖ ≤ M := by
      by_cases hy : y ∈ sys.Ψ '' sys.Uc
      · rw [hind, Set.indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs]
        exact hM _
      · rw [hind, Set.indicator_of_notMem hy, norm_zero]
        exact hM0
    rw [enorm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by simp)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  calc ∫⁻ y, ‖(if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then (χ (sys.Ψinv y) : ℂ) * G y else 0)‖ₑ ^ 2
      = ∫⁻ y, (C83.W9.HalfSpaceOpen n).indicator (fun y => ‖ind y * G y‖ₑ ^ 2) y := by
        refine lintegral_congr_ae (hae.mono fun y hy => ?_)
        dsimp only at hy ⊢
        rw [hy]
        by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
        · simp [Set.indicator_of_mem hyH]
        · simp [Set.indicator_of_notMem hyH]
    _ = ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖ind y * G y‖ₑ ^ 2 := lintegral_indicator hH_meas _
    _ ≤ ∫⁻ y in C83.W9.HalfSpaceOpen n, ENNReal.ofReal (M ^ 2) * ‖G y‖ₑ ^ 2 :=
        lintegral_mono fun y => hpt y
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

open Classical in
/-- Frame components of `locFormTanBessel` (verbatim copy of
`TanBesselSlice.tildeCoeff_locFormTanBessel`, which cannot be imported here). -/
private lemma tildeCoeff_locFormTanBessel' {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (y : C87.ChartSpace n) :
    C83.W9.tildeCoeff sys (locFormTanBessel S sys t δ m χ u) I J y =
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        (χ (sys.Ψinv y) : ℂ) *
          tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y
      else 0 := by
  classical
  by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
  · have hz : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
    conv_lhs => rw [C83.W9.tildeCoeff]
    simp only [hy, and_self, ↓reduceIte]
    simp only [locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hz]
    simp only [hz, ↓reduceIte, sys.right_inv hy.1]
  · conv_lhs => rw [C83.W9.tildeCoeff]
    simp only [hy, ↓reduceIte]

end FixedDeltaHelpers

/-! ## Public statements -/

section FixedDeltaPublic

/-- **(F1) Fixed-`δ` `L²` package for `T = locFormTanBessel S sys r δ m χ`.** At fixed `δ > 0`,
`T` maps `L²(Ω, dV_g)` boundedly into itself and is linear up to `dV_g`-null sets on `Ω`. -/
theorem locFormTanBessel_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ∧
        S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
          C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - v) =ᵐ[S.dVg.restrict S.Ω]
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ v) := by
  classical
  let _ := hU
  set K : Set (Cn n) := tsupport χ with hK
  have hK_comp : IsCompact K := hχ_cs
  have hK_sub : K ⊆ sys.Uc := hχ_sub.trans hU_sub
  have hm' : r ≤ (2 * m : ℝ) := by linarith
  have hχc : Continuous χ := hχ_cd.continuous
  obtain ⟨M₀, hM₀⟩ := hχc.bounded_above_of_compact_support hχ_cs
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ z, |χ z| ≤ M := fun z =>
    ((Real.norm_eq_abs (χ z)).symm.trans_le (hM₀ z)).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨k0, hk0_pos, -, htc⟩ :=
    memLp_tildeCoeff_of_compact_cutoff (p := p) (q := q) S sys hK_comp hK_sub
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hImg_sub : sys.Ψ '' (closure S.Ω ∩ K) ⊆ sys.Ψ '' sys.Uc := Set.image_mono hKcl_sub
  obtain ⟨B₀, hB₀⟩ := (hImg_comp.image_of_continuousOn
    (sys.contDiffOn_tildeKappa.continuousOn.mono hImg_sub)).bddAbove
  set B : ℝ := max B₀ 0 with hBdef
  have hB : ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), sys.tildeKappa y ≤ B := fun y hy =>
    (hB₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set Cδ : ℝ := max (1 : ℝ) (δ ^ (-(r / 2))) with hCδ
  have hCδ0 : 0 ≤ Cδ := le_trans zero_le_one (le_max_left _ _)
  set S₀ : Set (Cn n) := S.Ω ∩ K with hS₀
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩
    rwa [sys.left_inv z hz]
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  obtain ⟨κ₀, _, hκ₀_pos, _, hκ_bdd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  have hκ_nonneg : ∀ z ∈ S₀, 0 ≤ S.kappa z := fun z hz =>
    le_trans hκ₀_pos.le (hκ_bdd z (subset_closure hz.1)).1
  have hΨ_img_S₀ : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  have hres_le : (volume.restrict (sys.Ψ '' S₀) : Measure (C87.ChartSpace n)) ≤
      volume.restrict (C83.W9.HalfSpaceOpen n) := Measure.restrict_mono hΨ_img_S₀ le_rfl
  have hv_mem : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (fun z => (χ z : ℂ) • u z) := fun u hu =>
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hχc).continuousOn) hu
  have hv_van : ∀ u : PQForm n p q, ∀ z ∈ S.Ω, z ∉ K → (fun z => (χ z : ℂ) • u z) z = 0 :=
    fun u z _ hzK => by simp [image_eq_zero_of_notMem_tsupport hzK]
  have hTu_van : ∀ u : PQForm n p q, ∀ z ∈ S.Ω, z ∉ K →
      TangentialBesselOp.locFormTanBessel S sys r δ m χ u z = 0 := fun u z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hcoeffT : ∀ (u : PQForm n p q) {z : Cn n}, z ∈ sys.Uc → ∀ I J,
      sys.coeffIJ (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) I J z =
        (χ z : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) (sys.Ψ z) := by
    intro u z hz I J
    simp only [TangentialBesselOp.locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hz]
    simp only [hz, ↓reduceIte]
  have hfibT : ∀ (u : PQForm n p q) {z : Cn n}, z ∈ sys.Uc →
      S.fiberNormSq z (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z) =
        ∑ a : FormIdx n p q, ‖(χ z : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) (sys.Ψ z)‖ ^ 2 := by
    intro u z hz
    rw [C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq_eq_norm_sq_frameCoeff
      (sys.orthonormal_L hz), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hcoeffT u hz a.1 a.2]
    rfl
  have hfib0 : ∀ u : PQForm n p q, ∀ z ∈ S.Ω, z ∉ K →
      S.fiberNormSq z (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z) = 0 := by
    intro u z hz hzK
    rw [hTu_van u z hz hzK]
    simp [C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq, C87.fiberMetricInner_zero_left]
  refine ⟨B * M ^ 2 * Cδ ^ 2 * k0⁻¹ * M ^ 2, by positivity, fun u hu => ?_, fun u w hu hw => ?_⟩
  · obtain ⟨htcu, hsum⟩ := htc _ (hv_mem u hu) (hv_van u)
    have hG : ∀ I J, MemLp (TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun I J =>
      (memLp_tanBesselL2_halfSpace r m hm' hδ (htcu I J).1).1
    have hGm : ∀ a : FormIdx n p q, AEStronglyMeasurable (TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2))
        (volume.restrict (sys.Ψ '' S₀)) := fun a =>
      (hG a.1 a.2).aestronglyMeasurable.mono_measure hres_le
    set F : C87.ChartSpace n → ℝ := fun y => sys.tildeKappa y *
      ∑ a : FormIdx n p q, ‖(χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2 with hFdef
    have hF_nn : ∀ y ∈ sys.Ψ '' S₀, 0 ≤ F y := fun y hy =>
      mul_nonneg (sys.tildeKappa_pos (Set.image_mono hS₀_sub hy)).le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hFle : ∀ y ∈ sys.Ψ '' S₀, F y ≤ B * M ^ 2 * ∑ a : FormIdx n p q,
        ‖TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2 := by
      intro y hy
      have hκB : sys.tildeKappa y ≤ B :=
        hB y (Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy)
      have hs0 : 0 ≤ ∑ a : FormIdx n p q, ‖(χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2
          r δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum' : ∑ a : FormIdx n p q, ‖(χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2
          r δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2 ≤
          M ^ 2 * ∑ a : FormIdx n p q, ‖TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h1 := hM (sys.Ψinv y)
        have h2 : χ (sys.Ψinv y) ^ 2 ≤ M ^ 2 := by
          nlinarith [abs_nonneg (χ (sys.Ψinv y)), sq_abs (χ (sys.Ψinv y))]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      calc F y ≤ B * (M ^ 2 * ∑ a : FormIdx n p q, ‖TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2) :=
            mul_le_mul hκB hsum' hs0 hB0
        _ = _ := by ring
    have hF_int : IntegrableOn F (sys.Ψ '' S₀) volume := by
      have hbd_int : IntegrableOn (fun y => B * M ^ 2 * ∑ a : FormIdx n p q,
          ‖TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ ^ 2)
          (sys.Ψ '' S₀) volume := by
        refine Integrable.const_mul ?_ _
        refine integrable_finsetSum _ fun a _ => ?_
        exact ((memLp_two_iff_integrable_sq_norm (hG a.1 a.2).aestronglyMeasurable).mp (hG a.1 a.2)).mono_measure
          hres_le
      have hFm : AEStronglyMeasurable F (volume.restrict (sys.Ψ '' S₀)) := by
        have hκm : AEStronglyMeasurable sys.tildeKappa (volume.restrict (sys.Ψ '' S₀)) :=
          (sys.contDiffOn_tildeKappa.continuousOn.mono
            (Set.image_mono hS₀_sub)).aestronglyMeasurable hΨ_img_meas
        have hχm : AEStronglyMeasurable (fun y => (χ (sys.Ψinv y) : ℂ))
            (volume.restrict (sys.Ψ '' S₀)) :=
          ((Complex.continuous_ofReal.comp hχc).comp_continuousOn
            (sys.smooth_Ψinv.continuousOn.mono (Set.image_mono hS₀_sub))).aestronglyMeasurable
            hΨ_img_meas
        exact hκm.mul (Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
          ((hχm.mul (hGm a)).norm.pow 2))
      refine hbd_int.mono' hFm ?_
      filter_upwards [ae_restrict_mem hΨ_img_meas] with y hy
      rw [Real.norm_of_nonneg (hF_nn y hy)]
      exact hFle y hy
    have hpt : ∀ y ∈ sys.Ψ '' S₀, F y = S.fiberNormSq (sys.Ψinv y)
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ u (sys.Ψinv y)) * sys.tildeKappa y := by
      intro y hy
      have hz_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv (Set.image_mono hS₀_sub hy)
      rw [hfibT u hz_Uc, hRight y (Set.image_mono hS₀_sub hy), mul_comm]
    have hfib_int_S₀ : IntegrableOn (fun z => S.fiberNormSq z
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z)) S₀ S.dVg := by
      have := isAddHaar_chartSpace n
      refine (Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
        (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
        sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
        (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
        _).mpr ?_
      refine hF_int.congr_fun (fun y hy => ?_) hΨ_img_meas
      rw [hpt y hy, smul_eq_mul, mul_comm]
      rfl
    have hfib_int : IntegrableOn (fun z => S.fiberNormSq z
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z)) S.Ω S.dVg := by
      have hind : S.Ω.indicator (fun z => S.fiberNormSq z
          (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z)) =
          S₀.indicator (fun z => S.fiberNormSq z
            (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z)) := by
        funext z
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzK : z ∈ K
          · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem (Set.mem_inter hzΩ hzK)]
          · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_notMem (fun h => hzK h.2),
              hfib0 u z hzΩ hzK]
        · rw [Set.indicator_of_notMem hzΩ, Set.indicator_of_notMem (fun h => hzΩ h.1)]
      rw [← integrable_indicator_iff S.isOpen_Ω.measurableSet, hind,
        integrable_indicator_iff hS₀_meas]
      exact hfib_int_S₀
    have hTu_aesm_S₀ : AEStronglyMeasurable (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)
        (volume.restrict S₀) := by
      simp only [TangentialBesselOp.locFormTanBessel]
      refine aesm_sysOfCoeff sys hS₀_meas hS₀_sub _ fun I J => ?_
      have h1 : AEStronglyMeasurable (fun z => (χ z : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) (sys.Ψ z)) (volume.restrict S₀) :=
        ((Complex.continuous_ofReal.comp hχc).aestronglyMeasurable).mul
          (aesm_comp_Ψ sys hS₀_meas hS₀_sub ((hG I J).aestronglyMeasurable.mono_measure hres_le))
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hS₀_meas] with z hz
      simp only [hS₀_sub hz, ↓reduceIte]
    have hTu_aesm : AEStronglyMeasurable (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)
        (S.dVg.restrict S.Ω) := by
      have h1 : AEStronglyMeasurable
          (S₀.indicator (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) volume :=
        (aestronglyMeasurable_indicator_iff hS₀_meas).mpr hTu_aesm_S₀
      have h2 : AEStronglyMeasurable
          (S₀.indicator (TangentialBesselOp.locFormTanBessel S sys r δ m χ u))
          (S.dVg.restrict S.Ω) := by
        rw [C83.W9.Setting.dVg]
        exact (h1.mono_ac (withDensity_absolutelyContinuous _ _)).restrict
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      by_cases hzK : z ∈ K
      · exact Set.indicator_of_mem (Set.mem_inter hz hzK) _
      · rw [Set.indicator_of_notMem (fun h => hzK h.2), hTu_van u z hz hzK]
    refine ⟨⟨hTu_aesm, hfib_int⟩, ?_⟩
    have hl2 : S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) =
        ∫ y in sys.Ψ '' S₀, F y := by
      have hS₀eq : S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) =
          ∫ z in S₀, S.fiberNormSq z (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z)
            ∂S.dVg := by
        rw [C83.W9.Setting.l2NormSq, ← integral_indicator S.isOpen_Ω.measurableSet,
          ← integral_indicator hS₀_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzK : z ∈ K
          · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem (Set.mem_inter hzΩ hzK)]
          · rw [Set.indicator_of_mem hzΩ, Set.indicator_of_notMem (fun h => hzK h.2),
              hfib0 u z hzΩ hzK]
        · rw [Set.indicator_of_notMem hzΩ, Set.indicator_of_notMem (fun h => hzΩ h.1)]
      rw [hS₀eq]
      have := isAddHaar_chartSpace n
      have hch :=
        Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_real
        (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
        sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
        (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
        (fun z => S.fiberNormSq z (TangentialBesselOp.locFormTanBessel S sys r δ m χ u z))
      rw [C83.W9.Setting.dVg, hch]
      refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
      rw [hpt y hy]
      rfl
    have hint_H : ∀ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 := fun a =>
      (memLp_tanBesselL2_halfSpace r m hm' hδ (htcu a.1 a.2).1).2
    have hlin : ENNReal.ofReal (∫ y in sys.Ψ '' S₀, F y) ≤
        ENNReal.ofReal (B * M ^ 2) * ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int
        (by filter_upwards [ae_restrict_mem hΨ_img_meas] with y hy; exact hF_nn y hy)]
      calc ∫⁻ y in sys.Ψ '' S₀, ENNReal.ofReal (F y)
          ≤ ∫⁻ y in sys.Ψ '' S₀, ENNReal.ofReal (B * M ^ 2) * ∑ a : FormIdx n p q,
              ‖TangentialBesselOp.tanBesselL2 r δ m
                (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 := by
            refine setLIntegral_mono' hΨ_img_meas fun y hy => ?_
            refine (ENNReal.ofReal_le_ofReal (hFle y hy)).trans_eq ?_
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ = ENNReal.ofReal (B * M ^ 2) * ∑ a : FormIdx n p q, ∫⁻ y in sys.Ψ '' S₀,
              ‖TangentialBesselOp.tanBesselL2 r δ m
                (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum' _ fun a _ => (hGm a).enorm.pow_const 2]
        _ ≤ _ := by
            gcongr with a
    have hstep2 : ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
          ENNReal.ofReal (M ^ 2 * S.l2NormSq u)) := by
      calc _ ≤ ∑ a : FormIdx n p q, ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 :=
            Finset.sum_le_sum fun a _ => hint_H a
        _ = ENNReal.ofReal (Cδ ^ 2) * ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
            ENNReal.ofReal (S.l2NormSq (fun z => (χ z : ℂ) • u z))) := by
            gcongr
        _ ≤ _ := by
            gcongr
            exact l2NormSq_smul_le hχc hM hu
    have hfinal : ENNReal.ofReal (S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u))
        ≤ ENNReal.ofReal (B * M ^ 2 * Cδ ^ 2 * k0⁻¹ * M ^ 2 * S.l2NormSq u) := by
      rw [hl2]
      refine (hlin.trans (mul_le_mul_of_nonneg_left hstep2 (by simp))).trans_eq ?_
      rw [show B * M ^ 2 * Cδ ^ 2 * k0⁻¹ * M ^ 2 * S.l2NormSq u =
          (B * M ^ 2) * (Cδ ^ 2 * (k0⁻¹ * (M ^ 2 * S.l2NormSq u))) by ring,
        ENNReal.ofReal_mul (p := B * M ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := Cδ ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := k0⁻¹) (inv_nonneg.mpr hk0_pos.le)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (S.l2NormSq_nonneg u))).mp hfinal
  · obtain ⟨htcu, -⟩ := htc _ (hv_mem u hu) (hv_van u)
    obtain ⟨htcw, -⟩ := htc _ (hv_mem w hw) (hv_van w)
    have hlinH : ∀ I J, ∀ᵐ y ∂(volume.restrict (C83.W9.HalfSpaceOpen n)),
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u - w) z) I J) y =
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y -
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • w z) I J) y := by
      intro I J
      rw [tildeCoeff_smul_sub]
      exact tanBesselL2_sub_ae r m hm' hδ (htcu I J).1 (htcw I J).1
    have hlinS₀ : ∀ᵐ z ∂(volume.restrict S₀), ∀ I J,
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u - w) z) I J) (sys.Ψ z) =
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) (sys.Ψ z) -
        TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • w z) I J) (sys.Ψ z) := by
      rw [ae_all_iff]
      intro I
      rw [ae_all_iff]
      intro J
      exact ae_comp_Ψ sys hS₀_meas hS₀_sub
        (ae_restrict_of_ae_restrict_of_subset hΨ_img_S₀ (hlinH I J))
    have hvol : ∀ᵐ z ∂(volume : Measure (Cn n)), z ∈ S₀ →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - w) z =
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u z -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ w z := by
      rw [← ae_restrict_iff' hS₀_meas]
      filter_upwards [hlinS₀, ae_restrict_mem hS₀_meas] with z hz hzS₀
      have hzU := hS₀_sub hzS₀
      have := eq_of_coeffIJ_eq sys hzU
        (u := TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - w))
        (w := TangentialBesselOp.locFormTanBessel S sys r δ m χ u -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ w) fun I J => by
        rw [coeffIJ_sub', hcoeffT (u - w) hzU, hcoeffT u hzU, hcoeffT w hzU, hz I J, mul_sub]
      exact this
    have hdVg : ∀ᵐ z ∂S.dVg, z ∈ S₀ →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - w) z =
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u z -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ w z := by
      rw [C83.W9.Setting.dVg]
      exact (withDensity_absolutelyContinuous _ _).ae_le hvol
    filter_upwards [ae_restrict_of_ae hdVg, ae_restrict_mem S.isOpen_Ω.measurableSet]
      with z hz hzΩ
    by_cases hzK : z ∈ K
    · exact hz (Set.mem_inter hzΩ hzK)
    · simp only [Pi.sub_apply]
      rw [hTu_van _ z hzΩ hzK, hTu_van _ z hzΩ hzK, hTu_van _ z hzΩ hzK, sub_zero]

/-- **(F1\*) Fixed-`δ` `L²` package for the metric adjoint** `tanBesselMetricAdjoint`. -/
theorem tanBesselMetricAdjoint_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        C83.W9.MemL2Form S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u) ∧
        S.l2NormSq (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u) ≤
          C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (u - v) =ᵐ[S.dVg.restrict S.Ω]
          CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u -
            CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ v) := by
  classical
  obtain ⟨CL, hCL0, hL2, hlin⟩ := locFormTanBessel_l2_package (p := p) (q := q) S sys hU hU_sub
    hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_sub, _, Vψ, _, hVψ_sub, hψ_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  let κ_mul : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z * sys.tildeKappa (sys.Ψ z) else 0
  let κ_div : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z / sys.tildeKappa (sys.Ψ z) else 0
  obtain ⟨hκm_cd, hκm_cs, _, hκd_cd, hκd_cs, _⟩ :=
    contDiff_tildeKappa_cutoff_helpers sys hU_sub hψ_cd hψ_cs hψ_sub
  have hψχ : ∀ z, ψ z * χ z = χ z := fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [hψ_eq1 z (hVψ_sub hz), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hadj_eq : ∀ u : PQForm n p q, CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u =
      fun z => (κ_div z : ℂ) •
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (fun z => (κ_mul z : ℂ) • u z) z := by
    intro u
    let u' : PQForm n p q := fun z => (κ_mul z : ℂ) • u z
    have hv_eq : (fun z => (χ z : ℂ) • u' z) =
        fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • u z else 0 := by
      funext z
      by_cases hz : z ∈ sys.Uc
      · simp only [u', κ_mul, hz, ↓reduceIte, smul_smul]
        congr 1
        norm_cast
        rw [← mul_assoc, mul_comm (χ z) (ψ z), hψχ z, mul_comm]
      · have hχ0 : χ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem => hz (hU_sub (hχ_sub hmem))
        simp [hz, hχ0]
    funext z
    by_cases hz : z ∈ sys.Uc
    · have hT_z : CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
          sys.ofCoeff (PQForm.ofCoeff fun I J w =>
            if w ∈ sys.Uc then
              (χ w / sys.tildeKappa (sys.Ψ w) : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys (fun w' =>
                  if w' ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ w') * χ w' : ℝ) : ℂ) • u w' else 0)
                  I J) (sys.Ψ w)
            else 0) z := rfl
      have hφ_z : TangentialBesselOp.locFormTanBessel S sys r δ m χ u' z =
          sys.ofCoeff (PQForm.ofCoeff fun I J w =>
            if w ∈ sys.Uc then
              (χ w : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m
                  (C83.W9.tildeCoeff sys (fun w' => (χ w' : ℂ) • u' w') I J) (sys.Ψ w)
            else 0) z := rfl
      change CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
        (κ_div z : ℂ) • TangentialBesselOp.locFormTanBessel S sys r δ m χ u' z
      rw [hT_z, hφ_z, ofCoeff_smul_at sys]
      refine ofCoeff_eq_of_eq_at sys (formFiber_ext_coeff fun I J => ?_)
      rw [FormFiber.coeff_smul]
      change (PQForm.ofCoeff _).coeff I J z = (κ_div z : ℂ) * (PQForm.ofCoeff _).coeff I J z
      rw [PQForm.coeff_ofCoeff, PQForm.coeff_ofCoeff]
      simp only [hz, ↓reduceIte, hv_eq, ← mul_assoc]
      congr 1
      dsimp [κ_div]
      simp only [hz, ↓reduceIte]
      norm_cast
      rw [div_mul_eq_mul_div, hψχ z]
    · have hκ0 : κ_div z = 0 := by simp [κ_div, hz]
      change CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
        (κ_div z : ℂ) • TangentialBesselOp.locFormTanBessel S sys r δ m χ u' z
      rw [hκ0, Complex.ofReal_zero, zero_smul]
      have hT_z : CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u z =
          sys.ofCoeff (PQForm.ofCoeff fun I J w =>
            if w ∈ sys.Uc then
              (χ w / sys.tildeKappa (sys.Ψ w) : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys (fun w' =>
                  if w' ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ w') * χ w' : ℝ) : ℂ) • u w' else 0)
                  I J) (sys.Ψ w)
            else 0) z := rfl
      rw [hT_z]
      refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
      simp [hz]
  obtain ⟨Mm₀, hMm₀⟩ := hκm_cd.continuous.bounded_above_of_compact_support hκm_cs
  obtain ⟨Md₀, hMd₀⟩ := hκd_cd.continuous.bounded_above_of_compact_support hκd_cs
  have hMm : ∀ z, |κ_mul z| ≤ max Mm₀ 0 := fun z =>
    ((Real.norm_eq_abs (κ_mul z)).symm.trans_le (hMm₀ z)).trans (le_max_left _ _)
  have hMd : ∀ z, |κ_div z| ≤ max Md₀ 0 := fun z =>
    ((Real.norm_eq_abs (κ_div z)).symm.trans_le (hMd₀ z)).trans (le_max_left _ _)
  have hmul_mem : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (fun z => (κ_mul z : ℂ) • u z) := fun u hu =>
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hκm_cd.continuous).continuousOn) hu
  refine ⟨max Md₀ 0 ^ 2 * CL * max Mm₀ 0 ^ 2, by positivity, fun u hu => ?_,
    fun u v hu hv => ?_⟩
  · obtain ⟨hTm, hTb⟩ := hL2 _ (hmul_mem u hu)
    rw [hadj_eq u]
    refine ⟨W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hκd_cd.continuous).continuousOn) hTm, ?_⟩
    calc S.l2NormSq (fun z => (κ_div z : ℂ) • TangentialBesselOp.locFormTanBessel S sys r δ m χ
          (fun z => (κ_mul z : ℂ) • u z) z)
        ≤ max Md₀ 0 ^ 2 * S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ
          (fun z => (κ_mul z : ℂ) • u z)) := l2NormSq_smul_le hκd_cd.continuous hMd hTm
      _ ≤ max Md₀ 0 ^ 2 * (CL * S.l2NormSq (fun z => (κ_mul z : ℂ) • u z)) :=
          mul_le_mul_of_nonneg_left hTb (sq_nonneg _)
      _ ≤ max Md₀ 0 ^ 2 * (CL * (max Mm₀ 0 ^ 2 * S.l2NormSq u)) := by
          gcongr
          exact l2NormSq_smul_le hκm_cd.continuous hMm hu
      _ = _ := by ring
  · have hsub_eq : (fun z => (κ_mul z : ℂ) • (u - v) z) =
        (fun z => (κ_mul z : ℂ) • u z) - (fun z => (κ_mul z : ℂ) • v z) := by
      funext z
      simp [smul_sub]
    rw [hadj_eq (u - v), hadj_eq u, hadj_eq v, hsub_eq]
    filter_upwards [hlin _ _ (hmul_mem u hu) (hmul_mem v hv)] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    rw [hz, smul_sub]

/-- **(F3) `L²` continuity of the chart coefficients of `T`** at fixed `δ > 0`: `L²(Ω, dV_g)`
convergence `φ_k → W` gives `L²(ℝ^{2n})` convergence `(T φ_k)~_{IJ} → (T W)~_{IJ}`. -/
theorem locFormTanBessel_tildeCoeff_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {W : PQForm n p q} (hW : C83.W9.MemL2Form S W)
    {φ : ℕ → PQForm n p q} (hφ : ∀ k, C83.W9.MemL2Form S (φ k))
    (hφW : Filter.Tendsto (fun k => S.l2NormSq (φ k - W)) Filter.atTop (𝓝 0)) :
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) ∧
    (∀ k (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) ∧
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      Filter.Tendsto (fun k => MeasureTheory.eLpNorm
        (C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J -
          C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
        Filter.atTop (𝓝 0)) := by
  classical
  let _ := hU
  set K : Set (Cn n) := tsupport χ with hK
  have hK_comp : IsCompact K := hχ_cs
  have hK_sub : K ⊆ sys.Uc := hχ_sub.trans hU_sub
  have hm' : r ≤ (2 * m : ℝ) := by linarith
  have hχc : Continuous χ := hχ_cd.continuous
  obtain ⟨M₀, hM₀⟩ := hχc.bounded_above_of_compact_support hχ_cs
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ z, |χ z| ≤ M := fun z =>
    ((Real.norm_eq_abs (χ z)).symm.trans_le (hM₀ z)).trans (le_max_left _ _)
  obtain ⟨k0, hk0_pos, -, htc⟩ :=
    memLp_tildeCoeff_of_compact_cutoff (p := p) (q := q) S sys hK_comp hK_sub
  set Cδ : ℝ := max (1 : ℝ) (δ ^ (-(r / 2))) with hCδ
  have hv_mem : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      C83.W9.MemL2Form S (fun z => (χ z : ℂ) • u z) := fun u hu =>
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hχc).continuousOn) hu
  have hv_van : ∀ u : PQForm n p q, ∀ z ∈ S.Ω, z ∉ K → (fun z => (χ z : ℂ) • u z) z = 0 :=
    fun u z _ hzK => by simp [image_eq_zero_of_notMem_tsupport hzK]
  have hgH : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ I J,
      MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun u hu I J =>
    ((htc _ (hv_mem u hu) (hv_van u)).1 I J).1
  have hΛH : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ I J,
      MemLp (TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun u hu I J =>
    (memLp_tanBesselL2_halfSpace r m hm' hδ (hgH u hu I J)).1
  have hformula : ∀ (u : PQForm n p q) I J,
      C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) I J =
        fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
          (χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y
        else 0 := fun u I J =>
    funext (tildeCoeff_locFormTanBessel' S sys r δ m χ u I J)
  have hmemT : ∀ u : PQForm n p q, C83.W9.MemL2Form S u → ∀ I J,
      MemLp (C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) I J) 2
        (volume : Measure (C87.ChartSpace n)) := by
    intro u hu I J
    rw [hformula u I J]
    obtain ⟨hm1, hm2⟩ := chartExt_props sys hχc hM (hΛH u hu I J).aestronglyMeasurable
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hm1).mpr ?_
    have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y‖ₑ ^ 2 < ⊤ := by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq (hΛH u hu I J).aestronglyMeasurable]
      exact ENNReal.pow_lt_top (hΛH u hu I J).eLpNorm_lt_top
    simpa using hm2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  refine ⟨hmemT W hW, fun k => hmemT (φ k) (hφ k), fun I J => ?_⟩
  set D : ℝ≥0∞ := ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (Cδ ^ 2) *
    (ENNReal.ofReal k0⁻¹ * ENNReal.ofReal (M ^ 2))) with hDdef
  have hbound : ∀ k, eLpNorm
      (C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J -
        C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (volume : Measure (C87.ChartSpace n)) ^ 2 ≤
      D * ENNReal.ofReal (S.l2NormSq (φ k - W)) := by
    intro k
    have hgk := hgH (φ k) (hφ k) I J
    have hgW := hgH W hW I J
    have hdm : C83.W9.MemL2Form S (φ k - W) := W9KohnNirenberg.memL2Form_sub (hφ k) hW
    obtain ⟨-, hsumk⟩ := htc _ (hv_mem _ hdm) (hv_van _)
    obtain ⟨-, hm2⟩ := chartExt_props sys hχc hM
      ((hΛH (φ k) (hφ k) I J).aestronglyMeasurable.sub (hΛH W hW I J).aestronglyMeasurable)
    rw [← lintegral_enorm_sq_eq_eLpNorm_sq ((hmemT (φ k) (hφ k) I J).aestronglyMeasurable.sub
      (hmemT W hW I J).aestronglyMeasurable), hformula (φ k) I J, hformula W I J]
    calc ∫⁻ y, ‖((fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
            (χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • φ k z) I J) y else 0) -
          (fun y => if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
            (χ (sys.Ψinv y) : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) I J) y else 0)) y‖ₑ ^ 2
        = ∫⁻ y, ‖(if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
            (χ (sys.Ψinv y) : ℂ) * (TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • φ k z) I J) -
            TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) I J)) y else 0)‖ₑ ^ 2 := by
          refine lintegral_congr fun y => ?_
          simp only [Pi.sub_apply]
          split_ifs <;> simp [mul_sub]
      _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖(TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • φ k z) I J) -
            TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) I J)) y‖ₑ ^ 2 := hm2
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • φ k z) I J -
                C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) I J) y‖ₑ ^ 2 := by
          congr 1
          exact lintegral_congr_ae ((tanBesselL2_sub_ae r m hm' hδ hgk hgW).mono fun y hy => by
            dsimp only
            rw [hy])
      _ ≤ ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖(C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • φ k z) I J -
                C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) I J) y‖ₑ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (memLp_tanBesselL2_halfSpace r m hm' hδ (hgk.sub hgW)).2 (by simp)
      _ = ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (Cδ ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (φ k - W) z) I J y‖ₑ ^ 2) := by
          rw [tildeCoeff_smul_sub]
      _ ≤ ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
            ENNReal.ofReal (S.l2NormSq (fun z => (χ z : ℂ) • (φ k - W) z)))) := by
          have hsingle := Finset.single_le_sum (f := fun a : FormIdx n p q =>
            ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (φ k - W) z) a.1 a.2 y‖ₑ ^ 2)
            (fun a _ => zero_le) (Finset.mem_univ (I, J))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsingle.trans hsumk)
            zero_le) zero_le
      _ ≤ ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (Cδ ^ 2) * (ENNReal.ofReal k0⁻¹ *
            ENNReal.ofReal (M ^ 2 * S.l2NormSq (φ k - W)))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (l2NormSq_smul_le hχc hM hdm)) zero_le) zero_le) zero_le
      _ = D * ENNReal.ofReal (S.l2NormSq (φ k - W)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg M), hDdef]
          ring
  have hDne : D ≠ ⊤ := by
    simp only [hDdef]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hlim : Tendsto (fun k => D * ENNReal.ofReal (S.l2NormSq (φ k - W))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ENNReal.ofReal (S.l2NormSq (φ k - W))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hφW
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hDne)
  have hsq : Tendsto (fun k => eLpNorm
      (C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) I J -
        C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) I J) 2
        (volume : Measure (C87.ChartSpace n)) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => by simp) hbound
  have hroot := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hroot
  refine hroot.congr fun k => ?_
  exact ENNReal.pow_rpow_inv_natCast (by norm_num) _

/-- **(F4) Lower semicontinuity of the tangential norm** `|||·|||_s²` under `L²` convergence of
all pulled-back frame coefficients, in the form "bounded by a convergent sequence implies bounded
by its limit". -/
theorem tangentialNormSq_le_of_tendsto_coeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (s : ℝ) {u : ℕ → PQForm n p q} {u₀ : PQForm n p q}
    (hmem : ∀ k (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys (u k) I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (hmem₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.MemLp (C83.W9.tildeCoeff sys u₀ I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
    (hconv : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      Filter.Tendsto (fun k => MeasureTheory.eLpNorm
        (C83.W9.tildeCoeff sys (u k) I J - C83.W9.tildeCoeff sys u₀ I J) 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))
        Filter.atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {b₀ : ℝ≥0∞}
    (hb : ∀ k, C83.W9.tangentialNormSq sys s (u k) ≤ b k)
    (hbt : Filter.Tendsto b Filter.atTop (𝓝 b₀)) :
    C83.W9.tangentialNormSq sys s u₀ ≤ b₀ := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s + 2 ≤ (2 * m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (s / 2 + 1)
    exact ⟨m, by linarith⟩
  have hm' : s ≤ (2 * m : ℝ) := by linarith
  have hiSup := (TangentialBesselOp.tanBesselReg_bounds (p := p) (q := q) S sys isOpen_empty
    (Set.empty_subset _) (χ := (0 : Cn n → ℝ)) contDiff_const HasCompactSupport.zero
    (by simp) s m hm).2.1
  have hE_le : ∀ k (a : FormIdx n p q) (δ : ℝ), 0 < δ →
      ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 s δ m (C83.W9.tildeCoeff sys (u k) a.1 a.2) y‖ₑ ^ 2 ≤
      C83.W9.scalarTangentialNormSq s (C83.W9.tildeCoeff sys (u k) a.1 a.2) := by
    intro k a δ hδ
    rw [hiSup _ (hmem k a.1 a.2)]
    exact le_iSup₂_of_le (f := fun δ (_ : 0 < δ) => ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 s δ m (C83.W9.tildeCoeff sys (u k) a.1 a.2) y‖ₑ ^ 2)
      δ hδ le_rfl
  have hcont : ∀ (a : FormIdx n p q) (δ : ℝ), 0 < δ →
      Tendsto (fun k => ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 s δ m (C83.W9.tildeCoeff sys (u k) a.1 a.2) y‖ₑ ^ 2)
        atTop (𝓝 (∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 s δ m (C83.W9.tildeCoeff sys u₀ a.1 a.2) y‖ₑ ^ 2)) := by
    intro a δ hδ
    refine tendsto_lintegral_tanBesselL2 s m hm' hδ (fun k => (hmem k a.1 a.2).restrict _)
      ((hmem₀ a.1 a.2).restrict _) ?_
    have h2 : Tendsto (fun k => eLpNorm
        (C83.W9.tildeCoeff sys (u k) a.1 a.2 - C83.W9.tildeCoeff sys u₀ a.1 a.2) 2
        (volume : Measure (C87.ChartSpace n)) ^ 2) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_pow 2).tendsto 0).comp (hconv a.1 a.2)
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => by simp)
      fun k => ?_
    calc ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (u k) a.1 a.2 y - C83.W9.tildeCoeff sys u₀ a.1 a.2 y‖ₑ ^ 2
        ≤ ∫⁻ y, ‖(C83.W9.tildeCoeff sys (u k) a.1 a.2 - C83.W9.tildeCoeff sys u₀ a.1 a.2) y‖ₑ ^ 2 :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_enorm_sq_eq_eLpNorm_sq
          ((hmem k a.1 a.2).sub (hmem₀ a.1 a.2)).aestronglyMeasurable
  have hsum_eq : ∀ v : PQForm n p q, C83.W9.tangentialNormSq sys s v =
      ∑ a : FormIdx n p q, C83.W9.scalarTangentialNormSq s (C83.W9.tildeCoeff sys v a.1 a.2) := by
    intro v
    unfold C83.W9.tangentialNormSq
    exact (Fintype.sum_prod_type' (fun I J =>
      C83.W9.scalarTangentialNormSq s (C83.W9.tildeCoeff sys v I J))).symm
  have hchoice : ∀ j : FormIdx n p q → {δ : ℝ // 0 < δ},
      0 + ∑ a ∈ Finset.univ, (fun (a : FormIdx n p q) (d : {δ : ℝ // 0 < δ}) =>
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 s d.1 m (C83.W9.tildeCoeff sys u₀ a.1 a.2) y‖ₑ ^ 2)
        a (j a) ≤ b₀ := by
    intro j
    rw [zero_add]
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun a _ => hcont a (j a).1 (j a).2)
      hbt fun k => ?_
    calc ∑ a ∈ Finset.univ, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 s (j a).1 m (C83.W9.tildeCoeff sys (u k) a.1 a.2) y‖ₑ ^ 2
        ≤ ∑ a : FormIdx n p q,
          C83.W9.scalarTangentialNormSq s (C83.W9.tildeCoeff sys (u k) a.1 a.2) :=
          Finset.sum_le_sum fun a _ => hE_le k a _ (j a).2
      _ = C83.W9.tangentialNormSq sys s (u k) := (hsum_eq (u k)).symm
      _ ≤ b k := hb k
  haveI : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, one_pos⟩⟩
  have hfin := finset_sum_iSup_le Finset.univ (fun (a : FormIdx n p q) (d : {δ : ℝ // 0 < δ}) =>
    ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 s d.1 m (C83.W9.tildeCoeff sys u₀ a.1 a.2) y‖ₑ ^ 2)
    0 b₀ hchoice
  rw [zero_add] at hfin
  refine le_trans (le_of_eq ?_) hfin
  rw [hsum_eq u₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hiSup _ (hmem₀ a.1 a.2), iSup_subtype']

end FixedDeltaPublic

end Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta
